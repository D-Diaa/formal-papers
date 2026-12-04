/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import PaperLib.Algebra.Polynomial.CoprimeEulerFactor
public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.TenCommandmentsGamma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local-Global Doubling Axioms and Base-Change Matching for Classical and Unitary Groups

This module formalizes the local-global axiomatic framework for doubling $\gamma$-, $L$-, and
$\varepsilon$-factors of classical and unitary groups following E. M. Lapid and S. Rallis (2005),
W. T. Gan (2012), S. Yamana (2014), and C. P. Mok (2015), building on
`PaperLib.RepresentationTheory.LapidRallisDoublingGamma.TenCommandmentsGamma`,
`PaperLib.Algebra.Polynomial.CoprimeEulerFactor`, and Mathlib's Deligne archimedean Gamma
factors `Complex.Gammaℂ` and `Complex.Gammaℝ`.

## Main definitions

* `PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms.weylPermuteParam`,
  `IsWeylInvariant`: Weyl-group permutation invariance on parameter tuples.
* `PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms.rallisScaleMultiplier`,
  `HasAdditiveScaleLaw`: exact $E^\times$-additive-character scaling law over non-archimedean
  local fields.
* `PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms.parabolicBaseChangeList`,
  `HasSelfDualFunctionalEq`: conjugate-dual parabolic induction character lists and involutive
  functional equations.
* `PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms.satakeLInv`,
  `satakeEpsilonFactor`, `satakeGamma`: unramified Satake $\gamma$-factors with exact
  additive-conductor $\varepsilon$-factors.
* `PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms.stableTwistGamma`,
  `HasDeepTwistStability`: rank-$n$ stable deep-twist $\gamma$-factors and stability above
  conductor thresholds.
* `PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms.IsGlobalProdOne`,
  `ArchimedeanPlaceKind`, `archArtinGammaRatio`: global product law and Deligne archimedean
  ratios.
* `PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms.QuadraticPlaceKind`,
  `kudlaParitySign`, `IsTemperedSatake`, `langlandsBaseChangePoly`, `langlandsDualNumerPoly`,
  `langlandsRootUnit`, `langlandsEpsilon`, `langlandsBaseChangeGamma`: Mok's tempered local
  Langlands base-change invariants.

## Main results

* `tateGammaFactor_hasAdditiveScaleLaw`, `u1GammaFactor_hasAdditiveScaleLaw`,
  `parabolicInducedGamma_hasAdditiveScaleLaw`, `parabolicInducedGamma_selfDualFunctionalEq`:
  realization of additive-character scaling and self-dual functional equations on local Tate and
  parabolically induced unitary doubling factors.
* `satakeGamma_eq_prod_tateGammaFactor`, `charConductor_mul_eq_right`,
  `stableTwistGamma_mul_inv`: identification of `satakeGamma` with local Tate products and
  ultrametric deep-twist conductor dominance.
* `globalProdOne_singlePlace_eq`, `globalToLocal_placeReduction`: single-place cancellation and
  global-to-local reduction at a distinguished place across unramified, archimedean, parabolically
  induced, and deeply twisted auxiliary places (given a globalized cuspidal packet).
* `langlandsBaseChange_isCoprime`, `mokDoublingLEpsilonMatching`: root-annulus coprimality and
  unique $(L, \varepsilon)$-extraction for Mok's tempered local Langlands base-change factors.

All results are proved strictly under standard Lean axioms.

## References

* E. M. Lapid and S. Rallis (2005), *On the local factors of representations of classical
  groups*, Ohio State Univ. Math. Res. Inst. Publ. **11**, 309–359, Theorems 3–4.
* W. T. Gan (2012), *Doubling zeta integrals and local factors for metaplectic groups*,
  Nagoya Math. J. **208**, 67–95.
* S. Yamana (2014), *L-functions and theta correspondence for classical groups*,
  Invent. Math. **196**, 651–732.
* C. P. Mok (2015), *Endoscopic classification of representations of quasi-split unitary groups*,
  Mem. Amer. Math. Soc. **235**, no. 1108.
-/

public section

namespace PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms

open PaperLib.Algebra.Polynomial
open scoped ValuativeRel

/-! ### Section 1: Weyl Symmetry, $E^\times$-Scaling, and Conjugate-Dual Parabolic Induction -/

/-- Weyl permutation action $\sigma \in \mathfrak{S}_n$ on parameter $n$-tuples. -/
@[expose] def weylPermuteParam {K : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → K) :
    Fin n → K :=
  fun i => α (σ i)

/-- Evaluation of `weylPermuteParam`. -/
@[simp]
theorem weylPermuteParam_apply {K : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → K)
    (i : Fin n) : weylPermuteParam σ α i = α (σ i) := rfl

/-- Weyl-orbit invariance predicate for functionals on parameter $n$-tuples. -/
@[expose] def IsWeylInvariant {K : Type*} {n : ℕ} (F : (Fin n → K) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (α : Fin n → K), F (weylPermuteParam σ α) = F α

/-- Symmetric products $\alpha \mapsto \prod_{i=0}^{n-1} g(\alpha_i)$ satisfy
`IsWeylInvariant`. -/
theorem isWeylInvariant_finProd {K : Type*} {n : ℕ} (g : K → ℂ) :
    IsWeylInvariant (fun α : Fin n → K => ∏ i : Fin n, g (α i)) :=
  fun σ α => Equiv.prod_comp σ (fun i => g (α i))

section LocalFieldScaling

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- Additive-character scaling multiplier $\omega(a) \chi(a)^n |a|_E^{n(s - 1/2)}$ over a
non-archimedean local field $E$. -/
@[expose] noncomputable def rallisScaleMultiplier (n : ℕ) (ω χ : PontryaginDual Eˣ) (a : Eˣ)
    (s : ℂ) : ℂ :=
  (ω a : ℂ) * (χ a : ℂ) ^ n *
    ((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ ((n : ℂ) * (s - 1 / 2))

/-- At $a = 1$, `rallisScaleMultiplier` equals $1$. -/
@[simp]
theorem rallisScaleMultiplier_one (n : ℕ) (ω χ : PontryaginDual Eˣ) (s : ℂ) :
    rallisScaleMultiplier n ω χ 1 s = 1 := by
  unfold rallisScaleMultiplier
  simp

/-- Multiplicative cocycle law for `rallisScaleMultiplier` on $E^\times$. -/
theorem rallisScaleMultiplier_mul (n : ℕ) (ω χ : PontryaginDual Eˣ) (a₁ a₂ : Eˣ) (s : ℂ) :
    rallisScaleMultiplier n ω χ (a₁ * a₂) s =
      rallisScaleMultiplier n ω χ a₁ s * rallisScaleMultiplier n ω χ a₂ s := by
  unfold rallisScaleMultiplier
  have ha₁ : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue E (a₁ : E) : ℝ) := by positivity
  have ha₂ : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue E (a₂ : E) : ℝ) := by positivity
  rw [map_mul, Circle.coe_mul, map_mul, Circle.coe_mul, mul_pow, Units.val_mul, map_mul,
    NNRat.cast_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha₁ ha₂]
  ring

/-- Additive-character scaling covariance over $E^\times$ for smooth unitary additive
characters $\psi$ of $E$. -/
@[expose] def HasAdditiveScaleLaw (n : ℕ) (ω χ : PontryaginDual Eˣ)
    (γ : AddChar E ℂ → ℂ → ℂ) : Prop :=
  ∀ (a : Eˣ) (ψ : AddChar E ℂ) (s : ℂ), UnitaryDoubling.IsSmoothAddChar ψ →
    γ (UnitaryDoubling.scaleAddChar (a : E) ψ) s =
      rallisScaleMultiplier n ω χ a s * γ ψ s

/-- The local Tate $\gamma$-factor satisfies `HasAdditiveScaleLaw` at rank $1$ and trivial
central character. -/
theorem tateGammaFactor_hasAdditiveScaleLaw (χ : PontryaginDual Eˣ) :
    HasAdditiveScaleLaw (E := E) 1 1 χ
      (fun ψ s => UnitaryDoubling.tateGammaFactor ψ χ s) := by
  intro a ψ s hψ
  unfold rallisScaleMultiplier
  simpa [pow_one, one_mul] using UnitaryDoubling.tateGammaFactor_scaleAddChar hψ χ a s

/-- The rank-one $U(1)$ doubling $\gamma$-factor satisfies `HasAdditiveScaleLaw` with central
character `u1BaseChange σ hσ hσ_cont π`. -/
theorem u1GammaFactor_hasAdditiveScaleLaw (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π : PontryaginDual (UnitaryDoubling.unitaryOneGroup σ))
    (χ : PontryaginDual Eˣ) :
    HasAdditiveScaleLaw (E := E) 1 (UnitaryDoubling.u1BaseChange σ hσ hσ_cont π) χ
      (fun ψ s => UnitaryDoubling.u1GammaFactor σ hσ hσ_cont ψ π χ s) := by
  intro a ψ s hψ
  unfold rallisScaleMultiplier
  simpa [pow_one, one_mul] using
    UnitaryDoubling.u1GammaFactor_scaleAddChar σ hσ hσ_cont hψ π χ a s

/-- Inheritance of `HasAdditiveScaleLaw` under conjugate-dual parabolic induction. -/
theorem parabolicInducedGamma_hasAdditiveScaleLaw (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (n₀ : ℕ)
    (ω₀ χ : PontryaginDual Eˣ)
    (hBase : HasAdditiveScaleLaw (E := E) n₀ ω₀ χ (fun ψ s => γ₀ χ ψ s)) :
    HasAdditiveScaleLaw (E := E) (UnitaryDoubling.inducedRank τs n₀)
      (UnitaryDoubling.inducedCentralChar σ hσ_cont τs ω₀) χ
      (fun ψ s => UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s) := by
  intro a ψ s hψ
  unfold HasAdditiveScaleLaw at hBase
  unfold rallisScaleMultiplier at hBase ⊢
  exact UnitaryDoubling.parabolicInducedGamma_scaleAddChar σ hσ_cont hψ τs γ₀ n₀ ω₀ χ a s
    (hBase a ψ s hψ)

/-- Agreement of two families satisfying `HasAdditiveScaleLaw` at a smooth character $\psi$
propagates to $\psi_a$ for every $a \in E^\times$. -/
theorem additiveScaleLaw_scale_eq {n : ℕ} {ω χ : PontryaginDual Eˣ}
    {γ₁ γ₂ : AddChar E ℂ → ℂ → ℂ}
    (h₁ : HasAdditiveScaleLaw (E := E) n ω χ γ₁)
    (h₂ : HasAdditiveScaleLaw (E := E) n ω χ γ₂)
    {ψ : AddChar E ℂ} (hψ : UnitaryDoubling.IsSmoothAddChar ψ) {s : ℂ}
    (hEq : γ₁ ψ s = γ₂ ψ s) (a : Eˣ) :
    γ₁ (UnitaryDoubling.scaleAddChar (a : E) ψ) s =
      γ₂ (UnitaryDoubling.scaleAddChar (a : E) ψ) s := by
  rw [h₁ a ψ s hψ, h₂ a ψ s hψ, hEq]

end LocalFieldScaling

section ParabolicAndSelfDual

/-- Conjugate-dual parabolically induced character list attached to a unitary core $\alpha_0$
and $\mathrm{GL}_{m_j}(E)$ Levi blocks $\tau_j$, adjoining both $\tau_j$ and
$(\tau_j^c)^{-1}$. -/
@[expose] noncomputable def parabolicBaseChangeList {E : Type*} [CommRing E] [TopologicalSpace E]
    (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (α₀ : List (PontryaginDual Eˣ)) (blocks : List (List (PontryaginDual Eˣ))) :
    List (PontryaginDual Eˣ) :=
  α₀ ++ blocks.flatMap (fun τ => τ ++ τ.map (UnitaryDoubling.conjInvDualChar σ hσ_cont))

/-- Two-stage parabolic induction along concatenated Levi block lists equals single-stage
induction. -/
theorem parabolicBaseChangeList_append {E : Type*} [CommRing E] [TopologicalSpace E]
    (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (α₀ : List (PontryaginDual Eˣ)) (b₁ b₂ : List (List (PontryaginDual Eˣ))) :
    parabolicBaseChangeList σ hσ_cont (parabolicBaseChangeList σ hσ_cont α₀ b₁) b₂ =
      parabolicBaseChangeList σ hσ_cont α₀ (b₁ ++ b₂) := by
  unfold parabolicBaseChangeList
  rw [List.flatMap_append, List.append_assoc]

/-- Rank partition identity $n = n_0 + 2 \sum_j |\tau_j|$ for `parabolicBaseChangeList`. -/
theorem parabolicBaseChangeList_length {E : Type*} [CommRing E] [TopologicalSpace E]
    (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (α₀ : List (PontryaginDual Eˣ)) (blocks : List (List (PontryaginDual Eˣ))) :
    (parabolicBaseChangeList σ hσ_cont α₀ blocks).length =
      α₀.length + 2 * (blocks.map List.length).sum := by
  induction blocks generalizing α₀ with
  | nil => simp [parabolicBaseChangeList]
  | cons τ rest ih =>
    have hstep : parabolicBaseChangeList σ hσ_cont α₀ (τ :: rest) =
        parabolicBaseChangeList σ hσ_cont
          (α₀ ++ (τ ++ τ.map (UnitaryDoubling.conjInvDualChar σ hσ_cont))) rest := by
      simp only [parabolicBaseChangeList, List.flatMap_cons, List.append_assoc]
    rw [hstep, ih]
    simp only [List.length_append, List.length_map, List.map_cons, List.sum_cons]
    ring

/-- Involutive self-duality relation $\gamma^\vee(\psi, 1 - s) \gamma(\psi, s) = \omega(-1)$
at a fixed additive character $\psi$. -/
@[expose] def HasSelfDualFunctionalEq {E : Type*} [AddMonoid E] (ωNegOne : ℂ)
    (γ γDual : AddChar E ℂ → ℂ → ℂ) (ψ : AddChar E ℂ) (s : ℂ) : Prop :=
  γDual ψ (1 - s) * γ ψ s = ωNegOne

/-- Symmetry of `HasSelfDualFunctionalEq` under $s \mapsto 1 - s$. -/
theorem hasSelfDualFunctionalEq_symm {E : Type*} [AddMonoid E] {ωNegOne : ℂ}
    {γ γDual : AddChar E ℂ → ℂ → ℂ} {ψ : AddChar E ℂ} {s : ℂ}
    (h : HasSelfDualFunctionalEq ωNegOne γ γDual ψ s) :
    HasSelfDualFunctionalEq ωNegOne γDual γ ψ (1 - s) := by
  unfold HasSelfDualFunctionalEq at h ⊢
  have hsub : 1 - (1 - s) = s := by ring
  rw [hsub, mul_comm]
  exact h

private theorem dual_neg_one_sq_cancel {E : Type*} [CommRing E] [TopologicalSpace E]
    (χ : PontryaginDual Eˣ) :
    (χ (-1) : ℂ) * (χ⁻¹ (-1) : ℂ) = 1 := by
  change ((χ (-1) * (χ (-1))⁻¹ : Circle) : ℂ) = 1
  rw [mul_inv_cancel, Circle.coe_one]

private theorem dual_neg_one_pow_cancel {E : Type*} [CommRing E] [TopologicalSpace E]
    (χ : PontryaginDual Eˣ) (n : ℕ) :
    (χ (-1) : ℂ) ^ n * (χ⁻¹ (-1) : ℂ) ^ n = 1 := by
  rw [← mul_pow, dual_neg_one_sq_cancel, one_pow]

/-- Away from $L$-poles, the local Tate $\gamma$-factor satisfies `HasSelfDualFunctionalEq`
with sign $\chi(-1)$ at a fixed additive character $\psi$. -/
theorem tateGammaFactor_selfDualFunctionalEq {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {ψ : AddChar E ℂ} (hψ : UnitaryDoubling.IsSmoothAddChar ψ)
    (χ : PontryaginDual Eˣ) (s : ℂ)
    (hL : UnitaryDoubling.tateEulerFactor χ s ≠ 0)
    (hL_inv : UnitaryDoubling.tateEulerFactor χ⁻¹ (1 - s) ≠ 0) :
    HasSelfDualFunctionalEq (χ (-1) : ℂ)
      (fun ψ' s' => UnitaryDoubling.tateGammaFactor ψ' χ s')
      (fun ψ' s' => UnitaryDoubling.tateGammaFactor ψ' χ⁻¹ s') ψ s := by
  unfold HasSelfDualFunctionalEq
  have hfe := UnitaryDoubling.tateGammaFactor_mul_inv hψ χ s hL hL_inv
  have hinv := UnitaryDoubling.tateGammaFactor_inv_addChar hψ χ⁻¹ (1 - s)
  rw [hinv] at hfe
  have hmul := congrArg (fun z => (χ (-1) : ℂ) * z) hfe
  calc
    UnitaryDoubling.tateGammaFactor ψ χ⁻¹ (1 - s) *
        UnitaryDoubling.tateGammaFactor ψ χ s
      = ((χ (-1) : ℂ) * (χ⁻¹ (-1) : ℂ)) *
          (UnitaryDoubling.tateGammaFactor ψ χ⁻¹ (1 - s) *
            UnitaryDoubling.tateGammaFactor ψ χ s) := by
          rw [dual_neg_one_sq_cancel, one_mul]
    _ = (χ (-1) : ℂ) * (UnitaryDoubling.tateGammaFactor ψ χ s *
          ((χ⁻¹ (-1) : ℂ) * UnitaryDoubling.tateGammaFactor ψ χ⁻¹ (1 - s))) := by ring
    _ = (χ (-1) : ℂ) * 1 := by rw [hmul.symm, ← hfe]
    _ = (χ (-1) : ℂ) := mul_one _

/-- Parabolically induced doubling $\gamma$-factors whose base satisfies the functional equation
and the $a = -1$ additive-character scaling law at $(\psi, 1 - s)$ satisfy
`HasSelfDualFunctionalEq` at fixed $\psi$ with central sign
$(\omega_{\mathrm{ind}}(-1)) \cdot \chi(-1)^{\mathrm{rank}}$. -/
theorem parabolicInducedGamma_selfDualFunctionalEq {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃+* E) (hσ_cont : Continuous σ)
    {ψ : AddChar E ℂ} (hψ : UnitaryDoubling.IsSmoothAddChar ψ)
    (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ γ₀Dual : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (n₀ : ℕ)
    (ω₀ χ : PontryaginDual Eˣ) (s : ℂ)
    (hBaseFE : γ₀ χ ψ s * γ₀Dual χ⁻¹ ψ⁻¹ (1 - s) = 1)
    (hDualScale : γ₀Dual χ⁻¹ (UnitaryDoubling.scaleAddChar ((-1 : Eˣ) : E) ψ) (1 - s) =
      rallisScaleMultiplier n₀ ω₀⁻¹ χ⁻¹ (-1 : Eˣ) (1 - s) * γ₀Dual χ⁻¹ ψ (1 - s))
    (hL : ∀ τ ∈ τs, ∀ η ∈ τ,
      UnitaryDoubling.tateEulerFactor (η * χ) s ≠ 0 ∧
        UnitaryDoubling.tateEulerFactor
          (UnitaryDoubling.conjInvDualChar σ hσ_cont η * χ) s ≠ 0)
    (hL_inv : ∀ τ ∈ τs, ∀ η ∈ τ,
      UnitaryDoubling.tateEulerFactor (η⁻¹ * χ⁻¹) (1 - s) ≠ 0 ∧
        UnitaryDoubling.tateEulerFactor
          ((UnitaryDoubling.conjInvDualChar σ hσ_cont η)⁻¹ * χ⁻¹) (1 - s) ≠ 0) :
    HasSelfDualFunctionalEq
      ((UnitaryDoubling.inducedCentralChar σ hσ_cont τs ω₀ (-1) : ℂ) *
        (χ (-1) : ℂ) ^ UnitaryDoubling.inducedRank τs n₀)
      (fun ψ' s' => UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ' τs γ₀ χ s')
      (fun ψ' s' => UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ'
        (τs.map (List.map Inv.inv)) γ₀Dual χ⁻¹ s') ψ s := by
  unfold HasSelfDualFunctionalEq
  have hfe := UnitaryDoubling.parabolicInducedGamma_mul_inv σ hσ_cont hψ τs γ₀ γ₀Dual χ s
    hBaseFE hL hL_inv
  have hscale := UnitaryDoubling.parabolicInducedGamma_scaleAddChar σ hσ_cont hψ
    (τs.map (List.map Inv.inv)) γ₀Dual n₀ ω₀⁻¹ χ⁻¹ (-1 : Eˣ) (1 - s)
    (by simpa [rallisScaleMultiplier] using hDualScale)
  have hnegPsi : UnitaryDoubling.scaleAddChar ((-1 : Eˣ) : E) ψ = ψ⁻¹ := by
    simp [UnitaryDoubling.scaleAddChar_neg_one_eq_inv]
  have hnormSq : (TauCeti.normalizedAbsoluteValue E ((-1 : Eˣ) : E) : ℝ) ^ 2 = 1 := by
    rw [← NNRat.cast_pow, ← map_pow, Units.val_neg, Units.val_one, neg_one_sq, map_one,
      NNRat.cast_one]
  have hnormNonneg : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue E ((-1 : Eˣ) : E) : ℝ) := by
    positivity
  have hnormNeg : (TauCeti.normalizedAbsoluteValue E ((-1 : Eˣ) : E) : ℝ) = 1 := by
    nlinarith
  have hrankAux : ∀ L : List (List (PontryaginDual Eˣ)),
      UnitaryDoubling.inducedRank (L.map (List.map Inv.inv)) n₀ =
        UnitaryDoubling.inducedRank L n₀ := by
    intro L
    induction L with
    | nil => simp
    | cons τ rest ih => simp [UnitaryDoubling.inducedRank_cons, ih]
  have hrank := hrankAux τs
  have hconjNeg : ∀ η : PontryaginDual Eˣ,
      (η * UnitaryDoubling.conjInvDualChar σ hσ_cont η) (-1 : Eˣ) = 1 := fun η => by
    have hmap : Units.map σ.toMonoidHom (-1 : Eˣ) = (-1 : Eˣ) := by
      ext
      simp
    change η (-1 : Eˣ) * UnitaryDoubling.conjInvDualChar σ hσ_cont η (-1 : Eˣ) = 1
    rw [UnitaryDoubling.conjInvDualChar_apply, hmap, mul_inv_cancel]
  have hcentProd : ∀ (L : List (List (PontryaginDual Eˣ))) (ω : PontryaginDual Eˣ),
      UnitaryDoubling.inducedCentralChar σ hσ_cont L ω (-1 : Eˣ) = ω (-1 : Eˣ) := by
    intro L ω
    induction L with
    | nil => simp
    | cons τ rest ih =>
      rw [UnitaryDoubling.inducedCentralChar_cons]
      have hτ : (List.map (fun η => η * UnitaryDoubling.conjInvDualChar σ hσ_cont η) τ).prod
          (-1 : Eˣ) = 1 := by
        induction τ with
        | nil => simp
        | cons η t ihτ =>
          rw [List.map_cons, List.prod_cons]
          change (η * UnitaryDoubling.conjInvDualChar σ hσ_cont η) (-1 : Eˣ) *
              (List.map (fun η => η * UnitaryDoubling.conjInvDualChar σ hσ_cont η) t).prod
                (-1 : Eˣ) = 1
          rw [hconjNeg η, ihτ, one_mul]
      change (List.map (fun η => η * UnitaryDoubling.conjInvDualChar σ hσ_cont η) τ).prod
          (-1 : Eˣ) * UnitaryDoubling.inducedCentralChar σ hσ_cont rest ω (-1 : Eˣ) = ω (-1 : Eˣ)
      rw [hτ, ih, one_mul]
  rw [hnegPsi, hnormNeg, hrank] at hscale
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at hscale
  rw [hcentProd _ ω₀⁻¹] at hscale
  rw [hcentProd τs ω₀]
  rw [hscale] at hfe
  calc
    UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ (τs.map (List.map Inv.inv))
          γ₀Dual χ⁻¹ (1 - s) *
        UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s
      = ((ω₀ (-1) : ℂ) * (ω₀⁻¹ (-1) : ℂ)) *
          ((χ (-1) : ℂ) ^ UnitaryDoubling.inducedRank τs n₀ *
            (χ⁻¹ (-1) : ℂ) ^ UnitaryDoubling.inducedRank τs n₀) *
          (UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ (τs.map (List.map Inv.inv))
              γ₀Dual χ⁻¹ (1 - s) *
            UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s) := by
          rw [dual_neg_one_sq_cancel, dual_neg_one_pow_cancel, one_mul, one_mul]
    _ = ((ω₀ (-1) : ℂ) * (χ (-1) : ℂ) ^ UnitaryDoubling.inducedRank τs n₀) *
          (UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s *
            (((ω₀⁻¹ (-1) : ℂ) * (χ⁻¹ (-1) : ℂ) ^ UnitaryDoubling.inducedRank τs n₀) *
              UnitaryDoubling.parabolicInducedGamma σ hσ_cont ψ (τs.map (List.map Inv.inv))
                γ₀Dual χ⁻¹ (1 - s))) := by ring
    _ = ((ω₀ (-1) : ℂ) * (χ (-1) : ℂ) ^ UnitaryDoubling.inducedRank τs n₀) := by
          rw [hfe, mul_one]

end ParabolicAndSelfDual

/-! ### Section 2: Unramified Satake $\gamma$-Factors and Deep-Twist Stability -/

section SatakeFactors

/-- Reciprocal unramified Satake Euler factor $\prod_{i=0}^{n-1} (1 - \alpha_i \chi q^{-s})$. -/
@[expose] noncomputable def satakeLInv (q : ℝ) {n : ℕ} (α : Fin n → ℂˣ) (χVal s : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - (α i : ℂ) * χVal * (q : ℂ) ^ (-s))

/-- Unramified Satake $\varepsilon$-factor
$\bigl(\prod_{i=0}^{n-1} (\alpha_i \chi)^{-c_\psi}\bigr) q^{n c_\psi (s - 1/2)}$ attached to
additive character conductor $c_\psi \in \mathbb{Z}$. -/
@[expose] noncomputable def satakeEpsilonFactor (q : ℝ) (cPsi : ℤ) {n : ℕ}
    (α : Fin n → ℂˣ) (χVal s : ℂ) : ℂ :=
  (∏ i : Fin n, ((α i : ℂ) * χVal) ^ (-cPsi)) *
    (q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * (s - 1 / 2))

/-- Unramified hyperspecial Satake $\gamma$-factor combining `satakeEpsilonFactor` and the
reciprocal Euler ratio. Division uses Lean's totalized division; non-polar results guard nonzero
denominators. -/
@[expose] noncomputable def satakeGamma (q : ℝ) (cPsi : ℤ) {n : ℕ} (α : Fin n → ℂˣ)
    (χVal : ℂˣ) (s : ℂ) : ℂ :=
  satakeEpsilonFactor q cPsi α (χVal : ℂ) s * satakeLInv q α (χVal : ℂ) s /
    satakeLInv q (fun i => (α i)⁻¹) ((χVal⁻¹ : ℂˣ) : ℂ) (1 - s)

/-- Weyl-group permutation invariance of `satakeLInv`. -/
theorem satakeLInv_weylInvariant (q : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (α : Fin n → ℂˣ) (χVal s : ℂ) :
    satakeLInv q (weylPermuteParam σ α) χVal s = satakeLInv q α χVal s := by
  unfold satakeLInv
  simp only [weylPermuteParam_apply]
  exact Equiv.prod_comp σ (fun i => 1 - (α i : ℂ) * χVal * (q : ℂ) ^ (-s))

/-- Weyl-orbit invariance of `satakeGamma`. -/
theorem satakeGamma_weylInvariant (q : ℝ) (cPsi : ℤ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (α : Fin n → ℂˣ) (χVal : ℂˣ) (s : ℂ) :
    satakeGamma q cPsi (weylPermuteParam σ α) χVal s = satakeGamma q cPsi α χVal s := by
  have hEps : satakeEpsilonFactor q cPsi (weylPermuteParam σ α) (χVal : ℂ) s =
      satakeEpsilonFactor q cPsi α (χVal : ℂ) s := by
    unfold satakeEpsilonFactor
    simp only [weylPermuteParam_apply]
    rw [Equiv.prod_comp σ (fun i => ((α i : ℂ) * (χVal : ℂ)) ^ (-cPsi))]
  have hInv : (fun i => (weylPermuteParam σ α i)⁻¹) =
      weylPermuteParam σ (fun i => (α i)⁻¹) := rfl
  unfold satakeGamma
  rw [hEps, satakeLInv_weylInvariant, hInv, satakeLInv_weylInvariant]

/-- Unramified twist shift for `satakeGamma`: scaling $\chi_{\mathrm{val}}$ by $q^{-s_0}$
shifts $s \mapsto s + s_0$ in both the Euler ratio and $\varepsilon_{\mathrm{Sat}}$. -/
theorem satakeGamma_twistShift {q : ℝ} (hq : 0 < q) (cPsi : ℤ) {n : ℕ}
    (α : Fin n → ℂˣ) (χVal : ℂˣ) (s₀ s : ℂ) :
    satakeGamma q cPsi α
      (χVal * Units.mk0 ((q : ℂ) ^ (-s₀)) (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hq))))) s =
      satakeGamma q cPsi α χVal (s + s₀) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  let u₀ : ℂˣ := Units.mk0 ((q : ℂ) ^ (-s₀)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hqC))
  have hu₀ : (u₀ : ℂ) = (q : ℂ) ^ (-s₀) := rfl
  have hu₀Inv : ((u₀⁻¹ : ℂˣ) : ℂ) = (q : ℂ) ^ s₀ := by
    rw [Units.val_inv_eq_inv_val, hu₀, ← Complex.cpow_neg]
    congr 1
    ring
  have hNumL : satakeLInv q α ((χVal * u₀ : ℂˣ) : ℂ) s = satakeLInv q α (χVal : ℂ) (s + s₀) := by
    unfold satakeLInv
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Units.val_mul, hu₀]
    have hpow : (q : ℂ) ^ (-s₀) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s + s₀)) := by
      rw [← Complex.cpow_add (-s₀) (-s) hqC]
      congr 1
      ring
    calc
      1 - (α i : ℂ) * ((χVal : ℂ) * (q : ℂ) ^ (-s₀)) * (q : ℂ) ^ (-s)
          = 1 - (α i : ℂ) * (χVal : ℂ) * ((q : ℂ) ^ (-s₀) * (q : ℂ) ^ (-s)) := by ring
      _ = 1 - (α i : ℂ) * (χVal : ℂ) * (q : ℂ) ^ (-(s + s₀)) := by rw [hpow]
  have hDenL : satakeLInv q (fun i => (α i)⁻¹) (((χVal * u₀)⁻¹ : ℂˣ) : ℂ) (1 - s) =
      satakeLInv q (fun i => (α i)⁻¹) ((χVal⁻¹ : ℂˣ) : ℂ) (1 - (s + s₀)) := by
    unfold satakeLInv
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only
    rw [mul_inv, Units.val_mul, hu₀Inv]
    have hpow : (q : ℂ) ^ s₀ * (q : ℂ) ^ (-(1 - s)) = (q : ℂ) ^ (-(1 - (s + s₀))) := by
      rw [← Complex.cpow_add s₀ (-(1 - s)) hqC]
      congr 1
      ring
    calc
      1 - ((α i)⁻¹ : ℂˣ) * ((χVal⁻¹ : ℂˣ) * (q : ℂ) ^ s₀) * (q : ℂ) ^ (-(1 - s))
          = 1 - ((α i)⁻¹ : ℂˣ) * (χVal⁻¹ : ℂˣ) *
              ((q : ℂ) ^ s₀ * (q : ℂ) ^ (-(1 - s))) := by ring
      _ = 1 - ((α i)⁻¹ : ℂˣ) * (χVal⁻¹ : ℂˣ) * (q : ℂ) ^ (-(1 - (s + s₀))) := by rw [hpow]
  have hEps : satakeEpsilonFactor q cPsi α ((χVal * u₀ : ℂˣ) : ℂ) s =
      satakeEpsilonFactor q cPsi α (χVal : ℂ) (s + s₀) := by
    unfold satakeEpsilonFactor
    have hprod : (∏ i : Fin n, ((α i : ℂ) * ((χVal * u₀ : ℂˣ) : ℂ)) ^ (-cPsi)) =
        (∏ i : Fin n, ((α i : ℂ) * (χVal : ℂ)) ^ (-cPsi)) *
          (((q : ℂ) ^ (-s₀)) ^ (-cPsi)) ^ n := by
      have hterm : (∏ i : Fin n, ((α i : ℂ) * ((χVal * u₀ : ℂˣ) : ℂ)) ^ (-cPsi)) =
          ∏ i : Fin n, (((α i : ℂ) * (χVal : ℂ)) ^ (-cPsi) * ((q : ℂ) ^ (-s₀)) ^ (-cPsi)) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [Units.val_mul, hu₀, ← mul_assoc, mul_zpow]
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow1 : (((q : ℂ) ^ (-s₀)) ^ (-cPsi)) ^ n =
        (q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * s₀) := by
      have hz : ((q : ℂ) ^ (-s₀)) ^ (-cPsi) = (q : ℂ) ^ ((cPsi : ℂ) * s₀) := by
        rw [Complex.cpow_def_of_ne_zero hqC, ← Complex.exp_int_mul]
        have hexp : ((-cPsi : ℤ) : ℂ) * (Complex.log (q : ℂ) * (-s₀)) =
            Complex.log (q : ℂ) * ((cPsi : ℂ) * s₀) := by
          push_cast
          ring
        rw [hexp, ← Complex.cpow_def_of_ne_zero hqC]
      rw [hz, ← Complex.cpow_nat_mul]
      congr 1
      ring
    rw [hprod, hpow1, mul_assoc, ← Complex.cpow_add _ _ hqC]
    congr 2
    ring
  unfold satakeGamma
  rw [hNumL, hDenL, hEps]

/-- Non-polar functional equation $\gamma_{\mathrm{Sat}}(s)\,\gamma_{\mathrm{Sat}}^\vee(1 - s) = 1$
with exact cancellation of `satakeEpsilonFactor`. -/
theorem satakeGamma_mul_inv {q : ℝ} (hq : 0 < q) (cPsi : ℤ) {n : ℕ}
    (α : Fin n → ℂˣ) (χVal : ℂˣ) (s : ℂ)
    (hL₁ : satakeLInv q α (χVal : ℂ) s ≠ 0)
    (hL₂ : satakeLInv q (fun i => (α i)⁻¹) ((χVal⁻¹ : ℂˣ) : ℂ) (1 - s) ≠ 0) :
    satakeGamma q cPsi α χVal s *
      satakeGamma q cPsi (fun i => (α i)⁻¹) χVal⁻¹ (1 - s) = 1 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  unfold satakeGamma
  have hsub : 1 - (1 - s) = s := by ring
  have hinvα : (fun i : Fin n => ((α i)⁻¹)⁻¹) = α := funext (fun i => inv_inv (α i))
  rw [hsub, hinvα, inv_inv χVal]
  have hEps : satakeEpsilonFactor q cPsi α (χVal : ℂ) s *
      satakeEpsilonFactor q cPsi (fun i => (α i)⁻¹) ((χVal⁻¹ : ℂˣ) : ℂ) (1 - s) = 1 := by
    unfold satakeEpsilonFactor
    have hprod : (∏ i : Fin n, ((α i : ℂ) * (χVal : ℂ)) ^ (-cPsi)) *
        (∏ i : Fin n, ((((α i)⁻¹ : ℂˣ) : ℂ) * ((χVal⁻¹ : ℂˣ) : ℂ)) ^ (-cPsi)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun i _ => ?_)
      rw [← mul_zpow]
      have hunit : ((α i : ℂ) * (χVal : ℂ)) *
          ((((α i)⁻¹ : ℂˣ) : ℂ) * ((χVal⁻¹ : ℂˣ) : ℂ)) = 1 := by
        simp only [Units.val_inv_eq_inv_val]
        field_simp [(α i).ne_zero, χVal.ne_zero]
      rw [hunit, one_zpow]
    have hqPow : (q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * (s - 1 / 2)) *
        (q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * (1 - s - 1 / 2)) = 1 := by
      rw [← Complex.cpow_add _ _ hqC]
      have hexp : (n : ℂ) * (cPsi : ℂ) * (s - 1 / 2) +
          (n : ℂ) * (cPsi : ℂ) * (1 - s - 1 / 2) = 0 := by ring
      rw [hexp, Complex.cpow_zero]
    calc
      (∏ i : Fin n, ((α i : ℂ) * (χVal : ℂ)) ^ (-cPsi)) *
            (q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * (s - 1 / 2)) *
          ((∏ i : Fin n, ((((α i)⁻¹ : ℂˣ) : ℂ) * ((χVal⁻¹ : ℂˣ) : ℂ)) ^ (-cPsi)) *
            (q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * (1 - s - 1 / 2)))
          = ((∏ i : Fin n, ((α i : ℂ) * (χVal : ℂ)) ^ (-cPsi)) *
              (∏ i : Fin n, ((((α i)⁻¹ : ℂˣ) : ℂ) * ((χVal⁻¹ : ℂˣ) : ℂ)) ^ (-cPsi))) *
            ((q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * (s - 1 / 2)) *
              (q : ℂ) ^ ((n : ℂ) * (cPsi : ℂ) * (1 - s - 1 / 2))) := by ring
      _ = 1 * 1 := by rw [hprod, hqPow]
      _ = 1 := one_mul 1
  field_simp [hL₁, hL₂]
  exact hEps

/-- Identification of `satakeGamma` over any non-archimedean local field $E$ with a product of
unramified local Tate $\gamma$-factors `UnitaryDoubling.tateGammaFactor`. -/
theorem satakeGamma_eq_prod_tateGammaFactor {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {n : ℕ} (η : Fin n → PontryaginDual Eˣ) {χ : PontryaginDual Eˣ}
    (hη : ∀ i, UnitaryDoubling.IsUnramifiedChar (η i))
    (hχ : UnitaryDoubling.IsUnramifiedChar χ)
    (ψ : AddChar E ℂ) (s : ℂ) :
    satakeGamma (Nat.card 𝓀[E] : ℝ) (UnitaryDoubling.addCharCond ψ)
      (fun i => Units.mk0 (UnitaryDoubling.frobEigenval (η i))
        (UnitaryDoubling.frobEigenval_ne_zero (η i)))
      (Units.mk0 (UnitaryDoubling.frobEigenval χ) (UnitaryDoubling.frobEigenval_ne_zero χ)) s =
      ∏ i : Fin n, UnitaryDoubling.tateGammaFactor ψ (η i * χ) s := by
  have hUnrProd : ∀ i, UnitaryDoubling.IsUnramifiedChar (η i * χ) :=
    fun i => UnitaryDoubling.isUnramifiedChar_mul (hη i) hχ
  have hUnrInv : ∀ i, UnitaryDoubling.IsUnramifiedChar (η i * χ)⁻¹ :=
    fun i => UnitaryDoubling.isUnramifiedChar_inv_iff.mpr (hUnrProd i)
  let uχ : ℂˣ := Units.mk0 (UnitaryDoubling.frobEigenval χ)
    (UnitaryDoubling.frobEigenval_ne_zero χ)
  let αη : Fin n → ℂˣ := fun i => Units.mk0 (UnitaryDoubling.frobEigenval (η i))
    (UnitaryDoubling.frobEigenval_ne_zero (η i))
  have hRHS : (∏ i : Fin n, UnitaryDoubling.tateGammaFactor ψ (η i * χ) s) =
      (∏ i : Fin n, UnitaryDoubling.tateEpsilonFactor ψ (η i * χ) s) *
        (∏ i : Fin n, (UnitaryDoubling.tateEulerFactor (η i * χ) s)⁻¹) /
        (∏ i : Fin n, (UnitaryDoubling.tateEulerFactor (η i * χ)⁻¹ (1 - s))⁻¹) := by
    simp only [UnitaryDoubling.tateGammaFactor_def, Finset.prod_div_distrib,
      Finset.prod_mul_distrib]
    simp only [div_eq_mul_inv, Finset.prod_inv_distrib, inv_inv]
    ring
  rw [hRHS]
  unfold satakeGamma
  have hEps : satakeEpsilonFactor (Nat.card 𝓀[E] : ℝ) (UnitaryDoubling.addCharCond ψ)
      αη (uχ : ℂ) s =
      ∏ i : Fin n, UnitaryDoubling.tateEpsilonFactor ψ (η i * χ) s := by
    unfold satakeEpsilonFactor
    have hterm : (∏ i : Fin n, UnitaryDoubling.tateEpsilonFactor ψ (η i * χ) s) =
        ∏ i : Fin n,
          (((αη i : ℂ) * (uχ : ℂ)) ^ (-UnitaryDoubling.addCharCond ψ) *
            ((Nat.card 𝓀[E] : ℂ) ^
              ((UnitaryDoubling.addCharCond ψ : ℂ) * (s - 1 / 2)))) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [UnitaryDoubling.tateEpsilonFactor_of_isUnramified ψ (hUnrProd i),
        UnitaryDoubling.frobEigenval_mul]
      rfl
    rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.cpow_nat_mul]
    congr 2
    ring
  have hNum : satakeLInv (Nat.card 𝓀[E] : ℝ) αη (uχ : ℂ) s =
      ∏ i : Fin n, (UnitaryDoubling.tateEulerFactor (η i * χ) s)⁻¹ := by
    unfold satakeLInv
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [UnitaryDoubling.tateEulerFactor_of_isUnramified (hUnrProd i), inv_inv,
      UnitaryDoubling.frobEigenval_mul]
    rfl
  have hDen : satakeLInv (Nat.card 𝓀[E] : ℝ) (fun i => (αη i)⁻¹) ((uχ⁻¹ : ℂˣ) : ℂ) (1 - s) =
      ∏ i : Fin n, (UnitaryDoubling.tateEulerFactor (η i * χ)⁻¹ (1 - s))⁻¹ := by
    unfold satakeLInv
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [αη, uχ]
    rw [UnitaryDoubling.tateEulerFactor_of_isUnramified (hUnrInv i), inv_inv,
      UnitaryDoubling.frobEigenval_inv, UnitaryDoubling.frobEigenval_mul, mul_inv,
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
      Complex.ofReal_natCast]
  change satakeEpsilonFactor (Nat.card 𝓀[E] : ℝ) (UnitaryDoubling.addCharCond ψ)
      αη (uχ : ℂ) s * satakeLInv (Nat.card 𝓀[E] : ℝ) αη (uχ : ℂ) s /
      satakeLInv (Nat.card 𝓀[E] : ℝ) (fun i => (αη i)⁻¹) ((uχ⁻¹ : ℂˣ) : ℂ) (1 - s) = _
  rw [hEps, hNum, hDen]

end SatakeFactors

section DeepTwistStability

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Ultrametric Conductor Dominance**: if `charConductor ω < charConductor χ`, then the
product character satisfies `charConductor (ω * χ) = charConductor χ`. -/
theorem charConductor_mul_eq_right {ω χ : PontryaginDual Eˣ}
    (hLt : UnitaryDoubling.charConductor ω < UnitaryDoubling.charConductor χ) :
    UnitaryDoubling.charConductor (ω * χ) = UnitaryDoubling.charConductor χ := by
  refine UnitaryDoubling.charConductor_eq_of_spec (fun u hu => ?_) (fun hpos => ?_)
  · have hω : ω u = 1 := UnitaryDoubling.charConductor_spec ω u
      (TauCeti.unitFiltration_antitone (le_of_lt hLt) hu)
    have hχ : χ u = 1 := UnitaryDoubling.charConductor_spec χ u hu
    change ω u * χ u = 1
    rw [hω, hχ, mul_one]
  · obtain ⟨u, hu, hχne⟩ := UnitaryDoubling.exists_unitFiltration_pred_ne_one (χ := χ) hpos
    have hle : UnitaryDoubling.charConductor ω ≤ UnitaryDoubling.charConductor χ - 1 :=
      Nat.le_sub_one_of_lt hLt
    have hω : ω u = 1 := UnitaryDoubling.charConductor_spec ω u
      (TauCeti.unitFiltration_antitone hle hu)
    refine ⟨u, hu, ?_⟩
    change ω u * χ u ≠ 1
    rw [hω, one_mul]
    exact hχne

/-- Rank-$n$ stable deep-twist $\gamma$-factor over a non-archimedean local field $E$:
$1$ for $n = 0$, and $\gamma_E(s, \omega \chi, \psi)\,\gamma_E(s, \chi, \psi)^{n - 1}$ for
$n \ge 1$. -/
@[expose] noncomputable def stableTwistGamma (n : ℕ) (ω : PontryaginDual Eˣ)
    (ψ : AddChar E ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 1
  | m + 1 => UnitaryDoubling.tateGammaFactor ψ (ω * χ) s *
      UnitaryDoubling.tateGammaFactor ψ χ s ^ m

/-- At rank $1$, `stableTwistGamma` reduces to the single Tate $\gamma$-factor
$\gamma_E(s, \omega\chi, \psi)$. -/
@[simp]
theorem stableTwistGamma_one (ω : PontryaginDual Eˣ) (ψ : AddChar E ℂ)
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    stableTwistGamma 1 ω ψ χ s = UnitaryDoubling.tateGammaFactor ψ (ω * χ) s := by
  simp [stableTwistGamma]

/-- For every rank $n \ge 1$, `stableTwistGamma n ω · χ` satisfies `HasAdditiveScaleLaw`. -/
theorem stableTwistGamma_hasAdditiveScaleLaw {n : ℕ} (hn : 1 ≤ n)
    (ω χ : PontryaginDual Eˣ) :
    HasAdditiveScaleLaw (E := E) n ω χ (fun ψ s => stableTwistGamma n ω ψ χ s) := by
  cases n with
  | zero => omega
  | succ m =>
    intro a ψ s hψ
    dsimp only [stableTwistGamma]
    unfold rallisScaleMultiplier
    rw [UnitaryDoubling.tateGammaFactor_scaleAddChar hψ (ω * χ) a s,
      UnitaryDoubling.tateGammaFactor_scaleAddChar hψ χ a s, mul_pow, mul_pow]
    have hpow : (((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ (s - 1 / 2)) *
        (((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ (s - 1 / 2)) ^ m =
        ((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
          (((m + 1 : ℕ) : ℂ) * (s - 1 / 2)) := by
      rw [← pow_succ', ← Complex.cpow_nat_mul]
    have hωχ : ((ω * χ : PontryaginDual Eˣ) a : ℂ) = (ω a : ℂ) * (χ a : ℂ) := by
      change ((ω a * χ a : Circle) : ℂ) = _
      rw [Circle.coe_mul]
    rw [hωχ]
    calc
      (ω a : ℂ) * (χ a : ℂ) * ((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
            (s - 1 / 2) *
          UnitaryDoubling.tateGammaFactor ψ (ω * χ) s *
          ((χ a : ℂ) ^ m *
            (((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ (s - 1 / 2)) ^ m *
            UnitaryDoubling.tateGammaFactor ψ χ s ^ m)
        = (ω a : ℂ) * ((χ a : ℂ) * (χ a : ℂ) ^ m) *
            (((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ (s - 1 / 2) *
              (((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ (s - 1 / 2)) ^ m) *
            (UnitaryDoubling.tateGammaFactor ψ (ω * χ) s *
              UnitaryDoubling.tateGammaFactor ψ χ s ^ m) := by ring
      _ = (ω a : ℂ) * (χ a : ℂ) ^ (m + 1) *
            ((TauCeti.normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
              (((m + 1 : ℕ) : ℂ) * (s - 1 / 2)) *
            (UnitaryDoubling.tateGammaFactor ψ (ω * χ) s *
              UnitaryDoubling.tateGammaFactor ψ χ s ^ m) := by
          rw [← pow_succ', hpow]

/-- Unconditional functional equation for `stableTwistGamma` whenever
`charConductor ω < charConductor χ` (so ramified Euler factors equal $1 \neq 0$). -/
theorem stableTwistGamma_mul_inv (n : ℕ) {ω χ : PontryaginDual Eˣ}
    (hLt : UnitaryDoubling.charConductor ω < UnitaryDoubling.charConductor χ)
    {ψ : AddChar E ℂ} (hψ : UnitaryDoubling.IsSmoothAddChar ψ) (s : ℂ) :
    stableTwistGamma n ω ψ χ s * stableTwistGamma n ω⁻¹ ψ⁻¹ χ⁻¹ (1 - s) = 1 := by
  cases n with
  | zero => simp [stableTwistGamma]
  | succ m =>
    have hChiRam : ¬ UnitaryDoubling.IsUnramifiedChar χ := by
      intro hu
      have h0 := (UnitaryDoubling.charConductor_eq_zero_iff χ).mpr hu
      omega
    have hMulRam : ¬ UnitaryDoubling.IsUnramifiedChar (ω * χ) := by
      intro hu
      have h0 := (UnitaryDoubling.charConductor_eq_zero_iff (ω * χ)).mpr hu
      have heq := charConductor_mul_eq_right hLt
      omega
    have hChiInvRam : ¬ UnitaryDoubling.IsUnramifiedChar χ⁻¹ :=
      fun hu => hChiRam (UnitaryDoubling.isUnramifiedChar_inv_iff.mp hu)
    have hMulInvRam : ¬ UnitaryDoubling.IsUnramifiedChar (ω⁻¹ * χ⁻¹) := by
      rw [← mul_inv]
      exact fun hu => hMulRam (UnitaryDoubling.isUnramifiedChar_inv_iff.mp hu)
    have hFE1 : UnitaryDoubling.tateGammaFactor ψ (ω * χ) s *
        UnitaryDoubling.tateGammaFactor ψ⁻¹ (ω⁻¹ * χ⁻¹) (1 - s) = 1 := by
      rw [← mul_inv]
      refine UnitaryDoubling.tateGammaFactor_mul_inv hψ (ω * χ) s ?_ ?_
      · rw [UnitaryDoubling.tateEulerFactor_of_not_isUnramified hMulRam]; exact one_ne_zero
      · rw [UnitaryDoubling.tateEulerFactor_of_not_isUnramified
          (fun hu => hMulRam (UnitaryDoubling.isUnramifiedChar_inv_iff.mp hu))]
        exact one_ne_zero
    have hFE2 : UnitaryDoubling.tateGammaFactor ψ χ s *
        UnitaryDoubling.tateGammaFactor ψ⁻¹ χ⁻¹ (1 - s) = 1 := by
      refine UnitaryDoubling.tateGammaFactor_mul_inv hψ χ s ?_ ?_
      · rw [UnitaryDoubling.tateEulerFactor_of_not_isUnramified hChiRam]; exact one_ne_zero
      · rw [UnitaryDoubling.tateEulerFactor_of_not_isUnramified hChiInvRam]; exact one_ne_zero
    dsimp only [stableTwistGamma]
    calc
      UnitaryDoubling.tateGammaFactor ψ (ω * χ) s * UnitaryDoubling.tateGammaFactor ψ χ s ^ m *
          (UnitaryDoubling.tateGammaFactor ψ⁻¹ (ω⁻¹ * χ⁻¹) (1 - s) *
            UnitaryDoubling.tateGammaFactor ψ⁻¹ χ⁻¹ (1 - s) ^ m)
        = (UnitaryDoubling.tateGammaFactor ψ (ω * χ) s *
              UnitaryDoubling.tateGammaFactor ψ⁻¹ (ω⁻¹ * χ⁻¹) (1 - s)) *
            (UnitaryDoubling.tateGammaFactor ψ χ s *
              UnitaryDoubling.tateGammaFactor ψ⁻¹ χ⁻¹ (1 - s)) ^ m := by
          rw [mul_pow]
          ring
      _ = 1 * 1 ^ m := by rw [hFE1, hFE2]
      _ = 1 := by simp

/-- Deep-twist stability predicate above conductor threshold $c_\pi \in \mathbb{N}$ relative to
rank $n$ and central character $\omega \in \widehat{E^\times}$. -/
@[expose] def HasDeepTwistStability (n cPi : ℕ) (ω : PontryaginDual Eˣ)
    (γ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) : Prop :=
  ∀ (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (s : ℂ),
    UnitaryDoubling.IsSmoothAddChar ψ → cPi < UnitaryDoubling.charConductor χ →
      γ χ ψ s = stableTwistGamma n ω ψ χ s

/-- The rank-one $U(1)$ doubling factor satisfies `HasDeepTwistStability` at threshold $0$. -/
theorem u1GammaFactor_hasDeepTwistStability (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π : PontryaginDual (UnitaryDoubling.unitaryOneGroup σ)) :
    HasDeepTwistStability (E := E) 1 0 (UnitaryDoubling.u1BaseChange σ hσ hσ_cont π)
      (fun χ ψ s => UnitaryDoubling.u1GammaFactor σ hσ hσ_cont ψ π χ s) := by
  intro χ ψ s _ _
  simp [UnitaryDoubling.u1GammaFactor_def, stableTwistGamma]

/-- Two local families satisfying `HasDeepTwistStability` at common rank $n$ and central
character $\omega$ above thresholds $c_1, c_2$ agree for all $\chi$ with
$\max(c_1, c_2) < f(\chi)$. -/
theorem deepTwistStability_eq {n c₁ c₂ : ℕ} {ω : PontryaginDual Eˣ}
    {γ₁ γ₂ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ}
    (h₁ : HasDeepTwistStability (E := E) n c₁ ω γ₁)
    (h₂ : HasDeepTwistStability (E := E) n c₂ ω γ₂)
    {χ : PontryaginDual Eˣ} (hf : max c₁ c₂ < UnitaryDoubling.charConductor χ)
    {ψ : AddChar E ℂ} (hψ : UnitaryDoubling.IsSmoothAddChar ψ) (s : ℂ) :
    γ₁ χ ψ s = γ₂ χ ψ s := by
  rw [h₁ χ ψ s hψ (lt_of_le_of_lt (le_max_left c₁ c₂) hf),
    h₂ χ ψ s hψ (lt_of_le_of_lt (le_max_right c₁ c₂) hf)]

end DeepTwistStability

/-! ### Section 3: Global Product Cancellation and Global-to-Local Reduction -/

/-- Global automorphic product identity $\prod_{v \in S} \gamma_v = 1$ on a finite place set
$S$. -/
@[expose] def IsGlobalProdOne {Place : Type*} (S : Finset Place) (γ : Place → ℂ) : Prop :=
  (∏ v ∈ S, γ v) = 1

/-- Every factor in a finite product satisfying `IsGlobalProdOne` is nonzero. -/
theorem globalProdOne_ne_zero {Place : Type*} {S : Finset Place} {γ : Place → ℂ}
    (hProd : IsGlobalProdOne S γ) {v : Place} (hv : v ∈ S) : γ v ≠ 0 := by
  unfold IsGlobalProdOne at hProd
  intro hzero
  have hprodZero : (∏ w ∈ S, γ w) = 0 := Finset.prod_eq_zero hv hzero
  rw [hProd] at hprodZero
  exact one_ne_zero hprodZero

/-- Single-place product cancellation: if $\gamma_1, \gamma_2$ both satisfy `IsGlobalProdOne S`
and agree on $S \setminus \{v_0\}$, then $\gamma_1(v_0) = \gamma_2(v_0)$ (nonvanishing away from
$v_0$ follows automatically from `globalProdOne_ne_zero`). -/
theorem globalProdOne_singlePlace_eq {Place : Type*}
    {S : Finset Place} {v₀ : Place} (hv₀ : v₀ ∈ S) {γ₁ γ₂ : Place → ℂ}
    (hProd₁ : IsGlobalProdOne S γ₁) (hProd₂ : IsGlobalProdOne S γ₂)
    (hAuxEq : ∀ v ∈ S, v ≠ v₀ → γ₁ v = γ₂ v) : γ₁ v₀ = γ₂ v₀ := by
  classical
  have hAuxNe : ∀ v ∈ S, v ≠ v₀ → γ₁ v ≠ 0 := fun _ hv _ => globalProdOne_ne_zero hProd₁ hv
  unfold IsGlobalProdOne at hProd₁ hProd₂
  have hsplit₁ : γ₁ v₀ * ∏ v ∈ S.erase v₀, γ₁ v = 1 :=
    (Finset.mul_prod_erase S γ₁ hv₀).trans hProd₁
  have hsplit₂ : γ₂ v₀ * ∏ v ∈ S.erase v₀, γ₂ v = 1 :=
    (Finset.mul_prod_erase S γ₂ hv₀).trans hProd₂
  have heraseEq : (∏ v ∈ S.erase v₀, γ₁ v) = ∏ v ∈ S.erase v₀, γ₂ v :=
    Finset.prod_congr rfl (fun v hv =>
      hAuxEq v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))
  have heraseNe : (∏ v ∈ S.erase v₀, γ₁ v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v hv =>
      hAuxNe v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))
  rw [← heraseEq] at hsplit₂
  exact mul_right_cancel₀ heraseNe (hsplit₁.trans hsplit₂.symm)

/-- Classification of archimedean places as real or complex. -/
inductive ArchimedeanPlaceKind where
  | real
  | complex
  deriving DecidableEq

/-- Canonical archimedean Artin $\Gamma$-factor ratio defined directly via Mathlib's
`Complex.Gammaℝ` and `Complex.Gammaℂ`. -/
@[expose] noncomputable def archArtinGammaRatio (kind : ArchimedeanPlaceKind) (μ s : ℂ) : ℂ :=
  match kind with
  | .real => Complex.Gammaℝ (1 - s - μ) / Complex.Gammaℝ (s + μ)
  | .complex => Complex.Gammaℂ (1 - s - μ) / Complex.Gammaℂ (s + μ)

/-- **Global-to-Local Reduction at a Distinguished Place**: given a globalized cuspidal packet on
a finite place set $S$ with $v_0 \in S$, non-archimedean places `iota : PlaceNA → Place` carrying
non-archimedean local fields `E w`, such that $\gamma_1, \gamma_2$ satisfy `IsGlobalProdOne S`
and every auxiliary place $v \in S \setminus \{v_0\}$ is either archimedean (`archArtinGammaRatio`)
or the image `iota w` of a non-archimedean place in one of three regimes—unramified over `E w`
(matching `satakeGamma` at a smooth reference character via `HasAdditiveScaleLaw`), parabolically
induced satisfying `UnitaryDoubling.IsLapidRallisGamma` with agreeing unitary cores, or deeply
twisted above $\max(c_1, c_2)$ with shared rank and central character satisfying
`HasDeepTwistStability`—it follows that $\gamma_1(v_0) = \gamma_2(v_0)$.

Note: this theorem formalizes the global-to-local reduction step given a globalized packet
satisfying `IsGlobalProdOne`; existence of global cuspidal packets and the global automorphic
functional equation are global hypotheses. -/
theorem globalToLocal_placeReduction {Place PlaceNA : Type*} (iota : PlaceNA → Place)
    {E : PlaceNA → Type*} [∀ w, Field (E w)] [∀ w, ValuativeRel (E w)]
    [∀ w, TopologicalSpace (E w)] [∀ w, IsNonarchimedeanLocalField (E w)]
    {S Sarch : Finset Place} {Sunr Sind Sstab : Finset PlaceNA} {v₀ : Place} (hv₀ : v₀ ∈ S)
    {γ₁ γ₂ : Place → ℂ} {s : ℂ}
    (hCover : ∀ v ∈ S, v ≠ v₀ →
      v ∈ Sarch ∨ ∃ w : PlaceNA, iota w = v ∧ (w ∈ Sunr ∨ w ∈ Sind ∨ w ∈ Sstab))
    (hProd₁ : IsGlobalProdOne S γ₁)
    (hProd₂ : IsGlobalProdOne S γ₂)
    -- Unramified auxiliary places
    {nUnr : PlaceNA → ℕ} {ωUnr χUnr : ∀ w, PontryaginDual (E w)ˣ}
    {ψ₀Unr : ∀ w, AddChar (E w) ℂ}
    (hψ₀Unr : ∀ w ∈ Sunr, UnitaryDoubling.IsSmoothAddChar (ψ₀Unr w))
    {aUnr : ∀ w, (E w)ˣ} {αUnr : ∀ w, Fin (nUnr w) → ℂˣ} {χValUnr : PlaceNA → ℂˣ}
    {γUnr₁ γUnr₂ : ∀ w, AddChar (E w) ℂ → ℂ → ℂ}
    (hScale₁ : ∀ w ∈ Sunr, HasAdditiveScaleLaw (E := E w) (nUnr w) (ωUnr w) (χUnr w) (γUnr₁ w))
    (hScale₂ : ∀ w ∈ Sunr, HasAdditiveScaleLaw (E := E w) (nUnr w) (ωUnr w) (χUnr w) (γUnr₂ w))
    (hRef₁ : ∀ w ∈ Sunr, γUnr₁ w (ψ₀Unr w) s =
      satakeGamma (Nat.card 𝓀[E w] : ℝ) (UnitaryDoubling.addCharCond (ψ₀Unr w))
        (αUnr w) (χValUnr w) s)
    (hRef₂ : ∀ w ∈ Sunr, γUnr₂ w (ψ₀Unr w) s =
      satakeGamma (Nat.card 𝓀[E w] : ℝ) (UnitaryDoubling.addCharCond (ψ₀Unr w))
        (αUnr w) (χValUnr w) s)
    (hUnr₁ : ∀ w ∈ Sunr,
      γ₁ (iota w) = γUnr₁ w (UnitaryDoubling.scaleAddChar (aUnr w : E w) (ψ₀Unr w)) s)
    (hUnr₂ : ∀ w ∈ Sunr,
      γ₂ (iota w) = γUnr₂ w (UnitaryDoubling.scaleAddChar (aUnr w : E w) (ψ₀Unr w)) s)
    -- Archimedean auxiliary places
    {archKind : Place → ArchimedeanPlaceKind} {μArch : Place → ℂ}
    (hArch₁ : ∀ v ∈ Sarch, γ₁ v = archArtinGammaRatio (archKind v) (μArch v) s)
    (hArch₂ : ∀ v ∈ Sarch, γ₂ v = archArtinGammaRatio (archKind v) (μArch v) s)
    -- Parabolically induced auxiliary places (`UnitaryDoubling.IsLapidRallisGamma`)
    {σInd : ∀ w, E w ≃+* E w} {hσCont : ∀ w, Continuous (σInd w)}
    {BaseRep : PlaceNA → Type*}
    {baseRank : ∀ w, BaseRep w → ℕ} {baseCentral : ∀ w, BaseRep w → PontryaginDual (E w)ˣ}
    {baseDual baseConj : ∀ w, BaseRep w → BaseRep w}
    {baseEuler : ∀ w, BaseRep w → PontryaginDual (E w)ˣ → ℂ → ℂ}
    {Γ₁ Γ₂ : ∀ w, List (List (PontryaginDual (E w)ˣ)) → BaseRep w → PontryaginDual (E w)ˣ →
      AddChar (E w) ℂ → ℂ → ℂ}
    (hTen₁ : ∀ w ∈ Sind, UnitaryDoubling.IsLapidRallisGamma (σInd w) (hσCont w)
      (baseRank w) (baseCentral w) (baseDual w) (baseConj w) (baseEuler w) (Γ₁ w))
    (hTen₂ : ∀ w ∈ Sind, UnitaryDoubling.IsLapidRallisGamma (σInd w) (hσCont w)
      (baseRank w) (baseCentral w) (baseDual w) (baseConj w) (baseEuler w) (Γ₂ w))
    (hBaseEq : ∀ w ∈ Sind, ∀ π₀ χ ψ' s', Γ₁ w [] π₀ χ ψ' s' = Γ₂ w [] π₀ χ ψ' s')
    {τsInd : ∀ w, List (List (PontryaginDual (E w)ˣ))}
    {π₀Ind : ∀ w, BaseRep w} {χInd : ∀ w, PontryaginDual (E w)ˣ}
    {ψInd : ∀ w, AddChar (E w) ℂ}
    (hInd₁ : ∀ w ∈ Sind, γ₁ (iota w) = Γ₁ w (τsInd w) (π₀Ind w) (χInd w) (ψInd w) s)
    (hInd₂ : ∀ w ∈ Sind, γ₂ (iota w) = Γ₂ w (τsInd w) (π₀Ind w) (χInd w) (ψInd w) s)
    -- Deeply twisted auxiliary places (`HasDeepTwistStability`)
    {nStab c₁ c₂ : PlaceNA → ℕ} {ωStab : ∀ w, PontryaginDual (E w)ˣ}
    {Δ₁ Δ₂ : ∀ w, PontryaginDual (E w)ˣ → AddChar (E w) ℂ → ℂ → ℂ}
    {χStab : ∀ w, PontryaginDual (E w)ˣ} {ψStab : ∀ w, AddChar (E w) ℂ}
    (hStab₁ : ∀ w ∈ Sstab, HasDeepTwistStability (E := E w) (nStab w) (c₁ w) (ωStab w) (Δ₁ w))
    (hStab₂ : ∀ w ∈ Sstab, HasDeepTwistStability (E := E w) (nStab w) (c₂ w) (ωStab w) (Δ₂ w))
    (hDeepCond : ∀ w ∈ Sstab, max (c₁ w) (c₂ w) < UnitaryDoubling.charConductor (χStab w))
    (hψStab : ∀ w ∈ Sstab, UnitaryDoubling.IsSmoothAddChar (ψStab w))
    (hStabEval₁ : ∀ w ∈ Sstab, γ₁ (iota w) = Δ₁ w (χStab w) (ψStab w) s)
    (hStabEval₂ : ∀ w ∈ Sstab, γ₂ (iota w) = Δ₂ w (χStab w) (ψStab w) s) :
    γ₁ v₀ = γ₂ v₀ := by
  refine globalProdOne_singlePlace_eq hv₀ hProd₁ hProd₂ (fun v hv hne => ?_)
  rcases hCover v hv hne with hA | ⟨w, rfl, hU | hI | hSt⟩
  · rw [hArch₁ v hA, hArch₂ v hA]
  · rw [hUnr₁ w hU, hUnr₂ w hU]
    exact additiveScaleLaw_scale_eq (hScale₁ w hU) (hScale₂ w hU) (hψ₀Unr w hU)
      ((hRef₁ w hU).trans (hRef₂ w hU).symm) (aUnr w)
  · rw [hInd₁ w hI, hInd₂ w hI]
    exact UnitaryDoubling.eq_on_parabolicInduction_of_tenCommandments (hTen₁ w hI) (hTen₂ w hI)
      (hBaseEq w hI) (τsInd w) (π₀Ind w) (χInd w) (ψInd w) s
  · rw [hStabEval₁ w hSt, hStabEval₂ w hSt]
    exact deepTwistStability_eq (hStab₁ w hSt) (hStab₂ w hSt) (hDeepCond w hSt) (hψStab w hSt) s

/-! ### Section 4: Matching with Mok's Local Langlands Base-Change Factors -/

section MokBaseChange

/-- Dichotomy of non-archimedean quadratic extension places $E_v / F_v$: split vs inert. -/
inductive QuadraticPlaceKind where
  | split
  | inert
  deriving DecidableEq

/-- Kudla–Rallis–Mok local parity sign ($1$ when split, $(-1)^n$ when inert). -/
@[expose] def kudlaParitySign (kind : QuadraticPlaceKind) (n : ℕ) : ℂˣ :=
  match kind with | .split => 1 | .inert => (-1) ^ n

/-- At an inert place, `kudlaParitySign` equals $(-1)^n$. -/
@[simp]
theorem kudlaParitySign_inert (n : ℕ) :
    kudlaParitySign QuadraticPlaceKind.inert n = (-1) ^ n := by
  simp [kudlaParitySign]

/-- `kudlaParitySign` is a quadratic sign: its square is $1$ in $\mathbb{C}^\times$. -/
theorem kudlaParitySign_sq (kind : QuadraticPlaceKind) (n : ℕ) :
    kudlaParitySign kind n ^ 2 = 1 := by
  cases kind
  · simp [kudlaParitySign]
  · simp only [kudlaParitySign_inert]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    simp

/-- Temperedness predicate $\|\beta_i\| = 1$ on $\beta : \mathrm{Fin}\, n \to \mathbb{C}^\times$. -/
@[expose] def IsTemperedSatake {n : ℕ} (β : Fin n → ℂˣ) : Prop :=
  ∀ i : Fin n, ‖(β i : ℂ)‖ = 1

/-- Pointwise inversion preserves `IsTemperedSatake`. -/
theorem isTemperedSatake_inv {n : ℕ} {β : Fin n → ℂˣ} (hβ : IsTemperedSatake β) :
    IsTemperedSatake (fun i => (β i)⁻¹) := fun i => by
  rw [Units.val_inv_eq_inv_val, norm_inv, hβ i, inv_one]

/-- Mok's base-change denominator polynomial $\prod_{i=0}^{n-1} (1 - \beta_i q^{-1/2} X)$. -/
@[expose] noncomputable def langlandsBaseChangePoly (q : ℝ) {n : ℕ} (β : Fin n → ℂˣ) :
    Polynomial ℂ :=
  ∏ i : Fin n, (1 - Polynomial.C ((β i : ℂ) * (Real.sqrt q : ℂ)⁻¹) * Polynomial.X)

/-- Mok's base-change numerator polynomial $\prod_{i=0}^{n-1} (1 - \beta_i^{-1} q^{1/2} X)$. -/
@[expose] noncomputable def langlandsDualNumerPoly (q : ℝ) {n : ℕ} (β : Fin n → ℂˣ) :
    Polynomial ℂ :=
  ∏ i : Fin n, (1 - Polynomial.C (((β i)⁻¹ : ℂˣ) * (Real.sqrt q : ℂ)) * Polynomial.X)

/-- `langlandsBaseChangePoly` is a normalized Euler polynomial ($P(0) = 1$). -/
theorem langlandsBaseChangePoly_normalized (q : ℝ) {n : ℕ} (β : Fin n → ℂˣ) :
    IsNormalizedEulerPoly (langlandsBaseChangePoly q β) :=
  isNormalizedEulerPoly_finsetProd Finset.univ _ (fun _ _ => isNormalizedEulerPoly_linearFactor _)

/-- `langlandsDualNumerPoly` is a normalized Euler polynomial ($Q(0) = 1$). -/
theorem langlandsDualNumerPoly_normalized (q : ℝ) {n : ℕ} (β : Fin n → ℂˣ) :
    IsNormalizedEulerPoly (langlandsDualNumerPoly q β) :=
  isNormalizedEulerPoly_finsetProd Finset.univ _ (fun _ _ => isNormalizedEulerPoly_linearFactor _)

/-- Weyl-orbit invariance of `langlandsBaseChangePoly`. -/
theorem langlandsBaseChangePoly_weyl (q : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (β : Fin n → ℂˣ) :
    langlandsBaseChangePoly q (weylPermuteParam σ β) = langlandsBaseChangePoly q β :=
  Equiv.prod_comp σ (fun i => 1 - Polynomial.C ((β i : ℂ) * (Real.sqrt q : ℂ)⁻¹) * Polynomial.X)

/-- Weyl-orbit invariance of `langlandsDualNumerPoly`. -/
theorem langlandsDualNumerPoly_weyl (q : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (β : Fin n → ℂˣ) :
    langlandsDualNumerPoly q (weylPermuteParam σ β) = langlandsDualNumerPoly q β :=
  Equiv.prod_comp σ
    (fun i => 1 - Polynomial.C (((β i)⁻¹ : ℂˣ) * (Real.sqrt q : ℂ)) * Polynomial.X)

/-- Multiplicativity of `langlandsBaseChangePoly` across `Fin.append`. -/
theorem langlandsBaseChangePoly_append (q : ℝ) {n₁ n₂ : ℕ}
    (β₁ : Fin n₁ → ℂˣ) (β₂ : Fin n₂ → ℂˣ) :
    langlandsBaseChangePoly q (Fin.append β₁ β₂) =
      langlandsBaseChangePoly q β₁ * langlandsBaseChangePoly q β₂ := by
  unfold langlandsBaseChangePoly
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl (fun i _ => by simp [Fin.append_left])
  · exact Finset.prod_congr rfl (fun i _ => by simp [Fin.append_right])

/-- Every complex root of `langlandsBaseChangePoly q β` for $q > 1$ and tempered $\beta$
has modulus $\sqrt{q} > 1$. -/
theorem langlandsBaseChangePoly_root_norm {q : ℝ} (hq : 1 < q) {n : ℕ}
    {β : Fin n → ℂˣ} (hTemp : IsTemperedSatake β) {z : ℂ}
    (hRoot : (langlandsBaseChangePoly q β).eval z = 0) :
    ‖z‖ = Real.sqrt q ∧ 1 < ‖z‖ := by
  have hsqrtGt : 1 < Real.sqrt q := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hq
  have hsqrtPos : 0 < Real.sqrt q := lt_trans zero_lt_one hsqrtGt
  unfold langlandsBaseChangePoly at hRoot
  rw [Polynomial.eval_prod] at hRoot
  rcases Finset.prod_eq_zero_iff.mp hRoot with ⟨i, _, hi⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hi
  have hnormOne := congrArg norm ((sub_eq_zero.mp hi).symm)
  rw [norm_mul, norm_mul, hTemp i, one_mul, norm_inv,
    Complex.norm_of_nonneg (le_of_lt hsqrtPos), norm_one] at hnormOne
  have hzNorm : ‖z‖ = Real.sqrt q := by
    have hmul := congrArg (fun r => Real.sqrt q * r) hnormOne
    change Real.sqrt q * ((Real.sqrt q)⁻¹ * ‖z‖) = Real.sqrt q * 1 at hmul
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqrtPos), one_mul, mul_one] at hmul
    exact hmul
  exact ⟨hzNorm, hzNorm.symm ▸ hsqrtGt⟩

/-- Every complex root of `langlandsDualNumerPoly q β` for $q > 1$ and tempered $\beta$
has modulus $(\sqrt{q})^{-1} < 1$. -/
theorem langlandsDualNumerPoly_root_norm {q : ℝ} (hq : 1 < q) {n : ℕ}
    {β : Fin n → ℂˣ} (hTemp : IsTemperedSatake β) {z : ℂ}
    (hRoot : (langlandsDualNumerPoly q β).eval z = 0) :
    ‖z‖ = (Real.sqrt q)⁻¹ ∧ ‖z‖ < 1 := by
  have hsqrtGt : 1 < Real.sqrt q := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hq
  have hsqrtPos : 0 < Real.sqrt q := lt_trans zero_lt_one hsqrtGt
  unfold langlandsDualNumerPoly at hRoot
  rw [Polynomial.eval_prod] at hRoot
  rcases Finset.prod_eq_zero_iff.mp hRoot with ⟨i, _, hi⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hi
  have hnormOne := congrArg norm ((sub_eq_zero.mp hi).symm)
  rw [norm_mul, norm_mul, (isTemperedSatake_inv hTemp) i, one_mul,
    Complex.norm_of_nonneg (le_of_lt hsqrtPos), norm_one] at hnormOne
  have hzNorm : ‖z‖ = (Real.sqrt q)⁻¹ := by
    have hmul := congrArg (fun r => (Real.sqrt q)⁻¹ * r) hnormOne
    change (Real.sqrt q)⁻¹ * (Real.sqrt q * ‖z‖) = (Real.sqrt q)⁻¹ * 1 at hmul
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrtPos), one_mul, mul_one] at hmul
    exact hmul
  exact ⟨hzNorm, hzNorm.symm ▸ inv_lt_one_of_one_lt₀ hsqrtGt⟩

/-- Private helper: explicit Bézout coprimality of $1 - a X$ and $1 - b X$ when $a \neq b$. -/
private theorem linear_coprime {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (1 - Polynomial.C a * Polynomial.X) (1 - Polynomial.C b * Polynomial.X) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hc₀ : -b * (a - b)⁻¹ + a * (a - b)⁻¹ = 1 := by
    calc -b * (a - b)⁻¹ + a * (a - b)⁻¹ = (a - b) * (a - b)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hsub
  have hc₁ : -b * (a - b)⁻¹ * a + a * (a - b)⁻¹ * b = 0 := by ring
  refine ⟨Polynomial.C (-b * (a - b)⁻¹), Polynomial.C (a * (a - b)⁻¹), ?_⟩
  calc
    Polynomial.C (-b * (a - b)⁻¹) * (1 - Polynomial.C a * Polynomial.X) +
        Polynomial.C (a * (a - b)⁻¹) * (1 - Polynomial.C b * Polynomial.X)
      = (Polynomial.C (-b * (a - b)⁻¹) + Polynomial.C (a * (a - b)⁻¹)) -
          (Polynomial.C (-b * (a - b)⁻¹) * Polynomial.C a +
            Polynomial.C (a * (a - b)⁻¹) * Polynomial.C b) * Polynomial.X := by ring
    _ = 1 := by
        rw [← Polynomial.C_add, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add,
          hc₀, hc₁, Polynomial.C_1, Polynomial.C_0, zero_mul, sub_zero]

/-- **Concrete Tempered Coprimality Theorem**: for $q > 1$ and tempered Satake parameters
$\beta_1, \beta_2$, `langlandsBaseChangePoly q β₁` and `langlandsDualNumerPoly q β₂` are
coprime in `Polynomial ℂ`. -/
theorem langlandsBaseChange_isCoprime {q : ℝ} (hq : 1 < q) {n₁ n₂ : ℕ}
    {β₁ : Fin n₁ → ℂˣ} {β₂ : Fin n₂ → ℂˣ}
    (hTemp₁ : IsTemperedSatake β₁) (hTemp₂ : IsTemperedSatake β₂) :
    IsCoprime (langlandsBaseChangePoly q β₁) (langlandsDualNumerPoly q β₂) := by
  have hsqrtGt : 1 < Real.sqrt q := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hq
  have hsqrtPos : 0 < Real.sqrt q := lt_trans zero_lt_one hsqrtGt
  have hinvLt : (Real.sqrt q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrtGt
  unfold langlandsBaseChangePoly langlandsDualNumerPoly
  refine IsCoprime.prod_left (fun i _ => IsCoprime.prod_right (fun j _ => ?_))
  refine linear_coprime (fun hEqCoeff => ?_)
  have hNormEq := congrArg norm hEqCoeff
  rw [norm_mul, norm_mul, hTemp₁ i, (isTemperedSatake_inv hTemp₂) j, one_mul, one_mul, norm_inv,
    Complex.norm_of_nonneg (le_of_lt hsqrtPos)] at hNormEq
  linarith

/-- Root-number unit combining `kudlaParitySign` with the base root unit $\varepsilon_0$. -/
@[expose] def langlandsRootUnit (kind : QuadraticPlaceKind) (n : ℕ) (ε₀ : ℂˣ) : ℂˣ :=
  kudlaParitySign kind n * ε₀

/-- Monomial Langlands base-change $\varepsilon$-factor
$\varepsilon_v(X) = \eta_{E_v/F_v}(n)\, \varepsilon_0\, X^f$. -/
@[expose] noncomputable def langlandsEpsilon (kind : QuadraticPlaceKind) (n : ℕ)
    (ε₀ : ℂˣ) (f : ℤ) (X : ℂ) : ℂ :=
  (langlandsRootUnit kind n ε₀ : ℂ) * X ^ f

/-- Dual product identity for `langlandsEpsilon` under $X \mapsto X^{-1}$ ($X \neq 0$). -/
theorem langlandsEpsilon_dual_mul (kind : QuadraticPlaceKind) (n : ℕ)
    (ε₀ ε₀Dual : ℂˣ) (f : ℤ) {X : ℂ} (hX : X ≠ 0) :
    langlandsEpsilon kind n ε₀Dual f X⁻¹ * langlandsEpsilon kind n ε₀ f X =
      (ε₀Dual : ℂ) * (ε₀ : ℂ) := by
  unfold langlandsEpsilon langlandsRootUnit
  have hKudla : ((kudlaParitySign kind n : ℂ) ^ 2) = 1 := by
    simpa [Units.val_pow_eq_pow_val] using
      congrArg (fun u : ℂˣ => (u : ℂ)) (kudlaParitySign_sq kind n)
  have hXpow : (X⁻¹) ^ f * X ^ f = 1 := by
    rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero f hX)]
  simp only [Units.val_mul]
  calc (kudlaParitySign kind n : ℂ) * (ε₀Dual : ℂ) * (X⁻¹) ^ f *
        ((kudlaParitySign kind n : ℂ) * (ε₀ : ℂ) * X ^ f)
      = ((kudlaParitySign kind n : ℂ) ^ 2) * ((ε₀Dual : ℂ) * (ε₀ : ℂ)) *
          ((X⁻¹) ^ f * X ^ f) := by ring
    _ = (ε₀Dual : ℂ) * (ε₀ : ℂ) := by
        rw [hKudla, hXpow]
        ring

/-- Mok's local Langlands base-change $\gamma$-factor in centered coordinates $X = q^s$. -/
@[expose] noncomputable def langlandsBaseChangeGamma (kind : QuadraticPlaceKind) (q : ℝ)
    {n : ℕ} (β : Fin n → ℂˣ) (ε₀ : ℂˣ) (f : ℤ) (X : ℂ) : ℂ :=
  rationalEulerGamma (langlandsRootUnit kind n ε₀) f
    (langlandsBaseChangePoly q (fun i => (β i)⁻¹)) (langlandsDualNumerPoly q β) X

/-- Weyl-orbit invariance (P1) of `langlandsBaseChangeGamma`. -/
theorem langlandsBaseChangeGamma_weyl (kind : QuadraticPlaceKind) (q : ℝ)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (β : Fin n → ℂˣ) (ε₀ : ℂˣ) (f : ℤ) (X : ℂ) :
    langlandsBaseChangeGamma kind q (weylPermuteParam σ β) ε₀ f X =
      langlandsBaseChangeGamma kind q β ε₀ f X := by
  unfold langlandsBaseChangeGamma
  rw [show (fun i => (weylPermuteParam σ β i)⁻¹) =
      weylPermuteParam σ (fun i => (β i)⁻¹) from rfl,
    langlandsBaseChangePoly_weyl, langlandsDualNumerPoly_weyl]

/-- For tempered $\beta$ and $q > 1$, `langlandsBaseChangeGamma` admits `IsRationalEulerForm`. -/
theorem langlandsBaseChange_rationalEulerForm {q : ℝ} (hq : 1 < q)
    (kind : QuadraticPlaceKind) {n : ℕ} {β : Fin n → ℂˣ}
    (hTemp : IsTemperedSatake β) (ε₀ : ℂˣ) (f : ℤ) :
    IsRationalEulerForm (langlandsRootUnit kind n ε₀) f
      (langlandsBaseChangePoly q (fun i => (β i)⁻¹))
      (langlandsDualNumerPoly q β) (langlandsBaseChangeGamma kind q β ε₀ f) := by
  refine ⟨langlandsBaseChangePoly_normalized q _, langlandsDualNumerPoly_normalized q β,
    langlandsBaseChange_isCoprime hq (isTemperedSatake_inv hTemp) hTemp, fun _ _ _ => rfl⟩

/-- Reciprocal-variable clearing identity relating `langlandsBaseChangePoly` at $X^{-1}$
to `langlandsDualNumerPoly` at $X$ for $X \neq 0$. -/
theorem langlandsDualNumerPoly_inv_eval {q : ℝ} (hq : 1 < q) {n : ℕ}
    (β : Fin n → ℂˣ) {X : ℂ} (hX : X ≠ 0) :
    (langlandsBaseChangePoly q β).eval X⁻¹ =
      ((-1 : ℂ) ^ n * (∏ i : Fin n, (β i : ℂ)) * ((Real.sqrt q : ℂ)⁻¹) ^ n * (X⁻¹) ^ n) *
        (langlandsDualNumerPoly q β).eval X := by
  have hsqrtGt : 1 < Real.sqrt q := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hq
  have hsqrtC : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hsqrtGt))
  unfold langlandsBaseChangePoly langlandsDualNumerPoly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hterm :
      (∏ i : Fin n,
          (1 - Polynomial.C ((β i : ℂ) * (Real.sqrt q : ℂ)⁻¹) * Polynomial.X).eval X⁻¹) =
        ∏ i : Fin n, ((-1 : ℂ) * (β i : ℂ) * (Real.sqrt q : ℂ)⁻¹ * X⁻¹ *
          (1 - Polynomial.C (((β i)⁻¹ : ℂˣ) * (Real.sqrt q : ℂ)) * Polynomial.X).eval X) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hβ : (β i : ℂ) ≠ 0 := (β i).ne_zero
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Units.val_inv_eq_inv_val]
    field_simp [hβ, hsqrtC, hX]
    ring
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp [Finset.prod_const, Finset.card_univ]

/-- **Mok–Lapid–Rallis Local $(L, \varepsilon)$-Matching Theorem**: for tempered $\beta$ at $q > 1$,
any coprime normalized Euler form of `langlandsBaseChangeGamma` matches Mok's invariants. -/
theorem mokDoublingLEpsilonMatching {q : ℝ} (hq : 1 < q)
    (kind : QuadraticPlaceKind) {n : ℕ} {β : Fin n → ℂˣ} (hTemp : IsTemperedSatake β)
    {ε₀ εDoub : ℂˣ} {f fDoub : ℤ} {PDoub QDoub : Polynomial ℂ}
    (hDoubForm : IsRationalEulerForm εDoub fDoub PDoub QDoub
      (langlandsBaseChangeGamma kind q β ε₀ f)) :
    fDoub = f ∧ εDoub = langlandsRootUnit kind n ε₀ ∧
      PDoub = langlandsBaseChangePoly q (fun i => (β i)⁻¹) ∧
      QDoub = langlandsDualNumerPoly q β :=
  rationalEulerGamma_uniqueness hDoubForm
    (langlandsBaseChange_rationalEulerForm hq kind hTemp ε₀ f)

end MokBaseChange

-- Non-vacuity and sharpness sanity checks.
example :
    let β : Fin 2 → ℂˣ := fun i => if i.1 = 0 then 1 else -1
    IsTemperedSatake β ∧
      IsRationalEulerForm (langlandsRootUnit QuadraticPlaceKind.inert 2 1) (-1)
        (langlandsBaseChangePoly 3 (fun i => (β i)⁻¹)) (langlandsDualNumerPoly 3 β)
        (langlandsBaseChangeGamma QuadraticPlaceKind.inert 3 β 1 (-1)) := by
  intro β
  have hTemp : IsTemperedSatake β := fun i => by
    fin_cases i <;> simp [β]
  exact ⟨hTemp, langlandsBaseChange_rationalEulerForm (by norm_num) QuadraticPlaceKind.inert
    hTemp 1 (-1)⟩

example :
    let f : Fin 3 → ℂ := fun v => match v.1 with | 0 => 1 | 1 => 0 | _ => 1
    let g : Fin 3 → ℂ := fun v => match v.1 with | 0 => 2 | 1 => 0 | _ => 1
    (∏ v : Fin 3, f v) = (∏ v : Fin 3, g v) ∧
      (∀ v : Fin 3, v ≠ 0 → f v = g v) ∧ f 0 ≠ g 0 := by
  intro f g
  refine ⟨?_, ?_, by norm_num [f, g]⟩
  · rw [Fin.prod_univ_three, Fin.prod_univ_three]
    norm_num [f, g]
  · intro v hne
    fin_cases v
    · exact False.elim (hne rfl)
    · rfl
    · rfl

-- Joint-hypothesis non-vacuity witness for `globalToLocal_placeReduction` across all four regimes.
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (γ₁ γ₂ : Fin 5 → ℂ),
      IsGlobalProdOne Finset.univ γ₁ ∧
        IsGlobalProdOne Finset.univ γ₂ ∧
        γ₁ 0 = γ₂ 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hσ, hσ_cont, hLR, hval⟩ := UnitaryDoubling.u1BaseParabolicGamma_padic_five_witness
  have hGammaHalf : Complex.Gammaℂ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
    · rw [Complex.cpow_ne_zero_iff]
      left
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hArch : archArtinGammaRatio ArchimedeanPlaceKind.complex 0 (1 / 2 : ℂ) = 1 := by
    simp only [archArtinGammaRatio, sub_zero, add_zero]
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, div_self hGammaHalf]
  let χ₅ := UnitaryDoubling.padicQuadRamChar 5 (by decide)
  let ψ₅ := UnitaryDoubling.padicStdAddChar 5
  have hSmooth₅ : UnitaryDoubling.IsSmoothAddChar ψ₅ :=
    UnitaryDoubling.isSmoothAddChar_padicStdAddChar 5
  have hCond₅ : UnitaryDoubling.charConductor χ₅ = 1 :=
    UnitaryDoubling.charConductor_padicQuadRamChar 5 (by decide)
  have hU1Val : UnitaryDoubling.u1GammaFactor (RingEquiv.refl ℚ_[5]) hσ hσ_cont ψ₅ 1 χ₅
      (1 / 2) = 1 := by
    simpa [UnitaryDoubling.u1BaseParabolicGamma_def] using hval
  have hOneLtCard : (1 : ℝ) < (Nat.card 𝓀[ℚ_[5]] : ℝ) :=
    UnitaryDoubling.one_lt_residueCard_real (F := ℚ_[5])
  have hEulerOneHalfNe :
      UnitaryDoubling.tateEulerFactor (1 : PontryaginDual ℚ_[5]ˣ) (1 / 2) ≠ 0 := by
    rw [UnitaryDoubling.tateEulerFactor_of_isUnramified UnitaryDoubling.isUnramifiedChar_one]
    refine inv_ne_zero (sub_ne_zero.mpr (fun h1 => ?_))
    have hnorm := congrArg norm h1
    rw [UnitaryDoubling.frobEigenval_one, one_mul, norm_one] at hnorm
    have hqPow : ‖(Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-(1 / 2 : ℂ))‖ =
        (Nat.card 𝓀[ℚ_[5]] : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_natCast_cpow_of_pos Nat.card_pos]
      simp
    rw [hqPow] at hnorm
    have hlt : (Nat.card 𝓀[ℚ_[5]] : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hOneLtCard (by norm_num)
    linarith
  have hU1UnrVal : UnitaryDoubling.u1GammaFactor (RingEquiv.refl ℚ_[5]) hσ hσ_cont ψ₅ 1 1
      (1 / 2) = 1 := by
    rw [UnitaryDoubling.u1GammaFactor_def, UnitaryDoubling.u1BaseChange_one, one_mul,
      UnitaryDoubling.tateGammaFactor_def,
      UnitaryDoubling.tateEpsilonFactor_of_isUnramified ψ₅ UnitaryDoubling.isUnramifiedChar_one,
      UnitaryDoubling.addCharCond_padicStdAddChar]
    simp only [UnitaryDoubling.frobEigenval_one, Int.cast_zero, neg_zero, zpow_zero,
      zero_mul, Complex.cpow_zero, mul_one, one_mul, inv_one]
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, div_self hEulerOneHalfNe]
  let αTriv : Fin 1 → ℂˣ := fun _ =>
    Units.mk0 (UnitaryDoubling.frobEigenval (1 : PontryaginDual ℚ_[5]ˣ))
      (UnitaryDoubling.frobEigenval_ne_zero _)
  let χTriv : ℂˣ := Units.mk0 (UnitaryDoubling.frobEigenval (1 : PontryaginDual ℚ_[5]ˣ))
    (UnitaryDoubling.frobEigenval_ne_zero _)
  have hUnrEq : UnitaryDoubling.u1GammaFactor (RingEquiv.refl ℚ_[5]) hσ hσ_cont ψ₅ 1 1 (1 / 2) =
      satakeGamma (Nat.card 𝓀[ℚ_[5]] : ℝ) (UnitaryDoubling.addCharCond ψ₅)
        αTriv χTriv (1 / 2) := by
    have hsat := satakeGamma_eq_prod_tateGammaFactor (E := ℚ_[5]) (n := 1)
      (fun _ => (1 : PontryaginDual ℚ_[5]ˣ))
      (fun _ => UnitaryDoubling.isUnramifiedChar_one)
      UnitaryDoubling.isUnramifiedChar_one ψ₅ (1 / 2)
    simpa [UnitaryDoubling.u1GammaFactor_def, UnitaryDoubling.u1BaseChange_one, αTriv, χTriv]
      using hsat.symm
  let iota : Fin 3 → Fin 5 := fun j => ⟨j.1 + 2, by omega⟩
  let γ : Fin 5 → ℂ := fun _ => 1
  have hProd : IsGlobalProdOne Finset.univ γ := by simp [IsGlobalProdOne, γ]
  refine ⟨γ, γ, hProd, hProd, ?_⟩
  exact globalToLocal_placeReduction (Place := Fin 5) (PlaceNA := Fin 3) iota
    (E := fun _ => ℚ_[5])
    (S := Finset.univ) (Sarch := {1}) (Sunr := {0}) (Sind := {1}) (Sstab := {2})
    (v₀ := 0) (Finset.mem_univ 0)
    (fun v _ hne => by
      fin_cases v
      · exact False.elim (hne rfl)
      · exact Or.inl (Finset.mem_singleton_self 1)
      · exact Or.inr ⟨0, rfl, Or.inl (Finset.mem_singleton_self 0)⟩
      · exact Or.inr ⟨1, rfl, Or.inr (Or.inl (Finset.mem_singleton_self 1))⟩
      · exact Or.inr ⟨2, rfl, Or.inr (Or.inr (Finset.mem_singleton_self 2))⟩)
    hProd hProd
    (nUnr := fun _ => 1)
    (ωUnr := fun _ => UnitaryDoubling.u1BaseChange (RingEquiv.refl ℚ_[5]) hσ hσ_cont 1)
    (χUnr := fun _ => 1)
    (ψ₀Unr := fun _ => ψ₅) (fun _ _ => hSmooth₅)
    (aUnr := fun _ => 1) (αUnr := fun _ => αTriv) (χValUnr := fun _ => χTriv)
    (γUnr₁ := fun _ ψ' s' => UnitaryDoubling.u1GammaFactor (RingEquiv.refl ℚ_[5]) hσ hσ_cont
      ψ' 1 1 s')
    (γUnr₂ := fun _ ψ' s' => UnitaryDoubling.u1GammaFactor (RingEquiv.refl ℚ_[5]) hσ hσ_cont
      ψ' 1 1 s')
    (fun _ _ => u1GammaFactor_hasAdditiveScaleLaw (RingEquiv.refl ℚ_[5]) hσ hσ_cont 1 1)
    (fun _ _ => u1GammaFactor_hasAdditiveScaleLaw (RingEquiv.refl ℚ_[5]) hσ hσ_cont 1 1)
    (fun _ _ => hUnrEq) (fun _ _ => hUnrEq)
    (fun _ _ => by simp only [Units.val_one, UnitaryDoubling.scaleAddChar_one, hU1UnrVal, γ])
    (fun _ _ => by simp only [Units.val_one, UnitaryDoubling.scaleAddChar_one, hU1UnrVal, γ])
    (archKind := fun _ => ArchimedeanPlaceKind.complex) (μArch := fun _ => 0)
    (fun _ _ => hArch.symm) (fun _ _ => hArch.symm)
    (σInd := fun _ => RingEquiv.refl ℚ_[5]) (hσCont := fun _ => continuous_id)
    (BaseRep := fun _ => PontryaginDual (UnitaryDoubling.unitaryOneGroup (RingEquiv.refl ℚ_[5])))
    (baseRank := fun _ _ => 1)
    (baseCentral := fun _ => UnitaryDoubling.u1BaseChange (RingEquiv.refl ℚ_[5]) hσ hσ_cont)
    (baseDual := fun _ => Inv.inv) (baseConj := fun _ => Inv.inv)
    (baseEuler := fun _ π₀ χ s => UnitaryDoubling.tateEulerFactor
      (UnitaryDoubling.u1BaseChange (RingEquiv.refl ℚ_[5]) hσ hσ_cont π₀ * χ) s)
    (Γ₁ := fun _ => UnitaryDoubling.u1BaseParabolicGamma (RingEquiv.refl ℚ_[5]) hσ hσ_cont)
    (Γ₂ := fun _ => UnitaryDoubling.u1BaseParabolicGamma (RingEquiv.refl ℚ_[5]) hσ hσ_cont)
    (fun _ _ => hLR) (fun _ _ => hLR) (fun _ _ _ _ _ _ => rfl)
    (τsInd := fun _ => []) (π₀Ind := fun _ => 1) (χInd := fun _ => χ₅) (ψInd := fun _ => ψ₅)
    (fun _ _ => hval.symm) (fun _ _ => hval.symm)
    (nStab := fun _ => 1) (c₁ := fun _ => 0) (c₂ := fun _ => 0)
    (ωStab := fun _ => UnitaryDoubling.u1BaseChange (RingEquiv.refl ℚ_[5]) hσ hσ_cont 1)
    (Δ₁ := fun _ χ ψ' s' => UnitaryDoubling.u1GammaFactor (RingEquiv.refl ℚ_[5]) hσ hσ_cont
      ψ' 1 χ s')
    (Δ₂ := fun _ χ ψ' s' => UnitaryDoubling.u1GammaFactor (RingEquiv.refl ℚ_[5]) hσ hσ_cont
      ψ' 1 χ s')
    (χStab := fun _ => χ₅) (ψStab := fun _ => ψ₅)
    (fun _ _ => u1GammaFactor_hasDeepTwistStability (RingEquiv.refl ℚ_[5]) hσ hσ_cont 1)
    (fun _ _ => u1GammaFactor_hasDeepTwistStability (RingEquiv.refl ℚ_[5]) hσ hσ_cont 1)
    (fun _ _ => by simp [hCond₅]) (fun _ _ => hSmooth₅)
    (fun _ _ => hU1Val.symm) (fun _ _ => hU1Val.symm)

end PaperLib.RepresentationTheory.ClassicalGroups.RallisTenAxioms

end
