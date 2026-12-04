module

public import PaperLib.NumberTheory.UnitaryShimura.KatzIgusaEvaluation
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.FormalTorusJet
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.WeilThetaSeries
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.FourierJacobiBridge
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.HasseDivisibility

import Mathlib.Tactic.Ring

/-!
# Serre–Tate Formal Torus Expansion and Hasse Divisibility Synthesis

Headline synthesis of ordinary PEL Igusa modular evaluation on the matrix-indexed Serre–Tate formal
torus `SerreTateRing R a b = MvPowerSeries (Fin a × Fin b) R`, Hasse–Schmidt Taylor jet recovery
and the $t$-expansion determination principle, the $q = 1 + T$ Fourier–Jacobi algebra bridge and
positive-definite Hermitian lattice multi-theta rules, Levi-orbit invariance of coefficient content
ideals and Katz–Hida $p^n$-divisibility conservation, and global formal Hasse division with
canonical mod-$p^n$ deformed Hasse lift congruences (H. Hida, *p-Adic Automorphic Forms on Shimura
Varieties*, 2004, Chapters 6–8, N. M. Katz, *p-Adic Properties of Modular Schemes and Modular
Forms*, LNM 350, 1973, and K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*,
2013, Chapters 5–7).

## Main declarations

* `SerreTateKatzRule`, `serreTateKatzEval`, `serreTateRuleOfFrame`, `serreTateIgusaKatzEquiv`,
  `cmOriginKatzRule`, `truncKatzRule`, `serreTateKatzRule_eq_iff_forall_coeff`.
* `fjKatzRule`, `charSeriesKatzRule`, `hermitianThetaKatzRule`, `coordLatticeThetaKatzRule`,
  `charSeriesKatzRule_single_aug_and_notMem_range_C`, `coordLatticeThetaKatzRule_notMem_range_C`.
* `seriesContentIdeal_serreTateKatzEval_act`, `seriesContentIdeal_serreTateKatzEval_eq`,
  `baseChangeSerreTateRule`, `baseChangeSerreTateRule_zmod_pow_eq_zero_iff_dvd`.
* `deformedHasseSerreTateRule`, `hasseIterDivKatzRule`, `hasseDivKatzRule`,
  `canonicalSerreTateHasseLift`, `serreTateKatzEval_canonicalSerreTateHasseLift_zmod_pow_eq_one`.
* `sig21IntegralSerreTateSynthesis`, `sig21ZMod25SerreTateSynthesis`,
  `sig22ZMod9AndIntSerreTateSynthesis`, `supersingularOriginNonInvertibility`,
  `nonPrimitiveTorsionAnnihilationZMod25`, `hyperbolicNonCoerciveShellDivergence`.
-/

@[expose] public section

open UnitaryShimura.OrdinaryIgusaTrivialization
open UnitaryShimura.OrdinaryIgusaTrivialization.BarsottiSlopeSplitting hiding matrixUnitLinearEquiv
open UnitaryShimura.OrdinaryIgusaTrivialization.PelPolarizationDuality
open UnitaryShimura.OrdinaryIgusaTrivialization.IgusaLevelTower
open UnitaryShimura.OrdinaryIgusaTrivialization.PelHodgeLine
open UnitaryShimura.OrdinaryIgusaTrivialization.HasseLocusUnit
open UnitaryShimura.SerreTateCompletion.FormalTorusJet
open UnitaryShimura.SerreTateCompletion.WeilThetaSeries
open UnitaryShimura.SerreTateCompletion.FourierJacobiBridge
open UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm
open UnitaryShimura.SerreTateCompletion.HasseDivisibility

namespace UnitaryShimura.SerreTateCompletion

/-! ### 1. Serre–Tate Formal Torus Evaluation of Katz–Igusa Modular Rules -/

/-- `KatzModularRule` valued in `SerreTateRing R a b` (`\label{def:stc-katz-eval-equiv}`). -/
abbrev SerreTateKatzRule (R Ωp Ωm : Type*) [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
    [AddCommGroup Ωm] [Module R Ωm] (a b : ℕ) (kp km : ℤ) : Type _ :=
  KatzModularRule R Ωp Ωm a b kp km (SerreTateRing R a b)

/-- `R`-linear map bundling `cmOriginEval R a b` (`\label{def:stc-katz-eval-equiv}`). -/
def cmOriginEvalLinearMap (R : Type*) [CommRing R] (a b : ℕ) : SerreTateRing R a b →ₗ[R] R where
  toFun := cmOriginEval R a b
  map_add' F₁ F₂ := map_add (cmOriginEval R a b) F₁ F₂
  map_smul' r F := by
    change MvPowerSeries.constantCoeff (r • F) = r • MvPowerSeries.constantCoeff F
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C, smul_eq_mul]

section SerreTateKatzEvaluation

variable {R Ωp Ωm : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
  [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ} {kp km : ℤ}

/-- Pointwise evaluation of `cmOriginEvalLinearMap`. -/
@[scoped simp] theorem cmOriginEvalLinearMap_apply (F : SerreTateRing R a b) :
    cmOriginEvalLinearMap R a b F = cmOriginEval R a b F := rfl
/-- Direct Serre–Tate formal torus evaluation of `f` at `φ` (`\label{def:stc-katz-eval-equiv}`). -/
def serreTateKatzEval (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) : SerreTateRing R a b := evalKatzAtIgusaFrame f φ
/-- Definitional unfolding of `serreTateKatzEval` (`\label{def:stc-katz-eval-equiv}`). -/
theorem serreTateKatzEval_def (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) : serreTateKatzEval f φ = evalKatzAtIgusaFrame f φ := rfl
/-- Evaluating `0` at `φ` gives `0`. -/
@[scoped simp] theorem serreTateKatzEval_zero (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (0 : SerreTateKatzRule R Ωp Ωm a b kp km) φ = 0 := rfl
/-- Additivity of `serreTateKatzEval`. -/
@[scoped simp] theorem serreTateKatzEval_add (f₁ f₂ : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (f₁ + f₂) φ = serreTateKatzEval f₁ φ + serreTateKatzEval f₂ φ := rfl
/-- Negation compatibility of `serreTateKatzEval`. -/
@[scoped simp] theorem serreTateKatzEval_neg (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) : serreTateKatzEval (-f) φ = -serreTateKatzEval f φ := rfl
/-- Subtraction compatibility of `serreTateKatzEval`. -/
@[scoped simp] theorem serreTateKatzEval_sub (f₁ f₂ : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (f₁ - f₂) φ = serreTateKatzEval f₁ φ - serreTateKatzEval f₂ φ := rfl
/-- Scalar-multiplication compatibility of `serreTateKatzEval`. -/
@[scoped simp] theorem serreTateKatzEval_smul {S₀ : Type*} [Monoid S₀]
    [DistribMulAction S₀ (SerreTateRing R a b)] [SMulCommClass S₀ R (SerreTateRing R a b)] (c : S₀)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (c • f) φ = c • serreTateKatzEval f φ := rfl
/-- Weight-cast invariance of `serreTateKatzEval`. -/
@[scoped simp] theorem serreTateKatzEval_castWeight {k₁p k₂p k₁m k₂m : ℤ} (hkp : k₁p = k₂p)
    (hkm : k₁m = k₂m) (f : SerreTateKatzRule R Ωp Ωm a b k₁p k₁m) (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (castWeight hkp hkm f) φ = serreTateKatzEval f φ := rfl
/-- Unique `SerreTateKatzRule` taking value `F₀` at `φ₀` (`\label{def:stc-katz-eval-equiv}`). -/
def serreTateRuleOfFrame (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (F₀ : SerreTateRing R a b) : SerreTateKatzRule R Ωp Ωm a b kp km :=
  katzRuleOfIgusaFrame kp km φ₀ F₀
/-- Evaluating `serreTateRuleOfFrame kp km φ₀ F₀` at `φ₀` recovers `F₀`. -/
@[scoped simp] theorem serreTateKatzEval_serreTateRuleOfFrame_self (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (F₀ : SerreTateRing R a b) :
    serreTateKatzEval (serreTateRuleOfFrame kp km φ₀ F₀) φ₀ = F₀ :=
  evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self kp km φ₀ F₀
/-- `R`-linear Serre–Tate–Igusa trivialization at `φ₀` (`\label{def:stc-katz-eval-equiv}`). -/
def serreTateIgusaKatzEquiv (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b) :
    SerreTateKatzRule R Ωp Ωm a b kp km ≃ₗ[R] SerreTateRing R a b :=
  igusaKatzEquiv kp km (SerreTateRing R a b) φ₀
/-- Forward application of `serreTateIgusaKatzEquiv` evaluates at `φ₀`. -/
@[scoped simp] theorem serreTateIgusaKatzEquiv_apply (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    serreTateIgusaKatzEquiv kp km φ₀ f = serreTateKatzEval f φ₀ := rfl
/-- Inverse application of `serreTateIgusaKatzEquiv` reconstructs `serreTateRuleOfFrame`. -/
@[scoped simp] theorem serreTateIgusaKatzEquiv_symm_apply (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (F₀ : SerreTateRing R a b) :
    (serreTateIgusaKatzEquiv kp km φ₀).symm F₀ = serreTateRuleOfFrame kp km φ₀ F₀ := rfl
/-- Unit formal torus modular rule `1` in bidegree `(0, 0)` (`\label{def:stc-katz-eval-equiv}`). -/
noncomputable def oneSerreTateRule : SerreTateKatzRule R Ωp Ωm a b 0 0 :=
  oneAlgebraRule (SerreTateRing R a b)
/-- Evaluating `oneSerreTateRule` at any Igusa frame gives `1`. -/
@[scoped simp] theorem serreTateKatzEval_oneSerreTateRule (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (oneSerreTateRule : SerreTateKatzRule R Ωp Ωm a b 0 0) φ = 1 := rfl
/-- Constant-series lift `r ↦ MvPowerSeries.C r` (`\label{def:stc-katz-eval-equiv}`). -/
noncomputable def constSerreTateRule (f₀ : KatzModularRule R Ωp Ωm a b kp km R) :
    SerreTateKatzRule R Ωp Ωm a b kp km :=
  mapKatzModularRule (Algebra.linearMap R (SerreTateRing R a b)) f₀
/-- Evaluating `constSerreTateRule f₀` at `φ` embeds `evalKatzAtIgusaFrame f₀ φ` via `C`. -/
@[scoped simp] theorem serreTateKatzEval_constSerreTateRule
    (f₀ : KatzModularRule R Ωp Ωm a b kp km R) (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (constSerreTateRule f₀) φ =
      MvPowerSeries.C (evalKatzAtIgusaFrame f₀ φ) := rfl
/-- Graded Cauchy product of formal torus modular rules (`\label{def:stc-katz-eval-equiv}`). -/
noncomputable def mulSerreTateRule {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : SerreTateKatzRule R Ωp Ωm a b k₁p k₁m) (f₂ : SerreTateKatzRule R Ωp Ωm a b k₂p k₂m) :
    SerreTateKatzRule R Ωp Ωm a b (k₁p + k₂p) (k₁m + k₂m) := mulAlgebraRule f₁ f₂
/-- Evaluating `mulSerreTateRule f₁ f₂` at `φ` multiplies their evaluations. -/
@[scoped simp] theorem serreTateKatzEval_mulSerreTateRule {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : SerreTateKatzRule R Ωp Ωm a b k₁p k₁m) (f₂ : SerreTateKatzRule R Ωp Ωm a b k₂p k₂m)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (mulSerreTateRule f₁ f₂) φ =
      serreTateKatzEval f₁ φ * serreTateKatzEval f₂ φ := rfl
/-- Natural-number power of a formal torus modular rule (`\label{def:stc-katz-eval-equiv}`). -/
noncomputable def powSerreTateRule (m : ℕ) (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    SerreTateKatzRule R Ωp Ωm a b (m • kp) (m • km) := powAlgebraRule m f
/-- Evaluating `powSerreTateRule m f` at `φ` computes `(serreTateKatzEval f φ) ^ m`. -/
@[scoped simp] theorem serreTateKatzEval_powSerreTateRule (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (powSerreTateRule m f) φ = (serreTateKatzEval f φ) ^ m := rfl
/-- CM-origin specialization of `f` (`\label{def:stc-katz-eval-equiv}`). -/
def cmOriginKatzRule (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    KatzModularRule R Ωp Ωm a b kp km R := mapKatzModularRule (cmOriginEvalLinearMap R a b) f
/-- Evaluating `cmOriginKatzRule f` at `φ` computes `cmOriginEval R a b (serreTateKatzEval f φ)`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_cmOriginKatzRule
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (cmOriginKatzRule f) φ = cmOriginEval R a b (serreTateKatzEval f φ) := rfl
/-- Hasse–Schmidt differential pushforward (`\label{def:stc-katz-eval-equiv}`). -/
noncomputable def hasseDerivKatzRule (ν : (Fin a × Fin b) →₀ ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) : SerreTateKatzRule R Ωp Ωm a b kp km :=
  mapKatzModularRule (serreTateHasseDeriv R a b ν) f
/-- Evaluating `hasseDerivKatzRule ν f` at `φ` applies `serreTateHasseDeriv R a b ν`. -/
@[scoped simp] theorem serreTateKatzEval_hasseDerivKatzRule (ν : (Fin a × Fin b) →₀ ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (hasseDerivKatzRule ν f) φ =
      serreTateHasseDeriv R a b ν (serreTateKatzEval f φ) := rfl
/-- Order-`N` polynomial jet truncation pushforward (`\label{def:stc-katz-eval-equiv}`). -/
noncomputable def truncKatzRule (N : ℕ) (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    KatzModularRule R Ωp Ωm a b kp km (MvPolynomial (Fin a × Fin b) R) :=
  mapKatzModularRule (serreTateTrunc R a b N) f
/-- Evaluating `truncKatzRule N f` at `φ` computes `serreTateTrunc R a b N`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_truncKatzRule (N : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (truncKatzRule N f) φ = serreTateTrunc R a b N (serreTateKatzEval f φ) :=
  rfl
/-- `ν`-th origin Taylor functional pushforward (`\label{def:stc-katz-eval-equiv}`). -/
noncomputable def taylorCoeffKatzRule (ν : (Fin a × Fin b) →₀ ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) : KatzModularRule R Ωp Ωm a b kp km R :=
  mapKatzModularRule (taylorAtOriginLinearMap R a b ν) f
/-- Evaluating `taylorCoeffKatzRule ν f` at `φ` extracts `taylorCoeffAtOrigin ν`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_taylorCoeffKatzRule (ν : (Fin a × Fin b) →₀ ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (taylorCoeffKatzRule ν f) φ =
      taylorCoeffAtOrigin ν (serreTateKatzEval f φ) := rfl
/-- `PelLeviGroup` equivariance of `serreTateKatzEval` (`\label{thm:stc-levi-jet-equivariance}`). -/
theorem serreTateKatzEval_act (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) :
    serreTateKatzEval f (act φ g) = (bidegreeDetChar kp km g.1 g.2 : Rˣ) • serreTateKatzEval f φ :=
  evalKatzAtIgusaFrame_act f φ g
/-- Transition-cocycle formula for `serreTateKatzEval` (`\label{thm:stc-levi-jet-equivariance}`). -/
theorem serreTateKatzEval_eq_transitionLevi_smul (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval f φ =
      (bidegreeDetChar kp km (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2 : Rˣ) •
        serreTateKatzEval f φ₀ := evalKatzAtIgusaFrame_eq_transitionLevi_smul f φ₀ φ
/-- Coframe-transition formula via `frameTransitionMatrix`
(`\label{thm:stc-levi-jet-equivariance}`). -/
theorem serreTateKatzEval_eq_coframeTransition_smul (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval f φ =
      (bidegreeDetChar kp km (frameTransitionMatrix φ₀.trivPlus.symm φ.trivPlus.symm)⁻¹
        (frameTransitionMatrix φ₀.trivMinus.symm φ.trivMinus.symm)⁻¹ : Rˣ) •
        serreTateKatzEval f φ₀ := by
  obtain ⟨hp, hm⟩ := frameTransitionMatrix_cotangentPair φ₀ φ
  rw [hp, hm, inv_inv, inv_inv]
  exact serreTateKatzEval_eq_transitionLevi_smul f φ₀ φ
/-- `PelLeviGroup` equivariance of `coeff ν` (`\label{thm:stc-levi-jet-equivariance}`). -/
theorem coeff_serreTateKatzEval_act (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) (ν : (Fin a × Fin b) →₀ ℕ) :
    MvPowerSeries.coeff ν (serreTateKatzEval f (act φ g)) =
      (bidegreeDetChar kp km g.1 g.2 : R) * MvPowerSeries.coeff ν (serreTateKatzEval f φ) := by
  rw [serreTateKatzEval_act, Units.smul_def, MvPowerSeries.coeff_smul]
/-- `PelLeviGroup` equivariance of `taylorCoeffAtOrigin`
(`\label{thm:stc-levi-jet-equivariance}`). -/
theorem taylorCoeffAtOrigin_serreTateKatzEval_act (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) (ν : (Fin a × Fin b) →₀ ℕ) :
    taylorCoeffAtOrigin ν (serreTateKatzEval f (act φ g)) =
      (bidegreeDetChar kp km g.1 g.2 : R) * taylorCoeffAtOrigin ν (serreTateKatzEval f φ) := by
  rw [taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_eq_coeff, coeff_serreTateKatzEval_act]
/-- `PelLeviGroup` equivariance of `serreTateTrunc` (`\label{thm:stc-levi-jet-equivariance}`). -/
theorem serreTateTrunc_serreTateKatzEval_act (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) (N : ℕ) :
    serreTateTrunc R a b N (serreTateKatzEval f (act φ g)) =
      (bidegreeDetChar kp km g.1 g.2 : Rˣ) • serreTateTrunc R a b N (serreTateKatzEval f φ) := by
  rw [serreTateKatzEval_act, Units.smul_def, Units.smul_def, map_smul]
/-- `PelLeviGroup` equivariance of `cmOriginEval` (`\label{thm:stc-levi-jet-equivariance}`). -/
theorem cmOriginEval_serreTateKatzEval_act (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) :
    cmOriginEval R a b (serreTateKatzEval f (act φ g)) =
      (bidegreeDetChar kp km g.1 g.2 : R) * cmOriginEval R a b (serreTateKatzEval f φ) := by
  rw [cmOriginEval_eq_coeff_zero, cmOriginEval_eq_coeff_zero, coeff_serreTateKatzEval_act]
/-- Levi-orbit stability of `cmAugIdeal R a b` (`\label{thm:stc-levi-jet-equivariance}`). -/
theorem mem_cmAugIdeal_serreTateKatzEval_act_iff (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) :
    serreTateKatzEval f (act φ g) ∈ cmAugIdeal R a b ↔
      serreTateKatzEval f φ ∈ cmAugIdeal R a b := by
  rw [mem_cmAugIdeal_iff_cmOriginEval, mem_cmAugIdeal_iff_cmOriginEval,
    cmOriginEval_serreTateKatzEval_act]
  exact (bidegreeDetChar kp km g.1 g.2).isUnit.mul_right_eq_zero
/-- Global frame invariance of `cmAugIdeal R a b` (`\label{thm:stc-levi-jet-equivariance}`). -/
theorem mem_cmAugIdeal_serreTateKatzEval_iff (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ₁ φ₂ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval f φ₁ ∈ cmAugIdeal R a b ↔ serreTateKatzEval f φ₂ ∈ cmAugIdeal R a b := by
  conv_lhs => rw [← act_transitionLevi φ₂ φ₁]
  exact mem_cmAugIdeal_serreTateKatzEval_act_iff f φ₂ (transitionLevi φ₂ φ₁)
/-- Splitting `cmOriginKatzRule (constSerreTateRule f₀) = f₀`
(`\label{thm:stc-levi-jet-equivariance}`). -/
@[scoped simp] theorem cmOriginKatzRule_constSerreTateRule
    (f₀ : KatzModularRule R Ωp Ωm a b kp km R) :
    cmOriginKatzRule (constSerreTateRule f₀) = f₀ :=
  katzModularRule_ext_igusaFrame fun φ ↦ by
    rw [evalKatzAtIgusaFrame_cmOriginKatzRule, serreTateKatzEval_constSerreTateRule, cmOriginEval_C]
/-- **Serre–Tate $t$-Expansion Determination Principle** from a single base frame `φ₀`
(`\label{thm:stc-t-expansion-determination}`). -/
theorem serreTateKatzRule_eq_iff_forall_coeff (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (f₁ f₂ : SerreTateKatzRule R Ωp Ωm a b kp km) :
    (∀ φ : PelIgusaFrame R Ωp Ωm a b, serreTateKatzEval f₁ φ = serreTateKatzEval f₂ φ) ↔
      ∀ ν : (Fin a × Fin b) →₀ ℕ,
        MvPowerSeries.coeff ν (serreTateKatzEval f₁ φ₀) =
          MvPowerSeries.coeff ν (serreTateKatzEval f₂ φ₀) := by
  refine ⟨fun h ν ↦ by rw [h φ₀], fun h φ ↦ ?_⟩
  rw [serreTateKatzEval_eq_transitionLevi_smul f₁ φ₀ φ,
    serreTateKatzEval_eq_transitionLevi_smul f₂ φ₀ φ, MvPowerSeries.ext h]
/-- Rule-equality form of $t$-expansion (`\label{thm:stc-t-expansion-determination}`). -/
theorem serreTateKatzRule_ext_coeff_at_frame (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    {f₁ f₂ : SerreTateKatzRule R Ωp Ωm a b kp km} :
    f₁ = f₂ ↔ ∀ ν : (Fin a × Fin b) →₀ ℕ,
      MvPowerSeries.coeff ν (serreTateKatzEval f₁ φ₀) =
        MvPowerSeries.coeff ν (serreTateKatzEval f₂ φ₀) := by
  rw [← serreTateKatzRule_eq_iff_forall_coeff φ₀ f₁ f₂]
  exact ⟨fun h φ ↦ h ▸ rfl, fun h ↦ katzModularRule_ext_igusaFrame h⟩
/-- Origin-jet form of $t$-expansion determination (`\label{thm:stc-t-expansion-determination}`). -/
theorem serreTateKatzRule_eq_iff_forall_taylorCoeffAtOrigin (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    {f₁ f₂ : SerreTateKatzRule R Ωp Ωm a b kp km} :
    f₁ = f₂ ↔ ∀ ν : (Fin a × Fin b) →₀ ℕ,
      taylorCoeffAtOrigin ν (serreTateKatzEval f₁ φ₀) =
        taylorCoeffAtOrigin ν (serreTateKatzEval f₂ φ₀) := by
  rw [serreTateKatzRule_ext_coeff_at_frame φ₀, ← MvPowerSeries.ext_iff, ext_taylorCoeffAtOrigin]
/-- Truncation form of $t$-expansion determination (`\label{thm:stc-t-expansion-determination}`). -/
theorem serreTateKatzRule_eq_iff_forall_serreTateTrunc (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    {f₁ f₂ : SerreTateKatzRule R Ωp Ωm a b kp km} :
    f₁ = f₂ ↔ ∀ N : ℕ,
      serreTateTrunc R a b N (serreTateKatzEval f₁ φ₀) =
        serreTateTrunc R a b N (serreTateKatzEval f₂ φ₀) := by
  rw [serreTateKatzRule_ext_coeff_at_frame φ₀, ← MvPowerSeries.ext_iff, ext_serreTateTrunc]

end SerreTateKatzEvaluation

/-! ### 2. Fourier–Jacobi Expansion Bridge and Non-Constant Multi-Theta Rules -/

/-- `R`-linear map underlying `fjToSerreTateAlgHom` (`\label{def:stc-fj-char-theta-rules}`). -/
noncomputable def fjToSerreTateLinearMap (R : Type*) [CommRing R] (a b : ℕ) :
    MvPolynomial (Fin a × Fin b) R →ₗ[R] SerreTateRing R a b :=
  (fjToSerreTateAlgHom (Fin a × Fin b) R).toLinearMap

section FourierJacobiAndMultiTheta

variable {R Ωp Ωm : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
  [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ} {kp km : ℤ}

/-- Pointwise evaluation of `fjToSerreTateLinearMap`. -/
@[scoped simp] theorem fjToSerreTateLinearMap_apply (P : MvPolynomial (Fin a × Fin b) R) :
    fjToSerreTateLinearMap R a b P = fjToSerreTateAlgHom (Fin a × Fin b) R P := rfl
/-- Pushforward of a Fourier–Jacobi polynomial rule (`\label{def:stc-fj-char-theta-rules}`). -/
noncomputable def fjKatzRule
    (P : KatzModularRule R Ωp Ωm a b kp km (MvPolynomial (Fin a × Fin b) R)) :
    SerreTateKatzRule R Ωp Ωm a b kp km := mapKatzModularRule (fjToSerreTateLinearMap R a b) P
/-- Evaluating `fjKatzRule P` at `φ` applies `fjToSerreTateAlgHom` to `evalKatzAtIgusaFrame P φ`. -/
@[scoped simp] theorem serreTateKatzEval_fjKatzRule
    (P : KatzModularRule R Ωp Ωm a b kp km (MvPolynomial (Fin a × Fin b) R))
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (fjKatzRule P) φ =
      fjToSerreTateAlgHom (Fin a × Fin b) R (evalKatzAtIgusaFrame P φ) := rfl
/-- Torus character rule via `serreTateCharSeries` (`\label{def:stc-fj-char-theta-rules}`). -/
noncomputable def charSeriesKatzRule (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (β : (Fin a × Fin b) →₀ ℕ) : SerreTateKatzRule R Ωp Ωm a b kp km :=
  serreTateRuleOfFrame kp km φ₀ (serreTateCharSeries (Fin a × Fin b) R β)
/-- Evaluating `charSeriesKatzRule kp km φ₀ β` at `φ₀` recovers `serreTateCharSeries`. -/
@[scoped simp] theorem serreTateKatzEval_charSeriesKatzRule_self (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (β : (Fin a × Fin b) →₀ ℕ) :
    serreTateKatzEval (charSeriesKatzRule kp km φ₀ β) φ₀ =
      serreTateCharSeries (Fin a × Fin b) R β :=
  serreTateKatzEval_serreTateRuleOfFrame_self kp km φ₀ _
/-- Equality `serreTateCharSeries = torusCharSeries` (`\label{def:stc-fj-char-theta-rules}`). -/
theorem serreTateCharSeries_eq_torusCharSeries (β : (Fin a × Fin b) →₀ ℕ) :
    serreTateCharSeries (Fin a × Fin b) R β = torusCharSeries R a b β := by
  rw [serreTateCharSeries_def, fjToSerreTateAlgHom_apply, torusCharSeries_def]
/-- Coercive Hermitian multi-theta rule at `φ₀` (`\label{def:stc-fj-char-theta-rules}`). -/
noncomputable def hermitianThetaKatzRule {r : ℕ} (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ)) (hE : IsCoerciveMultiExponent E)
    (N : ℕ) (ψ : (Fin r → ZMod N) → R) : SerreTateKatzRule R Ωp Ωm a b kp km :=
  serreTateRuleOfFrame kp km φ₀ (hermitianMultiTheta E hE N ψ)
/-- Evaluating `hermitianThetaKatzRule` at `φ₀` recovers `hermitianMultiTheta E hE N ψ`. -/
@[scoped simp] theorem serreTateKatzEval_hermitianThetaKatzRule_self {r : ℕ} (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ))
    (hE : IsCoerciveMultiExponent E) (N : ℕ) (ψ : (Fin r → ZMod N) → R) :
    serreTateKatzEval (hermitianThetaKatzRule kp km φ₀ E hE N ψ) φ₀ =
      hermitianMultiTheta E hE N ψ := serreTateKatzEval_serreTateRuleOfFrame_self kp km φ₀ _
/-- Single-coordinate embedding of a lattice norm `Q` (`\label{def:stc-fj-char-theta-rules}`). -/
noncomputable def singleCoordMultiExponent {a b r : ℕ} (ij : Fin a × Fin b)
    (Q : (Fin r → ℤ) → ℕ) (v : Fin r → ℤ) : (Fin a × Fin b) →₀ ℕ := Finsupp.single ij (Q v)
/-- Definitional unfolding of `singleCoordMultiExponent`. -/
@[scoped simp] theorem singleCoordMultiExponent_apply {a b r : ℕ} (ij : Fin a × Fin b)
    (Q : (Fin r → ℤ) → ℕ) (v : Fin r → ℤ) :
    singleCoordMultiExponent ij Q v = Finsupp.single ij (Q v) := rfl
/-- Coercivity of `singleCoordMultiExponent ij Q` (`\label{def:stc-fj-char-theta-rules}`). -/
theorem isCoerciveMultiExponent_singleCoord {a b r : ℕ} (ij : Fin a × Fin b)
    {Q : (Fin r → ℤ) → ℕ} (hQ : IsCoerciveLatticeNorm Q) :
    IsCoerciveMultiExponent (singleCoordMultiExponent ij Q) := by
  rw [isCoerciveMultiExponent_def]
  refine ⟨by rw [singleCoordMultiExponent_apply, hQ.map_zero, Finsupp.single_zero],
    fun v ↦ by rw [singleCoordMultiExponent_apply, singleCoordMultiExponent_apply, hQ.map_neg],
    fun v k ↦ ?_⟩
  rw [totalMultiEnergy_def, singleCoordMultiExponent_apply, Finsupp.sum_single_index rfl]
  exact hQ.natAbs_sq_le v k
/-- Coercive lattice theta rule along coordinate `ij` (`\label{def:stc-fj-char-theta-rules}`). -/
noncomputable def coordLatticeThetaKatzRule {r : ℕ} (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (ij : Fin a × Fin b) (Q : (Fin r → ℤ) → ℕ) (hQ : IsCoerciveLatticeNorm Q) (N : ℕ)
    (ψ : (Fin r → ZMod N) → R) : SerreTateKatzRule R Ωp Ωm a b kp km :=
  hermitianThetaKatzRule kp km φ₀ (singleCoordMultiExponent ij Q)
    (isCoerciveMultiExponent_singleCoord ij hQ) N ψ
/-- Evaluating `coordLatticeThetaKatzRule` at `φ₀` unfolds to `hermitianMultiTheta`. -/
@[scoped simp] theorem serreTateKatzEval_coordLatticeThetaKatzRule_self {r : ℕ} (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ij : Fin a × Fin b) (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (N : ℕ) (ψ : (Fin r → ZMod N) → R) :
    serreTateKatzEval (coordLatticeThetaKatzRule kp km φ₀ ij Q hQ N ψ) φ₀ =
      hermitianMultiTheta (singleCoordMultiExponent ij Q)
        (isCoerciveMultiExponent_singleCoord ij hQ) N ψ :=
  serreTateKatzEval_hermitianThetaKatzRule_self kp km φ₀ _ _ N ψ
/-- Characteristic-free injectivity of `fjKatzRule` (`\label{thm:stc-char-series-nonconstant}`). -/
theorem fjKatzRule_injective :
    Function.Injective
      (fjKatzRule : KatzModularRule R Ωp Ωm a b kp km (MvPolynomial (Fin a × Fin b) R) →
        SerreTateKatzRule R Ωp Ωm a b kp km) := fun _ _ h ↦
  katzModularRule_ext_igusaFrame fun φ ↦ fjToSerreTateAlgHom_injective (Fin a × Fin b) R
    (by simpa only [serreTateKatzEval_fjKatzRule] using congrArg (fun f ↦ serreTateKatzEval f φ) h)
/-- Graded product compatibility of `fjKatzRule` (`\label{thm:stc-char-series-nonconstant}`). -/
theorem fjKatzRule_mulAlgebraRule {k₁p k₁m k₂p k₂m : ℤ}
    (P₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m (MvPolynomial (Fin a × Fin b) R))
    (P₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m (MvPolynomial (Fin a × Fin b) R)) :
    fjKatzRule (mulAlgebraRule P₁ P₂) = mulSerreTateRule (fjKatzRule P₁) (fjKatzRule P₂) :=
  katzModularRule_ext_igusaFrame fun φ ↦ by
    change fjToSerreTateAlgHom (Fin a × Fin b) R
        (evalKatzAtIgusaFrame P₁ φ * evalKatzAtIgusaFrame P₂ φ) =
      serreTateKatzEval (fjKatzRule P₁) φ * serreTateKatzEval (fjKatzRule P₂) φ
    rw [map_mul, serreTateKatzEval_fjKatzRule, serreTateKatzEval_fjKatzRule]
/-- Hasse–Schmidt intertwining on `fjKatzRule` (`\label{thm:stc-char-series-nonconstant}`). -/
theorem hasseDerivKatzRule_fjKatzRule (ν : (Fin a × Fin b) →₀ ℕ)
    (P : KatzModularRule R Ωp Ωm a b kp km (MvPolynomial (Fin a × Fin b) R)) :
    hasseDerivKatzRule ν (fjKatzRule P) =
      fjKatzRule (mapKatzModularRule (MvPolynomial.hasseDeriv ν) P) :=
  katzModularRule_ext_igusaFrame fun φ ↦ by
    change serreTateHasseDeriv R a b ν (serreTateKatzEval (fjKatzRule P) φ) =
      fjToSerreTateAlgHom (Fin a × Fin b) R (MvPolynomial.hasseDeriv ν (evalKatzAtIgusaFrame P φ))
    rw [serreTateHasseDeriv_def, serreTateKatzEval_fjKatzRule, hasseDeriv_fjToSerreTateAlgHom]
/-- Normalization `charSeriesKatzRule 0 0 φ₀ 0 = oneSerreTateRule`
(`\label{thm:stc-char-series-nonconstant}`). -/
@[scoped simp] theorem charSeriesKatzRule_zero (φ₀ : PelIgusaFrame R Ωp Ωm a b) :
    charSeriesKatzRule 0 0 φ₀ 0 = oneSerreTateRule := by
  apply (serreTateIgusaKatzEquiv 0 0 φ₀).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_charSeriesKatzRule_self, serreTateCharSeries_zero,
    serreTateKatzEval_oneSerreTateRule]
/-- Character-addition law for `charSeriesKatzRule` (`\label{thm:stc-char-series-nonconstant}`). -/
theorem charSeriesKatzRule_add {k₁p k₁m k₂p k₂m : ℤ} (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (β₁ β₂ : (Fin a × Fin b) →₀ ℕ) :
    charSeriesKatzRule (k₁p + k₂p) (k₁m + k₂m) φ₀ (β₁ + β₂) =
      mulSerreTateRule (charSeriesKatzRule k₁p k₁m φ₀ β₁) (charSeriesKatzRule k₂p k₂m φ₀ β₂) := by
  apply (serreTateIgusaKatzEquiv (k₁p + k₂p) (k₁m + k₂m) φ₀).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_charSeriesKatzRule_self, serreTateKatzEval_mulSerreTateRule,
    serreTateKatzEval_charSeriesKatzRule_self, serreTateKatzEval_charSeriesKatzRule_self,
    serreTateCharSeries_add]
/-- Binomial expansion of `charSeriesKatzRule` (`\label{thm:stc-char-series-nonconstant}`). -/
theorem coeff_serreTateKatzEval_charSeriesKatzRule (kp km : ℤ)
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) (β ν : (Fin a × Fin b) →₀ ℕ) :
    MvPowerSeries.coeff ν (serreTateKatzEval (charSeriesKatzRule kp km φ₀ β) φ) =
      (bidegreeDetChar kp km (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2 : R) *
        ((ν.prod fun ij k ↦ (β ij).choose k : ℕ) : R) := by
  conv_lhs => rw [← act_transitionLevi φ₀ φ]
  rw [coeff_serreTateKatzEval_act, serreTateKatzEval_charSeriesKatzRule_self,
    coeff_serreTateCharSeries]
/-- Nonzero `ν ≠ 0` term implies non-constancy (`\label{thm:stc-char-series-nonconstant}`). -/
theorem notMem_range_C_of_coeff_ne_zero {F : SerreTateRing R a b}
    {ν : (Fin a × Fin b) →₀ ℕ} (hν : ν ≠ 0) (hc : MvPowerSeries.coeff ν F ≠ 0) :
    F - MvPowerSeries.C (cmOriginEval R a b F) ∈ cmAugIdeal R a b ∧
      F - MvPowerSeries.C (cmOriginEval R a b F) ≠ 0 ∧
      F ∉ Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) := by
  refine ⟨sub_C_cmOriginEval_mem_cmAugIdeal F, fun hsub ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have h0 := congrArg (MvPowerSeries.coeff ν) hsub
    rw [map_sub, MvPowerSeries.coeff_C, ite_eq_right hν, sub_zero, map_zero] at h0
    exact hc h0
  · rw [← hr, MvPowerSeries.coeff_C, ite_eq_right hν] at hc
    exact hc rfl
private lemma mem_range_C_units_smul_iff (u : Rˣ) (F : SerreTateRing R a b) :
    (u : Rˣ) • F ∈ Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) ↔
      F ∈ Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨(↑u⁻¹ : R) * r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨(u : R) * r, by
    rw [map_mul, hr, Units.smul_def, MvPowerSeries.smul_eq_C_mul]⟩⟩
  rw [map_mul, hr, Units.smul_def, MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul,
    Units.inv_mul, map_one, one_mul]
/-- Frame invariance of `Set.range MvPowerSeries.C` (`\label{thm:stc-char-series-nonconstant}`). -/
theorem mem_range_C_serreTateKatzEval_iff (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ₁ φ₂ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval f φ₁ ∈ Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) ↔
      serreTateKatzEval f φ₂ ∈ Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) := by
  rw [serreTateKatzEval_eq_transitionLevi_smul f φ₂ φ₁]
  exact mem_range_C_units_smul_iff _ _
/-- Linear `T_{i,j}`-coefficient `(m : R)` of `charSeriesKatzRule` along `Finsupp.single ij m`
(`\label{thm:stc-char-series-nonconstant}`). -/
theorem coeff_linear_charSeriesKatzRule_single (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ij : Fin a × Fin b) (m : ℕ) (g : PelLeviGroup R a b) :
    MvPowerSeries.coeff (Finsupp.single ij 1)
        (serreTateKatzEval (charSeriesKatzRule kp km φ₀ (Finsupp.single ij m)) (act φ₀ g)) =
      (bidegreeDetChar kp km g.1 g.2 : R) * (m : R) := by
  rw [coeff_serreTateKatzEval_act, serreTateKatzEval_charSeriesKatzRule_self,
    serreTateCharSeries_eq_torusCharSeries, ← taylorCoeffAtOrigin_eq_coeff,
    taylorCoeffAtOrigin_single_one_torusCharSeries ij.1 ij.2, Finsupp.single_eq_same]
/-- **Global non-constancy of `charSeriesKatzRule` when `(m : R) ≠ 0`** across `act φ₀ g`
(`\label{thm:stc-char-series-nonconstant}`). -/
theorem charSeriesKatzRule_single_aug_and_notMem_range_C (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ij : Fin a × Fin b) {m : ℕ} (hm : (m : R) ≠ 0)
    (g : PelLeviGroup R a b) :
    let F := serreTateKatzEval (charSeriesKatzRule kp km φ₀ (Finsupp.single ij m)) (act φ₀ g)
    F - MvPowerSeries.C (cmOriginEval R a b F) ∈ cmAugIdeal R a b ∧
      F - MvPowerSeries.C (cmOriginEval R a b F) ≠ 0 ∧
      F ∉ Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) := by
  apply notMem_range_C_of_coeff_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [coeff_linear_charSeriesKatzRule_single]
  exact fun hmul ↦ hm ((bidegreeDetChar kp km g.1 g.2).isUnit.mul_right_eq_zero.mp hmul)
/-- **Characteristic-free non-constancy of `charSeriesKatzRule`** for `1 ≤ m` over `[Nontrivial R]`
(`\label{thm:stc-char-series-nonconstant}`). -/
theorem charSeriesKatzRule_single_notMem_range_C_nontrivial [Nontrivial R] (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ij : Fin a × Fin b) {m : ℕ} (hm : 1 ≤ m)
    (g : PelLeviGroup R a b) :
    serreTateKatzEval (charSeriesKatzRule kp km φ₀ (Finsupp.single ij m)) (act φ₀ g) ∉
      Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) := by
  rw [mem_range_C_serreTateKatzEval_iff _ (act φ₀ g) φ₀]
  have hν : Finsupp.single ij m ≠ 0 := Finsupp.single_ne_zero.mpr (by omega : m ≠ 0)
  refine (notMem_range_C_of_coeff_ne_zero hν ?_).2.2
  rw [serreTateKatzEval_charSeriesKatzRule_self, coeff_serreTateCharSeries_self]
  exact one_ne_zero
/-- Taylor coefficient of `hermitianThetaKatzRule` (`\label{thm:stc-theta-katz-nonconstant}`). -/
theorem coeff_serreTateKatzEval_hermitianThetaKatzRule {r : ℕ} (kp km : ℤ)
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ))
    (hE : IsCoerciveMultiExponent E) (N : ℕ) (ψ : (Fin r → ZMod N) → R)
    (μ : (Fin a × Fin b) →₀ ℕ) :
    MvPowerSeries.coeff μ (serreTateKatzEval (hermitianThetaKatzRule kp km φ₀ E hE N ψ) φ) =
      (bidegreeDetChar kp km (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2 : R) *
        ∑ v ∈ multiEnergyShellFinset E hE μ, ψ (modReduction N v) := by
  conv_lhs => rw [← act_transitionLevi φ₀ φ]
  rw [coeff_serreTateKatzEval_act, serreTateKatzEval_hermitianThetaKatzRule_self,
    coeff_hermitianMultiTheta]
/-- CM-origin evaluation of `hermitianThetaKatzRule` (`\label{thm:stc-theta-katz-nonconstant}`). -/
theorem cmOriginEval_serreTateKatzEval_hermitianThetaKatzRule {r : ℕ} (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ))
    (hE : IsCoerciveMultiExponent E) (N : ℕ) (ψ : (Fin r → ZMod N) → R) :
    cmOriginEval R a b (serreTateKatzEval (hermitianThetaKatzRule kp km φ₀ E hE N ψ) φ₀) = ψ 0 := by
  rw [serreTateKatzEval_hermitianThetaKatzRule_self, cmOriginEval_apply,
    constantCoeff_hermitianMultiTheta]
/-- Level-refinement invariance of `hermitianThetaKatzRule` when `N₁ ∣ N₂`
(`\label{thm:stc-theta-katz-nonconstant}`). -/
theorem hermitianThetaKatzRule_levelRefinement {r N₁ N₂ : ℕ} (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (E : (Fin r → ℤ) → ((Fin a × Fin b) →₀ ℕ))
    (hE : IsCoerciveMultiExponent E) (hdiv : N₁ ∣ N₂) (ψ : (Fin r → ZMod N₁) → R) :
    hermitianThetaKatzRule kp km φ₀ E hE N₂ (ψ ∘ levelProjection hdiv) =
      hermitianThetaKatzRule kp km φ₀ E hE N₁ ψ := by
  apply (serreTateIgusaKatzEquiv kp km φ₀).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_hermitianThetaKatzRule_self, serreTateKatzEval_hermitianThetaKatzRule_self,
    hermitianMultiTheta_levelRefinement]
/-- Shell-sum formula for `coordLatticeThetaKatzRule` (`\label{thm:stc-theta-katz-nonconstant}`). -/
theorem coeff_single_coordLatticeThetaKatzRule {r : ℕ} (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ij : Fin a × Fin b) (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (N : ℕ) (ψ : (Fin r → ZMod N) → R) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single ij m)
        (serreTateKatzEval (coordLatticeThetaKatzRule kp km φ₀ ij Q hQ N ψ) φ₀) =
      ∑ v ∈ energyShellFinset Q hQ m, ψ (modReduction N v) := by
  rw [serreTateKatzEval_coordLatticeThetaKatzRule_self, coeff_hermitianMultiTheta]
  have hshell : multiEnergyShellFinset (singleCoordMultiExponent ij Q)
      (isCoerciveMultiExponent_singleCoord ij hQ) (Finsupp.single ij m) =
      energyShellFinset Q hQ m := by
    ext v
    rw [mem_multiEnergyShellFinset_iff, mem_energyShellFinset_iff, singleCoordMultiExponent_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hc := DFunLike.congr_fun h ij
    rwa [Finsupp.single_eq_same, Finsupp.single_eq_same] at hc
  rw [hshell]
/-- **Global non-constancy of coercive lattice theta rules** across `act φ₀ g` when shell `m ≥ 1`
has nonzero sum (`\label{thm:stc-theta-katz-nonconstant}`). -/
theorem coordLatticeThetaKatzRule_notMem_range_C {r : ℕ} (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ij : Fin a × Fin b) (Q : (Fin r → ℤ) → ℕ)
    (hQ : IsCoerciveLatticeNorm Q) (N : ℕ) (ψ : (Fin r → ZMod N) → R) {m : ℕ} (hm : 1 ≤ m)
    (hne : ∑ v ∈ energyShellFinset Q hQ m, ψ (modReduction N v) ≠ 0) (g : PelLeviGroup R a b) :
    serreTateKatzEval (coordLatticeThetaKatzRule kp km φ₀ ij Q hQ N ψ) (act φ₀ g) ∉
      Set.range (MvPowerSeries.C : R →+* SerreTateRing R a b) := by
  rw [mem_range_C_serreTateKatzEval_iff _ (act φ₀ g) φ₀]
  have hν : Finsupp.single ij m ≠ 0 := Finsupp.single_ne_zero.mpr (by omega : m ≠ 0)
  refine (notMem_range_C_of_coeff_ne_zero hν ?_).2.2
  rw [coeff_single_coordLatticeThetaKatzRule]
  exact hne

end FourierJacobiAndMultiTheta

/-! ### 3. Arithmetic Content Invariance and `p^n`-Divisibility Conservation -/

section ContentInvarianceAndDivisibility

variable {R Ωp Ωm : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
  [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ} {kp km : ℤ}

/-- Unit action preserves `seriesContentIdeal` (`\label{thm:stc-content-levi-invariance}`). -/
theorem seriesContentIdeal_units_smul {σ : Type*} (u : Rˣ) (F : MvPowerSeries σ R) :
    seriesContentIdeal ((u : Rˣ) • F) = seriesContentIdeal F := by
  refine le_antisymm (seriesContentIdeal_le_iff.mpr fun ν ↦ ?_)
    (seriesContentIdeal_le_iff.mpr fun ν ↦ ?_)
  · rw [Units.smul_def, MvPowerSeries.coeff_smul]
    exact Ideal.mul_mem_left _ (u : R) (coeff_mem_seriesContentIdeal F ν)
  · have hmem := coeff_mem_seriesContentIdeal ((u : Rˣ) • F) ν
    rw [Units.smul_def, MvPowerSeries.coeff_smul] at hmem
    have hinv := Ideal.mul_mem_left _ (↑u⁻¹ : R) hmem
    rwa [← mul_assoc, Units.inv_mul, one_mul] at hinv
/-- **Levi invariance of `seriesContentIdeal`** (`\label{thm:stc-content-levi-invariance}`). -/
@[scoped simp] theorem seriesContentIdeal_serreTateKatzEval_act
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (g : PelLeviGroup R a b) :
    seriesContentIdeal (serreTateKatzEval f (act φ₀ g)) =
      seriesContentIdeal (serreTateKatzEval f φ₀) := by
  rw [serreTateKatzEval_act, seriesContentIdeal_units_smul]
/-- **Torsor invariance of `seriesContentIdeal`** (`\label{thm:stc-content-levi-invariance}`). -/
theorem seriesContentIdeal_serreTateKatzEval_eq (f : SerreTateKatzRule R Ωp Ωm a b kp km)
    (φ₁ φ₂ : PelIgusaFrame R Ωp Ωm a b) :
    seriesContentIdeal (serreTateKatzEval f φ₁) = seriesContentIdeal (serreTateKatzEval f φ₂) := by
  conv_lhs => rw [← act_transitionLevi φ₂ φ₁]
  exact seriesContentIdeal_serreTateKatzEval_act f φ₂ (transitionLevi φ₂ φ₁)
/-- **Frame-independent primitivity** (`\label{thm:stc-content-levi-invariance}`). -/
theorem seriesContentIdeal_serreTateKatzEval_eq_top_iff
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) :
    seriesContentIdeal (serreTateKatzEval f φ) = ⊤ ↔
      seriesContentIdeal (serreTateKatzEval f φ₀) = ⊤ := by
  rw [seriesContentIdeal_serreTateKatzEval_eq f φ φ₀]
/-- **Frame-independent prime primitivity** (`\label{thm:stc-content-levi-invariance}`). -/
theorem isPrimePrimitiveSeries_serreTateKatzEval_iff (P : Ideal R)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) :
    IsPrimePrimitiveSeries P (serreTateKatzEval f φ) ↔
      IsPrimePrimitiveSeries P (serreTateKatzEval f φ₀) := by
  rw [isPrimePrimitiveSeries_iff_not_seriesContentIdeal_le,
    isPrimePrimitiveSeries_iff_not_seriesContentIdeal_le,
    seriesContentIdeal_serreTateKatzEval_eq f φ φ₀]
/-- **Global primitivity of `charSeriesKatzRule`** (`\label{thm:stc-content-levi-invariance}`). -/
theorem seriesContentIdeal_charSeriesKatzRule_eq_top (kp km : ℤ)
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) (β : (Fin a × Fin b) →₀ ℕ) :
    seriesContentIdeal (serreTateKatzEval (charSeriesKatzRule kp km φ₀ β) φ) = ⊤ := by
  rw [seriesContentIdeal_serreTateKatzEval_eq _ φ φ₀, serreTateKatzEval_charSeriesKatzRule_self]
  apply seriesContentIdeal_eq_top_of_isUnit_constantCoeff
  rw [constantCoeff_serreTateCharSeries]
  exact isUnit_one
/-- Base change along `π : R →+* S` (`\label{def:stc-base-change-serre-tate}`). -/
noncomputable def baseChangeSerreTateRule {S ΩSp ΩSm : Type*} [CommRing S]
    [AddCommGroup ΩSp] [Module S ΩSp] [AddCommGroup ΩSm] [Module S ΩSm]
    (π : R →+* S) (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ψ₀ : PelIgusaFrame S ΩSp ΩSm a b)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) : SerreTateKatzRule S ΩSp ΩSm a b kp km :=
  serreTateRuleOfFrame kp km ψ₀ (MvPowerSeries.map π (serreTateKatzEval f φ₀))
/-- Evaluating `baseChangeSerreTateRule π φ₀ ψ₀ f` at `ψ₀` applies `MvPowerSeries.map π`. -/
@[scoped simp] theorem serreTateKatzEval_baseChangeSerreTateRule_base {S ΩSp ΩSm : Type*}
    [CommRing S] [AddCommGroup ΩSp] [Module S ΩSp] [AddCommGroup ΩSm] [Module S ΩSm]
    (π : R →+* S) (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ψ₀ : PelIgusaFrame S ΩSp ΩSm a b)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    serreTateKatzEval (baseChangeSerreTateRule π φ₀ ψ₀ f) ψ₀ =
      MvPowerSeries.map π (serreTateKatzEval f φ₀) :=
  serreTateKatzEval_serreTateRuleOfFrame_self kp km ψ₀ _
/-- Tower compatibility with `resIgusaFrame π` (`\label{def:stc-base-change-serre-tate}`). -/
theorem serreTateKatzEval_baseChangeSerreTateRule_resIgusaFrame {R_high R_low : Type*}
    [CommRing R_high] [CommRing R_low] (π : R_high →+* R_low)
    (f : SerreTateKatzRule R_high (Fin a → R_high) (Fin b → R_high) a b kp km)
    (φ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b) :
    serreTateKatzEval
        (baseChangeSerreTateRule π (stdPelIgusaFrame R_high a b) (stdPelIgusaFrame R_low a b) f)
        (resIgusaFrame π φ) =
      MvPowerSeries.map π (serreTateKatzEval f φ) := by
  let g := transitionLevi (stdPelIgusaFrame R_high a b) φ
  rw [resIgusaFrame_def, serreTateKatzEval_act, serreTateKatzEval_baseChangeSerreTateRule_base,
    serreTateKatzEval_eq_transitionLevi_smul f (stdPelIgusaFrame R_high a b) φ]
  have hchar : (bidegreeDetChar kp km (pelLeviMap π a b g).1 (pelLeviMap π a b g).2 : R_low) =
      π (bidegreeDetChar kp km g.1 g.2 : R_high) :=
    (congrArg Units.val (unitsMap_bidegreeDetChar π kp km g.1 g.2)).symm
  ext ν
  rw [Units.smul_def, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_map, Units.smul_def, MvPowerSeries.coeff_smul, map_mul, hchar]
/-- Ideal-containment content conservation (`\label{thm:stc-katz-hida-pn-conservation}`). -/
theorem forall_seriesContentIdeal_le_iff_at_base (I : Ideal R)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    (∀ φ : PelIgusaFrame R Ωp Ωm a b, seriesContentIdeal (serreTateKatzEval f φ) ≤ I) ↔
      ∀ ν : (Fin a × Fin b) →₀ ℕ, MvPowerSeries.coeff ν (serreTateKatzEval f φ₀) ∈ I := by
  rw [← seriesContentIdeal_le_iff]
  exact ⟨fun h ↦ h φ₀, fun h φ ↦ by rwa [seriesContentIdeal_serreTateKatzEval_eq f φ φ₀]⟩
/-- **Katz–Hida $t$-Expansion $p^n$-Divisibility Conservation**
(`\label{thm:stc-katz-hida-pn-conservation}`). -/
theorem baseChangeSerreTateRule_zmod_pow_eq_zero_iff_dvd {ΩZp ΩZm ΩSp ΩSm : Type*}
    [AddCommGroup ΩZp] [Module ℤ ΩZp] [AddCommGroup ΩZm] [Module ℤ ΩZm] (p n : ℕ)
    [AddCommGroup ΩSp] [Module (ZMod (p ^ n)) ΩSp] [AddCommGroup ΩSm] [Module (ZMod (p ^ n)) ΩSm]
    (φ₀ : PelIgusaFrame ℤ ΩZp ΩZm a b) (ψ₀ : PelIgusaFrame (ZMod (p ^ n)) ΩSp ΩSm a b)
    (f : SerreTateKatzRule ℤ ΩZp ΩZm a b kp km) :
    (∀ ψ : PelIgusaFrame (ZMod (p ^ n)) ΩSp ΩSm a b,
        serreTateKatzEval (baseChangeSerreTateRule (Int.castRingHom (ZMod (p ^ n))) φ₀ ψ₀ f) ψ =
          0) ↔
      ∀ ν : (Fin a × Fin b) →₀ ℕ, (p : ℤ) ^ n ∣ MvPowerSeries.coeff ν (serreTateKatzEval f φ₀) := by
  have heq0 := serreTateKatzRule_eq_iff_forall_coeff ψ₀
    (baseChangeSerreTateRule (Int.castRingHom (ZMod (p ^ n))) φ₀ ψ₀ f) 0
  simp only [serreTateKatzEval_zero, serreTateKatzEval_baseChangeSerreTateRule_base,
    MvPowerSeries.coeff_map, map_zero, Int.coe_castRingHom] at heq0
  rw [heq0]
  refine forall_congr' fun ν ↦ ?_
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
/-- **Prime-primitive product `ϖ^n`-divisibility conservation across Igusa frames**
(`\label{thm:stc-katz-hida-pn-conservation}`). -/
theorem forall_pow_dvd_mulSerreTateRule_iff {hp hm : ℤ} {ϖ : R}
    (hϖ_reg : ϖ ∈ nonZeroDivisors R) (hϖ_prime : (Ideal.span ({ϖ} : Set R)).IsPrime)
    (φ₀ φ₁ φ₂ : PelIgusaFrame R Ωp Ωm a b) {H : SerreTateKatzRule R Ωp Ωm a b hp hm}
    (hH : IsPrimePrimitiveSeries (Ideal.span ({ϖ} : Set R)) (serreTateKatzEval H φ₀))
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) (n : ℕ) :
    (∀ ν : (Fin a × Fin b) →₀ ℕ,
        ϖ ^ n ∣ MvPowerSeries.coeff ν (serreTateKatzEval (mulSerreTateRule H f) φ₁)) ↔
      (∀ ν : (Fin a × Fin b) →₀ ℕ,
        ϖ ^ n ∣ MvPowerSeries.coeff ν (serreTateKatzEval f φ₂)) := by
  simp only [← Ideal.mem_span_singleton, ← seriesContentIdeal_le_iff]
  rw [seriesContentIdeal_serreTateKatzEval_eq (mulSerreTateRule H f) φ₁ φ₀,
    seriesContentIdeal_serreTateKatzEval_eq f φ₂ φ₀, serreTateKatzEval_mulSerreTateRule]
  exact seriesContentIdeal_mul_le_span_pow_iff hϖ_reg hϖ_prime hH (serreTateKatzEval f φ₀) n
/-- **Fourier–Jacobi vs. Serre–Tate divisibility equivalence**
(`\label{thm:stc-katz-hida-pn-conservation}`). -/
theorem forall_dvd_fjKatzRule_iff (r : R) (φ₀ φ : PelIgusaFrame R Ωp Ωm a b)
    (P : KatzModularRule R Ωp Ωm a b kp km (MvPolynomial (Fin a × Fin b) R)) :
    (∀ ν : (Fin a × Fin b) →₀ ℕ, r ∣ MvPowerSeries.coeff ν (serreTateKatzEval (fjKatzRule P) φ)) ↔
      ∀ β : (Fin a × Fin b) →₀ ℕ, r ∣ (evalKatzAtIgusaFrame P φ₀).coeff β := by
  simp only [← Ideal.mem_span_singleton (y := r), ← seriesContentIdeal_le_iff]
  rw [seriesContentIdeal_serreTateKatzEval_eq (fjKatzRule P) φ φ₀, serreTateKatzEval_fjKatzRule,
    seriesContentIdeal_le_iff]
  simp only [Ideal.mem_span_singleton]
  exact forall_dvd_coeff_fjToSerreTateAlgHom_iff r (evalKatzAtIgusaFrame P φ₀)

end ContentInvarianceAndDivisibility

/-! ### 4. Hasse Formal Series Divisibility and Canonical Lift Congruences -/

section HasseDivisibilityAndCanonicalLifts

variable {R Ωp Ωm : Type*} [CommRing R] [AddCommGroup Ωp] [Module R Ωp]
  [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ}

/-- Unit scaling preserves `IsOrdinaryHasseSeries` (`\label{thm:stc-ordinary-hasse-invariance}`). -/
theorem isOrdinaryHasseSeries_units_smul_iff {σ : Type*} (u : Rˣ) (H_st : MvPowerSeries σ R) :
    IsOrdinaryHasseSeries ((u : Rˣ) • H_st) ↔ IsOrdinaryHasseSeries H_st := by
  rw [isOrdinaryHasseSeries_iff, isOrdinaryHasseSeries_iff, Units.smul_def,
    MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C, IsUnit.mul_iff]
  exact and_iff_right u.isUnit
/-- `IsOrdinaryHasseSeries` via `cmOriginEval` (`\label{thm:stc-ordinary-hasse-invariance}`). -/
theorem isOrdinaryHasseSeries_serreTateKatzEval_iff_cmOriginEval {hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm) (φ : PelIgusaFrame R Ωp Ωm a b) :
    IsOrdinaryHasseSeries (serreTateKatzEval H φ) ↔
      IsUnit (cmOriginEval R a b (serreTateKatzEval H φ)) := Iff.rfl
/-- `PelLeviGroup`-invariance of `IsOrdinaryHasseSeries`
(`\label{thm:stc-ordinary-hasse-invariance}`). -/
theorem isOrdinaryHasseSeries_serreTateKatzEval_act_iff {hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm) (φ : PelIgusaFrame R Ωp Ωm a b)
    (g : PelLeviGroup R a b) :
    IsOrdinaryHasseSeries (serreTateKatzEval H (act φ g)) ↔
      IsOrdinaryHasseSeries (serreTateKatzEval H φ) := by
  rw [serreTateKatzEval_act, isOrdinaryHasseSeries_units_smul_iff]
/-- Frame invariance of `IsOrdinaryHasseSeries` (`\label{thm:stc-ordinary-hasse-invariance}`). -/
theorem isOrdinaryHasseSeries_serreTateKatzEval_iff_base {hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm) (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) :
    IsOrdinaryHasseSeries (serreTateKatzEval H φ) ↔
      IsUnit (cmOriginEval R a b (serreTateKatzEval H φ₀)) := by
  rw [serreTateKatzEval_eq_transitionLevi_smul H φ₀ φ, isOrdinaryHasseSeries_units_smul_iff]
  rfl
/-- Transport of `IsOrdinaryHasseSeries` from `φ₀` to any Igusa frame `φ`. -/
theorem isOrdinaryHasseSeries_serreTateKatzEval_of_base {hp hm : ℤ}
    {H : SerreTateKatzRule R Ωp Ωm a b hp hm} (φ₀ φ : PelIgusaFrame R Ωp Ωm a b)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀)) :
    IsOrdinaryHasseSeries (serreTateKatzEval H φ) :=
  (isOrdinaryHasseSeries_serreTateKatzEval_iff_base H φ₀ φ).mpr h_ord
/-- Deformation `C(eval H₀ φ₀) + δ` (`\label{thm:stc-ordinary-hasse-invariance}`). -/
noncomputable def deformedHasseSerreTateRule {hp hm : ℤ} (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (H₀ : KatzModularRule R Ωp Ωm a b hp hm R) (δ : SerreTateRing R a b) :
    SerreTateKatzRule R Ωp Ωm a b hp hm := constSerreTateRule H₀ + serreTateRuleOfFrame hp hm φ₀ δ
/-- Evaluating `deformedHasseSerreTateRule φ₀ H₀ δ` at `φ₀` gives `C (eval H₀ φ₀) + δ`. -/
@[scoped simp] theorem serreTateKatzEval_deformedHasseSerreTateRule_self {hp hm : ℤ}
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (H₀ : KatzModularRule R Ωp Ωm a b hp hm R)
    (δ : SerreTateRing R a b) :
    serreTateKatzEval (deformedHasseSerreTateRule φ₀ H₀ δ) φ₀ =
      MvPowerSeries.C (evalKatzAtIgusaFrame H₀ φ₀) + δ := by
  change serreTateKatzEval (constSerreTateRule H₀) φ₀ +
      serreTateKatzEval (serreTateRuleOfFrame hp hm φ₀ δ) φ₀ = _
  rw [serreTateKatzEval_constSerreTateRule, serreTateKatzEval_serreTateRuleOfFrame_self]
/-- Ordinariness of `deformedHasseSerreTateRule` under `δ ∈ cmAugIdeal R a b`
(`\label{thm:stc-ordinary-hasse-invariance}`). -/
theorem isOrdinaryHasseSeries_deformedHasse_iff {hp hm : ℤ}
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) (H₀ : KatzModularRule R Ωp Ωm a b hp hm R)
    {δ : SerreTateRing R a b} (hδ : δ ∈ cmAugIdeal R a b) :
    IsOrdinaryHasseSeries (serreTateKatzEval (deformedHasseSerreTateRule φ₀ H₀ δ) φ) ↔
      IsUnit (evalKatzAtIgusaFrame H₀ φ₀) := by
  rw [isOrdinaryHasseSeries_serreTateKatzEval_iff_base _ φ₀ φ,
    serreTateKatzEval_deformedHasseSerreTateRule_self]
  refine ⟨fun h ↦ ?_, fun hu ↦ isOrdinaryHasseSeries_add_of_constantCoeff_eq_zero
    ((isOrdinaryHasseSeries_C_iff _).mpr hu) ((mem_cmAugIdeal_iff δ).mp hδ)⟩
  rwa [cmOriginEval_apply, map_add, MvPowerSeries.constantCoeff_C,
    (mem_cmAugIdeal_iff δ).mp hδ, add_zero] at h
/-- Bridge from `hassePosKatzRule` to `IsOrdinaryHasseSeries` under `δ ∈ cmAugIdeal R₁ a b`
(`\label{thm:stc-ordinary-hasse-invariance}`). -/
theorem deformedHassePosKatzRule_isOrdinary_iff {R₁ Ω₁p Ω₁m : Type*} [CommRing R₁]
    [AddCommGroup Ω₁p] [Module R₁ Ω₁p] [AddCommGroup Ω₁m] [Module R₁ Ω₁m]
    (p : ℕ) (φ₀ φ : PelIgusaFrame R₁ Ω₁p Ω₁m a b) (A_V : Matrix (Fin a) (Fin a) R₁)
    {δ : SerreTateRing R₁ a b} (hδ : δ ∈ cmAugIdeal R₁ a b) :
    IsOrdinaryHasseSeries
        (serreTateKatzEval (deformedHasseSerreTateRule φ₀ (hassePosKatzRule p φ₀ A_V) δ) φ) ↔
      IsOrdinaryVerschiebung A_V := by
  rw [isOrdinaryHasseSeries_deformedHasse_iff φ₀ φ _ hδ]
  change IsUnit (evalKatzAtIgusaFrame (katzRuleOfIgusaFrame _ 0 φ₀ (hasseDet A_V)) φ₀) ↔ _
  rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self, hasseDet_def, isOrdinaryVerschiebung_def]
/-- Bridge from `hasseSplitKatzRule` to split block ordinariness under `δ ∈ cmAugIdeal R₁ a b`
(`\label{thm:stc-ordinary-hasse-invariance}`). -/
theorem deformedHasseSplitKatzRule_isOrdinary_iff {R₁ Ω₁p Ω₁m : Type*} [CommRing R₁]
    [AddCommGroup Ω₁p] [Module R₁ Ω₁p] [AddCommGroup Ω₁m] [Module R₁ Ω₁m] (p : ℕ)
    (φ₀ : PelIgusaFrame R₁ Ω₁p Ω₁m a b) (φ : PelIgusaFrame R₁ Ω₁p Ω₁m a b)
    (Apos : Matrix (Fin a) (Fin a) R₁) (Aneg : Matrix (Fin b) (Fin b) R₁)
    {δ : SerreTateRing R₁ a b} (hδ : δ ∈ cmAugIdeal R₁ a b) :
    IsOrdinaryHasseSeries
        (serreTateKatzEval
          (deformedHasseSerreTateRule φ₀ (hasseSplitKatzRule p φ₀ Apos Aneg) δ) φ) ↔
      IsOrdinaryVerschiebung Apos ∧ IsOrdinaryVerschiebung Aneg := by
  rw [isOrdinaryHasseSeries_deformedHasse_iff φ₀ φ _ hδ]
  change IsUnit
    (evalKatzAtIgusaFrame (katzRuleOfIgusaFrame _ _ φ₀ (hasseDet (splitPelMatrix Apos Aneg)))
      φ₀) ↔ _
  rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self, hasseDet_splitPelMatrix, IsUnit.mul_iff,
    hasseDet_def, hasseDet_def, isOrdinaryVerschiebung_def, isOrdinaryVerschiebung_def]
/-- **`m`-fold formal Hasse quotient rule** (`\label{def:stc-hasse-div-katz-rule}`). -/
noncomputable def hasseIterDivKatzRule (φ₀ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀)) (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    SerreTateKatzRule R Ωp Ωm a b (kp - m • hp) (km - m • hm) :=
  serreTateRuleOfFrame (kp - m • hp) (km - m • hm) φ₀
    (hasseFormalDiv (serreTateKatzEval H φ₀) h_ord m (serreTateKatzEval f φ₀))
/-- Evaluating `hasseIterDivKatzRule` at `φ₀` computes `hasseFormalDiv`. -/
@[scoped simp] theorem serreTateKatzEval_hasseIterDivKatzRule_self
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ} (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀)) (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    serreTateKatzEval (hasseIterDivKatzRule φ₀ H h_ord m f) φ₀ =
      hasseFormalDiv (serreTateKatzEval H φ₀) h_ord m (serreTateKatzEval f φ₀) :=
  serreTateKatzEval_serreTateRuleOfFrame_self _ _ φ₀ _
/-- **Single-step formal Hasse quotient rule** (`\label{def:stc-hasse-div-katz-rule}`). -/
noncomputable def hasseDivKatzRule (φ₀ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀))
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) : SerreTateKatzRule R Ωp Ωm a b (kp - hp) (km - hm) :=
  serreTateRuleOfFrame (kp - hp) (km - hm) φ₀
    (hasseFormalDiv (serreTateKatzEval H φ₀) h_ord 1 (serreTateKatzEval f φ₀))
/-- Evaluating `hasseDivKatzRule` at `φ₀` computes `hasseFormalDiv · · 1`. -/
@[scoped simp] theorem serreTateKatzEval_hasseDivKatzRule_self
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ} (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀))
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    serreTateKatzEval (hasseDivKatzRule φ₀ H h_ord f) φ₀ =
      hasseFormalDiv (serreTateKatzEval H φ₀) h_ord 1 (serreTateKatzEval f φ₀) :=
  serreTateKatzEval_serreTateRuleOfFrame_self _ _ φ₀ _
/-- Canonical level-`n` Hasse lift `H ^ (p ^ (n - 1))` (`\label{def:stc-hasse-div-katz-rule}`). -/
noncomputable def canonicalSerreTateHasseLift (p n : ℕ)
    (H : SerreTateKatzRule R Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0) :
    SerreTateKatzRule R Ωp Ωm a b ((p ^ (n - 1)) • ((p - 1 : ℕ) : ℤ)) 0 :=
  castWeight rfl (smul_zero (p ^ (n - 1))) (powSerreTateRule (p ^ (n - 1)) H)
/-- Evaluating `canonicalSerreTateHasseLift p n H` at `φ` computes `(eval H φ) ^ (p ^ (n - 1))`. -/
@[scoped simp] theorem serreTateKatzEval_canonicalSerreTateHasseLift (p n : ℕ)
    (H : SerreTateKatzRule R Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0) (φ : PelIgusaFrame R Ωp Ωm a b) :
    serreTateKatzEval (canonicalSerreTateHasseLift p n H) φ =
      (serreTateKatzEval H φ) ^ (p ^ (n - 1)) := rfl
/-- **Global `m`-fold multiplicative cancellation**
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem mulSerreTateRule_pow_hasseIterDivKatzRule (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    {kp km hp hm : ℤ} (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀)) (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    castWeight (add_sub_cancel (m • hp) kp) (add_sub_cancel (m • hm) km)
        (mulSerreTateRule (powSerreTateRule m H) (hasseIterDivKatzRule φ₀ H h_ord m f)) = f := by
  apply (serreTateIgusaKatzEquiv kp km φ₀).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_castWeight, serreTateKatzEval_mulSerreTateRule,
    serreTateKatzEval_powSerreTateRule, serreTateKatzEval_hasseIterDivKatzRule_self,
    mul_pow_hasseFormalDiv]
/-- **Global single-step multiplicative cancellation**
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem mulSerreTateRule_hasseDivKatzRule (φ₀ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀))
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    castWeight (add_sub_cancel hp kp) (add_sub_cancel hm km)
        (mulSerreTateRule H (hasseDivKatzRule φ₀ H h_ord f)) = f := by
  apply (serreTateIgusaKatzEquiv kp km φ₀).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_castWeight, serreTateKatzEval_mulSerreTateRule,
    serreTateKatzEval_hasseDivKatzRule_self]
  simpa only [pow_one] using mul_pow_hasseFormalDiv (serreTateKatzEval H φ₀) h_ord 1
    (serreTateKatzEval f φ₀)
/-- Pointwise `hasseFormalDiv` agreement at every Igusa frame `φ`
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem serreTateKatzEval_hasseIterDivKatzRule_any_frame (φ₀ φ : PelIgusaFrame R Ωp Ωm a b)
    {kp km hp hm : ℤ} (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀)) (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    serreTateKatzEval (hasseIterDivKatzRule φ₀ H h_ord m f) φ =
      hasseFormalDiv (serreTateKatzEval H φ)
        (isOrdinaryHasseSeries_serreTateKatzEval_of_base φ₀ φ h_ord) m (serreTateKatzEval f φ) := by
  apply (eq_hasseFormalDiv_iff (serreTateKatzEval H φ)
    (isOrdinaryHasseSeries_serreTateKatzEval_of_base φ₀ φ h_ord) m (serreTateKatzEval f φ) _).mpr
  have hmul := congrArg (fun r ↦ serreTateKatzEval r φ)
    (mulSerreTateRule_pow_hasseIterDivKatzRule φ₀ H h_ord m f)
  simpa only [serreTateKatzEval_castWeight, serreTateKatzEval_mulSerreTateRule,
    serreTateKatzEval_powSerreTateRule] using hmul
/-- **Base-frame independence of `hasseIterDivKatzRule`**
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem hasseIterDivKatzRule_indep_baseFrame (φ₁ φ₂ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm) (h₁ : IsOrdinaryHasseSeries (serreTateKatzEval H φ₁))
    (h₂ : IsOrdinaryHasseSeries (serreTateKatzEval H φ₂)) (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    hasseIterDivKatzRule φ₁ H h₁ m f = hasseIterDivKatzRule φ₂ H h₂ m f := by
  apply (serreTateIgusaKatzEquiv (kp - m • hp) (km - m • hm) φ₂).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_hasseIterDivKatzRule_any_frame φ₁ φ₂ H h₁ m f,
    serreTateKatzEval_hasseIterDivKatzRule_self]
/-- **Global `∃!` of single-step formal Hasse division**
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem existsUnique_hasseDivKatzRule (φ₀ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀))
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    ∃! Q : SerreTateKatzRule R Ωp Ωm a b (kp - hp) (km - hm),
      castWeight (add_sub_cancel hp kp) (add_sub_cancel hm km) (mulSerreTateRule H Q) = f := by
  refine ⟨hasseDivKatzRule φ₀ H h_ord f, mulSerreTateRule_hasseDivKatzRule φ₀ H h_ord f,
    fun Q hQ ↦ ?_⟩
  apply (serreTateIgusaKatzEquiv (kp - hp) (km - hm) φ₀).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_hasseDivKatzRule_self]
  apply (eq_hasseFormalDiv_iff (serreTateKatzEval H φ₀) h_ord 1 (serreTateKatzEval f φ₀) _).mpr
  rw [pow_one]
  simpa only [serreTateKatzEval_castWeight, serreTateKatzEval_mulSerreTateRule] using
    congrArg (fun r ↦ serreTateKatzEval r φ₀) hQ
/-- **Global `∃!` of `m`-fold formal Hasse division**
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem existsUnique_hasseIterDivKatzRule (φ₀ : PelIgusaFrame R Ωp Ωm a b) {kp km hp hm : ℤ}
    (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀)) (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    ∃! Q : SerreTateKatzRule R Ωp Ωm a b (kp - m • hp) (km - m • hm),
      castWeight (add_sub_cancel (m • hp) kp) (add_sub_cancel (m • hm) km)
        (mulSerreTateRule (powSerreTateRule m H) Q) = f := by
  refine ⟨hasseIterDivKatzRule φ₀ H h_ord m f,
    mulSerreTateRule_pow_hasseIterDivKatzRule φ₀ H h_ord m f, fun Q hQ ↦ ?_⟩
  apply (serreTateIgusaKatzEquiv (kp - m • hp) (km - m • hm) φ₀).injective
  rw [serreTateIgusaKatzEquiv_apply, serreTateIgusaKatzEquiv_apply,
    serreTateKatzEval_hasseIterDivKatzRule_self]
  apply (eq_hasseFormalDiv_iff (serreTateKatzEval H φ₀) h_ord m (serreTateKatzEval f φ₀) _).mpr
  simpa only [serreTateKatzEval_castWeight, serreTateKatzEval_mulSerreTateRule,
    serreTateKatzEval_powSerreTateRule] using congrArg (fun r ↦ serreTateKatzEval r φ₀) hQ
private lemma seriesContentIdeal_hasseFormalDiv {σ : Type*} (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) (F : MvPowerSeries σ R) :
    seriesContentIdeal (hasseFormalDiv H_st h_ord m F) = seriesContentIdeal F := by
  refine le_antisymm ?_ ?_
  · rw [hasseFormalDiv_def]
    exact (seriesContentIdeal_mul_le F _).trans Ideal.mul_le_left
  · conv_lhs => rw [← mul_pow_hasseFormalDiv H_st h_ord m F]
    exact (seriesContentIdeal_mul_le (H_st ^ m) _).trans Ideal.mul_le_right
/-- **`seriesContentIdeal` preservation under `hasseIterDivKatzRule`**
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem seriesContentIdeal_hasseIterDivKatzRule (φ₀ φ₁ φ₂ : PelIgusaFrame R Ωp Ωm a b)
    {kp km hp hm : ℤ} (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀)) (m : ℕ)
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    seriesContentIdeal (serreTateKatzEval (hasseIterDivKatzRule φ₀ H h_ord m f) φ₁) =
      seriesContentIdeal (serreTateKatzEval f φ₂) := by
  rw [seriesContentIdeal_serreTateKatzEval_eq _ φ₁ φ₀,
    seriesContentIdeal_serreTateKatzEval_eq f φ₂ φ₀,
    serreTateKatzEval_hasseIterDivKatzRule_self, seriesContentIdeal_hasseFormalDiv]
/-- **`seriesContentIdeal` preservation under `hasseDivKatzRule`**
(`\label{thm:stc-hasse-div-uniqueness-content}`). -/
theorem seriesContentIdeal_hasseDivKatzRule (φ₀ φ₁ φ₂ : PelIgusaFrame R Ωp Ωm a b)
    {kp km hp hm : ℤ} (H : SerreTateKatzRule R Ωp Ωm a b hp hm)
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀))
    (f : SerreTateKatzRule R Ωp Ωm a b kp km) :
    seriesContentIdeal (serreTateKatzEval (hasseDivKatzRule φ₀ H h_ord f) φ₁) =
      seriesContentIdeal (serreTateKatzEval f φ₂) := by
  rw [seriesContentIdeal_serreTateKatzEval_eq _ φ₁ φ₀,
    seriesContentIdeal_serreTateKatzEval_eq f φ₂ φ₀,
    serreTateKatzEval_hasseDivKatzRule_self, seriesContentIdeal_hasseFormalDiv]
/-- Scalar `canonicalHasseLiftKatzRule` equals `1` in `SerreTateRing (ZMod (p ^ n)) a b`
(`\label{thm:stc-canonical-lift-congruence}`). -/
theorem constSerreTateRule_canonicalHasseLift_zmod_pow_eq_one (p : ℕ) [Fact p.Prime] {n : ℕ}
    {Ωnp Ωnm : Type*} [AddCommGroup Ωnp] [Module (ZMod (p ^ n)) Ωnp] [AddCommGroup Ωnm]
    [Module (ZMod (p ^ n)) Ωnm] (hn : 1 ≤ n) (φ₀ : PelIgusaFrame (ZMod (p ^ n)) Ωnp Ωnm a b)
    {h : KatzModularRule (ZMod (p ^ n)) Ωnp Ωnm a b ((p - 1 : ℕ) : ℤ) 0 (ZMod (p ^ n))}
    (hh : evalKatzAtIgusaFrame h φ₀ - 1 ∈ Ideal.span {(p : ZMod (p ^ n))})
    (φ : PelIgusaFrame (ZMod (p ^ n)) Ωnp Ωnm a b) :
    serreTateKatzEval (constSerreTateRule (canonicalHasseLiftKatzRule p n h)) φ = 1 := by
  rw [serreTateKatzEval_constSerreTateRule, canonicalHasseLiftKatzRule_zmod_pow_eq_one p hn φ₀ hh φ,
    map_one]
/-- **Deformed non-constant mod-`p^n` canonical Hasse lift trivialization** across ALL Igusa frames
(`\label{thm:stc-canonical-lift-congruence}`). -/
theorem serreTateKatzEval_canonicalSerreTateHasseLift_zmod_pow_eq_one (p : ℕ) [Fact p.Prime]
    {n : ℕ} {Ωnp Ωnm : Type*} [AddCommGroup Ωnp] [Module (ZMod (p ^ n)) Ωnp] [AddCommGroup Ωnm]
    [Module (ZMod (p ^ n)) Ωnm] (hn : 1 ≤ n) (φ₀ : PelIgusaFrame (ZMod (p ^ n)) Ωnp Ωnm a b)
    {H : SerreTateKatzRule (ZMod (p ^ n)) Ωnp Ωnm a b ((p - 1 : ℕ) : ℤ) 0}
    (h_ig : IsIgusaNormalizedHasse p (serreTateKatzEval H φ₀))
    (φ : PelIgusaFrame (ZMod (p ^ n)) Ωnp Ωnm a b) :
    serreTateKatzEval (canonicalSerreTateHasseLift p n H) φ = 1 := by
  have hbase : serreTateKatzEval (canonicalSerreTateHasseLift p n H) φ₀ = 1 := by
    rw [serreTateKatzEval_canonicalSerreTateHasseLift]
    refine sub_eq_zero.mp (MvPowerSeries.ext fun ν ↦ ?_)
    have hmem := igusaHassePow_congruent_one p h_ig hn ν
    rw [prime_pow_eq_zero_zmod p n, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    rwa [map_zero]
  rw [serreTateKatzEval_eq_transitionLevi_smul _ φ₀ φ, hbase]
  have hch : bidegreeDetChar ((p ^ (n - 1)) • ((p - 1 : ℕ) : ℤ)) 0
      (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2 = 1 := by
    rw [bidegreeDetChar_def, zpow_zero, mul_one, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast]
    exact zmod_pow_units_euler_fermat p hn (Units.map Matrix.detMonoidHom (transitionLevi φ₀ φ).1)
  rw [hch, one_smul]
/-- **Mod-`p^n` formal Hasse division invariance across ALL Igusa frames**
(`\label{thm:stc-canonical-lift-congruence}`). -/
theorem serreTateKatzEval_hasseIterDiv_igusaLift_zmod_pow_eq (p : ℕ) [Fact p.Prime] {n : ℕ}
    {Ωnp Ωnm : Type*} [AddCommGroup Ωnp] [Module (ZMod (p ^ n)) Ωnp] [AddCommGroup Ωnm]
    [Module (ZMod (p ^ n)) Ωnm] (hn : 1 ≤ n) (φ₀ : PelIgusaFrame (ZMod (p ^ n)) Ωnp Ωnm a b)
    {H : SerreTateKatzRule (ZMod (p ^ n)) Ωnp Ωnm a b ((p - 1 : ℕ) : ℤ) 0}
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀))
    (h_ig : IsIgusaNormalizedHasse p (serreTateKatzEval H φ₀)) {kp km : ℤ} (r : ℕ)
    (f : SerreTateKatzRule (ZMod (p ^ n)) Ωnp Ωnm a b kp km)
    (φ : PelIgusaFrame (ZMod (p ^ n)) Ωnp Ωnm a b) :
    serreTateKatzEval (hasseIterDivKatzRule φ₀ H h_ord (p ^ (n - 1) * r) f) φ =
      serreTateKatzEval f φ := by
  have h1 : (serreTateKatzEval H φ) ^ (p ^ (n - 1) * r) = 1 := by
    rw [pow_mul, ← serreTateKatzEval_canonicalSerreTateHasseLift p n H φ,
      serreTateKatzEval_canonicalSerreTateHasseLift_zmod_pow_eq_one p hn φ₀ h_ig φ, one_pow]
  simpa only [serreTateKatzEval_castWeight, serreTateKatzEval_mulSerreTateRule,
    serreTateKatzEval_powSerreTateRule, h1, one_mul] using
      congrArg (fun g ↦ serreTateKatzEval g φ)
        (mulSerreTateRule_pow_hasseIterDivKatzRule φ₀ H h_ord (p ^ (n - 1) * r) f)
/-- **Characteristic-free Katz–Hida mod-`p^n` Hasse quotient congruence**
(`\label{thm:stc-canonical-lift-congruence}`). -/
theorem coeff_sub_hasseIterDivKatzRule_igusaPow_mem_span (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    {H : SerreTateKatzRule R Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0}
    (h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H φ₀))
    (h_ig : IsIgusaNormalizedHasse p (serreTateKatzEval H φ₀))
    {kp km : ℤ} (r : ℕ) (f : SerreTateKatzRule R Ωp Ωm a b kp km) (ν : (Fin a × Fin b) →₀ ℕ) :
    MvPowerSeries.coeff ν
        (serreTateKatzEval (hasseIterDivKatzRule φ₀ H h_ord (p ^ (n - 1) * r) f) φ₀ -
          serreTateKatzEval f φ₀) ∈
      Ideal.span {(p : R) ^ n} := by
  rw [serreTateKatzEval_hasseIterDivKatzRule_self]
  exact (katzHida_weightShift_congruence p h_ord h_ig hn r kp (serreTateKatzEval f φ₀)).2.2 ν

end HasseDivisibilityAndCanonicalLifts

/-! ### 5. Explicit Signature `(2, 1)` and `(2, 2)` Non-Constant Witnesses and Sharpness -/

section ConcreteWitnessesAndSharpness

private lemma coeff_jet_hasseFormalDiv_C_add_var {R : Type*} [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) {H_st : SerreTateRing R a b} {u : R} (c₀ c₁ c₂ : R)
    (hH : H_st = MvPowerSeries.C u + serreTateVar R a b i j) (h_ord : IsOrdinaryHasseSeries H_st)
    (h0 : u * c₀ = 1) (h1 : u * c₁ + c₀ = 0) (h2 : u * c₂ + c₁ = 0) :
    let Q := hasseFormalDiv H_st h_ord 1 1
    MvPowerSeries.coeff 0 Q = c₀ ∧
      MvPowerSeries.coeff (Finsupp.single (i, j) 1) Q = c₁ ∧
      MvPowerSeries.coeff (Finsupp.single (i, j) 2) Q = c₂ := by
  let X : SerreTateRing R a b := MvPowerSeries.X (i, j)
  let Q : SerreTateRing R a b := hasseFormalDiv H_st h_ord 1 1
  let P₂ : SerreTateRing R a b :=
    MvPowerSeries.C c₀ + MvPowerSeries.C c₁ * X + MvPowerSeries.C c₂ * X ^ 2
  have hHP : H_st * P₂ = 1 + MvPowerSeries.C c₂ * X ^ 3 := by
    have hvar : H_st = MvPowerSeries.C u + X := hH.trans (by rw [serreTateVar_def])
    calc
      H_st * P₂ = (MvPowerSeries.C u + X) *
          (MvPowerSeries.C c₀ + MvPowerSeries.C c₁ * X + MvPowerSeries.C c₂ * X ^ 2) := by rw [hvar]
      _ = MvPowerSeries.C u * MvPowerSeries.C c₀ +
            (MvPowerSeries.C u * MvPowerSeries.C c₁ + MvPowerSeries.C c₀) * X +
            (MvPowerSeries.C u * MvPowerSeries.C c₂ + MvPowerSeries.C c₁) * X ^ 2 +
            MvPowerSeries.C c₂ * X ^ 3 := by ring
      _ = 1 + MvPowerSeries.C c₂ * X ^ 3 := by
        rw [← map_mul, h0, map_one, ← map_mul, ← map_add, h1, map_zero, zero_mul, add_zero,
          ← map_mul, ← map_add, h2, map_zero, zero_mul, add_zero]
  have hQH : Q * H_st = 1 := by simpa only [pow_one] using hasseFormalDiv_mul_pow H_st h_ord 1 1
  have hdiff : P₂ - Q = MvPowerSeries.monomial (Finsupp.single (i, j) 3) 1 *
      (MvPowerSeries.C c₂ * Q) := by
    calc
      P₂ - Q = (Q * H_st) * P₂ - Q := by rw [hQH, one_mul]
      _ = Q * (1 + MvPowerSeries.C c₂ * X ^ 3) - Q := by rw [mul_assoc, hHP]
      _ = X ^ 3 * (MvPowerSeries.C c₂ * Q) := by ring
      _ = MvPowerSeries.monomial (Finsupp.single (i, j) 3) 1 * (MvPowerSeries.C c₂ * Q) := by
        rw [MvPowerSeries.X_pow_eq (i, j) 3]
  have hagree : ∀ ν : (Fin a × Fin b) →₀ ℕ, ν (i, j) < 3 →
      MvPowerSeries.coeff ν Q = MvPowerSeries.coeff ν P₂ := fun ν hlt ↦ by
    have hnot : ¬ (Finsupp.single (i, j) 3 ≤ ν) := fun hle ↦ by
      have h3 := hle (i, j)
      rw [Finsupp.single_eq_same] at h3
      omega
    have hsub0 : MvPowerSeries.coeff ν (P₂ - Q) = 0 := by
      rw [hdiff, MvPowerSeries.coeff_monomial_mul, ite_eq_right hnot]
    exact (sub_eq_zero.mp (by rwa [map_sub] at hsub0)).symm
  have hP₂_mono : P₂ = MvPowerSeries.monomial 0 c₀ +
      MvPowerSeries.monomial (Finsupp.single (i, j) 1) c₁ +
      MvPowerSeries.monomial (Finsupp.single (i, j) 2) c₂ := by
    change MvPowerSeries.C c₀ + MvPowerSeries.C c₁ * MvPowerSeries.X (i, j) +
      MvPowerSeries.C c₂ * MvPowerSeries.X (i, j) ^ 2 = _
    rw [MvPowerSeries.X_pow_eq (i, j) 2, MvPowerSeries.X_def (i, j),
      ← MvPowerSeries.monomial_zero_eq_C_apply, ← MvPowerSeries.monomial_zero_eq_C_apply,
      ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, zero_add, zero_add, mul_one, mul_one]
  have hne10 : Finsupp.single (i, j) 1 ≠ (0 : (Fin a × Fin b) →₀ ℕ) :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hne20 : Finsupp.single (i, j) 2 ≠ (0 : (Fin a × Fin b) →₀ ℕ) :=
    Finsupp.single_ne_zero.mpr (by decide)
  have hne12 : Finsupp.single (i, j) 1 ≠ Finsupp.single (i, j) 2 := fun h ↦ by
    have hc := DFunLike.congr_fun h (i, j)
    simp at hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hagree 0 (by simp), hP₂_mono, map_add, map_add, MvPowerSeries.coeff_monomial_same,
      MvPowerSeries.coeff_monomial_ne hne10.symm, MvPowerSeries.coeff_monomial_ne hne20.symm,
      add_zero, add_zero]
  · rw [hagree _ (by simp), hP₂_mono, map_add, map_add, MvPowerSeries.coeff_monomial_ne hne10,
      MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial_ne hne12, zero_add, add_zero]
  · rw [hagree _ (by simp), hP₂_mono, map_add, map_add, MvPowerSeries.coeff_monomial_ne hne20,
      MvPowerSeries.coeff_monomial_ne hne12.symm, MvPowerSeries.coeff_monomial_same,
      zero_add, zero_add]
/-- **Signature `(2, 1)` synthesis over `ℤ`** (`\label{thm:stc-sig21-sig22-witnesses}`). -/
theorem sig21IntegralSerreTateSynthesis :
    let φℤ := stdPelIgusaFrame ℤ 2 1
    let φFlip := act φℤ (swapMatrixUnitInt2, 1)
    let fChar := charSeriesKatzRule 3 2 φℤ (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 2)
    let fTheta := coordLatticeThetaKatzRule 2 0 φℤ (0, 0)
      normOneThree isCoerciveLatticeNorm_normOneThree 1 (fun _ ↦ (1 : ℤ))
    let Hℤ : SerreTateKatzRule ℤ (Fin 2 → ℤ) (Fin 1 → ℤ) 2 1 4 0 :=
      serreTateRuleOfFrame 4 0 φℤ (MvPowerSeries.C 1 + serreTateVar ℤ 2 1 0 0)
    serreTateKatzEval fChar φFlip ∉ Set.range (MvPowerSeries.C : ℤ →+* SerreTateRing ℤ 2 1) ∧
    seriesContentIdeal (serreTateKatzEval fChar φFlip) = ⊤ ∧
    MvPowerSeries.coeff (Finsupp.single (0, 0) 1) (serreTateKatzEval fChar φℤ) = 2 ∧
    MvPowerSeries.coeff (Finsupp.single (0, 0) 1) (serreTateKatzEval fChar φFlip) = -2 ∧
    MvPowerSeries.coeff (Finsupp.single (0, 0) 1) (serreTateKatzEval fTheta φℤ) = 2 ∧
    serreTateKatzEval fTheta φFlip ∉ Set.range (MvPowerSeries.C : ℤ →+* SerreTateRing ℤ 2 1) ∧
    ∃ h_ord : IsOrdinaryHasseSeries (serreTateKatzEval Hℤ φℤ),
      let Q := hasseDivKatzRule φℤ Hℤ h_ord oneSerreTateRule
      MvPowerSeries.coeff 0 (serreTateKatzEval Q φℤ) = 1 ∧
      MvPowerSeries.coeff (Finsupp.single (0, 0) 1) (serreTateKatzEval Q φℤ) = -1 ∧
      MvPowerSeries.coeff (Finsupp.single (0, 0) 2) (serreTateKatzEval Q φℤ) = 1 := by
  let φℤ := stdPelIgusaFrame ℤ 2 1
  let Hℤ : SerreTateKatzRule ℤ (Fin 2 → ℤ) (Fin 1 → ℤ) 2 1 4 0 :=
    serreTateRuleOfFrame 4 0 φℤ (MvPowerSeries.C 1 + serreTateVar ℤ 2 1 0 0)
  have hdet : (bidegreeDetChar 3 2 swapMatrixUnitInt2 (1 : (Matrix (Fin 1) (Fin 1) ℤ)ˣ) : ℤ) =
      -1 := by
    rw [bidegreeDetChar_def, Units.val_mul]
    have hs : ((Units.map Matrix.detMonoidHom swapMatrixUnitInt2 : ℤˣ) : ℤ) = -1 := by decide
    have h1 : ((Units.map Matrix.detMonoidHom (1 : (Matrix (Fin 1) (Fin 1) ℤ)ˣ) : ℤˣ) : ℤ) = 1 :=
      by decide
    change (((Units.map Matrix.detMonoidHom swapMatrixUnitInt2) ^ (3 : ℕ) : ℤˣ) : ℤ) *
      (((Units.map Matrix.detMonoidHom (1 : (Matrix (Fin 1) (Fin 1) ℤ)ˣ)) ^ (2 : ℕ) : ℤˣ) : ℤ) = -1
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hs, h1]
    norm_num
  have hth1 : ∑ _v ∈ energyShellFinset normOneThree isCoerciveLatticeNorm_normOneThree 1,
      (1 : ℤ) = 2 := by
    rw [Finset.sum_const, card_energyShellFinset_normOneThree_one]
    rfl
  have hth1_ne : ∑ _v ∈ energyShellFinset normOneThree isCoerciveLatticeNorm_normOneThree 1,
      (1 : ℤ) ≠ 0 := hth1 ▸ (by decide : (2 : ℤ) ≠ 0)
  have hordℤ : IsOrdinaryHasseSeries (serreTateKatzEval Hℤ φℤ) := by
    rw [serreTateKatzEval_serreTateRuleOfFrame_self]
    exact isOrdinaryHasseSeries_add_of_constantCoeff_eq_zero
      ((isOrdinaryHasseSeries_C_iff (1 : ℤ)).mpr isUnit_one)
      ((mem_cmAugIdeal_iff _).mp (serreTateVar_mem_cmAugIdeal 0 0))
  refine ⟨(charSeriesKatzRule_single_aug_and_notMem_range_C 3 2 φℤ (0, 0)
      (by decide : ((2 : ℕ) : ℤ) ≠ 0) (swapMatrixUnitInt2, 1)).2.2,
    seriesContentIdeal_charSeriesKatzRule_eq_top 3 2 φℤ _ _, ?_,
    (coeff_linear_charSeriesKatzRule_single 3 2 φℤ (0, 0) 2 (swapMatrixUnitInt2, 1)).trans
      (hdet ▸ (by decide : (-1 : ℤ) * (2 : ℕ) = -2)),
    by rw [coeff_single_coordLatticeThetaKatzRule, hth1],
    coordLatticeThetaKatzRule_notMem_range_C 2 0 φℤ (0, 0) normOneThree
      isCoerciveLatticeNorm_normOneThree 1 (fun _ ↦ (1 : ℤ)) le_rfl hth1_ne (swapMatrixUnitInt2, 1),
    ⟨hordℤ, ?_⟩⟩
  · have hlin := coeff_linear_charSeriesKatzRule_single 3 2 φℤ (0, 0) 2 1
    rwa [act_one, Prod.fst_one, Prod.snd_one, bidegreeDetChar_one_one, Units.val_one,
      one_mul] at hlin
  · simp only [serreTateKatzEval_hasseDivKatzRule_self, serreTateKatzEval_oneSerreTateRule]
    exact coeff_jet_hasseFormalDiv_C_add_var 0 0 (1 : ℤ) (-1) 1
      (serreTateKatzEval_serreTateRuleOfFrame_self 4 0 φℤ _) hordℤ
      (by norm_num) (by norm_num) (by norm_num)
/-- **Signature `(2, 1)` synthesis over `ZMod 25`** (`\label{thm:stc-sig21-sig22-witnesses}`). -/
theorem sig21ZMod25SerreTateSynthesis :
    let φ25 := stdPelIgusaFrame (ZMod 25) 2 1
    let g25 : PelLeviGroup (ZMod 25) 2 1 := (upperTriUnitZMod25⁻¹, twoUnit1x1ZMod25⁻¹)
    let fChar25 := charSeriesKatzRule 3 2 φ25 (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 2)
    let H_def25 : SerreTateKatzRule (ZMod 25) (Fin 2 → ZMod 25) (Fin 1 → ZMod 25) 2 1 4 0 :=
      serreTateRuleOfFrame 4 0 φ25
        (MvPowerSeries.C (hasseDet igusaLiftMatrixZMod25) +
          (5 : ZMod 25) • serreTateVar (ZMod 25) 2 1 0 0)
    let H_unit25 : SerreTateKatzRule (ZMod 25) (Fin 2 → ZMod 25) (Fin 1 → ZMod 25) 2 1 4 0 :=
      serreTateRuleOfFrame 4 0 φ25 (MvPowerSeries.C 2 + serreTateVar (ZMod 25) 2 1 0 0)
    Nonempty (OrdinarySlopeSplitting (ZMod 25) (StdPelSpace (ZMod 25) 2 1) 5 2
      (stdPelFrob (ZMod 25) 2 1 5) (stdPelVerschiebung (ZMod 25) 2 1 5)) ∧
    serreTateKatzEval fChar25 (act φ25 g25) ∉
      Set.range (MvPowerSeries.C : ZMod 25 →+* SerreTateRing (ZMod 25) 2 1) ∧
    seriesContentIdeal (serreTateKatzEval fChar25 (act φ25 g25)) = ⊤ ∧
    MvPowerSeries.coeff (Finsupp.single (0, 0) 1) (serreTateKatzEval fChar25 (act φ25 g25)) = 18 ∧
    serreTateKatzEval H_def25 φ25 ∉
      Set.range (MvPowerSeries.C : ZMod 25 →+* SerreTateRing (ZMod 25) 2 1) ∧
    (∀ φ, serreTateKatzEval (canonicalSerreTateHasseLift 5 2 H_def25) φ = 1) ∧
    ∃ h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H_unit25 φ25),
      let Q25 := hasseDivKatzRule φ25 H_unit25 h_ord oneSerreTateRule
      MvPowerSeries.coeff 0 (serreTateKatzEval Q25 φ25) = 13 ∧
      MvPowerSeries.coeff (Finsupp.single (0, 0) 1) (serreTateKatzEval Q25 φ25) = 6 ∧
      MvPowerSeries.coeff (Finsupp.single (0, 0) 2) (serreTateKatzEval Q25 φ25) = 22 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ25 := stdPelIgusaFrame (ZMod 25) 2 1
  let g25 : PelLeviGroup (ZMod 25) 2 1 := (upperTriUnitZMod25⁻¹, twoUnit1x1ZMod25⁻¹)
  have hchar9 : (bidegreeDetChar 3 2 g25.1 g25.2 : ZMod 25) = 9 := by
    have hev := sig21ZMod25Synthesis.2.2.2.1
    have hbase : evalKatzAtIgusaFrame stdKatzRuleZMod25Weight32 φ25 = 1 :=
      katzRuleOfFiber_eval_base 3 2 _ _ 1
    rwa [evalKatzAtIgusaFrame_act, hbase, Units.smul_def, smul_eq_mul, mul_one] at hev
  let H_def25 : SerreTateKatzRule (ZMod 25) (Fin 2 → ZMod 25) (Fin 1 → ZMod 25) 2 1 4 0 :=
    serreTateRuleOfFrame 4 0 φ25 (MvPowerSeries.C (hasseDet igusaLiftMatrixZMod25) +
      (5 : ZMod 25) • serreTateVar (ZMod 25) 2 1 0 0)
  let H_unit25 : SerreTateKatzRule (ZMod 25) (Fin 2 → ZMod 25) (Fin 1 → ZMod 25) 2 1 4 0 :=
    serreTateRuleOfFrame 4 0 φ25 (MvPowerSeries.C 2 + serreTateVar (ZMod 25) 2 1 0 0)
  have hdet16 : hasseDet igusaLiftMatrixZMod25 = (16 : ZMod 25) := by
    rw [hasseDet_def, Matrix.det_fin_two]
    exact (by decide : (6 : ZMod 25) * 11 - 5 * 10 = 16)
  have h_ig25 : IsIgusaNormalizedHasse 5 (serreTateKatzEval H_def25 φ25) := by
    rw [serreTateKatzEval_serreTateRuleOfFrame_self, hdet16, isIgusaNormalizedHasse_iff]
    intro ν
    have h16 : MvPowerSeries.C (16 : ZMod 25) +
        (5 : ZMod 25) • serreTateVar (ZMod 25) 2 1 0 0 - 1 =
        (5 : ZMod 25) • (MvPowerSeries.C (3 : ZMod 25) + serreTateVar (ZMod 25) 2 1 0 0) :=
      MvPowerSeries.ext fun μ ↦ by
        rw [map_sub, map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, map_add,
          MvPowerSeries.coeff_one, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
        split_ifs
        · ring
        · ring
    rw [h16, MvPowerSeries.coeff_smul]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  have hord25 : IsOrdinaryHasseSeries (serreTateKatzEval H_unit25 φ25) := by
    rw [serreTateKatzEval_serreTateRuleOfFrame_self]
    exact isOrdinaryHasseSeries_add_of_constantCoeff_eq_zero
      ((isOrdinaryHasseSeries_C_iff (2 : ZMod 25)).mpr ⟨⟨2, 13, by decide, by decide⟩, rfl⟩)
      ((mem_cmAugIdeal_iff _).mp (serreTateVar_mem_cmAugIdeal 0 0))
  refine ⟨⟨stdPelOrdinarySplitting 2 1 (prime_pow_eq_zero_zmod 5 2)⟩,
    (charSeriesKatzRule_single_aug_and_notMem_range_C 3 2 φ25 (0, 0)
      (by decide : ((2 : ℕ) : ZMod 25) ≠ 0) g25).2.2,
    seriesContentIdeal_charSeriesKatzRule_eq_top 3 2 φ25 _ _,
    (coeff_linear_charSeriesKatzRule_single 3 2 φ25 (0, 0) 2 g25).trans
      (hchar9 ▸ (by decide : (9 : ZMod 25) * (2 : ℕ) = 18)),
    ?_, fun φ ↦ serreTateKatzEval_canonicalSerreTateHasseLift_zmod_pow_eq_one 5
      (by decide : 1 ≤ 2) φ25 h_ig25 φ, ⟨hord25, ?_⟩⟩
  · have hν : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    refine (notMem_range_C_of_coeff_ne_zero hν ?_).2.2
    rw [serreTateKatzEval_serreTateRuleOfFrame_self, map_add, MvPowerSeries.coeff_C,
      ite_eq_right hν, zero_add, MvPowerSeries.coeff_smul, serreTateVar_def,
      MvPowerSeries.coeff_X, ite_eq_left rfl, mul_one]
    decide
  · simp only [serreTateKatzEval_hasseDivKatzRule_self, serreTateKatzEval_oneSerreTateRule]
    exact coeff_jet_hasseFormalDiv_C_add_var 0 0 (13 : ZMod 25) 6 22
      (serreTateKatzEval_serreTateRuleOfFrame_self 4 0 φ25 _) hord25
      (by decide) (by decide) (by decide)
/-- **Signature `(2, 2)` `ZMod 9`/`ℤ` synthesis** (`\label{thm:stc-sig21-sig22-witnesses}`). -/
theorem sig22ZMod9AndIntSerreTateSynthesis :
    let φ9 := stdPelIgusaFrame (ZMod 9) 2 2
    let β22 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 1) 2 + Finsupp.single (1, 0) 1
    let fChar9 := charSeriesKatzRule 2 2 φ9 β22
    let fTheta9 := coordLatticeThetaKatzRule 2 2 φ9 (1, 1)
      sumTwoSqNorm isCoerciveLatticeNorm_sumTwoSqNorm 1 (fun _ ↦ (1 : ZMod 9))
    let H9 : SerreTateKatzRule (ZMod 9) (Fin 2 → ZMod 9) (Fin 2 → ZMod 9) 2 2 2 0 :=
      serreTateRuleOfFrame 2 0 φ9 (MvPowerSeries.C 4 + serreTateVar (ZMod 9) 2 2 0 0)
    Nonempty (OrdinarySlopeSplitting (ZMod 9) (StdPelSpace (ZMod 9) 2 2) 3 2
      (stdPelFrob (ZMod 9) 2 2 3) (stdPelVerschiebung (ZMod 9) 2 2 3)) ∧
    Nat.card (pelCongruenceKer (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) 2 2) = 6561 ∧
    Function.Bijective
      (stdPelBilinForm ℤ 2 2 : StdPelSpace ℤ 2 2 →ₗ[ℤ] Module.Dual ℤ (StdPelSpace ℤ 2 2)) ∧
    serreTateKatzEval fChar9 φ9 ∉
      Set.range (MvPowerSeries.C : ZMod 9 →+* SerreTateRing (ZMod 9) 2 2) ∧
    seriesContentIdeal (serreTateKatzEval fChar9 φ9) = ⊤ ∧
    MvPowerSeries.coeff (Finsupp.single (1, 1) 1) (serreTateKatzEval fTheta9 φ9) = 4 ∧
    serreTateKatzEval fTheta9 φ9 ∉
      Set.range (MvPowerSeries.C : ZMod 9 →+* SerreTateRing (ZMod 9) 2 2) ∧
    ∃ h_ord : IsOrdinaryHasseSeries (serreTateKatzEval H9 φ9),
      let Q9 := hasseDivKatzRule φ9 H9 h_ord oneSerreTateRule
      MvPowerSeries.coeff 0 (serreTateKatzEval Q9 φ9) = 7 ∧
      MvPowerSeries.coeff (Finsupp.single (0, 0) 1) (serreTateKatzEval Q9 φ9) = 5 ∧
      MvPowerSeries.coeff (Finsupp.single (0, 0) 2) (serreTateKatzEval Q9 φ9) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let φ9 := stdPelIgusaFrame (ZMod 9) 2 2
  let β22 : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 1) 2 + Finsupp.single (1, 0) 1
  let H9 : SerreTateKatzRule (ZMod 9) (Fin 2 → ZMod 9) (Fin 2 → ZMod 9) 2 2 2 0 :=
    serreTateRuleOfFrame 2 0 φ9 (MvPowerSeries.C 4 + serreTateVar (ZMod 9) 2 2 0 0)
  have hcard9 : Nat.card (pelCongruenceKer (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) 2 2) =
      6561 := by
    simpa using natCard_pelCongruenceKer_zmod_pow 3 (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) 2 2
  have hth9 : ∑ _v ∈ energyShellFinset sumTwoSqNorm isCoerciveLatticeNorm_sumTwoSqNorm 1,
      (1 : ZMod 9) = 4 := by
    rw [Finset.sum_const, card_energyShellFinset_sumTwoSqNorm_one]
    decide
  have hord9 : IsOrdinaryHasseSeries (serreTateKatzEval H9 φ9) := by
    rw [serreTateKatzEval_serreTateRuleOfFrame_self]
    exact isOrdinaryHasseSeries_add_of_constantCoeff_eq_zero
      ((isOrdinaryHasseSeries_C_iff (4 : ZMod 9)).mpr ⟨⟨4, 7, by decide, by decide⟩, rfl⟩)
      ((mem_cmAugIdeal_iff _).mp (serreTateVar_mem_cmAugIdeal 0 0))
  refine ⟨⟨stdPelOrdinarySplitting 2 2 (prime_pow_eq_zero_zmod 3 2)⟩, hcard9,
    stdPelBilinForm_bijective ℤ 2 2, ?_,
    seriesContentIdeal_charSeriesKatzRule_eq_top 2 2 φ9 φ9 β22,
    by rw [coeff_single_coordLatticeThetaKatzRule, hth9],
    by
      simpa only [act_one] using coordLatticeThetaKatzRule_notMem_range_C 2 2 φ9 (1, 1)
        sumTwoSqNorm isCoerciveLatticeNorm_sumTwoSqNorm 1 (fun _ ↦ (1 : ZMod 9)) le_rfl
        (hth9 ▸ (by decide : (4 : ZMod 9) ≠ 0)) 1,
    ⟨hord9, ?_⟩⟩
  · have hν : Finsupp.single ((0 : Fin 2), (1 : Fin 2)) 1 ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    refine (notMem_range_C_of_coeff_ne_zero hν ?_).2.2
    rw [serreTateKatzEval_charSeriesKatzRule_self, serreTateCharSeries_eq_torusCharSeries,
      ← taylorCoeffAtOrigin_eq_coeff, taylorCoeffAtOrigin_single_one_torusCharSeries 0 1,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    decide
  · simp only [serreTateKatzEval_hasseDivKatzRule_self, serreTateKatzEval_oneSerreTateRule]
    exact coeff_jet_hasseFormalDiv_C_add_var 0 0 (7 : ZMod 9) 5 1
      (serreTateKatzEval_serreTateRuleOfFrame_self 2 0 φ9 _) hord9
      (by decide) (by decide) (by decide)
/-- **Sharpness Counterexample 1 (Supersingular CM-origin non-invertibility)**
(`\label{thm:stc-sharpness-counterexamples}`). -/
theorem supersingularOriginNonInvertibility {p : ℕ} (hp : 2 ≤ p) :
    let H_int : SerreTateRing ℤ 2 1 := MvPowerSeries.C (p : ℤ) + serreTateVar ℤ 2 1 0 0
    let H_mod25 : SerreTateRing (ZMod 25) 2 1 :=
      MvPowerSeries.C 5 + serreTateVar (ZMod 25) 2 1 0 0
    H_int ∉ Set.range (MvPowerSeries.C : ℤ →+* SerreTateRing ℤ 2 1) ∧
    ¬ IsOrdinaryHasseSeries H_int ∧ (¬ ∃ Q : SerreTateRing ℤ 2 1, H_int * Q = 1) ∧
    H_mod25 ∉ Set.range (MvPowerSeries.C : ZMod 25 →+* SerreTateRing (ZMod 25) 2 1) ∧
    ¬ IsOrdinaryHasseSeries H_mod25 ∧ (¬ ∃ Q : SerreTateRing (ZMod 25) 2 1, H_mod25 * Q = 1) := by
  let H_int : SerreTateRing ℤ 2 1 := MvPowerSeries.C (p : ℤ) + serreTateVar ℤ 2 1 0 0
  let H_mod25 : SerreTateRing (ZMod 25) 2 1 :=
    MvPowerSeries.C 5 + serreTateVar (ZMod 25) 2 1 0 0
  have hν : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hnot_int : ¬ IsOrdinaryHasseSeries H_int := by
    rw [isOrdinaryHasseSeries_iff]
    change ¬ IsUnit (MvPowerSeries.constantCoeff (MvPowerSeries.C (p : ℤ) + serreTateVar ℤ 2 1 0 0))
    rw [map_add, MvPowerSeries.constantCoeff_C, ← cmOriginEval_apply, cmOriginEval_serreTateVar,
      add_zero, Int.isUnit_iff]
    omega
  have hnot_25 : ¬ IsOrdinaryHasseSeries H_mod25 := by
    rw [isOrdinaryHasseSeries_iff]
    change ¬ IsUnit (MvPowerSeries.constantCoeff
      (MvPowerSeries.C (5 : ZMod 25) + serreTateVar (ZMod 25) 2 1 0 0))
    rw [map_add, MvPowerSeries.constantCoeff_C, ← cmOriginEval_apply, cmOriginEval_serreTateVar,
      add_zero]
    rintro ⟨u, hu⟩
    have h1 : (1 : ZMod 25) = 0 := by
      calc
        (1 : ZMod 25) = ((u ^ 2 * (u ^ 2)⁻¹ : (ZMod 25)ˣ) : ZMod 25) := by
          rw [mul_inv_cancel, Units.val_one]
        _ = 0 := by
          rw [Units.val_mul, Units.val_pow_eq_pow_val, hu,
            show (5 : ZMod 25) ^ 2 = 0 by decide, zero_mul]
    exact absurd h1 (by decide)
  refine ⟨(notMem_range_C_of_coeff_ne_zero hν ?_).2.2, hnot_int,
    fun ⟨Q, hQ⟩ ↦ hnot_int (isOrdinaryHasseSeries_of_isUnit (IsUnit.of_mul_eq_one Q hQ)),
    (notMem_range_C_of_coeff_ne_zero hν ?_).2.2, hnot_25,
    fun ⟨Q, hQ⟩ ↦ hnot_25 (isOrdinaryHasseSeries_of_isUnit (IsUnit.of_mul_eq_one Q hQ))⟩
  · change MvPowerSeries.coeff _ (MvPowerSeries.C (p : ℤ) + serreTateVar ℤ 2 1 0 0) ≠ 0
    rw [map_add, MvPowerSeries.coeff_C, ite_eq_right hν, zero_add, serreTateVar_def,
      MvPowerSeries.coeff_X, ite_eq_left rfl]
    exact one_ne_zero
  · change MvPowerSeries.coeff _ (MvPowerSeries.C (5 : ZMod 25) + serreTateVar (ZMod 25) 2 1 0 0) ≠
      0
    rw [map_add, MvPowerSeries.coeff_C, ite_eq_right hν, zero_add, serreTateVar_def,
      MvPowerSeries.coeff_X, ite_eq_left rfl]
    decide
/-- **Sharpness Counterexample 2 (Non-primitive torsion annihilation)**
(`\label{thm:stc-sharpness-counterexamples}`). -/
theorem nonPrimitiveTorsionAnnihilationZMod25 :
    let F_tors : SerreTateRing (ZMod 25) 2 1 :=
      (5 : ZMod 25) • serreTateCharSeries (Fin 2 × Fin 1) (ZMod 25) (Finsupp.single (0, 0) 1)
    let π25_5 := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)
    F_tors ≠ 0 ∧ F_tors ∉ Set.range (MvPowerSeries.C : ZMod 25 →+* SerreTateRing (ZMod 25) 2 1) ∧
    seriesContentIdeal F_tors = Ideal.span {(5 : ZMod 25)} ∧
    seriesContentIdeal F_tors ≠ ⊤ ∧ MvPowerSeries.map π25_5 F_tors = 0 := by
  let F_tors : SerreTateRing (ZMod 25) 2 1 :=
    (5 : ZMod 25) • serreTateCharSeries (Fin 2 × Fin 1) (ZMod 25) (Finsupp.single (0, 0) 1)
  let π25_5 := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)
  have hν : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hc1 : MvPowerSeries.coeff (Finsupp.single (0, 0) 1) F_tors = 5 := by
    change MvPowerSeries.coeff (Finsupp.single (0, 0) 1)
      ((5 : ZMod 25) • serreTateCharSeries (Fin 2 × Fin 1) (ZMod 25) (Finsupp.single (0, 0) 1)) = 5
    rw [MvPowerSeries.coeff_smul, coeff_serreTateCharSeries_self, mul_one]
  have hspan : seriesContentIdeal F_tors = Ideal.span {(5 : ZMod 25)} := by
    refine le_antisymm (seriesContentIdeal_le_iff.mpr fun ν ↦ ?_) ?_
    · change MvPowerSeries.coeff ν ((5 : ZMod 25) • _) ∈ Ideal.span {(5 : ZMod 25)}
      rw [MvPowerSeries.coeff_smul]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem, ← hc1]
      exact coeff_mem_seriesContentIdeal F_tors _
  have hmap0 : MvPowerSeries.map π25_5 F_tors = 0 := MvPowerSeries.ext fun ν ↦ by
    change π25_5 (MvPowerSeries.coeff ν ((5 : ZMod 25) • _)) = 0
    rw [MvPowerSeries.coeff_smul, map_mul, show π25_5 5 = 0 by decide, zero_mul]
  refine ⟨fun h0 ↦ absurd ((congrArg (MvPowerSeries.coeff (Finsupp.single (0, 0) 1)) h0).symm.trans
      hc1) (by decide),
    (notMem_range_C_of_coeff_ne_zero hν (hc1.symm ▸ (by decide : (5 : ZMod 25) ≠ 0))).2.2,
    hspan, ?_, hmap0⟩
  intro htop
  rw [hspan] at htop
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 25) ∈ _)
  have hmul := congrArg (fun x : ZMod 25 ↦ (5 : ZMod 25) * x) hk
  have h25 : (5 : ZMod 25) * (5 * k) = 0 := by
    rw [← mul_assoc, show (5 : ZMod 25) * 5 = 0 by decide, zero_mul]
  exact absurd (hmul.trans h25) (by decide)
/-- **Sharpness Counterexample 3 (Hyperbolic non-coercive shell divergence)**
(`\label{thm:stc-sharpness-counterexamples}`). -/
theorem hyperbolicNonCoerciveShellDivergence :
    {v : Fin 2 → ℤ | hyperbolicSplitForm v = 0}.Infinite ∧
    ¬ IsCoerciveLatticeNorm (fun v : Fin 2 → ℤ ↦ (hyperbolicSplitForm v).natAbs) := by
  refine ⟨infinite_zero_fiber_hyperbolic, fun hcoerc ↦ ?_⟩
  have hdiag0 : ((hyperbolicSplitForm (isotropicDiagEmbed 1)).natAbs) = 0 := by
    rw [hyperbolicSplitForm_isotropicDiagEmbed, Int.natAbs_zero]
  have h10 := congr_fun (hcoerc.eq_zero_iff.mp hdiag0) 0
  rw [isotropicDiagEmbed_apply_zero] at h10
  exact one_ne_zero h10

end ConcreteWitnessesAndSharpness

end UnitaryShimura.SerreTateCompletion
