/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheoryIndex
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Equivariant Roe Algebras, Localization Algebras, Higher Index, and the Coarse Novikov Conjecture

Higher-index infrastructure complementing
`PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov` under standard Lean axioms:
$\Gamma$-$X$-modules, equivariant Roe and localization $C^*$-algebras
($C^*(X)^\Gamma$, $C_L^*(X)^\Gamma$), evaluation at $t = 1$
(`PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex.localizationEval` and induced
$K_0$/$K_1$/operator $K$-theory maps), normalizing functions, the Wassermann idempotent, Kaplansky
orthogonalization retraction, even/odd higher and local higher indices, spectral-gap vanishing and
quantitative approximate eigenvectors, the open `CoarseNovikovConjecture` and
`LocalizationCoarseNovikovConjecture` predicates, and known cases from Baum--Connes and coarse
Baum--Connes.

## Main definitions

* `PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex.IsNondegenerateRep`,
  `IsStandardRep`, `localSubspace`, `HasRegularStabilizerRep`, `IsGammaXModule`,
  `IsAdmissibleGammaXModule`, `IsEquivariantOp`, `HasModulePropagationLE`,
  `HasFiniteModulePropagation`, `IsModuleLocallyCompact`: $\Gamma$-$X$-modules and module-level
  operator properties.
* Equivariant Roe and localization algebras and evaluation homomorphisms:
  `PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex.equivariantRoeSubalgebra`,
  `algebraicEquivariantRoeAlgebra`, `EquivariantRoeAlgebra`,
  `algebraicEquivariantLocalizationAlgebra`, `equivariantLocalizationSubalgebra`,
  `EquivariantLocalizationAlgebra`, `localizationEval`, `localizationEvalK0`, `localizationEvalK1`,
  `localizationEvalKTheory`.
* `PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex.IsNormalizingFunction`,
  `scaledNormalizingBorel`, `oddIndexCayleySymbol`, `stdNormalizingFunction`,
  `gapNormalizingFunction`, `wassermannIdempotent`, `kaplanskyProj`, `evenIndexOfIdempotent`:
  normalizing symbols, Wassermann idempotent, and Kaplansky retraction to $K_0$.
* `PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex.gradingEquiv`,
  `IsOddGradedOperator`, `upperRightBlock`, `lowerLeftBlock`, `HasWassermannDefectsIn`,
  `wassermannUnitization`, `evenHigherIndex`, `evenLocalHigherIndex`, `oddHigherIndex`,
  `oddLocalHigherIndex`: $\mathbb{Z}/2\mathbb{Z}$-graded operators and even/odd higher indices.
* `PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex.CoarseNovikovConjecture`,
  `IsCoveringIsometryLE`, `LocalizationCoarseNovikovConjecture`: open Coarse Novikov conjectures.

## Main results

* `localSubspace_univ_eq_top`, `IsGammaXModule.mem_localSubspace`, `HasModulePropagationLE.comp`,
  `eval_mem_equivariantRoeSubalgebra`, `isIdempotentElem_wassermannIdempotent`,
  `map_kaplanskyOrthogonalize`, `isStarProjection_kaplanskyProj`,
  `nonUnitalK0_map_evenIndexOfIdempotent`.
* `integral_realSpectralPVM_odd_anticomm`, `upperRightBlock_mul_lowerLeftBlock_of_sq_eq_one`,
  `isIdempotentElem_wassermannUnitization`, `oddDefect_ident`,
  `localizationEvalK0_evenLocalHigherIndex`, `localizationEvalK1_oddLocalHigherIndex`.
* `evenHigherIndex_eq_zero_of_spectralGap`, `oddHigherIndex_eq_zero_of_spectralGap`,
  `exists_unit_mem_spectralSubspace_of_evenHigherIndex_ne_zero`,
  `exists_unit_mem_spectralSubspace_of_oddHigherIndex_ne_zero`,
  `zero_mem_spectrum_of_forall_proj_Icc_ne_zero`.
* `coarseNovikovConjecture_of_coarseBaumConnesConjecture`,
  `coarseNovikovConjecture_of_lpCoarseEmbedding`,
  `strongNovikovConjecture_of_isATMenablyProper`,
  `strongNovikovConjecture_of_isWordHyperbolicGroup`.

## References

* G. Yu (1997), *Localization algebras and the coarse Baum--Connes conjecture*, K-Theory **11**(4),
  307--318, `doi:10.1023/a:1007766031161`.
* G. Yu (1998), *The Novikov conjecture for groups with finite asymptotic dimension*, Ann. of Math.
  (2) **147**(2), 325--355, `doi:10.2307/121011`.
* N. Higson and G. Kasparov (2001), *E-theory and KK-theory for groups which act properly and
  isometrically on Hilbert space*, Invent. Math. **144**(1), 23--74, `doi:10.1007/s002220000118`.
* I. Mineyev and G. Yu (2002), *The Baum--Connes conjecture for hyperbolic groups*, Invent. Math.
  **149**(1), 97--122, `doi:10.1007/s002220200214`.
* V. Lafforgue (2012), *La conjecture de Baum--Connes à coefficients pour les groupes
  hyperboliques*, J. Noncommut. Geom. **6**(1), 1--197, `doi:10.4171/jncg/89`.
* R. Willett and G. Yu (2020), *Higher Index Theory*, Cambridge Stud. Adv. Math. **189**,
  Cambridge Univ. Press, `doi:10.1017/9781108867351`.
-/

public section

namespace PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex

open Filter MeasureTheory Metric Set Topology TauCeti
open PaperLib.BaumConnes PaperLib.ClassifyingSpace PaperLib
open PaperLib.Analysis.CStarAlgebra.KasparovAssembly.StrongNovikov
open scoped BoundedContinuousFunction ComplexOrder InnerProductSpace Matrix NNReal ZeroAtInfty

universe u

/-! ## Section 1: $\Gamma$-$X$-Modules, Equivariant Roe Algebras, and Localization Algebras -/

section GammaXModules
variable {X Γ H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nondegeneracy of a $*$-representation $\varphi : C_0(X, \mathbb{C}) \to \mathcal{B}(H)$. -/
@[expose] def IsNondegenerateRep [TopologicalSpace X] (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  Dense (Submodule.span ℂ { v : H | ∃ (f : C₀(X, ℂ)) (ξ : H), v = φ f ξ } : Set H)

/-- Standardness (ampleness) of $\varphi$: no nonzero $f \in C_0(X, \mathbb{C})$ acts compactly. -/
@[expose] def IsStandardRep [TopologicalSpace X] (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ f : C₀(X, ℂ), f ≠ 0 → ¬ IsCompactOperator (φ f)

/-- Closed local Hilbert subspace $\overline{\mathrm{span}\,\varphi(C_0(U))H} \subseteq H$. -/
@[expose] def localSubspace [TopologicalSpace X] (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (U : Set X) :
    Submodule ℂ H :=
  (Submodule.span ℂ { v : H | ∃ (f : C₀(X, ℂ)) (ξ : H),
    Function.support f ⊆ U ∧ v = φ f ξ }).topologicalClosure

/-- For a nondegenerate representation $\varphi$, `localSubspace φ Set.univ = ⊤`. -/
theorem localSubspace_univ_eq_top [TopologicalSpace X] {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hnd : IsNondegenerateRep φ) : localSubspace φ Set.univ = ⊤ :=
  Submodule.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    change v ∈ closure (Submodule.span ℂ { w : H | ∃ (f : C₀(X, ℂ)) (ξ : H),
      Function.support f ⊆ Set.univ ∧ w = φ f ξ } : Set H)
    simpa [Set.subset_univ] using hnd v⟩

/-- Local regular stabilizer representation property of `(φ, π)` on $X$ for a discrete group
$\Gamma$: on every $\Gamma_x$-invariant open neighborhood $U$ of $x \in X$,
`localSubspace φ U` is $\Gamma_x$-invariant and unitarily equivalent as a $\Gamma_x$-rep to
$\ell^2(\Gamma_x, K)$ for an infinite-dimensional Hilbert space $K$. -/
@[expose] def HasRegularStabilizerRep [TopologicalSpace X] [Group Γ] [MulAction Γ X]
    (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (π : Γ →* unitary (H →L[ℂ] H)) : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    (∀ (g : MulAction.stabilizer Γ x) (y : X), y ∈ U → g.1 • y ∈ U) →
    ∃ (hinv : ∀ (g : MulAction.stabilizer Γ x) (ξ : localSubspace φ U),
        (π g.1 : H →L[ℂ] H) ξ.1 ∈ localSubspace φ U)
      (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K), ¬ FiniteDimensional ℂ K ∧
      ∃ (V : localSubspace φ U ≃ₗᵢ[ℂ] lp (fun _ : MulAction.stabilizer Γ x ↦ K) 2),
        ∀ (g : MulAction.stabilizer Γ x) (ξ : localSubspace φ U) (h : MulAction.stabilizer Γ x),
          V ⟨(π g.1 : H →L[ℂ] H) ξ.1, hinv g ξ⟩ h = V ξ (g⁻¹ * h)

/-- Covariance predicate making `(H, φ, π)` a **$\Gamma$-$X$-module** for a discrete group $\Gamma$
acting on $X$ by homeomorphisms. -/
@[expose]
def IsGammaXModule [TopologicalSpace X] [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (π : Γ →* unitary (H →L[ℂ] H)) : Prop :=
  ∀ (γ : Γ) (f : C₀(X, ℂ)) (ξ : H),
    (π γ : H →L[ℂ] H) (φ f ξ) =
      φ (f.comp (Homeomorph.smul γ⁻¹).toCocompactMap) ((π γ : H →L[ℂ] H) ξ)

/-- In a $\Gamma$-$X$-module, any $\gamma \in \Gamma$ preserving $U$ preserves
`localSubspace φ U`. -/
theorem IsGammaXModule.mem_localSubspace [TopologicalSpace X] [Group Γ] [MulAction Γ X]
    [ContinuousConstSMul Γ X] {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    {π : Γ →* unitary (H →L[ℂ] H)} (hcov : IsGammaXModule φ π) {U : Set X} {γ : Γ}
    (hU : ∀ y : X, y ∈ U → γ • y ∈ U) {ξ : H} (hξ : ξ ∈ localSubspace φ U) :
    (π γ : H →L[ℂ] H) ξ ∈ localSubspace φ U := by
  refine closure_minimal (fun v hv ↦ ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage (π γ : H →L[ℂ] H).continuous) hξ
  induction hv using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨f, η, hf, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, hcov γ f η]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨_, _, fun y hy ↦ by simpa [smul_inv_smul] using hU (γ⁻¹ • y) (hf hy), rfl⟩)
  | zero =>
    change (π γ : H →L[ℂ] H) 0 ∈ localSubspace φ U
    rw [map_zero]; exact (localSubspace φ U).zero_mem
  | add x y _ _ hx hy =>
    change (π γ : H →L[ℂ] H) (x + y) ∈ localSubspace φ U
    rw [map_add]; exact (localSubspace φ U).add_mem hx hy
  | smul c x _ hx =>
    change (π γ : H →L[ℂ] H) (c • x) ∈ localSubspace φ U
    rw [map_smul]; exact (localSubspace φ U).smul_mem c hx

/-- An **admissible $\Gamma$-$X$-module** for a discrete group $\Gamma$ acting on $X$ by
homeomorphisms: covariant, nondegenerate, standard, with local regular stabilizer
representations. -/
@[expose] def IsAdmissibleGammaXModule [TopologicalSpace X] [Group Γ] [MulAction Γ X]
    [ContinuousConstSMul Γ X]
    (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (π : Γ →* unitary (H →L[ℂ] H)) : Prop :=
  IsGammaXModule φ π ∧ IsNondegenerateRep φ ∧ IsStandardRep φ ∧ HasRegularStabilizerRep φ π

/-- $\Gamma$-equivariance of $T \in \mathcal{B}(H)$. -/
@[expose] def IsEquivariantOp [Group Γ] (π : Γ →* unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ γ : Γ, (π γ : H →L[ℂ] H).comp T = T.comp (π γ : H →L[ℂ] H)

theorem IsEquivariantOp.star_op [Group Γ] {π : Γ →* unitary (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hT : IsEquivariantOp π T) : IsEquivariantOp π (star T) := fun γ ↦ by
  change (π γ : H →L[ℂ] H) * star T = star T * (π γ : H →L[ℂ] H)
  have hs : star T * star (π γ : H →L[ℂ] H) = star (π γ : H →L[ℂ] H) * star T := by
    simpa [star_mul] using congrArg star (show (π γ : H →L[ℂ] H) * T = T * _ from hT γ)
  rw [← mul_one ((π γ : H →L[ℂ] H) * star T), ← Unitary.star_mul_self_of_mem (π γ).2, ← mul_assoc,
    mul_assoc (π γ : H →L[ℂ] H), hs, ← mul_assoc, Unitary.mul_star_self_of_mem (π γ).2, one_mul]

section ModulePropagationAndCompactness
variable [PseudoMetricSpace X] {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- $T \in \mathcal{B}(H)$ has **module propagation at most $R$** with respect to $\varphi$. -/
@[expose]
def HasModulePropagationLE (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (R : ℝ) (T : H →L[ℂ] H) : Prop :=
  0 ≤ R ∧ ∀ (f g : C₀(X, ℂ)), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, R < dist x y) →
    (φ f).comp (T.comp (φ g)) = 0

/-- $T \in \mathcal{B}(H)$ has **finite module propagation** with respect to $\varphi$. -/
@[expose]
def HasFiniteModulePropagation (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∃ R : ℝ, HasModulePropagationLE φ R T

/-- $T \in \mathcal{B}(H)$ is **module locally compact** with respect to $\varphi$. -/
@[expose] def IsModuleLocallyCompact (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ f : C₀(X, ℂ), HasCompactSupport f →
    IsCompactOperator ((φ f).comp T) ∧ IsCompactOperator (T.comp (φ f))

private lemma tsupport_star_c0 (h : C₀(X, ℂ)) : tsupport (star h) = tsupport h := by
  change closure (Function.support fun x ↦ star (h x)) = closure (Function.support fun x ↦ h x)
  congr 1; ext x; simp [Function.mem_support]

theorem HasModulePropagationLE.mono {R₁ R₂ : ℝ} {T : H →L[ℂ] H}
    (hT : HasModulePropagationLE φ R₁ T) (hR : R₁ ≤ R₂) : HasModulePropagationLE φ R₂ T :=
  ⟨hT.1.trans hR, fun f g hfg ↦ hT.2 f g fun x hx y hy ↦ lt_of_le_of_lt hR (hfg x hx y hy)⟩

theorem hasModulePropagationLE_zero (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    HasModulePropagationLE φ 0 0 := ⟨le_rfl, fun _ _ _ ↦ by simp⟩

theorem HasModulePropagationLE.add {R₁ R₂ : ℝ} {T S : H →L[ℂ] H}
    (hT : HasModulePropagationLE φ R₁ T) (hS : HasModulePropagationLE φ R₂ S) :
    HasModulePropagationLE φ (max R₁ R₂) (T + S) :=
  ⟨le_max_of_le_left hT.1, fun f g hfg ↦ by
    change φ f * ((T + S) * φ g) = 0
    rw [add_mul, mul_add,
      show φ f * (T * φ g) = 0 from hT.2 f g fun x hx y hy ↦ (le_max_left _ _).trans_lt <|
        hfg x hx y hy,
      show φ f * (S * φ g) = 0 from hS.2 f g fun x hx y hy ↦ (le_max_right _ _).trans_lt <|
        hfg x hx y hy,
      add_zero]⟩

theorem HasModulePropagationLE.smul {R : ℝ} {T : H →L[ℂ] H}
    (hT : HasModulePropagationLE φ R T) (c : ℂ) : HasModulePropagationLE φ R (c • T) :=
  ⟨hT.1, fun f g hfg ↦ by
    change φ f * ((c • T) * φ g) = 0
    rw [smul_mul_assoc, mul_smul_comm, show φ f * (T * φ g) = 0 from hT.2 f g hfg, smul_zero]⟩

theorem HasModulePropagationLE.star_op {R : ℝ} {T : H →L[ℂ] H}
    (hT : HasModulePropagationLE φ R T) : HasModulePropagationLE φ R (star T) :=
  ⟨hT.1, fun f g hfg ↦ by
    have h0 := hT.2 (star g) (star f) fun x hx y hy ↦
      dist_comm x y ▸ hfg y (tsupport_star_c0 f ▸ hy) x (tsupport_star_c0 g ▸ hx)
    change φ f * (star T * φ g) = 0
    simpa [star_mul, map_star, mul_assoc] using
      congrArg star (show φ (star g) * (T * φ (star f)) = 0 from h0)⟩

theorem isModuleLocallyCompact_of_isCompactOperator (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : IsCompactOperator T) : IsModuleLocallyCompact φ T :=
  fun f _ ↦ ⟨hT.clm_comp (φ f), hT.comp_clm (φ f)⟩

theorem IsModuleLocallyCompact.star_op {T : H →L[ℂ] H} (hT : IsModuleLocallyCompact φ T) :
    IsModuleLocallyCompact φ (star T) := fun f hf ↦ by
  have hfs : HasCompactSupport (star f) := by simpa [HasCompactSupport, tsupport_star_c0] using hf
  have h1 : (φ f).comp (star T) = star (T.comp (φ (star f))) := by
    change φ f * star T = star (T * φ (star f)); rw [star_mul, map_star, star_star]
  have h2 : (star T).comp (φ f) = star ((φ (star f)).comp T) := by
    change star T * φ f = star (φ (star f) * T); rw [star_mul, map_star, star_star]
  exact ⟨h1 ▸ (hT (star f) hfs).2.star, h2 ▸ (hT (star f) hfs).1.star⟩

end ModulePropagationAndCompactness

section NondegenerateRepZero
variable [TopologicalSpace X]

private lemma eq_zero_of_forall_rep_apply_eq_zero {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hnd : IsNondegenerateRep φ) {v : H} (hv : ∀ k : C₀(X, ℂ), φ k v = 0) : v = 0 :=
  inner_self_eq_zero.mp <| closure_minimal (fun w hw ↦ by
    change ⟪w, v⟫_ℂ = 0
    induction hw using Submodule.span_induction with
    | mem _ hu => rcases hu with ⟨k, _, rfl⟩; rw [← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hv (star k), inner_zero_right]
    | zero => exact inner_zero_left v
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero])
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (hnd v)

end NondegenerateRepZero

section ProperMetricPropagationComp
variable [MetricSpace X] [ProperSpace X]

private lemma exists_compactSupport_approx_c0 (f : C₀(X, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C₀(X, ℂ), HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧ ‖f - g‖ ≤ ε := by
  rcases isEmpty_or_nonempty X with _ | hNe
  · exact ⟨0, by simp [HasCompactSupport, tsupport], by simp [tsupport], by
      rw [sub_zero, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le hε.le]; exact fun x ↦ (IsEmpty.false x).elim⟩
  obtain ⟨x₀⟩ := hNe
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.mp ((Metric.tendsto_nhds.mp (zero_at_infty f)) ε hε)
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall x₀
  let R' := max R 0; let η : X → ℝ := fun z ↦ max 0 (min 1 (R' + 1 - dist z x₀))
  have hg_cs : HasCompactSupport (fun z ↦ (η z : ℂ) * f z) :=
    (isCompact_closedBall x₀ (R' + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz ↦ by
        rw [mem_closedBall]; by_contra hgt; push Not at hgt
        exact hz (by simp [η, min_eq_right (by linarith : R' + 1 - dist z x₀ ≤ 1),
          max_eq_left (by linarith : R' + 1 - dist z x₀ ≤ 0)])) isClosed_closedBall)
  refine ⟨⟨⟨_, (Complex.continuous_ofReal.comp (by dsimp only [η]; fun_prop)).mul f.continuous⟩,
      hg_cs.is_zero_at_infty⟩, hg_cs,
    closure_minimal (fun z hz ↦ subset_tsupport f fun h0 ↦ hz (by simp [h0])) isClosed_closure, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hε.le]
  intro z; change ‖f z - (η z : ℂ) * f z‖ ≤ ε
  rw [show f z - (η z : ℂ) * f z = ((1 - η z : ℝ) : ℂ) * f z by push_cast; ring, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))]
  by_cases hz : z ∈ closedBall x₀ R'
  · rw [show η z = 1 by simp [η, min_eq_left (by linarith [mem_closedBall.mp hz] :
        1 ≤ R' + 1 - dist z x₀)], sub_self, zero_mul]; exact hε.le
  · have hfz : ‖f z‖ < ε := by
      simpa [dist_zero_right] using
        hKf fun hm ↦ hz (mem_closedBall.mpr ((mem_closedBall.mp (hKR hm)).trans (le_max_left R 0)))
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self 1 (le_max_left _ _ : 0 ≤ η z))).trans hfz.le

private lemma hasModulePropagationLE_comp_of_compactSupport
    {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hnd : IsNondegenerateRep φ) {R₁ R₂ : ℝ} {T S : H →L[ℂ] H}
    (hT : HasModulePropagationLE φ R₁ T) (hS : HasModulePropagationLE φ R₂ S)
    {f g : C₀(X, ℂ)} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfg : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, R₁ + R₂ < dist x y) :
    (φ f).comp ((T.comp S).comp (φ g)) = 0 := by
  by_cases hf0 : f = 0; · simp [hf0]
  by_cases hg0 : g = 0; · simp [hg0]
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp (DFunLike.coe_injective.ne hf0)
  obtain ⟨y₁, hy₁⟩ := Function.ne_iff.mp (DFunLike.coe_injective.ne hg0)
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := (hf.prod hg).exists_isMinOn
    ⟨(x₁, y₁), subset_tsupport f hx₁, subset_tsupport g hy₁⟩ continuous_dist.continuousOn
  have hm_gt : R₁ + R₂ < dist x₀ y₀ := hfg x₀ hx₀ y₀ hy₀
  let δ := (dist x₀ y₀ - (R₁ + R₂)) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let K₂ := tsupport g; let η : X → ℝ := fun z ↦ max 0 (min 1 ((R₂ + 2 * δ - infDist z K₂) / δ))
  have hh_supp : tsupport (fun z : X ↦ (η z : ℂ)) ⊆ { z | infDist z K₂ ≤ R₂ + 2 * δ } :=
    closure_minimal (fun z hz ↦ by
      change infDist z K₂ ≤ R₂ + 2 * δ; by_contra hgt; push Not at hgt
      have hneg := div_nonpos_of_nonpos_of_nonneg (show R₂ + 2 * δ - infDist z K₂ ≤ 0 by linarith)
        hδ.le
      exact hz (by simp [η, min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]))
      (isClosed_le (continuous_infDist_pt K₂) continuous_const)
  have hh_cs : HasCompactSupport (fun z : X ↦ (η z : ℂ)) := by
    obtain ⟨M, hM⟩ := hg.isBounded.subset_closedBall y₁
    have hsub : { z | infDist z K₂ ≤ R₂ + 2 * δ } ⊆ closedBall y₁ (M + R₂ + 2 * δ) :=
      fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := hg.exists_infDist_eq_dist ⟨y₁, subset_tsupport g hy₁⟩ z
        have hz' : infDist z (tsupport g) ≤ R₂ + 2 * δ := hz
        exact mem_closedBall.mpr ((dist_triangle z y y₁).trans
          (by linarith [mem_closedBall.mp (hM hy), hzy]))
    exact ((isBounded_closedBall (x := y₁) (r := M + R₂ + 2 * δ)).subset hsub).isCompact_closure
      |>.of_isClosed_subset isClosed_closure (hh_supp.trans subset_closure)
  let h : C₀(X, ℂ) := ⟨⟨fun z ↦ (η z : ℂ), Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_infDist_pt K₂)).div_const δ)))⟩,
    hh_cs.is_zero_at_infty⟩
  have hleft : φ f * (T * φ h) = 0 := hT.2 f h fun x hx z hz ↦ by
    obtain ⟨y, hy, hzy⟩ := hg.exists_infDist_eq_dist ⟨y₁, subset_tsupport g hy₁⟩ z
    have hle : dist x₀ y₀ ≤ dist x y := hmin (Set.mk_mem_prod hx hy)
    have hz' : infDist z K₂ ≤ R₂ + 2 * δ := hh_supp hz
    dsimp only [δ, K₂] at hz' ⊢; linarith [dist_triangle x z y, hzy]
  have habsorb : φ h * (S * φ g) = S * φ g := ContinuousLinearMap.ext fun ξ ↦
    (sub_eq_zero.mp (eq_zero_of_forall_rep_apply_eq_zero hnd fun k ↦ by
      have hk_supp : tsupport (k - k * h) ⊆ { z | R₂ + δ ≤ infDist z K₂ } :=
        closure_minimal (fun z hz ↦ by
          change R₂ + δ ≤ infDist z K₂; by_contra hlt; push Not at hlt
          have hη : η z = 1 := by
            simp [η, min_eq_left
              ((one_le_div hδ).mpr (by linarith : δ ≤ R₂ + 2 * δ - infDist z K₂))]
          exact hz (by change k z - k z * (η z : ℂ) = 0; simp [hη]))
          (isClosed_le continuous_const (continuous_infDist_pt K₂))
      have hS0 := hS.2 (k - k * h) g fun z hz y hy ↦ by
        have hz' : R₂ + δ ≤ infDist z K₂ := hk_supp hz
        dsimp only [K₂] at hz'; linarith [hδ, infDist_le_dist_of_mem (x := z) hy]
      simpa [map_sub, map_mul, ContinuousLinearMap.comp_apply, sub_apply] using
        DFunLike.congr_fun hS0 ξ)).symm
  change φ f * (T * S * φ g) = 0
  rw [mul_assoc T, ← habsorb, ← mul_assoc T, ← mul_assoc (φ f), hleft, zero_mul]

/-- Composition adds propagation bounds on a proper metric space for nondegenerate $\varphi$. -/
theorem HasModulePropagationLE.comp {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hnd : IsNondegenerateRep φ) {R₁ R₂ : ℝ} {T S : H →L[ℂ] H}
    (hT : HasModulePropagationLE φ R₁ T) (hS : HasModulePropagationLE φ R₂ S) :
    HasModulePropagationLE φ (R₁ + R₂) (T.comp S) := by
  refine ⟨add_nonneg hT.1 hS.1, fun f g hfg ↦ norm_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))⟩
  rw [zero_add]
  let M := ‖T.comp S‖ * (‖f‖ + ‖g‖ + 1) + 1; have hM : 0 < M := by positivity
  obtain ⟨f', hf'_cs, hf'_sub, hf'_err⟩ :=
    exists_compactSupport_approx_c0 f (min (ε / (2 * M)) 1) (lt_min (by positivity) zero_lt_one)
  obtain ⟨g', hg'_cs, hg'_sub, hg'_err⟩ :=
    exists_compactSupport_approx_c0 g (min (ε / (2 * M)) 1) (lt_min (by positivity) zero_lt_one)
  have h0 : φ f' * (T.comp S * φ g') = 0 := hasModulePropagationLE_comp_of_compactSupport hnd hT hS
    hf'_cs hg'_cs fun x hx y hy ↦ hfg x (hf'_sub hx) y (hg'_sub hy)
  have hbn (a b : C₀(X, ℂ)) : ‖φ a * (T.comp S * φ b)‖ ≤ ‖a‖ * (‖T.comp S‖ * ‖b‖) :=
    (norm_mul_le _ _).trans <| mul_le_mul (NonUnitalStarAlgHom.norm_apply_le φ a)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le φ b)
        (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
  have hf'_le : ‖f'‖ ≤ ‖f‖ + 1 := by
    linarith [norm_sub_norm_le f' f, norm_sub_rev f' f, hf'_err.trans (min_le_right _ _)]
  have hb1 := (hbn (f - f') g).trans (mul_le_mul_of_nonneg_right
    (hf'_err.trans (min_le_left _ _)) (by positivity))
  have hb2 := (hbn f' (g - g')).trans (mul_le_mul hf'_le (mul_le_mul_of_nonneg_left
    (hg'_err.trans (min_le_left _ _)) (norm_nonneg _)) (by positivity) (by positivity))
  have hMeq : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM.ne']
  have hMle := mul_le_mul_of_nonneg_left (by linarith : ‖T.comp S‖ * (‖f‖ + ‖g‖ + 1) ≤ M)
    (show 0 ≤ ε / (2 * M) by positivity)
  change ‖φ f * (T.comp S * φ g)‖ ≤ ε
  rw [show φ f * (T.comp S * φ g) = φ (f - f') * (T.comp S * φ g) + φ f' * (T.comp S * φ (g - g'))
    by rw [map_sub, map_sub, sub_mul, mul_sub, mul_sub, h0, sub_zero, sub_add_cancel]]
  linarith [(norm_add_le _ _).trans (add_le_add hb1 hb2)]

/-! ### Equivariant Roe Algebra $C^*(X)^\Gamma$ and Localization Algebra $C_L^*(X)^\Gamma$ -/

theorem uniformContinuous_mul_of_bcf {α A : Type*} [PseudoMetricSpace α] [NonUnitalNormedRing A]
    {u v : α →ᵇ A} (hu : UniformContinuous u) (hv : UniformContinuous v) :
    UniformContinuous (u * v) := by
  rw [Metric.uniformContinuous_iff] at hu hv ⊢; intro ε hε
  let M := ‖u‖ + ‖v‖ + 1; have hM : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, huδ⟩ := hu (ε / (2 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, hvδ⟩ := hv (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hst ↦ ?_⟩
  have h1 : ‖u s - u t‖ < ε / (2 * M) := by
    simpa [dist_eq_norm] using huδ (hst.trans_le (min_le_left _ _))
  have h2 : ‖v s - v t‖ < ε / (2 * M) := by
    simpa [dist_eq_norm] using hvδ (hst.trans_le (min_le_right _ _))
  rw [dist_eq_norm]; change ‖u s * v s - u t * v t‖ < ε
  rw [show u s * v s - u t * v t = (u s - u t) * v s + u t * (v s - v t) by noncomm_ring]
  have hb :=
    ((norm_add_le ((u s - u t) * v s) (u t * (v s - v t))).trans
      (add_le_add (norm_mul_le (u s - u t) (v s)) (norm_mul_le (u t) (v s - v t)))).trans
    (add_le_add (mul_le_mul h1.le (v.norm_coe_le_norm s) (norm_nonneg _) (by positivity))
      (mul_le_mul (u.norm_coe_le_norm t) h2.le (norm_nonneg _) (norm_nonneg _)))
  have heq : (ε / (2 * M)) * M = ε / 2 := by field_simp [hM.ne']
  have hlt := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith : ‖u‖ + ‖v‖ < M)
    (by positivity : 0 < ε / (2 * M))
  linarith

section RoeAndLocalization
variable [Group Γ] (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (π : Γ →* unitary (H →L[ℂ] H))
  (hnd : IsNondegenerateRep φ)

/-- Algebraic equivariant Roe $*$-algebra $\mathbb{C}[X]^\Gamma \subseteq \mathcal{B}(H)$. -/
@[expose] noncomputable def algebraicEquivariantRoeAlgebra :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := { T | IsEquivariantOp π T ∧ HasFiniteModulePropagation φ T ∧
    IsModuleLocallyCompact φ T }
  zero_mem' := ⟨fun _ ↦ by simp, ⟨0, hasModulePropagationLE_zero φ⟩,
    fun _ _ ↦ by simp [isCompactOperator_zero]⟩
  add_mem' {a b} hT hS := ⟨fun γ ↦ by
      change (π γ : H →L[ℂ] H) * (a + b) = (a + b) * _
      rw [mul_add, add_mul, show _ * a = a * _ from hT.1 γ, show _ * b = b * _ from hS.1 γ],
    let ⟨_, h₁⟩ := hT.2.1; let ⟨_, h₂⟩ := hS.2.1; ⟨_, h₁.add h₂⟩,
    fun f hf ↦ ⟨(ContinuousLinearMap.comp_add (φ f) a b).symm ▸
        (hT.2.2 f hf).1.add (hS.2.2 f hf).1,
      (ContinuousLinearMap.add_comp a b (φ f)).symm ▸
        (hT.2.2 f hf).2.add (hS.2.2 f hf).2⟩⟩
  mul_mem' {a b} hT hS := ⟨fun γ ↦ by
      change (π γ : H →L[ℂ] H) * (a * b) = (a * b) * _
      rw [← mul_assoc, show _ * a = a * _ from hT.1 γ, mul_assoc,
        show _ * b = b * _ from hS.1 γ, ← mul_assoc],
    let ⟨_, h₁⟩ := hT.2.1; let ⟨_, h₂⟩ := hS.2.1; ⟨_, h₁.comp hnd h₂⟩,
    fun f hf ↦ ⟨(ContinuousLinearMap.comp_assoc (φ f) a b).symm ▸ (hT.2.2 f hf).1.comp_clm b,
      (ContinuousLinearMap.comp_assoc a b (φ f)) ▸ (hS.2.2 f hf).2.clm_comp a⟩⟩
  smul_mem' c {a} hT := ⟨fun γ ↦ by
      change (π γ : H →L[ℂ] H) * (c • a) = (c • a) * _
      rw [mul_smul_comm, smul_mul_assoc, show _ * a = a * _ from hT.1 γ],
    let ⟨_, hR⟩ := hT.2.1; ⟨_, hR.smul c⟩,
    fun f hf ↦ ⟨(ContinuousLinearMap.comp_smul (φ f) c a).symm ▸ (hT.2.2 f hf).1.smul c,
      (ContinuousLinearMap.smul_comp c a (φ f)).symm ▸ (hT.2.2 f hf).2.smul c⟩⟩
  star_mem' hT := ⟨hT.1.star_op, let ⟨_, hR⟩ := hT.2.1; ⟨_, hR.star_op⟩, hT.2.2.star_op⟩

local notation "algRoe" => algebraicEquivariantRoeAlgebra φ π hnd
/-- The **equivariant Roe $C^*$-subalgebra** $C^*(X)^\Gamma \subseteq \mathcal{B}(H)$. -/
@[expose] noncomputable def equivariantRoeSubalgebra : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) :=
  (algRoe).topologicalClosure
instance instIsClosedEquivariantRoeSubalgebra :
    IsClosed (equivariantRoeSubalgebra φ π hnd : Set (H →L[ℂ] H)) :=
  (algRoe).isClosed_topologicalClosure

/-- The **equivariant Roe $C^*$-algebra** $C^*(X)^\Gamma$, inheriting `NonUnitalCStarAlgebra`. -/
abbrev EquivariantRoeAlgebra : Type u := ↥(equivariantRoeSubalgebra φ π hnd)
instance instStarOrderedRingEquivariantRoeAlgebra :
    StarOrderedRing (EquivariantRoeAlgebra φ π hnd) :=
  Subtype.starOrderedRing (𝕜 := ℂ) (equivariantRoeSubalgebra φ π hnd)

/-- The **algebraic equivariant localization $*$-algebra** $\mathbb{C}_L[X]^\Gamma$. -/
@[expose] noncomputable def algebraicEquivariantLocalizationAlgebra :
    NonUnitalStarSubalgebra ℂ (Ici (1 : ℝ) →ᵇ (H →L[ℂ] H)) where
  carrier := { u | UniformContinuous u ∧ (∀ t : Ici (1 : ℝ), u t ∈ algRoe) ∧
      (∃ R : ℝ, ∀ t : Ici (1 : ℝ), HasModulePropagationLE φ R (u t)) ∧
      (∀ ε > 0, ∃ T ≥ (1 : ℝ), ∀ t : Ici (1 : ℝ), T ≤ t.1 → HasModulePropagationLE φ ε (u t)) }
  zero_mem' := ⟨uniformContinuous_const, fun _ ↦ (algRoe).zero_mem,
    ⟨0, fun _ ↦ hasModulePropagationLE_zero φ⟩,
    fun _ hε ↦ ⟨1, le_rfl, fun _ _ ↦ (hasModulePropagationLE_zero φ).mono hε.le⟩⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, fun t ↦ (algRoe).add_mem (hu.2.1 t) (hv.2.1 t),
    let ⟨_, h₁⟩ := hu.2.2.1; let ⟨_, h₂⟩ := hv.2.2.1; ⟨_, fun t ↦ (h₁ t).add (h₂ t)⟩,
    fun ε hε ↦ let ⟨T₁, hT₁, h1⟩ := hu.2.2.2 ε hε; let ⟨T₂, _, h2⟩ := hv.2.2.2 ε hε
      ⟨max T₁ T₂, le_max_of_le_left hT₁, fun t ht ↦ by
        simpa [max_self] using (h1 t ((le_max_left _ _).trans ht)).add
          (h2 t ((le_max_right _ _).trans ht))⟩⟩
  mul_mem' hu hv := ⟨uniformContinuous_mul_of_bcf hu.1 hv.1,
    fun t ↦ (algRoe).mul_mem (hu.2.1 t) (hv.2.1 t),
    let ⟨_, h₁⟩ := hu.2.2.1; let ⟨_, h₂⟩ := hv.2.2.1; ⟨_, fun t ↦ (h₁ t).comp hnd (h₂ t)⟩,
    fun ε hε ↦ let ⟨T₁, hT₁, h1⟩ := hu.2.2.2 (ε / 2) (by positivity)
      let ⟨T₂, _, h2⟩ := hv.2.2.2 (ε / 2) (by positivity)
      ⟨max T₁ T₂, le_max_of_le_left hT₁, fun t ht ↦ add_halves ε ▸
        (h1 t ((le_max_left _ _).trans ht)).comp hnd (h2 t ((le_max_right _ _).trans ht))⟩⟩
  smul_mem' c _ hu := ⟨(uniformContinuous_const_smul c).comp hu.1,
    fun t ↦ (algRoe).smul_mem c (hu.2.1 t), let ⟨_, hR⟩ := hu.2.2.1; ⟨_, fun t ↦ (hR t).smul c⟩,
    fun ε hε ↦ let ⟨T, hT, h1⟩ := hu.2.2.2 ε hε; ⟨T, hT, fun t ht ↦ (h1 t ht).smul c⟩⟩
  star_mem' hu := ⟨(starNormedAddGroupHom (E := H →L[ℂ] H)).lipschitzWith.uniformContinuous.comp
    hu.1, fun t ↦ star_mem (hu.2.1 t), let ⟨_, hR⟩ := hu.2.2.1; ⟨_, fun t ↦ (hR t).star_op⟩,
    fun ε hε ↦ let ⟨T, hT, h1⟩ := hu.2.2.2 ε hε; ⟨T, hT, fun t ht ↦ (h1 t ht).star_op⟩⟩

local notation "algLoc" => algebraicEquivariantLocalizationAlgebra φ π hnd
/-- The **equivariant localization $C^*$-subalgebra** $C_L^*(X)^\Gamma$. -/
@[expose] noncomputable def equivariantLocalizationSubalgebra :
    NonUnitalStarSubalgebra ℂ (Ici (1 : ℝ) →ᵇ (H →L[ℂ] H)) := (algLoc).topologicalClosure
instance instIsClosedEquivariantLocalizationSubalgebra :
    IsClosed (equivariantLocalizationSubalgebra φ π hnd : Set (Ici (1 : ℝ) →ᵇ (H →L[ℂ] H))) :=
  (algLoc).isClosed_topologicalClosure

/-- The **equivariant localization $C^*$-algebra** $C_L^*(X)^\Gamma$. -/
abbrev EquivariantLocalizationAlgebra : Type u := ↥(equivariantLocalizationSubalgebra φ π hnd)

theorem eval_mem_equivariantRoeSubalgebra {u : Ici (1 : ℝ) →ᵇ (H →L[ℂ] H)}
    (hu : u ∈ equivariantLocalizationSubalgebra φ π hnd) (t : Ici (1 : ℝ)) :
    u t ∈ equivariantRoeSubalgebra φ π hnd := by
  have hev : Continuous (fun v : Ici (1 : ℝ) →ᵇ (H →L[ℂ] H) ↦ v t) :=
    LipschitzWith.continuous (K := 1) fun v w ↦ by
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_eq_norm, dist_eq_norm]
      simpa using (v - w).norm_coe_le_norm t
  exact closure_minimal (fun v (hv : v ∈ algLoc) ↦
    NonUnitalStarSubalgebra.le_topologicalClosure algRoe (hv.2.1 t))
    ((instIsClosedEquivariantRoeSubalgebra φ π hnd).preimage hev) hu

/-- Evaluation-at-$1$ $*$-homomorphism $\mathrm{ev} : C_L^*(X)^\Gamma \to C^*(X)^\Gamma$. -/
@[expose] noncomputable def localizationEval :
    EquivariantLocalizationAlgebra φ π hnd →⋆ₙₐ[ℂ] EquivariantRoeAlgebra φ π hnd where
  toFun u := ⟨u.1 ⟨1, le_rfl⟩, eval_mem_equivariantRoeSubalgebra φ π hnd u.2 ⟨1, le_rfl⟩⟩
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp, grind =] theorem localizationEval_apply_val (u : EquivariantLocalizationAlgebra φ π hnd) :
    (localizationEval φ π hnd u).1 = u.1 ⟨1, le_rfl⟩ := rfl

/-- Evaluation homomorphism on concrete $K_0$. -/
@[expose] noncomputable def localizationEvalK0 :
    CStarAlgebra.NonUnitalK0 (EquivariantLocalizationAlgebra φ π hnd) →+
      CStarAlgebra.NonUnitalK0 (EquivariantRoeAlgebra φ π hnd) :=
  CStarAlgebra.NonUnitalK0.map (localizationEval φ π hnd)

/-- Evaluation homomorphism on concrete $K_1$. -/
@[expose] noncomputable def localizationEvalK1 :
    CStarAlgebra.NonUnitalK1 (EquivariantLocalizationAlgebra φ π hnd) →+
      CStarAlgebra.NonUnitalK1 (EquivariantRoeAlgebra φ π hnd) :=
  CStarAlgebra.NonUnitalK1.map (localizationEval φ π hnd)

/-- Induced homomorphism on Kasparov operator $K$-theory ($i \in \{0, 1\}$). -/
@[expose] noncomputable def localizationEvalKTheory (prod : KKProductFamily.{u, 0} PUnit.{1})
    (hRoe : IsSigmaUnitalCStarAlgebra (EquivariantRoeAlgebra φ π hnd)) (i : Fin 2) :
    @OperatorKTheory.{u} i (EquivariantLocalizationAlgebra φ π hnd) _
        (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _) →+
      OperatorKTheory.{u} i (EquivariantRoeAlgebra φ π hnd) :=
  let _ := CStarAlgebra.spectralOrder (EquivariantLocalizationAlgebra φ π hnd)
  let _ := CStarAlgebra.spectralOrderedRing (EquivariantLocalizationAlgebra φ π hnd)
  kTheoryMapOfKKZero prod i (ungradedKKOfStarHom hRoe (localizationEval φ π hnd))

end RoeAndLocalization

end ProperMetricPropagationComp

end GammaXModules

/-! ## Section 2: Normalizing Functions, Wassermann Idempotent, and Kaplansky Retraction -/

section NormalizingAndWassermann

local notation "U(" A ")" => Unitization ℂ A
local notation "M₂(" R ")" => Matrix (Fin (1 + 1)) (Fin (1 + 1)) R
local notation "C₂(" R ")" => CStarMatrix (Fin (1 + 1)) (Fin (1 + 1)) R

/-- A **normalizing function** $\chi : \mathbb{R} \to \mathbb{R}$: continuous, odd, tending to
$1$ at $+\infty$. -/
@[expose] def IsNormalizingFunction (χ : ℝ → ℝ) : Prop :=
  Continuous χ ∧ (∀ x : ℝ, χ (-x) = -χ x) ∧ Filter.Tendsto χ Filter.atTop (𝓝 1)

theorem IsNormalizingFunction.apply_zero {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ) : χ 0 = 0 := by
  have h := hχ.2.1 0; rw [neg_zero] at h; linarith

theorem IsNormalizingFunction.tendsto_atBot {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ) :
    Filter.Tendsto χ Filter.atBot (𝓝 (-1)) :=
  ((hχ.2.2.comp tendsto_neg_atBot_atTop).neg).congr fun x ↦ by
    change -χ (-x) = χ x; rw [hχ.2.1, neg_neg]

theorem IsNormalizingFunction.exists_abs_le {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |χ x| ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hχ.2.2) 1 zero_lt_one)
  let R' := max R 0
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by constructor <;> linarith [le_max_right R 0]⟩ : (Icc (-R') R').Nonempty)
    (continuous_abs.comp hχ.1).continuousOn
  refine ⟨max |χ x₀| 2, le_max_of_le_right (by norm_num), fun x ↦ ?_⟩
  by_cases hxr : |x| ≤ R'
  · exact (hx₀ (abs_le.mp hxr)).trans (le_max_left _ _)
  · have hlt : |χ (|x|) - 1| < 1 := by
      simpa [Real.dist_eq] using hR |x| ((le_max_left R 0).trans (le_of_not_ge hxr))
    have hsame : |χ x| = |χ (|x|)| := by
      rcases le_or_gt 0 x with h | h <;> simp [abs_of_nonneg, abs_of_neg, h, hχ.2.1]
    rw [hsame]
    linarith [abs_sub_abs_le_abs_sub (χ (|x|)) 1, abs_one (α := ℝ), le_max_right |χ x₀| 2]

/-- Rescaled bounded Borel symbol $\lambda \mapsto \chi(t^{-1}\lambda)$. -/
noncomputable def scaledNormalizingBorel {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ) (t : ℝ) :
    BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun x : ℝ ↦ (χ (t⁻¹ * x) : ℂ))
    (Complex.continuous_ofReal.comp (hχ.1.comp (continuous_const.mul continuous_id))).measurable
    (let ⟨M, hM, hle⟩ := hχ.exists_abs_le
     ⟨M, hM, fun x ↦ by simpa [Complex.norm_real] using hle (t⁻¹ * x)⟩)

@[simp, grind =] theorem scaledNormalizingBorel_apply {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ)
    (t x : ℝ) : scaledNormalizingBorel hχ t x = (χ (t⁻¹ * x) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Odd-index Cayley unitary symbol $\lambda \mapsto e^{i \pi (\chi(t^{-1}\lambda) + 1)} - 1$. -/
noncomputable def oddIndexCayleySymbol {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ) (t : ℝ) :
    BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun x : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) * ((χ (t⁻¹ * x) : ℂ) + 1)) - 1)
    (Continuous.measurable (by have := hχ.1; fun_prop))
    ⟨2, by norm_num, fun x ↦ (norm_sub_le _ _).trans <| by
      rw [Complex.norm_exp, norm_one, show (Complex.I * (Real.pi : ℂ) *
        ((χ (t⁻¹ * x) : ℂ) + 1)).re = 0 by simp, Real.exp_zero]; norm_num⟩

@[simp, grind =] theorem oddIndexCayleySymbol_apply {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ)
    (t x : ℝ) : oddIndexCayleySymbol hχ t x =
      Complex.exp (Complex.I * (Real.pi : ℂ) * ((χ (t⁻¹ * x) : ℂ) + 1)) - 1 :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Canonical smooth normalizing function $\chi(x) = x / \sqrt{1 + x^2}$. -/
@[expose] noncomputable def stdNormalizingFunction (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

theorem isNormalizingFunction_stdNormalizingFunction :
    IsNormalizingFunction stdNormalizingFunction := by
  refine ⟨continuous_id.div (Real.continuous_sqrt.comp (by fun_prop))
    fun x ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity)),
    fun x ↦ by simp [stdNormalizingFunction, neg_div],
    (show Tendsto (fun x : ℝ ↦ (Real.sqrt (x⁻¹ ^ 2 + 1))⁻¹) atTop (𝓝 1) by
      simpa using ((Real.continuous_sqrt.tendsto 1).comp (by
        simpa using (tendsto_inv_atTop_zero.pow 2).add (tendsto_const_nhds (x := (1 : ℝ))))).inv₀
        (by norm_num)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [stdNormalizingFunction, show Real.sqrt (1 + x ^ 2) = x * Real.sqrt (x⁻¹ ^ 2 + 1) by
      rw [show 1 + x ^ 2 = x ^ 2 * (x⁻¹ ^ 2 + 1) by field_simp [hx.ne'],
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le],
    div_mul_eq_div_div, div_self hx.ne', one_div]

theorem not_isNormalizingFunction_const_one : ¬ IsNormalizingFunction (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ by linarith [h.apply_zero]

/-- Piecewise-linear normalizing function $\chi_\delta(x) = \max(-1, \min(1, 2x/\delta))$. -/
@[expose] noncomputable def gapNormalizingFunction (δ x : ℝ) : ℝ := max (-1) (min 1 (2 * x / δ))

theorem gapNormalizingFunction_eq_one_of_le {δ x : ℝ} (hδ : 0 < δ) (hx : δ / 2 ≤ x) :
    gapNormalizingFunction δ x = 1 := by
  unfold gapNormalizingFunction
  rw [min_eq_left ((one_le_div hδ).mpr (by linarith)), max_eq_right (by norm_num)]

theorem isNormalizingFunction_gapNormalizingFunction {δ : ℝ} (hδ : 0 < δ) :
    IsNormalizingFunction (gapNormalizingFunction δ) :=
  ⟨by unfold gapNormalizingFunction; fun_prop, fun x ↦ by
      unfold gapNormalizingFunction; rw [mul_neg, neg_div]
      simp only [max_def, min_def]; split_ifs <;> linarith,
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop (δ / 2)] with x hx
      exact (gapNormalizingFunction_eq_one_of_le hδ hx).symm⟩

theorem gapNormalizingFunction_eq_neg_one_of_le {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -(δ / 2)) :
    gapNormalizingFunction δ x = -1 := by
  linarith [gapNormalizingFunction_eq_one_of_le hδ (x := -x) (by linarith),
    (isNormalizingFunction_gapNormalizingFunction hδ).2.1 x]

/-! ### Wassermann Idempotent and Kaplansky Star-Projection Retraction -/

/-- Exact $2 \times 2$ **Wassermann idempotent** $P(U, V)$ over any unital ring $R$. -/
@[expose] def wassermannIdempotent {R : Type*} [Ring R] (U V : R) : M₂(R) :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 - (1 - U * V) ^ 2 else (2 - U * V) * U * (1 - V * U)
    else if j = 0 then V * (1 - U * V) else (1 - V * U) ^ 2

/-- In every (possibly noncommutative) unital ring $R$, $P(U, V)^2 = P(U, V)$. -/
theorem isIdempotentElem_wassermannIdempotent {R : Type*} [Ring R] (U V : R) :
    IsIdempotentElem (wassermannIdempotent U V) := by
  change wassermannIdempotent U V * wassermannIdempotent U V = wassermannIdempotent U V
  ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]
     simp only [wassermannIdempotent, Matrix.of_apply, Fin.isValue, ↓reduceIte,
       Fin.one_eq_zero_iff, Nat.succ_ne_self, Fin.zero_eta, Fin.mk_one]
     noncomm_ring)

theorem map_kaplanskyOrthogonalize {D₁ D₂ : Type*} [CStarAlgebra D₁] [PartialOrder D₁]
    [StarOrderedRing D₁] [CStarAlgebra D₂] [PartialOrder D₂] [StarOrderedRing D₂]
    (ψ : D₁ →⋆ₐ[ℂ] D₂) (e : D₁) :
    ψ (CStarAlgebra.kaplanskyOrthogonalize e) = CStarAlgebra.kaplanskyOrthogonalize (ψ e) := by
  rw [CStarAlgebra.kaplanskyOrthogonalize_def, CStarAlgebra.kaplanskyOrthogonalize_def, map_mul,
    map_mul, map_star]; congr 1
  have hmul : ψ (↑(CStarAlgebra.kaplanskyWeightUnit e)⁻¹ : D₁) *
      (CStarAlgebra.kaplanskyWeightUnit (ψ e) : D₂) = 1 := by
    rw [CStarAlgebra.coe_kaplanskyWeightUnit,
      show CStarAlgebra.kaplanskyWeight (ψ e) = ψ (CStarAlgebra.kaplanskyWeight e) by
        simp [CStarAlgebra.kaplanskyWeight_def, map_star],
      ← CStarAlgebra.coe_kaplanskyWeightUnit, ← map_mul, Units.inv_mul, map_one]
  rw [← mul_one (ψ _), ← Units.mul_inv (CStarAlgebra.kaplanskyWeightUnit (ψ e)), ← mul_assoc,
    hmul, one_mul]

section Kaplansky
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Kaplansky star-projection retraction on $M_2(\tilde{A})$. -/
@[expose] noncomputable def kaplanskyProj (P : M₂(U(A))) : M₂(U(A)) :=
  let _ := CStarAlgebra.spectralOrder C₂(U(A)); let _ := CStarAlgebra.spectralOrderedRing C₂(U(A))
  CStarMatrix.ofMatrixStarAlgEquiv.symm
    (CStarAlgebra.kaplanskyOrthogonalize (CStarMatrix.ofMatrixStarAlgEquiv P))

private lemma map_kaplanskyProj_aux {D : Type*} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (ψ : U(A) →⋆ₐ[ℂ] D) (P : M₂(U(A))) :
    let _ := CStarAlgebra.spectralOrder C₂(D); let _ := CStarAlgebra.spectralOrderedRing C₂(D)
    (kaplanskyProj P).map ψ = CStarMatrix.ofMatrixStarAlgEquiv.symm
      (CStarAlgebra.kaplanskyOrthogonalize (CStarMatrix.ofMatrixStarAlgEquiv (P.map ψ))) := by
  let _ := CStarAlgebra.spectralOrder C₂(U(A)); let _ := CStarAlgebra.spectralOrderedRing C₂(U(A))
  let _ := CStarAlgebra.spectralOrder C₂(D); let _ := CStarAlgebra.spectralOrderedRing C₂(D)
  exact Matrix.ext fun i j ↦ congrFun (congrFun (map_kaplanskyOrthogonalize
    (CStarAlgebra.matrixMapStarAlgHom (1 + 1) ψ) (CStarMatrix.ofMatrixStarAlgEquiv P)) i) j

theorem isStarProjection_kaplanskyProj {P : M₂(U(A))} (hP : IsIdempotentElem P) :
    IsStarProjection (kaplanskyProj P) := by
  let _ := CStarAlgebra.spectralOrder C₂(U(A)); let _ := CStarAlgebra.spectralOrderedRing C₂(U(A))
  have hK := CStarAlgebra.isStarProjection_kaplanskyOrthogonalize
    (hP.map CStarMatrix.ofMatrixStarAlgEquiv.toMulHom)
  exact ⟨hK.isIdempotentElem.map CStarMatrix.ofMatrixStarAlgEquiv.symm.toMulHom,
    hK.isSelfAdjoint.map CStarMatrix.ofMatrixStarAlgEquiv.symm⟩

@[simp, grind =] theorem kaplanskyProj_eq_self {P : M₂(U(A))} (hP : IsStarProjection P) :
    kaplanskyProj P = P := by
  let _ := CStarAlgebra.spectralOrder C₂(U(A)); let _ := CStarAlgebra.spectralOrderedRing C₂(U(A))
  have hPm : IsStarProjection (CStarMatrix.ofMatrixStarAlgEquiv P) :=
    ⟨hP.isIdempotentElem.map CStarMatrix.ofMatrixStarAlgEquiv.toMulHom,
      hP.isSelfAdjoint.map CStarMatrix.ofMatrixStarAlgEquiv⟩
  simp [kaplanskyProj, CStarAlgebra.kaplanskyOrthogonalize_eq_self hPm]

theorem kaplanskyProj_map (f : A →⋆ₙₐ[ℂ] B) (P : M₂(U(A))) :
    (kaplanskyProj P).map (Unitization.starMap f) =
      kaplanskyProj (P.map (Unitization.starMap f)) :=
  map_kaplanskyProj_aux (Unitization.starMap f) P

theorem kaplanskyProj_map_unitizationFst {P : M₂(U(A))}
    (hPfst : P.map (CStarAlgebra.unitizationFst A) =
      (CStarAlgebra.blockProj 1 A).map (CStarAlgebra.unitizationFst A)) :
    (kaplanskyProj P).map (CStarAlgebra.unitizationFst A) =
      (CStarAlgebra.blockProj 1 A).map (CStarAlgebra.unitizationFst A) := by
  let _ := CStarAlgebra.spectralOrder C₂(ℂ); let _ := CStarAlgebra.spectralOrderedRing C₂(ℂ)
  have hsp := StarProjection.MatrixProjection.isStarProjection_map_matrix
    (CStarAlgebra.unitizationFst A) (CStarAlgebra.isStarProjection_blockProj 1 A)
  have hbp : IsStarProjection (CStarMatrix.ofMatrixStarAlgEquiv
      ((CStarAlgebra.blockProj 1 A).map (CStarAlgebra.unitizationFst A))) :=
    ⟨hsp.isIdempotentElem.map CStarMatrix.ofMatrixStarAlgEquiv.toMulHom,
      hsp.isSelfAdjoint.map CStarMatrix.ofMatrixStarAlgEquiv⟩
  rw [map_kaplanskyProj_aux, hPfst, CStarAlgebra.kaplanskyOrthogonalize_eq_self hbp]; simp

/-- Even $K_0$-class `[P] - [e_{1,1}] ∈ NonUnitalK0 A` of an idempotent $P \in M_2(\tilde{A})$. -/
@[expose] noncomputable def evenIndexOfIdempotent (P : M₂(U(A))) (hP : IsIdempotentElem P)
    (hPfst : P.map (CStarAlgebra.unitizationFst A) =
      (CStarAlgebra.blockProj 1 A).map (CStarAlgebra.unitizationFst A)) :
    CStarAlgebra.NonUnitalK0 A :=
  CStarAlgebra.indexElemOfProj 1 (kaplanskyProj P) (isStarProjection_kaplanskyProj hP)
    (kaplanskyProj_map_unitizationFst hPfst)

theorem nonUnitalK0_map_evenIndexOfIdempotent (f : A →⋆ₙₐ[ℂ] B) (P : M₂(U(A)))
    (hP : IsIdempotentElem P) (hPfst : P.map (CStarAlgebra.unitizationFst A) =
      (CStarAlgebra.blockProj 1 A).map (CStarAlgebra.unitizationFst A)) :
    CStarAlgebra.NonUnitalK0.map f (evenIndexOfIdempotent P hP hPfst) =
      evenIndexOfIdempotent (P.map (Unitization.starMap f))
        (by change P.map _ * P.map _ = _; rw [← CStarAlgebra.matrix_map_mul, hP.eq])
        (by ext i j; have h1 := congrFun (congrFun hPfst i) j
            simp only [Matrix.map_apply, CStarAlgebra.unitizationFst_apply] at h1 ⊢
            rw [CStarAlgebra.unitization_starMap_fst, h1, ← CStarAlgebra.blockProj_map_starMap f 1,
              Matrix.map_apply, CStarAlgebra.unitization_starMap_fst]) :=
  CStarAlgebra.NonUnitalK0.ext <| by
    rw [CStarAlgebra.NonUnitalK0.val_map, evenIndexOfIdempotent, evenIndexOfIdempotent,
      CStarAlgebra.indexElemOfProj_val, CStarAlgebra.indexElemOfProj_val, map_sub,
      StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
    simp only [kaplanskyProj_map, CStarAlgebra.blockProj_map_starMap]

end Kaplansky

@[simp] theorem kaplanskyProj_blockProj (A : Type*) [NonUnitalCStarAlgebra A] :
    kaplanskyProj (CStarAlgebra.blockProj 1 A) = CStarAlgebra.blockProj 1 A :=
  kaplanskyProj_eq_self (CStarAlgebra.isStarProjection_blockProj 1 A)

@[simp] theorem evenIndexOfIdempotent_blockProj (A : Type*) [NonUnitalCStarAlgebra A] :
    evenIndexOfIdempotent (CStarAlgebra.blockProj 1 A)
      (CStarAlgebra.isStarProjection_blockProj 1 A).isIdempotentElem rfl = 0 :=
  CStarAlgebra.NonUnitalK0.ext <| by
    rw [evenIndexOfIdempotent, CStarAlgebra.indexElemOfProj_val]; simp [kaplanskyProj_blockProj]

end NormalizingAndWassermann

/-! ## Section 3: Higher Index, Local Higher Index, and Spectral Gap Vanishing -/

section HigherIndexAndSpectralGap

local notation "U(" A ")" => Unitization ℂ A
local notation "M₂(" R ")" => Matrix (Fin (1 + 1)) (Fin (1 + 1)) R
local notation "Gr₂(" H₀ ")" => WithLp 2 (H₀ × H₀)

section GradedOperators

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-grading involution $(x, y) \mapsto (x, -y)$ on `Gr₂(H₀)`. -/
@[expose] def gradingEquiv (H₀ : Type u) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    Gr₂(H₀) ≃ₗᵢ[ℂ] Gr₂(H₀) where
  toFun v := WithLp.toLp 2 (v.ofLp.1, -v.ofLp.2)
  invFun v := WithLp.toLp 2 (v.ofLp.1, -v.ofLp.2)
  left_inv _ := (WithLp.equiv 2 (H₀ × H₀)).injective (Prod.ext rfl (neg_neg _))
  right_inv _ := (WithLp.equiv 2 (H₀ × H₀)).injective (Prod.ext rfl (neg_neg _))
  map_add' _ _ := (WithLp.equiv 2 (H₀ × H₀)).injective (Prod.ext rfl (neg_add _ _))
  map_smul' _ _ := (WithLp.equiv 2 (H₀ × H₀)).injective (Prod.ext rfl (smul_neg _ _).symm)
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [WithLp.prod_norm_sq_eq_of_L2]

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

/-- Odd-gradedness of a self-adjoint operator $D$ on $H_0 \oplus H_0$. -/
@[expose] def IsOddGradedOperator (D : Gr₂(H₀) →ₗ.[ℂ] Gr₂(H₀)) : Prop :=
  LinearPMap.unitaryConj (gradingEquiv H₀) D = (-1 : ℂ) • D

/-- Off-diagonal upper-right block $U : H_0 \to H_0$, $y \mapsto (F(0, y))_1$. -/
@[expose] noncomputable def upperRightBlock (F : Gr₂(H₀) →L[ℂ] Gr₂(H₀)) : H₀ →L[ℂ] H₀ :=
  (WithLp.fstL 2 ℂ H₀ H₀).comp <| F.comp <|
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H₀ H₀).symm : H₀ × H₀ →L[ℂ] _).comp (.inr ℂ H₀ H₀)

/-- Off-diagonal lower-left block $V : H_0 \to H_0$, $x \mapsto (F(x, 0))_2$. -/
@[expose] noncomputable def lowerLeftBlock (F : Gr₂(H₀) →L[ℂ] Gr₂(H₀)) : H₀ →L[ℂ] H₀ :=
  (WithLp.sndL 2 ℂ H₀ H₀).comp <| F.comp <|
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H₀ H₀).symm : H₀ × H₀ →L[ℂ] _).comp (.inl ℂ H₀ H₀)

theorem integral_realSpectralPVM_odd_anticomm {D : Gr₂(H₀) →ₗ.[ℂ] Gr₂(H₀)} (hD : IsSelfAdjoint D)
    (hodd : IsOddGradedOperator D) {f : BoundedBorelFunction ℝ} (hf : ∀ x : ℝ, f (-x) = -f x) :
    (gradingEquiv H₀).conjStarAlgEquiv ((D.realSpectralPVM hD).integral f) =
      -((D.realSpectralPVM hD).integral f) := by
  have hcongr : ∀ {A B : Gr₂(H₀) →ₗ.[ℂ] Gr₂(H₀)} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B),
      A = B → A.realSpectralPVM hA = B.realSpectralPVM hB := by rintro _ _ _ _ rfl; rfl
  rw [← ProjValMeasure.integral_unitaryConj, ← LinearPMap.realSpectralPVM_unitaryConj _ hD,
    (hcongr (LinearPMap.isSelfAdjoint_unitaryConj hD)
      (LinearPMap.isSelfAdjoint_real_smul hD (by norm_num : (-1 : ℝ) ≠ 0))
      (by simpa [IsOddGradedOperator] using hodd)).trans
      (LinearPMap.realSpectralPVM_real_smul hD (by norm_num : (-1 : ℝ) ≠ 0)),
    ProjValMeasure.integral_map,
    show BoundedBorelFunction.compStarAlgHom' (fun t : ℝ ↦ (-1 : ℝ) * t)
      (continuous_const.mul continuous_id).measurable f = -f from
      BoundedBorelFunction.ext fun x ↦ by simp [BoundedBorelFunction.compStarAlgHom'_apply, hf x],
    map_neg]

theorem upperRightBlock_mul_lowerLeftBlock_of_sq_eq_one {F : Gr₂(H₀) →L[ℂ] Gr₂(H₀)}
    (hanti : (gradingEquiv H₀).conjStarAlgEquiv F = -F) (hsq : F * F = 1) :
    upperRightBlock F * lowerLeftBlock F = 1 ∧ lowerLeftBlock F * upperRightBlock F = 1 := by
  have heq0 (w : H₀) (hw : w = -w) : w = 0 :=
    (smul_eq_zero.mp (by rw [two_smul]; nth_rw 2 [hw]; exact add_neg_cancel w :
      (2 : ℂ) • w = 0)).resolve_left two_ne_zero
  have hF1 (x : H₀) : F (.toLp 2 (x, 0)) = .toLp 2 (0, lowerLeftBlock F x) :=
    (WithLp.equiv 2 _).injective (Prod.ext (heq0 _ <| by
      have h1 := congrArg (fun v : Gr₂(H₀) ↦ v.fst) (DFunLike.congr_fun hanti (.toLp 2 (x, 0)))
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        show (gradingEquiv H₀).symm (.toLp 2 (x, 0)) = .toLp 2 (x, 0) from
          (WithLp.equiv 2 _).injective (Prod.ext rfl neg_zero)] at h1
      simpa [gradingEquiv] using h1) rfl)
  have hF2 (y : H₀) : F (.toLp 2 (0, y)) = .toLp 2 (upperRightBlock F y, 0) :=
    (WithLp.equiv 2 _).injective (Prod.ext rfl (heq0 _ <| by
      have h1 := congrArg (fun v : Gr₂(H₀) ↦ v.snd) (DFunLike.congr_fun hanti (.toLp 2 (0, y)))
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        show (gradingEquiv H₀).symm (.toLp 2 (0, y)) = -.toLp 2 (0, y) from
          (WithLp.equiv 2 _).injective (Prod.ext neg_zero.symm rfl), map_neg] at h1
      simpa [gradingEquiv] using h1))
  exact ⟨ContinuousLinearMap.ext fun x ↦ by
      have h := congrArg (fun v : Gr₂(H₀) ↦ v.fst) (DFunLike.congr_fun hsq (.toLp 2 (x, 0)))
      change (F (.toLp 2 (0, lowerLeftBlock F x))).fst = x; rw [← hF1 x]; simpa using h,
    ContinuousLinearMap.ext fun y ↦ by
      have h := congrArg (fun v : Gr₂(H₀) ↦ v.snd) (DFunLike.congr_fun hsq (.toLp 2 (0, y)))
      change (F (.toLp 2 (upperRightBlock F y, 0))).snd = y; rw [← hF2 y]; simpa using h⟩

end GradedOperators

/-- Membership of the four Wassermann defect entries of `(U, V)` in `S`. -/
@[expose] def HasWassermannDefectsIn {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E]
    (S : NonUnitalStarSubalgebra ℂ E) (U V : E) : Prop :=
  -(1 - U * V) ^ 2 ∈ S ∧ (2 - U * V) * U * (1 - V * U) ∈ S ∧
    V * (1 - U * V) ∈ S ∧ (1 - V * U) ^ 2 ∈ S

/-- Lifting a Wassermann idempotent $P(U, V)$ into $M_2(\tilde{S})$. -/
@[expose] def wassermannUnitization {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E]
    (S : NonUnitalStarSubalgebra ℂ E) (U V : E) (hdef : HasWassermannDefectsIn S U V) : M₂(U(S)) :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 + Unitization.inr (⟨-(1 - U * V) ^ 2, hdef.1⟩ : S)
      else Unitization.inr (⟨(2 - U * V) * U * (1 - V * U), hdef.2.1⟩ : S)
    else if j = 0 then Unitization.inr (⟨V * (1 - U * V), hdef.2.2.1⟩ : S)
      else Unitization.inr (⟨(1 - V * U) ^ 2, hdef.2.2.2⟩ : S)

private lemma unitization_mul_val {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E]
    {S : NonUnitalStarSubalgebra ℂ E} (x y : U(S)) :
    (x * y).fst • (1 : E) + (x * y).snd.val =
      (x.fst • (1 : E) + x.snd.val) * (y.fst • (1 : E) + y.snd.val) := by
  rw [Unitization.fst_mul,
    show (x * y).snd.val = x.fst • y.snd.val + y.fst • x.snd.val + x.snd.val * y.snd.val from rfl,
    mul_add, add_mul, add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    one_mul, one_mul, mul_one, mul_smul]; abel

theorem isIdempotentElem_wassermannUnitization {E : Type*} [Ring E] [StarRing E] [Algebra ℂ E]
    (S : NonUnitalStarSubalgebra ℂ E) (U V : E) (hdef : HasWassermannDefectsIn S U V) :
    IsIdempotentElem (wassermannUnitization S U V hdef) := by
  set P := wassermannUnitization S U V hdef
  have hval (i j : Fin (1 + 1)) : (P i j).fst • (1 : E) + (P i j).snd.val =
      wassermannIdempotent U V i j := by
    fin_cases i <;> fin_cases j <;>
      simp [P, wassermannUnitization, wassermannIdempotent, sub_eq_add_neg]
  change P * P = P; refine Matrix.ext fun i j ↦ ?_
  have hfst : ((P * P) i j).fst = (P i j).fst := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, P, wassermannUnitization]
  have hsum : ((P * P) i j).fst • (1 : E) + ((P * P) i j).snd.val =
      (P i j).fst • (1 : E) + (P i j).snd.val := by
    change (∑ k : Fin (1 + 1), P i k * P k j).fst • (1 : E) +
      (∑ k : Fin (1 + 1), P i k * P k j).snd.val = _
    rw [Fin.sum_univ_two, Unitization.fst_add, Unitization.snd_add, add_smul]
    calc _ = ((P i 0 * P 0 j).fst • (1 : E) + (P i 0 * P 0 j).snd.val) +
            ((P i 1 * P 1 j).fst • (1 : E) + (P i 1 * P 1 j).snd.val) := by
          change (P i 0 * P 0 j).fst • (1 : E) + (P i 1 * P 1 j).fst • (1 : E) +
            ((P i 0 * P 0 j).snd.val + (P i 1 * P 1 j).snd.val) = _; abel
      _ = (wassermannIdempotent U V * wassermannIdempotent U V) i j := by
            rw [unitization_mul_val, unitization_mul_val, hval, hval, hval, hval,
              Matrix.mul_apply, Fin.sum_univ_two]
      _ = _ := by rw [(isIdempotentElem_wassermannIdempotent U V).eq, hval]
  exact Unitization.ext hfst (Subtype.ext (add_left_cancel (hfst ▸ hsum)))

private lemma blockProj_one_apply (A : Type*) [NonUnitalCStarAlgebra A] (i j : Fin (1 + 1)) :
    CStarAlgebra.blockProj 1 A i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [CStarAlgebra.blockProj_def]
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
    [ (rw [Matrix.finBlockDiag_castAdd_castAdd]; fin_cases i₁; fin_cases j₁; simp);
      (rw [Matrix.finBlockDiag_castAdd_natAdd]; fin_cases i₁; fin_cases j₂; simp);
      (rw [Matrix.finBlockDiag_natAdd_castAdd]; fin_cases i₂; fin_cases j₁; simp);
      (rw [Matrix.finBlockDiag_natAdd_natAdd]; fin_cases i₂; fin_cases j₂; simp) ]

theorem wassermannUnitization_map_unitizationFst {E : Type*} [CStarAlgebra E]
    (S : NonUnitalStarSubalgebra ℂ E) [IsClosed (S : Set E)] (U V : E)
    (hdef : HasWassermannDefectsIn S U V) :
    (wassermannUnitization S U V hdef).map (CStarAlgebra.unitizationFst S) =
      (CStarAlgebra.blockProj 1 S).map (CStarAlgebra.unitizationFst S) :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.map_apply, blockProj_one_apply]
    fin_cases i <;> fin_cases j <;> simp [wassermannUnitization]

theorem wassermannUnitization_eq_blockProj_of_mul_eq_one {E : Type*} [CStarAlgebra E]
    (S : NonUnitalStarSubalgebra ℂ E) [IsClosed (S : Set E)] {U V : E}
    (hUV : U * V = 1) (hVU : V * U = 1) (hdef : HasWassermannDefectsIn S U V) :
    wassermannUnitization S U V hdef = CStarAlgebra.blockProj 1 S :=
  Matrix.ext fun i j ↦ by
    rw [blockProj_one_apply]; fin_cases i <;> fin_cases j <;>
      exact Unitization.ext (by simp [wassermannUnitization])
        (Subtype.ext (by simp [wassermannUnitization, hUV, hVU]))

theorem unitization_unitary_of_defect {A : Type*} [NonUnitalCStarAlgebra A] (a : A)
    (h1 : star a + a + star a * a = 0) (h2 : a + star a + a * star a = 0) :
    (1 : U(A)) + Unitization.inr a ∈ unitary U(A) :=
  Unitary.mem_iff.mpr
    ⟨Unitization.ext (by simp) (by simpa [Unitization.snd_mul, add_assoc, add_left_comm] using h1),
     Unitization.ext (by simp) (by simpa [Unitization.snd_mul, add_assoc, add_left_comm] using h2)⟩

private lemma nonUnitalK1_map_k1OfLevelOne {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (u : unitary U(A)) :
    CStarAlgebra.NonUnitalK1.map f (CStarAlgebra.k1OfLevelOne u) =
      CStarAlgebra.k1OfLevelOne (Unitary.mapStarAlgHom (Unitization.starMap f) u) := by
  let _ := CStarAlgebra.spectralOrder U(A); let _ := CStarAlgebra.spectralOrderedRing U(A)
  let _ := CStarAlgebra.spectralOrder U(B); let _ := CStarAlgebra.spectralOrderedRing U(B)
  exact CStarAlgebra.K1Group.map_k1OfLevelOne (Unitization.starMap f) u

theorem oddDefect_ident {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ) (t : ℝ) :
    let T := (D.realSpectralPVM hD).integral (oddIndexCayleySymbol hχ t)
    star T + T + star T * T = 0 ∧ T + star T + T * star T = 0 := by
  intro T
  have h1 : star (1 + oddIndexCayleySymbol hχ t) * (1 + oddIndexCayleySymbol hχ t) = 1 := by
    ext x; simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
      BoundedBorelFunction.add_apply, BoundedBorelFunction.one_apply, oddIndexCayleySymbol_apply,
      add_sub_cancel, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    rw [show (starRingEnd ℂ) (Complex.I * (Real.pi : ℂ) * ((χ (t⁻¹ * x) : ℂ) + 1)) +
      Complex.I * (Real.pi : ℂ) * ((χ (t⁻¹ * x) : ℂ) + 1) = 0 by simp, Complex.exp_zero]
  have hi1 := congrArg (D.realSpectralPVM hD).integral h1
  have hi2 := congrArg (D.realSpectralPVM hD).integral
    (mul_comm (star (1 + oddIndexCayleySymbol hχ t)) _ ▸ h1)
  rw [map_mul, map_star, map_add, map_one, star_add, star_one] at hi1 hi2
  exact ⟨add_left_cancel (a := (1 : H →L[ℂ] H))
      (by rw [add_zero]; convert hi1 using 1; noncomm_ring),
    add_left_cancel (a := (1 : H →L[ℂ] H)) (by rw [add_zero]; convert hi2 using 1; noncomm_ring)⟩

section HigherIndexDefs
variable {X Γ H₀ H : Type u} [MetricSpace X] [ProperSpace X] [Group Γ]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section EvenIndex
variable {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)} {π : Γ →* unitary (H₀ →L[ℂ] H₀)}
  (hnd : IsNondegenerateRep φ)

local notation "RoeA" => EquivariantRoeAlgebra φ π hnd
local notation "LocA" => EquivariantLocalizationAlgebra φ π hnd

/-- **Even higher index** $\mathrm{ind}(D) \in K_0(C^*(X)^\Gamma)$. -/
@[expose] noncomputable def evenHigherIndex {D : Gr₂(H₀) →ₗ.[ℂ] Gr₂(H₀)} (hD : IsSelfAdjoint D)
    {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ)
    (hdef : HasWassermannDefectsIn (equivariantRoeSubalgebra φ π hnd)
      (upperRightBlock ((D.realSpectralPVM hD).integral (scaledNormalizingBorel hχ 1)))
      (lowerLeftBlock ((D.realSpectralPVM hD).integral (scaledNormalizingBorel hχ 1)))) :
    CStarAlgebra.NonUnitalK0 RoeA :=
  evenIndexOfIdempotent (wassermannUnitization (equivariantRoeSubalgebra φ π hnd) _ _ hdef)
    (isIdempotentElem_wassermannUnitization _ _ _ hdef)
    (wassermannUnitization_map_unitizationFst _ _ _ hdef)

/-- **Even local higher index** $\mathrm{ind}_L(D) \in K_0(C_L^*(X)^\Gamma)$. -/
@[expose] noncomputable def evenLocalHigherIndex (P : M₂(U(LocA))) (hP : IsIdempotentElem P)
    (hPfst : P.map (CStarAlgebra.unitizationFst LocA) =
      (CStarAlgebra.blockProj 1 LocA).map (CStarAlgebra.unitizationFst LocA)) :
    CStarAlgebra.NonUnitalK0 LocA := evenIndexOfIdempotent P hP hPfst

theorem localizationEvalK0_evenLocalHigherIndex {D : Gr₂(H₀) →ₗ.[ℂ] Gr₂(H₀)} (hD : IsSelfAdjoint D)
    {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ)
    {hdef : HasWassermannDefectsIn (equivariantRoeSubalgebra φ π hnd)
      (upperRightBlock ((D.realSpectralPVM hD).integral (scaledNormalizingBorel hχ 1)))
      (lowerLeftBlock ((D.realSpectralPVM hD).integral (scaledNormalizingBorel hχ 1)))}
    (P : M₂(U(LocA))) (hP : IsIdempotentElem P)
    (hPfst : P.map (CStarAlgebra.unitizationFst LocA) =
      (CStarAlgebra.blockProj 1 LocA).map (CStarAlgebra.unitizationFst LocA))
    (heval : P.map (Unitization.starMap (localizationEval φ π hnd)) =
      wassermannUnitization (equivariantRoeSubalgebra φ π hnd) _ _ hdef) :
    localizationEvalK0 φ π hnd (evenLocalHigherIndex hnd P hP hPfst) =
      evenHigherIndex hnd hD hχ hdef := by
  rw [localizationEvalK0, evenLocalHigherIndex, nonUnitalK0_map_evenIndexOfIdempotent,
    evenHigherIndex]; simp only [heval]

end EvenIndex

section OddIndex
variable {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {π : Γ →* unitary (H →L[ℂ] H)}
  (hnd : IsNondegenerateRep φ) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
  {χ : ℝ → ℝ} (hχ : IsNormalizingFunction χ)

local notation "RoeA" => EquivariantRoeAlgebra φ π hnd
local notation "LocA" => EquivariantLocalizationAlgebra φ π hnd

/-- **Odd higher index** $\mathrm{ind}(D) = [e^{i\pi(\chi(D) + 1)}]_1 \in K_1(C^*(X)^\Gamma)$. -/
@[expose] noncomputable def oddHigherIndex (hmem : (D.realSpectralPVM hD).integral
      (oddIndexCayleySymbol hχ 1) ∈ equivariantRoeSubalgebra φ π hnd) :
    CStarAlgebra.NonUnitalK1 RoeA :=
  CStarAlgebra.k1OfLevelOne ⟨1 + Unitization.inr (⟨_, hmem⟩ : RoeA),
    unitization_unitary_of_defect ⟨_, hmem⟩
      (Subtype.ext (oddDefect_ident hD hχ 1).1) (Subtype.ext (oddDefect_ident hD hχ 1).2)⟩

/-- **Odd local higher index** $\mathrm{ind}_L(D) \in K_1(C_L^*(X)^\Gamma)$. -/
@[expose] noncomputable def oddLocalHigherIndex (u : LocA)
    (hu : ∀ t : Ici (1 : ℝ),
      u.1 t = (D.realSpectralPVM hD).integral (oddIndexCayleySymbol hχ t.1)) :
    CStarAlgebra.NonUnitalK1 LocA :=
  CStarAlgebra.k1OfLevelOne ⟨1 + Unitization.inr u, unitization_unitary_of_defect u
    (Subtype.ext (BoundedContinuousFunction.ext fun t ↦ by
      simpa [hu t] using (oddDefect_ident hD hχ t.1).1))
    (Subtype.ext (BoundedContinuousFunction.ext fun t ↦ by
      simpa [hu t] using (oddDefect_ident hD hχ t.1).2))⟩

theorem localizationEvalK1_oddLocalHigherIndex (u : LocA)
    (hu : ∀ t : Ici (1 : ℝ),
      u.1 t = (D.realSpectralPVM hD).integral (oddIndexCayleySymbol hχ t.1))
    (hmem : (D.realSpectralPVM hD).integral (oddIndexCayleySymbol hχ 1) ∈
      equivariantRoeSubalgebra φ π hnd) :
    localizationEvalK1 φ π hnd (oddLocalHigherIndex hnd hD hχ u hu) =
      oddHigherIndex hnd hD hχ hmem := by
  rw [localizationEvalK1, oddLocalHigherIndex, nonUnitalK1_map_k1OfLevelOne, oddHigherIndex]
  exact congrArg CStarAlgebra.k1OfLevelOne <| Subtype.ext <| Unitization.ext (by simp)
    (Subtype.ext <| by simpa [CStarAlgebra.unitization_starMap_snd] using hu ⟨1, le_rfl⟩)

end OddIndex

/-! ### Spectral Gap Vanishing and Quantitative Approximate Eigenvectors -/

local notation "gapχ(" hδ ")" => isNormalizingFunction_gapNormalizingFunction hδ

private lemma gapNormalizingFunction_ae_pm_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {δ : ℝ} (hδ : 0 < δ) (hgap : (D.realSpectralPVM hD).proj (Ioo (-δ) δ) measurableSet_Ioo = 0) :
    ∀ᶠ x in (D.realSpectralPVM hD).ae,
      gapNormalizingFunction δ x = 1 ∨ gapNormalizingFunction δ x = -1 := by
  filter_upwards [((D.realSpectralPVM hD).proj_eq_zero_iff_compl_mem_ae (Ioo (-δ) δ)
    measurableSet_Ioo).1 hgap] with x hx
  rcases le_or_gt δ x with hx1 | hx1
  · exact Or.inl (gapNormalizingFunction_eq_one_of_le hδ (by linarith))
  · exact Or.inr (gapNormalizingFunction_eq_neg_one_of_le hδ (by
      have : x ≤ -δ := by by_contra hlt; push Not at hlt; exact hx ⟨hlt, hx1⟩
      linarith))

/-- Under a spectral gap $(-\delta, \delta)$ around $0$, $\chi_\delta(D)^2 = 1$ on $H$. -/
theorem integral_gapNormalizingFunction_sq_eq_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {δ : ℝ} (hδ : 0 < δ) (hgap : (D.realSpectralPVM hD).proj (Ioo (-δ) δ) measurableSet_Ioo = 0) :
    ((D.realSpectralPVM hD).integral (scaledNormalizingBorel gapχ(hδ) 1)) ^ 2 = 1 := by
  rw [sq, ← map_mul, (D.realSpectralPVM hD).integral_congr_ae (g := 1) (by
    filter_upwards [gapNormalizingFunction_ae_pm_one hD hδ hgap] with x hx
    simp only [BoundedBorelFunction.mul_apply, scaledNormalizingBorel_apply, inv_one, one_mul,
      BoundedBorelFunction.one_apply]; rcases hx with h1 | h1 <;> simp [h1]), map_one]

/-- Under a spectral gap $(-\delta, \delta)$ around $0$, $e^{i\pi(\chi_\delta(D) + 1)} - 1 = 0$. -/
theorem integral_oddIndexCayleySymbol_gap_eq_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {δ : ℝ} (hδ : 0 < δ) (hgap : (D.realSpectralPVM hD).proj (Ioo (-δ) δ) measurableSet_Ioo = 0) :
    (D.realSpectralPVM hD).integral (oddIndexCayleySymbol gapχ(hδ) 1) = 0 := by
  rw [(D.realSpectralPVM hD).integral_congr_ae (g := 0) (by
    filter_upwards [gapNormalizingFunction_ae_pm_one hD hδ hgap] with x hx
    simp only [oddIndexCayleySymbol_apply, inv_one, one_mul, BoundedBorelFunction.zero_apply]
    rcases hx with h1 | h1
    · rw [h1, Complex.ofReal_one,
        show Complex.I * (Real.pi : ℂ) * ((1 : ℂ) + 1) = (2 * Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_two_pi_mul_I, sub_self]
    · simp [h1]), map_zero]

/-- **Even spectral-gap vanishing**. -/
theorem evenHigherIndex_eq_zero_of_spectralGap
    {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)} {π : Γ →* unitary (H₀ →L[ℂ] H₀)}
    (hnd : IsNondegenerateRep φ) {D : Gr₂(H₀) →ₗ.[ℂ] Gr₂(H₀)} (hD : IsSelfAdjoint D)
    (hodd : IsOddGradedOperator D) {δ : ℝ} (hδ : 0 < δ)
    (hgap : (D.realSpectralPVM hD).proj (Ioo (-δ) δ) measurableSet_Ioo = 0)
    {hdef : HasWassermannDefectsIn (equivariantRoeSubalgebra φ π hnd)
      (upperRightBlock ((D.realSpectralPVM hD).integral (scaledNormalizingBorel gapχ(hδ) 1)))
      (lowerLeftBlock ((D.realSpectralPVM hD).integral (scaledNormalizingBorel gapχ(hδ) 1)))} :
    evenHigherIndex hnd hD gapχ(hδ) hdef = 0 := by
  obtain ⟨hUV, hVU⟩ := upperRightBlock_mul_lowerLeftBlock_of_sq_eq_one
    (integral_realSpectralPVM_odd_anticomm hD hodd (f := scaledNormalizingBorel gapχ(hδ) 1)
      fun x ↦ by simp [gapχ(hδ).2.1 x])
    (by simpa [sq] using integral_gapNormalizingFunction_sq_eq_one hD hδ hgap)
  rw [evenHigherIndex]; simp only [wassermannUnitization_eq_blockProj_of_mul_eq_one
    (equivariantRoeSubalgebra φ π hnd) hUV hVU hdef, evenIndexOfIdempotent_blockProj]

/-- **Odd spectral-gap vanishing**. -/
theorem oddHigherIndex_eq_zero_of_spectralGap
    {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {π : Γ →* unitary (H →L[ℂ] H)}
    (hnd : IsNondegenerateRep φ) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) {δ : ℝ} (hδ : 0 < δ)
    (hgap : (D.realSpectralPVM hD).proj (Ioo (-δ) δ) measurableSet_Ioo = 0)
    {hmem : (D.realSpectralPVM hD).integral (oddIndexCayleySymbol gapχ(hδ) 1) ∈
      equivariantRoeSubalgebra φ π hnd} : oddHigherIndex hnd hD gapχ(hδ) hmem = 0 := by
  have hu1 : (⟨1 + Unitization.inr (⟨_, hmem⟩ : EquivariantRoeAlgebra φ π hnd),
      unitization_unitary_of_defect ⟨_, hmem⟩ (Subtype.ext (oddDefect_ident hD gapχ(hδ) 1).1)
        (Subtype.ext (oddDefect_ident hD gapχ(hδ) 1).2)⟩ :
      unitary U(EquivariantRoeAlgebra φ π hnd)) = 1 := Subtype.ext <| Unitization.ext (by simp)
    (Subtype.ext (by simpa using integral_oddIndexCayleySymbol_gap_eq_zero hD hδ hgap))
  rw [oddHigherIndex, hu1]; exact CStarAlgebra.k1OfLevelOne_one

/-- Pure spectral extraction: $E_D([-\varepsilon,\varepsilon]) \ne 0$ yields a unit approximate
eigenvector $s \in \mathrm{ran}\,E_D([-\varepsilon,\varepsilon]) \cap \mathrm{dom}(D)$. -/
theorem exists_unit_mem_spectralSubspace_of_proj_Icc_ne_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {ε : ℝ} (hε : 0 < ε) (hne : (D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc ≠ 0) :
    ∃ (s : H) (hs : s ∈ D.domain), s ∈ LinearMap.range
        ((D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc).toLinearMap ∧
      ‖s‖ = 1 ∧ ‖D ⟨s, hs⟩‖ ≤ ε := by
  set E := D.realSpectralPVM hD; set P := E.proj (Icc (-ε) ε) measurableSet_Icc
  obtain ⟨v, hv⟩ : ∃ v : H, P v ≠ 0 :=
    by_contra fun h ↦ hne (ContinuousLinearMap.ext fun v ↦ by_contra fun hv ↦ h ⟨v, hv⟩)
  set s : H := ((‖P v‖⁻¹ : ℝ) : ℂ) • P v
  have hs_norm : ‖s‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hPs : P s = s := by
    simp only [s, map_smul, P]; congr 1; exact E.proj_apply_proj (Icc (-ε) ε) measurableSet_Icc v
  have hae_sq : ∀ᵐ t ∂(E.diag s), t ^ 2 ≤ ε ^ 2 := by
    have hdiag : E.diag s = (E.diag s).withDensity (fun t ↦ ENNReal.ofReal
        (‖BoundedBorelFunction.indicator (Icc (-ε) ε) measurableSet_Icc 1 t‖ ^ 2)) := by
      conv_lhs => rw [← hPs]
      rw [show P s = E.integral (BoundedBorelFunction.indicator (Icc (-ε) ε) measurableSet_Icc 1) s
        by rw [E.integral_indicator measurableSet_Icc]]; exact E.diag_integral_apply _ s
    filter_upwards [ae_iff.mpr (show (E.diag s) (Icc (-ε) ε)ᶜ = 0 by
      rw [hdiag, withDensity_apply _ measurableSet_Icc.compl]
      exact setLIntegral_eq_zero measurableSet_Icc.compl fun t (ht : t ∉ Icc (-ε) ε) ↦ by
        simp [ht])] with t ht
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg t) hε.le).mpr (abs_le.mpr ht)
  have hint : Integrable (fun t : ℝ ↦ t ^ 2) (E.diag s) := (integrable_const (ε ^ 2)).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable
    (by filter_upwards [hae_sq] with t ht; simpa [Real.norm_of_nonneg (sq_nonneg t)] using ht)
  have hs_dom := (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hD s).mpr hint
  refine ⟨s, hs_dom, ⟨((‖P v‖⁻¹ : ℝ) : ℂ) • v, map_smul P _ v⟩,
    hs_norm, (sq_le_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
  rw [LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hD ⟨s, hs_dom⟩]
  exact (MeasureTheory.integral_mono_ae hint (integrable_const (ε ^ 2)) hae_sq).trans_eq <| by
    rw [integral_const, smul_eq_mul, E.diag_real_univ, hs_norm, one_pow, one_mul]

/-- Even quantitative approximate-eigenvector existence from nonzero even higher index. -/
theorem exists_unit_mem_spectralSubspace_of_evenHigherIndex_ne_zero
    {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)} {π : Γ →* unitary (H₀ →L[ℂ] H₀)}
    (hnd : IsNondegenerateRep φ) {D : Gr₂(H₀) →ₗ.[ℂ] Gr₂(H₀)} (hD : IsSelfAdjoint D)
    (hodd : IsOddGradedOperator D) (hidx : ∀ (χ : ℝ → ℝ) (hχ : IsNormalizingFunction χ),
      ∃ hdef, evenHigherIndex (π := π) hnd hD hχ hdef ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc ≠ 0 ∧
      ∃ (s : Gr₂(H₀)) (hs : s ∈ D.domain), s ∈ LinearMap.range
          ((D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc).toLinearMap ∧
        ‖s‖ = 1 ∧ ‖D ⟨s, hs⟩‖ ≤ ε :=
  have hne : (D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc ≠ 0 := fun h0 ↦
    let ⟨_, hne0⟩ := hidx (gapNormalizingFunction ε) gapχ(hε)
    hne0 (evenHigherIndex_eq_zero_of_spectralGap hnd hD hodd hε <|
      (D.realSpectralPVM hD).proj_eq_zero_of_subset Ioo_subset_Icc_self measurableSet_Ioo
        measurableSet_Icc h0)
  ⟨hne, exists_unit_mem_spectralSubspace_of_proj_Icc_ne_zero hD hε hne⟩

/-- Odd quantitative approximate-eigenvector existence from nonzero odd higher index. -/
theorem exists_unit_mem_spectralSubspace_of_oddHigherIndex_ne_zero
    {φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {π : Γ →* unitary (H →L[ℂ] H)}
    (hnd : IsNondegenerateRep φ) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hidx : ∀ (χ : ℝ → ℝ) (hχ : IsNormalizingFunction χ),
      ∃ hmem, oddHigherIndex (π := π) hnd hD hχ hmem ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc ≠ 0 ∧
      ∃ (s : H) (hs : s ∈ D.domain), s ∈ LinearMap.range
          ((D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc).toLinearMap ∧
        ‖s‖ = 1 ∧ ‖D ⟨s, hs⟩‖ ≤ ε :=
  have hne : (D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc ≠ 0 := fun h0 ↦
    let ⟨_, hne0⟩ := hidx (gapNormalizingFunction ε) gapχ(hε)
    hne0 (oddHigherIndex_eq_zero_of_spectralGap hnd hD hε <|
      (D.realSpectralPVM hD).proj_eq_zero_of_subset Ioo_subset_Icc_self measurableSet_Ioo
        measurableSet_Icc h0)
  ⟨hne, exists_unit_mem_spectralSubspace_of_proj_Icc_ne_zero hD hε hne⟩

/-- If $E_D([-\varepsilon, \varepsilon]) \ne 0$ for every $\varepsilon > 0$, then
$0 \in \sigma(D)$. -/
theorem zero_mem_spectrum_of_forall_proj_Icc_ne_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hproj : ∀ ε > 0, (D.realSpectralPVM hD).proj (Icc (-ε) ε) measurableSet_Icc ≠ 0) :
    (0 : ℂ) ∈ D.spectrum := by
  by_contra hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    ((spectrum.isClosed D.cayley).isOpen_compl.preimage LinearPMap.continuous_cayleyMap) 0
    (fun hm ↦ hnot ((LinearPMap.mem_spectrum_iff_cayleyMap_mem_spectrum hD 0).mpr hm))
  refine hproj (δ / 2) (by positivity)
    (LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hD measurableSet_Icc <|
      disjoint_left.mpr fun t ht hspec ↦ hball ?_
        ((LinearPMap.mem_spectrum_iff_cayleyMap_mem_spectrum hD t).mp hspec))
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]

end HigherIndexDefs

end HigherIndexAndSpectralGap

/-! ## Section 4: The Coarse Novikov Conjecture and Known Cases -/

section CoarseNovikov

/-- **Coarse Novikov Conjecture** for $X$ (open conjecture; `Prop` under standard Lean axioms,
never `megatheorem`). -/
@[expose] def CoarseNovikovConjecture (X : Type u) [MetricSpace X] : Prop :=
  ∃ (kx : Fin 2 → Type (u + 1)) (_ : ∀ i, AddCommGroup (kx i)) (incl : RipsKHomologyInclusion X kx)
    (asm : ∀ i : Fin 2, kx i →+ ConcreteOperatorKTheory.{u} i (RoeAlgebra X)),
    IsCoarseBaumConnesAssemblyMap X kx incl asm ∧ ∀ i : Fin 2, Function.Injective (asm i)

@[grind =] theorem coarseNovikovConjecture_iff (X : Type u) [MetricSpace X] :
    CoarseNovikovConjecture X ↔ ∃ (kx : Fin 2 → Type (u + 1)) (_ : ∀ i, AddCommGroup (kx i))
      (incl : RipsKHomologyInclusion X kx)
      (asm : ∀ i : Fin 2, kx i →+ ConcreteOperatorKTheory.{u} i (RoeAlgebra X)),
      IsCoarseBaumConnesAssemblyMap X kx incl asm ∧ ∀ i, Function.Injective (asm i) := Iff.rfl

/-- An isometry $V : H \to H'$ covers $f : X \to Y$ within tolerance $\varepsilon$. -/
@[expose] def IsCoveringIsometryLE {X Y H H' : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (φ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (φ' : C₀(Y, ℂ) →⋆ₙₐ[ℂ] (H' →L[ℂ] H'))
    (f : X → Y) (ε : ℝ) (V : H →L[ℂ] H') : Prop :=
  V.adjoint.comp V = ContinuousLinearMap.id ℂ H ∧ 0 ≤ ε ∧
    ∀ (a : C₀(Y, ℂ)) (b : C₀(X, ℂ)), (∀ y ∈ tsupport a, ∀ x ∈ tsupport b, ε < dist y (f x)) →
      (φ' a).comp (V.comp (φ b)) = 0

/-- **Localization-algebra Coarse Novikov Conjecture** on proper Rips complexes $P_R(X)$. -/
@[expose] def LocalizationCoarseNovikovConjecture (X : Type u) [MetricSpace X] : Prop :=
  ∀ (R : ℝ), 0 < R → [ProperSpace (VietorisRipsComplex X R)] →
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (φ : C₀(VietorisRipsComplex X R, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H))
      (hnd : IsNondegenerateRep φ), IsStandardRep φ →
      ∀ (x : CStarAlgebra.NonUnitalK0
          (EquivariantLocalizationAlgebra φ (1 : PUnit.{u + 1} →* _) hnd)),
        localizationEvalK0 φ (1 : PUnit.{u + 1} →* _) hnd x = 0 →
        ∃ R' > (0 : ℝ), ∃ (hle : R ≤ R') (hP' : ProperSpace (VietorisRipsComplex X R'))
          (H' : Type u) (hN' : NormedAddCommGroup H') (hI' : InnerProductSpace ℂ H')
          (hC' : CompleteSpace H')
          (φ' : C₀(VietorisRipsComplex X R', ℂ) →⋆ₙₐ[ℂ] (H' →L[ℂ] H'))
          (hnd' : IsNondegenerateRep φ'),
          let _ := hP'; let _ := hN'; let _ := hI'; let _ := hC'
          IsStandardRep φ' ∧ ∃ (V : Set.Ici (1 : ℝ) → (H →L[ℂ] H'))
            (τ : EquivariantLocalizationAlgebra φ (1 : PUnit.{u + 1} →* _) hnd →⋆ₙₐ[ℂ]
              EquivariantLocalizationAlgebra φ' (1 : PUnit.{u + 1} →* _) hnd'),
            (∀ ε > 0, ∃ T ≥ (1 : ℝ), ∀ t : Set.Ici (1 : ℝ), T ≤ t.1 →
              IsCoveringIsometryLE φ φ' (VietorisRipsComplex.inclusion hle) ε (V t)) ∧
            (∀ u t, (τ u).1 t = (V t).comp ((u.1 t).comp (V t).adjoint)) ∧
            CStarAlgebra.NonUnitalK0.map τ x = 0

theorem coarseNovikovConjecture_of_coarseBaumConnesConjecture {X : Type u} [MetricSpace X]
    (hCBC : CoarseBaumConnesConjecture X) : CoarseNovikovConjecture X :=
  let ⟨kx, gKX, incl, asm, hAsm, hBij⟩ := hCBC
  ⟨kx, gKX, incl, asm, hAsm, fun i ↦ (hBij i).injective⟩

theorem coarseNovikovConjecture_of_lpCoarseEmbedding {X : Type u} [MetricSpace X]
    [DiscreteTopology X]
    (hBG : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X))
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hCBC : CoarseBaumConnesOfLpCoarseEmbedding.{u})
    {f : X → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)}
    (hf : @CoarseSpace.IsCoarseEmbedding X (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) f) :
    CoarseNovikovConjecture X :=
  coarseNovikovConjecture_of_coarseBaumConnesConjecture
    (hCBC.coarseBaumConnesConjecture hBG hp hf)

@[megatheorem_corollary] theorem strongNovikovConjecture_of_isATMenablyProper (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (hG : IsATMenablyProper G) : StrongNovikovConjecture G :=
  strongNovikovConjecture_of_baumConnesConjecture (baumConnesConjecture_of_isATMenablyProper G hG)

@[megatheorem_corollary] theorem strongNovikovConjecture_of_isWordHyperbolicGroup (G : Type u)
    [Group G] [TopologicalSpace G] [DiscreteTopology G] (hG : IsWordHyperbolicGroup G) :
    StrongNovikovConjecture G :=
  strongNovikovConjecture_of_baumConnesConjecture
    (baumConnesConjecture_of_isWordHyperbolicGroup G hG)

end CoarseNovikov

/-! ## Section 5: `[Nontrivial]` Witnesses under Standard Lean Axioms -/

section Witnesses

private noncomputable def intFlipOp : RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ :=
  lpPermCLM (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℕ))

private noncomputable def intRoeRepFun (f : C₀(ℤ, ℂ)) : RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ :=
  if h : ‖f‖ = 0 then 0
  else (‖f‖ : ℂ) • roeDiagCLM (fun p : ℤ × ℕ ↦ (‖f‖ : ℂ)⁻¹ * f p.1) fun p ↦ by
    have hp : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm h)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      inv_mul_le_iff₀ hp, mul_one, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact f.toBCF.norm_coe_le_norm p.1

private lemma intRoeRepFun_apply (f : C₀(ℤ, ℂ)) (ξ : RoeHilbert ℤ) (p : ℤ × ℕ) :
    intRoeRepFun f ξ p = f p.1 * ξ p := by
  unfold intRoeRepFun; by_cases hn : ‖f‖ = 0
  · obtain rfl : f = 0 := norm_eq_zero.mp hn; simp
  · simp only [hn, ↓reduceDIte, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      roeDiagCLM_apply]; field_simp [Complex.ofReal_ne_zero.mpr hn]

private noncomputable def intRoeRep : C₀(ℤ, ℂ) →⋆ₙₐ[ℂ] (RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ) where
  toFun := intRoeRepFun
  map_smul' _ _ := by ext ξ p; simp [intRoeRepFun_apply, mul_assoc]
  map_zero' := by ext ξ p; simp [intRoeRepFun_apply]
  map_add' _ _ := by ext ξ p; simp [intRoeRepFun_apply, add_mul]
  map_mul' _ _ := by ext ξ p; simp [intRoeRepFun_apply, mul_assoc]
  map_star' f := by
    have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun p ↦ by simp [intRoeRepFun_apply, RCLike.inner_apply]; ring

private def intDeltaC0 (k : ℤ) : C₀(ℤ, ℂ) where
  toFun m := if m = k then (1 : ℂ) else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := tendsto_const_nhds.congr' <| by
    filter_upwards [mem_cocompact.mpr ⟨{k}, isCompact_singleton, fun _ h ↦ h⟩] with m hm
    exact (ite_eq_right_iff.mpr fun h ↦ (hm h).elim).symm

private lemma isNondegenerateRep_intRoeRep : IsNondegenerateRep intRoeRep := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  rw [IsNondegenerateRep, dense_iff_closure_eq, eq_univ_iff_forall]; intro ξ
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) ξ)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun p _ ↦
      Submodule.subset_span ⟨intDeltaC0 p.1, lp.single 2 p (ξ p), by
        ext q; change _ = intRoeRepFun _ _ _; rw [intRoeRepFun_apply]
        change _ = (if q.1 = p.1 then (1 : ℂ) else 0) * _
        by_cases hqp : q = p; · subst hqp; simp
        · simp [lp.single_apply, Pi.single_eq_of_ne hqp]⟩)

private noncomputable def intSignUnitaryRep : ℤˣ →* unitary (RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ) where
  toFun u := if u = 1 then 1 else ⟨intFlipOp, by
    have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    have hstar : star intFlipOp = intFlipOp := ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ
      fun h ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          lp.inner_eq_tsum, lp.inner_eq_tsum,
          ← Equiv.tsum_eq (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℕ))]
        exact tsum_congr fun ⟨k, n⟩ ↦ by simp [intFlipOp]
    have hsq : intFlipOp * intFlipOp = 1 := by ext f ⟨k, n⟩; simp [intFlipOp]
    rw [Unitary.mem_iff, hstar, hsq]; exact ⟨rfl, rfl⟩⟩
  map_one' := by simp
  map_mul' u v := by
    have hsq : intFlipOp * intFlipOp = 1 := by ext f ⟨k, n⟩; simp [intFlipOp]
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · exact Subtype.ext <| by simpa using hsq.symm

private lemma intRoeRep_witnesses :
    (let _ : ContinuousConstSMul ℤˣ ℤ := ⟨fun _ ↦ continuous_of_discreteTopology⟩;
      IsGammaXModule intRoeRep intSignUnitaryRep) ∧
    (let _ : ContinuousConstSMul ℤˣ ℤ := ⟨fun _ ↦ continuous_of_discreteTopology⟩;
      ¬ IsGammaXModule intRoeRep (1 : ℤˣ →* unitary (RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ))) ∧
    ¬ HasRegularStabilizerRep intRoeRep intSignUnitaryRep ∧
    Nontrivial (EquivariantRoeAlgebra intRoeRep intSignUnitaryRep isNondegenerateRep_intRoeRep) ∧
    Nontrivial (EquivariantLocalizationAlgebra intRoeRep intSignUnitaryRep
      isNondegenerateRep_intRoeRep) := by
  refine ⟨?_, ?_, fun hreg ↦ ?_, ?_⟩
  · intro _ u f ξ; apply lp.ext; funext ⟨k, n⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      simp [intSignUnitaryRep, intFlipOp, intRoeRep, intRoeRepFun_apply]
  · intro _ hcov
    have h1 := congrArg (fun v : RoeHilbert ℤ ↦ v (1, 0))
      (hcov (-1) (intDeltaC0 1) (ell2Basis (ℤ × ℕ) (1, 0)))
    simp [intRoeRep, intRoeRepFun_apply, intDeltaC0] at h1
  · obtain ⟨hinv, K, _, _, _, hinf, V, hV⟩ := hreg (0 : ℤ) {0} (isOpen_discrete _) rfl
      fun g y hy ↦ by rcases hy with rfl; exact g.2
    have : Nontrivial K := by
      by_contra h; exact hinf (by let := not_nontrivial_iff_subsingleton.mp h; infer_instance)
    obtain ⟨k, hk⟩ := exists_ne (0 : K)
    let gneg : MulAction.stabilizer ℤˣ (0 : ℤ) := ⟨-1, by simp⟩
    let ξ : localSubspace intRoeRep ({0} : Set ℤ) := V.symm (lp.single 2 1 k)
    let S : Submodule ℂ (RoeHilbert ℤ) :=
      { carrier := { v | intFlipOp v = v }, zero_mem' := map_zero _
        add_mem' := fun hx hy ↦ by change intFlipOp (_ + _) = _; rw [map_add, hx, hy]
        smul_mem' := fun c _ hx ↦ by change intFlipOp (c • _) = _; rw [map_smul, hx] }
    have hfix : (intSignUnitaryRep (-1) : RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ) ξ.1 = ξ.1 :=
      closure_minimal (fun v hv ↦ Submodule.span_induction (p := fun w _ ↦ w ∈ S)
        (fun _ hu ↦ by
          rcases hu with ⟨f, η, hf, rfl⟩; apply lp.ext; funext ⟨m, n⟩
          change intRoeRepFun f η (-m, n) = intRoeRepFun f η (m, n)
          rw [intRoeRepFun_apply, intRoeRepFun_apply]; by_cases hm : m = 0
          · subst hm; simp
          · simp [by_contra fun hne ↦ hm (hf hne),
              by_contra fun hne ↦ hm (neg_eq_zero.mp (hf hne))])
        S.zero_mem (fun _ _ _ _ hx hy ↦ S.add_mem hx hy) (fun c _ _ hx ↦ S.smul_mem c hx) hv)
        (isClosed_eq intFlipOp.continuous continuous_id) ξ.2
    have hEq := hV gneg ξ 1
    rw [show (⟨(intSignUnitaryRep gneg.1 : RoeHilbert ℤ →L[ℂ] RoeHilbert ℤ) ξ.1, hinv gneg ξ⟩ :
        localSubspace intRoeRep ({0} : Set ℤ)) = ξ from Subtype.ext hfix] at hEq
    simp only [ξ, LinearIsometryEquiv.apply_symm_apply, lp.single_apply, Pi.single_eq_same] at hEq
    rw [Pi.single_eq_of_ne (fun h ↦ by
      have := congrArg Subtype.val h; norm_num [gneg] at this)] at hEq
    exact hk hEq
  · have hprop0 : HasModulePropagationLE intRoeRep 0 (roeRankOne ℤ 0 0 0 0) :=
      ⟨le_rfl, fun f g hfg ↦ by
        ext ξ ⟨k, n⟩; simp only [ContinuousLinearMap.comp_apply, intRoeRep, intRoeRepFun_apply,
          NonUnitalStarAlgHom.coe_mk, roeRankOne_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          inner_ell2Basis_left, zero_apply, lp.coeFn_zero, Pi.zero_apply]
        by_cases hk : (k, n) = (0, 0)
        · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩; by_cases h0 : f 0 = 0 ∨ g 0 = 0
          · rcases h0 with h | h <;> simp [h]
          · push Not at h0; exact absurd (hfg 0 (subset_tsupport f h0.1) 0
              (subset_tsupport g h0.2)) (by simp)
        · simp [ell2Basis_apply_of_ne hk]⟩
    have hmem : roeRankOne ℤ 0 0 0 0 ∈ algebraicEquivariantRoeAlgebra
        intRoeRep intSignUnitaryRep isNondegenerateRep_intRoeRep := by
      refine ⟨fun u ↦ ?_, ⟨0, hprop0⟩, isModuleLocallyCompact_of_isCompactOperator intRoeRep
        (isCompactOperator_roeRankOne 0 0 0 0)⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · ext ξ p; simp [intSignUnitaryRep]
      · ext ξ ⟨k, n⟩; simp only [intSignUnitaryRep, ContinuousLinearMap.comp_apply,
          roeRankOne_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, inner_ell2Basis_left]
        change (ξ (0, 0) • ell2Basis (ℤ × ℕ) (0, 0)) (-k, n) =
          ξ (-0, 0) * ell2Basis (ℤ × ℕ) (0, 0) (k, n)
        rw [neg_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k = 0; · subst hk; simp
        · simp [ell2Basis_apply_of_ne (show (-k, n) ≠ (0, 0) from fun h ↦
              hk (neg_eq_zero.mp (congrArg Prod.fst h))),
            ell2Basis_apply_of_ne (show (k, n) ≠ (0, 0) from fun h ↦ hk (congrArg Prod.fst h))]
    exact ⟨⟨⟨⟨roeRankOne ℤ 0 0 0 0, NonUnitalStarSubalgebra.le_topologicalClosure _ hmem⟩, 0,
        fun h ↦ roeRankOne_ne_zero (X := ℤ) 0 0 0 0 (congrArg Subtype.val h)⟩⟩,
      ⟨⟨⟨BoundedContinuousFunction.const (Ici (1 : ℝ)) (roeRankOne ℤ 0 0 0 0),
          NonUnitalStarSubalgebra.le_topologicalClosure _ ⟨uniformContinuous_const, fun _ ↦ hmem,
            ⟨0, fun _ ↦ hprop0⟩, fun ε hε ↦ ⟨1, le_rfl, fun _ _ ↦ hprop0.mono hε.le⟩⟩⟩, 0,
        fun h ↦ roeRankOne_ne_zero (X := ℤ) 0 0 0 0
          (by simpa using congrArg (fun a ↦ a.1 ⟨1, le_rfl⟩) h)⟩⟩⟩

example : IsIdempotentElem (wassermannIdempotent (0 : ℂ) 1) ∧
    ¬ IsSelfAdjoint (wassermannIdempotent (0 : ℂ) 1) :=
  ⟨isIdempotentElem_wassermannIdempotent (0 : ℂ) 1, fun h ↦ by
    have h10 := congrFun (congrFun h.star_eq 0) 1; simp [wassermannIdempotent] at h10⟩

end Witnesses

end PaperLib.Analysis.CStarAlgebra.KasparovAssembly.LocalizationIndex
