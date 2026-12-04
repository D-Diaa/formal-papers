module

public import PaperLib.RepresentationTheory.Reductive.Satake
public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.TwistedIntertwiningTrace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.RepresentationTheory.Irreducible

/-!
# Matrix-Coefficient Pseudocoefficients, Harish-Chandra Character Inversion, and Spectral Separation

This module establishes the spectral isolation toolkit used to separate individual automorphic or
discrete-series representations in the Arthur–Selberg and twisted trace formulas:

1. **Formal-degree matrix-coefficient pseudocoefficients and Schur orthogonality**: Given a unitary
   representation $\sigma : G \to \mathrm{U}(V)$ with formal degree $d > 0$ and vector $v \in V$,
   the matrix-coefficient pseudocoefficient $f_{\sigma, v}(g) = d\,\langle \sigma(g)v, v \rangle$
   (in Mathlib's conjugate-linear-first inner-product convention) integrates against $\sigma$ to
   the rank-one operator $|v\rangle\langle v|$ of trace $\|v\|^2$ (trace $1$ for $\|v\| = 1$), and
   to $0$ against every matrix-coefficient-orthogonal representation $\pi$. For compact groups with
   normalized Haar probability measure, we prove unconditionally from Schur orthogonality that
   every finite-dimensional continuous unitary irreducible representation has formal degree
   $\dim_{\mathbb{C}} V$ and that inequivalent irreducibles have orthogonal matrix coefficients.
2. **Tempered pseudocoefficients and Harish-Chandra character inversion**: We define tempered
   pseudocoefficients selecting a single representation from a unitary family, realize them via
   formal-degree pseudocoefficients, define orbital integrals
   $O_\gamma(f) = \int_G f(x^{-1}\gamma x)\,\mathrm{d}\mu(x)$, prove the finite-dimensional
   character-trace identity $\mathrm{Tr}(\sigma(f)) = \int_G f(g)\,\Theta_\sigma(g)\,\mathrm{d}\mu$,
   and prove Harish-Chandra character inversion
   $O_\gamma(f_{\sigma, v}) = \overline{\Theta_\sigma(\gamma)}$ for compact-group irreducibles.
3. **Spectral separation outside a finite set of bad places $S$**: From linear independence of
   algebra homomorphisms and finite-set induction, we prove unconditionally that finite products of
   local Hecke algebra characters separate distinct unramified character families outside any
   finite set $S$ of bad places, and transfer this to Satake parameters via the Satake isomorphism.
4. **Non-vacuity and sharpness witnesses**: We construct the explicit non-abelian $2$-dimensional
   irreducible representation of $S_3$ (formal degree $2 > 0$) alongside its trivial and sign
   representations, verifying pseudocoefficient trace isolation and character inversion, together
   with a polynomial-Hecke spectral separation witness and negative `HasFormalDegree` witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `matrixCoeffPseudocoeff`, `HasFormalDegree`, `AreMatrixCoeffOrthogonal`.
- `integratedUnitaryCLM_matrixCoeffPseudocoeff_self`,
  `operatorTrace_matrixCoeffPseudocoeff_self`,
  `integratedUnitaryCLM_matrixCoeffPseudocoeff_orthogonal`,
  `operatorTrace_matrixCoeffPseudocoeff_orthogonal`.
- `unitaryHomOfContRep`, `hasFormalDegree_of_compact_irreducible`,
  `areMatrixCoeffOrthogonal_of_compact_nonisomorphic`,
  `operatorTrace_matrixCoeffPseudocoeff_compact_self`,
  `operatorTrace_matrixCoeffPseudocoeff_compact_orthogonal`.
- `IsTemperedPseudocoeff`, `isTemperedPseudocoeff_matrixCoeffPseudocoeff`, `orbitalIntegral`,
  `orbitalIntegral_eq_conj_trace_of_average`,
  `orbitalIntegral_matrixCoeffPseudocoeff_eq_conj_character`,
  `operatorTrace_integratedUnitaryCLM_eq_integral_mul_character`.
- `heckeProdEval`, `linearIndependent_heckeProdEval`, `spectral_separation_outside_S`,
  `spectral_separation_outside_S_of_pairwise_distinct`, `spectral_separation_satake`.

## References

- L. Clozel and P. Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de Lie
  réductifs*, Invent. Math. 77 (1984), 427–453.
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), 1–111.
- R. E. Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988), 629–646.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257, 1999.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace HeckeCosetModule

namespace PaperLib.RepresentationTheory.TwistedTrace

/-! ### 1. Formal-Degree Matrix-Coefficient Pseudocoefficients and Schur Orthogonality -/

section MatrixCoeffPseudocoeff

variable {G : Type*} [Group G]
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The matrix-coefficient pseudocoefficient $f_{\sigma, v}(g) = d\,\langle \sigma(g)v, v \rangle$
attached to a formal degree $d \in \mathbb{R}$, unitary representation $\sigma$, and $v \in V$. -/
def matrixCoeffPseudocoeff (d : ℝ) (σ : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (g : G) : ℂ :=
  (d : ℂ) * ⟪σ g v, v⟫_ℂ

/-- Definitional unfolding of `matrixCoeffPseudocoeff`. -/
lemma matrixCoeffPseudocoeff_def (d : ℝ) (σ : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) :
    matrixCoeffPseudocoeff d σ v = fun g ↦ (d : ℂ) * ⟪σ g v, v⟫_ℂ := by rfl

/-- Pointwise evaluation of `matrixCoeffPseudocoeff`. -/
@[simp, grind =] lemma matrixCoeffPseudocoeff_apply (d : ℝ) (σ : G →* (V ≃ₗᵢ[ℂ] V))
    (v : V) (g : G) : matrixCoeffPseudocoeff d σ v g = (d : ℂ) * ⟪σ g v, v⟫_ℂ := by rfl

/-- Value of `matrixCoeffPseudocoeff` at the group identity: $f_{\sigma, v}(1) = d\,\|v\|^2$. -/
lemma matrixCoeffPseudocoeff_one (d : ℝ) (σ : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) :
    matrixCoeffPseudocoeff d σ v 1 = (d : ℂ) * (‖v‖ : ℂ) ^ 2 := by
  rw [matrixCoeffPseudocoeff_apply, map_one]
  change (d : ℂ) * ⟪v, v⟫_ℂ = (d : ℂ) * (‖v‖ : ℂ) ^ 2
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]

/-- At a unit vector $\|v\| = 1$, $f_{\sigma, v}(1) = d$. -/
lemma matrixCoeffPseudocoeff_one_of_norm_eq_one (d : ℝ) (σ : G →* (V ≃ₗᵢ[ℂ] V)) {v : V}
    (hv : ‖v‖ = 1) : matrixCoeffPseudocoeff d σ v 1 = (d : ℂ) := by simp [hv]

/-- The matrix-coefficient pseudocoefficient of the zero vector vanishes identically. -/
@[simp] lemma matrixCoeffPseudocoeff_zero_vec (d : ℝ) (σ : G →* (V ≃ₗᵢ[ℂ] V)) :
    matrixCoeffPseudocoeff d σ (0 : V) = 0 := by ext g; simp

variable [MeasurableSpace G]

/-- A unitary representation $\sigma : G \to \mathrm{U}(V)$ has **formal degree** $d > 0$ with
respect to $\mu_G$ if all pairwise products of matrix coefficients are $\mu_G$-integrable and
satisfy $\int_G \langle \sigma(g)u_2, w_2 \rangle\,\overline{\langle \sigma(g)u_1, w_1 \rangle}\,
\mathrm{d}\mu_G(g) = d^{-1}\,\overline{\langle u_1, u_2 \rangle}\,\langle w_1, w_2 \rangle$. -/
def HasFormalDegree (μG : Measure G) (σ : G →* (V ≃ₗᵢ[ℂ] V)) (d : ℝ) : Prop :=
  0 < d ∧ ∀ u₁ w₁ u₂ w₂ : V,
    Integrable (fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ) μG ∧
    ∫ g, ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ ∂μG =
      ((d : ℂ)⁻¹) * (starRingEnd ℂ ⟪u₁, u₂⟫_ℂ * ⟪w₁, w₂⟫_ℂ)

/-- Definitional unfolding of `HasFormalDegree`. -/
lemma hasFormalDegree_def (μG : Measure G) (σ : G →* (V ≃ₗᵢ[ℂ] V)) (d : ℝ) :
    HasFormalDegree μG σ d =
      (0 < d ∧ ∀ u₁ w₁ u₂ w₂ : V,
        Integrable (fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ) μG ∧
        ∫ g, ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ ∂μG =
          ((d : ℂ)⁻¹) * (starRingEnd ℂ ⟪u₁, u₂⟫_ℂ * ⟪w₁, w₂⟫_ℂ)) := by rfl

/-- Logical characterization of `HasFormalDegree`. -/
@[grind =] lemma hasFormalDegree_iff (μG : Measure G) (σ : G →* (V ≃ₗᵢ[ℂ] V)) (d : ℝ) :
    HasFormalDegree μG σ d ↔
      0 < d ∧ ∀ u₁ w₁ u₂ w₂ : V,
        Integrable (fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ) μG ∧
        ∫ g, ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ ∂μG =
          ((d : ℂ)⁻¹) * (starRingEnd ℂ ⟪u₁, u₂⟫_ℂ * ⟪w₁, w₂⟫_ℂ) := by rfl

/-- Positivity of the formal degree. -/
lemma HasFormalDegree.pos {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (h : HasFormalDegree μG σ d) : 0 < d := h.1

/-- Integrability of products of matrix coefficients of a formal-degree representation. -/
lemma HasFormalDegree.integrable {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (h : HasFormalDegree μG σ d) (u₁ w₁ u₂ w₂ : V) :
    Integrable (fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ) μG := (h.2 u₁ w₁ u₂ w₂).1

/-- Schur orthogonality integral identity for a formal-degree representation. -/
lemma HasFormalDegree.integral_eq {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ}
    (h : HasFormalDegree μG σ d) (u₁ w₁ u₂ w₂ : V) :
    ∫ g, ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ ∂μG =
      ((d : ℂ)⁻¹) * (starRingEnd ℂ ⟪u₁, u₂⟫_ℂ * ⟪w₁, w₂⟫_ℂ) := (h.2 u₁ w₁ u₂ w₂).2

/-- Two unitary representations $\sigma, \pi$ are **matrix-coefficient orthogonal** with respect to
$\mu_G$ if every product
$\langle \sigma(g)u_2, w_2 \rangle\,\overline{\langle \pi(g)u_1, w_1 \rangle}$ is
$\mu_G$-integrable with integral zero. -/
def AreMatrixCoeffOrthogonal (μG : Measure G) (σ : G →* (V ≃ₗᵢ[ℂ] V))
    (π : G →* (W ≃ₗᵢ[ℂ] W)) : Prop :=
  ∀ (u₁ w₁ : W) (u₂ w₂ : V),
    Integrable (fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ) μG ∧
    ∫ g, ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ ∂μG = 0

/-- Definitional unfolding of `AreMatrixCoeffOrthogonal`. -/
lemma areMatrixCoeffOrthogonal_def (μG : Measure G) (σ : G →* (V ≃ₗᵢ[ℂ] V))
    (π : G →* (W ≃ₗᵢ[ℂ] W)) :
    AreMatrixCoeffOrthogonal μG σ π =
      (∀ (u₁ w₁ : W) (u₂ w₂ : V),
        Integrable (fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ) μG ∧
        ∫ g, ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ ∂μG = 0) := by rfl

/-- Logical characterization of `AreMatrixCoeffOrthogonal`. -/
@[grind =] lemma areMatrixCoeffOrthogonal_iff (μG : Measure G) (σ : G →* (V ≃ₗᵢ[ℂ] V))
    (π : G →* (W ≃ₗᵢ[ℂ] W)) :
    AreMatrixCoeffOrthogonal μG σ π ↔
      ∀ (u₁ w₁ : W) (u₂ w₂ : V),
        Integrable (fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ) μG ∧
        ∫ g, ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ ∂μG = 0 := by rfl

/-- Symmetry of matrix-coefficient orthogonality. -/
theorem AreMatrixCoeffOrthogonal.symm {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)}
    {π : G →* (W ≃ₗᵢ[ℂ] W)} (h : AreMatrixCoeffOrthogonal μG σ π) :
    AreMatrixCoeffOrthogonal μG π σ := by
  intro u₂ w₂ u₁ w₁
  have hconj : (fun g ↦ ⟪π g u₁, w₁⟫_ℂ * starRingEnd ℂ ⟪σ g u₂, w₂⟫_ℂ) =
      fun g ↦ starRingEnd ℂ (⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ) := by
    ext g; simp [mul_comm]
  rw [hconj]
  exact ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp (h u₁ w₁ u₂ w₂).1, by
    rw [integral_conj, (h u₁ w₁ u₂ w₂).2, map_zero]⟩

/-- **Self-action of a matrix-coefficient pseudocoefficient**: integrating
$f_{\sigma, v}(g) = d\,\langle \sigma(g)v, v \rangle$ against $\sigma$ produces the rank-one
operator $u \mapsto \langle v, u \rangle\,v$. -/
theorem integratedUnitaryCLM_matrixCoeffPseudocoeff_self [CompleteSpace V]
    {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ} (v : V)
    (hdeg : HasFormalDegree μG σ d)
    (htest : IsIntegrableUnitaryTest μG σ (matrixCoeffPseudocoeff d σ v)) :
    integratedUnitaryCLM μG σ (matrixCoeffPseudocoeff d σ v) =
      InnerProductSpace.rankOne ℂ v v := by
  ext u; apply ext_inner_left ℂ; intro w
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG σ htest u]
  have hcomm := (innerSL ℂ w).integral_comp_comm (((isIntegrableUnitaryTest_iff _ _ _).1 htest).2 u)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have hpt : (fun g ↦ ⟪w, matrixCoeffPseudocoeff d σ v g • σ g u⟫_ℂ) =
      fun g ↦ (d : ℂ) * (⟪σ g v, v⟫_ℂ * starRingEnd ℂ ⟪σ g u, w⟫_ℂ) := by
    ext g; rw [matrixCoeffPseudocoeff_apply, inner_smul_right, inner_conj_symm]; ring
  rw [hpt, integral_const_mul, hdeg.integral_eq u w v v]
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdeg.pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, inner_conj_symm]
  simp [InnerProductSpace.rankOne_apply, inner_smul_right]

/-- The integrated self-action of $f_{\sigma, v}$ is trace-class. -/
theorem integratedUnitaryCLM_matrixCoeffPseudocoeff_mem_traceClass [CompleteSpace V]
    {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ} (v : V)
    (hdeg : HasFormalDegree μG σ d)
    (htest : IsIntegrableUnitaryTest μG σ (matrixCoeffPseudocoeff d σ v)) :
    integratedUnitaryCLM μG σ (matrixCoeffPseudocoeff d σ v) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge V V).finiteSubmodule := by
  rw [integratedUnitaryCLM_matrixCoeffPseudocoeff_self v hdeg htest]
  exact rankOne_mem_traceClass v v

/-- The operator trace of $\sigma(f_{\sigma, v})$ equals $\|v\|^2$. -/
theorem operatorTrace_matrixCoeffPseudocoeff_self_eq_norm_sq [CompleteSpace V]
    {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ} (v : V)
    (hdeg : HasFormalDegree μG σ d)
    (htest : IsIntegrableUnitaryTest μG σ (matrixCoeffPseudocoeff d σ v)) :
    hilbertOperatorTrace (integratedUnitaryCLM μG σ (matrixCoeffPseudocoeff d σ v)) =
      (‖v‖ : ℂ) ^ 2 := by
  rw [integratedUnitaryCLM_matrixCoeffPseudocoeff_self v hdeg htest,
    hilbertOperatorTrace_rankOne, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]

/-- **Unit-vector trace normalization**: for $\|v\| = 1$,
$\mathrm{Tr}(\sigma(f_{\sigma, v})) = 1$. -/
theorem operatorTrace_matrixCoeffPseudocoeff_self [CompleteSpace V]
    {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {d : ℝ} {v : V}
    (hv : ‖v‖ = 1) (hdeg : HasFormalDegree μG σ d)
    (htest : IsIntegrableUnitaryTest μG σ (matrixCoeffPseudocoeff d σ v)) :
    hilbertOperatorTrace (integratedUnitaryCLM μG σ (matrixCoeffPseudocoeff d σ v)) =
      1 := by
  rw [operatorTrace_matrixCoeffPseudocoeff_self_eq_norm_sq v hdeg htest, hv]; simp

/-- **Vanishing on matrix-coefficient-orthogonal representations**: if $\sigma$ and $\pi$ have
orthogonal matrix coefficients, then $\pi(f_{\sigma, v}) = 0$. -/
theorem integratedUnitaryCLM_matrixCoeffPseudocoeff_orthogonal [CompleteSpace W]
    {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {π : G →* (W ≃ₗᵢ[ℂ] W)} {d : ℝ} (v : V)
    (horth : AreMatrixCoeffOrthogonal μG σ π)
    (htest : IsIntegrableUnitaryTest μG π (matrixCoeffPseudocoeff d σ v)) :
    integratedUnitaryCLM μG π (matrixCoeffPseudocoeff d σ v) = 0 := by
  ext u; apply ext_inner_left ℂ; intro w
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG π htest u]
  have hcomm := (innerSL ℂ w).integral_comp_comm (((isIntegrableUnitaryTest_iff _ _ _).1 htest).2 u)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have hpt : (fun g ↦ ⟪w, matrixCoeffPseudocoeff d σ v g • π g u⟫_ℂ) =
      fun g ↦ (d : ℂ) * (⟪σ g v, v⟫_ℂ * starRingEnd ℂ ⟪π g u, w⟫_ℂ) := by
    ext g; rw [matrixCoeffPseudocoeff_apply, inner_smul_right, inner_conj_symm]; ring
  rw [hpt, integral_const_mul, (horth u w v v).2, mul_zero]; simp

/-- The integrated action of $f_{\sigma, v}$ on an orthogonal representation is trace-class. -/
theorem integratedUnitaryCLM_matrixCoeffPseudocoeff_orthogonal_mem_traceClass [CompleteSpace W]
    {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {π : G →* (W ≃ₗᵢ[ℂ] W)} {d : ℝ} (v : V)
    (horth : AreMatrixCoeffOrthogonal μG σ π)
    (htest : IsIntegrableUnitaryTest μG π (matrixCoeffPseudocoeff d σ v)) :
    integratedUnitaryCLM μG π (matrixCoeffPseudocoeff d σ v) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge W W).finiteSubmodule := by
  rw [integratedUnitaryCLM_matrixCoeffPseudocoeff_orthogonal v horth htest]
  exact Submodule.zero_mem _

/-- **Vanishing of operator trace on orthogonal representations**:
$\mathrm{Tr}(\pi(f_{\sigma, v})) = 0$. -/
theorem operatorTrace_matrixCoeffPseudocoeff_orthogonal [CompleteSpace W]
    {μG : Measure G} {σ : G →* (V ≃ₗᵢ[ℂ] V)} {π : G →* (W ≃ₗᵢ[ℂ] W)} {d : ℝ} (v : V)
    (horth : AreMatrixCoeffOrthogonal μG σ π)
    (htest : IsIntegrableUnitaryTest μG π (matrixCoeffPseudocoeff d σ v)) :
    hilbertOperatorTrace (integratedUnitaryCLM μG π (matrixCoeffPseudocoeff d σ v)) =
      0 := by
  rw [integratedUnitaryCLM_matrixCoeffPseudocoeff_orthogonal v horth htest]
  exact hilbertOperatorTrace_zero

end MatrixCoeffPseudocoeff

/-! ### 2. Bridge to Compact Groups and Schur Orthogonality -/

section UnitaryHomBridge

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The group homomorphism $G \to \mathrm{U}(V)$ attached to a unitary continuous representation
`σ : ContRepresentation ℂ G V`. -/
noncomputable def unitaryHomOfContRep (σ : ContRepresentation ℂ G V) (hunit : σ.IsUnitary) :
    G →* (V ≃ₗᵢ[ℂ] V) where
  toFun g := hunit.toLinearIsometryEquiv g
  map_one' := by ext v; simp [ContRepresentation.IsUnitary.coe_toLinearIsometryEquiv]
  map_mul' g₁ g₂ := by ext v; simp [ContRepresentation.IsUnitary.coe_toLinearIsometryEquiv, map_mul]

/-- Definitional unfolding of `unitaryHomOfContRep`. -/
lemma unitaryHomOfContRep_def (σ : ContRepresentation ℂ G V) (hunit : σ.IsUnitary) (g : G) :
    unitaryHomOfContRep σ hunit g = hunit.toLinearIsometryEquiv g := by rfl

/-- Pointwise action of `unitaryHomOfContRep`. -/
@[simp, grind =] lemma unitaryHomOfContRep_apply (σ : ContRepresentation ℂ G V)
    (hunit : σ.IsUnitary) (g : G) (v : V) :
    unitaryHomOfContRep σ hunit g v = σ g v := by
  rw [unitaryHomOfContRep_def, ContRepresentation.IsUnitary.coe_toLinearIsometryEquiv]

end UnitaryHomBridge

section CompactGroupBridge

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_inner_contRep (σ : ContRepresentation ℂ G V) (hσ : Continuous σ)
    (u w : V) : Continuous (fun g ↦ ⟪σ g u, w⟫_ℂ) := by
  convert (ContRepresentation.matrixCoeff σ hσ u w).continuous using 1
  ext g; exact (ContRepresentation.matrixCoeff_apply σ hσ u w g).symm

/-- Every matrix-coefficient pseudocoefficient of a continuous unitary representation of a compact
group is an integrable unitary test function for any continuous unitary representation. -/
theorem isIntegrableUnitaryTest_matrixCoeffPseudocoeff_of_compact
    (σ : ContRepresentation ℂ G V) (hσ : Continuous σ) (hunitσ : σ.IsUnitary)
    (π : ContRepresentation ℂ G W) (hπ : Continuous π) (hunitπ : π.IsUnitary)
    (d : ℝ) (v : V) :
    IsIntegrableUnitaryTest (TauCeti.haarProb G)
      (unitaryHomOfContRep π hunitπ)
      (matrixCoeffPseudocoeff d (unitaryHomOfContRep σ hunitσ) v) := by
  have hcont_f : Continuous (matrixCoeffPseudocoeff d (unitaryHomOfContRep σ hunitσ) v) := by
    have hf : matrixCoeffPseudocoeff d (unitaryHomOfContRep σ hunitσ) v =
        fun g ↦ (d : ℂ) * ⟪σ g v, v⟫_ℂ := by
      ext g; rw [matrixCoeffPseudocoeff_apply, unitaryHomOfContRep_apply]
    rw [hf]; exact continuous_const.mul (continuous_inner_contRep σ hσ v v)
  rw [isIntegrableUnitaryTest_iff]
  refine ⟨hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun u ↦ ?_⟩
  have hcont_πu : Continuous (fun g ↦ unitaryHomOfContRep π hunitπ g u) := by
    have h1 : Continuous (fun g ↦ π g u) :=
      (ContinuousLinearMap.apply ℂ W u).continuous.comp hπ
    simpa only [unitaryHomOfContRep_apply] using h1
  exact (hcont_f.smul hcont_πu).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Compact-group formal degree theorem**: every finite-dimensional continuous unitary
irreducible representation $\sigma$ of a compact group $G$ has formal degree
$d(\sigma) = \dim_{\mathbb{C}} V$ with respect to normalized Haar probability measure. -/
theorem hasFormalDegree_of_compact_irreducible [FiniteDimensional ℂ V]
    (σ : ContRepresentation ℂ G V) (hσ : Continuous σ) (hunit : σ.IsUnitary)
    (hirr : Representation.IsIrreducible σ.toRepresentation) :
    HasFormalDegree (TauCeti.haarProb G) (unitaryHomOfContRep σ hunit)
      (Module.finrank ℂ V : ℝ) := by
  refine ⟨by exact_mod_cast Representation.IsIrreducible.finrank_pos hirr, fun u₁ w₁ u₂ w₂ ↦ ?_⟩
  have hcont : Continuous (fun g ↦
      ⟪unitaryHomOfContRep σ hunit g u₂, w₂⟫_ℂ *
        starRingEnd ℂ ⟪unitaryHomOfContRep σ hunit g u₁, w₁⟫_ℂ) := by
    have heq : (fun g ↦ ⟪unitaryHomOfContRep σ hunit g u₂, w₂⟫_ℂ *
        starRingEnd ℂ ⟪unitaryHomOfContRep σ hunit g u₁, w₁⟫_ℂ) =
        fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪σ g u₁, w₁⟫_ℂ := by
      ext g; simp only [unitaryHomOfContRep_apply]
    rw [heq]
    exact (continuous_inner_contRep σ hσ u₂ w₂).mul
      (Complex.continuous_conj.comp (continuous_inner_contRep σ hσ u₁ w₁))
  refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  simp only [unitaryHomOfContRep_apply]
  rw [← ContRepresentation.inner_matrixCoeffLp σ hσ σ hσ u₁ w₁ u₂ w₂,
    ContRepresentation.schur_orthogonality_self σ hσ hunit hirr u₁ w₁ u₂ w₂]
  push_cast; rfl

/-- **Compact-group second Schur orthogonality bridge**: inequivalent finite-dimensional continuous
unitary irreducible representations of a compact group have orthogonal matrix coefficients. -/
theorem areMatrixCoeffOrthogonal_of_compact_nonisomorphic
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (σ : ContRepresentation ℂ G V) (hσ : Continuous σ) (hunitσ : σ.IsUnitary)
    (hirrσ : Representation.IsIrreducible σ.toRepresentation)
    (π : ContRepresentation ℂ G W) (hπ : Continuous π) (hunitπ : π.IsUnitary)
    (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv σ π)) :
    AreMatrixCoeffOrthogonal (TauCeti.haarProb G)
      (unitaryHomOfContRep σ hunitσ) (unitaryHomOfContRep π hunitπ) := by
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hne' : IsEmpty (_root_.ContRepresentation.Equiv π σ) := ⟨fun e ↦ hne.false e.symm⟩
  intro u₁ w₁ u₂ w₂
  have hcont : Continuous (fun g ↦
      ⟪unitaryHomOfContRep σ hunitσ g u₂, w₂⟫_ℂ *
        starRingEnd ℂ ⟪unitaryHomOfContRep π hunitπ g u₁, w₁⟫_ℂ) := by
    have heq : (fun g ↦ ⟪unitaryHomOfContRep σ hunitσ g u₂, w₂⟫_ℂ *
        starRingEnd ℂ ⟪unitaryHomOfContRep π hunitπ g u₁, w₁⟫_ℂ) =
        fun g ↦ ⟪σ g u₂, w₂⟫_ℂ * starRingEnd ℂ ⟪π g u₁, w₁⟫_ℂ := by
      ext g; simp only [unitaryHomOfContRep_apply]
    rw [heq]
    exact (continuous_inner_contRep σ hσ u₂ w₂).mul
      (Complex.continuous_conj.comp (continuous_inner_contRep π hπ u₁ w₁))
  refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  simp only [unitaryHomOfContRep_apply]
  rw [← ContRepresentation.inner_matrixCoeffLp π hπ σ hσ u₁ w₁ u₂ w₂,
    ContRepresentation.schur_orthogonality π hπ σ hσ hunitσ hirrπ hirrσ hne' u₁ w₁ u₂ w₂]

/-- **Compact-group Schur trace isolation (self)**: for a finite-dimensional unitary irreducible
representation $\sigma$ and unit vector $v$, $\mathrm{Tr}(\sigma(f_{\sigma, v})) = 1$. -/
theorem operatorTrace_matrixCoeffPseudocoeff_compact_self [FiniteDimensional ℂ V]
    (σ : ContRepresentation ℂ G V) (hσ : Continuous σ) (hunit : σ.IsUnitary)
    (hirr : Representation.IsIrreducible σ.toRepresentation) {v : V} (hv : ‖v‖ = 1) :
    let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    hilbertOperatorTrace (integratedUnitaryCLM (TauCeti.haarProb G) (unitaryHomOfContRep σ hunit)
      (matrixCoeffPseudocoeff (Module.finrank ℂ V : ℝ)
        (unitaryHomOfContRep σ hunit) v)) = 1 := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact operatorTrace_matrixCoeffPseudocoeff_self hv
    (hasFormalDegree_of_compact_irreducible σ hσ hunit hirr)
    (isIntegrableUnitaryTest_matrixCoeffPseudocoeff_of_compact σ hσ hunit σ hσ hunit _ v)

/-- **Compact-group Schur trace isolation (orthogonal)**: for inequivalent finite-dimensional
unitary irreducible representations $\sigma \not\simeq \pi$,
$\mathrm{Tr}(\pi(f_{\sigma, v})) = 0$. -/
theorem operatorTrace_matrixCoeffPseudocoeff_compact_orthogonal
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (σ : ContRepresentation ℂ G V) (hσ : Continuous σ) (hunitσ : σ.IsUnitary)
    (hirrσ : Representation.IsIrreducible σ.toRepresentation)
    (π : ContRepresentation ℂ G W) (hπ : Continuous π) (hunitπ : π.IsUnitary)
    (hirrπ : Representation.IsIrreducible π.toRepresentation)
    (hne : IsEmpty (_root_.ContRepresentation.Equiv σ π)) (v : V) :
    let _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    hilbertOperatorTrace (integratedUnitaryCLM (TauCeti.haarProb G) (unitaryHomOfContRep π hunitπ)
      (matrixCoeffPseudocoeff (Module.finrank ℂ V : ℝ)
        (unitaryHomOfContRep σ hunitσ) v)) = 0 := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  exact operatorTrace_matrixCoeffPseudocoeff_orthogonal v
    (areMatrixCoeffOrthogonal_of_compact_nonisomorphic σ hσ hunitσ hirrσ π hπ hunitπ hirrπ hne)
    (isIntegrableUnitaryTest_matrixCoeffPseudocoeff_of_compact σ hσ hunitσ π hπ hunitπ _ v)

end CompactGroupBridge

/-! ### 3. Tempered Pseudocoefficients and Harish-Chandra Character Inversion -/

section PseudocoefficientsAndOrbitalIntegrals

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Predicate that a test function $f : G \to \mathbb{C}$ is a **tempered pseudocoefficient**
selecting representation $i_0$ from a family $\rho = (\rho_i)_{i \in \iota}$ of unitary
representations: for every $i \in \iota$, $f$ is an integrable unitary test function for $\rho_i$,
$\rho_i(f)$ is trace-class, and $\mathrm{Tr}(\rho_i(f)) = \delta_{i, i_0}$. -/
def IsTemperedPseudocoeff {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (μG : Measure G) (ρ : ∀ i : ι, G →* (H i ≃ₗᵢ[ℂ] H i)) (i₀ : ι) (f : G → ℂ) : Prop :=
  ∀ i : ι,
    IsIntegrableUnitaryTest μG (ρ i) f ∧
    integratedUnitaryCLM μG (ρ i) f ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (H i) (H i)).finiteSubmodule ∧
    (i = i₀ → hilbertOperatorTrace (integratedUnitaryCLM μG (ρ i) f) = 1) ∧
    (i ≠ i₀ → hilbertOperatorTrace (integratedUnitaryCLM μG (ρ i) f) = 0)

/-- Definitional unfolding of `IsTemperedPseudocoeff`. -/
lemma isTemperedPseudocoeff_def {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (μG : Measure G) (ρ : ∀ i : ι, G →* (H i ≃ₗᵢ[ℂ] H i)) (i₀ : ι) (f : G → ℂ) :
    IsTemperedPseudocoeff μG ρ i₀ f =
      (∀ i : ι,
        IsIntegrableUnitaryTest μG (ρ i) f ∧
        integratedUnitaryCLM μG (ρ i) f ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (H i) (H i)).finiteSubmodule ∧
        (i = i₀ → hilbertOperatorTrace (integratedUnitaryCLM μG (ρ i) f) = 1) ∧
        (i ≠ i₀ → hilbertOperatorTrace (integratedUnitaryCLM μG (ρ i) f) = 0)) := by rfl

/-- Kronecker-delta characterization of `IsTemperedPseudocoeff` when `ι` has decidable equality. -/
@[grind =] lemma isTemperedPseudocoeff_iff {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (μG : Measure G) (ρ : ∀ i : ι, G →* (H i ≃ₗᵢ[ℂ] H i)) (i₀ : ι) (f : G → ℂ) :
    IsTemperedPseudocoeff μG ρ i₀ f ↔
      ∀ i : ι,
        IsIntegrableUnitaryTest μG (ρ i) f ∧
        integratedUnitaryCLM μG (ρ i) f ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (H i) (H i)).finiteSubmodule ∧
        hilbertOperatorTrace (integratedUnitaryCLM μG (ρ i) f) =
          if i = i₀ then 1 else 0 := by
  constructor
  · intro h i; rcases h i with ⟨ht, htc, h1, h0⟩
    refine ⟨ht, htc, ?_⟩; split_ifs with hi <;> [exact h1 hi; exact h0 hi]
  · intro h i; rcases h i with ⟨ht, htc, htr⟩
    exact ⟨ht, htc, fun hi ↦ by simpa [hi] using htr, fun hi ↦ by simpa [hi] using htr⟩

/-- Kronecker-delta trace formula for a tempered pseudocoefficient. -/
lemma IsTemperedPseudocoeff.operatorTrace_eq_ite {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {μG : Measure G} {ρ : ∀ i : ι, G →* (H i ≃ₗᵢ[ℂ] H i)} {i₀ : ι} {f : G → ℂ}
    (hf : IsTemperedPseudocoeff μG ρ i₀ f) (i : ι) :
    hilbertOperatorTrace (integratedUnitaryCLM μG (ρ i) f) =
      if i = i₀ then 1 else 0 :=
  ((isTemperedPseudocoeff_iff μG ρ i₀ f).1 hf i).2.2

/-- **Matrix-coefficient pseudocoefficients are tempered pseudocoefficients** on any family of
unitary representations whose target has formal degree $d > 0$ and is matrix-coefficient-orthogonal
to all other members of the family. -/
theorem isTemperedPseudocoeff_matrixCoeffPseudocoeff {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {μG : Measure G} (ρ : ∀ i : ι, G →* (H i ≃ₗᵢ[ℂ] H i)) (i₀ : ι)
    {d : ℝ} {v : H i₀} (hv : ‖v‖ = 1) (hdeg : HasFormalDegree μG (ρ i₀) d)
    (horth : ∀ i : ι, i ≠ i₀ → AreMatrixCoeffOrthogonal μG (ρ i₀) (ρ i))
    (htest : ∀ i : ι, IsIntegrableUnitaryTest μG (ρ i)
      (matrixCoeffPseudocoeff d (ρ i₀) v)) :
    IsTemperedPseudocoeff μG ρ i₀ (matrixCoeffPseudocoeff d (ρ i₀) v) := by
  intro i
  refine ⟨htest i, ?_, fun hi ↦ ?_, fun hi ↦ ?_⟩
  · by_cases hi : i = i₀
    · subst hi; exact integratedUnitaryCLM_matrixCoeffPseudocoeff_mem_traceClass v hdeg (htest i)
    · exact integratedUnitaryCLM_matrixCoeffPseudocoeff_orthogonal_mem_traceClass v
        (horth i hi) (htest i)
  · subst hi; exact operatorTrace_matrixCoeffPseudocoeff_self hv hdeg (htest i)
  · exact operatorTrace_matrixCoeffPseudocoeff_orthogonal v (horth i hi) (htest i)

/-- The **orbital integral** $O_\gamma(f) = \int_G f(x^{-1}\gamma x)\,\mathrm{d}\mu(x)$ of a test
function $f : G \to \mathbb{C}$ at $\gamma \in G$. -/
noncomputable def orbitalIntegral (μ : Measure G) (f : G → ℂ) (γ : G) : ℂ :=
  ∫ x, f (x⁻¹ * γ * x) ∂μ

/-- Definitional unfolding of `orbitalIntegral`. -/
lemma orbitalIntegral_def (μ : Measure G) (f : G → ℂ) :
    orbitalIntegral μ f = fun γ ↦ ∫ x, f (x⁻¹ * γ * x) ∂μ := by rfl

/-- Pointwise evaluation of `orbitalIntegral`. -/
@[simp, grind =] lemma orbitalIntegral_apply (μ : Measure G) (f : G → ℂ) (γ : G) :
    orbitalIntegral μ f γ = ∫ x, f (x⁻¹ * γ * x) ∂μ := by rfl

/-- The orbital integral of the zero function is zero. -/
@[simp] lemma orbitalIntegral_zero (μ : Measure G) :
    orbitalIntegral μ (0 : G → ℂ) = 0 := by ext γ; simp

/-- Scalar homogeneity of orbital integrals. -/
lemma orbitalIntegral_smul (μ : Measure G) (c : ℂ) (f : G → ℂ) (γ : G) :
    orbitalIntegral μ (c • f) γ = c * orbitalIntegral μ f γ := by
  simp [orbitalIntegral_apply, integral_const_mul]

/-- Conjugacy invariance of orbital integrals for a left-invariant measure. -/
theorem orbitalIntegral_conj_invariant [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (f : G → ℂ) (h γ : G) :
    orbitalIntegral μ f (h⁻¹ * γ * h) = orbitalIntegral μ f γ := by
  rw [orbitalIntegral_apply, orbitalIntegral_apply]
  have hsubst : (fun x : G ↦ f (x⁻¹ * (h⁻¹ * γ * h) * x)) =
      fun x : G ↦ f ((h * x)⁻¹ * γ * (h * x)) := by ext x; congr 1; group
  rw [hsubst]
  exact integral_mul_left_eq_self (fun x ↦ f (x⁻¹ * γ * x)) h

private theorem finDim_mem_traceClass_and_operatorTrace_eq_trace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (T : V →L[ℂ] V) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge V V).finiteSubmodule ∧
      hilbertOperatorTrace T = LinearMap.trace ℂ V (T : V →ₗ[ℂ] V) := by
  set b := stdOrthonormalBasis ℂ V
  have hdecomp : T = ∑ i : Fin (Module.finrank ℂ V),
      InnerProductSpace.rankOne ℂ (T (b i)) (b i) := by
    ext u
    rw [FunLike.coe_sum, Finset.sum_apply]
    conv_lhs => rw [← b.sum_repr' u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [InnerProductSpace.rankOne_apply]
  have htc : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge V V).finiteSubmodule := by
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ rankOne_mem_traceClass (T (b i)) (b i)
  refine ⟨htc, ?_⟩
  have htr_op : hilbertOperatorTrace T = ∑ i : Fin (Module.finrank ℂ V), ⟪b i, T (b i)⟫_ℂ := by
    rw [← tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass htc
      b.toHilbertBasis, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [OrthonormalBasis.coe_toHilbertBasis]
  rw [htr_op, LinearMap.trace_eq_matrix_trace ℂ b.toBasis (T : V →ₗ[ℂ] V), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ⟪b i, T (b i)⟫_ℂ = (b.toBasis.repr (T (b i))) i
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]

/-- **Character-trace identity for finite-dimensional unitary representations**: for any
finite-dimensional unitary representation $\sigma : G \to \mathrm{U}(V)$ and integrable unitary
test function $f$, $\mathrm{Tr}(\sigma(f)) = \int_G f(g)\,\Theta_\sigma(g)\,\mathrm{d}\mu_G(g)$. -/
theorem operatorTrace_integratedUnitaryCLM_eq_integral_mul_character {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    {μG : Measure G} (σ : G →* (V ≃ₗᵢ[ℂ] V)) {f : G → ℂ}
    (htest : IsIntegrableUnitaryTest μG σ f) :
    hilbertOperatorTrace (integratedUnitaryCLM μG σ f) =
      ∫ g, f g * LinearMap.trace ℂ V ((σ g).toLinearIsometry.toLinearMap) ∂μG := by
  set b := stdOrthonormalBasis ℂ V
  rw [(finDim_mem_traceClass_and_operatorTrace_eq_trace
    (integratedUnitaryCLM μG σ f)).2,
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  have hdiag : ∀ i : Fin (Module.finrank ℂ V),
      Matrix.diag (LinearMap.toMatrix b.toBasis b.toBasis
        ((integratedUnitaryCLM μG σ f : V →L[ℂ] V) : V →ₗ[ℂ] V)) i =
        ∫ g, f g * ⟪b i, σ g (b i)⟫_ℂ ∂μG := by
    intro i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change (b.toBasis.repr (integratedUnitaryCLM μG σ f (b i))) i = _
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply,
      integratedUnitaryCLM_apply_of_isIntegrable μG σ htest (b i)]
    have hcomm := (innerSL ℂ (b i)).integral_comp_comm
      (((isIntegrableUnitaryTest_iff _ _ _).1 htest).2 (b i))
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      dsimp only; rw [inner_smul_right])
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ V))),
      Integrable (fun g ↦ f g * ⟪b i, σ g (b i)⟫_ℂ) μG := fun i _ ↦ by
    simpa only [Function.comp_def, innerSL_apply_apply, inner_smul_right] using
      (innerSL ℂ (b i)).integrable_comp (((isIntegrableUnitaryTest_iff _ _ _).1 htest).2 (b i))
  simp_rw [hdiag]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only; rw [← Finset.mul_sum]; congr 1
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis ((σ g).toLinearIsometry.toLinearMap),
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ⟪b i, σ g (b i)⟫_ℂ = (b.toBasis.repr (σ g (b i))) i
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]

/-- **General character-inversion identity via Haar averaging**: for a finite-dimensional
continuous irreducible representation $\sigma$ of a compact group $G$, $T : V \to_L V$, and
$v \in V$, $\int_G \langle \sigma(x)^{-1} T \sigma(x) v, v \rangle\,\mathrm{d}\mu_G(x) =
(\dim V)^{-1}\,\overline{\mathrm{Tr}(T)}\,\|v\|^2$. -/
theorem orbitalIntegral_eq_conj_trace_of_average {V : Type*}
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (σ : ContRepresentation ℂ G V) (hσ : Continuous σ)
    (hirr : Representation.IsIrreducible σ.toRepresentation) (T : V →L[ℂ] V) (v : V) :
    ∫ x, ⟪σ x⁻¹ (T (σ x v)), v⟫_ℂ ∂(TauCeti.haarProb G) =
      (Module.finrank ℂ V : ℂ)⁻¹ * starRingEnd ℂ (LinearMap.trace ℂ V (T : V →ₗ[ℂ] V)) *
        (‖v‖ : ℂ) ^ 2 := by
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hcont : Continuous (fun x : G ↦ σ x⁻¹ (T (σ x v))) :=
    (ContinuousLinearMap.apply ℂ V v).continuous.comp
      ((hσ.comp continuous_inv).clm_comp (Continuous.clm_comp continuous_const hσ))
  have hint : Integrable (fun x : G ↦ σ x⁻¹ (T (σ x v))) (TauCeti.haarProb G) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : (fun x : G ↦ ⟪σ x⁻¹ (T (σ x v)), v⟫_ℂ) =
      fun x : G ↦ starRingEnd ℂ ⟪v, σ x⁻¹ (T (σ x v))⟫_ℂ := by ext x; rw [inner_conj_symm]
  rw [hpt, integral_conj]
  have hcomm := (innerSL ℂ v).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  rw [hcomm, ← ContRepresentation.averageOperator_apply σ hσ σ hσ T v,
    ContRepresentation.averageOperator_eq_finrank_inv_mul_trace_smul_id σ hσ hirr T,
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, map_mul, map_mul, map_inv₀]
  simp

/-- **Harish-Chandra character inversion for compact-group pseudocoefficients**: for a
finite-dimensional continuous unitary irreducible representation $\sigma$ of a compact group $G$,
unit vector $v$ ($\|v\| = 1$), and $\gamma \in G$,
$O_\gamma(f_{\sigma, v}) = \overline{\Theta_\sigma(\gamma)}$. -/
theorem orbitalIntegral_matrixCoeffPseudocoeff_eq_conj_character {V : Type*}
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (σ : ContRepresentation ℂ G V) (hσ : Continuous σ) (hunit : σ.IsUnitary)
    (hirr : Representation.IsIrreducible σ.toRepresentation) {v : V} (hv : ‖v‖ = 1) (γ : G) :
    orbitalIntegral (TauCeti.haarProb G)
      (matrixCoeffPseudocoeff (Module.finrank ℂ V : ℝ) (unitaryHomOfContRep σ hunit) v) γ =
      starRingEnd ℂ (LinearMap.trace ℂ V (σ γ : V →ₗ[ℂ] V)) := by
  rw [orbitalIntegral_apply]
  have hpt : (fun x : G ↦
      matrixCoeffPseudocoeff (Module.finrank ℂ V : ℝ) (unitaryHomOfContRep σ hunit) v
        (x⁻¹ * γ * x)) =
      fun x : G ↦ (Module.finrank ℂ V : ℂ) * ⟪σ x⁻¹ (σ γ (σ x v)), v⟫_ℂ := by
    ext x; rw [matrixCoeffPseudocoeff_apply, unitaryHomOfContRep_apply, map_mul, map_mul]; simp
  rw [hpt, integral_const_mul,
    orbitalIntegral_eq_conj_trace_of_average σ hσ hirr (σ γ) v, hv]
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  rw [Complex.ofReal_one, one_pow, mul_one, ← mul_assoc, mul_inv_cancel₀ hdim, one_mul]

end PseudocoefficientsAndOrbitalIntegrals

/-! ### 4. Spectral Separation of Unramified Hecke and Satake Characters Outside $S$ -/

section SpectralSeparation

variable {V : Type*} {H : V → Type*} [∀ v, Semiring (H v)] [∀ v, Algebra ℂ (H v)]

/-- Evaluation of a tuple of local Hecke algebra characters $\chi = (\chi_v)_{v \in V}$ on a tuple
of local Hecke operators $h = (h_v)_{v \in V}$ over a finite set of places $T \subset V$:
$\prod_{v \in T} \chi_v(h_v)$. -/
def heckeProdEval (T : Finset V) (χ : ∀ v, H v →ₐ[ℂ] ℂ) (h : ∀ v, H v) : ℂ :=
  ∏ v ∈ T, χ v (h v)

/-- Definitional unfolding of `heckeProdEval`. -/
lemma heckeProdEval_def (T : Finset V) (χ : ∀ v, H v →ₐ[ℂ] ℂ) :
    heckeProdEval T χ = fun h ↦ ∏ v ∈ T, χ v (h v) := by rfl

/-- Pointwise evaluation of `heckeProdEval`. -/
@[simp, grind =] lemma heckeProdEval_apply (T : Finset V) (χ : ∀ v, H v →ₐ[ℂ] ℂ)
    (h : ∀ v, H v) : heckeProdEval T χ h = ∏ v ∈ T, χ v (h v) := by rfl

/-- Product evaluation over the empty set of places is $1$. -/
lemma heckeProdEval_empty (χ : ∀ v, H v →ₐ[ℂ] ℂ) (h : ∀ v, H v) :
    heckeProdEval (∅ : Finset V) χ h = 1 := by simp [heckeProdEval_apply]

/-- Product evaluation over a singleton place $\{v\}$ equals $\chi_v(h_v)$. -/
lemma heckeProdEval_singleton (v : V) (χ : ∀ v, H v →ₐ[ℂ] ℂ) (h : ∀ v, H v) :
    heckeProdEval ({v} : Finset V) χ h = χ v (h v) := by simp [heckeProdEval_apply]

/-- Product evaluation over `insert v T` factors out the place $v \notin T$. -/
lemma heckeProdEval_insert [DecidableEq V] {v : V} {T : Finset V} (hv : v ∉ T)
    (χ : ∀ v, H v →ₐ[ℂ] ℂ) (h : ∀ v, H v) :
    heckeProdEval (insert v T) χ h = χ v (h v) * heckeProdEval T χ h := by
  simp [heckeProdEval_apply, Finset.prod_insert hv]

/-- Product evaluation over a disjoint union of finite place sets multiplies the two evaluations. -/
lemma heckeProdEval_union [DecidableEq V] {T₁ T₂ : Finset V} (hd : Disjoint T₁ T₂)
    (χ : ∀ v, H v →ₐ[ℂ] ℂ) (h : ∀ v, H v) :
    heckeProdEval (T₁ ∪ T₂) χ h = heckeProdEval T₁ χ h * heckeProdEval T₂ χ h := by
  simp [heckeProdEval_apply, Finset.prod_union hd]

/-- **Linear independence of finite-product Hecke characters**: if $(\chi_i)_{i \in s}$ is pairwise
distinct on a finite set of places $T$ and $\sum_{i \in s} c_i \prod_{v \in T} \chi_{i,v}(h_v) = 0$
for all $h$, then $c_i = 0$ for all $i \in s$. -/
theorem linearIndependent_heckeProdEval {I : Type*} (T : Finset V) (s : Finset I)
    (c : I → ℂ) (χ : I → ∀ v, H v →ₐ[ℂ] ℂ)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ v ∈ T, χ i v ≠ χ j v)
    (hzero : ∀ h : ∀ v, H v, ∑ i ∈ s, c i * heckeProdEval T (χ i) h = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction T using Finset.induction_on generalizing s with
  | empty =>
    intro i hi
    have hs : s = {i} := Finset.Subset.antisymm
      (fun j hj ↦ Finset.mem_singleton.mpr (by
        by_contra hji; obtain ⟨v, hv, _⟩ := hdist j hj i hi hji; exact Finset.notMem_empty v hv))
      (Finset.singleton_subset_iff.mpr hi)
    have h1 := hzero (fun _ ↦ 1)
    rwa [hs, Finset.sum_singleton, heckeProdEval_empty, mul_one] at h1
  | @insert v₀ T' hv₀ ih =>
    have hfiber : ∀ φ ∈ s.image (fun i ↦ χ i v₀), ∀ h' : ∀ v, H v,
        ∑ i ∈ s.filter (fun i ↦ χ i v₀ = φ), c i * heckeProdEval T' (χ i) h' = 0 := by
      intro φ hφ h'
      set Φ : Finset (H v₀ →ₐ[ℂ] ℂ) := s.image (fun i ↦ χ i v₀)
      set coeff : (H v₀ →ₐ[ℂ] ℂ) → ℂ := fun ψ ↦
        ∑ i ∈ s.filter (fun i ↦ χ i v₀ = ψ), c i * heckeProdEval T' (χ i) h'
      have hlin : ∑ ψ ∈ Φ, coeff ψ • ψ.toLinearMap = 0 := by
        ext a
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        have hsplit : ∑ i ∈ s, c i * heckeProdEval (insert v₀ T') (χ i)
            (Function.update h' v₀ a) = ∑ ψ ∈ Φ, coeff ψ * ψ a := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ χ i v₀)
            (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          dsimp only [coeff]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [heckeProdEval_insert hv₀, Function.update_self, (Finset.mem_filter.mp hi).2]
          have hT' : heckeProdEval T' (χ i) (Function.update h' v₀ a) =
              heckeProdEval T' (χ i) h' := Finset.prod_congr rfl fun v hv ↦ by
            have hne : v ≠ v₀ := fun hveq ↦ hv₀ (hveq ▸ hv)
            rw [Function.update_of_ne hne]
          rw [hT']; ring
        have hgoal : (∑ ψ ∈ Φ, (coeff ψ • ψ.toLinearMap) a) = ∑ ψ ∈ Φ, coeff ψ * ψ a :=
          Finset.sum_congr rfl fun ψ _ ↦ by simp
        rw [hgoal, ← hsplit]; exact hzero (Function.update h' v₀ a)
      exact linearIndependent_iff'.mp
        (linearIndependent_algHom_toLinearMap ℂ (H v₀) ℂ) Φ coeff hlin φ hφ
    intro i hi
    refine ih (s.filter (fun j ↦ χ j v₀ = χ i v₀)) ?_
      (hfiber (χ i v₀) (Finset.mem_image_of_mem _ hi)) i (Finset.mem_filter.mpr ⟨hi, rfl⟩)
    intro j₁ hj₁ j₂ hj₂ hne
    obtain ⟨hj₁s, hχ₁⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨hj₂s, hχ₂⟩ := Finset.mem_filter.mp hj₂
    obtain ⟨v, hv_ins, hχv⟩ := hdist j₁ hj₁s j₂ hj₂s hne
    rcases Finset.mem_insert.mp hv_ins with rfl | hv'
    · exact absurd (hχ₁.trans hχ₂.symm) hχv
    · exact ⟨v, hv', hχv⟩

/-- **Main spectral separation theorem outside a finite set of bad places $S$**: if
$\sum_{i \in s} c_i \prod_{v \in T} \chi_{i,v}(h_v) = 0$ for every finite set $T$ disjoint from
$S$ and every tuple $h$, then the sum of $c_i$ over the unramified-character equivalence class of
every $i_0 \in s$ outside $S$ vanishes. -/
theorem spectral_separation_outside_S {I : Type*} (S : Finset V) (s : Finset I)
    (c : I → ℂ) (χ : I → ∀ v, H v →ₐ[ℂ] ℂ)
    (hzero : ∀ (T : Finset V), Disjoint T S → ∀ (h : ∀ v, H v),
      ∑ i ∈ s, c i * heckeProdEval T (χ i) h = 0)
    (i₀ : I) (hi₀ : i₀ ∈ s)
    [DecidablePred fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v] :
    ∑ i ∈ s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v), c i = 0 := by
  classical
  let res : I → (∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ) := fun i v ↦ χ i v.1
  set R : Finset (∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ) := s.image res
  let rep : (∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ) → I := fun r ↦
    if hr : r ∈ R then (Finset.mem_image.mp hr).choose else i₀
  have hrep_res : ∀ {r}, r ∈ R → res (rep r) = r := fun {r} hr ↦ by
    dsimp only [rep]; split_ifs; exact (Finset.mem_image.mp hr).choose_spec.2
  let C : (∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ) → ℂ := fun r ↦
    ∑ i ∈ s.filter (fun i ↦ res i = r), c i
  let ψ : (∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ) → (∀ v, H v →ₐ[ℂ] ℂ) := fun r ↦ χ (rep r)
  have hsep : ∀ {r₁ r₂ : ∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ},
      r₁ ≠ r₂ → ∃ v : {v : V // v ∉ S}, r₁ v ≠ r₂ v := by
    intro r₁ r₂ hne; by_contra hall; push Not at hall; exact hne (funext hall)
  let sepPlace :
      ((∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ) ×
        (∀ v : {v : V // v ∉ S}, H v.1 →ₐ[ℂ] ℂ)) → Finset V := fun p ↦
    if h : p.1 ≠ p.2 then {((hsep h).choose : V)} else ∅
  let T₀ : Finset V := (R ×ˢ R).biUnion sepPlace
  have hdisj : Disjoint T₀ S := Finset.disjoint_left.mpr fun v hvT₀ ↦ by
    obtain ⟨p, _, hvp⟩ := Finset.mem_biUnion.mp hvT₀
    dsimp only [sepPlace] at hvp; split_ifs at hvp with hne
    · rw [Finset.mem_singleton.mp hvp]; exact (hsep hne).choose.2
    · exact absurd hvp (Finset.notMem_empty v)
  have hdist : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∃ v ∈ T₀, ψ r₁ v ≠ ψ r₂ v := by
    intro r₁ hr₁ r₂ hr₂ hne
    set v := (hsep hne).choose
    refine ⟨v.1, Finset.mem_biUnion.mpr ⟨(r₁, r₂), Finset.mem_product.mpr ⟨hr₁, hr₂⟩, ?_⟩, ?_⟩
    · dsimp only [sepPlace]; split_ifs; exact Finset.mem_singleton_self v.1
    · have h1 : ψ r₁ v.1 = r₁ v := congrFun (hrep_res hr₁) v
      have h2 : ψ r₂ v.1 = r₂ v := congrFun (hrep_res hr₂) v
      rw [h1, h2]; exact (hsep hne).choose_spec
  have hzero_R : ∀ h : ∀ v, H v, ∑ r ∈ R, C r * heckeProdEval T₀ (ψ r) h = 0 := fun h ↦ by
    have hgrp : ∑ r ∈ R, C r * heckeProdEval T₀ (ψ r) h =
        ∑ i ∈ s, c i * heckeProdEval T₀ (χ i) h := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := res)
        (fun i hi ↦ Finset.mem_image_of_mem res hi)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [C]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ congrArg (c i * ·)
        (Finset.prod_congr rfl fun v hv ↦ ?_)
      have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
      have h1 : ψ r v = r ⟨v, hvS⟩ := congrFun (hrep_res hr) ⟨v, hvS⟩
      have h2 : χ i v = r ⟨v, hvS⟩ := congrFun (Finset.mem_filter.mp hi).2 ⟨v, hvS⟩
      rw [h1, h2]
    rw [hgrp]; exact hzero T₀ hdisj h
  have hfilt : s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v) =
      s.filter (fun i ↦ res i = res i₀) := by
    ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hi, h⟩ ↦ ⟨hi, funext fun ⟨v, hv⟩ ↦ h v hv⟩,
      fun ⟨hi, h⟩ ↦ ⟨hi, fun v hv ↦ congrFun h ⟨v, hv⟩⟩⟩
  rw [hfilt]
  exact linearIndependent_heckeProdEval T₀ R C ψ hdist hzero_R (res i₀)
    (Finset.mem_image_of_mem res hi₀)

/-- **Unramified spectral separation for pairwise distinct character families**: if
$(\chi_i)_{i \in s}$ are pairwise distinct outside $S$ and
$\sum_{i \in s} c_i \prod_{v \in T} \chi_{i,v}(h_v) = 0$ for every finite $T$ disjoint from $S$,
then every coefficient $c_i$ vanishes. -/
theorem spectral_separation_outside_S_of_pairwise_distinct {I : Type*} (S : Finset V)
    (s : Finset I) (c : I → ℂ) (χ : I → ∀ v, H v →ₐ[ℂ] ℂ)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, (∀ v ∉ S, χ i v = χ j v) → i = j)
    (hzero : ∀ (T : Finset V), Disjoint T S → ∀ (h : ∀ v, H v),
      ∑ i ∈ s, c i * heckeProdEval T (χ i) h = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  intro i₀ hi₀
  have hsum := spectral_separation_outside_S S s c χ hzero i₀ hi₀
  have hfilt : s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi, heq⟩ ↦ hdist i hi i₀ hi₀ heq, fun h ↦ by subst h; exact ⟨hi₀, fun _ _ ↦ rfl⟩⟩
  rwa [hfilt, Finset.sum_singleton] at hsum

/-- **Nonzero-coefficient spectral matching corollary**: if all $c_i$ ($i \in s$) are nonzero and
$\sum_{i \in s} c_i \prod_{v \in T} \chi_{i,v}(h_v) = 0$ for all finite $T$ disjoint from $S$,
then every $i_0 \in s$ coincides outside $S$ with some $j \in s$, $j \ne i_0$. -/
theorem exists_ne_eq_outside_S_of_spectral_zero {I : Type*} (S : Finset V)
    (s : Finset I) (c : I → ℂ) (χ : I → ∀ v, H v →ₐ[ℂ] ℂ)
    (hne : ∀ i ∈ s, c i ≠ 0)
    (hzero : ∀ (T : Finset V), Disjoint T S → ∀ (h : ∀ v, H v),
      ∑ i ∈ s, c i * heckeProdEval T (χ i) h = 0) :
    ∀ i₀ ∈ s, ∃ j ∈ s, j ≠ i₀ ∧ ∀ v ∉ S, χ j v = χ i₀ v := by
  classical
  intro i₀ hi₀; by_contra hnone; push Not at hnone
  have hsum := spectral_separation_outside_S S s c χ hzero i₀ hi₀
  have hfilt : s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hi, heq⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hi₀, fun _ _ ↦ rfl⟩⟩
    by_contra hne_i; obtain ⟨v, hvS, hvne⟩ := hnone i hi hne_i; exact hvne (heq v hvS)
  rw [hfilt, Finset.sum_singleton] at hsum
  exact hne i₀ hi₀ hsum

end SpectralSeparation

section SatakeSeparation

/-- **Satake-parameter spectral separation**: transferring `spectral_separation_outside_S` along a
family of local Satake isomorphisms `S_eqv v`, any vanishing relation over finite spherical Hecke
products disjoint from $S$ forces the sum of coefficients over each Satake-parameter equivalence
class outside $S$ to vanish. -/
theorem spectral_separation_satake {V I : Type*}
    {G : V → Type*} [∀ v, Group (G v)]
    {K : ∀ v, Subgroup (G v)} [∀ v, IsHeckeTriple (⊤ : Submonoid (G v)) (K v) (K v)]
    {W : V → Type*} [∀ v, Group (W v)]
    {Λ : V → Type*} [∀ v, Monoid (Λ v)] [∀ v, MulDistribMulAction (W v) (Λ v)]
    (S_eqv : ∀ v,
      𝕋 (⊤ : Submonoid (G v)) (K v) ℂ ≃ₐ[ℂ] HeckeCosetModule.wInvariantSubalgebra (W v) ℂ (Λ v))
    (S : Finset V) (s : Finset I) (c : I → ℂ)
    (θ : I → ∀ v, HeckeCosetModule.wInvariantSubalgebra (W v) ℂ (Λ v) →ₐ[ℂ] ℂ)
    (hzero : ∀ (T : Finset V), Disjoint T S →
      ∀ (h : ∀ v, 𝕋 (⊤ : Submonoid (G v)) (K v) ℂ),
        ∑ i ∈ s, c i * heckeProdEval T
          (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (S_eqv v) (θ i v)) h = 0)
    (i₀ : I) (hi₀ : i₀ ∈ s)
    [DecidablePred fun i ↦ ∀ v ∉ S, θ i v = θ i₀ v] :
    ∑ i ∈ s.filter (fun i ↦ ∀ v ∉ S, θ i v = θ i₀ v), c i = 0 := by
  classical
  have hsep := spectral_separation_outside_S
    (H := fun v ↦ 𝕋 (⊤ : Submonoid (G v)) (K v) ℂ) S s c
    (fun i v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (S_eqv v) (θ i v)) hzero i₀ hi₀
  have hfilt : s.filter (fun i ↦ ∀ v ∉ S, θ i v = θ i₀ v) =
      s.filter (fun i ↦ ∀ v ∉ S,
        HeckeCosetModule.satakeAlgHomEquiv ℂ (S_eqv v) (θ i v) =
          HeckeCosetModule.satakeAlgHomEquiv ℂ (S_eqv v) (θ i₀ v)) := by
    ext i; simp only [Finset.mem_filter,
      (HeckeCosetModule.satakeAlgHomEquiv ℂ (S_eqv _)).injective.eq_iff]
  rw [hfilt]; exact hsep

/-- **Pairwise-distinct Satake-parameter spectral separation**: if $(\theta_i)_{i \in s}$ are
pairwise distinct outside $S$, then every coefficient $c_i$ in a vanishing spherical Hecke
relation vanishes. -/
theorem spectral_separation_satake_of_pairwise_distinct {V I : Type*}
    {G : V → Type*} [∀ v, Group (G v)]
    {K : ∀ v, Subgroup (G v)} [∀ v, IsHeckeTriple (⊤ : Submonoid (G v)) (K v) (K v)]
    {W : V → Type*} [∀ v, Group (W v)]
    {Λ : V → Type*} [∀ v, Monoid (Λ v)] [∀ v, MulDistribMulAction (W v) (Λ v)]
    (S_eqv : ∀ v,
      𝕋 (⊤ : Submonoid (G v)) (K v) ℂ ≃ₐ[ℂ] HeckeCosetModule.wInvariantSubalgebra (W v) ℂ (Λ v))
    (S : Finset V) (s : Finset I) (c : I → ℂ)
    (θ : I → ∀ v, HeckeCosetModule.wInvariantSubalgebra (W v) ℂ (Λ v) →ₐ[ℂ] ℂ)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, (∀ v ∉ S, θ i v = θ j v) → i = j)
    (hzero : ∀ (T : Finset V), Disjoint T S →
      ∀ (h : ∀ v, 𝕋 (⊤ : Submonoid (G v)) (K v) ℂ),
        ∑ i ∈ s, c i * heckeProdEval T
          (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (S_eqv v) (θ i v)) h = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  intro i₀ hi₀
  have hsum := spectral_separation_satake S_eqv S s c θ hzero i₀ hi₀
  have hfilt : s.filter (fun i ↦ ∀ v ∉ S, θ i v = θ i₀ v) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi, heq⟩ ↦ hdist i hi i₀ hi₀ heq, fun h ↦ by subst h; exact ⟨hi₀, fun _ _ ↦ rfl⟩⟩
  rwa [hfilt, Finset.sum_singleton] at hsum

end SatakeSeparation

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def s3StdSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  add_mem' {x y} hx hy := by
    change x.ofLp 0 + x.ofLp 1 + x.ofLp 2 = 0 at hx
    change y.ofLp 0 + y.ofLp 1 + y.ofLp 2 = 0 at hy
    change (x.ofLp 0 + y.ofLp 0) + (x.ofLp 1 + y.ofLp 1) + (x.ofLp 2 + y.ofLp 2) = 0
    linear_combination hx + hy
  zero_mem' := by change (0 : ℂ) + 0 + 0 = 0; ring
  smul_mem' c {x} hx := by
    change x.ofLp 0 + x.ofLp 1 + x.ofLp 2 = 0 at hx
    change c * x.ofLp 0 + c * x.ofLp 1 + c * x.ofLp 2 = 0
    linear_combination c * hx

private lemma finrank_s3StdSubspace : Module.finrank ℂ s3StdSubspace = 2 := by
  let sumMap : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by
        change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2)
        ring
      map_smul' := fun c x ↦ by
        change c * x 0 + c * x 1 + c * x 2 = c * (x 0 + x 1 + x 2); ring }
  have hker : LinearMap.ker sumMap = s3StdSubspace := by ext x; rfl
  have hsurj : LinearMap.range sumMap = ⊤ := Submodule.eq_top_iff'.mpr fun z ↦
    ⟨WithLp.toLp 2 ![z, 0, 0], by change z + 0 + 0 = z; ring⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hsurj, hker, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn
  omega

private noncomputable def s3PermOnStd (g : Equiv.Perm (Fin 3)) :
    s3StdSubspace →L[ℂ] s3StdSubspace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        ⟨WithLp.toLp 2 (fun i ↦ x.1 (g⁻¹ i)), by
          change x.1 (g⁻¹ 0) + x.1 (g⁻¹ 1) + x.1 (g⁻¹ 2) = 0
          have hsum : ∑ i : Fin 3, x.1 (g⁻¹ i) = ∑ i : Fin 3, x.1 i :=
            Equiv.sum_comp g⁻¹ (fun i ↦ x.1 i)
          rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
          exact hsum.trans x.2⟩
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

private noncomputable def s3StdContRep :
    ContRepresentation ℂ (Equiv.Perm (Fin 3)) s3StdSubspace where
  toMonoidHom :=
    { toFun := s3PermOnStd
      map_one' := by ext x i; rfl
      map_mul' := fun g₁ g₂ ↦ by
        ext x i; change x.1 ((g₁ * g₂)⁻¹ i) = x.1 (g₂⁻¹ (g₁⁻¹ i)); rw [mul_inv_rev]; rfl }

private lemma s3StdContRep_isUnitary : s3StdContRep.IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖WithLp.toLp 2 (fun i : Fin 3 ↦ x.1 (g⁻¹ i))‖ ^ 2 = ‖x.1‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp g⁻¹ (fun i ↦ ‖x.1 i‖ ^ 2)

private lemma s3StdContRep_isIrreducible :
    Representation.IsIrreducible s3StdContRep.toRepresentation := by
  have hdim : Module.finrank ℂ s3StdSubspace = 2 := finrank_s3StdSubspace
  have : Nontrivial s3StdSubspace := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (hbot.trans Subrepresentation.toSubmodule_bot.symm))
  by_cases htop : W.toSubmodule = ⊤
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (htop.trans Subrepresentation.toSubmodule_top.symm))
  exfalso
  have hlt : Module.finrank ℂ W.toSubmodule < Module.finrank ℂ s3StdSubspace :=
    Submodule.finrank_lt htop
  have : Nontrivial W.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hbot
  have hpos : 0 < Module.finrank ℂ W.toSubmodule := Module.finrank_pos
  have hfin1 : Module.finrank ℂ W.toSubmodule = 1 := by omega
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hspan : Submodule.span ℂ ({u} : Set s3StdSubspace) = W.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW))
      (by rw [finrank_span_singleton hu0, hfin1])
  have heig : ∀ g : Equiv.Perm (Fin 3), ∃ α : ℂ, s3StdContRep g u = α • u := fun g ↦ by
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ W.apply_mem_toSubmodule g huW)
    exact ⟨α, hα.symm⟩
  obtain ⟨α, hα⟩ := heig (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨β, hβ⟩ := heig (Equiv.swap (1 : Fin 3) 2)
  have hα0 : u.1 1 = α * u.1 0 := by
    have h := congrArg (fun v : s3StdSubspace ↦ v.1 0) hα
    change u.1 ((Equiv.swap (0 : Fin 3) 1)⁻¹ 0) = α * u.1 0 at h; simpa using h
  have hα1 : u.1 0 = α * u.1 1 := by
    have h := congrArg (fun v : s3StdSubspace ↦ v.1 1) hα
    change u.1 ((Equiv.swap (0 : Fin 3) 1)⁻¹ 1) = α * u.1 1 at h; simpa using h
  have hα2 : u.1 2 = α * u.1 2 := by
    have h := congrArg (fun v : s3StdSubspace ↦ v.1 2) hα
    change u.1 ((Equiv.swap (0 : Fin 3) 1)⁻¹ 2) = α * u.1 2 at h
    simpa [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide] using h
  have hβ0 : u.1 0 = β * u.1 0 := by
    have h := congrArg (fun v : s3StdSubspace ↦ v.1 0) hβ
    change u.1 ((Equiv.swap (1 : Fin 3) 2)⁻¹ 0) = β * u.1 0 at h
    simpa [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide] using h
  have hβ1 : u.1 2 = β * u.1 1 := by
    have h := congrArg (fun v : s3StdSubspace ↦ v.1 1) hβ
    change u.1 ((Equiv.swap (1 : Fin 3) 2)⁻¹ 1) = β * u.1 1 at h; simpa using h
  have hβ2 : u.1 1 = β * u.1 2 := by
    have h := congrArg (fun v : s3StdSubspace ↦ v.1 2) hβ
    change u.1 ((Equiv.swap (1 : Fin 3) 2)⁻¹ 2) = β * u.1 2 at h; simpa using h
  have hsum : u.1 0 + u.1 1 + u.1 2 = 0 := u.2
  have hu0_ne : u.1 0 ≠ 0 ∨ u.1 1 ≠ 0 ∨ u.1 2 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu0 (by ext i; fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
  have hαsq : α = 1 ∨ α = -1 := by
    have hsq0 : (α ^ 2 - 1) * u.1 0 = 0 := by linear_combination -α * hα0 - hα1
    have hsq1 : (α ^ 2 - 1) * u.1 1 = 0 := by linear_combination -α * hα1 - hα0
    have hsq2 : (α - 1) * u.1 2 = 0 := by linear_combination -hα2
    rcases hu0_ne with h0 | h1 | h2
    · rcases mul_eq_zero.mp (show (α - 1) * (α + 1) = 0 by
        linear_combination (mul_eq_zero.mp hsq0).resolve_right h0) with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    · rcases mul_eq_zero.mp (show (α - 1) * (α + 1) = 0 by
        linear_combination (mul_eq_zero.mp hsq1).resolve_right h1) with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    · exact Or.inl (by linear_combination (mul_eq_zero.mp hsq2).resolve_right h2)
  rcases hαsq with rfl | rfl
  · have hu1 : u.1 1 = u.1 0 := by linear_combination hα0
    have hu2 : u.1 2 = -2 * u.1 0 := by linear_combination hsum - hu1
    have h0ne : u.1 0 ≠ 0 := fun h0 ↦ by
      rcases hu0_ne with h | h | h
      · exact h h0
      · exact h (by linear_combination hu1 + h0)
      · exact h (by linear_combination hu2 - 2 * h0)
    have hβeq : β = 1 := by
      have h1 := (mul_eq_zero.mp (show (β - 1) * u.1 0 =
        0 by linear_combination -hβ0)).resolve_right
        h0ne
      linear_combination h1
    rw [hβeq] at hβ1
    exact h0ne (by linear_combination (3 : ℂ)⁻¹ * (-hβ1 - hu1 + hu2))
  · have hu1 : u.1 1 = -u.1 0 := by linear_combination hα0
    have hu2 : u.1 2 = 0 := by linear_combination hsum - hu1
    have h0ne : u.1 0 ≠ 0 := fun h0 ↦ by
      rcases hu0_ne with h | h | h
      · exact h h0
      · exact h (by linear_combination hu1 - h0)
      · exact h hu2
    rw [hu2] at hβ2
    exact h0ne (by linear_combination hu1 - hβ2)

private noncomputable def s3SignContRep : ContRepresentation ℂ (Equiv.Perm (Fin 3)) ℂ where
  toMonoidHom :=
    { toFun := fun g ↦ ((Equiv.Perm.sign g : ℤ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by apply ContinuousLinearMap.ext; intro x; simp
      map_mul' := fun g₁ g₂ ↦ by
        apply ContinuousLinearMap.ext; intro x
        simp only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply,
          map_mul, Units.val_mul, Int.cast_mul, smul_eq_mul]
        ring }

private lemma s3SignContRep_isUnitary : s3SignContRep.IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g x
  change ‖((Equiv.Perm.sign g : ℤ) : ℂ) * x‖ = ‖x‖
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]

private lemma s3SignContRep_isIrreducible :
    Representation.IsIrreducible s3SignContRep.toRepresentation :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- **Explicit non-abelian $S_3$ witness**: for $G = S_3$, its $2$-dimensional standard unitary
irreducible representation $\sigma$ has formal degree $d(\sigma) = 2 > 0$, and for every unit
vector $v \in V$ ($\|v\| = 1$), its pseudocoefficient $f_{\sigma, v}$ satisfies
$\mathrm{Tr}(\sigma(f_{\sigma, v})) = 1$,
$\mathrm{Tr}(\mathbf{1}(f_{\sigma, v})) = \mathrm{Tr}(\mathrm{sgn}(f_{\sigma, v})) = 0$, and
$O_\gamma(f_{\sigma, v}) = \overline{\Theta_\sigma(\gamma)}$ for every $\gamma \in S_3$. -/
private theorem exists_s3_pseudocoeff_character_inversion_witness :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
    let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
      (_ : FiniteDimensional ℂ V)
      (σ : ContRepresentation ℂ (Equiv.Perm (Fin 3)) V) (hunitσ : σ.IsUnitary)
      (triv sign : ContRepresentation ℂ (Equiv.Perm (Fin 3)) ℂ)
      (hunit_t : triv.IsUnitary) (hunit_s : sign.IsUnitary),
      Module.finrank ℂ V = 2 ∧ Representation.IsIrreducible σ.toRepresentation ∧
      (∀ g : Equiv.Perm (Fin 3), triv g 1 = 1) ∧
      (∀ g : Equiv.Perm (Fin 3), sign g 1 = ((Equiv.Perm.sign g : ℤ) : ℂ)) ∧
      HasFormalDegree (TauCeti.haarProb (Equiv.Perm (Fin 3)))
        (unitaryHomOfContRep σ hunitσ) 2 ∧
      ∀ v : V, ‖v‖ = 1 →
        hilbertOperatorTrace (integratedUnitaryCLM (TauCeti.haarProb (Equiv.Perm (Fin 3)))
          (unitaryHomOfContRep σ hunitσ)
          (matrixCoeffPseudocoeff 2 (unitaryHomOfContRep σ hunitσ) v)) = 1 ∧
        hilbertOperatorTrace (integratedUnitaryCLM (TauCeti.haarProb (Equiv.Perm (Fin 3)))
          (unitaryHomOfContRep triv hunit_t)
          (matrixCoeffPseudocoeff 2 (unitaryHomOfContRep σ hunitσ) v)) = 0 ∧
        hilbertOperatorTrace (integratedUnitaryCLM (TauCeti.haarProb (Equiv.Perm (Fin 3)))
          (unitaryHomOfContRep sign hunit_s)
          (matrixCoeffPseudocoeff 2 (unitaryHomOfContRep σ hunitσ) v)) = 0 ∧
        ∀ γ : Equiv.Perm (Fin 3),
          orbitalIntegral (TauCeti.haarProb (Equiv.Perm (Fin 3)))
            (matrixCoeffPseudocoeff 2 (unitaryHomOfContRep σ hunitσ) v) γ =
            starRingEnd ℂ (LinearMap.trace ℂ V (σ γ : V →ₗ[ℂ] V)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
  let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have hdim : Module.finrank ℂ s3StdSubspace = 2 := finrank_s3StdSubspace
  have hne_1d : ∀ π : ContRepresentation ℂ (Equiv.Perm (Fin 3)) ℂ,
      IsEmpty (_root_.ContRepresentation.Equiv s3StdContRep π) := fun _ ↦ ⟨fun e ↦ by
    have hcard := LinearEquiv.finrank_eq e.toContinuousLinearEquiv.toLinearEquiv
    rw [hdim, Module.finrank_self] at hcard; norm_num at hcard⟩
  have hdeg := hasFormalDegree_of_compact_irreducible s3StdContRep continuous_of_discreteTopology
    s3StdContRep_isUnitary s3StdContRep_isIrreducible
  rw [hdim] at hdeg; norm_cast at hdeg
  refine ⟨s3StdSubspace, inferInstance, inferInstance, inferInstance, inferInstance,
    s3StdContRep, s3StdContRep_isUnitary,
    ContRepresentation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ, s3SignContRep,
    ContRepresentation.isUnitary_trivial, s3SignContRep_isUnitary,
    hdim, s3StdContRep_isIrreducible, fun _ ↦ rfl,
    fun g ↦ by change ((Equiv.Perm.sign g : ℤ) : ℂ) * 1 = _; rw [mul_one], hdeg,
    fun v hv ↦ ?_⟩
  have htr_self := operatorTrace_matrixCoeffPseudocoeff_compact_self s3StdContRep
    continuous_of_discreteTopology s3StdContRep_isUnitary s3StdContRep_isIrreducible hv
  have htr_triv := operatorTrace_matrixCoeffPseudocoeff_compact_orthogonal s3StdContRep
    continuous_of_discreteTopology s3StdContRep_isUnitary s3StdContRep_isIrreducible
    (ContRepresentation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ) continuous_of_discreteTopology
    ContRepresentation.isUnitary_trivial Representation.isIrreducible_trivial_self (hne_1d _) v
  have htr_sign := operatorTrace_matrixCoeffPseudocoeff_compact_orthogonal s3StdContRep
    continuous_of_discreteTopology s3StdContRep_isUnitary s3StdContRep_isIrreducible
    s3SignContRep continuous_of_discreteTopology
    s3SignContRep_isUnitary s3SignContRep_isIrreducible (hne_1d _) v
  have horb := orbitalIntegral_matrixCoeffPseudocoeff_eq_conj_character s3StdContRep
    continuous_of_discreteTopology s3StdContRep_isUnitary s3StdContRep_isIrreducible hv
  exact ⟨by simpa [hdim] using htr_self, by simpa [hdim] using htr_triv,
    by simpa [hdim] using htr_sign, by simpa [hdim] using horb⟩

/-- **Concrete polynomial-Hecke spectral separation witness**: on $\mathcal{H}_v = \mathbb{C}[X]$
($v \in \mathbb{N}$) with $S = \{0\}$, the character families $\chi_0(v) = \mathrm{ev}_1$ and
$\chi_1(v) = \mathrm{ev}_2$ are separated outside $S$. -/
private theorem exists_polynomial_hecke_spectral_separation_witness :
    ∃ (χ₀ χ₁ : ∀ _v : ℕ, Polynomial ℂ →ₐ[ℂ] ℂ),
      (∀ v ∉ ({0} : Finset ℕ), χ₀ v ≠ χ₁ v) ∧
      ∀ (c₀ c₁ : ℂ),
        (∀ (T : Finset ℕ), Disjoint T ({0} : Finset ℕ) → ∀ (h : ℕ → Polynomial ℂ),
          c₀ * heckeProdEval T χ₀ h + c₁ * heckeProdEval T χ₁ h = 0) →
        c₀ = 0 ∧ c₁ = 0 := by
  refine ⟨fun _ ↦ Polynomial.aeval (1 : ℂ), fun _ ↦ Polynomial.aeval (2 : ℂ), ?_, ?_⟩
  · intro _ _ heq
    have hX := AlgHom.congr_fun heq Polynomial.X; simp only [Polynomial.aeval_X] at hX
    norm_num at hX
  · intro c₀ c₁ hzero
    let c : Fin 2 → ℂ := ![c₀, c₁]
    let χ : Fin 2 → ∀ _v : ℕ, Polynomial ℂ →ₐ[ℂ] ℂ :=
      ![fun _ ↦ Polynomial.aeval (1 : ℂ), fun _ ↦ Polynomial.aeval (2 : ℂ)]
    have hdist : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        (∀ v ∉ ({0} : Finset ℕ), χ i v = χ j v) → i = j := by
      intro i _ j _ heq
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have h1 := AlgHom.congr_fun (heq 1 (by simp)) Polynomial.X
        change (Polynomial.aeval (1 : ℂ)) Polynomial.X = (Polynomial.aeval (2 : ℂ)) Polynomial.X
          at h1
        simp only [Polynomial.aeval_X] at h1; norm_num at h1
      · exfalso
        have h1 := AlgHom.congr_fun (heq 1 (by simp)) Polynomial.X
        change (Polynomial.aeval (2 : ℂ)) Polynomial.X = (Polynomial.aeval (1 : ℂ)) Polynomial.X
          at h1
        simp only [Polynomial.aeval_X] at h1; norm_num at h1
      · rfl
    have hzero' : ∀ (T : Finset ℕ), Disjoint T ({0} : Finset ℕ) → ∀ (h : ℕ → Polynomial ℂ),
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), c i * heckeProdEval T (χ i) h = 0 := fun T hT h ↦ by
      rw [Fin.sum_univ_two]; exact hzero T hT h
    have hall := spectral_separation_outside_S_of_pairwise_distinct
      (H := fun _ : ℕ ↦ Polynomial ℂ) ({0} : Finset ℕ) Finset.univ c χ hdist hzero'
    exact ⟨hall 0 (Finset.mem_univ _), hall 1 (Finset.mem_univ _)⟩

/-- **Negative sharpness witness for `HasFormalDegree`**: the trivial $1$-dimensional
representation of the trivial group has formal degree $1$, but fails `HasFormalDegree` both for
$d = 0$ and for the mis-scaled positive value $d = 2$. -/
private theorem exists_not_hasFormalDegree_witness :
    let _ : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let triv : Unit →* (ℂ ≃ₗᵢ[ℂ] ℂ) := 1
    HasFormalDegree μ triv 1 ∧ ¬ HasFormalDegree μ triv 0 ∧ ¬ HasFormalDegree μ triv 2 := by
  let _ : MeasurableSpace Unit := ⊤
  refine ⟨⟨by norm_num, fun _ _ _ _ ↦ ⟨integrable_dirac eNorm_lt_top, by
    simp [mul_comm, mul_left_comm]⟩⟩,
    fun h0 ↦ lt_irrefl (0 : ℝ) h0.pos,
    fun h2 ↦ by have heq := h2.integral_eq 1 1 1 1; simp at heq⟩

end Witnesses

end PaperLib.RepresentationTheory.TwistedTrace
