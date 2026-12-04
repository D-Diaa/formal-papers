module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.Assembly
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # DiPerna–Lions Renormalized Continuity Equation and $L^{p'}$ Transport Theory
Formalizes the $L^{p'}$ DiPerna–Lions continuity-equation and linear transport theory
(DiPerna–Lions 1989, *Invent. Math.* 98, 511–547) on $(0, T) \times \mathbb{R}^d$ for Sobolev
velocity fields $b \in L^1((0, T); W^{1, p}_{\mathrm{loc}})$ with spatial linear growth and
$\mathrm{div}_x b \in L^1((0, T); L^\infty(\mathbb{R}^d))$.

## Main declarations
- **Predicates & integrands** (`MeasureTheory`): `renormalizedTransportSpatialDiv`,
  `renormalizedTransportDivNeg`, `renormalizedTransportDivNegNorm`, `DiPernaLionsIsSobolevField`,
  `DiPernaLionsHasLinearGrowthDiv`, `DiPernaLionsIsTransportRenormalizer`,
  `DiPernaLionsIsDistributionalRenormalizer`, `renormalizedTransportWeakIntegrand`,
  `DiPernaLionsSatisfiesWeakTransport`, `renormalizedTransportDefect`,
  `renormalizedTransportContIntegrand`, `DiPernaLionsSatisfiesRenormContinuity`,
  `DiPernaLionsIsContWeakTransportSolution`, `DiPernaLionsIsLocContWeakSolution`,
  `DiPernaLionsSatisfiesRenormBalance`, `DiPernaLionsHasRenormalizedTransportProperty`.
- **Stability & witnesses**: `integral_gronwall_le`, `isTransportRenormalizer_id_one`,
  `isDistributionalRenormalizer_id`, `isDistributionalRenormalizer_of_isTransportRenormalizer_one`,
  `isTransportRenormalizer_abs_rpow`, `isTransportRenormalizer_sqrt_approx`,
  `eLpNorm_one_eq_of_renormalizedTransportProperty`, `eLpNorm_le_of_renormalizedTransportProperty`,
  `ae_nonneg_of_renormalizedTransportProperty`, `renormalizedTransport_isSobolevField_const`,
  `renormalizedTransport_hasLinearGrowthDiv_const`, `isContWeakTransportSolution_zero`,
  `renormalizedTransport_satisfiesRenormContinuity_travelingGaussian`,
  `exists_not_diPernaLionsIsTransportRenormalizer`,
  `not_diPernaLionsIsDistributionalRenormalizer_sq`,
  `not_diPernaLionsIsContWeakTransportSolution_top_of_ae_eq_travelingHalfspace`.
- **Main theorem & corollaries** (proved unconditionally under standard Lean axioms):
  `diPernaLions_renormalized_continuity_transport` and consequences (renormalization, modifications,
  Cauchy well-posedness, integrated balance, Grönwall $L^{p'}$ stability, $L^1$/mass conservation,
  divergence-free $L^{p'}$ conservation, nonnegativity, and comparison). -/

@[expose] public section

open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Sobolev Vector Fields, Renormalizers, and Continuity-Equation Predicates -/

section ContinuityTransportDefs

/-- Spatial divergence $\mathrm{div}_x b(t, x) = \sum_i \partial_{x_i} b_i(t, x)$ from $Db$. -/
noncomputable def renormalizedTransportSpatialDiv {d : ℕ}
    (Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i

/-- Pointwise negative part $[\mathrm{div}_x b(t, x)]_- = \max(-\mathrm{div}_x b(t, x), 0)$. -/
noncomputable def renormalizedTransportDivNeg {d : ℕ}
    (Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (-renormalizedTransportSpatialDiv Db t x) 0

/-- Spatial $L^\infty(\mathbb{R}^d)$ norm $\lVert [\mathrm{div}_x b(t)]_- \rVert_{L^\infty}$. -/
noncomputable def renormalizedTransportDivNegNorm {d : ℕ}
    (Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (t : ℝ) : ℝ :=
  (eLpNorm (renormalizedTransportDivNeg Db t) ⊤ volume).toReal

/-- Spatial Sobolev regularity $b \in L^1((0, T); W^{1, p}_{\mathrm{loc}})$ with Jacobian $Db$. -/
def DiPernaLionsIsSobolevField {d : ℕ} (T : ℝ) (p : ℝ≥0∞)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  Measurable (Function.uncurry b) ∧ Measurable (Function.uncurry Db) ∧
    LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
    LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤) ∧
        ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤) ∧
    ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q

/-- Spatial linear-growth decomposition and $\mathrm{div}_x b \in L^1((0, T); L^\infty)$. -/
def DiPernaLionsHasLinearGrowthDiv {d : ℕ} (T : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  (∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
    IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
    (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
    ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
      ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2) ∧
    (∫⁻ t in Set.Ioo 0 T, eLpNorm (renormalizedTransportSpatialDiv Db t) ⊤ volume < ⊤)

/-- Admissible $C^1(\mathbb{R})$ balance renormalizer $\beta$ at exponent $p' \in [1, \infty]$
(with $\lvert \beta(s) \rvert, \lvert s \beta'(s) \rvert \le C \lvert s \rvert^{p'}$ when
$p' < \infty$, ensuring global spatial integrability in `DiPernaLionsSatisfiesRenormBalance`). -/
def DiPernaLionsIsTransportRenormalizer (p' : ℝ≥0∞) (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 β ∧ (p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℝ, |β s| ≤ C * |s| ^ p'.toReal ∧ |s * deriv β s| ≤ C * |s| ^ p'.toReal)

/-- Admissible $C^1(\mathbb{R})$ distributional renormalizer $\beta$ at exponent
$p' \in [1, \infty]$: arbitrary $C^1$ when $p' = \infty$, and $C^1$ with bounded derivative
(hence at most linear growth) when $p' < \infty$, ensuring
$\beta(u) b \in L^1_{\mathrm{loc}}((0, T) \times \mathbb{R}^d)$ for
$b \in L^1((0, T); W^{1, p}_{\mathrm{loc}})$ and $u \in L^\infty((0, T); L^{p'})$. -/
def DiPernaLionsIsDistributionalRenormalizer (p' : ℝ≥0∞) (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 β ∧ (p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)

/-- Weak continuity-equation integrand $u \partial_t \varphi + (u b) \cdot \nabla_x \varphi$. -/
noncomputable def renormalizedTransportWeakIntegrand {d : ℕ}
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
    fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)

/-- Weak distributional solution of $\partial_t u + \mathrm{div}_x(b u) = 0$. -/
def DiPernaLionsSatisfiesWeakTransport {d : ℕ} (T : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
    LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (renormalizedTransportWeakIntegrand b u φ) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ, renormalizedTransportWeakIntegrand b u φ q = 0

/-- Nonlinear renormalization commutator defect $s \beta'(s) - \beta(s)$. -/
noncomputable def renormalizedTransportDefect (β : ℝ → ℝ) (s : ℝ) : ℝ := s * deriv β s - β s

/-- Distributional test integrand for the renormalized continuity equation. -/
noncomputable def renormalizedTransportContIntegrand {d : ℕ}
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (β : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
    fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
    renormalizedTransportSpatialDiv Db q.1 q.2 * renormalizedTransportDefect β (u q.1 q.2) * φ q

/-- Distributional renormalized continuity equation in $\mathcal{D}'((0, T) \times \mathbb{R}^d)$.
-/
def DiPernaLionsSatisfiesRenormContinuity {d : ℕ} (T : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (β : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
    IntegrableOn (renormalizedTransportContIntegrand b Db β u φ) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ, renormalizedTransportContIntegrand b Db β u φ q = 0

/-- Time-continuous weak solution in $L^\infty([0, T]; L^{p'}) \cap C([0, T];
L^{p'}_{\mathrm{loc}})$. -/
def DiPernaLionsIsContWeakTransportSolution {d : ℕ} (T : ℝ) (p' : ℝ≥0∞)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ DiPernaLionsSatisfiesWeakTransport T b u ∧
    (∀ t ∈ Set.Icc 0 T, MemLp (u t) p' volume) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
      Filter.Tendsto (fun t ↦ eLpNorm (u t - u t₀) p' (volume.restrict K))
        (nhdsWithin t₀ (Set.Icc 0 T)) (nhds 0)

/-- Sharp locally time-continuous weak solution in
$L^\infty([0, T]; L^{p'}) \cap \bigcap_{1 \le q \le p',\, q < \infty}
C([0, T]; L^q_{\mathrm{loc}})$. -/
def DiPernaLionsIsLocContWeakSolution {d : ℕ} (T : ℝ) (p' : ℝ≥0∞)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ DiPernaLionsSatisfiesWeakTransport T b u ∧
    (∀ t ∈ Set.Icc 0 T, MemLp (u t) p' volume) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) ∧
    ∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
        Filter.Tendsto (fun t ↦ eLpNorm (u t - u t₀) q (volume.restrict K))
          (nhdsWithin t₀ (Set.Icc 0 T)) (nhds 0)

/-- Integrated renormalized balance identity on $[t_1, t_2] \subseteq [0, T]$. -/
def DiPernaLionsSatisfiesRenormBalance {d : ℕ} (T : ℝ) (p' : ℝ≥0∞)
    (Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ β : ℝ → ℝ, DiPernaLionsIsTransportRenormalizer p' β → β 0 = 0 →
    ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      Integrable (fun x ↦ β (u t₁ x)) volume ∧ Integrable (fun x ↦ β (u t₂ x)) volume ∧
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        renormalizedTransportSpatialDiv Db q.1 q.2 * renormalizedTransportDefect β (u q.1 q.2))
        (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume ∧
      (∫ x, β (u t₂ x)) - (∫ x, β (u t₁ x)) =
        -∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
          renormalizedTransportSpatialDiv Db q.1 q.2 * renormalizedTransportDefect β (u q.1 q.2)

/-- DiPerna–Lions renormalized transport conclusion property on $(0, T) \times \mathbb{R}^d$. -/
def DiPernaLionsHasRenormalizedTransportProperty {d : ℕ} (T : ℝ) (p' : ℝ≥0∞)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, Measurable (Function.uncurry u) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) →
    DiPernaLionsSatisfiesWeakTransport T b u →
    (∀ β : ℝ → ℝ, DiPernaLionsIsDistributionalRenormalizer p' β →
      DiPernaLionsSatisfiesRenormContinuity T b Db β u) ∧
    ∃ uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, DiPernaLionsIsLocContWeakSolution T p' b uMod ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume] u t) ∧
      (p' ≠ ⊤ → DiPernaLionsSatisfiesRenormBalance T p' Db uMod)

variable {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
  {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  {β : ℝ → ℝ} {u u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise expansion of `renormalizedTransportSpatialDiv` as the coordinate trace of `Db`. -/
@[simp, grind =] lemma renormalizedTransportSpatialDiv_apply (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportSpatialDiv Db t x = ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i :=
  rfl

/-- Pointwise expansion of `renormalizedTransportDivNeg` as the negative part of divergence. -/
@[simp, grind =] lemma renormalizedTransportDivNeg_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportDivNeg Db t x = max (-renormalizedTransportSpatialDiv Db t x) 0 := rfl

/-- Expansion of `renormalizedTransportDivNegNorm` as the spatial $L^\infty$ norm. -/
@[simp, grind =] lemma renormalizedTransportDivNegNorm_apply (t : ℝ) :
    renormalizedTransportDivNegNorm Db t =
      (eLpNorm (renormalizedTransportDivNeg Db t) ⊤ volume).toReal := rfl

/-- Pointwise expansion of the weak continuity-equation integrand. -/
@[simp, grind =] lemma renormalizedTransportWeakIntegrand_apply
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportWeakIntegrand b u φ q =
      u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2) := rfl

/-- Pointwise expansion of `renormalizedTransportDefect` as $s \beta'(s) - \beta(s)$. -/
@[simp, grind =] lemma renormalizedTransportDefect_apply (s : ℝ) :
    renormalizedTransportDefect β s = s * deriv β s - β s := rfl

/-- Pointwise expansion of the renormalized continuity-equation test integrand. -/
@[simp, grind =] lemma renormalizedTransportContIntegrand_apply
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportContIntegrand b Db β u φ q =
      β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
        renormalizedTransportSpatialDiv Db q.1 q.2 *
          renormalizedTransportDefect β (u q.1 q.2) * φ q := rfl

/-- Unfolding characterization of `DiPernaLionsIsTransportRenormalizer`. -/
@[grind =] lemma diPernaLionsIsTransportRenormalizer_iff :
    DiPernaLionsIsTransportRenormalizer p' β ↔
      ContDiff ℝ 1 β ∧ (p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ s : ℝ, |β s| ≤ C * |s| ^ p'.toReal ∧ |s * deriv β s| ≤ C * |s| ^ p'.toReal) := Iff.rfl

@[simp, grind =] lemma diPernaLionsIsDistributionalRenormalizer_iff :
    DiPernaLionsIsDistributionalRenormalizer p' β ↔
      ContDiff ℝ 1 β ∧ (p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C) := Iff.rfl

/-- For finite $1 \le p' < \infty$, `DiPernaLionsIsLocContWeakSolution` gives a
`DiPernaLionsIsContWeakTransportSolution`. -/
lemma DiPernaLionsIsLocContWeakSolution.toContWeak
    (hu : DiPernaLionsIsLocContWeakSolution T p' b u) (hp1 : 1 ≤ p') (hp' : p' ≠ ⊤) :
    DiPernaLionsIsContWeakTransportSolution T p' b u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2 p' hp1 le_rfl hp'⟩

/-- Linearity: the difference of two continuous weak transport solutions is again a solution. -/
theorem DiPernaLionsIsContWeakTransportSolution.sub_sol (hp' : 1 ≤ p')
    (hu₁ : DiPernaLionsIsContWeakTransportSolution T p' b u₁)
    (hu₂ : DiPernaLionsIsContWeakTransportSolution T p' b u₂) :
    DiPernaLionsIsContWeakTransportSolution T p' b (u₁ - u₂) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hu₁.2.2.2.1; obtain ⟨M₂, hM₂0, hM₂⟩ := hu₂.2.2.2.1
  refine ⟨hu₁.1.sub hu₂.1, ⟨fun x hx ↦ (hu₁.2.1.1 x hx).sub (hu₂.2.1.1 x hx), fun x hx ↦ ?_,
      fun φ hφ ↦ ?_⟩, fun t ht ↦ (hu₁.2.2.1 t ht).sub (hu₂.2.2.1 t ht),
    ⟨M₁ + M₂, by positivity, fun t ht ↦ (eLpNorm_sub_le hp').trans
      ((add_le_add (hM₁ t ht) (hM₂ t ht)).trans_eq (ENNReal.ofReal_add hM₁0 hM₂0).symm)⟩,
    fun K hK t₀ ht₀ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (hu₁.2.2.2.2 K hK t₀ ht₀).add (hu₂.2.2.2.2 K hK t₀ ht₀))
      (fun _ ↦ zero_le) fun t ↦ sub_sub_sub_comm (u₁ t) (u₂ t) (u₁ t₀) (u₂ t₀) ▸
        eLpNorm_sub_le (f := u₁ t - u₁ t₀) (g := u₂ t - u₂ t₀) hp'⟩
  · obtain ⟨s₁, hs₁, hi₁⟩ := hu₁.2.1.2.1 x hx; obtain ⟨s₂, hs₂, hi₂⟩ := hu₂.2.1.2.1 x hx
    exact ⟨s₁ ∩ s₂, Filter.inter_mem hs₁ hs₂, ((hi₁.mono_set Set.inter_subset_left).sub
      (hi₂.mono_set Set.inter_subset_right)).congr
      (Filter.Eventually.of_forall fun _ ↦ (sub_smul _ _ _).symm)⟩
  · rw [show renormalizedTransportWeakIntegrand b (u₁ - u₂) φ = fun q ↦
        renormalizedTransportWeakIntegrand b u₁ φ q - renormalizedTransportWeakIntegrand b u₂ φ q
      from funext fun _ ↦ by
        simp only [renormalizedTransportWeakIntegrand_apply, Pi.sub_apply, sub_mul, sub_smul,
          ContinuousLinearMap.map_sub]; ring]
    exact ⟨(hu₁.2.1.2.2 φ hφ).1.sub (hu₂.2.1.2.2 φ hφ).1, by
      rw [integral_sub (hu₁.2.1.2.2 φ hφ).1 (hu₂.2.1.2.2 φ hφ).1,
        (hu₁.2.1.2.2 φ hφ).2, (hu₂.2.1.2.2 φ hφ).2, sub_zero]⟩

end ContinuityTransportDefs

/-! ### Section 2: standard Lean axioms Grönwall Inequality, Renormalizers, and Stability
Machinery -/

section GronwallAndRenormalizers

private lemma measurable_eLpNorm_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun t ↦ eLpNorm (g t) ⊤ μ) := by
  refine measurable_of_Iic fun c ↦ ?_
  rw [show (fun t ↦ eLpNorm (g t) ⊤ μ) ⁻¹' Set.Iic c =
      ⋂ q : {q : ℚ // c < ENNReal.ofReal (q : ℝ)},
        {t : α | μ {x : β | ENNReal.ofReal (q : ℝ) < ‖g t x‖ₑ} = 0} by
    ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_iInter,
      Subtype.forall]
    rw [eLpNorm_exponent_top (f := g t) ((hg.comp measurable_prodMk_left).aestronglyMeasurable)]
    refine ⟨fun hle q hcq ↦ measure_mono_null (fun x hx ↦ not_le_of_gt ((hle.trans hcq.le).trans_lt
      hx)) (ae_iff.mp (eNorm_ae_le_eLpNormEssSup (g t) μ)), fun hq ↦ ?_⟩
    by_contra! hlt
    obtain ⟨r, -, hcr, hrt⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    exact (hrt.trans_le (eLpNormEssSup_le_of_ae_eNorm_bound (ae_iff.mpr (by
      convert hq r hcr using 2; ext x; exact not_le)))).false]
  exact MeasurableSet.iInter fun _ ↦ measurable_measure_prodMk_left
    (measurableSet_lt measurable_const hg.eNorm) (MeasurableSet.singleton 0)

variable {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
  {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}

private lemma measurable_renormalizedTransportSpatialDiv (hDb : Measurable (Function.uncurry Db)) :
    Measurable (Function.uncurry (renormalizedTransportSpatialDiv Db)) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).continuous.measurable.comp hDb)

private lemma measurable_renormalizedTransportDivNeg (hDb : Measurable (Function.uncurry Db)) :
    Measurable (Function.uncurry (renormalizedTransportDivNeg Db)) :=
  (measurable_renormalizedTransportSpatialDiv hDb).neg.max measurable_const

private lemma lintegral_eLpNorm_divNeg_lt_top (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db) :
    ∫⁻ t in Set.Ioc 0 T, eLpNorm (renormalizedTransportDivNeg Db t) ⊤ volume < ⊤ := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine (lintegral_mono fun t ↦ eLpNorm_mono (f := renormalizedTransportDivNeg Db t)
    ((measurable_renormalizedTransportDivNeg hb.2.1).comp
      measurable_prodMk_left).aestronglyMeasurable fun x ↦ ?_).trans_lt hdiv.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, renormalizedTransportDivNeg_apply,
    abs_of_nonneg (le_max_right _ _)]
  exact max_le (by rw [← abs_neg]; exact le_abs_self _) (abs_nonneg _)

/-- Spatial $L^\infty$ norm `renormalizedTransportDivNegNorm` is integrable on $(0, T]$. -/
theorem integrableOn_renormalizedTransportDivNegNorm (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db) :
    IntegrableOn (renormalizedTransportDivNegNorm Db) (Set.Ioc 0 T) volume :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_eLpNorm_top (measurable_renormalizedTransportDivNeg hb.2.1)).aemeasurable
    (lintegral_eLpNorm_divNeg_lt_top hb hdiv).ne

/-- Integral Grönwall inequality on $[0, T]$ for bounded nonnegative measurable $Y$. -/
theorem integral_gronwall_le {Y α : ℝ → ℝ} {c₀ : ℝ}
    (hY_meas : AEStronglyMeasurable Y (volume.restrict (Set.Ioc 0 T)))
    (hY_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Y t) (hY_bdd : ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, Y t ≤ B)
    (hα_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ α t) (hα_int : IntegrableOn α (Set.Ioc 0 T) volume)
    (h_ineq : ∀ t ∈ Set.Icc 0 T, Y t ≤ c₀ + ∫ s in Set.Ioc 0 t, α s * Y s) :
    ∀ t ∈ Set.Icc 0 T, Y t ≤ c₀ * Real.exp (∫ s in Set.Ioc 0 t, α s) := by
  intro t ht; obtain ⟨B, hB⟩ := hY_bdd
  have ht_sub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
  have hα_t : IntervalIntegrable α volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hα_int.mono_set ht_sub)
  have hmul : IntegrableOn (fun s ↦ Y s * α s) (Set.Ioc 0 T) volume :=
    hα_int.bdd_mul (c := max B 0) hY_meas ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun s hs ↦ (Real.norm_of_nonneg
        (hY_nn s ⟨hs.1.le, hs.2⟩)).trans_le ((hB s ⟨hs.1.le, hs.2⟩).trans (le_max_left B 0))))
  have hαY_t : IntervalIntegrable (fun s ↦ α s * Y s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      ((hmul.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc).mono_set ht_sub)
  let I : ℝ → ℝ := fun s ↦ c₀ + ∫ r in (0 : ℝ)..s, α r * Y r
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, α r
  have h0_mem : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
  have h_ftc : (∫ s in Set.Ioc 0 t, deriv (fun r ↦ I r * Real.exp (-A r)) s) =
      I t * Real.exp (-A t) - c₀ := by
    have hI_ac := (LipschitzWith.const c₀).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
      (hαY_t.absolutelyContinuousOnInterval_intervalIntegral (c := 0) h0_mem)
    have hA_ac := (hα_t.absolutelyContinuousOnInterval_intervalIntegral (c := 0) h0_mem).fun_neg
    obtain ⟨M, hM⟩ :=
      (isCompact_uIcc.image_of_continuousOn hA_ac.continuousOn).isBounded.subset_closedBall 0
    obtain ⟨_, hlip⟩ := (Real.contDiff_exp.contDiffOn (s := Set.Icc (-M) M)
      (n := (1 : ℕ∞))).exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
    have hG := (hI_ac.fun_mul (hlip.comp_absolutelyContinuousOnInterval (fun s hs ↦ abs_le.mp (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM (Set.mem_image_of_mem _ hs)))
      hA_ac)).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le ht.1] at hG; simpa [I, A] using hG
  have h_le : I t * Real.exp (-A t) - c₀ ≤ 0 := h_ftc ▸ setIntegral_nonpos_of_ae_restrict
    ((ae_restrict_iff' measurableSet_Ioc).mpr (by
      filter_upwards [hαY_t.ae_hasDerivAt_integral, hα_t.ae_hasDerivAt_integral] with s hsI hsA hs
      have hs_u : s ∈ Set.uIcc 0 t := by rw [Set.uIcc_of_le ht.1]; exact ⟨hs.1.le, hs.2⟩
      have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [(((hsI hs_u 0 h0_mem).const_add c₀).fun_mul ((hsA hs_u 0 h0_mem).fun_neg.exp)).deriv]
      have hYs : Y s ≤ I s := by
        simpa [I, intervalIntegral.integral_of_le hs.1.le] using h_ineq s hs_T
      change _ ≤ 0; dsimp only [I, A] at hYs ⊢
      nlinarith [mul_nonneg (hα_nn s hs_T) (Real.exp_nonneg (-∫ r in (0 : ℝ)..s, α r))]))
  have hIt : Y t ≤ I t := by simpa [I, intervalIntegral.integral_of_le ht.1] using h_ineq t ht
  simpa [A, intervalIntegral.integral_of_le ht.1] using hIt.trans ((by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] :
      I t * Real.exp (-A t) * Real.exp (A t) = I t).symm.trans_le
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)))

/-- The identity map is an admissible balance renormalizer at $p' = 1$. -/
theorem isTransportRenormalizer_id_one : DiPernaLionsIsTransportRenormalizer 1 id :=
  ⟨contDiff_id, fun _ ↦ ⟨1, zero_le_one, fun s ↦ by simp⟩⟩

/-- The identity map is an admissible distributional renormalizer at every exponent $p'$. -/
theorem isDistributionalRenormalizer_id (p' : ℝ≥0∞) :
    DiPernaLionsIsDistributionalRenormalizer p' id :=
  ⟨contDiff_id, fun _ ↦ ⟨1, zero_le_one, fun _ ↦ by simp⟩⟩

/-- Every $p' = 1$ balance renormalizer has bounded derivative and hence is an admissible
distributional renormalizer at every exponent $p' \in [1, \infty]$. -/
theorem isDistributionalRenormalizer_of_isTransportRenormalizer_one (p' : ℝ≥0∞) {β : ℝ → ℝ}
    (hβ : DiPernaLionsIsTransportRenormalizer 1 β) :
    DiPernaLionsIsDistributionalRenormalizer p' β := by
  obtain ⟨C, hC0, hC⟩ := hβ.2 ENNReal.one_ne_top
  refine ⟨hβ.1, fun _ ↦ ⟨C, hC0, fun s ↦ ?_⟩⟩
  have hne : ∀ t : ℝ, t ≠ 0 → |deriv β t| ≤ C := fun t ht ↦ by
    have h2 := (hC t).2
    simp only [ENNReal.toReal_one, Real.rpow_one, abs_mul] at h2
    exact le_of_mul_le_mul_left (by linarith) (abs_pos.mpr ht)
  rcases eq_or_ne s 0 with rfl | hs
  · have hcont : Continuous (fun t : ℝ ↦ |deriv β t|) := (hβ.1.continuous_deriv le_rfl).abs
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact le_of_tendsto (hcont.tendsto 0 |>.comp htend)
      (Filter.Eventually.of_forall fun n ↦ hne _ (by positivity))
  · exact hne s hs

private noncomputable def negPartRpow (q s : ℝ) : ℝ := if s ≤ 0 then (-s) ^ q else 0

private lemma negPartRpow_nonneg {q : ℝ} (s : ℝ) : 0 ≤ negPartRpow q s := by
  dsimp only [negPartRpow]; split_ifs with h; · exact Real.rpow_nonneg (by linarith) q
  · exact le_rfl

private lemma negPartRpow_le_abs {q : ℝ} (s : ℝ) : negPartRpow q s ≤ |s| ^ q := by
  dsimp only [negPartRpow]; split_ifs with h; · rw [abs_of_nonpos h]
  · exact Real.rpow_nonneg (abs_nonneg s) _

private lemma negPartRpow_add_neg {q : ℝ} (hq : 0 < q) (s : ℝ) :
    negPartRpow q s + negPartRpow q (-s) = |s| ^ q := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [negPartRpow, hs.le, not_le.mpr (neg_pos.mpr hs), abs_of_neg hs]
  · simp [negPartRpow, Real.zero_rpow hq.ne']
  · simp [negPartRpow, not_le.mpr hs, neg_nonpos.mpr hs.le, abs_of_pos hs]

private lemma hasDerivAt_negPartRpow {q : ℝ} (hq : 1 < q) (s : ℝ) :
    HasDerivAt (negPartRpow q) (if s ≤ 0 then -(q * (-s) ^ (q - 1)) else 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine HasDerivAt.congr_of_eventuallyEq (f := fun x ↦ (-x) ^ q) ?_
      (Filter.Eventually.mono (gt_mem_nhds hs) fun x hx ↦ by simp [negPartRpow, hx.le])
    have hd := (hasDerivAt_id s).fun_neg.rpow_const (p := q) (Or.inr hq.le)
    simp only [id_eq, hs.le, ↓reduceIte] at hd ⊢; convert hd using 1; ring
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    simp only [negPartRpow, le_refl, ↓reduceIte, neg_zero, zero_add, sub_zero,
      Real.zero_rpow (by positivity : q ≠ 0), Real.zero_rpow (by linarith : q - 1 ≠ 0),
      mul_zero, smul_zero]; intro c hc
    have htend : Filter.Tendsto (fun h : ℝ ↦ |h| ^ (q - 1)) (nhds 0) (nhds 0) :=
      ((Real.continuous_rpow_const (by linarith)).comp continuous_abs).tendsto' 0 0
        (by simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)])
    filter_upwards [htend.eventually (gt_mem_nhds hc)] with h hh
    split_ifs with hle
    · rcases eq_or_ne h 0 with rfl | hh0; · simp [Real.zero_rpow (by positivity : q ≠ 0)]
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) q),
          ← abs_of_nonpos hle, show |h| ^ q = |h| ^ (q - 1) * |h| by
            rw [← Real.rpow_add_one (abs_pos.mpr hh0).ne' (q - 1), sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    · rw [norm_zero, Real.norm_eq_abs]; exact mul_nonneg hc.le (abs_nonneg h)
  · exact HasDerivAt.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ))
      (by simpa [not_le.mpr hs] using hasDerivAt_const s (0 : ℝ))
      (Filter.Eventually.mono (lt_mem_nhds hs) fun x hx ↦ by simp [negPartRpow, not_le.mpr hx])

private lemma isTransportRenormalizer_negPartRpow (hp1 : 1 < p') (hptop : p' ≠ ⊤) :
    DiPernaLionsIsTransportRenormalizer p' (negPartRpow p'.toReal) := by
  have hq : 1 < p'.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hptop hp1
  have hderiv : deriv (negPartRpow p'.toReal) =
      fun s ↦ if s ≤ 0 then -(p'.toReal * (-s) ^ (p'.toReal - 1)) else 0 :=
    funext fun s ↦ (hasDerivAt_negPartRpow hq s).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_negPartRpow hq s).differentiableAt,
    hderiv ▸ Continuous.if_le ((continuous_const.mul ((Real.continuous_rpow_const
      (by linarith)).comp continuous_neg)).neg) continuous_const continuous_id continuous_const
      fun x hx ↦ by subst hx; simp [Real.zero_rpow (by linarith : p'.toReal - 1 ≠ 0)]⟩,
    fun _ ↦ ⟨p'.toReal, by positivity, fun s ↦ ⟨?_, ?_⟩⟩⟩
  · rw [abs_of_nonneg (negPartRpow_nonneg s)]
    nlinarith [negPartRpow_le_abs (q := p'.toReal) s, Real.rpow_nonneg (abs_nonneg s) p'.toReal]
  · rw [hderiv]; dsimp only; split_ifs with hle
    · rcases eq_or_ne s 0 with rfl | hs0; · simp [Real.zero_rpow (by positivity : p'.toReal ≠ 0)]
      · have hpow : (-s) * (-s) ^ (p'.toReal - 1) = (-s) ^ p'.toReal := by
          rw [mul_comm, ← Real.rpow_add_one (by linarith [lt_of_le_of_ne hle hs0] : -s ≠ 0),
            sub_add_cancel]
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < p'.toReal),
          abs_of_nonpos hle, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact le_of_eq (by linear_combination p'.toReal * hpow)
    · simp only [mul_zero, abs_zero]; positivity

private lemma renormalizedTransportDefect_negPartRpow {q : ℝ} (hq : 1 < q) (s : ℝ) :
    renormalizedTransportDefect (negPartRpow q) s = (q - 1) * negPartRpow q s := by
  rw [renormalizedTransportDefect_apply, (hasDerivAt_negPartRpow hq s).deriv]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hpow : (-s) * (-s) ^ (q - 1) = (-s) ^ q := by
      rw [mul_comm, ← Real.rpow_add_one (neg_pos.mpr hs).ne', sub_add_cancel]
    simp only [negPartRpow, hs.le, ↓reduceIte]; linear_combination q * hpow
  · simp [negPartRpow, Real.zero_rpow (by positivity : q ≠ 0)]
  · simp [negPartRpow, not_le.mpr hs]

private lemma hasDerivAt_abs_rpow_sub {q : ℝ} (hq : 1 < q) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ q) (deriv (negPartRpow q) s - deriv (negPartRpow q) (-s)) s := by
  rw [show (fun x : ℝ ↦ |x| ^ q) = fun x ↦ negPartRpow q x + negPartRpow q (-x) from
    funext fun x ↦ (negPartRpow_add_neg (zero_lt_one.trans hq) x).symm]
  have hd2 := ((hasDerivAt_negPartRpow hq (-s)).deriv ▸
    hasDerivAt_negPartRpow hq (-s)).comp s (hasDerivAt_neg s)
  rw [mul_neg_one] at hd2
  simpa [sub_eq_add_neg] using
    ((hasDerivAt_negPartRpow hq s).deriv ▸ hasDerivAt_negPartRpow hq s).fun_add hd2

/-- For $1 < p' < \infty$, $s \mapsto \lvert s \rvert^{p'}$ is an admissible renormalizer. -/
theorem isTransportRenormalizer_abs_rpow (hp1 : 1 < p') (hptop : p' ≠ ⊤) :
    DiPernaLionsIsTransportRenormalizer p' (fun s ↦ |s| ^ p'.toReal) := by
  have hq : 1 < p'.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hptop hp1
  have hfn : (fun s : ℝ ↦ |s| ^ p'.toReal) =
      fun s ↦ negPartRpow p'.toReal s + negPartRpow p'.toReal (-s) :=
    funext fun s ↦ (negPartRpow_add_neg (zero_lt_one.trans hq) s).symm
  have hneg := isTransportRenormalizer_negPartRpow hp1 hptop
  obtain ⟨C, hC0, hC⟩ := hneg.2 hptop
  refine ⟨hfn ▸ hneg.1.add (hneg.1.comp contDiff_neg),
    fun _ ↦ ⟨2 * C, by positivity, fun s ↦ ⟨?_, ?_⟩⟩⟩
  · rw [hfn]; exact (abs_add_le _ _).trans ((add_le_add (hC s).1 (hC (-s)).1).trans_eq
      (by rw [abs_neg]; ring))
  · rw [(hasDerivAt_abs_rpow_sub hq s).deriv, mul_sub]
    exact (abs_sub _ _).trans ((add_le_add (hC s).2 (by simpa [neg_mul] using (hC (-s)).2)).trans_eq
      (by ring))

/-- Renormalization defect of $x \mapsto \lvert x \rvert^q$ equals $(q - 1) \lvert s \rvert^q$. -/
theorem renormalizedTransportDefect_abs_rpow {q : ℝ} (hq : 1 < q) (s : ℝ) :
    renormalizedTransportDefect (fun x ↦ |x| ^ q) s = (q - 1) * |s| ^ q := by
  rw [renormalizedTransportDefect_apply, (hasDerivAt_abs_rpow_sub hq s).deriv,
    ← negPartRpow_add_neg (zero_lt_one.trans hq) s]
  have h1 := renormalizedTransportDefect_negPartRpow hq s
  have h2 := renormalizedTransportDefect_negPartRpow hq (-s)
  simp only [renormalizedTransportDefect_apply] at h1 h2; linarith

private lemma sqrt_sq_add_sq_sub_nonneg {η : ℝ} (hη : 0 ≤ η) (s : ℝ) : 0 ≤ √(s ^ 2 + η ^ 2) - η :=
  sub_nonneg.mpr ((Real.sqrt_sq hη).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg s])))

private lemma sqrt_sq_add_sq_sub_le_abs {η : ℝ} (hη : 0 ≤ η) (s : ℝ) : √(s ^ 2 + η ^ 2) - η ≤ |s| :=
  sub_le_iff_le_add.mpr ((Real.sqrt_le_sqrt (by nlinarith [sq_abs s, abs_nonneg s])).trans_eq
    (Real.sqrt_sq (by positivity)))

private lemma hasDerivAt_sqrt_approx {η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (fun x ↦ √(x ^ 2 + η ^ 2) - η) (s / √(s ^ 2 + η ^ 2)) s := by
  convert (((hasDerivAt_pow 2 s).add_const (η ^ 2)).sqrt (by positivity)).sub_const η using 1; ring

/-- For $\eta > 0$, $s \mapsto \sqrt{s^2 + \eta^2} - \eta$ is an admissible renormalizer at $1$. -/
theorem isTransportRenormalizer_sqrt_approx {η : ℝ} (hη : 0 < η) :
    DiPernaLionsIsTransportRenormalizer 1 (fun s ↦ √(s ^ 2 + η ^ 2) - η) := by
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + η ^ 2 := fun _ ↦ by positivity
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_sqrt_approx hη s).differentiableAt,
    by rw [show deriv (fun s ↦ √(s ^ 2 + η ^ 2) - η) = fun s ↦ s / √(s ^ 2 + η ^ 2) from
         funext fun s ↦ (hasDerivAt_sqrt_approx hη s).deriv]
       exact continuous_id.div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
         fun s ↦ (Real.sqrt_pos.mpr (hpos s)).ne'⟩, fun _ ↦ ⟨1, zero_le_one, fun s ↦ ?_⟩⟩
  simp only [ENNReal.toReal_one, Real.rpow_one, one_mul]
  rw [abs_of_nonneg (sqrt_sq_add_sq_sub_nonneg hη.le s), (hasDerivAt_sqrt_approx hη s).deriv]
  refine ⟨sqrt_sq_add_sq_sub_le_abs hη.le s, ?_⟩
  rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hpos s))]
  exact (mul_le_mul_of_nonneg_left ((div_le_one (Real.sqrt_pos.mpr (hpos s))).mpr
    (Real.sqrt_sq_eq_abs s ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg η])))
    (abs_nonneg s)).trans_eq (mul_one _)

/-- Defect bound by $\min(\lvert s \rvert, \eta)$ for $x \mapsto \sqrt{x^2 + \eta^2} - \eta$. -/
theorem abs_defect_sqrt_approx_le {η : ℝ} (hη : 0 < η) (s : ℝ) :
    |renormalizedTransportDefect (fun x ↦ √(x ^ 2 + η ^ 2) - η) s| ≤ min |s| η := by
  have hpos : 0 < s ^ 2 + η ^ 2 := by positivity
  have hrt : 0 < √(s ^ 2 + η ^ 2) := Real.sqrt_pos.mpr hpos
  have hdef : renormalizedTransportDefect (fun x ↦ √(x ^ 2 + η ^ 2) - η) s =
      η * (√(s ^ 2 + η ^ 2) - η) / √(s ^ 2 + η ^ 2) := by
    rw [renormalizedTransportDefect_apply, (hasDerivAt_sqrt_approx hη s).deriv]
    have hsq := Real.mul_self_sqrt hpos.le; field_simp [hrt.ne']; linear_combination -hsq
  have hnn := sqrt_sq_add_sq_sub_nonneg hη.le s
  rw [hdef, abs_of_nonneg (div_nonneg (mul_nonneg hη.le hnn) hrt.le)]
  have hη_le : η ≤ √(s ^ 2 + η ^ 2) :=
    (Real.sqrt_sq hη.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg s]))
  exact le_min ((div_le_iff₀ hrt).mpr (by nlinarith [sqrt_sq_add_sq_sub_le_abs hη.le s]))
    ((div_le_iff₀ hrt).mpr (by nlinarith))

end GronwallAndRenormalizers

section StabilityHelpers

variable {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
  {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Db : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma holderConjugate_one_le (hpp' : p.HolderConjugate p') : 1 ≤ p' :=
  let _ := hpp'.symm; ENNReal.HolderConjugate.one_le p' p

private lemma holderConjugate_ne_top_of_one_lt (hpp' : p.HolderConjugate p') (hp : 1 < p) :
    p' ≠ ⊤ := let _ := hpp'.symm; ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).mpr hp).ne

private lemma volume_restrict_prod_univ (d : ℕ) (s : Set ℝ) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (s ×ˢ Set.univ) =
      (volume.restrict s).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]

private lemma ae_eq_spacetime_of_ae_eq {s : Set ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (hae : ∀ᵐ t ∂volume.restrict s, u t =ᵐ[volume] v t) :
    Function.uncurry u =ᵐ[volume.restrict (s ×ˢ Set.univ)] Function.uncurry v := by
  rwa [Filter.EventuallyEq, volume_restrict_prod_univ,
    Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu hv)]

private lemma integral_abs_rpow_eq_eLpNorm_toReal_rpow (hp1 : 1 ≤ p') (hptop : p' ≠ ⊤)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v p' volume) :
    (∫ x, |v x| ^ p'.toReal) = (eLpNorm v p' volume).toReal ^ p'.toReal := by
  have hp0 : p' ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p'.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hv.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hq.ne',
    Real.rpow_one, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hv.integrable_norm_rpow hp0 hptop).aestronglyMeasurable]
  congr 2; ext x
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, Real.eNorm_eq_ofReal_abs]

private lemma integral_abs_eq_eLpNorm_one_toReal {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : MemLp v 1 volume) : (∫ x, |v x|) = (eLpNorm v 1 volume).toReal := by
  simpa using integral_abs_rpow_eq_eLpNorm_toReal_rpow (p' := 1) le_rfl ENNReal.one_ne_top hv

private lemma ae_abs_le_eLpNorm_top_toReal {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g volume) (hfin : eLpNorm g ⊤ volume ≠ ⊤) :
    ∀ᵐ x ∂volume, |g x| ≤ (eLpNorm g ⊤ volume).toReal :=
  (eNorm_ae_le_eLpNormEssSup g volume).mono fun _ hx ↦ by
    rw [← eLpNorm_exponent_top hg] at hx
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin hx

private lemma exists_ae_eq_in_Ioo {a c T : ℝ} (hac : a < c) (hsub : Set.Ioo a c ⊆ Set.Ioo 0 T)
    {P : ℝ → Prop} (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), P t) : ∃ t ∈ Set.Ioo a c, P t := by
  have : NeZero (volume.restrict (Set.Ioo a c)) := ⟨fun h0 ↦
    (Real.volume_Ioo (a := a) (b := c) ▸ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne')
      (by simpa using congr_arg (fun ν ↦ ν (Set.Ioo a c)) h0)⟩
  obtain ⟨t, ht_ae, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hae).and
    (self_mem_ae_restrict measurableSet_Ioo)).exists
  exact ⟨t, ht_mem, ht_ae⟩

private lemma tendsto_inv_add_one :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_integral_sqrt_approx {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Integrable v volume) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ x, (√(v x ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) - ((n : ℝ) + 1)⁻¹))
      Filter.atTop (nhds (∫ x, |v x|)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ |v x|)
    (fun _ ↦ ((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).sub
      continuous_const).comp_aestronglyMeasurable hv.aestronglyMeasurable) hv.norm
    (fun _ ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sqrt_sq_add_sq_sub_nonneg (by positivity) (v x))]
      exact sqrt_sq_add_sq_sub_le_abs (by positivity) (v x))
    (Filter.Eventually.of_forall fun x ↦ by
      have h := (((tendsto_const_nhds (x := v x ^ 2)).add
        (tendsto_inv_add_one.pow 2)).sqrt).sub tendsto_inv_add_one
      simpa [Real.sqrt_sq_eq_abs] using h)

/-- Continuous weak transport solutions agreeing a.e. on $(0, T)$ agree at every $t \in [0, T]$. -/
lemma ae_eq_of_isContWeakTransportSolution_of_ae_eq_Ioo (hT : 0 < T) (hp' : 1 ≤ p')
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₁ : DiPernaLionsIsContWeakTransportSolution T p' b v₁)
    (hv₂ : DiPernaLionsIsContWeakTransportSolution T p' b v₂)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), v₁ t =ᵐ[volume] v₂ t) :
    ∀ t ∈ Set.Icc 0 T, v₁ t =ᵐ[volume] v₂ t := by
  have hd_sol := hv₁.sub_sol hp' hv₂; have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp').ne'
  intro t₀ ht₀
  have h_ball : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n),
      (v₁ - v₂) t₀ x = 0 := fun n ↦ by
    let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 n
    refine (eLpNorm_eq_zero_iff hp'0).mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      zero_le)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hd_sol.2.2.2.2 K (isCompact_closedBall 0 n) t₀ ht₀).eventually (gt_mem_nhds hε)))
    obtain ⟨s, hs, hs_eq⟩ := exists_ae_eq_in_Ioo (a := max 0 (t₀ - δ / 2)) (c := min T (t₀ + δ / 2))
      (max_lt (lt_min hT (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith)))
      (fun _ hs ↦ ⟨(le_max_left 0 _).trans_lt hs.1, hs.2.trans_le (min_le_left T _)⟩) hae
    have hs0 : eLpNorm ((v₁ - v₂) s) p' (volume.restrict K) = 0 :=
      (eLpNorm_eq_zero_iff hp'0).mpr (ae_restrict_of_ae (hs_eq.mono fun _ hx ↦ by simp [hx]))
    have h_eq : eLpNorm ((v₁ - v₂) t₀) p' (volume.restrict K) ≤
        eLpNorm ((v₁ - v₂) s) p' (volume.restrict K) +
          eLpNorm ((v₁ - v₂) s - (v₁ - v₂) t₀) p' (volume.restrict K) := by
      nth_rw 1 [(sub_sub_cancel ((v₁ - v₂) s) ((v₁ - v₂) t₀)).symm]; exact eLpNorm_sub_le hp'
    rw [hs0, zero_add] at h_eq; rw [zero_add]
    exact h_eq.trans (hball (by rw [Real.dist_eq, abs_lt]
                                exact ⟨by linarith [le_max_right 0 (t₀ - δ / 2), hs.1],
                                  by linarith [min_le_right T (t₀ + δ / 2), hs.2]⟩)
      ⟨(le_max_left 0 _).trans hs.1.le, hs.2.le.trans (min_le_left T _)⟩).le
  have huniv : (⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨⌈‖x‖⌉₊, by simp [Nat.le_ceil]⟩
  have hae_univ : ∀ᵐ x ∂volume.restrict Set.univ, (v₁ - v₂) t₀ x = 0 := by
    rwa [← huniv, ae_restrict_iUnion_iff]
  rw [Measure.restrict_univ] at hae_univ; exact hae_univ.mono fun _ hx ↦ sub_eq_zero.mp hx

/-- Every continuous weak transport solution inherits the integrated renormalized balance when
$1 \le p' < \infty$. -/
lemma satisfiesRenormBalance_of_hasRenormalizedTransportProperty (hT : 0 < T) (hp1 : 1 ≤ p')
    (hptop : p' ≠ ⊤) (hprop : DiPernaLionsHasRenormalizedTransportProperty T p' b Db)
    (hw : DiPernaLionsIsContWeakTransportSolution T p' b w) :
    DiPernaLionsSatisfiesRenormBalance T p' Db w := by
  obtain ⟨M, hM0, hM⟩ := hw.2.2.2.1
  obtain ⟨wMod, hloc, hae_Mod, hbal⟩ := (hprop w hw.1 ⟨M, hM0, Filter.Eventually.mono
    (self_mem_ae_restrict measurableSet_Ioo) fun t ht ↦ hM t ⟨ht.1.le, ht.2.le⟩⟩ hw.2.1).2
  have hwMod := hloc.toContWeak hp1 hptop
  have hEq := ae_eq_of_isContWeakTransportSolution_of_ae_eq_Ioo hT hp1 hwMod hw hae_Mod
  intro β hβ hβ0 t₁ t₂ ht₁ ht₁₂ ht₂
  obtain ⟨h1_int, h2_int, h3_int, h_eq⟩ := hbal hptop β hβ hβ0 t₁ t₂ ht₁ ht₁₂ ht₂
  have h3_ae : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ renormalizedTransportSpatialDiv Db q.1 q.2 *
      renormalizedTransportDefect β (wMod q.1 q.2)) =ᵐ[volume.restrict (Set.Ioc t₁ t₂ ×ˢ Set.univ)]
      fun q ↦ renormalizedTransportSpatialDiv Db q.1 q.2 *
        renormalizedTransportDefect β (w q.1 q.2) :=
    (ae_eq_spacetime_of_ae_eq hwMod.1 hw.1 (Filter.Eventually.mono
      (self_mem_ae_restrict measurableSet_Ioc) fun s hs ↦
        hEq s ⟨ht₁.trans hs.1.le, hs.2.trans ht₂⟩)).mono fun q hq ↦ by
      dsimp only [Function.uncurry] at hq ⊢; rw [hq]
  have h1 : (fun x ↦ β (wMod t₁ x)) =ᵐ[volume] fun x ↦ β (w t₁ x) :=
    (hEq t₁ ⟨ht₁, ht₁₂.trans ht₂⟩).fun_comp β
  have h2 : (fun x ↦ β (wMod t₂ x)) =ᵐ[volume] fun x ↦ β (w t₂ x) :=
    (hEq t₂ ⟨ht₁.trans ht₁₂, ht₂⟩).fun_comp β
  exact ⟨h1_int.congr h1, h2_int.congr h2, h3_int.congr_fun_ae h3_ae, by
    rw [← integral_congr_ae h1, ← integral_congr_ae h2, ← integral_congr_ae h3_ae, h_eq]⟩

/-- Conservation of the spatial $L^1$ norm on $[0, T]$ under renormalized linear transport. -/
theorem eLpNorm_one_eq_of_renormalizedTransportProperty (hT : 0 < T)
    (hb : DiPernaLionsIsSobolevField T p b Db) (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hprop : DiPernaLionsHasRenormalizedTransportProperty T 1 b Db)
    (hw : DiPernaLionsIsContWeakTransportSolution T 1 b w) :
    ∀ t ∈ Set.Icc 0 T, eLpNorm (w t) 1 volume = eLpNorm (w 0) 1 volume := by
  let div := renormalizedTransportSpatialDiv Db
  have hbal := satisfiesRenormBalance_of_hasRenormalizedTransportProperty hT le_rfl
    ENNReal.one_ne_top hprop hw
  obtain ⟨M', hM'0, hM'⟩ := hw.2.2.2.1
  have hmeas_div := measurable_renormalizedTransportSpatialDiv hb.2.1
  have hdiv_lt : ∫⁻ s in Set.Ioc 0 T, eLpNorm (div s) ⊤ volume < ⊤ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hdiv.2
  have hdiv_int := integrable_toReal_of_lintegral_ne_top
    (measurable_eLpNorm_top hmeas_div).aemeasurable hdiv_lt.ne
  have hmin_int : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}, Integrable v volume → 0 ≤ c →
      Integrable (fun x ↦ min |v x| c) volume := fun hv hc ↦
    hv.mono ((continuous_abs.min continuous_const).comp_aestronglyMeasurable
      hv.aestronglyMeasurable) (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hc), Real.norm_eq_abs]
        exact min_le_left _ _)
  intro t ht
  let β : ℕ → ℝ → ℝ := fun n s ↦ √(s ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) - ((n : ℝ) + 1)⁻¹
  have hη : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun _ ↦ by positivity
  have hbal_n := fun n ↦ hbal (β n) (isTransportRenormalizer_sqrt_approx (hη n)) (by
    dsimp [β]; rw [zero_pow (by decide), zero_add, Real.sqrt_sq (hη n).le, sub_self])
    0 t le_rfl ht.1 ht.2
  have ht_sub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
  have hae_fin : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), eLpNorm (div s) ⊤ volume ≠ ⊤ :=
    (ae_lt_top (measurable_eLpNorm_top hmeas_div)
      ((lintegral_mono_set ht_sub).trans_lt hdiv_lt).ne).mono fun _ hs ↦ hs.ne
  have hslice : ∀ (n : ℕ) {s : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable v volume →
      eLpNorm (div s) ⊤ volume ≠ ⊤ →
      ‖∫ x, div s x * renormalizedTransportDefect (β n) (v x)‖ ≤
        (eLpNorm (div s) ⊤ volume).toReal * ∫ x, min |v x| (((n : ℝ) + 1)⁻¹) := fun n s v hv hsf ↦
    (norm_integral_le_of_norm_le ((hmin_int hv (hη n).le).const_mul _)
      ((ae_abs_le_eLpNorm_top_toReal ((hmeas_div.comp measurable_prodMk_left).aestronglyMeasurable)
        hsf).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hx (abs_defect_sqrt_approx_le (hη n) (v x)) (abs_nonneg _)
          ENNReal.toReal_nonneg)).trans_eq (integral_const_mul _ _)
  have h_rhs : Filter.Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc 0 t,
      ∫ x, div s x * renormalizedTransportDefect (β n) (w s x)) Filter.atTop (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ ↦ (0 : ℝ)) (fun s ↦ (eLpNorm (div s) ⊤ volume).toReal * M')
      (fun n ↦ (by have hi := (hbal_n n).2.2.1; rw [IntegrableOn, volume_restrict_prod_univ] at hi
                   exact hi.integral_prod_left.aestronglyMeasurable))
      ((IntegrableOn.mono_set hdiv_int ht_sub).mul_const M') (fun n ↦ by
        filter_upwards [hae_fin, self_mem_ae_restrict measurableSet_Ioc] with s hsf hsm
        have hs_cc : s ∈ Set.Icc 0 T := ⟨hsm.1.le, hsm.2.trans ht.2⟩
        have hws := memLp_one_iff_integrable.mp (hw.2.2.1 s hs_cc)
        exact (hslice n hws hsf).trans (mul_le_mul_of_nonneg_left
          ((integral_mono (hmin_int hws (hη n).le) hws.norm fun _ ↦ min_le_left _ _).trans
            ((integral_abs_eq_eLpNorm_one_toReal (hw.2.2.1 s hs_cc)).trans_le
              ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM' s hs_cc)).trans_eq
                (ENNReal.toReal_ofReal hM'0)))) ENNReal.toReal_nonneg)) (by
        filter_upwards [hae_fin, self_mem_ae_restrict measurableSet_Ioc] with s hsf hsm
        have hws := memLp_one_iff_integrable.mp (hw.2.2.1 s ⟨hsm.1.le, hsm.2.trans ht.2⟩)
        have hmin0 : Filter.Tendsto (fun n : ℕ ↦ ∫ x, min |w s x| (((n : ℝ) + 1)⁻¹)) Filter.atTop
            (nhds 0) := by
          simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
            (f := fun _ ↦ (0 : ℝ)) (fun x ↦ |w s x|)
            (fun _ ↦ (continuous_abs.min continuous_const).comp_aestronglyMeasurable
              hws.aestronglyMeasurable) hws.norm (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
              rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (by positivity))]
              exact min_le_left _ _)
            (Filter.Eventually.of_forall fun _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
              tendsto_const_nhds tendsto_inv_add_one
              (fun _ ↦ le_min (abs_nonneg _) (by positivity)) (fun _ ↦ min_le_right _ _))
        have hlim : Filter.Tendsto (fun n : ℕ ↦ (eLpNorm (div s) ⊤ volume).toReal *
            ∫ x, min |w s x| (((n : ℝ) + 1)⁻¹)) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using hmin0.const_mul (eLpNorm (div s) ⊤ volume).toReal
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _) fun n ↦ hslice n hws hsf))
  have h_sub := tendsto_nhds_unique
    ((tendsto_integral_sqrt_approx (memLp_one_iff_integrable.mp (hw.2.2.1 t ht))).sub
      (tendsto_integral_sqrt_approx (memLp_one_iff_integrable.mp (hw.2.2.1 0 ⟨le_rfl, hT.le⟩))))
    (by
      have h_id : ∀ n, (∫ x, β n (w t x)) - (∫ x, β n (w 0 x)) = -∫ s in Set.Ioc 0 t,
          ∫ x, div s x * renormalizedTransportDefect (β n) (w s x) := fun n ↦ by
        have hi := (hbal_n n).2.2.1; rw [IntegrableOn, volume_restrict_prod_univ] at hi
        rw [(hbal_n n).2.2.2, volume_restrict_prod_univ, integral_prod _ hi]
      simpa only [← h_id, β, neg_zero] using h_rhs.neg)
  rw [integral_abs_eq_eLpNorm_one_toReal (hw.2.2.1 t ht),
    integral_abs_eq_eLpNorm_one_toReal (hw.2.2.1 0 ⟨le_rfl, hT.le⟩)] at h_sub
  exact (ENNReal.toReal_eq_toReal_iff' (hw.2.2.1 t ht).eLpNorm_lt_top.ne
    (hw.2.2.1 0 ⟨le_rfl, hT.le⟩).eLpNorm_lt_top.ne).mp (by linarith)

private lemma integral_renormalizer_le_gronwall (hp1 : 1 < p') (hptop : p' ≠ ⊤)
    (hb : DiPernaLionsIsSobolevField T p b Db) (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hw : DiPernaLionsIsContWeakTransportSolution T p' b w)
    (hbal : DiPernaLionsSatisfiesRenormBalance T p' Db w)
    {β : ℝ → ℝ} (hβ : DiPernaLionsIsTransportRenormalizer p' β) (hβ0 : β 0 = 0)
    (hβ_nn : ∀ s : ℝ, 0 ≤ β s) (hβ_le : ∀ s : ℝ, β s ≤ |s| ^ p'.toReal)
    (hβ_def : ∀ s : ℝ, renormalizedTransportDefect β s = (p'.toReal - 1) * β s) :
    ∀ t ∈ Set.Icc 0 T, (∫ x, β (w t x)) ≤
      (∫ x, β (w 0 x)) * Real.exp (∫ s in Set.Ioc 0 t,
        (p'.toReal - 1) * renormalizedTransportDivNegNorm Db s) := by
  have hq1 : 1 < p'.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hptop hp1
  obtain ⟨M', hM'0, hM'⟩ := hw.2.2.2.1
  let div := renormalizedTransportSpatialDiv Db
  let Y : ℝ → ℝ := fun s ↦ ∫ x, β (w s x)
  let α : ℝ → ℝ := fun s ↦ (p'.toReal - 1) * renormalizedTransportDivNegNorm Db s
  have hY_meas : AEStronglyMeasurable Y (volume.restrict (Set.Ioc 0 T)) :=
    ((hβ.1.continuous.measurable.comp hw.1).stronglyMeasurable).integral_prod_right'
      |>.aestronglyMeasurable
  have hY_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ Y s := fun _ _ ↦ integral_nonneg fun _ ↦ hβ_nn _
  have hβ_int : ∀ s ∈ Set.Icc 0 T, Integrable (fun x ↦ β (w s x)) volume := fun s hs ↦
    ((hw.2.2.1 s hs).integrable_norm_rpow (zero_lt_one.trans hp1).ne' hptop).mono'
      (hβ.1.continuous.comp_aestronglyMeasurable (hw.2.2.1 s hs).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hβ_nn _)]; exact hβ_le _)
  have hY_le_M : ∀ s ∈ Set.Icc 0 T, Y s ≤ M' ^ p'.toReal := fun s hs ↦
    (integral_mono (hβ_int s hs) ((hw.2.2.1 s hs).integrable_norm_rpow
      (zero_lt_one.trans hp1).ne' hptop) fun _ ↦ hβ_le _).trans
      ((integral_abs_rpow_eq_eLpNorm_toReal_rpow hp1.le hptop (hw.2.2.1 s hs)).trans_le
        (Real.rpow_le_rpow ENNReal.toReal_nonneg ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hM' s hs)).trans_eq (ENNReal.toReal_ofReal hM'0)) (zero_lt_one.trans hq1).le))
  have hα_int : IntegrableOn α (Set.Ioc 0 T) volume :=
    (integrableOn_renormalizedTransportDivNegNorm hb hdiv).const_mul (p'.toReal - 1)
  have hmul_T : IntegrableOn (fun r ↦ Y r * α r) (Set.Ioc 0 T) volume :=
    hα_int.bdd_mul (c := M' ^ p'.toReal) hY_meas ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun r hr ↦ (Real.norm_of_nonneg
        (hY_nn r ⟨hr.1.le, hr.2⟩)).trans_le (hY_le_M r ⟨hr.1.le, hr.2⟩)))
  have hmeas_neg := measurable_renormalizedTransportDivNeg hb.2.1
  have hae_fin : ∀ᵐ r ∂volume.restrict (Set.Ioc 0 T),
      eLpNorm (renormalizedTransportDivNeg Db r) ⊤ volume ≠ ⊤ :=
    (ae_lt_top (measurable_eLpNorm_top hmeas_neg)
      (lintegral_eLpNorm_divNeg_lt_top hb hdiv).ne).mono fun _ hr ↦ hr.ne
  refine integral_gronwall_le hY_meas hY_nn ⟨M' ^ p'.toReal, hY_le_M⟩
    (fun _ _ ↦ mul_nonneg (sub_nonneg.mpr hq1.le) ENNReal.toReal_nonneg) hα_int fun s hs ↦ ?_
  obtain ⟨_, _, hb_int, hb_eq⟩ := hbal β hβ hβ0 0 s le_rfl hs.1 hs.2
  rw [IntegrableOn, volume_restrict_prod_univ] at hb_int
  have h_bal_eq : Y s - Y 0 = ∫ r in Set.Ioc 0 s, ∫ x,
      -(div r x * renormalizedTransportDefect β (w r x)) := by
    rw [hb_eq, volume_restrict_prod_univ, integral_prod _ hb_int, ← integral_neg]
    simp_rw [integral_neg]; rfl
  have h_lhs_int : IntegrableOn (fun r ↦ ∫ x, -(div r x * renormalizedTransportDefect β (w r x)))
      (Set.Ioc 0 s) volume := hb_int.neg.integral_prod_left
  have h_mono := integral_mono_ae h_lhs_int ((hmul_T.mono_set
      (Set.Ioc_subset_Ioc_right hs.2)).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) hae_fin,
        self_mem_ae_restrict measurableSet_Ioc] with r hrf hrm
      have hr_cc : r ∈ Set.Icc 0 T := ⟨hrm.1.le, hrm.2.trans hs.2⟩
      by_cases hF : Integrable (fun x ↦ -(div r x * renormalizedTransportDefect β (w r x))) volume
      · refine (integral_mono_ae hF ((hβ_int r hr_cc).const_mul _) ?_).trans_eq
          (integral_const_mul _ _)
        filter_upwards [ae_abs_le_eLpNorm_top_toReal
          ((hmeas_neg.comp measurable_prodMk_left).aestronglyMeasurable) hrf] with x hx
        rw [hβ_def]; have h1 : -div r x ≤ renormalizedTransportDivNegNorm Db r :=
          ((le_max_left _ 0).trans (le_abs_self _)).trans hx
        dsimp only [α]; nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) (hβ_nn (w r x))]
      · rw [integral_undef hF]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ENNReal.toReal_nonneg) (hY_nn r hr_cc))
  dsimp only [Y, α] at h_bal_eq h_mono ⊢; linarith

/-- Grönwall $L^{p'}$ stability bound on $[0, T]$ under renormalized linear transport. -/
theorem eLpNorm_le_of_renormalizedTransportProperty (hT : 0 < T) (hp1 : 1 < p') (hptop : p' ≠ ⊤)
    (hb : DiPernaLionsIsSobolevField T p b Db) (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hprop : DiPernaLionsHasRenormalizedTransportProperty T p' b Db)
    (hw : DiPernaLionsIsContWeakTransportSolution T p' b w) :
    ∀ t ∈ Set.Icc 0 T, eLpNorm (w t) p' volume ≤
      ENNReal.ofReal (Real.exp (((p'.toReal - 1) / p'.toReal) *
        ∫ s in Set.Ioc 0 t, renormalizedTransportDivNegNorm Db s)) * eLpNorm (w 0) p' volume := by
  have hq1 : 1 < p'.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hptop hp1
  have hq : 0 < p'.toReal := zero_lt_one.trans hq1
  intro t ht
  have hYt := integral_renormalizer_le_gronwall hp1 hptop hb hdiv hw
    (satisfiesRenormBalance_of_hasRenormalizedTransportProperty hT hp1.le hptop hprop hw)
    (isTransportRenormalizer_abs_rpow hp1 hptop) (by simp [Real.zero_rpow hq.ne'])
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ ↦ le_rfl)
    (renormalizedTransportDefect_abs_rpow hq1) t ht
  rw [integral_abs_rpow_eq_eLpNorm_toReal_rpow hp1.le hptop (hw.2.2.1 t ht),
    integral_abs_rpow_eq_eLpNorm_toReal_rpow hp1.le hptop (hw.2.2.1 0 ⟨le_rfl, hT.le⟩)] at hYt
  have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hYt
    (inv_nonneg.mpr hq.le)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hq.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.exp_nonneg _),
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hq.ne', Real.rpow_one, ← Real.exp_mul,
    show (∫ s in Set.Ioc 0 t, (p'.toReal - 1) * renormalizedTransportDivNegNorm Db s) *
      (p'.toReal)⁻¹ = ((p'.toReal - 1) / p'.toReal) *
        ∫ s in Set.Ioc 0 t, renormalizedTransportDivNegNorm Db s by rw [integral_const_mul]; ring,
    mul_comm ((eLpNorm (w 0) p' volume).toReal)] at h_rpow
  rw [← ENNReal.ofReal_toReal (hw.2.2.1 t ht).eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_toReal (hw.2.2.1 0 ⟨le_rfl, hT.le⟩).eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h_rpow

/-- Nonnegativity preservation on $[0, T]$ for all finite $1 \le p' < \infty$. -/
theorem ae_nonneg_of_renormalizedTransportProperty (hT : 0 < T) (hp1 : 1 ≤ p') (hptop : p' ≠ ⊤)
    (hb : DiPernaLionsIsSobolevField T p b Db) (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hprop : DiPernaLionsHasRenormalizedTransportProperty T p' b Db)
    (hw : DiPernaLionsIsContWeakTransportSolution T p' b w) (h0 : ∀ᵐ x ∂volume, 0 ≤ w 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume, 0 ≤ w t x := by
  have hbal := satisfiesRenormBalance_of_hasRenormalizedTransportProperty hT hp1 hptop hprop hw
  intro t ht
  rcases hp1.eq_or_lt with rfl | hp_lt
  · have hl1 := eLpNorm_one_eq_of_renormalizedTransportProperty hT hb hdiv hprop hw t ht
    have hmass := (hbal id isTransportRenormalizer_id_one rfl 0 t le_rfl ht.1 ht.2).2.2.2
    simp [renormalizedTransportDefect_apply] at hmass
    have hwt : Integrable (w t) volume := memLp_one_iff_integrable.mp (hw.2.2.1 t ht)
    have hsub0 : ∫ x, (|w t x| - w t x) = 0 := by
      rw [integral_sub hwt.abs hwt, integral_abs_eq_eLpNorm_one_toReal (hw.2.2.1 t ht), hl1,
        ← integral_abs_eq_eLpNorm_one_toReal (hw.2.2.1 0 ⟨le_rfl, hT.le⟩),
        integral_congr_ae (h0.mono fun _ hx ↦ abs_of_nonneg hx)]; linarith
    exact ((integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sub_nonneg.mpr (le_abs_self _))
      (hwt.abs.sub hwt)).mp hsub0).mono fun _ hx ↦ abs_eq_self.mp (sub_eq_zero.mp hx)
  · have hq1 : 1 < p'.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hptop hp_lt
    have hβ0 : negPartRpow p'.toReal 0 = 0 := by
      simp [negPartRpow, Real.zero_rpow (zero_lt_one.trans hq1).ne']
    have h_gron := integral_renormalizer_le_gronwall hp_lt hptop hb hdiv hw hbal
      (isTransportRenormalizer_negPartRpow hp_lt hptop) hβ0 negPartRpow_nonneg
      negPartRpow_le_abs (renormalizedTransportDefect_negPartRpow hq1) t ht
    rw [integral_eq_zero_of_ae (f := fun x ↦ negPartRpow p'.toReal (w 0 x)) (h0.mono fun _ hx ↦ by
        rcases eq_or_lt_of_le hx with h0x | hpos; · simp [← h0x, hβ0]
        · simp [negPartRpow, not_le.mpr hpos]), zero_mul] at h_gron
    refine ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      negPartRpow_nonneg _) (hbal (negPartRpow p'.toReal)
        (isTransportRenormalizer_negPartRpow hp_lt hptop) hβ0 0 t le_rfl ht.1 ht.2).2.1).mp
      (le_antisymm h_gron (integral_nonneg fun _ ↦ negPartRpow_nonneg _))).mono fun x hx ↦ ?_
    by_contra! hneg; simp [negPartRpow, hneg.le] at hx
    linarith [Real.rpow_pos_of_pos (by linarith : 0 < -w t x) p'.toReal]

end StabilityHelpers

/-! ### Section 3: Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

section StandardAxiomsWitnesses

private lemma fderiv_spacetime_eq {d : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (q : ℝ × EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : fderiv ℝ φ q (c, w) =
      c * deriv (fun t ↦ φ (t, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 w := by
  have hd := (hφ.differentiable one_ne_zero q).hasFDerivAt
  have h1 : deriv (fun t ↦ φ (t, q.2)) q.1 = fderiv ℝ φ q (1, 0) :=
    (hd.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have h2 : fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 w = fderiv ℝ φ q (0, w) := by
    have hfx := hd.comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
    simpa [Function.comp_def] using congr_arg (fun L ↦ L w) hfx.fderiv
  rw [h1, h2, show (c, w) = c • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + (0, w) by simp,
    map_add, map_smul, smul_eq_mul]

private lemma fderiv_mul_test_integrable_and_zero {d : ℕ} {T : ℝ}
    {g φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun q ↦ fderiv ℝ (fun p ↦ g p * φ p) q v) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ, fderiv ℝ (fun p ↦ g p * φ p) q v = 0 := by
  have hcd := hg.mul (hφ.contDiff.of_le (by simp))
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨(((hcd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hφ.hasCompactSupport.mul_left.fderiv
      ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero)).integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
    have hev : (fun p ↦ g p * φ p) =ᶠ[nhds q] 0 := Filter.eventually_of_mem
      ((isClosed_tsupport _).isOpen_compl.mem_nhds
        fun hm ↦ hq (hφ.tsupport_subset (tsupport_mul_subset_right hm)))
      fun _ hy ↦ by by_contra hne; exact hy (subset_tsupport _ hne)
    simp [hev.fderiv_eq]]
  exact integral_fderiv_eq_zero_of_hasCompactSupport hcd hφ.hasCompactSupport.mul_left v

/-- **Base case 1 (Constant-velocity / stationary Sobolev fields, under standard Lean axioms)**:
every constant vector field $b(t, x) = v_0$ satisfies `DiPernaLionsIsSobolevField` with $Db = 0$. -/
theorem renormalizedTransport_isSobolevField_const {d : ℕ} {T : ℝ} (p : ℝ≥0∞)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsIsSobolevField T p (fun _ _ ↦ v₀) (fun _ _ ↦ 0) := by
  have hfin : (volume.restrict (Set.Ioo 0 T)) Set.univ < ⊤ := by simp
  refine ⟨measurable_const, measurable_const,
    continuous_const.locallyIntegrable.locallyIntegrableOn _,
    continuous_const.locallyIntegrable.locallyIntegrableOn _, fun K hK ↦ ?_, fun i j φ hφ ↦ ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
    exact ⟨by rw [lintegral_const]; exact ENNReal.mul_lt_top (memLp_const _).eLpNorm_lt_top hfin,
      by rw [lintegral_const]; exact ENNReal.mul_lt_top (memLp_const _).eLpNorm_lt_top hfin⟩
  · have hzero := (fderiv_mul_test_integrable_and_zero (g := fun _ ↦ v₀ i) contDiff_const hφ
      (0, EuclideanSpace.single j 1)).2
    have hpt : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun p ↦ v₀ i * φ p) q (0, EuclideanSpace.single j 1)) = fun q ↦
          v₀ i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1) := funext fun q ↦ by
      have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
      rw [fderiv_const_mul (hφ1.differentiable one_ne_zero q), smul_apply, smul_eq_mul,
        fderiv_spacetime_eq hφ1 q 0 (EuclideanSpace.single j 1), zero_mul, zero_add]
    simp only [zero_apply, PiLp.zero_apply, zero_mul, integral_zero, neg_zero]; rwa [← hpt]

/-- Every constant vector field $b(t, x) = v_0$ satisfies `DiPernaLionsHasLinearGrowthDiv`. -/
theorem renormalizedTransport_hasLinearGrowthDiv_const {d : ℕ} {T : ℝ}
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsHasLinearGrowthDiv T (fun _ _ ↦ v₀) (fun _ _ ↦ 0) := by
  have hfin : (volume.restrict (Set.Ioo 0 T)) Set.univ < ⊤ := by simp
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖v₀‖ / (1 + ‖x‖)) ⊤ volume :=
    memLp_top_of_bound (continuous_const.div (continuous_const.add continuous_norm)
      fun x ↦ (by positivity : 0 < 1 + ‖x‖).ne').aestronglyMeasurable ‖v₀‖
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity)),
          div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v₀, norm_nonneg x])
  refine ⟨⟨fun _ _ ↦ 0, fun _ x ↦ ‖v₀‖ / (1 + ‖x‖), measurable_const,
    (continuous_const.div (continuous_const.add continuous_snd.norm)
      fun q ↦ (by positivity : 0 < 1 + ‖q.2‖).ne').measurable,
    integrableOn_zero, by rw [lintegral_const]; exact ENNReal.mul_lt_top hmem.eLpNorm_lt_top hfin,
    Filter.Eventually.of_forall fun _ ↦ by simp⟩, by
    simp [show ∀ t : ℝ, renormalizedTransportSpatialDiv (d := d) (fun _ _ ↦ 0) t = 0 from
      fun _ ↦ funext fun _ ↦ by simp]⟩

/-- **Base case 2 (Zero initial data, under standard Lean axioms)**: the identically zero profile
solves the continuity equation for every velocity field $b$ and exponent $p'$. -/
theorem isContWeakTransportSolution_zero {d : ℕ} (T : ℝ) (p' : ℝ≥0∞)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsIsContWeakTransportSolution T p' b 0 :=
  ⟨show Measurable (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) from measurable_const,
    ⟨locallyIntegrableOn_zero, by simpa using (locallyIntegrableOn_zero : LocallyIntegrableOn
        (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d)))
        (Set.Ioo 0 T ×ˢ Set.univ) volume), fun φ _ ↦ by
      rw [show renormalizedTransportWeakIntegrand b 0 φ = 0 from funext fun _ ↦ by simp]
      exact ⟨integrableOn_zero, integral_zero _ _⟩⟩,
    fun _ _ ↦ MemLp.zero, ⟨0, le_rfl, fun _ _ ↦ by simp⟩,
    fun _ _ _ _ ↦ by simpa using tendsto_const_nhds⟩

/-- Traveling Gaussian $u(t, x) = \exp(-\lVert x - t v_0 \rVert^2 / 2)$ along velocity $v_0$. -/
noncomputable def renormalizedTransportTravelingGaussian {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - t • v₀‖ ^ 2 / 2)

/-- Pointwise evaluation of `renormalizedTransportTravelingGaussian`. -/
@[simp, grind =] lemma renormalizedTransportTravelingGaussian_apply {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportTravelingGaussian v₀ t x = Real.exp (-‖x - t • v₀‖ ^ 2 / 2) := rfl

private lemma contDiff_travelingGaussian {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (Function.uncurry (renormalizedTransportTravelingGaussian v₀)) :=
  Real.contDiff_exp.comp ((((contDiff_norm_sq ℝ).comp (contDiff_snd.sub
    (contDiff_fst.smul contDiff_const))).neg).div_const 2)

/-- **Base case 3 (Constant-velocity traveling Gaussian renormalization, in Lean with standard
axioms)**: for any
constant velocity $v_0 \in \mathbb{R}^d$ and any $C^1$ renormalizer $\beta$, the traveling Gaussian
solves $\partial_t \beta(u) + \mathrm{div}_x(v_0 \beta(u)) = 0$. -/
theorem renormalizedTransport_satisfiesRenormContinuity_travelingGaussian {d : ℕ} (T : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) :
    DiPernaLionsSatisfiesRenormContinuity T (fun _ _ ↦ v₀) (fun _ _ ↦ 0) β
      (renormalizedTransportTravelingGaussian v₀) := by
  intro φ hφ; have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ β (renormalizedTransportTravelingGaussian v₀ q.1 q.2)
  have hg : ContDiff ℝ 1 g := hβ.comp (contDiff_travelingGaussian v₀)
  have hpoint : renormalizedTransportContIntegrand (fun _ _ ↦ v₀) (fun _ _ ↦ 0) β
      (renormalizedTransportTravelingGaussian v₀) φ =
      fun q ↦ fderiv ℝ (fun p ↦ g p * φ p) q (1, v₀) := funext fun q ↦ by
    have hconst : (fun s : ℝ ↦ g (q.1 + s, q.2 + s • v₀)) = fun _ ↦ g q := funext fun s ↦ by
      simp only [g, renormalizedTransportTravelingGaussian_apply]; congr 3; rw [add_smul]; abel_nf
    have hdg : fderiv ℝ g q (1, v₀) = 0 := by
      have hd' : HasFDerivAt g (fderiv ℝ g q) (q.1 + 0, q.2 + (0 : ℝ) • v₀) := by
        simpa using (hg.differentiable one_ne_zero q).hasFDerivAt
      have hd0 : HasDerivAt (g ∘ fun s : ℝ ↦ (q.1 + s, q.2 + s • v₀)) 0 0 := by
        change HasDerivAt (fun s : ℝ ↦ g (q.1 + s, q.2 + s • v₀)) 0 0
        rw [hconst]; exact hasDerivAt_const 0 (g q)
      exact (hd'.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).const_add q.1).prodMk
        (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₀).const_add q.2))).unique hd0
    have hmul : fderiv ℝ (fun p ↦ g p * φ p) q (1, v₀) =
        g q * fderiv ℝ φ q (1, v₀) + φ q * fderiv ℝ g q (1, v₀) := by
      change fderiv ℝ (g * φ) q (1, v₀) = _
      rw [fderiv_mul (hg.differentiable one_ne_zero q) (hφ1.differentiable one_ne_zero q)]
      simp [smul_eq_mul]
    rw [hdg, mul_zero, add_zero, fderiv_spacetime_eq hφ1 q 1 v₀, one_mul] at hmul
    simp only [renormalizedTransportContIntegrand_apply, renormalizedTransportSpatialDiv_apply,
      zero_apply, PiLp.zero_apply, Finset.sum_const_zero, zero_mul, sub_zero, map_smul,
      smul_eq_mul]; simp only [g] at hmul; linarith
  rw [hpoint]; exact fderiv_mul_test_integrable_and_zero hg hφ (1, v₀)

/-- **Sharpness witness 1 (Renormalizer growth bound, under standard Lean axioms)**: $s \mapsto
s^2$ violates
`DiPernaLionsIsTransportRenormalizer` at $p' = 1$. -/
theorem exists_not_diPernaLionsIsTransportRenormalizer :
    ∃ β : ℝ → ℝ, ¬ DiPernaLionsIsTransportRenormalizer 1 β := by
  refine ⟨fun s ↦ s ^ 2, fun h ↦ ?_⟩; obtain ⟨C, _, hC⟩ := h.2 (by simp)
  have hb := (hC (C + 1)).1
  simp only [ENNReal.toReal_one, Real.rpow_one, abs_pow, abs_of_pos (by linarith : 0 < C + 1)] at hb
  nlinarith

/-- Sharpness witness for `DiPernaLionsIsDistributionalRenormalizer`: $s \mapsto s^2$ has
unbounded derivative and is excluded whenever $p' < \infty$. -/
theorem not_diPernaLionsIsDistributionalRenormalizer_sq {p' : ℝ≥0∞} (hptop : p' ≠ ⊤) :
    ¬ DiPernaLionsIsDistributionalRenormalizer p' (fun s : ℝ ↦ s ^ 2) := by
  intro h; obtain ⟨C, _, hC⟩ := h.2 hptop; have hd := hC (C + 1)
  rw [(hasDerivAt_pow 2 (C + 1)).deriv, show (2 : ℕ) * (C + 1) ^ (2 - 1) = 2 * (C + 1) by norm_num,
    abs_of_pos (by linarith)] at hd; linarith

/-- Traveling half-space indicator $u(t, x) = \mathbf{1}_{\{x_0 > t\}}$ along $e_0$ ($d \ge 1$). -/
noncomputable def renormalizedTransportTravelingHalfspace {d : ℕ} (hd : 1 ≤ d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Set.indicator {y : EuclideanSpace ℝ (Fin d) | 0 < y ⟨0, hd⟩} (fun _ ↦ (1 : ℝ))
    (x - t • EuclideanSpace.single ⟨0, hd⟩ 1)

/-- Pointwise evaluation of `renormalizedTransportTravelingHalfspace`. -/
@[simp, grind =] lemma renormalizedTransportTravelingHalfspace_apply {d : ℕ} (hd : 1 ≤ d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportTravelingHalfspace hd t x =
      Set.indicator {y : EuclideanSpace ℝ (Fin d) | 0 < y ⟨0, hd⟩} (fun _ ↦ (1 : ℝ))
        (x - t • EuclideanSpace.single ⟨0, hd⟩ 1) := rfl

private lemma measurable_travelingHalfspace {d : ℕ} (hd : 1 ≤ d) :
    Measurable (Function.uncurry (renormalizedTransportTravelingHalfspace hd)) :=
  (measurable_const.indicator (isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩)).measurableSet).comp
    (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable

/-- **Sharpness counterexample 2 (Boundary $p = 1, p' = \infty$ failure of $L^\infty_{\mathrm{loc}}$
continuity, under standard Lean axioms)**: no spacetime-a.e. modification of
`renormalizedTransportTravelingHalfspace`
belongs to $C([0, T]; L^\infty_{\mathrm{loc}}(\mathbb{R}^d))$. -/
theorem not_diPernaLionsIsContWeakTransportSolution_top_of_ae_eq_travelingHalfspace {d : ℕ}
    (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T) (uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      uMod t =ᵐ[volume] renormalizedTransportTravelingHalfspace hd t) :
    ¬ DiPernaLionsIsContWeakTransportSolution T ⊤
      (fun _ _ ↦ EuclideanSpace.single ⟨0, hd⟩ 1) uMod := by
  intro hsol
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let f := renormalizedTransportTravelingHalfspace hd
  obtain ⟨t₀, ht₀, ht₀_ae⟩ := exists_ae_eq_in_Ioo (lt_min hT zero_lt_one)
    (Set.Ioo_subset_Ioo_right (min_le_left T 1)) hae
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hsol.2.2.2.2 K (isCompact_closedBall 0 2) t₀ ⟨ht₀.1.le, ht₀.2.le.trans
      (min_le_left T 1)⟩).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))))
  obtain ⟨t₁, ht₁, ht₁_ae⟩ := exists_ae_eq_in_Ioo (c := min (min T 1) (t₀ + δ))
    (lt_min ht₀.2 (by linarith)) (fun _ hs ↦ ⟨ht₀.1.trans hs.1,
      hs.2.trans_le ((min_le_left _ _).trans (min_le_left T 1))⟩) hae
  have hlt : eLpNormEssSup (f t₁ - f t₀) (volume.restrict K) < 1 / 2 := by
    rw [← eLpNorm_exponent_top (f := f t₁ - f t₀) ((((measurable_travelingHalfspace hd).comp
        measurable_prodMk_left).sub ((measurable_travelingHalfspace hd).comp
        measurable_prodMk_left)).aestronglyMeasurable),
      ← eLpNorm_congr_ae (ae_restrict_of_ae (ht₁_ae.sub ht₀_ae))]
    exact hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁.1)]
                    linarith [ht₁.2.trans_le (min_le_right (min T 1) (t₀ + δ))])
      ⟨(ht₀.1.trans ht₁.1).le, ht₁.2.le.trans ((min_le_left _ _).trans (min_le_left T 1))⟩
  let xStar := (((t₀ + t₁) / 2) : ℝ) • v₀
  let B := Metric.ball xStar ((t₁ - t₀) / 2)
  have hB_sub_K : B ⊆ K := fun x hx ↦ by
    have hd' : ‖x - xStar‖ < (t₁ - t₀) / 2 := by simpa [B, dist_eq_norm] using hx
    have hc : ‖xStar‖ = (t₀ + t₁) / 2 := by rw [norm_smul, show ‖v₀‖ = 1 by simp [v₀],
      mul_one, Real.norm_of_nonneg (by linarith [ht₀.1, ht₁.1])]
    have hsum : ‖x‖ ≤ ‖x - xStar‖ + ‖xStar‖ := by simpa [xStar] using norm_add_le (x - xStar) xStar
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [ht₀.1, ht₁.1, ht₁.2.trans_le ((min_le_left _ _).trans (min_le_right T 1))]
  have hB0 : (volume.restrict K) B = 0 := measure_mono_null (fun x hx ↦ by
    have hcoord : |x ⟨0, hd⟩ - (t₀ + t₁) / 2| < (t₁ - t₀) / 2 := by
      simpa [xStar, v₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - xStar) ⟨0, hd⟩).trans_lt
        (by simpa [B, dist_eq_norm] using hx)
    have hlt1 : x - t₁ • v₀ ∉ {y : EuclideanSpace ℝ (Fin d) | 0 < y ⟨0, hd⟩} := by
      simp [v₀]; linarith [(abs_lt.mp hcoord).2]
    have hgt0 : x - t₀ • v₀ ∈ {y : EuclideanSpace ℝ (Fin d) | 0 < y ⟨0, hd⟩} := by
      simp [v₀]; linarith [(abs_lt.mp hcoord).1]
    change ¬ ‖f t₁ x - f t₀ x‖ₑ ≤ _
    simp only [f, renormalizedTransportTravelingHalfspace_apply,
      show EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) = v₀ from rfl,
      Set.indicator_of_notMem hlt1, Set.indicator_of_mem hgt0, zero_sub, eNorm_neg, eNorm_one,
      not_le]; exact hlt.trans_le (by norm_num)) (ae_iff.mp (eNorm_ae_le_eLpNormEssSup _ _))
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr hB_sub_K] at hB0
  exact (Metric.measure_ball_pos volume _ (by linarith [ht₁.1])).ne' hB0

end StandardAxiomsWitnesses

/-! ### Section 4: DiPerna–Lions Continuity-Transport Theorem and Corollaries -/

section DiPernaLionsContinuityTheorem

/-- **DiPerna–Lions $L^{p'}$ renormalized continuity-equation and linear transport theorem**
(DiPerna–Lions 1989, *Invent. Math.* 98, 511–547, Thm. II.1, Cor. II.2, Thm. III.1). -/
theorem diPernaLions_renormalized_continuity_transport {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} (hT : 0 < T) {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db) :
    DiPernaLionsHasRenormalizedTransportProperty T p' b Db ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, MemLp u₀ p' volume →
        ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
          DiPernaLionsIsLocContWeakSolution T p' b u ∧ u 0 =ᵐ[volume] u₀ := by
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hd)
  | succ _ =>
    have hprop : DiPernaLionsHasRenormalizedTransportProperty T p' b Db := fun u hm hbd hw ↦
      let ⟨hr, uM, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ContinuityTransportProof.continuity_transport_renorm_and_mod_assembly hT hpp' hb.1 hb.2.1
          hb.2.2.1 hb.2.2.2.1 (fun K hK ↦ (hb.2.2.2.2.1 K hK).1)
          (fun K hK ↦ (hb.2.2.2.2.1 K hK).2) hb.2.2.2.2.2 hdiv.1 hdiv.2 hm hbd hw.1 hw.2.1 hw.2.2
      ⟨fun β hβ ↦ hr β hβ.1 hβ.2, uM, ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩, h8,
        fun ht β hβ hβ0 t₁ t₂ h₁ h₁₂ h₂ ↦ h9 ht β hβ.1 hβ0 (hβ.2 ht) t₁ t₂ h₁ h₁₂ h₂⟩
    refine ⟨hprop, fun u₀ hu₀ ↦ ?_⟩
    obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ContinuityTransportProof.continuity_transport_cauchy_assembly hT hpp' hb.1 hb.2.1 hb.2.2.1
        hb.2.2.2.1 (fun K hK ↦ (hb.2.2.2.2.1 K hK).1) (fun K hK ↦ (hb.2.2.2.2.1 K hK).2)
        hb.2.2.2.2.2 hdiv.1 hdiv.2 hu₀ (DiPernaLionsIsContWeakTransportSolution T p' b)
        (fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ ↦ ⟨a1, ⟨a2, a3, a4⟩, a5, a6, a7⟩) fun hptop ↦ by
          have hp1 := holderConjugate_one_le hpp'
          rcases hp1.eq_or_lt with rfl | hp_lt
          · exact ⟨1, zero_le_one, fun _ _ hv₁ hv₂ t ht ↦ by
              simpa using (eLpNorm_one_eq_of_renormalizedTransportProperty hT hb hdiv hprop
                (hv₁.sub_sol le_rfl hv₂) t ht).le⟩
          · exact ⟨_, (Real.exp_pos _).le, fun _ _ hv₁ hv₂ ↦
              ContinuityTransportProof.continuity_transport_gronwall_uniform_le hp_lt hptop
                (fun _ ↦ ENNReal.toReal_nonneg)
                (integrableOn_renormalizedTransportDivNegNorm hb hdiv)
                (eLpNorm_le_of_renormalizedTransportProperty hT hp_lt hptop hb hdiv hprop
                  (hv₁.sub_sol hp1 hv₂))⟩
    exact ⟨u, ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩, h8⟩

variable {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
  {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Db : ℝ → EuclideanSpace ℝ (Fin d) →
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  {u u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Distributional renormalized continuity equation for every weak solution and distributional
renormalizer. -/
theorem continuityTransport_satisfiesRenormContinuity (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db) (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : DiPernaLionsSatisfiesWeakTransport T b u)
    {β : ℝ → ℝ} (hβ : DiPernaLionsIsDistributionalRenormalizer p' β) :
    DiPernaLionsSatisfiesRenormContinuity T b Db β u :=
  ((diPernaLions_renormalized_continuity_transport hd hT hpp' hb hdiv).1 u hu_meas hu_bdd
    hu_weak).1 β hβ

/-- Existence of a locally time-continuous modification agreeing with $u$ a.e. -/
theorem continuityTransport_exists_locContModification (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db) (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : DiPernaLionsSatisfiesWeakTransport T b u) :
    ∃ uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      DiPernaLionsIsLocContWeakSolution T p' b uMod ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume] u t) ∧
      Function.uncurry uMod =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)] Function.uncurry u :=
  let ⟨uMod, hloc, hae, _⟩ :=
    ((diPernaLions_renormalized_continuity_transport hd hT hpp' hb hdiv).1 u hu_meas hu_bdd
      hu_weak).2
  ⟨uMod, hloc, hae, ae_eq_spacetime_of_ae_eq hloc.1 hu_meas hae⟩

/-- Cauchy-problem existence of a locally time-continuous weak solution for $u_0 \in L^{p'}$. -/
theorem continuityTransport_exists_cauchySolution (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ p' volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      DiPernaLionsIsLocContWeakSolution T p' b u ∧ u 0 =ᵐ[volume] u₀ :=
  (diPernaLions_renormalized_continuity_transport hd hT hpp' hb hdiv).2 u₀ hu₀

/-- Integrated renormalized balance identity on $[t_1, t_2] \subseteq [0, T]$ ($1 < p \le \infty$).
-/
theorem continuityTransport_integrated_balance (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu : DiPernaLionsIsContWeakTransportSolution T p' b u)
    {β : ℝ → ℝ} (hβ : DiPernaLionsIsTransportRenormalizer p' β) (hβ0 : β 0 = 0)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    (∫ x, β (u t₂ x)) - (∫ x, β (u t₁ x)) =
      -∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
        renormalizedTransportSpatialDiv Db q.1 q.2 * renormalizedTransportDefect β (u q.1 q.2) :=
  (satisfiesRenormBalance_of_hasRenormalizedTransportProperty hT (holderConjugate_one_le hpp')
    (holderConjugate_ne_top_of_one_lt hpp' hp)
    (diPernaLions_renormalized_continuity_transport hd hT hpp' hb hdiv).1 hu
    β hβ hβ0 t₁ t₂ ht₁ ht₁₂ ht₂).2.2.2

/-- Negative-divergence Grönwall $L^{p'}$ stability for differences ($1 < p \le \infty$). -/
theorem continuityTransport_eLpNorm_sub_le (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu₁ : DiPernaLionsIsContWeakTransportSolution T p' b u₁)
    (hu₂ : DiPernaLionsIsContWeakTransportSolution T p' b u₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    eLpNorm (u₁ t - u₂ t) p' volume ≤
      ENNReal.ofReal (Real.exp (((p'.toReal - 1) / p'.toReal) *
        ∫ s in Set.Ioc 0 t, renormalizedTransportDivNegNorm Db s)) *
        eLpNorm (u₁ 0 - u₂ 0) p' volume := by
  have hp1 := holderConjugate_one_le hpp'
  have hprop := (diPernaLions_renormalized_continuity_transport hd hT hpp' hb hdiv).1
  rcases hp1.eq_or_lt with rfl | hp_lt
  · simpa [ENNReal.toReal_one] using
      (eLpNorm_one_eq_of_renormalizedTransportProperty hT hb hdiv hprop
        (hu₁.sub_sol le_rfl hu₂) t ht).le
  · exact eLpNorm_le_of_renormalizedTransportProperty hT hp_lt
      (holderConjugate_ne_top_of_one_lt hpp' hp) hb hdiv hprop (hu₁.sub_sol hp1 hu₂) t ht

/-- Single-solution negative-divergence Grönwall $L^{p'}$ a priori bound on $[0, T]$. -/
theorem continuityTransport_eLpNorm_le (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu : DiPernaLionsIsContWeakTransportSolution T p' b u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    eLpNorm (u t) p' volume ≤
      ENNReal.ofReal (Real.exp (((p'.toReal - 1) / p'.toReal) *
        ∫ s in Set.Ioc 0 t, renormalizedTransportDivNegNorm Db s)) * eLpNorm (u 0) p' volume := by
  simpa using continuityTransport_eLpNorm_sub_le hd hT hpp' hp hb hdiv hu
    (isContWeakTransportSolution_zero T p' b) ht

/-- Exact $L^1$-norm stability for differences when $p = \infty$ ($p' = 1$). -/
theorem continuityTransport_eLpNorm_one_sub_eq (hd : 1 ≤ d) (hT : 0 < T)
    (hb : DiPernaLionsIsSobolevField T ⊤ b Db) (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu₁ : DiPernaLionsIsContWeakTransportSolution T 1 b u₁)
    (hu₂ : DiPernaLionsIsContWeakTransportSolution T 1 b u₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    eLpNorm (u₁ t - u₂ t) 1 volume = eLpNorm (u₁ 0 - u₂ 0) 1 volume :=
  eLpNorm_one_eq_of_renormalizedTransportProperty hT hb hdiv
    (diPernaLions_renormalized_continuity_transport hd hT
      (ENNReal.holderConjugate_iff.mpr (by simp)) hb hdiv).1 (hu₁.sub_sol le_rfl hu₂) t ht

/-- Exact $L^1$-norm conservation $\lVert u(t) \rVert_{L^1} = \lVert u(0) \rVert_{L^1}$. -/
theorem continuityTransport_eLpNorm_one_eq (hd : 1 ≤ d) (hT : 0 < T)
    (hb : DiPernaLionsIsSobolevField T ⊤ b Db) (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu : DiPernaLionsIsContWeakTransportSolution T 1 b u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    eLpNorm (u t) 1 volume = eLpNorm (u 0) 1 volume := by
  simpa using continuityTransport_eLpNorm_one_sub_eq hd hT hb hdiv hu
    (isContWeakTransportSolution_zero T 1 b) ht

/-- Exact total mass conservation $\int u(t) = \int u(0)$ for $L^1$ solutions. -/
theorem continuityTransport_mass_conservation (hd : 1 ≤ d) (hT : 0 < T)
    (hb : DiPernaLionsIsSobolevField T ⊤ b Db) (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu : DiPernaLionsIsContWeakTransportSolution T 1 b u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ x, u t x = ∫ x, u 0 x := by
  have hbal := continuityTransport_integrated_balance hd hT (ENNReal.holderConjugate_iff.mpr
    (by simp)) ENNReal.one_lt_top hb hdiv hu isTransportRenormalizer_id_one rfl le_rfl ht.1 ht.2
  simp [renormalizedTransportDefect_apply] at hbal; linarith

/-- Non-expansive $L^{p'}$ stability when $\mathrm{div}_x b \ge 0$ a.e. -/
theorem continuityTransport_eLpNorm_sub_le_of_div_nonneg (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db) (hnn : ∀ᵐ q ∂volume.restrict
      (Set.Ioo 0 T ×ˢ Set.univ), 0 ≤ renormalizedTransportSpatialDiv Db q.1 q.2)
    (hu₁ : DiPernaLionsIsContWeakTransportSolution T p' b u₁)
    (hu₂ : DiPernaLionsIsContWeakTransportSolution T p' b u₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    eLpNorm (u₁ t - u₂ t) p' volume ≤ eLpNorm (u₁ 0 - u₂ 0) p' volume := by
  have hle := continuityTransport_eLpNorm_sub_le hd hT hpp' hp hb hdiv hu₁ hu₂ ht
  have hae_s : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), renormalizedTransportDivNegNorm Db s = 0 := by
    rw [volume_restrict_prod_univ d] at hnn
    refine ((Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
      (measurable_renormalizedTransportSpatialDiv hb.2.1))).mp hnn).mono fun s hs ↦ ?_
    have h0 : renormalizedTransportDivNeg Db s =ᵐ[volume] 0 := hs.mono fun _ hx ↦ by
      simp only [Function.uncurry] at hx
      simp only [renormalizedTransportDivNeg_apply, Pi.zero_apply]; exact max_eq_right (by linarith)
    simp [renormalizedTransportDivNegNorm_apply, eLpNorm_congr_ae h0]
  have hint0 : ∫ s in Set.Ioc 0 t, renormalizedTransportDivNegNorm Db s = 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact integral_eq_zero_of_ae
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) hae_s)
  rw [hint0, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hle; exact hle

/-- Exact $L^{p'}$-norm conservation for divergence-free velocity fields ($1 < p \le \infty$). -/
theorem continuityTransport_eLpNorm_sub_eq_of_div_zero (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db) (hzero : ∀ᵐ q ∂volume.restrict
      (Set.Ioo 0 T ×ˢ Set.univ), renormalizedTransportSpatialDiv Db q.1 q.2 = 0)
    (hu₁ : DiPernaLionsIsContWeakTransportSolution T p' b u₁)
    (hu₂ : DiPernaLionsIsContWeakTransportSolution T p' b u₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    eLpNorm (u₁ t - u₂ t) p' volume = eLpNorm (u₁ 0 - u₂ 0) p' volume := by
  have hp1 := holderConjugate_one_le hpp'; have hptop := holderConjugate_ne_top_of_one_lt hpp' hp
  have hw := hu₁.sub_sol hp1 hu₂; rcases hp1.eq_or_lt with rfl | hp_lt
  · exact eLpNorm_one_eq_of_renormalizedTransportProperty hT hb hdiv
      (diPernaLions_renormalized_continuity_transport hd hT hpp' hb hdiv).1 hw t ht
  · have hq : 0 < p'.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp_lt).ne' hptop
    have hbal := continuityTransport_integrated_balance hd hT hpp' hp hb hdiv hw
      (isTransportRenormalizer_abs_rpow hp_lt hptop) (by simp [Real.zero_rpow hq.ne'])
      le_rfl ht.1 ht.2
    have hsub : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
        (Set.Ioc 0 t ×ˢ Set.univ) ≤ volume.restrict (Set.Ioo 0 T ×ˢ Set.univ) := by
      rw [volume_restrict_prod_univ d, volume_restrict_prod_univ d,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.prod_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl
    have hrhs0 : ∫ q in Set.Ioc 0 t ×ˢ Set.univ, renormalizedTransportSpatialDiv Db q.1 q.2 *
        renormalizedTransportDefect (fun s ↦ |s| ^ p'.toReal) ((u₁ - u₂) q.1 q.2) = 0 :=
      integral_eq_zero_of_ae ((ae_iff.mpr (hsub.absolutelyContinuous (ae_iff.mp hzero))).mono
        fun _ hq ↦ by simp only [hq, zero_mul, Pi.zero_apply])
    rw [hrhs0, neg_zero, sub_eq_zero,
      integral_abs_rpow_eq_eLpNorm_toReal_rpow hp1 hptop (hw.2.2.1 t ht),
      integral_abs_rpow_eq_eLpNorm_toReal_rpow hp1 hptop (hw.2.2.1 0 ⟨le_rfl, hT.le⟩)] at hbal
    have h_eq := congr_arg (· ^ (p'.toReal)⁻¹) hbal
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
      mul_inv_cancel₀ hq.ne', Real.rpow_one, Real.rpow_one] at h_eq
    exact (ENNReal.toReal_eq_toReal_iff' (hw.2.2.1 t ht).eLpNorm_lt_top.ne
      (hw.2.2.1 0 ⟨le_rfl, hT.le⟩).eLpNorm_lt_top.ne).mp h_eq

/-- $L^{p'}$-uniqueness of continuous weak continuity-equation solutions on $[0, T]$. -/
theorem continuityTransport_ae_eq (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu₁ : DiPernaLionsIsContWeakTransportSolution T p' b u₁)
    (hu₂ : DiPernaLionsIsContWeakTransportSolution T p' b u₂)
    (h0 : u₁ 0 =ᵐ[volume] u₂ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : u₁ t =ᵐ[volume] u₂ t := by
  have hp0 : p' ≠ 0 := (zero_lt_one.trans_le (holderConjugate_one_le hpp')).ne'
  have hle := continuityTransport_eLpNorm_sub_le hd hT hpp' hp hb hdiv hu₁ hu₂ ht
  rw [(eLpNorm_eq_zero_iff (f := u₁ 0 - u₂ 0) hp0).mpr (h0.mono fun _ hx ↦ sub_eq_zero.mpr hx),
    mul_zero, nonpos_iff_eq_zero] at hle
  exact ((eLpNorm_eq_zero_iff hp0).mp hle).mono fun _ hx ↦ sub_eq_zero.mp hx

/-- Cauchy-problem well-posedness (existence and uniqueness) for $1 < p \le \infty$. -/
theorem continuityTransport_exists_unique_cauchySolution (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ p' volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      DiPernaLionsIsContWeakTransportSolution T p' b u ∧ u 0 =ᵐ[volume] u₀ ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, DiPernaLionsIsContWeakTransportSolution T p' b w →
        w 0 =ᵐ[volume] u₀ → ∀ t ∈ Set.Icc 0 T, w t =ᵐ[volume] u t := by
  obtain ⟨u, hloc, h0⟩ := continuityTransport_exists_cauchySolution hd hT hpp' hb hdiv hu₀
  have hu := hloc.toContWeak (holderConjugate_one_le hpp')
    (holderConjugate_ne_top_of_one_lt hpp' hp)
  exact ⟨u, hu, h0, fun w hw hw0 t ht ↦
    continuityTransport_ae_eq hd hT hpp' hp hb hdiv hw hu (hw0.trans h0.symm) ht⟩

/-- Nonnegativity preservation for time-continuous weak continuity-equation solutions. -/
theorem continuityTransport_ae_nonneg (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu : DiPernaLionsIsContWeakTransportSolution T p' b u)
    (h0 : ∀ᵐ x ∂volume, 0 ≤ u 0 x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ∀ᵐ x ∂volume, 0 ≤ u t x :=
  ae_nonneg_of_renormalizedTransportProperty hT (holderConjugate_one_le hpp')
    (holderConjugate_ne_top_of_one_lt hpp' hp) hb hdiv
    (diPernaLions_renormalized_continuity_transport hd hT hpp' hb hdiv).1 hu h0 t ht

/-- Comparison principle for time-continuous weak continuity-equation solutions. -/
theorem continuityTransport_comparison_ae_le (hd : 1 ≤ d) (hT : 0 < T)
    (hpp' : p.HolderConjugate p') (hp : 1 < p) (hb : DiPernaLionsIsSobolevField T p b Db)
    (hdiv : DiPernaLionsHasLinearGrowthDiv T b Db)
    (hu₁ : DiPernaLionsIsContWeakTransportSolution T p' b u₁)
    (hu₂ : DiPernaLionsIsContWeakTransportSolution T p' b u₂)
    (hle : ∀ᵐ x ∂volume, u₁ 0 x ≤ u₂ 0 x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∀ᵐ x ∂volume, u₁ t x ≤ u₂ t x :=
  (continuityTransport_ae_nonneg hd hT hpp' hp hb hdiv
    (hu₂.sub_sol (holderConjugate_one_le hpp') hu₁)
    (hle.mono fun _ hx ↦ sub_nonneg.mpr hx) ht).mono fun _ h ↦ sub_nonneg.mp h

end DiPernaLionsContinuityTheorem

end MeasureTheory

