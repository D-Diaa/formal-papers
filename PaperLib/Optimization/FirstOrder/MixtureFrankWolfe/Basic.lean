/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Mixture Geometry, Gateaux Mixture Derivatives, and G-Smoothness

Foundational infrastructure for norm-free Gateaux directional differentiation and
Frank–Wolfe optimization over convex mixture spaces and Wasserstein ambiguity sets:

1. **Concrete mixtures**: linear vector-space mixtures `PaperLib.Optimization.lineMix` and convex
   mixtures of measures `PaperLib.Optimization.measureMix`, with endpoint identities, re-mixing
   associativity, probability-measure and support preservation, Bochner integral linearity
   (`integral_measureMix`), and closure of `ChanceConstrained.wassersteinAmbiguityBall` and
   `ChanceConstrained.empiricalWassersteinBall` under `measureMix` for positive Wasserstein order
   `ENNReal.ofReal m` (`0 < m`).
2. **Mixture convexity and concavity**: `PaperLib.Optimization.IsConvexMixOn` and
   `PaperLib.Optimization.IsConcaveOnMix`, bridging to `Convex ℝ` and `ConcaveOn ℝ` on `lineMix`
   and providing `IsConvexMixOn` instances for Wasserstein ambiguity balls.
3. **Gateaux mixture directional derivatives**: `PaperLib.Optimization.HasMixtureDerivAt` and its
   limit value `PaperLib.Optimization.mixtureDeriv`, with uniqueness, algebraic closure rules,
   positive homogeneity along mixture rays (`HasMixtureDerivAt.mix_right`,
   `mixtureDeriv_mix_right`), concave linear upper bounds (`sub_le_of_isConcaveOnMix`), and
   first-order optimality certificates (`isMaxOn_of_mixtureDeriv_nonpos`).
4. **Norm-free `G`-smoothness and regular risk bounds**: `PaperLib.Optimization.HasGSmoothOn`,
   regular chain rule (`hasMixtureDerivAt_comp_hasFDerivAt`), expectation-diameter smoothness
   theorem (`hasGSmoothOn_of_regular_normed`), and Bochner-expectation specializations
   (`hasMixtureDerivAt_regular_integral`, `hasGSmoothOn_regular_integral`).
5. **Concrete `G`-smoothness and non-smoothness examples**: `hasGSmoothOn_neg_half_sq_real`
   (`1`-`G`-smoothness of `x ↦ -(x ^ 2) / 2` on `[0, 1]`) and `not_hasGSmoothOn_abs_real`
   (failure of `G`-smoothness for `x ↦ -|x|` on `[-1, 1]` for every `C`).

## Main definitions

- `PaperLib.Optimization.lineMix`, `PaperLib.Optimization.measureMix`,
  `PaperLib.Optimization.IsConvexMixOn`, `PaperLib.Optimization.IsConcaveOnMix`,
  `PaperLib.Optimization.HasMixtureDerivAt`, `PaperLib.Optimization.mixtureDeriv`,
  `PaperLib.Optimization.HasGSmoothOn`.

## Main results

- `PaperLib.Optimization.lineMix_def`, `PaperLib.Optimization.lineMix_apply`,
  `PaperLib.Optimization.lineMix_zero`, `PaperLib.Optimization.lineMix_one`,
  `PaperLib.Optimization.lineMix_self`, `PaperLib.Optimization.lineMix_assoc`,
  `PaperLib.Optimization.lineMix_mem`.
- `PaperLib.Optimization.measureMix_def`, `PaperLib.Optimization.measureMix_apply`,
  `PaperLib.Optimization.measureMix_zero`, `PaperLib.Optimization.measureMix_one`,
  `PaperLib.Optimization.measureMix_self`, `PaperLib.Optimization.measureMix_assoc`,
  `PaperLib.Optimization.isProbabilityMeasure_measureMix`,
  `PaperLib.Optimization.measureMix_null_compl`, `PaperLib.Optimization.integrable_measureMix`,
  `PaperLib.Optimization.integral_measureMix`,
  `PaperLib.Optimization.wassersteinAmbiguityBall_measureMix_mem`,
  `PaperLib.Optimization.empiricalWassersteinBall_measureMix_mem`.
- `PaperLib.Optimization.IsConvexMixOn.mix_mem`,
  `PaperLib.Optimization.IsConvexMixOn.mix_assoc`, `PaperLib.Optimization.IsConvexMixOn.mix_self`,
  `PaperLib.Optimization.IsConvexMixOn.mix_zero`, `PaperLib.Optimization.IsConvexMixOn.mix_one`,
  `PaperLib.Optimization.isConvexMixOn_lineMix_of_convex`,
  `PaperLib.Optimization.isConvexMixOn_measureMix_wassersteinAmbiguityBall`,
  `PaperLib.Optimization.isConvexMixOn_measureMix_empiricalWassersteinBall`,
  `PaperLib.Optimization.isConcaveOnMix_lineMix_iff_concaveOn`.
- `PaperLib.Optimization.HasMixtureDerivAt.unique`,
  `PaperLib.Optimization.HasMixtureDerivAt.mixtureDeriv_eq`,
  `PaperLib.Optimization.hasMixtureDerivAt_self`, `PaperLib.Optimization.mixtureDeriv_self`,
  `PaperLib.Optimization.HasMixtureDerivAt.add`, `PaperLib.Optimization.HasMixtureDerivAt.neg`,
  `PaperLib.Optimization.HasMixtureDerivAt.sub`,
  `PaperLib.Optimization.HasMixtureDerivAt.const_mul`,
  `PaperLib.Optimization.HasMixtureDerivAt.const_add`,
  `PaperLib.Optimization.HasMixtureDerivAt.congr_of_eventuallyEq`,
  `PaperLib.Optimization.mixtureDeriv_add`, `PaperLib.Optimization.mixtureDeriv_neg`,
  `PaperLib.Optimization.mixtureDeriv_sub`, `PaperLib.Optimization.mixtureDeriv_const_mul`,
  `PaperLib.Optimization.HasMixtureDerivAt.mix_right`,
  `PaperLib.Optimization.mixtureDeriv_mix_right`,
  `PaperLib.Optimization.sub_le_of_isConcaveOnMix`,
  `PaperLib.Optimization.sub_le_mixtureDeriv_of_isConcaveOnMix`,
  `PaperLib.Optimization.isMaxOn_of_mixtureDeriv_nonpos`,
  `PaperLib.Optimization.isMaxOn_of_isMaxOn_mixtureDeriv`.
- `PaperLib.Optimization.HasGSmoothOn.nonneg`,
  `PaperLib.Optimization.HasGSmoothOn.hasMixtureDerivAt`,
  `PaperLib.Optimization.HasGSmoothOn.mono`,
  `PaperLib.Optimization.HasGSmoothOn.mono_set`, `PaperLib.Optimization.HasGSmoothOn.spec`,
  `PaperLib.Optimization.hasMixtureDerivAt_comp_hasFDerivAt`,
  `PaperLib.Optimization.mixtureDeriv_comp_hasFDerivAt`,
  `PaperLib.Optimization.hasGSmoothOn_of_regular_normed`,
  `PaperLib.Optimization.hasMixtureDerivAt_regular_integral`,
  `PaperLib.Optimization.mixtureDeriv_regular_integral`,
  `PaperLib.Optimization.hasGSmoothOn_regular_integral`.
- `PaperLib.Optimization.hasGSmoothOn_neg_half_sq_real`,
  `PaperLib.Optimization.not_hasGSmoothOn_abs_real`.

## References

- Marguerite Frank and Philip Wolfe, *An algorithm for quadratic programming*, Naval Research
  Logistics Quarterly (1956), DOI `10.1002/nav.3800030109`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press
  (2004), DOI `10.1017/cbo9780511804441`.
- Patrick Billingsley, *Convergence of Probability Measures*, John Wiley & Sons, New York (1999),
  DOI `10.1002/9780470316962`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.Optimization

/-! ### Concrete mixtures -/

section Mixtures

section LineMix

variable {M : Type*} [AddCommMonoid M] [Module ℝ M]

/-- Convex line mixture `(1 - t) • P + t • Q` in a real module. -/
@[expose]
def lineMix (P Q : M) (t : ℝ) : M :=
  (1 - t) • P + t • Q

/-- Definitional unfolding of `lineMix`. -/
theorem lineMix_def (P Q : M) : lineMix P Q = fun t ↦ (1 - t) • P + t • Q := rfl

/-- Pointwise evaluation of `lineMix`. -/
@[grind =]
theorem lineMix_apply (P Q : M) (t : ℝ) : lineMix P Q t = (1 - t) • P + t • Q := rfl

/-- Evaluating `lineMix P Q` at `0` recovers `P`. -/
@[simp, grind =]
theorem lineMix_zero (P Q : M) : lineMix P Q 0 = P := by
  simp [lineMix_apply]

/-- Evaluating `lineMix P Q` at `1` recovers `Q`. -/
@[simp, grind =]
theorem lineMix_one (P Q : M) : lineMix P Q 1 = Q := by
  simp [lineMix_apply]

/-- Mixing `P` with itself leaves `P` unchanged. -/
@[simp, grind =]
theorem lineMix_self (P : M) (t : ℝ) : lineMix P P t = P := by
  rw [lineMix_apply, ← add_smul, sub_add_cancel, one_smul]

/-- Re-mixing `P` with `lineMix P Q γ` at weight `ε` equals `lineMix P Q (γ * ε)`. -/
theorem lineMix_assoc (P Q : M) (γ ε : ℝ) :
    lineMix P (lineMix P Q γ) ε = lineMix P Q (γ * ε) := by
  rw [lineMix_apply, lineMix_apply, lineMix_apply, smul_add, smul_smul, smul_smul,
    ← add_assoc, ← add_smul]
  congr 2 <;> ring

/-- Convexity of `amb` implies closure under `lineMix` for weights in `[0, 1]`. -/
theorem lineMix_mem {amb : Set M} (hamb : Convex ℝ amb) {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : lineMix P Q t ∈ amb :=
  hamb hP hQ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end LineMix

section MeasureMix

private lemma ennreal_ofReal_one_sub_add_ofReal {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Convex mixture `ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q` of two measures. -/
@[expose]
def measureMix {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ) (t : ℝ) : Measure Ξ :=
  ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q

/-- Definitional unfolding of `measureMix`. -/
theorem measureMix_def {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ) (t : ℝ) :
    measureMix P Q t = ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q := rfl

/-- Setwise evaluation of `measureMix`. -/
@[simp, grind =]
theorem measureMix_apply {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ) (t : ℝ) (s : Set Ξ) :
    measureMix P Q t s = ENNReal.ofReal (1 - t) * P s + ENNReal.ofReal t * Q s := by
  simp [measureMix_def]

/-- Evaluating `measureMix P Q` at `0` recovers `P`. -/
@[simp, grind =]
theorem measureMix_zero {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ) :
    measureMix P Q 0 = P := by
  simp [measureMix_def]

/-- Evaluating `measureMix P Q` at `1` recovers `Q`. -/
@[simp, grind =]
theorem measureMix_one {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ) :
    measureMix P Q 1 = Q := by
  simp [measureMix_def]

/-- Mixing a measure `P` with itself at weight `t ∈ [0, 1]` leaves `P` unchanged. -/
theorem measureMix_self {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : measureMix P P t = P := by
  rw [measureMix_def, ← add_smul, ennreal_ofReal_one_sub_add_ofReal ht, one_smul]

/-- Re-mixing `P` with `measureMix P Q γ` at weight `ε` for `γ, ε ∈ [0, 1]` equals
`measureMix P Q (γ * ε)`. -/
theorem measureMix_assoc {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ) {γ ε : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    measureMix P (measureMix P Q γ) ε = measureMix P Q (γ * ε) := by
  rw [measureMix_def, measureMix_def, measureMix_def, smul_add, smul_smul, smul_smul,
    ← add_assoc, ← add_smul, ← ENNReal.ofReal_mul hε.1, ← ENNReal.ofReal_mul hε.1,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) (mul_nonneg hε.1 (sub_nonneg.mpr hγ.2)),
    show (1 - ε) + ε * (1 - γ) = 1 - γ * ε by ring, mul_comm ε γ]

/-- Convex mixtures with weights `t ∈ [0, 1]` preserve `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_measureMix {Ξ : Type*} [MeasurableSpace Ξ] (P Q : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (measureMix P Q t) :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (ennreal_ofReal_one_sub_add_ofReal ht) P Q

/-- If `P` and `Q` vanish on `Sᶜ`, so does `measureMix P Q t`. -/
theorem measureMix_null_compl {Ξ : Type*} [MeasurableSpace Ξ] {P Q : Measure Ξ} {S : Set Ξ}
    (hP : P Sᶜ = 0) (hQ : Q Sᶜ = 0) (t : ℝ) : measureMix P Q t Sᶜ = 0 := by
  simp [measureMix_apply, hP, hQ]

/-- Bochner integrability is preserved under `measureMix`. -/
theorem integrable_measureMix {Ξ F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup F] {L : Ξ → F} {P Q : Measure Ξ}
    (hP : Integrable L P) (hQ : Integrable L Q) (t : ℝ) :
    Integrable L (measureMix P Q t) :=
  (hP.smul_measure ENNReal.ofReal_ne_top).add_measure (hQ.smul_measure ENNReal.ofReal_ne_top)

/-- Bochner expectation is affine along `measureMix` for `t ∈ [0, 1]`. -/
theorem integral_measureMix {Ξ F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Ξ → F} {P Q : Measure Ξ}
    (hP : Integrable L P) (hQ : Integrable L Q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ξ, L ξ ∂(measureMix P Q t) = (1 - t) • ∫ ξ, L ξ ∂P + t • ∫ ξ, L ξ ∂Q := by
  rw [measureMix_def, integral_add_measure
    (hP.smul_measure ENNReal.ofReal_ne_top) (hQ.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1]

/-- For positive Wasserstein order `0 < m`, `ChanceConstrained.wassersteinAmbiguityBall` of
order `ENNReal.ofReal m` is closed under `measureMix` for weights in `[0, 1]`. -/
theorem wassersteinAmbiguityBall_measureMix_mem {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] {m : ℝ}
    (hm : 0 < m) {S : Set Ξ} {μ₀ : Measure Ξ} {ρ : ℝ} {P Q : Measure Ξ}
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal m) S μ₀ ρ)
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal m) S μ₀ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    measureMix P Q t ∈ ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal m) S μ₀ ρ := by
  rw [ChanceConstrained.mem_wassersteinAmbiguityBall_iff] at hP hQ ⊢
  rcases hP with ⟨hPprob, hPS, hPW⟩
  rcases hQ with ⟨hQprob, hQS, hQW⟩
  refine ⟨isProbabilityMeasure_measureMix P Q ht, measureMix_null_compl hPS hQS t, ?_⟩
  have hm_pos : 0 < (ENNReal.ofReal m).toReal := by
    rw [ENNReal.toReal_ofReal hm.le]
    exact hm
  have hsum : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 :=
    ennreal_ofReal_one_sub_add_ofReal ht
  have hleP : TauCeti.wassersteinEDist (ENNReal.ofReal m) μ₀ P ^ (ENNReal.ofReal m).toReal ≤
      ENNReal.ofReal ρ ^ (ENNReal.ofReal m).toReal := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact ENNReal.rpow_le_rpow hPW hm_pos.le
  have hleQ : TauCeti.wassersteinEDist (ENNReal.ofReal m) μ₀ Q ^ (ENNReal.ofReal m).toReal ≤
      ENNReal.ofReal ρ ^ (ENNReal.ofReal m).toReal := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact ENNReal.rpow_le_rpow hQW hm_pos.le
  refine (ENNReal.rpow_le_rpow_iff hm_pos).mp ?_
  rw [TauCeti.wassersteinEDist_comm measurable_edist, measureMix_def]
  calc
    TauCeti.wassersteinEDist (ENNReal.ofReal m) μ₀
        (ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q) ^ (ENNReal.ofReal m).toReal
        ≤ ENNReal.ofReal (1 - t) *
            TauCeti.wassersteinEDist (ENNReal.ofReal m) μ₀ P ^ (ENNReal.ofReal m).toReal +
          ENNReal.ofReal t *
            TauCeti.wassersteinEDist (ENNReal.ofReal m) μ₀ Q ^ (ENNReal.ofReal m).toReal :=
          TauCeti.wassersteinEDist_smul_add_smul_rpow_le measurable_edist hsum μ₀ P Q
    _ ≤ ENNReal.ofReal (1 - t) * ENNReal.ofReal ρ ^ (ENNReal.ofReal m).toReal +
          ENNReal.ofReal t * ENNReal.ofReal ρ ^ (ENNReal.ofReal m).toReal := by gcongr
    _ = (ENNReal.ofReal (1 - t) + ENNReal.ofReal t) *
          ENNReal.ofReal ρ ^ (ENNReal.ofReal m).toReal := by ring
    _ = ENNReal.ofReal ρ ^ (ENNReal.ofReal m).toReal := by rw [hsum, one_mul]

/-- For positive Wasserstein order `0 < m`, `ChanceConstrained.empiricalWassersteinBall` of
order `ENNReal.ofReal m` is closed under `measureMix` for weights in `[0, 1]`. -/
theorem empiricalWassersteinBall_measureMix_mem {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] {n : ℕ} {m : ℝ}
    (hm : 0 < m) {S : Set Ξ} {ξ : Fin n → Ξ} {ρ : ℝ} {P Q : Measure Ξ}
    (hP : P ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ)
    (hQ : Q ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    measureMix P Q t ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ :=
  wassersteinAmbiguityBall_measureMix_mem hm hP hQ ht

end MeasureMix

end Mixtures

/-! ### Abstract convex mixture structures and concave functions -/

section ConvexMix

/-- Abstract convex-mixture structure on `amb ⊆ M`: `amb` is closed under `mix · · t` for
`t ∈ [0, 1]`, re-mixing satisfies `mix P (mix P Q γ) ε = mix P Q (γ * ε)`, `mix P P t = P`, and
endpoint mixtures return `P` and `Q`. -/
@[expose]
def IsConvexMixOn {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) : Prop :=
  (∀ P ∈ amb, ∀ Q ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1, mix P Q t ∈ amb) ∧
    (∀ P ∈ amb, ∀ Q ∈ amb, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      mix P (mix P Q γ) ε = mix P Q (γ * ε)) ∧
    (∀ P ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1, mix P P t = P) ∧
    (∀ P ∈ amb, ∀ Q ∈ amb, mix P Q 0 = P ∧ mix P Q 1 = Q)

/-- Definitional unfolding of `IsConvexMixOn`. -/
theorem isConvexMixOn_def {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) :
    IsConvexMixOn mix amb =
      ((∀ P ∈ amb, ∀ Q ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1, mix P Q t ∈ amb) ∧
        (∀ P ∈ amb, ∀ Q ∈ amb, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
          mix P (mix P Q γ) ε = mix P Q (γ * ε)) ∧
        (∀ P ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1, mix P P t = P) ∧
        (∀ P ∈ amb, ∀ Q ∈ amb, mix P Q 0 = P ∧ mix P Q 1 = Q)) := rfl

/-- Equivalence characterization of `IsConvexMixOn`. -/
@[grind =]
theorem isConvexMixOn_iff {M : Type*} {mix : M → M → ℝ → M} {amb : Set M} :
    IsConvexMixOn mix amb ↔
      (∀ P ∈ amb, ∀ Q ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1, mix P Q t ∈ amb) ∧
        (∀ P ∈ amb, ∀ Q ∈ amb, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
          mix P (mix P Q γ) ε = mix P Q (γ * ε)) ∧
        (∀ P ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1, mix P P t = P) ∧
        (∀ P ∈ amb, ∀ Q ∈ amb, mix P Q 0 = P ∧ mix P Q 1 = Q) := Iff.rfl

namespace IsConvexMixOn

variable {M : Type*} {mix : M → M → ℝ → M} {amb : Set M}

/-- Closure of `amb` under `mix` for weights in `[0, 1]`. -/
theorem mix_mem (h : IsConvexMixOn mix amb) {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : mix P Q t ∈ amb :=
  h.1 P hP Q hQ t ht

/-- Re-mixing associativity on `amb` for weights in `[0, 1]`. -/
theorem mix_assoc (h : IsConvexMixOn mix amb) {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb)
    {γ ε : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    mix P (mix P Q γ) ε = mix P Q (γ * ε) :=
  h.2.1 P hP Q hQ γ hγ ε hε

/-- Idempotence of self-mixtures on `amb` for weights in `[0, 1]`. -/
theorem mix_self (h : IsConvexMixOn mix amb) {P : M} (hP : P ∈ amb)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : mix P P t = P :=
  h.2.2.1 P hP t ht

/-- Left endpoint identity `mix P Q 0 = P` on `amb`. -/
theorem mix_zero (h : IsConvexMixOn mix amb) {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb) :
    mix P Q 0 = P :=
  (h.2.2.2 P hP Q hQ).1

/-- Right endpoint identity `mix P Q 1 = Q` on `amb`. -/
theorem mix_one (h : IsConvexMixOn mix amb) {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb) :
    mix P Q 1 = Q :=
  (h.2.2.2 P hP Q hQ).2

end IsConvexMixOn

/-- Any `ℝ`-convex subset `amb` of a real module carries `IsConvexMixOn lineMix amb`. -/
theorem isConvexMixOn_lineMix_of_convex {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {amb : Set M} (hamb : Convex ℝ amb) : IsConvexMixOn lineMix amb := by
  refine ⟨fun P hP Q hQ t ht ↦ lineMix_mem hamb hP hQ ht, ?_, ?_, ?_⟩
  · intro P _ Q _ γ _ ε _
    exact lineMix_assoc P Q γ ε
  · intro P _ t _
    exact lineMix_self P t
  · intro P _ Q _
    exact ⟨lineMix_zero P Q, lineMix_one P Q⟩

/-- For positive Wasserstein order `0 < m`, `ChanceConstrained.wassersteinAmbiguityBall` carries
`IsConvexMixOn measureMix`. -/
theorem isConvexMixOn_measureMix_wassersteinAmbiguityBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] {m : ℝ}
    (hm : 0 < m) (S : Set Ξ) (μ₀ : Measure Ξ) (ρ : ℝ) :
    IsConvexMixOn measureMix
      (ChanceConstrained.wassersteinAmbiguityBall (ENNReal.ofReal m) S μ₀ ρ) := by
  refine ⟨fun _ hP _ hQ _ ht ↦ wassersteinAmbiguityBall_measureMix_mem hm hP hQ ht, ?_, ?_, ?_⟩
  · intro P _ Q _ γ hγ ε hε
    exact measureMix_assoc P Q hγ hε
  · intro P _ t ht
    exact measureMix_self P ht
  · intro P _ Q _
    exact ⟨measureMix_zero P Q, measureMix_one P Q⟩

/-- For positive Wasserstein order `0 < m`, `ChanceConstrained.empiricalWassersteinBall` carries
`IsConvexMixOn measureMix`. -/
theorem isConvexMixOn_measureMix_empiricalWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] {n : ℕ} {m : ℝ}
    (hm : 0 < m) (S : Set Ξ) (ξ : Fin n → Ξ) (ρ : ℝ) :
    IsConvexMixOn measureMix
      (ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal m) S ξ ρ) :=
  isConvexMixOn_measureMix_wassersteinAmbiguityBall hm S _ ρ

/-- Concavity of `R : M → ℝ` along `mix` on `amb`:
`(1 - t) * R P + t * R Q ≤ R (mix P Q t)` for all `P, Q ∈ amb` and `t ∈ [0, 1]`. -/
@[expose]
def IsConcaveOnMix {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) (R : M → ℝ) : Prop :=
  ∀ P ∈ amb, ∀ Q ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * R P + t * R Q ≤ R (mix P Q t)

/-- Definitional unfolding of `IsConcaveOnMix`. -/
theorem isConcaveOnMix_def {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) (R : M → ℝ) :
    IsConcaveOnMix mix amb R =
      (∀ P ∈ amb, ∀ Q ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * R P + t * R Q ≤ R (mix P Q t)) := rfl

/-- Equivalence characterization of `IsConcaveOnMix`. -/
@[grind =]
theorem isConcaveOnMix_iff {M : Type*} {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ} :
    IsConcaveOnMix mix amb R ↔
      ∀ P ∈ amb, ∀ Q ∈ amb, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * R P + t * R Q ≤ R (mix P Q t) := Iff.rfl

/-- On an `ℝ`-convex set `amb`, `IsConcaveOnMix lineMix amb R` is equivalent to
`ConcaveOn ℝ amb R`. -/
theorem isConcaveOnMix_lineMix_iff_concaveOn {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {amb : Set M} (hamb : Convex ℝ amb) {R : M → ℝ} :
    IsConcaveOnMix lineMix amb R ↔ ConcaveOn ℝ amb R := by
  constructor
  · intro h
    refine ⟨hamb, fun P hP Q hQ a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := by linarith
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    simpa [ha_eq, lineMix_apply, smul_eq_mul] using h P hP Q hQ b hb_mem
  · intro h P hP Q hQ t ht
    simpa [lineMix_apply, smul_eq_mul] using
      h.2 hP hQ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end ConvexMix

/-! ### Mixture Gateaux directional derivatives -/

section MixtureDeriv

variable {M : Type*}

/-- Predicate stating that the one-sided mixture Gateaux derivative of `R` at `P` in direction `Q`
exists and equals `d`, i.e. `((R (mix P Q γ) - R P) / γ) → d` as `γ → 0⁺`. -/
@[expose]
def HasMixtureDerivAt (mix : M → M → ℝ → M) (R : M → ℝ) (P Q : M) (d : ℝ) : Prop :=
  Tendsto (fun γ : ℝ ↦ (R (mix P Q γ) - R P) / γ) (𝓝[>] 0) (𝓝 d)

/-- Definitional unfolding of `HasMixtureDerivAt`. -/
theorem hasMixtureDerivAt_def (mix : M → M → ℝ → M) (R : M → ℝ) (P Q : M) (d : ℝ) :
    HasMixtureDerivAt mix R P Q d =
      Tendsto (fun γ : ℝ ↦ (R (mix P Q γ) - R P) / γ) (𝓝[>] 0) (𝓝 d) := rfl

/-- Equivalence characterization of `HasMixtureDerivAt`. -/
@[simp, grind =]
theorem hasMixtureDerivAt_iff {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M} {d : ℝ} :
    HasMixtureDerivAt mix R P Q d ↔
      Tendsto (fun γ : ℝ ↦ (R (mix P Q γ) - R P) / γ) (𝓝[>] 0) (𝓝 d) := Iff.rfl

/-- Canonical value of the one-sided mixture Gateaux derivative via `Filter.limUnder` along
`𝓝[>] 0`. Totalized when the limit fails to exist; pair with `HasMixtureDerivAt` when using
existence. -/
@[expose]
noncomputable def mixtureDeriv (mix : M → M → ℝ → M) (R : M → ℝ) (P Q : M) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun γ : ℝ ↦ (R (mix P Q γ) - R P) / γ

/-- Definitional unfolding of `mixtureDeriv`. -/
theorem mixtureDeriv_def (mix : M → M → ℝ → M) (R : M → ℝ) (P Q : M) :
    mixtureDeriv mix R P Q =
      limUnder (𝓝[>] (0 : ℝ)) fun γ : ℝ ↦ (R (mix P Q γ) - R P) / γ := rfl

/-- Uniqueness of the mixture Gateaux derivative. -/
theorem HasMixtureDerivAt.unique {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M} {d₁ d₂ : ℝ}
    (h₁ : HasMixtureDerivAt mix R P Q d₁) (h₂ : HasMixtureDerivAt mix R P Q d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- `HasMixtureDerivAt mix R P Q d` pins `mixtureDeriv mix R P Q` to `d`. -/
theorem HasMixtureDerivAt.mixtureDeriv_eq {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M} {d : ℝ}
    (h : HasMixtureDerivAt mix R P Q d) : mixtureDeriv mix R P Q = d :=
  h.limUnder_eq

/-- If `mix P P γ = P` on `(0, 1)`, the self-direction Gateaux derivative at `P` is `0`. -/
theorem hasMixtureDerivAt_self {mix : M → M → ℝ → M} (R : M → ℝ) {P : M}
    (hself : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, mix P P γ = P) :
    HasMixtureDerivAt mix R P P 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
  simp [hself γ hγ]

/-- If `mix P P γ = P` on `(0, 1)`, `mixtureDeriv mix R P P = 0`. -/
theorem mixtureDeriv_self {mix : M → M → ℝ → M} (R : M → ℝ) {P : M}
    (hself : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, mix P P γ = P) :
    mixtureDeriv mix R P P = 0 :=
  (hasMixtureDerivAt_self R hself).mixtureDeriv_eq

/-- Additivity of `HasMixtureDerivAt`. -/
theorem HasMixtureDerivAt.add {mix : M → M → ℝ → M} {R₁ R₂ : M → ℝ} {P Q : M} {d₁ d₂ : ℝ}
    (h₁ : HasMixtureDerivAt mix R₁ P Q d₁) (h₂ : HasMixtureDerivAt mix R₂ P Q d₂) :
    HasMixtureDerivAt mix (fun x ↦ R₁ x + R₂ x) P Q (d₁ + d₂) := by
  have hsum : (fun γ : ℝ ↦ (R₁ (mix P Q γ) - R₁ P) / γ + (R₂ (mix P Q γ) - R₂ P) / γ) =
      fun γ : ℝ ↦ ((R₁ (mix P Q γ) + R₂ (mix P Q γ)) - (R₁ P + R₂ P)) / γ := by ext γ; ring
  simpa [HasMixtureDerivAt, hsum] using Tendsto.add h₁ h₂

/-- Negation rule for `HasMixtureDerivAt`. -/
theorem HasMixtureDerivAt.neg {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M} {d : ℝ}
    (h : HasMixtureDerivAt mix R P Q d) : HasMixtureDerivAt mix (fun x ↦ -R x) P Q (-d) := by
  have hneg : (fun γ : ℝ ↦ -((R (mix P Q γ) - R P) / γ)) =
      fun γ : ℝ ↦ (-R (mix P Q γ) - (-R P)) / γ := by ext γ; ring
  simpa [HasMixtureDerivAt, hneg] using Tendsto.neg h

/-- Subtraction rule for `HasMixtureDerivAt`. -/
theorem HasMixtureDerivAt.sub {mix : M → M → ℝ → M} {R₁ R₂ : M → ℝ} {P Q : M} {d₁ d₂ : ℝ}
    (h₁ : HasMixtureDerivAt mix R₁ P Q d₁) (h₂ : HasMixtureDerivAt mix R₂ P Q d₂) :
    HasMixtureDerivAt mix (fun x ↦ R₁ x - R₂ x) P Q (d₁ - d₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiplication rule for `HasMixtureDerivAt`. -/
theorem HasMixtureDerivAt.const_mul {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M} {d : ℝ}
    (c : ℝ) (h : HasMixtureDerivAt mix R P Q d) :
    HasMixtureDerivAt mix (fun x ↦ c * R x) P Q (c * d) := by
  have hmul : (fun γ : ℝ ↦ c * ((R (mix P Q γ) - R P) / γ)) =
      fun γ : ℝ ↦ (c * R (mix P Q γ) - c * R P) / γ := by ext γ; ring
  simpa [HasMixtureDerivAt, hmul] using Tendsto.const_mul c h

/-- Constant shift invariance for `HasMixtureDerivAt`. -/
theorem HasMixtureDerivAt.const_add {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M} {d : ℝ}
    (c : ℝ) (h : HasMixtureDerivAt mix R P Q d) :
    HasMixtureDerivAt mix (fun x ↦ c + R x) P Q d := by
  have hadd : (fun γ : ℝ ↦ (R (mix P Q γ) - R P) / γ) =
      fun γ : ℝ ↦ ((c + R (mix P Q γ)) - (c + R P)) / γ := by ext γ; ring
  simpa [HasMixtureDerivAt, hadd] using h

/-- Congruence of `HasMixtureDerivAt` when two functionals agree at `P` and eventually along
`γ ↦ mix P Q γ` as `γ → 0⁺`. -/
theorem HasMixtureDerivAt.congr_of_eventuallyEq {mix : M → M → ℝ → M} {R₁ R₂ : M → ℝ}
    {P Q : M} {d : ℝ} (h : HasMixtureDerivAt mix R₁ P Q d)
    (heq : (fun γ ↦ R₁ (mix P Q γ)) =ᶠ[𝓝[>] (0 : ℝ)] fun γ ↦ R₂ (mix P Q γ))
    (hP : R₁ P = R₂ P) :
    HasMixtureDerivAt mix R₂ P Q d := by
  refine h.congr' ?_
  filter_upwards [heq] with γ hγ
  rw [hγ, hP]

/-- Additivity of `mixtureDeriv` when both summands are mixture-differentiable. -/
theorem mixtureDeriv_add {mix : M → M → ℝ → M} {R₁ R₂ : M → ℝ} {P Q : M}
    (h₁ : ∃ d₁, HasMixtureDerivAt mix R₁ P Q d₁) (h₂ : ∃ d₂, HasMixtureDerivAt mix R₂ P Q d₂) :
    mixtureDeriv mix (fun x ↦ R₁ x + R₂ x) P Q =
      mixtureDeriv mix R₁ P Q + mixtureDeriv mix R₂ P Q := by
  obtain ⟨d₁, hd₁⟩ := h₁
  obtain ⟨d₂, hd₂⟩ := h₂
  rw [hd₁.mixtureDeriv_eq, hd₂.mixtureDeriv_eq, (hd₁.add hd₂).mixtureDeriv_eq]

/-- Negation rule for `mixtureDeriv` when `R` is mixture-differentiable. -/
theorem mixtureDeriv_neg {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M}
    (h : ∃ d, HasMixtureDerivAt mix R P Q d) :
    mixtureDeriv mix (fun x ↦ -R x) P Q = -mixtureDeriv mix R P Q := by
  obtain ⟨d, hd⟩ := h
  rw [hd.mixtureDeriv_eq, hd.neg.mixtureDeriv_eq]

/-- Subtraction rule for `mixtureDeriv` when both functionals are mixture-differentiable. -/
theorem mixtureDeriv_sub {mix : M → M → ℝ → M} {R₁ R₂ : M → ℝ} {P Q : M}
    (h₁ : ∃ d₁, HasMixtureDerivAt mix R₁ P Q d₁) (h₂ : ∃ d₂, HasMixtureDerivAt mix R₂ P Q d₂) :
    mixtureDeriv mix (fun x ↦ R₁ x - R₂ x) P Q =
      mixtureDeriv mix R₁ P Q - mixtureDeriv mix R₂ P Q := by
  obtain ⟨d₁, hd₁⟩ := h₁
  obtain ⟨d₂, hd₂⟩ := h₂
  rw [hd₁.mixtureDeriv_eq, hd₂.mixtureDeriv_eq, (hd₁.sub hd₂).mixtureDeriv_eq]

/-- Scalar multiplication rule for `mixtureDeriv` when `R` is mixture-differentiable. -/
theorem mixtureDeriv_const_mul {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M}
    (c : ℝ) (h : ∃ d, HasMixtureDerivAt mix R P Q d) :
    mixtureDeriv mix (fun x ↦ c * R x) P Q = c * mixtureDeriv mix R P Q := by
  obtain ⟨d, hd⟩ := h
  rw [hd.mixtureDeriv_eq, (hd.const_mul c).mixtureDeriv_eq]

/-- Positive homogeneity of `HasMixtureDerivAt` in the step length `γ ∈ (0, 1]`. -/
theorem HasMixtureDerivAt.mix_right {mix : M → M → ℝ → M} {R : M → ℝ} {P Q : M} {d γ : ℝ}
    (h : HasMixtureDerivAt mix R P Q d) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hassoc : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, mix P (mix P Q γ) ε = mix P Q (γ * ε)) :
    HasMixtureDerivAt mix R P (mix P Q γ) (γ * d) := by
  have hscale : Tendsto (fun ε : ℝ ↦ γ * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero, id_eq] using
        ((tendsto_const_nhds (x := γ)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hγ.1 hε
  have htend : Tendsto (fun ε : ℝ ↦ γ * ((R (mix P Q (γ * ε)) - R P) / (γ * ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (γ * d)) :=
    (h.comp hscale).const_mul γ
  refine htend.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  rw [hassoc ε hε]
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  field_simp

/-- Positive homogeneity of `mixtureDeriv` along a convex mixture ray for all `γ ∈ [0, 1]`. -/
theorem mixtureDeriv_mix_right {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ} {P Q : M}
    (hmix : IsConvexMixOn mix amb) (hP : P ∈ amb) (hQ : Q ∈ amb) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hd : ∃ d, HasMixtureDerivAt mix R P Q d) :
    mixtureDeriv mix R P (mix P Q γ) = γ * mixtureDeriv mix R P Q := by
  rcases hγ.1.eq_or_lt with rfl | hγ_pos
  · rw [hmix.mix_zero hP hQ, zero_mul]
    exact mixtureDeriv_self R fun _ hε ↦ hmix.mix_self hP ⟨hε.1.le, hε.2.le⟩
  · obtain ⟨d, hd'⟩ := hd
    rw [hd'.mixtureDeriv_eq]
    exact (hd'.mix_right ⟨hγ_pos, hγ.2⟩ fun ε hε ↦
      hmix.mix_assoc hP hQ hγ ⟨hε.1.le, hε.2⟩).mixtureDeriv_eq

/-- First-order concave upper bound: for `IsConcaveOnMix mix amb R` and `P, Q ∈ amb`, any
mixture Gateaux derivative `d` at `P` in direction `Q` upper-bounds `R Q - R P`. -/
theorem sub_le_of_isConcaveOnMix {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ}
    {P Q : M} {d : ℝ} (hR : IsConcaveOnMix mix amb R) (hP : P ∈ amb) (hQ : Q ∈ amb)
    (hd : HasMixtureDerivAt mix R P Q d) :
    R Q - R P ≤ d := by
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), R Q - R P ≤ (R (mix P Q γ) - R P) / γ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    have hconc := hR P hP Q hQ γ ⟨hγ.1.le, hγ.2.le⟩
    rw [le_div_iff₀ hγ.1]
    linarith
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hasMixtureDerivAt_iff.mp hd) hev

/-- Canonical `mixtureDeriv` form of the concave upper bound
`R Q - R P ≤ mixtureDeriv mix R P Q`. -/
theorem sub_le_mixtureDeriv_of_isConcaveOnMix {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ}
    {P Q : M} (hR : IsConcaveOnMix mix amb R) (hP : P ∈ amb) (hQ : Q ∈ amb)
    (hd : ∃ d, HasMixtureDerivAt mix R P Q d) :
    R Q - R P ≤ mixtureDeriv mix R P Q := by
  obtain ⟨d, hd'⟩ := hd
  rw [hd'.mixtureDeriv_eq]
  exact sub_le_of_isConcaveOnMix hR hP hQ hd'

/-- First-order sufficiency for concave maximization: if `P ∈ amb`, `R` is mixture-concave and
mixture-differentiable at `P` along every direction `Q ∈ amb`, and `mixtureDeriv mix R P Q ≤ 0`
for all `Q ∈ amb`, then `P` maximizes `R` on `amb`. -/
theorem isMaxOn_of_mixtureDeriv_nonpos {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ}
    {P : M} (hR : IsConcaveOnMix mix amb R) (hP : P ∈ amb)
    (hdiff : ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d)
    (hnonpos : ∀ Q ∈ amb, mixtureDeriv mix R P Q ≤ 0) :
    IsMaxOn R amb P := by
  rw [isMaxOn_iff]
  intro Q hQ
  have hsub := sub_le_mixtureDeriv_of_isConcaveOnMix hR hP hQ (hdiff Q hQ)
  linarith [hsub, hnonpos Q hQ]

/-- First-order argmax optimality certificate: on a convex mixture set `amb`, a concave
mixture-differentiable functional `R` is maximized on `amb` at `P` whenever `P` maximizes
`Q ↦ mixtureDeriv mix R P Q` on `amb`. -/
theorem isMaxOn_of_isMaxOn_mixtureDeriv {mix : M → M → ℝ → M} {amb : Set M} {R : M → ℝ}
    {P : M} (hmix : IsConvexMixOn mix amb) (hR : IsConcaveOnMix mix amb R) (hP : P ∈ amb)
    (hdiff : ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d)
    (hmax : IsMaxOn (fun Q ↦ mixtureDeriv mix R P Q) amb P) :
    IsMaxOn R amb P := by
  refine isMaxOn_of_mixtureDeriv_nonpos hR hP hdiff fun Q hQ ↦ ?_
  have hself : mixtureDeriv mix R P P = 0 :=
    mixtureDeriv_self R fun _ hε ↦ hmix.mix_self hP ⟨hε.1.le, hε.2.le⟩
  exact hself ▸ hmax hQ

end MixtureDeriv

/-! ### Norm-free `G`-smoothness and regular risk bounds -/

section GSmooth

/-- Norm-free `G`-smoothness of `R : M → ℝ` on `amb` with constant `C`: `0 ≤ C`, `R` is
mixture-differentiable on `amb × amb`, and for all `P, Q ∈ amb` and `γ ∈ [0, 1]`,
`mixtureDeriv mix R (mix P Q γ) P + mixtureDeriv mix R P (mix P Q γ) ≤ γ ^ 2 * C`. -/
@[expose]
def HasGSmoothOn {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) (C : ℝ) (R : M → ℝ) : Prop :=
  0 ≤ C ∧ (∀ P ∈ amb, ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d) ∧
    ∀ P ∈ amb, ∀ Q ∈ amb, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      mixtureDeriv mix R (mix P Q γ) P + mixtureDeriv mix R P (mix P Q γ) ≤ γ ^ 2 * C

/-- Definitional unfolding of `HasGSmoothOn`. -/
theorem hasGSmoothOn_def {M : Type*} (mix : M → M → ℝ → M) (amb : Set M) (C : ℝ) (R : M → ℝ) :
    HasGSmoothOn mix amb C R =
      (0 ≤ C ∧ (∀ P ∈ amb, ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d) ∧
        ∀ P ∈ amb, ∀ Q ∈ amb, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
          mixtureDeriv mix R (mix P Q γ) P + mixtureDeriv mix R P (mix P Q γ) ≤ γ ^ 2 * C) :=
  rfl

/-- Equivalence characterization of `HasGSmoothOn`. -/
@[grind =]
theorem hasGSmoothOn_iff {M : Type*} {mix : M → M → ℝ → M} {amb : Set M} {C : ℝ} {R : M → ℝ} :
    HasGSmoothOn mix amb C R ↔
      0 ≤ C ∧ (∀ P ∈ amb, ∀ Q ∈ amb, ∃ d, HasMixtureDerivAt mix R P Q d) ∧
        ∀ P ∈ amb, ∀ Q ∈ amb, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
          mixtureDeriv mix R (mix P Q γ) P + mixtureDeriv mix R P (mix P Q γ) ≤ γ ^ 2 * C :=
  Iff.rfl

namespace HasGSmoothOn

variable {M : Type*} {mix : M → M → ℝ → M} {amb : Set M} {C : ℝ} {R : M → ℝ}

/-- Nonnegativity of the `G`-smoothness constant `C`. -/
theorem nonneg (h : HasGSmoothOn mix amb C R) : 0 ≤ C := h.1

/-- Directional mixture differentiability at `P ∈ amb` in direction `Q ∈ amb` with limit
`mixtureDeriv mix R P Q`. -/
theorem hasMixtureDerivAt (h : HasGSmoothOn mix amb C R) {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb) :
    HasMixtureDerivAt mix R P Q (mixtureDeriv mix R P Q) := by
  obtain ⟨d, hd⟩ := h.2.1 P hP Q hQ
  simpa [hd.mixtureDeriv_eq] using hd

/-- Monotonicity of `HasGSmoothOn` in the smoothness constant `C ≤ C'`. -/
theorem mono {C' : ℝ} (h : HasGSmoothOn mix amb C R) (hCC' : C ≤ C') :
    HasGSmoothOn mix amb C' R := by
  refine ⟨h.1.trans hCC', h.2.1, fun P hP Q hQ γ hγ ↦ (h.2.2 P hP Q hQ γ hγ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hCC' (sq_nonneg γ)

/-- Restriction of `HasGSmoothOn` to a subset `amb' ⊆ amb`. -/
theorem mono_set {amb' : Set M} (h : HasGSmoothOn mix amb C R) (hsub : amb' ⊆ amb) :
    HasGSmoothOn mix amb' C R :=
  ⟨h.1, fun P hP Q hQ ↦ h.2.1 P (hsub hP) Q (hsub hQ),
    fun P hP Q hQ γ hγ ↦ h.2.2 P (hsub hP) Q (hsub hQ) γ hγ⟩

/-- Curvature inequality along `mix P Q γ` for `P, Q ∈ amb` and `γ ∈ [0, 1]`. -/
theorem spec (h : HasGSmoothOn mix amb C R) {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    mixtureDeriv mix R (mix P Q γ) P + mixtureDeriv mix R P (mix P Q γ) ≤ γ ^ 2 * C :=
  h.2.2 P hP Q hQ γ hγ

end HasGSmoothOn

/-- Regular-risk chain rule: if `E : M → F` is mixture-affine along `γ ∈ (0, 1)` from `P` to `Q`
and `r : F → ℝ` has Fréchet derivative `r'` at `E P`, then `fun P' ↦ r (E P')` has mixture
Gateaux derivative `r' (E Q - E P)` at `P` in direction `Q`. -/
theorem hasMixtureDerivAt_comp_hasFDerivAt {M F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {mix : M → M → ℝ → M} {E : M → F} {r : F → ℝ}
    {r' : F →L[ℝ] ℝ} {P Q : M}
    (hE : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, E (mix P Q γ) = (1 - γ) • E P + γ • E Q)
    (hr : HasFDerivAt r r' (E P)) :
    HasMixtureDerivAt mix (fun P' ↦ r (E P')) P Q (r' (E Q - E P)) := by
  let φ : ℝ → F := fun γ ↦ E P + γ • (E Q - E P)
  have hφ : HasDerivAt φ (E Q - E P) 0 := by
    simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const (E Q - E P)).const_add (E P)
  have hcomp : HasDerivAt (fun γ ↦ r (φ γ)) (r' (E Q - E P)) 0 :=
    hr.comp_hasDerivAt_of_eq 0 hφ (by simp [φ])
  have hslope := hcomp.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
  have hEγ : E (mix P Q γ) = φ γ := by
    rw [hE γ hγ]
    dsimp [φ]
    module
  simp [φ, hEγ, smul_eq_mul, div_eq_inv_mul]

/-- Canonical `mixtureDeriv` evaluation for regular functionals `fun P' ↦ r (E P')`. -/
theorem mixtureDeriv_comp_hasFDerivAt {M F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {mix : M → M → ℝ → M} {E : M → F} {r : F → ℝ}
    {r' : F →L[ℝ] ℝ} {P Q : M}
    (hE : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, E (mix P Q γ) = (1 - γ) • E P + γ • E Q)
    (hr : HasFDerivAt r r' (E P)) :
    mixtureDeriv mix (fun P' ↦ r (E P')) P Q = r' (E Q - E P) :=
  (hasMixtureDerivAt_comp_hasFDerivAt hE hr).mixtureDeriv_eq

/-- Regular-risk `G`-smoothness: if `amb` carries a convex mixture structure `hmix`, `E : M → F`
is mixture-affine on `amb`, `r` has Fréchet derivative `r' x` at every `x ∈ E '' amb` that is
`β`-Lipschitz on `E '' amb` (`0 ≤ β`), and `E '' amb` has normed diameter at most `D` (`0 ≤ D`),
then `fun P ↦ r (E P)` is `(β * D ^ 2)`-`G`-smooth on `amb`. -/
theorem hasGSmoothOn_of_regular_normed {M F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {mix : M → M → ℝ → M} {amb : Set M} (hmix : IsConvexMixOn mix amb) {E : M → F}
    (hE : ∀ P ∈ amb, ∀ Q ∈ amb, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      E (mix P Q t) = (1 - t) • E P + t • E Q)
    {r : F → ℝ} {r' : F → (F →L[ℝ] ℝ)}
    (hr : ∀ x ∈ E '' amb, HasFDerivAt r (r' x) x)
    {β : ℝ} (hβ : 0 ≤ β)
    (hLip : ∀ u ∈ E '' amb, ∀ v ∈ E '' amb, ‖r' u - r' v‖ ≤ β * ‖u - v‖)
    {D : ℝ} (hD : 0 ≤ D) (hDiam : ∀ P ∈ amb, ∀ Q ∈ amb, ‖E P - E Q‖ ≤ D) :
    HasGSmoothOn mix amb (β * D ^ 2) (fun P ↦ r (E P)) := by
  refine ⟨mul_nonneg hβ (sq_nonneg D), ?_, ?_⟩
  · intro P hP Q hQ
    exact ⟨r' (E P) (E Q - E P),
      hasMixtureDerivAt_comp_hasFDerivAt (hE P hP Q hQ) (hr (E P) ⟨P, hP, rfl⟩)⟩
  · intro P hP Q hQ γ hγ
    set Pγ := mix P Q γ
    have hPγ : Pγ ∈ amb := hmix.mix_mem hP hQ hγ
    have hd1 : mixtureDeriv mix (fun P' ↦ r (E P')) P Pγ = r' (E P) (E Pγ - E P) :=
      mixtureDeriv_comp_hasFDerivAt (hE P hP Pγ hPγ) (hr (E P) ⟨P, hP, rfl⟩)
    have hd2 : mixtureDeriv mix (fun P' ↦ r (E P')) Pγ P = r' (E Pγ) (E P - E Pγ) :=
      mixtureDeriv_comp_hasFDerivAt (hE Pγ hPγ P hP) (hr (E Pγ) ⟨Pγ, hPγ, rfl⟩)
    have hEPγ : E Pγ - E P = γ • (E Q - E P) := by
      rcases hγ.1.eq_or_lt with rfl | hγ_pos
      · simp [Pγ, hmix.mix_zero hP hQ]
      · rcases hγ.2.eq_or_lt with rfl | hγ_lt
        · simp [Pγ, hmix.mix_one hP hQ]
        · rw [show Pγ = mix P Q γ from rfl, hE P hP Q hQ γ ⟨hγ_pos, hγ_lt⟩]
          module
    have hsum : mixtureDeriv mix (fun P' ↦ r (E P')) Pγ P +
        mixtureDeriv mix (fun P' ↦ r (E P')) P Pγ = (r' (E P) - r' (E Pγ)) (E Pγ - E P) := by
      rw [hd1, hd2, sub_apply, show E P - E Pγ = -(E Pγ - E P) by abel, map_neg]; ring
    have hnorm_step : ‖E Pγ - E P‖ = γ * ‖E Q - E P‖ := by
      rw [hEPγ, norm_smul, Real.norm_of_nonneg hγ.1]
    have hdiam_sq : ‖E Q - E P‖ ^ 2 ≤ D ^ 2 := by
      simpa only [sq] using mul_le_mul (hDiam Q hQ P hP) (hDiam Q hQ P hP) (norm_nonneg _) hD
    rw [hsum]
    calc
      (r' (E P) - r' (E Pγ)) (E Pγ - E P)
          ≤ ‖(r' (E P) - r' (E Pγ)) (E Pγ - E P)‖ := Real.le_norm_self _
      _ ≤ ‖r' (E P) - r' (E Pγ)‖ * ‖E Pγ - E P‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (β * ‖E P - E Pγ‖) * ‖E Pγ - E P‖ := mul_le_mul_of_nonneg_right
            (hLip (E P) ⟨P, hP, rfl⟩ (E Pγ) ⟨Pγ, hPγ, rfl⟩) (norm_nonneg _)
      _ = β * (γ * ‖E Q - E P‖) ^ 2 := by rw [norm_sub_rev (E P) (E Pγ), hnorm_step]; ring
      _ = γ ^ 2 * (β * ‖E Q - E P‖ ^ 2) := by ring
      _ ≤ γ ^ 2 * (β * D ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiam_sq hβ) (sq_nonneg γ)

/-- Regular-risk mixture Gateaux derivative for Bochner expectations `P ↦ r (∫ ξ, L ξ ∂P)`. -/
theorem hasMixtureDerivAt_regular_integral {Ξ F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Ξ → F} {r : F → ℝ} {r' : F →L[ℝ] ℝ}
    {P Q : Measure Ξ} (hP : Integrable L P) (hQ : Integrable L Q)
    (hr : HasFDerivAt r r' (∫ ξ, L ξ ∂P)) :
    HasMixtureDerivAt measureMix (fun μ ↦ r (∫ ξ, L ξ ∂μ)) P Q
      (r' ((∫ ξ, L ξ ∂Q) - (∫ ξ, L ξ ∂P))) :=
  hasMixtureDerivAt_comp_hasFDerivAt
    (fun _ hγ ↦ integral_measureMix hP hQ ⟨hγ.1.le, hγ.2.le⟩) hr

/-- Canonical `mixtureDeriv` evaluation for Bochner regular risks `P ↦ r (∫ ξ, L ξ ∂P)`. -/
theorem mixtureDeriv_regular_integral {Ξ F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Ξ → F} {r : F → ℝ} {r' : F →L[ℝ] ℝ}
    {P Q : Measure Ξ} (hP : Integrable L P) (hQ : Integrable L Q)
    (hr : HasFDerivAt r r' (∫ ξ, L ξ ∂P)) :
    mixtureDeriv measureMix (fun μ ↦ r (∫ ξ, L ξ ∂μ)) P Q =
      r' ((∫ ξ, L ξ ∂Q) - (∫ ξ, L ξ ∂P)) :=
  (hasMixtureDerivAt_regular_integral hP hQ hr).mixtureDeriv_eq

/-- Regular-risk `G`-smoothness for Bochner expectations `P ↦ r (∫ ξ, L ξ ∂P)` over a
`measureMix`-convex ambiguity set `amb`. -/
theorem hasGSmoothOn_regular_integral {Ξ F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {amb : Set (Measure Ξ)}
    (hmix : IsConvexMixOn measureMix amb) {L : Ξ → F} (hInt : ∀ P ∈ amb, Integrable L P)
    {r : F → ℝ} {r' : F → (F →L[ℝ] ℝ)}
    (hr : ∀ x ∈ (fun P ↦ ∫ ξ, L ξ ∂P) '' amb, HasFDerivAt r (r' x) x)
    {β : ℝ} (hβ : 0 ≤ β)
    (hLip : ∀ u ∈ (fun P ↦ ∫ ξ, L ξ ∂P) '' amb, ∀ v ∈ (fun P ↦ ∫ ξ, L ξ ∂P) '' amb,
      ‖r' u - r' v‖ ≤ β * ‖u - v‖)
    {D : ℝ} (hD : 0 ≤ D)
    (hDiam : ∀ P ∈ amb, ∀ Q ∈ amb, ‖(∫ ξ, L ξ ∂P) - (∫ ξ, L ξ ∂Q)‖ ≤ D) :
    HasGSmoothOn measureMix amb (β * D ^ 2) (fun P ↦ r (∫ ξ, L ξ ∂P)) :=
  hasGSmoothOn_of_regular_normed hmix
    (fun _ hP _ hQ _ ht ↦ integral_measureMix (hInt _ hP) (hInt _ hQ) ⟨ht.1.le, ht.2.le⟩)
    hr hβ hLip hD hDiam

end GSmooth

/-! ### Concrete G-smoothness and non-smoothness examples -/

section Examples

/-- The concave quadratic `x ↦ -(x ^ 2) / 2` is `1`-`G`-smooth on `Set.Icc (0 : ℝ) 1` with
respect to `lineMix`. -/
theorem hasGSmoothOn_neg_half_sq_real :
    HasGSmoothOn lineMix (Set.Icc (0 : ℝ) 1) 1 (fun x : ℝ ↦ -(x ^ 2) / 2) := by
  let r' : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦ (-x) • ContinuousLinearMap.id ℝ ℝ
  have hr : ∀ x ∈ (id : ℝ → ℝ) '' Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (r' x) x := fun x _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-x) x := by
      convert ((by simpa using hasDerivAt_pow 2 x :
        HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).neg).div_const 2 using 1
      ring
    refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [r', smul_eq_mul, mul_comm]
  have hLip : ∀ u ∈ (id : ℝ → ℝ) '' Set.Icc (0 : ℝ) 1,
      ∀ v ∈ (id : ℝ → ℝ) '' Set.Icc (0 : ℝ) 1, ‖r' u - r' v‖ ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    have hsub : r' u - r' v = (v - u) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun z ↦ by
        simp only [r', sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
  have hDiam : ∀ P ∈ Set.Icc (0 : ℝ) 1, ∀ Q ∈ Set.Icc (0 : ℝ) 1, ‖id P - id Q‖ ≤ 1 := by
    intro P hP Q hQ
    rw [id_eq, id_eq, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hP.1, hP.2, hQ.1, hQ.2]
  simpa using hasGSmoothOn_of_regular_normed
    (isConvexMixOn_lineMix_of_convex (convex_Icc (0 : ℝ) 1))
    (fun P _ Q _ t _ ↦ by simp [lineMix_apply]) hr zero_le_one hLip zero_le_one hDiam

/-- The concave non-smooth function `x ↦ -|x|` fails `HasGSmoothOn lineMix (Set.Icc (-1 : ℝ) 1) C`
for every constant `C : ℝ`. -/
theorem not_hasGSmoothOn_abs_real (C : ℝ) :
    ¬ HasGSmoothOn lineMix (Set.Icc (-1 : ℝ) 1) C (fun x : ℝ ↦ -|x|) := by
  intro h
  have hC : 0 ≤ C := h.nonneg
  set γ : ℝ := 1 / (C + 2)
  have hγ_pos : 0 < γ := by positivity
  have hγ_half : γ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ_pos.le, by linarith⟩
  set P : ℝ := -γ / 2
  set Q : ℝ := 1
  have hP_neg : P < 0 := by dsimp [P]; linarith
  have hP_mem : P ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [P]; linarith, by linarith⟩
  have hQ_mem : Q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set Pγ : ℝ := lineMix P Q γ
  have hPγ_eq : Pγ = (1 - γ) * P + γ * Q := by simp [Pγ, lineMix_apply, smul_eq_mul]
  have hPγ_pos : 0 < Pγ := by
    rw [hPγ_eq]
    simp only [P, Q]
    nlinarith
  have hPQ_diff : Pγ - P = γ * (1 + γ / 2) := by rw [hPγ_eq]; simp [P, Q]; ring
  have hPQ_pos : 0 < Pγ - P := by linarith
  have hd1 : HasMixtureDerivAt lineMix (fun x : ℝ ↦ -|x|) P Pγ (Pγ - P) := by
    refine tendsto_const_nhds.congr' ?_
    have hδ_pos : 0 < min 1 ((-P) / (2 * (Pγ - P))) :=
      lt_min zero_lt_one (div_pos (neg_pos.mpr hP_neg) (mul_pos zero_lt_two hPQ_pos))
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    have hmul : ε * (Pγ - P) < (-P) / 2 := by
      have := (lt_div_iff₀ (by linarith : 0 < 2 * (Pγ - P))).mp (hε.2.trans_le (min_le_right _ _))
      linarith
    have heq : lineMix P Pγ ε = P + ε * (Pγ - P) := by
      rw [lineMix_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [abs_of_neg (by rw [heq]; linarith), abs_of_neg hP_neg, heq]
    have hε0 := hε.1.ne'; field_simp; ring
  have hd2 : HasMixtureDerivAt lineMix (fun x : ℝ ↦ -|x|) Pγ P (Pγ - P) := by
    refine tendsto_const_nhds.congr' ?_
    have hδ_pos : 0 < min 1 (Pγ / (2 * (Pγ - P))) :=
      lt_min zero_lt_one (div_pos hPγ_pos (mul_pos zero_lt_two hPQ_pos))
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    have hmul : ε * (Pγ - P) < Pγ / 2 := by
      have := (lt_div_iff₀ (by linarith : 0 < 2 * (Pγ - P))).mp (hε.2.trans_le (min_le_right _ _))
      linarith
    have heq : lineMix Pγ P ε = Pγ - ε * (Pγ - P) := by
      rw [lineMix_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [abs_of_pos (by rw [heq]; linarith), abs_of_pos hPγ_pos, heq]
    have hε0 := hε.1.ne'; field_simp; ring
  have hspec : mixtureDeriv lineMix (fun x : ℝ ↦ -|x|) Pγ P +
      mixtureDeriv lineMix (fun x : ℝ ↦ -|x|) P Pγ ≤ γ ^ 2 * C := h.spec hP_mem hQ_mem hγ_mem
  rw [hd2.mixtureDeriv_eq, hd1.mixtureDeriv_eq] at hspec
  have hupper : γ ^ 2 * C < γ := by
    have hlt : γ * C < 1 := by
      rw [show γ * C = C / (C + 2) by simp [γ, div_eq_mul_inv, mul_comm], div_lt_one (by linarith)]
      linarith
    nlinarith
  linarith [show 2 * (Pγ - P) = 2 * γ + γ ^ 2 by rw [hPQ_diff]; ring, sq_nonneg γ]

end Examples

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` Wasserstein mixture witness on `ℝ`: the `t = 1 / 3` mixture of `δ_0` and
`δ_1` lies in the unit empirical `W₁` ball around `![0, 1]` and differs from both endpoints, while
`δ_2` lies outside the ball. -/
private theorem wassersteinBall_measureMix_witness_Fin2 :
    let ξ : Fin 2 → ℝ := ![0, 1]
    let P : Measure ℝ := measureMix (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) (1 / 3)
    P ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 1) Set.univ ξ 1 ∧
      P ≠ Measure.dirac (0 : ℝ) ∧ P ≠ Measure.dirac (1 : ℝ) ∧
      Measure.dirac (2 : ℝ) ∉
        ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 1) Set.univ ξ 1 := by
  intro ξ P
  have h0 : Measure.dirac (0 : ℝ) ∈
      ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 1) Set.univ ξ 1 := by
    simpa [ξ, ENNReal.ofReal_one] using
      ChanceConstrained.dirac_zero_mem_empiricalWassersteinBall_fin2.1
  have h1 : Measure.dirac (1 : ℝ) ∈
      ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 1) Set.univ ξ 1 := by
    rw [ChanceConstrained.mem_empiricalWassersteinBall_iff]
    refine ⟨inferInstance, by simp, ?_⟩
    rw [ENNReal.ofReal_one, TauCeti.wassersteinEDist_dirac_left measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right]
    simp_rw [edist_dist, Real.dist_eq]
    simp only [ξ, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hmem : P ∈ ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 1) Set.univ ξ 1 :=
    empiricalWassersteinBall_measureMix_mem zero_lt_one h0 h1 ⟨by norm_num, by norm_num⟩
  have hne0 : P ≠ Measure.dirac (0 : ℝ) := by
    intro h
    have hval := congrArg (fun μ : Measure ℝ ↦ μ {(1 : ℝ)}) h
    simp only [P, measureMix_apply, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]
      at hval
    rw [Set.indicator_of_notMem (by norm_num), Set.indicator_of_mem (Set.mem_singleton (1 : ℝ))]
      at hval
    simp only [mul_zero, zero_add, Pi.one_apply] at hval
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 3) * 1 := by simp
    exact absurd (hval ▸ hpos) (lt_irrefl _)
  have hne1 : P ≠ Measure.dirac (1 : ℝ) := by
    intro h
    have hval := congrArg (fun μ : Measure ℝ ↦ μ {(0 : ℝ)}) h
    simp only [P, measureMix_apply, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
      at hval
    rw [Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
      Set.indicator_of_notMem (by norm_num)] at hval
    simp only [mul_zero, add_zero, Pi.one_apply] at hval
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / 3) * 1 := by
      rw [mul_one, ENNReal.ofReal_pos]; norm_num
    exact absurd (hval ▸ hpos) (lt_irrefl _)
  have hnot2 : Measure.dirac (2 : ℝ) ∉
      ChanceConstrained.empiricalWassersteinBall (ENNReal.ofReal 1) Set.univ ξ 1 := by
    simpa [ξ, ENNReal.ofReal_one] using
      ChanceConstrained.dirac_two_notMem_empiricalWassersteinBall_fin2
  exact ⟨hmem, hne0, hne1, hnot2⟩

end Witnesses

end PaperLib.Optimization

end
