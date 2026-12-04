/-
Copyright (c) 2026 Formal-Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.SPDE.LipschitzPathwiseUniqueness
public import PaperLib.Probability.SPDE.DampedStochasticConv
public import PaperLib.Probability.SPDE.DampedFeedbackCoupling
import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.SPDE.MildMomentGronwall

/-!
# Da Prato–Zabczyk & Ondreját Strong Well-Posedness Pillar for Globally Lipschitz SPDEs

This module introduces a single published megatheorem for globally state-Lipschitz semilinear
stochastic evolution equations with Burgers-type fractional-power drift and cylindrical Wiener
noise:

1. **`PaperLib.ProbabilityTheory.daPratoZabczyk_lipschitz_strong_wellPosedness`**: existence of a
   measurable Wiener-space solution functional `Φ : (ℕ → C(ℝ≥0, ℝ)) → C(ℝ≥0, H)` yielding a
   Burgers weak mild solution on every normal cylindrical Brownian space (Yamada–Watanabe /
   Ondreját representation), together with strong existence for globally state-Lipschitz
   progressive feedback perturbations driven by `L^p`-bounded forcing (`p > max (2/η₀) (1/(1-ϑ))`).
2. **Unconditional law uniqueness of normal cylindrical Brownian motions**
   (`PaperLib.ProbabilityTheory.law_eq_of_isNormalCylindricalBrownian`), proved under standard Lean
   axioms from finite-dimensional Gaussian marginals and infinite product independence.
3. **Unconditional standard-axiom base case and sharpness counterexample**:
   - `PaperLib.ProbabilityTheory.lipschitz_strong_wellPosedness_zero_coeffs` verifies the
     Wiener-space functional representation at zero coefficients (`bDrift = FDrift = σ = 0`).
   - `PaperLib.ProbabilityTheory.not_hasSamePathLaw_peano_nonLipschitz` shows that dropping the
     Lipschitz hypothesis breaks path-law uniqueness even for deterministic linear-growth drifts
     (`bDrift _ x = (2 * √|⟪x, b 0⟫_ℝ|) • b 0`, Peano non-uniqueness `0` vs `t^2 • b 0`).
4. **Corollaries eliminating two separate megatheorems**:
   - `PaperLib.ProbabilityTheory.lipschitz_pathLaw_unique_of_strong_wellPosedness` (path-law
     uniqueness across arbitrary probability spaces in universes `v` and `w`, combining `Φ`,
     `law_eq_of_isNormalCylindricalBrownian`, `isBurgersWeakMildSolution_ulift`, and
     `ae_eq_on_stoppingTime_of_lipschitz`).
   - `PaperLib.ProbabilityTheory.lipschitz_feedback_coupling_of_strong_wellPosedness` (strong
     unperturbed, feedback, and stopped-feedback mild solutions, stopping-time coincidence via
     `ae_eq_on_stoppingTime_of_lipschitz`, and the `lam`-damped mild difference equation via
     `damped_mildStochasticConv_of_zero` and `damped_variation_of_constants_diff`).

## References

- G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Encyclopedia
  of Mathematics and its Applications 152, Cambridge University Press, 2014, Chapter 7,
  Theorem 7.2, ISBN `978-1-107-05584-1`, DOI `10.1017/CBO9781107295513`.
- G. Da Prato, A. Debussche & R. Temam, "Stochastic Burgers' equation", *Nonlinear Differential
  Equations and Applications NoDEA* 1(4), 389–402, 1994, DOI `10.1007/BF01194987`.
- M. Ondreját, "Uniqueness for stochastic evolution equations in Banach spaces",
  *Dissertationes Mathematicae* 426, 2004, Theorem 2, DOI `10.4064/dm426-0-1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace

public section

namespace PaperLib.ProbabilityTheory

universe u v w

/-! ### 1. Canonical Path Map and Law Uniqueness of Normal Cylindrical Brownian Motions -/

section CylindricalBrownianLaw

/-- Canonical continuous-path map `ω ↦ (k ↦ (s ↦ β k s ω))` from a normal cylindrical Brownian
space into `ℕ → C(ℝ≥0, ℝ)`. -/
def cylindricalBrownianPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (ω : Ω) : ℕ → C(ℝ≥0, ℝ) :=
  fun k ↦ ⟨fun s ↦ β k s ω, hβ.continuous_path k ω⟩

/-- Evaluation of `cylindricalBrownianPath`. -/
theorem cylindricalBrownianPath_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (ω : Ω) (k : ℕ) (s : ℝ≥0) :
    cylindricalBrownianPath hβ ω k s = β k s ω := by
  rw [cylindricalBrownianPath]; rfl

/-- Each coordinate path `ω ↦ cylindricalBrownianPath hβ ω k` is measurable into `C(ℝ≥0, ℝ)`. -/
theorem measurable_cylindricalBrownianPath_coord {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (k : ℕ) :
    Measurable (fun ω ↦ cylindricalBrownianPath hβ ω k) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  exact (hβ.isCylindricalPreBrownian.adapted k s).mono (ℱ.le s) le_rfl

/-- The canonical continuous-path map `cylindricalBrownianPath hβ : Ω → (ℕ → C(ℝ≥0, ℝ))` is
measurable. -/
theorem measurable_cylindricalBrownianPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) :
    Measurable (cylindricalBrownianPath hβ) :=
  Measurable.of_eval (measurable_cylindricalBrownianPath_coord hβ)

/-- The coordinate path maps `k ↦ (ω ↦ cylindricalBrownianPath hβ ω k)` are mutually independent
under `P`. -/
theorem iIndepFun_cylindricalBrownianPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) :
    iIndepFun (fun k ω ↦ cylindricalBrownianPath hβ ω k) P := by
  have hcomap : ∀ k : ℕ,
      MeasurableSpace.comap (fun ω ↦ cylindricalBrownianPath hβ ω k)
        (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap (fun ω s ↦ β k s ω) MeasurableSpace.pi := fun k ↦ by
    have hborel : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
        ⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : C(ℝ≥0, ℝ) ↦ f t) inferInstance := by
      simp_rw [BorelSpace.measurable_eq (α := C(ℝ≥0, ℝ)), BorelSpace.measurable_eq (α := ℝ)]
      exact ContinuousMap.borel_eq_iSup_comap_eval
    rw [hborel, MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
    refine iSup_congr fun t ↦ ?_
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  rw [iIndepFun_iff]
  intro s f' hf'
  exact (iIndepFun_iff _ _ _).mp hβ.iIndepFun s fun k hk ↦ by
    have h1 := hf' k hk
    rwa [hcomap k] at h1

/-- **Uniqueness of the law of a normal cylindrical Brownian motion**: any two normal cylindrical
Brownian motions `(Ω₁, P₁, β₁)` and `(Ω₂, P₂, β₂)` induce the same Borel probability law on
`ℕ → C(ℝ≥0, ℝ)`. -/
theorem law_eq_of_isNormalCylindricalBrownian
    {Ω₁ : Type v} {Ω₂ : Type w} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {β₁ : ℕ → ℝ≥0 → Ω₁ → ℝ} {β₂ : ℕ → ℝ≥0 → Ω₂ → ℝ}
    (hβ₁ : IsNormalCylindricalBrownian ℱ₁ β₁ P₁)
    (hβ₂ : IsNormalCylindricalBrownian ℱ₂ β₂ P₂) :
    P₁.map (cylindricalBrownianPath hβ₁) = P₂.map (cylindricalBrownianPath hβ₂) := by
  have : IsProbabilityMeasure P₁ := hβ₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hβ₂.isProbabilityMeasure
  have h1 := (iIndepFun_cylindricalBrownianPath hβ₁).map_fun_eq_infinitePi_map
    (measurable_cylindricalBrownianPath_coord hβ₁)
  have h2 := (iIndepFun_cylindricalBrownianPath hβ₂).map_fun_eq_infinitePi_map
    (measurable_cylindricalBrownianPath_coord hβ₂)
  change P₁.map (fun ω k ↦ cylindricalBrownianPath hβ₁ ω k) =
    P₂.map (fun ω k ↦ cylindricalBrownianPath hβ₂ ω k)
  rw [h1, h2]
  congr 1
  ext k : 1
  have : IsProbabilityMeasure (P₁.map (fun ω ↦ cylindricalBrownianPath hβ₁ ω k)) :=
    ⟨by rw [Measure.map_apply (measurable_cylindricalBrownianPath_coord hβ₁ k) MeasurableSet.univ,
          preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I)
      (measurable_cylindricalBrownianPath_coord hβ₁ k),
    Measure.map_map (ContinuousMap.measurable_evalFinset I)
      (measurable_cylindricalBrownianPath_coord hβ₂ k)]
  have hcomp₁ : ContinuousMap.evalFinset I ∘ (fun ω ↦ cylindricalBrownianPath hβ₁ ω k) =
      fun ω ↦ I.restrict (fun x ↦ β₁ k x ω) := by
    ext ω i
    exact (ContinuousMap.evalFinset_apply I _ i).trans (cylindricalBrownianPath_apply hβ₁ ω k i)
  have hcomp₂ : ContinuousMap.evalFinset I ∘ (fun ω ↦ cylindricalBrownianPath hβ₂ ω k) =
      fun ω ↦ I.restrict (fun x ↦ β₂ k x ω) := by
    ext ω i
    exact (ContinuousMap.evalFinset_apply I _ i).trans (cylindricalBrownianPath_apply hβ₂ ω k i)
  rw [hcomp₁, hcomp₂]
  have hm₁ := ((hβ₁.isCylindricalPreBrownian.isPreBrownianReal k).hasLaw I).map_eq
  have hm₂ := ((hβ₂.isCylindricalPreBrownian.isPreBrownianReal k).hasLaw I).map_eq
  exact hm₁.trans hm₂.symm

end CylindricalBrownianLaw

/-! ### 2. Da Prato–Zabczyk & Ondreját Strong Well-Posedness Megatheorem -/

section StrongWellPosednessPillar

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- Strong well-posedness and Yamada–Watanabe / Ondreját Wiener-space functional representation
clause for globally state-Lipschitz Burgers-type semilinear SPDEs:
1. There exists a measurable functional `Φ : (ℕ → C(ℝ≥0, ℝ)) → C(ℝ≥0, H)` such that on every
   normal cylindrical Brownian space `(Ω, ℱ, P, β)`, `t, ω ↦ Φ (cylindricalBrownianPath hβ ω) t`
   is a Burgers weak mild solution starting at `x₀`.
2. For every globally state-Lipschitz Carathéodory progressive feedback drift `g` whose zero-state
   bound is locally dominated in `L^p(P)` with `p > max (2 / η₀) (1 / (1 - ϑ))`, there exists a
   feedback Burgers mild solution `Y` driven by `β` starting at `x₀`. -/
abbrev LipschitzStrongWellPosednessClause
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ : ℝ)
    (bDrift FDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H)) (x₀ : H) : Prop :=
  ∃ Φ : (ℕ → C(ℝ≥0, ℝ)) → C(ℝ≥0, H), Measurable Φ ∧
    ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P),
      IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
        e₀ ϑ bDrift FDrift σ x₀ (fun t ω ↦ Φ (cylindricalBrownianPath hβ ω) t) ∧
      ∀ {L_g p : ℝ}, 0 ≤ L_g → max (2 / η₀) (1 / (1 - ϑ)) < p →
        ∀ {g : ℝ≥0 → Ω → H → H},
          (∀ x : H, ∀ R : ℝ≥0, IsStronglyProgressiveOn ℱ R (fun s ω ↦ g s ω x)) →
          (∀ s ω x y, ‖g s ω x - g s ω y‖ ≤ L_g * ‖x - y‖) →
          (∃ M_g' : ℝ≥0 → Ω → ℝ,
            (∀ s ω x, ‖g s ω x‖ ≤ M_g' s ω + L_g * ‖x‖) ∧
            ∀ R : ℝ, 0 < R → ∃ M_R : Ω → ℝ,
              (∀ ω, 0 ≤ M_R ω) ∧ Integrable (fun ω ↦ M_R ω ^ p) P ∧
              ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ) ≤ R → M_g' s ω ≤ M_R ω) →
          ∃ Y : ℝ≥0 → Ω → H,
            IsFeedbackBurgersMildSolution ℱ P β b ev
              (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ
              (fun s ω ↦ g s ω (Y s ω)) x₀ Y

/-- **Da Prato–Zabczyk & Ondreját Strong Well-Posedness and Wiener-Space Functional Theorem for
Globally Lipschitz Semilinear SPDEs** (G. Da Prato & J. Zabczyk, *Stochastic Equations in
Infinite Dimensions*, 2nd ed., Cambridge University Press, 2014, Chapter 7, Theorem 7.2, ISBN
`978-1-107-05584-1`, DOI `10.1017/CBO9781107295513`; G. Da Prato, A. Debussche & R. Temam,
"Stochastic Burgers' equation", *NoDEA* 1(4), 389–402, 1994, DOI `10.1007/BF01194987`;
M. Ondreját, "Uniqueness for stochastic evolution equations in Banach spaces",
*Dissertationes Mathematicae* 426, 2004, Theorem 2, DOI `10.4064/dm426-0-1`). -/
megatheorem daPratoZabczyk_lipschitz_strong_wellPosedness [BorelSpace H] [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) (x₀ : H) :
    LipschitzStrongWellPosednessClause.{u, v} hemb ϑ bDrift FDrift σ x₀

end StrongWellPosednessPillar

/-! ### 3. Unconditional Standard-Axiom Base Case and Sharpness Counterexample -/

section BaseCaseAndSharpness

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- Unconditional standard-axiom base case of `daPratoZabczyk_lipschitz_strong_wellPosedness`:
at zero coefficients (`bDrift = 0`, `FDrift = 0`, `σ = 0`), the constant Wiener-space functional
`Φ _ := (t ↦ S(t) x₀)` is measurable and yields a Burgers weak mild solution on every normal
cylindrical Brownian space. -/
theorem lipschitz_strong_wellPosedness_zero_coeffs
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) (ϑ : ℝ) (x₀ : H) :
    ∃ Φ : (ℕ → C(ℝ≥0, ℝ)) → C(ℝ≥0, H), Measurable Φ ∧
      ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P),
        IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          e₀ ϑ 0 0 0 x₀ (fun t ω ↦ Φ (cylindricalBrownianPath hβ ω) t) := by
  let hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  let orbit : C(ℝ≥0, H) :=
    ⟨fun t ↦ b.spectralSemigroupOp ev hev (t : ℝ) x₀,
      (b.continuous_spectralSemigroupOp_real_apply ev hev x₀).comp NNReal.continuous_coe⟩
  refine ⟨fun _ ↦ orbit, measurable_const, fun hβ ↦ ?_⟩
  rw [isBurgersWeakMildSolution_iff]
  refine ⟨hβ, fun _ ↦ stronglyMeasurable_const, fun _ ↦ orbit.continuous,
    0, ?_, fun t ↦ Eventually.of_forall fun _ ↦ ?_⟩
  · simpa [Pi.zero_def] using isMildStochasticConv_zero hβ b ev e₀ 0
  · have hburg0 : burgersConvOp b ev hev ϑ 0 (fun _ ↦ (0 : H)) (t : ℝ) = 0 := by
      simpa [Pi.zero_def] using burgersConvOp_zero_fun b ev hev ϑ 0 (t : ℝ)
    simp [orbit, hburg0]

/-- Unconditional standard-axiom sharpness counterexample for
`daPratoZabczyk_lipschitz_strong_wellPosedness` and path-law uniqueness: if the global Lipschitz
hypothesis is dropped, then even for a deterministic (`FDrift = 0`, `σ = 0`) continuous drift with
linear growth `HasLinearGrowth 2 bDrift` (the Peano non-uniqueness drift
`bDrift _ x = (2 * √|⟪x, b 0⟫_ℝ|) • b 0` with `ev 0 = 0`, `x₀ = 0`), there exist two deterministic
Burgers weak mild solutions `X₁ ≡ 0` and `X₂ t _ = (t : ℝ) ^ 2 • b 0` on the same normal
cylindrical Brownian space whose path laws are distinct (`¬ HasSamePathLaw`). -/
theorem not_hasSamePathLaw_peano_nonLipschitz [MeasurableSpace H] [BorelSpace H]
    (hev : ∀ k, 0 ≤ ev k) (hev0 : ev 0 = 0) (ϑ : ℝ)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P) :
    let bPeano : ℝ → H → H := fun _ x ↦ (2 * Real.sqrt (abs ⟪x, b 0⟫_ℝ)) • b 0
    Measurable (Function.uncurry bPeano) ∧ HasLinearGrowth 2 bPeano ∧
      ∃ (X₁ X₂ : ℝ≥0 → Ω → H)
        (h₁ : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bPeano 0 0 0 X₁)
        (h₂ : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bPeano 0 0 0 X₂),
        ¬ HasSamePathLaw P X₁ (isBurgersWeakMildSolution_iff.mp h₁).2.2.1
            P X₂ (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 := by
  intro bPeano
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hb_cont : Continuous (Function.uncurry bPeano) := by
    have hinner : Continuous (fun q : ℝ × H ↦ ⟪q.2, b 0⟫_ℝ) :=
      ((innerSL ℝ (b 0)).continuous.comp continuous_snd).congr fun _ ↦ real_inner_comm _ _
    exact (continuous_const.mul (Real.continuous_sqrt.comp hinner.abs)).smul continuous_const
  have hb_meas : Measurable (Function.uncurry bPeano) := hb_cont.measurable
  have hb_growth : HasLinearGrowth 2 bPeano := by
    refine hasLinearGrowth_iff.mpr ⟨by norm_num, fun _ _ x ↦ ?_⟩
    dsimp [bPeano]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), b.orthonormal.1 0, mul_one]
    have hsq : Real.sqrt |⟪x, b 0⟫_ℝ| ≤ 1 + |⟪x, b 0⟫_ℝ| := by
      rcases le_total |⟪x, b 0⟫_ℝ| 1 with hle | hge
      · exact (Real.sqrt_le_one.mpr hle).trans (by linarith [abs_nonneg ⟪x, b 0⟫_ℝ])
      · have h1 : Real.sqrt |⟪x, b 0⟫_ℝ| ≤ |⟪x, b 0⟫_ℝ| :=
          (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
        linarith
    have hcs : |⟪x, b 0⟫_ℝ| ≤ ‖x‖ := by
      simpa [b.orthonormal.1 0] using abs_real_inner_le_norm x (b 0)
    linarith
  let X₁ : ℝ≥0 → Ω → H := fun _ _ ↦ 0
  let X₂ : ℝ≥0 → Ω → H := fun t _ ↦ ((t : ℝ) ^ 2) • b 0
  have hI0 : IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ (0 : ℝ → H → H₀ →L[ℝ] H) (s : ℝ)
      (X₁ s ω)) 0 := by
    simpa [Pi.zero_def] using isMildStochasticConv_zero hβ b ev e₀ 0
  have hI0' : IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ (0 : ℝ → H → H₀ →L[ℝ] H) (s : ℝ)
      (X₂ s ω)) 0 := by
    simpa [Pi.zero_def] using isMildStochasticConv_zero hβ b ev e₀ 0
  have hburg0 : ∀ t : ℝ≥0, burgersConvOp b ev hev ϑ 0 (fun _ ↦ (0 : H)) (t : ℝ) = 0 := fun t ↦ by
    simpa [Pi.zero_def] using burgersConvOp_zero_fun b ev hev ϑ 0 (t : ℝ)
  have h₁ : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bPeano 0 0 0 X₁ := by
    rw [isBurgersWeakMildSolution_iff]
    refine ⟨hβ, fun _ ↦ stronglyMeasurable_const, fun _ ↦ continuous_const, 0, hI0,
      fun t ↦ Eventually.of_forall fun _ ↦ ?_⟩
    simp [X₁, bPeano, hburg0 t]
  have h₂ : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bPeano 0 0 0 X₂ := by
    rw [isBurgersWeakMildSolution_iff]
    refine ⟨hβ, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ ((continuous_pow 2).comp NNReal.continuous_coe).smul continuous_const,
      0, hI0', fun t ↦ Eventually.of_forall fun ω ↦ ?_⟩
    simp only [map_zero, zero_add, Pi.zero_apply, hburg0 t, add_zero]
    have hcongr : (∫ s in Ioo (0 : ℝ) (t : ℝ),
        b.spectralSemigroupOp ev hev ((t : ℝ) - s) (bPeano s (X₂ s.toNNReal ω))) =
        ∫ s in Ioo (0 : ℝ) (t : ℝ), (2 * s) • b 0 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hs.1.le
      have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2.le
      dsimp [bPeano, X₂]
      rw [max_eq_left hs0, real_inner_smul_left, real_inner_self_eq_norm_sq,
        b.orthonormal.1 0, one_pow, mul_one, abs_of_nonneg (sq_nonneg s),
        Real.sqrt_sq hs0, map_smul, b.spectralSemigroupOp_apply_basis,
        max_eq_left hts, hev0, neg_zero, zero_mul, Real.exp_zero, one_smul]
    rw [hcongr, integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le t.coe_nonneg]
    have hftc : ∫ s in (0 : ℝ)..(t : ℝ), (2 * s) = (t : ℝ) ^ 2 := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x) x := fun x _ ↦ by
        simpa [pow_one] using hasDerivAt_pow 2 x
      have hint : IntervalIntegrable (fun s : ℝ ↦ 2 * s) volume 0 (t : ℝ) :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 (t : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
    rw [hftc]
  refine ⟨hb_meas, hb_growth, X₁, X₂, h₁, h₂, fun hsame ↦ ?_⟩
  have hlaw : pathLaw P X₁ (isBurgersWeakMildSolution_iff.mp h₁).2.2.1 =
      pathLaw P X₂ (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 := hasSamePathLaw_iff.mp hsame
  have h1_eq : (pathLaw P X₁ (isBurgersWeakMildSolution_iff.mp h₁).2.2.1).map
        (fun f : C(ℝ≥0, H) ↦ f 1) =
      (pathLaw P X₂ (isBurgersWeakMildSolution_iff.mp h₂).2.2.1).map
        (fun f : C(ℝ≥0, H) ↦ f 1) := congrArg (Measure.map (fun f : C(ℝ≥0, H) ↦ f 1)) hlaw
  have hev_m : Measurable (fun f : C(ℝ≥0, H) ↦ f 1) := ContinuousMap.measurable_eval 1
  have hm1 : Measurable (fun ω : Ω ↦
      (⟨fun t ↦ X₁ t ω, (isBurgersWeakMildSolution_iff.mp h₁).2.2.1 ω⟩ : C(ℝ≥0, H))) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ ↦ measurable_const
  have hm2 : Measurable (fun ω : Ω ↦
      (⟨fun t ↦ X₂ t ω, (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 ω⟩ : C(ℝ≥0, H))) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ ↦ measurable_const
  rw [pathLaw_def, pathLaw_def, Measure.map_map hev_m hm1, Measure.map_map hev_m hm2] at h1_eq
  have hdir1 : P.map ((fun f : C(ℝ≥0, H) ↦ f 1) ∘ fun ω ↦
      ⟨fun t ↦ X₁ t ω, (isBurgersWeakMildSolution_iff.mp h₁).2.2.1 ω⟩) = Measure.dirac (0 : H) := by
    have : ((fun f : C(ℝ≥0, H) ↦ f 1) ∘ fun ω ↦
        ⟨fun t ↦ X₁ t ω, (isBurgersWeakMildSolution_iff.mp h₁).2.2.1 ω⟩) = fun _ ↦ (0 : H) := rfl
    rw [this, Measure.map_const, measure_univ, one_smul]
  have hdir2 : P.map ((fun f : C(ℝ≥0, H) ↦ f 1) ∘ fun ω ↦
      ⟨fun t ↦ X₂ t ω, (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 ω⟩) =
      Measure.dirac (b 0) := by
    have : ((fun f : C(ℝ≥0, H) ↦ f 1) ∘ fun ω ↦
        ⟨fun t ↦ X₂ t ω, (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 ω⟩) = fun _ ↦ b 0 := by
      ext ω; simp [X₂]
    rw [this, Measure.map_const, measure_univ, one_smul]
  rw [hdir1, hdir2] at h1_eq
  have h0_eval := congrArg (fun μ : Measure H ↦ μ {(0 : H)}) h1_eq
  rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Measure.dirac_apply' _ (MeasurableSet.singleton _)] at h0_eval
  have hb0_ne : b 0 ≠ (0 : H) := fun h ↦ by
    have hnorm := b.orthonormal.1 0
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  simp [Set.indicator_of_mem, Set.indicator_of_notMem, hb0_ne] at h0_eval

end BaseCaseAndSharpness

/-! ### 4. Reduction of Path-Law Uniqueness and Feedback Coupling to Strong Well-Posedness -/

section Corollaries

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- **Path-law uniqueness for globally state-Lipschitz Burgers-type SPDEs** derived from
`daPratoZabczyk_lipschitz_strong_wellPosedness`, `law_eq_of_isNormalCylindricalBrownian`,
`isBurgersWeakMildSolution_ulift`, and `ae_eq_on_stoppingTime_of_lipschitz`. -/
@[megatheorem_corollary]
theorem lipschitz_pathLaw_unique_of_strong_wellPosedness [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω₁ : Type v} {Ω₂ : Type w} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {β₁ : ℕ → ℝ≥0 → Ω₁ → ℝ} {β₂ : ℕ → ℝ≥0 → Ω₂ → ℝ} {x₀ : H}
    {X₁ : ℝ≥0 → Ω₁ → H} {X₂ : ℝ≥0 → Ω₂ → H}
    (h₁ : IsBurgersWeakMildSolution ℱ₁ P₁ β₁ b ev
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X₁)
    (h₂ : IsBurgersWeakMildSolution ℱ₂ P₂ β₂ b ev
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X₂) :
    HasSamePathLaw P₁ X₁ (isBurgersWeakMildSolution_iff.mp h₁).2.2.1
      P₂ X₂ (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  have : IsProbabilityMeasure P₁ := (isBurgersWeakMildSolution_iff.mp h₁).1.isProbabilityMeasure
  obtain ⟨Φ, hΦ_meas, hΦ⟩ := daPratoZabczyk_lipschitz_strong_wellPosedness.{u, max v w} hemb
    hϑ hM hL hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm x₀
  -- Lift both solutions to the common universe `max v w`
  obtain ⟨ℱ₁', P₁', h₁', hlaw₁'⟩ := isBurgersWeakMildSolution_ulift.{u, v, w} h₁
  obtain ⟨ℱ₂', P₂', h₂', hlaw₂'⟩ := isBurgersWeakMildSolution_ulift.{u, w, v} h₂
  -- Helper: any Burgers weak mild solution in universe `max v w` agrees a.s. with `Φ ∘ W`
  have hpath_eq : ∀ {Ω : Type (max v w)} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
      {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → H}
      (hX : IsBurgersWeakMildSolution ℱ P β b ev
        (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ X),
      pathLaw P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1 =
        (P.map (cylindricalBrownianPath (isBurgersWeakMildSolution_iff.mp hX).1)).map Φ := by
    intro Ω mΩ ℱ P β X hX
    have hβ := (isBurgersWeakMildSolution_iff.mp hX).1
    have hΦ_sol := (hΦ hβ).1
    have hfb_zero : ∀ {Y : ℝ≥0 → Ω → H},
        IsBurgersWeakMildSolution ℱ P β b ev
          (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ x₀ Y →
        IsFeedbackBurgersMildSolution ℱ P β b ev
          (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ
          (0 : ℝ≥0 → Ω → H) x₀ Y := fun hY ↦ by
      rw [isFeedbackBurgersMildSolution_iff]
      rcases isBurgersWeakMildSolution_iff.mp hY with ⟨h1, h2, h3, I, hI, hmild⟩
      exact ⟨h1, h2, h3, I, hI, fun t ↦ by simpa using hmild t⟩
    have hzero_int : ∀ T : ℝ, ∀ ω : Ω,
        AEStronglyMeasurable (fun s : ℝ ↦ (0 : ℝ≥0 → Ω → H) s.toNNReal ω)
          (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s : ℝ ↦ ‖(0 : ℝ≥0 → Ω → H) s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume :=
      fun _ _ ↦ ⟨aestronglyMeasurable_const, by simp⟩
    have hae_nat : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ ((n : ℝ) + 1).toNNReal →
        X t ω = Φ (cylindricalBrownianPath hβ ω) t := fun n ↦
      ae_eq_on_stoppingTime_of_lipschitz hemb hϑ hM hL le_rfl (T := (n : ℝ) + 1) (by positivity)
        hb_meas hF_meas hσ_meas hb hF hbL hFL hσL hsymm (hfb_zero hX) (hfb_zero hΦ_sol)
        (hzero_int _) (hzero_int _) (fun _ ↦ le_rfl)
        (fun _ _ ↦ MeasurableSet.const _)
        (Eventually.of_forall fun _ _ _ _ ↦ by simp)
    have hae_all : ∀ᵐ ω ∂P,
        (⟨fun t ↦ X t ω, (isBurgersWeakMildSolution_iff.mp hX).2.2.1 ω⟩ : C(ℝ≥0, H)) =
        Φ (cylindricalBrownianPath hβ ω) := by
      filter_upwards [ae_all_iff.mpr hae_nat] with ω hω
      ext t
      obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
      exact hω n t (Real.le_toNNReal_iff_coe_le (by positivity) |>.mpr (by linarith))
    rw [pathLaw_def, Measure.map_congr hae_all]
    exact (Measure.map_map hΦ_meas (measurable_cylindricalBrownianPath hβ)).symm
  have hlaw_lifted :
      pathLaw P₁' (fun t ω' ↦ X₁ t ω'.down) (isBurgersWeakMildSolution_iff.mp h₁').2.2.1 =
      pathLaw P₂' (fun t ω' ↦ X₂ t ω'.down) (isBurgersWeakMildSolution_iff.mp h₂').2.2.1 := by
    rw [hpath_eq h₁', hpath_eq h₂',
      law_eq_of_isNormalCylindricalBrownian
        (isBurgersWeakMildSolution_iff.mp h₁').1 (isBurgersWeakMildSolution_iff.mp h₂').1]
  have hmeas₁ : Measurable (fun ω ↦
      (⟨fun t ↦ X₁ t ω, (isBurgersWeakMildSolution_iff.mp h₁).2.2.1 ω⟩ : C(ℝ≥0, H))) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (((isBurgersWeakMildSolution_iff.mp h₁).2.1 t).mono (ℱ₁.le t)).measurable
  refine hasSamePathLaw_of_forall_pathLawOn_eq
    (isBurgersWeakMildSolution_iff.mp h₁).2.2.1
    (isBurgersWeakMildSolution_iff.mp h₂).2.2.1 hmeas₁ fun T _ ↦ ?_
  rw [← hlaw₁' T, ← hlaw₂' T, pathLawOn_def, pathLawOn_def, hlaw_lifted]

/-- **Strong feedback coupling and damped mild difference theorem** derived from
`daPratoZabczyk_lipschitz_strong_wellPosedness`, `ae_eq_on_stoppingTime_of_lipschitz`,
`damped_mildStochasticConv_of_zero`, and `damped_variation_of_constants_diff`. -/
@[megatheorem_corollary]
theorem lipschitz_feedback_coupling_of_strong_wellPosedness [CompleteSpace H₀]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x)) :
    ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {β : ℕ → ℝ≥0 → Ω → ℝ}, IsNormalCylindricalBrownian ℱ β P →
      ∀ (x₀ : H) {lam : ℝ}, 0 ≤ lam →
      ∀ {Z : ℝ≥0 → Ω → H}, StronglyAdapted ℱ Z → (∀ ω, Continuous (fun t : ℝ≥0 ↦ Z t ω)) →
      (∃ p : ℝ, max (2 / η₀) (1 / (1 - ϑ)) < p ∧
        ∀ R : ℝ, 0 < R →
          Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖Z t ω‖) '' Iic R.toNNReal)) ^ p) P) →
      ∀ {T : ℝ≥0} {τ : Ω → ℝ≥0}, (∀ ω, τ ω ≤ T) →
        (∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) →
        ∃ (X_unpert Y_fb Y_stop : ℝ≥0 → Ω → H),
          IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
            e₀ ϑ bDrift FDrift σ x₀ X_unpert ∧
          IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
            e₀ ϑ bDrift FDrift σ (fun s ω ↦ lam • (Z s ω - Y_fb s ω)) x₀ Y_fb ∧
          IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
            e₀ ϑ bDrift FDrift σ
            (fun s ω ↦ if s ≤ τ ω then lam • (Z s ω - Y_stop s ω) else 0) x₀ Y_stop ∧
          (∀ᵐ ω ∂P, ∀ t ≤ τ ω, Y_stop t ω = Y_fb t ω) ∧
          ∀ {b₀ F₀ : ℝ → H → H} {σ₀ : ℝ → H → (H₀ →L[ℝ] H)} {M₀_g : ℝ} {z₀ : H},
            Measurable (Function.uncurry b₀) →
            Measurable (Function.uncurry F₀) →
            HasLinearGrowth M₀_g b₀ →
            HasLinearGrowth M₀_g F₀ →
            IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
              e₀ ϑ b₀ F₀ σ₀ z₀ Z →
            ∃ I_diff : ℝ≥0 → Ω → H,
              IsMildStochasticConv ℱ P β b ev e₀ lam
                (fun s ω ↦ σ₀ (s : ℝ) (Z s ω) - σ (s : ℝ) (Y_fb s ω)) I_diff ∧
              ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
                Z t ω - Y_fb t ω =
                  Real.exp (-lam * (t : ℝ)) •
                    b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
                      t (z₀ - x₀) +
                  (∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) •
                    b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
                      ((t : ℝ) - s) (b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω))) +
                  burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ lam
                    (fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)) t +
                  I_diff t ω := by
  intro Ω mΩ ℱ P β hβ x₀ lam hlam Z hZ_ad hZ_ct ⟨p, hp, hZ_mom⟩ T τ hτ_le hτ_stop
  have hemb' := isSpectralEmbedding_iff.mp hemb
  have hη₀_pos : 0 < η₀ := (hasSpectralSummabilityGap_iff ev c η₀).mp hemb'.1 |>.2.1
  have hp_pos : 0 < p := lt_trans (lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / η₀)
    (le_max_left _ _)) hp
  obtain ⟨Φ, _, hΦ⟩ := daPratoZabczyk_lipschitz_strong_wellPosedness.{u, v} hemb
    hϑ hM hL hb_meas hF_meas hσ_meas hb hF hσ hbL hFL hσL hsymm x₀
  obtain ⟨hX_unpert, hfb_exist⟩ := hΦ hβ
  -- Common zero-state dominating bound M_g' s ω = lam * ‖Z s ω‖
  have hM_bound : ∀ R : ℝ, 0 < R →
      ∃ M_R : Ω → ℝ, (∀ ω, 0 ≤ M_R ω) ∧ Integrable (fun ω ↦ M_R ω ^ p) P ∧
        ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ) ≤ R → lam * ‖Z s ω‖ ≤ M_R ω := fun R hR ↦ by
    let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Z t ω‖) '' Iic R.toNNReal)
    have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ by
      have hcomp : IsCompact (Iic R.toNNReal) := by rw [← Set.Icc_bot]; exact isCompact_Icc
      exact (norm_nonneg (Z 0 ω)).trans
        (le_csSup (hcomp.image (hZ_ct ω).norm).bddAbove
          ⟨0, Set.mem_Iic.mpr zero_le, rfl⟩)
    refine ⟨fun ω ↦ lam * S ω, fun ω ↦ mul_nonneg hlam (hS_nn ω), ?_,
      Eventually.of_forall fun ω s hs ↦ ?_⟩
    · have heq : (fun ω ↦ (lam * S ω) ^ p) = fun ω ↦ lam ^ p * (S ω) ^ p := by
        ext ω; exact Real.mul_rpow hlam (hS_nn ω)
      rw [heq]
      exact (hZ_mom R hR).const_mul (lam ^ p)
    · have hcomp : IsCompact (Iic R.toNNReal) := by rw [← Set.Icc_bot]; exact isCompact_Icc
      exact mul_le_mul_of_nonneg_left
        (le_csSup (hcomp.image (hZ_ct ω).norm).bddAbove
          ⟨s, (Real.le_toNNReal_iff_coe_le hR.le).mpr hs, rfl⟩) hlam
  -- 1. Construct Y_fb with g₁ s ω x = lam • (Z s ω - x)
  have hg₁_prog : ∀ x : H, ∀ R : ℝ≥0,
      IsStronglyProgressiveOn ℱ R (fun s ω ↦ lam • (Z s ω - x)) := fun x R ↦ by
    have hZ_prog : IsStronglyProgressiveOn ℱ R Z :=
      isStronglyProgressiveOn_of_continuousOn (fun s _ ↦ hZ_ad s)
        (fun ω ↦ (hZ_ct ω).continuousOn)
    intro t ht
    exact ((hZ_prog t ht).sub stronglyMeasurable_const).const_smul lam
  have hg₁_lip : ∀ s ω (x y : H),
      ‖lam • (Z s ω - x) - lam • (Z s ω - y)‖ ≤ lam * ‖x - y‖ := fun s ω x y ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam]
    have : Z s ω - x - (Z s ω - y) = -(x - y) := by abel
    rw [this, norm_neg]
  have hg₁_growth : ∃ M_g' : ℝ≥0 → Ω → ℝ,
      (∀ s ω (x : H), ‖lam • (Z s ω - x)‖ ≤ M_g' s ω + lam * ‖x‖) ∧
      ∀ R : ℝ, 0 < R → ∃ M_R : Ω → ℝ,
        (∀ ω, 0 ≤ M_R ω) ∧ Integrable (fun ω ↦ M_R ω ^ p) P ∧
        ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ) ≤ R → M_g' s ω ≤ M_R ω :=
    ⟨fun s ω ↦ lam * ‖Z s ω‖, fun s ω x ↦ by
      rw [norm_smul, Real.norm_of_nonneg hlam, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hlam, hM_bound⟩
  obtain ⟨Y_fb, hY_fb⟩ := hfb_exist hlam hp hg₁_prog hg₁_lip hg₁_growth
  -- 2. Construct Y_stop with g₂ s ω x = if s ≤ τ ω then lam • (Z s ω - x) else 0
  have hτ_stop_all : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | τ ω ≤ t} := fun t ↦ by
    by_cases htT : t ≤ T
    · exact hτ_stop t htT
    · have huniv : {ω | τ ω ≤ t} = Set.univ := by
        ext ω; simp [(hτ_le ω).trans (le_of_not_ge htT)]
      rw [huniv]; exact MeasurableSet.univ
  have hg₂_prog : ∀ x : H, ∀ R : ℝ≥0,
      IsStronglyProgressiveOn ℱ R (fun s ω ↦ if s ≤ τ ω then lam • (Z s ω - x) else 0) :=
    fun x R ↦ isStronglyProgressiveOn_indicator_le_stop (hg₁_prog x R) (fun t _ ↦ hτ_stop_all t)
  have hg₂_lip : ∀ s ω (x y : H),
      ‖(if s ≤ τ ω then lam • (Z s ω - x) else 0) -
        (if s ≤ τ ω then lam • (Z s ω - y) else 0)‖ ≤ lam * ‖x - y‖ := fun s ω x y ↦ by
    by_cases hs : s ≤ τ ω
    · simp only [hs, ↓reduceIte]; exact hg₁_lip s ω x y
    · simp only [hs, ↓reduceIte, sub_self, norm_zero]; exact mul_nonneg hlam (norm_nonneg _)
  have hg₂_growth : ∃ M_g' : ℝ≥0 → Ω → ℝ,
      (∀ s ω (x : H), ‖if s ≤ τ ω then lam • (Z s ω - x) else 0‖ ≤ M_g' s ω + lam * ‖x‖) ∧
      ∀ R : ℝ, 0 < R → ∃ M_R : Ω → ℝ,
        (∀ ω, 0 ≤ M_R ω) ∧ Integrable (fun ω ↦ M_R ω ^ p) P ∧
        ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ) ≤ R → M_g' s ω ≤ M_R ω :=
    ⟨fun s ω ↦ lam * ‖Z s ω‖, fun s ω x ↦ by
      by_cases hs : s ≤ τ ω
      · simp only [hs, ↓reduceIte]
        rw [norm_smul, Real.norm_of_nonneg hlam, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hlam
      · simp only [hs, ↓reduceIte, norm_zero]; positivity, hM_bound⟩
  obtain ⟨Y_stop, hY_stop⟩ := hfb_exist hlam hp hg₂_prog hg₂_lip hg₂_growth
  -- 3. Stopping-time coincidence Y_stop = Y_fb on [0, τ] via ae_eq_on_stoppingTime_of_lipschitz
  have hcoinc : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, Y_stop t ω = Y_fb t ω := by
    let T_r : ℝ := (T : ℝ) + 1
    have hT_r : 0 < T_r := by dsimp [T_r]; positivity
    have hτ_le' : ∀ ω, τ ω ≤ T_r.toNNReal := fun ω ↦
      (Real.le_toNNReal_iff_coe_le hT_r.le).mpr (by
        have h1 : (τ ω : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (hτ_le ω)
        dsimp [T_r]; linarith)
    have hY_stop_ct := (isFeedbackBurgersMildSolution_iff.mp hY_stop).2.2.1
    have hY_fb_ct := (isFeedbackBurgersMildSolution_iff.mp hY_fb).2.2.1
    have hh_fb_int : ∀ ω, AEStronglyMeasurable
        (fun s : ℝ ↦ lam • (Z s.toNNReal ω - Y_fb s.toNNReal ω)) (volume.restrict (Ioo 0 T_r)) ∧
        IntegrableOn (fun s : ℝ ↦ ‖lam • (Z s.toNNReal ω - Y_fb s.toNNReal ω)‖ ^ (2 : ℝ))
          (Ioo 0 T_r) volume := fun ω ↦ by
      have hc : Continuous (fun s : ℝ ↦ lam • (Z s.toNNReal ω - Y_fb s.toNNReal ω)) :=
        (((hZ_ct ω).sub (hY_fb_ct ω)).const_smul lam).comp continuous_real_toNNReal
      exact ⟨hc.aestronglyMeasurable,
        ((hc.norm.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2))).continuousOn
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)⟩
    have hh_stop_int : ∀ ω, AEStronglyMeasurable
        (fun s : ℝ ↦ if s.toNNReal ≤ τ ω then
          lam • (Z s.toNNReal ω - Y_stop s.toNNReal ω) else 0) (volume.restrict (Ioo 0 T_r)) ∧
        IntegrableOn (fun s : ℝ ↦ ‖if s.toNNReal ≤ τ ω then
          lam • (Z s.toNNReal ω - Y_stop s.toNNReal ω) else 0‖ ^ (2 : ℝ))
          (Ioo 0 T_r) volume := fun ω ↦ by
      have hc : Continuous (fun s : ℝ ↦ lam • (Z s.toNNReal ω - Y_stop s.toNNReal ω)) :=
        (((hZ_ct ω).sub (hY_stop_ct ω)).const_smul lam).comp continuous_real_toNNReal
      have hmset : MeasurableSet {s : ℝ | s.toNNReal ≤ τ ω} :=
        measurableSet_le continuous_real_toNNReal.measurable measurable_const
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ if s.toNNReal ≤ τ ω then
          lam • (Z s.toNNReal ω - Y_stop s.toNNReal ω) else 0) (volume.restrict (Ioo 0 T_r)) :=
        hc.aestronglyMeasurable.piecewise hmset.nullMeasurableSet aestronglyMeasurable_const
      have hdom : IntegrableOn (fun s : ℝ ↦ ‖lam • (Z s.toNNReal ω - Y_stop s.toNNReal ω)‖ ^
          (2 : ℝ)) (Ioo 0 T_r) volume :=
        (hc.norm.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2))).continuousOn
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      refine ⟨hsm, hdom.mono' (hsm.norm.aemeasurable.pow_const (2 : ℝ)).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ ?_)⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hs : s.toNNReal ≤ τ ω
      · simp [hs]
      · simp only [hs, ↓reduceIte, norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.rpow_nonneg (norm_nonneg _) _
    exact ae_eq_on_stoppingTime_of_lipschitz hemb hϑ hM hL hlam hT_r hb_meas hF_meas hσ_meas
      hb hF hbL hFL hσL hsymm hY_stop hY_fb hh_stop_int hh_fb_int hτ_le'
      (fun t _ ↦ hτ_stop_all t)
      (Eventually.of_forall fun ω s _ hs ↦ by
        simp only [hs, ↓reduceIte]
        exact hg₁_lip s.toNNReal ω (Y_stop s.toNNReal ω) (Y_fb s.toNNReal ω))
  -- 4. Package unperturbed, feedback, stopped-feedback solutions and damped difference equation
  refine ⟨fun t ω ↦ Φ (cylindricalBrownianPath hβ ω) t, Y_fb, Y_stop,
    hX_unpert, hY_fb, hY_stop, hcoinc, ?_⟩
  intro b₀ F₀ σ₀ M₀_g z₀ hb₀_meas hF₀_meas hb₀ hF₀ hZ_sol
  rcases isBurgersWeakMildSolution_iff.mp hZ_sol with ⟨_, _, _, I_Z, hIZ_conv, hmildZ⟩
  rcases isFeedbackBurgersMildSolution_iff.mp hY_fb with ⟨_, _, hY_ct, I_Y, hIY_conv, hmildY⟩
  let M' : ℝ := max M_g M₀_g
  have hM' : 0 < M' := lt_of_lt_of_le hM (le_max_left _ _)
  have hgrow_mono : ∀ {f : ℝ → H → H} {M₁ M₂ : ℝ},
      M₁ ≤ M₂ → HasLinearGrowth M₁ f → HasLinearGrowth M₂ f := fun hle hf ↦
    hasLinearGrowth_iff.mpr ⟨lt_of_lt_of_le (hasLinearGrowth_iff.mp hf).1 hle, fun t ht x ↦
      ((hasLinearGrowth_iff.mp hf).2 t ht x).trans
        (mul_le_mul_of_nonneg_right hle (by linarith [norm_nonneg x]))⟩
  have hsub_conv := isMildStochasticConv_sub hβ hIZ_conv hIY_conv
  have hI_diff_conv :=
    damped_mildStochasticConv_of_zero hβ (hev := hemb'.1.nonneg_at) hlam hsub_conv
  have hdiff_eq := damped_variation_of_constants_diff hemb hϑ hM' hlam
    hb₀_meas hF₀_meas hb_meas hF_meas
    (hgrow_mono (le_max_right _ _) hb₀) (hgrow_mono (le_max_right _ _) hF₀)
    (hgrow_mono (le_max_left _ _) hb) (hgrow_mono (le_max_left _ _) hF)
    hZ_ct hY_ct hIZ_conv hIY_conv hmildZ hmildY
  exact ⟨dampedMildConv b ev hemb'.1.nonneg_at lam (fun t ω ↦ I_Z t ω - I_Y t ω),
    hI_diff_conv, hdiff_eq⟩

end Corollaries

end PaperLib.ProbabilityTheory
