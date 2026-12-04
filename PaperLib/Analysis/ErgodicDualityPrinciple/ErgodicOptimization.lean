module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.ErgodicDualityPrinciple.BirkhoffEnvelope
import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality

/-!
# Unified Ergodic Optimization Duality and Oxtoby–Lorentz Uniform Ergodic Equivalence

Given a continuous self-map `τ : C(X, X)` and a continuous real-valued observable `f : C(X, ℝ)` on
a nonempty compact Hausdorff Borel space `X`, this file unifies the topological semi-group orbit
and subadditive Birkhoff-gauge identities of `BirkhoffEnvelope` with the Riesz–Markov–Kakutani and
weak-star Krein–Milman ergodic measure attainment theorems of `MeasureDuality`.

Eliminating intermediate order-unit cohomological envelopes for downstream callers, we establish:
1. **Direct five-way ergodic optimization duality** (both upper and lower forms), equating the
   supremum (respectively infimum) of `∫ x, f x ∂μ` over all `τ`-invariant Borel probability
   measures with the supremum (respectively infimum) over ergodic Borel probability measures, the
   cohomological coboundary inf-sup (respectively sup-inf) variational value over `g : C(X, ℝ)`,
   the finite-horizon spatial Birkhoff inf-sup (respectively sup-inf) over `n ≥ 1`, the spatial
   extremum of pointwise `Filter.limsup` (respectively `Filter.liminf`) of Birkhoff averages, and
   the `n → ∞` limit of uniform spatial suprema (respectively infima) of Birkhoff averages.
2. **Joint primal–dual saddle attainment**, producing simultaneously an ergodic regular
   `τ`-invariant Borel probability measure `μ` and a calibrated initial point `x_star : X` whose
   finite-horizon Birkhoff averages bound `∫ x, f x ∂μ` from above at every positive horizon `n ≠ 0`
   and converge to `∫ x, f x ∂μ = inf_{g ∈ C(X, ℝ)} sup_{x ∈ X} (f x + g (τ x) - g x)` as `n → ∞`.
3. **Oxtoby–Lorentz five-way uniform ergodic equivalence**, packaged both as `List.TFAE` and as
   direct pairwise `iff` theorems equating uniform Cesàro convergence of `birkhoffAverage ℝ τ f n`
   to `c`, pointwise Cesàro convergence to `c` everywhere on `X`, constant integral `c` against all
   `τ`-invariant probability measures, constant integral `c` against all ergodic probability
   measures, and uniform coboundary approximation of `f - c` on `X`.

## Main declarations

* `MeasureTheory.sSup_integral_measurePreserving_eq_sSup_integral_ergodic`,
  `MeasureTheory.sSup_integral_measurePreserving_eq_sInf_coboundary_ciSup`,
  `MeasureTheory.sSup_integral_measurePreserving_eq_sInf_ciSup_birkhoffAverage`,
  `MeasureTheory.sSup_integral_measurePreserving_eq_sSup_limsup_birkhoffAverage`,
  `MeasureTheory.tendsto_ciSup_birkhoffAverage_sSup_integral_ergodic`: direct five-way upper
  ergodic optimization duality equalities and Fekete limit theorem.
* `MeasureTheory.sInf_integral_measurePreserving_eq_sInf_integral_ergodic`,
  `MeasureTheory.sInf_integral_measurePreserving_eq_sSup_coboundary_ciInf`,
  `MeasureTheory.sInf_integral_measurePreserving_eq_sSup_ciInf_birkhoffAverage`,
  `MeasureTheory.sInf_integral_measurePreserving_eq_sInf_liminf_birkhoffAverage`,
  `MeasureTheory.tendsto_ciInf_birkhoffAverage_sInf_integral_ergodic`: direct five-way lower
  ergodic optimization duality equalities and Fekete limit theorem.
* `MeasureTheory.exists_ergodic_measure_and_orbit_eq_sSup`: joint primal–dual attainment of the
  ergodic maximum by an ergodic regular Borel probability measure and a calibrated orbit.
* `MeasureTheory.tendstoUniformly_birkhoffAverage_tfae`,
  `MeasureTheory.tendstoUniformly_birkhoffAverage_iff_forall_measurePreserving_integral_eq`,
  `MeasureTheory.tendstoUniformly_birkhoffAverage_iff_forall_ergodic_integral_eq`,
  `MeasureTheory.forall_tendsto_birkhoffAverage_iff_forall_ergodic_integral_eq`,
  `MeasureTheory.forall_ergodic_integral_eq_iff_exists_coboundary_approx`: Oxtoby–Lorentz
  five-way uniform ergodic equivalence (`List.TFAE` and direct pairwise `iff`s).
-/

public section

namespace MeasureTheory

section ErgodicOptimization

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [Nonempty X]

/-! ### Direct five-way upper ergodic optimization duality -/

/-- On a nonempty compact Hausdorff Borel space `X`, the supremum of `∫ x, f x ∂μ` over all
`τ`-invariant Borel probability measures coincides with the supremum over all ergodic
`τ`-invariant Borel probability measures. -/
theorem sSup_integral_measurePreserving_eq_sSup_integral_ergodic (τ : C(X, X)) (f : C(X, ℝ)) :
    sSup {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sSup {r : ℝ | ∃ μ : Measure X, Ergodic τ μ ∧ IsProbabilityMeasure μ ∧ r = ∫ x, f x ∂μ} :=
  (sSup_integral_measurePreserving_eq_ergodicUpperEnvelope τ f).trans
    (sSup_integral_ergodic_eq_ergodicUpperEnvelope τ f).symm

/-- **Cohomological minimax ergodic optimization duality (upper envelope)**: the supremum of
`∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures equals
`inf_{g ∈ C(X, ℝ)} sup_{x ∈ X} (f x + g (τ x) - g x)`. -/
theorem sSup_integral_measurePreserving_eq_sInf_coboundary_ciSup (τ : C(X, X)) (f : C(X, ℝ)) :
    sSup {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sInf ((fun g : C(X, ℝ) ↦ ⨆ x : X, (f x + g (τ x) - g x)) '' Set.univ) :=
  (sSup_integral_measurePreserving_eq_ergodicUpperEnvelope τ f).trans
    (ContinuousMap.ergodicUpperEnvelope_koopman_eq_sInf_ciSup τ f)

/-- **Finite-horizon Birkhoff ergodic optimization duality (upper envelope)**: the supremum of
`∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures equals
`inf_{n ≥ 1} sup_{x ∈ X} birkhoffAverage ℝ τ f n x`. -/
theorem sSup_integral_measurePreserving_eq_sInf_ciSup_birkhoffAverage (τ : C(X, X))
    (f : C(X, ℝ)) :
    sSup {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sInf ((fun n : ℕ ↦ ⨆ x : X, birkhoffAverage ℝ τ f n x) '' Set.Ici 1) :=
  (sSup_integral_measurePreserving_eq_ergodicUpperEnvelope τ f).trans
    (ContinuousMap.ergodicUpperEnvelope_koopman_eq_sInf_birkhoffAverage τ f)

/-- **Pointwise `limsup` ergodic optimization duality (upper envelope)**: the supremum of
`∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures equals
`sup_{x ∈ X} limsup_{n → ∞} birkhoffAverage ℝ τ f n x`. -/
theorem sSup_integral_measurePreserving_eq_sSup_limsup_birkhoffAverage (τ : C(X, X))
    (f : C(X, ℝ)) :
    sSup {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sSup ((fun x : X ↦ Filter.limsup (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop) ''
        Set.univ) :=
  (sSup_integral_measurePreserving_eq_ergodicUpperEnvelope τ f).trans
    (ContinuousMap.ergodicUpperEnvelope_koopman_eq_sSup_limsup_birkhoffAverage τ f)

/-- As `n → ∞`, the uniform spatial suprema `⨆ x : X, birkhoffAverage ℝ τ f n x` converge directly
to the supremum of `∫ x, f x ∂μ` over all ergodic `τ`-invariant Borel probability measures `μ`. -/
theorem tendsto_ciSup_birkhoffAverage_sSup_integral_ergodic (τ : C(X, X)) (f : C(X, ℝ)) :
    Filter.Tendsto (fun n ↦ ⨆ x : X, birkhoffAverage ℝ τ f n x) Filter.atTop
      (nhds (sSup {r : ℝ | ∃ μ : Measure X, Ergodic τ μ ∧ IsProbabilityMeasure μ ∧
        r = ∫ x, f x ∂μ})) := by
  rw [sSup_integral_ergodic_eq_ergodicUpperEnvelope τ f]
  exact ContinuousMap.tendsto_ciSup_birkhoffAverage τ f

/-! ### Direct five-way lower ergodic optimization duality -/

/-- On a nonempty compact Hausdorff Borel space `X`, the infimum of `∫ x, f x ∂μ` over all
`τ`-invariant Borel probability measures coincides with the infimum over all ergodic `τ`-invariant
Borel probability measures. -/
theorem sInf_integral_measurePreserving_eq_sInf_integral_ergodic (τ : C(X, X)) (f : C(X, ℝ)) :
    sInf {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sInf {r : ℝ | ∃ μ : Measure X, Ergodic τ μ ∧ IsProbabilityMeasure μ ∧ r = ∫ x, f x ∂μ} :=
  (sInf_integral_measurePreserving_eq_ergodicLowerEnvelope τ f).trans
    (sInf_integral_ergodic_eq_ergodicLowerEnvelope τ f).symm

/-- **Cohomological maximin ergodic optimization duality (lower envelope)**: the infimum of
`∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures equals
`sup_{g ∈ C(X, ℝ)} inf_{x ∈ X} (f x + g (τ x) - g x)`. -/
theorem sInf_integral_measurePreserving_eq_sSup_coboundary_ciInf (τ : C(X, X)) (f : C(X, ℝ)) :
    sInf {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sSup ((fun g : C(X, ℝ) ↦ ⨅ x : X, (f x + g (τ x) - g x)) '' Set.univ) :=
  (sInf_integral_measurePreserving_eq_ergodicLowerEnvelope τ f).trans
    (ContinuousMap.ergodicLowerEnvelope_koopman_eq_sSup_ciInf τ f)

/-- **Finite-horizon Birkhoff ergodic optimization duality (lower envelope)**: the infimum of
`∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures equals
`sup_{n ≥ 1} inf_{x ∈ X} birkhoffAverage ℝ τ f n x`. -/
theorem sInf_integral_measurePreserving_eq_sSup_ciInf_birkhoffAverage (τ : C(X, X))
    (f : C(X, ℝ)) :
    sInf {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sSup ((fun n : ℕ ↦ ⨅ x : X, birkhoffAverage ℝ τ f n x) '' Set.Ici 1) :=
  (sInf_integral_measurePreserving_eq_ergodicLowerEnvelope τ f).trans
    (ContinuousMap.ergodicLowerEnvelope_koopman_eq_sSup_birkhoffAverage τ f)

/-- **Pointwise `liminf` ergodic optimization duality (lower envelope)**: the infimum of
`∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures equals
`inf_{x ∈ X} liminf_{n → ∞} birkhoffAverage ℝ τ f n x`. -/
theorem sInf_integral_measurePreserving_eq_sInf_liminf_birkhoffAverage (τ : C(X, X))
    (f : C(X, ℝ)) :
    sInf {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      sInf ((fun x : X ↦ Filter.liminf (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop) ''
        Set.univ) :=
  (sInf_integral_measurePreserving_eq_ergodicLowerEnvelope τ f).trans
    (ContinuousMap.ergodicLowerEnvelope_koopman_eq_sInf_liminf_birkhoffAverage τ f)

/-- As `n → ∞`, the uniform spatial infima `⨅ x : X, birkhoffAverage ℝ τ f n x` converge directly
to the infimum of `∫ x, f x ∂μ` over all ergodic `τ`-invariant Borel probability measures `μ`. -/
theorem tendsto_ciInf_birkhoffAverage_sInf_integral_ergodic (τ : C(X, X)) (f : C(X, ℝ)) :
    Filter.Tendsto (fun n ↦ ⨅ x : X, birkhoffAverage ℝ τ f n x) Filter.atTop
      (nhds (sInf {r : ℝ | ∃ μ : Measure X, Ergodic τ μ ∧ IsProbabilityMeasure μ ∧
        r = ∫ x, f x ∂μ})) := by
  rw [sInf_integral_ergodic_eq_ergodicLowerEnvelope τ f]
  exact ContinuousMap.tendsto_ciInf_birkhoffAverage τ f

/-! ### Joint primal–dual saddle attainment -/

/-- **Joint primal–dual ergodic optimization attainment**: on a nonempty compact Hausdorff Borel
space `X`, every continuous self-map `τ : C(X, X)` and observable `f : C(X, ℝ)` admit an ergodic
regular Borel probability measure `μ` and a calibrated initial point `x_star : X` such that
`∫ x, f x ∂μ ≤ birkhoffAverage ℝ τ f n x_star` for every `n ≠ 0`,
`birkhoffAverage ℝ τ f n x_star → ∫ x, f x ∂μ` as `n → ∞`, and `∫ x, f x ∂μ` equals the
cohomological minimax value `inf_{g ∈ C(X, ℝ)} sup_{x ∈ X} (f x + g (τ x) - g x)`. -/
theorem exists_ergodic_measure_and_orbit_eq_sSup (τ : C(X, X)) (f : C(X, ℝ)) :
    ∃ (μ : Measure X) (x_star : X),
      Ergodic τ μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      (∀ n : ℕ, n ≠ 0 → ∫ x, f x ∂μ ≤ birkhoffAverage ℝ τ f n x_star) ∧
      Filter.Tendsto (fun n ↦ birkhoffAverage ℝ τ f n x_star) Filter.atTop
        (nhds (∫ x, f x ∂μ)) ∧
      ∫ x, f x ∂μ =
        sInf ((fun g : C(X, ℝ) ↦ ⨆ x : X, (f x + g (τ x) - g x)) '' Set.univ) := by
  obtain ⟨μ, hμ_erg, hμ_reg, hμ_prob, hμ_int⟩ :=
    exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ f
  obtain ⟨x_star, hx_cal, hx_tendsto⟩ :=
    ContinuousMap.exists_forall_le_birkhoffAverage_and_tendsto τ f
  refine ⟨μ, x_star, hμ_erg, hμ_reg, hμ_prob, ?_, ?_, ?_⟩
  · intro n hn
    exact hμ_int ▸ hx_cal n hn
  · exact hμ_int ▸ hx_tendsto
  · exact hμ_int.trans (ContinuousMap.ergodicUpperEnvelope_koopman_eq_sInf_ciSup τ f)

/-! ### Oxtoby–Lorentz five-way uniform ergodic equivalence -/

/-- **Oxtoby–Lorentz five-way uniform ergodic equivalence**: for a continuous self-map
`τ : C(X, X)` on a nonempty compact Hausdorff Borel space `X`, an observable `f : C(X, ℝ)`, and a
scalar `c : ℝ`, the following five assertions are equivalent:
1. `birkhoffAverage ℝ τ f n` converges uniformly to `c` on `X` as `n → ∞`;
2. `birkhoffAverage ℝ τ f n x → c` as `n → ∞` for every `x : X`;
3. `∫ x, f x ∂μ = c` for every `τ`-invariant Borel probability measure `μ`;
4. `∫ x, f x ∂μ = c` for every ergodic `τ`-invariant Borel probability measure `μ`;
5. for every `ε > 0`, there exists `g : C(X, ℝ)` with `|f x + g (τ x) - g x - c| ≤ ε` for all
   `x : X`. -/
theorem tendstoUniformly_birkhoffAverage_tfae (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    List.TFAE
      [TendstoUniformly (fun n x ↦ birkhoffAverage ℝ τ f n x) (fun _ ↦ c) Filter.atTop,
        ∀ x : X, Filter.Tendsto (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop (nhds c),
        ∀ μ : Measure X, MeasurePreserving τ μ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c,
        ∀ μ : Measure X, Ergodic τ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c,
        ∀ ε : ℝ, 0 < ε → ∃ g : C(X, ℝ), ∀ x : X, |f x + g (τ x) - g x - c| ≤ ε] := by
  tfae_have 1 ↔ 2 := ContinuousMap.tendstoUniformly_birkhoffAverage_iff_forall_tendsto τ f c
  tfae_have 1 ↔ 3 :=
    (ContinuousMap.tendstoUniformly_birkhoffAverage_iff_ergodicEnvelopes_eq τ f c).trans
      (forall_measurePreserving_integral_eq_iff_ergodicEnvelopes_eq τ f c).symm
  tfae_have 3 ↔ 4 :=
    (forall_measurePreserving_integral_eq_iff_ergodicEnvelopes_eq τ f c).trans
      (forall_ergodic_integral_eq_iff_ergodicEnvelopes_eq τ f c).symm
  tfae_have 1 ↔ 5 :=
    ContinuousMap.tendstoUniformly_birkhoffAverage_iff_forall_coboundary_approx τ f c
  tfae_finish

/-- **Oxtoby uniform ergodic theorem (invariant-measure form)**: `birkhoffAverage ℝ τ f n`
converges uniformly to `c` on `X` if and only if `∫ x, f x ∂μ = c` for every `τ`-invariant Borel
probability measure `μ`. -/
theorem tendstoUniformly_birkhoffAverage_iff_forall_measurePreserving_integral_eq
    (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    TendstoUniformly (fun n x ↦ birkhoffAverage ℝ τ f n x) (fun _ ↦ c) Filter.atTop ↔
      ∀ μ : Measure X, MeasurePreserving τ μ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c :=
  (tendstoUniformly_birkhoffAverage_tfae τ f c).out 1 3

/-- **Oxtoby uniform ergodic theorem (ergodic-measure form)**: `birkhoffAverage ℝ τ f n` converges
uniformly to `c` on `X` if and only if `∫ x, f x ∂μ = c` for every ergodic `τ`-invariant Borel
probability measure `μ`. -/
theorem tendstoUniformly_birkhoffAverage_iff_forall_ergodic_integral_eq
    (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    TendstoUniformly (fun n x ↦ birkhoffAverage ℝ τ f n x) (fun _ ↦ c) Filter.atTop ↔
      ∀ μ : Measure X, Ergodic τ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c :=
  (tendstoUniformly_birkhoffAverage_tfae τ f c).out 1 4

/-- Pointwise Cesàro convergence `birkhoffAverage ℝ τ f n x → c` for every `x : X` holds if and
only if `∫ x, f x ∂μ = c` for every ergodic `τ`-invariant Borel probability measure `μ`. -/
theorem forall_tendsto_birkhoffAverage_iff_forall_ergodic_integral_eq
    (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    (∀ x : X, Filter.Tendsto (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop (nhds c)) ↔
      ∀ μ : Measure X, Ergodic τ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c :=
  (tendstoUniformly_birkhoffAverage_tfae τ f c).out 2 4

/-- Uniform coboundary-approximation characterization of unique ergodic mean: every ergodic
`τ`-invariant Borel probability measure assigns integral `c` to `f` if and only if for every
`ε > 0` there exists `g : C(X, ℝ)` such that `|f x + g (τ x) - g x - c| ≤ ε` for all `x : X`. -/
theorem forall_ergodic_integral_eq_iff_exists_coboundary_approx
    (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    (∀ μ : Measure X, Ergodic τ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c) ↔
      ∀ ε : ℝ, 0 < ε → ∃ g : C(X, ℝ), ∀ x : X, |f x + g (τ x) - g x - c| ≤ ε :=
  (tendstoUniformly_birkhoffAverage_tfae τ f c).out 4 5

end ErgodicOptimization

end MeasureTheory

end
