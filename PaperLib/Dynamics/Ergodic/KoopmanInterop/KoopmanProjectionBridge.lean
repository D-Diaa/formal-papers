module

public import PaperLib.Dynamics.Ergodic.Exactness
public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import TauCeti.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.Probability.Ergodic.BirkhoffLp
public import TauCeti.Probability.Ergodic.CondExpProjection
public import TauCeti.Probability.Ergodic.FixedSpace
public import TauCeti.Probability.Ergodic.InvariantSigma
public import TauCeti.Probability.Ergodic.KoopmanMarkov

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Koopman Operator, Mean-Ergodic Projection, Conditional Expectation, and Mixing Hierarchy Bridges

Cross-stack interoperability suite in `namespace Dynamics.Ergodic.KoopmanInterop` unifying the
`TauCeti.Probability` Koopman/Markov operator, fixed-point submodule, invariant $\sigma$-algebra,
Birkhoff $L^p$ average, and conditional-expectation projection infrastructure with `PaperLib`'s
Koopman spectral theory (`KoopmanSpectrum`), dense-subspace mixing criteria (`MixingCriterion`),
and Rokhlin exactness (`Exactness`):

1. **Constant-observable $L^2$ subspace, spatial-mean orthogonal projection, and variance bridge**:
   `koopmanConstOne`, `koopmanConstSubspace`, and `koopmanMeanProj` on `Lp 𝕜 2 μ` for arbitrary
   `[RCLike 𝕜]` and `[IsFiniteMeasure μ]`, closed-form scalar expansion, inner-product covariance
   identities, and the exact Hilbert-space variance identity
   `norm_sub_koopmanMeanProj_sq_eq_variance` (`‖u - koopmanMeanProj ℝ μ u‖ ^ 2 = variance u μ`).
2. **Unification of `koopmanMarkov`, `fixedSpace`, `InvariantSigma`, and `KoopmanSpectrum`**:
   exact equivalences connecting `TauCeti.Probability.koopmanMarkov` on `AEEqFun`,
   `TauCeti.Probability.fixedSpace` on `Lp`, `MeasurableSpace.invariants`, and unit-eigenvalue
   `MeasureTheory.IsKoopmanEigenfunction` / `MeasureTheory.koopmanL2PointSpectrum`.
3. **One-dimensional `fixedSpace` characterization of ergodicity**:
   `fixedSpace_eq_constSubspace_iff_ergodic`, `koopmanIsometry_fixedSpace_oneDim_iff_ergodic`, and
   `koopmanIsometry_fixedSpace_finrank_eq_one_iff_ergodic` over arbitrary `[RCLike 𝕜]`.
4. **Von Neumann mean-ergodic projection, conditional expectation, and `BirkhoffLp` bridges**:
   `vonNeumannMeanErgodic_eq_condExpProjection` identifying `(fixedSpace T hT).starProjection`,
   `TauCeti.Probability.metProjection`, and `MeasureTheory.condExpL2` together with Hilbert-space
   and pointwise `BirkhoffLp` Cesàro convergence and ergodic collapse onto `koopmanMeanProj`.
5. **Weak-$L^2$ Koopman mixing characterizations and strict mixing hierarchy**:
   `mixingCriterion_iff_koopman_weakTendsto` (plus orthogonal zero-mean, dense-subset, and
   spanning-set refinements, and `L^2` Cesàro weak-mixing equivalence) and
   `exactness_implies_strongMixing_implies_ergodic` together with Koopman reformulations and
   concrete probability-space separation witnesses proving every implication is strict.

## Main declarations

* `Dynamics.Ergodic.KoopmanInterop.koopmanConstOne`
* `Dynamics.Ergodic.KoopmanInterop.koopmanConstSubspace`
* `Dynamics.Ergodic.KoopmanInterop.koopmanMeanProj`
* `Dynamics.Ergodic.KoopmanInterop.norm_sub_koopmanMeanProj_sq_eq_variance`
* `Dynamics.Ergodic.KoopmanInterop.mem_fixedSpace_iff_koopmanMarkov_eq_self`
* `Dynamics.Ergodic.KoopmanInterop.mem_fixedSpace_complex_iff_isKoopmanEigenfunction_one`
* `Dynamics.Ergodic.KoopmanInterop.fixedSpace_eq_constSubspace_iff_ergodic`
* `Dynamics.Ergodic.KoopmanInterop.koopmanIsometry_fixedSpace_oneDim_iff_ergodic`
* `Dynamics.Ergodic.KoopmanInterop.koopmanIsometry_fixedSpace_finrank_eq_one_iff_ergodic`
* `Dynamics.Ergodic.KoopmanInterop.vonNeumannMeanErgodic_eq_condExpProjection`
* `Dynamics.Ergodic.KoopmanInterop.ergodic_iff_metProjection_eq_koopmanMeanProj`
* `Dynamics.Ergodic.KoopmanInterop.birkhoffLp_eLpNorm_tendsto_average_of_ergodic`
* `Dynamics.Ergodic.KoopmanInterop.mixingCriterion_iff_koopman_weakTendsto`
* `Dynamics.Ergodic.KoopmanInterop.dense_mixingCriterion_iff_koopman_weakTendsto`
* `Dynamics.Ergodic.KoopmanInterop.isWeaklyMixing_iff_koopman_cesaro_inner_tendsto`
* `Dynamics.Ergodic.KoopmanInterop.exactness_implies_strongMixing_implies_ergodic`
* `Dynamics.Ergodic.KoopmanInterop.strict_koopman_mixing_hierarchy_witnesses`
-/

public section

noncomputable section

universe u

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace Topology

namespace Dynamics.Ergodic.KoopmanInterop

/-! ### 1. Constant-observable subspace, spatial-mean orthogonal projection, and variance -/

section ConstSubspaceAndMeanProj

variable {X : Type*} [MeasurableSpace X]

private lemma lp_zero_eq {𝕜 : Type*} [RCLike 𝕜] (w₁ w₂ : Lp 𝕜 2 (0 : Measure X)) : w₁ = w₂ :=
  Lp.ext_iff.mpr (by rw [ae_zero]; exact eventually_bot)

private lemma measureReal_univ_pos_of_ne_zero {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    0 < μ.real Set.univ :=
  ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hμ) (measure_ne_top μ Set.univ)

/-- The canonical constant-$1$ element of `Lp 𝕜 2 μ` on a finite measure space `(X, μ)`. -/
def koopmanConstOne (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] : Lp 𝕜 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : 𝕜)

/-- Definitional unfolding of `koopmanConstOne`. -/
lemma koopmanConstOne_def (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    koopmanConstOne 𝕜 μ =
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : 𝕜) := by
  rfl

/-- Almost-everywhere evaluation of `koopmanConstOne 𝕜 μ` as the constant function `1`. -/
theorem coeFn_koopmanConstOne (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    (⇑(koopmanConstOne 𝕜 μ) : X → 𝕜) =ᵐ[μ] Function.const X (1 : 𝕜) := by
  refine (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top μ Set.univ) (c := (1 : 𝕜))).trans ?_
  exact Eventually.of_forall fun _ ↦ by simp

/-- Left `L²` inner product against `koopmanConstOne 𝕜 μ` recovers the Bochner integral. -/
@[simp]
theorem inner_koopmanConstOne_left {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    (u : Lp 𝕜 2 μ) :
    ⟪koopmanConstOne 𝕜 μ, u⟫_𝕜 = ∫ x, (u : X → 𝕜) x ∂μ := by
  rw [koopmanConstOne_def, L2.inner_indicatorConstLp_one MeasurableSet.univ
    (measure_ne_top μ Set.univ) u, Measure.restrict_univ]

/-- Right `L²` inner product against `koopmanConstOne 𝕜 μ` recovers the conjugated integral. -/
@[simp]
theorem inner_koopmanConstOne_right {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    (u : Lp 𝕜 2 μ) :
    ⟪u, koopmanConstOne 𝕜 μ⟫_𝕜 = starRingEnd 𝕜 (∫ x, (u : X → 𝕜) x ∂μ) := by
  rw [← inner_conj_symm, inner_koopmanConstOne_left]

/-- Self inner product of `koopmanConstOne 𝕜 μ` equals `(μ.real Set.univ : 𝕜)`. -/
theorem inner_koopmanConstOne_self (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    ⟪koopmanConstOne 𝕜 μ, koopmanConstOne 𝕜 μ⟫_𝕜 = (μ.real Set.univ : 𝕜) := by
  rw [inner_koopmanConstOne_left, koopmanConstOne_def,
    integral_indicatorConstLp MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : 𝕜),
    RCLike.real_smul_eq_coe_mul, mul_one]

/-- Squared `L²` norm of `koopmanConstOne 𝕜 μ` equals `μ.real Set.univ`. -/
@[simp]
theorem norm_koopmanConstOne_sq (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    ‖koopmanConstOne 𝕜 μ‖ ^ 2 = μ.real Set.univ := by
  have h := congrArg RCLike.re (inner_koopmanConstOne_self 𝕜 μ)
  rwa [inner_self_eq_norm_sq, RCLike.ofReal_re] at h

/-- On a finite measure space, `koopmanConstOne 𝕜 μ` is nonzero iff `μ ≠ 0`. -/
@[simp]
theorem koopmanConstOne_ne_zero_iff (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    koopmanConstOne 𝕜 μ ≠ 0 ↔ μ ≠ 0 := by
  constructor
  · intro hne hμ0
    subst hμ0
    exact hne (lp_zero_eq _ _)
  · intro hμ h0
    have hsq : ‖koopmanConstOne 𝕜 μ‖ ^ 2 = 0 := by simp [h0]
    rw [norm_koopmanConstOne_sq] at hsq
    exact (measureReal_univ_pos_of_ne_zero hμ).ne' hsq

/-- Measure-preserving composition fixes `koopmanConstOne 𝕜 μ`. -/
@[simp]
theorem compMeasurePreserving_koopmanConstOne {𝕜 : Type*} [RCLike 𝕜] {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    Lp.compMeasurePreserving T hT (koopmanConstOne 𝕜 μ) = koopmanConstOne 𝕜 μ := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (koopmanConstOne 𝕜 μ) hT
  have h2 := hT.quasiMeasurePreserving.ae_eq_comp (coeFn_koopmanConstOne 𝕜 μ)
  exact h1.trans (h2.trans (coeFn_koopmanConstOne 𝕜 μ).symm)

/-- `koopmanConstOne 𝕜 μ` lies in `TauCeti.Probability.fixedSpace` for every measure-preserving
map. -/
theorem koopmanConstOne_mem_fixedSpace {𝕜 : Type*} [RCLike 𝕜] {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    koopmanConstOne 𝕜 μ ∈ TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT := by
  rw [TauCeti.Probability.mem_fixedSpace_iff]
  exact compMeasurePreserving_koopmanConstOne hT

/-- The subspace of `μ`-almost-everywhere constant observables in `Lp 𝕜 2 μ`. -/
def koopmanConstSubspace (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    Submodule 𝕜 (Lp 𝕜 2 μ) :=
  Submodule.span 𝕜 {koopmanConstOne 𝕜 μ}

/-- Definitional unfolding of `koopmanConstSubspace`. -/
lemma koopmanConstSubspace_def (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    koopmanConstSubspace 𝕜 μ = Submodule.span 𝕜 {koopmanConstOne 𝕜 μ} := by
  rfl

/-- Membership characterization for `koopmanConstSubspace 𝕜 μ`. -/
@[simp, grind =]
lemma mem_koopmanConstSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    {u : Lp 𝕜 2 μ} :
    u ∈ koopmanConstSubspace 𝕜 μ ↔ ∃ c : 𝕜, c • koopmanConstOne 𝕜 μ = u := by
  rw [koopmanConstSubspace_def, Submodule.mem_span_singleton]

/-- Almost-everywhere constancy characterization of membership in `koopmanConstSubspace 𝕜 μ`. -/
theorem mem_koopmanConstSubspace_iff_ae_eq_const {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X}
    [IsFiniteMeasure μ] {u : Lp 𝕜 2 μ} :
    u ∈ koopmanConstSubspace 𝕜 μ ↔ ∃ c : 𝕜, (u : X → 𝕜) =ᵐ[μ] Function.const X c := by
  rw [mem_koopmanConstSubspace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, (Lp.coeFn_smul c (koopmanConstOne 𝕜 μ)).trans ?_⟩
    exact (coeFn_koopmanConstOne 𝕜 μ).mono fun _ hx ↦ by simp [hx]
  · rintro ⟨c, hc⟩
    refine ⟨c, Lp.ext_iff.mpr ?_⟩
    have hsmul : ⇑(c • koopmanConstOne 𝕜 μ) =ᵐ[μ] Function.const X c :=
      (Lp.coeFn_smul c (koopmanConstOne 𝕜 μ)).trans
        ((coeFn_koopmanConstOne 𝕜 μ).mono fun _ hx ↦ by simp [hx])
    exact hsmul.trans hc.symm

/-- Every constant `L²` observable belongs to `TauCeti.Probability.fixedSpace`. -/
theorem koopmanConstSubspace_le_fixedSpace {𝕜 : Type*} [RCLike 𝕜] {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    koopmanConstSubspace 𝕜 μ ≤
      TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT := by
  rw [koopmanConstSubspace_def, Submodule.span_singleton_le_iff_mem]
  exact koopmanConstOne_mem_fixedSpace hT

/-- `koopmanConstSubspace 𝕜 μ` is finite-dimensional, hence complete as a closed subspace of
`Lp 𝕜 2 μ`. -/
instance instCompleteSpaceKoopmanConstSubspace (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X)
    [IsFiniteMeasure μ] : CompleteSpace (koopmanConstSubspace 𝕜 μ) := by
  have : FiniteDimensional 𝕜 (koopmanConstSubspace 𝕜 μ) := by
    rw [koopmanConstSubspace_def]
    infer_instance
  exact Submodule.isClosed_of_finiteDimensional (koopmanConstSubspace 𝕜 μ) |>.completeSpace_coe

/-- Orthogonal projection `Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ` onto the constant-observable subspace
`koopmanConstSubspace 𝕜 μ`. -/
def koopmanMeanProj (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (koopmanConstSubspace 𝕜 μ).starProjection

/-- Definitional unfolding of `koopmanMeanProj`. -/
lemma koopmanMeanProj_def (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ] :
    koopmanMeanProj 𝕜 μ = (koopmanConstSubspace 𝕜 μ).starProjection := by
  rfl

/-- `koopmanMeanProj 𝕜 μ u` belongs to `koopmanConstSubspace 𝕜 μ`. -/
theorem koopmanMeanProj_mem_constSubspace {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X}
    [IsFiniteMeasure μ] (u : Lp 𝕜 2 μ) :
    koopmanMeanProj 𝕜 μ u ∈ koopmanConstSubspace 𝕜 μ := by
  rw [koopmanMeanProj_def]
  exact Submodule.starProjection_apply_mem _ _

/-- `koopmanMeanProj 𝕜 μ` fixes `u` if and only if `u ∈ koopmanConstSubspace 𝕜 μ`. -/
@[simp]
theorem koopmanMeanProj_eq_self_iff {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    (u : Lp 𝕜 2 μ) :
    koopmanMeanProj 𝕜 μ u = u ↔ u ∈ koopmanConstSubspace 𝕜 μ := by
  rw [koopmanMeanProj_def]
  exact Submodule.starProjection_eq_self_iff

/-- The centered fluctuation `u - koopmanMeanProj 𝕜 μ u` is orthogonal to constants. -/
@[simp]
theorem sub_koopmanMeanProj_mem_orthogonal {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X}
    [IsFiniteMeasure μ] (u : Lp 𝕜 2 μ) :
    u - koopmanMeanProj 𝕜 μ u ∈ (koopmanConstSubspace 𝕜 μ)ᗮ := by
  rw [koopmanMeanProj_def]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- Membership in `(koopmanConstSubspace 𝕜 μ)ᗮ` is equivalent to vanishing Bochner integral. -/
theorem mem_orthogonal_koopmanConstSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X}
    [IsFiniteMeasure μ] {u : Lp 𝕜 2 μ} :
    u ∈ (koopmanConstSubspace 𝕜 μ)ᗮ ↔ ∫ x, (u : X → 𝕜) x ∂μ = 0 := by
  rw [koopmanConstSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_koopmanConstOne_left]

/-- Explicit scalar formula for `koopmanMeanProj 𝕜 μ u` valid on every finite measure space
(including `μ = 0`, where both sides vanish). -/
theorem koopmanMeanProj_apply_eq_smul {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    (u : Lp 𝕜 2 μ) :
    koopmanMeanProj 𝕜 μ u =
      (((μ.real Set.univ : 𝕜)⁻¹ * ∫ x, (u : X → 𝕜) x ∂μ) : 𝕜) • koopmanConstOne 𝕜 μ := by
  by_cases hμ : μ = 0
  · subst hμ
    exact lp_zero_eq _ _
  · have huniv_pos : 0 < μ.real Set.univ := measureReal_univ_pos_of_ne_zero hμ
    have huniv_ne : (μ.real Set.univ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr huniv_pos.ne'
    let c : 𝕜 := (μ.real Set.univ : 𝕜)⁻¹ * ∫ x, (u : X → 𝕜) x ∂μ
    change koopmanMeanProj 𝕜 μ u = c • koopmanConstOne 𝕜 μ
    rw [koopmanMeanProj_def]
    refine Submodule.eq_starProjection_of_mem_orthogonal
      ((mem_koopmanConstSubspace_iff (μ := μ)).mpr ⟨c, rfl⟩) ?_
    rw [mem_orthogonal_koopmanConstSubspace_iff,
      integral_congr_ae (Lp.coeFn_sub u (c • koopmanConstOne 𝕜 μ)), Pi.sub_def,
      integral_sub ((Lp.memLp u).integrable one_le_two)
        ((Lp.memLp (c • koopmanConstOne 𝕜 μ)).integrable one_le_two),
      integral_congr_ae (Lp.coeFn_smul c (koopmanConstOne 𝕜 μ))]
    have hint_smul : ∫ x, (c • ⇑(koopmanConstOne 𝕜 μ)) x ∂μ =
        c * (μ.real Set.univ : 𝕜) := by
      rw [show (fun x ↦ (c • ⇑(koopmanConstOne 𝕜 μ)) x) = fun x ↦ c * koopmanConstOne 𝕜 μ x from
        rfl, integral_const_mul, ← inner_koopmanConstOne_left, inner_koopmanConstOne_self]
    rw [hint_smul]
    dsimp [c]
    rw [mul_comm (μ.real Set.univ : 𝕜)⁻¹, mul_assoc, inv_mul_cancel₀ huniv_ne, mul_one, sub_self]

/-- On a probability space, `koopmanMeanProj 𝕜 μ u` equals `(∫ x, u x ∂μ) • koopmanConstOne 𝕜 μ`.
-/
@[simp]
theorem koopmanMeanProj_prob_apply {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X}
    [IsProbabilityMeasure μ] (u : Lp 𝕜 2 μ) :
    koopmanMeanProj 𝕜 μ u = (∫ x, (u : X → 𝕜) x ∂μ) • koopmanConstOne 𝕜 μ := by
  rw [koopmanMeanProj_apply_eq_smul, probReal_univ, RCLike.ofReal_one, inv_one, one_mul]

/-- Universal product identity for `⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜 * (μ.real Set.univ : 𝕜)` without
division or `μ ≠ 0` side conditions. -/
theorem inner_koopmanMeanProj_left_mul_univ {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X}
    [IsFiniteMeasure μ] (u v : Lp 𝕜 2 μ) :
    ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜 * (μ.real Set.univ : 𝕜) =
      starRingEnd 𝕜 (∫ x, (u : X → 𝕜) x ∂μ) * ∫ x, (v : X → 𝕜) x ∂μ := by
  by_cases hμ : μ = 0
  · subst hμ
    simp
  · have huniv_pos : 0 < μ.real Set.univ := measureReal_univ_pos_of_ne_zero hμ
    have huniv_ne : (μ.real Set.univ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr huniv_pos.ne'
    rw [koopmanMeanProj_apply_eq_smul, inner_smul_left, inner_koopmanConstOne_left, map_mul,
      map_inv₀, RCLike.conj_ofReal]
    calc
      ((μ.real Set.univ : 𝕜)⁻¹ * (starRingEnd 𝕜) (∫ x, (u : X → 𝕜) x ∂μ)) *
          (∫ x, (v : X → 𝕜) x ∂μ) * (μ.real Set.univ : 𝕜)
        = (((μ.real Set.univ : 𝕜)⁻¹ * (μ.real Set.univ : 𝕜)) *
            (starRingEnd 𝕜) (∫ x, (u : X → 𝕜) x ∂μ)) * (∫ x, (v : X → 𝕜) x ∂μ) := by ring
      _ = starRingEnd 𝕜 (∫ x, (u : X → 𝕜) x ∂μ) * ∫ x, (v : X → 𝕜) x ∂μ := by
          rw [inv_mul_cancel₀ huniv_ne, one_mul]

/-- On a probability space, `⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜` equals the product of integrals. -/
theorem inner_koopmanMeanProj_prob_left {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X}
    [IsProbabilityMeasure μ] (u v : Lp 𝕜 2 μ) :
    ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜 =
      starRingEnd 𝕜 (∫ x, (u : X → 𝕜) x ∂μ) * ∫ x, (v : X → 𝕜) x ∂μ := by
  simpa only [probReal_univ, RCLike.ofReal_one, mul_one] using
    inner_koopmanMeanProj_left_mul_univ u v

/-- **Hilbert-space variance bridge**: on a probability space `(X, μ)`, the squared `L²` norm of
the centered fluctuation `u - koopmanMeanProj ℝ μ u` equals `ProbabilityTheory.variance u μ`. -/
theorem norm_sub_koopmanMeanProj_sq_eq_variance {μ : Measure X} [IsProbabilityMeasure μ]
    (u : Lp ℝ 2 μ) :
    ‖u - koopmanMeanProj ℝ μ u‖ ^ 2 = variance (u : X → ℝ) μ := by
  have horth : ⟪koopmanMeanProj ℝ μ u, u - koopmanMeanProj ℝ μ u⟫_ℝ = 0 :=
    (sub_koopmanMeanProj_mem_orthogonal u) (koopmanMeanProj ℝ μ u)
      (koopmanMeanProj_mem_constSubspace u)
  have hpyth : ‖u‖ ^ 2 = ‖koopmanMeanProj ℝ μ u‖ ^ 2 + ‖u - koopmanMeanProj ℝ μ u‖ ^ 2 := by
    have hsum : koopmanMeanProj ℝ μ u + (u - koopmanMeanProj ℝ μ u) = u := add_sub_cancel _ _
    have hnorm := norm_add_sq_real (koopmanMeanProj ℝ μ u) (u - koopmanMeanProj ℝ μ u)
    rw [hsum, horth, mul_zero, add_zero] at hnorm
    exact hnorm
  have hu_norm : ‖u‖ ^ 2 = ∫ x, ((u : X → ℝ) x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [sq]
  have hproj_norm : ‖koopmanMeanProj ℝ μ u‖ ^ 2 = (∫ x, (u : X → ℝ) x ∂μ) ^ 2 := by
    rw [koopmanMeanProj_prob_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_koopmanConstOne_sq, probReal_univ, mul_one]
  rw [variance_eq_sub (Lp.memLp u)]
  have hpow : (∫ x, ((u : X → ℝ) ^ 2) x ∂μ) = ∫ x, ((u : X → ℝ) x) ^ 2 ∂μ := rfl
  linarith [hpyth, hu_norm, hproj_norm, hpow]

end ConstSubspaceAndMeanProj

/-! ### 2. Unification of `koopmanMarkov`, `fixedSpace`, `InvariantSigma`, and `KoopmanSpectrum` -/

section MarkovAndSpectrumUnification

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- **Bridge between `TauCeti.Probability.fixedSpace` and `TauCeti.Probability.koopmanMarkov`**:
a real `Lᵖ` observable belongs to `fixedSpace T hT` if and only if its underlying `AEEqFun` germ is
fixed by `koopmanMarkov T hT`. -/
theorem mem_fixedSpace_iff_koopmanMarkov_eq_self {p : ℝ≥0∞} (hT : MeasurePreserving T μ μ)
    (g : Lp ℝ p μ) :
    g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) T hT ↔
      TauCeti.Probability.koopmanMarkov T hT (g : X →ₘ[μ] ℝ) = (g : X →ₘ[μ] ℝ) := by
  rw [TauCeti.Probability.mem_fixedSpace_iff, TauCeti.Probability.compMeasurePreserving_eq_self_iff,
    TauCeti.Probability.koopmanMarkov_eq_self_iff]

/-- Iterates of `TauCeti.Probability.koopmanMarkov` agree with the `AEEqFun` coercion of iterates
of `Lp.compMeasurePreserving`. -/
theorem koopmanMarkov_iterate_coeLp {p : ℝ≥0∞} (hT : MeasurePreserving T μ μ) (g : Lp ℝ p μ)
    (n : ℕ) :
    (TauCeti.Probability.koopmanMarkov T hT : (X →ₘ[μ] ℝ) → (X →ₘ[μ] ℝ))^[n] (g : X →ₘ[μ] ℝ) =
      (((Lp.compMeasurePreserving T hT)^[n] g : Lp ℝ p μ) : X →ₘ[μ] ℝ) := by
  rw [TauCeti.Probability.koopmanMarkov_iterate, Lp.compMeasurePreserving_iterate]
  apply AEEqFun.ext
  exact (TauCeti.Probability.coeFn_koopmanMarkov (T^[n]) (hT.iterate n) (g : X →ₘ[μ] ℝ)).trans
    (Lp.coeFn_compMeasurePreserving g (hT.iterate n)).symm

/-- **Bridge between `TauCeti.Probability.fixedSpace` over `ℂ` and
`MeasureTheory.IsKoopmanEigenfunction` at eigenvalue `1`**. -/
theorem mem_fixedSpace_complex_iff_isKoopmanEigenfunction_one (hT : MeasurePreserving T μ μ)
    {v : Lp ℂ 2 μ} (hv0 : v ≠ 0) :
    v ∈ TauCeti.Probability.fixedSpace (𝕜 := ℂ) (E := ℂ) (p := 2) T hT ↔
      MeasureTheory.IsKoopmanEigenfunction T μ 1 (v : X → ℂ) := by
  rw [TauCeti.Probability.mem_fixedSpace_iff]
  constructor
  · intro hv
    have hiso : Lp.compMeasurePreservingₗᵢ ℂ T hT v = (1 : ℂ) • v := by
      rw [Lp.compMeasurePreservingₗᵢ_apply, hv, one_smul]
    exact hT.isKoopmanEigenfunction_of_koopman_smul hv0 hiso
  · intro hv
    rw [TauCeti.Probability.compMeasurePreserving_eq_self_iff]
    exact hv.comp_ae_eq.trans (Eventually.of_forall fun _ ↦ one_mul _)

/-- On a finite measure space, `1` belongs to `MeasureTheory.koopmanL2PointSpectrum T μ hT` if and
only if `μ ≠ 0`. -/
theorem one_mem_koopmanL2PointSpectrum_iff [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    (1 : ℂ) ∈ MeasureTheory.koopmanL2PointSpectrum T μ hT ↔ μ ≠ 0 := by
  constructor
  · intro h1
    rcases MeasureTheory.mem_koopmanPointSpectrum_iff.mp
      (hT.koopmanL2PointSpectrum_subset_koopmanPointSpectrum h1) with ⟨_, hf⟩
    exact hf.measure_ne_zero
  · intro hμ
    rw [MeasureTheory.mem_koopmanL2PointSpectrum_iff]
    refine ⟨koopmanConstOne ℂ μ, (koopmanConstOne_ne_zero_iff ℂ μ).mpr hμ, ?_⟩
    rw [Lp.compMeasurePreservingₗᵢ_apply, compMeasurePreserving_koopmanConstOne hT, one_smul]

end MarkovAndSpectrumUnification

/-! ### 3. Ergodicity via one-dimensionality of `fixedSpace` -/

section FixedSpaceErgodic

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma ae_eq_const_rclike_of_ergodic {𝕜 : Type*} [RCLike 𝕜] (hT : Ergodic T μ)
    {f : X → 𝕜} (hf : AEStronglyMeasurable f μ) (hinv : f ∘ T =ᵐ[μ] f) :
    ∃ c : 𝕜, f =ᵐ[μ] Function.const X c := by
  have hre_asm : AEStronglyMeasurable (fun x ↦ RCLike.re (f x)) μ :=
    RCLike.continuous_re.comp_aestronglyMeasurable hf
  have him_asm : AEStronglyMeasurable (fun x ↦ RCLike.im (f x)) μ :=
    RCLike.continuous_im.comp_aestronglyMeasurable hf
  have hre_inv : (fun x ↦ RCLike.re (f x)) ∘ T =ᵐ[μ] fun x ↦ RCLike.re (f x) :=
    hinv.mono fun _ hx ↦ congrArg RCLike.re hx
  have him_inv : (fun x ↦ RCLike.im (f x)) ∘ T =ᵐ[μ] fun x ↦ RCLike.im (f x) :=
    hinv.mono fun _ hx ↦ congrArg RCLike.im hx
  obtain ⟨a, ha⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hre_asm hre_inv
  obtain ⟨b, hb⟩ := hT.ae_eq_const_of_ae_eq_comp_ae him_asm him_inv
  refine ⟨(a : 𝕜) + (b : 𝕜) * RCLike.I, ?_⟩
  filter_upwards [ha, hb] with x hax hbx
  dsimp [Function.const] at hax hbx ⊢
  calc
    f x = (RCLike.re (f x) : 𝕜) + (RCLike.im (f x) : 𝕜) * RCLike.I :=
      (RCLike.re_add_im (f x)).symm
    _ = (a : 𝕜) + (b : 𝕜) * RCLike.I := by rw [hax, hbx]

/-- **Subspace characterization of ergodicity over `ℝ` or `ℂ`**: for any measure-preserving
transformation `T` of a finite measure space `(X, μ)`, `TauCeti.Probability.fixedSpace` on
`Lp 𝕜 2 μ` coincides with `koopmanConstSubspace 𝕜 μ` if and only if `T` is ergodic. -/
theorem fixedSpace_eq_constSubspace_iff_ergodic {𝕜 : Type*} [RCLike 𝕜]
    (hT : MeasurePreserving T μ μ) :
    TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT =
        koopmanConstSubspace 𝕜 μ ↔
      Ergodic T μ := by
  constructor
  · intro hfix
    refine Ergodic.of_preimage_eq hT fun A hA hA_inv ↦ ?_
    let u : Lp 𝕜 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : 𝕜)
    have hu_fix : u ∈ TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT := by
      rw [TauCeti.Probability.mem_fixedSpace_iff,
        TauCeti.Probability.compMeasurePreserving_eq_self_iff]
      have hc := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
        (hμs := measure_ne_top μ A) (c := (1 : 𝕜))
      have hpt : (A.indicator fun _ ↦ (1 : 𝕜)) ∘ T =ᵐ[μ] A.indicator fun _ ↦ (1 : 𝕜) := by
        refine Eventually.of_forall fun x ↦ ?_
        change A.indicator (fun _ ↦ (1 : 𝕜)) (T x) = A.indicator (fun _ ↦ (1 : 𝕜)) x
        have hmem : T x ∈ A ↔ x ∈ A := by
          rw [← Set.mem_preimage, hA_inv]
        by_cases hx : x ∈ A
        · simp [hx, hmem.mpr hx]
        · simp [hx, mt hmem.mp hx]
      exact (hT.quasiMeasurePreserving.ae_eq_comp hc).trans (hpt.trans hc.symm)
    rw [hfix, mem_koopmanConstSubspace_iff_ae_eq_const] at hu_fix
    obtain ⟨c, hc⟩ := hu_fix
    have hind : A.indicator (fun _ ↦ (1 : 𝕜)) =ᵐ[μ] Function.const X c :=
      (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
        (hμs := measure_ne_top μ A) (c := (1 : 𝕜))).symm.trans hc
    by_cases hc0 : c = 0
    · subst hc0
      have hae : ∀ᵐ x ∂μ, x ∉ A := hind.mono fun x hx hxA ↦ by
        simp [hxA, Function.const] at hx
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inr hae)
    · have hae : ∀ᵐ x ∂μ, x ∈ A := hind.mono fun x hx ↦ by
        by_contra hxA
        simp only [Set.indicator_of_notMem hxA, Function.const_apply] at hx
        exact hc0 hx.symm
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inl hae)
  · intro herg
    refine le_antisymm ?_ (koopmanConstSubspace_le_fixedSpace hT)
    intro g hg
    rw [TauCeti.Probability.mem_fixedSpace_iff,
      TauCeti.Probability.compMeasurePreserving_eq_self_iff] at hg
    obtain ⟨c, hc⟩ := ae_eq_const_rclike_of_ergodic herg (Lp.aestronglyMeasurable g) hg
    exact mem_koopmanConstSubspace_iff_ae_eq_const.mpr ⟨c, hc⟩

/-- **One-dimensional `fixedSpace` characterization of ergodicity (`Module.finrank` form)** on a
nonzero finite measure space `(X, μ)`. -/
theorem koopmanIsometry_fixedSpace_finrank_eq_one_iff_ergodic {𝕜 : Type*} [RCLike 𝕜]
    (hT : MeasurePreserving T μ μ) (hμ : μ ≠ 0) :
    Module.finrank 𝕜 (TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT) = 1 ↔
      Ergodic T μ := by
  have h1_ne : koopmanConstOne 𝕜 μ ≠ 0 := (koopmanConstOne_ne_zero_iff 𝕜 μ).mpr hμ
  have hfinrank_const : Module.finrank 𝕜 (koopmanConstSubspace 𝕜 μ) = 1 :=
    finrank_span_singleton h1_ne
  constructor
  · intro hfr
    by_cases hfd : FiniteDimensional 𝕜
        (TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT)
    · have heq := (Submodule.eq_of_le_of_finrank_eq (koopmanConstSubspace_le_fixedSpace hT)
        (hfinrank_const.trans hfr.symm)).symm
      exact (fixedSpace_eq_constSubspace_iff_ergodic (𝕜 := 𝕜) hT).mp heq
    · exfalso
      have h0 : Module.finrank 𝕜
          (TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT) = 0 :=
        Module.finrank_of_not_finite hfd
      omega
  · intro herg
    rw [(fixedSpace_eq_constSubspace_iff_ergodic (𝕜 := 𝕜) hT).mpr herg, hfinrank_const]

/-- **One-dimensional `fixedSpace` characterization of ergodicity (`Module.rank` form)**: on any
nonzero finite measure space `(X, μ)`, the `L²` fixed-point submodule of the Koopman isometry has
`𝕜`-rank `1` if and only if `T` is ergodic. -/
theorem koopmanIsometry_fixedSpace_oneDim_iff_ergodic {𝕜 : Type*} [RCLike 𝕜]
    (hT : MeasurePreserving T μ μ) (hμ : μ ≠ 0) :
    Module.rank 𝕜 (TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT) = 1 ↔
      Ergodic T μ := by
  rw [← koopmanIsometry_fixedSpace_finrank_eq_one_iff_ergodic (𝕜 := 𝕜) hT hμ]
  constructor
  · intro hrank
    have hfg : Module.Finite 𝕜
        (TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT) :=
      Module.finite_of_rank_eq_one hrank
    exact Module.finrank_eq_of_rank_eq (by simpa using hrank)
  · intro hfr
    have hfd : FiniteDimensional 𝕜
        (TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hT) :=
      FiniteDimensional.of_finrank_pos (by omega)
    rw [← Module.finrank_eq_rank, hfr]
    simp

end FixedSpaceErgodic

/-! ### 4. Von Neumann mean-ergodic projection, conditional expectation, and `BirkhoffLp` -/

section VonNeumannAndCondExp

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

private lemma starProjection_fixedSpace_eq_metProjection (hT : MeasurePreserving T μ μ)
    (g : Lp ℝ 2 μ) :
    (TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT).starProjection g =
      TauCeti.Probability.metProjection (𝕜 := ℝ) (E := ℝ) T hT g :=
  Submodule.eq_starProjection_of_mem_orthogonal
    (TauCeti.Probability.metProjection_mem_fixedSpace T hT g)
    (TauCeti.Probability.sub_metProjection_mem_orthogonal T hT g)

/-- **Von Neumann mean-ergodic to conditional-expectation projection bridge**: on an arbitrary
measure space `(X, μ)`, orthogonal projection onto `TauCeti.Probability.fixedSpace`,
`TauCeti.Probability.metProjection`, and Mathlib's `L²` conditional expectation given
`MeasurableSpace.invariants T` coincide identically, and operator Birkhoff averages converge in
`Lp ℝ 2 μ` to this common projection. -/
theorem vonNeumannMeanErgodic_eq_condExpProjection (hT : MeasurePreserving T μ μ)
    (g : Lp ℝ 2 μ) :
    (TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT).starProjection g =
        (MeasureTheory.condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g : Lp ℝ 2 μ) ∧
      TauCeti.Probability.metProjection (𝕜 := ℝ) T hT g =
        (MeasureTheory.condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g : Lp ℝ 2 μ) ∧
      Tendsto (fun n : ℕ ↦
          birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap id n g)
        atTop (𝓝 (MeasureTheory.condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) g : Lp ℝ 2 μ)) := by
  have hmet := TauCeti.Probability.metProjection_eq_condExpL2 T hT g
  exact ⟨(starProjection_fixedSpace_eq_metProjection hT g).trans hmet, hmet,
    TauCeti.Probability.birkhoffAverage_tendsto_condExpL2 T hT g⟩

/-- Under `Ergodic T μ` on a finite measure space, `TauCeti.Probability.metProjection` collapses to
`koopmanMeanProj ℝ μ`. -/
theorem metProjection_eq_koopmanMeanProj_of_ergodic [IsFiniteMeasure μ] (herg : Ergodic T μ) :
    TauCeti.Probability.metProjection (𝕜 := ℝ) (E := ℝ) T herg.toMeasurePreserving =
      koopmanMeanProj ℝ μ := by
  apply ContinuousLinearMap.ext
  intro g
  rw [koopmanMeanProj_def]
  let hT := herg.toMeasurePreserving
  let K₁ := TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT
  let K₂ := koopmanConstSubspace ℝ μ
  have hsub : K₁ = K₂ := (fixedSpace_eq_constSubspace_iff_ergodic (𝕜 := ℝ) hT).mpr herg
  have hm1 : TauCeti.Probability.metProjection (𝕜 := ℝ) (E := ℝ) T hT g ∈ K₂ := by
    rw [← hsub]; exact TauCeti.Probability.metProjection_mem_fixedSpace T hT g
  have hm2 : g - TauCeti.Probability.metProjection (𝕜 := ℝ) (E := ℝ) T hT g ∈ K₂ᗮ := by
    rw [← hsub]; exact TauCeti.Probability.sub_metProjection_mem_orthogonal T hT g
  exact (Submodule.eq_starProjection_of_mem_orthogonal hm1 hm2).symm

/-- Bidirectional equivalence on finite measure spaces: `T` is ergodic if and only if
`TauCeti.Probability.metProjection` coincides with `koopmanMeanProj ℝ μ`. -/
theorem ergodic_iff_metProjection_eq_koopmanMeanProj [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      TauCeti.Probability.metProjection (𝕜 := ℝ) (E := ℝ) T hT = koopmanMeanProj ℝ μ := by
  refine ⟨fun herg ↦ metProjection_eq_koopmanMeanProj_of_ergodic herg, fun hproj ↦ ?_⟩
  rw [← fixedSpace_eq_constSubspace_iff_ergodic (𝕜 := ℝ) hT]
  refine le_antisymm ?_ (koopmanConstSubspace_le_fixedSpace hT)
  intro g hg
  have hfix : TauCeti.Probability.metProjection (𝕜 := ℝ) (E := ℝ) T hT g = g :=
    (TauCeti.Probability.metProjection_eq_self_iff T hT g).mpr hg
  rw [hproj, koopmanMeanProj_eq_self_iff] at hfix
  exact hfix

/-- **`BirkhoffLp` mean-ergodic bridge under ergodicity**: for any square-integrable observable
`f` on a finite measure space, the pointwise Birkhoff averages `birkhoffAverage ℝ T f n` converge in
`L²` (`eLpNorm · 2 μ`) to the constant spatial average `(μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ`. -/
theorem birkhoffLp_eLpNorm_tendsto_average_of_ergodic [IsFiniteMeasure μ] (herg : Ergodic T μ)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ ↦
        eLpNorm (birkhoffAverage ℝ T f n -
          Function.const X ((μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ)) 2 μ)
      atTop (𝓝 0) := by
  let hT := herg.toMeasurePreserving
  have hlim := TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) T hT (hf.toLp f)
  rw [metProjection_eq_koopmanMeanProj_of_ergodic herg, Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  refine hlim.congr fun n ↦ eLpNorm_congr_ae ?_
  have hba : ⇑(birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
      id n (hf.toLp f)) =ᵐ[μ] birkhoffAverage ℝ T f n := by
    rw [LinearIsometry.coe_toContinuousLinearMap, Lp.coe_compMeasurePreservingₗᵢ]
    exact (Lp.coeFn_birkhoffAverage_compMeasurePreserving ℝ (hf.toLp f) hT n).trans
      (hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hf.coeFn_toLp n)
  have hmean : ⇑(koopmanMeanProj ℝ μ (hf.toLp f)) =ᵐ[μ]
      Function.const X ((μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ) := by
    rw [koopmanMeanProj_apply_eq_smul, integral_congr_ae hf.coeFn_toLp]
    refine (Lp.coeFn_smul ((μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ) (koopmanConstOne ℝ μ)).trans ?_
    exact (coeFn_koopmanConstOne ℝ μ).mono fun _ hx ↦ by simp [hx]
  exact hba.sub hmean

end VonNeumannAndCondExp

/-! ### 5. Weak-`L²` Koopman mixing characterizations and Cesàro weak-mixing criterion -/

section WeakTendstoMixing

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma compMeasurePreservingₗᵢ_iterate_apply (hT : MeasurePreserving T μ μ) (n : ℕ)
    (u : Lp 𝕜 2 μ) :
    (Lp.compMeasurePreservingₗᵢ 𝕜 T hT : Lp 𝕜 2 μ → Lp 𝕜 2 μ)^[n] u =
      (Lp.compMeasurePreserving T hT)^[n] u := by
  rw [Lp.coe_compMeasurePreservingₗᵢ]

omit [IsFiniteMeasure μ] in
private lemma compMeasurePreservingₗᵢ_iterate_add (hT : MeasurePreserving T μ μ) (n : ℕ)
    (u₁ u₂ : Lp 𝕜 2 μ) :
    (Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] (u₁ + u₂) =
      (Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u₁ +
        (Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u₂ := by
  rw [compMeasurePreservingₗᵢ_iterate_apply, compMeasurePreservingₗᵢ_iterate_apply,
    compMeasurePreservingₗᵢ_iterate_apply, Lp.compMeasurePreserving_iterate,
    map_add]

private lemma compMeasurePreservingₗᵢ_iterate_meanProj (hT : MeasurePreserving T μ μ) (n : ℕ)
    (u : Lp 𝕜 2 μ) :
    (Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] (koopmanMeanProj 𝕜 μ u) = koopmanMeanProj 𝕜 μ u := by
  obtain ⟨c, hc⟩ := mem_koopmanConstSubspace_iff.mp (koopmanMeanProj_mem_constSubspace u)
  rw [← hc, compMeasurePreservingₗᵢ_iterate_apply, Lp.compMeasurePreserving_iterate,
    ← Lp.compMeasurePreservingₗᵢ_apply 𝕜 (hT.iterate n), map_smul,
    Lp.compMeasurePreservingₗᵢ_apply 𝕜 (hT.iterate n),
    compMeasurePreserving_koopmanConstOne (hT.iterate n)]

private lemma tendsto_inner_mul_univ_iff_weakTendsto (hT : MeasurePreserving T μ μ)
    (u v : Lp 𝕜 2 μ) :
    Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
        atTop (𝓝 (starRingEnd 𝕜 (∫ x, (u : X → 𝕜) x ∂μ) * ∫ x, (v : X → 𝕜) x ∂μ)) ↔
      Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u, v⟫_𝕜)
        atTop (𝓝 ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜) := by
  by_cases hμ : μ = 0
  · subst hμ
    constructor
    · intro _
      have h0 : ∀ n : ℕ, ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u, v⟫_𝕜 =
          ⟪koopmanMeanProj 𝕜 (0 : Measure X) u, v⟫_𝕜 := fun n ↦ by
        rw [lp_zero_eq ((Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u) 0,
          lp_zero_eq (koopmanMeanProj 𝕜 (0 : Measure X) u) 0]
      simp_rw [h0]
      exact tendsto_const_nhds
    · intro _
      simp
  · have huniv_pos : 0 < μ.real Set.univ := measureReal_univ_pos_of_ne_zero hμ
    have huniv_ne : (μ.real Set.univ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr huniv_pos.ne'
    constructor
    · intro h
      have hmul := h.mul_const (μ.real Set.univ : 𝕜)⁻¹
      rw [← inner_koopmanMeanProj_left_mul_univ u v, mul_inv_cancel_right₀ huniv_ne] at hmul
      refine hmul.congr fun n ↦ ?_
      rw [compMeasurePreservingₗᵢ_iterate_apply hT n u, mul_inv_cancel_right₀ huniv_ne]
    · intro h
      have hmul := h.mul_const (μ.real Set.univ : 𝕜)
      rw [inner_koopmanMeanProj_left_mul_univ u v] at hmul
      refine hmul.congr fun n ↦ ?_
      rw [compMeasurePreservingₗᵢ_iterate_apply hT n u]

/-- **Weak-`L²` Koopman operator characterization of strong mixing**: for any `[RCLike 𝕜]` and any
measure-preserving transformation `T` of a finite measure space `(X, μ)`, strong mixing holds if and
only if the Koopman iterates `(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u` converge weakly in
`Lp 𝕜 2 μ` to `koopmanMeanProj 𝕜 μ u` for all `u : Lp 𝕜 2 μ`. -/
theorem mixingCriterion_iff_koopman_weakTendsto (hT : MeasurePreserving T μ μ) :
    MeasureTheory.IsStronglyMixing T μ ↔
      ∀ u v : Lp 𝕜 2 μ,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜) := by
  rw [hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike (𝕜 := 𝕜)]
  exact forall₂_congr fun u v ↦ tendsto_inner_mul_univ_iff_weakTendsto hT u v

/-- **Orthogonal zero-mean weak-convergence characterization of strong mixing**: `T` is strongly
mixing if and only if `U_T^n u ⇀ 0` in `Lp 𝕜 2 μ` for every zero-mean observable
`u ∈ (koopmanConstSubspace 𝕜 μ)ᗮ`. -/
theorem isStronglyMixing_iff_weakTendsto_zero_on_orthogonal (hT : MeasurePreserving T μ μ) :
    MeasureTheory.IsStronglyMixing T μ ↔
      ∀ u ∈ (koopmanConstSubspace 𝕜 μ)ᗮ, ∀ v : Lp 𝕜 2 μ,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 0) := by
  rw [mixingCriterion_iff_koopman_weakTendsto (𝕜 := 𝕜) hT]
  constructor
  · intro h u hu v
    have hproj0 : koopmanMeanProj 𝕜 μ u = 0 := by
      rw [koopmanMeanProj_apply_eq_smul, mem_orthogonal_koopmanConstSubspace_iff.mp hu,
        mul_zero, zero_smul]
    simpa [hproj0] using h u v
  · intro horth u v
    let w : Lp 𝕜 2 μ := u - koopmanMeanProj 𝕜 μ u
    have hw_orth : w ∈ (koopmanConstSubspace 𝕜 μ)ᗮ := sub_koopmanMeanProj_mem_orthogonal u
    have hdecomp (n : ℕ) :
        ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u, v⟫_𝕜 =
          ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] w, v⟫_𝕜 + ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜 := by
      have hu_eq : u = w + koopmanMeanProj 𝕜 μ u := (sub_add_cancel u _).symm
      conv_lhs => rw [hu_eq]
      rw [compMeasurePreservingₗᵢ_iterate_add hT n w (koopmanMeanProj 𝕜 μ u),
        compMeasurePreservingₗᵢ_iterate_meanProj hT n u, inner_add_left]
    simp_rw [hdecomp]
    simpa only [zero_add] using (horth w hw_orth v).add_const ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜

/-- **Dense-subset weak-`L²` Koopman criterion for strong mixing**. -/
theorem dense_mixingCriterion_iff_koopman_weakTendsto (hT : MeasurePreserving T μ μ)
    {D : Set (Lp 𝕜 2 μ)} (hD : Dense D) :
    MeasureTheory.IsStronglyMixing T μ ↔
      ∀ u ∈ D, ∀ v ∈ D,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜) := by
  rw [hT.isStronglyMixing_iff_dense_tendsto_inner hD]
  exact forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦
    tendsto_inner_mul_univ_iff_weakTendsto hT u v

/-- **Spanning-set weak-`L²` Koopman criterion for strong mixing**. -/
theorem span_mixingCriterion_iff_koopman_weakTendsto (hT : MeasurePreserving T μ μ)
    {S : Set (Lp 𝕜 2 μ)} (hS : (Submodule.span 𝕜 S).topologicalClosure = ⊤) :
    MeasureTheory.IsStronglyMixing T μ ↔
      ∀ u ∈ S, ∀ v ∈ S,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜) := by
  rw [hT.isStronglyMixing_iff_span_tendsto_inner hS]
  exact forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦
    tendsto_inner_mul_univ_iff_weakTendsto hT u v

private lemma memLp_two_prod_self (u : Lp ℝ 2 μ) :
    MemLp (fun p : X × X ↦ (u : X → ℝ) p.1 * (u : X → ℝ) p.2) 2 (μ.prod μ) := by
  have h1_asm : AEStronglyMeasurable (fun p : X × X ↦ (u : X → ℝ) p.1) (μ.prod μ) :=
    (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2_asm : AEStronglyMeasurable (fun p : X × X ↦ (u : X → ℝ) p.2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmul_asm : AEStronglyMeasurable (fun p : X × X ↦ (u : X → ℝ) p.1 * (u : X → ℝ) p.2)
      (μ.prod μ) := h1_asm.mul h2_asm
  have heLp : eLpNorm (fun p : X × X ↦ (u : X → ℝ) p.1 * (u : X → ℝ) p.2) 2 (μ.prod μ) < ∞ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmul_asm,
      ENNReal.toReal_ofNat]
    have hprod_eq : ∀ p : X × X,
        ‖(u : X → ℝ) p.1 * (u : X → ℝ) p.2‖ₑ ^ (2 : ℝ) =
          ‖(u : X → ℝ) p.1‖ₑ ^ (2 : ℝ) * ‖(u : X → ℝ) p.2‖ₑ ^ (2 : ℝ) := fun p ↦ by
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    simp_rw [hprod_eq]
    rw [lintegral_prod_mul
      ((Lp.aestronglyMeasurable u).aemeasurable.eNorm.pow_const (2 : ℝ))
      ((Lp.aestronglyMeasurable u).aemeasurable.eNorm.pow_const (2 : ℝ))]
    have hu_fin := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u)).mp
      (memLp_iff.mp (Lp.memLp u))
    rw [ENNReal.toReal_ofNat] at hu_fin
    exact ENNReal.mul_lt_top hu_fin hu_fin
  exact memLp_iff.mpr heLp

private lemma integrable_and_integral_finset_range_sum {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (n : ℕ) {f : ℕ → Y → ℝ} (hf : ∀ k, Integrable (f k) ν) :
    Integrable (fun y ↦ ∑ k ∈ Finset.range n, f k y) ν ∧
      (∑ k ∈ Finset.range n, ∫ y, f k y ∂ν) = ∫ y, (∑ k ∈ Finset.range n, f k y) ∂ν := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨integrable_zero _ _ _, by simp⟩
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ⟨ih.1.add (hf m), by rw [ih.2, ← integral_add ih.1 (hf m)]⟩

/-- **`L²` Cesàro Koopman inner-product characterization of weak mixing** over `ℝ`. -/
theorem isWeaklyMixing_iff_koopman_cesaro_inner_tendsto (hT : MeasurePreserving T μ μ) :
    MeasureTheory.IsWeaklyMixing T μ ↔
      ∀ u v : Lp ℝ 2 μ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] u, v⟫_ℝ - ⟪koopmanMeanProj ℝ μ u, v⟫_ℝ|)
          atTop (𝓝 0) := by
  constructor
  · intro hwm
    have hTT : Ergodic (Prod.map T T) (μ.prod μ) :=
      hT.isWeaklyMixing_iff_ergodic_prod_self.mp hwm
    intro u v
    let w : Lp ℝ 2 μ := u - koopmanMeanProj ℝ μ u
    have hw_int : ∫ x, (w : X → ℝ) x ∂μ = 0 :=
      (mem_orthogonal_koopmanConstSubspace_iff (𝕜 := ℝ)).mp (sub_koopmanMeanProj_mem_orthogonal u)
    have hdiff_eq (k : ℕ) :
        ⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] u, v⟫_ℝ - ⟪koopmanMeanProj ℝ μ u, v⟫_ℝ =
          ⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ := by
      have hu_eq : u = w + koopmanMeanProj ℝ μ u := (sub_add_cancel u _).symm
      conv_lhs => rw [hu_eq]
      rw [compMeasurePreservingₗᵢ_iterate_add hT k w (koopmanMeanProj ℝ μ u),
        compMeasurePreservingₗᵢ_iterate_meanProj hT k u,
        ← hu_eq, inner_add_left, add_sub_cancel_right]
    simp_rw [hdiff_eq]
    let F : X × X → ℝ := fun p ↦ (w : X → ℝ) p.1 * (w : X → ℝ) p.2
    let G : X × X → ℝ := fun p ↦ (v : X → ℝ) p.1 * (v : X → ℝ) p.2
    have hF_lp : MemLp F 2 (μ.prod μ) := memLp_two_prod_self w
    have hG_lp : MemLp G 2 (μ.prod μ) := memLp_two_prod_self v
    have hF_int0 : ∫ p, F p ∂(μ.prod μ) = 0 := by
      dsimp [F]
      rw [integral_prod_mul, hw_int, zero_mul]
    have hiter_prod (k : ℕ) (p : X × X) : (Prod.map T T)^[k] p = (T^[k] p.1, T^[k] p.2) := by
      induction k generalizing p with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', Prod.map_apply, ih]
    have hsq_eq (k : ℕ) :
        (⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ) ^ 2 =
          ∫ p, F ((Prod.map T T)^[k] p) * G p ∂(μ.prod μ) := by
      have hinner : ⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ =
          ∫ x, (w : X → ℝ) (T^[k] x) * (v : X → ℝ) x ∂μ := by
        rw [compMeasurePreservingₗᵢ_iterate_apply, Lp.compMeasurePreserving_iterate, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving w (hT.iterate k)] with x hx
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        rw [hx, Function.comp_apply, mul_comm]
      have hFG : (fun p : X × X ↦ F ((Prod.map T T)^[k] p) * G p) =
          fun p ↦ ((w : X → ℝ) (T^[k] p.1) * (v : X → ℝ) p.1) *
            ((w : X → ℝ) (T^[k] p.2) * (v : X → ℝ) p.2) := by
        ext p; simp only [F, G, hiter_prod]; ring
      rw [hinner, sq, hFG]
      exact (integral_prod_mul (μ := μ) (ν := μ)
        (fun x ↦ (w : X → ℝ) (T^[k] x) * (v : X → ℝ) x)
        (fun x ↦ (w : X → ℝ) (T^[k] x) * (v : X → ℝ) x)).symm
    have hces_sq : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        (⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ) ^ 2) atTop (𝓝 0) := by
      simp_rw [hsq_eq]
      let hTT_mp := hTT.toMeasurePreserving
      let uF : Lp ℝ 2 (μ.prod μ) := hF_lp.toLp F
      let uG : Lp ℝ 2 (μ.prod μ) := hG_lp.toLp G
      have hbirk_inner (n : ℕ) :
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ p, F ((Prod.map T T)^[k] p) * G p ∂(μ.prod μ) =
            ⟪birkhoffAverage ℝ
              (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T T) hTT_mp).toContinuousLinearMap
              id n uF, uG⟫_ℝ := by
        have hint_k (k : ℕ) :
            Integrable (fun p : X × X ↦ F ((Prod.map T T)^[k] p) * G p) (μ.prod μ) :=
          (hF_lp.comp_measurePreserving ((hT.prod hT).iterate k)).integrable_mul hG_lp
        rw [(integrable_and_integral_finset_range_sum n hint_k).2, ← integral_const_mul,
          L2.inner_def]
        have hba_ae : ⇑(birkhoffAverage ℝ
            (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T T) hTT_mp).toContinuousLinearMap
            id n uF) =ᵐ[μ.prod μ] birkhoffAverage ℝ (Prod.map T T) F n := by
          rw [LinearIsometry.coe_toContinuousLinearMap,
            Lp.coe_compMeasurePreservingₗᵢ]
          exact (Lp.coeFn_birkhoffAverage_compMeasurePreserving ℝ uF hTT_mp n).trans
            (hTT_mp.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hF_lp.coeFn_toLp n)
        refine integral_congr_ae ?_
        filter_upwards [hba_ae, hG_lp.coeFn_toLp] with p hp hgp
        change (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F ((Prod.map T T)^[k] p) * G p =
          RCLike.re (inner ℝ
            ((birkhoffAverage ℝ
              (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T T) hTT_mp).toContinuousLinearMap
              id n uF : Lp ℝ 2 (μ.prod μ)) p)
            ((uG : Lp ℝ 2 (μ.prod μ)) p))
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        rw [hp, hgp]
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp_rw [hbirk_inner]
      have hba_lim := TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ)
        (Prod.map T T) hTT_mp uF
      rw [metProjection_eq_koopmanMeanProj_of_ergodic hTT] at hba_lim
      have hproj0 : koopmanMeanProj ℝ (μ.prod μ) uF = 0 := by
        rw [koopmanMeanProj_apply_eq_smul, integral_congr_ae hF_lp.coeFn_toLp, hF_int0,
          mul_zero, zero_smul]
      rw [hproj0] at hba_lim
      simpa only [inner_zero_left] using hba_lim.inner tendsto_const_nhds
    have hcs (n : ℕ) :
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ|) ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            (⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hsum_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
          (fun _ ↦ (1 : ℝ))
          (fun k ↦ |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          sq_abs] at hsum_sq
        rw [mul_pow, inv_pow]
        have hmul := mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
        calc
          ((n : ℝ) ^ 2)⁻¹ * (∑ k ∈ Finset.range n,
              |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ|) ^ 2
            ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ k ∈ Finset.range n,
                (⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ) ^ 2) := hmul
          _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
                (⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ) ^ 2 := by
              field_simp [hn_pos.ne']
    refine squeeze_zero
      (fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (fun n ↦ ?_)
      ((Real.continuous_sqrt.tendsto 0).comp hces_sq |>.trans (by simp))
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ| :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ|
        = Real.sqrt (((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ|) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            (⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] w, v⟫_ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (hcs n)
  · intro hces
    refine MeasureTheory.isWeaklyMixing_iff_of_isFiniteMeasure.mpr ⟨hT, fun A B hA hB ↦ ?_⟩
    let u : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
    let v : Lp ℝ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ)
    have hterm (k : ℕ) :
        |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B| =
          |⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] u, v⟫_ℝ - ⟪koopmanMeanProj ℝ μ u, v⟫_ℝ| *
            μ.real Set.univ := by
      have h1 : ⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] u, v⟫_ℝ =
          μ.real (T^[k] ⁻¹' A ∩ B) := by
        dsimp [u, v]
        rw [compMeasurePreservingₗᵢ_iterate_apply, Lp.compMeasurePreserving_iterate]
        have hcomp : Lp.compMeasurePreserving (T^[k]) (hT.iterate k)
            (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)) =
            indicatorConstLp 2 ((hT.iterate k).measurable hA)
              (measure_ne_top μ (T^[k] ⁻¹' A)) (1 : ℝ) := by
          apply Lp.ext
          refine (Lp.coeFn_compMeasurePreserving _ (hT.iterate k)).trans ?_
          refine ((hT.iterate k).quasiMeasurePreserving.ae_eq_comp
            (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
              (hμs := measure_ne_top μ A) (c := (1 : ℝ)))).trans ?_
          exact (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := T^[k] ⁻¹' A)
            (hs := (hT.iterate k).measurable hA) (hμs := measure_ne_top μ (T^[k] ⁻¹' A))
            (c := (1 : ℝ))).symm
        rw [hcomp]
        simpa using L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℝ)
          ((hT.iterate k).measurable hA) hB
      have hu_int : ∫ x, (u : X → ℝ) x ∂μ = μ.real A := by
        simpa [u] using integral_indicatorConstLp hA (measure_ne_top μ A) (1 : ℝ)
      have hv_int : ∫ x, (v : X → ℝ) x ∂μ = μ.real B := by
        simpa [v] using integral_indicatorConstLp hB (measure_ne_top μ B) (1 : ℝ)
      have h2 : ⟪koopmanMeanProj ℝ μ u, v⟫_ℝ * μ.real Set.univ = μ.real A * μ.real B := by
        simpa [hu_int, hv_int] using inner_koopmanMeanProj_left_mul_univ u v
      have hsub : μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B =
          (⟪(Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] u, v⟫_ℝ - ⟪koopmanMeanProj ℝ μ u, v⟫_ℝ) *
            μ.real Set.univ := by
        rw [sub_mul, h1, h2]
      rw [hsub, abs_mul, abs_of_nonneg measureReal_nonneg]
    simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
    simpa only [zero_mul] using (hces u v).mul_const (μ.real Set.univ)

end WeakTendstoMixing

/-! ### 6. Mixing hierarchy in Koopman form and strictness separation witnesses -/

section MixingHierarchyAndWitnesses

/-- **Mixing implication hierarchy**: Rokhlin exactness implies strong mixing, strong mixing
implies weak mixing, and weak mixing implies ergodicity on any measurable space `(X, μ)`. -/
theorem exactness_implies_strongMixing_implies_ergodic {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} :
    (MeasureTheory.IsExact T μ → MeasureTheory.IsStronglyMixing T μ) ∧
      (MeasureTheory.IsStronglyMixing T μ → MeasureTheory.IsWeaklyMixing T μ) ∧
      (MeasureTheory.IsWeaklyMixing T μ → Ergodic T μ) :=
  ⟨fun h ↦ h.isStronglyMixing, fun h ↦ h.isWeaklyMixing, fun h ↦ h.ergodic⟩

/-- Every Rokhlin-exact transformation satisfies weak-`L²` Koopman convergence to
`koopmanMeanProj`. -/
theorem koopman_weakTendsto_meanProj_of_isExact {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hex : MeasureTheory.IsExact T μ) :
    ∀ u v : Lp 𝕜 2 μ,
      Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreservingₗᵢ 𝕜 T hex.measurePreserving)^[n] u, v⟫_𝕜)
        atTop (𝓝 ⟪koopmanMeanProj 𝕜 μ u, v⟫_𝕜) :=
  (mixingCriterion_iff_koopman_weakTendsto (𝕜 := 𝕜) hex.measurePreserving).mp hex.isStronglyMixing

/-- Every weakly mixing transformation collapses `TauCeti.Probability.fixedSpace` to
`koopmanConstSubspace`. -/
theorem fixedSpace_eq_constSubspace_of_isWeaklyMixing {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (hwm : MeasureTheory.IsWeaklyMixing T μ) :
    TauCeti.Probability.fixedSpace (𝕜 := 𝕜) (E := 𝕜) (p := 2) T hwm.measurePreserving =
      @koopmanConstSubspace X _ 𝕜 _ μ hwm.isFiniteMeasure := by
  have : IsFiniteMeasure μ := hwm.isFiniteMeasure
  exact (fixedSpace_eq_constSubspace_iff_ergodic (𝕜 := 𝕜) hwm.measurePreserving).mpr hwm.ergodic

/-- **Non-ergodic fixed-space witness on `(Bool, uniformBoolMeasure)`**: the identity map preserves
`uniformBoolMeasure`, fails ergodicity, and has `ℂ`-Koopman fixed space of rank strictly greater
than `1`. -/
theorem one_lt_rank_fixedSpace_id_uniformBoolMeasure :
    ¬ Ergodic (id : Bool → Bool) MeasureTheory.uniformBoolMeasure ∧
      1 < Module.rank ℂ (TauCeti.Probability.fixedSpace (𝕜 := ℂ) (E := ℂ) (p := 2)
        (id : Bool → Bool) (MeasurePreserving.id MeasureTheory.uniformBoolMeasure)) := by
  refine ⟨MeasureTheory.not_ergodic_id_uniformBoolMeasure, ?_⟩
  rw [TauCeti.Probability.fixedSpace_id]
  have htop : Module.rank ℂ (⊤ : Submodule ℂ (Lp ℂ 2 MeasureTheory.uniformBoolMeasure)) =
      Module.rank ℂ (Lp ℂ 2 MeasureTheory.uniformBoolMeasure) :=
    LinearEquiv.rank_eq Submodule.topEquiv
  rw [htop]
  refine MeasureTheory.one_lt_rank_Lp_two_of_exists_measurableSet ⟨{true},
    MeasurableSet.singleton true, ?_, ?_⟩
  · rw [MeasureTheory.uniformBoolMeasure_singleton]; norm_num
  · have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [hcompl, MeasureTheory.uniformBoolMeasure_singleton]; norm_num

/-- **Strictness of the Koopman mixing hierarchy on nontrivial probability spaces**:
1. the one-sided fair Bernoulli shift on `ℕ → Bool` is Rokhlin exact;
2. there exists a probability-preserving system on `ℤ → Bool` that is strongly mixing yet not
   exact;
3. Boolean negation on `(Bool, uniformBoolMeasure)` is ergodic (with `1`-dimensional Koopman fixed
   space) yet not weakly mixing. -/
theorem strict_koopman_mixing_hierarchy_witnesses :
    MeasureTheory.IsExact (TauCeti.Probability.shift Bool)
        (Measure.infinitePi fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure) ∧
      (∃ (μ : Measure (ℤ → Bool)) (T : (ℤ → Bool) → (ℤ → Bool)),
        IsProbabilityMeasure μ ∧ MeasureTheory.IsStronglyMixing T μ ∧
          ¬ MeasureTheory.IsExact T μ) ∧
      (Ergodic Bool.not MeasureTheory.uniformBoolMeasure ∧
        ¬ MeasureTheory.IsWeaklyMixing Bool.not MeasureTheory.uniformBoolMeasure ∧
        Module.finrank ℝ (TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2)
          Bool.not MeasureTheory.measurePreserving_not_uniformBoolMeasure) = 1) := by
  refine ⟨MeasureTheory.isExact_shift_infinitePi_uniformBoolMeasure, ?_, ?_⟩
  · obtain ⟨μ, T, hprob, _, hsm, hnex⟩ :=
      MeasureTheory.exists_nontrivial_isStronglyMixing_and_not_isExact
    exact ⟨μ, T, hprob, hsm, hnex⟩
  · have hμ_ne : (MeasureTheory.uniformBoolMeasure : Measure Bool) ≠ 0 :=
      IsProbabilityMeasure.ne_zero MeasureTheory.uniformBoolMeasure
    refine ⟨MeasureTheory.ergodic_not_uniformBoolMeasure,
      MeasureTheory.not_isWeaklyMixing_not_uniformBoolMeasure, ?_⟩
    exact (koopmanIsometry_fixedSpace_finrank_eq_one_iff_ergodic
      MeasureTheory.measurePreserving_not_uniformBoolMeasure hμ_ne).mpr
        MeasureTheory.ergodic_not_uniformBoolMeasure

end MixingHierarchyAndWitnesses

end Dynamics.Ergodic.KoopmanInterop
