module

public import PaperLib.Probability.ParabolicSPDE.SuperprocessProblem
import PaperLib.Probability.ParabolicSPDE.BilinearIto
import PaperLib.Probability.ParabolicSPDE.FiniteDimUniqueness
import PaperLib.Probability.ParabolicSPDE.SuperprocessExistence
import PaperLib.Probability.ParabolicSPDE.TimeMartingale
import PaperLib.Probability.ParabolicSPDE.WalshGreen

/-!
# Random-Environment Super-Brownian Motion and Walsh–Perkins Martingale Calculus

This module formalizes the martingale problem (MP) for random-environment super-Brownian motion on
$\mathbb{R}^d$, the Walsh–Perkins worthy martingale-measure calculus, (under standard Lean axioms)
moment identities,
base-case and hypothesis-sharpness witnesses, and the constructive Mytnik–Xiong existence and
uniqueness theorems:

1. **Mytnik–Xiong Martingale Problem** (`mytnikXiong_superprocess_martingaleProblem`, Mytnik 1996;
   Mytnik–Xiong 2007): existence on a nontrivial filtered probability space and uniqueness in
   finite-dimensional bounded-Borel laws for finite-measure solutions of (MP) with admissible
   environment covariance kernel $g$.
2. **Perkins–Walsh Martingale-Measure Calculus** (`perkins_walsh_superprocess_calculus`, Walsh
   1986; Perkins 2002): time-dependent $C^{1,2}_b$ martingale problem, Walsh Green-kernel
   variation-of-constants representation, and bilinear Itô product expectation for every solution.

All definitions use canonical Mathlib and `TauCeti` carriers (`Δ`, `TauCeti.heatKernel`,
`Filtration ℝ≥0 mΩ`, `TauCeti.nnvolume`, `Measure (EuclideanSpace ℝ (Fin d))`) with zero proxies.

## Main declarations

* **Analytic & MP predicates**: `measurePairing`, `heatSemigroupApply`, `IsBoundedC2`,
  `IsSpaceTimeBoundedC12`, `IsEnvironmentCovariance`, `superprocessTestMartingale`,
  `superprocessQuadVar`, `IsSuperprocessMartingaleSolution`, `HasSameFiniteDimLaws`,
  `superprocessTimeTestMartingale`, `superprocessTimeQuadVar`, `SatisfiesTimeDependentMP`,
  `walshGreenQuadVar`, `HasWalshGreenRepresentation`, `bilinearItoIntegrand`,
  `SatisfiesBilinearItoProduct`.
* **Under standard Lean axioms, moment identities**:
  `integral_measurePairing_eq_of_hasSameFiniteDimLaws`,
  `IsSuperprocessMartingaleSolution.integral_measurePairing_eq_of_isBoundedC2`,
  `IsSuperprocessMartingaleSolution.integral_totalMass_eq`,
  `HasWalshGreenRepresentation.integral_measurePairing`,
  `HasWalshGreenRepresentation.integral_measurePairing_heatSemigroup_sq`,
  `SatisfiesBilinearItoProduct.diagonal`.
* **Base-case (under standard Lean axioms) & sharpness witnesses**:
  `isSuperprocessMartingaleSolution_zero_measure`,
  `ae_eq_zero_of_isSuperprocessMartingaleSolution_zero`, `hasSameFiniteDimLaws_of_zero_measure`,
  `perkins_walsh_baseCase_zero_measure`, `not_isEnvironmentCovariance_const_neg_one`,
  `not_isSuperprocessMartingaleSolution_of_infinite_initial_measure`,
  `not_isSuperprocessMartingaleSolution_zero_of_dirac`, `not_hasWalshGreenRepresentation_const_one`.
* **Main theorems & corollaries**: `mytnikXiong_superprocess_martingaleProblem`,
  `perkins_walsh_superprocess_calculus`, `exists_isSuperprocessMartingaleSolution`,
  `hasSameFiniteDimLaws_of_isSuperprocessMartingaleSolution`,
  `isSuperprocessMartingaleSolution_integral_measurePairing_eq`,
  `isSuperprocessMartingaleSolution_heatSemigroup_firstMoment`,
  `isSuperprocessMartingaleSolution_heatSemigroup_secondMoment`,
  `isSuperprocessMartingaleSolution_diagonal_itoProduct`,
  `exists_superprocess_with_walsh_calculus`, `exists_dawsonWatanabe_superprocess`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples (Unmarked)
-/

section StandardAxiomsWitnesses

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, ← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)

private def botFiltrationNNReal (Ω : Type*) [mΩ : MeasurableSpace Ω] : Filtration ℝ≥0 mΩ :=
  ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl, fun _ ↦ bot_le⟩

private lemma martingale_and_quadVar_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {M Q : ℝ≥0 → Ω → ℝ} (hM : M = 0) (hQ : Q = 0) :
    Martingale M ℱ P ∧ (∀ t : ℝ≥0, MemLp (M t) 2 P ∧ Integrable (Q t) P) ∧
      Martingale (fun t ω ↦ (M t ω) ^ 2 - Q t ω) ℱ P := by
  subst hM; subst hQ
  have hBr : (fun (t : ℝ≥0) (ω : Ω) ↦ ((0 : ℝ≥0 → Ω → ℝ) t ω) ^ 2 - (0 : ℝ≥0 → Ω → ℝ) t ω) = 0 := by
    ext t ω; simp
  rw [hBr]
  exact ⟨martingale_zero ℝ ℱ P, fun _ ↦ ⟨MemLp.zero, integrable_zero _ _ _⟩, martingale_zero ℝ ℱ P⟩

/-- Base-case (under standard Lean axioms) existence witness: $X \equiv 0$ on nontrivial `Bool` with
uniform
probability measure solves (MP) for $\mu = 0$ in every dimension $d$ and for every kernel $g$. -/
theorem isSuperprocessMartingaleSolution_zero_measure (d : ℕ)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω), IsSuperprocessMartingaleSolution ℱ P
        (0 : Measure (EuclideanSpace ℝ (Fin d))) g (fun _ _ ↦ 0) := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  refine ⟨Bool, inferInstance, inferInstance, botFiltrationNNReal Bool, uniformBoolMeasure,
    inferInstance, inferInstance, fun _ _ ↦ inferInstance, Eventually.of_forall fun _ ↦ rfl,
    fun _ _ _ ↦ ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩,
    fun _ _ _ _ ↦ by simpa using continuous_const, fun f _ ↦
      martingale_and_quadVar_zero (botFiltrationNNReal Bool) uniformBoolMeasure
        (by ext t ω; simp [superprocessTestMartingale_def])
        (by ext t ω; simp [superprocessQuadVar_def])⟩

/-- Base-case (under standard Lean axioms) total-mass conservation for any solution starting from
$\mu = 0$: the
expected total mass vanishes identically at every time $t \ge 0$. -/
theorem isSuperprocessMartingaleSolution_zero_totalMass {d : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P (0 : Measure (EuclideanSpace ℝ (Fin d))) g X)
    (t : ℝ≥0) : ∫ ω, (X t ω).real Set.univ ∂P = 0 := by
  simpa using hX.integral_totalMass_eq t

/-- Under standard Lean axioms, zero-measure extinction: any solution starting from $\mu = 0$
satisfies $X_t = 0$ a.s.
at every time $t \ge 0$. -/
theorem ae_eq_zero_of_isSuperprocessMartingaleSolution_zero {d : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P (0 : Measure (EuclideanSpace ℝ (Fin d))) g X)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω = 0 := by
  have : IsProbabilityMeasure P := hX.1
  have htot := isSuperprocessMartingaleSolution_zero_totalMass hX t
  have hint : Integrable (fun ω ↦ (X t ω).real Set.univ) P := by
    have hmem := (hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by simp⟩).2 t
    simpa [measurePairing_const_one] using hmem.integrable one_le_two
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ measureReal_nonneg) hint).mp htot]
    with ω hω
  have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
  exact Measure.measure_univ_eq_zero.mp
    ((ENNReal.toReal_eq_zero_iff (X t ω Set.univ)).mp hω |>.resolve_right (measure_ne_top _ _))

private lemma ae_finPairing_zero_of_zero_measure {d n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P (0 : Measure (EuclideanSpace ℝ (Fin d))) g X)
    (t : Fin n → ℝ≥0) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    (fun ω (i : Fin n) ↦ measurePairing (f i) (X (t i) ω)) =ᵐ[P] fun _ _ ↦ 0 := by
  filter_upwards [ae_all_iff.mpr fun i : Fin n ↦
    ae_eq_zero_of_isSuperprocessMartingaleSolution_zero hX (t i)] with ω hω
  ext i; simp [hω i]

/-- Base-case (under standard Lean axioms) uniqueness in law at $\mu = 0$: any two solutions
  starting
from $\mu = 0$
share identical finite-dimensional bounded Borel laws. -/
theorem hasSameFiniteDimLaws_of_zero_measure {d : ℕ} {Ω₁ Ω₂ : Type*}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ (0 : Measure (EuclideanSpace ℝ (Fin d))) g₁ X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ (0 : Measure (EuclideanSpace ℝ (Fin d))) g₂ X₂) :
    HasSameFiniteDimLaws P₁ P₂ X₁ X₂ := by
  have : IsProbabilityMeasure P₁ := hX₁.1; have : IsProbabilityMeasure P₂ := hX₂.1
  intro n t f _ _
  simp [Measure.map_congr (ae_finPairing_zero_of_zero_measure hX₁ t f),
    Measure.map_congr (ae_finPairing_zero_of_zero_measure hX₂ t f), Measure.map_const]

section ZeroAndSharpness
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)

/-- Base-case (under standard Lean axioms) witness for the Perkins–Walsh calculus: for $\mu = 0$, $X
\equiv 0$ and
$I \equiv 0$ satisfy all three calculus predicates unconditionally on any probability space. -/
theorem perkins_walsh_baseCase_zero_measure [IsProbabilityMeasure P]
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesTimeDependentMP ℱ P g (fun _ _ ↦ 0) ∧
    HasWalshGreenRepresentation ℱ P (0 : Measure (EuclideanSpace ℝ (Fin d))) g
      (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) ∧
    SatisfiesBilinearItoProduct P g (fun _ _ ↦ 0) := by
  refine ⟨fun φ _ ↦ martingale_and_quadVar_zero ℱ P
      (by ext t ω; simp [superprocessTimeTestMartingale_def])
      (by ext t ω; simp [superprocessTimeQuadVar_def]),
    ⟨inferInstance, fun t f _ _ ↦ ?_⟩,
    fun φ ψ _ _ t ↦ ⟨by simp, by
        convert integrable_zero Ω ℝ P with ω; simp [bilinearItoIntegrand_def],
      by simp [bilinearItoIntegrand_def]⟩⟩
  have hmq := martingale_and_quadVar_zero ℱ P (M := fun _ _ ↦ (0 : ℝ))
    (Q := walshGreenQuadVar g (fun _ _ ↦ 0) t f) rfl (by ext s ω; simp [walshGreenQuadVar_def])
  exact ⟨hmq.1, Eventually.of_forall fun _ ↦ rfl, fun _ _ ↦ rfl, hmq.2.1, hmq.2.2,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp⟩

/-- Second (under standard Lean axioms) base-case witness for the Perkins–Walsh calculus: concrete
realization on
nontrivial `Bool` with `uniformBoolMeasure` in dimension `d = 1` and strictly positive environment
covariance `g ≡ 1`, witnessing admissibility, `(MP)`, and all three Perkins–Walsh conclusions. -/
theorem perkins_walsh_baseCase_bool_nonzero_cov :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin 1)))
      (I : ℝ≥0 → (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
        IsEnvironmentCovariance (d := 1) (fun _ ↦ (1 : ℝ)) ∧
        @IsSuperprocessMartingaleSolution 1 Ω mΩ ℱ P 0 (fun _ ↦ (1 : ℝ)) X ∧
        @SatisfiesTimeDependentMP 1 Ω mΩ ℱ P (fun _ ↦ (1 : ℝ)) X ∧
        @HasWalshGreenRepresentation 1 Ω mΩ ℱ P 0 (fun _ ↦ (1 : ℝ)) X I ∧
        @SatisfiesBilinearItoProduct 1 Ω mΩ P (fun _ ↦ (1 : ℝ)) X := by
  have hcov : IsEnvironmentCovariance (d := 1) (fun _ ↦ (1 : ℝ)) :=
    isEnvironmentCovariance_const zero_le_one
  rcases isSuperprocessMartingaleSolution_zero_measure 1 (fun _ ↦ (1 : ℝ)) with
    ⟨Ω, mΩ, hnt, ℱ, P, hsol⟩
  have : IsProbabilityMeasure P := hsol.1
  have hpw := perkins_walsh_baseCase_zero_measure (d := 1) ℱ P (fun _ ↦ (1 : ℝ))
  exact ⟨Ω, mΩ, ℱ, P, fun _ _ ↦ 0, fun _ _ _ _ ↦ 0, hnt, hcov, hsol, hpw.1, hpw.2.1, hpw.2.2⟩

/-- Sharpness counterexample: dropping finiteness of $\mu$ ($d = 1$, $\mu = \mathrm{volume}$)
admits no solution to `IsSuperprocessMartingaleSolution`. -/
theorem not_isSuperprocessMartingaleSolution_of_infinite_initial_measure
    (g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin 1))) :
    ¬ IsSuperprocessMartingaleSolution ℱ P (volume : Measure (EuclideanSpace ℝ (Fin 1))) g X := by
  intro hX; have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 1))) := hX.2.1
  have hsmul := Measure.addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (2 : ℝ) (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
  rw [Set.smul_set_univ₀ (two_ne_zero : (2 : ℝ) ≠ 0), finrank_euclideanSpace_fin,
    pow_one, abs_of_pos two_pos, ENNReal.ofReal_ofNat] at hsmul
  have hpos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (measure_ne_top _ _)
  have heq := congrArg ENNReal.toReal hsmul; rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at heq
  linarith

/-- Sharpness counterexample: $X \equiv 0$ cannot solve (MP) for $\mu = \delta_0$. -/
theorem not_isSuperprocessMartingaleSolution_zero_of_dirac
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ IsSuperprocessMartingaleSolution ℱ P
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) g (fun _ _ ↦ 0) := by
  intro hX; have : IsProbabilityMeasure P := hX.1; obtain ⟨ω, hω⟩ := hX.2.2.2.1.exists
  have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν Set.univ) hω; simp at h1

/-- Non-tautology witness for `HasSameFiniteDimLaws`: $X_1 \equiv 0$ and $X_2 \equiv \delta_0$ do
not share finite-dimensional laws on any probability space. -/
theorem not_hasSameFiniteDimLaws_zero_dirac [IsProbabilityMeasure P] :
    ¬ HasSameFiniteDimLaws P P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : Measure (EuclideanSpace ℝ (Fin d))))
      (fun (_ : ℝ≥0) (_ : Ω) ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
  intro hsame
  have hm := hsame 1 (fun _ ↦ 0) (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const)
    (fun _ ↦ ⟨1, fun _ ↦ by simp⟩)
  simp only [measurePairing_zero_measure, measurePairing_dirac, Measure.map_const, measure_univ,
    one_smul] at hm
  have heval := congrArg (fun ν : Measure (Fin 1 → ℝ) ↦ ν {fun _ ↦ (0 : ℝ)}) hm
  have hne : (fun _ : Fin 1 ↦ (0 : ℝ)) ≠ fun _ ↦ (1 : ℝ) := fun h ↦ zero_ne_one (congrFun h 0)
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne.symm)] at heval
  exact one_ne_zero heval

/-- Sharpness counterexample: uncentered $I \equiv 1$ fails `HasWalshGreenRepresentation`. -/
theorem not_hasWalshGreenRepresentation_const_one (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) :
    ¬ HasWalshGreenRepresentation ℱ P μ g X (fun _ _ _ _ ↦ (1 : ℝ)) := by
  intro hI; have : IsProbabilityMeasure P := hI.1
  obtain ⟨_, h1⟩ := (hI.2 0 (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by simp⟩).2.1.exists
  exact one_ne_zero h1

/-- Sharpness counterexample: dropping (MP) ($X \equiv 0$, $\mu = \delta_0$) admits no $I$. -/
theorem not_exists_hasWalshGreenRepresentation_zero_of_dirac
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ ∃ I : ℝ≥0 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ,
      HasWalshGreenRepresentation ℱ P (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) g
        (fun _ _ ↦ 0) I := by
  rintro ⟨I, hI⟩
  simpa using hI.integral_measurePairing 0 (f := fun _ ↦ (1 : ℝ)) measurable_const
    ⟨1, fun _ ↦ by simp⟩

end ZeroAndSharpness
end StandardAxiomsWitnesses

/-! ### 5. Main Martingale-Problem Well-Posedness, Calculus, and Corollaries (in Lean with standard
axioms) -/

section MainTheorems

/-- **Mytnik–Xiong Random-Environment Super-Brownian Motion Martingale Problem**
(Mytnik 1996; Mytnik–Xiong 2007): for every $d \in \mathbb{N}$, finite Borel measure $\mu$ on
$\mathbb{R}^d$, and admissible covariance kernel $g$, there exists a nontrivial filtered probability
space carrying a solution of `IsSuperprocessMartingaleSolution`, unique in finite-dimensional
bounded Borel pairing laws. -/
theorem mytnikXiong_superprocess_martingaleProblem.{u, v} {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) :
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      IsSuperprocessMartingaleSolution ℱ P μ g X) ∧
    ∀ {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
      {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
      {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
      {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))},
      IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁ →
      IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂ → HasSameFiniteDimLaws P₁ P₂ X₁ X₂ :=
  ⟨exists_isSuperprocessMartingaleSolution_proof hg,
    fun hX₁ hX₂ ↦ hasSameFiniteDimLaws_of_isSuperprocessMartingaleSolution_proof hg hX₁ hX₂⟩

/-- **Perkins–Walsh Worthy Martingale-Measure and Bilinear Itô Calculus**
(Walsh 1986; Perkins 2002): for every admissible environment covariance kernel $g$, every solution
$X$ of `IsSuperprocessMartingaleSolution` satisfies `SatisfiesTimeDependentMP`, admits a Walsh
Green-kernel representation (`HasWalshGreenRepresentation`), and satisfies
`SatisfiesBilinearItoProduct`. -/
theorem perkins_walsh_superprocess_calculus.{u} {d : ℕ}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hg : IsEnvironmentCovariance g) (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) :
    SatisfiesTimeDependentMP ℱ P g X ∧
      (∃ I : ℝ≥0 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ,
        HasWalshGreenRepresentation ℱ P μ g X I) ∧ SatisfiesBilinearItoProduct P g X := by
  have hE : SuperprocessEnv ℱ P μ g X :=
    ⟨hg.1, hg.2.1, hg.2.2.1, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1,
      hX.2.2.2.2.2.1, fun f hcd h0 h1 hΔ ↦ hX.2.2.2.2.2.2 f ⟨hcd, h0, h1, hΔ⟩⟩
  refine ⟨fun φ hφ ↦ timeDependentMP_of_superprocessEnv hE
      ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2⟩,
    ⟨walshGreenInt μ X, walshGreenRepresentation_of_superprocessEnv hE⟩,
    fun φ ψ hφ hψ t ↦ bilinearItoProduct_of_superprocessEnv hE
      ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2⟩
      ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, hψ.2.2.2.2⟩ t⟩

end MainTheorems

section CorollariesExistence

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}

/-- Existence of a random-environment super-Brownian motion martingale-problem solution. -/
theorem exists_isSuperprocessMartingaleSolution [IsFiniteMeasure μ]
    (hg : IsEnvironmentCovariance g) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      IsSuperprocessMartingaleSolution ℱ P μ g X :=
  (mytnikXiong_superprocess_martingaleProblem.{0, 0} hg).1

/-- Joint existence of a superprocess solution together with its full Perkins–Walsh calculus. -/
theorem exists_superprocess_with_walsh_calculus [IsFiniteMeasure μ]
    (hg : IsEnvironmentCovariance g) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
      (I : ℝ≥0 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ),
      IsSuperprocessMartingaleSolution ℱ P μ g X ∧ SatisfiesTimeDependentMP ℱ P g X ∧
      HasWalshGreenRepresentation ℱ P μ g X I ∧ SatisfiesBilinearItoProduct P g X := by
  obtain ⟨Ω, mΩ, hnt, ℱ, P, X, hX⟩ := exists_isSuperprocessMartingaleSolution (μ := μ) hg
  obtain ⟨htd, ⟨I, hI⟩, hbil⟩ := perkins_walsh_superprocess_calculus.{0} hg hX
  exact ⟨Ω, mΩ, hnt, ℱ, P, X, I, hX, htd, hI, hbil⟩

/-- Classical Dawson–Watanabe super-Brownian motion specialization ($g \equiv 0$). -/
theorem exists_dawsonWatanabe_superprocess
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      IsSuperprocessMartingaleSolution ℱ P μ
        (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) X :=
  exists_isSuperprocessMartingaleSolution (μ := μ) (isEnvironmentCovariance_zero d)

end CorollariesExistence

section CorollariesUniqueness

universe u v

variable {d : ℕ} {Ω₁ : Type u} {Ω₂ : Type v}
  [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
  {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
  {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}

/-- Uniqueness in finite-dimensional bounded Borel laws for solutions of (MP). -/
theorem hasSameFiniteDimLaws_of_isSuperprocessMartingaleSolution
    (hg : IsEnvironmentCovariance g) (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂) : HasSameFiniteDimLaws P₁ P₂ X₁ X₂ := by
  have : IsFiniteMeasure μ := hX₁.2.1
  exact (mytnikXiong_superprocess_martingaleProblem.{u, v} hg).2 hX₁ hX₂

/-- Equal one-time bounded Borel pairing expectations for any two solutions of (MP). -/
theorem isSuperprocessMartingaleSolution_integral_measurePairing_eq
    (hg : IsEnvironmentCovariance g) (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂) {t : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, measurePairing f (X₁ t ω) ∂P₁ = ∫ ω, measurePairing f (X₂ t ω) ∂P₂ := by
  have hsame := hasSameFiniteDimLaws_of_isSuperprocessMartingaleSolution hg hX₁ hX₂
  have h₁ := ((hX₁.2.2.2.2.1 f hf_meas hf_bdd).1.measurable (i := t)).aemeasurable (μ := P₁)
  have h₂ := ((hX₂.2.2.2.2.1 f hf_meas hf_bdd).1.measurable (i := t)).aemeasurable (μ := P₂)
  exact integral_measurePairing_eq_of_hasSameFiniteDimLaws hsame hf_meas hf_bdd h₁ h₂

end CorollariesUniqueness

section CorollariesMoments

universe u

variable {d : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- First-moment heat-semigroup formula $\mathbb{E}[\langle f, X_t \rangle] =
\langle P_t f, \mu \rangle$. -/
theorem isSuperprocessMartingaleSolution_heatSemigroup_firstMoment
    (hg : IsEnvironmentCovariance g) (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (t : ℝ≥0)
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, measurePairing f (X t ω) ∂P = measurePairing (heatSemigroupApply t f) μ := by
  obtain ⟨_, ⟨I, hI⟩, _⟩ := perkins_walsh_superprocess_calculus.{u} hg hX
  exact hI.integral_measurePairing t hf_meas hf_bdd

/-- Second-moment heat-semigroup expansion for $s \le t$ along any solution of (MP). -/
theorem isSuperprocessMartingaleSolution_heatSemigroup_secondMoment
    (hg : IsEnvironmentCovariance g) (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {s t : ℝ≥0} (hst : s ≤ t) (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, (measurePairing (heatSemigroupApply (t - s) f) (X s ω)) ^ 2 ∂P =
      (measurePairing (heatSemigroupApply t f) μ) ^ 2 +
        ∫ ω, walshGreenQuadVar g X t f s ω ∂P := by
  obtain ⟨_, ⟨I, hI⟩, _⟩ := perkins_walsh_superprocess_calculus.{u} hg hX
  exact hI.integral_measurePairing_heatSemigroup_sq hst hf_meas hf_bdd

/-- Diagonal Itô product expectation identity for any solution of (MP) and $\phi \in C^{1,2}_b$. -/
theorem isSuperprocessMartingaleSolution_diagonal_itoProduct
    (hg : IsEnvironmentCovariance g) (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSpaceTimeBoundedC12 φ) (t : ℝ≥0) :
    ∫ ω, (measurePairing (φ (t : ℝ)) (X t ω)) ^ 2 ∂P =
      (measurePairing (φ 0) μ) ^ 2 + ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t,
        (2 * (measurePairing (φ (s : ℝ)) (X s ω) *
            measurePairing (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) (X s ω)) +
          measurePairing (fun x ↦ (φ (s : ℝ) x) ^ 2) (X s ω) +
          ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := hX.1
  obtain ⟨_, _, hprod⟩ := perkins_walsh_superprocess_calculus.{u} hg hX
  have h := hprod.diagonal hφ t
  have hinit : ∫ ω, (measurePairing (φ 0) (X 0 ω)) ^ 2 ∂P = (measurePairing (φ 0) μ) ^ 2 := by
    have hae : (fun ω ↦ (measurePairing (φ 0) (X 0 ω)) ^ 2) =ᵐ[P]
        fun _ ↦ (measurePairing (φ 0) μ) ^ 2 := by
      filter_upwards [hX.2.2.2.1] with ω hω; rw [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rwa [hinit] at h

end CorollariesMoments

end ProbabilityTheory
