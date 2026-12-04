module

public import PaperLib.Analysis.QuantitativeRectifiability.LayerPotential
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph

/-!
# Base Cases, Inductive Depth Lemmas, and Witnesses for Uniform Rectifiability

This module provides unconditional results (proved under standard Lean axioms) supporting the
Azzam–Schul $(\mathrm{BP})^2\mathrm{LG}$ and David–Semmes characterizations of uniform
rectifiability:

1. **Zero-dimensional and super-ambient base cases, and codimension-two contrast**:
   * `PaperLib.MeasureTheory.azzamSchulBP2LG_zero`: every $(0, C, \theta, M)$-uniformly
     rectifiable set in $\mathbb{R}^1$ satisfies $(\mathrm{BP})^2\mathrm{LG}(C, \varepsilon', M')$.
   * `PaperLib.MeasureTheory.davidSemmesBigPieces_zero`: every set in $\mathbb{R}^1$ having Big
     Pieces of UR sets with ADR constant $C$ is $(0, C, \theta', M')$-uniformly rectifiable.
   * `PaperLib.MeasureTheory.davidSemmesLittlewoodPaley_of_ambient_lt`: unconditional super-ambient
     ($m < d$) forward and converse discrete Littlewood–Paley bounds.
   * `PaperLib.MeasureTheory.davidSemmesRiesz_zero`: unconditional zero-dimensional forward and
     converse codimension-one vector Riesz off-set square-function bounds on $\mathbb{R}^1$.
   * `PaperLib.MeasureTheory.not_codim_two_riesz_principle_zero`: codimension-two contrast on
     $\{0\} \subseteq \mathbb{R}^2$.
2. **Unconditional inductive depth lemmas for iterated Big Pieces**:
   * `PaperLib.MeasureTheory.two_mul_toNNReal_sqrt_one_add_sq_pos`,
     `PaperLib.MeasureTheory.hasIteratedBPLGWith_of_two`,
     `PaperLib.MeasureTheory.isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_zero`,
     `PaperLib.MeasureTheory.isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_one`, and
     `PaperLib.MeasureTheory.hasBigPiecesOfURWith_of_hasIteratedBPLGWith_add_two`.
3. **Non-regularity witness**:
   * `PaperLib.MeasureTheory.not_hasIteratedBPLG_harmonicPointStack`: `harmonicPointStack n` fails
     `HasIteratedBPLG n k` for all $n, k \in \mathbb{N}$.

## Main results

* `PaperLib.MeasureTheory.azzamSchulBP2LG_zero`
* `PaperLib.MeasureTheory.davidSemmesBigPieces_zero`
* `PaperLib.MeasureTheory.davidSemmesLittlewoodPaley_of_ambient_lt`
* `PaperLib.MeasureTheory.davidSemmesRiesz_zero`
* `PaperLib.MeasureTheory.not_codim_two_riesz_principle_zero`
* `PaperLib.MeasureTheory.two_mul_toNNReal_sqrt_one_add_sq_pos`
* `PaperLib.MeasureTheory.hasIteratedBPLGWith_of_two`
* `PaperLib.MeasureTheory.isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_zero`
* `PaperLib.MeasureTheory.isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_one`
* `PaperLib.MeasureTheory.hasBigPiecesOfURWith_of_hasIteratedBPLGWith_add_two`
* `PaperLib.MeasureTheory.not_hasIteratedBPLG_harmonicPointStack`

## References

* G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical Surveys and
  Monographs, vol. 38, American Mathematical Society, Providence, RI, 1993.
  DOI: `10.1090/surv/038`.
* J. Azzam and R. Schul, *Hard Sard: Quantitative Implicit Function and Extension Theorems for
  Lipschitz Maps*, Geometric and Functional Analysis 22 (2012), 1062–1123.
  DOI: `10.1007/s00039-012-0189-0`.
* F. Nazarov, X. Tolsa, and A. Volberg, *On the uniform rectifiability of AD-regular measures with
  bounded Riesz transform operator: the case of codimension 1*, Acta Mathematica 213 (2014),
  237–321. DOI: `10.1007/s11511-014-0120-7`.
-/

public section

open Set Metric _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Base-dimension and super-ambient regimes, and codimension-two contrast -/

section BaseRegimes

/-- Unconditional zero-dimensional Azzam–Schul $(\mathrm{BP})^2\mathrm{LG}$ bound: on
$\mathbb{R}^1$, every $(0, C, \theta, M)$-uniformly rectifiable set satisfies
$(\mathrm{BP})^2\mathrm{LG}(C, \varepsilon', M')$ with constants depending only on $C$. -/
theorem azzamSchulBP2LG_zero {C θ : ℝ} (hC : 0 < C) (_hθ : 0 < θ) {M : ℝ≥0}
    (_hM : 0 < (M : ℝ)) :
    ∃ (ε' : ℝ) (M' : ℝ≥0), 0 < ε' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin 1))⦄,
        IsUniformlyRectifiableSetWith 0 C θ M E → HasIteratedBPLGWith 0 2 C ε' M' E := by
  obtain ⟨ε', M', hε', hM', hall⟩ := exists_hasIteratedBPLGWith_zero 2 (by norm_num) hC
  exact ⟨ε', M', hε', hM', fun _ hE ↦ hall hE.isADRegularSetWith⟩

/-- Unconditional zero-dimensional David–Semmes Big-Pieces stability: on $\mathbb{R}^1$, every set
having Big Pieces of uniformly rectifiable sets with ADR constant $C$ is $(0, C, 1, 1)$-uniformly
rectifiable. -/
theorem davidSemmesBigPieces_zero {C δ C_Ω θ_Ω : ℝ} (_hC : 0 < C) (_hδ : 0 < δ)
    (_hC_Ω : 0 < C_Ω) (_hθ_Ω : 0 < θ_Ω) {M_Ω : ℝ≥0} (_hM_Ω : 0 < (M_Ω : ℝ)) :
    ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin 1))⦄,
        HasBigPiecesOfURWith 0 C δ C_Ω θ_Ω M_Ω E → IsUniformlyRectifiableSetWith 0 C θ' M' E :=
  ⟨1, 1, zero_lt_one, by simp, fun _ hE ↦ hE.isADRegularSetWith.isUniformlyRectifiableSetWith_zero⟩

/-- Unconditional super-ambient discrete Littlewood–Paley bounds: whenever $m < d$, neither
$d$-ADR nor uniformly $d$-rectifiable subsets of $\mathbb{R}^m$ exist, so both the forward
quantitative bound and the converse ADR-to-UR implication hold unconditionally. -/
theorem davidSemmesLittlewoodPaley_of_ambient_lt {m d : ℕ} (hmd : m < d) :
    (∀ ⦃C θ : ℝ⦄, 0 < C → 0 < θ → ∀ ⦃M : ℝ≥0⦄, 0 < (M : ℝ) →
      ∀ ⦃ψ : EuclideanSpace ℝ (Fin m) → ℝ⦄, IsSmoothCompactOddKernel ψ →
        ∃ C_LP : ℝ, 0 < C_LP ∧
          ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄,
            IsUniformlyRectifiableSetWith d C θ M E →
              ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
                (∑' k : ℤ, ∫⁻ x in E,
                  ENNReal.ofReal
                    ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d]) ≤
                  ENNReal.ofReal C_LP * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d]) ∧
    (∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄,
      IsADRegularSet d E → SatisfiesDiscreteLittlewoodPaleyBound d E →
        IsUniformlyRectifiableSet d E) :=
  ⟨fun _ _ _ _ _ _ _ _ ↦
      ⟨1, zero_lt_one, fun E hE _ _ ↦
        (not_isUniformlyRectifiableSet_of_ambient_lt hmd E
          (isUniformlyRectifiableSet_iff.mpr ⟨_, _, _, hE⟩)).elim⟩,
    fun E hE _ ↦ (not_isADRegularSet_of_ambient_lt hmd E hE).elim⟩

/-- Unconditional zero-dimensional David–Semmes codimension-one Riesz layer-potential bounds: on
$\mathbb{R}^1$, $\mathcal{R}_{0,E} f$ is locally constant on $E^c$ for every $0$-ADR set $E$ (so
$C_{\mathrm{Riesz}} = 1$ bounds the off-set gradient integral), while every $(0, C)$-ADR set is
$(0, C, 1, 1)$-uniformly rectifiable. -/
theorem davidSemmesRiesz_zero :
    (∀ ⦃C θ : ℝ⦄, 0 < C → 0 < θ → ∀ ⦃M : ℝ≥0⦄, 0 < (M : ℝ) →
      ∃ C_Riesz : ℝ, 0 < C_Riesz ∧
        ∀ ⦃E : Set (EuclideanSpace ℝ (Fin 1))⦄,
          IsUniformlyRectifiableSetWith 0 C θ M E →
            ∀ ⦃f : EuclideanSpace ℝ (Fin 1) → ℝ⦄, MemLp f 2 (μH[(0 : ℕ)].restrict E) →
              ∫⁻ x in Eᶜ,
                  ENNReal.ofReal (Metric.infDist x E *
                    ‖fderiv ℝ (vectorRieszLayerPotential 0 E f) x‖ ^ 2) ∂volume ≤
                ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[(0 : ℕ)]) ∧
    (∀ ⦃C C_Riesz : ℝ⦄, 0 < C → 0 < C_Riesz →
      ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
        ∀ ⦃E : Set (EuclideanSpace ℝ (Fin 1))⦄,
          IsADRegularSetWith 0 C E →
            (∀ ⦃f : EuclideanSpace ℝ (Fin 1) → ℝ⦄, MemLp f 2 (μH[(0 : ℕ)].restrict E) →
              ∫⁻ x in Eᶜ,
                  ENNReal.ofReal (Metric.infDist x E *
                    ‖fderiv ℝ (vectorRieszLayerPotential 0 E f) x‖ ^ 2) ∂volume ≤
                ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[(0 : ℕ)]) →
            IsUniformlyRectifiableSetWith 0 C θ' M' E) := by
  refine ⟨fun _ _ _ _ _ _ ↦ ⟨1, zero_lt_one, fun E hE f hf ↦ ?_⟩,
    fun _ _ _ _ ↦ ⟨1, 1, zero_lt_one, by simp,
      fun _ hE _ ↦ hE.isUniformlyRectifiableSetWith_zero⟩⟩
  have hADR : IsADRegularSet 0 E := isADRegularSet_iff.mpr ⟨_, hE.isADRegularSetWith⟩
  have hfd_zero : ∀ x ∈ Eᶜ, fderiv ℝ (vectorRieszLayerPotential 0 E f) x = 0 := fun x hx ↦ by
    ext v i
    rw [hADR.fderiv_vectorRieszLayerPotential_apply hf hx v]
    simp [hADR.fderiv_scalarLayerPotential_zero
      (isC2OddHomogeneousKernel_rieszCoordKernel 0 _) f hx]
  rw [(setLIntegral_congr_fun hADR.isClosed.isOpen_compl.measurableSet fun x hx ↦ by
    rw [hfd_zero x hx, norm_zero, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero]).trans
      lintegral_zero]
  exact bot_le

/-- Codimension-two contrast for off-set vector Riesz square-function bounds: in $\mathbb{R}^2$
($m = 2$, $d = 0$, codimension $m - d = 2$), the singleton $\{0\}$ is $(0, 1, 1, 1)$-uniformly
rectifiable yet fails `MeasureTheory.SatisfiesVectorRieszSquareFunctionBound 0 {0}`, showing that
the codimension-one Riesz square-function characterization cannot extend naively to codimension
two. -/
theorem not_codim_two_riesz_principle_zero :
    IsUniformlyRectifiableSetWith 0 1 1 1 ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ SatisfiesVectorRieszSquareFunctionBound 0 ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ∀ E : Set (EuclideanSpace ℝ (Fin 2)),
        IsUniformlyRectifiableSet 0 E → SatisfiesVectorRieszSquareFunctionBound 0 E :=
  ⟨(isADRegularSetWith_zero_singleton 0).isUniformlyRectifiableSetWith_zero,
    not_satisfiesVectorRieszSquareFunctionBound_zero_singleton_plane,
    fun h ↦ not_satisfiesVectorRieszSquareFunctionBound_zero_singleton_plane
      (h {0} (isUniformlyRectifiableSet_iff.mpr
        ⟨1, 1, 1, (isADRegularSetWith_zero_singleton 0).isUniformlyRectifiableSetWith_zero⟩))⟩

end BaseRegimes

/-! ### Unconditional inductive depth lemmas for iterated Big Pieces -/

section InductiveDepthLemmas

/-- Positivity of the Lipschitz graph parametrization constant $2\sqrt{1 + x^2}$ in `ℝ≥0`. -/
theorem two_mul_toNNReal_sqrt_one_add_sq_pos (x : ℝ) :
    0 < ((2 * Real.toNNReal (Real.sqrt (1 + x ^ 2)) : ℝ≥0) : ℝ) := by
  push_cast
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))

/-- Unconditional upward depth upgrade from $(\mathrm{BP})^2\mathrm{LG}(C, \varepsilon, M)$ to
$(\mathrm{BP})^k\mathrm{LG}(C, \min(\varepsilon, C^{-1}), \max(C, M))$ for every $k \ge 2$. -/
theorem hasIteratedBPLGWith_of_two {n k : ℕ} (hk : 2 ≤ k) {C ε : ℝ} (hC : 0 < C) {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLGWith n 2 C ε M E) :
    HasIteratedBPLGWith n k C (min ε C⁻¹) (max (Real.toNNReal C) M) E := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact hE.mono le_rfl (lt_min hE.eps_pos (inv_pos.mpr hC)) (min_le_left _ _) (le_max_right _ _)
  | succ k hk ih =>
    exact (ih.succ_of_pos (by omega)).mono le_rfl (lt_min hE.eps_pos (inv_pos.mpr hC))
      (le_min le_rfl (min_le_right _ _)) (max_le (le_max_left _ _) le_rfl)

/-- Unconditional quantitative upgrade from depth-$0$ iterated Big Pieces of Lipschitz Graphs to
uniform $n$-rectifiability. -/
theorem isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_zero {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLGWith n 0 C ε M E) :
    IsUniformlyRectifiableSetWith n C C⁻¹
      (2 * Real.toNNReal (Real.sqrt (1 + ((max M 1 : ℝ≥0) : ℝ) ^ 2))) E :=
  hE.hasBPLGWith_of_zero.isUniformlyRectifiableSetWith

/-- Unconditional quantitative upgrade from depth-$1$ iterated Big Pieces of Lipschitz Graphs to
uniform $n$-rectifiability. -/
theorem isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_one {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLGWith n 1 C ε M E) :
    IsUniformlyRectifiableSetWith n C ε (2 * Real.toNNReal (Real.sqrt (1 + (M : ℝ) ^ 2))) E :=
  (hasIteratedBPLGWith_one_iff.mp hE).isUniformlyRectifiableSetWith

/-- Unconditional inductive step from $(\mathrm{BP})^{k+2}\mathrm{LG}(C, \varepsilon, M)$ to
$\varepsilon$-Big Pieces of uniformly rectifiable sets, given a uniform upgrade at depth $k + 1$. -/
theorem hasBigPiecesOfURWith_of_hasIteratedBPLGWith_add_two {n k : ℕ} {C ε θ_Ω : ℝ}
    {M M_Ω : ℝ≥0} (hθ_Ω : 0 < θ_Ω) (hM_Ω : 0 < (M_Ω : ℝ))
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLGWith n (k + 2) C ε M E)
    (h_step : ∀ ⦃Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
      HasIteratedBPLGWith n (k + 1) M ε M Ω → IsUniformlyRectifiableSetWith n M θ_Ω M_Ω Ω) :
    HasBigPiecesOfURWith n C ε M θ_Ω M_Ω E := by
  obtain ⟨hADR, hε, hM, hex⟩ := hasIteratedBPLGWith_add_two_iff.mp hE
  rw [hasBigPiecesOfURWith_iff]
  refine ⟨hADR, hε, hM, hθ_Ω, hM_Ω, fun x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨Ω, hΩ, hmeas⟩ := hex hx hr hr_diam
  exact ⟨Ω, h_step hΩ, hmeas⟩

end InductiveDepthLemmas

/-! ### Witnesses -/

section Witnesses

/-- Negative witness across all codimension-one dimensions and depths: the closed nonempty compact
set `MeasureTheory.harmonicPointStack` $n$ fails `MeasureTheory.HasIteratedBPLG` $n$ $k$ for all
$n, k \in \mathbb{N}$. -/
theorem not_hasIteratedBPLG_harmonicPointStack (n k : ℕ) :
    ¬ HasIteratedBPLG n k (harmonicPointStack n) :=
  fun h ↦ not_isADRegularSet_harmonicPointStack n n h.isADRegularSet

example :
    IsADRegularSet 0 (parallelHyperplanePair 0) ∧
      IsUniformlyRectifiableSet 0 (parallelHyperplanePair 0) ∧
      HasIteratedBPLG 0 2 (parallelHyperplanePair 0) ∧
      SatisfiesDiscreteLittlewoodPaleyBound 0 (parallelHyperplanePair 0) ∧
      SatisfiesVectorRieszSquareFunctionBound 0 (parallelHyperplanePair 0) ∧
      ∀ j : Fin 1,
        SatisfiesOffSetSquareFunctionBound 0 (rieszCoordKernel 0 j) (parallelHyperplanePair 0) :=
  ⟨isADRegularSet_parallelHyperplanePair 0,
    isUniformlyRectifiableSet_parallelHyperplanePair 0,
    (hasIteratedBPLG_one_iff.mpr (hasBPLG_parallelHyperplanePair 0)).succ_of_pos le_rfl,
    satisfiesDiscreteLittlewoodPaleyBound_parallelHyperplanePair_zero,
    satisfiesVectorRieszSquareFunctionBound_parallelHyperplanePair_zero,
    fun j ↦ satisfiesOffSetSquareFunctionBound_parallelHyperplanePair_zero
      (isC2OddHomogeneousKernel_rieszCoordKernel 0 j)⟩

end Witnesses

end PaperLib.MeasureTheory
