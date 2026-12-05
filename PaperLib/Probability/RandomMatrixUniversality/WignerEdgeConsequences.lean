module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.RandomMatrixUniversality.EdgeUniversality
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Tight

import PaperLib.Probability.RandomMatrixUniversality.EdgeGreenComparison
import PaperLib.Probability.RandomMatrixUniversality.JointGreenComp
import PaperLib.Probability.RandomMatrixUniversality.PainleveTracyWidom
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Wigner Spectral-Norm Tightness and Joint Airy Edge Universality

Airy-scale operator-norm consequences of Tracy--Widom edge universality together with Soshnikov--
Erdős--Yau--Yin joint `k`-point Airy edge universality for standard Wigner ensembles (`β ∈ {1, 2}`).

## Main declarations

* standard Lean axioms Hermitian operator-norm and Airy-rescaled sandwich theory:
  `Matrix.IsHermitian.l2_opNorm_eq_max_eigenvalues₀`, `wignerRescaledOpNorm`,
  `wignerRescaledOpNorm_def`, `wignerRescaledOpNorm_eq_max_eigenvalues₀`, `wignerOpNorm_cdf_ge`,
  `wignerOpNorm_cdf_le`, `wignerOpNorm_tail_le`, `liminf_le_limsup_wignerOpNorm_rescaled`.
* standard Lean axioms GOE (`β = 1`) Airy-scale operator-norm bounds under sharp uniform `(4 +
  ε)`-moment
  bounds: `liminf_wignerOpNorm_rescaled_ge_goe`, `limsup_wignerOpNorm_rescaled_le_goe`.
* Proved `@[megatheorem_corollary]` Airy-scale operator-norm bounds, tightness, and convergence in
  probability (`β ∈ {1, 2}` under sharp uniform `(4 + ε)`-moment bounds):
  `liminf_wignerOpNorm_rescaled_ge_gue`, `limsup_wignerOpNorm_rescaled_le_gue`,
  `isTightMeasureSet_wignerOpNorm_rescaled_goe`, `isTightMeasureSet_wignerOpNorm_rescaled_gue`,
  `uniformTight_wignerOpNorm_rescaled_goe`, `uniformTight_wignerOpNorm_rescaled_gue`,
  `tendsto_measureReal_wignerOpNorm_sub_two_goe`, `tendsto_measureReal_wignerOpNorm_sub_two_gue`,
  `tendstoInMeasure_wignerOpNorm_goe`, `tendstoInMeasure_wignerOpNorm_gue`,
  `goe_wignerOpNorm_converges_two`, `gue_wignerOpNorm_converges_two`.
* Under standard Lean axioms, joint `k`-point edge definitions and comparison predicate:
  `topEigenvalue`,
  `topEigenvalue_def`, `topEigenvalue_of_lt`, `topEigenvalue_of_ge`, `topEigenvalue_zero`,
  `jointEdgeGapProb`, `jointEdgeGapProb_def`, `jointEdgeGapProb_nonneg`,
  `jointEdgeGapProb_le_one`, `jointEdgeGapProb_fin_one_eq`, `HasJointEdgeGapComparison`,
  `hasJointEdgeGapComparison_iff`.
* Canonical `megatheorem` pillar: `soshnikov_eyy_joint_edge_universality_goe`.
* Proved (under standard Lean axioms) joint `k`-point Airy edge universality (`β = 2`) and
  consequences:
  `soshnikov_eyy_joint_edge_universality_gue`, `hasJointEdgeGapComparison_gue`,
  `tendsto_jointEdgeGapProb_sub_gue`, `soshnikov_eyy_joint_edge_gue_of_subexp_tail`.
* Proved `@[megatheorem_corollary]` `GOE` joint edge consequences:
  `hasJointEdgeGapComparison_goe`, `tendsto_jointEdgeGapProb_sub_goe`,
  `soshnikov_eyy_joint_edge_goe_of_subexp_tail`.
* Base-case (under standard Lean axioms) witnesses and sharpness counterexamples:
  `hasJointEdgeGapComparison_goe_self`,
  `hasJointEdgeGapComparison_gue_self`, `wignerRescaledOpNorm_fin_one_eq`,
  `isHermitian_real_smul_one`, `l2_opNorm_real_smul_one`, `topEigenvalue_real_smul_one`,
  `zero_and_four_smul_one_refute_jointEdgeGapComparison`,
  `four_smul_one_refutes_opNorm_converges_two`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### standard Lean axioms Hermitian operator-norm identity and finite-`N` CDF sandwich -/

private lemma measurable_subtype_hermitian {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) :
    Measurable (fun ω ↦ (⟨H ω, hH ω⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
  (Matrix.measurable_iff.mpr hmeas).subtype_mk

private lemma measurable_eigenvalues₀_on_subtype {N : ℕ} (k : Fin (Fintype.card (Fin N))) :
    Measurable (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦ A.2.eigenvalues₀ k) :=
  (measurable_pi_apply k).comp Matrix.measurable_eigenvalues₀

private lemma measurable_eigenvalues₀_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (k : Fin (Fintype.card (Fin N))) :
    Measurable fun ω ↦ (hH ω).eigenvalues₀ k := by
  have h1 := (measurable_eigenvalues₀_on_subtype k).comp (measurable_subtype_hermitian hH hmeas)
  simpa only [Function.comp_def] using h1

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of a nonempty `N × N` Hermitian matrix equals
`max (-λ_min) λ_max` in terms of its decreasing eigenvalue list `eigenvalues₀`. -/
theorem _root_.Matrix.IsHermitian.l2_opNorm_eq_max_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (hN : 0 < N) {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    ‖A‖ = max (-hA.eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩)
      (hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩) := by
  let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, by rw [Fintype.card_fin]; exact hN⟩
  let k₁ : Fin (Fintype.card (Fin N)) :=
    ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have he (k : Fin (Fintype.card (Fin N))) : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hle : hA.eigenvalues₀ k₁ ≤ hA.eigenvalues₀ k₀ :=
    hA.eigenvalues₀_antitone (show k₀ ≤ k₁ from Nat.zero_le _)
  have hnonneg : 0 ≤ max (-hA.eigenvalues₀ k₁) (hA.eigenvalues₀ k₀) := by
    rcases le_total 0 (hA.eigenvalues₀ k₀) with h | h
    · exact h.trans (le_max_right _ _)
    · exact (neg_nonneg.mpr (hle.trans h)).trans (le_max_left _ _)
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hk_le : e.symm i ≤ k₁ := by
      change (e.symm i).val ≤ N - 1; have hlt : (e.symm i).val < N := by simpa using (e.symm i).isLt
      omega
    have hlow : hA.eigenvalues₀ k₁ ≤ hA.eigenvalues i := by
      simpa only [Matrix.IsHermitian.eigenvalues, Function.comp_apply] using
        hA.eigenvalues₀_antitone hk_le
    have hhi : hA.eigenvalues i ≤ hA.eigenvalues₀ k₀ := by
      simpa only [Matrix.IsHermitian.eigenvalues, Function.comp_apply] using
        hA.eigenvalues₀_antitone (show k₀ ≤ e.symm i from Nat.zero_le _)
    exact ⟨by linarith [le_max_left (-hA.eigenvalues₀ k₁) (hA.eigenvalues₀ k₀)],
      hhi.trans (le_max_right _ _)⟩
  · calc -hA.eigenvalues₀ k₁ ≤ |hA.eigenvalues₀ k₁| := neg_le_abs _
      _ = ‖hA.eigenvalues (e k₁)‖ := by rw [he, Real.norm_eq_abs]
      _ ≤ ‖hA.eigenvalues‖ := norm_le_pi_norm hA.eigenvalues (e k₁)
  · calc hA.eigenvalues₀ k₀ ≤ |hA.eigenvalues₀ k₀| := le_abs_self _
      _ = ‖hA.eigenvalues (e k₀)‖ := by rw [he, Real.norm_eq_abs]
      _ ≤ ‖hA.eigenvalues‖ := norm_le_pi_norm hA.eigenvalues (e k₀)

/-- Airy-rescaled Euclidean operator norm `N ^ (2 / 3) * (‖A‖ - 2)` of an `N × N` complex matrix. -/
def wignerRescaledOpNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (N : ℝ) ^ ((2 : ℝ) / 3) * (‖A‖ - 2)

/-- Definitional expansion of `ProbabilityTheory.wignerRescaledOpNorm`. -/
theorem wignerRescaledOpNorm_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    wignerRescaledOpNorm A = (N : ℝ) ^ ((2 : ℝ) / 3) * (‖A‖ - 2) := (rfl)

/-- For a nonempty `N × N` Hermitian matrix `A`, `wignerRescaledOpNorm A` is the maximum of the
Airy-rescaled lower and upper extreme eigenvalues. -/
theorem wignerRescaledOpNorm_eq_max_eigenvalues₀ {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    wignerRescaledOpNorm A =
      max ((N : ℝ) ^ ((2 : ℝ) / 3) *
            (-hA.eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩ -
              2))
        ((N : ℝ) ^ ((2 : ℝ) / 3) *
          (hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2)) := by
  have hc : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  rw [wignerRescaledOpNorm_def, hA.l2_opNorm_eq_max_eigenvalues₀ hN, ← max_sub_sub_right,
    mul_max_of_nonneg _ _ hc]

private lemma measurable_wignerRescaledOpNorm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) :
    Measurable fun ω ↦ wignerRescaledOpNorm (H ω) := by
  have hH : Measurable H := Matrix.measurable_iff.mpr hmeas
  simp_rw [wignerRescaledOpNorm_def]
  exact ((continuous_norm.measurable.comp hH).sub_const 2).const_mul _

section FiniteNSandwich
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Finite-`N` (under standard Lean axioms) lower CDF bound for `wignerRescaledOpNorm` via the union
bound on the upper
and lower extreme eigenvalue tails. -/
theorem wignerOpNorm_cdf_ge [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (s : ℝ) :
    max 0 (P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
          ((hH ω).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ s} +
        P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
          (-(hH ω).eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩ -
            2) ≤ s} - 1) ≤
      P.real {ω | wignerRescaledOpNorm (H ω) ≤ s} := by
  refine max_le measureReal_nonneg ?_
  have hm : MeasurableSet {ω | wignerRescaledOpNorm (H ω) ≤ s} :=
    measurableSet_le (measurable_wignerRescaledOpNorm hmeas) measurable_const
  have hu : MeasurableSet {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((hH ω).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ s} :=
    measurableSet_le
      (((measurable_eigenvalues₀_apply hH hmeas _).sub_const 2).const_mul _) measurable_const
  have hl : MeasurableSet {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
      (-(hH ω).eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩ -
        2) ≤ s} :=
    measurableSet_le
      ((((measurable_eigenvalues₀_apply hH hmeas _).neg).sub_const 2).const_mul _) measurable_const
  have hsub : {ω | wignerRescaledOpNorm (H ω) ≤ s}ᶜ ⊆
      {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hH ω).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ s}ᶜ ∪
      {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        (-(hH ω).eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩ -
          2) ≤ s}ᶜ := fun ω hω ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union,
      wignerRescaledOpNorm_eq_max_eigenvalues₀ hN (hH ω), max_le_iff, not_and_or] at hω ⊢
    exact hω.symm
  have hunion := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hu,
    probReal_compl_eq_one_sub hl] at hunion
  linarith

/-- Finite-`N` (under standard Lean axioms) upper CDF bound comparing `wignerRescaledOpNorm` with
  the
top eigenvalue. -/
theorem wignerOpNorm_cdf_le [IsFiniteMeasure P] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian) (s : ℝ) :
    P.real {ω | wignerRescaledOpNorm (H ω) ≤ s} ≤
      P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hH ω).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ s} :=
  measureReal_mono fun ω hω ↦ by
    simp only [mem_ofPred_eq, wignerRescaledOpNorm_eq_max_eigenvalues₀ hN (hH ω),
      max_le_iff] at hω ⊢
    exact hω.2

/-- Finite-`N` (under standard Lean axioms) two-sided tail inequality for `wignerRescaledOpNorm` in
terms of the top and
bottom Airy-rescaled eigenvalue tails. -/
theorem wignerOpNorm_tail_le [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (r : ℝ) :
    P.real {ω | r < |wignerRescaledOpNorm (H ω)|} ≤
      P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
          ((hH ω).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ -r} +
        (1 - P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
          ((hH ω).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ - 2) ≤ r}) +
        (1 - P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
          (-(hH ω).eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩ -
            2) ≤ r}) := by
  have hsub : {ω | r < |wignerRescaledOpNorm (H ω)|} ⊆
      {ω | wignerRescaledOpNorm (H ω) ≤ -r} ∪ {ω | wignerRescaledOpNorm (H ω) ≤ r}ᶜ := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inr (not_le.mpr h1)
    · exact Or.inl (by linarith)
  have hm : MeasurableSet {ω | wignerRescaledOpNorm (H ω) ≤ r} :=
    measurableSet_le (measurable_wignerRescaledOpNorm hmeas) measurable_const
  have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hm] at h1
  have h2 := wignerOpNorm_cdf_le P hN hH (-r)
  have h3 := (le_max_right 0 _).trans (wignerOpNorm_cdf_ge P hN hH hmeas r)
  linarith
end FiniteNSandwich

/-- On any `N`-indexed family of probability spaces, `liminf ≤ limsup` for the Airy-rescaled
operator-norm cumulative distribution probabilities. -/
theorem liminf_le_limsup_wignerOpNorm_rescaled {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    liminf (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop ≤
      limsup (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop :=
  liminf_le_limsup
    (isBoundedUnder_of ⟨1, fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩)
    (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)

/-! ### Under standard Lean axioms, asymptotic transfer helpers for Wigner operator norms -/

section OpNormTransfer
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
  {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}

private lemma uniformTight_of_isTightMeasureSet_wignerOpNorm
    (hmeas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j)
    (htight : IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map fun ω ↦ wignerRescaledOpNorm (H (n + 1) ω))) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (P (n + 1)).real {ω | K < |wignerRescaledOpNorm (H (n + 1) ω)|} ≤ ε := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_measure_norm_gt_of_isTightMeasureSet htight).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  have hlt := (le_iSup₂_of_le ((P (n + 1)).map fun ω ↦ wignerRescaledOpNorm (H (n + 1) ω)) ⟨n, rfl⟩
    le_rfl).trans_lt (hK₀ (max K₀ 1) (le_max_left _ _))
  rw [Measure.map_apply (measurable_wignerRescaledOpNorm (hmeas (n + 1) (Nat.succ_pos n)))
    (measurableSet_lt measurable_const measurable_norm)] at hlt
  change P (n + 1) {ω | max K₀ 1 < |wignerRescaledOpNorm (H (n + 1) ω)|} < ENNReal.ofReal ε at hlt
  rw [Measure.real_def]
  simpa only [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le

variable [∀ N, IsProbabilityMeasure (P N)]

private lemma liminf_wignerOpNorm_ge_of_tendsto {F : ℝ → ℝ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian)
    (hmeas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j) {s : ℝ}
    (htop : Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (F s)))
    (hbot : Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-(hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (F s))) :
    max 0 (2 * F s - 1) ≤
      liminf (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop := by
  have hlow : Tendsto (fun n : ℕ ↦ max 0
      ((P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s} +
        (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          (-(hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s} - 1))
      atTop (𝓝 (max 0 (2 * F s - 1))) := by
    rw [show 2 * F s - 1 = F s + F s - 1 by ring]
    exact (tendsto_const_nhds (x := (0 : ℝ))).max ((htop.add hbot).sub tendsto_const_nhds)
  rw [← hlow.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) hlow.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_eventually_le atTop
      (Eventually.of_forall fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ))
  simpa only [Nat.cast_succ, Nat.succ_sub_one] using
    wignerOpNorm_cdf_ge (P (n + 1)) (Nat.succ_pos n) (hH (n + 1) (Nat.succ_pos n))
      (hmeas (n + 1) (Nat.succ_pos n)) s

private lemma limsup_wignerOpNorm_le_of_tendsto {F : ℝ → ℝ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian) {s : ℝ}
    (htop : Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (F s))) :
    limsup (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop ≤
      F s := by
  rw [← htop.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ measureReal_nonneg))
    htop.isBoundedUnder_le
  simpa only [Nat.cast_succ] using
    wignerOpNorm_cdf_le (P (n + 1)) (Nat.succ_pos n) (hH (n + 1) (Nat.succ_pos n)) s

private lemma isTightMeasureSet_wignerOpNorm_of_tendsto {F : ℝ → ℝ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian)
    (hmeas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j)
    (htop : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (F s)))
    (hbot : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-(hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (F s)))
    (hF_top : Tendsto F atTop (𝓝 1)) (hF_bot : Tendsto F atBot (𝓝 0)) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map fun ω ↦ wignerRescaledOpNorm (H (n + 1) ω)) := by
  let μ : ℕ → Measure ℝ := fun n ↦ (P (n + 1)).map fun ω ↦ wignerRescaledOpNorm (H (n + 1) ω)
  have _ : ∀ n : ℕ, IsFiniteMeasure (μ n) := fun n ↦
    ⟨by rw [Measure.map_apply (measurable_wignerRescaledOpNorm (hmeas (n + 1) (Nat.succ_pos n)))
          MeasurableSet.univ, Set.preimage_univ]; exact measure_lt_top _ _⟩
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt (μ := μ) ?_
  have hlim_r : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (F (-r) + (1 - F r) + (1 - F r)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ F (-r)) atTop (𝓝 0) := hF_bot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun r : ℝ ↦ 1 - F r) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hF_top
    simpa only [add_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ((h1.add h2).add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_r
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun r ↦ ?_)
  have hbound : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ((P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ -r} +
        (1 - (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ r}) +
        (1 - (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          (-(hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ r})))
      atTop (𝓝 (ENNReal.ofReal (F (-r) + (1 - F r) + (1 - F r)))) :=
    ENNReal.tendsto_ofReal
      (((htop (-r)).add ((tendsto_const_nhds (x := (1 : ℝ))).sub (htop r))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hbot r)))
  rw [← hbound.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
  have hmap : μ n {x : ℝ | r < ‖x‖} = P (n + 1) {ω | r < |wignerRescaledOpNorm (H (n + 1) ω)|} := by
    rw [Measure.map_apply (measurable_wignerRescaledOpNorm (hmeas (n + 1) (Nat.succ_pos n)))
      (measurableSet_lt measurable_const measurable_norm)]
    rfl
  rw [hmap, ← ENNReal.ofReal_toReal (measure_ne_top (P (n + 1)) _), ← Measure.real_def]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [Nat.cast_succ, Nat.succ_sub_one] using
      wignerOpNorm_tail_le (P (n + 1)) (Nat.succ_pos n) (hH (n + 1) (Nat.succ_pos n))
        (hmeas (n + 1) (Nat.succ_pos n)) r)

private lemma tendsto_measureReal_opNorm_sub_two_of_uniformTight
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (P (n + 1)).real {ω | K < |wignerRescaledOpNorm (H (n + 1) ω)|} ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | δ < |‖H (n + 1) ω‖ - 2|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, _, hK⟩ := htight (ε / 2) (half_pos hε)
  have hscale : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * δ) atTop atTop :=
    (((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const hδ
  filter_upwards [hscale.eventually_gt_atTop K] with n hnK
  have hsub : {ω | δ < |‖H (n + 1) ω‖ - 2|} ⊆
      {ω | K < |wignerRescaledOpNorm (H (n + 1) ω)|} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    have hc : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    rw [wignerRescaledOpNorm_def, abs_mul, abs_of_nonneg hc]
    exact lt_of_lt_of_le (by simpa only [Nat.cast_add, Nat.cast_one] using hnK)
      (mul_le_mul_of_nonneg_left hω.le hc)
  have hle : (P (n + 1)).real {ω | δ < |‖H (n + 1) ω‖ - 2|} ≤ ε / 2 :=
    (measureReal_mono hsub).trans (hK n)
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]; linarith

private lemma tendstoInMeasure_opNorm_of_uniformTight {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {H₀ : ∀ N, Ω₀ → Matrix (Fin N) (Fin N) ℂ}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      P₀.real {ω | K < |wignerRescaledOpNorm (H₀ (n + 1) ω)|} ≤ ε) :
    TendstoInMeasure P₀ (fun N ω ↦ ‖H₀ N ω‖) atTop (fun _ ↦ (2 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro δ hδ
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, _, hK⟩ := htight (ε / 2) (half_pos hε)
  have hscale : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((2 : ℝ) / 3) * δ) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).atTop_mul_const hδ
  filter_upwards [eventually_ge_atTop 1, hscale.eventually_gt_atTop K] with N hN hNK
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hsub : {ω | δ ≤ ‖‖H₀ (n + 1) ω‖ - 2‖} ⊆
      {ω | K < |wignerRescaledOpNorm (H₀ (n + 1) ω)|} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    have hc : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    rw [wignerRescaledOpNorm_def, abs_mul, abs_of_nonneg hc]
    exact lt_of_lt_of_le hNK (mul_le_mul_of_nonneg_left hω hc)
  have hle : P₀.real {ω | δ ≤ ‖‖H₀ (n + 1) ω‖ - 2‖} ≤ ε / 2 :=
    (measureReal_mono hsub).trans (hK n)
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]; linarith
end OpNormTransfer

/-! ### `@[megatheorem_corollary]` Airy-scale operator-norm tightness and convergence -/

section OpNormCorollaries
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
  [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
  {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
  (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)

section GOE
variable (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
  (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
    MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
  (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
    ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M)
include hε hM hW hsym hmem hmom

/-- **GOE (`β = 1`) operator-norm Airy lower limit** under uniform `(4 + ε)`-moment bounds. -/
theorem liminf_wignerOpNorm_rescaled_ge_goe (s : ℝ) :
    max 0 (2 * tracyWidomGOECdf s - 1) ≤
      liminf (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop :=
  liminf_wignerOpNorm_ge_of_tendsto (fun N hN ↦ (hW N hN).isHermitian)
    (fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1)
    (tracy_widom_goe_edge_universality P H hε hM hW hsym hmem hmom s)
    (tracy_widom_goe_lower_edge_universality P H hε hM hW hsym hmem hmom s)

/-- **GOE (`β = 1`) operator-norm Airy upper limit** under uniform `(4 + ε)`-moment bounds. -/
theorem limsup_wignerOpNorm_rescaled_le_goe (s : ℝ) :
    limsup (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop ≤
      tracyWidomGOECdf s :=
  limsup_wignerOpNorm_le_of_tendsto (fun N hN ↦ (hW N hN).isHermitian)
    (tracy_widom_goe_edge_universality P H hε hM hW hsym hmem hmom s)

/-- **GOE (`β = 1`) Airy-scale operator-norm tightness (`IsTightMeasureSet`)**. -/
@[megatheorem_corollary]
theorem isTightMeasureSet_wignerOpNorm_rescaled_goe :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map fun ω ↦ wignerRescaledOpNorm (H (n + 1) ω)) :=
  isTightMeasureSet_wignerOpNorm_of_tendsto (fun N hN ↦ (hW N hN).isHermitian)
    (fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1)
    (tracy_widom_goe_edge_universality P H hε hM hW hsym hmem hmom)
    (tracy_widom_goe_lower_edge_universality P H hε hM hW hsym hmem hmom)
    tendsto_tracyWidomGOECdf_atTop tendsto_tracyWidomGOECdf_atBot

/-- **GOE (`β = 1`) uniform Airy-scale operator-norm tightness**. -/
@[megatheorem_corollary]
theorem uniformTight_wignerOpNorm_rescaled_goe :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (P (n + 1)).real {ω | K < |wignerRescaledOpNorm (H (n + 1) ω)|} ≤ δ :=
  uniformTight_of_isTightMeasureSet_wignerOpNorm
    (fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1)
    (isTightMeasureSet_wignerOpNorm_rescaled_goe P H hε hM hW hsym hmem hmom)

/-- **GOE (`β = 1`) operator-norm convergence in probability (`‖H_N‖ → 2`)**. -/
@[megatheorem_corollary]
theorem tendsto_measureReal_wignerOpNorm_sub_two_goe :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | δ < |‖H (n + 1) ω‖ - 2|}) atTop (𝓝 0) :=
  fun _ hδ ↦ tendsto_measureReal_opNorm_sub_two_of_uniformTight
    (uniformTight_wignerOpNorm_rescaled_goe P H hε hM hW hsym hmem hmom) hδ
end GOE

section GUE
variable (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
  (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
    MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
  (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
    ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M)
include hε hM hW hsym hmem hmom

/-- **GUE (`β = 2`) operator-norm Airy lower limit** under uniform `(4 + ε)`-moment bounds. -/
theorem liminf_wignerOpNorm_rescaled_ge_gue (s : ℝ) :
    max 0 (2 * tracyWidomGUECdf s - 1) ≤
      liminf (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop :=
  liminf_wignerOpNorm_ge_of_tendsto (fun N hN ↦ (hW N hN).isHermitian)
    (fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1)
    (tracy_widom_gue_edge_universality P H hε hM hW hsym hmem hmom s)
    (tracy_widom_gue_lower_edge_universality P H hε hM hW hsym hmem hmom s)

/-- **GUE (`β = 2`) operator-norm Airy upper limit** under uniform `(4 + ε)`-moment bounds. -/
theorem limsup_wignerOpNorm_rescaled_le_gue (s : ℝ) :
    limsup (fun n : ℕ ↦ (P (n + 1)).real {ω | wignerRescaledOpNorm (H (n + 1) ω) ≤ s}) atTop ≤
      tracyWidomGUECdf s :=
  limsup_wignerOpNorm_le_of_tendsto (fun N hN ↦ (hW N hN).isHermitian)
    (tracy_widom_gue_edge_universality P H hε hM hW hsym hmem hmom s)

/-- **GUE (`β = 2`) Airy-scale operator-norm tightness (`IsTightMeasureSet`)**. -/
@[megatheorem_corollary]
theorem isTightMeasureSet_wignerOpNorm_rescaled_gue :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map fun ω ↦ wignerRescaledOpNorm (H (n + 1) ω)) :=
  isTightMeasureSet_wignerOpNorm_of_tendsto (fun N hN ↦ (hW N hN).isHermitian)
    (fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1)
    (tracy_widom_gue_edge_universality P H hε hM hW hsym hmem hmom)
    (tracy_widom_gue_lower_edge_universality P H hε hM hW hsym hmem hmom)
    tendsto_tracyWidomGUECdf_atTop tendsto_tracyWidomGUECdf_atBot

/-- **GUE (`β = 2`) uniform Airy-scale operator-norm tightness**. -/
@[megatheorem_corollary]
theorem uniformTight_wignerOpNorm_rescaled_gue :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (P (n + 1)).real {ω | K < |wignerRescaledOpNorm (H (n + 1) ω)|} ≤ δ :=
  uniformTight_of_isTightMeasureSet_wignerOpNorm
    (fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1)
    (isTightMeasureSet_wignerOpNorm_rescaled_gue P H hε hM hW hsym hmem hmom)

/-- **GUE (`β = 2`) operator-norm convergence in probability (`‖H_N‖ → 2`)**. -/
@[megatheorem_corollary]
theorem tendsto_measureReal_wignerOpNorm_sub_two_gue :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | δ < |‖H (n + 1) ω‖ - 2|}) atTop (𝓝 0) :=
  fun _ hδ ↦ tendsto_measureReal_opNorm_sub_two_of_uniformTight
    (uniformTight_wignerOpNorm_rescaled_gue P H hε hM hW hsym hmem hmom) hδ
end GUE
end OpNormCorollaries

section ConstantSpaceOpNorm
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (H : ∀ N, Ω → Matrix (Fin N) (Fin N) ℂ) {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
  (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) P c₁ c₂ c₃)
include hε hM hW

/-- **`TendstoInMeasure` convergence `‖H_N‖ → 2`** for real symmetric (`β = 1`) asymptotic
generalized Wigner ensembles on a shared probability space `(Ω, P)`. -/
@[megatheorem_corollary]
theorem tendstoInMeasure_wignerOpNorm_goe (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    TendstoInMeasure P (fun N ω ↦ ‖H N ω‖) atTop (fun _ ↦ (2 : ℝ)) :=
  tendstoInMeasure_opNorm_of_uniformTight
    (uniformTight_wignerOpNorm_rescaled_goe (fun _ ↦ P) H hε hM hW hsym hmem hmom)

/-- **`TendstoInMeasure` convergence `‖H_N‖ → 2`** for complex Hermitian (`β = 2`) asymptotic
generalized Wigner ensembles on a shared probability space `(Ω, P)`. -/
@[megatheorem_corollary]
theorem tendstoInMeasure_wignerOpNorm_gue (hsym : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) P)
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    TendstoInMeasure P (fun N ω ↦ ‖H N ω‖) atTop (fun _ ↦ (2 : ℝ)) :=
  tendstoInMeasure_opNorm_of_uniformTight
    (uniformTight_wignerOpNorm_rescaled_gue (fun _ ↦ P) H hε hM hW hsym hmem hmom)
end ConstantSpaceOpNorm

private lemma five_moment_of_hasUniformMoments {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {μ : ℕ → ℝ}
    (hmom : HasUniformMoments H P μ) :
    0 < μ 5 ∧
      (∀ N, 0 < N → ∀ i j : Fin N,
        MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + 1)) (P N)) ∧
      (∀ N, 0 < N → ∀ i j : Fin N,
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + 1 : ℝ) ∂(P N) ≤ μ 5) := by
  have h5 := (hasUniformMoments_def H P μ).mp hmom 5 (by decide)
  refine ⟨h5.1, fun N hN i j ↦ ?_, fun N hN i j ↦ ?_⟩
  · rw [show ENNReal.ofReal (4 + 1 : ℝ) = ((5 : ℕ) : ENNReal) by norm_num]; exact (h5.2 N hN i j).1
  · simp_rw [show (4 + 1 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (h5.2 N hN i j).2

/-- **GOE operator-norm convergence**: `‖GOE(N)‖ → 2` in probability. -/
@[megatheorem_corollary]
theorem goe_wignerOpNorm_converges_two :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real
        {g | δ < |‖gaussianEnsemble 1 (n + 1) g‖ - 2|}) atTop (𝓝 0) :=
  let h5 := five_moment_of_hasUniformMoments hasUniformMoments_gaussianEnsemble_one
  tendsto_measureReal_wignerOpNorm_sub_two_goe gaussianMatrixMeasure (gaussianEnsemble 1)
    zero_lt_one h5.1 isAsymptoticWignerMatrix_gaussianEnsemble_one
    (fun N _ ↦ isRealSymmetricEnsemble_gaussianEnsemble_one N) h5.2.1 h5.2.2

/-- **GUE operator-norm convergence**: `‖GUE(N)‖ → 2` in probability. -/
@[megatheorem_corollary]
theorem gue_wignerOpNorm_converges_two :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real
        {g | δ < |‖gaussianEnsemble 2 (n + 1) g‖ - 2|}) atTop (𝓝 0) :=
  let h5 := five_moment_of_hasUniformMoments hasUniformMoments_gaussianEnsemble_two
  tendsto_measureReal_wignerOpNorm_sub_two_gue gaussianMatrixMeasure (gaussianEnsemble 2)
    zero_lt_one h5.1
    (fun N hN ↦ (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix)
    (fun N _ ↦ isComplexHermitianEnsemble_gaussianEnsemble_two N) h5.2.1 h5.2.2

/-! ### Under standard Lean axioms, joint `k`-point Airy edge probabilities and comparison
predicate -/

/-- The `(r + 1)`-th largest eigenvalue of an `N × N` complex Hermitian matrix `A`
(0-indexed: `r = 0` is `λ_max`), totalized to `0` when `N ≤ r`. -/
def topEigenvalue {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (r : ℕ) : ℝ :=
  if hr : r < N then hA.eigenvalues₀ ⟨r, by simpa using hr⟩ else 0

/-- Definitional expansion of `ProbabilityTheory.topEigenvalue`. -/
theorem topEigenvalue_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (r : ℕ) :
    topEigenvalue A hA r = if hr : r < N then hA.eigenvalues₀ ⟨r, by simpa using hr⟩ else 0 := (rfl)

/-- For `r < N`, `topEigenvalue A hA r` equals `hA.eigenvalues₀ ⟨r, _⟩`. -/
@[simp, grind =]
theorem topEigenvalue_of_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    {r : ℕ} (hr : r < N) :
    topEigenvalue A hA r = hA.eigenvalues₀ ⟨r, by simpa using hr⟩ :=
  dite_eq_left hr

/-- For `N ≤ r`, `topEigenvalue A hA r = 0`. -/
@[simp, grind =]
theorem topEigenvalue_of_ge {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    {r : ℕ} (hr : N ≤ r) :
    topEigenvalue A hA r = 0 :=
  dite_eq_right (not_lt.mpr hr)

/-- For `0 < N`, `topEigenvalue A hA 0` is the largest eigenvalue `hA.eigenvalues₀ ⟨0, _⟩`. -/
theorem topEigenvalue_zero {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) :
    topEigenvalue A hA 0 = hA.eigenvalues₀ ⟨0, by simpa using hN⟩ :=
  topEigenvalue_of_lt A hA hN

section JointEdgeDefs
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
  (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian)

/-- Joint `k`-point Airy-rescaled upper-edge probability
`P_{n+1}(∀ r < k, (n + 1)^{2/3} (λ_r(H_{n+1}) - 2) ≤ s_r)`. -/
def jointEdgeGapProb {k : ℕ} (s : Fin k → ℝ) (n : ℕ) : ℝ :=
  (P (n + 1)).real {ω | ∀ r : Fin k,
    ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      (topEigenvalue (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω) r.val - 2) ≤ s r}

/-- Definitional expansion of `ProbabilityTheory.jointEdgeGapProb`. -/
theorem jointEdgeGapProb_def {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    jointEdgeGapProb P H hH s n =
      (P (n + 1)).real {ω | ∀ r : Fin k,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          (topEigenvalue (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω) r.val - 2) ≤ s r} := (rfl)

/-- `jointEdgeGapProb` is always nonnegative. -/
theorem jointEdgeGapProb_nonneg {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    0 ≤ jointEdgeGapProb P H hH s n := measureReal_nonneg

/-- On probability spaces, `jointEdgeGapProb` is bounded above by `1`. -/
theorem jointEdgeGapProb_le_one [∀ N, IsProbabilityMeasure (P N)] {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    jointEdgeGapProb P H hH s n ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- For `k = 1`, `jointEdgeGapProb` reduces to the single-eigenvalue Airy upper-edge CDF. -/
theorem jointEdgeGapProb_fin_one_eq (s : Fin 1 → ℝ) (n : ℕ) :
    jointEdgeGapProb P H hH s n =
      (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s 0} := by
  rw [jointEdgeGapProb_def]; refine congrArg (P (n + 1)).real (Set.ext fun ω ↦ ?_)
  simp [Fin.forall_fin_one]

/-- Joint `k`-point Airy edge comparison against the canonical Gaussian ensemble of index `β`
(`β = 1` for GOE, `β = 2` for GUE). -/
def HasJointEdgeGapComparison (β : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : Fin k → ℝ,
    Tendsto (fun n : ℕ ↦
      jointEdgeGapProb P H hH s n -
        jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble β)
          (fun N _ ↦ isHermitian_gaussianEnsemble β N) s n)
      atTop (𝓝 0)

/-- Unfolding characterization of `ProbabilityTheory.HasJointEdgeGapComparison`. -/
@[simp, grind =]
theorem hasJointEdgeGapComparison_iff (β : ℕ) :
    HasJointEdgeGapComparison P H hH β ↔
      ∀ k : ℕ, 1 ≤ k → ∀ s : Fin k → ℝ,
        Tendsto (fun n : ℕ ↦
          jointEdgeGapProb P H hH s n -
            jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble β)
              (fun N _ ↦ isHermitian_gaussianEnsemble β N) s n)
          atTop (𝓝 0) := Iff.rfl
end JointEdgeDefs

/-! ### Canonical joint `k`-point Airy edge universality megatheorems and corollaries -/

private lemma tendsto_jointEdgeGapProb_goe {k : ℕ} (s : Fin k → ℝ) :
    Filter.Tendsto
      (jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s)
      Filter.atTop (nhds (goeEdgeLimitCdf k s)) :=
  (tendsto_goe_joint_edge_prob s).congr fun n ↦ by
    simp only [jointEdgeGapProb_def, topEigenvalue_def]

/-- **Soshnikov--Erdős--Yau--Yin joint `k`-point Airy edge universality (GOE, `β = 1`)**
(Soshnikov 1999; Erdős--Yau--Yin 2012; Bourgade--Erdős--Yau 2014): for any real symmetric standard
Wigner ensemble `(P, H)` with uniform finite moments of all orders `p ≥ 1`, every `k ≥ 1`, and every
threshold tuple `s : Fin k → ℝ`, the joint `k`-point Airy-rescaled upper-edge probabilities of `H`
and of `GOE` converge to a common limit `L : ℝ`. -/
theorem soshnikov_eyy_joint_edge_universality_goe
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ,
      Filter.Tendsto (jointEdgeGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s)
        Filter.atTop (nhds L) ∧
      Filter.Tendsto
        (jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
          (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s)
        Filter.atTop (nhds L) := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    refine ⟨goeEdgeLimitCdf (m + 1) s, ?_, tendsto_jointEdgeGapProb_goe s⟩
    exact (tendsto_joint_edge_prob_real_wigner P H hW hsym hmom s).congr fun n ↦ by
      simp only [jointEdgeGapProb_def, topEigenvalue_def]

/-- **Soshnikov--Erdős--Yau--Yin joint `k`-point Airy edge universality (GUE, `β = 2`)**
(Soshnikov 1999; Erdős--Yau--Yin 2012; Bourgade--Erdős--Yau 2014): for any complex Hermitian
standard Wigner ensemble `(P, H)` with uniform finite moments of all orders `p ≥ 1`, every `k ≥ 1`,
and every threshold tuple `s : Fin k → ℝ`, the joint `k`-point Airy-rescaled upper-edge
probabilities of `H` and of `GUE` converge to a common limit `L : ℝ`. -/
theorem soshnikov_eyy_joint_edge_universality_gue
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ,
      Filter.Tendsto (jointEdgeGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s)
        Filter.atTop (nhds L) ∧
      Filter.Tendsto
        (jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble 2)
          (fun N _ ↦ isHermitian_gaussianEnsemble 2 N) s)
        Filter.atTop (nhds L) := by
  obtain ⟨L, hH, hG⟩ := exists_tendsto_edgeEigGapProb_gue P H hW hsym hmom hk s
  refine ⟨L, hH.congr' ?_, hG.congr fun n ↦ by
      rw [gueEdgeGapProb_def, jointEdgeGapProb_def]; simp_rw [topEigenvalue_def]⟩
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  rw [edgeEigGapProb_def, jointEdgeGapProb_def]
  refine congrArg (P (n + 1)).real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun r ↦ ?_
  have hr : r.val < n + 1 := lt_of_lt_of_le r.isLt (hn.trans (Nat.le_succ n))
  have hrc : r.val < Fintype.card (Fin (n + 1)) := by simpa [Fintype.card_fin] using hr
  rw [topEigenvalue_of_lt _ _ hr]
  exact ⟨fun h ↦ h hrc, fun h _ ↦ h⟩

section JointEdgeCorollaries
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
  [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
  {c₂ : ℝ} (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)

/-- Real symmetric standard Wigner ensembles with uniform moments satisfy `GOE` edge comparison. -/
theorem hasJointEdgeGapComparison_goe {μ : ℕ → ℝ}
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N)) (hmom : HasUniformMoments H P μ) :
    HasJointEdgeGapComparison P H (fun N hN ↦ (hW N hN).isHermitian) 1 := fun _ hk s ↦ by
  obtain ⟨_, hL₁, hL₂⟩ := soshnikov_eyy_joint_edge_universality_goe P H hW hsym hmom hk s
  simpa only [sub_self] using hL₁.sub hL₂

/-- Complex Hermitian standard Wigner ensembles with uniform moments satisfy `GUE` edge
comparison. -/
theorem hasJointEdgeGapComparison_gue {μ : ℕ → ℝ}
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N)) (hmom : HasUniformMoments H P μ) :
    HasJointEdgeGapComparison P H (fun N hN ↦ (hW N hN).isHermitian) 2 := fun _ hk s ↦ by
  obtain ⟨_, hL₁, hL₂⟩ := soshnikov_eyy_joint_edge_universality_gue P H hW hsym hmom hk s
  simpa only [sub_self] using hL₁.sub hL₂

/-- **Subexponential real symmetric joint Airy edge universality** matching `GOE`. -/
theorem soshnikov_eyy_joint_edge_goe_of_subexp_tail {ϑ B : ℝ}
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (htail : ∀ N, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ,
      Tendsto (jointEdgeGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s) atTop (𝓝 L) ∧
      Tendsto
        (jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
          (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s)
        atTop (𝓝 L) :=
  soshnikov_eyy_joint_edge_universality_goe P H hW hsym
    (hasUniformMoments_of_hasSubexpTail
      (fun N hN i j ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1).2.2.2.2.1 i j).aemeasurable)
      htail)
    hk s

/-- **Subexponential complex Hermitian joint Airy edge universality** matching `GUE`. -/
theorem soshnikov_eyy_joint_edge_gue_of_subexp_tail {ϑ B : ℝ}
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (htail : ∀ N, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ,
      Tendsto (jointEdgeGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s) atTop (𝓝 L) ∧
      Tendsto
        (jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble 2)
          (fun N _ ↦ isHermitian_gaussianEnsemble 2 N) s)
        atTop (𝓝 L) :=
  soshnikov_eyy_joint_edge_universality_gue P H hW hsym
    (hasUniformMoments_of_hasSubexpTail
      (fun N hN i j ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1).2.2.2.2.1 i j).aemeasurable)
      htail)
    hk s
end JointEdgeCorollaries

section TwoEnsembleComparison
variable {Ω₁ Ω₂ : ℕ → Type*} [∀ N, MeasurableSpace (Ω₁ N)] [∀ N, MeasurableSpace (Ω₂ N)]
  (P₁ : ∀ N, Measure (Ω₁ N)) [∀ N, IsProbabilityMeasure (P₁ N)]
  (H₁ : ∀ N, Ω₁ N → Matrix (Fin N) (Fin N) ℂ)
  (P₂ : ∀ N, Measure (Ω₂ N)) [∀ N, IsProbabilityMeasure (P₂ N)]
  (H₂ : ∀ N, Ω₂ N → Matrix (Fin N) (Fin N) ℂ) {c₂₁ c₂₂ : ℝ} {μ₁ μ₂ : ℕ → ℝ}
  (hW₁ : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H₁ N) (P₁ N) c₂₁)
  (hW₂ : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H₂ N) (P₂ N) c₂₂)

/-- Any two real symmetric standard Wigner ensembles with uniform moments have asymptotically
identical joint `k`-point Airy upper-edge probabilities. -/
theorem tendsto_jointEdgeGapProb_sub_goe
    (hsym₁ : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H₁ N)) (hmom₁ : HasUniformMoments H₁ P₁ μ₁)
    (hsym₂ : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H₂ N)) (hmom₂ : HasUniformMoments H₂ P₂ μ₂)
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    Tendsto (fun n : ℕ ↦
      jointEdgeGapProb P₁ H₁ (fun N hN ↦ (hW₁ N hN).isHermitian) s n -
        jointEdgeGapProb P₂ H₂ (fun N hN ↦ (hW₂ N hN).isHermitian) s n)
      atTop (𝓝 0) :=
  let h1 := hasJointEdgeGapComparison_goe P₁ H₁ hW₁ hsym₁ hmom₁ k hk s
  let h2 := hasJointEdgeGapComparison_goe P₂ H₂ hW₂ hsym₂ hmom₂ k hk s
  by simpa only [sub_zero] using (h1.sub h2).congr fun _ ↦ by ring

/-- Any two complex Hermitian standard Wigner ensembles with uniform moments have asymptotically
identical joint `k`-point Airy upper-edge probabilities. -/
theorem tendsto_jointEdgeGapProb_sub_gue
    (hsym₁ : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H₁ N) (P₁ N))
    (hmom₁ : HasUniformMoments H₁ P₁ μ₁)
    (hsym₂ : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H₂ N) (P₂ N))
    (hmom₂ : HasUniformMoments H₂ P₂ μ₂) {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    Tendsto (fun n : ℕ ↦
      jointEdgeGapProb P₁ H₁ (fun N hN ↦ (hW₁ N hN).isHermitian) s n -
        jointEdgeGapProb P₂ H₂ (fun N hN ↦ (hW₂ N hN).isHermitian) s n)
      atTop (𝓝 0) :=
  let h1 := hasJointEdgeGapComparison_gue P₁ H₁ hW₁ hsym₁ hmom₁ k hk s
  let h2 := hasJointEdgeGapComparison_gue P₂ H₂ hW₂ hsym₂ hmom₂ k hk s
  by simpa only [sub_zero] using (h1.sub h2).congr fun _ ↦ by ring
end TwoEnsembleComparison

/-! ### Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

/-- **Base case 1a**: `GOE` satisfies `HasJointEdgeGapComparison` against itself with discrepancy
`0`. -/
theorem hasJointEdgeGapComparison_goe_self :
    HasJointEdgeGapComparison gaussianMatrixMeasure (gaussianEnsemble 1)
      (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) 1 :=
  fun _ _ _ ↦ by simp only [sub_self, tendsto_const_nhds]

/-- **Base case 1b**: `GUE` satisfies `HasJointEdgeGapComparison` against itself with discrepancy
`0`. -/
theorem hasJointEdgeGapComparison_gue_self :
    HasJointEdgeGapComparison gaussianMatrixMeasure (gaussianEnsemble 2)
      (fun N _ ↦ isHermitian_gaussianEnsemble 2 N) 2 :=
  fun _ _ _ ↦ by simp only [sub_self, tendsto_const_nhds]

/-- **Base case 2a**: For any `1 × 1` complex matrix `A`, `wignerRescaledOpNorm A = ‖A 0 0‖ - 2`. -/
theorem wignerRescaledOpNorm_fin_one_eq (A : Matrix (Fin 1) (Fin 1) ℂ) :
    wignerRescaledOpNorm A = ‖A 0 0‖ - 2 := by
  have hdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  rw [wignerRescaledOpNorm_def, Nat.cast_one, Real.one_rpow, one_mul, hdiag,
    Matrix.l2_opNorm_diagonal]
  exact congrArg (· - 2) (le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl)
    (norm_le_pi_norm (fun _ : Fin 1 ↦ A 0 0) 0))

/-- Every real scalar multiple `c • 1` of the `N × N` identity matrix is Hermitian. -/
theorem isHermitian_real_smul_one (N : ℕ) (c : ℝ) :
    (c • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
  rw [show c • (1 : Matrix (Fin N) (Fin N) ℂ) = (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) by
    ext i j; simp [Complex.real_smul]]
  exact Matrix.isHermitian_one.smul (Complex.conj_ofReal c)

/-- For `0 < N` and `c : ℝ`, the Euclidean operator norm of `c • I_N` equals `|c|`. -/
theorem l2_opNorm_real_smul_one {N : ℕ} (hN : 0 < N) (c : ℝ) :
    ‖c • (1 : Matrix (Fin N) (Fin N) ℂ)‖ = |c| := by
  have hdiag : c • (1 : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal (fun _ : Fin N ↦ (c : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs])
    (by have h0 := norm_le_pi_norm (fun _ : Fin N ↦ (c : ℂ)) ⟨0, hN⟩
        rwa [Complex.norm_real, Real.norm_eq_abs] at h0)

/-- **Base case 2b**: For `r < N` and `c : ℝ`, every ordered top eigenvalue `topEigenvalue (c • 1)`
equals `c`. -/
theorem topEigenvalue_real_smul_one {N : ℕ} (c : ℝ)
    (hA : (c • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian) {r : ℕ} (hr : r < N) :
    topEigenvalue (c • (1 : Matrix (Fin N) (Fin N) ℂ)) hA r = c := by
  rw [topEigenvalue_of_lt _ hA hr]
  let k : Fin (Fintype.card (Fin N)) := ⟨r, by simpa using hr⟩
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have he : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by simp [Matrix.IsHermitian.eigenvalues, e]
  rw [← he]
  have hv_eq := hA.mulVec_eigenvectorBasis (e k)
  have h1 : (c • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ ⇑(hA.eigenvectorBasis (e k)) =
      (c : ℂ) • ⇑(hA.eigenvectorBasis (e k)) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]; ext i; simp [Complex.real_smul]
  have hv_ne : (⇑(hA.eigenvectorBasis (e k)) : Fin N → ℂ) ≠ 0 := fun h0 ↦ by
    have hn := hA.eigenvectorBasis.norm_eq_one (e k)
    have hzero : hA.eigenvectorBasis (e k) = 0 := (WithLp.ofLp_injective 2) h0
    rw [hzero, norm_zero] at hn; exact zero_ne_one hn
  exact Complex.ofReal_injective <| smul_left_injective ℂ hv_ne
    (by simpa [RCLike.real_smul_eq_coe_smul] using hv_eq.symm.trans h1)

/-- **Sharpness counterexample 1**: dropping the standard Wigner ensemble hypothesis breaks joint
Airy edge comparison against any Gaussian ensemble `β` (`β = 1` GOE or `β = 2` GUE) — contrasting
deterministic `0 • 1` (probability `1` at `s = 0`) and `4 • 1` (probability `0` at `s = 0`), at
least one refutes `HasJointEdgeGapComparison`. -/
theorem zero_and_four_smul_one_refute_jointEdgeGapComparison (β : ℕ) :
    ¬ HasJointEdgeGapComparison gaussianMatrixMeasure
        (fun N _ ↦ (0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ))
        (fun N _ _ ↦ isHermitian_real_smul_one N 0) β ∨
      ¬ HasJointEdgeGapComparison gaussianMatrixMeasure
        (fun N _ ↦ (4 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ))
        (fun N _ _ ↦ isHermitian_real_smul_one N 4) β := by
  by_contra h; rw [not_or, not_not, not_not] at h; rcases h with ⟨h0, h4⟩
  let s : Fin 1 → ℝ := fun _ ↦ 0
  have hdiff := (h0 1 le_rfl s).sub (h4 1 le_rfl s); rw [sub_zero] at hdiff
  have hconst : ∀ n : ℕ,
      (jointEdgeGapProb gaussianMatrixMeasure
          (fun N _ ↦ (0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ))
          (fun N _ _ ↦ isHermitian_real_smul_one N 0) s n -
        jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble β)
          (fun N _ ↦ isHermitian_gaussianEnsemble β N) s n) -
      (jointEdgeGapProb gaussianMatrixMeasure
          (fun N _ ↦ (4 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ))
          (fun N _ _ ↦ isHermitian_real_smul_one N 4) s n -
        jointEdgeGapProb gaussianMatrixMeasure (gaussianEnsemble β)
          (fun N _ ↦ isHermitian_gaussianEnsemble β N) s n) = 1 := fun n ↦ by
    have hpow : 0 < ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) := Real.rpow_pos_of_pos (by positivity) _
    have hp0 : jointEdgeGapProb gaussianMatrixMeasure
        (fun N _ ↦ (0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ))
        (fun N _ _ ↦ isHermitian_real_smul_one N 0) s n = 1 := by
      rw [jointEdgeGapProb_def, show {g : Fin (n + 1) × Fin (n + 1) → ℝ | ∀ r : Fin 1,
          ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
            (topEigenvalue ((0 : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
              (isHermitian_real_smul_one (n + 1) 0) r.val - 2) ≤ s r} = Set.univ by
        ext g; simp only [mem_ofPred_eq, mem_univ, iff_true, Fin.forall_fin_one, Fin.val_zero,
          topEigenvalue_real_smul_one 0 _ (Nat.succ_pos n), s]; nlinarith, probReal_univ]
    have hp4 : jointEdgeGapProb gaussianMatrixMeasure
        (fun N _ ↦ (4 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ))
        (fun N _ _ ↦ isHermitian_real_smul_one N 4) s n = 0 := by
      rw [jointEdgeGapProb_def, show {g : Fin (n + 1) × Fin (n + 1) → ℝ | ∀ r : Fin 1,
          ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
            (topEigenvalue ((4 : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
              (isHermitian_real_smul_one (n + 1) 4) r.val - 2) ≤ s r} = ∅ by
        ext g; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, Fin.forall_fin_one,
          Fin.val_zero, topEigenvalue_real_smul_one 4 _ (Nat.succ_pos n), s, not_le]; nlinarith,
        measureReal_empty]
    linarith
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hdiff.congr hconst))

/-- **Sharpness counterexample 2**: dropping the Wigner centering/variance assumptions breaks
operator-norm convergence `‖H_N‖ → 2` — deterministic `4 • I_N` has `‖4 • I_N‖ = 4`, so
`P(|‖4 • I_N‖ - 2| > 1) = 1` for every `N ≥ 1`. -/
theorem four_smul_one_refutes_opNorm_converges_two :
    ¬ Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real
        {_g : Fin (n + 1) × Fin (n + 1) → ℝ |
          (1 : ℝ) < |‖(4 : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ - 2|})
      atTop (𝓝 0) := by
  intro h
  have h1 : ∀ n : ℕ, (gaussianMatrixMeasure (n + 1)).real
      {_g : Fin (n + 1) × Fin (n + 1) → ℝ |
        (1 : ℝ) < |‖(4 : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ - 2|} = 1 := fun n ↦ by
    rw [show {_g : Fin (n + 1) × Fin (n + 1) → ℝ |
        (1 : ℝ) < |‖(4 : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ - 2|} = Set.univ by
      ext _
      simp only [mem_ofPred_eq, mem_univ, iff_true, l2_opNorm_real_smul_one (Nat.succ_pos n) 4]
      norm_num, probReal_univ]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h.congr h1))

end ProbabilityTheory
