/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.TotalVariationAmbiguity

import TauCeti.Probability.Quantile

/-!
# Inverse Quantile Optimization for Finite-State Markov Decision Processes

This module develops reusable theory for inverse quantile-criterion optimization in finite-state
Markov decision processes (MDPs), covering the next-state quantile objective, finite
piecewise-constant plateau structure, optimal action correspondences and deterministic tie-breaking
selectors, average Hamming loss over state–action datasets, single-parameter and
state-partitioned inverse quantile optimization, modal-action data lower bounds, uniform
realizability exactness, and concrete `Fin 3` positive and sharpness witnesses showing that sharing
modal actions does not by itself eliminate partition loss gaps.

## Main declarations

- **Next-state quantile objective and support infimum**:
  `PaperLib.Optimization.quantileObj`, `PaperLib.Optimization.essInfSupport`,
  `PaperLib.Optimization.quantileObjExt`, `PaperLib.Optimization.essInfSupport_eq_min'`,
  `PaperLib.Optimization.essInfSupport_le_quantileObj`,
  `PaperLib.Optimization.monotoneOn_quantileObj`,
  `PaperLib.Optimization.monotoneOn_quantileObjExt`,
  `PaperLib.Optimization.quantileObj_mem_support`,
  `PaperLib.Optimization.setIntegral_Ioo_quantileObj_eq_sum`.
- **Finite piecewise-constant plateau structure**:
  `PaperLib.Optimization.cdfThresholds`, `PaperLib.Optimization.allCdfThresholds`,
  `PaperLib.Optimization.finite_image_quantileObj_Ioc`,
  `PaperLib.Optimization.finite_image_quantileObjExt_Icc`,
  `PaperLib.Optimization.quantileObj_eq_of_cdf_interval`,
  `PaperLib.Optimization.quantileObj_eqOn_of_disjoint_cdfThresholds`,
  `PaperLib.Optimization.quantileObj_eqOn_Ioo_of_disjoint_allCdfThresholds`.
- **Optimal action correspondence and tie-breaking selectors**:
  `PaperLib.Optimization.optActionSet`, `PaperLib.Optimization.optActionSet_nonempty`,
  `PaperLib.Optimization.IsArgmaxSelector`, `PaperLib.Optimization.canonicalArgmaxSelector`,
  `PaperLib.Optimization.isArgmaxSelector_canonicalArgmaxSelector`.
- **Average Hamming loss and inverse quantile optimization**:
  `PaperLib.Optimization.avgHammingLoss`, `PaperLib.Optimization.avgHammingLoss_nonneg`,
  `PaperLib.Optimization.avgHammingLoss_le_one`,
  `PaperLib.Optimization.avgHammingLoss_eq_zero_iff`,
  `PaperLib.Optimization.singleQuantileLoss`, `PaperLib.Optimization.partitionedQuantileLoss`,
  `PaperLib.Optimization.optPartitionedQuantileLoss`,
  `PaperLib.Optimization.finite_image_singleQuantileLoss`,
  `PaperLib.Optimization.exists_isMinOn_singleQuantileLoss`,
  `PaperLib.Optimization.finite_image_partitionedQuantileLoss`,
  `PaperLib.Optimization.exists_isMinOn_partitionedQuantileLoss`,
  `PaperLib.Optimization.optPartitionedQuantileLoss_le_of_refines`,
  `PaperLib.Optimization.optPartitionedQuantileLoss_id_le`.
- **Modal-action lower bounds, uniform realizability, and sharpness**:
  `PaperLib.Optimization.actionCount`, `PaperLib.Optimization.stateCount`,
  `PaperLib.Optimization.maxActionCount`, `PaperLib.Optimization.modalLowerBound`,
  `PaperLib.Optimization.modalLowerBound_le_partitionedQuantileLoss`,
  `PaperLib.Optimization.modalLowerBound_le_optPartitionedQuantileLoss`,
  `PaperLib.Optimization.optPartitionedQuantileLoss_eq_modalLowerBound_of_uniformRealizable`,
  `PaperLib.Optimization.optPartitionedQuantileLoss_eq_of_refines_of_uniformRealizable`,
  `PaperLib.Optimization.exists_fin3_modalPartition_strict_gap` (along with a private `Fin 3`
  positive uniform-realizability witness).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### 1. Next-state quantile objective and support infimum -/

section QuantileObjective

/-- The **next-state quantile objective** of taking action `a : A` in state `σ : Ξ` under
transition kernel `p : Ξ → A → S → ℝ`, next-state payoff `Z : S → ℝ`, and quantile level
`τ : ℝ`, given by the discrete lower Value-at-Risk `ProbabilityTheory.finVaR (p σ a) τ Z`. -/
noncomputable def quantileObj {Ξ A S : Type*} [Fintype S]
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (τ : ℝ) (σ : Ξ) (a : A) : ℝ :=
  ProbabilityTheory.finVaR (p σ a) τ Z

/-- Unfolding formula for `PaperLib.Optimization.quantileObj`. -/
lemma quantileObj_def {Ξ A S : Type*} [Fintype S]
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (τ : ℝ) :
    quantileObj p Z τ = fun σ a ↦ ProbabilityTheory.finVaR (p σ a) τ Z := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.quantileObj`. -/
@[simp, grind =]
lemma quantileObj_apply {Ξ A S : Type*} [Fintype S]
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (τ : ℝ) (σ : Ξ) (a : A) :
    quantileObj p Z τ σ a = ProbabilityTheory.finVaR (p σ a) τ Z := by rfl

/-- The **essential infimum** of `Z : S → ℝ` on the positive-probability support `{s | 0 < q s}`
of `q : S → ℝ`, defined as `sInf (Z '' {s : S | 0 < q s})`. -/
noncomputable def essInfSupport {S : Type*} (q : S → ℝ) (Z : S → ℝ) : ℝ :=
  sInf (Z '' {s : S | 0 < q s})

/-- Unfolding formula for `PaperLib.Optimization.essInfSupport`. -/
lemma essInfSupport_def {S : Type*} (q : S → ℝ) (Z : S → ℝ) :
    essInfSupport q Z = sInf (Z '' {s : S | 0 < q s}) := by rfl

/-- `essInfSupport q Z` bounds `Z s` from below whenever `0 < q s` on a finite type `S`. -/
theorem essInfSupport_le_of_pos {S : Type*} [Finite S] (q Z : S → ℝ) {s : S} (hs : 0 < q s) :
    essInfSupport q Z ≤ Z s := by
  have hbdd : BddBelow (Z '' {s : S | 0 < q s}) := (Set.toFinite _).bddBelow
  exact csInf_le hbdd ⟨s, hs, rfl⟩

variable {Ξ A S : Type*} [Fintype S]

/-- The positive-probability support finset `{s : S | 0 < q s}` as a `Finset S`. -/
noncomputable def posProbSupport (q : S → ℝ) : Finset S := by
  classical exact Finset.univ.filter fun s : S ↦ 0 < q s

/-- Unfolding formula for `PaperLib.Optimization.posProbSupport`. -/
lemma posProbSupport_def (q : S → ℝ) :
    posProbSupport q = (by classical exact Finset.univ.filter fun s : S ↦ 0 < q s) := by rfl

/-- Membership characterization for `PaperLib.Optimization.posProbSupport`. -/
@[simp, grind =]
lemma mem_posProbSupport_iff {q : S → ℝ} {s : S} : s ∈ posProbSupport q ↔ 0 < q s := by
  classical simp [posProbSupport_def]

/-- For a probability distribution `q : S → ℝ`, `posProbSupport q` is nonempty. -/
lemma posProbSupport_nonempty {q : S → ℝ} (hq : ProbabilityTheory.IsProbDist q) :
    (posProbSupport q).Nonempty := by
  obtain ⟨s, hs⟩ := hq.exists_pos
  exact ⟨s, mem_posProbSupport_iff.mpr hs⟩

/-- For a probability distribution `q : S → ℝ`, `essInfSupport q Z` equals the minimum of `Z` over
the positive-probability support finset `posProbSupport q`. -/
theorem essInfSupport_eq_min' {q : S → ℝ} (hq : ProbabilityTheory.IsProbDist q) (Z : S → ℝ) :
    essInfSupport q Z =
      ((posProbSupport q).image Z).min' ((posProbSupport_nonempty hq).image Z) := by
  let F := (posProbSupport q).image Z
  have hF : F.Nonempty := (posProbSupport_nonempty hq).image Z
  have hset : (F : Set ℝ) = Z '' {s : S | 0 < q s} := by
    ext y; simp [F, mem_posProbSupport_iff]
  have hleast : IsLeast (F : Set ℝ) (F.min' hF) :=
    ⟨Finset.min'_mem F hF, fun y hy ↦ Finset.min'_le F y hy⟩
  rw [essInfSupport_def, ← hset, hleast.csInf_eq]

/-- `essInfSupport q Z` is attained at some state `s₀` with `0 < q s₀`. -/
theorem exists_pos_eq_essInfSupport {q : S → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    (Z : S → ℝ) : ∃ s₀ : S, 0 < q s₀ ∧ Z s₀ = essInfSupport q Z := by
  rw [essInfSupport_eq_min' hq Z]
  obtain ⟨s₀, hs₀, hZ₀⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ ((posProbSupport_nonempty hq).image Z))
  exact ⟨s₀, mem_posProbSupport_iff.mp hs₀, hZ₀⟩

/-- On `(0, 1]`, `essInfSupport` is a lower bound for `ProbabilityTheory.finVaR`. -/
theorem essInfSupport_le_finVaR {q : S → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (Z : S → ℝ) :
    essInfSupport q Z ≤ ProbabilityTheory.finVaR q τ Z := by
  obtain ⟨s₀, hs₀, hZ₀⟩ := ProbabilityTheory.exists_pos_eq_finVaR hq hτ Z
  exact hZ₀ ▸ essInfSupport_le_of_pos q Z hs₀

/-- On `(0, 1]`, `essInfSupport (p σ a) Z` is a lower bound for `quantileObj p Z τ σ a`. -/
theorem essInfSupport_le_quantileObj {p : Ξ → A → S → ℝ} {Z : S → ℝ} {τ : ℝ} {σ : Ξ} {a : A}
    (hp : ProbabilityTheory.IsProbDist (p σ a)) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    essInfSupport (p σ a) Z ≤ quantileObj p Z τ σ a :=
  essInfSupport_le_finVaR hp hτ Z

/-- The **extended next-state quantile objective**, extending `quantileObj` to `τ ≤ 0` by
`essInfSupport (p σ a) Z`. -/
noncomputable def quantileObjExt (p : Ξ → A → S → ℝ) (Z : S → ℝ) (τ : ℝ) (σ : Ξ) (a : A) : ℝ :=
  if τ ≤ 0 then essInfSupport (p σ a) Z else quantileObj p Z τ σ a

/-- Unfolding formula for `PaperLib.Optimization.quantileObjExt`. -/
lemma quantileObjExt_def (p : Ξ → A → S → ℝ) (Z : S → ℝ) (τ : ℝ) :
    quantileObjExt p Z τ =
      fun σ a ↦ if τ ≤ 0 then essInfSupport (p σ a) Z else quantileObj p Z τ σ a := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.quantileObjExt`. -/
@[simp, grind =]
lemma quantileObjExt_apply (p : Ξ → A → S → ℝ) (Z : S → ℝ) (τ : ℝ) (σ : Ξ) (a : A) :
    quantileObjExt p Z τ σ a =
      if τ ≤ 0 then essInfSupport (p σ a) Z else quantileObj p Z τ σ a := by rfl

/-- For `0 < τ`, `quantileObjExt` agrees with `quantileObj`. -/
lemma quantileObjExt_of_pos (p : Ξ → A → S → ℝ) (Z : S → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (σ : Ξ) (a : A) : quantileObjExt p Z τ σ a = quantileObj p Z τ σ a := by
  rw [quantileObjExt_apply]
  split_ifs with h
  · linarith
  · rfl

/-- For `τ ≤ 0`, `quantileObjExt` agrees with `essInfSupport`. -/
lemma quantileObjExt_nonpos (p : Ξ → A → S → ℝ) (Z : S → ℝ) {τ : ℝ} (hτ : τ ≤ 0)
    (σ : Ξ) (a : A) : quantileObjExt p Z τ σ a = essInfSupport (p σ a) Z := by
  rw [quantileObjExt_apply]
  split_ifs
  rfl

private lemma bddBelow_finCdf_ge {q : S → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    {τ : ℝ} (hτ : 0 < τ) (Z : S → ℝ) :
    BddBelow {η : ℝ | τ ≤ ProbabilityTheory.finCdf q Z η} := by
  have : Nonempty S := hq.nonempty
  refine ⟨Finset.univ.inf' Finset.univ_nonempty Z, fun η hη ↦ ?_⟩
  change τ ≤ ProbabilityTheory.finCdf q Z η at hη
  by_contra! hlt
  have hzero : ProbabilityTheory.finCdf q Z η = 0 := by
    rw [ProbabilityTheory.finCdf_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hnot : ¬ Z s ≤ η := fun hle ↦
      (hlt.trans_le ((Finset.inf'_le Z (Finset.mem_univ s)).trans hle)).false
    simp [hnot]
  linarith

/-- Monotonicity of `τ ↦ quantileObj p Z τ σ a` on `(0, 1]`. -/
theorem monotoneOn_quantileObj {p : Ξ → A → S → ℝ} {Z : S → ℝ} {σ : Ξ} {a : A}
    (hp : ProbabilityTheory.IsProbDist (p σ a)) :
    MonotoneOn (fun τ ↦ quantileObj p Z τ σ a) (Set.Ioc (0 : ℝ) 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  dsimp only
  rw [quantileObj_apply, quantileObj_apply, ProbabilityTheory.finVaR_def]
  refine csInf_le (bddBelow_finCdf_ge hp hτ₁.1 Z) ?_
  exact hle.trans (ProbabilityTheory.le_finCdf_finVaR hp hτ₂ Z)

/-- Function-valued monotonicity of `τ ↦ quantileObj p Z τ` on `(0, 1]`. -/
theorem monotoneOn_quantileObj_pi {p : Ξ → A → S → ℝ} (Z : S → ℝ)
    (hp : ∀ σ a, ProbabilityTheory.IsProbDist (p σ a)) :
    MonotoneOn (fun τ ↦ quantileObj p Z τ) (Set.Ioc (0 : ℝ) 1) :=
  fun _ hτ₁ _ hτ₂ hle σ a ↦ monotoneOn_quantileObj (hp σ a) hτ₁ hτ₂ hle

/-- Monotonicity of `τ ↦ quantileObjExt p Z τ σ a` on `[0, 1]`. -/
theorem monotoneOn_quantileObjExt {p : Ξ → A → S → ℝ} {Z : S → ℝ} {σ : Ξ} {a : A}
    (hp : ProbabilityTheory.IsProbDist (p σ a)) :
    MonotoneOn (fun τ ↦ quantileObjExt p Z τ σ a) (Set.Icc (0 : ℝ) 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  dsimp only
  rcases le_or_gt τ₂ 0 with h₂ | h₂
  · rw [quantileObjExt_nonpos p Z (hle.trans h₂), quantileObjExt_nonpos p Z h₂]
  · rw [quantileObjExt_of_pos p Z h₂]
    rcases le_or_gt τ₁ 0 with h₁ | h₁
    · rw [quantileObjExt_nonpos p Z h₁]
      exact essInfSupport_le_quantileObj hp ⟨h₂, hτ₂.2⟩
    · rw [quantileObjExt_of_pos p Z h₁]
      exact monotoneOn_quantileObj hp ⟨h₁, hτ₁.2⟩ ⟨h₂, hτ₂.2⟩ hle

/-- Function-valued monotonicity of `τ ↦ quantileObjExt p Z τ` on `[0, 1]`. -/
theorem monotoneOn_quantileObjExt_pi {p : Ξ → A → S → ℝ} (Z : S → ℝ)
    (hp : ∀ σ a, ProbabilityTheory.IsProbDist (p σ a)) :
    MonotoneOn (fun τ ↦ quantileObjExt p Z τ) (Set.Icc (0 : ℝ) 1) :=
  fun _ hτ₁ _ hτ₂ hle σ a ↦ monotoneOn_quantileObjExt (hp σ a) hτ₁ hτ₂ hle

/-- For `IsProbDist (p σ a)` and `τ ∈ (0, 1]`, `quantileObj p Z τ σ a` belongs to the
positive-probability support image `Z '' {s : S | 0 < p σ a s}`. -/
theorem quantileObj_mem_support {p : Ξ → A → S → ℝ} {Z : S → ℝ} {τ : ℝ} {σ : Ξ} {a : A}
    (hp : ProbabilityTheory.IsProbDist (p σ a)) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    quantileObj p Z τ σ a ∈ Z '' {s : S | 0 < p σ a s} := by
  obtain ⟨s₀, hs₀, hZ₀⟩ := ProbabilityTheory.exists_pos_eq_finVaR hp hτ Z
  exact ⟨s₀, hs₀, hZ₀⟩

/-- **Expected payoff as the average quantile**: for `IsProbDist (p σ a)`, integrating
`τ ↦ quantileObj p Z τ σ a` over `(0, 1)` recovers `∑ s : S, p σ a s * Z s`. -/
theorem setIntegral_Ioo_quantileObj_eq_sum {p : Ξ → A → S → ℝ} {Z : S → ℝ} {σ : Ξ} {a : A}
    (hp : ProbabilityTheory.IsProbDist (p σ a)) :
    ∫ τ in Set.Ioo (0 : ℝ) 1, quantileObj p Z τ σ a = ∑ s : S, p σ a s * Z s := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let μ : Measure S := hp.toPMF.toMeasure
  let _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  let ν : Measure ℝ := μ.map Z
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite Z).aemeasurable).mpr inferInstance
  have hcongr : Set.EqOn (fun τ ↦ quantileObj p Z τ σ a) ν.quantile (Set.Ioo (0 : ℝ) 1) := by
    intro τ hτ
    dsimp only
    rw [quantileObj_apply, ProbabilityTheory.finVaR_eq_rvValueAtRisk hp hτ Z,
      ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.Measure.setIntegral_quantile_eq_integral ν,
    MeasureTheory.integral_map (measurable_of_finite Z).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),
    hp.toReal_toPMF_apply, smul_eq_mul]

end QuantileObjective

/-! ### 2. Finite piecewise-constant plateau structure -/

section PlateauStructure

variable {Ξ A S : Type*} [Fintype S]

/-- The finite set of discrete CDF jump thresholds `finCdf (p σ a) Z (Z s)` for fixed `(σ, a)`. -/
noncomputable def cdfThresholds (p : Ξ → A → S → ℝ) (Z : S → ℝ) (σ : Ξ) (a : A) : Set ℝ :=
  Set.range fun s : S ↦ ProbabilityTheory.finCdf (p σ a) Z (Z s)

/-- Unfolding formula for `PaperLib.Optimization.cdfThresholds`. -/
lemma cdfThresholds_def (p : Ξ → A → S → ℝ) (Z : S → ℝ) (σ : Ξ) (a : A) :
    cdfThresholds p Z σ a = Set.range fun s : S ↦ ProbabilityTheory.finCdf (p σ a) Z (Z s) := by rfl

/-- Membership characterization for `PaperLib.Optimization.cdfThresholds`. -/
@[grind =]
lemma mem_cdfThresholds_iff {p : Ξ → A → S → ℝ} {Z : S → ℝ} {σ : Ξ} {a : A} {t : ℝ} :
    t ∈ cdfThresholds p Z σ a ↔ ∃ s : S, ProbabilityTheory.finCdf (p σ a) Z (Z s) = t := Iff.rfl

/-- `cdfThresholds p Z σ a` is finite. -/
theorem finite_cdfThresholds (p : Ξ → A → S → ℝ) (Z : S → ℝ) (σ : Ξ) (a : A) :
    (cdfThresholds p Z σ a).Finite :=
  Set.finite_range _

/-- The global threshold set `⋃ σ a, cdfThresholds p Z σ a` across all state–action pairs. -/
noncomputable def allCdfThresholds (p : Ξ → A → S → ℝ) (Z : S → ℝ) : Set ℝ :=
  ⋃ (σ : Ξ) (a : A), cdfThresholds p Z σ a

/-- Unfolding formula for `PaperLib.Optimization.allCdfThresholds`. -/
lemma allCdfThresholds_def (p : Ξ → A → S → ℝ) (Z : S → ℝ) :
    allCdfThresholds p Z = ⋃ (σ : Ξ) (a : A), cdfThresholds p Z σ a := by rfl

/-- When `Ξ` and `A` are finite, `allCdfThresholds p Z` is finite. -/
theorem finite_allCdfThresholds [Finite Ξ] [Finite A] (p : Ξ → A → S → ℝ) (Z : S → ℝ) :
    (allCdfThresholds p Z).Finite :=
  Set.finite_iUnion fun σ ↦ Set.finite_iUnion fun a ↦ finite_cdfThresholds p Z σ a

/-- **Finiteness of the quantile objective image on `(0, 1]`**: when `Ξ`, `A`, `S` are finite and
each `p σ a` is a probability distribution, `τ ↦ quantileObj p Z τ` takes only finitely many
matrix values on `Set.Ioc 0 1`. -/
theorem finite_image_quantileObj_Ioc [Finite Ξ] [Finite A]
    {p : Ξ → A → S → ℝ} (Z : S → ℝ) (hp : ∀ σ a, ProbabilityTheory.IsProbDist (p σ a)) :
    ((fun τ ↦ quantileObj p Z τ) '' Set.Ioc (0 : ℝ) 1).Finite := by
  have : Finite (Set.range Z) := (Set.finite_range Z).to_subtype
  let embed : (Ξ → A → Set.range Z) → (Ξ → A → ℝ) := fun g σ a ↦ (g σ a : ℝ)
  refine (Set.finite_univ.image embed).subset ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hmem : ∀ σ a, quantileObj p Z τ σ a ∈ Set.range Z := fun σ a ↦ by
    obtain ⟨s, _, hs⟩ := quantileObj_mem_support (hp σ a) hτ
    exact ⟨s, hs⟩
  refine ⟨fun σ a ↦ ⟨quantileObj p Z τ σ a, hmem σ a⟩, Set.mem_univ _, rfl⟩

/-- **Finiteness of the extended quantile objective image on `[0, 1]`**. -/
theorem finite_image_quantileObjExt_Icc [Finite Ξ] [Finite A]
    {p : Ξ → A → S → ℝ} (Z : S → ℝ) (hp : ∀ σ a, ProbabilityTheory.IsProbDist (p σ a)) :
    ((fun τ ↦ quantileObjExt p Z τ) '' Set.Icc (0 : ℝ) 1).Finite := by
  refine ((finite_image_quantileObj_Ioc Z hp).insert (quantileObjExt p Z 0)).subset ?_
  rintro _ ⟨τ, hτ, rfl⟩
  rcases hτ.1.eq_or_lt with rfl | hpos
  · exact Or.inl rfl
  · refine Or.inr ⟨τ, ⟨hpos, hτ.2⟩, ?_⟩
    ext σ a
    exact (quantileObjExt_of_pos p Z hpos σ a).symm

/-- **CDF-interval constancy**: if `τ₁, τ₂ ∈ (0, 1]` cross the exact same set of discrete CDF
thresholds `finCdf (p σ a) Z (Z s)`, then `quantileObj p Z τ₁ σ a = quantileObj p Z τ₂ σ a`. -/
theorem quantileObj_eq_of_cdf_interval {p : Ξ → A → S → ℝ} {Z : S → ℝ}
    {σ : Ξ} {a : A} (hp : ProbabilityTheory.IsProbDist (p σ a))
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Set.Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hiff : ∀ s : S,
      τ₁ ≤ ProbabilityTheory.finCdf (p σ a) Z (Z s) ↔
        τ₂ ≤ ProbabilityTheory.finCdf (p σ a) Z (Z s)) :
    quantileObj p Z τ₁ σ a = quantileObj p Z τ₂ σ a := by
  obtain ⟨s₁, _, hs₁⟩ := ProbabilityTheory.exists_pos_eq_finVaR hp hτ₁ Z
  obtain ⟨s₂, _, hs₂⟩ := ProbabilityTheory.exists_pos_eq_finVaR hp hτ₂ Z
  have h12 : quantileObj p Z τ₂ σ a ≤ quantileObj p Z τ₁ σ a := by
    simp_rw [quantileObj_apply]
    rw [← hs₁, ProbabilityTheory.finVaR_def]
    refine csInf_le (bddBelow_finCdf_ge hp hτ₂.1 Z) ?_
    exact (hiff s₁).mp (hs₁ ▸ ProbabilityTheory.le_finCdf_finVaR hp hτ₁ Z)
  have h21 : quantileObj p Z τ₁ σ a ≤ quantileObj p Z τ₂ σ a := by
    simp_rw [quantileObj_apply]
    rw [← hs₂, ProbabilityTheory.finVaR_def]
    refine csInf_le (bddBelow_finCdf_ge hp hτ₁.1 Z) ?_
    exact (hiff s₂).mpr (hs₂ ▸ ProbabilityTheory.le_finCdf_finVaR hp hτ₂ Z)
  exact le_antisymm h21 h12

/-- `quantileObj p Z · σ a` is constant on every order-connected subset `I ⊆ (0, 1]` disjoint
from `cdfThresholds p Z σ a`. -/
theorem quantileObj_eqOn_of_disjoint_cdfThresholds {p : Ξ → A → S → ℝ} {Z : S → ℝ}
    {σ : Ξ} {a : A} (hp : ProbabilityTheory.IsProbDist (p σ a))
    {I : Set ℝ} (hI : I ⊆ Set.Ioc (0 : ℝ) 1) (hord : I.OrdConnected)
    (hdisj : Disjoint I (cdfThresholds p Z σ a)) :
    ∀ τ₁ ∈ I, ∀ τ₂ ∈ I, quantileObj p Z τ₁ σ a = quantileObj p Z τ₂ σ a := by
  intro τ₁ hτ₁ τ₂ hτ₂
  refine quantileObj_eq_of_cdf_interval hp (hI hτ₁) (hI hτ₂) fun s ↦ ?_
  set t := ProbabilityTheory.finCdf (p σ a) Z (Z s)
  have ht_notMem : t ∉ I :=
    fun htI ↦ Set.disjoint_left.mp hdisj htI ⟨s, rfl⟩
  constructor
  · intro h1
    by_contra! h2
    exact ht_notMem (hord.out hτ₁ hτ₂ ⟨h1, h2.le⟩)
  · intro h2
    by_contra! h1
    exact ht_notMem (hord.out hτ₂ hτ₁ ⟨h2, h1.le⟩)

/-- Global open-interval plateau property: `τ ↦ quantileObj p Z τ` is constant on every open
subinterval `Set.Ioo c d ⊆ Set.Ioc 0 1` disjoint from `allCdfThresholds p Z`. -/
theorem quantileObj_eqOn_Ioo_of_disjoint_allCdfThresholds {p : Ξ → A → S → ℝ} {Z : S → ℝ}
    (hp : ∀ σ a, ProbabilityTheory.IsProbDist (p σ a)) {c d : ℝ}
    (hI : Set.Ioo c d ⊆ Set.Ioc (0 : ℝ) 1)
    (hdisj : Disjoint (Set.Ioo c d) (allCdfThresholds p Z)) :
    ∀ τ₁ ∈ Set.Ioo c d, ∀ τ₂ ∈ Set.Ioo c d, quantileObj p Z τ₁ = quantileObj p Z τ₂ := by
  intro τ₁ hτ₁ τ₂ hτ₂
  ext σ a
  have hsub : Disjoint (Set.Ioo c d) (cdfThresholds p Z σ a) := by
    rw [allCdfThresholds_def] at hdisj
    exact hdisj.mono_right
      (Set.subset_iUnion_of_subset σ (Set.subset_iUnion (fun a ↦ cdfThresholds p Z σ a) a))
  exact quantileObj_eqOn_of_disjoint_cdfThresholds (hp σ a) hI Set.ordConnected_Ioo hsub
    τ₁ hτ₁ τ₂ hτ₂

end PlateauStructure

/-! ### 3. Optimal action correspondence and tie-breaking selectors -/

section ActionSelectors

variable {Ξ A : Type*}

/-- The **optimal action correspondence** for payoff table `f : Ξ → A → ℝ` at state `σ : Ξ`. -/
def optActionSet (f : Ξ → A → ℝ) (σ : Ξ) : Set A :=
  {a : A | ∀ b : A, f σ b ≤ f σ a}

/-- Unfolding formula for `PaperLib.Optimization.optActionSet`. -/
lemma optActionSet_def (f : Ξ → A → ℝ) (σ : Ξ) :
    optActionSet f σ = {a : A | ∀ b : A, f σ b ≤ f σ a} := by rfl

/-- Membership characterization for `PaperLib.Optimization.optActionSet`. -/
@[grind =]
lemma mem_optActionSet_iff {f : Ξ → A → ℝ} {σ : Ξ} {a : A} :
    a ∈ optActionSet f σ ↔ ∀ b : A, f σ b ≤ f σ a := Iff.rfl

/-- For finite nonempty action spaces, `optActionSet f σ` is nonempty at every state. -/
theorem optActionSet_nonempty [Finite A] [Nonempty A] (f : Ξ → A → ℝ) (σ : Ξ) :
    (optActionSet f σ).Nonempty := by
  let _ := Fintype.ofFinite A
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (f σ) Finset.univ_nonempty
  exact ⟨a, fun b ↦ ha b (Finset.mem_univ b)⟩

/-- Predicate asserting that `sel : (Ξ → A → ℝ) → Ξ → A` is an **argmax selector** picking an
optimal action in `optActionSet f σ` for every payoff table `f` and state `σ`. -/
def IsArgmaxSelector (sel : (Ξ → A → ℝ) → Ξ → A) : Prop :=
  ∀ f σ, sel f σ ∈ optActionSet f σ

/-- Unfolding formula for `PaperLib.Optimization.IsArgmaxSelector`. -/
lemma isArgmaxSelector_def (sel : (Ξ → A → ℝ) → Ξ → A) :
    IsArgmaxSelector sel = ∀ f σ, sel f σ ∈ optActionSet f σ := by rfl

/-- Characterization of `PaperLib.Optimization.IsArgmaxSelector`. -/
@[grind =]
lemma isArgmaxSelector_iff {sel : (Ξ → A → ℝ) → Ξ → A} :
    IsArgmaxSelector sel ↔ ∀ f σ, sel f σ ∈ optActionSet f σ := Iff.rfl

/-- An argmax selector returns a member of `optActionSet f σ`. -/
lemma IsArgmaxSelector.mem_optActionSet {sel : (Ξ → A → ℝ) → Ξ → A}
    (hsel : IsArgmaxSelector sel) (f : Ξ → A → ℝ) (σ : Ξ) :
    sel f σ ∈ optActionSet f σ := hsel f σ

/-- An argmax selector achieves at least the payoff of every alternative action `b : A`. -/
lemma IsArgmaxSelector.le_apply {sel : (Ξ → A → ℝ) → Ξ → A}
    (hsel : IsArgmaxSelector sel) (f : Ξ → A → ℝ) (σ : Ξ) (b : A) :
    f σ b ≤ f σ (sel f σ) := hsel f σ b

/-- The **canonical deterministic argmax tie-breaking selector** on a finite linearly ordered
action space `A`, returning the smallest maximizer in `optActionSet f σ`. -/
noncomputable def canonicalArgmaxSelector [Fintype A] [Nonempty A] [LinearOrder A]
    (f : Ξ → A → ℝ) (σ : Ξ) : A := by
  classical
  exact (Finset.univ.filter fun a : A ↦ ∀ b : A, f σ b ≤ f σ a).min' <| by
    obtain ⟨a, ha⟩ := optActionSet_nonempty f σ
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

/-- Unfolding formula for `PaperLib.Optimization.canonicalArgmaxSelector`. -/
lemma canonicalArgmaxSelector_def [Fintype A] [Nonempty A] [LinearOrder A]
    (f : Ξ → A → ℝ) (σ : Ξ) :
    canonicalArgmaxSelector f σ = (by
      classical
      exact (Finset.univ.filter fun a : A ↦ ∀ b : A, f σ b ≤ f σ a).min' <| by
        obtain ⟨a, ha⟩ := optActionSet_nonempty f σ
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩) := by rfl

/-- `canonicalArgmaxSelector` is an argmax selector. -/
theorem isArgmaxSelector_canonicalArgmaxSelector [Fintype A] [Nonempty A] [LinearOrder A] :
    IsArgmaxSelector (canonicalArgmaxSelector (Ξ := Ξ) (A := A)) := by
  intro f σ
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter fun a : A ↦ ∀ b : A, f σ b ≤ f σ a) <| by
    obtain ⟨a, ha⟩ := optActionSet_nonempty f σ
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- `canonicalArgmaxSelector` picks the least optimal action with respect to `≤`. -/
theorem canonicalArgmaxSelector_le [Fintype A] [Nonempty A] [LinearOrder A]
    (f : Ξ → A → ℝ) (σ : Ξ) {a : A} (ha : a ∈ optActionSet f σ) :
    canonicalArgmaxSelector f σ ≤ a := by
  rw [canonicalArgmaxSelector_def]
  refine Finset.min'_le _ a ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ a, ha⟩

/-- `canonicalArgmaxSelector` depends on `f` at state `σ` only through `f σ`. -/
theorem canonicalArgmaxSelector_congr [Fintype A] [Nonempty A] [LinearOrder A]
    {f₁ f₂ : Ξ → A → ℝ} {σ : Ξ} (heq : ∀ a : A, f₁ σ a = f₂ σ a) :
    canonicalArgmaxSelector f₁ σ = canonicalArgmaxSelector f₂ σ := by
  classical
  have hfilt : (Finset.univ.filter fun a : A ↦ ∀ b : A, f₁ σ b ≤ f₁ σ a) =
      (Finset.univ.filter fun a : A ↦ ∀ b : A, f₂ σ b ≤ f₂ σ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [heq]
  simp only [canonicalArgmaxSelector, hfilt]

end ActionSelectors

/-! ### 4. Average Hamming loss and inverse quantile optimization -/

section InverseQuantileOptimization

variable {Ξ A S ι : Type*}

/-- The **average Hamming loss** between observed actions `obs : Fin N → A` and predicted actions
`pred : Fin N → A` on `N` samples, defined as the fraction of indices `j : Fin N` with
`obs j ≠ pred j`. -/
noncomputable def avgHammingLoss {N : ℕ} (obs pred : Fin N → A) : ℝ := by
  classical
  exact ((Finset.univ.filter fun j : Fin N ↦ obs j ≠ pred j).card : ℝ) / N

/-- Unfolding formula for `PaperLib.Optimization.avgHammingLoss`. -/
lemma avgHammingLoss_def {N : ℕ} (obs pred : Fin N → A) :
    avgHammingLoss obs pred = (by
      classical
      exact ((Finset.univ.filter fun j : Fin N ↦ obs j ≠ pred j).card : ℝ) / N) := by rfl

/-- Average Hamming loss is always nonnegative. -/
theorem avgHammingLoss_nonneg {N : ℕ} (obs pred : Fin N → A) :
    0 ≤ avgHammingLoss obs pred := by
  classical
  rw [avgHammingLoss_def]
  positivity

/-- Average Hamming loss is at most `1`. -/
theorem avgHammingLoss_le_one {N : ℕ} (obs pred : Fin N → A) :
    avgHammingLoss obs pred ≤ 1 := by
  classical
  rw [avgHammingLoss_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)

/-- For `0 < N`, `avgHammingLoss obs pred = 0` iff `obs = pred`. -/
theorem avgHammingLoss_eq_zero_iff {N : ℕ} (hN : 0 < N) (obs pred : Fin N → A) :
    avgHammingLoss obs pred = 0 ↔ obs = pred := by
  classical
  rw [avgHammingLoss_def, div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero]
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [hN0, or_false, Finset.filter_eq_empty_iff, Finset.mem_univ, ne_eq, not_not,
    forall_const]
  exact ⟨funext, fun h j ↦ congr_fun h j⟩

/-- The range of `avgHammingLoss obs` is finite, lying inside `{k / N | k ≤ N}`. -/
theorem finite_range_avgHammingLoss {N : ℕ} (obs : Fin N → A) :
    (Set.range (avgHammingLoss obs)).Finite := by
  refine ((Set.finite_le_nat N).image fun k : ℕ ↦ (k : ℝ) / N).subset ?_
  rintro _ ⟨pred, rfl⟩
  classical
  refine ⟨(Finset.univ.filter fun j : Fin N ↦ obs j ≠ pred j).card, ?_, rfl⟩
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)

section PartitionLosses

variable [Fintype S]

/-- **Single-parameter inverse quantile empirical Hamming loss** at level `τ : ℝ`. -/
noncomputable def singleQuantileLoss {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (τ : ℝ) : ℝ :=
  avgHammingLoss obs fun j ↦ sel (quantileObj p Z τ) (states j)

/-- Unfolding formula for `PaperLib.Optimization.singleQuantileLoss`. -/
lemma singleQuantileLoss_def {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) :
    singleQuantileLoss p Z sel states obs =
      fun τ ↦ avgHammingLoss obs fun j ↦ sel (quantileObj p Z τ) (states j) := by rfl

/-- Pointwise evaluation of `PaperLib.Optimization.singleQuantileLoss`. -/
@[simp, grind =]
lemma singleQuantileLoss_apply {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (τ : ℝ) :
    singleQuantileLoss p Z sel states obs τ =
      avgHammingLoss obs fun j ↦ sel (quantileObj p Z τ) (states j) := by rfl

/-- **State-partitioned inverse quantile empirical Hamming loss** for partition `part : Ξ → ι`
and cellwise quantile parameters `τVec : ι → ℝ`. -/
noncomputable def partitionedQuantileLoss {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A)
    (part : Ξ → ι) (τVec : ι → ℝ) : ℝ :=
  avgHammingLoss obs fun j ↦ sel (quantileObj p Z (τVec (part (states j)))) (states j)

/-- Unfolding formula for `PaperLib.Optimization.partitionedQuantileLoss`. -/
lemma partitionedQuantileLoss_def {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    partitionedQuantileLoss p Z sel states obs part =
      fun τVec ↦
        avgHammingLoss obs fun j ↦ sel (quantileObj p Z (τVec (part (states j)))) (states j) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.partitionedQuantileLoss`. -/
@[simp, grind =]
lemma partitionedQuantileLoss_apply {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A)
    (part : Ξ → ι) (τVec : ι → ℝ) :
    partitionedQuantileLoss p Z sel states obs part τVec =
      avgHammingLoss obs fun j ↦ sel (quantileObj p Z (τVec (part (states j)))) (states j) := by
  rfl

/-- Specialization of `partitionedQuantileLoss` to a single-cell constant partition recovers
`singleQuantileLoss`. -/
lemma partitionedQuantileLoss_const {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (τ : ℝ) :
    partitionedQuantileLoss p Z sel states obs (fun _ : Ξ ↦ ()) (fun _ ↦ τ) =
      singleQuantileLoss p Z sel states obs τ := by rfl

/-- **Optimal state-partitioned inverse quantile Hamming loss** over `τVec : ι → (0, 1]`. -/
noncomputable def optPartitionedQuantileLoss {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) : ℝ :=
  sInf (partitionedQuantileLoss p Z sel states obs part ''
    {τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1})

/-- Unfolding formula for `PaperLib.Optimization.optPartitionedQuantileLoss`. -/
lemma optPartitionedQuantileLoss_def {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    optPartitionedQuantileLoss p Z sel states obs part =
      sInf (partitionedQuantileLoss p Z sel states obs part ''
        {τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1}) := by rfl

private lemma feasible_tauVec_nonempty (ι : Type*) :
    ({τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1}).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, le_rfl⟩⟩

/-- Every cellwise-feasible parameter vector `τVec` upper-bounds `optPartitionedQuantileLoss`. -/
theorem optPartitionedQuantileLoss_le {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A)
    (part : Ξ → ι) {τVec : ι → ℝ} (hτ : ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1) :
    optPartitionedQuantileLoss p Z sel states obs part ≤
      partitionedQuantileLoss p Z sel states obs part τVec := by
  refine csInf_le ⟨0, ?_⟩ ⟨τVec, hτ, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact avgHammingLoss_nonneg _ _

/-- Universal lower bound rule for `optPartitionedQuantileLoss`. -/
theorem le_optPartitionedQuantileLoss {N : ℕ} {p : Ξ → A → S → ℝ} {Z : S → ℝ}
    {sel : (Ξ → A → ℝ) → Ξ → A} {states : Fin N → Ξ} {obs : Fin N → A}
    {part : Ξ → ι} {c : ℝ}
    (hc : ∀ τVec : ι → ℝ, (∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1) →
      c ≤ partitionedQuantileLoss p Z sel states obs part τVec) :
    c ≤ optPartitionedQuantileLoss p Z sel states obs part := by
  obtain ⟨τ₀, hτ₀⟩ := feasible_tauVec_nonempty ι
  refine le_csInf ⟨_, ⟨τ₀, hτ₀, rfl⟩⟩ ?_
  rintro _ ⟨τVec, hτ, rfl⟩
  exact hc τVec hτ

/-- `optPartitionedQuantileLoss` is nonnegative. -/
theorem optPartitionedQuantileLoss_nonneg {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    0 ≤ optPartitionedQuantileLoss p Z sel states obs part :=
  le_optPartitionedQuantileLoss fun _ _ ↦ avgHammingLoss_nonneg _ _

/-- `optPartitionedQuantileLoss` is at most `1`. -/
theorem optPartitionedQuantileLoss_le_one {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    optPartitionedQuantileLoss p Z sel states obs part ≤ 1 :=
  (optPartitionedQuantileLoss_le p Z sel states obs part (fun _ ↦ ⟨zero_lt_one, le_rfl⟩)).trans
    (avgHammingLoss_le_one _ _)

/-- Finiteness of the image of `singleQuantileLoss` over `Set.Ioc 0 1`. -/
theorem finite_image_singleQuantileLoss {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) :
    (singleQuantileLoss p Z sel states obs '' Set.Ioc (0 : ℝ) 1).Finite :=
  (finite_range_avgHammingLoss obs).subset (by rintro _ ⟨τ, _, rfl⟩; exact ⟨_, rfl⟩)

/-- **Attainment of the single-parameter inverse quantile loss minimum on `(0, 1]`**. -/
theorem exists_isMinOn_singleQuantileLoss {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      IsMinOn (singleQuantileLoss p Z sel states obs) (Set.Ioc (0 : ℝ) 1) τ := by
  classical
  have hne : (singleQuantileLoss p Z sel states obs '' Set.Ioc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩
  have hfin := finite_image_singleQuantileLoss p Z sel states obs
  let F := hfin.toFinset
  have hF : F.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨τ, hτ, hEq⟩ := hfin.mem_toFinset.mp (Finset.min'_mem F hF)
  refine ⟨τ, hτ, fun τ' hτ' ↦ ?_⟩
  rw [hEq]
  exact Finset.min'_le F _ (hfin.mem_toFinset.mpr ⟨τ', hτ', rfl⟩)

/-- Finiteness of the image of `partitionedQuantileLoss` over cellwise `(0, 1]` parameters. -/
theorem finite_image_partitionedQuantileLoss {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    (partitionedQuantileLoss p Z sel states obs part ''
      {τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1}).Finite :=
  (finite_range_avgHammingLoss obs).subset (by rintro _ ⟨τVec, _, rfl⟩; exact ⟨_, rfl⟩)

/-- **Attainment of the partitioned inverse quantile loss minimum on cellwise `(0, 1]`**. -/
theorem exists_isMinOn_partitionedQuantileLoss {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ)
    (sel : (Ξ → A → ℝ) → Ξ → A) (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    ∃ τVec ∈ {τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1},
      IsMinOn (partitionedQuantileLoss p Z sel states obs part)
        {τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1} τVec := by
  classical
  have hne : (partitionedQuantileLoss p Z sel states obs part ''
      {τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1}).Nonempty := by
    obtain ⟨τ₀, hτ₀⟩ := feasible_tauVec_nonempty ι
    exact ⟨_, ⟨τ₀, hτ₀, rfl⟩⟩
  have hfin := finite_image_partitionedQuantileLoss p Z sel states obs part
  let F := hfin.toFinset
  have hF : F.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨τVec, hτ, hEq⟩ := hfin.mem_toFinset.mp (Finset.min'_mem F hF)
  refine ⟨τVec, hτ, fun τVec' hτ' ↦ ?_⟩
  rw [hEq]
  exact Finset.min'_le F _ (hfin.mem_toFinset.mpr ⟨τVec', hτ', rfl⟩)

/-- At any minimizing parameter vector `τVec`, `optPartitionedQuantileLoss` equals
`partitionedQuantileLoss ... τVec`. -/
theorem optPartitionedQuantileLoss_eq_of_isMinOn {N : ℕ} {p : Ξ → A → S → ℝ} {Z : S → ℝ}
    {sel : (Ξ → A → ℝ) → Ξ → A} {states : Fin N → Ξ} {obs : Fin N → A}
    {part : Ξ → ι} {τVec : ι → ℝ} (hτ : ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1)
    (hmin : IsMinOn (partitionedQuantileLoss p Z sel states obs part)
      {τVec : ι → ℝ | ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1} τVec) :
    optPartitionedQuantileLoss p Z sel states obs part =
      partitionedQuantileLoss p Z sel states obs part τVec :=
  le_antisymm (optPartitionedQuantileLoss_le p Z sel states obs part hτ)
    (le_optPartitionedQuantileLoss fun _ hτ' ↦ hmin hτ')

/-- **Refinement monotonicity**: if `part₂ : Ξ → ι₂` refines `part₁ : Ξ → ι₁`, then the optimal
partitioned loss under `part₂` is at most that under `part₁`. -/
theorem optPartitionedQuantileLoss_le_of_refines {ι₁ ι₂ : Type*} {N : ℕ}
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part₁ : Ξ → ι₁) (part₂ : Ξ → ι₂)
    (href : ∀ σ₁ σ₂ : Ξ, part₂ σ₁ = part₂ σ₂ → part₁ σ₁ = part₁ σ₂) :
    optPartitionedQuantileLoss p Z sel states obs part₂ ≤
      optPartitionedQuantileLoss p Z sel states obs part₁ := by
  classical
  refine le_optPartitionedQuantileLoss fun τVec₁ hτ₁ ↦ ?_
  let τVec₂ : ι₂ → ℝ := fun l₂ ↦
    if h : ∃ σ : Ξ, part₂ σ = l₂ then τVec₁ (part₁ h.choose) else 1
  have hτ₂ : ∀ l₂ : ι₂, τVec₂ l₂ ∈ Set.Ioc (0 : ℝ) 1 := fun l₂ ↦ by
    dsimp only [τVec₂]
    split_ifs with h
    · exact hτ₁ (part₁ h.choose)
    · exact ⟨zero_lt_one, le_rfl⟩
  have hloss : partitionedQuantileLoss p Z sel states obs part₂ τVec₂ =
      partitionedQuantileLoss p Z sel states obs part₁ τVec₁ := by
    refine congrArg (avgHammingLoss obs) (funext fun j ↦ ?_)
    have hcell : τVec₂ (part₂ (states j)) = τVec₁ (part₁ (states j)) := by
      dsimp only [τVec₂]
      split_ifs with h
      · rw [href h.choose (states j) h.choose_spec]
      · exact False.elim (h ⟨states j, rfl⟩)
    rw [hcell]
  exact (optPartitionedQuantileLoss_le p Z sel states obs part₂ hτ₂).trans_eq hloss

/-- **Singleton partition universal lower bound**: the singleton partition `(id : Ξ → Ξ)`
achieves optimal loss at most that of every partition `part : Ξ → ι`. -/
theorem optPartitionedQuantileLoss_id_le {N : ℕ}
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    optPartitionedQuantileLoss p Z sel states obs (id : Ξ → Ξ) ≤
      optPartitionedQuantileLoss p Z sel states obs part :=
  optPartitionedQuantileLoss_le_of_refines p Z sel states obs part id fun _ _ h ↦ congrArg part h

/-- Any partition `part : Ξ → ι` improves on (or matches) the single-parameter loss at every
`τ ∈ (0, 1]`. -/
theorem optPartitionedQuantileLoss_le_singleQuantileLoss {N : ℕ}
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    optPartitionedQuantileLoss p Z sel states obs part ≤
      singleQuantileLoss p Z sel states obs τ := by
  have hle := optPartitionedQuantileLoss_le p Z sel states obs part fun _ ↦ hτ
  rw [partitionedQuantileLoss_apply] at hle
  rw [singleQuantileLoss_apply]
  exact hle

end PartitionLosses

section ModalLowerBound

/-- Number of samples `j : Fin N` where `states j = σ` and `obs j = a`. -/
noncomputable def actionCount {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A)
    (σ : Ξ) (a : A) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin N ↦ states j = σ ∧ obs j = a).card

/-- Unfolding formula for `PaperLib.Optimization.actionCount`. -/
lemma actionCount_def {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A) (σ : Ξ) (a : A) :
    actionCount states obs σ a = (by
      classical exact (Finset.univ.filter fun j : Fin N ↦ states j = σ ∧ obs j = a).card) := by
  rfl

/-- Number of samples `j : Fin N` where `states j = σ`. -/
noncomputable def stateCount {N : ℕ} (states : Fin N → Ξ) (σ : Ξ) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin N ↦ states j = σ).card

/-- Unfolding formula for `PaperLib.Optimization.stateCount`. -/
lemma stateCount_def {N : ℕ} (states : Fin N → Ξ) (σ : Ξ) :
    stateCount states σ = (by
      classical exact (Finset.univ.filter fun j : Fin N ↦ states j = σ).card) := by rfl

/-- Finite set of states visited in the sample sequence `states : Fin N → Ξ`. -/
noncomputable def visitedStates {N : ℕ} (states : Fin N → Ξ) : Finset Ξ := by
  classical exact Finset.univ.image states

/-- Unfolding formula for `PaperLib.Optimization.visitedStates`. -/
lemma visitedStates_def {N : ℕ} (states : Fin N → Ξ) :
    visitedStates states = (by classical exact Finset.univ.image states) := by rfl

/-- Membership characterization for `PaperLib.Optimization.visitedStates`. -/
@[grind =]
lemma mem_visitedStates_iff {N : ℕ} {states : Fin N → Ξ} {σ : Ξ} :
    σ ∈ visitedStates states ↔ ∃ j : Fin N, states j = σ := by
  classical simp [visitedStates_def]

/-- Maximum observed count of any action at state `σ : Ξ` across the sample `(states, obs)`. -/
noncomputable def maxActionCount {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A) (σ : Ξ) : ℕ := by
  classical exact (Finset.univ.image obs).sup (actionCount states obs σ)

/-- Unfolding formula for `PaperLib.Optimization.maxActionCount`. -/
lemma maxActionCount_def {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A) (σ : Ξ) :
    maxActionCount states obs σ = (by
      classical exact (Finset.univ.image obs).sup (actionCount states obs σ)) := by rfl

/-- Every action count is bounded above by the state count. -/
theorem actionCount_le_stateCount {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A)
    (σ : Ξ) (a : A) : actionCount states obs σ a ≤ stateCount states σ := by
  classical
  rw [actionCount_def, stateCount_def]
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩

/-- Every action count is bounded above by `maxActionCount`. -/
theorem actionCount_le_maxActionCount {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A)
    (σ : Ξ) (a : A) : actionCount states obs σ a ≤ maxActionCount states obs σ := by
  classical
  by_cases ha : a ∈ Finset.univ.image obs
  · exact Finset.le_sup (f := actionCount states obs σ) ha
  · have hzero : actionCount states obs σ a = 0 := by
      rw [actionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hja
      exact ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hja.2⟩)
    exact hzero ▸ Nat.zero_le _

/-- `maxActionCount` is bounded above by `stateCount`. -/
theorem maxActionCount_le_stateCount {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A)
    (σ : Ξ) : maxActionCount states obs σ ≤ stateCount states σ := by
  classical
  rw [maxActionCount_def]
  exact Finset.sup_le fun a _ ↦ actionCount_le_stateCount states obs σ a

/-- **Modal-action empirical lower bound**: the minimum average Hamming loss achievable by any
deterministic state-dependent policy `Ξ → A` on `(states, obs)`. -/
noncomputable def modalLowerBound {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A) : ℝ :=
  ((∑ σ ∈ visitedStates states,
    (stateCount states σ - maxActionCount states obs σ) : ℕ) : ℝ) / N

/-- Unfolding formula for `PaperLib.Optimization.modalLowerBound`. -/
lemma modalLowerBound_def {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A) :
    modalLowerBound states obs =
      ((∑ σ ∈ visitedStates states,
        (stateCount states σ - maxActionCount states obs σ) : ℕ) : ℝ) / N := by rfl

/-- Over finite state and action types, `modalLowerBound` sums `(stateCount - sup actionCount)`
over all `σ : Ξ`. -/
theorem modalLowerBound_eq_sum_fintype [Fintype Ξ] [Fintype A] {N : ℕ}
    (states : Fin N → Ξ) (obs : Fin N → A) :
    modalLowerBound states obs =
      ((∑ σ : Ξ, (stateCount states σ - Finset.univ.sup (actionCount states obs σ)) : ℕ) : ℝ) /
        N := by
  classical
  have hsup : ∀ σ : Ξ,
      maxActionCount states obs σ = Finset.univ.sup (actionCount states obs σ) := fun σ ↦ by
    refine le_antisymm ?_ ?_
    · rw [maxActionCount_def]
      exact Finset.sup_le fun a _ ↦ Finset.le_sup (Finset.mem_univ a)
    · exact Finset.sup_le fun a _ ↦ actionCount_le_maxActionCount states obs σ a
  have hsub :
      (∑ σ ∈ visitedStates states, (stateCount states σ - maxActionCount states obs σ)) =
        ∑ σ : Ξ, (stateCount states σ - Finset.univ.sup (actionCount states obs σ)) := by
    simp_rw [hsup]
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
    have hzero : stateCount states σ = 0 := by
      rw [stateCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      exact hσ (mem_visitedStates_iff.mpr ⟨j, hj⟩)
    simp [hzero]
  rw [modalLowerBound_def, hsub]

/-- Fiberwise Hamming-loss decomposition for an arbitrary deterministic policy `π : Ξ → A`. -/
theorem avgHammingLoss_policy_eq_sum_sub {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A)
    (π : Ξ → A) :
    avgHammingLoss obs (fun j ↦ π (states j)) =
      ((∑ σ ∈ visitedStates states,
        (stateCount states σ - actionCount states obs σ (π σ)) : ℕ) : ℝ) / N := by
  classical
  rw [avgHammingLoss_def]
  congr 1
  norm_cast
  let E := Finset.univ.filter fun j : Fin N ↦ obs j ≠ π (states j)
  have hfib : E.card = ∑ σ ∈ visitedStates states, (E.filter fun j ↦ states j = σ).card :=
    Finset.card_eq_sum_card_fiberwise fun j _ ↦ mem_visitedStates_iff.mpr ⟨j, rfl⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let Sσ := Finset.univ.filter fun j : Fin N ↦ states j = σ
  let Aσ := Finset.univ.filter fun j : Fin N ↦ states j = σ ∧ obs j = π σ
  let Bσ := E.filter fun j ↦ states j = σ
  have hdisj : Disjoint Aσ Bσ := by
    refine Finset.disjoint_left.mpr fun j hjA hjB ↦ ?_
    have heq := (Finset.mem_filter.mp hjA).2
    have hne := Finset.mem_filter.mp hjB
    exact (Finset.mem_filter.mp hne.1).2 (heq.2.trans (congrArg π hne.2).symm)
  have hunion : Aσ ∪ Bσ = Sσ := by
    ext j
    simp only [Aσ, Bσ, E, Sσ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> assumption
    · intro h
      by_cases heq : obs j = π σ
      · exact Or.inl ⟨h, heq⟩
      · exact Or.inr ⟨h ▸ heq, h⟩
  have hsum : Aσ.card + Bσ.card = Sσ.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact Nat.eq_sub_of_add_eq' hsum

/-- Any deterministic policy incurs average Hamming loss at least `modalLowerBound states obs`. -/
theorem modalLowerBound_le_avgHammingLoss_policy {N : ℕ} (states : Fin N → Ξ) (obs : Fin N → A)
    (π : Ξ → A) :
    modalLowerBound states obs ≤ avgHammingLoss obs (fun j ↦ π (states j)) := by
  rw [modalLowerBound_def, avgHammingLoss_policy_eq_sum_sub]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  norm_cast
  exact Finset.sum_le_sum fun σ _ ↦
    Nat.sub_le_sub_left (actionCount_le_maxActionCount states obs σ (π σ)) (stateCount states σ)

/-- **Modal-action data lower bound** for every partition `part` and parameter vector `τVec`. -/
theorem modalLowerBound_le_partitionedQuantileLoss [Fintype S] {N : ℕ}
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) (τVec : ι → ℝ) :
    modalLowerBound states obs ≤ partitionedQuantileLoss p Z sel states obs part τVec :=
  modalLowerBound_le_avgHammingLoss_policy states obs
    fun σ ↦ sel (quantileObj p Z (τVec (part σ))) σ

/-- **Modal-action data lower bound** for the optimal partitioned inverse quantile loss. -/
theorem modalLowerBound_le_optPartitionedQuantileLoss [Fintype S] {N : ℕ}
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι) :
    modalLowerBound states obs ≤ optPartitionedQuantileLoss p Z sel states obs part :=
  le_optPartitionedQuantileLoss fun τVec _ ↦
    modalLowerBound_le_partitionedQuantileLoss p Z sel states obs part τVec

/-- **Uniform realizability exactness**: if each nonempty cell `l ∈ Set.range part` admits a shared
action `a_l` and parameter `τ_l ∈ (0, 1]` such that for every state `σ` in cell `l`, `a_l`
maximizes `actionCount states obs σ` and `sel (quantileObj p Z τ_l) σ = a_l`, then
`optPartitionedQuantileLoss ... part` attains `modalLowerBound states obs`. -/
theorem optPartitionedQuantileLoss_eq_modalLowerBound_of_uniformRealizable [Fintype S] {N : ℕ}
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι)
    (hreal : ∀ l ∈ Set.range part, ∃ a : A, ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ σ : Ξ, part σ = l →
        (∀ b : A, actionCount states obs σ b ≤ actionCount states obs σ a) ∧
          sel (quantileObj p Z τ) σ = a) :
    optPartitionedQuantileLoss p Z sel states obs part = modalLowerBound states obs := by
  classical
  let τVec : ι → ℝ := fun l ↦
    if h : l ∈ Set.range part then (hreal l h).choose_spec.choose else 1
  have hτ : ∀ l : ι, τVec l ∈ Set.Ioc (0 : ℝ) 1 := fun l ↦ by
    dsimp only [τVec]
    split_ifs with h
    · exact (hreal l h).choose_spec.choose_spec.1
    · exact ⟨zero_lt_one, le_rfl⟩
  have hmatch : ∀ σ : Ξ,
      actionCount states obs σ (sel (quantileObj p Z (τVec (part σ))) σ) =
        maxActionCount states obs σ := fun σ ↦ by
    have hmem : part σ ∈ Set.range part := ⟨σ, rfl⟩
    let a := (hreal (part σ) hmem).choose
    have hspec := (hreal (part σ) hmem).choose_spec.choose_spec.2 σ rfl
    have hτ_eq : τVec (part σ) = (hreal (part σ) hmem).choose_spec.choose := by
      dsimp only [τVec]
      split_ifs
      rfl
    rw [hτ_eq, hspec.2]
    refine le_antisymm (actionCount_le_maxActionCount states obs σ a) ?_
    rw [maxActionCount_def]
    exact Finset.sup_le fun b _ ↦ hspec.1 b
  have hloss : partitionedQuantileLoss p Z sel states obs part τVec =
      modalLowerBound states obs := by
    let π : Ξ → A := fun σ ↦ sel (quantileObj p Z (τVec (part σ))) σ
    rw [partitionedQuantileLoss_apply]
    change avgHammingLoss obs (fun j ↦ π (states j)) = modalLowerBound states obs
    rw [avgHammingLoss_policy_eq_sum_sub states obs π, modalLowerBound_def]
    congr 2
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [hmatch σ]
  exact le_antisymm
    ((optPartitionedQuantileLoss_le p Z sel states obs part hτ).trans_eq hloss)
    (modalLowerBound_le_optPartitionedQuantileLoss p Z sel states obs part)

/-- Under uniform realizability of `part₁`, every finer partition `part₂` (including `id`)
attains the exact same optimal loss `modalLowerBound states obs`. -/
theorem optPartitionedQuantileLoss_eq_of_refines_of_uniformRealizable [Fintype S] {ι₁ ι₂ : Type*}
    {N : ℕ} (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part₁ : Ξ → ι₁) (part₂ : Ξ → ι₂)
    (href : ∀ σ₁ σ₂ : Ξ, part₂ σ₁ = part₂ σ₂ → part₁ σ₁ = part₁ σ₂)
    (hreal : ∀ l ∈ Set.range part₁, ∃ a : A, ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ σ : Ξ, part₁ σ = l →
        (∀ b : A, actionCount states obs σ b ≤ actionCount states obs σ a) ∧
          sel (quantileObj p Z τ) σ = a) :
    optPartitionedQuantileLoss p Z sel states obs part₂ =
      optPartitionedQuantileLoss p Z sel states obs part₁ := by
  have h₁ := optPartitionedQuantileLoss_eq_modalLowerBound_of_uniformRealizable
    p Z sel states obs part₁ hreal
  refine le_antisymm ?_ ?_
  · exact optPartitionedQuantileLoss_le_of_refines p Z sel states obs part₁ part₂ href
  · rw [h₁]
    exact modalLowerBound_le_optPartitionedQuantileLoss p Z sel states obs part₂

/-- Under uniform realizability of `part`, the singleton partition `(id : Ξ → Ξ)` matches
`optPartitionedQuantileLoss ... part` and `modalLowerBound states obs`. -/
theorem optPartitionedQuantileLoss_id_eq_of_uniformRealizable [Fintype S] {N : ℕ}
    (p : Ξ → A → S → ℝ) (Z : S → ℝ) (sel : (Ξ → A → ℝ) → Ξ → A)
    (states : Fin N → Ξ) (obs : Fin N → A) (part : Ξ → ι)
    (hreal : ∀ l ∈ Set.range part, ∃ a : A, ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ σ : Ξ, part σ = l →
        (∀ b : A, actionCount states obs σ b ≤ actionCount states obs σ a) ∧
          sel (quantileObj p Z τ) σ = a) :
    optPartitionedQuantileLoss p Z sel states obs (id : Ξ → Ξ) =
      optPartitionedQuantileLoss p Z sel states obs part :=
  optPartitionedQuantileLoss_eq_of_refines_of_uniformRealizable
    p Z sel states obs part id (fun _ _ h ↦ congrArg part h) hreal

end ModalLowerBound

end InverseQuantileOptimization

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

private def sharpZ (s : Fin 3) : ℝ := (s : ℝ)

private def sharpStates (j : Fin 3) : Fin 3 := j

private def sharpObs (j : Fin 3) : Fin 3 := if j = 2 then 2 else 0

private def sharpPart (σ : Fin 3) : Fin 2 := if σ = 2 then 1 else 0

private noncomputable def sharpP (σ a : Fin 3) : Fin 3 → ℝ :=
  if σ = 0 then
    if a = 0 then (fun s ↦ if s = 1 then 1 else 0)
    else if a = 1 then (fun s ↦ if s = 0 then 1 / 2 else if s = 2 then 1 / 2 else 0)
    else (fun s ↦ if s = 0 then 1 else 0)
  else if σ = 1 then
    if a = 0 then (fun s ↦ if s = 0 then 1 / 2 else if s = 2 then 1 / 2 else 0)
    else if a = 1 then (fun s ↦ if s = 1 then 1 else 0)
    else (fun s ↦ if s = 0 then 1 else 0)
  else
    if a = 2 then (fun s ↦ if s = 2 then 1 else 0)
    else (fun s ↦ if s = 0 then 1 else 0)

private def posP (σ a s : Fin 3) : ℝ :=
  if a = sharpObs σ then (if s = 2 then 1 else 0) else (if s = 0 then 1 else 0)

private lemma isProbDist_dirac_fin3 (k : Fin 3) :
    ProbabilityTheory.IsProbDist (fun s : Fin 3 ↦ if s = k then (1 : ℝ) else 0) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun s ↦ by split_ifs <;> norm_num, ?_⟩
  rw [Fin.sum_univ_three]
  fin_cases k <;> norm_num

private lemma isProbDist_half02_fin3 :
    ProbabilityTheory.IsProbDist
      (fun s : Fin 3 ↦ if s = 0 then (1 / 2 : ℝ) else if s = 2 then 1 / 2 else 0) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun s ↦ by split_ifs <;> norm_num, ?_⟩
  rw [Fin.sum_univ_three]
  norm_num

private lemma sharpP_isProbDist (σ a : Fin 3) : ProbabilityTheory.IsProbDist (sharpP σ a) := by
  dsimp only [sharpP]
  split_ifs
  · exact isProbDist_dirac_fin3 1
  · exact isProbDist_half02_fin3
  · exact isProbDist_dirac_fin3 0
  · exact isProbDist_half02_fin3
  · exact isProbDist_dirac_fin3 1
  · exact isProbDist_dirac_fin3 0
  · exact isProbDist_dirac_fin3 2
  · exact isProbDist_dirac_fin3 0

private lemma posP_isProbDist (σ a : Fin 3) : ProbabilityTheory.IsProbDist (posP σ a) := by
  by_cases h : a = sharpObs σ
  · have heq : posP σ a = fun s : Fin 3 ↦ if s = 2 then (1 : ℝ) else 0 := by
      ext s; simp [posP, h]
    exact heq ▸ isProbDist_dirac_fin3 2
  · have heq : posP σ a = fun s : Fin 3 ↦ if s = 0 then (1 : ℝ) else 0 := by
      ext s; simp [posP, h]
    exact heq ▸ isProbDist_dirac_fin3 0

private lemma finVaR_dirac_sharpZ (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    ProbabilityTheory.finVaR (fun s : Fin 3 ↦ if s = k then (1 : ℝ) else 0) τ sharpZ =
      (k : ℝ) := by
  have hcdf : ∀ η : ℝ,
      ProbabilityTheory.finCdf (fun s : Fin 3 ↦ if s = k then (1 : ℝ) else 0) sharpZ η =
        if (k : ℝ) ≤ η then 1 else 0 := fun η ↦ by
    rw [ProbabilityTheory.finCdf_apply, Finset.sum_eq_single k]
    · by_cases hle : (k : ℝ) ≤ η <;> simp [sharpZ, hle]
    · intro s _ hs
      by_cases hle : sharpZ s ≤ η <;> simp [hle, hs]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hset :
      {η : ℝ | τ ≤ ProbabilityTheory.finCdf
          (fun s : Fin 3 ↦ if s = k then (1 : ℝ) else 0) sharpZ η} =
        Set.Ici (k : ℝ) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, hcdf η]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ hτ.2⟩
    · exact ⟨fun hτ1 ↦ by linarith [hτ.1], fun hle ↦ False.elim (h hle)⟩
  rw [ProbabilityTheory.finVaR_def, hset, csInf_Ici]

private lemma finCdf_half02_sharpZ (η : ℝ) :
    ProbabilityTheory.finCdf
        (fun s : Fin 3 ↦ if s = 0 then (1 / 2 : ℝ) else if s = 2 then 1 / 2 else 0)
        sharpZ η =
      (if (0 : ℝ) ≤ η then 1 / 2 else 0) + (if (2 : ℝ) ≤ η then 1 / 2 else 0) := by
  rw [ProbabilityTheory.finCdf_apply, Fin.sum_univ_three]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp [sharpZ, h10, h12, h20, Set.indicator_apply]

private lemma finVaR_half02_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    ProbabilityTheory.finVaR
        (fun s : Fin 3 ↦ if s = 0 then (1 / 2 : ℝ) else if s = 2 then 1 / 2 else 0)
        τ sharpZ = 0 := by
  have hset :
      {η : ℝ | τ ≤ ProbabilityTheory.finCdf
          (fun s : Fin 3 ↦ if s = 0 then (1 / 2 : ℝ) else if s = 2 then 1 / 2 else 0)
          sharpZ η} =
        Set.Ici (0 : ℝ) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, finCdf_half02_sharpZ η]
    by_cases hle0 : (0 : ℝ) ≤ η <;> by_cases hle2 : (2 : ℝ) ≤ η <;>
      simp [hle0, hle2] <;> linarith
  rw [ProbabilityTheory.finVaR_def, hset, csInf_Ici]

private lemma finVaR_half02_gt {τ : ℝ} (hτ0 : 1 / 2 < τ) (hτ1 : τ ≤ 1) :
    ProbabilityTheory.finVaR
        (fun s : Fin 3 ↦ if s = 0 then (1 / 2 : ℝ) else if s = 2 then 1 / 2 else 0)
        τ sharpZ = 2 := by
  have hset :
      {η : ℝ | τ ≤ ProbabilityTheory.finCdf
          (fun s : Fin 3 ↦ if s = 0 then (1 / 2 : ℝ) else if s = 2 then 1 / 2 else 0)
          sharpZ η} =
        Set.Ici (2 : ℝ) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, finCdf_half02_sharpZ η]
    by_cases hle0 : (0 : ℝ) ≤ η <;> by_cases hle2 : (2 : ℝ) ≤ η <;>
      simp [hle0, hle2] <;> linarith
  rw [ProbabilityTheory.finVaR_def, hset, csInf_Ici]

private lemma canonicalArgmaxSelector_eq_of_strictMax {Ξ A : Type*} [Fintype A] [Nonempty A]
    [LinearOrder A] (f : Ξ → A → ℝ) (σ : Ξ) (a : A)
    (hstrict : ∀ b : A, b ≠ a → f σ b < f σ a) :
    canonicalArgmaxSelector f σ = a := by
  by_contra hne
  have hle := isArgmaxSelector_canonicalArgmaxSelector f σ a
  exact (hstrict (canonicalArgmaxSelector f σ) hne).not_ge hle

private lemma sharpP_00 : sharpP 0 0 = fun s ↦ if s = 1 then 1 else 0 := by simp [sharpP]

private lemma sharpP_01 :
    sharpP 0 1 = fun s ↦ if s = 0 then 1 / 2 else if s = 2 then 1 / 2 else 0 := by
  simp [sharpP, (by decide : (1 : Fin 3) ≠ 0)]

private lemma sharpP_02 : sharpP 0 2 = fun s ↦ if s = 0 then 1 else 0 := by
  simp [sharpP, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]

private lemma sharpP_10 :
    sharpP 1 0 = fun s ↦ if s = 0 then 1 / 2 else if s = 2 then 1 / 2 else 0 := by
  simp [sharpP, (by decide : (1 : Fin 3) ≠ 0)]

private lemma sharpP_11 : sharpP 1 1 = fun s ↦ if s = 1 then 1 else 0 := by
  simp [sharpP, (by decide : (1 : Fin 3) ≠ 0)]

private lemma sharpP_12 : sharpP 1 2 = fun s ↦ if s = 0 then 1 else 0 := by
  simp [sharpP, (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (2 : Fin 3) ≠ 1)]

private lemma sharpP_20 : sharpP 2 0 = fun s ↦ if s = 0 then 1 else 0 := by
  simp [sharpP, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    (by decide : (0 : Fin 3) ≠ 2)]

private lemma sharpP_21 : sharpP 2 1 = fun s ↦ if s = 0 then 1 else 0 := by
  simp [sharpP, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    (by decide : (1 : Fin 3) ≠ 2)]

private lemma sharpP_22 : sharpP 2 2 = fun s ↦ if s = 2 then 1 else 0 := by
  simp [sharpP, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]

private lemma sharp_sel_zero_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    canonicalArgmaxSelector (quantileObj sharpP sharpZ τ) 0 = 0 := by
  refine canonicalArgmaxSelector_eq_of_strictMax _ 0 0 fun b hb ↦ ?_
  have hτ : τ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hτ0, by linarith⟩
  simp only [quantileObj_apply]
  fin_cases b
  · exact False.elim (hb rfl)
  · dsimp; rw [sharpP_01, sharpP_00, finVaR_half02_le hτ0 hτ1, finVaR_dirac_sharpZ 1 hτ]; norm_num
  · dsimp; rw [sharpP_02, sharpP_00, finVaR_dirac_sharpZ 0 hτ, finVaR_dirac_sharpZ 1 hτ]; norm_num

private lemma sharp_sel_zero_gt {τ : ℝ} (hτ0 : 1 / 2 < τ) (hτ1 : τ ≤ 1) :
    canonicalArgmaxSelector (quantileObj sharpP sharpZ τ) 0 = 1 := by
  refine canonicalArgmaxSelector_eq_of_strictMax _ 0 1 fun b hb ↦ ?_
  have hτ : τ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, hτ1⟩
  simp only [quantileObj_apply]
  fin_cases b
  · dsimp; rw [sharpP_00, sharpP_01, finVaR_dirac_sharpZ 1 hτ, finVaR_half02_gt hτ0 hτ1]; norm_num
  · exact False.elim (hb rfl)
  · dsimp; rw [sharpP_02, sharpP_01, finVaR_dirac_sharpZ 0 hτ, finVaR_half02_gt hτ0 hτ1]; norm_num

private lemma sharp_sel_one_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    canonicalArgmaxSelector (quantileObj sharpP sharpZ τ) 1 = 1 := by
  refine canonicalArgmaxSelector_eq_of_strictMax _ 1 1 fun b hb ↦ ?_
  have hτ : τ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hτ0, by linarith⟩
  simp only [quantileObj_apply]
  fin_cases b
  · dsimp; rw [sharpP_10, sharpP_11, finVaR_half02_le hτ0 hτ1, finVaR_dirac_sharpZ 1 hτ]; norm_num
  · exact False.elim (hb rfl)
  · dsimp; rw [sharpP_12, sharpP_11, finVaR_dirac_sharpZ 0 hτ, finVaR_dirac_sharpZ 1 hτ]; norm_num

private lemma sharp_sel_one_gt {τ : ℝ} (hτ0 : 1 / 2 < τ) (hτ1 : τ ≤ 1) :
    canonicalArgmaxSelector (quantileObj sharpP sharpZ τ) 1 = 0 := by
  refine canonicalArgmaxSelector_eq_of_strictMax _ 1 0 fun b hb ↦ ?_
  have hτ : τ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, hτ1⟩
  simp only [quantileObj_apply]
  fin_cases b
  · exact False.elim (hb rfl)
  · dsimp; rw [sharpP_11, sharpP_10, finVaR_dirac_sharpZ 1 hτ, finVaR_half02_gt hτ0 hτ1]; norm_num
  · dsimp; rw [sharpP_12, sharpP_10, finVaR_dirac_sharpZ 0 hτ, finVaR_half02_gt hτ0 hτ1]; norm_num

private lemma sharp_sel_two {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    canonicalArgmaxSelector (quantileObj sharpP sharpZ τ) 2 = 2 := by
  refine canonicalArgmaxSelector_eq_of_strictMax _ 2 2 fun b hb ↦ ?_
  simp only [quantileObj_apply]
  fin_cases b
  · dsimp; rw [sharpP_20, sharpP_22, finVaR_dirac_sharpZ 0 hτ, finVaR_dirac_sharpZ 2 hτ]; norm_num
  · dsimp; rw [sharpP_21, sharpP_22, finVaR_dirac_sharpZ 0 hτ, finVaR_dirac_sharpZ 2 hτ]; norm_num
  · exact False.elim (hb rfl)

private lemma actionCount_sharp_eval (σ a : Fin 3) :
    actionCount sharpStates sharpObs σ a =
      if a = sharpObs σ then 1 else 0 := by
  classical
  rw [actionCount_def, Finset.card_filter, Fin.sum_univ_three]
  fin_cases σ <;> fin_cases a <;> simp [sharpStates, sharpObs]

private lemma actionCount_sharp_0 (b : Fin 3) (hb : b ≠ 0) :
    actionCount sharpStates sharpObs 0 b < actionCount sharpStates sharpObs 0 0 := by
  rw [actionCount_sharp_eval, actionCount_sharp_eval]
  simp [sharpObs, hb]

private lemma actionCount_sharp_1 (b : Fin 3) (hb : b ≠ 0) :
    actionCount sharpStates sharpObs 1 b < actionCount sharpStates sharpObs 1 0 := by
  rw [actionCount_sharp_eval, actionCount_sharp_eval]
  simp [sharpObs, hb]

private lemma actionCount_sharp_2 (b : Fin 3) (hb : b ≠ 2) :
    actionCount sharpStates sharpObs 2 b < actionCount sharpStates sharpObs 2 2 := by
  rw [actionCount_sharp_eval, actionCount_sharp_eval]
  simp [sharpObs, hb]

private lemma one_third_le_avgHammingLoss {A : Type*} (obs pred : Fin 3 → A) (j : Fin 3)
    (hj : obs j ≠ pred j) : (1 / 3 : ℝ) ≤ avgHammingLoss obs pred := by
  classical
  rw [avgHammingLoss_def]
  have hcard : 1 ≤ (Finset.univ.filter fun i : Fin 3 ↦ obs i ≠ pred i).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hcard_r : (1 : ℝ) ≤ ((Finset.univ.filter fun i : Fin 3 ↦ obs i ≠ pred i).card : ℝ) := by
    exact_mod_cast hcard
  calc (1 / 3 : ℝ) = (1 : ℝ) / (3 : ℕ) := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right hcard_r (by norm_num)

/-- **Positive non-vacuity witness on `Fin 3`**: there exist a Markov kernel, payoff function,
sample dataset, and nontrivial two-cell partition satisfying `IsProbDist` and uniform
`τ`-realizability, so `optPartitionedQuantileLoss ... part = optPartitionedQuantileLoss ... id =
modalLowerBound = 0`. -/
private theorem exists_fin3_uniformRealizable_witness :
    ∃ (p : Fin 3 → Fin 3 → Fin 3 → ℝ) (Z : Fin 3 → ℝ)
      (states : Fin 3 → Fin 3) (obs : Fin 3 → Fin 3) (part : Fin 3 → Fin 2),
      (∀ σ a, ProbabilityTheory.IsProbDist (p σ a)) ∧
      part 0 = part 1 ∧ part 0 ≠ part 2 ∧
      modalLowerBound states obs = 0 ∧
      optPartitionedQuantileLoss p Z canonicalArgmaxSelector states obs part = 0 ∧
      optPartitionedQuantileLoss p Z canonicalArgmaxSelector states obs id = 0 := by
  refine ⟨posP, sharpZ, sharpStates, sharpObs, sharpPart, posP_isProbDist, rfl, by decide, ?_⟩
  have hsel : ∀ σ : Fin 3,
      canonicalArgmaxSelector (quantileObj posP sharpZ 1) σ = sharpObs σ := fun σ ↦ by
    refine canonicalArgmaxSelector_eq_of_strictMax _ σ (sharpObs σ) fun b hb ↦ ?_
    have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hpos_b : posP σ b = fun s : Fin 3 ↦ if s = 0 then (1 : ℝ) else 0 := by
      ext s; simp [posP, hb]
    have hpos_opt : posP σ (sharpObs σ) = fun s : Fin 3 ↦ if s = 2 then (1 : ℝ) else 0 := by
      ext s; simp [posP]
    rw [quantileObj_apply, quantileObj_apply, hpos_b, hpos_opt,
      finVaR_dirac_sharpZ 0 h1, finVaR_dirac_sharpZ 2 h1]
    norm_num
  have hreal : ∀ l ∈ Set.range sharpPart, ∃ a : Fin 3, ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ σ : Fin 3, sharpPart σ = l →
        (∀ b : Fin 3, actionCount sharpStates sharpObs σ b ≤
            actionCount sharpStates sharpObs σ a) ∧
          canonicalArgmaxSelector (quantileObj posP sharpZ τ) σ = a := by
    intro l _
    fin_cases l <;> dsimp
    · refine ⟨0, 1, ⟨zero_lt_one, le_rfl⟩, fun σ hσ ↦ ?_⟩
      fin_cases σ <;> dsimp
      · refine ⟨fun b ↦ ?_, hsel 0⟩
        rw [actionCount_sharp_eval, actionCount_sharp_eval]; simp [sharpObs]; split_ifs <;> omega
      · refine ⟨fun b ↦ ?_, hsel 1⟩
        rw [actionCount_sharp_eval, actionCount_sharp_eval]; simp [sharpObs]; split_ifs <;> omega
      · simp [sharpPart] at hσ
    · refine ⟨2, 1, ⟨zero_lt_one, le_rfl⟩, fun σ hσ ↦ ?_⟩
      fin_cases σ <;> dsimp
      · simp [sharpPart] at hσ
      · simp [sharpPart] at hσ
      · refine ⟨fun b ↦ ?_, hsel 2⟩
        rw [actionCount_sharp_eval, actionCount_sharp_eval]; simp [sharpObs]; split_ifs <;> omega
  have heq_part := optPartitionedQuantileLoss_eq_modalLowerBound_of_uniformRealizable
    posP sharpZ canonicalArgmaxSelector sharpStates sharpObs sharpPart hreal
  have heq_id := optPartitionedQuantileLoss_id_eq_of_uniformRealizable
    posP sharpZ canonicalArgmaxSelector sharpStates sharpObs sharpPart hreal
  have hmlb0 : modalLowerBound sharpStates sharpObs = 0 := by
    have hnonneg : 0 ≤ modalLowerBound sharpStates sharpObs := by
      rw [modalLowerBound_def]; positivity
    have hle : modalLowerBound sharpStates sharpObs ≤
        partitionedQuantileLoss posP sharpZ canonicalArgmaxSelector sharpStates sharpObs
          sharpPart (fun _ ↦ 1) :=
      modalLowerBound_le_partitionedQuantileLoss _ _ _ _ _ _ _
    have hzero : partitionedQuantileLoss posP sharpZ canonicalArgmaxSelector sharpStates sharpObs
        sharpPart (fun _ ↦ 1) = 0 := by
      rw [partitionedQuantileLoss_apply, avgHammingLoss_eq_zero_iff (by decide : 0 < 3)]
      ext j
      simp [sharpStates, hsel j]
    linarith
  exact ⟨hmlb0, heq_part.trans hmlb0, heq_id.trans (heq_part.trans hmlb0)⟩

/-- **Sharpness witness on `Fin 3` (`Σ = A = S = Fin 3`)**: states `0, 1` strictly share modal
action `0` and state `2` has strict modal action `2`, yet merging `{0, 1}` into a two-cell
partition `part : Fin 3 → Fin 2` forces a strictly positive optimal loss gap
`optPartitionedQuantileLoss ... id = 0 < 1 / 3 = optPartitionedQuantileLoss ... part`, proving
that uniform `τ`-realizability cannot be dropped even when states in the same cell share the exact
same modal action. -/
theorem exists_fin3_modalPartition_strict_gap :
    ∃ (p : Fin 3 → Fin 3 → Fin 3 → ℝ) (Z : Fin 3 → ℝ)
      (states : Fin 3 → Fin 3) (obs : Fin 3 → Fin 3) (part : Fin 3 → Fin 2),
      (∀ σ a, ProbabilityTheory.IsProbDist (p σ a)) ∧
      (∀ b : Fin 3, b ≠ 0 → actionCount states obs 0 b < actionCount states obs 0 0) ∧
      (∀ b : Fin 3, b ≠ 0 → actionCount states obs 1 b < actionCount states obs 1 0) ∧
      (∀ b : Fin 3, b ≠ 2 → actionCount states obs 2 b < actionCount states obs 2 2) ∧
      part 0 = part 1 ∧ part 0 ≠ part 2 ∧
      modalLowerBound states obs = 0 ∧
      optPartitionedQuantileLoss p Z canonicalArgmaxSelector states obs id = 0 ∧
      optPartitionedQuantileLoss p Z canonicalArgmaxSelector states obs part = 1 / 3 ∧
      optPartitionedQuantileLoss p Z canonicalArgmaxSelector states obs id <
        optPartitionedQuantileLoss p Z canonicalArgmaxSelector states obs part := by
  refine ⟨sharpP, sharpZ, sharpStates, sharpObs, sharpPart, sharpP_isProbDist,
    actionCount_sharp_0, actionCount_sharp_1, actionCount_sharp_2, rfl, by decide, ?_⟩
  let τId : Fin 3 → ℝ := fun σ ↦ if σ = 0 then 1 / 2 else 1
  have hτId : ∀ l : Fin 3, τId l ∈ Set.Ioc (0 : ℝ) 1 := fun l ↦ by
    dsimp only [τId]
    split_ifs <;> norm_num
  have hlossId : partitionedQuantileLoss sharpP sharpZ canonicalArgmaxSelector
      sharpStates sharpObs id τId = 0 := by
    rw [partitionedQuantileLoss_apply, avgHammingLoss_eq_zero_iff (by decide : 0 < 3)]
    funext j
    fin_cases j <;> dsimp
    · have h0 : τId 0 = 1 / 2 := by rfl
      change sharpObs 0 = canonicalArgmaxSelector (quantileObj sharpP sharpZ (τId 0)) 0
      rw [h0, sharp_sel_zero_le (by norm_num) le_rfl]; decide
    · have h1 : τId 1 = 1 := by simp [τId]
      change sharpObs 1 = canonicalArgmaxSelector (quantileObj sharpP sharpZ (τId 1)) 1
      rw [h1, sharp_sel_one_gt (by norm_num) le_rfl]; decide
    · have h2 : τId 2 = 1 := by simp [τId]
      change sharpObs 2 = canonicalArgmaxSelector (quantileObj sharpP sharpZ (τId 2)) 2
      rw [h2, sharp_sel_two ⟨zero_lt_one, le_rfl⟩]; decide
  have hid0 : optPartitionedQuantileLoss sharpP sharpZ canonicalArgmaxSelector
      sharpStates sharpObs id = 0 :=
    le_antisymm
      ((optPartitionedQuantileLoss_le _ _ _ _ _ _ hτId).trans_eq hlossId)
      (optPartitionedQuantileLoss_nonneg _ _ _ _ _ _)
  have hmlb0 : modalLowerBound sharpStates sharpObs = 0 := by
    have hnonneg : 0 ≤ modalLowerBound sharpStates sharpObs := by
      rw [modalLowerBound_def]; positivity
    have hle := modalLowerBound_le_optPartitionedQuantileLoss
      sharpP sharpZ canonicalArgmaxSelector sharpStates sharpObs id
    linarith
  have hpart_le : optPartitionedQuantileLoss sharpP sharpZ canonicalArgmaxSelector
      sharpStates sharpObs sharpPart ≤ 1 / 3 := by
    let τPart : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hτPart : ∀ l : Fin 2, τPart l ∈ Set.Ioc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
    refine (optPartitionedQuantileLoss_le _ _ _ _ _ _ hτPart).trans_eq ?_
    classical
    rw [partitionedQuantileLoss_apply, avgHammingLoss_def, Finset.card_filter, Fin.sum_univ_three]
    have hpred0 : canonicalArgmaxSelector
        (quantileObj sharpP sharpZ (τPart (sharpPart (sharpStates 0)))) (sharpStates 0) = 0 :=
      sharp_sel_zero_le (by norm_num) le_rfl
    have hpred1 : canonicalArgmaxSelector
        (quantileObj sharpP sharpZ (τPart (sharpPart (sharpStates 1)))) (sharpStates 1) = 1 :=
      sharp_sel_one_le (by norm_num) le_rfl
    have hpred2 : canonicalArgmaxSelector
        (quantileObj sharpP sharpZ (τPart (sharpPart (sharpStates 2)))) (sharpStates 2) = 2 :=
      sharp_sel_two ⟨by norm_num, by norm_num⟩
    simp only [hpred0, hpred1, hpred2, sharpObs]
    norm_num
  have hpart_ge : 1 / 3 ≤ optPartitionedQuantileLoss sharpP sharpZ canonicalArgmaxSelector
      sharpStates sharpObs sharpPart := by
    refine le_optPartitionedQuantileLoss fun τVec hτ ↦ ?_
    rw [partitionedQuantileLoss_apply]
    have h0 : τVec 0 ∈ Set.Ioc (0 : ℝ) 1 := hτ 0
    rcases le_or_gt (τVec 0) (1 / 2) with hle | hgt
    · refine one_third_le_avgHammingLoss sharpObs _ 1 ?_
      have h1 : canonicalArgmaxSelector
          (quantileObj sharpP sharpZ (τVec (sharpPart (sharpStates 1)))) (sharpStates 1) = 1 := by
        change canonicalArgmaxSelector (quantileObj sharpP sharpZ (τVec 0)) 1 = 1
        exact sharp_sel_one_le h0.1 hle
      rw [h1]
      simp [sharpObs]
    · refine one_third_le_avgHammingLoss sharpObs _ 0 ?_
      have h0s : canonicalArgmaxSelector
          (quantileObj sharpP sharpZ (τVec (sharpPart (sharpStates 0)))) (sharpStates 0) = 1 := by
        change canonicalArgmaxSelector (quantileObj sharpP sharpZ (τVec 0)) 0 = 1
        exact sharp_sel_zero_gt hgt h0.2
      rw [h0s]
      simp [sharpObs]
  have hpart_eq : optPartitionedQuantileLoss sharpP sharpZ canonicalArgmaxSelector
      sharpStates sharpObs sharpPart = 1 / 3 := le_antisymm hpart_le hpart_ge
  exact ⟨hmlb0, hid0, hpart_eq, by linarith⟩

end Witnesses

end PaperLib.Optimization
