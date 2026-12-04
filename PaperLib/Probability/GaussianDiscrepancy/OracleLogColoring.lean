module

public import PaperLib.Probability.GaussianDiscrepancy.QuantizedBoost

/-!
# Multi-Round Seed Tape, Adaptive Subspace Round Engine, and $O(\log n)$-Blowup Coloring

Building on `PaperLib.Probability.GaussianDiscrepancy.QuantizedBoost`, this module formalizes
the multi-round product-Gaussian seed space, discrete Markov union bound, and polynomial-query
$O(\log n)$-blowup full coloring algorithm:

1. **Product Gaussian seed tape (`ProbabilityTheory.ColoringTape`,
   `ProbabilityTheory.coloringTapeMeasure`,
   `ProbabilityTheory.discrete_markov_fail_measure_le`)**: $T = \mathrm{logColoringSteps}\,n$
   rounds of $L = \lceil \log_2(4 T) \rceil + 1$ quantized trials with overall failure probability
   $\le T \cdot (1 / 2)^L \le 1 / 4$ for arbitrary separation oracles.
2. **Oracle-only $O(\log n)$-blowup full coloring (`ProbabilityTheory.oracleLogColoring`,
   `ProbabilityTheory.oracleLogColoring_spec`)**: deterministically outputs a point in
   $T \cdot K \cap [-1, 1]^n$ within `oracleColoringQueryBudget n` queries for every tape, and
   produces a full sign vector $y \in \{-1, 1\}^n$ with probability $\ge 3 / 4$.

## Main declarations

- `ProbabilityTheory.seedDim`, `ProbabilityTheory.coloringTrials`,
  `ProbabilityTheory.ColoringTape`, `ProbabilityTheory.coloringTapeMeasure`,
  `ProbabilityTheory.singleRoundOracleBudget`, `ProbabilityTheory.oracleColoringQueryBudget`:
  multi-round Gaussian seed space and $O(n^3 \log n \log \log n)$ query budget.
- `ProbabilityTheory.runGood`, `ProbabilityTheory.discrete_markov_fail_measure_le`,
  `ProbabilityTheory.axisOracleRound`, `ProbabilityTheory.axisOracleRound_spec`: adaptive discrete
  Markov union-bound engine and single-round subspace coloring step.
- `ProbabilityTheory.oracleLogColoring`, `ProbabilityTheory.oracleLogColoringQueries`,
  `ProbabilityTheory.oracleLogColoring_spec`: constructive $O(\log n)$-blowup full coloring.
-/

public section

open Discrepancy MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Multi-Round Seed Tape, Discrete Markov Engine, and Subspace Round Step -/

section RoundEngine

/-- Uniform ambient seed dimension $n + 48000$ dominating `boostDim m` for all $1 \le m \le n$. -/
def seedDim (n : ℕ) : ℕ :=
  n + 48000

/-- Definitional formula for `seedDim`. -/
theorem seedDim_def (n : ℕ) : seedDim n = n + 48000 := by rfl

/-- Per-round independent trial count $\lceil \log_2(4 \cdot \mathrm{logColoringSteps}\,n) \rceil
+ 1 = O(\log \log n)$. -/
noncomputable def coloringTrials (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (4 * (logColoringSteps n : ℝ))) + 1

/-- Definitional formula for `coloringTrials`. -/
theorem coloringTrials_def (n : ℕ) :
    coloringTrials n = Nat.ceil (Real.logb 2 (4 * (logColoringSteps n : ℝ))) + 1 := by rfl

/-- Strict positivity of `coloringTrials n`. -/
theorem coloringTrials_pos (n : ℕ) : 0 < coloringTrials n := Nat.succ_pos _

/-- Multi-round Gaussian random seed tape for $T = \mathrm{logColoringSteps}\,n$ rounds of
$L = \mathrm{coloringTrials}\,n$ trials in $\mathbb{R}^{n + 48000}$. -/
abbrev ColoringTape (n : ℕ) : Type :=
  Fin (logColoringSteps n) → Fin (coloringTrials n) → EuclideanSpace ℝ (Fin (seedDim n))

/-- Standard product Gaussian probability measure on `ColoringTape n`. -/
noncomputable def coloringTapeMeasure (n : ℕ) : Measure (ColoringTape n) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin (seedDim n)))

/-- Definitional formula for `coloringTapeMeasure`. -/
theorem coloringTapeMeasure_def (n : ℕ) :
    coloringTapeMeasure n =
      Measure.pi fun _ ↦ Measure.pi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin (seedDim n))) := by
  rfl

/-- `coloringTapeMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureColoringTape (n : ℕ) :
    IsProbabilityMeasure (coloringTapeMeasure n) := by
  rw [coloringTapeMeasure_def]; infer_instance

/-- Uniform per-round separation-oracle query budget $O(n^3 \log \log n)$. -/
noncomputable def singleRoundOracleBudget (n : ℕ) : ℕ :=
  coloringTrials n * (55 * (n + 1) ^ 3 + 24001 * 55 * 48001 ^ 3)

/-- Definitional formula for `singleRoundOracleBudget`. -/
theorem singleRoundOracleBudget_def (n : ℕ) :
    singleRoundOracleBudget n =
      coloringTrials n * (55 * (n + 1) ^ 3 + 24001 * 55 * 48001 ^ 3) := by rfl

/-- Uniform total separation-oracle query budget $O(n^3 \log n \log \log n)$ across all rounds. -/
noncomputable def oracleColoringQueryBudget (n : ℕ) : ℕ :=
  logColoringSteps n * singleRoundOracleBudget n

/-- Definitional formula for `oracleColoringQueryBudget`. -/
theorem oracleColoringQueryBudget_def (n : ℕ) :
    oracleColoringQueryBudget n = logColoringSteps n * singleRoundOracleBudget n := by rfl

/-- Multi-step trajectory success predicate for a discrete-seed transition system. -/
def runGood {S Q : Type*} (step : S → Q → S) (bad : S → Q → Prop) :
    ∀ (t : ℕ), S → (Fin t → Q) → Prop
  | 0, _, _ => True
  | t + 1, s, qs => ¬ bad s (qs 0) ∧ runGood step bad t (step s (qs 0)) (fun j ↦ qs j.succ)

/-- Base-case equation for `runGood`. -/
@[simp]
theorem runGood_zero {S Q : Type*} (step : S → Q → S) (bad : S → Q → Prop)
    (s : S) (qs : Fin 0 → Q) : runGood step bad 0 s qs ↔ True := Iff.rfl

/-- Successor-step equation for `runGood`. -/
theorem runGood_succ {S Q : Type*} (step : S → Q → S) (bad : S → Q → Prop)
    (t : ℕ) (s : S) (qs : Fin (t + 1) → Q) :
    runGood step bad (t + 1) s qs ↔
      ¬ bad s (qs 0) ∧ runGood step bad t (step s (qs 0)) (fun j ↦ qs j.succ) := Iff.rfl

/-- Product-measure union bound for $t$ adaptive transitions over a countable discrete seed
space. -/
theorem discrete_markov_fail_measure_le {S Q : Type*}
    [MeasurableSpace Q] [Countable Q] [MeasurableSingletonClass Q]
    (ν : Measure Q) [IsProbabilityMeasure ν]
    (step : S → Q → S) (bad : S → Q → Prop) {p : ℝ≥0∞}
    (hbad : ∀ s : S, ν {q : Q | bad s q} ≤ p) :
    ∀ (t : ℕ) (s : S),
      (Measure.pi fun _ : Fin t ↦ ν) {qs : Fin t → Q | ¬ runGood step bad t s qs} ≤
        (t : ℝ≥0∞) * p
  | 0, s => by simp [runGood]
  | t + 1, s => by
      let μt : Measure (Fin t → Q) := Measure.pi fun _ : Fin t ↦ ν
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Q) 0
      let B1 : Set (Q × (Fin t → Q)) := {q₀ : Q | bad s q₀} ×ˢ univ
      let B2 : Set (Q × (Fin t → Q)) :=
        {pr : Q × (Fin t → Q) | ¬ runGood step bad t (step s pr.1) pr.2}
      have hB_meas : MeasurableSet (B1 ∪ B2) := (Set.to_countable (B1 ∪ B2)).measurableSet
      have hB2_meas : MeasurableSet B2 := (Set.to_countable B2).measurableSet
      have hsub : {qs : Fin (t + 1) → Q | ¬ runGood step bad (t + 1) s qs} ⊆ e ⁻¹' (B1 ∪ B2) := by
        intro qs hqs
        simp only [runGood, not_and_or, Classical.not_not] at hqs
        have he1 : (e qs).1 = qs 0 := rfl
        have he2 : (e qs).2 = fun j : Fin t ↦ qs j.succ := by
          ext j; simp [e]; rfl
        rcases hqs with hb0 | hrest
        · exact Or.inl ⟨by simpa [he1] using hb0, mem_univ _⟩
        · exact Or.inr (by simpa [B2, he1, he2] using hrest)
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ ν) 0).measure_preimage
        hB_meas.nullMeasurableSet
      have h1 : (ν.prod μt) B1 ≤ p := by
        rw [Measure.prod_prod, measure_univ, mul_one]
        exact hbad s
      have h2 : (ν.prod μt) B2 ≤ (t : ℝ≥0∞) * p := by
        rw [Measure.prod_apply hB2_meas]
        calc ∫⁻ q₀ : Q, μt (Prod.mk q₀ ⁻¹' B2) ∂ν
            ≤ ∫⁻ _q₀ : Q, ((t : ℝ≥0∞) * p) ∂ν :=
              lintegral_mono fun q₀ ↦ discrete_markov_fail_measure_le ν step bad hbad t (step s q₀)
          _ = (t : ℝ≥0∞) * p := by simp
      calc (Measure.pi fun _ : Fin (t + 1) ↦ ν)
            {qs : Fin (t + 1) → Q | ¬ runGood step bad (t + 1) s qs}
          ≤ (Measure.pi fun _ : Fin (t + 1) ↦ ν) (e ⁻¹' (B1 ∪ B2)) := measure_mono hsub
        _ = (ν.prod μt) (B1 ∪ B2) := hmp
        _ ≤ (ν.prod μt) B1 + (ν.prod μt) B2 := measure_union_le B1 B2
        _ ≤ p + (t : ℝ≥0∞) * p := add_le_add h1 h2
        _ = ((t + 1 : ℕ) : ℝ≥0∞) * p := by push_cast; ring

private lemma boost_budget_le_single {m n : ℕ} (hm0 : 0 < m) (hmn : m ≤ n) :
    boostFactor m * oracleCubeQueryBudget (boostDim m) ≤
      55 * (n + 1) ^ 3 + 24001 * 55 * 48001 ^ 3 := by
  by_cases hlt : m < 24000
  · have hB : boostFactor m ≤ 24001 := by
      have hdiv_le : 24000 / m ≤ 24000 := Nat.div_le_self 24000 m
      rw [boostFactor_def]; split_ifs <;> omega
    have hD : boostDim m ≤ 48000 := by
      rw [boostDim_def, boostFactor_def, ite_eq_right_iff.mpr fun h ↦ (hm0.ne' h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, add_one_mul]
      have hle := Nat.div_mul_le_self 24000 m
      omega
    have hQ : oracleCubeQueryBudget (boostDim m) ≤ 55 * 48001 ^ 3 := by
      refine (oracleCubeQueryBudget_le_poly (boostDim m)).trans ?_
      exact Nat.mul_le_mul_left 55 (Nat.pow_le_pow_left (by omega) 3)
    have hprod : boostFactor m * oracleCubeQueryBudget (boostDim m) ≤ 24001 * (55 * 48001 ^ 3) :=
      Nat.mul_le_mul hB hQ
    omega
  · have hB1 : boostFactor m = 1 := by rw [boostFactor_def]; split_ifs <;> omega
    have hDm : boostDim m = m := by rw [boostDim_def, hB1, one_mul]
    rw [hB1, hDm, one_mul]
    have hQ : oracleCubeQueryBudget m ≤ 55 * (n + 1) ^ 3 :=
      (oracleCubeQueryBudget_le_poly m).trans
        (Nat.mul_le_mul_left 55 (Nat.pow_le_pow_left (by omega) 3))
    omega

/-- Standard basis embedding vectors of the unfixed coordinates $\mathrm{univ} \setminus J$. -/
noncomputable def axisBasisVecs {n : ℕ} (J : Finset (Fin n)) :
    Fin (Finset.univ \ J).card → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ EuclideanSpace.single ((Finset.univ \ J).equivFin.symm k).1 1

/-- Definitional formula for `axisBasisVecs`. -/
theorem axisBasisVecs_def {n : ℕ} (J : Finset (Fin n)) :
    axisBasisVecs J =
      fun k ↦ EuclideanSpace.single ((Finset.univ \ J).equivFin.symm k).1 1 := by rfl

private lemma linearComboCLM_axisBasisVecs_eq {n : ℕ} (J : Finset (Fin n))
    (w : EuclideanSpace ℝ (Fin (Finset.univ \ J).card)) :
    linearComboCLM (axisBasisVecs J) w =
      ((axisParallelEquiv J w : axisParallelSubspace J) : _) := by
  ext i
  rw [linearComboCLM_apply, axisParallelEquiv_coe_apply]
  have hsum : WithLp.ofLp (∑ k : Fin (Finset.univ \ J).card, w.ofLp k • axisBasisVecs J k) i =
      ∑ k : Fin (Finset.univ \ J).card, w.ofLp k * (axisBasisVecs J k).ofLp i := by
    rw [WithLp.ofLp_sum]; simp
  rw [hsum]
  split_ifs with hi
  · rw [Finset.sum_eq_single ((Finset.univ \ J).equivFin ⟨i, hi⟩)]
    · simp [axisBasisVecs]
    · intro k _ hk
      have hne : ((Finset.univ \ J).equivFin.symm k).1 ≠ i := fun heq ↦ hk <| by
        apply (Finset.univ \ J).equivFin.symm.injective
        exact Subtype.ext (by simpa using heq)
      simp [axisBasisVecs, Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : ((Finset.univ \ J).equivFin.symm k).1 ≠ i :=
      fun heq ↦ hi (heq ▸ ((Finset.univ \ J).equivFin.symm k).2)
    simp [axisBasisVecs, Ne.symm hne]

/-- Restriction of a partial coloring $y \in [-1, 1]^n$ to its unfixed coordinates. -/
noncomputable def axisCenter {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (Finset.univ \ tightCubeCoords y).card) :=
  WithLp.toLp 2 (fun k ↦ y.ofLp ((Finset.univ \ tightCubeCoords y).equivFin.symm k).1)

/-- Definitional formula for `axisCenter`. -/
theorem axisCenter_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    axisCenter y =
      WithLp.toLp 2 (fun k ↦ y.ofLp ((Finset.univ \ tightCubeCoords y).equivFin.symm k).1) := by
  rfl

/-- Affine lift updating the unfixed coordinates of $y$ by a subspace candidate $w$. -/
noncomputable def liftAxisCandidate {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin (Finset.univ \ tightCubeCoords y).card)) :
    EuclideanSpace ℝ (Fin n) :=
  y + linearComboCLM (axisBasisVecs (tightCubeCoords y)) (w - axisCenter y)

/-- Definitional formula for `liftAxisCandidate`. -/
theorem liftAxisCandidate_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin (Finset.univ \ tightCubeCoords y).card)) :
    liftAxisCandidate y w =
      y + linearComboCLM (axisBasisVecs (tightCubeCoords y)) (w - axisCenter y) := by rfl

private lemma liftAxisCandidate_spec {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ stdCube n)
    {w : EuclideanSpace ℝ (Fin (Finset.univ \ tightCubeCoords y).card)}
    (hw_cube : w ∈ stdCube (Finset.univ \ tightCubeCoords y).card)
    (hw_diff : w - axisCenter y ∈ linearComboCLM (axisBasisVecs (tightCubeCoords y)) ⁻¹' M) :
    liftAxisCandidate y w ∈ stdCube n ∧
      liftAxisCandidate y w - y ∈ M ∧
      tightCubeCoords y ⊆ tightCubeCoords (liftAxisCandidate y w) ∧
      (tightCubeCoords y).card + (tightCubeCoords w).card ≤
        (tightCubeCoords (liftAxisCandidate y w)).card := by
  let J := tightCubeCoords y
  let S := Finset.univ \ J
  have hcoord : ∀ i : Fin n, (liftAxisCandidate y w).ofLp i =
      if hi : i ∈ S then w.ofLp (S.equivFin ⟨i, hi⟩) else y.ofLp i := fun i ↦ by
    dsimp [liftAxisCandidate]
    rw [linearComboCLM_axisBasisVecs_eq, axisParallelEquiv_coe_apply]
    split_ifs with hi
    · simp [axisCenter, S, J]
    · ring
  have hcube : liftAxisCandidate y w ∈ stdCube n := mem_stdCube_iff.mpr fun i ↦ by
    rw [hcoord i]; split_ifs with hi
    · exact mem_stdCube_iff.mp hw_cube (S.equivFin ⟨i, hi⟩)
    · exact mem_stdCube_iff.mp hy i
  have hdiff_M : liftAxisCandidate y w - y ∈ M := by
    dsimp [liftAxisCandidate]; rw [add_sub_cancel_left]; exact hw_diff
  have hJ_sub : J ⊆ tightCubeCoords (liftAxisCandidate y w) := fun i hiJ ↦ by
    have hnotS : i ∉ S := fun hs ↦ (Finset.mem_sdiff.mp hs).2 hiJ
    rw [← abs_eq_one_iff_mem_tightCubeCoords, hcoord i]
    simp only [hnotS, ↓reduceDIte]
    exact abs_eq_one_iff_mem_tightCubeCoords.mpr hiJ
  let embW : Fin S.card ↪ Fin n :=
    ⟨fun k ↦ (S.equivFin.symm k).1, fun k₁ k₂ h ↦ S.equivFin.symm.injective (Subtype.ext h)⟩
  have hW_sub : (tightCubeCoords w).map embW ⊆ tightCubeCoords (liftAxisCandidate y w) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    have hiS : embW k ∈ S := (S.equivFin.symm k).2
    have heq_k : S.equivFin ⟨embW k, hiS⟩ = k := S.equivFin.apply_symm_apply k
    rw [← abs_eq_one_iff_mem_tightCubeCoords, hcoord (embW k)]
    simp only [hiS, ↓reduceDIte, heq_k]
    exact abs_eq_one_iff_mem_tightCubeCoords.mpr hk
  have hdisj : Disjoint J ((tightCubeCoords w).map embW) := by
    rw [Finset.disjoint_left]
    intro i hiJ hiW
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hiW
    exact (Finset.mem_sdiff.mp (S.equivFin.symm k).2).2 hiJ
  have hcard : J.card + (tightCubeCoords w).card ≤
      (tightCubeCoords (liftAxisCandidate y w)).card := by
    calc J.card + (tightCubeCoords w).card
        = J.card + ((tightCubeCoords w).map embW).card := by rw [Finset.card_map]
      _ = (J ∪ (tightCubeCoords w).map embW).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (tightCubeCoords (liftAxisCandidate y w)).card :=
          Finset.card_le_card (Finset.union_subset hJ_sub hW_sub)
  exact ⟨hcube, hdiff_M, hJ_sub, hcard⟩

/-- Single $L$-trial oracle subspace coloring round on the unfixed subspace of $y$. -/
noncomputable def axisOracleRound {n : ℕ}
    (qfnM : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n))
    (qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :
    EuclideanSpace ℝ (Fin n) × ℕ :=
  let J := tightCubeCoords y
  let m := (Finset.univ \ J).card
  if hm0 : m = 0 then (y, 0)
  else
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_le_n : m ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hMD : boostDim m ≤ seedDim n := (seedDim_def n).symm ▸ (boostDim_bounds hm_pos hm_le_n).2
    let qSub := linearPullbackQuery (axisBasisVecs J) qfnM
    let cS := axisCenter y
    let cand : Fin (coloringTrials n) → EuclideanSpace ℝ (Fin n) :=
      fun ℓ ↦ liftAxisCandidate y (boostedTranslatedStep hMD cS qSub (qRow ℓ))
    let ℓStar := foldlMaxBy (fun ℓ ↦ (tightCubeCoords (cand ℓ)).card)
      ⟨0, coloringTrials_pos n⟩ (List.finRange (coloringTrials n))
    let qCnt := ∑ ℓ : Fin (coloringTrials n), boostedTranslatedQueryBound hMD cS qSub (qRow ℓ)
    (cand ℓStar, qCnt)

/-- Definitional formula for `axisOracleRound`. -/
theorem axisOracleRound_def {n : ℕ}
    (qfnM : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n))
    (qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :
    axisOracleRound qfnM y qRow =
      let J := tightCubeCoords y
      let m := (Finset.univ \ J).card
      if hm0 : m = 0 then (y, 0)
      else
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hm_le_n : m ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hMD : boostDim m ≤ seedDim n :=
          (seedDim_def n).symm ▸ (boostDim_bounds hm_pos hm_le_n).2
        let qSub := linearPullbackQuery (axisBasisVecs J) qfnM
        let cS := axisCenter y
        let cand : Fin (coloringTrials n) → EuclideanSpace ℝ (Fin n) :=
          fun ℓ ↦ liftAxisCandidate y (boostedTranslatedStep hMD cS qSub (qRow ℓ))
        let ℓStar := foldlMaxBy (fun ℓ ↦ (tightCubeCoords (cand ℓ)).card)
          ⟨0, coloringTrials_pos n⟩ (List.finRange (coloringTrials n))
        let qCnt := ∑ ℓ : Fin (coloringTrials n), boostedTranslatedQueryBound hMD cS qSub (qRow ℓ)
        (cand ℓStar, qCnt) := by rfl

/-- Single-round geometric shrinkage predicate $|S(y')| \le \frac{17999}{18000} |S(y)|$. -/
def roundGeomProgress {n : ℕ} (y y' : EuclideanSpace ℝ (Fin n)) : Prop :=
  ((Finset.univ \ tightCubeCoords y').card : ℝ) ≤
    (17999 / 18000 : ℝ) * ((Finset.univ \ tightCubeCoords y).card : ℝ)

/-- Definitional formula for `roundGeomProgress`. -/
theorem roundGeomProgress_def {n : ℕ} (y y' : EuclideanSpace ℝ (Fin n)) :
    roundGeomProgress y y' ↔
      ((Finset.univ \ tightCubeCoords y').card : ℝ) ≤
        (17999 / 18000 : ℝ) * ((Finset.univ \ tightCubeCoords y).card : ℝ) := Iff.rfl

private lemma axisParallel_pullback_gauss {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M) (J : Finset (Fin n))
    (hM_sub : Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
      (stdGaussian (axisParallelSubspace J)).real
        ((Subtype.val : axisParallelSubspace J → _) ⁻¹' M)) :
    Real.exp (-((Finset.univ \ J).card : ℝ) / 500) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin (Finset.univ \ J).card))).real
        (linearComboCLM (axisBasisVecs J) ⁻¹' M) := by
  let eU := axisParallelEquiv J
  have hpre_eq : linearComboCLM (axisBasisVecs J) ⁻¹' M =
      ((Subtype.val : axisParallelSubspace J → _) ∘ eU) ⁻¹' M := by
    ext w
    change linearComboCLM (axisBasisVecs J) w ∈ M ↔ (eU w : EuclideanSpace ℝ (Fin n)) ∈ M
    rw [linearComboCLM_axisBasisVecs_eq]
  have hiso : (stdGaussian (axisParallelSubspace J)).real
      ((Subtype.val : axisParallelSubspace J → _) ⁻¹' M) =
      (stdGaussian (EuclideanSpace ℝ (Fin (Finset.univ \ J).card))).real
        (linearComboCLM (axisBasisVecs J) ⁻¹' M) := by
    rw [hpre_eq, ← map_linearIsometryEquiv_stdGaussian eU, measureReal_def, measureReal_def,
      Measure.map_apply eU.continuous.measurable
        (hM_closed.measurableSet.preimage continuous_subtype_val.measurable)]
    rfl
  have hfr : (Module.finrank ℝ (axisParallelSubspace J) : ℝ) = ((Finset.univ \ J).card : ℝ) := by
    rw [finrank_axisParallelSubspace]
  rwa [hfr, hiso] at hM_sub

/-- Deterministic membership, query bound, and $(1 / 2)^L$ failure amplification of
`axisOracleRound`. -/
theorem axisOracleRound_spec {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_sym : ∀ x ∈ M, -x ∈ M)
    {rM : ℝ} (hrM_pos : 0 < rM) (hballM : closedBall (0 : EuclideanSpace ℝ (Fin n)) rM ⊆ M)
    (orcM : SeparationOracle M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ stdCube n)
    (hM_sub_gauss :
      0 < (Finset.univ \ tightCubeCoords y).card →
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace (tightCubeCoords y)) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace (tightCubeCoords y))).real
          ((Subtype.val : axisParallelSubspace (tightCubeCoords y) → _) ⁻¹' M)) :
    let νQ := (stdGaussian (EuclideanSpace ℝ (Fin (seedDim n)))).map quantizeVec
    (∀ qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ,
      (axisOracleRound orcM.query y qRow).1 ∈ stdCube n ∧
        (axisOracleRound orcM.query y qRow).1 - y ∈ M ∧
        (axisOracleRound orcM.query y qRow).2 ≤ singleRoundOracleBudget n) ∧
      (Measure.pi fun _ : Fin (coloringTrials n) ↦ νQ)
        {qRow | ¬ roundGeomProgress y (axisOracleRound orcM.query y qRow).1} ≤
        (ENNReal.ofReal (1 / 2)) ^ coloringTrials n := by
  intro νQ
  have h0M : (0 : EuclideanSpace ℝ (Fin n)) ∈ M := hballM (mem_closedBall_self hrM_pos.le)
  let J := tightCubeCoords y
  let S := Finset.univ \ J
  let m := S.card
  by_cases hm0 : m = 0
  · refine ⟨fun qRow ↦ ?_, ?_⟩
    · have hm0' : (Finset.univ \ tightCubeCoords y).card = 0 := hm0
      simp only [axisOracleRound_def, hm0', ↓reduceDIte]
      exact ⟨hy, by simpa using h0M, Nat.zero_le _⟩
    · have hemp : {qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ |
          ¬ roundGeomProgress y (axisOracleRound orcM.query y qRow).1} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun qRow hfail ↦ hfail <| by
          have hm0' : (Finset.univ \ tightCubeCoords y).card = 0 := hm0
          simp only [axisOracleRound_def, hm0', ↓reduceDIte, roundGeomProgress_def]
          norm_num
      rw [hemp, measure_empty]; exact bot_le
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_le_n : m ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have hMD : boostDim m ≤ seedDim n := (seedDim_def n).symm ▸ (boostDim_bounds hm_pos hm_le_n).2
    let vJ := axisBasisVecs J
    let MS : Set (EuclideanSpace ℝ (Fin m)) := linearComboCLM vJ ⁻¹' M
    have hMS_closed : IsClosed MS := hM_closed.preimage (linearComboCLM vJ).continuous
    have hMS_conv : Convex ℝ MS := hM_conv.linear_preimage (linearComboCLM vJ).toLinearMap
    have hMS_sym : ∀ w ∈ MS, -w ∈ MS := fun w hw ↦ by
      change linearComboCLM vJ (-w) ∈ M; rw [map_neg]; exact hM_sym _ hw
    have hMS_gauss : Real.exp (-(m : ℝ) / 500) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin m))).real MS :=
      axisParallel_pullback_gauss hM_closed J (hM_sub_gauss hm_pos)
    let cS := axisCenter y
    have hcS : ∀ k : Fin m, |cS.ofLp k| < 1 := fun k ↦ by
      let i := (S.equivFin.symm k).1
      have hiS : i ∈ S := (S.equivFin.symm k).2
      have hnotJ : i ∉ J := (Finset.mem_sdiff.mp hiS).2
      have hle1 : |y.ofLp i| ≤ 1 := mem_stdCube_iff.mp hy i
      have hne1 : |y.ofLp i| ≠ 1 := fun h1 ↦ hnotJ (abs_eq_one_iff_mem_tightCubeCoords.mp h1)
      exact lt_of_le_of_ne hle1 hne1
    let orcMS : SeparationOracle MS := orcM.linearCombo hrM_pos hballM vJ
    have hqMS : orcMS.query = linearPullbackQuery vJ orcM.query :=
      funext fun q ↦ by
        rw [linearPullbackQuery_def]
        exact orcM.linearCombo_query hrM_pos hballM vJ q
    obtain ⟨hstep_det, hstep_prob⟩ := boostedTranslatedStep_spec hm_pos hMD hMS_closed
      hMS_conv hMS_sym hMS_gauss hcS orcMS
    rw [hqMS] at hstep_det hstep_prob
    refine ⟨fun qRow ↦ ?_, ?_⟩
    · have hm0' : ¬ (Finset.univ \ tightCubeCoords y).card = 0 := hm0
      simp only [axisOracleRound_def, hm0', ↓reduceDIte]
      let qSub := linearPullbackQuery vJ orcM.query
      let cand : Fin (coloringTrials n) → EuclideanSpace ℝ (Fin n) :=
        fun ℓ ↦ liftAxisCandidate y (boostedTranslatedStep hMD cS qSub (qRow ℓ))
      let ℓStar := foldlMaxBy (fun ℓ ↦ (tightCubeCoords (cand ℓ)).card)
        ⟨0, coloringTrials_pos n⟩ (List.finRange (coloringTrials n))
      have hd := hstep_det (qRow ℓStar)
      have hlift := liftAxisCandidate_spec hy hd.1.2 hd.2.1
      have hcnt : (∑ ℓ : Fin (coloringTrials n), boostedTranslatedQueryBound hMD cS qSub (qRow ℓ)) ≤
          singleRoundOracleBudget n := by
        rw [singleRoundOracleBudget_def]
        calc ∑ ℓ : Fin (coloringTrials n), boostedTranslatedQueryBound hMD cS qSub (qRow ℓ)
            ≤ ∑ _ℓ : Fin (coloringTrials n),
                (55 * (n + 1) ^ 3 + 24001 * 55 * 48001 ^ 3) :=
              Finset.sum_le_sum fun ℓ _ ↦
                (hstep_det (qRow ℓ)).2.2.trans (boost_budget_le_single hm_pos hm_le_n)
          _ = coloringTrials n * (55 * (n + 1) ^ 3 + 24001 * 55 * 48001 ^ 3) := by simp
      exact ⟨hlift.1, hlift.2.1, hcnt⟩
    · let qSub := linearPullbackQuery vJ orcM.query
      let BadSeed : Set (Fin (seedDim n) → ℤ) :=
        {qSeed | ¬ ((m : ℝ) / 18000 ≤
          ((tightCubeCoords (boostedTranslatedStep hMD cS qSub qSeed)).card : ℝ))}
      have hsub_pi : {qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ |
          ¬ roundGeomProgress y (axisOracleRound orcM.query y qRow).1} ⊆
          Set.univ.pi (fun _ : Fin (coloringTrials n) ↦ BadSeed) := by
        intro qRow hfail ℓ _
        by_contra hgood_ℓ
        have hge_ℓ : (m : ℝ) / 18000 ≤
            ((tightCubeCoords (boostedTranslatedStep hMD cS qSub (qRow ℓ))).card : ℝ) :=
          Classical.not_not.mp hgood_ℓ
        apply hfail
        have hm0' : ¬ (Finset.univ \ tightCubeCoords y).card = 0 := hm0
        simp only [axisOracleRound_def, hm0', ↓reduceDIte]
        let cand : Fin (coloringTrials n) → EuclideanSpace ℝ (Fin n) :=
          fun j ↦ liftAxisCandidate y (boostedTranslatedStep hMD cS qSub (qRow j))
        let ℓStar := foldlMaxBy (fun j ↦ (tightCubeCoords (cand j)).card)
          ⟨0, coloringTrials_pos n⟩ (List.finRange (coloringTrials n))
        have hmax_ℓ : (tightCubeCoords (cand ℓ)).card ≤ (tightCubeCoords (cand ℓStar)).card :=
          (foldlMaxBy_spec (fun j ↦ (tightCubeCoords (cand j)).card)
            (List.finRange (coloringTrials n)) ⟨0, coloringTrials_pos n⟩).2.2 ℓ
            (List.mem_finRange ℓ)
        have hd_ℓ := hstep_det (qRow ℓ)
        have hlift_ℓ := liftAxisCandidate_spec hy hd_ℓ.1.2 hd_ℓ.2.1
        have hsdiff_eq : ∀ z : EuclideanSpace ℝ (Fin n),
            (Finset.univ \ tightCubeCoords z).card = n - (tightCubeCoords z).card := fun z ↦ by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        have hm_eq_sub : m = n - J.card := hsdiff_eq y
        have hcard_cand_le : (tightCubeCoords (cand ℓStar)).card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hJ_le_n : J.card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have h1_sub : J.card +
            (tightCubeCoords (boostedTranslatedStep hMD cS qSub (qRow ℓ))).card ≤
            (tightCubeCoords (cand ℓStar)).card := hlift_ℓ.2.2.2.trans hmax_ℓ
        have hrem_le : (Finset.univ \ tightCubeCoords (cand ℓStar)).card ≤
            m - (tightCubeCoords (boostedTranslatedStep hMD cS qSub (qRow ℓ))).card := by
          rw [hsdiff_eq (cand ℓStar)]
          omega
        unfold roundGeomProgress
        have hrem_r : ((Finset.univ \ tightCubeCoords (cand ℓStar)).card : ℝ) ≤
            (m : ℝ) -
              ((tightCubeCoords (boostedTranslatedStep hMD cS qSub (qRow ℓ))).card : ℝ) := by
          have hw_le_m :
              (tightCubeCoords (boostedTranslatedStep hMD cS qSub (qRow ℓ))).card ≤ m := by
            have h2 := h1_sub.trans hcard_cand_le
            omega
          calc ((Finset.univ \ tightCubeCoords (cand ℓStar)).card : ℝ)
              ≤ ((m - (tightCubeCoords
                  (boostedTranslatedStep hMD cS qSub (qRow ℓ))).card : ℕ) : ℝ) := by
                exact_mod_cast hrem_le
            _ = (m : ℝ) -
                  ((tightCubeCoords (boostedTranslatedStep hMD cS qSub (qRow ℓ))).card : ℝ) :=
                Nat.cast_sub hw_le_m
        change ((Finset.univ \ tightCubeCoords (cand ℓStar)).card : ℝ) ≤
          (17999 / 18000 : ℝ) * (m : ℝ)
        linarith
      calc (Measure.pi fun _ : Fin (coloringTrials n) ↦ νQ)
            {qRow | ¬ roundGeomProgress y (axisOracleRound orcM.query y qRow).1}
          ≤ (Measure.pi fun _ : Fin (coloringTrials n) ↦ νQ)
              (Set.univ.pi fun _ : Fin (coloringTrials n) ↦ BadSeed) := measure_mono hsub_pi
        _ = ∏ _ : Fin (coloringTrials n), νQ BadSeed := Measure.pi_pi _ _
        _ ≤ ∏ _ : Fin (coloringTrials n), ENNReal.ofReal (1 / 2) :=
            Finset.prod_le_prod fun _ _ ↦ hstep_prob
        _ = (ENNReal.ofReal (1 / 2)) ^ coloringTrials n := by simp

/-- Total union-bound failure probability $T \cdot (1 / 2)^L \le 1 / 4$. -/
theorem trials_amp_bound (n : ℕ) :
    (logColoringSteps n : ℝ≥0∞) * (ENNReal.ofReal (1 / 2)) ^ coloringTrials n ≤
      ENNReal.ofReal (1 / 4) := by
  let T := logColoringSteps n
  let L := coloringTrials n
  have hT_pos : 0 < (T : ℝ) := by dsimp [T]; rw [logColoringSteps_def]; positivity
  have hpow_le : (1 / 2 : ℝ) ^ L ≤ 1 / (4 * (T : ℝ)) := by
    have hL_ge : Real.logb 2 (4 * (T : ℝ)) ≤ (L : ℝ) := by
      dsimp [L]; rw [coloringTrials_def]; push_cast
      linarith [Nat.le_ceil (Real.logb 2 (4 * (T : ℝ)))]
    have h4T_le : 4 * (T : ℝ) ≤ (2 : ℝ) ^ L := by
      calc 4 * (T : ℝ) = (2 : ℝ) ^ Real.logb 2 (4 * (T : ℝ)) :=
            (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hL_ge
        _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
    rw [one_div_pow, one_div, one_div]
    exact inv_anti₀ (by positivity) h4T_le
  have hprod_r : (T : ℝ) * (1 / 2 : ℝ) ^ L ≤ 1 / 4 := by
    calc (T : ℝ) * (1 / 2 : ℝ) ^ L ≤ (T : ℝ) * (1 / (4 * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le hT_pos.le
      _ = 1 / 4 := by field_simp [hT_pos.ne']
  have hlhs : (T : ℝ≥0∞) * (ENNReal.ofReal (1 / 2)) ^ L =
      ENNReal.ofReal ((T : ℝ) * (1 / 2 : ℝ) ^ L) := by
    rw [ENNReal.ofReal_mul hT_pos.le, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity)]
  rw [hlhs]
  exact ENNReal.ofReal_le_ofReal hprod_r

/-- Entrywise integer quantization of a multi-round `ColoringTape n`. -/
noncomputable def quantizeTape {n : ℕ} (tape : ColoringTape n) :
    Fin (logColoringSteps n) → Fin (coloringTrials n) → Fin (seedDim n) → ℤ :=
  fun s ℓ ↦ quantizeVec (tape s ℓ)

/-- Definitional formula for `quantizeTape`. -/
theorem quantizeTape_def {n : ℕ} (tape : ColoringTape n) :
    quantizeTape tape = fun s ℓ ↦ quantizeVec (tape s ℓ) := by rfl

/-- Borel measurability of `quantizeTape`. -/
theorem measurable_quantizeTape (n : ℕ) : Measurable (quantizeTape (n := n)) := by
  refine measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun ℓ ↦ ?_
  exact (measurable_quantizeVec (seedDim n)).comp
    ((measurable_pi_apply ℓ).comp (measurable_pi_apply s))

/-- Pushforward of `coloringTapeMeasure n` under `quantizeTape` is the product quantized law. -/
theorem map_quantizeTape_eq (n : ℕ) :
    (coloringTapeMeasure n).map quantizeTape =
      Measure.pi fun _ : Fin (logColoringSteps n) ↦
        Measure.pi fun _ : Fin (coloringTrials n) ↦
          (stdGaussian (EuclideanSpace ℝ (Fin (seedDim n)))).map quantizeVec := by
  let μ0 := stdGaussian (EuclideanSpace ℝ (Fin (seedDim n)))
  let mq := measurable_quantizeVec (seedDim n)
  have hrow_meas : Measurable (fun (r : Fin (coloringTrials n) → EuclideanSpace ℝ (Fin (seedDim n)))
      (ℓ : Fin (coloringTrials n)) ↦ quantizeVec (r ℓ)) :=
    measurable_pi_iff.mpr fun ℓ ↦ mq.comp (measurable_pi_apply ℓ)
  have hrow_map : (Measure.pi fun _ : Fin (coloringTrials n) ↦ μ0).map
      (fun r ℓ ↦ quantizeVec (r ℓ)) =
      Measure.pi fun _ : Fin (coloringTrials n) ↦ μ0.map quantizeVec :=
    Measure.pi_map_pi (fun _ ↦ mq.aemeasurable)
  rw [coloringTapeMeasure_def]
  unfold quantizeTape
  rw [Measure.pi_map_pi (fun _ ↦ hrow_meas.aemeasurable)]
  congr 1; funext _; exact hrow_map

end RoundEngine

/-! ### Section 2: Logarithmic-Blowup, Constant-Blowup, and Spencer Constructive Colorings -/

section ConstructiveColorings

/-- Multi-round recursive $O(\log n)$-blowup quantized coloring loop. -/
noncomputable def logLoopRun {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n))) :
    ∀ (t : ℕ), EuclideanSpace ℝ (Fin n) →
      (Fin t → Fin (coloringTrials n) → Fin (seedDim n) → ℤ) →
      EuclideanSpace ℝ (Fin n) × ℕ
  | 0, y, _ => (y, 0)
  | t + 1, y, qs =>
      let r0 := axisOracleRound qfn y (qs 0)
      let rest := logLoopRun qfn t r0.1 (fun j ↦ qs j.succ)
      (rest.1, r0.2 + rest.2)

/-- Zero-step base formula for `logLoopRun`. -/
theorem logLoopRun_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n))
    (qs : Fin 0 → Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :
    logLoopRun qfn 0 y qs = (y, 0) := by rfl

/-- Oracle-only $O(\log n)$-blowup iterated coloring run returning `(y, queryBound)`. -/
noncomputable def oracleLogColoringRun {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) : EuclideanSpace ℝ (Fin n) × ℕ :=
  logLoopRun qfn (logColoringSteps n) 0 (quantizeTape tape)

/-- Definitional formula for `oracleLogColoringRun`. -/
theorem oracleLogColoringRun_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) :
    oracleLogColoringRun qfn tape =
      logLoopRun qfn (logColoringSteps n) 0 (quantizeTape tape) := by rfl

/-- Oracle-only $O(\log n)$-blowup coloring output vector. -/
noncomputable def oracleLogColoring {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) : EuclideanSpace ℝ (Fin n) :=
  (oracleLogColoringRun qfn tape).1

/-- Definitional formula for `oracleLogColoring`. -/
theorem oracleLogColoring_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) :
    oracleLogColoring qfn tape = (oracleLogColoringRun qfn tape).1 := by rfl

/-- Elementary separation-oracle query bound for `oracleLogColoring`. -/
noncomputable def oracleLogColoringQueries {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) : ℕ :=
  (oracleLogColoringRun qfn tape).2

/-- Definitional formula for `oracleLogColoringQueries`. -/
theorem oracleLogColoringQueries_def {n : ℕ}
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) :
    oracleLogColoringQueries qfn tape = (oracleLogColoringRun qfn tape).2 := by rfl

private lemma logLoopRun_det {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    {rK : ℝ} (hrK_pos : 0 < rK) (hballK : closedBall (0 : EuclideanSpace ℝ (Fin n)) rK ⊆ K)
    (hK_sub : ∀ J : Finset (Fin n),
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹' K))
    (orc : SeparationOracle K) :
    ∀ (t : ℕ) {y : EuclideanSpace ℝ (Fin n)} (_ : y ∈ stdCube n)
      (qs : Fin t → Fin (coloringTrials n) → Fin (seedDim n) → ℤ),
      let res := logLoopRun orc.query t y qs
      res.1 ∈ stdCube n ∧
        (∃ d : Fin t → EuclideanSpace ℝ (Fin n),
          (∀ s : Fin t, d s ∈ K) ∧ res.1 = y + ∑ s : Fin t, d s) ∧
        res.2 ≤ t * singleRoundOracleBudget n ∧
        (runGood (fun z qr ↦ (axisOracleRound orc.query z qr).1)
          (fun z qr ↦ ¬ roundGeomProgress z (axisOracleRound orc.query z qr).1) t y qs →
          ((Finset.univ \ tightCubeCoords res.1).card : ℝ) ≤
            (17999 / 18000 : ℝ) ^ t * ((Finset.univ \ tightCubeCoords y).card : ℝ))
  | 0, y, hy, _ =>
      ⟨hy, ⟨Fin.elim0, fun s ↦ s.elim0, by simp [logLoopRun]⟩, Nat.zero_le _,
        fun _ ↦ by simp [logLoopRun]⟩
  | t + 1, y, hy, qs => by
      have hr0 := (axisOracleRound_spec hK_closed hK_conv hK_sym hrK_pos hballK orc hy
        (fun _ ↦ hK_sub (tightCubeCoords y))).1 (qs 0)
      obtain ⟨hC_rest, ⟨d_rest, hd_K, hsum_rest⟩, hcnt_rest, hgood_rest⟩ :=
        logLoopRun_det hK_closed hK_conv hK_sym hrK_pos hballK hK_sub orc t hr0.1
          (fun j ↦ qs j.succ)
      dsimp only [logLoopRun]
      refine ⟨hC_rest, ⟨Fin.cons ((axisOracleRound orc.query y (qs 0)).1 - y) d_rest,
        fun s ↦ Fin.cases hr0.2.1 hd_K s, ?_⟩, ?_, fun hg ↦ ?_⟩
      · rw [Fin.sum_univ_succ, hsum_rest]; simp only [Fin.cons_zero, Fin.cons_succ]; abel
      · calc (axisOracleRound orc.query y (qs 0)).2 +
              (logLoopRun orc.query t (axisOracleRound orc.query y (qs 0)).1 (fun j ↦ qs j.succ)).2
            ≤ singleRoundOracleBudget n + t * singleRoundOracleBudget n :=
              Nat.add_le_add hr0.2.2 hcnt_rest
          _ = (t + 1) * singleRoundOracleBudget n := by ring
      · obtain ⟨hg0, hg_tl⟩ := hg
        have hp0 : roundGeomProgress y (axisOracleRound orc.query y (qs 0)).1 :=
          Classical.not_not.mp hg0
        unfold roundGeomProgress at hp0
        calc ((Finset.univ \ tightCubeCoords
              (logLoopRun orc.query t (axisOracleRound orc.query y (qs 0)).1
                (fun j ↦ qs j.succ)).1).card : ℝ)
            ≤ (17999 / 18000 : ℝ) ^ t *
                ((Finset.univ \ tightCubeCoords
                  (axisOracleRound orc.query y (qs 0)).1).card : ℝ) := hgood_rest hg_tl
          _ ≤ (17999 / 18000 : ℝ) ^ t *
                ((17999 / 18000 : ℝ) * ((Finset.univ \ tightCubeCoords y).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hp0 (by positivity)
          _ = (17999 / 18000 : ℝ) ^ (t + 1) * ((Finset.univ \ tightCubeCoords y).card : ℝ) := by
              rw [pow_succ']; ring

/-- Full `IsSignVector` certification once unfixed coordinates drop below
$(17999 / 18000)^{\mathrm{logColoringSteps}\,n} \cdot n < 1$. -/
theorem signVector_of_rem_pow_logSteps {n : ℕ} {yF : EuclideanSpace ℝ (Fin n)}
    (hrem : ((Finset.univ \ tightCubeCoords yF).card : ℝ) ≤
      (17999 / 18000 : ℝ) ^ logColoringSteps n * (n : ℝ)) :
    IsSignVector yF.ofLp := by
  let T := logColoringSteps n
  have hρ_exp : (17999 / 18000 : ℝ) ^ T ≤ Real.exp (-(T : ℝ) / 18000) := by
    have h1 : (17999 / 18000 : ℝ) ≤ Real.exp (-1 / 18000 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 18000 : ℝ)]
    exact (pow_le_pow_left₀ (by positivity) h1 T).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hT_gt : 18000 * Real.log ((n : ℝ) + 1) < (T : ℝ) := by
    dsimp [T]; rw [logColoringSteps_def]; push_cast
    linarith [Nat.le_ceil (18000 * Real.log ((n : ℝ) + 1))]
  have hexp_lt : Real.exp (-(T : ℝ) / 18000) * ((n : ℝ) + 1) < 1 := by
    have hdiv : -(T : ℝ) / 18000 < -Real.log ((n : ℝ) + 1) := by linarith
    calc Real.exp (-(T : ℝ) / 18000) * ((n : ℝ) + 1)
        < Real.exp (-Real.log ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hdiv) (by positivity)
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_cancel₀ (by positivity)]
  have hlt1 : ((Finset.univ \ tightCubeCoords yF).card : ℝ) < 1 :=
    hrem.trans_lt ((mul_le_mul hρ_exp (by linarith) (Nat.cast_nonneg n)
      (Real.exp_pos _).le).trans_lt hexp_lt)
  have hzero : (Finset.univ \ tightCubeCoords yF).card = 0 := by
    have : (Finset.univ \ tightCubeCoords yF).card < 1 := by exact_mod_cast hlt1
    omega
  intro i
  refine mem_tightCubeCoords_iff.mp ?_
  by_contra hnot
  have := Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩⟩
  omega

/-- **Constructive Polynomial-Query Logarithmic-Blowup Full Coloring**:
given closed convex origin-symmetric $K \subseteq \mathbb{R}^n$ with
$\gamma_U(K \cap U) \ge e^{-\dim(U) / 500}$ for every axis-parallel subspace $U \subseteq
\mathbb{R}^n$ and any separation oracle `orc`, `oracleLogColoring orc.query` deterministically
outputs a point in $T \cdot K \cap [-1, 1]^n$ ($T = \mathrm{logColoringSteps}\,n$) using at most
`oracleColoringQueryBudget n` ($O(n^3 \log n \log \log n)$) oracle queries for every seed tape, and
produces a full sign vector $y \in \{-1, 1\}^n$ with probability $\ge 3 / 4$. -/
theorem oracleLogColoring_spec {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹' K))
    (orc : SeparationOracle K) :
    (∀ tape : ColoringTape n,
      oracleLogColoring orc.query tape ∈ ((logColoringSteps n : ℝ) • K) ∩ stdCube n ∧
        oracleLogColoringQueries orc.query tape ≤ oracleColoringQueryBudget n) ∧
      (3 / 4 : ℝ) ≤
        (coloringTapeMeasure n).real
          {tape : ColoringTape n |
            IsSignVector (oracleLogColoring orc.query tape).ofLp ∧
              oracleLogColoring orc.query tape ∈ (logColoringSteps n : ℝ) • K} := by
  have hK_full_gauss : Real.exp (-(n : ℝ) / 500) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K := by
    let e0 := axisParallelEquiv (∅ : Finset (Fin n))
    have h0 := hK_sub ∅
    rw [finrank_axisParallelSubspace, Finset.sdiff_empty, Finset.card_univ,
      Fintype.card_fin] at h0
    have hiso : (stdGaussian (axisParallelSubspace (∅ : Finset (Fin n)))).real
        ((Subtype.val : axisParallelSubspace ∅ → _) ⁻¹' K) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real K := by
      let iso0 : axisParallelSubspace (∅ : Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := Subtype.val
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun x ↦ ⟨x, mem_axisParallelSubspace_iff.mpr fun _ hi ↦
            False.elim (Finset.notMem_empty _ hi)⟩
          left_inv := fun u ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl
          norm_map' := fun _ ↦ rfl }
      rw [← map_linearIsometryEquiv_stdGaussian iso0, measureReal_def, measureReal_def,
        Measure.map_apply iso0.continuous.measurable hK_closed.measurableSet]
      rfl
    rwa [hiso] at h0
  let rK : ℝ := Real.exp (-(n : ℝ) / 500)
  have hrK_pos : 0 < rK := Real.exp_pos _
  have hballK : closedBall (0 : EuclideanSpace ℝ (Fin n)) rK ⊆ K :=
    closedBall_subset_of_stdGaussian_real_ge hK_closed hK_conv hK_sym hrK_pos hK_full_gauss
  let T := logColoringSteps n
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by dsimp [T]; rw [logColoringSteps_def]; positivity
  have hmem_T : ∀ tape : ColoringTape n,
      oracleLogColoring orc.query tape ∈ ((T : ℝ) • K) ∩ stdCube n ∧
        oracleLogColoringQueries orc.query tape ≤ oracleColoringQueryBudget n := fun tape ↦ by
    obtain ⟨hC, ⟨d, hd_K, hy_eq⟩, hcnt, _⟩ :=
      logLoopRun_det hK_closed hK_conv hK_sym hrK_pos hballK hK_sub orc T
        (zero_mem_stdCube n) (quantizeTape tape)
    have havg_K : (∑ s : Fin T, (T : ℝ)⁻¹ • d s) ∈ K :=
      hK_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hTR_pos.le)
        (by simp [mul_inv_cancel₀ hTR_pos.ne']) (fun s _ ↦ hd_K s)
    have hy_TK : (logLoopRun orc.query T 0 (quantizeTape tape)).1 ∈ (T : ℝ) • K := by
      refine ⟨∑ s : Fin T, (T : ℝ)⁻¹ • d s, havg_K, ?_⟩
      dsimp only
      rw [Finset.smul_sum, hy_eq, zero_add]
      exact Finset.sum_congr rfl fun s _ ↦ smul_inv_smul₀ hTR_pos.ne' (d s)
    rw [oracleLogColoring_def, oracleLogColoringQueries_def, oracleLogColoringRun_def,
      oracleColoringQueryBudget_def]
    exact ⟨⟨hy_TK, hC⟩, hcnt⟩
  refine ⟨hmem_T, ?_⟩
  let νRow := Measure.pi fun _ : Fin (coloringTrials n) ↦
    (stdGaussian (EuclideanSpace ℝ (Fin (seedDim n)))).map quantizeVec
  let stepFn := fun (z : EuclideanSpace ℝ (Fin n)) qr ↦ (axisOracleRound orc.query z qr).1
  let badFn := fun (z : EuclideanSpace ℝ (Fin n)) qr ↦
    z ∈ stdCube n ∧ ¬ roundGeomProgress z (axisOracleRound orc.query z qr).1
  have hbad_le : ∀ z : EuclideanSpace ℝ (Fin n),
      νRow {qr | badFn z qr} ≤ (ENNReal.ofReal (1 / 2)) ^ coloringTrials n := fun z ↦ by
    by_cases hz : z ∈ stdCube n
    · have hspec := (axisOracleRound_spec hK_closed hK_conv hK_sym hrK_pos hballK orc hz
        (fun _ ↦ hK_sub (tightCubeCoords z))).2
      exact (measure_mono (s := {qr | badFn z qr}) fun _ hq ↦ hq.2).trans hspec
    · have hemp : {qr | badFn z qr} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun qr (hq : badFn z qr) ↦ hz hq.1
      rw [hemp, measure_empty]; exact bot_le
  have hmarkov := (discrete_markov_fail_measure_le νRow stepFn badFn hbad_le T 0).trans
    (trials_amp_bound n)
  let FailQ : Set (Fin T → Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :=
    {qs | ¬ runGood stepFn badFn T 0 qs}
  have hFailQ_meas : MeasurableSet FailQ := (Set.to_countable FailQ).measurableSet
  have hFail_tape : (coloringTapeMeasure n) (quantizeTape ⁻¹' FailQ) ≤ ENNReal.ofReal (1 / 4) := by
    have hmap := map_quantizeTape_eq n
    have h1 : ((coloringTapeMeasure n).map quantizeTape) FailQ =
        (coloringTapeMeasure n) (quantizeTape ⁻¹' FailQ) :=
      Measure.map_apply (measurable_quantizeTape n) hFailQ_meas
    rw [← h1, hmap]; exact hmarkov
  have hGood_real : (3 / 4 : ℝ) ≤ (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ)ᶜ := by
    have hFail_real : (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ) ≤ 1 / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hFail_tape
    have hprob : (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ)ᶜ =
        1 - (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ) := by
      rw [measureReal_def,
        prob_compl_eq_one_sub (hFailQ_meas.preimage (measurable_quantizeTape n)),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        measureReal_def]
    linarith
  refine hGood_real.trans (measureReal_mono fun tape hgood ↦ ?_)
  have hrg_state : ∀ (k : ℕ) {z : EuclideanSpace ℝ (Fin n)} (_ : z ∈ stdCube n)
      (qs : Fin k → Fin (coloringTrials n) → Fin (seedDim n) → ℤ),
      runGood stepFn badFn k z qs →
      runGood (fun w qr ↦ (axisOracleRound orc.query w qr).1)
        (fun w qr ↦ ¬ roundGeomProgress w (axisOracleRound orc.query w qr).1) k z qs := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact trivial
    | succ k ih =>
        intro z hz qs ⟨hnb0, htl⟩
        have hg0 : ¬ ¬ roundGeomProgress z (axisOracleRound orc.query z (qs 0)).1 :=
          fun hn ↦ hnb0 ⟨hz, hn⟩
        have hstep_eq : stepFn z (qs 0) = (axisOracleRound orc.query z (qs 0)).1 := rfl
        rw [hstep_eq] at htl
        have hz1 : (axisOracleRound orc.query z (qs 0)).1 ∈ stdCube n :=
          ((axisOracleRound_spec hK_closed hK_conv hK_sym hrK_pos hballK orc hz
            (fun _ ↦ hK_sub (tightCubeCoords z))).1 (qs 0)).1
        exact ⟨hg0, ih hz1 (fun j ↦ qs j.succ) htl⟩
  have hrg := hrg_state T (zero_mem_stdCube n) (quantizeTape tape)
    (Classical.not_not.mp hgood)
  have hdet := logLoopRun_det hK_closed hK_conv hK_sym hrK_pos hballK hK_sub orc T
    (zero_mem_stdCube n) (quantizeTape tape)
  have hcard0 : ((Finset.univ \ tightCubeCoords (0 : EuclideanSpace ℝ (Fin n))).card : ℝ) ≤
      (n : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hrem := (hdet.2.2.2 hrg).trans (mul_le_mul_of_nonneg_left hcard0 (by positivity))
  have hsign := signVector_of_rem_pow_logSteps hrem
  have hsign' : IsSignVector (oracleLogColoring orc.query tape).ofLp := by
    rw [oracleLogColoring_def, oracleLogColoringRun_def]; exact hsign
  exact ⟨hsign', (hmem_T tape).1.1⟩


end ConstructiveColorings

end ProbabilityTheory

end
