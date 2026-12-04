module

public import PaperLib.Probability.GaussianDiscrepancy.OracleLogColoring

/-!
# Polynomial-Query $O_\alpha(1)$-Blowup Shrinking-Body Coloring and Spencer's Theorem

Building on `PaperLib.Probability.GaussianDiscrepancy.OracleLogColoring`, this module proves
constructive randomized polynomial-query theorems for constant-blowup shrinking-body full colorings
and Spencer's $O(\sqrt{n})$ set-system discrepancy bound:

1. **Oracle-only $O_\alpha(1)$-blowup shrinking-body coloring
   (`ProbabilityTheory.oracleConstColoring_spec`,
   `ProbabilityTheory.oracleConstColoring_all_spec`)**: deterministically outputs a point in
   $(c_\alpha \cdot K) \cap [-1, 1]^n$ within `oracleColoringQueryBudget n`
   ($O(n^3 \log n \log \log n)$) oracle queries for every seed tape, and produces a full sign
   vector $y \in \{-1, 1\}^n$ with probability $\ge 3 / 4$.
2. **Constructive Spencer $O(\sqrt{n})$ set-system discrepancy coloring
   (`ProbabilityTheory.spencerPolytopeOracle`, `ProbabilityTheory.oracleSpencerColoring`,
   `ProbabilityTheory.oracleSpencerColoring_spec`)**: combines `polytopeSeparationOracle` on
   `spencerPolytope S` with `oracleConstColoring (1 / 5)`.

## Main declarations

- `ProbabilityTheory.oracleConstColoringRun`, `ProbabilityTheory.oracleConstColoring`,
  `ProbabilityTheory.oracleConstColoringQueries`,
  `ProbabilityTheory.oracleConstColoring_spec`,
  `ProbabilityTheory.oracleConstColoring_all_spec`: constructive $O_\alpha(1)$-blowup full
  colorings (both nonzero-subspace and all-subspaces formulations).
- `ProbabilityTheory.spencerPolytopeOracle`, `ProbabilityTheory.oracleSpencerColoring`,
  `ProbabilityTheory.oracleSpencerColoringQueries`,
  `ProbabilityTheory.oracleSpencerColoring_spec`: constructive Spencer $O(\sqrt{n})$ coloring.
-/

public section

open Discrepancy MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

section ConstAndSpencer

/-- Guarded single-round step for $O_\alpha(1)$-blowup shrinking-body coloring. -/
noncomputable def constRoundStep {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (st : ℕ × EuclideanSpace ℝ (Fin n))
    (qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :
    (ℕ × EuclideanSpace ℝ (Fin n)) × ℕ :=
  let idx := st.1
  let y := st.2
  let m := (Finset.univ \ tightCubeCoords y).card
  if m = 0 then ((idx + 1, y), 0)
  else if m * 18000 ^ idx ≤ 17999 ^ idx * n then
    let sc : ℝ := ((m : ℝ) / (n : ℝ)) ^ α
    let r := axisOracleRound (fun q ↦ qfn (sc⁻¹ • q)) y qRow
    ((idx + 1, r.1), r.2)
  else ((idx + 1, y), 0)

/-- Definitional formula for `constRoundStep`. -/
theorem constRoundStep_def {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (st : ℕ × EuclideanSpace ℝ (Fin n))
    (qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :
    constRoundStep α qfn st qRow =
      let idx := st.1
      let y := st.2
      let m := (Finset.univ \ tightCubeCoords y).card
      if m = 0 then ((idx + 1, y), 0)
      else if m * 18000 ^ idx ≤ 17999 ^ idx * n then
        let sc : ℝ := ((m : ℝ) / (n : ℝ)) ^ α
        let r := axisOracleRound (fun q ↦ qfn (sc⁻¹ • q)) y qRow
        ((idx + 1, r.1), r.2)
      else ((idx + 1, y), 0) := by rfl

/-- Multi-round recursive $O_\alpha(1)$-blowup shrinking-body coloring loop. -/
noncomputable def constLoopRun {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n))) :
    ∀ (t : ℕ), ℕ × EuclideanSpace ℝ (Fin n) →
      (Fin t → Fin (coloringTrials n) → Fin (seedDim n) → ℤ) →
      EuclideanSpace ℝ (Fin n) × ℕ
  | 0, st, _ => (st.2, 0)
  | t + 1, st, qs =>
      let r0 := constRoundStep α qfn st (qs 0)
      let rest := constLoopRun α qfn t r0.1 (fun j ↦ qs j.succ)
      (rest.1, r0.2 + rest.2)

/-- Zero-step base formula for `constLoopRun`. -/
theorem constLoopRun_def {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (st : ℕ × EuclideanSpace ℝ (Fin n))
    (qs : Fin 0 → Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :
    constLoopRun α qfn 0 st qs = (st.2, 0) := by rfl

/-- Oracle-only $O_\alpha(1)$-blowup shrinking-body coloring run returning `(y, queryBound)`. -/
noncomputable def oracleConstColoringRun {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) : EuclideanSpace ℝ (Fin n) × ℕ :=
  constLoopRun α qfn (logColoringSteps n) (0, 0) (quantizeTape tape)

/-- Definitional formula for `oracleConstColoringRun`. -/
theorem oracleConstColoringRun_def {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) :
    oracleConstColoringRun α qfn tape =
      constLoopRun α qfn (logColoringSteps n) (0, 0) (quantizeTape tape) := by rfl

/-- Oracle-only $O_\alpha(1)$-blowup coloring output vector. -/
noncomputable def oracleConstColoring {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) : EuclideanSpace ℝ (Fin n) :=
  (oracleConstColoringRun α qfn tape).1

/-- Definitional formula for `oracleConstColoring`. -/
theorem oracleConstColoring_def {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) :
    oracleConstColoring α qfn tape = (oracleConstColoringRun α qfn tape).1 := by rfl

/-- Elementary separation-oracle query bound for `oracleConstColoring`. -/
noncomputable def oracleConstColoringQueries {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) : ℕ :=
  (oracleConstColoringRun α qfn tape).2

/-- Definitional formula for `oracleConstColoringQueries`. -/
theorem oracleConstColoringQueries_def {n : ℕ} (α : ℝ)
    (qfn : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n)))
    (tape : ColoringTape n) :
    oracleConstColoringQueries α qfn tape = (oracleConstColoringRun α qfn tape).2 := by rfl

private lemma constRoundStep_spec {n : ℕ} (hn_pos : 0 < n) {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    {rK : ℝ} (hrK_pos : 0 < rK) (hballK : closedBall (0 : EuclideanSpace ℝ (Fin n)) rK ⊆ K)
    (hK_sub : ∀ J : Finset (Fin n),
      0 < Module.finrank ℝ (axisParallelSubspace J) →
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
            (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K)))
    (orc : SeparationOracle K) (st : ℕ × EuclideanSpace ℝ (Fin n))
    (hy : st.2 ∈ stdCube n) :
    let νQ := (stdGaussian (EuclideanSpace ℝ (Fin (seedDim n)))).map quantizeVec
    let qα : ℝ := (17999 / 18000 : ℝ) ^ α
    (∀ qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ,
      let r := constRoundStep α orc.query st qRow
      r.1.1 = st.1 + 1 ∧
        r.1.2 ∈ stdCube n ∧
        (∃ z ∈ K, ∃ w : ℝ, 0 ≤ w ∧ w ≤ qα ^ st.1 ∧ r.1.2 - st.2 = w • z) ∧
        r.2 ≤ singleRoundOracleBudget n) ∧
      ((Finset.univ \ tightCubeCoords st.2).card * 18000 ^ st.1 ≤ 17999 ^ st.1 * n →
        (Measure.pi fun _ : Fin (coloringTrials n) ↦ νQ)
          {qRow | ¬ roundGeomProgress st.2 (constRoundStep α orc.query st qRow).1.2} ≤
          (ENNReal.ofReal (1 / 2)) ^ coloringTrials n) := by
  intro νQ qα
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := hballK (mem_closedBall_self hrK_pos.le)
  rcases st with ⟨idx, y⟩
  dsimp only at hy ⊢
  by_cases hm0 : (Finset.univ \ tightCubeCoords y).card = 0
  · refine ⟨fun qRow ↦ ?_, fun _ ↦ ?_⟩
    · simp only [constRoundStep, hm0, ↓reduceIte]
      exact ⟨trivial, hy, ⟨0, h0K, 0, le_rfl, by positivity, by simp⟩, Nat.zero_le _⟩
    · have hemp : {qRow : Fin (coloringTrials n) → Fin (seedDim n) → ℤ |
          ¬ roundGeomProgress y (constRoundStep α orc.query (idx, y) qRow).1.2} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun qRow hfail ↦ hfail <| by
          simp only [constRoundStep, hm0, ↓reduceIte, roundGeomProgress_def]
          norm_num
      rw [hemp, measure_empty]; exact bot_le
  · let m := (Finset.univ \ tightCubeCoords y).card
    by_cases hguard : (Finset.univ \ tightCubeCoords y).card * 18000 ^ idx ≤ 17999 ^ idx * n
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      let sc : ℝ := ((m : ℝ) / (n : ℝ)) ^ α
      have hsc_pos : 0 < sc := Real.rpow_pos_of_pos (div_pos hmR hnR) α
      have hsc_le : sc ≤ qα ^ idx := by
        have hrat_le : (m : ℝ) / (n : ℝ) ≤ (17999 / 18000 : ℝ) ^ idx := by
          rw [div_le_iff₀ hnR, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact_mod_cast hguard
        calc ((m : ℝ) / (n : ℝ)) ^ α
            ≤ ((17999 / 18000 : ℝ) ^ idx) ^ α :=
              Real.rpow_le_rpow (by positivity) hrat_le hα.le
          _ = qα ^ idx := by
              dsimp [qα]
              rw [← Real.rpow_natCast _ idx, ← Real.rpow_mul (by positivity),
                mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      let M := sc • K
      have hM_pre : M = (fun x : EuclideanSpace ℝ (Fin n) ↦ sc⁻¹ • x) ⁻¹' K := by
        ext x
        refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨sc⁻¹ • x, hx, smul_inv_smul₀ hsc_pos.ne' x⟩⟩
        change sc⁻¹ • x ∈ K; rwa [← hzx, inv_smul_smul₀ hsc_pos.ne']
      have hM_closed : IsClosed M := hM_pre ▸ hK_closed.preimage (continuous_const_smul sc⁻¹)
      have hM_conv : Convex ℝ M := hK_conv.smul sc
      have hM_sym : ∀ x ∈ M, -x ∈ M := fun _ ⟨z, hz, hzx⟩ ↦
        ⟨-z, hK_sym z hz, by rw [← hzx]; exact smul_neg sc z⟩
      have hballM : closedBall (0 : EuclideanSpace ℝ (Fin n)) (sc * rK) ⊆ M := fun x hx ↦ by
        rw [hM_pre]; refine hballK ?_
        rw [mem_closedBall_zero_iff] at hx ⊢
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsc_pos, inv_mul_le_iff₀ hsc_pos]
        exact hx
      let orcM : SeparationOracle M := orc.smul hsc_pos
      have hqM : orcM.query = fun q ↦ orc.query (sc⁻¹ • q) := funext (orc.smul_query hsc_pos)
      have hsubM : 0 < m →
          Real.exp (-(Module.finrank ℝ (axisParallelSubspace (tightCubeCoords y)) : ℝ) / 500) ≤
            (stdGaussian (axisParallelSubspace (tightCubeCoords y))).real
              ((Subtype.val : axisParallelSubspace (tightCubeCoords y) → _) ⁻¹' M) := fun _ ↦ by
        have hdim_pos : 0 < Module.finrank ℝ (axisParallelSubspace (tightCubeCoords y)) := by
          rw [finrank_axisParallelSubspace]; exact hm_pos
        have hg := hK_sub (tightCubeCoords y) hdim_pos
        have hfr : (Module.finrank ℝ (axisParallelSubspace (tightCubeCoords y)) : ℝ) = (m : ℝ) := by
          rw [finrank_axisParallelSubspace]
        simpa [M, sc, hfr] using hg
      obtain ⟨hdet, hprob⟩ := axisOracleRound_spec hM_closed hM_conv hM_sym
        (mul_pos hsc_pos hrK_pos) hballM orcM hy hsubM
      rw [hqM] at hdet hprob
      refine ⟨fun qRow ↦ ?_, fun _ ↦ ?_⟩
      · simp only [constRoundStep, hm0, hguard, ↓reduceIte]
        obtain ⟨hC, ⟨z, hzK, hdz⟩, hcnt⟩ := hdet qRow
        dsimp only [sc, m] at hdz ⊢
        exact ⟨trivial, hC, ⟨z, hzK, sc, hsc_pos.le, hsc_le, hdz.symm⟩, hcnt⟩
      · simp only [constRoundStep, hm0, hguard, ↓reduceIte]
        exact hprob
    · refine ⟨fun qRow ↦ ?_, fun hg ↦ (hguard hg).elim⟩
      simp only [constRoundStep, hm0, hguard, ↓reduceIte]
      exact ⟨trivial, hy, ⟨0, h0K, 0, le_rfl, by positivity, by simp⟩, Nat.zero_le _⟩

private lemma constLoopRun_det {n : ℕ} (hn_pos : 0 < n) {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    {rK : ℝ} (hrK_pos : 0 < rK) (hballK : closedBall (0 : EuclideanSpace ℝ (Fin n)) rK ⊆ K)
    (hK_sub : ∀ J : Finset (Fin n),
      0 < Module.finrank ℝ (axisParallelSubspace J) →
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
            (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K)))
    (orc : SeparationOracle K) :
    ∀ (t : ℕ) {st : ℕ × EuclideanSpace ℝ (Fin n)} (_ : st.2 ∈ stdCube n)
      (qs : Fin t → Fin (coloringTrials n) → Fin (seedDim n) → ℤ),
      let res := constLoopRun α orc.query t st qs
      let qα : ℝ := (17999 / 18000 : ℝ) ^ α
      res.1 ∈ stdCube n ∧
        (∃ (w : Fin t → ℝ) (z : Fin t → EuclideanSpace ℝ (Fin n)),
          (∀ s : Fin t, 0 ≤ w s) ∧ (∀ s : Fin t, z s ∈ K) ∧
            (∑ s : Fin t, w s) ≤ (∑ j ∈ Finset.range t, qα ^ (st.1 + j)) ∧
            res.1 = st.2 + ∑ s : Fin t, w s • z s) ∧
        res.2 ≤ t * singleRoundOracleBudget n ∧
        (runGood (fun s qr ↦ (constRoundStep α orc.query s qr).1)
          (fun s qr ↦ ¬ roundGeomProgress s.2 (constRoundStep α orc.query s qr).1.2) t st qs →
          ((Finset.univ \ tightCubeCoords res.1).card : ℝ) ≤
            (17999 / 18000 : ℝ) ^ t * ((Finset.univ \ tightCubeCoords st.2).card : ℝ))
  | 0, st, hy, _ =>
      ⟨hy, ⟨Fin.elim0, Fin.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0,
        by simp, by simp [constLoopRun]⟩,
        Nat.zero_le _, fun _ ↦ by simp [constLoopRun]⟩
  | t + 1, st, hy, qs => by
      have hr0 := (constRoundStep_spec hn_pos hα hK_closed hK_conv hK_sym hrK_pos hballK
        hK_sub orc st hy).1 (qs 0)
      obtain ⟨hidx0, hC0, ⟨z0, hz0_K, w0, hw0_nn, hw0_le, hdz0⟩, hcnt0⟩ := hr0
      obtain ⟨hC_rest, ⟨w_rest, z_rest, hw_nn, hz_K, hw_sum, hsum_eq⟩, hcnt_rest, hgood_rest⟩ :=
        constLoopRun_det hn_pos hα hK_closed hK_conv hK_sym hrK_pos hballK hK_sub orc t hC0
          (fun j ↦ qs j.succ)
      dsimp only [constLoopRun]
      refine ⟨hC_rest, ⟨Fin.cons w0 w_rest, Fin.cons z0 z_rest,
        fun s ↦ Fin.cases hw0_nn hw_nn s, fun s ↦ Fin.cases hz0_K hz_K s, ?_, ?_⟩, ?_, fun hg ↦ ?_⟩
      · rw [hidx0] at hw_sum
        rw [Fin.sum_univ_succ, Finset.sum_range_succ']
        simp only [Fin.cons_zero, Fin.cons_succ, add_zero]
        have heq_sum : (∑ k ∈ Finset.range t, ((17999 / 18000 : ℝ) ^ α) ^ (st.1 + (k + 1))) =
            ∑ j ∈ Finset.range t, ((17999 / 18000 : ℝ) ^ α) ^ (st.1 + 1 + j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring_nf
        rw [heq_sum]; linarith
      · rw [Fin.sum_univ_succ, hsum_eq]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hdz0]; abel
      · calc (constRoundStep α orc.query st (qs 0)).2 +
              (constLoopRun α orc.query t (constRoundStep α orc.query st (qs 0)).1
                (fun j ↦ qs j.succ)).2
            ≤ singleRoundOracleBudget n + t * singleRoundOracleBudget n :=
              Nat.add_le_add hcnt0 hcnt_rest
          _ = (t + 1) * singleRoundOracleBudget n := by ring
      · obtain ⟨hg0, hg_tl⟩ := (runGood_succ _ _ _ _ _).mp hg
        have hp0 : roundGeomProgress st.2 (constRoundStep α orc.query st (qs 0)).1.2 :=
          Classical.not_not.mp hg0
        rw [roundGeomProgress_def] at hp0
        calc ((Finset.univ \ tightCubeCoords
              (constLoopRun α orc.query t (constRoundStep α orc.query st (qs 0)).1
                (fun j ↦ qs j.succ)).1).card : ℝ)
            ≤ (17999 / 18000 : ℝ) ^ t *
                ((Finset.univ \ tightCubeCoords
                  (constRoundStep α orc.query st (qs 0)).1.2).card : ℝ) := hgood_rest hg_tl
          _ ≤ (17999 / 18000 : ℝ) ^ t *
                ((17999 / 18000 : ℝ) * ((Finset.univ \ tightCubeCoords st.2).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hp0 (by positivity)
          _ = (17999 / 18000 : ℝ) ^ (t + 1) * ((Finset.univ \ tightCubeCoords st.2).card : ℝ) := by
              rw [pow_succ']; ring

private lemma const_full_ball_and_det {n : ℕ} (hn_pos : 0 < n) {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      0 < Module.finrank ℝ (axisParallelSubspace J) →
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
            (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K)))
    (orc : SeparationOracle K) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.exp (-(n : ℝ) / 500)) ⊆ K ∧
      ∀ tape : ColoringTape n,
        oracleConstColoring α orc.query tape ∈ (constColoringBlowup α • K) ∩ stdCube n ∧
          oracleConstColoringQueries α orc.query tape ≤ oracleColoringQueryBudget n := by
  have hK_full_gauss : Real.exp (-(n : ℝ) / 500) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K := by
    have hdim0 : 0 < Module.finrank ℝ (axisParallelSubspace (∅ : Finset (Fin n))) := by
      rw [finrank_axisParallelSubspace]; simpa using hn_pos
    have h0 := hK_sub ∅ hdim0
    rw [finrank_axisParallelSubspace, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin,
      div_self (by exact_mod_cast hn_pos.ne'), Real.one_rpow, one_smul] at h0
    let iso0 : axisParallelSubspace (∅ : Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ ⟨x, mem_axisParallelSubspace_iff.mpr fun _ hi ↦
          False.elim (Finset.notMem_empty _ hi)⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    have hiso : (stdGaussian (axisParallelSubspace (∅ : Finset (Fin n)))).real
        ((Subtype.val : axisParallelSubspace ∅ → _) ⁻¹' K) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real K := by
      rw [← map_linearIsometryEquiv_stdGaussian iso0, measureReal_def, measureReal_def,
        Measure.map_apply iso0.continuous.measurable hK_closed.measurableSet]; rfl
    rwa [hiso] at h0
  let rK : ℝ := Real.exp (-(n : ℝ) / 500)
  have hrK_pos : 0 < rK := Real.exp_pos _
  have hballK := closedBall_subset_of_stdGaussian_real_ge hK_closed hK_conv hK_sym hrK_pos
    hK_full_gauss
  refine ⟨hballK, fun tape ↦ ?_⟩
  let T := logColoringSteps n
  let cα := constColoringBlowup α
  have hc_pos : 0 < cα := constColoringBlowup_pos hα
  let qα : ℝ := (17999 / 18000 : ℝ) ^ α
  have hq_pos : 0 < qα := by positivity
  have hq_lt1 : qα < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hα
  obtain ⟨hC, ⟨w, z, hw_nn, hz_K, hw_sum, hy_eq⟩, hcnt, _⟩ :=
    constLoopRun_det hn_pos hα hK_closed hK_conv hK_sym hrK_pos hballK hK_sub orc T
      (st := (0, 0)) (zero_mem_stdCube n) (quantizeTape tape)
  have hgeom_c : (∑ j ∈ Finset.range T, qα ^ (0 + j)) ≤ cα := by
    simp only [zero_add]; rw [geom_sum_eq hq_lt1.ne]; dsimp [cα]; rw [constColoringBlowup_def]
    have h1 : qα - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
    have h2 : 1 - qα ≠ 0 := sub_ne_zero.mpr hq_lt1.ne'
    rw [show (qα ^ T - 1) / (qα - 1) = (1 - qα ^ T) / (1 - qα) by field_simp [h1, h2]; ring,
      ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_pos.le T))
      (sub_pos.mpr hq_lt1).le
  have hsum_le_c : (∑ s : Fin T, w s) ≤ cα := hw_sum.trans hgeom_c
  let wPad : Fin (T + 1) → ℝ := Fin.cons (1 - (∑ s : Fin T, w s) / cα) (fun s ↦ w s / cα)
  let zPad : Fin (T + 1) → EuclideanSpace ℝ (Fin n) := Fin.cons 0 z
  have hcomb_K : (∑ i : Fin (T + 1), wPad i • zPad i) ∈ K :=
    hK_conv.sum_mem
      (fun i _ ↦ Fin.cases (sub_nonneg.mpr ((div_le_one hc_pos).mpr hsum_le_c))
        (fun s ↦ div_nonneg (hw_nn s) hc_pos.le) i)
      (by rw [Fin.sum_univ_succ]; simp only [wPad, Fin.cons_zero, Fin.cons_succ];
          rw [← Finset.sum_div]; ring)
      (fun i _ ↦ Fin.cases h0K hz_K i)
  have hy_cK : (constLoopRun α orc.query T (0, 0) (quantizeTape tape)).1 ∈ cα • K := by
    refine ⟨∑ i : Fin (T + 1), wPad i • zPad i, hcomb_K, ?_⟩
    dsimp only
    rw [Fin.sum_univ_succ]
    simp only [wPad, zPad, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add,
      Finset.smul_sum, hy_eq]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hc_pos.ne']
  rw [oracleConstColoring_def, oracleConstColoringQueries_def, oracleConstColoringRun_def,
    oracleColoringQueryBudget_def]
  exact ⟨⟨hy_cK, hC⟩, hcnt⟩

private lemma oracleConstColoring_spec_zero (α : ℝ)
    {K : Set (EuclideanSpace ℝ (Fin 0))} (h0K : (0 : EuclideanSpace ℝ (Fin 0)) ∈ K)
    (qfn : EuclideanSpace ℝ (Fin 0) → Option (EuclideanSpace ℝ (Fin 0))) :
    (∀ tape : ColoringTape 0,
      oracleConstColoring α qfn tape ∈ (constColoringBlowup α • K) ∩ stdCube 0 ∧
        oracleConstColoringQueries α qfn tape ≤ oracleColoringQueryBudget 0) ∧
      (3 / 4 : ℝ) ≤
        (coloringTapeMeasure 0).real
          {tape : ColoringTape 0 |
            IsSignVector (oracleConstColoring α qfn tape).ofLp ∧
              oracleConstColoring α qfn tape ∈ constColoringBlowup α • K} := by
  have hzero_all : ∀ tape : ColoringTape 0,
      oracleConstColoring α qfn tape = 0 ∧
        oracleConstColoringQueries α qfn tape = 0 := fun tape ↦ by
    rw [oracleConstColoring_def, oracleConstColoringQueries_def, oracleConstColoringRun_def]
    have h0_eq : ∀ (t idx : ℕ) (qs : Fin t → Fin (coloringTrials 0) → Fin (seedDim 0) → ℤ),
        constLoopRun α qfn t (idx, 0) qs = (0, 0) := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
          intro idx qs
          have hm0 : (Finset.univ \ tightCubeCoords (0 : EuclideanSpace ℝ (Fin 0))).card = 0 :=
            by simp
          simp only [constLoopRun, constRoundStep, hm0, ↓reduceIte, zero_add]
          exact ih (idx + 1) (fun j ↦ qs j.succ)
    have h := h0_eq (logColoringSteps 0) 0 (quantizeTape tape)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨fun tape ↦ ?_, ?_⟩
  · rw [(hzero_all tape).1, (hzero_all tape).2]
    exact ⟨⟨⟨0, h0K, by dsimp only; exact smul_zero _⟩, zero_mem_stdCube 0⟩, Nat.zero_le _⟩
  · have huniv : {tape : ColoringTape 0 |
        IsSignVector (oracleConstColoring α qfn tape).ofLp ∧
          oracleConstColoring α qfn tape ∈ constColoringBlowup α • K} = univ :=
      Set.eq_univ_iff_forall.mpr fun tape ↦ by
        change IsSignVector _ ∧ _
        rw [(hzero_all tape).1]
        exact ⟨fun i ↦ i.elim0, ⟨0, h0K, by dsimp only; exact smul_zero _⟩⟩
    rw [huniv, probReal_univ]; norm_num

/-- **Constructive Polynomial-Query Constant-Blowup Shrinking-Body Full Coloring**:
for $\alpha > 0$, nonempty closed convex origin-symmetric $K \subseteq \mathbb{R}^n$ satisfying
$\gamma_U((\dim(U) / n)^\alpha K \cap U) \ge e^{-\dim(U) / 500}$ on every nonzero axis-parallel
subspace $U$, and separation oracle `orc`, `oracleConstColoring α orc.query` deterministically
outputs a point in $(c_\alpha \cdot K) \cap [-1, 1]^n$ within `oracleColoringQueryBudget n`
($O(n^3 \log n \log \log n)$) oracle queries for every seed tape, and outputs a full sign vector
$y \in \{-1, 1\}^n$ with probability $\ge 3 / 4$. -/
theorem oracleConstColoring_spec {n : ℕ} {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      0 < Module.finrank ℝ (axisParallelSubspace J) →
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
            (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K)))
    (orc : SeparationOracle K) :
    (∀ tape : ColoringTape n,
      oracleConstColoring α orc.query tape ∈ (constColoringBlowup α • K) ∩ stdCube n ∧
        oracleConstColoringQueries α orc.query tape ≤ oracleColoringQueryBudget n) ∧
      (3 / 4 : ℝ) ≤
        (coloringTapeMeasure n).real
          {tape : ColoringTape n |
            IsSignVector (oracleConstColoring α orc.query tape).ofLp ∧
              oracleConstColoring α orc.query tape ∈ constColoringBlowup α • K} := by
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    obtain ⟨z₀, hz₀⟩ := hK_ne
    simpa using hK_conv hz₀ (hK_sym z₀ hz₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact oracleConstColoring_spec_zero α h0K orc.query
  · obtain ⟨hballK, hdet_all⟩ :=
      const_full_ball_and_det hn_pos hα h0K hK_closed hK_conv hK_sym hK_sub orc
    let rK : ℝ := Real.exp (-(n : ℝ) / 500)
    have hrK_pos : 0 < rK := Real.exp_pos _
    let T := logColoringSteps n
    refine ⟨hdet_all, ?_⟩
    let νRow := Measure.pi fun _ : Fin (coloringTrials n) ↦
      (stdGaussian (EuclideanSpace ℝ (Fin (seedDim n)))).map quantizeVec
    let validSt : (ℕ × EuclideanSpace ℝ (Fin n)) → Prop := fun st ↦
      st.2 ∈ stdCube n ∧
        (Finset.univ \ tightCubeCoords st.2).card * 18000 ^ st.1 ≤ 17999 ^ st.1 * n
    let stepFn := fun (st : ℕ × EuclideanSpace ℝ (Fin n)) qr ↦
      (constRoundStep α orc.query st qr).1
    let badFn := fun (st : ℕ × EuclideanSpace ℝ (Fin n)) qr ↦
      validSt st ∧ ¬ roundGeomProgress st.2 (constRoundStep α orc.query st qr).1.2
    have hbad_le : ∀ st, νRow {qr | badFn st qr} ≤ (ENNReal.ofReal (1 / 2)) ^ coloringTrials n :=
      fun st ↦ by
        by_cases hv : validSt st
        · have hspec := (constRoundStep_spec hn_pos hα hK_closed hK_conv hK_sym hrK_pos hballK
            hK_sub orc st hv.1).2 hv.2
          exact (measure_mono (s := {qr | badFn st qr}) fun _ hq ↦ hq.2).trans hspec
        · have hemp : {qr | badFn st qr} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun qr (hq : badFn st qr) ↦ hv hq.1
          rw [hemp, measure_empty]; exact bot_le
    have hmarkov := (discrete_markov_fail_measure_le νRow stepFn badFn hbad_le T (0, 0)).trans
      (trials_amp_bound n)
    let FailQ : Set (Fin T → Fin (coloringTrials n) → Fin (seedDim n) → ℤ) :=
      {qs | ¬ runGood stepFn badFn T (0, 0) qs}
    have hFailQ_meas : MeasurableSet FailQ := (Set.to_countable FailQ).measurableSet
    have hFail_tape :
        (coloringTapeMeasure n) (quantizeTape ⁻¹' FailQ) ≤ ENNReal.ofReal (1 / 4) := by
      have h1 : ((coloringTapeMeasure n).map quantizeTape) FailQ =
          (coloringTapeMeasure n) (quantizeTape ⁻¹' FailQ) :=
        Measure.map_apply (measurable_quantizeTape n) hFailQ_meas
      rw [← h1, map_quantizeTape_eq n]; exact hmarkov
    have hGood_real : (3 / 4 : ℝ) ≤ (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ)ᶜ := by
      have hFail_real : (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ) ≤ 1 / 4 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hFail_tape
      have hprob : (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ)ᶜ =
          1 - (coloringTapeMeasure n).real (quantizeTape ⁻¹' FailQ) := by
        rw [measureReal_def, prob_compl_eq_one_sub (hFailQ_meas.preimage (measurable_quantizeTape
          n)), ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
          measureReal_def]
      linarith
    refine hGood_real.trans (measureReal_mono fun tape hgood ↦ ?_)
    have hrg_state : ∀ (k : ℕ) {st : ℕ × EuclideanSpace ℝ (Fin n)} (_ : validSt st)
        (qs : Fin k → Fin (coloringTrials n) → Fin (seedDim n) → ℤ),
        runGood stepFn badFn k st qs →
        runGood (fun s qr ↦ (constRoundStep α orc.query s qr).1)
          (fun s qr ↦ ¬ roundGeomProgress s.2 (constRoundStep α orc.query s qr).1.2) k st qs := by
      intro k
      induction k with
      | zero => intro _ _ _ _; exact (runGood_zero _ _ _ _).mpr trivial
      | succ k ih =>
          intro st hv qs hrg_k
          obtain ⟨hnb0, htl⟩ := (runGood_succ _ _ _ _ _).mp hrg_k
          have hg0 : ¬ ¬ roundGeomProgress st.2 (constRoundStep α orc.query st (qs 0)).1.2 :=
            fun hn ↦ hnb0 ⟨hv, hn⟩
          have hstep_eq : stepFn st (qs 0) = (constRoundStep α orc.query st (qs 0)).1 := rfl
          rw [hstep_eq] at htl
          have hr0 := (constRoundStep_spec hn_pos hα hK_closed hK_conv hK_sym hrK_pos hballK
            hK_sub orc st hv.1).1 (qs 0)
          have hv1 : validSt (constRoundStep α orc.query st (qs 0)).1 := by
            refine ⟨hr0.2.1, ?_⟩
            have hp0 : roundGeomProgress st.2 (constRoundStep α orc.query st (qs 0)).1.2 :=
              Classical.not_not.mp hg0
            rw [roundGeomProgress_def] at hp0
            have hnat1 : (Finset.univ \ tightCubeCoords
                (constRoundStep α orc.query st (qs 0)).1.2).card * 18000 ≤
                17999 * (Finset.univ \ tightCubeCoords st.2).card := by
              have hr_ineq : ((Finset.univ \ tightCubeCoords
                  (constRoundStep α orc.query st (qs 0)).1.2).card : ℝ) * 18000 ≤
                  17999 * ((Finset.univ \ tightCubeCoords st.2).card : ℝ) := by linarith
              exact_mod_cast hr_ineq
            rw [hr0.1, pow_succ]
            calc (Finset.univ \ tightCubeCoords
                    (constRoundStep α orc.query st (qs 0)).1.2).card * (18000 ^ st.1 * 18000)
                = ((Finset.univ \ tightCubeCoords
                    (constRoundStep α orc.query st (qs 0)).1.2).card * 18000) *
                    18000 ^ st.1 := by
                  ring
              _ ≤ (17999 * (Finset.univ \ tightCubeCoords st.2).card) * 18000 ^ st.1 :=
                  Nat.mul_le_mul_right _ hnat1
              _ = 17999 * ((Finset.univ \ tightCubeCoords st.2).card * 18000 ^ st.1) := by ring
              _ ≤ 17999 * (17999 ^ st.1 * n) := Nat.mul_le_mul_left 17999 hv.2
              _ = 17999 ^ (st.1 + 1) * n := by rw [pow_succ']; ring
          exact (runGood_succ _ _ _ _ _).mpr ⟨hg0, ih hv1 (fun j ↦ qs j.succ) htl⟩
    have hv0 : validSt (0, 0) :=
      ⟨zero_mem_stdCube n, by
        simpa using (Finset.card_le_univ (Finset.univ \
          tightCubeCoords (0 : EuclideanSpace ℝ (Fin n)))).trans_eq (Fintype.card_fin n)⟩
    have hrg := hrg_state T hv0 (quantizeTape tape) (Classical.not_not.mp hgood)
    have hdet := constLoopRun_det hn_pos hα hK_closed hK_conv hK_sym hrK_pos hballK hK_sub orc T
      (st := (0, 0)) (zero_mem_stdCube n) (quantizeTape tape)
    have hcard0 : ((Finset.univ \ tightCubeCoords (0 : EuclideanSpace ℝ (Fin n))).card : ℝ) ≤
        (n : ℝ) := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hrem := (hdet.2.2.2 hrg).trans (mul_le_mul_of_nonneg_left hcard0 (by positivity))
    have hsign := signVector_of_rem_pow_logSteps hrem
    have hsign' : IsSignVector (oracleConstColoring α orc.query tape).ofLp := by
      rw [oracleConstColoring_def, oracleConstColoringRun_def]; exact hsign
    exact ⟨hsign', (hdet_all tape).1.1⟩

/-- All-subspaces formulation of `oracleConstColoring_spec` with neither `K.Nonempty` nor `0 < n`
assumed separately ($J = \mathrm{univ}$ has $\dim U = 0$, forcing $K \ne \emptyset$ via
$0^\alpha = 0$). -/
theorem oracleConstColoring_all_spec {n : ℕ} {α : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_sub : ∀ J : Finset (Fin n),
      Real.exp (-(Module.finrank ℝ (axisParallelSubspace J) : ℝ) / 500) ≤
        (stdGaussian (axisParallelSubspace J)).real
          ((Subtype.val : axisParallelSubspace J → _) ⁻¹'
            (((Module.finrank ℝ (axisParallelSubspace J) : ℝ) / (n : ℝ)) ^ α • K)))
    (orc : SeparationOracle K) :
    (∀ tape : ColoringTape n,
      oracleConstColoring α orc.query tape ∈ (constColoringBlowup α • K) ∩ stdCube n ∧
        oracleConstColoringQueries α orc.query tape ≤ oracleColoringQueryBudget n) ∧
      (3 / 4 : ℝ) ≤
        (coloringTapeMeasure n).real
          {tape : ColoringTape n |
            IsSignVector (oracleConstColoring α orc.query tape).ofLp ∧
              oracleConstColoring α orc.query tape ∈ constColoringBlowup α • K} := by
  have hK_ne : K.Nonempty := by
    by_contra hemp
    have hJ := hK_sub Finset.univ
    have hfr0 : Module.finrank ℝ (axisParallelSubspace (Finset.univ : Finset (Fin n))) = 0 := by
      rw [finrank_axisParallelSubspace]; simp
    rw [hfr0, Nat.cast_zero, zero_div, Real.zero_rpow hα.ne',
      Set.not_nonempty_iff_eq_empty.mp hemp, Set.smul_set_empty, preimage_empty,
      measureReal_empty, neg_zero, zero_div, Real.exp_zero] at hJ
    linarith
  exact oracleConstColoring_spec hα hK_ne hK_closed hK_conv hK_sym (fun J _ ↦ hK_sub J) orc

/-- Explicit constraint-scanning separation oracle for `spencerPolytope S`. -/
noncomputable def spencerPolytopeOracle {n : ℕ} (S : Fin n → Finset (Fin n)) :
    SeparationOracle (spencerPolytope S) := by
  let u : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ S i then (1 : ℝ) else 0)
  have heq : (⋂ i ∈ (Finset.univ : Finset (Fin n)), gaussianStrip (u i) (100 * √(n : ℝ))) =
      spencerPolytope S := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, mem_gaussianStrip_iff,
      mem_spencerPolytope_iff]
    refine forall_congr' fun i ↦ ?_
    have hinner : ⟪u i, x⟫ = ∑ j ∈ S i, x.ofLp j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc ∑ j : Fin n, x.ofLp j * (if j ∈ S i then (1 : ℝ) else 0)
          = ∑ j ∈ S i, x.ofLp j * (if j ∈ S i then (1 : ℝ) else 0) :=
            (Finset.sum_subset (Finset.subset_univ (S i)) fun j _ hj ↦ by simp [hj]).symm
        _ = ∑ j ∈ S i, x.ofLp j := Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    rw [hinner]
  exact heq ▸ polytopeSeparationOracle Finset.univ u (fun _ ↦ 100 * √(n : ℝ))
    (fun _ _ ↦ by positivity)

/-- Randomized polynomial-time Spencer discrepancy coloring map. -/
noncomputable def oracleSpencerColoring {n : ℕ} (S : Fin n → Finset (Fin n))
    (tape : ColoringTape n) : EuclideanSpace ℝ (Fin n) :=
  oracleConstColoring (1 / 5) (spencerPolytopeOracle S).query tape

/-- Definitional formula for `oracleSpencerColoring`. -/
theorem oracleSpencerColoring_def {n : ℕ} (S : Fin n → Finset (Fin n))
    (tape : ColoringTape n) :
    oracleSpencerColoring S tape =
      oracleConstColoring (1 / 5) (spencerPolytopeOracle S).query tape := by rfl

/-- Elementary polytope-oracle query bound for `oracleSpencerColoring`. -/
noncomputable def oracleSpencerColoringQueries {n : ℕ} (S : Fin n → Finset (Fin n))
    (tape : ColoringTape n) : ℕ :=
  oracleConstColoringQueries (1 / 5) (spencerPolytopeOracle S).query tape

/-- Definitional formula for `oracleSpencerColoringQueries`. -/
theorem oracleSpencerColoringQueries_def {n : ℕ} (S : Fin n → Finset (Fin n))
    (tape : ColoringTape n) :
    oracleSpencerColoringQueries S tape =
      oracleConstColoringQueries (1 / 5) (spencerPolytopeOracle S).query tape := by rfl

/-- **Constructive Polynomial-Query Spencer $O(\sqrt{n})$ Discrepancy Theorem**:
for any $n$ subsets $S_1, \dots, S_n \subseteq \mathrm{Fin}\,n$, `oracleSpencerColoring S`
deterministically satisfies $|\sum_{j \in S_i} y_j| \le \mathrm{spencerConst}\sqrt{n}$ within
`oracleColoringQueryBudget n` ($O(n^3 \log n \log \log n)$) polytope separation queries for every
seed tape, and outputs a full sign vector $y \in \{-1, 1\}^n$ with probability $\ge 3 / 4$. -/
theorem oracleSpencerColoring_spec {n : ℕ} (S : Fin n → Finset (Fin n)) :
    (∀ tape : ColoringTape n,
      oracleSpencerColoring S tape ∈ stdCube n ∧
        (∀ i : Fin n, |∑ j ∈ S i, (oracleSpencerColoring S tape).ofLp j| ≤
          spencerConst * √(n : ℝ)) ∧
        oracleSpencerColoringQueries S tape ≤ oracleColoringQueryBudget n) ∧
      (3 / 4 : ℝ) ≤
        (coloringTapeMeasure n).real
          {tape : ColoringTape n |
            IsSignVector (oracleSpencerColoring S tape).ofLp ∧
              ∀ i : Fin n, |∑ j ∈ S i, (oracleSpencerColoring S tape).ofLp j| ≤
                spencerConst * √(n : ℝ)} := by
  have hp_closed : IsClosed (spencerPolytope S) := by
    rw [show spencerPolytope S = ⋂ i : Fin n, {x | |∑ j ∈ S i, x.ofLp j| ≤ 100 * √(n : ℝ)} by
      ext; simp]
    have hcont : ∀ i : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j ∈ S i, x.ofLp j) := fun _ ↦ by fun_prop
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp (hcont i)) continuous_const
  have hp_conv : Convex ℝ (spencerPolytope S) := fun x hx y hy a b ha hb hab ↦
    mem_spencerPolytope_iff.mpr fun i ↦ by
      have hxi := mem_spencerPolytope_iff.mp hx i
      have hyi := mem_spencerPolytope_iff.mp hy i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      exact (abs_add_le _ _).trans ((by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] :
        _ ≤ a * |∑ j ∈ S i, x.ofLp j| + b * |∑ j ∈ S i, y.ofLp j|).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hxi ha)
          (mul_le_mul_of_nonneg_left hyi hb)).trans_eq (by rw [← add_mul, hab, one_mul])))
  have hp_sym : ∀ x ∈ spencerPolytope S, -x ∈ spencerPolytope S := fun x hx ↦
    mem_spencerPolytope_iff.mpr fun i ↦ by
      simpa [Finset.sum_neg_distrib] using mem_spencerPolytope_iff.mp hx i
  have hp_ne : (spencerPolytope S).Nonempty := ⟨0, mem_spencerPolytope_iff.mpr fun _ ↦ by simp⟩
  obtain ⟨hall, hprob⟩ := oracleConstColoring_spec (by norm_num : (0 : ℝ) < 1 / 5)
    hp_ne hp_closed hp_conv hp_sym (stdGaussian_axisParallel_spencerPolytope_ge S)
    (spencerPolytopeOracle S)
  have hc_pos := constColoringBlowup_pos (by norm_num : (0 : ℝ) < 1 / 5)
  have hdisc_of_mem : ∀ y ∈ constColoringBlowup (1 / 5) • spencerPolytope S,
      ∀ i : Fin n, |∑ j ∈ S i, y.ofLp j| ≤ spencerConst * √(n : ℝ) := by
    rintro _ ⟨z, hzP, rfl⟩ i
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_mul, abs_of_pos hc_pos,
      spencerConst_def]
    calc constColoringBlowup (1 / 5) * |∑ j ∈ S i, z.ofLp j|
        ≤ constColoringBlowup (1 / 5) * (100 * √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (mem_spencerPolytope_iff.mp hzP i) hc_pos.le
      _ = 100 * constColoringBlowup (1 / 5) * √(n : ℝ) := by ring
  refine ⟨fun tape ↦ ?_, hprob.trans (measureReal_mono fun tape ht ↦ ?_)⟩
  · obtain ⟨⟨hmem, hC⟩, hcnt⟩ := hall tape
    rw [oracleSpencerColoring_def, oracleSpencerColoringQueries_def]
    exact ⟨hC, hdisc_of_mem _ hmem, hcnt⟩
  · obtain ⟨hsign, hmem⟩ := ht
    change IsSignVector _ ∧ _
    rw [oracleSpencerColoring_def]
    exact ⟨hsign, hdisc_of_mem _ hmem⟩

end ConstAndSpencer

end ProbabilityTheory

end
