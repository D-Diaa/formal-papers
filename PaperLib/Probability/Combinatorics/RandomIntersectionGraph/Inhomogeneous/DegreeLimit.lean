module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Inhomogeneous.BoundedPGF

/-!
# Inhomogeneous Random Intersection Graphs: Theorem A (Degree Limit under Finite Second Moment)

This module proves **Theorem A** (Bloznelis–Damarackas 2013, Theorem 1(ii); cited as Theorem A in
Bloznelis 2019, Section 1): for the inhomogeneous random intersection graph $G(P_1, P_2, n, m)$
with $m / n \to \beta > 0$, $\mathbb{E}[X_1^2] < \infty$, and $\mathbb{E}[Y_1] < \infty$, the
typical vertex degree distribution `inhomogeneousRIGDegreeLaw P₁ P₂ n m v` converges weakly in
`ProbabilityMeasure ℕ` (equivalently in total variation, singleton PMF, upper tails, and
`TendstoInDistribution`) to `inhomogeneousRIGLimitLaw P₁ P₂ β`.

## Proof outline

1. **Double-truncation PGF comparison** (`abs_pgf_inhomogeneousRIGDegreeLaw_sub_doubleTrunc_le`):
   using the canonical threshold space `inhomogeneousRIGProductMeasure P₁ P₂`, compare the
   original degree $d$ with the double-truncated degree $d^{(M, K)}$ (keeping $X_i \le M$ and
   $Y_j \le K$) via the union-bound event probability
   $$\mathbb{P}(d \ne d^{(M, K)}) \le \sqrt{m / n}\,b_1 \int_{x > M} x\,\mathrm{d}P_1 +
     P_2((K, \infty)) + \bigl(\int x^2\,\mathrm{d}P_1\bigr) b_1 \int_{y > K} y\,\mathrm{d}P_2,$$
   valid under $\mathbb{E}[X_1^2] < \infty$ and $\mathbb{E}[Y_1] < \infty$.
2. **Double-truncation continuity of the limit PGF**
   (`tendsto_pgf_inhomogeneousRIGLimitLaw_doubleTrunc`): as $M \to \infty$, the limit PGF for
   $(P_1^{(M)}, P_2^{(M)})$ converges to the limit PGF for $(P_1, P_2)$ by dominated convergence.
3. **Theorem A** (`tendsto_inhomogeneousRIGDegreeLaw` and corollaries): combine
   `tendsto_pgf_inhomogeneousRIGDegreeLaw_of_bounded` with Steps 1–2 via an $\varepsilon / 3$
   argument for every $t \in (0, 1)$, then invoke
   `tendsto_probabilityMeasure_nat_of_tendsto_pgf_Ioo` and `tfae_tendsto_probabilityMeasure_nat`.

## Main declarations

- `ProbabilityTheory.abs_pgf_inhomogeneousRIGDegreeLaw_sub_doubleTrunc_le`
- `ProbabilityTheory.tendsto_pgf_inhomogeneousRIGLimitLaw_doubleTrunc`
- `ProbabilityTheory.tendsto_inhomogeneousRIGDegreeLaw` (**Theorem A** in `ProbabilityMeasure ℕ`)
- `ProbabilityTheory.tendsto_tvDist_inhomogeneousRIGDegreeLaw`
- `ProbabilityTheory.tendsto_inhomogeneousRIGDegreeLaw_real_singleton`
- `ProbabilityTheory.tendsto_inhomogeneousRIGDegreeLaw_real_Ici`
- `ProbabilityTheory.tendsto_inhomogeneousRIGDegree_real_singleton`
- `ProbabilityTheory.tendsto_inhomogeneousRIGDegree_real_Ici`
- `ProbabilityTheory.tendstoInDistribution_inhomogeneousRIGDegree`
- `ProbabilityTheory.tendstoInDistribution_inhomogeneousRIGDegree_compoundSum`
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Double-Truncation PGF Bound and Continuity of the Limit Law -/

section DoubleTruncation

private lemma integrable_id_of_integrable_sq {P : Measure ℝ} [IsFiniteMeasure P]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) P) : Integrable (fun x : ℝ ↦ x) P :=
  (hX2.add (integrable_const (1 : ℝ))).mono' aestronglyMeasurable_id (ae_of_all _ fun x ↦ by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x])

/-- Finite second moment on `P₁` and finite first moment on `P₂` imply
`inhomogeneousRIGLimitLaw` is a probability measure. -/
theorem isProbabilityMeasure_inhomogeneousRIGLimitLaw_of_sq {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) P₁) (hY1 : Integrable (fun y : ℝ ↦ y) P₂)
    {β : ℝ} (hβ : 0 < β) : IsProbabilityMeasure (inhomogeneousRIGLimitLaw P₁ P₂ β) :=
  isProbabilityMeasure_inhomogeneousRIGLimitLaw hP₁ hP₂
    (integrable_id_of_integrable_sq hX2) hY1 hβ

private lemma truncMap_Iio_zero {P : Measure ℝ} (hP : P (Set.Iio 0) = 0) (M : ℝ) :
    (P.map fun x ↦ if x ≤ M then x else 0) (Set.Iio 0) = 0 := by
  have hm : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
    measurable_id.ite measurableSet_Iic measurable_const
  rw [Measure.map_apply hm measurableSet_Iio]
  refine measure_mono_null ?_ hP
  intro x hx; simp only [Set.mem_preimage, Set.mem_Iio] at hx ⊢
  split_ifs at hx with hle
  · exact hx
  · exact absurd hx (lt_irrefl 0)

private lemma truncMap_Ioi_zero {P : Measure ℝ} {M : ℝ} (hM : 0 ≤ M) :
    (P.map fun x ↦ if x ≤ M then x else 0) (Set.Ioi M) = 0 := by
  have hm : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
    measurable_id.ite measurableSet_Iic measurable_const
  rw [Measure.map_apply hm measurableSet_Ioi]
  have hempty : (fun x : ℝ ↦ if x ≤ M then x else 0) ⁻¹' Set.Ioi M = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    split_ifs with hle <;> linarith
  rw [hempty, measure_empty]

private lemma integrable_id_truncMap {P : Measure ℝ} (hP : P (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P) (M : ℝ) :
    Integrable (fun x : ℝ ↦ x) (P.map fun x ↦ if x ≤ M then x else 0) := by
  have hm : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
    measurable_id.ite measurableSet_Iic measurable_const
  have hnn : ∀ᵐ x ∂P, 0 ≤ x := by rw [ae_iff]; convert hP using 2; ext x; simp
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  refine h1.mono' hm.aestronglyMeasurable (hnn.mono fun x hx ↦ ?_)
  simp only [Function.comp_apply]
  split_ifs
  · rw [Real.norm_of_nonneg hx]
  · simpa using hx

/-- **Double-truncation PGF comparison**: truncating `P₁` at `M` and `P₂` at `K` changes
the degree PGF at any `t ∈ [0, 1]` by at most
$$\sqrt{m / n}\,b_1 \int_{x > M} x\,\mathrm{d}P_1 + P_2((K, \infty)) +
  \Bigl(\int x^2\,\mathrm{d}P_1\Bigr) b_1 \int_{y > K} y\,\mathrm{d}P_2,$$
requiring only $\mathbb{E}[X_1^2] < \infty$ and $\mathbb{E}[Y_1] < \infty$. -/
theorem abs_pgf_inhomogeneousRIGDegreeLaw_sub_doubleTrunc_le {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (hX1 : Integrable (fun x : ℝ ↦ x) P₁) (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) P₁)
    (hY1 : Integrable (fun y : ℝ ↦ y) P₂)
    (M K : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let P₁M : Measure ℝ := P₁.map fun x ↦ if x ≤ M then x else 0
    let P₂K : Measure ℝ := P₂.map fun y ↦ if y ≤ K then y else 0
    |TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ n m ⟨0, hn⟩) t -
        TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁M P₂K n m ⟨0, hn⟩) t| ≤
      Real.sqrt ((m : ℝ) / (n : ℝ)) * (∫ y : ℝ, y ∂P₂) *
          (∫ x : ℝ, (if M < x then x else 0) ∂P₁) +
        P₂.real (Set.Ioi K) +
        (∫ x : ℝ, x ^ 2 ∂P₁) * (∫ y : ℝ, y ∂P₂) *
          (∫ y : ℝ, (if K < y then y else 0) ∂P₂) := by
  intro P₁M P₂K
  obtain ⟨Ω, _, X, Y, U, P, hth, hX0_law, hY0_law⟩ :=
    exists_isInhomogeneousRIGThreshold P₁ P₂ hP₁ hP₂
  let _ := hth.isProbabilityMeasure
  let XM : ℕ → Ω → ℝ := truncUpperX X M
  let YK : ℕ → Ω → ℝ := truncUpperX Y K
  have htruncM_meas : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
    measurable_id.ite measurableSet_Iic measurable_const
  have htruncK_meas : Measurable (fun y : ℝ ↦ if y ≤ K then y else 0) :=
    measurable_id.ite measurableSet_Iic measurable_const
  have hP1M_eq : P.map (XM 0) = P₁M := by
    have hcomp : XM 0 = (fun x : ℝ ↦ if x ≤ M then x else 0) ∘ X 0 := rfl
    rw [hcomp, ← Measure.map_map htruncM_meas (hth.measurable_X 0), hX0_law.map_eq]
  have hP2K_eq : P.map (YK 0) = P₂K := by
    have hcomp : YK 0 = (fun y : ℝ ↦ if y ≤ K then y else 0) ∘ Y 0 := rfl
    rw [hcomp, ← Measure.map_map htruncK_meas (hth.measurable_Y 0), hY0_law.map_eq]
  have hth_M : IsInhomogeneousRIGThreshold XM Y U P := hth.truncUpper M
  have hth_MK : IsInhomogeneousRIGThreshold XM YK U P := by
    refine ⟨hth_M.isProbabilityMeasure, hth_M.measurable_X,
      fun j ↦ measurable_truncUpperX (hth_M.measurable_Y j) K, hth_M.measurable_U,
      hth_M.nonneg_X, fun j ω ↦ truncUpperX_nonneg (hth_M.nonneg_Y j ω),
      hth_M.identDistrib_X, fun j ↦ ?_, hth_M.hasLaw_U, ?_⟩
    · exact (hth_M.identDistrib_Y j).comp htruncK_meas
    · let g : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) → ℝ → ℝ :=
        Sum.rec (Sum.rec (fun _ ↦ id) (fun _ y ↦ if y ≤ K then y else 0)) (fun _ ↦ id)
      have hg : ∀ idx, Measurable (g idx) := by
        rintro ((i | j) | e)
        · exact measurable_id
        · exact htruncK_meas
        · exact measurable_id
      have hcomp := hth_M.iIndepFun.comp g hg
      convert hcomp using 1
      funext idx ω
      rcases idx with (i | j) | e <;> rfl
  let d : Ω → ℕ := inhomogeneousRIGDegree X Y U n m ⟨0, hn⟩
  let dMK : Ω → ℕ := inhomogeneousRIGDegree XM YK U n m ⟨0, hn⟩
  have hd_law : HasLaw d (inhomogeneousRIGDegreeLaw P₁ P₂ n m ⟨0, hn⟩) P := by
    simpa [hX0_law.map_eq, hY0_law.map_eq] using hth.hasLaw_inhomogeneousRIGDegree n m ⟨0, hn⟩
  have hdMK_law : HasLaw dMK (inhomogeneousRIGDegreeLaw P₁M P₂K n m ⟨0, hn⟩) P := by
    simpa [hP1M_eq, hP2K_eq] using hth_MK.hasLaw_inhomogeneousRIGDegree n m ⟨0, hn⟩
  have hpgf_sub :
      |TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ n m ⟨0, hn⟩) t -
        TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁M P₂K n m ⟨0, hn⟩) t| ≤
      P.real {ω | d ω ≠ dMK ω} := by
    rw [← hd_law.map_eq, ← hdMK_law.map_eq,
      TauCeti.Probability.pgf_map hd_law.aemeasurable,
      TauCeti.Probability.pgf_map hdMK_law.aemeasurable,
      TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
    have hd_meas : Measurable d :=
      measurable_inhomogeneousRIGDegree hth.measurable_X hth.measurable_Y hth.measurable_U
        n m ⟨0, hn⟩
    have hdMK_meas : Measurable dMK :=
      measurable_inhomogeneousRIGDegree hth_MK.measurable_X hth_MK.measurable_Y
        hth_MK.measurable_U n m ⟨0, hn⟩
    have hint1 : Integrable (fun ω ↦ t ^ d ω) P :=
      Integrable.of_bound (measurable_const.pow hd_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg ht0 _)]; exact pow_le_one₀ ht0 ht1)
    have hint2 : Integrable (fun ω ↦ t ^ dMK ω) P :=
      Integrable.of_bound (measurable_const.pow hdMK_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg ht0 _)]; exact pow_le_one₀ ht0 ht1)
    have hset : MeasurableSet {ω | d ω ≠ dMK ω} :=
      (measurableSet_eq_fun hd_meas hdMK_meas).compl
    rw [← integral_sub hint1 hint2]
    calc |∫ ω, (t ^ d ω - t ^ dMK ω) ∂P|
        ≤ ∫ ω, |t ^ d ω - t ^ dMK ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, {ω' | d ω' ≠ dMK ω'}.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P := by
          refine integral_mono (hint1.sub hint2).abs ((integrable_const (1 : ℝ)).indicator hset)
            fun ω ↦ ?_
          by_cases hEq : d ω = dMK ω
          · simp [hEq]
          · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ne_eq, hEq, not_false_eq_true,
              ↓reduceIte]
            have h1 : 0 ≤ t ^ d ω := pow_nonneg ht0 _
            have h2 : t ^ d ω ≤ 1 := pow_le_one₀ ht0 ht1
            have h3 : 0 ≤ t ^ dMK ω := pow_nonneg ht0 _
            have h4 : t ^ dMK ω ≤ 1 := pow_le_one₀ ht0 ht1
            rw [abs_le]; constructor <;> linarith
      _ = P.real {ω | d ω ≠ dMK ω} := by
          rw [integral_indicator_const _ hset, smul_eq_mul, mul_one]
  let E₁ : Set Ω := ⋃ i : Fin m,
    {ω | M < X i ω ∧ U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m}
  let E₂ : Set Ω := {ω | K < Y 0 ω}
  let E₃ : Set Ω := ⋃ i : Fin m, ⋃ j : Fin n,
    {ω | (j : ℕ) ≠ 0 ∧ K < Y j ω ∧
      U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m ∧
      U (i, j) ω < inhomogeneousEdgeProb (X i ω) (Y j ω) n m}
  have hsub_ev : {ω | d ω ≠ dMK ω} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro ω hne
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, E₂, E₃, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_exists, not_and, not_lt] at hnot
    obtain ⟨⟨hno1, hY0_le⟩, hno3⟩ := hnot
    apply hne
    suffices hns : (inhomogeneousRIGGraph X Y U n m ω).neighborSet ⟨0, hn⟩ =
        (inhomogeneousRIGGraph XM YK U n m ω).neighborSet ⟨0, hn⟩ by
      simp [d, dMK, inhomogeneousRIGDegree_def, hns]
    ext v
    simp only [SimpleGraph.mem_neighborSet, inhomogeneousRIGGraph_def,
      SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj, inhomogeneousBipartiteGraph_def,
      inhomogeneousThresholdBipartite_apply, decide_eq_true_eq]
    constructor
    · rintro ⟨hvne, i, h0, hv⟩
      have hXi_le : X i ω ≤ M := by
        by_contra hgt
        exact (not_lt.mpr (hno1 i (lt_of_not_ge hgt))) h0
      have hv_val : (v : ℕ) ≠ 0 := fun h0' ↦ hvne (Fin.ext h0'.symm)
      have hYv_le : Y v ω ≤ K := by
        by_contra hgt
        exact (not_lt.mpr (hno3 i v hv_val (lt_of_not_ge hgt) h0)) hv
      refine ⟨hvne, i, ?_, ?_⟩
      · simpa [XM, YK, truncUpperX_of_le hXi_le, truncUpperX_of_le hY0_le] using h0
      · simpa [XM, YK, truncUpperX_of_le hXi_le, truncUpperX_of_le hYv_le] using hv
    · rintro ⟨hvne, i, h0, hv⟩
      refine ⟨hvne, i, ?_, ?_⟩
      · exact h0.trans_le (inhomogeneousEdgeProb_mono
          (truncUpperX_le_self M (hth.nonneg_X i ω)) (truncUpperX_le_self K (hth.nonneg_Y 0 ω))
          (truncUpperX_nonneg (hth.nonneg_X i ω)) (truncUpperX_nonneg (hth.nonneg_Y 0 ω)))
      · exact hv.trans_le (inhomogeneousEdgeProb_mono
          (truncUpperX_le_self M (hth.nonneg_X i ω)) (truncUpperX_le_self K (hth.nonneg_Y v ω))
          (truncUpperX_nonneg (hth.nonneg_X i ω)) (truncUpperX_nonneg (hth.nonneg_Y v ω)))
  have hE1_le : P.real E₁ ≤
      Real.sqrt ((m : ℝ) / (n : ℝ)) * (∫ y : ℝ, y ∂P₂) *
        (∫ x : ℝ, (if M < x then x else 0) ∂P₁) := by
    have hterm_le : ∀ i : Fin m,
        P.real {ω | M < X i ω ∧ U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m} ≤
          (∫ x : ℝ, (if M < x then x else 0) ∂P₁) * (∫ y : ℝ, y ∂P₂) /
            Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      intro i
      have hsub :
          {ω | M < X i ω ∧ U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m} ⊆
          {ω | inhomogeneousBipartiteGraph (tailUpperX X M) Y U n m ω i ⟨0, hn⟩ = true} := by
        intro ω ⟨hgt, hu⟩
        simp only [Set.mem_ofPred_eq, inhomogeneousBipartiteGraph_def,
          inhomogeneousThresholdBipartite_apply, decide_eq_true_eq, tailUpperX_of_lt hgt]
        exact hu
      have hth_tail := hth.tailUpper M
      have hX_tail_int : Integrable (tailUpperX X M 0) P := by
        have h1P : Integrable (X 0) P := by
          have := integrable_map_measure (μ := P) (f := X 0) (g := fun x : ℝ ↦ x)
            aestronglyMeasurable_id (hth.measurable_X 0).aemeasurable
          rw [hX0_law.map_eq] at this
          exact this.mp hX1
        refine h1P.mono' (measurable_tailUpperX (hth.measurable_X 0) M).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (tailUpperX_nonneg (hth.nonneg_X 0 ω))]
        exact (tailUpperX_le_self M (hth.nonneg_X 0 ω))
      have hY_int : Integrable (Y 0) P := by
        have := integrable_map_measure (μ := P) (f := Y 0) (g := fun y : ℝ ↦ y)
          aestronglyMeasurable_id (hth.measurable_Y 0).aemeasurable
        rw [hY0_law.map_eq] at this
        exact this.mp hY1
      refine (measureReal_mono hsub).trans ((probReal_bipartiteEdge_le hth_tail hX_tail_int hY_int
        i ⟨0, hn⟩).trans_eq ?_)
      have hI1 :
          ∫ ω, tailUpperX X M 0 ω ∂P = ∫ x : ℝ, (if M < x then x else 0) ∂P₁ := by
        rw [← hX0_law.map_eq]
        exact (integral_map (hth.measurable_X 0).aemeasurable
          (measurable_id.ite measurableSet_Ioi measurable_const).aestronglyMeasurable).symm
      have hI2 : ∫ ω, Y 0 ω ∂P = ∫ y : ℝ, y ∂P₂ := by
        rw [← hY0_law.map_eq]
        exact (integral_map (hth.measurable_Y 0).aemeasurable
          (aestronglyMeasurable_id (μ := P.map (Y 0)))).symm
      rw [hI1, hI2]
    have hunion : P.real E₁ ≤ ∑ i : Fin m,
        P.real {ω | M < X i ω ∧ U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m} := by
      have : E₁ = ⋃ i ∈ (Finset.univ : Finset (Fin m)),
          {ω | M < X i ω ∧ U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m} := by
        ext ω; simp [E₁]
      rw [this]
      exact measureReal_biUnion_finset_le Finset.univ _
    refine hunion.trans ((Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_pos' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn_pos' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.sqrt_div hm_pos'.le, Real.sqrt_mul hn_pos'.le]
    have hsm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos'.le
    have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos').ne'
    field_simp [hsm_ne, hsn_ne]
    rw [hsm]; ring
  have hE2_eq : P.real E₂ = P₂.real (Set.Ioi K) := by
    rw [← hY0_law.map_eq, map_measureReal_apply (hth.measurable_Y 0) measurableSet_Ioi]
    rfl
  have hE3_le : P.real E₃ ≤
      (∫ x : ℝ, x ^ 2 ∂P₁) * (∫ y : ℝ, y ∂P₂) *
        (∫ y : ℝ, (if K < y then y else 0) ∂P₂) := by
    have hterm_le : ∀ (i : Fin m) (j : Fin n),
        P.real {ω | (j : ℕ) ≠ 0 ∧ K < Y j ω ∧
          U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m ∧
          U (i, j) ω < inhomogeneousEdgeProb (X i ω) (Y j ω) n m} ≤
          (∫ x : ℝ, x ^ 2 ∂P₁) * (∫ y : ℝ, y ∂P₂) *
            (∫ y : ℝ, (if K < y then y else 0) ∂P₂) / ((n : ℝ) * (m : ℝ)) := by
      intro i j
      by_cases hj0 : (j : ℕ) = 0
      · simp only [hj0, ne_eq, not_true_eq_false, false_and, Set.ofPred_false, measureReal_empty]
        have h1 : 0 ≤ ∫ x : ℝ, x ^ 2 ∂P₁ := integral_nonneg fun x ↦ sq_nonneg x
        have h2 : 0 ≤ ∫ y : ℝ, y ∂P₂ := by
          have hae : ∀ᵐ y ∂P₂, 0 ≤ y := by rw [ae_iff]; convert hP₂ using 2; ext y; simp
          exact integral_nonneg_of_ae hae
        have h3 : 0 ≤ ∫ y : ℝ, (if K < y then y else 0) ∂P₂ := by
          have hae : ∀ᵐ y ∂P₂, 0 ≤ y := by rw [ae_iff]; convert hP₂ using 2; ext y; simp
          exact integral_nonneg_of_ae (hae.mono fun y hy ↦ by
            simp only [Pi.zero_apply]; split_ifs <;> linarith)
        positivity
      · let f5 : Ω → ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
          fun ω ↦ ((X i ω, Y 0 ω, Y j ω), (U (i, 0) ω, U (i, j) ω))
        have h5_meas : Measurable f5 :=
          (((hth.measurable_X i).prodMk ((hth.measurable_Y 0).prodMk (hth.measurable_Y j))).prodMk
            ((hth.measurable_U (i, 0)).prodMk (hth.measurable_U (i, j))))
        let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
        have h5_law : P.map f5 = (P₁.prod (P₂.prod P₂)).prod (μU.prod μU) := by
          let idx : Fin 5 → (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) :=
            ![Sum.inl (Sum.inl (i : ℕ)), Sum.inl (Sum.inr 0), Sum.inl (Sum.inr (j : ℕ)),
              Sum.inr ((i : ℕ), 0), Sum.inr ((i : ℕ), (j : ℕ))]
          have hidx_inj : Function.Injective idx := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [idx, hj0, Ne.symm hj0] at hab ⊢
          let Z5 : Fin 5 → Ω → ℝ := fun a ω ↦ Sum.rec (Sum.rec X Y) U (idx a) ω
          have hZ5_ind : iIndepFun Z5 P := hth.iIndepFun.precomp hidx_inj
          have hZ5_meas : ∀ a : Fin 5, Measurable (Z5 a) := fun a ↦ by
            fin_cases a
            · exact hth.measurable_X i
            · exact hth.measurable_Y 0
            · exact hth.measurable_Y j
            · exact hth.measurable_U (i, 0)
            · exact hth.measurable_U (i, j)
          have hZ5_map : P.map (fun ω a ↦ Z5 a ω) = Measure.pi fun a : Fin 5 ↦ P.map (Z5 a) :=
            (iIndepFun_iff_map_fun_eq_pi_map fun a ↦ (hZ5_meas a).aemeasurable).mp hZ5_ind
          have hZ5_laws : (fun a : Fin 5 ↦ P.map (Z5 a)) = ![P₁, P₂, P₂, μU, μU] := by
            funext a
            fin_cases a
            · exact ((hth.hasLaw_X i).map_eq).trans hX0_law.map_eq
            · exact ((hth.hasLaw_Y 0).map_eq).trans hY0_law.map_eq
            · exact ((hth.hasLaw_Y j).map_eq).trans hY0_law.map_eq
            · exact (hth.hasLaw_U (i, 0)).map_eq
            · exact (hth.hasLaw_U (i, j)).map_eq
          let pack : (Fin 5 → ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ) :=
            fun v ↦ ((v 0, v 1, v 2), (v 3, v 4))
          have hpack_meas : Measurable pack := by fun_prop
          have hf5_comp : f5 = pack ∘ fun ω a ↦ Z5 a ω := by
            funext ω; simp [f5, pack, Z5, idx]
          rw [hf5_comp, ← Measure.map_map hpack_meas (measurable_pi_iff.mpr hZ5_meas), hZ5_map,
            hZ5_laws]
          let unpack : ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) → (Fin 5 → ℝ) :=
            fun z a ↦ match a with
              | ⟨0, _⟩ => z.1.1
              | ⟨1, _⟩ => z.1.2.1
              | ⟨2, _⟩ => z.1.2.2
              | ⟨3, _⟩ => z.2.1
              | ⟨4, _⟩ => z.2.2
          have hunpack_meas : Measurable unpack := by
            refine measurable_pi_iff.mpr fun a ↦ ?_
            fin_cases a <;> dsimp [unpack] <;> fun_prop
          let _ : ∀ a : Fin 5, SigmaFinite (![P₁, P₂, P₂, μU, μU] a) := fun a ↦ by
            fin_cases a <;> dsimp <;> infer_instance
          have hunpack_map :
              ((P₁.prod (P₂.prod P₂)).prod (μU.prod μU)).map unpack =
                Measure.pi ![P₁, P₂, P₂, μU, μU] := by
            symm
            refine Measure.pi_eq fun s hs ↦ ?_
            rw [Measure.map_apply hunpack_meas (MeasurableSet.univ_pi hs)]
            have hpre : unpack ⁻¹' Set.univ.pi s =
                ((s 0 ×ˢ (s 1 ×ˢ s 2)) ×ˢ (s 3 ×ˢ s 4)) := by
              ext ⟨⟨x, y0, yj⟩, ⟨u0, uj⟩⟩
              simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, unpack]
              constructor
              · intro h; exact ⟨⟨h 0, h 1, h 2⟩, h 3, h 4⟩
              · rintro ⟨⟨h0, h1, h2⟩, h3, h4⟩ a; fin_cases a <;> assumption
            rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
              Fin.prod_univ_five]
            simp [mul_assoc]
          have hleft : pack ∘ unpack = id := by funext ⟨⟨x, y0, yj⟩, ⟨u0, uj⟩⟩; rfl
          rw [← hunpack_map, Measure.map_map hpack_meas hunpack_meas, hleft, Measure.map_id]
        let S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
          {z | K < z.1.2.2 ∧ z.2.1 < inhomogeneousEdgeProb z.1.1 z.1.2.1 n m ∧
            z.2.2 < inhomogeneousEdgeProb z.1.1 z.1.2.2 n m}
        have hS : MeasurableSet S := by
          have hm1 : Measurable fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦
              inhomogeneousEdgeProb z.1.1 z.1.2.1 n m :=
            (measurable_inhomogeneousEdgeProb n m).comp
              (show Measurable fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦
                (z.1.1, z.1.2.1) by fun_prop)
          have hm2 : Measurable fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦
              inhomogeneousEdgeProb z.1.1 z.1.2.2 n m :=
            (measurable_inhomogeneousEdgeProb n m).comp
              (show Measurable fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦
                (z.1.1, z.1.2.2) by fun_prop)
          have hmyj :
              Measurable fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2.2 := by fun_prop
          have hmu0 :
              Measurable fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1 := by fun_prop
          have hmuj :
              Measurable fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2 := by fun_prop
          exact (measurableSet_lt measurable_const hmyj).inter
            ((measurableSet_lt hmu0 hm1).inter (measurableSet_lt hmuj hm2))
        have hpre : {ω | (j : ℕ) ≠ 0 ∧ K < Y j ω ∧
            U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m ∧
            U (i, j) ω < inhomogeneousEdgeProb (X i ω) (Y j ω) n m} = f5 ⁻¹' S := by
          ext ω; simp [S, f5, hj0]
        rw [hpre, ← map_measureReal_apply h5_meas hS, h5_law,
          ← integral_indicator_one hS,
          integral_prod (S.indicator (1 : ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) → ℝ))
            ((integrable_const (1 : ℝ)).indicator hS)]
        have hae3 :
            ∀ᵐ q ∂(P₁.prod (P₂.prod P₂)), 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 := by
          have hx : ∀ᵐ x ∂P₁, 0 ≤ x := by rw [ae_iff]; convert hP₁ using 2; ext x; simp
          have hy : ∀ᵐ y ∂P₂, 0 ≤ y := by rw [ae_iff]; convert hP₂ using 2; ext y; simp
          have h1 : ∀ᵐ q ∂(P₁.prod (P₂.prod P₂)), 0 ≤ q.1 :=
            (ae_map_iff measurable_fst.aemeasurable
              (measurableSet_le measurable_const measurable_id)).mp
              ((measurePreserving_fst (μ := P₁) (ν := P₂.prod P₂)).map_eq.symm ▸ hx)
          have h2 : ∀ᵐ q ∂(P₁.prod (P₂.prod P₂)), 0 ≤ q.2.1 :=
            (ae_map_iff (measurable_fst.comp measurable_snd).aemeasurable
              (measurableSet_le measurable_const measurable_id)).mp
              (((measurePreserving_fst (μ := P₂) (ν := P₂)).comp
                (measurePreserving_snd (μ := P₁) (ν := P₂.prod P₂))).map_eq.symm ▸ hy)
          have h3 : ∀ᵐ q ∂(P₁.prod (P₂.prod P₂)), 0 ≤ q.2.2 :=
            (ae_map_iff (measurable_snd.comp measurable_snd).aemeasurable
              (measurableSet_le measurable_const measurable_id)).mp
              (((measurePreserving_snd (μ := P₂) (ν := P₂)).comp
                (measurePreserving_snd (μ := P₁) (ν := P₂.prod P₂))).map_eq.symm ▸ hy)
          exact h1.and (h2.and h3)
        have hinner : ∀ᵐ q ∂(P₁.prod (P₂.prod P₂)),
            (∫ u : ℝ × ℝ,
                S.indicator (1 : ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (q, u) ∂(μU.prod μU)) ≤
              q.1 ^ 2 * q.2.1 * (if K < q.2.2 then q.2.2 else 0) / ((n : ℝ) * (m : ℝ)) :=
          hae3.mono fun ⟨x, y0, yj⟩ ⟨hx, hy0, hyj⟩ ↦ by
            by_cases hgt : K < yj
            · have hset_u : (fun u : ℝ × ℝ ↦
                  S.indicator (1 : ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
                    ((x, y0, yj), u)) =
                  (Set.Iio (inhomogeneousEdgeProb x y0 n m) ×ˢ
                    Set.Iio (inhomogeneousEdgeProb x yj n m)).indicator (fun _ ↦ (1 : ℝ)) := by
                funext u; simp [S, hgt, Set.indicator_apply]
              rw [hset_u, integral_indicator_const _ (measurableSet_Iio.prod measurableSet_Iio),
                smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
                ← measureReal_def, ← measureReal_def,
                uniformMeasure_zero_one_real_Iio (inhomogeneousEdgeProb_nonneg hx hy0)
                  (inhomogeneousEdgeProb_le_one x y0 n m),
                uniformMeasure_zero_one_real_Iio (inhomogeneousEdgeProb_nonneg hx hyj)
                  (inhomogeneousEdgeProb_le_one x yj n m)]
              simp only [hgt, ↓reduceIte]
              have h1 := inhomogeneousEdgeProb_le_mul_div_sqrt x y0 n m
              have h2 := inhomogeneousEdgeProb_le_mul_div_sqrt x yj n m
              have hnm_nn : 0 ≤ (n : ℝ) * (m : ℝ) := by positivity
              calc inhomogeneousEdgeProb x y0 n m * inhomogeneousEdgeProb x yj n m
                  ≤ (x * y0 / Real.sqrt ((n : ℝ) * (m : ℝ))) *
                      (x * yj / Real.sqrt ((n : ℝ) * (m : ℝ))) :=
                    mul_le_mul h1 h2 (inhomogeneousEdgeProb_nonneg hx hyj) (by positivity)
                _ = x ^ 2 * y0 * yj / (Real.sqrt ((n : ℝ) * (m : ℝ)) ^ 2) := by ring
                _ = x ^ 2 * y0 * yj / ((n : ℝ) * (m : ℝ)) := by rw [Real.sq_sqrt hnm_nn]
            · have hzero : (fun u : ℝ × ℝ ↦
                  S.indicator (1 : ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
                    ((x, y0, yj), u)) =
                  fun _ ↦ (0 : ℝ) := by
                funext u; simp [S, hgt]
              rw [hzero, integral_zero]
              simp [hgt]
        have hint_rhs : Integrable (fun q : ℝ × ℝ × ℝ ↦
            q.1 ^ 2 * q.2.1 * (if K < q.2.2 then q.2.2 else 0) / ((n : ℝ) * (m : ℝ)))
            (P₁.prod (P₂.prod P₂)) := by
          have hY_tail : Integrable (fun y : ℝ ↦ if K < y then y else 0) P₂ := by
            have hy : ∀ᵐ y ∂P₂, 0 ≤ y := by
              rw [ae_iff]; convert hP₂ using 2; ext y; simp
            refine hY1.mono'
              (measurable_id.ite measurableSet_Ioi measurable_const).aestronglyMeasurable
              (hy.mono fun y hy' ↦ ?_)
            split_ifs
            · rw [Real.norm_of_nonneg hy']
            · simpa using hy'
          have hprod2 : Integrable (fun y : ℝ × ℝ ↦ y.1 * (if K < y.2 then y.2 else 0))
              (P₂.prod P₂) := hY1.mul_prod hY_tail
          have hprod3 : Integrable (fun q : ℝ × ℝ × ℝ ↦
              q.1 ^ 2 * (q.2.1 * (if K < q.2.2 then q.2.2 else 0))) (P₁.prod (P₂.prod P₂)) :=
            hX2.mul_prod hprod2
          exact (hprod3.div_const ((n : ℝ) * (m : ℝ))).congr (ae_of_all _ fun q ↦ by ring)
        refine (integral_mono_ae ((integrable_const (1 : ℝ)).indicator hS).integral_prod_left
          hint_rhs hinner).trans_eq ?_
        have hfac : (fun q : ℝ × ℝ × ℝ ↦
              q.1 ^ 2 * q.2.1 * (if K < q.2.2 then q.2.2 else 0) / ((n : ℝ) * (m : ℝ))) =
            fun q ↦ (q.1 ^ 2 * (q.2.1 * (if K < q.2.2 then q.2.2 else 0))) /
              ((n : ℝ) * (m : ℝ)) := by funext q; ring
        rw [hfac, integral_div,
          integral_prod_mul (μ := P₁) (ν := P₂.prod P₂) (f := fun x : ℝ ↦ x ^ 2)
            (g := fun y : ℝ × ℝ ↦ y.1 * (if K < y.2 then y.2 else 0)),
          integral_prod_mul (μ := P₂) (ν := P₂) (f := fun y : ℝ ↦ y)
            (g := fun y : ℝ ↦ if K < y then y else 0),
          mul_assoc]
    have hunion : P.real E₃ ≤ ∑ i : Fin m, ∑ j : Fin n,
        P.real {ω | (j : ℕ) ≠ 0 ∧ K < Y j ω ∧
          U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m ∧
          U (i, j) ω < inhomogeneousEdgeProb (X i ω) (Y j ω) n m} := by
      have : E₃ = ⋃ i ∈ (Finset.univ : Finset (Fin m)),
          ⋃ j ∈ (Finset.univ : Finset (Fin n)),
          {ω | (j : ℕ) ≠ 0 ∧ K < Y j ω ∧
            U (i, 0) ω < inhomogeneousEdgeProb (X i ω) (Y 0 ω) n m ∧
            U (i, j) ω < inhomogeneousEdgeProb (X i ω) (Y j ω) n m} := by
        ext ω; simp [E₃]
      rw [this]
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      exact Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le Finset.univ _
    refine hunion.trans ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      hterm_le i j).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  calc |TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ n m ⟨0, hn⟩) t -
          TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁M P₂K n m ⟨0, hn⟩) t|
      ≤ P.real {ω | d ω ≠ dMK ω} := hpgf_sub
    _ ≤ P.real (E₁ ∪ E₂ ∪ E₃) := measureReal_mono hsub_ev
    _ ≤ P.real (E₁ ∪ E₂) + P.real E₃ := measureReal_union_le _ _
    _ ≤ P.real E₁ + P.real E₂ + P.real E₃ := by
          linarith [measureReal_union_le (μ := P) E₁ E₂]
    _ ≤ _ := by linarith [hE1_le, hE2_eq, hE3_le]

/-- **Double-truncation continuity of `pgf_inhomogeneousRIGLimitLaw`**: for any nonnegative
probability laws $P_1, P_2$ with finite first moments, $\beta > 0$, and $t \in [0, 1]$, the
limit PGF at $(P_1^{(M)}, P_2^{(M)})$ converges to the limit PGF at $(P_1, P_2)$ as
$M \to \infty$. -/
theorem tendsto_pgf_inhomogeneousRIGLimitLaw_doubleTrunc {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (h1 : Integrable (fun x : ℝ ↦ x) P₁) (h2 : Integrable (fun y : ℝ ↦ y) P₂)
    {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let P₁M : ℝ → Measure ℝ := fun M ↦ P₁.map fun x ↦ if x ≤ M then x else 0
    let P₂M : ℝ → Measure ℝ := fun M ↦ P₂.map fun y ↦ if y ≤ M then y else 0
    Tendsto (fun M : ℝ ↦
        TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t)
      atTop (𝓝 (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t)) := by
  intro P₁M P₂M
  have hnn1 : ∀ᵐ x ∂P₁, 0 ≤ x := by rw [ae_iff]; convert hP₁ using 2; ext x; simp
  have hnn2 : ∀ᵐ y ∂P₂, 0 ≤ y := by rw [ae_iff]; convert hP₂ using 2; ext y; simp
  let bM : ℝ → ℝ := fun M ↦ ∫ y : ℝ, y ∂P₂M M
  let b : ℝ := ∫ y : ℝ, y ∂P₂
  have hb_tend : Tendsto bM atTop (𝓝 b) := by
    have heq (M : ℝ) : bM M = ∫ y : ℝ, (if y ≤ M then y else 0) ∂P₂ := by
      have hm : Measurable (fun y : ℝ ↦ if y ≤ M then y else 0) :=
        measurable_id.ite measurableSet_Iic measurable_const
      exact integral_map hm.aemeasurable (aestronglyMeasurable_id (μ := P₂M M))
    have hb_eq : bM = fun M ↦ ∫ y : ℝ, (if y ≤ M then y else 0) ∂P₂ := funext heq
    rw [hb_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖y‖)
      (Eventually.of_forall fun M ↦
        (measurable_id.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun y ↦ by split_ifs <;> simp)
      h2.norm (ae_of_all _ fun y ↦ ?_)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨y, fun M hM ↦ by simp [hM]⟩)
  have hinner_tend : Tendsto (fun M : ℝ ↦
        ∫ x : ℝ, x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1) ∂P₁M M)
      atTop (𝓝 (∫ x : ℝ, x * (Real.exp ((t - 1) * x * b / Real.sqrt β) - 1) ∂P₁)) := by
    have heq (M : ℝ) :
        ∫ x : ℝ, x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1) ∂P₁M M =
        ∫ x : ℝ, (if x ≤ M then
          x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1) else 0) ∂P₁ := by
      have hm : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
        measurable_id.ite measurableSet_Iic measurable_const
      rw [integral_map hm.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; split_ifs <;> simp
    simp_rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖x‖)
      (Eventually.of_forall fun M ↦
        ((by fun_prop : Measurable fun x : ℝ ↦
            x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1)).ite
          measurableSet_Iic measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ hnn1.mono fun x hx ↦ ?_)
      h1.norm (ae_of_all _ fun x ↦ ?_)
    · have hbM : 0 ≤ bM M := by
        have hI : ∀ᵐ z ∂P₂M M, 0 ≤ z := by
          rw [ae_iff]; convert truncMap_Iio_zero hP₂ M using 2; ext z; simp
        exact integral_nonneg_of_ae hI
      split_ifs
      · have harg : (t - 1) * x * bM M / Real.sqrt β ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx) hbM)
            (Real.sqrt_nonneg β)
        have he1 : Real.exp ((t - 1) * x * bM M / Real.sqrt β) ≤ 1 :=
          Real.exp_le_one_iff.mpr harg
        have he0 : 0 < Real.exp ((t - 1) * x * bM M / Real.sqrt β) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, Real.norm_of_nonneg hx,
          abs_of_nonpos (by linarith)]
        nlinarith
      · simp
    · have htend_x : Tendsto (fun M : ℝ ↦
          x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1)) atTop
          (𝓝 (x * (Real.exp ((t - 1) * x * b / Real.sqrt β) - 1))) :=
        tendsto_const_nhds.mul
          (((Real.continuous_exp.tendsto _).comp
            ((tendsto_const_nhds.mul hb_tend).div_const _)).sub tendsto_const_nhds)
      exact htend_x.congr' (eventually_atTop.mpr ⟨x, fun M hM ↦ by simp [hM]⟩)
  have hpgf_M (M : ℝ) :
      TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t =
        ∫ y : ℝ, Real.exp ((if y ≤ M then y else 0) * Real.sqrt β *
          ∫ x : ℝ, x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1) ∂P₁M M)
        ∂P₂ := by
    rw [pgf_inhomogeneousRIGLimitLaw (truncMap_Iio_zero hP₁ M) (truncMap_Iio_zero hP₂ M)
      (integrable_id_truncMap hP₁ h1 M) (integrable_id_truncMap hP₂ h2 M) hβ ht0 ht1]
    have hm : Measurable (fun y : ℝ ↦ if y ≤ M then y else 0) :=
      measurable_id.ite measurableSet_Iic measurable_const
    rw [integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [hpgf_M]
  rw [pgf_inhomogeneousRIGLimitLaw hP₁ hP₂ h1 h2 hβ ht0 ht1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (Eventually.of_forall fun M ↦
      (Real.measurable_exp.comp
        (((measurable_id.ite measurableSet_Iic measurable_const).mul_const _).mul_const
          _)).aestronglyMeasurable)
    (Eventually.of_forall fun M ↦ hnn2.mono fun y hy ↦ ?_)
    (integrable_const (1 : ℝ)) (ae_of_all _ fun y ↦ ?_)
  · have hbM : 0 ≤ bM M := by
      have hI : ∀ᵐ z ∂P₂M M, 0 ≤ z := by
        rw [ae_iff]; convert truncMap_Iio_zero hP₂ M using 2; ext z; simp
      exact integral_nonneg_of_ae hI
    have hinner_nonpos :
        ∫ x : ℝ, x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1) ∂P₁M M ≤ 0 := by
      have hI1 : ∀ᵐ x ∂P₁M M, 0 ≤ x := by
        rw [ae_iff]; convert truncMap_Iio_zero hP₁ M using 2; ext x; simp
      refine integral_nonpos_of_ae (hI1.mono fun x hx ↦ ?_)
      have harg : (t - 1) * x * bM M / Real.sqrt β ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx) hbM)
          (Real.sqrt_nonneg β)
      exact mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (Real.exp_le_one_iff.mpr harg))
    have hyM_nn : 0 ≤ if y ≤ M then y else 0 := by split_ifs <;> linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hyM_nn (Real.sqrt_nonneg β)) hinner_nonpos)
  · have htend_y : Tendsto (fun M : ℝ ↦ Real.exp (y * Real.sqrt β *
        ∫ x : ℝ, x * (Real.exp ((t - 1) * x * bM M / Real.sqrt β) - 1) ∂P₁M M))
        atTop (𝓝 (Real.exp (y * Real.sqrt β *
          ∫ x : ℝ, x * (Real.exp ((t - 1) * x * b / Real.sqrt β) - 1) ∂P₁))) :=
      (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hinner_tend)
    exact htend_y.congr' (eventually_atTop.mpr ⟨y, fun M hM ↦ by simp [hM]⟩)

end DoubleTruncation

/-! ### 2. Theorem A (Bloznelis–Damarackas 2013, Theorem 1(ii)) -/

section TheoremA

/-- **Theorem A (Bloznelis–Damarackas 2013, Theorem 1(ii)) — weak convergence in
`ProbabilityMeasure ℕ`**: for nonnegative weight laws $P_1, P_2$ with $\mathbb{E}[X_1^2] < \infty$
and $\mathbb{E}[Y_1] < \infty$, and $n_i \to \infty$ with $m_i / n_i \to \beta > 0$ along an
arbitrary filter `l`, the typical vertex degree distribution
`inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i)` converges weakly in `ProbabilityMeasure ℕ` to
`inhomogeneousRIGLimitLaw P₁ P₂ β`. -/
theorem tendsto_inhomogeneousRIGDegreeLaw {ι : Type*} {l : Filter ι}
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) P₁)
    (hY1 : Integrable (fun y : ℝ ↦ y) P₂)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i))
    (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β)
    (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β)) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i), inferInstance⟩)
      l
      (𝓝 ⟨inhomogeneousRIGLimitLaw P₁ P₂ β,
        isProbabilityMeasure_inhomogeneousRIGLimitLaw_of_sq hP₁ hP₂ hX2 hY1 hβ⟩) := by
  have hX1 : Integrable (fun x : ℝ ↦ x) P₁ := integrable_id_of_integrable_sq hX2
  have hn_pos : ∀ i, 0 < n i := fun i ↦ Fin.pos (v i)
  have hsym (i : ι) :
      inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i) =
        inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩ :=
    inhomogeneousRIGDegreeLaw_eq P₁ P₂ (v i) ⟨0, hn_pos i⟩
  have hm_top : Tendsto m l atTop := by
    have hmul : Tendsto (fun i ↦ ((m i : ℝ) / (n i : ℝ)) * (n i : ℝ)) l atTop :=
      Filter.Tendsto.pos_mul_atTop hβ hβ_lim (tendsto_natCast_atTop_atTop.comp hn_top)
    have hev : (fun i ↦ (m i : ℝ)) =ᶠ[l]
        fun i ↦ ((m i : ℝ) / (n i : ℝ)) * (n i : ℝ) :=
      Eventually.of_forall fun i ↦ by
        have hne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn_pos i).ne'
        field_simp
    exact tendsto_natCast_atTop_iff.mp (hmul.congr' hev.symm)
  refine tendsto_probabilityMeasure_nat_of_tendsto_pgf_Ioo ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simp only [ProbabilityMeasure.coe_mk, hsym]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let P₁M : ℝ → Measure ℝ := fun M ↦ P₁.map fun x ↦ if x ≤ M then x else 0
  let P₂M : ℝ → Measure ℝ := fun M ↦ P₂.map fun y ↦ if y ≤ M then y else 0
  have htailX : Tendsto (fun M : ℝ ↦ ∫ x : ℝ, (if M < x then x else 0) ∂P₁) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := P₁) (l := atTop)
      (F := fun M x ↦ if M < x then x else 0) (f := fun _ ↦ (0 : ℝ)) (bound := fun x ↦ ‖x‖)
      (Eventually.of_forall fun M ↦
        (measurable_id.ite measurableSet_Ioi measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun x ↦ by split_ifs <;> simp)
      hX1.norm (ae_of_all _ fun x ↦
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨x, fun M hM ↦ by simp [not_lt.mpr hM]⟩))
    simpa using h
  have htailY : Tendsto (fun M : ℝ ↦ ∫ y : ℝ, (if M < y then y else 0) ∂P₂) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := P₂) (l := atTop)
      (F := fun M y ↦ if M < y then y else 0) (f := fun _ ↦ (0 : ℝ)) (bound := fun y ↦ ‖y‖)
      (Eventually.of_forall fun M ↦
        (measurable_id.ite measurableSet_Ioi measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun y ↦ by split_ifs <;> simp)
      hY1.norm (ae_of_all _ fun y ↦
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨y, fun M hM ↦ by simp [not_lt.mpr hM]⟩))
    simpa using h
  have hprobY : Tendsto (fun M : ℝ ↦ P₂.real (Set.Ioi M)) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := P₂) (l := atTop)
      (F := fun M y ↦ (Set.Ioi M).indicator (fun _ : ℝ ↦ (1 : ℝ)) y)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun _ : ℝ ↦ (1 : ℝ))
      (Eventually.of_forall fun M ↦
        ((measurable_const (a := (1 : ℝ))).indicator measurableSet_Ioi).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun y ↦ by
        simp only [Set.indicator_apply, Set.mem_Ioi]; split_ifs <;> simp)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun y ↦
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨y, fun M hM ↦ by simp [not_lt.mpr hM]⟩))
    simp only [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      integral_zero] at h
    exact h
  have herr_M : Tendsto (fun M : ℝ ↦
      Real.sqrt (β + 1) * (∫ y : ℝ, y ∂P₂) * (∫ x : ℝ, (if M < x then x else 0) ∂P₁) +
        P₂.real (Set.Ioi M) +
        (∫ x : ℝ, x ^ 2 ∂P₁) * (∫ y : ℝ, y ∂P₂) * (∫ y : ℝ, (if M < y then y else 0) ∂P₂))
      atTop (𝓝 0) := by
    have h1 := htailX.const_mul (Real.sqrt (β + 1) * ∫ y : ℝ, y ∂P₂)
    have h3 := htailY.const_mul ((∫ x : ℝ, x ^ 2 ∂P₁) * ∫ y : ℝ, y ∂P₂)
    simpa using (h1.add hprobY).add h3
  have hlim_M := tendsto_pgf_inhomogeneousRIGLimitLaw_doubleTrunc hP₁ hP₂ hX1 hY1 hβ ht.1.le ht.2.le
  obtain ⟨M, hM0, hM_err, hM_lim⟩ :
      ∃ M : ℝ, 0 ≤ M ∧
        Real.sqrt (β + 1) * (∫ y : ℝ, y ∂P₂) * (∫ x : ℝ, (if M < x then x else 0) ∂P₁) +
          P₂.real (Set.Ioi M) +
          (∫ x : ℝ, x ^ 2 ∂P₁) * (∫ y : ℝ, y ∂P₂) * (∫ y : ℝ, (if M < y then y else 0) ∂P₂) <
            ε / 3 ∧
        |TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t -
          TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t| < ε / 3 := by
    have hev1 : ∀ᶠ M : ℝ in atTop,
        Real.sqrt (β + 1) * (∫ y : ℝ, y ∂P₂) * (∫ x : ℝ, (if M < x then x else 0) ∂P₁) +
          P₂.real (Set.Ioi M) +
          (∫ x : ℝ, x ^ 2 ∂P₁) * (∫ y : ℝ, y ∂P₂) * (∫ y : ℝ, (if M < y then y else 0) ∂P₂) <
            ε / 3 :=
      (Metric.tendsto_nhds.mp herr_M) (ε / 3) (by linarith) |>.mono fun M hM ↦ by
        rw [Real.dist_eq, sub_zero] at hM; exact (le_abs_self _).trans_lt hM
    have hev2 : ∀ᶠ M : ℝ in atTop,
        |TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t -
          TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t| < ε / 3 :=
      (Metric.tendsto_nhds.mp hlim_M) (ε / 3) (by linarith) |>.mono fun M hM ↦ by
        simpa [Real.dist_eq] using hM
    exact ((eventually_ge_atTop (0 : ℝ)).and (hev1.and hev2)).exists
  have hbdd_lim := tendsto_pgf_inhomogeneousRIGDegreeLaw_of_bounded hM0 hM0
    (truncMap_Iio_zero hP₁ M) (truncMap_Ioi_zero hM0)
    (truncMap_Iio_zero hP₂ M) (truncMap_Ioi_zero hM0)
    hn_pos hn_top hβ hβ_lim ht.1 ht.2
  have hev_ratio : ∀ᶠ i in l, (m i : ℝ) / (n i : ℝ) ≤ β + 1 :=
    (Metric.tendsto_nhds.mp hβ_lim) 1 zero_lt_one |>.mono fun i hi ↦ by
      rw [Real.dist_eq] at hi; linarith [(abs_lt.mp hi).2]
  have hev_bdd : ∀ᶠ i in l,
      |TauCeti.Probability.pgf id
          (inhomogeneousRIGDegreeLaw (P₁M M) (P₂M M) (n i) (m i) ⟨0, hn_pos i⟩) t -
        TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t| < ε / 3 :=
    (Metric.tendsto_nhds.mp hbdd_lim) (ε / 3) (by linarith) |>.mono fun i hi ↦ by
      simpa [Real.dist_eq] using hi
  filter_upwards [hm_top.eventually_gt_atTop 0, hev_ratio, hev_bdd] with i hm_pos hrat hbdd
  rw [Real.dist_eq]
  have htrunc := abs_pgf_inhomogeneousRIGDegreeLaw_sub_doubleTrunc_le hP₁ hP₂ hX1 hX2 hY1
    M M (hn_pos i) hm_pos ht.1.le ht.2.le
  have hsqrt_le : Real.sqrt ((m i : ℝ) / (n i : ℝ)) ≤ Real.sqrt (β + 1) :=
    Real.sqrt_le_sqrt hrat
  have hY_nn : 0 ≤ ∫ y : ℝ, y ∂P₂ := by
    have hae : ∀ᵐ y ∂P₂, 0 ≤ y := by rw [ae_iff]; convert hP₂ using 2; ext y; simp
    exact integral_nonneg_of_ae hae
  have htailX_nn : 0 ≤ ∫ x : ℝ, (if M < x then x else 0) ∂P₁ := by
    have hae : ∀ᵐ x ∂P₁, 0 ≤ x := by rw [ae_iff]; convert hP₁ using 2; ext x; simp
    exact integral_nonneg_of_ae (hae.mono fun x hx ↦ by
      simp only [Pi.zero_apply]; split_ifs <;> linarith)
  have htrunc_lt :
      |TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩) t -
        TauCeti.Probability.pgf id
          (inhomogeneousRIGDegreeLaw (P₁M M) (P₂M M) (n i) (m i) ⟨0, hn_pos i⟩) t| < ε / 3 := by
    have hmul_le : Real.sqrt ((m i : ℝ) / (n i : ℝ)) * (∫ y : ℝ, y ∂P₂) *
          (∫ x : ℝ, (if M < x then x else 0) ∂P₁) ≤
        Real.sqrt (β + 1) * (∫ y : ℝ, y ∂P₂) * (∫ x : ℝ, (if M < x then x else 0) ∂P₁) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le hY_nn) htailX_nn
    exact htrunc.trans_lt (by linarith)
  have htri :
      |TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩) t -
          TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t| ≤
        |TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩) t -
          TauCeti.Probability.pgf id
            (inhomogeneousRIGDegreeLaw (P₁M M) (P₂M M) (n i) (m i) ⟨0, hn_pos i⟩) t| +
        |TauCeti.Probability.pgf id
            (inhomogeneousRIGDegreeLaw (P₁M M) (P₂M M) (n i) (m i) ⟨0, hn_pos i⟩) t -
          TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t| +
        |TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t -
          TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t| := by
    linarith [abs_sub_le
      (TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) ⟨0, hn_pos i⟩) t)
      (TauCeti.Probability.pgf id
        (inhomogeneousRIGDegreeLaw (P₁M M) (P₂M M) (n i) (m i) ⟨0, hn_pos i⟩) t)
      (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t),
      abs_sub_le
      (TauCeti.Probability.pgf id
        (inhomogeneousRIGDegreeLaw (P₁M M) (P₂M M) (n i) (m i) ⟨0, hn_pos i⟩) t)
      (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw (P₁M M) (P₂M M) β) t)
      (TauCeti.Probability.pgf id (inhomogeneousRIGLimitLaw P₁ P₂ β) t)]
  linarith

/-- **Theorem A (total variation form)**: under $\mathbb{E}[X_1^2] < \infty$,
$\mathbb{E}[Y_1] < \infty$, $n_i \to \infty$, and $m_i / n_i \to \beta > 0$ along an arbitrary
filter `l`,
`tvDist (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i)) (inhomogeneousRIGLimitLaw P₁ P₂ β)`
tends to `0`. -/
theorem tendsto_tvDist_inhomogeneousRIGDegreeLaw {ι : Type*} {l : Filter ι}
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) P₁)
    (hY1 : Integrable (fun y : ℝ ↦ y) P₂)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i))
    (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β)
    (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β)) :
    Tendsto (fun i ↦ tvDist (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i))
      (inhomogeneousRIGLimitLaw P₁ P₂ β)) l (𝓝 0) :=
  ((tfae_tendsto_probabilityMeasure_nat
    (fun i ↦ ⟨inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i), inferInstance⟩)
    ⟨inhomogeneousRIGLimitLaw P₁ P₂ β,
      isProbabilityMeasure_inhomogeneousRIGLimitLaw_of_sq hP₁ hP₂ hX2 hY1 hβ⟩
    l).out 1 2).mp (tendsto_inhomogeneousRIGDegreeLaw hP₁ hP₂ hX2 hY1 v hn_top hβ hβ_lim)

/-- **Theorem A (singleton PMF form)**: for every $r \in \mathbb{N}$,
$\mathbb{P}(d_{n_i, m_i} = r) \to \mathbb{P}(d_* = r)$ along an arbitrary filter `l`. -/
theorem tendsto_inhomogeneousRIGDegreeLaw_real_singleton {ι : Type*} {l : Filter ι}
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) P₁)
    (hY1 : Integrable (fun y : ℝ ↦ y) P₂)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i))
    (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β)
    (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β)) (r : ℕ) :
    Tendsto (fun i ↦ (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i)).real {r}) l
      (𝓝 ((inhomogeneousRIGLimitLaw P₁ P₂ β).real {r})) :=
  tendsto_iff_forall_tendsto_singleton_anyFilter.mp
    (tendsto_inhomogeneousRIGDegreeLaw hP₁ hP₂ hX2 hY1 v hn_top hβ hβ_lim) r

/-- **Theorem A (upper-tail form)**: for every $r \in \mathbb{N}$,
$\mathbb{P}(d_{n_i, m_i} \ge r) \to \mathbb{P}(d_* \ge r)$ along an arbitrary filter `l`. -/
theorem tendsto_inhomogeneousRIGDegreeLaw_real_Ici {ι : Type*} {l : Filter ι}
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) P₁)
    (hY1 : Integrable (fun y : ℝ ↦ y) P₂)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i))
    (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β)
    (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β)) (r : ℕ) :
    Tendsto (fun i ↦ (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i)).real (Set.Ici r)) l
      (𝓝 ((inhomogeneousRIGLimitLaw P₁ P₂ β).real (Set.Ici r))) := by
  have hIci : ∀ k : ℕ,
      Tendsto (fun i ↦ (inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i)).real (Set.Ici k))
        l (𝓝 ((inhomogeneousRIGLimitLaw P₁ P₂ β).real (Set.Ici k))) :=
    ((tfae_tendsto_probabilityMeasure_nat
      (fun i ↦ ⟨inhomogeneousRIGDegreeLaw P₁ P₂ (n i) (m i) (v i), inferInstance⟩)
      ⟨inhomogeneousRIGLimitLaw P₁ P₂ β,
        isProbabilityMeasure_inhomogeneousRIGLimitLaw_of_sq hP₁ hP₂ hX2 hY1 hβ⟩
      l).out 1 4).mp (tendsto_inhomogeneousRIGDegreeLaw hP₁ hP₂ hX2 hY1 v hn_top hβ hβ_lim)
  exact hIci r

section RealizationCorollaries

private lemma map_Iio_zero_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) : (P.map f) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply hf measurableSet_Iio]
  have hempty : f ⁻¹' Set.Iio 0 = ∅ := by ext ω; simp [not_lt.mpr (h0 ω)]
  rw [hempty, measure_empty]

/-- **Theorem A (singleton PMF form for any `IsInhomogeneousRIGThreshold` realization)**:
for every $r \in \mathbb{N}$, $\mathbb{P}(d(v_i) = r) \to \mathbb{P}(d_* = r)$ along an arbitrary
filter `l`. -/
theorem tendsto_inhomogeneousRIGDegree_real_singleton {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ}
    (h : IsInhomogeneousRIGThreshold X Y U P)
    (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P) (hY1 : Integrable (Y 0) P)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i)) (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β) (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β)) (r : ℕ) :
    Tendsto (fun i ↦ P.real {ω | inhomogeneousRIGDegree X Y U (n i) (m i) (v i) ω = r}) l
      (𝓝 ((inhomogeneousRIGLimitLaw (P.map (X 0)) (P.map (Y 0)) β).real {r})) := by
  have _ := h.isProbabilityMeasure
  have _ := h.isProbabilityMeasure_map_X0
  have _ := h.isProbabilityMeasure_map_Y0
  have hsing := tendsto_inhomogeneousRIGDegreeLaw_real_singleton
    (map_Iio_zero_of_nonneg (h.measurable_X 0) (h.nonneg_X 0))
    (map_Iio_zero_of_nonneg (h.measurable_Y 0) (h.nonneg_Y 0))
    ((integrable_map_measure (by fun_prop) (h.measurable_X 0).aemeasurable).mpr hX2)
    ((integrable_map_measure aestronglyMeasurable_id (h.measurable_Y 0).aemeasurable).mpr hY1)
    v hn_top hβ hβ_lim r
  refine hsing.congr fun i ↦ ?_
  exact ((h.hasLaw_inhomogeneousRIGDegree (n i) (m i) (v i)).measureReal_eq
    (measurableSet_singleton r)).symm

/-- **Theorem A (upper-tail form for any `IsInhomogeneousRIGThreshold` realization)**:
for every $r \in \mathbb{N}$, $\mathbb{P}(r \le d(v_i)) \to \mathbb{P}(r \le d_*)$ along an
arbitrary filter `l`. -/
theorem tendsto_inhomogeneousRIGDegree_real_Ici {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ}
    (h : IsInhomogeneousRIGThreshold X Y U P)
    (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P) (hY1 : Integrable (Y 0) P)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i)) (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β) (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β)) (r : ℕ) :
    Tendsto (fun i ↦ P.real {ω | r ≤ inhomogeneousRIGDegree X Y U (n i) (m i) (v i) ω}) l
      (𝓝 ((inhomogeneousRIGLimitLaw (P.map (X 0)) (P.map (Y 0)) β).real (Set.Ici r))) := by
  have _ := h.isProbabilityMeasure
  have _ := h.isProbabilityMeasure_map_X0
  have _ := h.isProbabilityMeasure_map_Y0
  have hIci := tendsto_inhomogeneousRIGDegreeLaw_real_Ici
    (map_Iio_zero_of_nonneg (h.measurable_X 0) (h.nonneg_X 0))
    (map_Iio_zero_of_nonneg (h.measurable_Y 0) (h.nonneg_Y 0))
    ((integrable_map_measure (by fun_prop) (h.measurable_X 0).aemeasurable).mpr hX2)
    ((integrable_map_measure aestronglyMeasurable_id (h.measurable_Y 0).aemeasurable).mpr hY1)
    v hn_top hβ hβ_lim r
  refine hIci.congr fun i ↦ ?_
  exact ((h.hasLaw_inhomogeneousRIGDegree (n i) (m i) (v i)).measureReal_eq measurableSet_Ici).symm

/-- **Theorem A (`TendstoInDistribution` form for any `IsInhomogeneousRIGThreshold` realization)**:
if `X, Y, U` realize $G(P_1, P_2, n_i, m_i)$ with $\mathbb{E}[X_0^2] < \infty$,
$\mathbb{E}[Y_0] < \infty$, $n_i \to \infty$, and $m_i / n_i \to \beta > 0$ along an arbitrary
filter `l`, then the vertex degrees `inhomogeneousRIGDegree X Y U (n i) (m i) (v i)` converge in
distribution to any random variable `dStar` with law
`inhomogeneousRIGLimitLaw (P.map (X 0)) (P.map (Y 0)) β`. -/
theorem tendstoInDistribution_inhomogeneousRIGDegree {ι Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {l : Filter ι} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ}
    (h : IsInhomogeneousRIGThreshold X Y U P)
    (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P) (hY1 : Integrable (Y 0) P)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i)) (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β) (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    {dStar : Ω' → ℕ}
    (hdStar : HasLaw dStar (inhomogeneousRIGLimitLaw (P.map (X 0)) (P.map (Y 0)) β) P') :
    let _ := h.isProbabilityMeasure
    TendstoInDistribution (fun i ↦ inhomogeneousRIGDegree X Y U (n i) (m i) (v i)) l
      dStar (fun _ ↦ P) P' := by
  let _ := h.isProbabilityMeasure
  have hmeas (i : ι) : AEMeasurable (inhomogeneousRIGDegree X Y U (n i) (m i) (v i)) P :=
    (measurable_inhomogeneousRIGDegree h.measurable_X h.measurable_Y h.measurable_U
      (n i) (m i) (v i)).aemeasurable
  refine (tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton hmeas
    hdStar.aemeasurable).mpr fun r ↦ ?_
  have hstar : P'.real (dStar ⁻¹' {r}) =
      (inhomogeneousRIGLimitLaw (P.map (X 0)) (P.map (Y 0)) β).real {r} :=
    hdStar.measureReal_eq (measurableSet_singleton r)
  have hdeg (i : ι) : P.real (inhomogeneousRIGDegree X Y U (n i) (m i) (v i) ⁻¹' {r}) =
      P.real {ω | inhomogeneousRIGDegree X Y U (n i) (m i) (v i) ω = r} := rfl
  simpa only [hstar, hdeg] using
    tendsto_inhomogeneousRIGDegree_real_singleton h hX2 hY1 v hn_top hβ hβ_lim r

/-- **Theorem A (compound random-sum form)**: under the hypotheses of Theorem A along an arbitrary
filter `l`, vertex degrees converge in distribution directly to the compound mixed-Poisson random
sum `∑ j ∈ Finset.range (Λ₁ ω'), τ j ω'`. -/
theorem tendstoInDistribution_inhomogeneousRIGDegree_compoundSum {ι Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {l : Filter ι} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ}
    (h : IsInhomogeneousRIGThreshold X Y U P)
    (hX2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P) (hY1 : Integrable (Y 0) P)
    {n m : ι → ℕ} (v : ∀ i, Fin (n i)) (hn_top : Tendsto n l atTop)
    {β : ℝ} (hβ : 0 < β) (hβ_lim : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 β))
    {Λ₁ : Ω' → ℕ} {τ : ℕ → Ω' → ℕ}
    (hτ_indep : iIndepFun τ P')
    (hτ_law : ∀ j : ℕ, HasLaw (τ j) (inhomogeneousRIGTau (P.map (X 0)) (P.map (Y 0)) β) P')
    (hΛ₁ : HasLaw Λ₁ (inhomogeneousRIGLambda1 (P.map (X 0)) (P.map (Y 0)) β) P')
    (hind : IndepFun Λ₁ (fun ω' j ↦ τ j ω') P') :
    let _ := h.isProbabilityMeasure
    TendstoInDistribution (fun i ↦ inhomogeneousRIGDegree X Y U (n i) (m i) (v i)) l
      (fun ω' ↦ ∑ j ∈ Finset.range (Λ₁ ω'), τ j ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_inhomogeneousRIGDegree h hX2 hY1 v hn_top hβ hβ_lim
    (hτ_indep.hasLaw_sum_range_inhomogeneousRIGLimitLaw hτ_law hΛ₁ hind)

end RealizationCorollaries

end TheoremA

end ProbabilityTheory
