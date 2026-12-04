module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# Point-Mass Anti-Concentration, Random Matrix Ensembles, and Smallest Singular Values

This module develops the shared Layer 3 measure-theoretic and matrix-analytic foundations for
discrete random matrix theory, connecting point-mass anti-concentration
(`MeasureTheory.maxPointMass`, `ProbabilityTheory.maxPointMassRV`), real Bernoulli laws
(`ProbabilityTheory.realBernoulliMeasure` and its bridge to `ProbabilityTheory.bernoulliMeasure`),
independent and concentration-bounded random matrix and vector ensembles
(`ProbabilityTheory.IsIIDMatrix`, `ProbabilityTheory.IsIndepBoundedMatrix`), single-variable
conditioning bounds, and the variational smallest singular value (`Matrix.smallestSingularValue`)
together with its operator SVD identification and unconditional $n = 1, 2$ base cases.

## Main declarations

- `MeasureTheory.maxPointMass`, `MeasureTheory.maxPointMass_def`,
  `MeasureTheory.measureReal_singleton_le_maxPointMass`, `MeasureTheory.maxPointMass_le_iff`,
  `MeasureTheory.maxPointMass_le_one`, `MeasureTheory.maxPointMass_dirac`,
  `MeasureTheory.maxPointMass_pos_of_finset`: supremum point mass $|\mu|_\infty = \sup_a \mu(\{a\})$
  of a measure $\mu$ and strict positivity for finitely supported probability measures.
- `MeasureTheory.atomicSet`, `MeasureTheory.countable_atomicSet`,
  `MeasureTheory.measurableSet_atomicSet`, `MeasureTheory.measure_singleton_diff_atomicSet`: the
  countable set of atoms $\{a \mid \mu(\{a\}) > 0\}$ of a finite measure.
- `ProbabilityTheory.maxPointMassRV`, `ProbabilityTheory.maxPointMassRV_def`,
  `ProbabilityTheory.maxPointMassRV_eq_iSup`, `ProbabilityTheory.measureReal_eq_le_maxPointMassRV`,
  `ProbabilityTheory.maxPointMassRV_le_one`, `ProbabilityTheory.maxPointMassRV_affine`:
  point-mass concentration $|\xi|_\infty = \sup_a \mathbb{P}(\xi = a)$ of a random variable and its
  invariance under non-degenerate affine maps.
- `ProbabilityTheory.IsIIDMatrix`, `ProbabilityTheory.iidMatrixMeasure`,
  `ProbabilityTheory.iidMatrixVar`, `ProbabilityTheory.isIIDMatrix_iidMatrixMeasure`,
  `ProbabilityTheory.IsIndepBoundedMatrix`, `ProbabilityTheory.IsIIDMatrix.isIndepBoundedMatrix`,
  `ProbabilityTheory.IsIndepBoundedMatrix.mono`, `ProbabilityTheory.IsIIDMatrix.submatrix_prod`,
  `ProbabilityTheory.IsIndepBoundedMatrix.submatrix_prod`: random matrix ensembles $M_n(\mu)$ and
  $M_n(p)$, canonical product-space realization, monotonicity, and principal submatrix stability.
- `ProbabilityTheory.IsIIDVec`, `ProbabilityTheory.iidVecMeasure`,
  `ProbabilityTheory.IsIndepBoundedVec`: random vector ensembles and row/column extractions.
- `ProbabilityTheory.realBernoulliMeasure`,
  `ProbabilityTheory.realBernoulliMeasure_coe_unitInterval`,
  `ProbabilityTheory.isProbabilityMeasure_realBernoulliMeasure`,
  `ProbabilityTheory.realBernoulliMeasure_compl_zero_one`,
  `ProbabilityTheory.maxPointMass_realBernoulliMeasure`,
  `ProbabilityTheory.maxPointMass_realBernoulliMeasure_half`,
  `ProbabilityTheory.maxPointMass_bernoulliMeasure`: real-parameter Bernoulli law
  $\mathrm{Ber}(p) = p_+ \delta_1 + (1 - p)_+ \delta_0$ on $\mathbb{R}$, exact bridge to Mathlib's
  `ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p`, and maximum point mass formulas.
- `ProbabilityTheory.IndepFun.measureReal_mem_and_eq_le_of_forall_mem`,
  `ProbabilityTheory.IndepFun.measureReal_mem_and_eq_le`,
  `ProbabilityTheory.IndepFun.measureReal_eq_le`,
  `ProbabilityTheory.IndepFun.one_sub_mul_le_measureReal_mem_and_ne`: single-variable point-mass
  conditioning bounds for independent random variables.
- `Matrix.smallestSingularValue`, `Matrix.smallestSingularValue_mul_norm_le`,
  `Matrix.exists_norm_eq_one_and_eq_smallestSingularValue`,
  `Matrix.smallestSingularValue_eq_zero_iff_det_eq_zero`,
  `Matrix.smallestSingularValue_pos_iff_isUnit`,
  `Matrix.lipschitzWith_smallestSingularValue`,
  `Matrix.continuous_smallestSingularValue`, `Matrix.measurable_smallestSingularValue`,
  `Matrix.norm_inv_mulVec_le`, `Matrix.abs_dotProduct_inv_mulVec_le`,
  `Matrix.smallestSingularValue_eq_singularValues_sub_one`: variational smallest singular value
  $\sigma_{\min}(M) = \inf_{\|v\|_2 = 1} \|M v\|_2$, Lipschitz continuity, inverse operator bounds,
  and identification with `(toEuclideanLin M).singularValues (n - 1)` for $n \ge 1$.
- `Matrix.smallestSingularValue_fin_one`,
  `ProbabilityTheory.measureReal_smallestSingularValue_fin_one_le_eq`,
  `ProbabilityTheory.IsIndepBoundedMatrix.measureReal_det_fin_one_eq_zero_le`,
  `ProbabilityTheory.IsIIDMatrix.measureReal_det_fin_one_eq_zero`,
  `ProbabilityTheory.IsIndepBoundedMatrix.measureReal_det_fin_two_eq_zero_le`,
  `ProbabilityTheory.measureReal_det_iidMatrixVar_fin_two_realBernoulliMeasure_half`:
  standard Lean axioms $n = 1$ and $n = 2$ singularity and smallest singular value base cases and
  exact fair
  $\{0, 1\}$-Bernoulli evaluation $\mathbb{P}(\det M_2 = 0) = 5 / 8$.
-/

@[expose] public section

open MeasureTheory Set

/-! ### Point-Mass Concentration and Countable Atomic Sets -/

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The maximum point mass $|\mu|_\infty = \sup_{a \in \alpha} \mu_{\mathbb{R}}(\{a\})$ of a
measure $\mu$ on $\alpha$, valued in $\mathbb{R}$. -/
noncomputable def maxPointMass (μ : Measure α) : ℝ :=
  ⨆ a : α, μ.real {a}

lemma maxPointMass_def (μ : Measure α) : maxPointMass μ = ⨆ a : α, μ.real {a} := rfl

lemma bddAbove_range_measureReal_singleton (μ : Measure α) [IsFiniteMeasure μ] :
    BddAbove (range fun a : α ↦ μ.real {a}) :=
  ⟨μ.real univ, by rintro _ ⟨a, rfl⟩; exact measureReal_mono (subset_univ {a})⟩

@[simp]
lemma maxPointMass_nonneg (μ : Measure α) : 0 ≤ maxPointMass μ :=
  Real.sSup_nonneg (by rintro _ ⟨a, rfl⟩; exact measureReal_nonneg)

lemma measureReal_singleton_le_maxPointMass (μ : Measure α) [IsFiniteMeasure μ] (a : α) :
    μ.real {a} ≤ maxPointMass μ :=
  le_ciSup (bddAbove_range_measureReal_singleton μ) a

@[simp]
lemma maxPointMass_le_iff [Nonempty α] (μ : Measure α) [IsFiniteMeasure μ] {c : ℝ} :
    maxPointMass μ ≤ c ↔ ∀ a : α, μ.real {a} ≤ c :=
  ciSup_le_iff (bddAbove_range_measureReal_singleton μ)

lemma maxPointMass_le_measureReal_univ (μ : Measure α) [IsFiniteMeasure μ] :
    maxPointMass μ ≤ μ.real univ := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [maxPointMass]
  · exact ciSup_le fun a ↦ measureReal_mono (subset_univ {a})

lemma maxPointMass_le_one (μ : Measure α) [IsProbabilityMeasure μ] : maxPointMass μ ≤ 1 :=
  (maxPointMass_le_measureReal_univ μ).trans_eq probReal_univ

@[simp]
lemma maxPointMass_dirac [MeasurableSingletonClass α] (a : α) :
    maxPointMass (Measure.dirac a) = 1 := by
  have : Nonempty α := ⟨a⟩
  refine le_antisymm (maxPointMass_le_one (Measure.dirac a)) ?_
  simpa [Measure.real] using measureReal_singleton_le_maxPointMass (Measure.dirac a) a

/-- If a probability measure $\mu$ on a measurable singleton space is supported on a finite set
$S$ ($\mu(S^\complement) = 0$), then $1 \le |S| \cdot |\mu|_\infty$. -/
lemma one_le_card_mul_maxPointMass_of_finset [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset α) (hS : μ (S : Set α)ᶜ = 0) :
    (1 : ℝ) ≤ (S.card : ℝ) * maxPointMass μ := by
  have hcompl : μ.real (S : Set α) = 1 := by
    have h1 : μ (S : Set α) = 1 :=
      (prob_compl_eq_zero_iff (μ := μ) (s := (S : Set α)) S.measurableSet).mp hS
    simp [Measure.real, h1]
  have hsum : ∑ a ∈ S, μ.real {a} = 1 := by
    have hdisj : Set.PairwiseDisjoint (↑S) (fun a : α ↦ ({a} : Set α)) :=
      fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
    have hunion : (⋃ a ∈ S, ({a} : Set α)) = (S : Set α) := by ext x; simp
    rw [← measureReal_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a), hunion, hcompl]
  calc
    (1 : ℝ) = ∑ a ∈ S, μ.real {a} := hsum.symm
    _ ≤ ∑ _a ∈ S, maxPointMass μ :=
      Finset.sum_le_sum fun a _ ↦ measureReal_singleton_le_maxPointMass μ a
    _ = (S.card : ℝ) * maxPointMass μ := by simp

/-- A probability measure supported on a finite set $S$ has strictly positive maximum point mass. -/
lemma maxPointMass_pos_of_finset [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset α) (hS : μ (S : Set α)ᶜ = 0) :
    0 < maxPointMass μ := by
  have hle := one_le_card_mul_maxPointMass_of_finset μ S hS
  by_contra hnot
  have hzero : maxPointMass μ = 0 := le_antisymm (not_lt.mp hnot) (maxPointMass_nonneg μ)
  rw [hzero, mul_zero] at hle
  linarith

/-- The set of atoms $\{a \in \alpha \mid \mu_{\mathbb{R}}(\{a\}) > 0\}$ of a measure $\mu$. -/
def atomicSet (μ : Measure α) : Set α := {a | 0 < μ.real {a}}

lemma atomicSet_def (μ : Measure α) : atomicSet μ = {a | 0 < μ.real {a}} := rfl

@[simp]
lemma mem_atomicSet (μ : Measure α) (a : α) : a ∈ atomicSet μ ↔ 0 < μ.real {a} := Iff.rfl

private lemma finite_atomicLevelSet [MeasurableSingletonClass α] (μ : Measure α)
    [IsFiniteMeasure μ] (n : ℕ) :
    {a : α | (1 : ℝ) / ((n : ℝ) + 1) < μ.real {a}}.Finite := by
  by_contra hinf
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set N : ℕ := ⌊μ.real univ * ((n : ℝ) + 1)⌋₊ + 1
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hdisj : Set.PairwiseDisjoint (↑F) (fun a : α ↦ ({a} : Set α)) :=
    fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
  have hsum_le : ∑ a ∈ F, μ.real {a} ≤ μ.real univ := by
    rw [← measureReal_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a)]
    exact measureReal_mono (subset_univ _)
  have hsum_gt : (N : ℝ) * (1 / ((n : ℝ) + 1)) < ∑ a ∈ F, μ.real {a} := by
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    calc
      (N : ℝ) * (1 / ((n : ℝ) + 1)) = ∑ _a ∈ F, (1 : ℝ) / ((n : ℝ) + 1) := by simp [hFcard]
      _ < ∑ a ∈ F, μ.real {a} := Finset.sum_lt_sum_of_nonempty hFne fun a ha ↦ hFsub ha
  have hN : μ.real univ * ((n : ℝ) + 1) < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (μ.real univ * ((n : ℝ) + 1))
  have hdiv : μ.real univ < (N : ℝ) * (1 / ((n : ℝ) + 1)) := by
    rw [mul_one_div, lt_div_iff₀ hpos]; exact hN
  linarith

/-- The set of atoms of any finite measure on a measurable singleton space is countable. -/
theorem countable_atomicSet [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    (atomicSet μ).Countable := by
  have hunion : atomicSet μ = ⋃ n : ℕ, {a : α | (1 : ℝ) / ((n : ℝ) + 1) < μ.real {a}} := by
    ext a
    simp only [mem_atomicSet, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ha ↦ exists_nat_one_div_lt ha, fun ⟨_, hn⟩ ↦ lt_trans (by positivity) hn⟩
  rw [hunion]
  exact Set.countable_iUnion fun n ↦ (finite_atomicLevelSet μ n).countable

/-- The set of atoms of any finite measure on a measurable singleton space is measurable. -/
lemma measurableSet_atomicSet [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    MeasurableSet (atomicSet μ) :=
  (countable_atomicSet μ).measurableSet

lemma measureReal_singleton_eq_zero_of_notMem_atomicSet (μ : Measure α) {a : α}
    (ha : a ∉ atomicSet μ) : μ.real {a} = 0 :=
  le_antisymm (not_lt.mp ha) measureReal_nonneg

lemma measure_singleton_eq_zero_of_notMem_atomicSet (μ : Measure α) [IsFiniteMeasure μ] {a : α}
    (ha : a ∉ atomicSet μ) : μ {a} = 0 :=
  ((ENNReal.toReal_eq_zero_iff _).mp
    (measureReal_singleton_eq_zero_of_notMem_atomicSet μ ha)).resolve_right (measure_ne_top μ {a})

/-- For any finite measure $\mu$ and point $a$, the singleton minus the atomic set has measure
zero: $\mu(\{a\} \setminus \mathrm{atomicSet}(\mu)) = 0$. -/
lemma measure_singleton_diff_atomicSet (μ : Measure α) [IsFiniteMeasure μ] (a : α) :
    μ ({a} \ atomicSet μ) = 0 := by
  by_cases ha : a ∈ atomicSet μ
  · rw [Set.sdiff_eq_empty.mpr (Set.singleton_subset_iff.mpr ha), measure_empty]
  · have h : {a} \ atomicSet μ = {a} := by
      ext x; simp only [mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]; rintro rfl; exact ha
    rw [h]
    exact measure_singleton_eq_zero_of_notMem_atomicSet μ ha

end MeasureTheory

namespace ProbabilityTheory

section MaxPointMassRV

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The point-mass concentration $|\xi|_\infty = \sup_{a \in \alpha} \mathbb{P}(\xi = a)$ of a
random variable $\xi : \Omega \to \alpha$ under a measure $P$, defined as
`MeasureTheory.maxPointMass (P.map ξ)`. -/
noncomputable def maxPointMassRV (P : Measure Ω) (ξ : Ω → α) : ℝ :=
  MeasureTheory.maxPointMass (P.map ξ)

lemma maxPointMassRV_def (P : Measure Ω) (ξ : Ω → α) :
    maxPointMassRV P ξ = MeasureTheory.maxPointMass (P.map ξ) := rfl

@[simp]
lemma maxPointMassRV_nonneg (P : Measure Ω) (ξ : Ω → α) : 0 ≤ maxPointMassRV P ξ :=
  maxPointMass_nonneg (P.map ξ)

lemma IdentDistrib.maxPointMassRV_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {ξ : Ω → α} {η : Ω' → α} (h : IdentDistrib ξ η P P') :
    maxPointMassRV P ξ = maxPointMassRV P' η := by
  simp [maxPointMassRV, h.map_eq]

lemma maxPointMassRV_eq_iSup [MeasurableSingletonClass α] (P : Measure Ω) {ξ : Ω → α}
    (hξ : AEMeasurable ξ P) : maxPointMassRV P ξ = ⨆ a : α, P.real {ω | ξ ω = a} := by
  unfold maxPointMassRV maxPointMass
  congr 1 with a
  rw [map_measureReal_apply_of_aemeasurable hξ (measurableSet_singleton a)]; rfl

lemma measureReal_eq_le_maxPointMassRV [MeasurableSingletonClass α] (P : Measure Ω)
    [IsFiniteMeasure P] {ξ : Ω → α} (hξ : AEMeasurable ξ P) (a : α) :
    P.real {ω | ξ ω = a} ≤ maxPointMassRV P ξ := by
  have : IsFiniteMeasure (P.map ξ) := Measure.isFiniteMeasure_map P ξ
  have h := measureReal_singleton_le_maxPointMass (P.map ξ) a
  rwa [map_measureReal_apply_of_aemeasurable hξ (measurableSet_singleton a)] at h

lemma maxPointMassRV_le_one (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → α}
    (hξ : AEMeasurable ξ P) : maxPointMassRV P ξ ≤ 1 := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [maxPointMassRV, maxPointMass]
  · refine ciSup_le fun a ↦ ?_
    have hle : (P.map ξ).real {a} ≤ (P.map ξ).real univ := measureReal_mono (subset_univ {a})
    have huniv : (P.map ξ).real univ = 1 := by
      rw [map_measureReal_apply_of_aemeasurable hξ MeasurableSet.univ, preimage_univ, probReal_univ]
    linarith

lemma one_sub_maxPointMassRV_le_measureReal_ne [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] {ξ : Ω → α} (hξ : AEMeasurable ξ P) (a : α) :
    1 - maxPointMassRV P ξ ≤ P.real {ω | ξ ω ≠ a} := by
  have hcompl : {ω | ξ ω ≠ a} = {ω | ξ ω = a}ᶜ := rfl
  have hnull : NullMeasurableSet {ω | ξ ω = a} P :=
    hξ.nullMeasurable (measurableSet_singleton a)
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  linarith [measureReal_eq_le_maxPointMassRV P hξ a]

@[simp]
lemma maxPointMassRV_add_const (P : Measure Ω) {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (c : ℝ) :
    maxPointMassRV P (fun ω ↦ ξ ω + c) = maxPointMassRV P ξ := by
  rw [maxPointMassRV_eq_iSup P (hξ.add_const c), maxPointMassRV_eq_iSup P hξ,
    ← (Equiv.addRight c).surjective.iSup_comp]
  congr 1 with a; simp

@[simp]
lemma maxPointMassRV_const_add (P : Measure Ω) {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (c : ℝ) :
    maxPointMassRV P (fun ω ↦ c + ξ ω) = maxPointMassRV P ξ := by
  simpa [add_comm c] using maxPointMassRV_add_const P hξ c

lemma maxPointMassRV_const_mul (P : Measure Ω) {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) {c : ℝ}
    (hc : c ≠ 0) : maxPointMassRV P (fun ω ↦ c * ξ ω) = maxPointMassRV P ξ := by
  rw [maxPointMassRV_eq_iSup P (hξ.const_mul c), maxPointMassRV_eq_iSup P hξ,
    ← (Equiv.mulLeft₀ c hc).surjective.iSup_comp]
  congr 1 with a; simp [Equiv.mulLeft₀_apply, mul_eq_mul_left_iff, hc]

lemma maxPointMassRV_affine (P : Measure Ω) {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) {c : ℝ}
    (hc : c ≠ 0) (d : ℝ) : maxPointMassRV P (fun ω ↦ c * ξ ω + d) = maxPointMassRV P ξ := by
  rw [maxPointMassRV_add_const P (hξ.const_mul c) d, maxPointMassRV_const_mul P hξ hc]

end MaxPointMassRV

/-! ### Random Matrix and Random Vector Ensembles -/

section MatrixModels

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {P : Measure Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {p q : ℝ}

/-- An $n \times n$ random real matrix $M$ on $(\Omega, P)$ is an *independent and identically
distributed random matrix* with entry distribution $\mu$ ($M_n(\mu)$) if every entry is measurable,
the $n^2$ entries are mutually independent under $P$, and every entry has pushforward law $\mu$. -/
def IsIIDMatrix (P : Measure Ω) (M : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) : Prop :=
  (∀ i j : Fin n, Measurable (fun ω ↦ M ω i j)) ∧
    iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ M ω ij.1 ij.2) P ∧
    ∀ i j : Fin n, P.map (fun ω ↦ M ω i j) = μ

@[simp]
lemma isIIDMatrix_iff (P : Measure Ω) (M : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) :
    IsIIDMatrix P M μ ↔
      (∀ i j : Fin n, Measurable (fun ω ↦ M ω i j)) ∧
        iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ M ω ij.1 ij.2) P ∧
        ∀ i j : Fin n, P.map (fun ω ↦ M ω i j) = μ := Iff.rfl

lemma IsIIDMatrix.measurable_entry (hM : IsIIDMatrix P M μ) (i j : Fin n) :
    Measurable (fun ω ↦ M ω i j) := hM.1 i j

lemma IsIIDMatrix.aemeasurable_entry (hM : IsIIDMatrix P M μ) (i j : Fin n) :
    AEMeasurable (fun ω ↦ M ω i j) P := (hM.measurable_entry i j).aemeasurable

lemma IsIIDMatrix.indep_entries (hM : IsIIDMatrix P M μ) :
    iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ M ω ij.1 ij.2) P := hM.2.1

lemma IsIIDMatrix.indepFun_entry (hM : IsIIDMatrix P M μ) {i₁ j₁ i₂ j₂ : Fin n}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) : IndepFun (fun ω ↦ M ω i₁ j₁) (fun ω ↦ M ω i₂ j₂) P :=
  hM.indep_entries.indepFun hne

lemma IsIIDMatrix.map_entry (hM : IsIIDMatrix P M μ) (i j : Fin n) :
    P.map (fun ω ↦ M ω i j) = μ := hM.2.2 i j

lemma IsIIDMatrix.maxPointMassRV_entry (hM : IsIIDMatrix P M μ) (i j : Fin n) :
    maxPointMassRV P (fun ω ↦ M ω i j) = maxPointMass μ := by
  simp [maxPointMassRV, hM.map_entry i j]

/-- The canonical product measure on $(\mathrm{Fin}\, n \times \mathrm{Fin}\, n) \to \mathbb{R}$
representing $n^2$ independent draws from $\mu$. -/
noncomputable def iidMatrixMeasure (n : ℕ) (μ : Measure ℝ) : Measure ((Fin n × Fin n) → ℝ) :=
  Measure.pi (fun _ : Fin n × Fin n ↦ μ)

lemma iidMatrixMeasure_def (n : ℕ) (μ : Measure ℝ) :
    iidMatrixMeasure n μ = Measure.pi (fun _ : Fin n × Fin n ↦ μ) := rfl

/-- Whenever $\mu$ is a probability measure on $\mathbb{R}$, `iidMatrixMeasure n μ` is a
probability measure. -/
instance isProbabilityMeasure_iidMatrixMeasure (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidMatrixMeasure n μ) := by
  unfold iidMatrixMeasure; infer_instance

/-- The canonical coordinate random matrix on
$(\mathrm{Fin}\, n \times \mathrm{Fin}\, n) \to \mathbb{R}$. -/
def iidMatrixVar (n : ℕ) (ω : (Fin n × Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ω (i, j)

lemma iidMatrixVar_def (n : ℕ) (ω : (Fin n × Fin n) → ℝ) :
    iidMatrixVar n ω = Matrix.of fun i j ↦ ω (i, j) := rfl

@[simp]
lemma iidMatrixVar_apply (n : ℕ) (ω : (Fin n × Fin n) → ℝ) (i j : Fin n) :
    iidMatrixVar n ω i j = ω (i, j) := rfl

/-- For any probability measure $\mu$ on $\mathbb{R}$, the canonical coordinate matrix
`iidMatrixVar n` on `iidMatrixMeasure n μ` satisfies `IsIIDMatrix`. -/
lemma isIIDMatrix_iidMatrixMeasure (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsIIDMatrix (iidMatrixMeasure n μ) (iidMatrixVar n) μ :=
  ⟨fun i j ↦ measurable_pi_apply (i, j),
    iIndepFun_pi (μ := fun _ : Fin n × Fin n ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
    fun i j ↦ (measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ) (i, j)).map_eq⟩

lemma exists_isIIDMatrix (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ M : ((Fin n × Fin n) → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      IsIIDMatrix (iidMatrixMeasure n μ) M μ :=
  ⟨iidMatrixVar n, isIIDMatrix_iidMatrixMeasure n μ⟩

lemma not_isIIDMatrix_const_one (hn : 1 ≤ n) (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsIIDMatrix P (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (Measure.dirac 0) := fun h ↦ by
  have hmap := h.map_entry ⟨0, hn⟩ ⟨0, hn⟩
  simp only [Matrix.one_apply_eq, Measure.map_const, measure_univ, one_smul] at hmap
  have h1 := congr_arg (fun ν : Measure ℝ ↦ ν {1}) hmap
  simp at h1

lemma exists_not_isIIDMatrix (hn : 1 ≤ n) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ M : Ω → Matrix (Fin n) (Fin n) ℝ, ¬ IsIIDMatrix P M (Measure.dirac 0) :=
  ⟨fun _ ↦ 1, not_isIIDMatrix_const_one hn P⟩

/-- An $n \times n$ random real matrix $M$ on $(\Omega, P)$ is an *independent
concentration-bounded matrix* ($M_n(p)$) if every entry is measurable, the $n^2$ entries are
mutually independent under $P$, and every entry has concentration $|\xi_{i,j}|_\infty \le p$. -/
def IsIndepBoundedMatrix (P : Measure Ω) (M : Ω → Matrix (Fin n) (Fin n) ℝ) (p : ℝ) : Prop :=
  (∀ i j : Fin n, Measurable (fun ω ↦ M ω i j)) ∧
    iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ M ω ij.1 ij.2) P ∧
    ∀ i j : Fin n, maxPointMassRV P (fun ω ↦ M ω i j) ≤ p

@[simp]
lemma isIndepBoundedMatrix_iff (P : Measure Ω) (M : Ω → Matrix (Fin n) (Fin n) ℝ) (p : ℝ) :
    IsIndepBoundedMatrix P M p ↔
      (∀ i j : Fin n, Measurable (fun ω ↦ M ω i j)) ∧
        iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ M ω ij.1 ij.2) P ∧
        ∀ i j : Fin n, maxPointMassRV P (fun ω ↦ M ω i j) ≤ p := Iff.rfl

lemma IsIndepBoundedMatrix.measurable_entry (hM : IsIndepBoundedMatrix P M p) (i j : Fin n) :
    Measurable (fun ω ↦ M ω i j) := hM.1 i j

lemma IsIndepBoundedMatrix.aemeasurable_entry (hM : IsIndepBoundedMatrix P M p) (i j : Fin n) :
    AEMeasurable (fun ω ↦ M ω i j) P := (hM.measurable_entry i j).aemeasurable

lemma IsIndepBoundedMatrix.indep_entries (hM : IsIndepBoundedMatrix P M p) :
    iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ M ω ij.1 ij.2) P := hM.2.1

lemma IsIndepBoundedMatrix.indepFun_entry (hM : IsIndepBoundedMatrix P M p)
    {i₁ j₁ i₂ j₂ : Fin n} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    IndepFun (fun ω ↦ M ω i₁ j₁) (fun ω ↦ M ω i₂ j₂) P :=
  hM.indep_entries.indepFun hne

lemma IsIndepBoundedMatrix.maxPointMassRV_le (hM : IsIndepBoundedMatrix P M p) (i j : Fin n) :
    maxPointMassRV P (fun ω ↦ M ω i j) ≤ p := hM.2.2 i j

lemma IsIndepBoundedMatrix.measureReal_entry_eq_le [IsFiniteMeasure P]
    (hM : IsIndepBoundedMatrix P M p) (i j : Fin n) (a : ℝ) :
    P.real {ω | M ω i j = a} ≤ p :=
  (measureReal_eq_le_maxPointMassRV P (hM.aemeasurable_entry i j) a).trans
    (hM.maxPointMassRV_le i j)

lemma IsIIDMatrix.isIndepBoundedMatrix (hM : IsIIDMatrix P M μ) (hp : maxPointMass μ ≤ p) :
    IsIndepBoundedMatrix P M p :=
  ⟨hM.measurable_entry, hM.indep_entries, fun i j ↦ (hM.maxPointMassRV_entry i j).le.trans hp⟩

lemma IsIndepBoundedMatrix.mono (hM : IsIndepBoundedMatrix P M p) (hpq : p ≤ q) :
    IsIndepBoundedMatrix P M q :=
  ⟨hM.measurable_entry, hM.indep_entries, fun i j ↦ (hM.maxPointMassRV_le i j).trans hpq⟩

lemma exists_isIndepBoundedMatrix (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ M : ((Fin n × Fin n) → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      IsIndepBoundedMatrix (iidMatrixMeasure n μ) M (maxPointMass μ) :=
  ⟨iidMatrixVar n, (isIIDMatrix_iidMatrixMeasure n μ).isIndepBoundedMatrix le_rfl⟩

lemma not_isIndepBoundedMatrix_const_zero (hn : 1 ≤ n) (P : Measure Ω) [IsProbabilityMeasure P]
    (hp : p < 1) : ¬ IsIndepBoundedMatrix P (fun _ ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) p :=
  fun hM ↦ by
    have hle := hM.maxPointMassRV_le ⟨0, hn⟩ ⟨0, hn⟩
    simp only [Matrix.zero_apply, maxPointMassRV, Measure.map_const, measure_univ, one_smul,
      maxPointMass_dirac] at hle
    linarith

lemma not_isIndepBoundedMatrix_of_lt_zero (hn : 1 ≤ n) (P : Measure Ω)
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (hp : p < 0) : ¬ IsIndepBoundedMatrix P M p := fun hM ↦ by
  linarith [hM.maxPointMassRV_le ⟨0, hn⟩ ⟨0, hn⟩,
    maxPointMassRV_nonneg P (fun ω ↦ M ω ⟨0, hn⟩ ⟨0, hn⟩)]

lemma exists_not_isIndepBoundedMatrix (hn : 1 ≤ n) (P : Measure Ω) [IsProbabilityMeasure P]
    (hp : p < 1) : ∃ M : Ω → Matrix (Fin n) (Fin n) ℝ, ¬ IsIndepBoundedMatrix P M p :=
  ⟨fun _ ↦ 0, not_isIndepBoundedMatrix_const_zero hn P hp⟩

/-- Submatrix stability of `IsIIDMatrix` along injective row and column reindexings. -/
lemma IsIIDMatrix.submatrix_prod {k : ℕ} (hM : IsIIDMatrix P M μ)
    {r c : Fin k → Fin n} (hr : Function.Injective r) (hc : Function.Injective c) :
    IsIIDMatrix P (fun ω ↦ (M ω).submatrix r c) μ :=
  ⟨fun i j ↦ hM.measurable_entry (r i) (c j),
    hM.indep_entries.precomp (hr.prodMap hc),
    fun i j ↦ hM.map_entry (r i) (c j)⟩

/-- Submatrix stability of `IsIndepBoundedMatrix` along injective row and column reindexings. -/
lemma IsIndepBoundedMatrix.submatrix_prod {k : ℕ} (hM : IsIndepBoundedMatrix P M p)
    {r c : Fin k → Fin n} (hr : Function.Injective r) (hc : Function.Injective c) :
    IsIndepBoundedMatrix P (fun ω ↦ (M ω).submatrix r c) p :=
  ⟨fun i j ↦ hM.measurable_entry (r i) (c j),
    hM.indep_entries.precomp (hr.prodMap hc),
    fun i j ↦ hM.maxPointMassRV_le (r i) (c j)⟩

lemma IsIIDMatrix.submatrix_castLE (hM : IsIIDMatrix P M μ) (k : ℕ) (hk : k ≤ n) :
    IsIIDMatrix P (fun ω ↦ (M ω).submatrix (Fin.castLE hk) (Fin.castLE hk)) μ :=
  hM.submatrix_prod (Fin.castLE_injective hk) (Fin.castLE_injective hk)

lemma IsIndepBoundedMatrix.submatrix_castLE (hM : IsIndepBoundedMatrix P M p)
    (k : ℕ) (hk : k ≤ n) :
    IsIndepBoundedMatrix P (fun ω ↦ (M ω).submatrix (Fin.castLE hk) (Fin.castLE hk)) p :=
  hM.submatrix_prod (Fin.castLE_injective hk) (Fin.castLE_injective hk)

end MatrixModels

section VectorModels

variable {Ω ι : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} {x : Ω → ι → ℝ} {μ : Measure ℝ} {p q : ℝ}

/-- A random vector $x : \Omega \to (\iota \to \mathbb{R})$ on $(\Omega, P)$ has *independent and
identically distributed coordinates* with distribution $\mu$ if every coordinate is measurable, the
coordinates are mutually independent under $P$, and every coordinate has pushforward law $\mu$. -/
def IsIIDVec (P : Measure Ω) (x : Ω → ι → ℝ) (μ : Measure ℝ) : Prop :=
  (∀ i : ι, Measurable (fun ω ↦ x ω i)) ∧
    iIndepFun (fun i : ι ↦ fun ω ↦ x ω i) P ∧
    ∀ i : ι, P.map (fun ω ↦ x ω i) = μ

@[simp]
lemma isIIDVec_iff (P : Measure Ω) (x : Ω → ι → ℝ) (μ : Measure ℝ) :
    IsIIDVec P x μ ↔
      (∀ i : ι, Measurable (fun ω ↦ x ω i)) ∧
        iIndepFun (fun i : ι ↦ fun ω ↦ x ω i) P ∧
        ∀ i : ι, P.map (fun ω ↦ x ω i) = μ := Iff.rfl

lemma IsIIDVec.measurable_coord (hx : IsIIDVec P x μ) (i : ι) :
    Measurable (fun ω ↦ x ω i) := hx.1 i

lemma IsIIDVec.aemeasurable_coord (hx : IsIIDVec P x μ) (i : ι) :
    AEMeasurable (fun ω ↦ x ω i) P := (hx.measurable_coord i).aemeasurable

lemma IsIIDVec.indep_coords (hx : IsIIDVec P x μ) :
    iIndepFun (fun i : ι ↦ fun ω ↦ x ω i) P := hx.2.1

lemma IsIIDVec.indepFun_coord (hx : IsIIDVec P x μ) {i j : ι} (hne : i ≠ j) :
    IndepFun (fun ω ↦ x ω i) (fun ω ↦ x ω j) P := hx.indep_coords.indepFun hne

lemma IsIIDVec.map_coord (hx : IsIIDVec P x μ) (i : ι) :
    P.map (fun ω ↦ x ω i) = μ := hx.2.2 i

lemma IsIIDVec.maxPointMassRV_coord (hx : IsIIDVec P x μ) (i : ι) :
    maxPointMassRV P (fun ω ↦ x ω i) = maxPointMass μ := by
  simp [maxPointMassRV, hx.map_coord i]

/-- The canonical product measure on $\iota \to \mathbb{R}$ for independent draws from $\mu$. -/
noncomputable def iidVecMeasure (ι : Type*) [Fintype ι] (μ : Measure ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ μ)

lemma iidVecMeasure_def (ι : Type*) [Fintype ι] (μ : Measure ℝ) :
    iidVecMeasure ι μ = Measure.pi (fun _ : ι ↦ μ) := rfl

instance isProbabilityMeasure_iidVecMeasure [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidVecMeasure ι μ) := by
  unfold iidVecMeasure; infer_instance

lemma isIIDVec_iidVecMeasure [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsIIDVec (iidVecMeasure ι μ) (id : (ι → ℝ) → (ι → ℝ)) μ := by
  classical
  exact ⟨fun i ↦ measurable_pi_apply i,
    iIndepFun_pi (μ := fun _ : ι ↦ μ) (X := fun _ z ↦ z) (fun _ ↦ aemeasurable_id),
    fun i ↦ (measurePreserving_eval (fun _ : ι ↦ μ) i).map_eq⟩

lemma exists_isIIDVec [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ x : (ι → ℝ) → (ι → ℝ), IsIIDVec (iidVecMeasure ι μ) x μ :=
  ⟨id, isIIDVec_iidVecMeasure μ⟩

lemma not_isIIDVec_const_one (ι : Type*) [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsIIDVec P (fun (_ : Ω) (_ : ι) ↦ (1 : ℝ)) (Measure.dirac 0) := fun h ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmap := h.map_coord i₀
  simp only [Measure.map_const, measure_univ, one_smul] at hmap
  have h1 := congr_arg (fun ν : Measure ℝ ↦ ν {1}) hmap
  simp at h1

lemma exists_not_isIIDVec (ι : Type*) [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ x : Ω → ι → ℝ, ¬ IsIIDVec P x (Measure.dirac 0) :=
  ⟨fun _ _ ↦ 1, not_isIIDVec_const_one ι P⟩

/-- A random vector $x : \Omega \to (\iota \to \mathbb{R})$ on $(\Omega, P)$ is an *independent
concentration-bounded vector* with parameter $p$ if every coordinate is measurable, the coordinates
are mutually independent under $P$, and every coordinate has concentration at most $p$. -/
def IsIndepBoundedVec (P : Measure Ω) (x : Ω → ι → ℝ) (p : ℝ) : Prop :=
  (∀ i : ι, Measurable (fun ω ↦ x ω i)) ∧
    iIndepFun (fun i : ι ↦ fun ω ↦ x ω i) P ∧
    ∀ i : ι, maxPointMassRV P (fun ω ↦ x ω i) ≤ p

@[simp]
lemma isIndepBoundedVec_iff (P : Measure Ω) (x : Ω → ι → ℝ) (p : ℝ) :
    IsIndepBoundedVec P x p ↔
      (∀ i : ι, Measurable (fun ω ↦ x ω i)) ∧
        iIndepFun (fun i : ι ↦ fun ω ↦ x ω i) P ∧
        ∀ i : ι, maxPointMassRV P (fun ω ↦ x ω i) ≤ p := Iff.rfl

lemma IsIndepBoundedVec.measurable_coord (hx : IsIndepBoundedVec P x p) (i : ι) :
    Measurable (fun ω ↦ x ω i) := hx.1 i

lemma IsIndepBoundedVec.aemeasurable_coord (hx : IsIndepBoundedVec P x p) (i : ι) :
    AEMeasurable (fun ω ↦ x ω i) P := (hx.measurable_coord i).aemeasurable

lemma IsIndepBoundedVec.indep_coords (hx : IsIndepBoundedVec P x p) :
    iIndepFun (fun i : ι ↦ fun ω ↦ x ω i) P := hx.2.1

lemma IsIndepBoundedVec.indepFun_coord (hx : IsIndepBoundedVec P x p) {i j : ι} (hne : i ≠ j) :
    IndepFun (fun ω ↦ x ω i) (fun ω ↦ x ω j) P := hx.indep_coords.indepFun hne

lemma IsIndepBoundedVec.maxPointMassRV_le (hx : IsIndepBoundedVec P x p) (i : ι) :
    maxPointMassRV P (fun ω ↦ x ω i) ≤ p := hx.2.2 i

lemma IsIndepBoundedVec.measureReal_coord_eq_le [IsFiniteMeasure P]
    (hx : IsIndepBoundedVec P x p) (i : ι) (a : ℝ) :
    P.real {ω | x ω i = a} ≤ p :=
  (measureReal_eq_le_maxPointMassRV P (hx.aemeasurable_coord i) a).trans (hx.maxPointMassRV_le i)

lemma IsIndepBoundedVec.mono (hx : IsIndepBoundedVec P x p) (hpq : p ≤ q) :
    IsIndepBoundedVec P x q :=
  ⟨hx.measurable_coord, hx.indep_coords, fun i ↦ (hx.maxPointMassRV_le i).trans hpq⟩

lemma IsIIDVec.isIndepBoundedVec (hx : IsIIDVec P x μ) (hp : maxPointMass μ ≤ p) :
    IsIndepBoundedVec P x p :=
  ⟨hx.measurable_coord, hx.indep_coords, fun i ↦ (hx.maxPointMassRV_coord i).le.trans hp⟩

lemma exists_isIndepBoundedVec [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ x : (ι → ℝ) → (ι → ℝ), IsIndepBoundedVec (iidVecMeasure ι μ) x (maxPointMass μ) :=
  ⟨id, (isIIDVec_iidVecMeasure μ).isIndepBoundedVec le_rfl⟩

lemma not_isIndepBoundedVec_const_zero [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (hp : p < 1) : ¬ IsIndepBoundedVec P (fun (_ : Ω) (_ : ι) ↦ (0 : ℝ)) p := fun hx ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle := hx.maxPointMassRV_le i₀
  simp only [maxPointMassRV, Measure.map_const, measure_univ, one_smul, maxPointMass_dirac] at hle
  linarith

lemma not_isIndepBoundedVec_of_lt_zero [Nonempty ι] (P : Measure Ω) (x : Ω → ι → ℝ) (hp : p < 0) :
    ¬ IsIndepBoundedVec P x p := fun hx ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  linarith [hx.maxPointMassRV_le i₀, maxPointMassRV_nonneg P (fun ω ↦ x ω i₀)]

lemma exists_not_isIndepBoundedVec [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (hp : p < 1) : ∃ x : Ω → ι → ℝ, ¬ IsIndepBoundedVec P x p :=
  ⟨fun _ _ ↦ 0, not_isIndepBoundedVec_const_zero P hp⟩

lemma IsIIDMatrix.row {n : ℕ} {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    (i : Fin n) : IsIIDVec P (fun ω j ↦ M ω i j) μ :=
  ⟨fun j ↦ hM.measurable_entry i j,
    hM.indep_entries.precomp (g := fun j : Fin n ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2,
    fun j ↦ hM.map_entry i j⟩

lemma IsIIDMatrix.col {n : ℕ} {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    (j : Fin n) : IsIIDVec P (fun ω i ↦ M ω i j) μ :=
  ⟨fun i ↦ hM.measurable_entry i j,
    hM.indep_entries.precomp (g := fun i : Fin n ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1,
    fun i ↦ hM.map_entry i j⟩

lemma IsIIDMatrix.lastRowPrefix {n : ℕ} {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsIIDMatrix P M μ) :
    IsIIDVec P (fun ω (j : Fin n) ↦ M ω (Fin.last n) j.castSucc) μ :=
  ⟨fun j ↦ hM.measurable_entry (Fin.last n) j.castSucc,
    hM.indep_entries.precomp (g := fun j : Fin n ↦ (Fin.last n, j.castSucc))
      fun _ _ h ↦ Fin.castSucc_inj.mp (Prod.mk.inj h).2,
    fun j ↦ hM.map_entry (Fin.last n) j.castSucc⟩

lemma IsIIDMatrix.lastColPrefix {n : ℕ} {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsIIDMatrix P M μ) :
    IsIIDVec P (fun ω (i : Fin n) ↦ M ω i.castSucc (Fin.last n)) μ :=
  ⟨fun i ↦ hM.measurable_entry i.castSucc (Fin.last n),
    hM.indep_entries.precomp (g := fun i : Fin n ↦ (i.castSucc, Fin.last n))
      fun _ _ h ↦ Fin.castSucc_inj.mp (Prod.mk.inj h).1,
    fun i ↦ hM.map_entry i.castSucc (Fin.last n)⟩

lemma IsIndepBoundedMatrix.row {n : ℕ} {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsIndepBoundedMatrix P M p) (i : Fin n) :
    IsIndepBoundedVec P (fun ω j ↦ M ω i j) p :=
  ⟨fun j ↦ hM.measurable_entry i j,
    hM.indep_entries.precomp (g := fun j : Fin n ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2,
    fun j ↦ hM.maxPointMassRV_le i j⟩

lemma IsIndepBoundedMatrix.col {n : ℕ} {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsIndepBoundedMatrix P M p) (j : Fin n) :
    IsIndepBoundedVec P (fun ω i ↦ M ω i j) p :=
  ⟨fun i ↦ hM.measurable_entry i j,
    hM.indep_entries.precomp (g := fun i : Fin n ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1,
    fun i ↦ hM.maxPointMassRV_le i j⟩

lemma IsIndepBoundedMatrix.lastRowPrefix {n : ℕ} {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsIndepBoundedMatrix P M p) :
    IsIndepBoundedVec P (fun ω (j : Fin n) ↦ M ω (Fin.last n) j.castSucc) p :=
  ⟨fun j ↦ hM.measurable_entry (Fin.last n) j.castSucc,
    hM.indep_entries.precomp (g := fun j : Fin n ↦ (Fin.last n, j.castSucc))
      fun _ _ h ↦ Fin.castSucc_inj.mp (Prod.mk.inj h).2,
    fun j ↦ hM.maxPointMassRV_le (Fin.last n) j.castSucc⟩

lemma IsIndepBoundedMatrix.lastColPrefix {n : ℕ} {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsIndepBoundedMatrix P M p) :
    IsIndepBoundedVec P (fun ω (i : Fin n) ↦ M ω i.castSucc (Fin.last n)) p :=
  ⟨fun i ↦ hM.measurable_entry i.castSucc (Fin.last n),
    hM.indep_entries.precomp (g := fun i : Fin n ↦ (i.castSucc, Fin.last n))
      fun _ _ h ↦ Fin.castSucc_inj.mp (Prod.mk.inj h).1,
    fun i ↦ hM.maxPointMassRV_le i.castSucc (Fin.last n)⟩

end VectorModels

/-! ### Real-Parameter Bernoulli Measure and Bridge to `ProbabilityTheory.bernoulliMeasure` -/

section RealBernoulliMeasure

/-- The real-parameter Bernoulli measure $\mathrm{Ber}(p) = p_+ \delta_1 + (1 - p)_+ \delta_0$ on
$\mathbb{R}$, agreeing with Mathlib's `ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p` for
$p \in [0, 1]$. -/
noncomputable def realBernoulliMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

lemma realBernoulliMeasure_def (p : ℝ) :
    realBernoulliMeasure p =
      ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0 := rfl

/-- Exact bridge from `realBernoulliMeasure` to Mathlib's `ProbabilityTheory.bernoulliMeasure` on
`unitInterval`. -/
@[simp]
lemma realBernoulliMeasure_coe_unitInterval (p : unitInterval) :
    realBernoulliMeasure (p : ℝ) = bernoulliMeasure (1 : ℝ) 0 p := by
  ext s _
  simp only [realBernoulliMeasure_def, bernoulliMeasure_def, add_apply, smul_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal]
  rw [ENNReal.coe_inj.mpr (Real.toNNReal_of_nonneg p.2.1),
    ENNReal.coe_inj.mpr (Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2))]
  rfl

/-- For $p \in [0, 1]$, `realBernoulliMeasure p` is a probability measure on $\mathbb{R}$. -/
lemma isProbabilityMeasure_realBernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (realBernoulliMeasure p) := by
  have heq : realBernoulliMeasure p = bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩ :=
    realBernoulliMeasure_coe_unitInterval ⟨p, hp0, hp1⟩
  rw [heq]
  infer_instance

@[simp]
lemma realBernoulliMeasure_singleton_one (p : ℝ) :
    realBernoulliMeasure p {1} = ENNReal.ofReal p := by
  simp [realBernoulliMeasure]

@[simp]
lemma realBernoulliMeasure_singleton_zero (p : ℝ) :
    realBernoulliMeasure p {0} = ENNReal.ofReal (1 - p) := by
  simp [realBernoulliMeasure]

lemma realBernoulliMeasure_real_singleton_one {p : ℝ} (hp0 : 0 ≤ p) :
    (realBernoulliMeasure p).real {1} = p := by
  simp [Measure.real, ENNReal.toReal_ofReal hp0]

lemma realBernoulliMeasure_real_singleton_zero {p : ℝ} (hp1 : p ≤ 1) :
    (realBernoulliMeasure p).real {0} = 1 - p := by
  simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

lemma realBernoulliMeasure_real_singleton_of_ne (p : ℝ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (realBernoulliMeasure p).real {a} = 0 := by
  simp [Measure.real, realBernoulliMeasure,
    Measure.dirac_apply' _ (measurableSet_singleton a), ha0, ha1]

lemma realBernoulliMeasure_compl_zero_one (p : ℝ) :
    realBernoulliMeasure p ({0, 1} : Set ℝ)ᶜ = 0 := by
  have hm : MeasurableSet (({0, 1} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
  simp [realBernoulliMeasure, Measure.dirac_apply' _ hm]

/-- For $0 \le p \le 1$, the maximum point mass of `realBernoulliMeasure p` is $\max(p, 1 - p)$. -/
lemma maxPointMass_realBernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    maxPointMass (realBernoulliMeasure p) = max p (1 - p) := by
  have : IsProbabilityMeasure (realBernoulliMeasure p) :=
    isProbabilityMeasure_realBernoulliMeasure hp0 hp1
  refine le_antisymm ?_ ?_
  · rw [maxPointMass_le_iff]
    intro a
    by_cases ha0 : a = 0
    · subst ha0; rw [realBernoulliMeasure_real_singleton_zero hp1]; exact le_max_right p (1 - p)
    · by_cases ha1 : a = 1
      · subst ha1; rw [realBernoulliMeasure_real_singleton_one hp0]; exact le_max_left p (1 - p)
      · rw [realBernoulliMeasure_real_singleton_of_ne p ha0 ha1]; exact le_max_of_le_left hp0
  · refine max_le ?_ ?_
    · simpa [realBernoulliMeasure_real_singleton_one hp0] using
        measureReal_singleton_le_maxPointMass (realBernoulliMeasure p) 1
    · simpa [realBernoulliMeasure_real_singleton_zero hp1] using
        measureReal_singleton_le_maxPointMass (realBernoulliMeasure p) 0

/-- The maximum point mass of `realBernoulliMeasure (1 / 2)` is $1 / 2$. -/
lemma maxPointMass_realBernoulliMeasure_half :
    maxPointMass (realBernoulliMeasure (1 / 2)) = 1 / 2 := by
  rw [maxPointMass_realBernoulliMeasure (by norm_num) (by norm_num)]; norm_num

/-- Maximum point mass of Mathlib's `ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p`. -/
lemma maxPointMass_bernoulliMeasure (p : unitInterval) :
    maxPointMass (bernoulliMeasure (1 : ℝ) 0 p) = max (p : ℝ) (1 - (p : ℝ)) := by
  rw [← realBernoulliMeasure_coe_unitInterval p]
  exact maxPointMass_realBernoulliMeasure p.2.1 p.2.2

end RealBernoulliMeasure

/-! ### Single-Variable Conditioning Bounds for Independent Random Variables -/

section IndepConditioning

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Let $X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ be independent measurable random
variables on a finite measure space $(\Omega, P)$, where $\beta$ has measurable equality and
measurable singletons. If for every $x \in E$ the singleton mass $P(Y = f(x))$ is at most
$q \ge 0$, then $P(X \in E \wedge Y = f(X)) \le q \cdot P(X \in E)$. -/
lemma IndepFun.measureReal_mem_and_eq_le_of_forall_mem {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSingletonClass β] [MeasurableEq β]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {E : Set α} (hE : MeasurableSet E) {f : α → β} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ x ∈ E, P.real {ω | Y ω = f x} ≤ q) :
    P.real {ω | X ω ∈ E ∧ Y ω = f (X ω)} ≤ q * P.real {ω | X ω ∈ E} := by
  let S : Set (α × β) := {z | z.1 ∈ E ∧ z.2 = f z.1}
  have hS : MeasurableSet S :=
    (hE.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
  have hmeas_eq : P {ω | X ω ∈ E ∧ Y ω = f (X ω)} = ((P.map X).prod (P.map Y)) S := by
    change P ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) = _
    rw [← Measure.map_apply (hX.prodMk hY) hS,
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map P Y
  have hslice : ∀ x : α, (P.map Y) (Prod.mk x ⁻¹' S) ≤
      Set.indicator E (fun _ ↦ ENNReal.ofReal q) x := fun x ↦ by
    by_cases hx : x ∈ E
    · have hpre_x : Prod.mk x ⁻¹' S = {f x} := by ext y; simp [S, hx]
      rw [hpre_x, Set.indicator_of_mem hx, Measure.map_apply hY (measurableSet_singleton (f x)),
        ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hq x hx)
    · have hpre_x : Prod.mk x ⁻¹' S = ∅ := by ext y; simp [S, hx]
      simp [hpre_x, hx]
  have hE_map : (P.map X) E = P {ω | X ω ∈ E} := Measure.map_apply hX hE
  have hle_lintegral : P {ω | X ω ∈ E ∧ Y ω = f (X ω)} ≤ ENNReal.ofReal q * P {ω | X ω ∈ E} := by
    rw [hmeas_eq, Measure.prod_apply hS, ← hE_map,
      ← lintegral_indicator_const hE (ENNReal.ofReal q)]
    exact lintegral_mono hslice
  have htop : ENNReal.ofReal q * P {ω | X ω ∈ E} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top P _) htop).mpr hle_lintegral
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0] using hreal

/-- If $X$ and $Y$ are independent measurable random variables on a finite measure space and every
singleton mass of $Y$ is at most $q \ge 0$, then
$P(X \in E \wedge Y = f(X)) \le q \cdot P(X \in E)$. -/
lemma IndepFun.measureReal_mem_and_eq_le {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSingletonClass β] [MeasurableEq β]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {E : Set α} (hE : MeasurableSet E) {f : α → β} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ b : β, P.real {ω | Y ω = b} ≤ q) :
    P.real {ω | X ω ∈ E ∧ Y ω = f (X ω)} ≤ q * P.real {ω | X ω ∈ E} :=
  hXY.measureReal_mem_and_eq_le_of_forall_mem hX hY hE hf hq0 fun x _ ↦ hq (f x)

/-- If $X$ and $Y$ are independent measurable random variables on a probability space and every
singleton mass of $Y$ is at most $q \ge 0$, then $P(Y = f(X)) \le q$. -/
lemma IndepFun.measureReal_eq_le {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSingletonClass β] [MeasurableEq β]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {f : α → β} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ b : β, P.real {ω | Y ω = b} ≤ q) :
    P.real {ω | Y ω = f (X ω)} ≤ q := by
  simpa using hXY.measureReal_mem_and_eq_le hX hY MeasurableSet.univ hf hq0 hq

/-- Complementary form of `IndepFun.measureReal_mem_and_eq_le`:
$(1 - q) P(X \in E) \le P(X \in E \wedge Y \ne f(X))$. -/
lemma IndepFun.one_sub_mul_le_measureReal_mem_and_ne {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSingletonClass β] [MeasurableEq β]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {E : Set α} (hE : MeasurableSet E) {f : α → β} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ b : β, P.real {ω | Y ω = b} ≤ q) :
    (1 - q) * P.real {ω | X ω ∈ E} ≤ P.real {ω | X ω ∈ E ∧ Y ω ≠ f (X ω)} := by
  let A : Set Ω := {ω | X ω ∈ E}
  let B : Set Ω := {ω | X ω ∈ E ∧ Y ω = f (X ω)}
  let C : Set Ω := {ω | X ω ∈ E ∧ Y ω ≠ f (X ω)}
  have hC : MeasurableSet C :=
    (hE.preimage hX).inter (measurableSet_eq_fun hY (hf.comp hX)).compl
  have hunion : A = B ∪ C := by
    ext ω; simp only [A, B, C, mem_ofPred_eq, mem_union]; tauto
  have hdisj : Disjoint B C := disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hadd : P.real A = P.real B + P.real C := by rw [hunion, measureReal_union hdisj hC]
  have hle : P.real B ≤ q * P.real A := hXY.measureReal_mem_and_eq_le hX hY hE hf hq0 hq
  linarith

lemma IndepFun.one_sub_mul_le_measureReal_mem_and_ne_of_maxPointMassRV_le
    {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSingletonClass β] [MeasurableEq β]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {E : Set α} (hE : MeasurableSet E) {f : α → β} (hf : Measurable f)
    {q : ℝ} (hq : maxPointMassRV P Y ≤ q) :
    (1 - q) * P.real {ω | X ω ∈ E} ≤ P.real {ω | X ω ∈ E ∧ Y ω ≠ f (X ω)} :=
  hXY.one_sub_mul_le_measureReal_mem_and_ne hX hY hE hf ((maxPointMassRV_nonneg P Y).trans hq)
    fun b ↦ (measureReal_eq_le_maxPointMassRV P hY.aemeasurable b).trans hq

end IndepConditioning

end ProbabilityTheory

/-! ### Variational Smallest Singular Value and Operator SVD Bridge -/

namespace Matrix

section SmallestSingularValue

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The smallest singular value $\sigma_{\min}(M) = \inf_{\|v\|_2 = 1} \|M v\|_2$ of a real
matrix $M \in \mathbb{R}^{m \times n}$, defined as the infimum over the Euclidean unit sphere in
`EuclideanSpace ℝ n`. -/
noncomputable def smallestSingularValue (M : Matrix m n ℝ) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖) ''
    {v : EuclideanSpace ℝ n | ‖v‖ = 1})

lemma smallestSingularValue_def (M : Matrix m n ℝ) :
    M.smallestSingularValue =
      sInf ((fun v : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖) ''
        {v : EuclideanSpace ℝ n | ‖v‖ = 1}) := rfl

private lemma bddBelow_image_norm_mulVec (M : Matrix m n ℝ) :
    BddBelow ((fun v : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖) ''
      {v : EuclideanSpace ℝ n | ‖v‖ = 1}) :=
  ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _⟩

private lemma nonempty_unitSphere [Nonempty n] :
    ({v : EuclideanSpace ℝ n | ‖v‖ = 1}).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty n›
  exact ⟨EuclideanSpace.single j₀ 1, by simp [PiLp.norm_single]⟩

@[simp]
lemma smallestSingularValue_nonneg (M : Matrix m n ℝ) : 0 ≤ M.smallestSingularValue :=
  Real.sInf_nonneg (by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _)

@[simp]
lemma smallestSingularValue_of_isEmpty [IsEmpty n] (M : Matrix m n ℝ) :
    M.smallestSingularValue = 0 := by
  have hempty : ({v : EuclideanSpace ℝ n | ‖v‖ = 1}) = ∅ := by
    ext v; simp [Subsingleton.elim v 0]
  simp [smallestSingularValue, hempty]

lemma smallestSingularValue_le_of_norm_eq_one (M : Matrix m n ℝ) {v : EuclideanSpace ℝ n}
    (hv : ‖v‖ = 1) :
    M.smallestSingularValue ≤ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ :=
  csInf_le (bddBelow_image_norm_mulVec M) ⟨v, hv, rfl⟩

lemma le_smallestSingularValue_iff [Nonempty n] (M : Matrix m n ℝ) {c : ℝ} :
    c ≤ M.smallestSingularValue ↔
      ∀ v : EuclideanSpace ℝ n, ‖v‖ = 1 → c ≤ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ := by
  rw [smallestSingularValue,
    le_csInf_iff (bddBelow_image_norm_mulVec M) (nonempty_unitSphere.image _)]
  simp

/-- Fundamental lower bound for the smallest singular value: for every real matrix
$M \in \mathbb{R}^{m \times n}$ and $v \in \mathbb{R}^n$,
$\sigma_{\min}(M) \|v\|_2 \le \|M v\|_2$. -/
theorem smallestSingularValue_mul_norm_le (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    M.smallestSingularValue * ‖v‖ ≤ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hle := smallestSingularValue_le_of_norm_eq_one M hu
    rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul, norm_smul, norm_inv, norm_norm] at hle
    exact (le_inv_mul_iff₀' hpos).mp hle

@[simp]
lemma smallestSingularValue_zero : (0 : Matrix m n ℝ).smallestSingularValue = 0 := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact smallestSingularValue_of_isEmpty 0
  · refine le_antisymm ?_ (smallestSingularValue_nonneg 0)
    obtain ⟨v, hv⟩ := nonempty_unitSphere (n := n)
    have hle := smallestSingularValue_le_of_norm_eq_one (0 : Matrix m n ℝ) hv
    simpa using hle

@[simp]
lemma smallestSingularValue_one [DecidableEq n] [Nonempty n] :
    (1 : Matrix n n ℝ).smallestSingularValue = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := nonempty_unitSphere (n := n)
    have hle := smallestSingularValue_le_of_norm_eq_one (1 : Matrix n n ℝ) hv
    have hv1 : ‖v‖ = 1 := hv
    rwa [one_mulVec, WithLp.toLp_ofLp, hv1] at hle
  · rw [le_smallestSingularValue_iff]
    intro v hv
    rw [one_mulVec, WithLp.toLp_ofLp, hv]

lemma exists_smallestSingularValue_pos [Nonempty n] :
    ∃ M : Matrix n n ℝ, 0 < M.smallestSingularValue := by
  classical
  exact ⟨1, by simp⟩

lemma exists_smallestSingularValue_eq_zero :
    ∃ M : Matrix m n ℝ, M.smallestSingularValue = 0 :=
  ⟨0, smallestSingularValue_zero⟩

private lemma continuous_norm_mulVec (M : Matrix m n ℝ) :
    Continuous fun v : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ := by
  have hmul : Continuous fun v : EuclideanSpace ℝ n ↦ M *ᵥ v.ofLp := by
    refine continuous_pi fun i ↦ ?_
    simp only [mulVec, dotProduct]
    fun_prop
  exact ((PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp hmul).norm

/-- On a non-empty finite index type $n$, the infimum defining $\sigma_{\min}(M)$ is attained at a
unit vector $v \in \mathbb{R}^n$. -/
theorem exists_norm_eq_one_and_eq_smallestSingularValue [Nonempty n] (M : Matrix m n ℝ) :
    ∃ v : EuclideanSpace ℝ n,
      ‖v‖ = 1 ∧ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ = M.smallestSingularValue := by
  have hS : {v : EuclideanSpace ℝ n | ‖v‖ = 1} = Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
    ext v; simp
  have hcomp : IsCompact ({v : EuclideanSpace ℝ n | ‖v‖ = 1}) := by
    rw [hS]; exact isCompact_sphere (0 : EuclideanSpace ℝ n) 1
  obtain ⟨v, hv, hmin⟩ :=
    hcomp.exists_isMinOn nonempty_unitSphere (continuous_norm_mulVec M).continuousOn
  refine ⟨v, hv, le_antisymm ?_ (smallestSingularValue_le_of_norm_eq_one M hv)⟩
  rw [le_smallestSingularValue_iff]
  exact fun w hw ↦ hmin hw

lemma smallestSingularValue_eq_zero_of_det_eq_zero [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.det = 0) : M.smallestSingularValue = 0 := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact smallestSingularValue_of_isEmpty M
  · obtain ⟨w, hw, hMw⟩ := exists_mulVec_eq_zero_iff.mpr hM
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 w
    have hu_ne : u ≠ 0 := fun h0 ↦ hw (congr_arg WithLp.ofLp h0)
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    refine le_antisymm ?_ (smallestSingularValue_nonneg M)
    have hle := smallestSingularValue_le_of_norm_eq_one M hunit
    simpa [u, WithLp.ofLp_smul, mulVec_smul, hMw] using hle

/-- On a non-empty finite index type $n$, a square matrix $M \in \mathbb{R}^{n \times n}$ has
$\sigma_{\min}(M) = 0$ if and only if $\det(M) = 0$. -/
theorem smallestSingularValue_eq_zero_iff_det_eq_zero [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℝ) : M.smallestSingularValue = 0 ↔ M.det = 0 := by
  refine ⟨fun h0 ↦ ?_, smallestSingularValue_eq_zero_of_det_eq_zero⟩
  obtain ⟨v, hv1, hMv⟩ := exists_norm_eq_one_and_eq_smallestSingularValue M
  rw [h0, norm_eq_zero] at hMv
  have hv_ne : v.ofLp ≠ 0 := fun h ↦ by
    have hv0 : v = 0 := by
      apply WithLp.ofLp_injective 2
      exact h
    simp [hv0] at hv1
  exact exists_mulVec_eq_zero_iff.mp ⟨v.ofLp, hv_ne, congr_arg WithLp.ofLp hMv⟩

/-- On a non-empty finite index type $n$, a square matrix $M \in \mathbb{R}^{n \times n}$ has
$\sigma_{\min}(M) > 0$ if and only if $\det(M)$ is a unit. -/
theorem smallestSingularValue_pos_iff_isUnit [DecidableEq n] [Nonempty n] (M : Matrix n n ℝ) :
    0 < M.smallestSingularValue ↔ IsUnit M.det := by
  rw [(smallestSingularValue_nonneg M).lt_iff_ne', ne_eq,
    smallestSingularValue_eq_zero_iff_det_eq_zero M, isUnit_iff_ne_zero]

private lemma norm_toLp_le_sqrt_card_mul {ι : Type*} [Fintype ι] {v : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : ι, |v i| ≤ B) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * B) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : ι, (v i) ^ 2 ≤ ∑ _i : ι, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp hsq

private lemma abs_dotProduct_le_norm_mul_norm (u v : EuclideanSpace ℝ n) :
    |dotProduct u.ofLp v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  have h : dotProduct u.ofLp v.ofLp = inner ℝ v u := by
    simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm
  rw [h, real_inner_comm]
  exact abs_real_inner_le_norm u v

open scoped Matrix.Norms.Elementwise in
private lemma norm_mulVec_le_sqrt_card_mul_norm (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤
      Real.sqrt ((Fintype.card m : ℝ) * Fintype.card n) * ‖M‖ * ‖v‖ := by
  have hrow : ∀ i : m, |(M *ᵥ v.ofLp) i| ≤ Real.sqrt (Fintype.card n) * ‖M‖ * ‖v‖ := by
    intro i
    have hri : ‖WithLp.toLp 2 (M i)‖ ≤ Real.sqrt (Fintype.card n) * ‖M‖ :=
      norm_toLp_le_sqrt_card_mul (norm_nonneg M) fun _ ↦ Matrix.norm_apply_le_norm M
    calc
      |(M *ᵥ v.ofLp) i| = |dotProduct (WithLp.toLp 2 (M i)).ofLp v.ofLp| := rfl
      _ ≤ ‖WithLp.toLp 2 (M i)‖ * ‖v‖ := abs_dotProduct_le_norm_mul_norm (WithLp.toLp 2 (M i)) v
      _ ≤ (Real.sqrt (Fintype.card n) * ‖M‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hri (norm_nonneg v)
  have hbound := norm_toLp_le_sqrt_card_mul
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg M)) (norm_nonneg v)) hrow
  calc
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤
        Real.sqrt (Fintype.card m) * (Real.sqrt (Fintype.card n) * ‖M‖ * ‖v‖) := hbound
    _ = (Real.sqrt (Fintype.card m) * Real.sqrt (Fintype.card n)) * ‖M‖ * ‖v‖ := by ring
    _ = Real.sqrt ((Fintype.card m : ℝ) * Fintype.card n) * ‖M‖ * ‖v‖ := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]

open scoped Matrix.Norms.Elementwise NNReal in
/-- With respect to the entrywise supremum norm `Matrix.Norms.Elementwise`, `smallestSingularValue`
is $\sqrt{|m| \cdot |n|}$-Lipschitz. -/
theorem lipschitzWith_smallestSingularValue :
    LipschitzWith ⟨Real.sqrt ((Fintype.card m : ℝ) * Fintype.card n), Real.sqrt_nonneg _⟩
      (smallestSingularValue (m := m) (n := n)) := by
  let K : ℝ≥0 := ⟨Real.sqrt ((Fintype.card m : ℝ) * Fintype.card n), Real.sqrt_nonneg _⟩
  have hK : (K : ℝ) = Real.sqrt ((Fintype.card m : ℝ) * Fintype.card n) := rfl
  rcases isEmpty_or_nonempty n with _ | _
  · refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
    rw [smallestSingularValue_of_isEmpty, smallestSingularValue_of_isEmpty, dist_self]
    exact mul_nonneg K.2 dist_nonneg
  · refine LipschitzWith.of_dist_le_mul fun M N ↦ ?_
    have hone : ∀ A B : Matrix m n ℝ,
        A.smallestSingularValue - B.smallestSingularValue ≤ (K : ℝ) * ‖A - B‖ := fun A B ↦ by
      obtain ⟨v, hv1, hBv⟩ := exists_norm_eq_one_and_eq_smallestSingularValue B
      have hsub : WithLp.toLp 2 (A *ᵥ v.ofLp) - WithLp.toLp 2 (B *ᵥ v.ofLp) =
          WithLp.toLp 2 ((A - B) *ᵥ v.ofLp) := by ext i; simp [sub_mulVec]
      have htri : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ - ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ≤
          ‖WithLp.toLp 2 ((A - B) *ᵥ v.ofLp)‖ := hsub ▸ norm_sub_norm_le _ _
      have hAB : ‖WithLp.toLp 2 ((A - B) *ᵥ v.ofLp)‖ ≤ (K : ℝ) * ‖A - B‖ := by
        simpa [hK, hv1] using norm_mulVec_le_sqrt_card_mul_norm (A - B) v
      linarith [smallestSingularValue_le_of_norm_eq_one A hv1]
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    refine ⟨hone M N, ?_⟩
    have hNM := hone N M
    rw [norm_sub_rev] at hNM
    linarith

/-- The smallest singular value $\sigma_{\min} : \mathbb{R}^{m \times n} \to \mathbb{R}$ is
continuous. -/
theorem continuous_smallestSingularValue :
    Continuous (smallestSingularValue (m := m) (n := n)) := by
  open scoped Matrix.Norms.Elementwise in
  exact lipschitzWith_smallestSingularValue.continuous

/-- The smallest singular value $\sigma_{\min} : \mathbb{R}^{m \times n} \to \mathbb{R}$ is Borel
measurable. -/
theorem measurable_smallestSingularValue :
    Measurable (smallestSingularValue (m := m) (n := n)) :=
  continuous_smallestSingularValue.measurable

/-- Inverse $\ell_2$ operator bound: for an invertible square matrix
$M \in \mathbb{R}^{n \times n}$ on a non-empty index type $n$,
$\|M^{-1} w\|_2 \le \sigma_{\min}(M)^{-1} \|w\|_2$. -/
theorem norm_inv_mulVec_le [DecidableEq n] [Nonempty n] {M : Matrix n n ℝ}
    (hM : IsUnit M.det) (w : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (M⁻¹ *ᵥ w.ofLp)‖ ≤ M.smallestSingularValue⁻¹ * ‖w‖ := by
  have hpos : 0 < M.smallestSingularValue := (smallestSingularValue_pos_iff_isUnit M).mpr hM
  have hle := smallestSingularValue_mul_norm_le M (WithLp.toLp 2 (M⁻¹ *ᵥ w.ofLp))
  rw [WithLp.ofLp_toLp, mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec, WithLp.toLp_ofLp] at hle
  exact (le_inv_mul_iff₀ hpos).mpr hle

/-- Bilinear form bound: for an invertible square matrix $M \in \mathbb{R}^{n \times n}$ on a
non-empty index type $n$ and vectors $u, w \in \mathbb{R}^n$,
$|u \cdot (M^{-1} w)| \le \|u\|_2 \|w\|_2 \sigma_{\min}(M)^{-1}$. -/
theorem abs_dotProduct_inv_mulVec_le [DecidableEq n] [Nonempty n] {M : Matrix n n ℝ}
    (hM : IsUnit M.det) (u w : EuclideanSpace ℝ n) :
    |dotProduct u.ofLp (M⁻¹ *ᵥ w.ofLp)| ≤ ‖u‖ * ‖w‖ * M.smallestSingularValue⁻¹ := by
  calc
    |dotProduct u.ofLp (M⁻¹ *ᵥ w.ofLp)| =
        |dotProduct u.ofLp (WithLp.toLp 2 (M⁻¹ *ᵥ w.ofLp)).ofLp| := rfl
    _ ≤ ‖u‖ * ‖WithLp.toLp 2 (M⁻¹ *ᵥ w.ofLp)‖ :=
      abs_dotProduct_le_norm_mul_norm u (WithLp.toLp 2 (M⁻¹ *ᵥ w.ofLp))
    _ ≤ ‖u‖ * (M.smallestSingularValue⁻¹ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (norm_inv_mulVec_le hM w) (norm_nonneg u)
    _ = ‖u‖ * ‖w‖ * M.smallestSingularValue⁻¹ := by ring

end SmallestSingularValue

section OperatorSingularValuesBridge

private lemma norm_toEuclideanLin_unitary_mul {d : ℕ} (U : unitaryGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖toEuclideanLin (U : Matrix (Fin d) (Fin d) ℝ) x‖ = ‖x‖ := by
  have hU := Unitary.map_mem (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) U.property
  simpa only [← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe] using
    ContinuousLinearMap.norm_map_of_mem_unitary hU x

/-- Operator-theoretic SVD bridge: for every $n \ge 1$ and every real $n \times n$ matrix $M$,
`M.smallestSingularValue` equals the last ($0$-indexed `(n - 1)`-th) singular value of
`Matrix.toEuclideanLin M`. -/
theorem smallestSingularValue_eq_singularValues_sub_one {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M.smallestSingularValue = (toEuclideanLin M).singularValues (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨U, V, hM⟩ := exists_unitary_mul_diagonal_mul_unitary M
  set σ : Fin n → ℝ := fun i ↦ (toEuclideanLin M).singularValues i
  let i_min : Fin n := ⟨n - 1, by omega⟩
  have hσ_nonneg : ∀ j : Fin n, 0 ≤ σ j := fun j ↦ (toEuclideanLin M).singularValues_nonneg j
  have hσ_ge : ∀ j : Fin n, σ i_min ≤ σ j := fun j ↦
    (toEuclideanLin M).singularValues_antitone (by dsimp [i_min]; omega)
  have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ =
        ‖toEuclideanLin (diagonal σ) (toEuclideanLin (V : Matrix (Fin n) (Fin n) ℝ) v)‖ := by
    intro v
    have hlin : WithLp.toLp 2 (M *ᵥ v.ofLp) = toEuclideanLin M v := rfl
    rw [hlin, hM, toEuclideanLin, toLpLin_mul_same, toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply]
    exact norm_toEuclideanLin_unitary_mul U _
  refine le_antisymm ?_ ?_
  · let e_min : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i_min 1
    let v_star : EuclideanSpace ℝ (Fin n) :=
      toEuclideanLin ((star V : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) e_min
    have hv_norm : ‖v_star‖ = 1 := by
      rw [norm_toEuclideanLin_unitary_mul (star V) e_min]
      simp [e_min, PiLp.norm_single]
    have hVv : toEuclideanLin (V : Matrix (Fin n) (Fin n) ℝ) v_star = e_min := by
      change (toEuclideanLin (V : Matrix (Fin n) (Fin n) ℝ))
        ((toEuclideanLin ((star V : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) e_min) =
        e_min
      rw [← LinearMap.comp_apply, toEuclideanLin, ← toLpLin_mul_same]
      have hmul : (V : Matrix (Fin n) (Fin n) ℝ) *
          ((star V : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Unitary.mul_star_self_of_mem V.2
      rw [hmul, toLpLin_one, LinearMap.id_apply]
    have hle := smallestSingularValue_le_of_norm_eq_one M hv_norm
    rw [hnorm_eq v_star, hVv] at hle
    have hdiag_e : toEuclideanLin (diagonal σ) e_min = EuclideanSpace.single i_min (σ i_min) := by
      ext j
      change (diagonal σ *ᵥ e_min.ofLp) j = (Pi.single i_min (σ i_min) : Fin n → ℝ) j
      rw [show e_min.ofLp = (Pi.single i_min 1 : Fin n → ℝ) from rfl, diagonal_mulVec_single,
        mul_one]
    rw [hdiag_e, PiLp.norm_single, Real.norm_of_nonneg (hσ_nonneg i_min)] at hle
    exact hle
  · rw [le_smallestSingularValue_iff]
    intro v hv
    rw [hnorm_eq v]
    set y : EuclideanSpace ℝ (Fin n) := toEuclideanLin (V : Matrix (Fin n) (Fin n) ℝ) v
    have hy_norm : ‖y‖ = 1 := by rw [norm_toEuclideanLin_unitary_mul V v, hv]
    have hsq : σ i_min ^ 2 ≤ ‖toEuclideanLin (diagonal σ) y‖ ^ 2 := by
      have hy_sum : ∑ j : Fin n, (y.ofLp j) ^ 2 = 1 := by
        have h1 := (EuclideanSpace.real_norm_sq_eq y).symm
        rwa [hy_norm, one_pow] at h1
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        σ i_min ^ 2 = σ i_min ^ 2 * ∑ j : Fin n, (y.ofLp j) ^ 2 := by rw [hy_sum, mul_one]
        _ = ∑ j : Fin n, σ i_min ^ 2 * (y.ofLp j) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin n, ((toEuclideanLin (diagonal σ) y).ofLp j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hcoord : (toEuclideanLin (diagonal σ) y).ofLp j = σ j * y.ofLp j := by
            change (diagonal σ *ᵥ y.ofLp) j = σ j * y.ofLp j
            rw [mulVec_diagonal]
          rw [hcoord, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hσ_nonneg i_min) (hσ_ge j) 2) (sq_nonneg _)
    exact (sq_le_sq₀ (hσ_nonneg i_min) (norm_nonneg _)).mp hsq

/-- For $1 \times 1$ real matrices, $\sigma_{\min}(A) = |A_{0,0}|$. -/
@[simp]
theorem smallestSingularValue_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A.smallestSingularValue = |A 0 0| := by
  refine le_antisymm ?_ ?_
  · let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hle := smallestSingularValue_le_of_norm_eq_one A he0
    have hAe : WithLp.toLp 2 (A *ᵥ e0.ofLp) = EuclideanSpace.single 0 (A 0 0) := by
      ext i; fin_cases i
      change (A *ᵥ (Pi.single 0 1 : Fin 1 → ℝ)) 0 = (Pi.single 0 (A 0 0) : Fin 1 → ℝ) 0
      simp [mulVec, dotProduct]
    rwa [hAe, PiLp.norm_single, Real.norm_eq_abs] at hle
  · rw [le_smallestSingularValue_iff]
    intro v hv
    have hv0 : |v.ofLp 0| = 1 := by
      have hsq := EuclideanSpace.real_norm_sq_eq v
      rw [hv, one_pow, Fin.sum_univ_one, ← sq_abs] at hsq
      nlinarith [abs_nonneg (v.ofLp 0)]
    have hsq := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (A *ᵥ v.ofLp))
    rw [Fin.sum_univ_one] at hsq
    have hmul : (WithLp.toLp 2 (A *ᵥ v.ofLp)).ofLp 0 = A 0 0 * v.ofLp 0 := by
      change (A *ᵥ v.ofLp) 0 = A 0 0 * v.ofLp 0; simp [mulVec, dotProduct]
    have hsq2 : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 = |A 0 0| ^ 2 := by
      rw [hsq, hmul, ← sq_abs (A 0 0 * v.ofLp 0), abs_mul, hv0, mul_one]
    exact ((sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq2).ge

end OperatorSingularValuesBridge

end Matrix

/-! ### Unconditional Low-Dimensional Base Cases ($n = 1$ and $n = 2$) -/

namespace ProbabilityTheory

section LowDimensionalBaseCases

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Dimension $n = 1$ smallest singular value tail identity: for any $1 \times 1$ random matrix $M$
and any $t : \mathbb{R}$, $\mathbb{P}(\sigma_{\min}(M) \le t) = \mathbb{P}(|M_{0,0}| \le t)$. -/
theorem measureReal_smallestSingularValue_fin_one_le_eq (P : Measure Ω)
    (M : Ω → Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ) :
    P.real {ω | (M ω).smallestSingularValue ≤ t} = P.real {ω | |M ω 0 0| ≤ t} := by
  simp only [Matrix.smallestSingularValue_fin_one]

/-- Dimension $n = 1$ singularity bound: for any independent concentration-bounded $1 \times 1$
random matrix $M$ with parameter $p$, $\mathbb{P}(\det M = 0) \le p$. -/
theorem IsIndepBoundedMatrix.measureReal_det_fin_one_eq_zero_le {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → Matrix (Fin 1) (Fin 1) ℝ} {p : ℝ} (hM : IsIndepBoundedMatrix P M p) :
    P.real {ω | (M ω).det = 0} ≤ p := by
  simpa only [Matrix.det_fin_one] using hM.measureReal_entry_eq_le 0 0 0

/-- Dimension $n = 1$ exact singularity identity for identically distributed $1 \times 1$ matrices:
$\mathbb{P}(\det M = 0) = \mu_{\mathbb{R}}(\{0\})$. -/
theorem IsIIDMatrix.measureReal_det_fin_one_eq_zero {P : Measure Ω}
    {M : Ω → Matrix (Fin 1) (Fin 1) ℝ} {μ : Measure ℝ} (hM : IsIIDMatrix P M μ) :
    P.real {ω | (M ω).det = 0} = μ.real {0} := by
  have heq : {ω | (M ω).det = 0} = (fun ω ↦ M ω 0 0) ⁻¹' ({0} : Set ℝ) := by ext ω; simp
  rw [heq, ← map_measureReal_apply (hM.measurable_entry 0 0) (measurableSet_singleton 0),
    hM.map_entry 0 0]

private lemma IndepFun.measureReal_eq_zero_and_eq_zero_le {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) {p : ℝ} (hp0 : 0 ≤ p)
    (hX0 : P.real {ω | X ω = 0} ≤ p) (hY0 : P.real {ω | Y ω = 0} ≤ p) :
    P.real {ω | X ω = 0 ∧ Y ω = 0} ≤ p ^ 2 := by
  have hinter : {ω | X ω = 0 ∧ Y ω = 0} = X ⁻¹' {0} ∩ Y ⁻¹' {0} := rfl
  have hmul : P.real (X ⁻¹' {0} ∩ Y ⁻¹' {0}) = P.real (X ⁻¹' {0}) * P.real (Y ⁻¹' {0}) := by
    rw [Measure.real, Measure.real, Measure.real,
      hXY.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton 0)
        (measurableSet_singleton 0), ENNReal.toReal_mul]
  rw [hinter, hmul, sq]
  exact mul_le_mul hX0 hY0 measureReal_nonneg hp0

/-- Dimension $n = 2$ standard Lean axioms singularity bound: for every independent
  concentration-bounded
$2 \times 2$ random matrix $M$ with parameter $p \ge 0$ on a probability space,
$\mathbb{P}(\det M = 0) \le p + 2 p^2$. -/
theorem IsIndepBoundedMatrix.measureReal_det_fin_two_eq_zero_le {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ}
    (hM : IsIndepBoundedMatrix P M p) (hp0 : 0 ≤ p) :
    P.real {ω | (M ω).det = 0} ≤ p + 2 * p ^ 2 := by
  let S : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}
  have hind_S : IndepFun (fun ω (ij : S) ↦ M ω ij.1.1 ij.1.2) (fun ω ↦ M ω 1 1) P := by
    simpa [Function.comp_def] using
      (hM.indep_entries.indepFun_finset S {(1, 1)} (Finset.disjoint_singleton_right.mpr (by decide))
        (fun ij ↦ hM.measurable_entry ij.1 ij.2)).comp measurable_id
        (measurable_pi_apply ⟨(1, 1), Finset.mem_singleton_self _⟩)
  let e3 : (S → ℝ) → ℝ × ℝ × ℝ := fun u ↦
    (u ⟨(0, 0), by decide⟩, u ⟨(0, 1), by decide⟩, u ⟨(1, 0), by decide⟩)
  have he3 : Measurable e3 :=
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hind_XY : IndepFun (fun ω ↦ (M ω 0 0, M ω 0 1, M ω 1 0)) (fun ω ↦ M ω 1 1) P := by
    simpa [Function.comp_def, e3] using hind_S.comp he3 measurable_id
  have hX_meas : Measurable (fun ω ↦ (M ω 0 0, M ω 0 1, M ω 1 0)) :=
    (hM.measurable_entry 0 0).prodMk ((hM.measurable_entry 0 1).prodMk (hM.measurable_entry 1 0))
  let E : Set (ℝ × ℝ × ℝ) := {z | z.1 ≠ 0}
  have hE : MeasurableSet E := (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_fst
  let f : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.1 * z.2.2 / z.1
  have hf : Measurable f := (measurable_snd.fst.mul measurable_snd.snd).div measurable_fst
  let A₁ : Set Ω := {ω | M ω 0 0 ≠ 0 ∧ (M ω).det = 0}
  let A₂ : Set Ω := {ω | M ω 0 0 = 0 ∧ M ω 0 1 = 0}
  let A₃ : Set Ω := {ω | M ω 0 0 = 0 ∧ M ω 1 0 = 0}
  have hcase_ne : P.real A₁ ≤ p := by
    have hset : A₁ =
        {ω | (M ω 0 0, M ω 0 1, M ω 1 0) ∈ E ∧ M ω 1 1 = f (M ω 0 0, M ω 0 1, M ω 1 0)} := by
      ext ω
      simp only [A₁, Set.mem_ofPred_eq, Matrix.det_fin_two, E, f]
      exact ⟨fun ⟨hne, hdet⟩ ↦ ⟨hne, by rw [eq_div_iff hne]; linarith⟩,
        fun ⟨hne, heq⟩ ↦ ⟨hne, by linarith [(eq_div_iff hne).mp heq]⟩⟩
    rw [hset]
    have hbound := hind_XY.measureReal_mem_and_eq_le hX_meas (hM.measurable_entry 1 1) hE hf hp0
      (fun b ↦ hM.measureReal_entry_eq_le 1 1 b)
    have hprob_le : P.real {ω | (M ω 0 0, M ω 0 1, M ω 1 0) ∈ E} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans probReal_univ.le
    exact hbound.trans ((mul_le_mul_of_nonneg_left hprob_le hp0).trans_eq (mul_one p))
  have hpair01 : P.real A₂ ≤ p ^ 2 :=
    (hM.indepFun_entry (by decide)).measureReal_eq_zero_and_eq_zero_le hp0
      (hM.measureReal_entry_eq_le 0 0 0) (hM.measureReal_entry_eq_le 0 1 0)
  have hpair10 : P.real A₃ ≤ p ^ 2 :=
    (hM.indepFun_entry (by decide)).measureReal_eq_zero_and_eq_zero_le hp0
      (hM.measureReal_entry_eq_le 0 0 0) (hM.measureReal_entry_eq_le 1 0 0)
  have hsub : {ω | (M ω).det = 0} ⊆ A₁ ∪ A₂ ∪ A₃ := fun ω hω ↦ by
    by_cases h00 : M ω 0 0 = 0
    · have hdet : M ω 0 0 * M ω 1 1 - M ω 0 1 * M ω 1 0 = 0 := by
        simpa [Matrix.det_fin_two] using hω
      rw [h00, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
      exact hdet.elim (fun h01 ↦ Or.inl (Or.inr ⟨h00, h01⟩)) (fun h10 ↦ Or.inr ⟨h00, h10⟩)
    · exact Or.inl (Or.inl ⟨h00, hω⟩)
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) (A₁ ∪ A₂) A₃,
    measureReal_union_le (μ := P) A₁ A₂]

private def boolToRealMatrixFinTwo (B : Fin 2 × Fin 2 → Bool) : (Fin 2 × Fin 2) → ℝ :=
  fun ij ↦ if B ij then 1 else 0

private lemma boolToRealMatrixFinTwo_injective :
    Function.Injective boolToRealMatrixFinTwo := fun B₁ B₂ h ↦ by
  funext ij
  have hij := congr_fun h ij
  cases h1 : B₁ ij <;> cases h2 : B₂ ij <;> simp [boolToRealMatrixFinTwo, h1, h2] at hij ⊢

private def isSingularFinTwoBool (B : Fin 2 × Fin 2 → Bool) : Bool :=
  decide ((if B (0, 0) then (1 : ℤ) else 0) * (if B (1, 1) then 1 else 0) -
    (if B (0, 1) then 1 else 0) * (if B (1, 0) then 1 else 0) = 0)

private lemma isSingularFinTwoBool_iff (B : Fin 2 × Fin 2 → Bool) :
    isSingularFinTwoBool B = true ↔ (iidMatrixVar 2 (boolToRealMatrixFinTwo B)).det = 0 := by
  simp only [isSingularFinTwoBool, decide_eq_true_iff, Matrix.det_fin_two, iidMatrixVar_apply,
    boolToRealMatrixFinTwo]
  cases B (0, 0) <;> cases B (0, 1) <;> cases B (1, 0) <;> cases B (1, 1) <;> norm_num

private lemma card_singularFinTwoBool :
    (Finset.univ.filter fun B : Fin 2 × Fin 2 → Bool ↦ isSingularFinTwoBool B = true).card = 10 :=
  by decide

/-- Exact singularity probability of the canonical $2 \times 2$ fair $\{0, 1\}$-Bernoulli random
matrix: $\mathbb{P}_{2, \mathrm{Ber}(1/2)}(\det M^{\mathrm{can}}_2 = 0) = 5 / 8$. -/
theorem measureReal_det_iidMatrixVar_fin_two_realBernoulliMeasure_half :
    (iidMatrixMeasure 2 (realBernoulliMeasure (1 / 2))).real
      {ω | (iidMatrixVar 2 ω).det = 0} = 5 / 8 := by
  let P := iidMatrixMeasure 2 (realBernoulliMeasure (1 / 2))
  have : IsProbabilityMeasure (realBernoulliMeasure (1 / 2)) :=
    isProbabilityMeasure_realBernoulliMeasure (by norm_num) (by norm_num)
  have hIID : IsIIDMatrix P (iidMatrixVar 2) (realBernoulliMeasure (1 / 2)) :=
    isIIDMatrix_iidMatrixMeasure 2 _
  let S : (Fin 2 × Fin 2 → Bool) → Set ((Fin 2 × Fin 2) → ℝ) :=
    fun B ↦ {ω | ω = boolToRealMatrixFinTwo B}
  have hSm : ∀ B, MeasurableSet (S B) := fun B ↦ by
    have h : S B = ⋂ ij : Fin 2 × Fin 2,
        (fun ω : (Fin 2 × Fin 2) → ℝ ↦ ω ij) ⁻¹' {boolToRealMatrixFinTwo B ij} := by
      ext ω; simp [S, funext_iff]
    rw [h]
    exact MeasurableSet.iInter fun ij ↦ measurable_pi_apply ij (measurableSet_singleton _)
  have hatom : ∀ B, P.real (S B) = 1 / 16 := fun B ↦ by
    have hset : S B = ⋂ ij ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        (fun ω : (Fin 2 × Fin 2) → ℝ ↦ iidMatrixVar 2 ω ij.1 ij.2) ⁻¹'
          {boolToRealMatrixFinTwo B ij} := by
      ext ω; simp [S, funext_iff]
    have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hIID.indep_entries) Finset.univ
      (sets := fun ij ↦ {boolToRealMatrixFinTwo B ij}) (fun _ _ ↦ measurableSet_singleton _)
    have hcoord : ∀ ij : Fin 2 × Fin 2,
        P ((fun ω : (Fin 2 × Fin 2) → ℝ ↦ iidMatrixVar 2 ω ij.1 ij.2) ⁻¹'
          {boolToRealMatrixFinTwo B ij}) = ENNReal.ofReal (1 / 2) := fun ij ↦ by
      rw [← Measure.map_apply (hIID.measurable_entry ij.1 ij.2) (measurableSet_singleton _),
        hIID.map_entry ij.1 ij.2]
      cases hB : B ij
      · rw [show boolToRealMatrixFinTwo B ij = 0 by simp [boolToRealMatrixFinTwo, hB],
          realBernoulliMeasure_singleton_zero]
        norm_num
      · rw [show boolToRealMatrixFinTwo B ij = 1 by simp [boolToRealMatrixFinTwo, hB],
          realBernoulliMeasure_singleton_one]
    have hP : P (S B) = ENNReal.ofReal (1 / 16) := by
      rw [hset, hind]
      simp_rw [hcoord, Finset.prod_const]
      have hcard : (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 := by decide
      rw [hcard, ← ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [Measure.real, hP, ENNReal.toReal_ofReal (by norm_num)]
  have hae : ∀ᵐ ω ∂P, ∃ B : Fin 2 × Fin 2 → Bool, ω = boolToRealMatrixFinTwo B := by
    have hall : ∀ᵐ ω ∂P, ∀ ij : Fin 2 × Fin 2, ω ij = 0 ∨ ω ij = 1 := by
      rw [Filter.eventually_all]
      intro ij
      let s : Set ℝ := ({0, 1} : Set ℝ)ᶜ
      have hs : MeasurableSet s :=
        ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
      have hnull : P ((fun ω : (Fin 2 × Fin 2) → ℝ ↦ iidMatrixVar 2 ω ij.1 ij.2) ⁻¹' s) = 0 := by
        rw [← Measure.map_apply (hIID.measurable_entry ij.1 ij.2) hs, hIID.map_entry ij.1 ij.2,
          realBernoulliMeasure_compl_zero_one]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
      simpa [s] using hω
    filter_upwards [hall] with ω hω
    refine ⟨fun ij ↦ decide (ω ij = 1), funext fun ij ↦ ?_⟩
    rcases hω ij with h0 | h1
    · simp [boolToRealMatrixFinTwo, h0]
    · simp [boolToRealMatrixFinTwo, h1]
  let F : Finset (Fin 2 × Fin 2 → Bool) :=
    Finset.univ.filter fun B ↦ isSingularFinTwoBool B = true
  have hae_event : ({ω | (iidMatrixVar 2 ω).det = 0} : Set ((Fin 2 × Fin 2) → ℝ)) =ᵐ[P]
      ⋃ B ∈ F, S B := by
    filter_upwards [hae] with ω ⟨B, hB⟩
    change ((iidMatrixVar 2 ω).det = 0) ↔ (ω ∈ ⋃ B' ∈ F, S B')
    rw [Set.mem_iUnion₂]
    exact ⟨fun hdet ↦ ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B,
        (isSingularFinTwoBool_iff B).mpr (hB ▸ hdet)⟩, hB⟩,
      fun ⟨B', hB', hωB'⟩ ↦ hωB' ▸ (isSingularFinTwoBool_iff B').mp (Finset.mem_filter.mp hB').2⟩
  have hdisj : Set.PairwiseDisjoint (↑F) S := fun B₁ _ B₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (boolToRealMatrixFinTwo_injective (h1.symm.trans h2))
  rw [measureReal_congr hae_event, measureReal_biUnion_finset hdisj (fun B _ ↦ hSm B)]
  simp_rw [hatom]
  rw [Finset.sum_const, card_singularFinTwoBool]
  norm_num

end LowDimensionalBaseCases

end ProbabilityTheory
