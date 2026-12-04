module

public import PaperLib.Probability.Martingale.Transform.Isometry

/-!
# Stopping-Time Principal Sets and Conditional Sparsity

Discrete-time stopping-time principal set construction (following Tanaka–Terasawa and
Chen–Jiao–Quan–Wu) for a nonnegative transition family $\gamma : \mathbb{N} \times \mathbb{N}
\times \Omega \to \mathbb{R}$ on a filtered measure space $(\Omega, \mathcal{F}, \mu)$:

1. **Conditionally sparse transitions (`MeasureTheory.IsConditionallySparseTransition`)**:
   nonnegativity, $\mathcal{F}_{\max(n, m)}$-strong measurability, conditional relative sparsity
   $\mu(A \cap \{\exists m > n,\, \gamma(n, m) > C\}) \le
   \mu(A \cap \{\forall m > n,\, \gamma(n, m) \le C\})$ for $A \in \mathcal{F}_n$, threshold
   monotonicity, and the half-measure criterion.
2. **Strict exceedance hitting times (`MeasureTheory.firstExceedTime`)**: level/top/finite
   characterizations, unconditional $\mathcal{F}_j$-measurability, and level-set disjointness.
3. **Inductive principal sets (`MeasureTheory.principalSet`)**: generation-$(m + 1)$ sets with
   endpoints $\kappa_1(P) < \kappa_2(P)$, stopping times `MeasureTheory.principalStopTime`, and
   disjoint cores $E(P) = P \cap \{\tau_P = \infty\}$ (`MeasureTheory.principalCore`), proving tree
   nesting, disjointness of generations and all cores, $\mathcal{F}_{\kappa_2(P)}$-measurability,
   threshold bounds, conditional sparsity in measure, Lebesgue integral, and conditional expectation
   ($\mathbf{1}_P \le 2\,\mathbb{E}[\mathbf{1}_{E(P)} \mid \mathcal{F}_{\kappa_2(P)}]$ a.e.),
   $(1/2)^m$ measure decay, and a.e. finite-generation termination.
4. **Witnesses**: active and negative examples on `(Bool, MeasureTheory.fairCoinFiltration)`.

## Main declarations

* `MeasureTheory.IsConditionallySparseTransition`,
  `MeasureTheory.isConditionallySparseTransition_def`,
  `MeasureTheory.isConditionallySparseTransition_iff`,
  `MeasureTheory.IsConditionallySparseTransition.mono_threshold`,
  `MeasureTheory.isConditionallySparseTransition_of_two_mul_measure_le`.
* `MeasureTheory.firstExceedTime`, `MeasureTheory.firstExceedTime_def`,
  `MeasureTheory.firstExceedTime_eq_coe_iff`, `MeasureTheory.firstExceedTime_eq_top_iff`,
  `MeasureTheory.mem_inter_firstExceedTime_eq_top_iff`, `MeasureTheory.firstExceedTime_lt_top_iff`,
  `MeasureTheory.measurableSet_firstExceedTime_eq`,
  `MeasureTheory.pairwise_disjoint_firstExceedTime_eq`, `MeasureTheory.iUnion_firstExceedTime_eq`.
* `MeasureTheory.principalKappa2`, `MeasureTheory.principalKappa1`, `MeasureTheory.principalSet`,
  `MeasureTheory.principalStopTime`, `MeasureTheory.principalCore`,
  `MeasureTheory.principalSet_succ_subset_parent`,
  `MeasureTheory.principalKappa1_lt_principalKappa2_of_mem`,
  `MeasureTheory.principalSet_eq_core_union_children`,
  `MeasureTheory.disjoint_principalCore_iUnion_children`,
  `MeasureTheory.pairwise_disjoint_principalSet_gen`,
  `MeasureTheory.pairwise_disjoint_principalCore`,
  `MeasureTheory.measurableSet_principalSet`, `MeasureTheory.measurableSet_principalCore`,
  `MeasureTheory.le_threshold_of_mem_principalSet_succ`,
  `MeasureTheory.le_threshold_of_mem_principalCore`.
* `MeasureTheory.measure_inter_principalSet_le_two_mul_core`,
  `MeasureTheory.measure_principalSet_le_two_mul_core`,
  `MeasureTheory.setLIntegral_principalSet_le_two_mul_core`,
  `MeasureTheory.indicator_principalSet_ae_le_two_mul_condExp_core`,
  `MeasureTheory.iUnion_principalSet_succ_subset`,
  `MeasureTheory.measure_iUnion_principalSet_succ_le`,
  `MeasureTheory.measure_iUnion_principalSet_le`,
  `MeasureTheory.tsum_measure_iUnion_principalSet_le`,
  `MeasureTheory.tendsto_measure_iUnion_principalSet`,
  `MeasureTheory.ae_atTop_notMem_iUnion_principalSet`,
  `MeasureTheory.ae_eventually_notMem_iUnion_principalSet`,
  `MeasureTheory.ae_firstExceedTime_eq_top_or_mem_principalCore`.
* `MeasureTheory.exists_isConditionallySparseTransition_fairCoinFiltration`,
  `MeasureTheory.exists_not_isConditionallySparseTransition_fairCoinFiltration`.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Conditionally Sparse Two-Parameter Transition Families -/

section ConditionallySparseTransition

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A two-parameter transition family `γ : ℕ → ℕ → Ω → ℝ` is conditionally sparse at threshold `C`
with respect to a measure `μ` and a discrete filtration `ℱ` if each `γ n m` is pointwise
nonnegative and `ℱ (max n m)`-strongly measurable, and on every `ℱ n`-measurable event `A` the
subset where `γ n m` strictly exceeds `C` at some future index `m > n` has measure at most that of
its relative complement in `A`. -/
def IsConditionallySparseTransition (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) : Prop :=
  (∀ n m ω, 0 ≤ γ n m ω) ∧
  (∀ n m, StronglyMeasurable[ℱ (max n m)] (γ n m)) ∧
  (∀ n A, MeasurableSet[ℱ n] A →
    μ (A ∩ {ω | ∃ m > n, C < γ n m ω}) ≤ μ (A ∩ {ω | ∀ m > n, γ n m ω ≤ C}))

lemma isConditionallySparseTransition_def (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) :
    IsConditionallySparseTransition μ ℱ γ C =
      ((∀ n m ω, 0 ≤ γ n m ω) ∧
        (∀ n m, StronglyMeasurable[ℱ (max n m)] (γ n m)) ∧
        (∀ n A, MeasurableSet[ℱ n] A →
          μ (A ∩ {ω | ∃ m > n, C < γ n m ω}) ≤ μ (A ∩ {ω | ∀ m > n, γ n m ω ≤ C}))) := (rfl)

@[simp, grind =]
lemma isConditionallySparseTransition_iff {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} :
    IsConditionallySparseTransition μ ℱ γ C ↔
      (∀ n m ω, 0 ≤ γ n m ω) ∧
        (∀ n m, StronglyMeasurable[ℱ (max n m)] (γ n m)) ∧
        (∀ n A, MeasurableSet[ℱ n] A →
          μ (A ∩ {ω | ∃ m > n, C < γ n m ω}) ≤ μ (A ∩ {ω | ∀ m > n, γ n m ω ≤ C})) := Iff.rfl

lemma IsConditionallySparseTransition.nonneg {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} (h : IsConditionallySparseTransition μ ℱ γ C)
    (n m : ℕ) (ω : Ω) : 0 ≤ γ n m ω := h.1 n m ω

lemma IsConditionallySparseTransition.stronglyMeasurable {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} (h : IsConditionallySparseTransition μ ℱ γ C) (n m : ℕ) :
    StronglyMeasurable[ℱ (max n m)] (γ n m) := h.2.1 n m

lemma IsConditionallySparseTransition.measure_exceed_le {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} (h : IsConditionallySparseTransition μ ℱ γ C) {n : ℕ}
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    μ (A ∩ {ω | ∃ m > n, C < γ n m ω}) ≤ μ (A ∩ {ω | ∀ m > n, γ n m ω ≤ C}) := h.2.2 n A hA

/-- Monotonicity of `IsConditionallySparseTransition` with respect to raising the threshold. -/
theorem IsConditionallySparseTransition.mono_threshold {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {γ : ℕ → ℕ → Ω → ℝ} {C C' : ℝ} (h : IsConditionallySparseTransition μ ℱ γ C) (hCC' : C ≤ C') :
    IsConditionallySparseTransition μ ℱ γ C' := by
  refine ⟨h.nonneg, h.stronglyMeasurable, fun n A hA ↦ ?_⟩
  calc
    μ (A ∩ {ω | ∃ m > n, C' < γ n m ω})
        ≤ μ (A ∩ {ω | ∃ m > n, C < γ n m ω}) :=
          measure_mono fun _ ⟨hωA, m, hmn, hm⟩ ↦ ⟨hωA, m, hmn, hCC'.trans_lt hm⟩
    _ ≤ μ (A ∩ {ω | ∀ m > n, γ n m ω ≤ C}) := h.measure_exceed_le hA
    _ ≤ μ (A ∩ {ω | ∀ m > n, γ n m ω ≤ C'}) :=
          measure_mono fun _ ⟨hωA, hm⟩ ↦ ⟨hωA, fun m hmn ↦ (hm m hmn).trans hCC'⟩

private lemma measurableSet_forall_le_of_stronglyMeasurable {ℱ : Filtration ℕ m0}
    {γ : ℕ → ℕ → Ω → ℝ} (hγ : ∀ n m, StronglyMeasurable[ℱ (max n m)] (γ n m)) (n : ℕ) (c : ℝ) :
    MeasurableSet[m0] {ω | ∀ m > n, γ n m ω ≤ c} := by
  have heq : {ω | ∀ m > n, γ n m ω ≤ c} = ⋂ (m : ℕ) (_ : n < m), {ω | γ n m ω ≤ c} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    ((hγ n m).mono (ℱ.le _)).measurableSet_le stronglyMeasurable_const

/-- Sufficient half-measure criterion for `IsConditionallySparseTransition` on a finite measure
space: if `2 * μ (A ∩ {∃ m > n, C < γ n m}) ≤ μ A` holds for all `A ∈ ℱ n`, then `γ` is
conditionally sparse at threshold `C`. -/
theorem isConditionallySparseTransition_of_two_mul_measure_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (h_nonneg : ∀ n m ω, 0 ≤ γ n m ω)
    (h_meas : ∀ n m, StronglyMeasurable[ℱ (max n m)] (γ n m))
    (h_half : ∀ n A, MeasurableSet[ℱ n] A → 2 * μ (A ∩ {ω | ∃ m > n, C < γ n m ω}) ≤ μ A) :
    IsConditionallySparseTransition μ ℱ γ C := by
  refine ⟨h_nonneg, h_meas, fun n A hA ↦ ?_⟩
  set S : Set Ω := {ω | ∀ m > n, γ n m ω ≤ C}
  have hS : MeasurableSet[m0] S := measurableSet_forall_le_of_stronglyMeasurable h_meas n C
  have hdiff : A \ S = A ∩ {ω | ∃ m > n, C < γ n m ω} := by ext ω; simp [S]
  have hpart : μ (A ∩ S) + μ (A ∩ {ω | ∃ m > n, C < γ n m ω}) = μ A :=
    hdiff ▸ measure_inter_add_sdiff A hS
  have h2 := h_half n A hA
  rw [two_mul, ← hpart, add_comm (μ (A ∩ S))] at h2
  exact (ENNReal.add_le_add_iff_left (measure_ne_top μ _)).mp h2

end ConditionallySparseTransition

/-! ### 2. Strict Exceedance Hitting Time `firstExceedTime` -/

section FirstExceedTime

variable {Ω : Type*}

/-- The first index `l > n` at which `ω ∈ A` and `γ n l ω > c`, valued in `ℕ∞` (taking value `⊤`
if `ω ∉ A` or `γ n l ω ≤ c` for all `l > n`). -/
noncomputable def firstExceedTime (γ : ℕ → ℕ → Ω → ℝ) (n : ℕ) (A : Set Ω) (c : ℝ) (ω : Ω) : ℕ∞ :=
  ⨅ (l : ℕ) (_ : n < l ∧ ω ∈ A ∧ c < γ n l ω), (l : ℕ∞)

lemma firstExceedTime_def (γ : ℕ → ℕ → Ω → ℝ) (n : ℕ) (A : Set Ω) (c : ℝ) (ω : Ω) :
    firstExceedTime γ n A c ω = ⨅ (l : ℕ) (_ : n < l ∧ ω ∈ A ∧ c < γ n l ω), (l : ℕ∞) := (rfl)

/-- `firstExceedTime γ n A c ω` equals a finite natural index `j` if and only if `ω ∈ A`, `n < j`,
`c < γ n j ω`, and `γ n l ω ≤ c` for all intermediate indices `n < l < j`. -/
theorem firstExceedTime_eq_coe_iff {γ : ℕ → ℕ → Ω → ℝ} {n j : ℕ} {A : Set Ω} {c : ℝ} {ω : Ω} :
    firstExceedTime γ n A c ω = (j : ℕ∞) ↔
      ω ∈ A ∧ n < j ∧ c < γ n j ω ∧ ∀ l, n < l → l < j → γ n l ω ≤ c := by
  rw [firstExceedTime_def, iInf_subtype', ENat.iInf_eq_natCast_iff]
  simp only [Subtype.exists, Subtype.forall, ENat.natCast_inj, Nat.cast_le]
  constructor
  · rintro ⟨⟨l, ⟨hnl, hωA, hcl⟩, rfl⟩, hmin⟩
    exact ⟨hωA, hnl, hcl, fun l' hnl' hlj ↦
      le_of_not_gt fun hcl' ↦ hlj.not_ge (hmin l' ⟨hnl', hωA, hcl'⟩)⟩
  · rintro ⟨hωA, hnj, hcj, hmin⟩
    refine ⟨⟨j, ⟨hnj, hωA, hcj⟩, rfl⟩, fun l ⟨hnl, _, hcl⟩ ↦ ?_⟩
    by_contra! hlj
    exact (hmin l hnl hlj).not_gt hcl

@[simp, grind =]
theorem firstExceedTime_eq_top_iff {γ : ℕ → ℕ → Ω → ℝ} {n : ℕ} {A : Set Ω} {c : ℝ} {ω : Ω} :
    firstExceedTime γ n A c ω = ⊤ ↔ (ω ∈ A → ∀ l, n < l → γ n l ω ≤ c) := by
  rw [firstExceedTime_def, iInf_subtype', ENat.iInf_natCast_eq_top, isEmpty_subtype]
  exact ⟨fun h hωA l hnl ↦ le_of_not_gt fun hcl ↦ h l ⟨hnl, hωA, hcl⟩,
    fun h l ⟨hnl, hωA, hcl⟩ ↦ (h hωA l hnl).not_gt hcl⟩

theorem mem_inter_firstExceedTime_eq_top_iff {γ : ℕ → ℕ → Ω → ℝ} {n : ℕ} {A : Set Ω} {c : ℝ}
    {ω : Ω} :
    (ω ∈ A ∧ firstExceedTime γ n A c ω = ⊤) ↔ (ω ∈ A ∧ ∀ l, n < l → γ n l ω ≤ c) := by
  rw [firstExceedTime_eq_top_iff]
  exact ⟨fun ⟨hA, h⟩ ↦ ⟨hA, h hA⟩, fun ⟨hA, h⟩ ↦ ⟨hA, fun _ ↦ h⟩⟩

@[simp, grind =]
theorem firstExceedTime_lt_top_iff {γ : ℕ → ℕ → Ω → ℝ} {n : ℕ} {A : Set Ω} {c : ℝ} {ω : Ω} :
    firstExceedTime γ n A c ω < ⊤ ↔ ω ∈ A ∧ ∃ l, n < l ∧ c < γ n l ω := by
  rw [firstExceedTime_def, iInf_subtype', ENat.iInf_natCast_lt_top, nonempty_subtype]
  exact ⟨fun ⟨l, hnl, hωA, hcl⟩ ↦ ⟨hωA, l, hnl, hcl⟩, fun ⟨hωA, l, hnl, hcl⟩ ↦ ⟨l, hnl, hωA, hcl⟩⟩

/-- For `j ≤ n`, `firstExceedTime γ n A c` never takes the value `(j : ℕ∞)`. -/
theorem firstExceedTime_ne_coe_of_le {γ : ℕ → ℕ → Ω → ℝ} {n j : ℕ} {A : Set Ω} {c : ℝ} {ω : Ω}
    (hj : j ≤ n) : firstExceedTime γ n A c ω ≠ (j : ℕ∞) := by
  rw [Ne, firstExceedTime_eq_coe_iff]; rintro ⟨-, hnj, -⟩; exact hj.not_gt hnj

/-- Pairwise disjointness of the level sets `{ω | firstExceedTime γ n A c ω = j}` across `j : ℕ`. -/
theorem pairwise_disjoint_firstExceedTime_eq (γ : ℕ → ℕ → Ω → ℝ) (n : ℕ) (A : Set Ω) (c : ℝ) :
    Pairwise (Function.onFun Disjoint fun j : ℕ ↦ {ω | firstExceedTime γ n A c ω = (j : ℕ∞)}) :=
  fun _ _ hj ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hj (ENat.natCast_inj.mp (h₁.symm.trans h₂))

/-- The union of the finite hitting-time level sets `{firstExceedTime = j}` equals
`A ∩ {firstExceedTime < ⊤}`. -/
theorem iUnion_firstExceedTime_eq (γ : ℕ → ℕ → Ω → ℝ) (n : ℕ) (A : Set Ω) (c : ℝ) :
    (⋃ j : ℕ, {ω | firstExceedTime γ n A c ω = (j : ℕ∞)}) =
      A ∩ {ω | firstExceedTime γ n A c ω < ⊤} := by
  ext ω; simp only [mem_iUnion, mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨(firstExceedTime_eq_coe_iff.mp hj).1, hj ▸ ENat.natCast_lt_top j⟩, ?_⟩
  rintro ⟨_, hlt⟩
  cases hτ : firstExceedTime γ n A c ω with
  | top => exact (lt_irrefl ⊤ (hτ ▸ hlt)).elim
  | coe j => exact ⟨j, rfl⟩

end FirstExceedTime

section FirstExceedTimeMeasurable

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}

/-- For every `j : ℕ`, if `A` is `ℱ n`-measurable and each `γ k m` is `ℱ (max k m)`-strongly
measurable, then `{ω | firstExceedTime γ n A c ω = j}` is `ℱ j`-measurable (being empty whenever
`j ≤ n`). -/
theorem measurableSet_firstExceedTime_eq {γ : ℕ → ℕ → Ω → ℝ} {n : ℕ} {A : Set Ω} {c : ℝ}
    (hA : MeasurableSet[ℱ n] A) (hγ : ∀ k m, StronglyMeasurable[ℱ (max k m)] (γ k m)) (j : ℕ) :
    MeasurableSet[ℱ j] {ω | firstExceedTime γ n A c ω = (j : ℕ∞)} := by
  by_cases hj : n < j
  · have heq : {ω | firstExceedTime γ n A c ω = (j : ℕ∞)} =
        A ∩ ({ω | c < γ n j ω} ∩ ⋂ (l : ℕ) (_ : n < l ∧ l < j), {ω | γ n l ω ≤ c}) := by
      ext ω
      simp only [mem_ofPred_eq, firstExceedTime_eq_coe_iff, mem_inter_iff, mem_iInter, and_imp]
      tauto
    rw [heq]
    have hγnj : StronglyMeasurable[ℱ j] (γ n j) := (hγ n j).mono (ℱ.mono (max_le hj.le le_rfl))
    refine (ℱ.mono hj.le _ hA).inter <|
      (stronglyMeasurable_const.measurableSet_lt hγnj).inter
        (MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun hl ↦ ?_)
    exact ((hγ n l).mono (ℱ.mono (max_le (hl.1.le.trans hl.2.le) hl.2.le))).measurableSet_le
      stronglyMeasurable_const
  · have hemp : {ω | firstExceedTime γ n A c ω = (j : ℕ∞)} = ∅ := by
      ext ω; simp [firstExceedTime_ne_coe_of_le (not_lt.mp hj)]
    exact hemp ▸ @MeasurableSet.empty Ω (ℱ j)

end FirstExceedTimeMeasurable

/-! ### 3. Inductive Generations of Principal Sets and Structural Properties -/

section PrincipalSets

variable {Ω : Type*}

/-- Right time index $\kappa_2(P) = k(m)$ of a principal-set multi-index `k : Fin (m + 1) → ℕ`. -/
def principalKappa2 {m : ℕ} (k : Fin (m + 1) → ℕ) : ℕ := k (Fin.last m)

lemma principalKappa2_def {m : ℕ} (k : Fin (m + 1) → ℕ) : principalKappa2 k = k (Fin.last m) :=
  (rfl)

@[simp, grind =]
lemma principalKappa2_zero (k : Fin 1 → ℕ) : principalKappa2 k = k 0 := (rfl)

@[simp, grind =]
lemma principalKappa2_snoc {m : ℕ} (k : Fin (m + 1) → ℕ) (j : ℕ) :
    principalKappa2 (Fin.snoc k j) = j := by simp [principalKappa2_def]

/-- Left time index $\kappa_1(P)$ of a principal-set multi-index `k : Fin (m + 1) → ℕ`, equal to
`n₀` in generation `0` and to the parent right index `k (Fin.castSucc (Fin.last m))` in generation
`m + 1`. -/
def principalKappa1 (n₀ : ℕ) : {m : ℕ} → (Fin (m + 1) → ℕ) → ℕ
  | 0, _ => n₀
  | m + 1, k => k (Fin.castSucc (Fin.last m))

@[simp, grind =]
lemma principalKappa1_zero (n₀ : ℕ) (k : Fin 1 → ℕ) : principalKappa1 n₀ k = n₀ := (rfl)

lemma principalKappa1_succ_def (n₀ : ℕ) {m : ℕ} (k : Fin (m + 2) → ℕ) :
    principalKappa1 n₀ k = k (Fin.castSucc (Fin.last m)) := (rfl)

@[simp, grind =]
lemma principalKappa1_succ (n₀ : ℕ) {m : ℕ} (k : Fin (m + 2) → ℕ) :
    principalKappa1 n₀ k = principalKappa2 (Fin.init k) := (rfl)

/-- Inductive family of principal sets `principalSet γ C n₀ m k` indexed by generation `m : ℕ` and
multi-index `k : Fin (m + 1) → ℕ`. Generation `0` splits `{firstExceedTime γ n₀ univ 0 = k 0}` at
threshold `0`; generation `m + 1` refines `principalSet γ C n₀ m (Fin.init k)` at threshold `C`
starting from `k (Fin.castSucc (Fin.last m))`. -/
noncomputable def principalSet (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ : ℕ) :
    (m : ℕ) → (Fin (m + 1) → ℕ) → Set Ω
  | 0, k => {ω | firstExceedTime γ n₀ Set.univ 0 ω = (k 0 : ℕ∞)}
  | m + 1, k =>
    {ω | firstExceedTime γ (k (Fin.castSucc (Fin.last m)))
      (principalSet γ C n₀ m (Fin.init k)) C ω = (k (Fin.last (m + 1)) : ℕ∞)}

@[simp, grind =]
lemma principalSet_zero (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ : ℕ) (k : Fin 1 → ℕ) :
    principalSet γ C n₀ 0 k = {ω | firstExceedTime γ n₀ Set.univ 0 ω = (k 0 : ℕ∞)} := (rfl)

lemma principalSet_succ_def (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) (k : Fin (m + 2) → ℕ) :
    principalSet γ C n₀ (m + 1) k =
      {ω | firstExceedTime γ (k (Fin.castSucc (Fin.last m)))
        (principalSet γ C n₀ m (Fin.init k)) C ω = (k (Fin.last (m + 1)) : ℕ∞)} := (rfl)

/-- Stopping time $\tau_P$ associated with $P = \mathrm{principalSet}(\gamma, C, n_0, m, k)$,
defined as the first index $\ell > \kappa_2(P)$ on $P$ where $\gamma(\kappa_2(P), \ell) > C$. -/
noncomputable def principalStopTime (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ)
    (k : Fin (m + 1) → ℕ) : Ω → ℕ∞ :=
  firstExceedTime γ (principalKappa2 k) (principalSet γ C n₀ m k) C

lemma principalStopTime_def (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ) :
    principalStopTime γ C n₀ m k =
      firstExceedTime γ (principalKappa2 k) (principalSet γ C n₀ m k) C := (rfl)

/-- Disjoint core $E(P) = P \cap \{\tau_P = \infty\}$ of a principal set $P$. -/
noncomputable def principalCore (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ)
    (k : Fin (m + 1) → ℕ) : Set Ω :=
  principalSet γ C n₀ m k ∩ {ω | principalStopTime γ C n₀ m k ω = ⊤}

lemma principalCore_def (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ) :
    principalCore γ C n₀ m k =
      principalSet γ C n₀ m k ∩ {ω | principalStopTime γ C n₀ m k ω = ⊤} := (rfl)

@[simp, grind =]
lemma mem_principalCore_iff {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} {n₀ m : ℕ} {k : Fin (m + 1) → ℕ}
    {ω : Ω} :
    ω ∈ principalCore γ C n₀ m k ↔
      ω ∈ principalSet γ C n₀ m k ∧ ∀ l, principalKappa2 k < l → γ (principalKappa2 k) l ω ≤ C :=
  mem_inter_firstExceedTime_eq_top_iff

lemma principalCore_subset_principalSet (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ)
    (k : Fin (m + 1) → ℕ) : principalCore γ C n₀ m k ⊆ principalSet γ C n₀ m k :=
  Set.inter_subset_left

lemma principalSet_succ_snoc (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ)
    (j : ℕ) :
    principalSet γ C n₀ (m + 1) (Fin.snoc k j) =
      {ω | principalStopTime γ C n₀ m k ω = (j : ℕ∞)} := by
  simp [principalSet_succ_def, principalStopTime_def, principalKappa2_def]

/-- Every generation-`(m + 1)` principal set is contained in its parent principal set at generation
`m`. -/
theorem principalSet_succ_subset_parent (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ)
    (k : Fin (m + 2) → ℕ) :
    principalSet γ C n₀ (m + 1) k ⊆ principalSet γ C n₀ m (Fin.init k) :=
  fun _ hω ↦ (firstExceedTime_eq_coe_iff.mp hω).1

/-- Whenever `principalSet γ C n₀ m k` is inhabited, `principalKappa1 n₀ k < principalKappa2 k`. -/
theorem principalKappa1_lt_principalKappa2_of_mem {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} {n₀ m : ℕ}
    {k : Fin (m + 1) → ℕ} {ω : Ω} (hω : ω ∈ principalSet γ C n₀ m k) :
    principalKappa1 n₀ k < principalKappa2 k := by
  cases m <;> exact (firstExceedTime_eq_coe_iff.mp hω).2.1

/-- Union of the children `principalSet γ C n₀ (m + 1) (Fin.snoc k j)` equals `P ∩ {τ_P < ⊤}`. -/
theorem iUnion_principalSet_snoc (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ) :
    (⋃ j : ℕ, principalSet γ C n₀ (m + 1) (Fin.snoc k j)) =
      principalSet γ C n₀ m k ∩ {ω | principalStopTime γ C n₀ m k ω < ⊤} := by
  simp_rw [principalSet_succ_snoc, principalStopTime_def, iUnion_firstExceedTime_eq]

/-- Reindexing generation `m + 1` as `(k, j) ↦ Fin.snoc k j` over parents `k` and times `j : ℕ`. -/
theorem iUnion_principalSet_succ (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) :
    (⋃ k : Fin (m + 2) → ℕ, principalSet γ C n₀ (m + 1) k) =
      ⋃ (k : Fin (m + 1) → ℕ) (j : ℕ), principalSet γ C n₀ (m + 1) (Fin.snoc k j) := by
  ext ω; simp only [mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.init k, k (Fin.last (m + 1)), by rwa [Fin.snoc_init_self]⟩,
    fun ⟨k, j, hkj⟩ ↦ ⟨Fin.snoc k j, hkj⟩⟩

/-- **Principal-set property (f), generation nesting**: every generation-`(m + 1)` union
`⋃ k, principalSet γ C n₀ (m + 1) k` is contained in `⋃ k, principalSet γ C n₀ m k`. -/
theorem iUnion_principalSet_succ_subset (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) :
    (⋃ k, principalSet γ C n₀ (m + 1) k) ⊆ ⋃ k, principalSet γ C n₀ m k := by
  intro ω hω; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
  exact Set.mem_iUnion.mpr ⟨Fin.init k, principalSet_succ_subset_parent γ C n₀ m k hk⟩

/-- Decomposition of any principal set $P$ into its terminal core $E(P)$ and its children. -/
theorem principalSet_eq_core_union_children (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ)
    (k : Fin (m + 1) → ℕ) :
    principalSet γ C n₀ m k =
      principalCore γ C n₀ m k ∪ ⋃ j : ℕ, principalSet γ C n₀ (m + 1) (Fin.snoc k j) := by
  rw [iUnion_principalSet_snoc, principalCore_def]
  ext ω; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun hω ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  rcases eq_or_ne (principalStopTime γ C n₀ m k ω) ⊤ with htop | hne
  · exact Or.inl ⟨hω, htop⟩
  · exact Or.inr ⟨hω, lt_top_iff_ne_top.mpr hne⟩

/-- Disjointness between the core $E(P)$ of a principal set and the union of its children. -/
theorem disjoint_principalCore_iUnion_children (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ)
    (k : Fin (m + 1) → ℕ) :
    Disjoint (principalCore γ C n₀ m k) (⋃ j : ℕ, principalSet γ C n₀ (m + 1) (Fin.snoc k j)) := by
  rw [iUnion_principalSet_snoc, principalCore_def, Set.disjoint_left]
  rintro ω ⟨-, htop⟩ ⟨-, hlt⟩
  change principalStopTime γ C n₀ m k ω = ⊤ at htop
  change principalStopTime γ C n₀ m k ω < ⊤ at hlt
  exact lt_irrefl ⊤ (htop ▸ hlt)

/-- Pairwise disjointness of all principal sets within a fixed generation `m`. -/
theorem pairwise_disjoint_principalSet_gen (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ m : ℕ) :
    Pairwise (Function.onFun Disjoint (principalSet γ C n₀ m)) := by
  induction m with
  | zero =>
    exact fun k₁ k₂ hk ↦ pairwise_disjoint_firstExceedTime_eq γ n₀ Set.univ 0
      (fun h0 ↦ hk (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0))
  | succ m ih =>
    intro k₁ k₂ hk
    by_cases hinit : Fin.init k₁ = Fin.init k₂
    · have hlast : k₁ (Fin.last (m + 1)) ≠ k₂ (Fin.last (m + 1)) := fun hl ↦ hk (by
        rw [← Fin.snoc_init_self k₁, ← Fin.snoc_init_self k₂, hinit, hl])
      rw [Function.onFun, ← Fin.snoc_init_self k₁, ← Fin.snoc_init_self k₂, hinit,
        principalSet_succ_snoc, principalSet_succ_snoc, principalStopTime_def]
      exact pairwise_disjoint_firstExceedTime_eq _ _ _ _ hlast
    · exact (ih hinit).mono (principalSet_succ_subset_parent γ C n₀ m k₁)
        (principalSet_succ_subset_parent γ C n₀ m k₂)

/-- Every core at generation `m₁` is disjoint from every principal set at generation `m₂ > m₁`. -/
theorem disjoint_principalCore_principalSet_of_lt (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ : ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ < m₂) (k₁ : Fin (m₁ + 1) → ℕ) (k₂ : Fin (m₂ + 1) → ℕ) :
    Disjoint (principalCore γ C n₀ m₁ k₁) (principalSet γ C n₀ m₂ k₂) := by
  induction m₂ with
  | zero => exact (Nat.not_lt_zero m₁ hm).elim
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact (ih hlt (Fin.init k₂)).mono_right (principalSet_succ_subset_parent γ C n₀ m k₂)
    · by_cases hk : k₁ = Fin.init k₂
      · refine (disjoint_principalCore_iUnion_children γ C n₀ m₁ k₁).mono_right fun ω hω ↦ ?_
        exact mem_iUnion.mpr ⟨k₂ (Fin.last (m₁ + 1)), by rwa [hk, Fin.snoc_init_self]⟩
      · exact (pairwise_disjoint_principalSet_gen γ C n₀ m₁ hk).mono
          (principalCore_subset_principalSet γ C n₀ m₁ k₁)
          (principalSet_succ_subset_parent γ C n₀ m₁ k₂)

/-- **Principal-set property (a)**: the terminal cores $E(P) = P \cap \{\tau_P = \infty\}$ are
pairwise disjoint across all generations and multi-indices $(m, k)$. -/
theorem pairwise_disjoint_principalCore (γ : ℕ → ℕ → Ω → ℝ) (C : ℝ) (n₀ : ℕ) :
    Pairwise (Function.onFun Disjoint
      (fun p : Σ m, Fin (m + 1) → ℕ ↦ principalCore γ C n₀ p.1 p.2)) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ hp
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact (disjoint_principalCore_principalSet_of_lt γ C n₀ hlt k₁ k₂).mono_right
      (principalCore_subset_principalSet γ C n₀ m₂ k₂)
  · exact (pairwise_disjoint_principalSet_gen γ C n₀ m₁
      (fun h ↦ hp (Sigma.ext rfl (heq_of_eq h)))).mono
      (principalCore_subset_principalSet γ C n₀ m₁ k₁)
      (principalCore_subset_principalSet γ C n₀ m₁ k₂)
  · exact ((disjoint_principalCore_principalSet_of_lt γ C n₀ hgt k₂ k₁).mono_right
      (principalCore_subset_principalSet γ C n₀ m₁ k₁)).symm

/-- On a generation-`0` principal set, `γ n₀ i ω ≤ 0` for all `n₀ < i < principalKappa2 k`. -/
theorem le_zero_of_mem_principalSet_zero {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} {n₀ : ℕ} {k : Fin 1 → ℕ}
    {ω : Ω} (hω : ω ∈ principalSet γ C n₀ 0 k) {i : ℕ} (hi₁ : n₀ < i)
    (hi₂ : i < principalKappa2 k) : γ n₀ i ω ≤ 0 :=
  (firstExceedTime_eq_coe_iff.mp hω).2.2.2 i hi₁ hi₂

/-- On a generation-`0` principal set, `0 < γ n₀ (principalKappa2 k) ω`. -/
theorem gt_zero_of_mem_principalSet_zero {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} {n₀ : ℕ} {k : Fin 1 → ℕ}
    {ω : Ω} (hω : ω ∈ principalSet γ C n₀ 0 k) : 0 < γ n₀ (principalKappa2 k) ω :=
  (firstExceedTime_eq_coe_iff.mp hω).2.2.1

/-- On a generation-`(m + 1)` principal set, `C < γ (principalKappa1 n₀ k) (principalKappa2 k) ω`.
-/
theorem gt_threshold_of_mem_principalSet_succ {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} {n₀ m : ℕ}
    {k : Fin (m + 2) → ℕ} {ω : Ω} (hω : ω ∈ principalSet γ C n₀ (m + 1) k) :
    C < γ (principalKappa1 n₀ k) (principalKappa2 k) ω :=
  (firstExceedTime_eq_coe_iff.mp hω).2.2.1

/-- **Principal-set property (c)**: for `ω ∈ principalSet γ C n₀ (m + 1) k` and
`principalKappa1 n₀ k < i < principalKappa2 k`, `γ (principalKappa1 n₀ k) i ω ≤ C`. -/
theorem le_threshold_of_mem_principalSet_succ {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} {n₀ m : ℕ}
    {k : Fin (m + 2) → ℕ} {ω : Ω} (hω : ω ∈ principalSet γ C n₀ (m + 1) k) {i : ℕ}
    (hi₁ : principalKappa1 n₀ k < i) (hi₂ : i < principalKappa2 k) :
    γ (principalKappa1 n₀ k) i ω ≤ C :=
  (firstExceedTime_eq_coe_iff.mp hω).2.2.2 i hi₁ hi₂

/-- **Principal-set property (d)**: for `ω ∈ principalCore γ C n₀ m k` and `principalKappa2 k < i`,
`γ (principalKappa2 k) i ω ≤ C`. -/
theorem le_threshold_of_mem_principalCore {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ} {n₀ m : ℕ}
    {k : Fin (m + 1) → ℕ} {ω : Ω} (hω : ω ∈ principalCore γ C n₀ m k) {i : ℕ}
    (hi : principalKappa2 k < i) : γ (principalKappa2 k) i ω ≤ C :=
  (mem_principalCore_iff.mp hω).2 i hi

end PrincipalSets

/-! ### 4. Filtration Measurability, Conditional Sparsity, and Geometric Decay -/

section PrincipalSetsMeasurable

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}

/-- **Principal-set property (b)**: every principal set `principalSet γ C n₀ m k` is measurable
with respect to `ℱ (principalKappa2 k)`. -/
theorem measurableSet_principalSet {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : ∀ n m, StronglyMeasurable[ℱ (max n m)] (γ n m)) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ) :
    MeasurableSet[ℱ (principalKappa2 k)] (principalSet γ C n₀ m k) := by
  induction m with
  | zero => exact measurableSet_firstExceedTime_eq MeasurableSet.univ hγ (k 0)
  | succ m ih => exact measurableSet_firstExceedTime_eq (ih (Fin.init k)) hγ (principalKappa2 k)

/-- Ambient `m0`-measurability of every principal core `principalCore γ C n₀ m k`. -/
theorem measurableSet_principalCore {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : ∀ n m, StronglyMeasurable[ℱ (max n m)] (γ n m)) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ) :
    MeasurableSet[m0] (principalCore γ C n₀ m k) := by
  have heq : principalCore γ C n₀ m k = principalSet γ C n₀ m k ∩
      {ω | ∀ l > principalKappa2 k, γ (principalKappa2 k) l ω ≤ C} := Set.ext fun _ ↦
    mem_principalCore_iff
  exact heq ▸ (ℱ.le _ _ (measurableSet_principalSet hγ n₀ m k)).inter
    (measurableSet_forall_le_of_stronglyMeasurable hγ (principalKappa2 k) C)

end PrincipalSetsMeasurable

section ConditionalSparsity

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Principal-set property (e), localized measure form**: for every `ℱ (principalKappa2 k)`-
measurable set `B`, `μ (B ∩ P) ≤ 2 * μ (B ∩ E(P))`. -/
theorem measure_inter_principalSet_le_two_mul_core {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ)
    {B : Set Ω} (hB : MeasurableSet[ℱ (principalKappa2 k)] B) :
    μ (B ∩ principalSet γ C n₀ m k) ≤ 2 * μ (B ∩ principalCore γ C n₀ m k) := by
  set n := principalKappa2 k
  set P := principalSet γ C n₀ m k
  set S : Set Ω := {ω | ∀ l > n, γ n l ω ≤ C}
  have hBP : MeasurableSet[ℱ n] (B ∩ P) :=
    hB.inter (measurableSet_principalSet hγ.stronglyMeasurable n₀ m k)
  have hS : MeasurableSet[m0] S :=
    measurableSet_forall_le_of_stronglyMeasurable hγ.stronglyMeasurable n C
  have hdiff : (B ∩ P) \ S = (B ∩ P) ∩ {ω | ∃ l > n, C < γ n l ω} := by ext ω; simp [S]
  have hcore : (B ∩ P) ∩ S = B ∩ principalCore γ C n₀ m k := by
    ext ω; simp [P, S, n, mem_principalCore_iff, and_assoc]
  calc
    μ (B ∩ P) = μ ((B ∩ P) ∩ S) + μ ((B ∩ P) \ S) := (measure_inter_add_sdiff (B ∩ P) hS).symm
    _ = μ ((B ∩ P) ∩ S) + μ ((B ∩ P) ∩ {ω | ∃ l > n, C < γ n l ω}) := by rw [hdiff]
    _ ≤ μ ((B ∩ P) ∩ S) + μ ((B ∩ P) ∩ S) := add_le_add_right (hγ.measure_exceed_le hBP) _
    _ = 2 * μ (B ∩ principalCore γ C n₀ m k) := by rw [← two_mul, hcore]

/-- **Principal-set property (e), global measure form**: `μ P ≤ 2 * μ E(P)`. -/
theorem measure_principalSet_le_two_mul_core {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ) :
    μ (principalSet γ C n₀ m k) ≤ 2 * μ (principalCore γ C n₀ m k) := by
  simpa using measure_inter_principalSet_le_two_mul_core hγ n₀ m k MeasurableSet.univ

/-- **Principal-set property (e), Lebesgue pull-out form**: for any `ℱ (principalKappa2 k)`-
measurable `g : Ω → ℝ≥0∞`, `∫⁻ ω in P, g ω ∂μ ≤ 2 * ∫⁻ ω in E(P), g ω ∂μ`. -/
theorem setLIntegral_principalSet_le_two_mul_core {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ)
    {g : Ω → ℝ≥0∞} (hg : Measurable[ℱ (principalKappa2 k)] g) :
    ∫⁻ ω in principalSet γ C n₀ m k, g ω ∂μ ≤
      2 * ∫⁻ ω in principalCore γ C n₀ m k, g ω ∂μ := by
  set mk := ℱ (principalKappa2 k)
  set P := principalSet γ C n₀ m k
  set E := principalCore γ C n₀ m k
  have hm : mk ≤ m0 := ℱ.le (principalKappa2 k)
  refine @Measurable.ennreal_induction Ω mk
    (fun f ↦ ∫⁻ ω in P, f ω ∂μ ≤ 2 * ∫⁻ ω in E, f ω ∂μ) ?_ ?_ ?_ g hg
  · intro c B hB
    have hBm0 : MeasurableSet[m0] B := hm B hB
    rw [lintegral_indicator hBm0, lintegral_indicator hBm0, Measure.restrict_restrict hBm0,
      Measure.restrict_restrict hBm0, setLIntegral_const, setLIntegral_const]
    exact (mul_le_mul_of_nonneg_left
      (measure_inter_principalSet_le_two_mul_core hγ n₀ m k hB) zero_le).trans_eq
      (mul_left_comm c 2 _)
  · intro f₁ f₂ _ hf₁ _ hf₁_le hf₂_le
    have hf₁_m0 : Measurable[m0] f₁ := hf₁.mono hm le_rfl
    simp only [Pi.add_apply]
    rw [lintegral_add_left hf₁_m0, lintegral_add_left hf₁_m0, mul_add]
    exact add_le_add hf₁_le hf₂_le
  · intro f hf hf_mono hf_le
    have hf_m0 : ∀ n, Measurable[m0] (f n) := fun n ↦ (hf n).mono hm le_rfl
    rw [lintegral_iSup hf_m0 hf_mono, lintegral_iSup hf_m0 hf_mono, ENNReal.mul_iSup]
    exact iSup_mono hf_le

/-- **Principal-set property (f), one-step geometric contraction**: the total measure of generation
`m + 1` is at most one half the total measure of generation `m`. -/
theorem measure_iUnion_principalSet_succ_le {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ m : ℕ) :
    μ (⋃ k, principalSet γ C n₀ (m + 1) k) ≤
      (1 / 2 : ℝ≥0∞) * μ (⋃ k, principalSet γ C n₀ m k) := by
  let child : (Fin (m + 1) → ℕ) → Set Ω := fun k ↦
    ⋃ j : ℕ, principalSet γ C n₀ (m + 1) (Fin.snoc k j)
  have hchild_sub : ∀ k, child k ⊆ principalSet γ C n₀ m k := fun k ↦ by
    rw [principalSet_eq_core_union_children γ C n₀ m k]; exact Set.subset_union_right
  have hP_meas : ∀ k, MeasurableSet[m0] (principalSet γ C n₀ m k) := fun k ↦
    ℱ.le _ _ (measurableSet_principalSet hγ.stronglyMeasurable n₀ m k)
  have hchild_meas : ∀ k, MeasurableSet[m0] (child k) := fun k ↦
    MeasurableSet.iUnion fun j ↦
      ℱ.le _ _ (measurableSet_principalSet hγ.stronglyMeasurable n₀ (m + 1) (Fin.snoc k j))
  have hchild_disj : Pairwise (Function.onFun Disjoint child) := fun k₁ k₂ hk ↦
    (pairwise_disjoint_principalSet_gen γ C n₀ m hk).mono (hchild_sub k₁) (hchild_sub k₂)
  have htwo_child : ∀ k, 2 * μ (child k) ≤ μ (principalSet γ C n₀ m k) := fun k ↦ by
    have h_exc : child k = principalSet γ C n₀ m k ∩
        {ω | ∃ l > principalKappa2 k, C < γ (principalKappa2 k) l ω} := by
      dsimp only [child]
      rw [iUnion_principalSet_snoc, principalStopTime_def]
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, firstExceedTime_lt_top_iff]; tauto
    have h_le_core : μ (child k) ≤ μ (principalCore γ C n₀ m k) := by
      rw [h_exc]
      refine (hγ.measure_exceed_le (measurableSet_principalSet hγ.stronglyMeasurable n₀ m k)).trans
        (le_of_eq (congrArg μ (Set.ext fun _ ↦ mem_principalCore_iff.symm)))
    rw [two_mul, principalSet_eq_core_union_children γ C n₀ m k,
      measure_union (disjoint_principalCore_iUnion_children γ C n₀ m k) (hchild_meas k)]
    exact add_le_add_left h_le_core _
  have htwo : 2 * μ (⋃ k, principalSet γ C n₀ (m + 1) k) ≤ μ (⋃ k, principalSet γ C n₀ m k) := by
    rw [iUnion_principalSet_succ, measure_iUnion hchild_disj hchild_meas,
      measure_iUnion (pairwise_disjoint_principalSet_gen γ C n₀ m) hP_meas, ← ENNReal.tsum_mul_left]
    gcongr with k; exact htwo_child k
  calc
    μ (⋃ k, principalSet γ C n₀ (m + 1) k)
        = (1 / 2 : ℝ≥0∞) * (2 * μ (⋃ k, principalSet γ C n₀ (m + 1) k)) := by
          rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) * μ (⋃ k, principalSet γ C n₀ m k) := by gcongr

/-- **Principal-set property (f), geometric decay bound**: the measure of generation `m` is bounded
by `(1 / 2) ^ m * μ Set.univ`. -/
theorem measure_iUnion_principalSet_le {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ m : ℕ) :
    μ (⋃ k, principalSet γ C n₀ m k) ≤ (1 / 2 : ℝ≥0∞) ^ m * μ Set.univ := by
  induction m with
  | zero => simpa using measure_mono (Set.subset_univ _)
  | succ m ih =>
    exact (measure_iUnion_principalSet_succ_le hγ n₀ m).trans <|
      (mul_le_mul_of_nonneg_left ih zero_le).trans_eq (by rw [pow_succ', mul_assoc])

/-- **Principal-set property (f), summability bound**: the sum of generation measures satisfies
`∑' m : ℕ, μ (⋃ k, principalSet γ C n₀ m k) ≤ 2 * μ Set.univ`. -/
theorem tsum_measure_iUnion_principalSet_le {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ : ℕ) :
    (∑' m : ℕ, μ (⋃ k, principalSet γ C n₀ m k)) ≤ 2 * μ Set.univ :=
  calc
    (∑' m : ℕ, μ (⋃ k, principalSet γ C n₀ m k))
        ≤ ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m * μ Set.univ := by
          gcongr with m; exact measure_iUnion_principalSet_le hγ n₀ m
    _ = (∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m) * μ Set.univ := ENNReal.tsum_mul_right
    _ = 2 * μ Set.univ := by rw [ENNReal.tsum_geometric]; norm_num

end ConditionalSparsity

section FiniteMeasureConditionalSparsity

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- **Principal-set property (e), conditional expectation form**: on a finite measure space,
`1_P ≤ 2 * μ[1_{E(P)} | ℱ (principalKappa2 k)]` holds `μ`-almost everywhere. -/
theorem indicator_principalSet_ae_le_two_mul_condExp_core {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ m : ℕ) (k : Fin (m + 1) → ℕ) :
    (principalSet γ C n₀ m k).indicator (1 : Ω → ℝ) ≤ᵐ[μ]
      fun ω ↦ 2 *
        μ[(principalCore γ C n₀ m k).indicator (1 : Ω → ℝ) | ℱ (principalKappa2 k)] ω := by
  set mk := ℱ (principalKappa2 k)
  set P := principalSet γ C n₀ m k
  set E := principalCore γ C n₀ m k
  have hm : mk ≤ m0 := ℱ.le (principalKappa2 k)
  have hP_mk : MeasurableSet[mk] P := measurableSet_principalSet hγ.stronglyMeasurable n₀ m k
  have hP_m0 : MeasurableSet[m0] P := hm P hP_mk
  have hE_m0 : MeasurableSet[m0] E := measurableSet_principalCore hγ.stronglyMeasurable n₀ m k
  have hf_sm : StronglyMeasurable[mk] (P.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hP_mk
  have hg_sm : StronglyMeasurable[mk] (fun ω ↦ 2 * μ[E.indicator (1 : Ω → ℝ) | mk] ω) :=
    stronglyMeasurable_const.mul stronglyMeasurable_condExp
  have hE_int : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hE_m0
  refine @ae_le_of_ae_le_trim _ _ _ _ _ _ hm _ _ ?_
  refine ae_le_of_forall_setIntegral_le
    (Integrable.trim hm ((integrable_const 1).indicator hP_m0) hf_sm)
    (Integrable.trim hm (integrable_condExp.const_mul 2) hg_sm) fun B hB _ ↦ ?_
  rw [← setIntegral_trim hm hf_sm hB, ← setIntegral_trim hm hg_sm hB, setIntegral_indicator hP_m0,
    integral_const_mul, setIntegral_condExp hm hE_int hB, setIntegral_indicator hE_m0]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top μ _))
    (measure_inter_principalSet_le_two_mul_core hγ n₀ m k hB)

/-- **Principal-set property (f), vanishing generation measure**: on a finite measure space,
`μ (⋃ k, principalSet γ C n₀ m k) → 0` as `m → ∞`. -/
theorem tendsto_measure_iUnion_principalSet {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ : ℕ) :
    Filter.Tendsto (fun m ↦ μ (⋃ k, principalSet γ C n₀ m k)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m * μ Set.univ)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
      (Or.inr (measure_ne_top μ Set.univ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ zero_le) (measure_iUnion_principalSet_le hγ n₀)

/-- By the first Borel–Cantelli lemma and geometric decay, `μ`-almost every sample `ω` belongs to
only finitely many generations of principal sets (`∀ᶠ N in atTop, ω ∉ ⋃ k, principalSet ... N k`).
-/
theorem ae_atTop_notMem_iUnion_principalSet {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ N in Filter.atTop, ω ∉ ⋃ k, principalSet γ C n₀ N k := by
  refine ae_eventually_notMem (ne_of_lt ?_)
  exact (tsum_measure_iUnion_principalSet_le hγ n₀).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top μ Set.univ))

/-- For `μ`-almost every `ω`, there exists a generation `N` such that `ω` lies outside
`⋃ k, principalSet γ C n₀ N k`. -/
theorem ae_eventually_notMem_iUnion_principalSet {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ : ℕ) :
    ∀ᵐ ω ∂μ, ∃ N, ω ∉ ⋃ k, principalSet γ C n₀ N k :=
  (ae_atTop_notMem_iUnion_principalSet hγ n₀).mono fun _ hω ↦ hω.exists

/-- **Principal-set property (f), almost-everywhere core decomposition**: on a finite measure space,
`μ`-almost every sample `ω` either never activates (`firstExceedTime γ n₀ Set.univ 0 ω = ⊤`) or
lies in `principalCore γ C n₀ m k` for some generation `m` and multi-index `k`. -/
theorem ae_firstExceedTime_eq_top_or_mem_principalCore {γ : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hγ : IsConditionallySparseTransition μ ℱ γ C) (n₀ : ℕ) :
    ∀ᵐ ω ∂μ, firstExceedTime γ n₀ Set.univ 0 ω = ⊤ ∨
      ∃ (m : ℕ) (k : Fin (m + 1) → ℕ), ω ∈ principalCore γ C n₀ m k := by
  classical
  filter_upwards [ae_eventually_notMem_iUnion_principalSet hγ n₀] with ω hN
  by_cases htop : firstExceedTime γ n₀ Set.univ 0 ω = ⊤
  · exact Or.inl htop
  · right
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp htop
    have hj' : firstExceedTime γ n₀ Set.univ 0 ω = (j : ℕ∞) := hj.symm
    have h0 : ω ∈ ⋃ k, principalSet γ C n₀ 0 k :=
      Set.mem_iUnion.mpr ⟨fun _ ↦ j, by simpa [principalSet_zero] using hj'⟩
    let m₁ := Nat.find hN
    have hm₁_mem : ω ∉ ⋃ k, principalSet γ C n₀ m₁ k := Nat.find_spec hN
    have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun hz ↦ hm₁_mem (hz ▸ h0)
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₁_pos.ne'
    have hm_mem : ω ∈ ⋃ k, principalSet γ C n₀ m k := by
      have hm_lt : m < m₁ := by rw [hm_eq]; exact Nat.lt_succ_self m
      by_contra hnot
      exact Nat.find_min hN hm_lt hnot
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm_mem
    refine ⟨m, k, ?_⟩
    rw [principalSet_eq_core_union_children] at hk
    rcases hk with hcore | hchild
    · exact hcore
    · exfalso; apply hm₁_mem
      obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hchild
      rw [hm_eq]
      exact Set.mem_iUnion.mpr ⟨Fin.snoc k j', hj'⟩

end FiniteMeasureConditionalSparsity

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Bool` (`fairCoinFiltration`) -/

section Witnesses

/-- Non-vacuity witness on `(Bool, fairCoinFiltration)` under the fair Bernoulli measure: there
exists a transition family `γ` conditionally sparse at threshold `1` whose first-generation
principal set and core at `k = fun _ ↦ 1` carry positive probability, while `firstExceedTime`
attains both finite and `⊤` values across `Bool`. -/
theorem exists_isConditionallySparseTransition_fairCoinFiltration :
    ∃ (μ : Measure Bool) (γ : ℕ → ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsConditionallySparseTransition μ fairCoinFiltration γ 1 ∧
      firstExceedTime γ 0 Set.univ 1 true = (1 : ℕ∞) ∧
      firstExceedTime γ 0 Set.univ 1 false = ⊤ ∧
      μ (principalCore γ 1 0 0 (fun _ ↦ 1)) ≠ 0 := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let γ : ℕ → ℕ → Bool → ℝ :=
    fun n m b ↦ if n = 0 ∧ m = 1 then (if b then 2 else 1 / 2) else 0
  refine ⟨μ, γ, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun n m b ↦ by dsimp [γ]; split_ifs <;> positivity, fun n m ↦ ?_, fun n A hA ↦ ?_⟩
    · by_cases hnm : n = 0 ∧ m = 1
      · rcases hnm with ⟨rfl, rfl⟩
        change StronglyMeasurable[fairCoinFiltration 1] (γ 0 1)
        rw [fairCoinFiltration_succ 0]
        let : MeasurableSpace Bool := ⊤
        exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
      · exact (funext fun b ↦ by simp [γ, hnm] : γ n m = fun _ ↦ 0) ▸ stronglyMeasurable_const
    · cases n with
      | zero =>
        rw [fairCoinFiltration_zero] at hA
        rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
        · simp
        · have hexc : {b : Bool | ∃ m > 0, 1 < γ 0 m b} = {true} := by
            ext b; cases b <;> simp only [mem_ofPred_eq, mem_singleton_iff, Bool.false_eq_true,
              iff_false, iff_true, not_exists, not_and, not_lt]
            · intro m _; dsimp [γ]; split_ifs <;> norm_num
            · exact ⟨1, Nat.zero_lt_one, by simp [γ]⟩
          have hcomp : {b : Bool | ∀ m > 0, γ 0 m b ≤ 1} = {false} := by
            ext b; cases b <;> simp only [mem_ofPred_eq, mem_singleton_iff, Bool.true_eq_false,
              iff_false, iff_true, not_forall]
            · intro m _; dsimp [γ]; split_ifs <;> norm_num
            · exact ⟨1, Nat.zero_lt_one, by simp [γ]⟩
          have hpsym : unitInterval.symm p = p :=
            Subtype.ext (by change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num)
          have htrue : μ {true} = ↑(unitInterval.toNNReal p) := by simp [μ]
          have hfalse : μ {false} = ↑(unitInterval.toNNReal p) := by simp [μ, hpsym]
          rw [Set.univ_inter, Set.univ_inter, hexc, hcomp, htrue, hfalse]
      | succ n =>
        have hemp : A ∩ {b : Bool | ∃ m > n + 1, 1 < γ (n + 1) m b} = ∅ := by ext b; simp [γ]
        rw [hemp, measure_empty]; exact zero_le
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, firstExceedTime_eq_coe_iff]
    exact ⟨trivial, Nat.zero_lt_one, by simp [γ], fun l hl₁ hl₂ ↦ by omega⟩
  · rw [firstExceedTime_eq_top_iff]; intro _ l _; dsimp [γ]; split_ifs <;> norm_num
  · have hcore : principalCore γ 1 0 0 (fun _ ↦ 1) = Set.univ := by
      refine eq_univ_of_forall fun b ↦ mem_principalCore_iff.mpr ⟨?_, fun l _ ↦ by simp [γ]⟩
      rw [principalSet_zero, mem_ofPred_eq, firstExceedTime_eq_coe_iff]
      exact ⟨trivial, Nat.zero_lt_one, by cases b <;> simp [γ], fun l hl₁ hl₂ ↦ by omega⟩
    rw [hcore, measure_univ]; exact one_ne_zero

/-- Non-tautology (negative) witness on `(Bool, fairCoinFiltration)` under the fair Bernoulli
measure: there exists a pointwise nonnegative, `fairCoinFiltration (max n m)`-strongly measurable
transition family `γ` that fails `IsConditionallySparseTransition` at threshold `1`. -/
theorem exists_not_isConditionallySparseTransition_fairCoinFiltration :
    ∃ (μ : Measure Bool) (γ : ℕ → ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ (∀ n m b, 0 ≤ γ n m b) ∧
      (∀ n m, StronglyMeasurable[fairCoinFiltration (max n m)] (γ n m)) ∧
      ¬ IsConditionallySparseTransition μ fairCoinFiltration γ 1 := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let γ : ℕ → ℕ → Bool → ℝ := fun n m _ ↦ if n = 0 ∧ m = 1 then 2 else 0
  refine ⟨μ, γ, inferInstance, fun n m b ↦ by dsimp [γ]; split_ifs <;> positivity,
    fun _ _ ↦ stronglyMeasurable_const, fun hsparse ↦ ?_⟩
  have h0 := hsparse.measure_exceed_le (n := 0) (A := Set.univ)
    (by rw [fairCoinFiltration_zero]; exact MeasurableSet.univ)
  have hexc : Set.univ ∩ {b : Bool | ∃ m > 0, 1 < γ 0 m b} = Set.univ :=
    eq_univ_of_forall fun _ ↦ ⟨trivial, 1, Nat.zero_lt_one, by simp [γ]⟩
  have hcomp : Set.univ ∩ {b : Bool | ∀ m > 0, γ 0 m b ≤ 1} = ∅ := by
    ext b; simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_forall]
    exact ⟨1, Nat.zero_lt_one, by simp [γ]⟩
  rw [hexc, hcomp, measure_univ, measure_empty] at h0
  exact not_le_of_gt zero_lt_one h0

end Witnesses

end MeasureTheory
