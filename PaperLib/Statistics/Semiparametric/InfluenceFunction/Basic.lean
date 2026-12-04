module

public import PaperLib.Statistics.Semiparametric.AlternatingProjection
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic

/-!
# Filtration Orthogonal Decompositions and Exact Von Mises Expansions

This module develops the three-way orthogonal filtration decomposition of `zeroMeanL2 P` together
with the finite-sample empirical average, second-order von Mises remainder, and exact error
expansions for one-step and targeted substitution estimators.

## Main declarations

- `MeasureTheory.condZeroMeanL2`, `MeasureTheory.condOrthogonalDiffL2`,
  `MeasureTheory.condResidualL2`: closed pairwise orthogonal filtration subspaces decomposing
  `zeroMeanL2 P` (`existsUnique_filtration_decomposition`, `filtration_decomposition_condExpL2`,
  `zeroMeanL2_eq_sup_condFiltration`).
- `MeasureTheory.empiricalMean`, `MeasureTheory.vonMisesRemainder`,
  `MeasureTheory.oneStepEstimator`: finite-sample empirical average, second-order von Mises
  remainder, and one-step estimator (`oneStepEstimator_sub_eq`, `targetedSubstitution_sub_eq`,
  `targetedSubstitution_sub_eq_of_empiricalMean_eq_zero`).
-/

open scoped InnerProductSpace MeasureTheory

namespace MeasureTheory

@[expose] public section

/-! ### Three-way orthogonal filtration decomposition of `zeroMeanL2` -/

section FiltrationDecomposition

variable {Ω : Type*}

/-- The $m_1$-measurable zero-mean $L^2$ subspace $T_{m_1} := L^2(m_1) \cap L^2_0(P)$. -/
noncomputable def condZeroMeanL2 (m₁ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] : Submodule ℝ (Lp ℝ 2 P) :=
  lpMeas ℝ ℝ m₁ 2 P ⊓ zeroMeanL2 P

/-- Definitional equality for `MeasureTheory.condZeroMeanL2`. -/
theorem condZeroMeanL2_def (m₁ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] : condZeroMeanL2 m₁ P = lpMeas ℝ ℝ m₁ 2 P ⊓ zeroMeanL2 P := rfl

/-- Membership in `condZeroMeanL2 m₁ P` via $m_1$-measurability and zero integral. -/
@[simp, grind =]
theorem mem_condZeroMeanL2_iff {m₁ m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {g : Lp ℝ 2 P} : g ∈ condZeroMeanL2 m₁ P ↔ g ∈ lpMeas ℝ ℝ m₁ 2 P ∧ ∫ x, g x ∂P = 0 := by
  rw [condZeroMeanL2_def, Submodule.mem_inf, mem_zeroMeanL2_iff]

/-- The orthogonal difference subspace $T_{m_2 \mid m_1} := L^2(m_2) \cap L^2(m_1)^\perp$. -/
noncomputable def condOrthogonalDiffL2 (m₁ m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) :=
  lpMeas ℝ ℝ m₂ 2 P ⊓ (lpMeas ℝ ℝ m₁ 2 P)ᗮ

/-- Definitional equality for `MeasureTheory.condOrthogonalDiffL2`. -/
theorem condOrthogonalDiffL2_def (m₁ m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) : condOrthogonalDiffL2 m₁ m₂ P = lpMeas ℝ ℝ m₂ 2 P ⊓ (lpMeas ℝ ℝ m₁ 2 P)ᗮ := rfl

/-- Membership in `condOrthogonalDiffL2 m₁ m₂ P`. -/
@[simp, grind =]
theorem mem_condOrthogonalDiffL2_iff {m₁ m₂ m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {g : Lp ℝ 2 P} :
    g ∈ condOrthogonalDiffL2 m₁ m₂ P ↔ g ∈ lpMeas ℝ ℝ m₂ 2 P ∧ g ∈ (lpMeas ℝ ℝ m₁ 2 P)ᗮ := Iff.rfl

/-- The conditional residual subspace $T_{\perp m_2} := L^2(m_2)^\perp \subseteq L^2(P)$. -/
noncomputable def condResidualL2 (m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) := (lpMeas ℝ ℝ m₂ 2 P)ᗮ

/-- Definitional equality for `MeasureTheory.condResidualL2`. -/
theorem condResidualL2_def (m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure Ω) :
    condResidualL2 m₂ P = (lpMeas ℝ ℝ m₂ 2 P)ᗮ := rfl

/-- Membership in `condResidualL2 m₂ P`. -/
@[simp, grind =]
theorem mem_condResidualL2_iff {m₂ m₀ : MeasurableSpace Ω} {P : Measure Ω} {g : Lp ℝ 2 P} :
    g ∈ condResidualL2 m₂ P ↔ g ∈ (lpMeas ℝ ℝ m₂ 2 P)ᗮ := Iff.rfl

private theorem isClosed_lpMeas_two (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) : IsClosed (lpMeas ℝ ℝ m 2 P : Set (Lp ℝ 2 P)) := by
  have hc : CompleteSpace (lpMeas ℝ ℝ m 2 P) := inferInstance
  exact (completeSpace_coe_iff_isComplete.mp hc).isClosed

private theorem indicatorConstLp_univ_one_mem_lpMeas (m : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P] :
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ) ∈
      lpMeas ℝ ℝ m 2 P := by
  let u : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
  have hcoe : (u : Ω → ℝ) =ᵐ[P] Set.univ.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  refine ⟨fun _ ↦ 1, stronglyMeasurable_const, ?_⟩
  filter_upwards [hcoe] with ω hω; rw [hω, Set.indicator_of_mem (Set.mem_univ ω)]

private theorem lpMeas_le_lpMeas_of_le {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    (P : Measure Ω) : lpMeas ℝ ℝ m₁ 2 P ≤ lpMeas ℝ ℝ m₂ 2 P := fun _ hf ↦
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono hm₁₂)

/-- The subspace `condZeroMeanL2 m₁ P` is closed in $L^2(P)$. -/
theorem isClosed_condZeroMeanL2 (m₁ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] : IsClosed (condZeroMeanL2 m₁ P : Set (Lp ℝ 2 P)) := by
  rw [condZeroMeanL2_def]; exact (isClosed_lpMeas_two m₁ P).inter (isClosed_zeroMeanL2 P)

/-- Completeness of `condZeroMeanL2 m₁ P`. -/
instance instCompleteSpaceCondZeroMeanL2 (m₁ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] : CompleteSpace (condZeroMeanL2 m₁ P) :=
  (isClosed_condZeroMeanL2 m₁ P).completeSpace_coe

/-- Orthogonal projection availability on `condZeroMeanL2 m₁ P`. -/
instance instHasOrthogonalProjectionCondZeroMeanL2 (m₁ : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P] :
    (condZeroMeanL2 m₁ P).HasOrthogonalProjection := inferInstance

/-- The subspace `condOrthogonalDiffL2 m₁ m₂ P` is closed in $L^2(P)$. -/
theorem isClosed_condOrthogonalDiffL2 (m₁ m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) : IsClosed (condOrthogonalDiffL2 m₁ m₂ P : Set (Lp ℝ 2 P)) := by
  rw [condOrthogonalDiffL2_def]
  exact (isClosed_lpMeas_two m₂ P).inter (Submodule.isClosed_orthogonal _)

/-- Completeness of `condOrthogonalDiffL2 m₁ m₂ P`. -/
instance instCompleteSpaceCondOrthogonalDiffL2 (m₁ m₂ : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure Ω) :
    CompleteSpace (condOrthogonalDiffL2 m₁ m₂ P) :=
  (isClosed_condOrthogonalDiffL2 m₁ m₂ P).completeSpace_coe

/-- Orthogonal projection availability on `condOrthogonalDiffL2 m₁ m₂ P`. -/
instance instHasOrthogonalProjectionCondOrthogonalDiffL2 (m₁ m₂ : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure Ω) :
    (condOrthogonalDiffL2 m₁ m₂ P).HasOrthogonalProjection := inferInstance

/-- The subspace `condResidualL2 m₂ P` is closed in $L^2(P)$. -/
theorem isClosed_condResidualL2 (m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) : IsClosed (condResidualL2 m₂ P : Set (Lp ℝ 2 P)) := by
  rw [condResidualL2_def]; exact Submodule.isClosed_orthogonal _

/-- Completeness of `condResidualL2 m₂ P`. -/
instance instCompleteSpaceCondResidualL2 (m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) : CompleteSpace (condResidualL2 m₂ P) :=
  (isClosed_condResidualL2 m₂ P).completeSpace_coe

/-- Orthogonal projection availability on `condResidualL2 m₂ P`. -/
instance instHasOrthogonalProjectionCondResidualL2 (m₂ : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure Ω) :
    (condResidualL2 m₂ P).HasOrthogonalProjection := inferInstance

/-- `condZeroMeanL2 m₁ P` is contained in `zeroMeanL2 P`. -/
theorem condZeroMeanL2_le_zeroMeanL2 (m₁ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] : condZeroMeanL2 m₁ P ≤ zeroMeanL2 P := inf_le_right

/-- `condResidualL2 m₂ P` is contained in `zeroMeanL2 P` since $\mathbf{1}_\Omega \in L^2(m_2)$. -/
theorem condResidualL2_le_zeroMeanL2 (m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] : condResidualL2 m₂ P ≤ zeroMeanL2 P := by
  rw [condResidualL2_def, zeroMeanL2_eq_orthogonal_span_one]
  apply Submodule.orthogonal_le
  rw [Submodule.span_singleton_le_iff_mem]
  exact indicatorConstLp_univ_one_mem_lpMeas m₂ P

/-- `condOrthogonalDiffL2 m₁ m₂ P` is contained in `zeroMeanL2 P`. -/
theorem condOrthogonalDiffL2_le_zeroMeanL2 (m₁ m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] : condOrthogonalDiffL2 m₁ m₂ P ≤ zeroMeanL2 P :=
  inf_le_right.trans (condResidualL2_le_zeroMeanL2 m₁ P)

/-- Elements of `condZeroMeanL2 m₁ P` and `condOrthogonalDiffL2 m₁ m₂ P` are orthogonal. -/
theorem inner_eq_zero_of_mem_condZeroMeanL2_of_mem_condOrthogonalDiffL2
    {m₁ m₂ m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {g₁ g₂ : Lp ℝ 2 P}
    (hg₁ : g₁ ∈ condZeroMeanL2 m₁ P) (hg₂ : g₂ ∈ condOrthogonalDiffL2 m₁ m₂ P) : ⟪g₁, g₂⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (mem_condZeroMeanL2_iff.mp hg₁).1 hg₂.2

/-- When $m_1 \le m_2$, `condZeroMeanL2 m₁ P` and `condResidualL2 m₂ P` are orthogonal. -/
theorem inner_eq_zero_of_mem_condZeroMeanL2_of_mem_condResidualL2
    {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) {P : Measure Ω} [IsFiniteMeasure P]
    {g₁ g₃ : Lp ℝ 2 P} (hg₁ : g₁ ∈ condZeroMeanL2 m₁ P) (hg₃ : g₃ ∈ condResidualL2 m₂ P) :
    ⟪g₁, g₃⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal
    (lpMeas_le_lpMeas_of_le hm₁₂ P (mem_condZeroMeanL2_iff.mp hg₁).1) hg₃

/-- Elements of `condOrthogonalDiffL2 m₁ m₂ P` and `condResidualL2 m₂ P` are orthogonal. -/
theorem inner_eq_zero_of_mem_condOrthogonalDiffL2_of_mem_condResidualL2
    {m₁ m₂ m₀ : MeasurableSpace Ω} {P : Measure Ω} {g₂ g₃ : Lp ℝ 2 P}
    (hg₂ : g₂ ∈ condOrthogonalDiffL2 m₁ m₂ P) (hg₃ : g₃ ∈ condResidualL2 m₂ P) : ⟪g₂, g₃⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal hg₂.1 hg₃

/-- For $m \le m_0$, `starProjection` onto `lpMeas ℝ ℝ m 2 P` equals `condExpL2 ℝ ℝ hm`. -/
theorem starProjection_lpMeas_eq_condExpL2 {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure Ω} (g : Lp ℝ 2 P) :
    (lpMeas ℝ ℝ m 2 P).starProjection g = (condExpL2 ℝ ℝ hm g : Lp ℝ 2 P) := by
  calc (lpMeas ℝ ℝ m 2 P).starProjection g
      = g - (g - (lpMeas ℝ ℝ m 2 P).starProjection g) := (sub_sub_cancel _ _).symm
    _ = g - (lpMeas ℝ ℝ m 2 P).residualProjection g := by rw [Submodule.residualProjection_apply]
    _ = (condExpL2 ℝ ℝ hm g : Lp ℝ 2 P) := by
        rw [residualProjection_lpMeas_eq_sub_condExpL2 hm g, sub_sub_cancel]

/-- Projecting $g \in L^2_0(P)$ onto `lpMeas ℝ ℝ m₁ 2 P` lands in `condZeroMeanL2 m₁ P`. -/
theorem starProjection_lpMeas_mem_condZeroMeanL2 (m₁ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {g : Lp ℝ 2 P} (hg : g ∈ zeroMeanL2 P) :
    (lpMeas ℝ ℝ m₁ 2 P).starProjection g ∈ condZeroMeanL2 m₁ P := by
  rw [condZeroMeanL2_def, Submodule.mem_inf]
  refine ⟨Submodule.starProjection_apply_mem _ g, ?_⟩
  rw [zeroMeanL2_eq_orthogonal_span_one, Submodule.mem_orthogonal_singleton_iff_inner_right] at hg ⊢
  set u := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (indicatorConstLp_univ_one_mem_lpMeas m₁ P)]
  exact hg

/-- When $m_1 \le m_2$, $P_{L^2(m_2)} g - P_{L^2(m_1)} g$ lies in `condOrthogonalDiffL2 m₁ m₂ P`. -/
theorem starProjection_lpMeas_sub_mem_condOrthogonalDiffL2 {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) {P : Measure Ω} (g : Lp ℝ 2 P) :
    (lpMeas ℝ ℝ m₂ 2 P).starProjection g - (lpMeas ℝ ℝ m₁ 2 P).starProjection g ∈
      condOrthogonalDiffL2 m₁ m₂ P := by
  rw [mem_condOrthogonalDiffL2_iff, Submodule.mem_orthogonal']
  refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ g)
    (lpMeas_le_lpMeas_of_le hm₁₂ P (Submodule.starProjection_apply_mem _ g)), fun h hh ↦ ?_⟩
  rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (lpMeas_le_lpMeas_of_le hm₁₂ P hh),
    Submodule.starProjection_eq_self_iff.mpr hh, sub_self]

/-- For every $g \in L^2(P)$, $g - P_{L^2(m_2)} g$ lies in `condResidualL2 m₂ P`. -/
theorem sub_starProjection_lpMeas_mem_condResidualL2 (m₂ : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} (g : Lp ℝ 2 P) :
    g - (lpMeas ℝ ℝ m₂ 2 P).starProjection g ∈ condResidualL2 m₂ P :=
  Submodule.sub_starProjection_mem_orthogonal g

/-- Three-way Pythagorean norm identity across the three filtration subspaces when $m_1 \le m_2$. -/
theorem norm_add_sq_of_mem_condFiltration {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    {P : Measure Ω} [IsFiniteMeasure P] {g₁ g₂ g₃ : Lp ℝ 2 P}
    (hg₁ : g₁ ∈ condZeroMeanL2 m₁ P) (hg₂ : g₂ ∈ condOrthogonalDiffL2 m₁ m₂ P)
    (hg₃ : g₃ ∈ condResidualL2 m₂ P) :
    ‖g₁ + g₂ + g₃‖ ^ 2 = ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 + ‖g₃‖ ^ 2 := by
  have h12 := inner_eq_zero_of_mem_condZeroMeanL2_of_mem_condOrthogonalDiffL2 hg₁ hg₂
  have h13 := inner_eq_zero_of_mem_condZeroMeanL2_of_mem_condResidualL2 hm₁₂ hg₁ hg₃
  have h23 := inner_eq_zero_of_mem_condOrthogonalDiffL2_of_mem_condResidualL2 hg₂ hg₃
  have h12_3 : ⟪g₁ + g₂, g₃⟫_ℝ = 0 := by rw [inner_add_left, h13, h23, add_zero]
  rw [norm_add_sq_real, h12_3, mul_zero, add_zero, norm_add_sq_real, h12, mul_zero, add_zero]

/-- Unique three-way orthogonal filtration decomposition of $g \in L^2_0(P)$ when $m_1 \le m_2$. -/
theorem existsUnique_filtration_decomposition {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    {P : Measure Ω} [IsFiniteMeasure P] {g : Lp ℝ 2 P} (hg : g ∈ zeroMeanL2 P) :
    ∃! t : Lp ℝ 2 P × Lp ℝ 2 P × Lp ℝ 2 P,
      t.1 ∈ condZeroMeanL2 m₁ P ∧ t.2.1 ∈ condOrthogonalDiffL2 m₁ m₂ P ∧
      t.2.2 ∈ condResidualL2 m₂ P ∧ g = t.1 + t.2.1 + t.2.2 := by
  let g₁ := (lpMeas ℝ ℝ m₁ 2 P).starProjection g
  let g₂ := (lpMeas ℝ ℝ m₂ 2 P).starProjection g - (lpMeas ℝ ℝ m₁ 2 P).starProjection g
  let g₃ := g - (lpMeas ℝ ℝ m₂ 2 P).starProjection g
  have hg₁ := starProjection_lpMeas_mem_condZeroMeanL2 m₁ hg
  have hg₂ := starProjection_lpMeas_sub_mem_condOrthogonalDiffL2 hm₁₂ g
  have hg₃ := sub_starProjection_lpMeas_mem_condResidualL2 m₂ g
  have hsum : g = g₁ + g₂ + g₃ := by dsimp only [g₁, g₂, g₃]; abel
  refine ⟨(g₁, g₂, g₃), ⟨hg₁, hg₂, hg₃, hsum⟩, ?_⟩
  rintro ⟨t₁, t₂, t₃⟩ ⟨ht₁, ht₂, ht₃, htsum⟩
  have hdiff_zero : (t₁ - g₁) + (t₂ - g₂) + (t₃ - g₃) = 0 := by
    calc (t₁ - g₁) + (t₂ - g₂) + (t₃ - g₃) = (t₁ + t₂ + t₃) - (g₁ + g₂ + g₃) := by abel
      _ = 0 := sub_eq_zero.mpr (htsum.symm.trans hsum)
  have hnorm_zero : ‖t₁ - g₁‖ ^ 2 + ‖t₂ - g₂‖ ^ 2 + ‖t₃ - g₃‖ ^ 2 = 0 := by
    rw [← norm_add_sq_of_mem_condFiltration hm₁₂ (Submodule.sub_mem _ ht₁ hg₁)
      (Submodule.sub_mem _ ht₂ hg₂) (Submodule.sub_mem _ ht₃ hg₃), hdiff_zero, norm_zero,
      zero_pow (by decide)]
  ext1
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖t₁ - g₁‖, sq_nonneg ‖t₂ - g₂‖, sq_nonneg ‖t₃ - g₃‖])))
  · ext1
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg ‖t₁ - g₁‖, sq_nonneg ‖t₂ - g₂‖, sq_nonneg ‖t₃ - g₃‖])))
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg ‖t₁ - g₁‖, sq_nonneg ‖t₂ - g₂‖, sq_nonneg ‖t₃ - g₃‖])))

/-- Pythagorean norm decomposition of $g \in L^2_0(P)$ into its three filtration projections. -/
theorem norm_sq_filtration_starProjection {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    {P : Measure Ω} [IsFiniteMeasure P] {g : Lp ℝ 2 P} (hg : g ∈ zeroMeanL2 P) :
    ‖g‖ ^ 2 =
      ‖(lpMeas ℝ ℝ m₁ 2 P).starProjection g‖ ^ 2 +
      ‖(lpMeas ℝ ℝ m₂ 2 P).starProjection g - (lpMeas ℝ ℝ m₁ 2 P).starProjection g‖ ^ 2 +
      ‖g - (lpMeas ℝ ℝ m₂ 2 P).starProjection g‖ ^ 2 := by
  have hsum : g = (lpMeas ℝ ℝ m₁ 2 P).starProjection g +
      ((lpMeas ℝ ℝ m₂ 2 P).starProjection g - (lpMeas ℝ ℝ m₁ 2 P).starProjection g) +
      (g - (lpMeas ℝ ℝ m₂ 2 P).starProjection g) := by abel
  conv_lhs => rw [hsum]
  exact norm_add_sq_of_mem_condFiltration hm₁₂ (starProjection_lpMeas_mem_condZeroMeanL2 m₁ hg)
    (starProjection_lpMeas_sub_mem_condOrthogonalDiffL2 hm₁₂ g)
    (sub_starProjection_lpMeas_mem_condResidualL2 m₂ g)

/-- Explicit $L^2$-conditional expectation form of the three-way filtration decomposition. -/
theorem filtration_decomposition_condExpL2 {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    (hm₂₀ : m₂ ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {g : Lp ℝ 2 P} (hg : g ∈ zeroMeanL2 P) :
    let g₁ : Lp ℝ 2 P := condExpL2 ℝ ℝ (hm₁₂.trans hm₂₀) g
    let g₂ : Lp ℝ 2 P := (condExpL2 ℝ ℝ hm₂₀ g : Lp ℝ 2 P) - g₁
    let g₃ : Lp ℝ 2 P := g - (condExpL2 ℝ ℝ hm₂₀ g : Lp ℝ 2 P)
    g₁ ∈ condZeroMeanL2 m₁ P ∧ g₂ ∈ condOrthogonalDiffL2 m₁ m₂ P ∧
      g₃ ∈ condResidualL2 m₂ P ∧ g = g₁ + g₂ + g₃ ∧ ‖g‖ ^ 2 = ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 + ‖g₃‖ ^ 2 := by
  intro g₁ g₂ g₃
  have hg₁_eq : g₁ = (lpMeas ℝ ℝ m₁ 2 P).starProjection g :=
    (starProjection_lpMeas_eq_condExpL2 (hm₁₂.trans hm₂₀) g).symm
  have hg₂_eq : g₂ =
      (lpMeas ℝ ℝ m₂ 2 P).starProjection g - (lpMeas ℝ ℝ m₁ 2 P).starProjection g := by
    change (condExpL2 ℝ ℝ hm₂₀ g : Lp ℝ 2 P) - g₁ = _
    rw [hg₁_eq, ← starProjection_lpMeas_eq_condExpL2 hm₂₀ g]
  have hg₃_eq : g₃ = g - (lpMeas ℝ ℝ m₂ 2 P).starProjection g := by
    change g - (condExpL2 ℝ ℝ hm₂₀ g : Lp ℝ 2 P) = _
    rw [← starProjection_lpMeas_eq_condExpL2 hm₂₀ g]
  rw [hg₁_eq, hg₂_eq, hg₃_eq]
  exact ⟨starProjection_lpMeas_mem_condZeroMeanL2 m₁ hg,
    starProjection_lpMeas_sub_mem_condOrthogonalDiffL2 hm₁₂ g,
    sub_starProjection_lpMeas_mem_condResidualL2 m₂ g, by abel,
    norm_sq_filtration_starProjection hm₁₂ hg⟩

/-- When $m_1 \le m_2$, `zeroMeanL2 P` equals the submodule sum of the three filtration parts. -/
theorem zeroMeanL2_eq_sup_condFiltration {m₁ m₂ m₀ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂)
    (P : Measure Ω) [IsFiniteMeasure P] :
    zeroMeanL2 P = condZeroMeanL2 m₁ P ⊔ condOrthogonalDiffL2 m₁ m₂ P ⊔ condResidualL2 m₂ P := by
  refine le_antisymm (fun g hg ↦ ?_)
    (sup_le (sup_le (condZeroMeanL2_le_zeroMeanL2 m₁ P)
      (condOrthogonalDiffL2_le_zeroMeanL2 m₁ m₂ P)) (condResidualL2_le_zeroMeanL2 m₂ P))
  have hsum : g = ((lpMeas ℝ ℝ m₁ 2 P).starProjection g +
      ((lpMeas ℝ ℝ m₂ 2 P).starProjection g - (lpMeas ℝ ℝ m₁ 2 P).starProjection g)) +
      (g - (lpMeas ℝ ℝ m₂ 2 P).starProjection g) := by abel
  rw [hsum]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (starProjection_lpMeas_mem_condZeroMeanL2 m₁ hg)
      (starProjection_lpMeas_sub_mem_condOrthogonalDiffL2 hm₁₂ g))
    (sub_starProjection_lpMeas_mem_condResidualL2 m₂ g)

end FiltrationDecomposition

/-! ### Second-order von Mises remainder, empirical average, and one-step estimator -/

section EmpiricalMean

variable {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite-sample empirical average $\mathbb{P}_n(Z, f) := n^{-1} \sum_{i=0}^{n-1} f(Z_i)$. -/
noncomputable def empiricalMean {n : ℕ} (Z : Fin n → 𝒵) (f : 𝒵 → E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, f (Z i)

/-- Definitional equality for `MeasureTheory.empiricalMean`. -/
theorem empiricalMean_def {n : ℕ} (Z : Fin n → 𝒵) (f : 𝒵 → E) :
    empiricalMean Z f = (n : ℝ)⁻¹ • ∑ i : Fin n, f (Z i) := rfl

/-- The empirical average of the zero function is zero. -/
@[simp]
theorem empiricalMean_zero {n : ℕ} (Z : Fin n → 𝒵) : empiricalMean Z (0 : 𝒵 → E) = 0 := by
  simp [empiricalMean_def]

/-- Additivity of `empiricalMean` in the integrand. -/
theorem empiricalMean_add {n : ℕ} (Z : Fin n → 𝒵) (f g : 𝒵 → E) :
    empiricalMean Z (fun z ↦ f z + g z) = empiricalMean Z f + empiricalMean Z g := by
  rw [empiricalMean_def, empiricalMean_def, empiricalMean_def, Finset.sum_add_distrib, smul_add]

/-- Subtraction linearity of `empiricalMean` in the integrand. -/
theorem empiricalMean_sub {n : ℕ} (Z : Fin n → 𝒵) (f g : 𝒵 → E) :
    empiricalMean Z (fun z ↦ f z - g z) = empiricalMean Z f - empiricalMean Z g := by
  rw [empiricalMean_def, empiricalMean_def, empiricalMean_def, Finset.sum_sub_distrib, smul_sub]

/-- For a nonempty sample ($n \ne 0$), the empirical average of a constant equals that constant. -/
theorem empiricalMean_const {n : ℕ} (hn : n ≠ 0) (Z : Fin n → 𝒵) (c : E) :
    empiricalMean Z (fun _ ↦ c) = c := by
  rw [empiricalMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n c, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

end EmpiricalMean

section VonMisesExpansion

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact second-order von Mises remainder
$R_2(\psi, D, P, P_0) := \psi(P) - \psi(P_0) + \int D(P)(z)\,\mathrm{d}P_0(z)$. -/
noncomputable def vonMisesRemainder (ψ : Measure 𝒵 → E) (D : Measure 𝒵 → 𝒵 → E)
    (P P₀ : Measure 𝒵) : E := ψ P - ψ P₀ + ∫ z, D P z ∂P₀

/-- Definitional equality for `MeasureTheory.vonMisesRemainder`. -/
theorem vonMisesRemainder_def (ψ : Measure 𝒵 → E) (D : Measure 𝒵 → 𝒵 → E) (P P₀ : Measure 𝒵) :
    vonMisesRemainder ψ D P P₀ = ψ P - ψ P₀ + ∫ z, D P z ∂P₀ := rfl

/-- When $\int D(P_0)\,\mathrm{d}P_0 = 0$, the von Mises remainder at $(P_0, P_0)$ vanishes. -/
@[simp]
theorem vonMisesRemainder_self_of_integral_eq_zero {ψ : Measure 𝒵 → E} {D : Measure 𝒵 → 𝒵 → E}
    {P₀ : Measure 𝒵} (hD₀ : ∫ z, D P₀ z ∂P₀ = 0) : vonMisesRemainder ψ D P₀ P₀ = 0 := by
  rw [vonMisesRemainder_def, sub_self, zero_add, hD₀]

/-- The one-step estimator $\hat{\psi}^{\mathrm{OS}}(\hat{P}, Z) := \psi(\hat{P}) +
\mathbb{P}_n(Z, D(\hat{P}))$. -/
noncomputable def oneStepEstimator {n : ℕ} (ψ : Measure 𝒵 → E) (D : Measure 𝒵 → 𝒵 → E)
    (P_hat : Measure 𝒵) (Z : Fin n → 𝒵) : E := ψ P_hat + empiricalMean Z (D P_hat)

/-- Definitional equality for `MeasureTheory.oneStepEstimator`. -/
theorem oneStepEstimator_def {n : ℕ} (ψ : Measure 𝒵 → E) (D : Measure 𝒵 → 𝒵 → E)
    (P_hat : Measure 𝒵) (Z : Fin n → 𝒵) :
    oneStepEstimator ψ D P_hat Z = ψ P_hat + empiricalMean Z (D P_hat) := rfl

/-- Master error decomposition for the one-step estimator. -/
theorem oneStepEstimator_sub_eq {n : ℕ} {ψ : Measure 𝒵 → E} {D : Measure 𝒵 → 𝒵 → E}
    {P₀ P_hat : Measure 𝒵} (hD₀_int : Integrable (D P₀) P₀) (hD₀_zero : ∫ z, D P₀ z ∂P₀ = 0)
    (hD_hat_int : Integrable (D P_hat) P₀) (Z : Fin n → 𝒵) :
    oneStepEstimator ψ D P_hat Z - ψ P₀ =
      empiricalMean Z (D P₀) +
        (empiricalMean Z (fun z ↦ D P_hat z - D P₀ z) - ∫ z, (D P_hat z - D P₀ z) ∂P₀) +
        vonMisesRemainder ψ D P_hat P₀ := by
  rw [oneStepEstimator_def, vonMisesRemainder_def, empiricalMean_sub,
    integral_sub hD_hat_int hD₀_int, hD₀_zero, sub_zero]
  abel

/-- Master error decomposition for a targeted substitution estimator $\psi(\hat{P}^*)$. -/
theorem targetedSubstitution_sub_eq {n : ℕ} {ψ : Measure 𝒵 → E} {D : Measure 𝒵 → 𝒵 → E}
    {P₀ P_star : Measure 𝒵} (hD₀_int : Integrable (D P₀) P₀) (hD₀_zero : ∫ z, D P₀ z ∂P₀ = 0)
    (hD_star_int : Integrable (D P_star) P₀) (Z : Fin n → 𝒵) :
    ψ P_star - ψ P₀ =
      empiricalMean Z (D P₀) - empiricalMean Z (D P_star) +
        (empiricalMean Z (fun z ↦ D P_star z - D P₀ z) - ∫ z, (D P_star z - D P₀ z) ∂P₀) +
        vonMisesRemainder ψ D P_star P₀ := by
  have hos := oneStepEstimator_sub_eq (ψ := ψ) hD₀_int hD₀_zero hD_star_int Z
  rw [oneStepEstimator_def] at hos
  calc ψ P_star - ψ P₀
      = (ψ P_star + empiricalMean Z (D P_star) - ψ P₀) - empiricalMean Z (D P_star) := by abel
    _ = empiricalMean Z (D P₀) - empiricalMean Z (D P_star) +
          (empiricalMean Z (fun z ↦ D P_star z - D P₀ z) - ∫ z, (D P_star z - D P₀ z) ∂P₀) +
          vonMisesRemainder ψ D P_star P₀ := by rw [hos]; abel

/-- When $\mathbb{P}_n(Z, D(\hat{P}^*)) = 0$, $\psi(\hat{P}^*)$ obeys the three-term expansion. -/
theorem targetedSubstitution_sub_eq_of_empiricalMean_eq_zero {n : ℕ} {ψ : Measure 𝒵 → E}
    {D : Measure 𝒵 → 𝒵 → E} {P₀ P_star : Measure 𝒵} {Z : Fin n → 𝒵}
    (hD₀_int : Integrable (D P₀) P₀) (hD₀_zero : ∫ z, D P₀ z ∂P₀ = 0)
    (hD_star_int : Integrable (D P_star) P₀) (h_tmle : empiricalMean Z (D P_star) = 0) :
    ψ P_star - ψ P₀ =
      empiricalMean Z (D P₀) +
        (empiricalMean Z (fun z ↦ D P_star z - D P₀ z) - ∫ z, (D P_star z - D P₀ z) ∂P₀) +
        vonMisesRemainder ψ D P_star P₀ := by
  rw [targetedSubstitution_sub_eq hD₀_int hD₀_zero hD_star_int Z, h_tmle, sub_zero]

end VonMisesExpansion

end

end MeasureTheory
