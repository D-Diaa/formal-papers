module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.Lp.Product

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Martingale.Convergence

/-!
# Generating Refining Partitions and Martingale Cell Differentiation

This module develops Brislawn's martingale-basis framework on a measure space `(X, μ)`:

1. **`MeasureTheory.GeneratingPartition`**: a refining sequence of countable measurable partitions
   of `X` into finite-measure cells whose generated σ-algebras generate the ambient measurable
   space, together with its canonical cell lookup (`cellIdx`, `cellAt`), filtration (`filtration`),
   null-cell union (`nullUnion`), and cell-averaging operator (`cellAvg`).
2. **Martingale cell differentiation**: restricting `μ` to each finite-measure root cell
   `P.cell 0 r` identifies `P.cellAvg g n` with the conditional expectation with respect to
   `P.filtration n`, yielding `μ`-almost-everywhere convergence `P.cellAvg g n x → g x` for every
   real- or `RCLike`-valued function integrable on root cells (and in particular every `Lp 𝕜 2 μ`
   element).
3. **Second-countable Borel realization**: on any second-countable Borel space with a σ-finite
   measure `μ`, `GeneratingPartition.ofSecondCountable μ` constructs a canonical generating
   partition satisfying `GeneratingPartition.ShrinksToPoints`.
4. **$L^2$ indicator density and step-kernel approximation**: cell indicators have trivial
   orthogonal complement in `Lp 𝕜 2 μ`, and finite sums of elementary products
   `Lp.prodMul (P.indicatorCellLp 𝕜 M j) ψ` are dense in `Lp 𝕜 2 (μ.prod μ)`.

## Main declarations

- `MeasureTheory.GeneratingPartition`, `MeasureTheory.GeneratingPartition.cellIdx`,
  `MeasureTheory.GeneratingPartition.cellAt`, `MeasureTheory.GeneratingPartition.filtration`,
  `MeasureTheory.GeneratingPartition.nullUnion`, `MeasureTheory.GeneratingPartition.cellAvg`.
- `MeasureTheory.GeneratingPartition.cellAvg_ae_eq_condExp_restrict`,
  `MeasureTheory.GeneratingPartition.ae_tendsto_cellAvg_real`,
  `MeasureTheory.GeneratingPartition.ae_tendsto_cellAvg`,
  `MeasureTheory.GeneratingPartition.ae_tendsto_cellAvg_of_memLp`.
- `MeasureTheory.GeneratingPartition.ShrinksToPoints`,
  `MeasureTheory.GeneratingPartition.ofSecondCountable`,
  `MeasureTheory.GeneratingPartition.shrinksToPoints_ofSecondCountable`.
- `MeasureTheory.GeneratingPartition.indicatorCellLp`,
  `MeasureTheory.GeneratingPartition.orthogonal_span_indicatorCellLp_eq_bot`,
  `MeasureTheory.GeneratingPartition.exists_stepKernel_approx`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace MeasureTheory

/-! ### Generating refining partitions and cell lookup -/

/-- A refining sequence of countable measurable partitions of `X` into finite-measure cells whose
generated σ-algebras generate the ambient measurable space. -/
structure GeneratingPartition {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- The `j`-th measurable cell at refinement level `n`. -/
  cell : ℕ → ℕ → Set X
  /-- Every cell is measurable. -/
  measurableSet_cell : ∀ n j, MeasurableSet (cell n j)
  /-- Every cell has finite `μ`-measure. -/
  measure_cell_lt_top : ∀ n j, μ (cell n j) < ⊤
  /-- Cells at each level `n` are pairwise disjoint. -/
  pairwise_disjoint : ∀ n, Pairwise (Function.onFun Disjoint (cell n))
  /-- Cells at each level `n` cover `Set.univ`. -/
  iUnion_cell : ∀ n, (⋃ j, cell n j) = Set.univ
  /-- Each level `n + 1` cell is contained in some level `n` cell. -/
  refines : ∀ n j, ∃ i, cell (n + 1) j ⊆ cell n i
  /-- The generated σ-algebras generate the ambient measurable space. -/
  iSup_sigma_eq : (⨆ n, MeasurableSpace.generateFrom (Set.range (cell n))) = ‹MeasurableSpace X›

namespace GeneratingPartition

section Basic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (P : GeneratingPartition μ)

/-- The unique cell index `j` at level `n` containing `x`. -/
def cellIdx (n : ℕ) (x : X) : ℕ :=
  (Set.mem_iUnion.1 (P.iUnion_cell n ▸ Set.mem_univ x)).choose

/-- The unique level-`n` cell containing `x`. -/
def cellAt (n : ℕ) (x : X) : Set X :=
  P.cell n (P.cellIdx n x)

theorem cellAt_eq (n : ℕ) (x : X) : P.cellAt n x = P.cell n (P.cellIdx n x) := by rfl

theorem mem_cellAt (n : ℕ) (x : X) : x ∈ P.cellAt n x :=
  (Set.mem_iUnion.1 (P.iUnion_cell n ▸ Set.mem_univ x)).choose_spec

theorem cellIdx_eq_iff {n j : ℕ} {x : X} : P.cellIdx n x = j ↔ x ∈ P.cell n j := by
  constructor
  · rintro rfl; exact P.mem_cellAt n x
  · intro hx
    by_contra hne
    exact Set.disjoint_left.1 (P.pairwise_disjoint n hne) (P.mem_cellAt n x) hx

theorem cellAt_eq_of_mem {n j : ℕ} {x : X} (hx : x ∈ P.cell n j) :
    P.cellAt n x = P.cell n j := by
  rw [cellAt, P.cellIdx_eq_iff.2 hx]

theorem cellAt_eq_of_mem_cellAt {n : ℕ} {x y : X} (hy : y ∈ P.cellAt n x) :
    P.cellAt n y = P.cellAt n x :=
  P.cellAt_eq_of_mem hy

theorem measurableSet_cellAt (n : ℕ) (x : X) : MeasurableSet (P.cellAt n x) :=
  P.measurableSet_cell n (P.cellIdx n x)

theorem measure_cellAt_lt_top (n : ℕ) (x : X) : μ (P.cellAt n x) < ⊤ :=
  P.measure_cell_lt_top n (P.cellIdx n x)

theorem refines_le {m n : ℕ} (hmn : m ≤ n) : ∀ j, ∃ i, P.cell n j ⊆ P.cell m i := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun j ↦ ⟨j, Subset.rfl⟩
  | succ k _ ih =>
    intro j
    obtain ⟨i₁, h₁⟩ := P.refines k j
    obtain ⟨i₀, h₀⟩ := ih i₁
    exact ⟨i₀, h₁.trans h₀⟩

theorem cell_subset_or_disjoint {m n : ℕ} (hmn : m ≤ n) (i j : ℕ) :
    P.cell n j ⊆ P.cell m i ∨ Disjoint (P.cell n j) (P.cell m i) := by
  obtain ⟨i', hsub⟩ := P.refines_le hmn j
  by_cases h : i' = i
  · subst h; exact Or.inl hsub
  · exact Or.inr ((P.pairwise_disjoint m h).mono_left hsub)

theorem cellAt_anti {m n : ℕ} (hmn : m ≤ n) (x : X) : P.cellAt n x ⊆ P.cellAt m x := by
  obtain ⟨i, hsub⟩ := P.refines_le hmn (P.cellIdx n x)
  have hx : x ∈ P.cell m i := hsub (P.mem_cellAt n x)
  rwa [P.cellAt_eq_of_mem hx]

theorem cell_eq_iUnion_succ (n i : ℕ) :
    P.cell n i = ⋃ j ∈ {j : ℕ | P.cell (n + 1) j ⊆ P.cell n i}, P.cell (n + 1) j := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun hx ↦ ⟨P.cellIdx (n + 1) x, ?_, P.mem_cellAt (n + 1) x⟩,
    fun ⟨_, hsub, hx⟩ ↦ hsub hx⟩
  rw [← P.cellAt_eq_of_mem hx]
  exact P.cellAt_anti (Nat.le_succ n) x

/-- The σ-algebra filtration generated by the cells of `P`. -/
def filtration : Filtration ℕ ‹MeasurableSpace X› where
  seq n := MeasurableSpace.generateFrom (Set.range (P.cell n))
  mono' := monotone_nat_of_le_succ fun n ↦
    MeasurableSpace.generateFrom_le fun s hs ↦ by
      obtain ⟨i, rfl⟩ := hs
      rw [P.cell_eq_iUnion_succ n i]
      exact MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
  le' n := MeasurableSpace.generateFrom_le fun _ ⟨j, hj⟩ ↦ hj ▸ P.measurableSet_cell n j

@[simp]
theorem filtration_apply (n : ℕ) :
    P.filtration n = MeasurableSpace.generateFrom (Set.range (P.cell n)) := by
  rfl

theorem iSup_filtration : (⨆ n, P.filtration n) = ‹MeasurableSpace X› :=
  P.iSup_sigma_eq

/-- Countable union of all `μ`-null cells across all refinement levels. -/
def nullUnion : Set X :=
  ⋃ n, ⋃ j ∈ {j : ℕ | μ (P.cell n j) = 0}, P.cell n j

theorem measurableSet_nullUnion : MeasurableSet P.nullUnion :=
  MeasurableSet.iUnion fun n ↦
    MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ P.measurableSet_cell n j

theorem measure_nullUnion : μ P.nullUnion = 0 :=
  measure_iUnion_null fun _ ↦
    (measure_biUnion_null_iff (Set.to_countable _)).2 fun _ hj ↦ hj

theorem measure_cellAt_pos_of_notMem_nullUnion {x : X} (hx : x ∉ P.nullUnion) (n : ℕ) :
    0 < μ (P.cellAt n x) := by
  refine pos_iff_ne_zero.2 fun h0 ↦ hx ?_
  exact mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨P.cellIdx n x, h0, P.mem_cellAt n x⟩⟩

theorem measureReal_cellAt_pos_of_notMem_nullUnion {x : X} (hx : x ∉ P.nullUnion) (n : ℕ) :
    0 < μ.real (P.cellAt n x) :=
  ENNReal.toReal_pos (P.measure_cellAt_pos_of_notMem_nullUnion hx n).ne'
    (P.measure_cellAt_lt_top n x).ne

theorem ae_notMem_nullUnion : ∀ᵐ x ∂μ, x ∉ P.nullUnion := by
  rw [ae_iff]
  simpa using P.measure_nullUnion

@[instance_reducible]
private def cellUnionMS (n : ℕ) : MeasurableSpace X where
  MeasurableSet' t := ∃ I : Set ℕ, t = ⋃ j ∈ I, P.cell n j
  measurableSet_empty := ⟨∅, by simp⟩
  measurableSet_compl t := by
    rintro ⟨I, rfl⟩
    refine ⟨Iᶜ, ?_⟩
    ext x
    simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · intro h
      refine ⟨P.cellIdx n x, fun hmem ↦ h _ hmem (P.mem_cellAt n x), P.mem_cellAt n x⟩
    · rintro ⟨j, hj, hxj⟩ j' hj' hxj'
      have : j = j' := by rw [← P.cellIdx_eq_iff.2 hxj, P.cellIdx_eq_iff.2 hxj']
      exact hj (this ▸ hj')
  measurableSet_iUnion f hf := by
    choose I hI using hf
    refine ⟨⋃ k, I k, ?_⟩
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hxk⟩
      rw [hI k, mem_iUnion₂] at hxk
      obtain ⟨j, hj, hxj⟩ := hxk
      exact ⟨j, ⟨k, hj⟩, hxj⟩
    · rintro ⟨j, ⟨k, hj⟩, hxj⟩
      exact ⟨k, by rw [hI k]; exact mem_iUnion₂.2 ⟨j, hj, hxj⟩⟩

/-- Every `P.filtration n`-measurable set is a union of level-`n` cells. -/
theorem exists_eq_biUnion_of_measurableSet_filtration {n : ℕ} {s : Set X}
    (hs : MeasurableSet[P.filtration n] s) :
    ∃ I : Set ℕ, s = ⋃ j ∈ I, P.cell n j := by
  have hle : MeasurableSpace.generateFrom (Set.range (P.cell n)) ≤ P.cellUnionMS n :=
    MeasurableSpace.generateFrom_le (m := P.cellUnionMS n) fun t ht ↦ by
      obtain ⟨j, rfl⟩ := ht
      exact ⟨{j}, by simp⟩
  exact hle s (P.filtration_apply n ▸ hs)

end Basic

/-! ### Cell averaging operator -/

section CellAvg

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (P : GeneratingPartition μ)

/-- The level-`n` cell average of `g` at `x`:
`(μ.real (P.cellAt n x))⁻¹ • ∫ y in P.cellAt n x, g y ∂μ`. -/
def cellAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E) (n : ℕ) (x : X) : E :=
  (μ.real (P.cellAt n x))⁻¹ • ∫ y in P.cellAt n x, g y ∂μ

theorem cellAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E) (n : ℕ) (x : X) :
    P.cellAvg g n x = (μ.real (P.cellAt n x))⁻¹ • ∫ y in P.cellAt n x, g y ∂μ := by rfl

theorem cellAvg_eq_on_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E) {n j : ℕ} {x : X} (hx : x ∈ P.cell n j) :
    P.cellAvg g n x = (μ.real (P.cell n j))⁻¹ • ∫ y in P.cell n j, g y ∂μ := by
  simp only [cellAvg, P.cellAt_eq_of_mem hx]

theorem cellAvg_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} (h : f =ᵐ[μ] g) (n : ℕ) (x : X) :
    P.cellAvg f n x = P.cellAvg g n x := by
  simp only [cellAvg]
  congr 1
  exact setIntegral_congr_ae (P.measurableSet_cellAt n x) (h.mono fun _ hy _ ↦ hy)

theorem cellAvg_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {n : ℕ} {x : X}
    (hf : IntegrableOn f (P.cellAt n x) μ) (hg : IntegrableOn g (P.cellAt n x) μ) :
    P.cellAvg (fun y ↦ f y + g y) n x = P.cellAvg f n x + P.cellAvg g n x := by
  simp only [cellAvg, integral_add hf hg, smul_add]

theorem cellAvg_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {n : ℕ} {x : X}
    (hf : IntegrableOn f (P.cellAt n x) μ) (hg : IntegrableOn g (P.cellAt n x) μ) :
    P.cellAvg (fun y ↦ f y - g y) n x = P.cellAvg f n x - P.cellAvg g n x := by
  simp only [cellAvg, integral_sub hf hg, smul_sub]

theorem cellAvg_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (c : 𝕜) (g : X → E) (n : ℕ) (x : X) :
    P.cellAvg (fun y ↦ c • g y) n x = c • P.cellAvg g n x := by
  rw [cellAvg, cellAvg, integral_smul, smul_comm]

theorem re_cellAvg {𝕜 : Type*} [RCLike 𝕜] {g : X → 𝕜} {n : ℕ} {x : X}
    (hg : IntegrableOn g (P.cellAt n x) μ) :
    RCLike.re (P.cellAvg g n x) = P.cellAvg (fun y ↦ RCLike.re (g y)) n x := by
  simp only [cellAvg, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, smul_eq_mul]
  congr 1
  simpa using (RCLike.reCLM.integral_comp_comm hg).symm

theorem im_cellAvg {𝕜 : Type*} [RCLike 𝕜] {g : X → 𝕜} {n : ℕ} {x : X}
    (hg : IntegrableOn g (P.cellAt n x) μ) :
    RCLike.im (P.cellAvg g n x) = P.cellAvg (fun y ↦ RCLike.im (g y)) n x := by
  simp only [cellAvg, RCLike.real_smul_eq_coe_mul, RCLike.im_ofReal_mul, smul_eq_mul]
  congr 1
  simpa using (RCLike.imCLM.integral_comp_comm hg).symm

theorem norm_cellAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E) (n : ℕ) (x : X) :
    ‖P.cellAvg g n x‖ ≤ P.cellAvg (fun y ↦ ‖g y‖) n x := by
  simp only [cellAvg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.2 measureReal_nonneg)

theorem norm_cellAvg_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} {n : ℕ} {x : X} (hg : MemLp g 2 (μ.restrict (P.cellAt n x))) :
    ‖P.cellAvg g n x‖ ^ 2 ≤ P.cellAvg (fun y ↦ ‖g y‖ ^ 2) n x := by
  set A := P.cellAt n x
  have : IsFiniteMeasure (μ.restrict A) :=
    ⟨by simpa [Measure.restrict_apply_univ] using P.measure_cellAt_lt_top n x⟩
  have h1 : IntegrableOn (fun y ↦ ‖g y‖) A μ := (hg.integrable one_le_two).norm
  have h2 : IntegrableOn (fun y ↦ ‖g y‖ ^ 2) A μ := hg.norm.integrable_sq
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with ha0 | ha_pos
  · simp [cellAvg, A, ← ha0]
  · set a := μ.real A
    set I := ∫ y in A, ‖g y‖ ∂μ
    set c := a⁻¹ * I
    have hnn : 0 ≤ ∫ y in A, (‖g y‖ - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hint1 : IntegrableOn (fun y ↦ 2 * c * ‖g y‖) A μ := h1.const_mul (2 * c)
    have hintc : IntegrableOn (fun _ : X ↦ c ^ 2) A μ :=
      integrableOn_const (P.measure_cellAt_lt_top n x).ne
    have hcalc : ∫ y in A, (‖g y‖ - c) ^ 2 ∂μ =
        (∫ y in A, ‖g y‖ ^ 2 ∂μ) - (2 * c) * I + a * c ^ 2 := by
      have hexp : (fun y ↦ (‖g y‖ - c) ^ 2) =
          fun y ↦ (‖g y‖ ^ 2 - 2 * c * ‖g y‖) + c ^ 2 := by
        ext y; ring
      have hsub_int : IntegrableOn (fun y ↦ ‖g y‖ ^ 2 - 2 * c * ‖g y‖) A μ := h2.sub hint1
      rw [hexp, integral_add hsub_int hintc, integral_sub h2 hint1,
        integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [hcalc] at hnn
    have hI_eq : I = a * c := by simp only [c]; field_simp [ha_pos.ne']
    have hcs : c ^ 2 ≤ a⁻¹ * ∫ y in A, ‖g y‖ ^ 2 ∂μ := by
      have hsub : a * c ^ 2 ≤ ∫ y in A, ‖g y‖ ^ 2 ∂μ := by
        rw [hI_eq] at hnn; linarith
      calc c ^ 2 = a⁻¹ * (a * c ^ 2) := by field_simp [ha_pos.ne']
        _ ≤ a⁻¹ * ∫ y in A, ‖g y‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 ha_pos.le)
    have hle : ‖P.cellAvg g n x‖ ≤ c := by
      simpa [cellAvg, A, a, I, c, smul_eq_mul] using P.norm_cellAvg_le g n x
    have hle_sq : ‖P.cellAvg g n x‖ ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa [cellAvg, A, a, smul_eq_mul] using hle_sq.trans hcs

theorem stronglyMeasurable_cellAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E) (n : ℕ) : StronglyMeasurable[P.filtration n] (P.cellAvg g n) := by
  let c : ℕ → E := fun j ↦ (μ.real (P.cell n j))⁻¹ • ∫ y in P.cell n j, g y ∂μ
  have hpiece : ∀ x, P.cellAvg g n x = c (P.cellIdx n x) := fun _ ↦ rfl
  let step : ℕ → X → E := fun N x ↦
    ∑ j ∈ Finset.range N, (P.cell n j).indicator (fun _ ↦ c j) x
  have hcell_meas : ∀ j, MeasurableSet[P.filtration n] (P.cell n j) := fun j ↦ by
    rw [P.filtration_apply]
    exact MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
  have hstep_meas : ∀ N, StronglyMeasurable[P.filtration n] (step N) := fun N ↦
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_const.indicator (hcell_meas j)
  refine stronglyMeasurable_of_tendsto atTop hstep_meas (tendsto_pi_nhds.2 fun x ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := P.cellIdx n x + 1) fun N hN ↦ ?_
  rw [hpiece x]
  dsimp only [step]
  have hmem : P.cellIdx n x ∈ Finset.range N := Finset.mem_range.2 hN
  rw [Finset.sum_eq_single (P.cellIdx n x)]
  · exact Set.indicator_of_mem (P.mem_cellAt n x) _
  · intro j _ hj
    have hnot : x ∉ P.cell n j := mt P.cellIdx_eq_iff.2 (Ne.symm hj)
    simp [hnot]
  · intro hnot; exact (hnot hmem).elim

theorem cellAvg_indicator_cell_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M j n : ℕ} (hMn : M ≤ n) (c : E) {x : X} (hx : x ∉ P.nullUnion) :
    P.cellAvg ((P.cell M j).indicator fun _ ↦ c) n x =
      (P.cell M j).indicator (fun _ ↦ c) x := by
  have ha : 0 < μ.real (P.cellAt n x) := P.measureReal_cellAt_pos_of_notMem_nullUnion hx n
  rcases P.cell_subset_or_disjoint hMn j (P.cellIdx n x) with hsub | hdisj
  · have hxM : x ∈ P.cell M j := hsub (P.mem_cellAt n x)
    rw [Set.indicator_of_mem hxM, cellAvg]
    have hint : ∫ y in P.cellAt n x, (P.cell M j).indicator (fun _ ↦ c) y ∂μ =
        ∫ _ in P.cellAt n x, c ∂μ :=
      setIntegral_congr_fun (P.measurableSet_cellAt n x) fun y hy ↦
        Set.indicator_of_mem (hsub hy) _
    rw [hint, setIntegral_const, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · have hxM : x ∉ P.cell M j := Set.disjoint_left.1 hdisj (P.mem_cellAt n x)
    rw [Set.indicator_of_notMem hxM, cellAvg]
    have hint : ∫ y in P.cellAt n x, (P.cell M j).indicator (fun _ ↦ c) y ∂μ = 0 := by
      rw [setIntegral_eq_zero_of_forall_eq_zero]
      intro y hy
      exact Set.indicator_of_notMem (Set.disjoint_left.1 hdisj hy) _
    rw [hint, smul_zero]

end CellAvg

/-! ### Martingale differentiation theorem -/

section MartingaleDifferentiation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (P : GeneratingPartition μ)

/-- On each finite-measure root cell `P.cell 0 r`, `P.cellAvg g n` agrees a.e. with the conditional
expectation of `g` given `P.filtration n`. -/
theorem cellAvg_ae_eq_condExp_restrict {g : X → ℝ} {r : ℕ}
    (hg : IntegrableOn g (P.cell 0 r) μ) (n : ℕ) :
    P.cellAvg g n =ᵐ[μ.restrict (P.cell 0 r)] (μ.restrict (P.cell 0 r))[g | P.filtration n] := by
  set ν := μ.restrict (P.cell 0 r)
  have : IsFiniteMeasure ν :=
    ⟨by simpa [ν, Measure.restrict_apply_univ] using P.measure_cell_lt_top 0 r⟩
  have hcell_int : ∀ j, P.cell n j ⊆ P.cell 0 r →
      IntegrableOn (P.cellAvg g n) (P.cell n j) ν ∧
      ∫ x in P.cell n j, P.cellAvg g n x ∂ν = ∫ x in P.cell n j, g x ∂ν := by
    intro j hsub
    have hres : ν.restrict (P.cell n j) = μ.restrict (P.cell n j) := by
      rw [Measure.restrict_restrict (P.measurableSet_cell n j), inter_eq_left.2 hsub]
    have hcongr : Set.EqOn (P.cellAvg g n)
        (fun _ ↦ (μ.real (P.cell n j))⁻¹ * ∫ y in P.cell n j, g y ∂μ) (P.cell n j) :=
      fun x hx ↦ by simpa [smul_eq_mul] using P.cellAvg_eq_on_cell g hx
    have hint : IntegrableOn (P.cellAvg g n) (P.cell n j) ν := by
      rw [IntegrableOn, hres]
      exact (integrableOn_const (P.measure_cell_lt_top n j).ne).congr_fun
        hcongr.symm (P.measurableSet_cell n j)
    refine ⟨hint, ?_⟩
    rw [hres, setIntegral_congr_fun (P.measurableSet_cell n j) hcongr, setIntegral_const,
      smul_eq_mul]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := P.cell n j)) with h0 | hpos
    · have hμ0 : μ (P.cell n j) = 0 :=
        (measureReal_eq_zero_iff (P.measure_cell_lt_top n j).ne).1 h0.symm
      simp [← h0, Measure.restrict_eq_zero.2 hμ0]
    · field_simp [hpos.ne']
  have hcell_norm_int : ∀ j, P.cell n j ⊆ P.cell 0 r →
      ∫⁻ x in P.cell n j, ‖P.cellAvg g n x‖ₑ ∂ν ≤ ∫⁻ x in P.cell n j, ‖g x‖ₑ ∂ν := by
    intro j hsub
    have hres : ν.restrict (P.cell n j) = μ.restrict (P.cell n j) := by
      rw [Measure.restrict_restrict (P.measurableSet_cell n j), inter_eq_left.2 hsub]
    rw [hres]
    have hcongr : ∀ x ∈ P.cell n j, ‖P.cellAvg g n x‖ₑ =
        ENNReal.ofReal ((μ.real (P.cell n j))⁻¹ * ‖∫ y in P.cell n j, g y ∂μ‖) := by
      intro x hx
      rw [P.cellAvg_eq_on_cell g hx, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
    rw [setLIntegral_congr_fun (P.measurableSet_cell n j) hcongr, setLIntegral_const]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := P.cell n j)) with h0 | hpos
    · have hμ0 : μ (P.cell n j) = 0 :=
        (measureReal_eq_zero_iff (P.measure_cell_lt_top n j).ne).1 h0.symm
      simp [hμ0]
    · have hmul : ENNReal.ofReal ((μ.real (P.cell n j))⁻¹ * ‖∫ y in P.cell n j, g y ∂μ‖) *
          μ (P.cell n j) = ‖∫ y in P.cell n j, g y ∂μ‖ₑ := by
        rw [← ENNReal.ofReal_toReal (P.measure_cell_lt_top n j).ne, ← measureReal_def,
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hpos.le) (norm_nonneg _)),
          ← ofReal_norm]
        congr 1
        field_simp [hpos.ne']
      rw [hmul]
      exact eNorm_integral_le_lintegral_eNorm _
  have havg_int : Integrable (P.cellAvg g n) ν := by
    refine ⟨((P.stronglyMeasurable_cellAvg g n).mono (P.filtration.le n)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let J : Set ℕ := {j : ℕ | P.cell n j ⊆ P.cell 0 r}
    have hcover : P.cell 0 r = ⋃ j : J, P.cell n j.1 := by
      ext x
      simp only [mem_iUnion, Subtype.exists, mem_ofPred_eq, J]
      refine ⟨fun hx ↦ ⟨P.cellIdx n x, ?_, P.mem_cellAt n x⟩, fun ⟨_, hsub, hx⟩ ↦ hsub hx⟩
      rw [← P.cellAt_eq_of_mem hx]
      exact P.cellAt_anti (Nat.zero_le n) x
    have hdisj : Pairwise (Function.onFun Disjoint fun j : J ↦ P.cell n j.1) := fun a b hab ↦
      P.pairwise_disjoint n (Subtype.coe_ne_coe.2 hab)
    have hmeas : ∀ j : J, MeasurableSet (P.cell n j.1) := fun j ↦ P.measurableSet_cell n j.1
    calc ∫⁻ x, ‖P.cellAvg g n x‖ₑ ∂ν
        = ∫⁻ x in P.cell 0 r, ‖P.cellAvg g n x‖ₑ ∂ν := by
            rw [Measure.restrict_restrict (P.measurableSet_cell 0 r), inter_self]
      _ = ∑' j : J, ∫⁻ x in P.cell n j.1, ‖P.cellAvg g n x‖ₑ ∂ν := by
            rw [hcover, lintegral_iUnion hmeas hdisj]
      _ ≤ ∑' j : J, ∫⁻ x in P.cell n j.1, ‖g x‖ₑ ∂ν :=
            tsum_le_tsum fun j ↦ hcell_norm_int j.1 j.2
      _ = ∫⁻ x in P.cell 0 r, ‖g x‖ₑ ∂ν := by rw [← lintegral_iUnion hmeas hdisj, ← hcover]
      _ = ∫⁻ x, ‖g x‖ₑ ∂ν := by
            rw [Measure.restrict_restrict (P.measurableSet_cell 0 r), inter_self]
      _ < ⊤ := hg.2
  refine ae_eq_condExp_of_forall_setIntegral_eq (P.filtration.le n) hg
    (fun s _ _ ↦ havg_int.integrableOn) (fun s hs _ ↦ ?_)
    (P.stronglyMeasurable_cellAvg g n).aestronglyMeasurable
  obtain ⟨I, rfl⟩ := P.exists_eq_biUnion_of_measurableSet_filtration hs
  let J : Set ℕ := {j ∈ I | P.cell n j ⊆ P.cell 0 r}
  have hinter : (⋃ j ∈ I, P.cell n j) ∩ P.cell 0 r = ⋃ j : J, P.cell n j.1 := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, Subtype.exists, mem_ofPred_eq, exists_prop, J]
    constructor
    · rintro ⟨⟨j, hjI, hxj⟩, hxr⟩
      rcases P.cell_subset_or_disjoint (Nat.zero_le n) r j with hsub | hdisj
      · exact ⟨j, ⟨hjI, hsub⟩, hxj⟩
      · exact (Set.disjoint_left.1 hdisj hxj hxr).elim
    · rintro ⟨j, ⟨hjI, hsub⟩, hxj⟩
      exact ⟨⟨j, hjI, hxj⟩, hsub hxj⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun j : J ↦ P.cell n j.1) := fun a b hab ↦
    P.pairwise_disjoint n (Subtype.coe_ne_coe.2 hab)
  have hmeas : ∀ j : J, MeasurableSet (P.cell n j.1) := fun j ↦ P.measurableSet_cell n j.1
  have hres_s : ν.restrict (⋃ j ∈ I, P.cell n j) = ν.restrict (⋃ j : J, P.cell n j.1) := by
    have hU : MeasurableSet (⋃ j ∈ I, P.cell n j) :=
      MeasurableSet.biUnion (Set.to_countable I) fun j _ ↦ P.measurableSet_cell n j
    have hV : MeasurableSet (⋃ j : J, P.cell n j.1) := MeasurableSet.iUnion hmeas
    rw [Measure.restrict_restrict hU, Measure.restrict_restrict hV, hinter,
      inter_eq_left.2 (iUnion_subset fun j ↦ j.2.2)]
  calc ∫ x in ⋃ j ∈ I, P.cell n j, P.cellAvg g n x ∂ν
      = ∫ x in ⋃ j : J, P.cell n j.1, P.cellAvg g n x ∂ν := by rw [hres_s]
    _ = ∑' j : J, ∫ x in P.cell n j.1, P.cellAvg g n x ∂ν :=
          integral_iUnion hmeas hdisj havg_int.integrableOn
    _ = ∑' j : J, ∫ x in P.cell n j.1, g x ∂ν :=
          tsum_congr fun j ↦ (hcell_int j.1 j.2.2).2
    _ = ∫ x in ⋃ j : J, P.cell n j.1, g x ∂ν :=
          (integral_iUnion hmeas hdisj hg.integrableOn).symm
    _ = ∫ x in ⋃ j ∈ I, P.cell n j, g x ∂ν := by rw [hres_s]

/-- **Martingale cell differentiation (real-valued)**: if `g : X → ℝ` is integrable on every root
cell `P.cell 0 r`, then `P.cellAvg g n x → g x` for `μ`-almost every `x`. -/
theorem ae_tendsto_cellAvg_real {g : X → ℝ} (hg : ∀ r, IntegrableOn g (P.cell 0 r) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.cellAvg g n x) atTop (𝓝 (g x)) := by
  have hrestrict : ∀ r : ℕ,
      ∀ᵐ x ∂μ.restrict (P.cell 0 r), Tendsto (fun n ↦ P.cellAvg g n x) atTop (𝓝 (g x)) := by
    intro r
    set ν := μ.restrict (P.cell 0 r)
    have : IsFiniteMeasure ν :=
      ⟨by simpa [ν, Measure.restrict_apply_univ] using P.measure_cell_lt_top 0 r⟩
    set g' : X → ℝ := (hg r).aestronglyMeasurable.mk g
    have hg'_eq : g =ᵐ[ν] g' := (hg r).aestronglyMeasurable.ae_eq_mk
    have hg'_int : Integrable g' ν := (hg r).congr hg'_eq
    have hg'_meas : StronglyMeasurable[⨆ n, P.filtration n] g' := by
      rw [P.iSup_filtration]; exact (hg r).aestronglyMeasurable.stronglyMeasurable_mk
    have htend : ∀ᵐ x ∂ν, Tendsto (fun n ↦ (ν[g' | P.filtration n]) x) atTop (𝓝 (g' x)) :=
      hg'_int.tendsto_ae_condExp hg'_meas
    have hce : ∀ n, ∀ᵐ x ∂ν, P.cellAvg g n x = (ν[g' | P.filtration n]) x := fun n ↦
      (P.cellAvg_ae_eq_condExp_restrict (hg r) n).trans (condExp_congr_ae hg'_eq)
    rw [← ae_all_iff] at hce
    filter_upwards [htend, hce, hg'_eq] with x hxt hxce hxg
    rw [hxg]
    exact hxt.congr fun n ↦ (hxce n).symm
  rw [ae_iff]
  have hsub : {x | ¬Tendsto (fun n ↦ P.cellAvg g n x) atTop (𝓝 (g x))} ⊆
      ⋃ r : ℕ, {x | ¬Tendsto (fun n ↦ P.cellAvg g n x) atTop (𝓝 (g x))} ∩ P.cell 0 r := by
    intro x hx
    rw [mem_iUnion]
    refine ⟨P.cellIdx 0 x, hx, P.mem_cellAt 0 x⟩
  refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
  have hr := hrestrict r
  rw [ae_iff, Measure.restrict_apply' (P.measurableSet_cell 0 r)] at hr
  exact hr

/-- **Martingale cell differentiation (`RCLike`-valued)**: if `g : X → 𝕜` is integrable on every
root cell `P.cell 0 r`, then `P.cellAvg g n x → g x` for `μ`-almost every `x`. -/
theorem ae_tendsto_cellAvg {𝕜 : Type*} [RCLike 𝕜] {g : X → 𝕜}
    (hg : ∀ r, IntegrableOn g (P.cell 0 r) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.cellAvg g n x) atTop (𝓝 (g x)) := by
  have hre : ∀ r, IntegrableOn (fun y ↦ RCLike.re (g y)) (P.cell 0 r) μ := fun r ↦
    (RCLike.reCLM (K := 𝕜)).integrable_comp (hg r)
  have him : ∀ r, IntegrableOn (fun y ↦ RCLike.im (g y)) (P.cell 0 r) μ := fun r ↦
    (RCLike.imCLM (K := 𝕜)).integrable_comp (hg r)
  filter_upwards [P.ae_tendsto_cellAvg_real hre, P.ae_tendsto_cellAvg_real him] with x hxre hxim
  have hcell_int : ∀ n, IntegrableOn g (P.cellAt n x) μ := fun n ↦
    (hg (P.cellIdx 0 x)).mono_set (P.cellAt_anti (Nat.zero_le n) x)
  have hre' : Tendsto (fun n ↦ ((RCLike.re (P.cellAvg g n x) : ℝ) : 𝕜)) atTop
      (𝓝 ((RCLike.re (g x) : ℝ) : 𝕜)) :=
    (RCLike.continuous_ofReal.tendsto _).comp
      (hxre.congr fun n ↦ (P.re_cellAvg (hcell_int n)).symm)
  have him' : Tendsto
      (fun n ↦ ((RCLike.im (P.cellAvg g n x) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) atTop
      (𝓝 (((RCLike.im (g x) : ℝ) : 𝕜) * (RCLike.I : 𝕜))) :=
    ((RCLike.continuous_ofReal.tendsto _).comp
      (hxim.congr fun n ↦ (P.im_cellAvg (hcell_int n)).symm)).mul_const (RCLike.I : 𝕜)
  have hcomb := hre'.add him'
  rw [RCLike.re_add_im] at hcomb
  exact hcomb.congr fun n ↦ RCLike.re_add_im (P.cellAvg g n x)

/-- Every `Lp 𝕜 2 μ` function is differentiated almost everywhere by `P.cellAvg`. -/
theorem ae_tendsto_cellAvg_of_memLp {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ P.cellAvg f n x) atTop (𝓝 (f x)) :=
  P.ae_tendsto_cellAvg fun r ↦ by
    have : IsFiniteMeasure (μ.restrict (P.cell 0 r)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using P.measure_cell_lt_top 0 r⟩
    exact ((Lp.memLp f).restrict (P.cell 0 r)).integrable one_le_two

end MartingaleDifferentiation

/-! ### Topological shrinking and canonical partition on second-countable Borel spaces -/

section SecondCountable

variable {X : Type*}

/-- A generating partition shrinks to points if every open neighborhood of `x` eventually contains
the level-`n` cell around `x`. -/
def ShrinksToPoints [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    (P : GeneratingPartition μ) : Prop :=
  ∀ x W, IsOpen W → x ∈ W → ∃ N, ∀ n ≥ N, P.cellAt n x ⊆ W

theorem shrinksToPoints_iff [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {P : GeneratingPartition μ} :
    P.ShrinksToPoints ↔ ∀ x W, IsOpen W → x ∈ W → ∃ N, ∀ n ≥ N, P.cellAt n x ⊆ W :=
  Iff.rfl

theorem ShrinksToPoints.eventually_subset [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {P : GeneratingPartition μ} (hP : P.ShrinksToPoints) {x : X} {W : Set X}
    (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ N, ∀ n ≥ N, P.cellAt n x ⊆ W :=
  hP x W hW hxW

private def bitCode (U : ℕ → Set X) (x : X) : ℕ → ℕ
  | 0 => 0
  | n + 1 => by
    classical
    exact bitCode U x n + if x ∈ U n then 2 ^ n else 0

private theorem bitCode_lt (U : ℕ → Set X) (x : X) (n : ℕ) : bitCode U x n < 2 ^ n := by
  induction n with
  | zero => simp [bitCode]
  | succ n ih =>
    classical
    change bitCode U x n + (if x ∈ U n then 2 ^ n else 0) < 2 ^ (n + 1)
    split_ifs <;> omega

private theorem testBit_bitCode_iff (U : ℕ → Set X) (x : X) {n k : ℕ} (hk : k < n) :
    (bitCode U x n).testBit k = true ↔ x ∈ U k := by
  induction n with
  | zero => omega
  | succ n ih =>
    classical
    change (bitCode U x n + if x ∈ U n then 2 ^ n else 0).testBit k = true ↔ x ∈ U k
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have h2dvd : 2 ∣ 2 ^ (n - k) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hlt)
        rw [hd, pow_succ]; exact dvd_mul_left 2 _
      split_ifs with hmem
      · obtain ⟨q, hq⟩ := h2dvd
        rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, hpow,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), hq, Nat.add_mul_mod_self_left,
          ← Nat.and_one_is_mod, Nat.and_comm, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
        exact ih hlt
      · rw [add_zero]; exact ih hlt
    · have hdiv0 : bitCode U x k / 2 ^ k = 0 := Nat.div_eq_of_lt (bitCode_lt U x k)
      split_ifs with hmem
      · simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.add_div_right _ (Nat.two_pow_pos k), hdiv0, hmem]
      · simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0, hmem]

private def scCell (S U : ℕ → Set X) (n j : ℕ) : Set X :=
  if (Nat.unpair j).2 < 2 ^ n then
    S (Nat.unpair j).1 ∩
      ⋂ k : Fin n, if Nat.testBit (Nat.unpair j).2 k.1 then U k.1 else (U k.1)ᶜ
  else
    ∅

private theorem scCell_subset_S (S U : ℕ → Set X) (n j : ℕ) :
    scCell S U n j ⊆ S (Nat.unpair j).1 := by
  unfold scCell; split_ifs
  · exact inter_subset_left
  · exact empty_subset _

private theorem scCell_pairwise_disjoint {S U : ℕ → Set X}
    (hS : Pairwise (Function.onFun Disjoint S)) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (scCell S U n)) := by
  intro j₁ j₂ hne
  refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
  unfold scCell at hx₁ hx₂
  split_ifs at hx₁ hx₂ with h₁ h₂
  · rcases hx₁ with ⟨hS₁, hU₁⟩
    rcases hx₂ with ⟨hS₂, hU₂⟩
    have hr : (Nat.unpair j₁).1 = (Nat.unpair j₂).1 := by
      by_contra hne_r
      exact Set.disjoint_left.1 (hS hne_r) hS₁ hS₂
    have hm : (Nat.unpair j₁).2 = (Nat.unpair j₂).2 := by
      refine Nat.eq_of_testBit_eq fun k ↦ ?_
      by_cases hkn : k < n
      · have hk₁ := mem_iInter.1 hU₁ ⟨k, hkn⟩
        have hk₂ := mem_iInter.1 hU₂ ⟨k, hkn⟩
        cases hb₁ : Nat.testBit (Nat.unpair j₁).2 k <;>
          cases hb₂ : Nat.testBit (Nat.unpair j₂).2 k
        · rfl
        · rw [hb₁, ite_eq_right Bool.false_ne_true] at hk₁
          rw [hb₂, ite_eq_left rfl] at hk₂
          exact (hk₁ hk₂).elim
        · rw [hb₁, ite_eq_left rfl] at hk₁
          rw [hb₂, ite_eq_right Bool.false_ne_true] at hk₂
          exact (hk₂ hk₁).elim
        · rfl
      · have hpow_le : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hkn)
        rw [Nat.testBit_lt_two_pow (h₁.trans_le hpow_le),
          Nat.testBit_lt_two_pow (h₂.trans_le hpow_le)]
    have hunp : Nat.unpair j₁ = Nat.unpair j₂ := Prod.ext hr hm
    rw [← Nat.pair_unpair j₁, ← Nat.pair_unpair j₂, hunp]
  · exact hx₂.elim
  · exact hx₁.elim
  · exact hx₁.elim

private theorem scCell_iUnion {S U : ℕ → Set X} (hS : (⋃ r, S r) = Set.univ) (n : ℕ) :
    (⋃ j, scCell S U n j) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨r, hxr⟩ := mem_iUnion.1 (hS ▸ mem_univ x)
  refine ⟨Nat.pair r (bitCode U x n), ?_⟩
  unfold scCell
  rw [Nat.unpair_pair, ite_eq_left (bitCode_lt U x n)]
  refine ⟨hxr, mem_iInter.2 fun k ↦ ?_⟩
  cases hb : (bitCode U x n).testBit k.1
  · rw [ite_eq_right Bool.false_ne_true]
    intro hmem
    have htrue := (testBit_bitCode_iff U x k.2).2 hmem
    rw [hb] at htrue
    exact Bool.false_ne_true htrue
  · rw [ite_eq_left rfl]
    exact (testBit_bitCode_iff U x k.2).1 hb

private theorem scCell_refines (S U : ℕ → Set X) (n j : ℕ) :
    ∃ i, scCell S U (n + 1) j ⊆ scCell S U n i := by
  by_cases hlt : (Nat.unpair j).2 < 2 ^ (n + 1)
  · refine ⟨Nat.pair (Nat.unpair j).1 ((Nat.unpair j).2 % 2 ^ n), fun x hx ↦ ?_⟩
    unfold scCell at hx ⊢
    rw [ite_eq_left hlt] at hx
    rw [Nat.unpair_pair, ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos n))]
    refine ⟨hx.1, mem_iInter.2 fun k ↦ ?_⟩
    have hbit : ((Nat.unpair j).2 % 2 ^ n).testBit k.1 = (Nat.unpair j).2.testBit k.1 := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true k.2, Bool.true_and]
    rw [hbit]
    exact mem_iInter.1 hx.2 ⟨k.1, Nat.lt_succ_of_lt k.2⟩
  · refine ⟨0, fun x hx ↦ ?_⟩
    unfold scCell at hx
    rw [ite_eq_right hlt] at hx
    exact hx.elim

/-- Canonical generating partition on a second-countable Borel space equipped with a σ-finite
measure `μ`, built from a countable topological basis and `disjointed (spanningSets μ)`. -/
def ofSecondCountable [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [SigmaFinite μ] : GeneratingPartition μ := by
  let hb := TopologicalSpace.exists_countable_basis X
  let b' : Set (Set X) := insert Set.univ hb.choose
  have hb'_count : b'.Countable := hb.choose_spec.1.insert Set.univ
  have hb'_ne : b'.Nonempty := ⟨Set.univ, mem_insert _ _⟩
  let hU := hb'_count.exists_eq_range hb'_ne
  let U : ℕ → Set X := hU.choose
  have hU_range : Set.range U = b' := hU.choose_spec.symm
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ by
    have hmem : U k ∈ b' := hU_range ▸ mem_range_self k
    rcases mem_insert_iff.1 hmem with heq | hmem'
    · rw [heq]; exact isOpen_univ
    · exact hb.choose_spec.2.2.isOpen hmem'
  have hU_basis : TopologicalSpace.IsTopologicalBasis (Set.range U) := by
    rw [hU_range]
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun t ht ↦ by
        rcases mem_insert_iff.1 ht with rfl | ht'
        · exact isOpen_univ
        · exact hb.choose_spec.2.2.isOpen ht')
      fun a s has hs ↦ ?_
    obtain ⟨t, ht, hat, hts⟩ := hb.choose_spec.2.2.exists_subset_of_mem_open has hs
    exact ⟨t, mem_insert_of_mem _ ht, hat, hts⟩
  let S : ℕ → Set X := disjointed (spanningSets μ)
  have hS_meas : ∀ r, MeasurableSet (S r) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hS_lt : ∀ r, μ (S r) < ⊤ := fun r ↦
    (measure_mono (disjointed_subset _ r)).trans_lt (measure_spanningSets_lt_top μ r)
  have hS_union : (⋃ r, S r) = Set.univ := by rw [iUnion_disjointed, iUnion_spanningSets]
  refine
    { cell := scCell S U
      measurableSet_cell := fun n j ↦ by
        unfold scCell
        split_ifs
        · exact (hS_meas _).inter (MeasurableSet.iInter fun k ↦ by
            split_ifs
            · exact (hU_open k.1).measurableSet
            · exact (hU_open k.1).measurableSet.compl)
        · exact MeasurableSet.empty
      measure_cell_lt_top := fun n j ↦
        (measure_mono (scCell_subset_S S U n j)).trans_lt (hS_lt _)
      pairwise_disjoint := scCell_pairwise_disjoint (disjoint_disjointed _)
      iUnion_cell := scCell_iUnion hS_union
      refines := scCell_refines S U
      iSup_sigma_eq := ?_ }
  refine le_antisymm
    (iSup_le fun n ↦ MeasurableSpace.generateFrom_le fun s ⟨j, hj⟩ ↦ hj ▸ by
      unfold scCell
      split_ifs
      · exact (hS_meas _).inter (MeasurableSet.iInter fun k ↦ by
          split_ifs
          · exact (hU_open k.1).measurableSet
          · exact (hU_open k.1).measurableSet.compl)
      · exact MeasurableSet.empty) ?_
  rw [BorelSpace.measurable_eq (α := X), borel]
  refine MeasurableSpace.generateFrom_le fun W hW ↦ ?_
  have hW_eq : W = ⋃ k ∈ {k : ℕ | U k ⊆ W}, U k := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hsub, hx⟩ ↦ hsub hx⟩
    obtain ⟨t, ⟨k, rfl⟩, hxk, hsub⟩ := hU_basis.exists_subset_of_mem_open hx hW
    exact ⟨k, hsub, hxk⟩
  rw [hW_eq]
  refine MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ ?_
  have hUk_eq : U k =
      ⋃ j ∈ {j : ℕ | (Nat.unpair j).2 < 2 ^ (k + 1) ∧ Nat.testBit (Nat.unpair j).2 k = true},
        scCell S U (k + 1) j := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hxk
      obtain ⟨j, hxj⟩ := mem_iUnion.1 (scCell_iUnion hS_union (k + 1) ▸ mem_univ x)
      unfold scCell at hxj
      split_ifs at hxj with hlt
      · refine ⟨j, ⟨hlt, ?_⟩, ?_⟩
        · have hmem := mem_iInter.1 hxj.2 ⟨k, Nat.lt_succ_self k⟩
          cases hb : Nat.testBit (Nat.unpair j).2 k
          · rw [hb, ite_eq_right Bool.false_ne_true] at hmem; exact (hmem hxk).elim
          · rfl
        · unfold scCell; rw [ite_eq_left hlt]; exact hxj
      · exact hxj.elim
    · rintro ⟨j, ⟨hlt, hbit⟩, hxj⟩
      unfold scCell at hxj
      rw [ite_eq_left hlt] at hxj
      have hmem := mem_iInter.1 hxj.2 ⟨k, Nat.lt_succ_self k⟩
      rw [hbit, ite_eq_left rfl] at hmem
      exact hmem
  rw [hUk_eq]
  refine (le_iSup (fun n ↦ MeasurableSpace.generateFrom (Set.range (scCell S U n))) (k + 1)) _ ?_
  exact MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦
    MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩

/-- The canonical second-countable generating partition shrinks to points. -/
theorem shrinksToPoints_ofSecondCountable [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ] :
    (ofSecondCountable μ).ShrinksToPoints := by
  intro x W hW hxW
  let hb := TopologicalSpace.exists_countable_basis X
  let b' : Set (Set X) := insert Set.univ hb.choose
  have hb'_count : b'.Countable := hb.choose_spec.1.insert Set.univ
  have hb'_ne : b'.Nonempty := ⟨Set.univ, mem_insert _ _⟩
  let hU := hb'_count.exists_eq_range hb'_ne
  let U : ℕ → Set X := hU.choose
  have hU_range : Set.range U = b' := hU.choose_spec.symm
  obtain ⟨t, ht, hxt, htW⟩ := hb.choose_spec.2.2.exists_subset_of_mem_open hxW hW
  have ht_mem : t ∈ Set.range U := hU_range ▸ mem_insert_of_mem _ ht
  obtain ⟨k, hk⟩ := ht_mem
  refine ⟨k + 1, fun n hn y hy ↦ htW ?_⟩
  rw [← hk]
  have hxcell : x ∈ (ofSecondCountable μ).cellAt n x := (ofSecondCountable μ).mem_cellAt n x
  change x ∈ scCell (disjointed (spanningSets μ)) U n ((ofSecondCountable μ).cellIdx n x) at hxcell
  change y ∈ scCell (disjointed (spanningSets μ)) U n ((ofSecondCountable μ).cellIdx n x) at hy
  unfold scCell at hxcell hy
  split_ifs at hxcell hy with hlt
  · have hkn : k < n := Nat.lt_of_succ_le hn
    have hmemx := mem_iInter.1 hxcell.2 ⟨k, hkn⟩
    have hmemy := mem_iInter.1 hy.2 ⟨k, hkn⟩
    have hxk : x ∈ U k := hk ▸ hxt
    cases hbit : Nat.testBit (Nat.unpair ((ofSecondCountable μ).cellIdx n x)).2 k
    · rw [hbit, ite_eq_right Bool.false_ne_true] at hmemx
      exact (hmemx hxk).elim
    · rw [hbit, ite_eq_left rfl] at hmemy
      exact hmemy
  · exact hy.elim

end SecondCountable

/-! ### Cell-indicator density and step-kernel approximation in `L²(μ ⊗ μ)` -/

section StepKernelDensity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The `Lp 𝕜 2 μ` indicator of the cell `P.cell M j`. -/
def indicatorCellLp (P : GeneratingPartition μ) (𝕜 : Type*) [RCLike 𝕜] (M j : ℕ) : Lp 𝕜 2 μ :=
  indicatorConstLp 2 (P.measurableSet_cell M j) (P.measure_cell_lt_top M j).ne (1 : 𝕜)

theorem indicatorCellLp_coeFn_ae (P : GeneratingPartition μ) (𝕜 : Type*) [RCLike 𝕜] (M j : ℕ) :
    P.indicatorCellLp 𝕜 M j =ᵐ[μ] (P.cell M j).indicator fun _ ↦ (1 : 𝕜) :=
  indicatorConstLp_coeFn

variable {𝕜 : Type*} [RCLike 𝕜]

theorem inner_indicatorCellLp (P : GeneratingPartition μ) (M j : ℕ) (f : Lp 𝕜 2 μ) :
    ⟪P.indicatorCellLp 𝕜 M j, f⟫_𝕜 = ∫ y in P.cell M j, f y ∂μ := by
  rw [L2.inner_def]
  have h1 : (fun y ↦ ⟪(P.indicatorCellLp 𝕜 M j) y, f y⟫_𝕜) =ᵐ[μ]
      (P.cell M j).indicator fun y ↦ f y := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := P.measurableSet_cell M j)
      (hμs := (P.measure_cell_lt_top M j).ne) (c := (1 : 𝕜))] with y hy
    simp only [indicatorCellLp]
    rw [hy]
    by_cases hmem : y ∈ P.cell M j
    · simp [hmem, RCLike.inner_apply]
    · simp [hmem]
  rw [integral_congr_ae h1, integral_indicator (P.measurableSet_cell M j)]

/-- The span of all cell indicators has trivial orthogonal complement in `Lp 𝕜 2 μ`. -/
theorem orthogonal_span_indicatorCellLp_eq_bot (P : GeneratingPartition μ) :
    (Submodule.span 𝕜 (Set.range fun p : ℕ × ℕ ↦ P.indicatorCellLp 𝕜 p.1 p.2))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  rw [Submodule.mem_orthogonal] at hf
  have havg0 : ∀ n x, P.cellAvg f n x = 0 := fun n x ↦ by
    have h0 : ⟪P.indicatorCellLp 𝕜 n (P.cellIdx n x), f⟫_𝕜 = 0 :=
      hf _ (Submodule.subset_span ⟨(n, P.cellIdx n x), rfl⟩)
    rw [P.inner_indicatorCellLp] at h0
    simp only [cellAvg, cellAt, h0, smul_zero]
  refine Lp.ext ?_
  filter_upwards [P.ae_tendsto_cellAvg_of_memLp f, Lp.coeFn_zero 𝕜 2 μ] with x hxt hz
  rw [hz, Pi.zero_apply]
  have hconst : Tendsto (fun n ↦ P.cellAvg f n x) atTop (𝓝 (0 : 𝕜)) := by
    simpa only [havg0] using tendsto_const_nhds
  exact tendsto_nhds_unique hxt hconst

/-- **Step-kernel density in `L²(μ ⊗ μ)`**: every kernel `K ∈ Lp 𝕜 2 (μ.prod μ)` can be
approximated arbitrarily closely in `L²(μ ⊗ μ)` by a finite sum of elementary products
`Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t)`. -/
theorem exists_stepKernel_approx [SigmaFinite μ] (P : GeneratingPartition μ)
    (K : Lp 𝕜 2 (μ.prod μ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (M j : ℕ → ℕ) (ψ : ℕ → Lp 𝕜 2 μ),
      ‖K - ∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t)‖ < ε := by
  classical
  let gen : Set (Lp 𝕜 2 (μ.prod μ)) :=
    {V | ∃ (M j : ℕ) (ψ : Lp 𝕜 2 μ), V = Lp.prodMul (P.indicatorCellLp 𝕜 M j) ψ}
  let W : Submodule 𝕜 (Lp 𝕜 2 (μ.prod μ)) := Submodule.span 𝕜 gen
  have hW_orth : Wᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun G hG ↦ ?_
    rw [Submodule.mem_orthogonal] at hG
    have hTG : hilbertSchmidtIntegralCLM G = 0 := by
      refine ContinuousLinearMap.ext fun ψ ↦ ?_
      have hperp : hilbertSchmidtIntegralCLM G ψ ∈
          (Submodule.span 𝕜 (Set.range fun p : ℕ × ℕ ↦ P.indicatorCellLp 𝕜 p.1 p.2))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
          rw [inner_add_left, h₁, h₂, add_zero]) (fun c _ _ h₁ ↦ by
          rw [inner_smul_left, h₁, mul_zero]) hu
        rintro _ ⟨⟨M, j⟩, rfl⟩
        have hzero : ⟪Lp.prodMul (P.indicatorCellLp 𝕜 M j) (star ψ), G⟫_𝕜 = 0 :=
          hG _ (Submodule.subset_span ⟨M, j, star ψ, rfl⟩)
        have hpair : ⟪P.indicatorCellLp 𝕜 M j, hilbertSchmidtIntegralCLM G ψ⟫_𝕜 =
            ⟪Lp.prodMul (P.indicatorCellLp 𝕜 M j) (star ψ), G⟫_𝕜 := by
          rw [inner_hilbertSchmidtIntegralCLM_right, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_prodMul (P.indicatorCellLp 𝕜 M j) (star ψ),
            Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star ψ)] with p hp hstar
          dsimp only [Function.comp_apply] at hstar
          rw [hp, hstar, Pi.star_apply, RCLike.star_def, RCLike.inner_apply, map_mul,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [hpair, hzero]
      rw [P.orthogonal_span_indicatorCellLp_eq_bot] at hperp
      simpa using hperp
    exact PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective (by simpa using hTG)
  have hcl_orth : W.topologicalClosureᗮ = ⊥ :=
    le_bot_iff.1 ((Submodule.orthogonal_le W.le_topologicalClosure).trans hW_orth.le)
  have hdense : W.topologicalClosure = ⊤ := by
    rw [← W.topologicalClosure.orthogonal_orthogonal, hcl_orth, Submodule.bot_orthogonal_eq_top]
  have hK_mem : K ∈ closure (W : Set (Lp 𝕜 2 (μ.prod μ))) := by
    change K ∈ W.topologicalClosure
    rw [hdense]; trivial
  obtain ⟨V, hVW, hdist⟩ := Metric.mem_closure_iff.1 hK_mem ε hε
  have hrepr : ∀ v ∈ W, ∃ (s : Finset ℕ) (M j : ℕ → ℕ) (ψ : ℕ → Lp 𝕜 2 μ),
      v = ∑ t ∈ s, Lp.prodMul (P.indicatorCellLp 𝕜 (M t) (j t)) (ψ t) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨M, j, ψ, rfl⟩
      exact ⟨{0}, fun _ ↦ M, fun _ ↦ j, fun _ ↦ ψ, by simp⟩
    · exact ⟨∅, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, by simp⟩
    · rintro x y _ _ ⟨s₁, M₁, j₁, ψ₁, rfl⟩ ⟨s₂, M₂, j₂, ψ₂, rfl⟩
      let off : ℕ := (s₁.sup id) + 1
      let s₂' : Finset ℕ := s₂.map ⟨fun t ↦ t + off, add_left_injective off⟩
      have hdisj : Disjoint s₁ s₂' := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 ha₂
        have hle : b + off ≤ s₁.sup id := Finset.le_sup (f := id) ha₁
        omega
      refine ⟨s₁ ∪ s₂',
        fun t ↦ if t ∈ s₁ then M₁ t else M₂ (t - off),
        fun t ↦ if t ∈ s₁ then j₁ t else j₂ (t - off),
        fun t ↦ if t ∈ s₁ then ψ₁ t else ψ₂ (t - off), ?_⟩
      rw [Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ by simp [ht]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hnot : t + off ∉ s₁ := fun hmem ↦
          Finset.disjoint_left.1 hdisj hmem (Finset.mem_map.2 ⟨t, ht, rfl⟩)
        simp [hnot]
    · rintro c x _ ⟨s, M, j, ψ, rfl⟩
      refine ⟨s, M, j, fun t ↦ c • ψ t, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ (Lp.prodMul_smul_right c _ _).symm
  obtain ⟨s, M, j, ψ, rfl⟩ := hrepr V hVW
  exact ⟨s, M, j, ψ, by simpa [dist_eq_norm] using hdist⟩

end StepKernelDensity

end GeneratingPartition

end MeasureTheory
