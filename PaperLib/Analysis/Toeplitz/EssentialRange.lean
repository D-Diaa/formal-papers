module

public import PaperLib.Analysis.Toeplitz.BlockDistribution

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Spectral Clustering, Essential Range, and Spectral Attraction

This module develops the asymptotic spectral localization theory for complex matrix sequences and
matrix-valued symbols:
* strong and weak eigenvalue clustering at subsets of `ℂ`,
* the essential range of complex-valued and matrix-valued measurable functions,
* the Golinskii--Serra-Capizzano weak-clustering theorem at the essential range of a measurable
  matrix-valued symbol, and
* strong spectral attraction with infinite order at every point of the essential range.

All proofs use standard Lean axioms.

## Main declarations

* `Matrix.eigenvalueCountIn`, `Matrix.IsStronglyClustered`, `Matrix.IsWeaklyClustered`,
  `Matrix.IsStronglyClustered.isWeaklyClustered`: eigenvalue counting and strong/weak clustering
  at a set `S : Set ℂ`.
* `MeasureTheory.complexEssentialRange`, `MeasureTheory.isClosed_complexEssentialRange`,
  `MeasureTheory.ae_mem_complexEssentialRange`,
  `MeasureTheory.complexEssentialRange_eq_closure_image`,
  `MeasureTheory.complexEssentialRange_symmPiBox_eq_closure_image`: essential range of a
  complex-valued function.
* `MeasureTheory.matrixEssentialRange`, `MeasureTheory.isClosed_matrixEssentialRange`,
  `MeasureTheory.ae_mem_matrixEssentialRange`,
  `MeasureTheory.matrixEssentialRange_eq_iUnion_eigenvalues₀`,
  `MeasureTheory.matrixEssentialRange_eq_iUnion_closure_image`,
  `MeasureTheory.matrixEssentialRange_symmPiBox_eq_iUnion_closure_image`: essential range of a
  matrix-valued symbol.
* `Matrix.continuous_sum_charpoly_roots_map`: continuity of `A ↦ (A.charpoly.roots.map φ).sum` for
  any continuous function `φ` on `ℂ`.
* `Matrix.HasMatrixSymbolEigenvalueDist.isWeaklyClustered_matrixEssentialRange`: weak clustering
  of `{A_n}_n` at the essential range of a measurable symbol `f` whenever `{A_n}_n ~_λ f`.
* `Matrix.sortedEigenvalueDist`, `Matrix.StronglyAttracts`,
  `Matrix.stronglyAttracts_iff_eventually_card_ball`, and
  `Matrix.HasMatrixSymbolEigenvalueDist.stronglyAttracts_of_mem_matrixEssentialRange`: strong
  spectral attraction with infinite order at every point of the essential range.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators ENNReal Matrix

/-! ### 1. Strong and Weak Clustering of Matrix Sequences -/

namespace Matrix

section Clustering

/-- Number of eigenvalues of `A` (counted with algebraic multiplicity) lying in `S : Set ℂ`. -/
def eigenvalueCountIn {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (S : Set ℂ) : ℕ :=
  (@Multiset.filter ℂ (fun z : ℂ ↦ z ∈ S) (Classical.decPred _) A.charpoly.roots).card

/-- Definitional characterization of `Matrix.eigenvalueCountIn`. -/
theorem eigenvalueCountIn_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (S : Set ℂ) :
    eigenvalueCountIn A S =
      (@Multiset.filter ℂ (fun z : ℂ ↦ z ∈ S) (Classical.decPred _) A.charpoly.roots).card := by
  rfl

/-- `Matrix.eigenvalueCountIn` is monotone in the target set `S`. -/
theorem eigenvalueCountIn_mono {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {S₁ S₂ : Set ℂ}
    (hsub : S₁ ⊆ S₂) : eigenvalueCountIn A S₁ ≤ eigenvalueCountIn A S₂ := by
  classical
  rw [eigenvalueCountIn_def, eigenvalueCountIn_def]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun z ↦ ?_)
  simp only [Multiset.count_filter]
  by_cases h1 : z ∈ S₁
  · simp [h1, hsub h1]
  · by_cases h2 : z ∈ S₂ <;> simp [h1, h2]

/-- A matrix-sequence `A` is **strongly clustered** at `S ⊆ ℂ` along filter `l` if, for every
`ε > 0`, the number of eigenvalues of `A i` (counted with algebraic multiplicity) outside the
`ε`-thickening `Metric.thickening ε S` is eventually bounded by a constant independent of `i`. -/
def IsStronglyClustered {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (S : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ i in l,
    eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ ≤ C

/-- Definitional characterization of `Matrix.IsStronglyClustered`. -/
theorem isStronglyClustered_def {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (S : Set ℂ) :
    IsStronglyClustered l d A S ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ i in l,
        eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ ≤ C := by
  rfl

/-- A matrix-sequence `A` is **weakly clustered** at `S ⊆ ℂ` along filter `l` if, for every
`ε > 0`, the fraction of eigenvalues of `A i` outside `Metric.thickening ε S` tends to `0`. -/
def IsWeaklyClustered {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (S : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ (eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ : ℝ) / (d i : ℝ))
      l (𝓝 0)

/-- Definitional characterization of `Matrix.IsWeaklyClustered`. -/
theorem isWeaklyClustered_def {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (S : Set ℂ) :
    IsWeaklyClustered l d A S ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ (eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ : ℝ) / (d i : ℝ))
          l (𝓝 0) := by
  rfl

/-- Strong clustering is monotone in the target set `S`. -/
theorem IsStronglyClustered.mono {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {S₁ S₂ : Set ℂ}
    (h : IsStronglyClustered l d A S₁) (hsub : S₁ ⊆ S₂) :
    IsStronglyClustered l d A S₂ := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, hC.mono fun i hi ↦ ?_⟩
  exact (eigenvalueCountIn_mono (A i)
    (Set.compl_subset_compl.mpr (Metric.thickening_subset_of_subset ε hsub))).trans hi

/-- Weak clustering is monotone in the target set `S`. -/
theorem IsWeaklyClustered.mono {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {S₁ S₂ : Set ℂ}
    (h : IsWeaklyClustered l d A S₁) (hsub : S₁ ⊆ S₂) :
    IsWeaklyClustered l d A S₂ := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Filter.Eventually.of_forall fun i ↦ by positivity) (Filter.Eventually.of_forall fun i ↦ ?_)
  gcongr
  exact eigenvalueCountIn_mono (A i)
    (Set.compl_subset_compl.mpr (Metric.thickening_subset_of_subset ε hsub))

/-- Whenever the matrix sizes diverge (`d i → ∞`), strong clustering implies weak clustering. -/
theorem IsStronglyClustered.isWeaklyClustered {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {S : Set ℂ}
    (hd : Tendsto d l atTop) (h : IsStronglyClustered l d A S) :
    IsWeaklyClustered l d A S := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  have hlim : Tendsto (fun i ↦ (C : ℝ) / (d i : ℝ)) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (C : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hC] with i hi
  gcongr

end Clustering

end Matrix

/-! ### 2. Essential Range of Complex-Valued and Matrix-Valued Functions -/

namespace MeasureTheory

section EssentialRange

/-- The **essential range** of a function `f : X → ℂ` with respect to a measure `μ`:
`{z : ℂ | ∀ ε > 0, μ {x | ‖f x - z‖ < ε} ≠ 0}`. -/
def complexEssentialRange {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : Set ℂ :=
  {z : ℂ | ∀ ε : ℝ, 0 < ε → μ {x : X | ‖f x - z‖ < ε} ≠ 0}

/-- Definitional characterization of `MeasureTheory.complexEssentialRange`. -/
theorem complexEssentialRange_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    complexEssentialRange μ f = {z : ℂ | ∀ ε : ℝ, 0 < ε → μ {x : X | ‖f x - z‖ < ε} ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_complexEssentialRange_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (z : ℂ) :
    z ∈ complexEssentialRange μ f ↔ ∀ ε : ℝ, 0 < ε → μ {x : X | ‖f x - z‖ < ε} ≠ 0 := by
  rfl

/-- Ball-preimage characterization of membership in `MeasureTheory.complexEssentialRange`. -/
theorem mem_complexEssentialRange_iff_ball {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (z : ℂ) :
    z ∈ complexEssentialRange μ f ↔ ∀ ε : ℝ, 0 < ε → μ (f ⁻¹' Metric.ball z ε) ≠ 0 := by
  simp only [mem_complexEssentialRange_iff, Set.preimage, Metric.mem_ball, dist_eq_norm]

/-- The essential range of any function `f : X → ℂ` is a closed subset of `ℂ`. -/
theorem isClosed_complexEssentialRange {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) : IsClosed (complexEssentialRange μ f) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  simp only [Set.mem_compl_iff, mem_complexEssentialRange_iff, not_forall, not_not] at hz
  obtain ⟨ε, hε, hzero⟩ := hz
  refine ⟨ε / 2, by positivity, fun w hw ↦ ?_⟩
  simp only [Set.mem_compl_iff, mem_complexEssentialRange_iff, not_forall, not_not]
  refine ⟨ε / 2, by positivity, measure_mono_null (fun x hx ↦ ?_) hzero⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have htri : ‖f x - z‖ ≤ ‖f x - w‖ + ‖w - z‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (f x) w z
  exact lt_of_le_of_lt htri (by change ‖f x - w‖ < ε / 2 at hx; linarith)

/-- Almost every value of `f` lies in `MeasureTheory.complexEssentialRange μ f`. -/
theorem ae_mem_complexEssentialRange {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    ∀ᵐ x ∂μ, f x ∈ complexEssentialRange μ f := by
  rw [ae_iff]
  let U : Set ℂ := (complexEssentialRange μ f)ᶜ
  have hU_open : IsOpen U := (isClosed_complexEssentialRange μ f).isOpen_compl
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
  let B₀ : Set (Set ℂ) := {s ∈ B | s ⊆ U ∧ μ (f ⁻¹' s) = 0}
  have hU_sub : U ⊆ ⋃ s ∈ B₀, s := by
    intro z hz
    have hz' := hz
    simp only [U, Set.mem_compl_iff, mem_complexEssentialRange_iff_ball, not_forall, not_not] at hz
    obtain ⟨ε, hε, hzero⟩ := hz
    obtain ⟨s, hsB, hzs, hssub⟩ := hB_basis.exists_subset_of_mem_open
      (show z ∈ U ∩ Metric.ball z ε from ⟨hz', Metric.mem_ball_self hε⟩)
      (hU_open.inter Metric.isOpen_ball)
    exact Set.mem_biUnion (show s ∈ B₀ from ⟨hsB, hssub.trans Set.inter_subset_left,
      measure_mono_null (Set.preimage_mono (hssub.trans Set.inter_subset_right)) hzero⟩) hzs
  have hpre_sub : {x : X | ¬f x ∈ complexEssentialRange μ f} ⊆ ⋃ s ∈ B₀, f ⁻¹' s :=
    fun x hx ↦ by simpa only [Set.mem_iUnion, Set.mem_preimage] using hU_sub hx
  exact measure_mono_null hpre_sub
    ((measure_biUnion_null_iff (show B₀.Countable from hB_count.mono fun _ hs ↦ hs.1)).mpr
      fun _ hs ↦ hs.2.2)

/-- For a function `f` continuous on a measurable set `D ⊆ Fin k → ℝ` with
`D ⊆ closure (interior D)`, the essential range of `f` on `D` equals `closure (f '' D)`. -/
theorem complexEssentialRange_eq_closure_image {k : ℕ} {D : Set (Fin k → ℝ)}
    (hD_meas : MeasurableSet D) (hD : D ⊆ closure (interior D))
    {f : (Fin k → ℝ) → ℂ} (hf : ContinuousOn f D) :
    complexEssentialRange (volume.restrict D) f = closure (f '' D) := by
  apply Set.Subset.antisymm
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hnonempty : ({x : Fin k → ℝ | ‖f x - z‖ < ε} ∩ D).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hz ε hε (by rw [Measure.restrict_apply' hD_meas, hempty, measure_empty])
    obtain ⟨x, hx1, hxD⟩ := hnonempty
    exact ⟨f x, ⟨x, hxD, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩
  · refine (isClosed_complexEssentialRange (volume.restrict D) f).closure_subset_iff.mpr ?_
    rintro _ ⟨x, hxD, rfl⟩ ε hε
    obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousWithinAt_iff.mp (hf x hxD) ε hε
    let V : Set (Fin k → ℝ) := Metric.ball x δ ∩ interior D
    have hV_open : IsOpen V := Metric.isOpen_ball.inter isOpen_interior
    have hV_ne : V.Nonempty :=
      Metric.mem_closure_iff.mp (hD hxD) δ hδ |>.imp fun y ⟨hyI, hyd⟩ ↦
        ⟨by rwa [Metric.mem_ball, dist_comm], hyI⟩
    have hV_sub_ball : V ⊆ {y : Fin k → ℝ | ‖f y - f x‖ < ε} := fun y ⟨hyB, hyI⟩ ↦ by
      change ‖f y - f x‖ < ε; rw [← dist_eq_norm]
      exact hδ_map (interior_subset hyI) (Metric.mem_ball.mp hyB)
    have hV_sub_D : V ⊆ D := Set.inter_subset_right.trans interior_subset
    have hle : volume V ≤ (volume.restrict D) {y : Fin k → ℝ | ‖f y - f x‖ < ε} := by
      calc volume V = (volume.restrict D) V := by
            rw [Measure.restrict_apply hV_open.measurableSet, Set.inter_eq_left.mpr hV_sub_D]
        _ ≤ (volume.restrict D) {y : Fin k → ℝ | ‖f y - f x‖ < ε} := measure_mono hV_sub_ball
    exact ((hV_open.measure_pos volume hV_ne).trans_le hle).ne'

/-- On the symmetric `k`-cube `symmPiBox k = [-π, π]^k`, the essential range of any continuous
function `f : (Fin k → ℝ) → ℂ` equals `closure (f '' symmPiBox k)`. -/
theorem complexEssentialRange_symmPiBox_eq_closure_image {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : ContinuousOn f (symmPiBox k)) :
    complexEssentialRange (volume.restrict (symmPiBox k)) f = closure (f '' symmPiBox k) := by
  have hmeas : MeasurableSet (symmPiBox k) := by
    rw [symmPiBox_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  refine complexEssentialRange_eq_closure_image hmeas (fun x hx ↦ ?_) hf
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let t : ℝ := 1 - δ / Real.pi
  have ht_pos : 0 < t := by
    have : δ / Real.pi ≤ 1 / 2 := (div_le_div_iff₀ Real.pi_pos (by norm_num)).mpr (by linarith)
    linarith
  have ht_lt_one : t < 1 := by have : 0 < δ / Real.pi := div_pos hδ_pos Real.pi_pos; linarith
  refine ⟨fun i ↦ t * x i, ?_, ?_⟩
  · refine interior_maximal
      (by rw [symmPiBox_def]; exact fun z hz i _ ↦ Set.Ioo_subset_Icc_self (hz i trivial))
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo) fun i _ ↦ ?_
    rw [symmPiBox_def] at hx; obtain ⟨hlo, hhi⟩ := hx i trivial
    exact Set.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [dist_pi_lt_iff hε]
    intro i
    rw [symmPiBox_def] at hx; obtain ⟨hlo, hhi⟩ := hx i trivial
    have habs : |x i| ≤ Real.pi := abs_le.mpr ⟨hlo, hhi⟩
    rw [Real.dist_eq, show x i - t * x i = (δ / Real.pi) * x i by simp only [t]; ring,
      abs_mul, abs_of_pos (div_pos hδ_pos Real.pi_pos)]
    exact ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq
      (div_mul_cancel₀ δ Real.pi_pos.ne')).trans_lt hδ_lt_eps

/-- The **essential range** of a matrix-valued function `f : X → Matrix (Fin r) (Fin r) ℂ` with
respect to a measure `μ`: a complex number `z` lies in `matrixEssentialRange μ f` iff every open
ball around `z` contains at least one eigenvalue of `f x` on a set of positive `μ`-measure.
For pointwise Hermitian `f`, this coincides with the union of `complexEssentialRange μ` over the
`r` eigenvalue functions (`MeasureTheory.matrixEssentialRange_eq_iUnion_eigenvalues₀`). -/
def matrixEssentialRange {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : ℕ}
    (f : X → Matrix (Fin r) (Fin r) ℂ) : Set ℂ :=
  {z : ℂ | ∀ ε : ℝ, 0 < ε → μ {x : X | ∃ w ∈ (f x).charpoly.roots, ‖w - z‖ < ε} ≠ 0}

/-- Definitional characterization of `MeasureTheory.matrixEssentialRange`. -/
theorem matrixEssentialRange_def {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : ℕ}
    (f : X → Matrix (Fin r) (Fin r) ℂ) :
    matrixEssentialRange μ f =
      {z : ℂ | ∀ ε : ℝ, 0 < ε → μ {x : X | ∃ w ∈ (f x).charpoly.roots, ‖w - z‖ < ε} ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_matrixEssentialRange_iff {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : ℕ}
    (f : X → Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    z ∈ matrixEssentialRange μ f ↔
      ∀ ε : ℝ, 0 < ε → μ {x : X | ∃ w ∈ (f x).charpoly.roots, ‖w - z‖ < ε} ≠ 0 := by
  rfl

/-- The essential range of any matrix-valued function `f` is a closed subset of `ℂ`. -/
theorem isClosed_matrixEssentialRange {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : ℕ}
    (f : X → Matrix (Fin r) (Fin r) ℂ) : IsClosed (matrixEssentialRange μ f) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  simp only [Set.mem_compl_iff, mem_matrixEssentialRange_iff, not_forall, not_not] at hz
  obtain ⟨ε, hε, hzero⟩ := hz
  refine ⟨ε / 2, by positivity, fun w hw ↦ ?_⟩
  simp only [Set.mem_compl_iff, mem_matrixEssentialRange_iff, not_forall, not_not]
  refine ⟨ε / 2, by positivity, measure_mono_null (fun x ⟨w0, hw0, hlt⟩ ↦ ?_) hzero⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have htri : ‖w0 - z‖ ≤ ‖w0 - w‖ + ‖w - z‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub w0 w z
  exact ⟨w0, hw0, by linarith⟩

/-- Almost every point `x` has all eigenvalues of `f x` inside
`MeasureTheory.matrixEssentialRange μ f`. -/
theorem ae_mem_matrixEssentialRange {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : ℕ}
    (f : X → Matrix (Fin r) (Fin r) ℂ) :
    ∀ᵐ x ∂μ, ∀ w ∈ (f x).charpoly.roots, w ∈ matrixEssentialRange μ f := by
  rw [ae_iff]
  let U : Set ℂ := (matrixEssentialRange μ f)ᶜ
  have hU_open : IsOpen U := (isClosed_matrixEssentialRange μ f).isOpen_compl
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℂ
  let E (s : Set ℂ) : Set X := {x : X | ∃ w ∈ (f x).charpoly.roots, w ∈ s}
  let B₀ : Set (Set ℂ) := {s ∈ B | s ⊆ U ∧ μ (E s) = 0}
  have hU_sub : U ⊆ ⋃ s ∈ B₀, s := by
    intro z hz
    have hz' := hz
    simp only [U, Set.mem_compl_iff, mem_matrixEssentialRange_iff, not_forall, not_not] at hz
    obtain ⟨ε, hε, hzero⟩ := hz
    obtain ⟨s, hsB, hzs, hssub⟩ := hB_basis.exists_subset_of_mem_open
      (show z ∈ U ∩ Metric.ball z ε from ⟨hz', Metric.mem_ball_self hε⟩)
      (hU_open.inter Metric.isOpen_ball)
    refine Set.mem_biUnion (show s ∈ B₀ from ⟨hsB, hssub.trans Set.inter_subset_left,
      measure_mono_null (fun x hx ↦ ?_) hzero⟩) hzs
    obtain ⟨w, hw, hws⟩ := hx
    exact ⟨w, hw, by simpa [Metric.mem_ball, dist_eq_norm] using
      (hssub.trans Set.inter_subset_right) hws⟩
  have hpre_sub : {x : X | ¬∀ w ∈ (f x).charpoly.roots, w ∈ matrixEssentialRange μ f} ⊆
      ⋃ s ∈ B₀, E s := by
    intro x hx
    push Not at hx
    obtain ⟨w, hw, hwnot⟩ := hx
    obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.mp (hU_sub hwnot)
    exact Set.mem_iUnion₂.mpr ⟨s, hs, w, hw, hws⟩
  exact measure_mono_null hpre_sub
    ((measure_biUnion_null_iff (show B₀.Countable from hB_count.mono fun _ hs ↦ hs.1)).mpr
      fun _ hs ↦ hs.2.2)

/-- For a pointwise Hermitian matrix-valued function `f`, its essential range equals the union of
the complex essential ranges of its `r` ordered eigenvalue functions. -/
theorem matrixEssentialRange_eq_iUnion_eigenvalues₀ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {r : ℕ} {f : X → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ x, (f x).IsHermitian) :
    matrixEssentialRange μ f =
      ⋃ i : Fin r,
        complexEssentialRange μ
          (fun x ↦ ((hf x).eigenvalues₀ (finCongr (Fintype.card_fin r).symm i) : ℂ)) := by
  ext z
  let E (i : Fin r) (δ : ℝ) : Set X :=
    {x : X | ‖((hf x).eigenvalues₀ (finCongr (Fintype.card_fin r).symm i) : ℂ) - z‖ < δ}
  have hset (ε : ℝ) :
      {x : X | ∃ w ∈ (f x).charpoly.roots, ‖w - z‖ < ε} = ⋃ i : Fin r, E i ε := by
    ext x
    simp only [E, Set.mem_ofPred, Set.mem_iUnion, (hf x).roots_charpoly_eq_eigenvalues₀,
      Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    constructor
    · rintro ⟨w, ⟨j, rfl⟩, hlt⟩
      refine ⟨finCongr (Fintype.card_fin r) j, ?_⟩
      simpa using hlt
    · rintro ⟨i, hlt⟩
      exact ⟨((hf x).eigenvalues₀ (finCongr (Fintype.card_fin r).symm i) : ℂ),
        ⟨finCongr (Fintype.card_fin r).symm i, rfl⟩, hlt⟩
  simp only [mem_matrixEssentialRange_iff, Set.mem_iUnion, mem_complexEssentialRange_iff]
  constructor
  · intro hz
    by_contra hnot
    push Not at hnot
    choose ε hε hzero using hnot
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hempty : {x : X | ∃ w ∈ (f x).charpoly.roots, ‖w - z‖ < 1} = ∅ := by
        rw [hset 1]; simp
      exact hz 1 one_pos (by rw [hempty, measure_empty])
    · have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      let ε₀ : ℝ := Finset.univ.inf' hne ε
      have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hε i
      have hε₀_le (i : Fin r) : ε₀ ≤ ε i := Finset.inf'_le ε (Finset.mem_univ i)
      have hnull : μ {x : X | ∃ w ∈ (f x).charpoly.roots, ‖w - z‖ < ε₀} = 0 := by
        rw [hset ε₀]
        have hsub : (⋃ i : Fin r, E i ε₀) ⊆ ⋃ i : Fin r, E i (ε i) :=
          Set.iUnion_mono fun i x hx ↦ lt_of_lt_of_le hx (hε₀_le i)
        exact measure_mono_null hsub (measure_iUnion_null hzero)
      exact hz ε₀ hε₀_pos hnull
  · rintro ⟨i, hi⟩ ε hε
    rw [hset ε]
    intro hzero
    exact hi ε hε (measure_mono_null (Set.subset_iUnion (fun j ↦ E j ε) i) hzero)

private lemma continuousOn_eigenvalues₀ {k r : ℕ} {D : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ x, (f x).IsHermitian) (hfc : ContinuousOn f D) (i : Fin r) :
    ContinuousOn
      (fun x ↦ ((hf x).eigenvalues₀ (finCongr (Fintype.card_fin r).symm i) : ℂ)) D := by
  rw [continuousOn_iff_continuous_domRestrict] at hfc ⊢
  have hsub : Continuous fun x : D ↦
      (⟨f x.1, hf x.1⟩ : {A : Matrix (Fin r) (Fin r) ℂ // A.IsHermitian}) :=
    hfc.subtype_mk fun x ↦ hf x.1
  have heig : Continuous fun x : D ↦ (hf x.1).eigenvalues₀ :=
    Matrix.continuous_eigenvalues₀.comp hsub
  exact Complex.continuous_ofReal.comp
    ((continuous_apply (finCongr (Fintype.card_fin r).symm i)).comp heig)

/-- For a continuous Hermitian matrix-valued function `f` on a measurable set `D ⊆ Fin k → ℝ` with
`D ⊆ closure (interior D)`, `matrixEssentialRange` is the union of the closures of the images of
its `r` eigenvalue functions on `D`. -/
theorem matrixEssentialRange_eq_iUnion_closure_image {k r : ℕ} {D : Set (Fin k → ℝ)}
    (hD_meas : MeasurableSet D) (hD : D ⊆ closure (interior D))
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf : ∀ x, (f x).IsHermitian) (hfc : ContinuousOn f D) :
    matrixEssentialRange (volume.restrict D) f =
      ⋃ i : Fin r,
        closure ((fun x ↦ ((hf x).eigenvalues₀
          (finCongr (Fintype.card_fin r).symm i) : ℂ)) '' D) := by
  rw [matrixEssentialRange_eq_iUnion_eigenvalues₀ (volume.restrict D) hf]
  exact Set.iUnion_congr fun i ↦
    complexEssentialRange_eq_closure_image hD_meas hD (continuousOn_eigenvalues₀ hf hfc i)

/-- On `symmPiBox k = [-π, π]^k`, the essential range of a continuous Hermitian matrix-valued
symbol equals the union of the closures of the images of its `r` eigenvalue functions. -/
theorem matrixEssentialRange_symmPiBox_eq_iUnion_closure_image {k r : ℕ}
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (hf : ∀ x, (f x).IsHermitian)
    (hfc : ContinuousOn f (symmPiBox k)) :
    matrixEssentialRange (volume.restrict (symmPiBox k)) f =
      ⋃ i : Fin r,
        closure ((fun x ↦ ((hf x).eigenvalues₀
          (finCongr (Fintype.card_fin r).symm i) : ℂ)) '' symmPiBox k) := by
  rw [matrixEssentialRange_eq_iUnion_eigenvalues₀ (volume.restrict (symmPiBox k)) hf]
  exact Set.iUnion_congr fun i ↦
    complexEssentialRange_symmPiBox_eq_closure_image (continuousOn_eigenvalues₀ hf hfc i)

end EssentialRange

end MeasureTheory

/-! ### 3. Weak Clustering and Spectral Attraction from Asymptotic Distribution -/

namespace Matrix

section ClusteringAndAttraction

private lemma card_charpoly_roots_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    A.charpoly.roots.card = d := by
  have hsplit : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  rw [Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

private lemma hasCompactSupport_of_vanish_outside_ball_complex {F : ℂ → ℂ} {R : ℝ}
    (hvanish : ∀ z : ℂ, R < ‖z‖ → F z = 0) : HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact not_lt.mp fun hlt ↦ hz (hvanish z hlt)

private lemma eval_charpoly_eq_det {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A).det := by
  change (Polynomial.evalRingHom z) A.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

private lemma norm_le_sum_norm_of_mem_charpoly_roots {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    {z : ℂ} (hz : z ∈ A.charpoly.roots) :
    ‖z‖ ≤ ∑ i : Fin r, ∑ j : Fin r, ‖A i j‖ := by
  have hdet : (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A).det = 0 := by
    rw [← eval_charpoly_eq_det]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hz
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
  have hv_ne : ∃ i : Fin r, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨i₁, hi₁⟩ := hv_ne
  have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₁, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin r ↦ ‖v i‖) hne_univ
  have hv_pos : 0 < ‖v i₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi₀_max i₁ (Finset.mem_univ i₁))
  have hrow : ‖z‖ * ‖v i₀‖ ≤ (∑ j : Fin r, ‖A i₀ j‖) * ‖v i₀‖ := by
    calc ‖z‖ * ‖v i₀‖
        = ‖(z • v) i₀‖ := by simp
      _ = ‖(A *ᵥ v) i₀‖ := by rw [hmul]
      _ = ‖∑ j : Fin r, A i₀ j * v j‖ := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin r, ‖A i₀ j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin r, ‖A i₀ j‖ * ‖v j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : Fin r, ‖A i₀ j‖ * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : Fin r, ‖A i₀ j‖) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
  have hle_row : ‖z‖ ≤ ∑ j : Fin r, ‖A i₀ j‖ := le_of_mul_le_mul_right hrow hv_pos
  exact hle_row.trans (Finset.single_le_sum
    (f := fun i : Fin r ↦ ∑ j : Fin r, ‖A i j‖)
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i₀))

private lemma exists_rootTuple {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    ∃ μ : Fin r → ℂ, Finset.univ.val.map μ = A.charpoly.roots := by
  let L : List ℂ := A.charpoly.roots.toList
  have hlen : L.length = r := by
    rw [Multiset.length_toList, card_charpoly_roots_eq]
  refine ⟨fun i : Fin r ↦ L[i.val]'(hlen.symm ▸ i.isLt), ?_⟩
  have hlist : (List.finRange r).map (fun i : Fin r ↦ L[i.val]'(hlen.symm ▸ i.isLt)) = L := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp
  have hval : (Finset.univ : Finset (Fin r)).val = ↑(List.finRange r) := rfl
  rw [hval, Multiset.map_coe, hlist, Multiset.coe_toList]

private lemma tendsto_sum_local {α β ι : Type*} {l : Filter α} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      have h1 := hf i (Finset.mem_insert_self i s)
      have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert hi] using h1.add h2

private lemma tendsto_prod_local {α β ι : Type*} {l : Filter α} [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      have h1 := hf i (Finset.mem_insert_self i s)
      have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa [Finset.prod_insert hi] using h1.mul h2

/-- For any continuous function `φ : ℂ → E` into a normed additive group `E`, the spectral trace
map `A ↦ (A.charpoly.roots.map φ).sum` is continuous on `Matrix (Fin r) (Fin r) ℂ`. -/
theorem continuous_sum_charpoly_roots_map {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    {φ : ℂ → E} (hφ : Continuous φ) :
    Continuous (fun A : Matrix (Fin r) (Fin r) ℂ ↦ (A.charpoly.roots.map φ).sum) := by
  have : SequentialSpace (Matrix (Fin r) (Fin r) ℂ) :=
    inferInstanceAs (SequentialSpace (Fin r → Fin r → ℂ))
  rw [continuous_iff_seqContinuous]
  intro A A₀ hA
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨u, hu_strict, hu_dist⟩ : ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ n : ℕ, ε ≤ dist (((A (u n)).charpoly.roots.map φ).sum)
        ((A₀.charpoly.roots.map φ).sum) := by
    choose next hnext_ge hnext_dist using hfreq
    let u : ℕ → ℕ := fun n ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) n
    refine ⟨u, strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hnext_ge (u n + 1)),
      fun n ↦ ?_⟩
    cases n with
    | zero => exact hnext_dist 0
    | succ k => exact hnext_dist (u k + 1)
  have hAu : Tendsto (fun n ↦ A (u n)) atTop (𝓝 A₀) := hA.comp hu_strict.tendsto_atTop
  choose lam hlam using fun n : ℕ ↦ exists_rootTuple (A (u n))
  obtain ⟨R, hlam_mem⟩ : ∃ R : ℝ, ∀ n : ℕ,
      lam n ∈ Set.pi Set.univ fun _ : Fin r ↦ Metric.closedBall (0 : ℂ) R := by
    have hAu_entry (i j : Fin r) : Tendsto (fun n ↦ A (u n) i j) atTop (𝓝 (A₀ i j)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hAu i) j
    have hnorm_tendsto :
        Tendsto (fun n : ℕ ↦ ∑ i : Fin r, ∑ j : Fin r, ‖A (u n) i j‖) atTop
          (𝓝 (∑ i : Fin r, ∑ j : Fin r, ‖A₀ i j‖)) :=
      tendsto_sum_local Finset.univ fun i _ ↦ tendsto_sum_local Finset.univ fun j _ ↦
        (hAu_entry i j).norm
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hnorm_tendsto) 1 one_pos
    refine ⟨max (∑ i : Fin r, ∑ j : Fin r, ‖A₀ i j‖ + 1)
      ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
        fun n ↦ ∑ i : Fin r, ∑ j : Fin r, ‖A (u n) i j‖), fun n i _ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem_root : lam n i ∈ (A (u n)).charpoly.roots := by
      rw [← hlam n]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hle := norm_le_sum_norm_of_mem_charpoly_roots (A (u n)) hmem_root
    by_cases hn : n < N₀ + 1
    · exact hle.trans ((Finset.le_sup' (fun m ↦ ∑ a : Fin r, ∑ b : Fin r, ‖A (u m) a b‖)
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _))
    · have hdist := hN₀ n (by omega)
      rw [Real.dist_eq] at hdist
      exact hle.trans ((by linarith [(abs_lt.mp hdist).2] :
        ∑ a : Fin r, ∑ b : Fin r, ‖A (u n) a b‖ ≤
          ∑ a : Fin r, ∑ b : Fin r, ‖A₀ a b‖ + 1).trans (le_max_left _ _))
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin r ↦ Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  obtain ⟨μ, -, v, hv_strict, hv_tendsto⟩ := hcomp.tendsto_subseq hlam_mem
  have hv_entry (i : Fin r) : Tendsto (fun n ↦ lam (v n) i) atTop (𝓝 (μ i)) :=
    tendsto_pi_nhds.mp hv_tendsto i
  have hAuv : Tendsto (fun n ↦ A (u (v n))) atTop (𝓝 A₀) :=
    hAu.comp hv_strict.tendsto_atTop
  have hpoly_eq : A₀.charpoly = ∏ i : Fin r, (Polynomial.X - Polynomial.C (μ i)) := by
    apply Polynomial.funext
    intro z
    have hlhs : Tendsto (fun n ↦ (A (u (v n))).charpoly.eval z) atTop (𝓝 (A₀.charpoly.eval z)) := by
      simp_rw [eval_charpoly_eq_det]
      have hdet_cont : Continuous (Matrix.det : Matrix (Fin r) (Fin r) ℂ → ℂ) :=
        continuous_id.matrix_det
      exact hdet_cont.continuousAt.tendsto.comp (tendsto_const_nhds.sub hAuv)
    have hrhs : Tendsto (fun n ↦ (A (u (v n))).charpoly.eval z) atTop
        (𝓝 ((∏ i : Fin r, (Polynomial.X - Polynomial.C (μ i))).eval z)) := by
      have hev_eq : ∀ n : ℕ, (A (u (v n))).charpoly.eval z =
          ∏ i : Fin r, (z - lam (v n) i) := fun n ↦ by
        have hfac : (A (u (v n))).charpoly =
            ∏ i : Fin r, (Polynomial.X - Polynomial.C (lam (v n) i)) := by
          have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
            (Matrix.charpoly_monic (A (u (v n))))
            (by rw [card_charpoly_roots_eq, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
          rw [← hlam (v n), Multiset.map_map] at hprod
          rw [Finset.prod_eq_multiset_prod, ← hprod]
          rfl
        rw [hfac, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by simp
      simp_rw [hev_eq, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact tendsto_prod_local Finset.univ fun i _ ↦ tendsto_const_nhds.sub (hv_entry i)
    exact tendsto_nhds_unique hlhs hrhs
  have hroots_A₀ : A₀.charpoly.roots = Finset.univ.val.map μ := by
    rw [hpoly_eq, Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (μ i))]
    have hbind : (Finset.univ.val.bind fun i : Fin r ↦
        (Polynomial.X - Polynomial.C (μ i)).roots) = Finset.univ.val.map μ := by
      simp [Polynomial.roots_X_sub_C]
    exact hbind
  have hsum_tendsto :
      Tendsto (fun n ↦ (((A (u (v n))).charpoly.roots).map φ).sum) atTop
        (𝓝 ((A₀.charpoly.roots.map φ).sum)) := by
    have heq_n : ∀ n : ℕ, (((A (u (v n))).charpoly.roots).map φ).sum =
        ∑ i : Fin r, φ (lam (v n) i) := fun n ↦ by
      rw [Finset.sum_eq_multiset_sum, ← hlam (v n), Multiset.map_map]; rfl
    have heq_0 : (A₀.charpoly.roots.map φ).sum = ∑ i : Fin r, φ (μ i) := by
      rw [Finset.sum_eq_multiset_sum, hroots_A₀, Multiset.map_map]; rfl
    simp_rw [heq_n, heq_0]
    exact tendsto_sum_local Finset.univ fun i _ ↦ hφ.continuousAt.tendsto.comp (hv_entry i)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsum_tendsto) ε hε
  exact (hM M le_rfl).not_ge (hu_dist (v M))

private lemma re_matrixSymbolEigenvalueFunctional_ofReal {k r : ℕ} (D : Set (Fin k → ℝ))
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ} (φ : ℂ → ℝ) :
    (MeasureTheory.matrixSymbolEigenvalueFunctional D f (fun z ↦ (φ z : ℂ))).re =
      (volume.real D)⁻¹ * ∫ x in D, (r : ℝ)⁻¹ * ((f x).charpoly.roots.map φ).sum := by
  rw [MeasureTheory.matrixSymbolEigenvalueFunctional_apply]
  have hrew : (∫ x in D, (r : ℂ)⁻¹ * ((f x).charpoly.roots.map fun z ↦ (φ z : ℂ)).sum) =
      ((∫ x in D, (r : ℝ)⁻¹ * ((f x).charpoly.roots.map φ).sum : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmap : ((f x).charpoly.roots.map fun z ↦ (φ z : ℂ)).sum =
        (((f x).charpoly.roots.map φ).sum : ℂ) := by
      simpa [Multiset.map_map, Function.comp_def] using
        (Complex.ofRealHom.map_multiset_sum ((f x).charpoly.roots.map φ)).symm
    dsimp only; rw [hmap]; push_cast; rfl
  rw [hrew, show ((volume.real D : ℂ)⁻¹ : ℂ) = (((volume.real D)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma re_avg_charpoly_roots_ofReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (φ : ℂ → ℝ) :
    ((d : ℂ)⁻¹ * (A.charpoly.roots.map fun z ↦ (φ z : ℂ)).sum).re =
      (d : ℝ)⁻¹ * (A.charpoly.roots.map φ).sum := by
  have hmap : (A.charpoly.roots.map fun z ↦ (φ z : ℂ)).sum =
      ((A.charpoly.roots.map φ).sum : ℂ) := by
    simpa [Multiset.map_map, Function.comp_def] using
      (Complex.ofRealHom.map_multiset_sum (A.charpoly.roots.map φ)).symm
  rw [hmap, show ((d : ℂ)⁻¹ : ℂ) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma sum_map_le_eigenvalueCountIn_of_vanish {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Set ℂ) (φ : ℂ → ℝ) (hle : ∀ z, φ z ≤ 1) (hzero : ∀ z, z ∉ S → φ z = 0) :
    (A.charpoly.roots.map φ).sum ≤ (eigenvalueCountIn A S : ℝ) := by
  classical
  rw [eigenvalueCountIn_def]
  conv_lhs =>
    rw [← Multiset.filter_add_not (fun z : ℂ ↦ z ∈ S) A.charpoly.roots,
      Multiset.map_add, Multiset.sum_add]
  have hz : ((A.charpoly.roots.filter fun z ↦ z ∉ S).map φ).sum = 0 :=
    Multiset.sum_eq_zero fun _ hy ↦ by
      obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.mp hy
      exact hzero z (Multiset.mem_filter.mp hz').2
  rw [hz, add_zero]
  exact (Multiset.sum_map_le_sum_map _ _ fun z _ ↦ hle z).trans_eq
    (by simp [Multiset.map_const', nsmul_eq_mul])

private lemma eigenvalueCountIn_add_compl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (S : Set ℂ) :
    eigenvalueCountIn A S + eigenvalueCountIn A Sᶜ = d := by
  classical
  rw [eigenvalueCountIn_def, eigenvalueCountIn_def, ← Multiset.card_add]
  convert card_charpoly_roots_eq A using 2
  convert Multiset.filter_add_not (fun z : ℂ ↦ z ∈ S) A.charpoly.roots

/-- **Golinskii--Serra-Capizzano weak-clustering theorem**: if a matrix-sequence `{A i}` has
asymptotic eigenvalue distribution `(D, f)` for an a.e. measurable matrix symbol `f` on a domain
`D` of finite positive measure (with `r > 0` and eventually `d i > 0`), then `{A i}` is weakly
clustered at `MeasureTheory.matrixEssentialRange (volume.restrict D) f`. -/
theorem HasMatrixSymbolEigenvalueDist.isWeaklyClustered_matrixEssentialRange
    {ι : Type*} {l : Filter ι} {d : ι → ℕ} (hd_pos : ∀ᶠ i in l, 0 < d i)
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k r : ℕ} (hr : 0 < r) {D : Set (Fin k → ℝ)}
    (hD_pos : 0 < volume D) (hD_fin : volume D ≠ ⊤)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf_meas : AEMeasurable f (volume.restrict D))
    (hdist : HasMatrixSymbolEigenvalueDist l d A D f) :
    IsWeaklyClustered l d A (MeasureTheory.matrixEssentialRange (volume.restrict D) f) := by
  classical
  let μ : Measure (Fin k → ℝ) := volume.restrict D
  let S : Set ℂ := MeasureTheory.matrixEssentialRange μ f
  have hμ_fin : IsFiniteMeasure μ := ⟨by simpa [μ] using hD_fin.lt_top⟩
  have hD_real_pos : 0 < volume.real D := ENNReal.toReal_pos hD_pos.ne' hD_fin
  have hae_mem : ∀ᵐ x ∂μ, ∀ w ∈ (f x).charpoly.roots, w ∈ S :=
    MeasureTheory.ae_mem_matrixEssentialRange μ f
  have hS_ne : S.Nonempty := by
    have : (ae μ).NeBot := ae_neBot.mpr fun h0 ↦ hD_pos.ne' (by
      simpa [μ] using congrArg (fun m : Measure _ ↦ m Set.univ) h0)
    obtain ⟨x, hx⟩ := hae_mem.exists
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by rw [card_charpoly_roots_eq (f x)]; exact hr)
    exact ⟨w, hx w hw⟩
  intro ε hε
  rw [Metric.tendsto_nhds]; intro η hη
  let φ : ℕ → ℂ → ℝ := fun R z ↦
    max 0 (1 - Metric.infDist z S / ε) * max 0 (min 1 ((R : ℝ) + 1 - ‖z‖))
  have hφ_cont (R : ℕ) : Continuous (φ R) :=
    (continuous_const.max (continuous_const.sub
      ((Metric.continuous_infDist_pt S).div_const ε))).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm)))
  have hφ_nonneg (R : ℕ) (z : ℂ) : 0 ≤ φ R z := mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hφ_le_one (R : ℕ) (z : ℂ) : φ R z ≤ 1 := by
    have hnn : 0 ≤ Metric.infDist z S / ε := div_nonneg Metric.infDist_nonneg hε.le
    have h1 : max 0 (1 - Metric.infDist z S / ε) ≤ 1 := max_le (by norm_num) (by linarith)
    have h2 : max 0 (min 1 ((R : ℝ) + 1 - ‖z‖)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h2_nn : 0 ≤ max 0 (min 1 ((R : ℝ) + 1 - ‖z‖)) := le_max_left _ _
    nlinarith
  have hφ_zero_out (R : ℕ) {z : ℂ} (hz : z ∉ Metric.thickening ε S) : φ R z = 0 := by
    have hge : ε ≤ Metric.infDist z S := (Metric.le_infDist hS_ne).mpr fun s hs ↦ by
      by_contra hlt; exact hz (Metric.mem_thickening_iff.mpr ⟨s, hs, not_le.mp hlt⟩)
    have h1 : 1 ≤ Metric.infDist z S / ε := (one_le_div hε).mpr hge
    simp [φ, max_eq_left (by linarith : 1 - Metric.infDist z S / ε ≤ 0)]
  have hφ_supp (R : ℕ) : HasCompactSupport (fun z : ℂ ↦ (φ R z : ℂ)) :=
    hasCompactSupport_of_vanish_outside_ball_complex (R := (R : ℝ) + 1) fun z hz ↦ by
      simp [φ, max_eq_left ((min_le_right _ _).trans (by linarith : (R : ℝ) + 1 - ‖z‖ ≤ 0))]
  have hint_tendsto :
      Tendsto (fun R : ℕ ↦ (volume.real D)⁻¹ *
        ∫ x in D, (r : ℝ)⁻¹ * ((f x).charpoly.roots.map (φ R)).sum) atTop (𝓝 1) := by
    have hdom : Tendsto (fun R : ℕ ↦
        ∫ x, ((r : ℝ)⁻¹ * ((f x).charpoly.roots.map (φ R)).sum) ∂μ) atTop
          (𝓝 (∫ _x, (1 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun R ↦ ?_)
        (integrable_const 1) (fun R ↦ Filter.Eventually.of_forall fun x ↦ ?_) ?_
      · exact (((continuous_sum_charpoly_roots_map (hφ_cont R)).measurable.comp_aemeasurable
          hf_meas).aestronglyMeasurable).const_mul _
      · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (Multiset.sum_nonneg fun _ hy ↦ by
            obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hy
            exact hφ_nonneg R w))]
        have hsum_le : ((f x).charpoly.roots.map (φ R)).sum ≤ (r : ℝ) :=
          (Multiset.sum_map_le_sum_map _ _ fun w _ ↦ hφ_le_one R w).trans_eq
            (by simp [Multiset.map_const', nsmul_eq_mul, card_charpoly_roots_eq])
        exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
          (inv_mul_cancel₀ (Nat.cast_pos.mpr hr).ne')
      · filter_upwards [hae_mem] with x hx
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge (∑ i : Fin r, ∑ j : Fin r, ‖f x i j‖)
        have hev : ∀ᶠ R : ℕ in atTop,
            (r : ℝ)⁻¹ * ((f x).charpoly.roots.map (φ R)).sum = 1 := by
          filter_upwards [eventually_ge_atTop R₀] with R hR
          have hmap : ((f x).charpoly.roots.map (φ R)) =
              ((f x).charpoly.roots.map fun _ ↦ (1 : ℝ)) := by
            refine Multiset.map_congr rfl fun w hw ↦ ?_
            have hR_le : ‖w‖ ≤ (R : ℝ) :=
              (norm_le_sum_norm_of_mem_charpoly_roots (f x) hw).trans
                (hR₀.trans (Nat.cast_le.mpr hR))
            dsimp only [φ]
            rw [Metric.infDist_zero_of_mem (hx w hw), zero_div, sub_zero,
              min_eq_left (by linarith)]
            norm_num
          have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
          rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
            card_charpoly_roots_eq, mul_one, inv_mul_cancel₀ hr_ne]
        exact tendsto_const_nhds.congr' (hev.mono fun R hR ↦ hR.symm)
    have hconst : (volume.real D)⁻¹ * ∫ _x, (1 : ℝ) ∂μ = 1 := by
      simp only [integral_const, smul_eq_mul, mul_one, μ, Measure.real, Measure.restrict_apply_univ]
      exact inv_mul_cancel₀ hD_real_pos.ne'
    rw [← hconst]; exact (tendsto_const_nhds (x := (volume.real D)⁻¹)).mul hdom
  obtain ⟨R, hR⟩ := (hint_tendsto.eventually (lt_mem_nhds (show 1 - η / 2 < 1 by linarith))).exists
  let F : ℂ → ℂ := fun z ↦ (φ R z : ℂ)
  have hlim_re : Tendsto (fun i ↦ ((d i : ℂ)⁻¹ * ((A i).charpoly.roots.map F).sum).re)
      l (𝓝 ((MeasureTheory.matrixSymbolEigenvalueFunctional D f F).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((hasMatrixSymbolEigenvalueDist_def l d A D f).mp hdist F
        (Complex.continuous_ofReal.comp (hφ_cont R)) (hφ_supp R))
  rw [re_matrixSymbolEigenvalueFunctional_ofReal D (φ R)] at hlim_re
  filter_upwards [hd_pos, hlim_re.eventually (lt_mem_nhds (by linarith :
    1 - η < (volume.real D)⁻¹ * ∫ x in D, (r : ℝ)⁻¹ *
      ((f x).charpoly.roots.map (φ R)).sum))] with i hi hre_i
  have hdi_pos : (0 : ℝ) < d i := Nat.cast_pos.mpr hi
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  rw [re_avg_charpoly_roots_ofReal (A i) (φ R)] at hre_i
  have hsum_le_in := sum_map_le_eigenvalueCountIn_of_vanish (A i) (Metric.thickening ε S) (φ R)
    (hφ_le_one R) fun _ hz ↦ hφ_zero_out R hz
  have hcard_sum : (eigenvalueCountIn (A i) (Metric.thickening ε S) : ℝ) +
      (eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ : ℝ) = (d i : ℝ) := by
    exact_mod_cast eigenvalueCountIn_add_compl (A i) (Metric.thickening ε S)
  have hfrac_le : (d i : ℝ)⁻¹ * ((A i).charpoly.roots.map (φ R)).sum ≤
      1 - (eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ : ℝ) / (d i : ℝ) := by
    calc (d i : ℝ)⁻¹ * ((A i).charpoly.roots.map (φ R)).sum
        ≤ (d i : ℝ)⁻¹ * (eigenvalueCountIn (A i) (Metric.thickening ε S) : ℝ) := by gcongr
      _ = (d i : ℝ)⁻¹ * ((d i : ℝ) -
            (eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ : ℝ)) := by congr 1; linarith
      _ = 1 - (eigenvalueCountIn (A i) (Metric.thickening ε S)ᶜ : ℝ) / (d i : ℝ) := by
          field_simp [hdi_pos.ne']
  linarith

/-- The distances `‖λ - z‖` from the eigenvalues of `A` (with algebraic multiplicity) to `z : ℂ`,
sorted in non-decreasing order. -/
def sortedEigenvalueDist {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) : List ℝ :=
  @Multiset.sort ℝ (A.charpoly.roots.map fun w : ℂ ↦ ‖w - z‖) (· ≤ ·)
    (Classical.decRel _) _ _ _

/-- Definitional characterization of `Matrix.sortedEigenvalueDist`. -/
theorem sortedEigenvalueDist_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    sortedEigenvalueDist A z =
      @Multiset.sort ℝ (A.charpoly.roots.map fun w : ℂ ↦ ‖w - z‖) (· ≤ ·)
        (Classical.decRel _) _ _ _ := by
  rfl

/-- `sortedEigenvalueDist A z` has length `d`. -/
theorem length_sortedEigenvalueDist {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    (sortedEigenvalueDist A z).length = d := by
  rw [sortedEigenvalueDist_def, Multiset.length_sort, Multiset.card_map, card_charpoly_roots_eq]

/-- A point `z : ℂ` **strongly attracts** the spectrum of `{A i}` with infinite order along filter
`l` if, for every fixed rank `k : ℕ`, the `(k + 1)`-st smallest distance from an eigenvalue of
`A i` to `z` converges to `0`. -/
def StronglyAttracts {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (z : ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun i ↦ (sortedEigenvalueDist (A i) z).getD k 0) l (𝓝 0)

/-- Definitional characterization of `Matrix.StronglyAttracts`. -/
theorem stronglyAttracts_def {ι : Type*} (l : Filter ι) (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (z : ℂ) :
    StronglyAttracts l d A z ↔
      ∀ k : ℕ, Tendsto (fun i ↦ (sortedEigenvalueDist (A i) z).getD k 0) l (𝓝 0) := by
  rfl

private lemma getD_sortedEigenvalueDist_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (z : ℂ)
    (k : ℕ) : 0 ≤ (sortedEigenvalueDist A z).getD k 0 := by
  classical
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < (sortedEigenvalueDist A z).length
  · rw [List.getElem?_eq_getElem hk, Option.getD_some]
    have hmem : (sortedEigenvalueDist A z)[k] ∈
        @Multiset.sort ℝ (A.charpoly.roots.map fun w : ℂ ↦ ‖w - z‖) (· ≤ ·)
          (Classical.decRel _) _ _ _ :=
      List.getElem_mem hk
    rw [Multiset.mem_sort, Multiset.mem_map] at hmem
    obtain ⟨w, -, hw⟩ := hmem
    rw [← hw]
    exact norm_nonneg _
  · rw [List.getElem?_eq_none (not_lt.mp hk), Option.getD_none]

private lemma length_filter_eq_card_fin (L : List ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (L.filter fun t ↦ decide (p t)).length =
      (Finset.univ.filter fun j : Fin L.length ↦ p L[j.val]).card := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons, Finset.card_filter, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [← Finset.card_filter, ← ih]
    by_cases ha : p a <;> simp [ha, add_comm]

private lemma getD_sortedEigenvalueDist_lt_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (z : ℂ)
    {k : ℕ} (hk : k < d) {ε : ℝ} :
    (sortedEigenvalueDist A z).getD k 0 < ε ↔
      k + 1 ≤ eigenvalueCountIn A (Metric.ball z ε) := by
  classical
  let L : List ℝ := sortedEigenvalueDist A z
  have hkL : k < L.length := by rwa [length_sortedEigenvalueDist A z]
  have hpair : L.Pairwise (· ≤ ·) := by
    simpa only [L, sortedEigenvalueDist_def] using
      Multiset.pairwise_sort (A.charpoly.roots.map fun w : ℂ ↦ ‖w - z‖) (· ≤ ·)
  have hcount_eq :
      eigenvalueCountIn A (Metric.ball z ε) = (L.filter fun t : ℝ ↦ decide (t < ε)).length := by
    rw [eigenvalueCountIn_def]
    have hcoe : (L : Multiset ℝ) = A.charpoly.roots.map fun w : ℂ ↦ ‖w - z‖ := by
      simpa only [L, sortedEigenvalueDist_def] using
        Multiset.sort_eq (A.charpoly.roots.map fun w : ℂ ↦ ‖w - z‖) (· ≤ ·)
    rw [show (L.filter fun t : ℝ ↦ decide (t < ε)).length =
        ((L : Multiset ℝ).filter fun t : ℝ ↦ t < ε).card by
        rw [← Multiset.coe_card, ← Multiset.filter_coe],
      hcoe, Multiset.filter_map, Multiset.card_map]
    congr 1; ext w; simp [Metric.mem_ball, dist_eq_norm]
  have hget : (sortedEigenvalueDist A z).getD k 0 = L[k] := by
    change L.getD k 0 = L[k]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some]
  rw [hcount_eq, hget, length_filter_eq_card_fin L (fun t ↦ t < ε)]
  constructor
  · intro hlt
    have hsub : (Finset.range (k + 1)).card ≤
        (Finset.univ.filter fun j : Fin L.length ↦ L[j.val] < ε).card := by
      refine Finset.card_le_card_of_injOn (fun m ↦ ⟨min m k, by omega⟩) (fun m hm ↦ ?_)
        (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
      · have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [min_eq_left hm_le]
        rcases hm_le.eq_or_lt with rfl | hmlt
        · exact hlt
        · exact (List.pairwise_iff_getElem.mp hpair m k (by omega) hkL hmlt).trans_lt hlt
      · have hm₁_le : m₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
        have hm₂_le : m₂ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
        simpa only [min_eq_left hm₁_le, min_eq_left hm₂_le] using congrArg Fin.val h
    simpa using hsub
  · intro hcard; by_contra hnot; push Not at hnot
    have hle_k : (Finset.univ.filter fun j : Fin L.length ↦ L[j.val] < ε).card ≤
        (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin L.length ↦ j.val) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h)
      have hj_lt : L[j.val] < ε := (Finset.mem_filter.mp hj).2
      refine Finset.mem_range.mpr ?_; by_contra hge; push Not at hge
      rcases hge.eq_or_lt with rfl | hklt
      · exact hnot.not_gt hj_lt
      · exact (hnot.trans (List.pairwise_iff_getElem.mp hpair k j.val hkL j.isLt hklt)).not_gt
          hj_lt
    simp only [Finset.card_range] at hle_k; omega

/-- Counting characterization of strong spectral attraction with infinite order: when `d i → ∞`,
`z` strongly attracts the spectrum of `{A i}` iff for every `ε > 0` and every `k : ℕ`, eventually
at least `k` eigenvalues of `A i` lie in `Metric.ball z ε`. -/
theorem stronglyAttracts_iff_eventually_card_ball {ι : Type*} {l : Filter ι} {d : ι → ℕ}
    (hd : Tendsto d l atTop) {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ} {z : ℂ} :
    StronglyAttracts l d A z ↔
      ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∀ᶠ i in l,
        k ≤ eigenvalueCountIn (A i) (Metric.ball z ε) := by
  constructor
  · intro hattr ε hε k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _
    · filter_upwards [hd.eventually (Filter.eventually_gt_atTop (k - 1)),
        (Metric.tendsto_nhds.mp (hattr (k - 1))) ε hε] with i hdi hi
      rw [dist_zero_right, Real.norm_of_nonneg (getD_sortedEigenvalueDist_nonneg (A i) z _)] at hi
      have hcard := (getD_sortedEigenvalueDist_lt_iff (A i) z hdi).mp hi
      rwa [Nat.sub_add_cancel hk] at hcard
  · intro hcount k; rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hd.eventually (Filter.eventually_gt_atTop k), hcount ε hε (k + 1)] with
      i hdi hcard
    rw [dist_zero_right, Real.norm_of_nonneg (getD_sortedEigenvalueDist_nonneg (A i) z k)]
    exact (getD_sortedEigenvalueDist_lt_iff (A i) z hdi).mpr hcard

/-- **Golinskii--Serra-Capizzano spectral attraction theorem**: if `{A i}` has asymptotic
eigenvalue distribution `(D, f)` with `d i → ∞`, for an a.e. measurable matrix-valued symbol `f`
on a domain `D` of finite positive measure (with `r > 0`), then every point
`z ∈ MeasureTheory.matrixEssentialRange (volume.restrict D) f` strongly attracts the spectrum of
`{A i}` with infinite order. -/
theorem HasMatrixSymbolEigenvalueDist.stronglyAttracts_of_mem_matrixEssentialRange
    {ι : Type*} {l : Filter ι} {d : ι → ℕ} (hd : Tendsto d l atTop)
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    {k r : ℕ} (hr : 0 < r) {D : Set (Fin k → ℝ)}
    (hD_pos : 0 < volume D) (hD_fin : volume D ≠ ⊤)
    {f : (Fin k → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hf_meas : AEMeasurable f (volume.restrict D))
    (hdist : HasMatrixSymbolEigenvalueDist l d A D f)
    {z : ℂ} (hz : z ∈ MeasureTheory.matrixEssentialRange (volume.restrict D) f) :
    StronglyAttracts l d A z := by
  classical
  let μ : Measure (Fin k → ℝ) := volume.restrict D
  have hμ_fin : IsFiniteMeasure μ := ⟨by simpa [μ] using hD_fin.lt_top⟩
  have hD_real_pos : 0 < volume.real D := ENNReal.toReal_pos hD_pos.ne' hD_fin
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [stronglyAttracts_iff_eventually_card_ball hd]
  intro ε hε m
  let φ : ℂ → ℝ := fun w ↦ max 0 (1 - ‖w - z‖ / (ε / 2))
  have hφ_cont : Continuous φ :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const _))
  have hφ_nonneg (w : ℂ) : 0 ≤ φ w := le_max_left _ _
  have hφ_le_one (w : ℂ) : φ w ≤ 1 := by
    have hnn : 0 ≤ ‖w - z‖ / (ε / 2) := div_nonneg (norm_nonneg _) (by positivity)
    exact max_le (by norm_num) (by linarith)
  have hφ_zero_out {w : ℂ} (hw : w ∉ Metric.ball z ε) : φ w = 0 := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hw
    have hge : 1 ≤ ‖w - z‖ / (ε / 2) := (one_le_div (by positivity)).mpr (by linarith)
    exact max_eq_left (by linarith)
  let F : ℂ → ℂ := fun w ↦ (φ w : ℂ)
  have hFs : HasCompactSupport F :=
    hasCompactSupport_of_vanish_outside_ball_complex (R := ‖z‖ + ε) fun w hw ↦ by
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
      have hnot : w ∉ Metric.ball z ε := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt]; linarith
      simp [F, hφ_zero_out hnot]
  let g : (Fin k → ℝ) → ℝ := fun x ↦ ((f x).charpoly.roots.map φ).sum
  have hg_nonneg (x : Fin k → ℝ) : 0 ≤ g x :=
    Multiset.sum_nonneg fun _ hy ↦ by
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hy
      exact hφ_nonneg w
  have hg_meas : AEMeasurable g μ :=
    (continuous_sum_charpoly_roots_map hφ_cont).measurable.comp_aemeasurable hf_meas
  have hint_g : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (r : ℝ)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg x)]
        exact (Multiset.sum_map_le_sum_map _ _ fun w _ ↦ hφ_le_one w).trans_eq
          (by simp [Multiset.map_const', nsmul_eq_mul, card_charpoly_roots_eq]))
  let E : Set (Fin k → ℝ) := {x : Fin k → ℝ | (1 / 2 : ℝ) ≤ g x}
  have hE_ne_zero : μ E ≠ 0 := by
    refine fun hzero ↦ (MeasureTheory.mem_matrixEssentialRange_iff μ f z).mp hz (ε / 4)
      (by positivity) (measure_mono_null (fun x ⟨w, hw, hlt⟩ ↦ ?_) hzero)
    have hdiv : ‖w - z‖ / (ε / 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hφw : (1 / 2 : ℝ) ≤ φ w := le_trans (by linarith) (le_max_right _ _)
    have hle_sum : φ w ≤ g x := Multiset.single_le_sum (fun _ hy ↦ by
      obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hy
      exact hφ_nonneg u) (φ w) (Multiset.mem_map.mpr ⟨w, hw, rfl⟩)
    exact hφw.trans hle_sum
  have hE_pos : 0 < μ.real E := ENNReal.toReal_pos hE_ne_zero (measure_ne_top μ E)
  have hfunc_pos : 0 < (MeasureTheory.matrixSymbolEigenvalueFunctional D f F).re := by
    rw [re_matrixSymbolEigenvalueFunctional_ofReal D φ]
    refine mul_pos (inv_pos.mpr hD_real_pos) ?_
    have hg_pos : 0 < ∫ x, g x ∂μ := by
      have hE_nullmeas : NullMeasurableSet E μ := hg_meas.nullMeasurable measurableSet_Ici
      obtain ⟨E₀, hE₀_sub, hE₀_meas, hE₀_ae⟩ := hE_nullmeas.exists_measurable_subset_ae_eq
      have hE₀_ind : ∀ x : Fin k → ℝ, E₀.indicator (fun _ ↦ (1 / 2 : ℝ)) x ≤ g x := fun x ↦ by
        by_cases hx : x ∈ E₀
        · rw [Set.indicator_of_mem hx]; exact hE₀_sub hx
        · rw [Set.indicator_of_notMem hx]; exact hg_nonneg x
      have hle := integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hE₀_meas) hint_g hE₀_ind
      have hind_val : ∫ x, E₀.indicator (fun _ : Fin k → ℝ ↦ (1 / 2 : ℝ)) x ∂μ =
          (1 / 2 : ℝ) * μ.real E := by
        rw [integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul, mul_comm,
          show μ.real E₀ = μ.real E by simp only [Measure.real, measure_congr hE₀_ae]]
      rw [hind_val] at hle; exact lt_of_lt_of_le (by positivity) hle
    change 0 < ∫ x, (r : ℝ)⁻¹ * g x ∂μ
    rw [integral_const_mul]; exact mul_pos (inv_pos.mpr hr_pos) hg_pos
  set c : ℝ := (MeasureTheory.matrixSymbolEigenvalueFunctional D f F).re
  have hlim_re :
      Tendsto (fun i ↦ ((d i : ℂ)⁻¹ * ((A i).charpoly.roots.map F).sum).re) l (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((hasMatrixSymbolEigenvalueDist_def l d A D f).mp hdist F
        (Complex.continuous_ofReal.comp hφ_cont) hFs)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (m : ℝ)) / c)
  filter_upwards [hlim_re.eventually (lt_mem_nhds (half_lt_self hfunc_pos)),
    hd.eventually (Filter.eventually_ge_atTop (max N 1))] with i hre_i hdi
  have hdi_pos : (0 : ℝ) < d i :=
    Nat.cast_pos.mpr (lt_of_lt_of_le one_pos ((le_max_right N 1).trans hdi))
  rw [re_avg_charpoly_roots_ofReal (A i) φ] at hre_i
  have hsum_le_in := sum_map_le_eigenvalueCountIn_of_vanish (A i) (Metric.ball z ε) φ hφ_le_one
    fun _ hw ↦ hφ_zero_out hw
  have hcard_real : (m : ℝ) < (eigenvalueCountIn (A i) (Metric.ball z ε) : ℝ) := by
    have hd_gt : (2 * (m : ℝ)) / c < (d i : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hdi))
    have hm_lt : (m : ℝ) < (c / 2) * (d i : ℝ) := by
      have h1 : 2 * (m : ℝ) < (d i : ℝ) * c := (div_lt_iff₀ hfunc_pos).mp hd_gt
      linarith
    have h2 : (c / 2) * (d i : ℝ) < ((A i).charpoly.roots.map φ).sum := by
      have := mul_lt_mul_of_pos_right hre_i hdi_pos
      rwa [mul_comm ((d i : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hdi_pos.ne', mul_one] at this
    exact hm_lt.trans (h2.trans_le hsum_le_in)
  exact le_of_lt (Nat.cast_lt.mp hcard_real)

end ClusteringAndAttraction

end Matrix
