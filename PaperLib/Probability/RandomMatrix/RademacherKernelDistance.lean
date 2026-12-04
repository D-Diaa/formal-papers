module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import PaperLib.Probability.Combinatorics.LittlewoodOfford

import PaperLib.Probability.RandomMatrix.RademacherLargeKernel
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ferber--Sah--Sawhney--Zhu Rademacher Kernel Minimum Distance

This module formalizes unconditionally under standard Lean axioms the kernel minimum distance phase
transition for $h \times N$ i.i.d. Rademacher random matrices due to Ferber, Sah, Sawhney, and Zhu
(2023, *Combinatorics, Probability and Computing* 32(2), 316--325, Theorem 1.2(1)), together with
canonical Rademacher matrix predicates, Boolean-cube witnesses, low-sparsity base cases
($k = 1, 2$), rank-nullity sharpness bounds, and Kruskal-rank corollaries.

## Main definitions

- `PaperLib.ProbabilityTheory.IsIIDRademacherMatrix`,
  `PaperLib.ProbabilityTheory.rademacherBoolMatrix`: canonical i.i.d. Rademacher matrix predicate
  and Boolean-cube matrix realization.

## Main results

- `PaperLib.ProbabilityTheory.isIIDRademacherMatrix_iff`,
  `PaperLib.ProbabilityTheory.rademacherBoolMatrix_apply`,
  `PaperLib.ProbabilityTheory.isIIDRademacherMatrix_uniformBoolCube`,
  `PaperLib.ProbabilityTheory.not_isIIDRademacherMatrix_const_zero`: characterizing equivalences
  and standard-Lean-axioms positive and negative witnesses.
- `PaperLib.ProbabilityTheory.measureReal_no_oneSparse_ker_eq_one`,
  `PaperLib.ProbabilityTheory.measureReal_no_twoSparse_ker_ge`,
  `PaperLib.ProbabilityTheory.measureReal_no_sparse_ker_eq_zero_of_rows_lt`,
  `PaperLib.ProbabilityTheory.not_ferber_sah_sawhney_zhu_without_delta_lt_one`:
  standard-Lean-axioms base cases ($k = 1, 2$), rank-nullity vanishing for $h < k \le N$, and
  sharpness of $\delta < 1$.
- `PaperLib.ProbabilityTheory.ferber_sah_sawhney_zhu_rademacher_kernel_minDist`: unconditional
  theorem for the Ferber--Sah--Sawhney--Zhu kernel minimum distance threshold.
- `PaperLib.ProbabilityTheory.ferber_sah_sawhney_zhu_rademacher_kernel_minDist_boolCube`,
  `PaperLib.ProbabilityTheory.ferber_sah_sawhney_zhu_rademacher_kernel_linearIndependent`:
  Boolean-cube counting and $k$-column linear independence consequences.

## References

- A. Ferber, A. Sah, M. Sawhney, and Y. Zhu, *Sparse recovery properties of discrete random
  matrices*, Combinatorics, Probability and Computing 32 (2023), no. 2, 316--325.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Canonical i.i.d. Rademacher Matrix Predicate and Witnesses -/

/-- A random $h \times N$ real matrix $R$ on $(\Omega, P)$ is an i.i.d. Rademacher matrix if its
entries are measurable, mutually independent, and each pushforward law equals
`TauCeti.Probability.rademacherMeasure`. -/
def IsIIDRademacherMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {h N : ℕ}
    (R : Ω → Matrix (Fin h) (Fin N) ℝ) : Prop :=
  (∀ i j, Measurable (fun ω ↦ R ω i j)) ∧
    iIndepFun (fun ij : Fin h × Fin N ↦ fun ω ↦ R ω ij.1 ij.2) P ∧
    ∀ i j, P.map (fun ω ↦ R ω i j) = TauCeti.Probability.rademacherMeasure

/-- Characterizing equivalence for `PaperLib.ProbabilityTheory.IsIIDRademacherMatrix`. -/
theorem isIIDRademacherMatrix_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {h N : ℕ}
    (R : Ω → Matrix (Fin h) (Fin N) ℝ) :
    IsIIDRademacherMatrix P R ↔
      (∀ i j, Measurable (fun ω ↦ R ω i j)) ∧
        iIndepFun (fun ij : Fin h × Fin N ↦ fun ω ↦ R ω ij.1 ij.2) P ∧
        ∀ i j, P.map (fun ω ↦ R ω i j) = TauCeti.Probability.rademacherMeasure :=
  Iff.rfl

/-- Concrete $h \times N$ Rademacher matrix realization mapping a Boolean array
$\omega : \mathrm{Fin}\, h \times \mathrm{Fin}\, N \to \mathrm{Bool}$ to the $\pm 1$ matrix with
entries `if ω (i, j) then 1 else -1`. -/
def rademacherBoolMatrix {h N : ℕ} (ω : Fin h × Fin N → Bool) : Matrix (Fin h) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if ω (i, j) then 1 else -1

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.rademacherBoolMatrix`. -/
@[simp]
theorem rademacherBoolMatrix_apply {h N : ℕ} (ω : Fin h × Fin N → Bool) (i : Fin h) (j : Fin N) :
    rademacherBoolMatrix ω i j = if ω (i, j) then 1 else -1 := by
  simp [rademacherBoolMatrix]

private theorem map_uniformBool_to_rademacher :
    (Measure.uniformOfFinset (Finset.univ : Finset Bool)).map
        (fun b : Bool ↦ if b then (1 : ℝ) else -1) =
      TauCeti.Probability.rademacherMeasure := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs,
    TauCeti.Probability.rademacherMeasure_eq]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs, Measure.uniformOfFinset_apply]
  have hcard : ((Finset.univ : Finset Bool).card : ℝ≥0∞) = 2 := by simp
  rw [hcard]
  have hcount :
      (((Finset.univ : Finset Bool).filter
          fun b : Bool ↦ b ∈ (fun b : Bool ↦ if b then (1 : ℝ) else -1) ⁻¹' s).card : ℝ≥0∞) =
        (if (1 : ℝ) ∈ s then 1 else 0) + (if (-1 : ℝ) ∈ s then 1 else 0) := by
    rw [Finset.card_filter, Fintype.sum_bool]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s <;>
      simp [h1, hm1, one_add_one_eq_two]
  rw [hcount]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s <;>
    simp [h1, hm1, Set.indicator_of_mem, Set.indicator_of_notMem, ENNReal.div_eq_inv_mul, mul_add]

/-- Positive witness: `rademacherBoolMatrix` under `uniformBoolCubeMeasure (Fin h × Fin N)` is an
i.i.d. Rademacher matrix. -/
theorem isIIDRademacherMatrix_uniformBoolCube (h N : ℕ) :
    IsIIDRademacherMatrix (uniformBoolCubeMeasure (Fin h × Fin N))
      (rademacherBoolMatrix (h := h) (N := N)) := by
  rw [isIIDRademacherMatrix_iff]
  refine ⟨fun i j ↦ measurable_of_countable _, ?_, ?_⟩
  · have hind := (iIndepFun_eval_uniformBoolCubeMeasure (Fin h × Fin N)).comp
      (fun _ : Fin h × Fin N ↦ fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (fun _ ↦ measurable_of_countable _)
    exact hind
  · intro i j
    have hcomp :
        (fun ω : Fin h × Fin N → Bool ↦ rademacherBoolMatrix ω i j) =
          (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ (fun ω ↦ ω (i, j)) := by
      ext ω; simp
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      (measurePreserving_eval_uniformBoolCubeMeasure (i, j)).map_eq,
      map_uniformBool_to_rademacher]

/-- Negative witness: the identically zero $h \times N$ matrix with $h \ge 1$ and $N \ge 1$ is not
an i.i.d. Rademacher matrix over any probability space. -/
theorem not_isIIDRademacherMatrix_const_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h N : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N) :
    ¬ IsIIDRademacherMatrix P (fun _ : Ω ↦ (0 : Matrix (Fin h) (Fin N) ℝ)) := by
  intro hR
  rw [isIIDRademacherMatrix_iff] at hR
  have hmap := hR.2.2 ⟨0, hh⟩ ⟨0, hN⟩
  have hval := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) hmap
  rw [Measure.map_apply measurable_const (MeasurableSet.singleton 0),
    TauCeti.Probability.rademacherMeasure_singleton 0] at hval
  simp only [Matrix.zero_apply, Set.preimage_const_of_mem (Set.mem_singleton (0 : ℝ)),
    measure_univ] at hval
  norm_num at hval

/-! ### Base Cases ($k = 1, 2$) and Sharpness Bounds -/

private lemma ae_entries_pm_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h N : ℕ}
    {R : Ω → Matrix (Fin h) (Fin N) ℝ} (hR : IsIIDRademacherMatrix P R) :
    ∀ᵐ ω ∂P, ∀ i : Fin h, ∀ j : Fin N, R ω i j = 1 ∨ R ω i j = -1 := by
  rw [isIIDRademacherMatrix_iff] at hR
  exact ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hR.2.2 i j)

private lemma mulVec_ne_zero_of_hammingNorm_le_one {h N : ℕ} (hh : 1 ≤ h)
    {M : Matrix (Fin h) (Fin N) ℝ} (hM : ∀ j : Fin N, M ⟨0, hh⟩ j ≠ 0)
    {u : Fin N → ℝ} (hu : u ≠ 0) (hsupp : hammingNorm u ≤ 1) :
    M *ᵥ u ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, u j₀ ≠ 0 := Function.ne_iff.mp hu
  have huniq : ∀ j : Fin N, j ≠ j₀ → u j = 0 := fun j hj ↦ by
    by_contra huj
    have hsub : ({j, j₀} : Finset (Fin N)) ⊆ Finset.univ.filter (fun k ↦ u k ≠ 0) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [huj, hj₀]
    have hcard : 2 ≤ hammingNorm u := by
      calc 2 = ({j, j₀} : Finset (Fin N)).card := (Finset.card_pair hj).symm
        _ ≤ (Finset.univ.filter (fun k ↦ u k ≠ 0)).card := Finset.card_le_card hsub
        _ = hammingNorm u := by simp [hammingNorm]
    omega
  intro hzero
  have hi0 := congrFun hzero ⟨0, hh⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi0
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [huniq j hj, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)] at hi0
  exact mul_ne_zero (hM j₀) hj₀ hi0

/-- Base case $k = 1$: an $h \times N$ i.i.d. Rademacher matrix with $h \ge 1$ almost surely has no
nonzero $1$-sparse vector in its kernel. -/
theorem measureReal_no_oneSparse_ker_eq_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h N : ℕ} (hh : 1 ≤ h) {R : Ω → Matrix (Fin h) (Fin N) ℝ}
    (hR : IsIIDRademacherMatrix P R) :
    P.real {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ 1 → R ω *ᵥ u ≠ 0} = 1 := by
  let E : Set Ω := {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ 1 → R ω *ᵥ u ≠ 0}
  have hae : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [ae_entries_pm_one hR] with ω hω u hu hsupp
    exact mulVec_ne_zero_of_hammingNorm_le_one hh
      (fun j ↦ by rcases hω ⟨0, hh⟩ j with h | h <;> simp [h]) hu hsupp
  have hle : P Set.univ ≤ P E := by
    calc P Set.univ = P (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ P E + P Eᶜ := measure_union_le E Eᶜ
      _ = P E := by rw [show P Eᶜ = 0 from ae_iff.mp hae, add_zero]
  have hEq : P E = 1 := le_antisymm ((measure_mono (Set.subset_univ E)).trans_eq measure_univ)
    (measure_univ.symm.trans_le hle)
  change (P E).toReal = 1; simp [hEq]

private lemma card_lt_pairs (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card = N.choose 2 := by
  let S := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  have hbij : S.card = ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := heq ▸ by simp
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hp₁.ne
      · exact Prod.ext h1 h2
      · exact absurd (lt_trans hp₂ (h1 ▸ hp₁)) (by rw [h2]; exact lt_irrefl _)
      · exact absurd (h1.trans h2.symm) hp₁.ne
    · intro t ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [S, hlt], rfl⟩
      · exact ⟨(b, a), by simp [S, hgt], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma exists_collinear_cols_of_twoSparse_ker {h N : ℕ} (hh : 1 ≤ h)
    {M : Matrix (Fin h) (Fin N) ℝ} (hpm : ∀ i j, M i j = 1 ∨ M i j = -1)
    {u : Fin N → ℝ} (hu : u ≠ 0) (hsupp : hammingNorm u ≤ 2) (hker : M *ᵥ u = 0) :
    ∃ j₁ j₂ : Fin N, j₁ < j₂ ∧
      ((∀ i : Fin h, M i j₁ = M i j₂) ∨ (∀ i : Fin h, M i j₁ = -M i j₂)) := by
  classical
  let S := Finset.univ.filter (fun j : Fin N ↦ u j ≠ 0)
  have hS_eq : hammingNorm u = S.card := by simp [hammingNorm, S]
  have hS_ge : 1 ≤ S.card := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
    exact Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hS_ne1 : S.card ≠ 1 := fun h1 ↦
    mulVec_ne_zero_of_hammingNorm_le_one hh
      (fun j ↦ by rcases hpm ⟨0, hh⟩ j with h | h <;> simp [h]) hu (by omega) hker
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
  obtain ⟨j₁, j₂, hlt, hSj⟩ : ∃ j₁ j₂ : Fin N, j₁ < j₂ ∧ S = {j₁, j₂} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hSab⟩
    · exact ⟨b, a, h, by rw [hSab, Finset.pair_comm]⟩
  have hj₁ : u j₁ ≠ 0 := (Finset.mem_filter.mp (show j₁ ∈ S from hSj ▸ by simp)).2
  have hrow : ∀ i : Fin h, M i j₁ * u j₁ + M i j₂ * u j₂ = 0 := by
    intro i
    have hi := congrFun hker i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    have hsum : ∑ j : Fin N, M i j * u j = ∑ j ∈ S, M i j * u j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
      have huj : u j = 0 := by
        by_contra hne
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [huj, mul_zero]
    rwa [hsum, hSj, Finset.sum_pair hlt.ne] at hi
  let c : ℝ := -(u j₂ / u j₁)
  have hrel : ∀ i : Fin h, M i j₁ = c * M i j₂ := fun i ↦ by
    have hr := hrow i; dsimp [c]; field_simp [hj₁]; linarith
  have hc : c = 1 ∨ c = -1 := by
    have h0 := hrel ⟨0, hh⟩
    rcases hpm ⟨0, hh⟩ j₁ with h1 | h1 <;> rcases hpm ⟨0, hh⟩ j₂ with h2 | h2 <;>
      rw [h1, h2] at h0 <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  refine ⟨j₁, j₂, hlt, ?_⟩
  rcases hc with hc1 | hcm1
  · left; intro i; rw [hrel i, hc1, one_mul]
  · right; intro i; rw [hrel i, hcm1, neg_one_mul]

private lemma measure_row_eq_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P)
    (hXmap : P.map X = TauCeti.Probability.rademacherMeasure)
    (hYmap : P.map Y = TauCeti.Probability.rademacherMeasure)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    P {ω | X ω = s * Y ω} ≤ 2⁻¹ := by
  have hmass : ∀ {Z : Ω → ℝ}, Measurable Z →
      P.map Z = TauCeti.Probability.rademacherMeasure →
      ∀ v : ℝ, v = 1 ∨ v = -1 → P (Z ⁻¹' {v}) = 2⁻¹ := by
    intro Z hZ hZmap v hv
    rw [← Measure.map_apply hZ (MeasurableSet.singleton v), hZmap,
      TauCeti.Probability.rademacherMeasure_singleton v]
    rcases hv with rfl | rfl <;> simp
  have hsub :
      {ω | X ω = s * Y ω} ⊆
        {ω | ¬ (X ω = 1 ∨ X ω = -1)} ∪
          ((X ⁻¹' {1} ∩ Y ⁻¹' {s}) ∪ (X ⁻¹' {-1} ∩ Y ⁻¹' {-s})) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases h : X ω = 1 ∨ X ω = -1
    · right
      rcases h with h1 | hm1
      · left; exact ⟨h1, by simp only [Set.mem_preimage, Set.mem_singleton_iff]
                            rcases hs with rfl | rfl <;> linarith⟩
      · right; exact ⟨hm1, by simp only [Set.mem_preimage, Set.mem_singleton_iff]
                              rcases hs with rfl | rfl <;> linarith⟩
    · exact Or.inl h
  have hnull : P {ω | ¬ (X ω = 1 ∨ X ω = -1)} = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hXmap)
  have hms : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 := hind.measure_inter_preimage_eq_mul {1} {s}
    (MeasurableSet.singleton 1) (MeasurableSet.singleton s)
  have h2 := hind.measure_inter_preimage_eq_mul {-1} {-s}
    (MeasurableSet.singleton (-1)) (MeasurableSet.singleton (-s))
  calc P {ω | X ω = s * Y ω}
      ≤ P ({ω | ¬ (X ω = 1 ∨ X ω = -1)} ∪
          ((X ⁻¹' {1} ∩ Y ⁻¹' {s}) ∪ (X ⁻¹' {-1} ∩ Y ⁻¹' {-s}))) := measure_mono hsub
    _ ≤ P {ω | ¬ (X ω = 1 ∨ X ω = -1)} +
          (P (X ⁻¹' {1} ∩ Y ⁻¹' {s}) + P (X ⁻¹' {-1} ∩ Y ⁻¹' {-s})) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ = 0 + (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹) := by
        rw [hnull, h1, h2, hmass hX hXmap 1 (Or.inl rfl), hmass hX hXmap (-1) (Or.inr rfl),
          hmass hY hYmap s hs, hmass hY hYmap (-s) hms]
    _ = 2⁻¹ := by
        rw [zero_add, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          one_mul]

private lemma measure_inter_row_proportional_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h N : ℕ} {R : Ω → Matrix (Fin h) (Fin N) ℝ}
    (hR : IsIIDRademacherMatrix P R) (j₁ j₂ : Fin N) (s : ℝ) (t : Finset (Fin h)) :
    P (⋂ i ∈ t, {ω | R ω i j₁ = s * R ω i j₂}) =
      ∏ i ∈ t, P {ω | R ω i j₁ = s * R ω i j₂} := by
  have hR' := (isIIDRademacherMatrix_iff P R).mp hR
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih]
    let S : Finset (Fin h × Fin N) := {(i, j₁), (i, j₂)}
    let T : Finset (Fin h × Fin N) := t.biUnion fun i' ↦ {(i', j₁), (i', j₂)}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hpS hpT
      obtain ⟨i', hi't, hp'⟩ := hpT
      rcases hpS with rfl | rfl <;> rcases hp' with h | h <;>
        exact hi (by cases h; exact hi't)
    have hind := hR'.2.1.indepFun_finset S T hST (fun ij ↦ hR'.1 ij.1 ij.2)
    let U : Set (S → ℝ) := {f | f ⟨(i, j₁), by simp [S]⟩ = s * f ⟨(i, j₂), by simp [S]⟩}
    let V : Set (T → ℝ) := ⋂ i' : t,
      {g | g ⟨(i'.1, j₁), Finset.mem_biUnion.mpr ⟨i'.1, i'.2, by simp⟩⟩ =
        s * g ⟨(i'.1, j₂), Finset.mem_biUnion.mpr ⟨i'.1, i'.2, by simp⟩⟩}
    have hU : MeasurableSet U :=
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_const.mul (measurable_pi_apply _))
    have hV : MeasurableSet V :=
      MeasurableSet.iInter fun _ ↦
        measurableSet_eq_fun (measurable_pi_apply _) (measurable_const.mul (measurable_pi_apply _))
    have hpreU :
        (fun ω (p : S) ↦ R ω p.1.1 p.1.2) ⁻¹' U = {ω | R ω i j₁ = s * R ω i j₂} := rfl
    have hpreV :
        (fun ω (q : T) ↦ R ω q.1.1 q.1.2) ⁻¹' V =
          ⋂ i' ∈ t, {ω | R ω i' j₁ = s * R ω i' j₂} := by
      ext ω
      simp [V]
    rw [← hpreU, ← hpreV]
    exact hind.measure_inter_preimage_eq_mul U V hU hV

private lemma measure_cols_proportional_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h N : ℕ} {R : Ω → Matrix (Fin h) (Fin N) ℝ}
    (hR : IsIIDRademacherMatrix P R) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    P {ω | ∀ i : Fin h, R ω i j₁ = s * R ω i j₂} ≤ (2⁻¹ : ℝ≥0∞) ^ h := by
  have heq : {ω | ∀ i : Fin h, R ω i j₁ = s * R ω i j₂} =
      ⋂ i ∈ (Finset.univ : Finset (Fin h)), {ω | R ω i j₁ = s * R ω i j₂} := by
    ext ω; simp
  rw [heq, measure_inter_row_proportional_eq_prod hR j₁ j₂ s Finset.univ]
  have hrow : ∀ i : Fin h, P {ω | R ω i j₁ = s * R ω i j₂} ≤ 2⁻¹ := by
    intro i
    have hR' := (isIIDRademacherMatrix_iff P R).mp hR
    have hind_ij : IndepFun (fun ω ↦ R ω i j₁) (fun ω ↦ R ω i j₂) P :=
      hR'.2.1.indepFun (show (i, j₁) ≠ (i, j₂) from fun h ↦ hne (congrArg Prod.snd h))
    exact measure_row_eq_le_half (hR'.1 i j₁) (hR'.1 i j₂) hind_ij (hR'.2.2 i j₁)
      (hR'.2.2 i j₂) s hs
  calc ∏ i ∈ (Finset.univ : Finset (Fin h)), P {ω | R ω i j₁ = s * R ω i j₂}
      ≤ ∏ _i ∈ (Finset.univ : Finset (Fin h)), (2⁻¹ : ℝ≥0∞) :=
        Finset.prod_le_prod (fun i _ ↦ hrow i)
    _ = (2⁻¹ : ℝ≥0∞) ^ h := by simp

/-- Base case $k = 2$: an $h \times N$ i.i.d. Rademacher matrix with $h \ge 1$ has no nonzero
$2$-sparse vector in its kernel with probability at least
$1 - \binom{N}{2} (1 / 2)^{h - 1}$. -/
theorem measureReal_no_twoSparse_ker_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h N : ℕ} (hh : 1 ≤ h) {R : Ω → Matrix (Fin h) (Fin N) ℝ}
    (hR : IsIIDRademacherMatrix P R) :
    1 - (N.choose 2 : ℝ) * (1 / 2 : ℝ) ^ (h - 1) ≤
      P.real {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ 2 → R ω *ᵥ u ≠ 0} := by
  let E : Set Ω := {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ 2 → R ω *ᵥ u ≠ 0}
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  let B : Fin N × Fin N → Set Ω := fun p ↦
    {ω | ∀ i : Fin h, R ω i p.1 = 1 * R ω i p.2} ∪
      {ω | ∀ i : Fin h, R ω i p.1 = -1 * R ω i p.2}
  let badPM : Set Ω := {ω | ¬ ∀ i j, R ω i j = 1 ∨ R ω i j = -1}
  have hsub : Eᶜ ⊆ badPM ∪ ⋃ p ∈ pairs, B p := by
    intro ω hω
    by_cases hpm : ∀ i j, R ω i j = 1 ∨ R ω i j = -1
    · right
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hω
      obtain ⟨u, hu, hsupp, hker⟩ := hω
      obtain ⟨j₁, j₂, hlt, hcol⟩ := exists_collinear_cols_of_twoSparse_ker hh hpm hu hsupp hker
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (j₁, j₂), hlt⟩) ?_
      rcases hcol with hpos | hneg
      · left; intro i; simpa using hpos i
      · right; intro i; simpa using hneg i
    · exact Or.inl hpm
  have hbadPM : P badPM = 0 := ae_iff.mp (ae_entries_pm_one hR)
  have hB : ∀ p ∈ pairs, P (B p) ≤ (2⁻¹ : ℝ≥0∞) ^ (h - 1) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h1 := measure_cols_proportional_le hR hlt.ne 1 (Or.inl rfl)
    have h2 := measure_cols_proportional_le hR hlt.ne (-1) (Or.inr rfl)
    calc P (B p)
        ≤ P {ω | ∀ i : Fin h, R ω i p.1 = 1 * R ω i p.2} +
            P {ω | ∀ i : Fin h, R ω i p.1 = -1 * R ω i p.2} := measure_union_le _ _
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ h + (2⁻¹ : ℝ≥0∞) ^ h := add_le_add h1 h2
      _ = 2 * (2⁻¹ : ℝ≥0∞) ^ h := (two_mul _).symm
      _ = (2⁻¹ : ℝ≥0∞) ^ (h - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
          rw [Nat.succ_sub_one, pow_succ', ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hEc_le : P Eᶜ ≤ (N.choose 2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (h - 1) := by
    calc P Eᶜ ≤ P (badPM ∪ ⋃ p ∈ pairs, B p) := measure_mono hsub
      _ ≤ P badPM + P (⋃ p ∈ pairs, B p) := measure_union_le _ _
      _ ≤ 0 + ∑ p ∈ pairs, P (B p) := by
          rw [hbadPM]; exact add_le_add le_rfl (measure_biUnion_finset_le pairs B)
      _ ≤ ∑ _p ∈ pairs, (2⁻¹ : ℝ≥0∞) ^ (h - 1) := by rw [zero_add]; exact Finset.sum_le_sum hB
      _ = (N.choose 2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (h - 1) := by simp [pairs, card_lt_pairs N]
  have hEc_real : P.real Eᶜ ≤ (N.choose 2 : ℝ) * (1 / 2 : ℝ) ^ (h - 1) := by
    have hfin : ((N.choose 2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (h - 1)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by simp))
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using
      ENNReal.toReal_mono hfin hEc_le
  have hsum : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    have huniv : P Set.univ ≤ P E + P Eᶜ :=
      (Set.union_compl_self E).symm ▸ measure_union_le E Eᶜ
    simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ)] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P E, measure_ne_top P Eᶜ⟩) huniv
  linarith

private lemma exists_sparse_ker_of_rows_lt {h N k : ℕ} (hhk : h < k) (hkN : k ≤ N)
    (M : Matrix (Fin h) (Fin N) ℝ) :
    ∃ u : Fin N → ℝ, u ≠ 0 ∧ hammingNorm u ≤ k ∧ M *ᵥ u = 0 := by
  classical
  let emb : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun v j ↦ if hj : j.1 < k then v ⟨j.1, hj⟩ else 0
      map_add' := fun v w ↦ by ext j; by_cases hj : j.1 < k <;> simp [hj]
      map_smul' := fun c v ↦ by ext j; by_cases hj : j.1 < k <;> simp [hj] }
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin h → ℝ) := M.mulVecLin.comp emb
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle; omega
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨v, hLv, hv0⟩ := hnot_inj
  refine ⟨emb v, fun hemb ↦ hv0 <| funext fun j ↦ by
      simpa [emb, j.2] using congrFun hemb ⟨j.1, lt_of_lt_of_le j.2 hkN⟩, ?_, hLv⟩
  have hsub : Finset.univ.filter (fun j : Fin N ↦ emb v j ≠ 0) ⊆
      Finset.univ.image (Fin.castLE hkN) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb, LinearMap.coe_mk,
      AddHom.coe_mk] at hj
    have hjk : j.1 < k := by by_contra hge; exact hj (dite_eq_right_iff.mpr fun h ↦ absurd h hge)
    exact Finset.mem_image.mpr ⟨⟨j.1, hjk⟩, Finset.mem_univ _, by ext; rfl⟩
  calc hammingNorm (emb v)
      = (Finset.univ.filter (fun j : Fin N ↦ emb v j ≠ 0)).card := by simp [hammingNorm]
    _ ≤ (Finset.univ.image (Fin.castLE hkN)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

/-- Sharpness via rank-nullity: whenever $h < k \le N$, every $h \times N$ real matrix admits a
nonzero $k$-sparse kernel vector, so the no-$k$-sparse-kernel event has probability $0$. -/
theorem measureReal_no_sparse_ker_eq_zero_of_rows_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {h N k : ℕ} (hhk : h < k) (hkN : k ≤ N)
    (R : Ω → Matrix (Fin h) (Fin N) ℝ) :
    P.real {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → R ω *ᵥ u ≠ 0} = 0 := by
  have hempty :
      {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → R ω *ᵥ u ≠ 0} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨u, hu, hsupp, hker⟩ := exists_sparse_ker_of_rows_lt hhk hkN (R ω)
    exact ⟨u, hu, hsupp, hker⟩
  rw [hempty, measureReal_empty]

/-- Sharpness refuting omission of $\delta < 1$ from the Ferber--Sah--Sawhney--Zhu threshold:
at $\delta = 2$, $\varepsilon = 1/4$, and $\eta = 1/2$, one has $h < k \le N$ for all $h \ge 4$, so
the no-$k$-sparse-kernel probability is $0$ rather than at least $1/2$. -/
theorem not_ferber_sah_sawhney_zhu_without_delta_lt_one :
    ¬ (∃ H₀ : ℕ, ∀ h ≥ H₀,
      let d := Nat.ceil ((2 : ℝ) * (h : ℝ))
      let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
      let k := Nat.floor ((1 - (1 / 4 : ℝ)) * (d : ℝ))
      (1 / 2 : ℝ) ≤ (uniformBoolCubeMeasure (Fin h × Fin N)).real
        {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k →
          rademacherBoolMatrix ω *ᵥ u ≠ 0}) := by
  rintro ⟨H₀, hH⟩
  let h : ℕ := max H₀ 4
  have hh4 : 4 ≤ h := le_max_right H₀ 4
  have hspec := hH h (le_max_left H₀ 4)
  let d : ℕ := Nat.ceil ((2 : ℝ) * (h : ℝ))
  let N : ℕ := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
  let k : ℕ := Nat.floor ((1 - (1 / 4 : ℝ)) * (d : ℝ))
  have hd_eq : d = 2 * h := by
    dsimp [d]
    rw [show (2 : ℝ) * (h : ℝ) = ((2 * h : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  have hhk : h < k := Nat.lt_of_succ_le <| Nat.le_floor <| by
    rw [hd_eq]
    have : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh4
    push_cast; linarith
  have hkd : k ≤ d := Nat.floor_le_of_le (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hdN : d ≤ N := Nat.le_floor <| by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by rw [hd_eq]; exact_mod_cast (by omega : 1 ≤ 2 * h)
    have hrpow : (1 : ℝ) ≤ (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) :=
      Real.one_le_rpow hd1 (by positivity)
    nlinarith
  have hzero := measureReal_no_sparse_ker_eq_zero_of_rows_lt
    (uniformBoolCubeMeasure (Fin h × Fin N)) hhk (le_trans hkd hdN)
    (rademacherBoolMatrix (h := h) (N := N))
  have hspec' :
      (1 / 2 : ℝ) ≤ (uniformBoolCubeMeasure (Fin h × Fin N)).real
        {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k →
          rademacherBoolMatrix ω *ᵥ u ≠ 0} := hspec
  linarith

/-! ### Unconditional Ferber--Sah--Sawhney--Zhu Minimum Distance Proof and Corollaries -/

private lemma isIIDRademacherMatrix_measureReal_no_sparse_ker_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h N k : ℕ}
    {R : Ω → Matrix (Fin h) (Fin N) ℝ} (hR : IsIIDRademacherMatrix P R) :
    P.real {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → R ω *ᵥ u ≠ 0} =
      (uniformBoolCubeMeasure (Fin h × Fin N)).real
        {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k →
          rademacherBoolMatrix ω *ᵥ u ≠ 0} := by
  classical
  have hR' := (isIIDRademacherMatrix_iff P R).mp hR
  let f : ℝ → Bool := fun x ↦ decide (x = 1)
  have hf_meas : Measurable f := by
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hpre : f ⁻¹' s = Set.univ := by
        ext x; cases hbx : f x <;> simp [hbx, ht, hf]
      rw [hpre]; exact MeasurableSet.univ
    · have hpre : f ⁻¹' s = ({1} : Set ℝ) := by
        ext x; change (decide (x = 1) ∈ s) ↔ x = 1
        by_cases hx : x = 1 <;> simp [hx, ht, hf]
      rw [hpre]; exact measurableSet_singleton 1
    · have hpre : f ⁻¹' s = ({1} : Set ℝ)ᶜ := by
        ext x; change (decide (x = 1) ∈ s) ↔ x ≠ 1
        by_cases hx : x = 1 <;> simp [hx, ht, hf]
      rw [hpre]; exact (measurableSet_singleton 1).compl
    · have hpre : f ⁻¹' s = ∅ := by
        ext x; cases hbx : f x <;> simp [hbx, ht, hf]
      rw [hpre]; exact MeasurableSet.empty
  let b : Ω → Fin h × Fin N → Bool := fun ω p ↦ f (R ω p.1 p.2)
  have hb_meas : Measurable b :=
    measurable_pi_iff.mpr fun p ↦ hf_meas.comp (hR'.1 p.1 p.2)
  have hb_ind : iIndepFun (fun (p : Fin h × Fin N) (ω : Ω) ↦ b ω p) P :=
    hR'.2.1.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hb_map (p : Fin h × Fin N) :
      P.map (fun ω ↦ b ω p) = Measure.uniformOfFinset (Finset.univ : Finset Bool) := by
    rw [Measure.ext_iff_singleton]
    have hcard2 : ((Finset.univ : Finset Bool).card : ℝ≥0∞) = 2 := by simp
    have hbp_meas : Measurable (fun ω ↦ b ω p) := hf_meas.comp (hR'.1 p.1 p.2)
    have h1 : (P.map (fun ω ↦ b ω p)) {true} = 2⁻¹ := by
      have hpre : (fun ω ↦ b ω p) ⁻¹' {true} = (fun ω ↦ R ω p.1 p.2) ⁻¹' {1} := by
        ext ω; simp [b, f]
      rw [Measure.map_apply hbp_meas (measurableSet_singleton true), hpre,
        ← Measure.map_apply (hR'.1 p.1 p.2) (measurableSet_singleton 1), hR'.2.2 p.1 p.2,
        TauCeti.Probability.rademacherMeasure_singleton 1]
      simp
    have h0 : (P.map (fun ω ↦ b ω p)) {false} = 2⁻¹ := by
      have htot : (P.map (fun ω ↦ b ω p)) {true} + (P.map (fun ω ↦ b ω p)) {false} = 1 := by
        rw [Measure.map_apply hbp_meas (measurableSet_singleton true),
          Measure.map_apply hbp_meas (measurableSet_singleton false),
          ← measure_union (Disjoint.preimage _ (by simp))
            (hbp_meas (measurableSet_singleton false)),
          ← Set.preimage_union,
          show ({true} ∪ {false} : Set Bool) = Set.univ by ext x; cases x <;> simp,
          Set.preimage_univ, measure_univ]
      rw [h1] at htot
      have h21 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      exact (ENNReal.add_right_inj (by simp : (2⁻¹ : ℝ≥0∞) ≠ ⊤)).mp (htot.trans h21.symm)
    have hcard_eq_one {q : Bool → Prop} {dec : DecidablePred q} (y : Bool)
        (hq : ∀ x, q x ↔ x = y) : (@Finset.filter Bool q dec Finset.univ).card = 1 := by
      rw [show @Finset.filter Bool q dec Finset.univ = {y} from Finset.ext fun x ↦ by simp [hq],
        Finset.card_singleton]
    rintro (_ | _)
    · rw [Measure.uniformOfFinset_apply, hcard2, h0, hcard_eq_one false (by simp)]
      simp [one_div]
    · rw [Measure.uniformOfFinset_apply, hcard2, h1, hcard_eq_one true (by simp)]
      simp [one_div]
  have hpi : P.map b = uniformBoolCubeMeasure (Fin h × Fin N) := by
    have hpi_eq : P.map b = Measure.pi fun p ↦ P.map (fun ω ↦ b ω p) :=
      hb_ind.map_fun_eq_pi_map fun p ↦ (hf_meas.comp (hR'.1 p.1 p.2)).aemeasurable
    rw [uniformBoolCubeMeasure_def, hpi_eq]
    exact congrArg Measure.pi (funext hb_map)
  let E_bool : Set (Fin h × Fin N → Bool) :=
    {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → rademacherBoolMatrix ω *ᵥ u ≠ 0}
  have hE_ae :
      {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → R ω *ᵥ u ≠ 0} =ᵐ[P]
        b ⁻¹' E_bool := by
    filter_upwards [ae_entries_pm_one hR] with ω hω
    have hmat : R ω = rademacherBoolMatrix (b ω) := by
      ext i j
      rcases hω i j with h1 | hm1
      · simp [b, f, h1]
      · simp [b, f, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
    simp [E_bool, hmat]
  rw [measureReal_congr hE_ae, measureReal_def,
    ← Measure.map_apply hb_meas MeasurableSet.of_discrete, hpi, measureReal_def]

private lemma exists_minimal_support_ker_of_ker {h N k : ℕ} (hh : 1 ≤ h)
    {ω : Fin h × Fin N → Bool}
    (hker : ∃ u : Fin N → ℝ, u ≠ 0 ∧ hammingNorm u ≤ k ∧ rademacherBoolMatrix ω *ᵥ u = 0) :
    (∃ u : Fin N → ℝ, u ≠ 0 ∧ hammingNorm u ≤ 2 ∧ rademacherBoolMatrix ω *ᵥ u = 0) ∨
      ∃ s ∈ Finset.Icc 3 k, ω ∈ minimalSupportKerEvent h N s := by
  classical
  let M := rademacherBoolMatrix ω
  let T : Finset ℕ := (Finset.range (k + 1)).filter fun m ↦
    ∃ u : Fin N → ℝ, u ≠ 0 ∧ hammingNorm u = m ∧ M *ᵥ u = 0
  have hT_ne : T.Nonempty := by
    obtain ⟨u, hu0, huk, hMu⟩ := hker
    exact ⟨hammingNorm u, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le huk), u, hu0, rfl, hMu⟩⟩
  let s : ℕ := T.min' hT_ne
  have hs_mem := Finset.min'_mem T hT_ne
  have hs_le_k : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
  obtain ⟨u, hu0, hu_hamm, hMu⟩ := (Finset.mem_filter.mp hs_mem).2
  have hs_ne1 : s ≠ 1 := fun h1 ↦
    mulVec_ne_zero_of_hammingNorm_le_one hh
      (fun j ↦ by simp [M, rademacherBoolMatrix_apply]; split_ifs <;> norm_num)
      hu0 (by omega) hMu
  have hs_ge1 : 1 ≤ s := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu0
    have hcard : 1 ≤ (Finset.univ.filter fun j : Fin N ↦ u j ≠ 0).card :=
      Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    change 1 ≤ T.min' hT_ne
    rw [← hu_hamm]; simpa [hammingNorm] using hcard
  rcases Nat.lt_or_ge s 3 with hs_lt3 | hs_ge3
  · left; exact ⟨u, hu0, by omega, hMu⟩
  · right
    let S : Finset (Fin N) := Finset.univ.filter fun j ↦ u j ≠ 0
    have hS : S.card = s := by simpa [hammingNorm, S] using hu_hamm
    refine ⟨s, Finset.mem_Icc.mpr ⟨hs_ge3, hs_le_k⟩, ?_⟩
    rw [mem_minimalSupportKerEvent_iff]
    refine ⟨S, hS, fun j ↦ u (S.orderEmbOfFin hS j), ?_, ?_, ?_⟩
    · intro hz
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu0
      have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
      obtain ⟨idx, hidx⟩ := (S.orderIsoOfFin hS).surjective ⟨j₀, hj₀S⟩
      have hval : S.orderEmbOfFin hS idx = j₀ := congrArg Subtype.val hidx
      exact hj₀ (hval ▸ congrFun hz idx)
    · intro v hv0 hMv j
      by_contra hvj0
      let v' : Fin N → ℝ := fun n ↦
        if hn : n ∈ S then v ((S.orderIsoOfFin hS).symm ⟨n, hn⟩) else 0
      have hv'val (x : Fin s) : v' (S.orderEmbOfFin hS x) = v x := by
        dsimp [v']
        split_ifs with hmem
        · exact congrArg v ((S.orderIsoOfFin hS).symm_apply_eq.mpr rfl)
        · exact absurd (Finset.orderEmbOfFin_mem S hS x) hmem
      have hv'0 : v' ≠ 0 := by
        obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hv0
        intro hz; apply hidx
        simpa [hv'val idx] using congrFun hz (S.orderEmbOfFin hS idx)
      have hMv' : M *ᵥ v' = 0 := by
        ext i; simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hsub_sum :
            ∑ n : Fin N, rademacherBoolMatrix ω i n * v' n =
              ∑ n ∈ S, rademacherBoolMatrix ω i n * v' n := by
          symm
          exact Finset.sum_subset (Finset.subset_univ S) fun n _ hn ↦ by
            have h0 : v' n = 0 := by dsimp [v']; split_ifs; simp_all
            rw [h0, mul_zero]
        rw [hsub_sum, ← Finset.sum_coe_sort S,
          ← (S.orderIsoOfFin hS).toEquiv.sum_comp (fun x : S ↦
            rademacherBoolMatrix ω i x.1 * v' x.1)]
        have hcoe (x : Fin s) :
            ((S.orderIsoOfFin hS).toEquiv x : Fin N) = S.orderEmbOfFin hS x := rfl
        have hmv := congrFun hMv i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hmv
        rw [← hmv]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hcoe x, hv'val x, rademacherBoolMatrix_apply]
      have hv'_supp : Finset.univ.filter (fun n : Fin N ↦ v' n ≠ 0) ⊆
          S.erase (S.orderEmbOfFin hS j) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        have hnS : n ∈ S := by
          by_contra hns
          exact hn (by dsimp [v']; split_ifs; simp_all)
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hnS⟩
        have hv'n : v' n = v j := by
          dsimp [v']; split_ifs
          exact congrArg v ((S.orderIsoOfFin hS).symm_apply_eq.mpr (Subtype.ext heq))
        exact hn (hv'n.trans hvj0)
      have hv'_hamm : hammingNorm v' < s := by
        have hlt_card : (S.erase (S.orderEmbOfFin hS j)).card < s := by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS j), hS]; omega
        rw [show hammingNorm v' = (Finset.univ.filter fun n : Fin N ↦ v' n ≠ 0).card by
          simp [hammingNorm]]
        exact (Finset.card_le_card hv'_supp).trans_lt hlt_card
      have hlt_le : s ≤ hammingNorm v' := Finset.min'_le T (hammingNorm v') <|
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hv'_hamm.le.trans hs_le_k)),
          v', hv'0, rfl, hMv'⟩
      omega
    · ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
      have hi := congrFun hMu i
      simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      have hsub_sum :
          ∑ n : Fin N, rademacherBoolMatrix ω i n * u n =
            ∑ n ∈ S, rademacherBoolMatrix ω i n * u n := by
        symm
        exact Finset.sum_subset (Finset.subset_univ S) fun n _ hn ↦ by
          have hun : u n = 0 := by
            by_contra hne; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hne⟩)
          rw [hun, mul_zero]
      rw [hsub_sum, ← Finset.sum_coe_sort S,
        ← (S.orderIsoOfFin hS).toEquiv.sum_comp (fun x : S ↦
          rademacherBoolMatrix ω i x.1 * u x.1)] at hi
      rw [← hi]
      have hcoe (x : Fin s) :
          ((S.orderIsoOfFin hS).toEquiv x : Fin N) = S.orderEmbOfFin hS x := rfl
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hcoe x, rademacherBoolMatrix_apply]

/-- **Ferber--Sah--Sawhney--Zhu random Rademacher kernel minimum distance threshold**
(A. Ferber, A. Sah, M. Sawhney, and Y. Zhu (2023), *Sparse recovery properties of discrete
random matrices*, *Combinatorics, Probability and Computing* 32(2), 316--325, Theorem 1.2(1)).
For any fixed $\varepsilon, \delta \in (0, 1)$ and $\eta > 0$, for all sufficiently large
$h \in \mathbb{N}$ with $d = \lceil \delta h \rceil$,
$N = \lfloor d \cdot d^{h / (2 d)} \rfloor$ (the largest integer satisfying
$h \ge d \log_{\sqrt{d}}(N / d)$), and $k = \lfloor (1 - \varepsilon) d \rfloor$, any
$h \times N$ i.i.d. Rademacher matrix $R$ over any probability space $(\Omega, P)$ has no
nonzero $k$-sparse vector in its kernel with probability at least $1 - \eta$. -/
theorem ferber_sah_sawhney_zhu_rademacher_kernel_minDist.{u}
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ h ≥ H₀,
      let d := Nat.ceil (δ * (h : ℝ))
      let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
      let k := Nat.floor ((1 - ε) * (d : ℝ))
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {R : Ω → Matrix (Fin h) (Fin N) ℝ},
        IsIIDRademacherMatrix P R →
        1 - η ≤ P.real {ω | ∀ u : Fin N → ℝ, u ≠ 0 →
          hammingNorm u ≤ k → R ω *ᵥ u ≠ 0} := by
  obtain ⟨H_small, hH_small⟩ :=
    uniformBoolCubeMeasure_real_iUnion_smallSupport_ker_le hδ0 hδ1 hη
  obtain ⟨H_large, hH_large⟩ :=
    uniformBoolCubeMeasure_real_iUnion_largeSupport_ker_le hε0 hε1 hδ0 hδ1 hη
  let c₀ : ℝ := min (1 / 20 : ℝ) (δ / (8 * (2 * δ + 1)))
  let M₂ : ℕ := 2 * Nat.ceil (1 + 1 / δ) + 1
  let H₁ := Nat.ceil (2 / (1 - δ))
  let H₂ := Nat.ceil (2 / δ)
  let H₃ := Nat.ceil (8 * (2 ^ (M₂ + 1) * ((M₂ + 1).factorial : ℝ)) / η)
  refine ⟨max 100 (max H_small (max H_large (max H₁ (max H₂ H₃)))), fun h hh Ω _ P _ R hR ↦ ?_⟩
  have h100 : 100 ≤ h := le_trans (le_max_left _ _) hh
  have hh_rest1 := le_trans (le_max_right _ _) hh
  have hh_small : H_small ≤ h := le_trans (le_max_left _ _) hh_rest1
  have hh_rest2 := le_trans (le_max_right _ _) hh_rest1
  have hh_large : H_large ≤ h := le_trans (le_max_left _ _) hh_rest2
  have hh_rest3 := le_trans (le_max_right _ _) hh_rest2
  have hh₁ : H₁ ≤ h := le_trans (le_max_left _ _) hh_rest3
  have hh_rest4 := le_trans (le_max_right _ _) hh_rest3
  have hh₂ : H₂ ≤ h := le_trans (le_max_left _ _) hh_rest4
  have hh₃ : H₃ ≤ h := le_trans (le_max_right _ _) hh_rest4
  have h_1δ : (2 : ℝ) ≤ (1 - δ) * (h : ℝ) := by
    linarith [(div_le_iff₀ (sub_pos.mpr hδ1)).mp (Nat.ceil_le.mp hh₁)]
  have h_δ2 : (2 : ℝ) ≤ δ * (h : ℝ) := by
    linarith [(div_le_iff₀ hδ0).mp (Nat.ceil_le.mp hh₂)]
  have h_H₃ : 8 * (2 ^ (M₂ + 1) * ((M₂ + 1).factorial : ℝ)) ≤ η * (h : ℝ) := by
    linarith [(div_le_iff₀ hη).mp (Nat.ceil_le.mp hh₃)]
  let d := Nat.ceil (δ * (h : ℝ))
  let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
  let k := Nat.floor ((1 - ε) * (d : ℝ))
  let s₀ := Nat.floor (c₀ * (h : ℝ))
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hd_ge1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hd_ge_δh : δ * (h : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le_h : d ≤ h := Nat.ceil_le.mpr (by linarith)
  have hN_le_rpow : (N : ℝ) ≤ (h : ℝ) ^ (1 + 1 / (2 * δ)) := by
    have hN_le : (N : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) :=
      Nat.floor_le (by positivity)
    have hpow_exp : (h : ℝ) / (2 * (d : ℝ)) ≤ 1 / (2 * δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hd_le_h
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
    have h2 : (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) ≤ (h : ℝ) ^ (1 / (2 * δ)) :=
      (Real.rpow_le_rpow_of_exponent_le hd1 hpow_exp).trans
        (Real.rpow_le_rpow (by positivity) h1 (by positivity))
    calc (N : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) := hN_le
      _ ≤ (h : ℝ) * (h : ℝ) ^ (1 / (2 * δ)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (h : ℝ) ^ (1 + 1 / (2 * δ)) := by rw [Real.rpow_add hh_pos, Real.rpow_one]
  rw [isIIDRademacherMatrix_measureReal_no_sparse_ker_eq P hR]
  let μCube := uniformBoolCubeMeasure (Fin h × Fin N)
  let E_good : Set (Fin h × Fin N → Bool) :=
    {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → rademacherBoolMatrix ω *ᵥ u ≠ 0}
  let E_fail : Set (Fin h × Fin N → Bool) := E_goodᶜ
  let E_two : Set (Fin h × Fin N → Bool) :=
    {ω | ∃ u : Fin N → ℝ, u ≠ 0 ∧ hammingNorm u ≤ 2 ∧ rademacherBoolMatrix ω *ᵥ u = 0}
  have hfail_sub : E_fail ⊆
      E_two ∪ (⋃ s ∈ Finset.Icc 3 s₀, minimalSupportKerEvent h N s) ∪
        (⋃ s ∈ Finset.Icc (s₀ + 1) k, minimalSupportKerEvent h N s) := by
    intro ω hω
    simp only [E_fail, E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨u, hu, hsupp, hker⟩ := hω
    rcases exists_minimal_support_ker_of_ker hh1 ⟨u, hu, hsupp, hker⟩ with h2 | ⟨s, hsI, hmin⟩
    · exact Or.inl (Or.inl h2)
    · have hs_bounds := Finset.mem_Icc.mp hsI
      by_cases hs_mid : s ≤ s₀
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs_bounds.1, hs_mid⟩,
          hmin⟩))
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, hs_bounds.2⟩, hmin⟩)
  have hE_two_le : μCube.real E_two ≤ η / 4 := by
    have h2 := measureReal_no_twoSparse_ker_ge (uniformBoolCubeMeasure (Fin h × Fin N)) hh1
      (isIIDRademacherMatrix_uniformBoolCube h N)
    have hcompl : μCube.real E_two ≤ (N.choose 2 : ℝ) * (1 / 2 : ℝ) ^ (h - 1) := by
      have h1 : μCube.real E_two + μCube.real E_twoᶜ = 1 := by
        rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
          (measure_ne_top _ _), measure_add_measure_compl MeasurableSet.of_discrete, measure_univ,
          ENNReal.toReal_one]
      have hE_eq :
          E_twoᶜ = {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ 2 →
            rademacherBoolMatrix ω *ᵥ u ≠ 0} := by
        ext ω; simp [E_two]
      have h2' : 1 - (N.choose 2 : ℝ) * (1 / 2 : ℝ) ^ (h - 1) ≤ μCube.real E_twoᶜ := by
        rw [hE_eq]; exact h2
      linarith
    have hchoose2 : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow N 2
    have hN_pow : (N : ℝ) ^ 2 ≤ (h : ℝ) ^ M₂ := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_rpow 2
      have hexp : 2 * (1 + 1 / (2 * δ)) ≤ (M₂ : ℝ) := by
        have hceil := Nat.le_ceil (1 + 1 / δ)
        have hhalf : 1 / (2 * δ) ≤ 1 / δ :=
          div_le_div_of_nonneg_left zero_le_one hδ0 (by linarith)
        push_cast [M₂]; linarith
      calc (N : ℝ) ^ 2 ≤ ((h : ℝ) ^ (1 + 1 / (2 * δ))) ^ 2 := h1
        _ = (h : ℝ) ^ (2 * (1 + 1 / (2 * δ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; ring_nf
        _ ≤ (h : ℝ) ^ (M₂ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh1) hexp
        _ = (h : ℝ) ^ M₂ := Real.rpow_natCast _ _
    have hbound := pow_mul_half_pow_le (M := M₂) hh1
    have hfin : 2 * ((2 ^ (M₂ + 1) * ((M₂ + 1).factorial : ℝ)) / (h : ℝ)) ≤ η / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ hh_pos (by norm_num : (0 : ℝ) < 4)]
      calc 2 * (2 ^ (M₂ + 1) * ((M₂ + 1).factorial : ℝ)) * 4
          = 8 * (2 ^ (M₂ + 1) * ((M₂ + 1).factorial : ℝ)) := by ring
        _ ≤ η * (h : ℝ) := h_H₃
    have hcomb : (N.choose 2 : ℝ) * (1 / 2 : ℝ) ^ (h - 1) ≤
        2 * ((h : ℝ) ^ M₂ * (1 / 2 : ℝ) ^ h) := by
      have hch_h : (N.choose 2 : ℝ) ≤ (h : ℝ) ^ M₂ := hchoose2.trans hN_pow
      have heq : (1 / 2 : ℝ) ^ (h - 1) = 2 * (1 / 2 : ℝ) ^ h := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        rw [Nat.succ_sub_one, pow_succ']; ring
      rw [heq]
      calc (N.choose 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ h)
          = 2 * ((N.choose 2 : ℝ) * (1 / 2 : ℝ) ^ h) := by ring
        _ ≤ 2 * ((h : ℝ) ^ M₂ * (1 / 2 : ℝ) ^ h) := by gcongr
    exact hcompl.trans (hcomb.trans ((mul_le_mul_of_nonneg_left hbound zero_le_two).trans hfin))
  have hE_small_le :
      μCube.real (⋃ s ∈ Finset.Icc 3 s₀, minimalSupportKerEvent h N s) ≤ η / 4 := by
    simpa [μCube, s₀, c₀, d, N] using hH_small h hh_small
  have hE_large_le :
      μCube.real (⋃ s ∈ Finset.Icc (s₀ + 1) k, minimalSupportKerEvent h N s) ≤ η / 4 := by
    simpa [μCube, s₀, c₀, d, N, k] using hH_large h hh_large
  have hE_fail_le : μCube.real E_fail ≤ η := by
    calc μCube.real E_fail
        ≤ μCube.real (E_two ∪ (⋃ s ∈ Finset.Icc 3 s₀, minimalSupportKerEvent h N s) ∪
            (⋃ s ∈ Finset.Icc (s₀ + 1) k, minimalSupportKerEvent h N s)) :=
          measureReal_mono hfail_sub (measure_ne_top _ _)
      _ ≤ μCube.real (E_two ∪ (⋃ s ∈ Finset.Icc 3 s₀, minimalSupportKerEvent h N s)) +
            μCube.real (⋃ s ∈ Finset.Icc (s₀ + 1) k, minimalSupportKerEvent h N s) :=
          measureReal_union_le _ _
      _ ≤ (μCube.real E_two +
            μCube.real (⋃ s ∈ Finset.Icc 3 s₀, minimalSupportKerEvent h N s)) +
            μCube.real (⋃ s ∈ Finset.Icc (s₀ + 1) k, minimalSupportKerEvent h N s) :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ η / 4 + η / 4 + η / 4 := add_le_add (add_le_add hE_two_le hE_small_le) hE_large_le
      _ ≤ η := by linarith
  have hsum : μCube.real E_good + μCube.real E_fail = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), measure_add_measure_compl MeasurableSet.of_discrete, measure_univ,
      ENNReal.toReal_one]
  change 1 - η ≤ μCube.real E_good
  linarith

/-- Exact finite counting probability form of the Ferber--Sah--Sawhney--Zhu kernel minimum distance
threshold over the discrete hypercube `Fin h → Fin N → Bool`. -/
theorem ferber_sah_sawhney_zhu_rademacher_kernel_minDist_boolCube
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ h ≥ H₀,
      let d := Nat.ceil (δ * (h : ℝ))
      let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
      let k := Nat.floor ((1 - ε) * (d : ℝ))
      1 - η ≤
        ((@Finset.filter (Fin h → Fin N → Bool)
          (fun R ↦ ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k →
            Matrix.of (fun i j ↦ if R i j then (1 : ℝ) else -1) *ᵥ u ≠ 0)
          (Classical.decPred _) Finset.univ).card : ℝ) /
          (Fintype.card (Fin h → Fin N → Bool) : ℝ) := by
  classical
  obtain ⟨H₀, hH⟩ := ferber_sah_sawhney_zhu_rademacher_kernel_minDist.{0} hε0 hε1 hδ0 hδ1 hη
  refine ⟨H₀, fun h hh ↦ ?_⟩
  let d := Nat.ceil (δ * (h : ℝ))
  let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
  let k := Nat.floor ((1 - ε) * (d : ℝ))
  have hprob := hH h hh (uniformBoolCubeMeasure (Fin h × Fin N))
    (isIIDRademacherMatrix_uniformBoolCube h N)
  let S₁ : Finset (Fin h × Fin N → Bool) := Finset.univ.filter fun ω ↦
    ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → rademacherBoolMatrix ω *ᵥ u ≠ 0
  let S₂ : Finset (Fin h → Fin N → Bool) := @Finset.filter (Fin h → Fin N → Bool)
    (fun R ↦ ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k →
      Matrix.of (fun i j ↦ if R i j then (1 : ℝ) else -1) *ᵥ u ≠ 0)
    (Classical.decPred _) Finset.univ
  have hS₁_coe : (S₁ : Set (Fin h × Fin N → Bool)) =
      {ω | ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → rademacherBoolMatrix ω *ᵥ u ≠ 0} := by
    ext ω; simp [S₁]
  have hcard_eq : S₁.card = S₂.card :=
    Finset.card_bij (fun ω _ i j ↦ ω (i, j))
      (fun ω hω ↦ by simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ,
        true_and] at hω ⊢; exact hω)
      (fun _ _ _ _ heq ↦ funext fun ⟨i, j⟩ ↦ congrFun (congrFun heq i) j)
      (fun R hR ↦ ⟨fun p ↦ R p.1 p.2, by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢; exact hR, rfl⟩)
  have hdenom :
      ((2 : ℝ) ^ Fintype.card (Fin h × Fin N)) = (Fintype.card (Fin h → Fin N → Bool) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rw [mul_comm, pow_mul]
  rwa [← hS₁_coe, uniformBoolCubeMeasure_real_finset, hcard_eq, hdenom] at hprob

private lemma linearIndependent_cols_of_no_sparse_ker {h N k : ℕ}
    {M : Matrix (Fin h) (Fin N) ℝ}
    (hker : ∀ u : Fin N → ℝ, u ≠ 0 → hammingNorm u ≤ k → M *ᵥ u ≠ 0)
    (s : Finset (Fin N)) (hs : s.card ≤ k) :
    LinearIndependent ℝ (fun j : s ↦ M.col j.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let u : Fin N → ℝ := fun j ↦ if hj : j ∈ s then g ⟨j, hj⟩ else 0
  have hMu : M *ᵥ u = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : ∑ j : Fin N, M i j * u j = ∑ j ∈ s, M i j * u j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [u, hj]
    rw [hsum, ← Finset.sum_attach s (fun j ↦ M i j * u j)]
    have hgi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Pi.zero_apply] at hgi
    rw [← hgi]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [u, j.2, mul_comm]
  have hsupp : hammingNorm u ≤ k := by
    have hsub : Finset.univ.filter (fun j : Fin N ↦ u j ≠ 0) ⊆ s := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, u] at hj
      by_contra hjs; exact hj (dite_eq_right_iff.mpr fun h ↦ absurd h hjs)
    rw [show hammingNorm u = (Finset.univ.filter (fun j : Fin N ↦ u j ≠ 0)).card by
      simp [hammingNorm]]
    exact (Finset.card_le_card hsub).trans hs
  have hu0 : u = 0 := by by_contra hne; exact hker u hne hsupp hMu
  intro j; simpa [u, j.2] using congrFun hu0 j.1

/-- Kruskal-rank (column linear independence) form of the Ferber--Sah--Sawhney--Zhu threshold:
every subset of at most $k = \lfloor (1 - \varepsilon) d \rfloor$ columns of an $h \times N$ i.i.d.
Rademacher matrix is linearly independent over $\mathbb{R}$ with probability at least $1 - \eta$. -/
theorem ferber_sah_sawhney_zhu_rademacher_kernel_linearIndependent.{u}
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ h ≥ H₀,
      let d := Nat.ceil (δ * (h : ℝ))
      let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
      let k := Nat.floor ((1 - ε) * (d : ℝ))
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {R : Ω → Matrix (Fin h) (Fin N) ℝ},
        IsIIDRademacherMatrix P R →
        1 - η ≤ P.real {ω | ∀ s : Finset (Fin N), s.card ≤ k →
          LinearIndependent ℝ (fun j : s ↦ (R ω).col j.1)} := by
  obtain ⟨H₀, hH⟩ := ferber_sah_sawhney_zhu_rademacher_kernel_minDist.{u} hε0 hε1 hδ0 hδ1 hη
  refine ⟨H₀, fun h hh Ω _ P _ R hR ↦ ?_⟩
  have hprob := hH h hh P hR
  refine hprob.trans (measureReal_mono ?_)
  intro ω hω s hs
  exact linearIndependent_cols_of_no_sparse_ker hω s hs

end PaperLib.ProbabilityTheory
