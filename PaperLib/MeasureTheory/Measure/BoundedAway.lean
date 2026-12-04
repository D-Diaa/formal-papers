module

public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.MeasureTheory.Measure.Real

/-!
# Measures Bounded Away from Zero, Atom Characterizations, and Monotone Sierpiński Chains

This module develops measures bounded away from zero on arbitrary measurable spaces, connects them
to pure atomicity and finiteness of pairwise disjoint families of atoms, establishes sharp
intersection–difference and subset characterizations of measure atoms and mutual singularity, and
constructs monotone continuum-valued Sierpiński chains on finite-measure atomless sets.

## Main declarations

- `MeasureTheory.IsBoundedAwayFromZero`, `MeasureTheory.isBoundedAwayFromZero_def`,
  `MeasureTheory.isBoundedAwayFromZero_iff`, `MeasureTheory.isBoundedAwayFromZero_iff_real`:
  measures bounded away from zero and their real-valued characterization on finite measure spaces.
- `MeasureTheory.isBoundedAwayFromZero_zero`, `MeasureTheory.IsBoundedAwayFromZero.restrict`,
  `MeasureTheory.IsBoundedAwayFromZero.smul`, `MeasureTheory.isBoundedAwayFromZero_dirac`:
  closure and basic examples of measures bounded away from zero.
- `MeasureTheory.IsAtomless.not_isBoundedAwayFromZero`,
  `MeasureTheory.IsBoundedAwayFromZero.isPurelyAtomic`,
  `MeasureTheory.IsBoundedAwayFromZero.atomlessPart_eq_zero`:
  exclusion for nonzero atomless measures and unconditional pure atomicity.
- `MeasureTheory.IsPurelyAtomic.exists_isAtom_measure_lt`,
  `MeasureTheory.IsPurelyAtomic.exists_seq_atoms_of_not_isBoundedAwayFromZero`,
  `MeasureTheory.isBoundedAwayFromZero_iff_isPurelyAtomic_and_finite_atoms`:
  arbitrarily small atoms, pairwise disjoint shrinking-atom sequences, and the exact
  characterization on finite measure spaces.
- `MeasureTheory.Measure.isAtom_iff_inter_sdiff`,
  `MeasureTheory.Measure.mutuallySingular_iff_forall_exists_subset`:
  finite-mass atom splitting characterization and $\sigma$-finite subset characterization of mutual
  singularity.
- `MeasureTheory.IsAtomless.exists_monotone_measure_eq_real`:
  monotone Sierpiński continuum chains indexed by $[0, \mu(E)] \subseteq \mathbb{R}$.
- `MeasureTheory.isBoundedAwayFromZero_dirac_zero_real`,
  `MeasureTheory.exists_isBoundedAwayFromZero_and_ne_zero_real`,
  `MeasureTheory.not_isBoundedAwayFromZero_volume_restrict_Icc_real`,
  `MeasureTheory.not_isBoundedAwayFromZero_volume_real`,
  `MeasureTheory.geometricAtomicMeasure`,
  `MeasureTheory.geometricAtomicMeasure_def`,
  `MeasureTheory.geometricAtomicMeasure_singleton`,
  `MeasureTheory.geometricAtomicMeasure_apply`,
  `MeasureTheory.instIsProbabilityMeasureGeometricAtomicMeasure`,
  `MeasureTheory.isAtom_singleton_geometricAtomicMeasure`,
  `MeasureTheory.instIsPurelyAtomicGeometricAtomicMeasure`,
  `MeasureTheory.not_isBoundedAwayFromZero_geometricAtomicMeasure`,
  `MeasureTheory.not_isAtom_iff_inter_sdiff_top_smul_volume_Icc_real`,
  `MeasureTheory.not_mutuallySingular_count_volume_restrict_Icc_real`:
  concrete witnesses and hypothesis-sharpness counterexamples.
-/

@[expose] public section

open Set Filter Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BoundedAwayDefinitions

variable {X : Type*} [MeasurableSpace X]

/-- A measure $\mu$ on a measurable space $X$ is bounded away from zero if there exists $r > 0$ in
$\mathbb{R}_{\ge 0}$ such that every measurable set $A$ satisfies either $\mu(A) = 0$ or
$r \le \mu(A)$. -/
def IsBoundedAwayFromZero (μ : Measure X) : Prop :=
  ∃ r : ℝ≥0, 0 < r ∧ ∀ ⦃A : Set X⦄, MeasurableSet A → μ A = 0 ∨ (r : ℝ≥0∞) ≤ μ A

/-- Definitional unfolding of `MeasureTheory.IsBoundedAwayFromZero`. -/
theorem isBoundedAwayFromZero_def (μ : Measure X) :
    IsBoundedAwayFromZero μ ↔
      ∃ r : ℝ≥0, 0 < r ∧ ∀ ⦃A : Set X⦄, MeasurableSet A → μ A = 0 ∨ (r : ℝ≥0∞) ≤ μ A :=
  Iff.rfl

/-- Defining characterization of `MeasureTheory.IsBoundedAwayFromZero`. -/
@[simp, grind =]
theorem isBoundedAwayFromZero_iff {μ : Measure X} :
    IsBoundedAwayFromZero μ ↔
      ∃ r : ℝ≥0, 0 < r ∧ ∀ ⦃A : Set X⦄, MeasurableSet A → μ A = 0 ∨ (r : ℝ≥0∞) ≤ μ A :=
  Iff.rfl

/-- Real-valued characterization of `MeasureTheory.IsBoundedAwayFromZero` for finite measures:
$\mu$ is bounded away from zero iff there exists a real $r > 0$ such that every measurable set $A$
satisfies $\mu_{\mathbb{R}}(A) = 0$ or $r \le \mu_{\mathbb{R}}(A)$. -/
theorem isBoundedAwayFromZero_iff_real {μ : Measure X} [IsFiniteMeasure μ] :
    IsBoundedAwayFromZero μ ↔
      ∃ r : ℝ, 0 < r ∧ ∀ ⦃A : Set X⦄, MeasurableSet A → μ.real A = 0 ∨ r ≤ μ.real A := by
  rw [isBoundedAwayFromZero_iff]
  refine ⟨fun ⟨r, hr, hbound⟩ ↦ ⟨r, hr, fun A hA ↦ ?_⟩, fun ⟨r, hr, hbound⟩ ↦ ?_⟩
  · refine (hbound hA).imp (fun h0 ↦ by simp [measureReal_def, h0]) fun hle ↦ ?_
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top μ A) hle
  · refine ⟨Real.toNNReal r, Real.toNNReal_pos.mpr hr, fun A hA ↦ (hbound hA).imp
      (fun h0 ↦ (measureReal_eq_zero_iff (measure_ne_top μ A)).mp h0) fun hle ↦ ?_⟩
    rw [← ofReal_measureReal (measure_ne_top μ A)]
    exact ENNReal.ofReal_le_ofReal hle

/-- The zero measure is bounded away from zero. -/
theorem isBoundedAwayFromZero_zero : IsBoundedAwayFromZero (0 : Measure X) :=
  ⟨1, zero_lt_one, fun _ _ ↦ Or.inl rfl⟩

/-- Restricting a measure bounded away from zero to a measurable set yields a measure bounded away
from zero. -/
theorem IsBoundedAwayFromZero.restrict {μ : Measure X} (h : IsBoundedAwayFromZero μ) {S : Set X}
    (hS : MeasurableSet S) : IsBoundedAwayFromZero (μ.restrict S) := by
  obtain ⟨r, hr, hbound⟩ := isBoundedAwayFromZero_iff.mp h
  refine isBoundedAwayFromZero_iff.mpr ⟨r, hr, fun A hA ↦ ?_⟩
  rw [Measure.restrict_apply hA]
  exact hbound (hA.inter hS)

/-- Scaling a measure bounded away from zero by $c \in \mathbb{R}_{\ge 0}$ yields a measure bounded
away from zero. -/
theorem IsBoundedAwayFromZero.smul {μ : Measure X} (h : IsBoundedAwayFromZero μ) (c : ℝ≥0) :
    IsBoundedAwayFromZero (c • μ) := by
  rcases eq_zero_or_pos c with rfl | hc
  · simpa using isBoundedAwayFromZero_zero (X := X)
  · obtain ⟨r, hr, hbound⟩ := isBoundedAwayFromZero_iff.mp h
    refine isBoundedAwayFromZero_iff.mpr ⟨c * r, mul_pos hc hr, fun A hA ↦ ?_⟩
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]
    exact (hbound hA).imp (fun h0 ↦ by simp [h0]) fun hle ↦ mul_le_mul_right hle _

/-- Every Dirac point mass `Measure.dirac x` is bounded away from zero on an arbitrary measurable
space. -/
theorem isBoundedAwayFromZero_dirac (x : X) : IsBoundedAwayFromZero (Measure.dirac x) := by
  refine isBoundedAwayFromZero_iff.mpr ⟨1, zero_lt_one, fun A hA ↦ ?_⟩
  by_cases hx : x ∈ A
  · right; simp [Measure.dirac_apply' x hA, hx]
  · left; simp [Measure.dirac_apply' x hA, hx]

end BoundedAwayDefinitions

section AtomlessAndPurelyAtomic

variable {X : Type*} [MeasurableSpace X]

/-- No nonzero atomless measure on an arbitrary measurable space is bounded away from zero. -/
theorem IsAtomless.not_isBoundedAwayFromZero {μ : Measure X} [IsAtomless μ] (hμ : μ ≠ 0) :
    ¬ IsBoundedAwayFromZero μ := by
  intro h
  obtain ⟨r, hr, hbound⟩ := isBoundedAwayFromZero_iff.mp h
  obtain ⟨E, hE, _, hEpos, hEfin⟩ :=
    IsSemifinite.exists_pos_lt_top (μ := μ) MeasurableSet.univ (Measure.measure_univ_pos.mpr hμ)
  have hhalf_pos : (0 : ℝ≥0∞) < (r : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hr).ne'
  have hhalf_lt : (r : ℝ≥0∞) / 2 < r :=
    ENNReal.half_lt_self (ENNReal.coe_pos.mpr hr).ne' ENNReal.coe_ne_top
  obtain ⟨B, hB, _, hBpos, hBle⟩ :=
    IsAtomless.exists_subset_measure_pos_le hE hEpos hEfin hhalf_pos
  exact (hbound hB).elim hBpos.ne' fun hge ↦ (hge.trans hBle).not_gt hhalf_lt

private lemma exists_subset_measure_pos_lt_top_of_not_exists_isAtom {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) (hApos : 0 < μ A)
    (hno : ¬ ∃ B, B ⊆ A ∧ μ.IsAtom B) :
    ∃ A₀, MeasurableSet A₀ ∧ A₀ ⊆ A ∧ 0 < μ A₀ ∧ μ A₀ < ∞ := by
  rcases lt_or_eq_of_le (le_top : μ A ≤ ∞) with hAfin | hAtop
  · exact ⟨A, hA, Subset.rfl, hApos, hAfin⟩
  · have hnot_atom : ¬ μ.IsAtom A := fun hatom ↦ hno ⟨A, Subset.rfl, hatom⟩
    rw [Measure.isAtom_iff] at hnot_atom
    push Not at hnot_atom
    obtain ⟨B, hBA, hB, hBne0, hBne⟩ := hnot_atom hA hApos
    exact ⟨B, hB, hBA, pos_iff_ne_zero.mpr hBne0, hAtop ▸ lt_of_le_of_ne (measure_mono hBA) hBne⟩

private lemma exists_subset_measure_pos_le_half_of_not_exists_isAtom {μ : Measure X}
    {A E : Set X} (hno : ¬ ∃ B, B ⊆ A ∧ μ.IsAtom B)
    (hE : MeasurableSet E) (hEA : E ⊆ A) (hEpos : 0 < μ E) (hEfin : μ E < ∞) :
    ∃ C, MeasurableSet C ∧ C ⊆ E ∧ 0 < μ C ∧ 2 * μ C ≤ μ E := by
  have hnot_atom : ¬ μ.IsAtom E := fun hatom ↦ hno ⟨E, hEA, hatom⟩
  rw [Measure.isAtom_iff] at hnot_atom
  push Not at hnot_atom
  obtain ⟨B, hBE, hB, hBne0, hBneE⟩ := hnot_atom hE hEpos
  have hBpos : 0 < μ B := pos_iff_ne_zero.mpr hBne0
  have hBlt : μ B < μ E := lt_of_le_of_ne (measure_mono hBE) hBneE
  have hBfin : μ B < ∞ := hBlt.trans hEfin
  have hdiff_pos : 0 < μ (E \ B) := by
    rw [measure_sdiff hBE hB.nullMeasurableSet hBfin.ne]
    exact tsub_pos_of_lt hBlt
  have hsum : μ B + μ (E \ B) = μ E := by
    rw [← measure_union disjoint_sdiff_self_right (hE.diff hB), union_sdiff_cancel hBE]
  rcases le_total (μ B) (μ (E \ B)) with hle | hle
  · exact ⟨B, hB, hBE, hBpos, by rw [two_mul, ← hsum]; gcongr⟩
  · exact ⟨E \ B, hE.diff hB, sdiff_subset, hdiff_pos, by rw [two_mul, ← hsum]; gcongr⟩

/-- Every measure bounded away from zero is purely atomic (on an arbitrary measurable space, with
no finiteness or $\sigma$-finiteness hypothesis). -/
theorem IsBoundedAwayFromZero.isPurelyAtomic {μ : Measure X} (h : IsBoundedAwayFromZero μ) :
    IsPurelyAtomic μ := by
  rw [isPurelyAtomic_iff]
  intro A hA hApos
  by_contra hno
  obtain ⟨r, hr, hbound⟩ := isBoundedAwayFromZero_iff.mp h
  obtain ⟨A₀, hA₀, hA₀A, hA₀pos, hA₀fin⟩ :=
    exists_subset_measure_pos_lt_top_of_not_exists_isAtom hA hApos hno
  have hiter : ∀ n : ℕ, ∃ E, MeasurableSet E ∧ E ⊆ A₀ ∧ 0 < μ E ∧ (2 : ℝ≥0∞) ^ n * μ E ≤ μ A₀ :=
    Nat.rec ⟨A₀, hA₀, Subset.rfl, hA₀pos, by simp⟩ fun n ⟨E, hE, hEA₀, hEpos, hEle⟩ ↦ by
      obtain ⟨C, hC, hCE, hCpos, hChalf⟩ :=
        exists_subset_measure_pos_le_half_of_not_exists_isAtom hno
          hE (hEA₀.trans hA₀A) hEpos ((measure_mono hEA₀).trans_lt hA₀fin)
      exact ⟨C, hC, hCE.trans hEA₀, hCpos, by
        rw [pow_succ, mul_assoc]
        exact (mul_le_mul_right hChalf _).trans hEle⟩
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ n * μ A₀) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
    simpa [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hA₀fin.ne)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hr))).exists
  obtain ⟨E, hE, _, hEpos, hEle⟩ := hiter n
  have hElt : μ E < r := by
    rw [show μ E = ((2 : ℝ≥0∞)⁻¹) ^ n * ((2 : ℝ≥0∞) ^ n * μ E) by
      rw [← ENNReal.inv_pow, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero n two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]]
    exact (mul_le_mul_right hEle _).trans_lt hn
  exact (hbound hE).elim hEpos.ne' fun hge ↦ hElt.not_ge hge

/-- For a $\sigma$-finite measure bounded away from zero, the atomless part in Johnson's
decomposition vanishes. -/
theorem IsBoundedAwayFromZero.atomlessPart_eq_zero {μ : Measure X} [SigmaFinite μ]
    (h : IsBoundedAwayFromZero μ) : μ.atomlessPart = 0 := by
  have hpa : IsPurelyAtomic μ := h.isPurelyAtomic
  exact (Measure.eq_purelyAtomicPart_and_atomlessPart (μ := μ) (ν₁ := μ) (ν₂ := 0)
    (add_zero μ)).2.symm

end AtomlessAndPurelyAtomic

section AtomFinitenessAndSequences

variable {X : Type*} [MeasurableSpace X]

/-- A purely atomic measure that is not bounded away from zero admits $\mu$-atoms of arbitrarily
small positive measure. -/
theorem IsPurelyAtomic.exists_isAtom_measure_lt {μ : Measure X} [IsPurelyAtomic μ]
    (h : ¬ IsBoundedAwayFromZero μ) ⦃ε : ℝ≥0∞⦄ (hε : 0 < ε) :
    ∃ A, μ.IsAtom A ∧ μ A < ε := by
  have hex_r : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < ε := by
    rcases eq_or_lt_of_le (le_top : ε ≤ ∞) with rfl | hε_fin
    · exact ⟨1, zero_lt_one, ENNReal.coe_lt_top⟩
    · refine ⟨ε.toNNReal / 2, half_pos (ENNReal.toNNReal_pos hε.ne' hε_fin.ne), ?_⟩
      calc ((ε.toNNReal / 2 : ℝ≥0) : ℝ≥0∞) < (ε.toNNReal : ℝ≥0∞) :=
            ENNReal.coe_lt_coe.mpr (half_lt_self (ENNReal.toNNReal_pos hε.ne' hε_fin.ne))
        _ = ε := ENNReal.coe_toNNReal hε_fin.ne
  obtain ⟨r, hr, hrε⟩ := hex_r
  have hnot : ¬ ∀ ⦃E : Set X⦄, MeasurableSet E → μ E = 0 ∨ (r : ℝ≥0∞) ≤ μ E := fun H ↦
    h (isBoundedAwayFromZero_iff.mpr ⟨r, hr, H⟩)
  push Not at hnot
  obtain ⟨E, hE, hEne0, hElt⟩ := hnot
  obtain ⟨A, hAE, hAatom⟩ := IsPurelyAtomic.exists_isAtom_subset hE (pos_iff_ne_zero.mpr hEne0)
  exact ⟨A, hAatom, (measure_mono hAE).trans_lt (hElt.trans hrε)⟩

private lemma not_isBoundedAwayFromZero_restrict_compl_atoms {μ : Measure X} [IsFiniteMeasure μ]
    (h : ¬ IsBoundedAwayFromZero μ) {n : ℕ} {f : ℕ → Set X}
    (hf : ∀ k < n, μ.IsAtom (f k)) :
    ¬ IsBoundedAwayFromZero (μ.restrict (⋃ k ∈ Finset.range n, f k)ᶜ) := by
  classical
  intro hres
  obtain ⟨r₀, hr₀, hbound₀⟩ := isBoundedAwayFromZero_iff.mp hres
  let U : Set X := ⋃ k ∈ Finset.range n, f k
  have hU : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k hk ↦
      (hf k (Finset.mem_range.mp hk)).measurableSet
  let s : Finset ℝ≥0 := insert r₀ ((Finset.range n).image fun k ↦ (μ (f k)).toNNReal)
  let r : ℝ≥0 := s.min' (Finset.insert_nonempty _ _)
  have hr : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_im
    · exact hr₀
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx_im
      have hk_atom := hf k (Finset.mem_range.mp hk)
      exact ENNReal.toNNReal_pos hk_atom.pos.ne' (measure_ne_top μ _)
  have hr_le_r₀ : r ≤ r₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hr_le_atom : ∀ k < n, (r : ℝ≥0∞) ≤ μ (f k) := fun k hk ↦ by
    have hmem : (μ (f k)).toNNReal ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))
    have hle : r ≤ (μ (f k)).toNNReal := Finset.min'_le _ _ hmem
    calc (r : ℝ≥0∞) ≤ ((μ (f k)).toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hle
      _ = μ (f k) := ENNReal.coe_toNNReal (measure_ne_top μ _)
  refine h (isBoundedAwayFromZero_iff.mpr ⟨r, hr, fun E hE ↦ ?_⟩)
  by_cases hE0 : μ E = 0
  · exact Or.inl hE0
  · right
    by_cases hEc : μ (E ∩ Uᶜ) = 0
    · have hEU_pos : 0 < μ (E ∩ U) := by
        by_contra hEU0
        have hEU0' : μ (E ∩ U) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hEU0)
        have hE_sub : E ⊆ (E ∩ Uᶜ) ∪ (E ∩ U) := fun x hx ↦
          (em (x ∈ U)).elim (fun hxu ↦ Or.inr ⟨hx, hxu⟩) fun hxu ↦ Or.inl ⟨hx, hxu⟩
        have hle : μ E ≤ 0 := (measure_mono hE_sub).trans <|
          (measure_union_le _ _).trans (by simp [hEc, hEU0'])
        exact hE0 (nonpos_iff_eq_zero.mp hle)
      have hex_k : ∃ k ∈ Finset.range n, 0 < μ (E ∩ f k) := by
        by_contra hno
        push Not at hno
        have hcov : E ∩ U = ⋃ k ∈ (Finset.range n : Set ℕ), E ∩ f k := by
          simp [U, inter_iUnion]
        have h0 : μ (E ∩ U) = 0 := by
          rw [hcov, measure_biUnion_null_iff (Finset.countable_toSet _)]
          intro k hk
          exact nonpos_iff_eq_zero.mp (hno k hk)
        exact hEU_pos.ne' h0
      obtain ⟨k, hk, hk_pos⟩ := hex_k
      have hk_lt : k < n := Finset.mem_range.mp hk
      rcases hf k hk_lt with ⟨hfk_m, _, hfk_sub⟩
      have h_eq : μ (E ∩ f k) = μ (f k) :=
        (hfk_sub (E ∩ f k) inter_subset_right (hE.inter hfk_m)).resolve_left hk_pos.ne'
      exact (hr_le_atom k hk_lt).trans (h_eq.symm.le.trans (measure_mono inter_subset_left))
    · have hres_ne : (μ.restrict Uᶜ) E ≠ 0 := by
        rw [Measure.restrict_apply hE]
        exact hEc
      have hge := (hbound₀ hE).resolve_left hres_ne
      rw [Measure.restrict_apply hE] at hge
      exact (ENNReal.coe_le_coe.mpr hr_le_r₀).trans (hge.trans (measure_mono inter_subset_left))

private lemma exists_next_disjoint_atom_lt {μ : Measure X} [IsFiniteMeasure μ] [IsPurelyAtomic μ]
    (h : ¬ IsBoundedAwayFromZero μ) {n : ℕ} {f : ℕ → Set X}
    (hf : ∀ k < n, μ.IsAtom (f k)) :
    ∃ A, μ.IsAtom A ∧ (∀ k < n, Disjoint (f k) A) ∧ μ A < ((2 : ℝ≥0∞)⁻¹) ^ n := by
  let U : Set X := ⋃ k ∈ Finset.range n, f k
  have hU : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k hk ↦
      (hf k (Finset.mem_range.mp hk)).measurableSet
  have hpa_res : IsPurelyAtomic (μ.restrict Uᶜ) := IsPurelyAtomic.restrict hU.compl
  have hnot_res : ¬ IsBoundedAwayFromZero (μ.restrict Uᶜ) :=
    not_isBoundedAwayFromZero_restrict_compl_atoms h hf
  have hε_pos : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹) ^ n :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n
  obtain ⟨B, hBatom, hBlt⟩ :=
    IsPurelyAtomic.exists_isAtom_measure_lt (μ := μ.restrict Uᶜ) hnot_res hε_pos
  rcases hBatom with ⟨hBm, hBpos, hBsub⟩
  refine ⟨B ∩ Uᶜ, ?_, ?_, ?_⟩
  · refine ⟨hBm.inter hU.compl, ?_, fun C hCB hC ↦ ?_⟩
    · rwa [← Measure.restrict_apply hBm]
    · have hC_eq : (μ.restrict Uᶜ) C = μ C := by
        rw [Measure.restrict_apply hC, inter_eq_left.mpr (hCB.trans inter_subset_right)]
      have hA_eq : (μ.restrict Uᶜ) B = μ (B ∩ Uᶜ) := Measure.restrict_apply hBm
      rw [← hC_eq, ← hA_eq]
      exact hBsub C (hCB.trans inter_subset_left) hC
  · intro k hk
    have hfkU : f k ⊆ U := subset_biUnion_of_mem (Finset.mem_range.mpr hk)
    exact disjoint_compl_right.mono hfkU inter_subset_right
  · rwa [← Measure.restrict_apply hBm]

private lemma forall_lt_succ_update {α : Type*} {P : ℕ → α → Prop} {f : ℕ → α} {n : ℕ} {a : α}
    (hprev : ∀ k < n, P k (f k)) (hcur : P n a) :
    ∀ k < n + 1, P k (Function.update f n a k) := fun k hk ↦
  (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
    (fun hlt ↦ by rw [Function.update_of_ne hlt.ne]; exact hprev k hlt)
    (fun heq ↦ by subst heq; rw [Function.update_self]; exact hcur)

private abbrev ShrinkAtomState (μ : Measure X) (n : ℕ) : Type _ :=
  {f : ℕ → Set X // (∀ k < n, μ.IsAtom (f k)) ∧
    (∀ i < n, ∀ j < n, i ≠ j → Disjoint (f i) (f j)) ∧
    ∀ k < n, μ (f k) < ((2 : ℝ≥0∞)⁻¹) ^ k}

private noncomputable def shrinkAtomStep {μ : Measure X} [IsFiniteMeasure μ] [IsPurelyAtomic μ]
    (h : ¬ IsBoundedAwayFromZero μ) (n : ℕ) (prev : ShrinkAtomState μ n) :
    ShrinkAtomState μ (n + 1) :=
  let step := exists_next_disjoint_atom_lt h prev.2.1
  let A := Classical.choose step
  let hA := Classical.choose_spec step
  ⟨Function.update prev.1 n A,
    forall_lt_succ_update (P := fun _ s ↦ μ.IsAtom s) prev.2.1 hA.1,
    fun i hi j hj hij ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · rw [Function.update_of_ne hi_lt.ne, Function.update_of_ne hj_lt.ne]
        exact prev.2.2.1 i hi_lt j hj_lt hij
      · rw [Function.update_of_ne hi_lt.ne, Function.update_self]
        exact hA.2.1 i hi_lt
      · rw [Function.update_self, Function.update_of_ne hj_lt.ne]
        exact (hA.2.1 j hj_lt).symm
      · exact (hij rfl).elim,
    forall_lt_succ_update (P := fun k s ↦ μ s < ((2 : ℝ≥0∞)⁻¹) ^ k) prev.2.2.2 hA.2.2⟩

private noncomputable def shrinkAtomPrefix {μ : Measure X} [IsFiniteMeasure μ] [IsPurelyAtomic μ]
    (h : ¬ IsBoundedAwayFromZero μ) (n : ℕ) : ShrinkAtomState μ n :=
  Nat.rec ⟨fun _ ↦ ∅, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
    fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    (shrinkAtomStep h) n

private lemma shrinkAtomPrefix_agree {μ : Measure X} [IsFiniteMeasure μ] [IsPurelyAtomic μ]
    (h : ¬ IsBoundedAwayFromZero μ) {k m : ℕ} (hkm : k < m) :
    (shrinkAtomPrefix h m).1 k = (shrinkAtomPrefix h (k + 1)).1 k := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ hkm).elim
  | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
      · have hupd : (shrinkAtomPrefix h (m + 1)).1 k = (shrinkAtomPrefix h m).1 k :=
          Function.update_of_ne hlt.ne _ _
        exact hupd.trans (ih hlt)
      · rfl

/-- If a finite purely atomic measure is not bounded away from zero, there exists a pairwise
disjoint sequence of $\mu$-atoms whose measures converge to $0$. -/
theorem IsPurelyAtomic.exists_seq_atoms_of_not_isBoundedAwayFromZero {μ : Measure X}
    [IsFiniteMeasure μ] [IsPurelyAtomic μ] (h : ¬ IsBoundedAwayFromZero μ) :
    ∃ A : ℕ → Set X, Pairwise (Disjoint on A) ∧ (∀ n, μ.IsAtom (A n)) ∧
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
  let A : ℕ → Set X := fun n ↦ (shrinkAtomPrefix h (n + 1)).1 n
  refine ⟨A, ?_, fun n ↦ (shrinkAtomPrefix h (n + 1)).2.1 n (Nat.lt_succ_self n), ?_⟩
  · intro i j hij
    let m := max i j + 1
    have him : i < m := Nat.lt_succ_of_le (le_max_left i j)
    have hjm : j < m := Nat.lt_succ_of_le (le_max_right i j)
    have hAi : A i = (shrinkAtomPrefix h m).1 i := (shrinkAtomPrefix_agree h him).symm
    have hAj : A j = (shrinkAtomPrefix h m).1 j := (shrinkAtomPrefix_agree h hjm).symm
    change Disjoint (A i) (A j)
    rw [hAi, hAj]
    exact (shrinkAtomPrefix h m).2.2.1 i him j hjm hij
  · have hle : ∀ n, μ (A n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦
      ((shrinkAtomPrefix h (n + 1)).2.2.2 n (Nat.lt_succ_self n)).le
    have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ zero_le) hle

/-- A finite measure $\mu$ is bounded away from zero if and only if $\mu$ is purely atomic and
every pairwise disjoint family of $\mu$-atoms is finite. -/
theorem isBoundedAwayFromZero_iff_isPurelyAtomic_and_finite_atoms {μ : Measure X}
    [IsFiniteMeasure μ] :
    IsBoundedAwayFromZero μ ↔
      IsPurelyAtomic μ ∧
        ∀ 𝒞 : Set (Set X), (∀ A ∈ 𝒞, μ.IsAtom A) → 𝒞.PairwiseDisjoint id → 𝒞.Finite := by
  refine ⟨fun h ↦ ⟨h.isPurelyAtomic, fun 𝒞 h𝒞 hdisj ↦ ?_⟩, ?_⟩
  · obtain ⟨r, hr, hbound⟩ := isBoundedAwayFromZero_iff.mp h
    have hfin_set : ({A : 𝒞 | (r : ℝ≥0∞) ≤ μ A.1}).Finite :=
      Measure.finite_const_le_meas_of_disjoint_iUnion μ (ENNReal.coe_pos.mpr hr)
        (As := fun A : 𝒞 ↦ A.1) (fun A ↦ (h𝒞 A.1 A.2).measurableSet)
        (fun A B hne ↦ hdisj A.2 B.2 (Subtype.coe_ne_coe.mpr hne)) (measure_ne_top μ _)
    have huniv : ({A : 𝒞 | (r : ℝ≥0∞) ≤ μ A.1} : Set 𝒞) = Set.univ := by
      ext A
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rcases h𝒞 A.1 A.2 with ⟨hAm, hApos, _⟩
      exact (hbound hAm).resolve_left hApos.ne'
    rw [huniv, Set.finite_univ_iff] at hfin_set
    exact Set.toFinite 𝒞
  · rintro ⟨hpa, hfin⟩
    by_contra hnot
    obtain ⟨A, hAdisj, hAatom, _⟩ :=
      IsPurelyAtomic.exists_seq_atoms_of_not_isBoundedAwayFromZero hnot
    have hAinj : Function.Injective A := fun i j hij ↦ by
      by_contra hne
      have hdis : Disjoint (A i) (A j) := hAdisj hne
      rw [hij, disjoint_self] at hdis
      have hpos : 0 < μ (A j) := (hAatom j).pos
      simp [hdis] at hpos
    have hrange_disj : (Set.range A).PairwiseDisjoint id := by
      rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hxy
      exact hAdisj fun hij ↦ hxy (congrArg A hij)
    have hrange_fin : (Set.range A).Finite :=
      hfin (Set.range A) (fun _ ⟨n, hn⟩ ↦ hn ▸ hAatom n) hrange_disj
    exact Set.infinite_range_of_injective hAinj hrange_fin

end AtomFinitenessAndSequences

section AtomAndSingularityCharacterizations

variable {X : Type*} [MeasurableSpace X]

/-- Splitting characterization of finite-mass atoms: when $\mu(A) < \infty$, $A$ is a $\mu$-atom
iff $A$ is measurable, $\mu(A) > 0$, and every measurable set $B$ satisfies $\mu(A \cap B) = 0$ or
$\mu(A \setminus B) = 0$. -/
theorem Measure.isAtom_iff_inter_sdiff {μ : Measure X} {A : Set X} (hAfin : μ A < ∞) :
    μ.IsAtom A ↔
      MeasurableSet A ∧ 0 < μ A ∧
        ∀ ⦃B : Set X⦄, MeasurableSet B → μ (A ∩ B) = 0 ∨ μ (A \ B) = 0 := by
  rw [Measure.isAtom_iff]
  refine ⟨fun ⟨hAm, hApos, hAsub⟩ ↦ ⟨hAm, hApos, fun B hB ↦ ?_⟩,
    fun ⟨hAm, hApos, hinter⟩ ↦ ⟨hAm, hApos, fun B hBA hB ↦ ?_⟩⟩
  · rcases hAsub (A ∩ B) inter_subset_left (hAm.inter hB) with h0 | heq
    · exact Or.inl h0
    · right
      have hsum : μ (A ∩ B) + μ (A \ B) = μ A := measure_inter_add_sdiff A hB
      rw [heq] at hsum
      exact (ENNReal.add_right_inj hAfin.ne).mp (by simpa using hsum)
  · rcases hinter hB with h0 | hdiff
    · left; rwa [inter_eq_right.mpr hBA] at h0
    · right
      have hsum : μ (A ∩ B) + μ (A \ B) = μ A := measure_inter_add_sdiff A hB
      rwa [inter_eq_right.mpr hBA, hdiff, add_zero] at hsum

/-- Subset characterization of mutual singularity for $\sigma$-finite $\mu_1$: $\mu_1 \perp \mu_2$
iff every measurable set $E$ contains a measurable subset $F \subseteq E$ with $\mu_1(F) = \mu_1(E)$
and $\mu_2(F) = 0$. -/
theorem Measure.mutuallySingular_iff_forall_exists_subset {μ₁ μ₂ : Measure X} [SigmaFinite μ₁] :
    μ₁ ⟂ₘ μ₂ ↔
      ∀ ⦃E : Set X⦄, MeasurableSet E →
        ∃ F, MeasurableSet F ∧ F ⊆ E ∧ μ₁ F = μ₁ E ∧ μ₂ F = 0 := by
  refine ⟨fun h E hE ↦ ?_, fun H ↦ ?_⟩
  · refine ⟨E \ h.nullSet, hE.diff h.measurableSet_nullSet, sdiff_subset, ?_, ?_⟩
    · have hsum := measure_inter_add_sdiff (μ := μ₁) E h.measurableSet_nullSet
      have h0 : μ₁ (E ∩ h.nullSet) = 0 := measure_mono_null inter_subset_right h.measure_nullSet
      rw [h0, zero_add] at hsum
      exact hsum
    · exact measure_mono_null (sdiff_subset_iff.mpr (by simp)) h.measure_compl_nullSet
  · choose F hFm hFsub hF₁ hF₂ using fun n ↦ H (measurableSet_spanningSets μ₁ n)
    let U : Set X := ⋃ n, F n
    have hUm : MeasurableSet U := MeasurableSet.iUnion hFm
    refine ⟨Uᶜ, hUm.compl, ?_, ?_⟩
    · have hcov : Uᶜ ⊆ ⋃ n, (spanningSets μ₁ n \ F n) := by
        intro x hx
        have hx_univ : x ∈ ⋃ n, spanningSets μ₁ n :=
          (iUnion_spanningSets μ₁).symm ▸ mem_univ x
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx_univ
        exact mem_iUnion.mpr ⟨n, hn, fun hFn ↦ hx (mem_iUnion.mpr ⟨n, hFn⟩)⟩
      refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
      rw [measure_sdiff (hFsub n) (hFm n).nullMeasurableSet
        ((hF₁ n).symm ▸ (measure_spanningSets_lt_top μ₁ n).ne), hF₁ n, tsub_self]
    · rw [compl_compl]
      exact measure_iUnion_null hF₂

end AtomAndSingularityCharacterizations

section MonotoneSierpinskiChain

variable {X : Type*} [MeasurableSpace X]

private lemma exists_rat_chain_step {μ : Measure X} [IsAtomless μ] {E : Set X}
    (hE : MeasurableSet E) (hEfin : μ E < ∞) {val : ℕ → ℚ}
    (hval_lt : ∀ n, (val n : ℝ) < μ.real E)
    (m : ℕ) {f : ℕ → Set X}
    (hf_meas : ∀ k < m, MeasurableSet (f k))
    (hf_sub : ∀ k < m, f k ⊆ E)
    (hf_eq : ∀ k < m, μ (f k) = ENNReal.ofReal (val k))
    (hf_mono : ∀ i < m, ∀ j < m, val i ≤ val j → f i ⊆ f j) :
    ∃ S, MeasurableSet S ∧ S ⊆ E ∧ μ S = ENNReal.ofReal (val m) ∧
      (∀ k < m, val k ≤ val m → f k ⊆ S) ∧ (∀ k < m, val m ≤ val k → S ⊆ f k) := by
  classical
  by_cases hex : ∃ k ∈ Finset.range m, val k = val m
  · obtain ⟨k, hk, hkeq⟩ := hex
    have hkm : k < m := Finset.mem_range.mp hk
    refine ⟨f k, hf_meas k hkm, hf_sub k hkm, by rw [hf_eq k hkm, hkeq], ?_, ?_⟩
    · intro i him hi_le
      exact hf_mono i him k hkm (hkeq ▸ hi_le)
    · intro i him hi_ge
      exact hf_mono k hkm i him (hkeq ▸ hi_ge)
  · push Not at hex
    let L : Finset ℕ := (Finset.range m).filter fun k ↦ val k < val m
    let U : Finset ℕ := (Finset.range m).filter fun k ↦ val m < val k
    let Alo : Set X := ⋃ k ∈ L, f k
    let Ahi : Set X := E ∩ ⋂ k ∈ U, f k
    have hL_lt : ∀ k ∈ L, k < m := fun k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hU_lt : ∀ k ∈ U, k < m := fun k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hAlo_m : MeasurableSet Alo :=
      Finset.measurableSet_biUnion L fun k hk ↦ hf_meas k (hL_lt k hk)
    have hAhi_m : MeasurableSet Ahi :=
      hE.inter (Finset.measurableSet_biInter U fun k hk ↦ hf_meas k (hU_lt k hk))
    have hAlo_sub_E : Alo ⊆ E := iUnion₂_subset fun k hk ↦ hf_sub k (hL_lt k hk)
    have hAlo_sub_Ahi : Alo ⊆ Ahi := by
      refine subset_inter hAlo_sub_E (subset_iInter₂ fun j hj ↦ iUnion₂_subset fun k hk ↦ ?_)
      have hkj : val k ≤ val j :=
        ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hj).2).le
      exact hf_mono k (hL_lt k hk) j (hU_lt j hj) hkj
    have hAlo_le : μ Alo ≤ ENNReal.ofReal (val m) := by
      rcases L.eq_empty_or_nonempty with hL_empty | hL_ne
      · simp [Alo, hL_empty]
      · obtain ⟨k₀, hk₀, hk₀_max⟩ := L.exists_max_image val hL_ne
        have hAlo_eq : Alo = f k₀ := Subset.antisymm
          (iUnion₂_subset fun k hk ↦ hf_mono k (hL_lt k hk) k₀ (hL_lt k₀ hk₀) (hk₀_max k hk))
          (subset_biUnion_of_mem hk₀)
        rw [hAlo_eq, hf_eq k₀ (hL_lt k₀ hk₀)]
        exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (Finset.mem_filter.mp hk₀).2.le)
    have hAhi_ge : ENNReal.ofReal (val m) ≤ μ Ahi := by
      rcases U.eq_empty_or_nonempty with hU_empty | hU_ne
      · have hAhi_eq : Ahi = E := by simp [Ahi, hU_empty]
        rw [hAhi_eq, ← ofReal_measureReal hEfin.ne]
        exact ENNReal.ofReal_le_ofReal (hval_lt m).le
      · obtain ⟨j₀, hj₀, hj₀_min⟩ := U.exists_min_image val hU_ne
        have hAhi_eq : Ahi = f j₀ := Subset.antisymm
          (inter_subset_right.trans (biInter_subset_of_mem hj₀))
          (subset_inter (hf_sub j₀ (hU_lt j₀ hj₀))
            (subset_iInter₂ fun j hj ↦ hf_mono j₀ (hU_lt j₀ hj₀) j (hU_lt j hj) (hj₀_min j hj)))
        rw [hAhi_eq, hf_eq j₀ (hU_lt j₀ hj₀)]
        exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (Finset.mem_filter.mp hj₀).2.le)
    have hAlo_fin : μ Alo ≠ ∞ :=
      ((measure_mono hAlo_sub_E).trans_lt hEfin).ne
    have hdiff_le : ENNReal.ofReal (val m) - μ Alo ≤ μ (Ahi \ Alo) := by
      rw [measure_sdiff hAlo_sub_Ahi hAlo_m.nullMeasurableSet hAlo_fin]
      exact tsub_le_tsub_right hAhi_ge _
    obtain ⟨D, hDm, hDsub, hDeq⟩ :=
      IsAtomless.exists_subset_measure_eq (hAhi_m.diff hAlo_m) hdiff_le
    refine ⟨Alo ∪ D, hAlo_m.union hDm,
      union_subset hAlo_sub_E (hDsub.trans (sdiff_subset.trans inter_subset_left)), ?_, ?_, ?_⟩
    · have hdisj : Disjoint Alo D := disjoint_sdiff_right.mono_right hDsub
      rw [measure_union hdisj hDm, hDeq, add_tsub_cancel_of_le hAlo_le]
    · intro k hkm hk_le
      have hkL : k ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm,
        lt_of_le_of_ne hk_le (hex k (Finset.mem_range.mpr hkm))⟩
      exact (subset_biUnion_of_mem hkL).trans subset_union_left
    · intro k hkm hk_ge
      have hkU : k ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm,
        lt_of_le_of_ne hk_ge (hex k (Finset.mem_range.mpr hkm)).symm⟩
      have hS_sub_Ahi : Alo ∪ D ⊆ Ahi := union_subset hAlo_sub_Ahi (hDsub.trans sdiff_subset)
      exact hS_sub_Ahi.trans (inter_subset_right.trans (biInter_subset_of_mem hkU))

private abbrev RatChainState (μ : Measure X) (E : Set X) (val : ℕ → ℚ) (m : ℕ) : Type _ :=
  {f : ℕ → Set X // (∀ k < m, MeasurableSet (f k)) ∧
    (∀ k < m, f k ⊆ E) ∧ (∀ k < m, μ (f k) = ENNReal.ofReal (val k)) ∧
    (∀ i < m, ∀ j < m, val i ≤ val j → f i ⊆ f j)}

private noncomputable def ratChainStep {μ : Measure X} [IsAtomless μ] {E : Set X}
    (hE : MeasurableSet E) (hEfin : μ E < ∞) {val : ℕ → ℚ}
    (hval_lt : ∀ n, (val n : ℝ) < μ.real E) (m : ℕ)
    (prev : RatChainState μ E val m) : RatChainState μ E val (m + 1) :=
  let step := exists_rat_chain_step hE hEfin hval_lt m
    prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2
  let S := Classical.choose step
  let hS := Classical.choose_spec step
  ⟨Function.update prev.1 m S,
    forall_lt_succ_update (P := fun _ s ↦ MeasurableSet s) prev.2.1 hS.1,
    forall_lt_succ_update (P := fun _ s ↦ s ⊆ E) prev.2.2.1 hS.2.1,
    forall_lt_succ_update (P := fun k s ↦ μ s = ENNReal.ofReal (val k)) prev.2.2.2.1 hS.2.2.1,
    fun i hi j hj hij_le ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · rw [Function.update_of_ne hi_lt.ne, Function.update_of_ne hj_lt.ne]
        exact prev.2.2.2.2 i hi_lt j hj_lt hij_le
      · rw [Function.update_of_ne hi_lt.ne, Function.update_self]
        exact hS.2.2.2.1 i hi_lt hij_le
      · rw [Function.update_self, Function.update_of_ne hj_lt.ne]
        exact hS.2.2.2.2 j hj_lt hij_le
      · exact Subset.rfl⟩

private noncomputable def ratChainPrefix {μ : Measure X} [IsAtomless μ] {E : Set X}
    (hE : MeasurableSet E) (hEfin : μ E < ∞) {val : ℕ → ℚ}
    (hval_lt : ∀ n, (val n : ℝ) < μ.real E) (m : ℕ) : RatChainState μ E val m :=
  Nat.rec ⟨fun _ ↦ ∅, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
    fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
    fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    (ratChainStep hE hEfin hval_lt) m

private lemma ratChainPrefix_agree {μ : Measure X} [IsAtomless μ] {E : Set X}
    (hE : MeasurableSet E) (hEfin : μ E < ∞) {val : ℕ → ℚ}
    (hval_lt : ∀ n, (val n : ℝ) < μ.real E) {k m : ℕ} (hkm : k < m) :
    (ratChainPrefix hE hEfin hval_lt m).1 k =
      (ratChainPrefix hE hEfin hval_lt (k + 1)).1 k := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ hkm).elim
  | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
      · have hupd : (ratChainPrefix hE hEfin hval_lt (m + 1)).1 k =
            (ratChainPrefix hE hEfin hval_lt m).1 k :=
          Function.update_of_ne hlt.ne _ _
        exact hupd.trans (ih hlt)
      · rfl

/-- **Monotone Sierpiński continuum chain**: if $\mu$ is atomless and $E$ is measurable with
$\mu(E) < \infty$, there exists a monotone family $(F(r))_{r \in \mathbb{R}}$ of measurable subsets
of $E$ satisfying $F(r) = \emptyset$ for $r \le 0$, $F(r) = E$ for $r \ge \mu_{\mathbb{R}}(E)$
when $\mu(E) > 0$, and $\mu_{\mathbb{R}}(F(r)) = r$ for $r \in [0, \mu_{\mathbb{R}}(E)]$. -/
theorem IsAtomless.exists_monotone_measure_eq_real {μ : Measure X} [IsAtomless μ]
    {E : Set X} (hE : MeasurableSet E) (hEfin : μ E < ∞) :
    ∃ F : ℝ → Set X,
      (∀ r, MeasurableSet (F r)) ∧
      (∀ r, F r ⊆ E) ∧
      (∀ r ≤ 0, F r = ∅) ∧
      (∀ r ≥ μ.real E, 0 < μ E → F r = E) ∧
      Monotone F ∧
      ∀ r ∈ Set.Icc (0 : ℝ) (μ.real E),
        μ.real (F r) = r ∧ μ (F r) = ENNReal.ofReal r := by
  classical
  rcases eq_zero_or_pos (μ E) with hE0 | hEpos
  · refine ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ ↦ empty_subset E,
      fun _ _ ↦ rfl, fun _ _ hpos ↦ (hpos.ne' hE0).elim, fun _ _ _ ↦ Subset.rfl, fun r hr ↦ ?_⟩
    have hM0 : μ.real E = 0 := by simp [measureReal_def, hE0]
    rw [hM0, Set.Icc_self, Set.mem_singleton_iff] at hr
    subst hr
    simp
  · let M : ℝ := μ.real E
    have hMpos : 0 < M := ENNReal.toReal_pos hEpos.ne' hEfin.ne
    let Q := {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < M}
    have hQne : Nonempty Q := by
      obtain ⟨q₀, hq₀_pos, hq₀_lt⟩ := exists_rat_btwn hMpos
      exact ⟨⟨q₀, hq₀_pos, hq₀_lt⟩⟩
    obtain ⟨q, hq_surj⟩ := exists_surjective_nat Q
    let val : ℕ → ℚ := fun n ↦ (q n).1
    have hval_lt : ∀ n, (val n : ℝ) < M := fun n ↦ (q n).2.2
    let B : ℕ → Set X := fun n ↦ (ratChainPrefix hE hEfin hval_lt (n + 1)).1 n
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
      (ratChainPrefix hE hEfin hval_lt (n + 1)).2.1 n (Nat.lt_succ_self n)
    have hB_sub : ∀ n, B n ⊆ E := fun n ↦
      (ratChainPrefix hE hEfin hval_lt (n + 1)).2.2.1 n (Nat.lt_succ_self n)
    have hB_eq : ∀ n, μ (B n) = ENNReal.ofReal (val n) := fun n ↦
      (ratChainPrefix hE hEfin hval_lt (n + 1)).2.2.2.1 n (Nat.lt_succ_self n)
    have hB_mono : ∀ i j, val i ≤ val j → B i ⊆ B j := fun i j hij ↦ by
      let m := max i j + 1
      have him : i < m := Nat.lt_succ_of_le (le_max_left i j)
      have hjm : j < m := Nat.lt_succ_of_le (le_max_right i j)
      have hBi : B i = (ratChainPrefix hE hEfin hval_lt m).1 i :=
        (ratChainPrefix_agree hE hEfin hval_lt him).symm
      have hBj : B j = (ratChainPrefix hE hEfin hval_lt m).1 j :=
        (ratChainPrefix_agree hE hEfin hval_lt hjm).symm
      rw [hBi, hBj]
      exact (ratChainPrefix hE hEfin hval_lt m).2.2.2.2 i him j hjm hij
    let F : ℝ → Set X := fun r ↦
      if r ≤ 0 then ∅ else if M ≤ r then E else ⋃ (n : ℕ) (_ : (val n : ℝ) ≤ r), B n
    have hF_meas : ∀ r, MeasurableSet (F r) := fun r ↦ by
      dsimp only [F]
      split_ifs
      · exact MeasurableSet.empty
      · exact hE
      · exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hB_meas n
    have hF_sub : ∀ r, F r ⊆ E := fun r ↦ by
      dsimp only [F]
      split_ifs
      · exact empty_subset E
      · exact Subset.rfl
      · exact iUnion₂_subset fun n _ ↦ hB_sub n
    have hF_nonpos : ∀ r ≤ 0, F r = ∅ := fun r hr ↦ by
      dsimp only [F]
      split_ifs
      rfl
    have hF_ge : ∀ r ≥ M, 0 < μ E → F r = E := fun r hr _ ↦ by
      dsimp only [F]
      split_ifs with h10
      · linarith
      · rfl
    have hF_mono : Monotone F := fun r₁ r₂ hr₁₂ ↦ by
      dsimp only [F]
      split_ifs with h10 h20 h2M h1M h20' h2M' <;>
        first
        | exact empty_subset _
        | exact Subset.rfl
        | linarith
        | exact iUnion₂_subset fun n _ ↦ hB_sub n
        | exact iUnion₂_subset fun n hn ↦ subset_iUnion₂_of_subset n (hn.trans hr₁₂) Subset.rfl
    refine ⟨F, hF_meas, hF_sub, hF_nonpos, hF_ge, hF_mono, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp [hF_nonpos 0 le_rfl]
    · rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
      · rw [hF_ge M le_rfl hEpos, ofReal_measureReal hEfin.ne]
        exact ⟨rfl, rfl⟩
      · have hFr_eq : F r = ⋃ (n : ℕ) (_ : (val n : ℝ) ≤ r), B n := by
          dsimp only [F]
          split_ifs <;> first | linarith | rfl
        let S : ℕ → Finset ℕ := fun k ↦ (Finset.range (k + 1)).filter fun n ↦ (val n : ℝ) ≤ r
        let U : ℕ → Set X := fun k ↦ ⋃ n ∈ (S k : Set ℕ), B n
        have hU_mono : Monotone U := monotone_nat_of_le_succ fun k ↦
          iUnion₂_subset fun n hn ↦ subset_biUnion_of_mem <| by
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
            exact ⟨Nat.lt_succ_of_lt hn.1, hn.2⟩
        have hU_union : (⋃ k, U k) = F r := by
          rw [hFr_eq]
          refine Subset.antisymm
            (iUnion_subset fun k ↦ iUnion₂_subset fun n hn ↦
              subset_iUnion₂_of_subset n (Finset.mem_filter.mp hn).2 Subset.rfl)
            (iUnion₂_subset fun n hn ↦ ?_)
          have hn_mem : n ∈ (S n : Set ℕ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
          exact (subset_biUnion_of_mem hn_mem).trans (subset_iUnion U n)
        have hU_le : ∀ k, μ (U k) ≤ ENNReal.ofReal r := fun k ↦ by
          rcases (S k).eq_empty_or_nonempty with hS_empty | hS_ne
          · simp [U, hS_empty]
          · obtain ⟨n₀, hn₀, hn₀_max⟩ := (S k).exists_max_image val hS_ne
            have hUk_eq : U k = B n₀ := Subset.antisymm
              (iUnion₂_subset fun n hn ↦ hB_mono n n₀ (hn₀_max n hn))
              (subset_biUnion_of_mem (Finset.mem_coe.mpr hn₀))
            rw [hUk_eq, hB_eq n₀]
            exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hn₀).2
        have hFr_le : μ (F r) ≤ ENNReal.ofReal r := by
          rw [← hU_union]
          exact le_of_tendsto (tendsto_measure_iUnion_atTop hU_mono) (Eventually.of_forall hU_le)
        have hFr_fin : μ (F r) ≠ ∞ := ((measure_mono (hF_sub r)).trans_lt hEfin).ne
        have hreal_le : μ.real (F r) ≤ r := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFr_le
          simpa [measureReal_def, hr_pos.le] using this
        have hreal_ge : r ≤ μ.real (F r) := by
          by_contra hlt
          have hmax_lt : max 0 (μ.real (F r)) < r := max_lt hr_pos (lt_of_not_ge hlt)
          obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn hmax_lt
          have hq₀_mem : (0 : ℝ) < q₀ ∧ (q₀ : ℝ) < M :=
            ⟨(le_max_left _ _).trans_lt hq₀_gt, hq₀_lt.trans hr_lt⟩
          obtain ⟨n, hn⟩ := hq_surj ⟨q₀, hq₀_mem⟩
          have hval_n : (val n : ℝ) = q₀ := by simp [val, hn]
          have hBn_sub : B n ⊆ F r := by
            rw [hFr_eq]
            exact subset_iUnion₂_of_subset n (hval_n ▸ hq₀_lt.le) Subset.rfl
          have hBn_le : ENNReal.ofReal q₀ ≤ μ (F r) := by
            calc ENNReal.ofReal q₀ = μ (B n) := by rw [hB_eq n, hval_n]
              _ ≤ μ (F r) := measure_mono hBn_sub
          have hq₀_le : (q₀ : ℝ) ≤ μ.real (F r) := by
            have := ENNReal.toReal_mono hFr_fin hBn_le
            simpa [measureReal_def, hq₀_mem.1.le] using this
          exact (lt_irrefl _
            (((le_max_right 0 (μ.real (F r))).trans_lt hq₀_gt).trans_le hq₀_le)).elim
        have hreal_eq : μ.real (F r) = r := le_antisymm hreal_le hreal_ge
        refine ⟨hreal_eq, ?_⟩
        rw [← ofReal_measureReal hFr_fin, hreal_eq]

end MonotoneSierpinskiChain

section ConcreteWitnesses

/-- Concrete positive witness on $\mathbb{R}$: `Measure.dirac 0` is bounded away from zero. -/
theorem isBoundedAwayFromZero_dirac_zero_real :
    IsBoundedAwayFromZero (Measure.dirac (0 : ℝ)) :=
  isBoundedAwayFromZero_dirac 0

/-- Non-vacuity witness on $\mathbb{R}$: there exists a nonzero measure on $\mathbb{R}$ bounded
away from zero. -/
theorem exists_isBoundedAwayFromZero_and_ne_zero_real :
    ∃ μ : Measure ℝ, IsBoundedAwayFromZero μ ∧ μ ≠ 0 := by
  refine ⟨Measure.dirac 0, isBoundedAwayFromZero_dirac_zero_real, fun h0 ↦ ?_⟩
  have h1 : (Measure.dirac (0 : ℝ)) univ = 0 := by simp [h0]
  simp at h1

/-- Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ is not bounded away from zero. -/
theorem not_isBoundedAwayFromZero_volume_restrict_Icc_real :
    ¬ IsBoundedAwayFromZero ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  have h_atomless : IsAtomless ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    IsAtomless.restrict measurableSet_Icc
  have hne0 : (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have h1 : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) = 0 := by simp [h0]
    rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc] at h1
    norm_num at h1
  exact IsAtomless.not_isBoundedAwayFromZero hne0

/-- Lebesgue measure on $\mathbb{R}$ is not bounded away from zero. -/
theorem not_isBoundedAwayFromZero_volume_real :
    ¬ IsBoundedAwayFromZero (volume : Measure ℝ) :=
  IsAtomless.not_isBoundedAwayFromZero fun h0 ↦ by
    have h1 : (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 0 := by simp [h0]
    rw [Real.volume_Icc] at h1
    norm_num at h1

/-- The geometric atomic probability measure $\sum_{n=0}^{\infty} 2^{-(n + 1)} \delta_n$ on
$\mathbb{N}$. -/
noncomputable def geometricAtomicMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n

/-- Defining formula for `MeasureTheory.geometricAtomicMeasure`. -/
theorem geometricAtomicMeasure_def :
    geometricAtomicMeasure =
      Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n :=
  rfl

/-- Singletons under `geometricAtomicMeasure` have geometric weights $2^{-(n + 1)}$. -/
@[simp, grind =]
theorem geometricAtomicMeasure_singleton (n : ℕ) :
    geometricAtomicMeasure {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [geometricAtomicMeasure_def, Measure.sum_apply _ (measurableSet_singleton n)]
  refine (tsum_eq_single n ?_).trans (by simp)
  intro k hkn
  simp [Measure.dirac_apply' k (measurableSet_singleton n), hkn]

/-- Evaluation of `geometricAtomicMeasure` on any subset of $\mathbb{N}$. -/
@[grind =]
theorem geometricAtomicMeasure_apply (A : Set ℕ) :
    geometricAtomicMeasure A =
      ∑' n : ℕ, A.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) n := by
  classical
  rw [geometricAtomicMeasure_def, Measure.sum_apply _ .of_discrete]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n ∈ A <;> simp [Measure.dirac_apply' n .of_discrete, hn]

/-- `geometricAtomicMeasure` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureGeometricAtomicMeasure :
    IsProbabilityMeasure geometricAtomicMeasure where
  measure_univ := by
    rw [geometricAtomicMeasure_apply]
    simp_rw [indicator_univ, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Every singleton $\{n\} \subseteq \mathbb{N}$ is an atom of `geometricAtomicMeasure`. -/
theorem isAtom_singleton_geometricAtomicMeasure (n : ℕ) :
    geometricAtomicMeasure.IsAtom {n} := by
  refine ⟨measurableSet_singleton n, ?_, fun B hBn _ ↦ ?_⟩
  · rw [geometricAtomicMeasure_singleton]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) (n + 1)
  · exact (subset_singleton_iff_eq.mp hBn).imp (fun h ↦ by simp [h]) fun h ↦ by simp [h]

/-- `geometricAtomicMeasure` is purely atomic on $\mathbb{N}$. -/
instance instIsPurelyAtomicGeometricAtomicMeasure : IsPurelyAtomic geometricAtomicMeasure where
  exists_isAtom_subset A _ hApos := by
    have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hApos
    obtain ⟨n, hn⟩ := hAne
    exact ⟨{n}, singleton_subset_iff.mpr hn, isAtom_singleton_geometricAtomicMeasure n⟩

/-- `geometricAtomicMeasure` is a purely atomic probability measure that is not bounded away from
zero. -/
theorem not_isBoundedAwayFromZero_geometricAtomicMeasure :
    ¬ IsBoundedAwayFromZero geometricAtomicMeasure := by
  intro h
  obtain ⟨r, hr, hbound⟩ := isBoundedAwayFromZero_iff.mp h
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hr))).exists
  have hpos : geometricAtomicMeasure {n} ≠ 0 := by
    rw [geometricAtomicMeasure_singleton]
    exact (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) (n + 1)).ne'
  exact (hbound (measurableSet_singleton n)).elim hpos fun hge ↦
    (hge.trans_lt (by simpa [geometricAtomicMeasure_singleton] using hn)).false

/-- Sharpness of $\mu(A) < \infty$ in `Measure.isAtom_iff_inter_sdiff`: for
$\mu = \infty \cdot \lambda|_{[0, 1]}$ on $\mathbb{R}$, $A = [0, 1]$ is a $\mu$-atom, yet
$B = [0, \tfrac{1}{2}]$ satisfies $\mu(A \cap B) = \infty \ne 0$ and
$\mu(A \setminus B) = \infty \ne 0$. -/
theorem not_isAtom_iff_inter_sdiff_top_smul_volume_Icc_real :
    let μ : Measure ℝ := (∞ : ℝ≥0∞) • ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
    μ.IsAtom (Icc (0 : ℝ) 1) ∧
      ∃ B, MeasurableSet B ∧ μ (Icc (0 : ℝ) 1 ∩ B) ≠ 0 ∧ μ (Icc (0 : ℝ) 1 \ B) ≠ 0 := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let μ : Measure ℝ := (∞ : ℝ≥0∞) • ν
  refine ⟨isAtom_Icc_and_exists_disjoint_pos_top_smul_volume.1, Icc (0 : ℝ) (1 / 2),
    measurableSet_Icc, ?_, ?_⟩
  · have hinter : Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) :=
      inter_eq_right.mpr fun x ⟨hx0, hx1⟩ ↦ ⟨hx0, by linarith⟩
    have hν_pos : ν (Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 / 2)) ≠ 0 := by
      rw [hinter, Measure.restrict_apply measurableSet_Icc, inter_comm, hinter, Real.volume_Icc]
      norm_num
    change ∞ * ν (Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 / 2)) ≠ 0
    rw [ENNReal.top_mul hν_pos]
    exact ENNReal.top_ne_zero
  · have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ Icc (0 : ℝ) (1 / 2) := fun x hx ↦
      ⟨⟨by linarith [hx.1], hx.2⟩, fun hx_le ↦ by linarith [hx.1, hx_le.2]⟩
    have hinter2 : Ioc (1 / 2 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Ioc (1 / 2) 1 :=
      inter_eq_left.mpr fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    have hIoc_pos : 0 < ν (Ioc (1 / 2 : ℝ) 1) := by
      rw [Measure.restrict_apply measurableSet_Ioc, hinter2, Real.volume_Ioc]
      norm_num
    have hν_pos : ν (Icc (0 : ℝ) 1 \ Icc (0 : ℝ) (1 / 2)) ≠ 0 :=
      (hIoc_pos.trans_le (measure_mono hsub)).ne'
    change ∞ * ν (Icc (0 : ℝ) 1 \ Icc (0 : ℝ) (1 / 2)) ≠ 0
    rw [ENNReal.top_mul hν_pos]
    exact ENNReal.top_ne_zero

/-- Sharpness of `[SigmaFinite μ₁]` in `Measure.mutuallySingular_iff_forall_exists_subset`:
every Borel set $E \subseteq \mathbb{R}$ contains a Borel subset $F \subseteq E$ with
$\mathrm{count}(F) = \mathrm{count}(E)$ and $\lambda|_{[0, 1]}(F) = 0$, yet
$\mathrm{count}$ and $\lambda|_{[0, 1]}$ are not mutually singular. -/
theorem not_mutuallySingular_count_volume_restrict_Icc_real :
    let μ₁ : Measure ℝ := Measure.count
    let μ₂ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    (∀ ⦃E : Set ℝ⦄, MeasurableSet E →
      ∃ F, MeasurableSet F ∧ F ⊆ E ∧ μ₁ F = μ₁ E ∧ μ₂ F = 0) ∧
      ¬ (μ₁ ⟂ₘ μ₂) := by
  classical
  let μ₁ : Measure ℝ := Measure.count
  let μ₂ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  refine ⟨fun E hE ↦ ?_, fun hms ↦ ?_⟩
  · by_cases hEc : E.Countable
    · refine ⟨E, hE, Subset.rfl, rfl, ?_⟩
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hEc.measure_zero volume))
        zero_le
    · have hE_inf : E.Infinite := fun hfin ↦ hEc hfin.countable
      let emb := @Infinite.natEmbedding E hE_inf.to_subtype
      let g : ℕ → ℝ := fun n ↦ (emb n : ℝ)
      have hg_inj : Function.Injective g := Subtype.val_injective.comp emb.injective
      let F : Set ℝ := Set.range g
      have hFc : F.Countable := Set.countable_range g
      have hF_inf : F.Infinite := Set.infinite_range_of_injective hg_inj
      refine ⟨F, hFc.measurableSet, fun _ ⟨n, hn⟩ ↦ hn ▸ (emb n).2, ?_, ?_⟩
      · rw [Measure.count_apply_infinite hF_inf, Measure.count_apply_infinite hE_inf]
      · exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hFc.measure_zero volume))
          zero_le
  · obtain ⟨S, hS, hS₁, hS₂⟩ := hms
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
      have hx1 : (1 : ℝ≥0∞) ≤ Measure.count S := by
        simpa using measure_mono (singleton_subset_iff.mpr hx) (μ := Measure.count)
      rw [hS₁] at hx1
      simp at hx1
    have hIcc_zero : μ₂ (Icc (0 : ℝ) 1) = 0 := by
      have hsub : Icc (0 : ℝ) 1 ⊆ Sᶜ := by simp [hS_empty]
      exact measure_mono_null hsub hS₂
    rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc] at hIcc_zero
    norm_num at hIcc_zero

end ConcreteWitnesses

end MeasureTheory
