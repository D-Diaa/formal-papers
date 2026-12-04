module

public import PaperLib.MeasureTheory.Capacity.DecompositionIntegral
public import PaperLib.MeasureTheory.Capacity.MonotoneMeasure
public import PaperLib.MeasureTheory.Capacity.SimpleDecompRepr
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Boolean Atom Refinement and Decomposition Integral Comparisons

This module establishes the Boolean atom partition refinement of finite simple-function
representations and uses it to compare the Pan integral, the superdecomposition (SD) integral, and
countable nonnegative lower decomposition integrals on monotone measure spaces.

## Main declarations

- `MeasureTheory.boolAtom`, `MeasureTheory.boolAtomRepr`: Boolean atom partition refinement of a
  finite family of measurable sets and its induced simple-function representation.
- `MeasureTheory.le_basicSum_boolAtomRepr`: on any sub-additive monotone measure space, refining a
  finite nonnegative measurable covering representation onto its Boolean atoms does not decrease
  its basic sum.
- `MeasureTheory.panIntegral_le_sdIntegral`,
  `MeasureTheory.panIntegral_eq_sdIntegral_of_isSubadditiveMeasure`: comparison and equality of
  the Pan and superdecomposition integrals for sub-additive monotone measures.
- `MeasureTheory.lowerDecompIntegral_countPartNonneg_eq_panIntegral`,
  `MeasureTheory.lowerDecompIntegral_countCoverNonneg_eq_sdIntegral`: equivalence of finite and
  countable nonnegative lower decomposition integrals when `μ(univ) < ∞`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Boolean Atom Partition Refinement -/

section BoolAtom

variable {X : Type*}

/-- The Boolean atom `(⋂ k ∈ S, A k) ∩ (⋂ k ∉ S, (A k)ᶜ)` determined by a subset
`S : Finset (Fin n)` of active indices from `A : Fin n → Set X`. -/
def boolAtom {n : ℕ} (A : Fin n → Set X) (S : Finset (Fin n)) : Set X :=
  (⋂ k ∈ S, A k) ∩ (⋂ k ∉ S, (A k)ᶜ)

theorem mem_boolAtom_iff {n : ℕ} {A : Fin n → Set X} {S : Finset (Fin n)} {x : X} :
    x ∈ boolAtom A S ↔ ∀ k : Fin n, k ∈ S ↔ x ∈ A k := by
  simp only [boolAtom, mem_inter_iff, mem_iInter, mem_compl_iff]
  constructor
  · rintro ⟨h1, h2⟩ k
    exact ⟨fun hk ↦ h1 k hk, fun hxk ↦ by_contra fun hk ↦ h2 k hk hxk⟩
  · intro h
    exact ⟨fun k hk ↦ (h k).mp hk, fun k hk hxk ↦ hk ((h k).mpr hxk)⟩

theorem measurableSet_boolAtom [MeasurableSpace X] {n : ℕ} {A : Fin n → Set X}
    (hM : ∀ k, MeasurableSet (A k)) (S : Finset (Fin n)) :
    MeasurableSet (boolAtom A S) := by
  have hcompl : (⋂ k ∉ S, (A k)ᶜ) = ⋂ k ∈ Sᶜ, (A k)ᶜ := by ext x; simp
  rw [boolAtom, hcompl]
  exact (Finset.measurableSet_biInter S fun k _ ↦ hM k).inter
    (Finset.measurableSet_biInter Sᶜ fun k _ ↦ (hM k).compl)

theorem pairwise_disjoint_boolAtom {n : ℕ} (A : Fin n → Set X) :
    Pairwise fun S T : Finset (Fin n) ↦ Disjoint (boolAtom A S) (boolAtom A T) := by
  intro S T hST
  rw [Set.disjoint_left]
  intro x hxS hxT
  rw [mem_boolAtom_iff] at hxS hxT
  apply hST
  ext k
  exact (hxS k).trans (hxT k).symm

theorem iUnion_boolAtom {n : ℕ} (A : Fin n → Set X) :
    (⋃ S : Finset (Fin n), boolAtom A S) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  classical
  refine ⟨Finset.univ.filter (fun k ↦ x ∈ A k), mem_boolAtom_iff.mpr fun k ↦ ?_⟩
  simp

theorem eq_biUnion_boolAtom {n : ℕ} (A : Fin n → Set X) (k : Fin n) :
    A k = ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ k ∈ S), boolAtom A S := by
  ext x
  simp only [mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hxk
    classical
    refine ⟨Finset.univ.filter (fun j ↦ x ∈ A j), ?_, mem_boolAtom_iff.mpr fun j ↦ by simp⟩
    simp [hxk]
  · rintro ⟨S, hkS, hxS⟩
    exact (mem_boolAtom_iff.mp hxS k).mp hkS

theorem eval_on_boolAtom {n : ℕ} (a : Fin n → ℝ) (A : Fin n → Set X) {S : Finset (Fin n)}
    {x : X} (hx : x ∈ boolAtom A S) :
    (∑ k : Fin n, (A k).indicator (fun _ ↦ a k) x) = ∑ k ∈ S, a k := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ S)]
  have h1 : (∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ S), (A k).indicator (fun _ ↦ a k) x) =
      ∑ k ∈ S, a k := by
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ∈ S) = S := by
      ext k; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [indicator_of_mem ((mem_boolAtom_iff.mp hx k).mp hk)]
  have h2 : (∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ S), (A k).indicator (fun _ ↦ a k) x) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [indicator_of_notMem (mt (mem_boolAtom_iff.mp hx k).mpr hk)]
  rw [h1, h2, add_zero]

/-- The finite partition representation obtained by refining `(a, A)` onto its `2^n` Boolean
atoms. -/
noncomputable def boolAtomRepr (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) : SimpleDecompRepr X :=
  let e := (Fintype.equivFin (Finset (Fin n))).symm
  .finite (Fintype.card (Finset (Fin n))) (fun i ↦ ∑ k ∈ e i, a k) (fun i ↦ boolAtom A (e i))

theorem boolAtomRepr_isMeasurable [MeasurableSpace X] {n : ℕ} (a : Fin n → ℝ)
    {A : Fin n → Set X} (hM : ∀ k, MeasurableSet (A k)) :
    (boolAtomRepr n a A).IsMeasurable :=
  fun _ ↦ measurableSet_boolAtom hM _

theorem boolAtomRepr_isNonnegCoeff {n : ℕ} {a : Fin n → ℝ} (hN : ∀ k, 0 ≤ a k)
    (A : Fin n → Set X) :
    (boolAtomRepr n a A).IsNonnegCoeff :=
  fun _ ↦ Finset.sum_nonneg fun k _ ↦ hN k

theorem boolAtomRepr_isPartition {n : ℕ} (a : Fin n → ℝ) (A : Fin n → Set X) :
    (boolAtomRepr n a A).IsPartition := by
  dsimp only [boolAtomRepr]
  rw [SimpleDecompRepr.isPartition_finite]
  let e := (Fintype.equivFin (Finset (Fin n))).symm
  refine ⟨fun i j hij ↦ pairwise_disjoint_boolAtom A (e.injective.ne hij), ?_⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hxU : x ∈ ⋃ S : Finset (Fin n), boolAtom A S := by
    rw [iUnion_boolAtom]; exact mem_univ x
  rcases mem_iUnion.mp hxU with ⟨S, hxS⟩
  exact ⟨e.symm S, by simpa [e] using hxS⟩

theorem evalEReal_boolAtomRepr (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set X) (x : X) :
    (boolAtomRepr n a A).evalEReal x = (SimpleDecompRepr.finite n a A).evalEReal x := by
  dsimp only [boolAtomRepr]
  rw [SimpleDecompRepr.evalEReal_finite, SimpleDecompRepr.evalEReal_finite, EReal.coe_eq_coe_iff]
  let e := (Fintype.equivFin (Finset (Fin n))).symm
  have hxU : x ∈ ⋃ S : Finset (Fin n), boolAtom A S := by
    rw [iUnion_boolAtom]; exact mem_univ x
  rcases mem_iUnion.mp hxU with ⟨S₀, hxS₀⟩
  let i₀ : Fin (Fintype.card (Finset (Fin n))) := e.symm S₀
  have hxi₀ : x ∈ boolAtom A (e i₀) := by simpa [i₀, e] using hxS₀
  rw [Finset.sum_eq_single i₀]
  · rw [indicator_of_mem hxi₀, ← eval_on_boolAtom a A hxi₀]
  · intro i _ hi
    rw [indicator_of_notMem]
    intro hxi
    exact Set.disjoint_left.mp (pairwise_disjoint_boolAtom A (e.injective.ne hi)) hxi hxi₀
  · intro h; exact absurd (Finset.mem_univ i₀) h

theorem le_basicSum_boolAtomRepr [MeasurableSpace X] {μ : Set X → ℝ≥0∞}
    (hμ : IsSubadditiveMeasure μ) {n : ℕ} {a : Fin n → ℝ} (hN : ∀ k, 0 ≤ a k)
    {A : Fin n → Set X} (hM : ∀ k, MeasurableSet (A k)) :
    (SimpleDecompRepr.finite n a A).basicSum μ ≤ (boolAtomRepr n a A).basicSum μ := by
  have hN_atom : (boolAtomRepr n a A).IsNonnegCoeff := boolAtomRepr_isNonnegCoeff hN A
  have hN_orig : (SimpleDecompRepr.finite n a A).IsNonnegCoeff := hN
  rw [SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hN_orig trivial,
    SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hN_atom trivial,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  dsimp only [boolAtomRepr]
  rw [SimpleDecompRepr.basicSumENNReal_finite, SimpleDecompRepr.basicSumENNReal_finite]
  let e := (Fintype.equivFin (Finset (Fin n))).symm
  have hreindex : (∑ i : Fin (Fintype.card (Finset (Fin n))),
      ENNReal.ofReal (∑ k ∈ e i, a k) * μ (boolAtom A (e i))) =
      ∑ S : Finset (Fin n), ENNReal.ofReal (∑ k ∈ S, a k) * μ (boolAtom A S) :=
    Equiv.sum_comp e fun S ↦ ENNReal.ofReal (∑ k ∈ S, a k) * μ (boolAtom A S)
  rw [hreindex]
  have hexpand : (∑ S : Finset (Fin n), ENNReal.ofReal (∑ k ∈ S, a k) * μ (boolAtom A S)) =
      ∑ k : Fin n, ENNReal.ofReal (a k) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ k ∈ S), μ (boolAtom A S) := by
    have h1 : ∀ S : Finset (Fin n),
        ENNReal.ofReal (∑ k ∈ S, a k) * μ (boolAtom A S) =
          ∑ k ∈ S, ENNReal.ofReal (a k) * μ (boolAtom A S) := by
      intro S
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hN k), Finset.sum_mul]
    simp_rw [h1]
    classical
    have h2 : ∀ S : Finset (Fin n),
        (∑ k ∈ S, ENNReal.ofReal (a k) * μ (boolAtom A S)) =
          ∑ k : Fin n, if k ∈ S then ENNReal.ofReal (a k) * μ (boolAtom A S) else 0 := by
      intro S
      rw [← Finset.sum_filter]
      congr 1
      ext k; simp
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hexpand]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have heq := eq_biUnion_boolAtom A k
  calc μ (A k) = μ (⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ k ∈ S), boolAtom A S) := by
        rw [← heq]
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ k ∈ S), μ (boolAtom A S) :=
        hμ.biUnion_le_sum _ (boolAtom A) (fun S _ ↦ measurableSet_boolAtom hM S)
          (fun S _ T _ hST ↦ pairwise_disjoint_boolAtom A hST)

end BoolAtom

/-! ### Comparison of Partition, Covering, and Countable Lower Decomposition Integrals -/

section Comparison

variable {X : Type*} [MeasurableSpace X]

/-- The Pan integral is always at most the superdecomposition (SD) integral. -/
theorem panIntegral_le_sdIntegral (μ : Set X → ℝ≥0∞) (f : X → ℝ) :
    panIntegral μ f ≤ sdIntegral μ f := by
  rw [panIntegral_def, lowerDecompIntegral_def]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  rcases hφ with ⟨n, a, A, rfl, hM, hN, hP⟩
  exact le_lowerDecompIntegral ⟨n, a, A, rfl, hM, hN, hP.2⟩ hle

/-- On any sub-additive monotone measure space, the Pan integral and superdecomposition (SD)
integral coincide for every real-valued function. -/
theorem panIntegral_eq_sdIntegral_of_isSubadditiveMeasure {μ : Set X → ℝ≥0∞}
    (hμ : IsSubadditiveMeasure μ) (f : X → ℝ) :
    panIntegral μ f = sdIntegral μ f := by
  apply le_antisymm (panIntegral_le_sdIntegral μ f)
  rw [sdIntegral_def, lowerDecompIntegral_def]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  rcases hφ with ⟨n, a, A, rfl, hM, hN, hC⟩
  let ψ := boolAtomRepr n a A
  have hψ_mem : DecompSimpleFamily.finPartNonneg.Mem μ ψ :=
    ⟨_, _, _, rfl, boolAtomRepr_isMeasurable a hM, boolAtomRepr_isNonnegCoeff hN A,
      boolAtomRepr_isPartition a A⟩
  have hψ_le : ∀ x, ψ.evalEReal x ≤ (f x : EReal) := by
    intro x
    rw [evalEReal_boolAtomRepr]
    exact hle x
  calc (SimpleDecompRepr.finite n a A).basicSum μ
      ≤ ψ.basicSum μ := le_basicSum_boolAtomRepr hμ hN hM
    _ ≤ panIntegral μ f := le_lowerDecompIntegral hψ_mem hψ_le

private lemma ereal_coe_ennreal_iSup {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ((⨆ i, f i : ℝ≥0∞) : EReal) = ⨆ i, (f i : EReal) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  apply le_antisymm
  · refine EReal.le_of_forall_lt_iff_le.mp fun r hx ↦ ?_
    rcases lt_or_ge r 0 with hr | hr
    · have hcontra : (0 : EReal) < (0 : EReal) :=
        calc (0 : EReal) ≤ (f i₀ : EReal) := EReal.coe_ennreal_nonneg _
          _ ≤ ⨆ i, (f i : EReal) := le_iSup (fun i ↦ (f i : EReal)) i₀
          _ < (r : EReal) := hx
          _ < (0 : EReal) := EReal.coe_lt_coe_iff.mpr hr
      exact absurd hcontra (lt_irrefl _)
    · have hfi_le : ∀ i, f i ≤ ENNReal.ofReal r := fun i ↦ by
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr]
        exact (le_iSup (fun j ↦ (f j : EReal)) i).trans hx.le
      calc ((⨆ i, f i : ℝ≥0∞) : EReal)
          ≤ ((ENNReal.ofReal r : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iSup_le hfi_le)
        _ = (r : EReal) := by rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
  · exact iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup f i)

private lemma coe_ennreal_finset_sum_ofReal {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    ((∑ i ∈ s, ENNReal.ofReal (g i) : ℝ≥0∞) : EReal) = ∑ i ∈ s, ((g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add,
      EReal.coe_ennreal_ofReal, max_eq_left (hg a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- The lower decomposition integral over `𝒮^{P+}_μ` is at most the Pan integral. -/
theorem lowerDecompIntegral_countPartNonneg_le_panIntegral (μ : Set X → ℝ≥0∞) (f : X → ℝ) :
    lowerDecompIntegral μ .countPartNonneg f ≤ panIntegral μ f := by
  rw [lowerDecompIntegral_def]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  rcases hφ with ⟨a, A, rfl, hM, hN, hP, hS⟩
  rw [SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hN hS,
    SimpleDecompRepr.basicSumENNReal_countable, ENNReal.tsum_eq_iSup_nat,
    ereal_coe_ennreal_iSup]
  refine iSup_le fun N ↦ ?_
  let tailSet : Set X := (⋃ k : Fin N, A k)ᶜ
  let φN : SimpleDecompRepr X :=
    .finite (N + 1) (fun i ↦ if (i : ℕ) < N then a i else 0)
      (fun i ↦ if (i : ℕ) < N then A i else tailSet)
  have hφN_M : φN.IsMeasurable := by
    intro i; dsimp only [φN]; split_ifs
    · exact hM i
    · exact (MeasurableSet.iUnion fun k : Fin N ↦ hM k).compl
  have hφN_N : φN.IsNonnegCoeff := by
    intro i; dsimp only [φN]; split_ifs
    · exact hN i
    · exact le_rfl
  have hφN_P : φN.IsPartition := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only [φN]
      split_ifs with hi hj hj
      · exact hP.1 (Fin.val_ne_of_ne hij)
      · exact Set.disjoint_compl_right_iff_subset.mpr
          (subset_iUnion (fun k : Fin N ↦ A k) ⟨i, hi⟩)
      · exact Set.disjoint_compl_left_iff_subset.mpr
          (subset_iUnion (fun k : Fin N ↦ A k) ⟨j, hj⟩)
      · exact absurd (Fin.ext (by omega)) hij
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x ∈ ⋃ k : Fin N, A k
      · rcases mem_iUnion.mp hx with ⟨k, hxk⟩
        exact ⟨Fin.castSucc k, by simp [hxk]⟩
      · simp only [mem_iUnion, not_exists] at hx
        exact ⟨Fin.last N, by simp [tailSet, hx]⟩
  have hφN_le : ∀ x, φN.evalEReal x ≤ (f x : EReal) := by
    intro x
    have hx : ((∑' i, ENNReal.ofReal ((A i).indicator (fun _ ↦ a i) x) : ℝ≥0∞) : EReal) ≤
        (f x : EReal) := by
      have h1 := hle x
      rwa [SimpleDecompRepr.evalEReal_countable_of_nonneg hN] at h1
    calc φN.evalEReal x
          = ((∑ i ∈ Finset.range N, ENNReal.ofReal ((A i).indicator (fun _ ↦ a i) x) :
              ℝ≥0∞) : EReal) := by
            rw [coe_ennreal_finset_sum_ofReal _ _
              (fun i _ ↦ indicator_nonneg (fun _ _ ↦ hN i) x)]
            dsimp only [φN]
            rw [SimpleDecompRepr.evalEReal_finite, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
              indicator_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
            induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
            | empty => simp
            | insert b s hb ih => simp [Finset.sum_insert hb, EReal.coe_add, ih]
        _ ≤ ((∑' i, ENNReal.ofReal ((A i).indicator (fun _ ↦ a i) x) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_le_coe_ennreal_iff]
            exact sum_le_tsum (Finset.range N)
        _ ≤ (f x : EReal) := hx
  have hφN_sum : φN.basicSum μ =
      ((∑ i ∈ Finset.range N, ENNReal.ofReal (a i) * μ (A i) : ℝ≥0∞) : EReal) := by
    rw [SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hφN_N trivial,
      EReal.coe_ennreal_eq_coe_ennreal_iff]
    dsimp only [φN]
    rw [SimpleDecompRepr.basicSumENNReal_finite, Fin.sum_univ_castSucc,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [← hφN_sum]
  exact le_lowerDecompIntegral ⟨N + 1, _, _, rfl, hφN_M, hφN_N, hφN_P⟩ hφN_le

/-- The lower decomposition integral over `𝒮^{C+}_μ` is at most the SD integral. -/
theorem lowerDecompIntegral_countCoverNonneg_le_sdIntegral (μ : Set X → ℝ≥0∞) (f : X → ℝ) :
    lowerDecompIntegral μ .countCoverNonneg f ≤ sdIntegral μ f := by
  rw [lowerDecompIntegral_def]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  rcases hφ with ⟨a, A, rfl, hM, hN, hC, hS⟩
  rw [SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hN hS,
    SimpleDecompRepr.basicSumENNReal_countable, ENNReal.tsum_eq_iSup_nat,
    ereal_coe_ennreal_iSup]
  refine iSup_le fun N ↦ ?_
  let φN : SimpleDecompRepr X :=
    .finite (N + 1) (fun i ↦ if (i : ℕ) < N then a i else 0)
      (fun i ↦ if (i : ℕ) < N then A i else univ)
  have hφN_M : φN.IsMeasurable := by
    intro i; dsimp only [φN]; split_ifs
    · exact hM i
    · exact MeasurableSet.univ
  have hφN_N : φN.IsNonnegCoeff := by
    intro i; dsimp only [φN]; split_ifs
    · exact hN i
    · exact le_rfl
  have hφN_C : φN.IsCovering := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⟨N, Nat.lt_succ_self N⟩, by simp⟩
  have hφN_le : ∀ x, φN.evalEReal x ≤ (f x : EReal) := by
    intro x
    have hx : ((∑' i, ENNReal.ofReal ((A i).indicator (fun _ ↦ a i) x) : ℝ≥0∞) : EReal) ≤
        (f x : EReal) := by
      have h1 := hle x
      rwa [SimpleDecompRepr.evalEReal_countable_of_nonneg hN] at h1
    calc φN.evalEReal x
          = ((∑ i ∈ Finset.range N, ENNReal.ofReal ((A i).indicator (fun _ ↦ a i) x) :
              ℝ≥0∞) : EReal) := by
            rw [coe_ennreal_finset_sum_ofReal _ _
              (fun i _ ↦ indicator_nonneg (fun _ _ ↦ hN i) x)]
            dsimp only [φN]
            rw [SimpleDecompRepr.evalEReal_finite, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
              indicator_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
            induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
            | empty => simp
            | insert b s hb ih => simp [Finset.sum_insert hb, EReal.coe_add, ih]
        _ ≤ ((∑' i, ENNReal.ofReal ((A i).indicator (fun _ ↦ a i) x) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_le_coe_ennreal_iff]
            exact sum_le_tsum (Finset.range N)
        _ ≤ (f x : EReal) := hx
  have hφN_sum : φN.basicSum μ =
      ((∑ i ∈ Finset.range N, ENNReal.ofReal (a i) * μ (A i) : ℝ≥0∞) : EReal) := by
    rw [SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hφN_N trivial,
      EReal.coe_ennreal_eq_coe_ennreal_iff]
    dsimp only [φN]
    rw [SimpleDecompRepr.basicSumENNReal_finite, Fin.sum_univ_castSucc,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [← hφN_sum]
  exact le_lowerDecompIntegral ⟨N + 1, _, _, rfl, hφN_M, hφN_N, hφN_C⟩ hφN_le

/-- When `μ(univ) < ∞`, the lower decomposition integral over `𝒮^{P+}_μ` equals the Pan integral. -/
theorem lowerDecompIntegral_countPartNonneg_eq_panIntegral {μ : Set X → ℝ≥0∞}
    (hμ : IsMonotoneMeasure μ) (hfin : μ univ ≠ ⊤) (f : X → ℝ) :
    lowerDecompIntegral μ .countPartNonneg f = panIntegral μ f := by
  apply le_antisymm (lowerDecompIntegral_countPartNonneg_le_panIntegral μ f)
  rw [panIntegral_def, lowerDecompIntegral_def]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  rcases hφ with ⟨n, a, A, rfl, hM, hN, hP⟩
  have hAk_fin : ∀ k : Fin n, a k ≠ 0 → μ (A k) ≠ ⊤ := fun k _ ↦
    ne_top_of_le_ne_top hfin (hμ.mono (hM k) MeasurableSet.univ (subset_univ (A k)))
  have hS := SimpleDecompRepr.padCountable_isSummableWith hAk_fin
  rw [← SimpleDecompRepr.basicSum_padCountable hS hAk_fin]
  refine le_lowerDecompIntegral
    ⟨_, _, rfl, SimpleDecompRepr.padCountable_isMeasurable hM,
      SimpleDecompRepr.padCountable_isNonnegCoeff hN,
      SimpleDecompRepr.padCountable_isPartition hP, hS⟩ fun x ↦ ?_
  rw [SimpleDecompRepr.evalEReal_padCountable]
  exact hle x

/-- When `μ(univ) < ∞`, the lower decomposition integral over `𝒮^{C+}_μ` equals the SD integral. -/
theorem lowerDecompIntegral_countCoverNonneg_eq_sdIntegral {μ : Set X → ℝ≥0∞}
    (hμ : IsMonotoneMeasure μ) (hfin : μ univ ≠ ⊤) (f : X → ℝ) :
    lowerDecompIntegral μ .countCoverNonneg f = sdIntegral μ f := by
  apply le_antisymm (lowerDecompIntegral_countCoverNonneg_le_sdIntegral μ f)
  rw [sdIntegral_def, lowerDecompIntegral_def]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  rcases hφ with ⟨n, a, A, rfl, hM, hN, hC⟩
  have hAk_fin : ∀ k : Fin n, a k ≠ 0 → μ (A k) ≠ ⊤ := fun k _ ↦
    ne_top_of_le_ne_top hfin (hμ.mono (hM k) MeasurableSet.univ (subset_univ (A k)))
  have hS := SimpleDecompRepr.padCountable_isSummableWith hAk_fin
  rw [← SimpleDecompRepr.basicSum_padCountable hS hAk_fin]
  refine le_lowerDecompIntegral
    ⟨_, _, rfl, SimpleDecompRepr.padCountable_isMeasurable hM,
      SimpleDecompRepr.padCountable_isNonnegCoeff hN,
      SimpleDecompRepr.padCountable_isCovering hC, hS⟩ fun x ↦ ?_
  rw [SimpleDecompRepr.evalEReal_padCountable]
  exact hle x

end Comparison

end MeasureTheory
