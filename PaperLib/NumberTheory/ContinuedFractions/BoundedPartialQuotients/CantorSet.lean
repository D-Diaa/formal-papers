module

public import PaperLib.NumberTheory.ContinuedFractions.BoundedPartialQuotients.WordContinuants
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Bounded Partial Quotient Cantor Sets, Canonical Bijection, and Finite Badness

This module develops the metric, topological, and Diophantine API for real numbers whose regular
continued-fraction partial quotients are bounded by `A : ℕ`:
1. **Bounded partial quotient sets and cylinders**: `boundedCFSetInf A` (`F_A^∞`),
   `boundedCFSetRat A`, `boundedCFSet A` (`F_A`), `boundedCFDim A` (`δ_A`),
   `boundedCFCylinder A w` (`F_A(w)`), `boundedCFRationals A q` (`M_A(q)`), and
   `boundedCFRationalsIn A q I` (`M_A(q; I)`), together with compactness, bad-approximability
   inclusion, Hausdorff-dimension stability, and two-sided cylinder diameter bounds.
2. **Canonical finite CF uniqueness and finite badness**: `eq_of_cfBranch_zero_eq`, `canonicalWord`
   bijection with `M_A(q)`, cylinder membership equivalence, and the uniform Diophantine lower bound
   `1 / (A + 2) ≤ n * Real.distInt (n * a / q)` for `a ∈ M_A(q)` and `1 ≤ n < q`.

## Main declarations

- **Bounded CF sets & cylinders**: `PaperLib.GenContFract.boundedCFSetInf`,
  `PaperLib.GenContFract.boundedCFSetRat`, `PaperLib.GenContFract.boundedCFSet`,
  `PaperLib.GenContFract.boundedCFDim`, `PaperLib.GenContFract.boundedCFCylinder`,
  `PaperLib.GenContFract.boundedCFRationals`, `PaperLib.GenContFract.boundedCFRationalsIn`,
  `PaperLib.GenContFract.boundedCFSetInf_subset_badlyApproximable`,
  `PaperLib.GenContFract.boundedCFCylinder_eq`,
  `PaperLib.GenContFract.boundedCFSetInf_inter_boundedCFCylinder`,
  `PaperLib.GenContFract.isCompact_boundedCFSetInf`,
  `PaperLib.GenContFract.isCompact_boundedCFSet`,
  `PaperLib.GenContFract.isCompact_boundedCFCylinder`,
  `PaperLib.GenContFract.dimH_boundedCFSet_eq`,
  `PaperLib.GenContFract.diam_boundedCFCylinder_le`,
  `PaperLib.GenContFract.diam_boundedCFCylinder_ge`,
  `PaperLib.GenContFract.abs_sub_cfBranch_zero_le_of_mem_boundedCFCylinder`.
- **Canonical bijection & finite badness**: `PaperLib.GenContFract.eq_of_cfBranch_zero_eq`,
  `PaperLib.GenContFract.exists_unique_canonicalWord_of_mem_boundedCFRationals`,
  `PaperLib.GenContFract.canonicalWord`,
  `PaperLib.GenContFract.mem_boundedCFRationalsIn_cylinder_iff`,
  `PaperLib.GenContFract.finite_badness_of_mem_boundedCFRationals`.
-/

public section

open Filter Set Topology

namespace PaperLib.GenContFract

open _root_.GenContFract

private def wordToSeq (w : List ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if h : j - 1 < w.length then w[j - 1] else c (j - w.length)

private lemma wordToSeq_lt {w : List ℕ} (c : ℕ → ℕ) {i : ℕ} (hi : i < w.length) :
    wordToSeq w c (i + 1) = w[i] := by simp [wordToSeq, hi]

private lemma wordToSeq_ge {w : List ℕ} (c : ℕ → ℕ) {i : ℕ} (hi : w.length ≤ i) :
    wordToSeq w c (i + 1) = c (i + 1 - w.length) := by
  simp [wordToSeq, show ¬(i < w.length) by omega]

private lemma cfDenSeq_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfDenSeq (wordToSeq w c) w.length = wordDen w := by
  rw [cfDenSeq_eq_continuant, wordDen_def]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact wordToSeq_lt c (by simpa using h1)

private lemma cfDenPrev_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfDenPrev (wordToSeq w c) w.length = wordDenPrev w := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.length_append, List.length_singleton, cfDenPrev_succ,
      wordDenPrev_append_singleton, cfDenSeq_eq_continuant, wordDen_def]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    have hi : i < u.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [wordToSeq_lt c (by
      simp
      omega), List.getElem_append_left hi]

private lemma cfNumSeqInt_zero_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfNumSeqInt 0 (wordToSeq w c) w.length = (wordNum w : ℤ) := by
  cases w with | nil => simp | cons a t =>
    rw [List.length_cons, cfNumSeqInt_def, zero_mul, zero_add,
      cfNum_succ_eq_continuant, wordNum_def]
    congr 1
    congr 1
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    have hi : i < t.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [wordToSeq_lt c (by
      simp
      omega), List.getElem_cons_succ]

private lemma cfNumZeroPrev_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfNumZeroPrev (wordToSeq w c) w.length = (wordNumPrev w : ℤ) := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.length_append, List.length_singleton, cfNumZeroPrev_succ,
      wordNumPrev_append_singleton, ← cfNumSeqInt_zero_wordToSeq u c]
    exact cfNumSeqInt_zero_congr fun j hj1 hj2 ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have hi : i < u.length := by omega
      rw [wordToSeq_lt c (by
        simp
        omega), wordToSeq_lt c hi, List.getElem_append_left hi]

private lemma cfBranch_eq_cylinderParamEval (w : List ℕ) (c : ℕ → ℕ) (x : ℝ) :
    cfBranch w x = cylinderParamEval (wordToSeq w c) w.length x := by
  rw [cfBranch_def, cylinderParamEval_def, cfNumSeqInt_zero_wordToSeq, cfNumZeroPrev_wordToSeq,
    cfDenSeq_wordToSeq, cfDenPrev_wordToSeq]
  push_cast
  ring


/-! ### Bounded Partial Quotient Sets, Cylinders, and Rational Sets -/

section BoundedSets

/-- The irrational Cantor set `F_A^∞ = {[0; c₁, c₂, …] : 1 ≤ cⱼ ≤ A}`. -/
def boundedCFSetInf (A : ℕ) : Set ℝ :=
  {x : ℝ | ∃ c : ℕ → ℕ, (∀ j, 1 ≤ c (j + 1) ∧ c (j + 1) ≤ A) ∧ x = infEvalInt 0 c}

theorem boundedCFSetInf_def (A : ℕ) :
    boundedCFSetInf A =
      {x : ℝ | ∃ c : ℕ → ℕ, (∀ j, 1 ≤ c (j + 1) ∧ c (j + 1) ≤ A) ∧ x = infEvalInt 0 c} := by rfl

@[grind =] theorem mem_boundedCFSetInf_iff {A : ℕ} {x : ℝ} :
    x ∈ boundedCFSetInf A ↔
      ∃ c : ℕ → ℕ, (∀ j, 1 ≤ c (j + 1) ∧ c (j + 1) ≤ A) ∧ x = infEvalInt 0 c := by rfl

/-- The canonical rational set with all partial quotients at most `A`. -/
def boundedCFSetRat (A : ℕ) : Set ℝ :=
  {x : ℝ | ∃ w : List ℕ, IsCanonicalAdmissible A w ∧ x = cfBranch w 0}

theorem boundedCFSetRat_def (A : ℕ) :
    boundedCFSetRat A =
      {x : ℝ | ∃ w : List ℕ, IsCanonicalAdmissible A w ∧ x = cfBranch w 0} := by rfl

@[grind =] theorem mem_boundedCFSetRat_iff {A : ℕ} {x : ℝ} :
    x ∈ boundedCFSetRat A ↔
      ∃ w : List ℕ, IsCanonicalAdmissible A w ∧ x = cfBranch w 0 := by rfl

/-- The compact bounded partial quotient set `F_A = F_A^∞ ∪ boundedCFSetRat A`. -/
def boundedCFSet (A : ℕ) : Set ℝ := boundedCFSetInf A ∪ boundedCFSetRat A

theorem boundedCFSet_def (A : ℕ) :
    boundedCFSet A = boundedCFSetInf A ∪ boundedCFSetRat A := by rfl

@[simp, grind =] theorem mem_boundedCFSet_iff {A : ℕ} {x : ℝ} :
    x ∈ boundedCFSet A ↔ x ∈ boundedCFSetInf A ∨ x ∈ boundedCFSetRat A := by rfl

/-- The real Hausdorff dimension `δ_A = (dimH F_A^∞).toReal`. -/
noncomputable def boundedCFDim (A : ℕ) : ℝ := (dimH (boundedCFSetInf A)).toReal

theorem boundedCFDim_def (A : ℕ) : boundedCFDim A = (dimH (boundedCFSetInf A)).toReal := by rfl

/-- Symbolic cylinder `F_A(w)` of elements of `F_A` whose canonical expansion begins with `w`. -/
def boundedCFCylinder (A : ℕ) (w : List ℕ) : Set ℝ :=
  {x : ℝ | (∃ c : ℕ → ℕ, (∀ j, 1 ≤ c (j + 1) ∧ c (j + 1) ≤ A) ∧
      (∀ j (hj : j < w.length), c (j + 1) = w[j]) ∧ x = infEvalInt 0 c) ∨
    (∃ v : List ℕ, IsCanonicalAdmissible A v ∧ w <+: v ∧ x = cfBranch v 0)}

theorem boundedCFCylinder_def (A : ℕ) (w : List ℕ) :
    boundedCFCylinder A w =
      {x : ℝ | (∃ c : ℕ → ℕ, (∀ j, 1 ≤ c (j + 1) ∧ c (j + 1) ≤ A) ∧
          (∀ j (hj : j < w.length), c (j + 1) = w[j]) ∧ x = infEvalInt 0 c) ∨
        (∃ v : List ℕ, IsCanonicalAdmissible A v ∧ w <+: v ∧ x = cfBranch v 0)} := by rfl

@[grind =] theorem mem_boundedCFCylinder_iff {A : ℕ} {w : List ℕ} {x : ℝ} :
    x ∈ boundedCFCylinder A w ↔
      (∃ c : ℕ → ℕ, (∀ j, 1 ≤ c (j + 1) ∧ c (j + 1) ≤ A) ∧
        (∀ j (hj : j < w.length), c (j + 1) = w[j]) ∧ x = infEvalInt 0 c) ∨
      (∃ v : List ℕ, IsCanonicalAdmissible A v ∧ w <+: v ∧ x = cfBranch v 0) := by rfl

/-- The finite set `M_A(q) = {1 ≤ a < q : gcd(a, q) = 1, a / q ∈ F_A}`. -/
noncomputable def boundedCFRationals (A q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 q).filter fun a ↦ Nat.Coprime a q ∧ (a : ℝ) / q ∈ boundedCFSet A

theorem boundedCFRationals_def (A q : ℕ) :
    boundedCFRationals A q =
      @Finset.filter ℕ (fun a ↦ Nat.Coprime a q ∧ (a : ℝ) / q ∈ boundedCFSet A)
        (Classical.decPred _) (Finset.Ioo 0 q) := by
  classical
  ext a
  simp [boundedCFRationals]

@[grind =] theorem mem_boundedCFRationals_iff {A q a : ℕ} :
    a ∈ boundedCFRationals A q ↔
      0 < a ∧ a < q ∧ Nat.Coprime a q ∧ (a : ℝ) / q ∈ boundedCFSet A := by
  classical
  rw [boundedCFRationals_def]
  simp [and_assoc]

/-- The localized finite set `M_A(q; I) = {a ∈ M_A(q) : a / q ∈ I}`. -/
noncomputable def boundedCFRationalsIn (A q : ℕ) (I : Set ℝ) : Finset ℕ := by
  classical
  exact (boundedCFRationals A q).filter fun a ↦ (a : ℝ) / q ∈ I

theorem boundedCFRationalsIn_def (A q : ℕ) (I : Set ℝ) :
    boundedCFRationalsIn A q I =
      @Finset.filter ℕ (fun a ↦ (a : ℝ) / q ∈ I) (Classical.decPred _)
        (boundedCFRationals A q) := by
  classical
  ext a
  simp [boundedCFRationalsIn]

@[simp, grind =] theorem mem_boundedCFRationalsIn_iff {A q a : ℕ} {I : Set ℝ} :
    a ∈ boundedCFRationalsIn A q I ↔ a ∈ boundedCFRationals A q ∧ (a : ℝ) / q ∈ I := by
  classical
  rw [boundedCFRationalsIn_def]
  simp

private lemma pos_of_succ_pos {c : ℕ → ℕ} (hc : ∀ j, 1 ≤ c (j + 1)) :
    ∀ i, 1 ≤ i → 1 ≤ c i := fun i hi ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact hc k

theorem boundedCFSetInf_subset_Ioo_zero_one (A : ℕ) : boundedCFSetInf A ⊆ Ioo (0 : ℝ) 1 := by
  rintro x ⟨c, hc, rfl⟩
  have hc1 := pos_of_succ_pos fun j ↦ (hc j).1
  exact ⟨infEvalInt_zero_pos hc1, infEvalInt_zero_lt_one hc1⟩

theorem boundedCFSetRat_subset_Ioo_zero_one (A : ℕ) : boundedCFSetRat A ⊆ Ioo (0 : ℝ) 1 := by
  rintro x ⟨w, hw, rfl⟩
  obtain ⟨hq2, hp1, hlt⟩ := wordDen_wordNum_bounds_of_isCanonicalWord hw.1.one_le hw.2
  rw [cfBranch_zero]
  have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos (Nat.cast_pos.mpr hp1) hq, (div_lt_one hq).mpr (Nat.cast_lt.mpr hlt)⟩

theorem boundedCFSet_subset_Ioo_zero_one (A : ℕ) : boundedCFSet A ⊆ Ioo (0 : ℝ) 1 :=
  union_subset (boundedCFSetInf_subset_Ioo_zero_one A) (boundedCFSetRat_subset_Ioo_zero_one A)

theorem boundedCFSetInf_subset_irrational (A : ℕ) : ∀ x ∈ boundedCFSetInf A, Irrational x := by
  rintro x ⟨c, hc, rfl⟩
  exact irrational_infEvalInt 0 (pos_of_succ_pos fun j ↦ (hc j).1)

/-- Every element of `boundedCFSetInf A` is badly approximable (`TauCeti.BadlyApproximable`). -/
theorem boundedCFSetInf_subset_badlyApproximable (A : ℕ) :
    ∀ x ∈ boundedCFSetInf A, TauCeti.BadlyApproximable x := by
  rintro x hx
  have hirr := boundedCFSetInf_subset_irrational A x hx
  have hx01 : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (boundedCFSetInf_subset_Ioo_zero_one A hx)
  obtain ⟨c, hc, rfl⟩ := hx
  rw [TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients, Real.hasBoundedPartialQuotients_iff]
  refine ⟨hirr, A, fun k ↦ ?_⟩
  have hpart := of_partDens_get?_eq_cfDigit hx01 (hirr.not_of_terminatedAt k)
  have hdig : cfDigit (infEvalInt 0 c) (k + 1) = c (k + 1) :=
    cfDigit_infEvalInt_zero (pos_of_succ_pos fun j ↦ (hc j).1) (Nat.succ_pos k)
  rw [Real.partialQuotient_def, hpart, hdig]
  dsimp only
  rw [Nat.floor_natCast]
  exact (hc k).2

theorem boundedCFSetInf_mono {A B : ℕ} (hAB : A ≤ B) : boundedCFSetInf A ⊆ boundedCFSetInf B := by
  rintro x ⟨c, hc, rfl⟩
  exact ⟨c, fun j ↦ ⟨(hc j).1, (hc j).2.trans hAB⟩, rfl⟩

theorem boundedCFSetRat_mono {A B : ℕ} (hAB : A ≤ B) : boundedCFSetRat A ⊆ boundedCFSetRat B := by
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hw.mono hAB, rfl⟩

theorem boundedCFSet_mono {A B : ℕ} (hAB : A ≤ B) : boundedCFSet A ⊆ boundedCFSet B :=
  union_subset_union (boundedCFSetInf_mono hAB) (boundedCFSetRat_mono hAB)

@[simp, grind =]
theorem boundedCFCylinder_nil (A : ℕ) : boundedCFCylinder A [] = boundedCFSet A := by
  ext x
  simp only [mem_boundedCFCylinder_iff, mem_boundedCFSet_iff, mem_boundedCFSetInf_iff,
    mem_boundedCFSetRat_iff, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff, forall_const,
    true_and, List.nil_prefix]

/-- Self-similar image decomposition of `boundedCFCylinder A w`. -/
theorem boundedCFCylinder_eq {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    boundedCFCylinder A w =
      {x : ℝ | IsCanonicalWord w ∧ x = cfBranch w 0} ∪ cfBranch w '' boundedCFSet A := by
  ext x
  constructor
  · rintro (⟨c, hc, hpre, rfl⟩ | ⟨v, hv, hpref, rfl⟩)
    · right
      let c' : ℕ → ℕ := fun j ↦ c (w.length + j)
      have hc' : ∀ j, 1 ≤ c' (j + 1) ∧ c' (j + 1) ≤ A := fun j ↦ by
        simpa [c', Nat.add_assoc] using hc (w.length + j)
      refine ⟨infEvalInt 0 c', Or.inl ⟨c', hc', rfl⟩, ?_⟩
      rw [← infEvalInt_prepend_eq_cfBranch hw.one_le fun j ↦ (hc' j).1, infEvalInt_def,
        infEvalInt_def]
      congr 1
      ext n
      simp only [finEvalInt_def]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with hlt
      · exact (hpre i hlt).symm
      · simp only [c']
        congr 1
        omega
    · obtain ⟨u, rfl⟩ := hpref
      cases u with
      | nil =>
        left
        rw [List.append_nil] at hv ⊢
        exact ⟨hv.2, rfl⟩
      | cons b t =>
        right
        have hbt_adm : IsAdmissibleWord A (b :: t) := (isAdmissibleWord_append.mp hv.1).2
        have hbt_can : IsCanonicalWord (b :: t) := by
          obtain ⟨r, d, hrd, hd2⟩ := hv.2
          have hlast : (b :: t).getLast (List.cons_ne_nil b t) = d := by
            have h1 : (w ++ b :: t).getLast (List.append_ne_nil_of_right_ne_nil w
                (List.cons_ne_nil b t)) = d := by simp [hrd]
            rwa [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b t)] at h1
          rcases (b :: t).eq_nil_or_concat with hnil | ⟨r', d', hrd'⟩
          · exact absurd hnil (List.cons_ne_nil b t)
          · rw [List.concat_eq_append] at hrd'
            have hd' : d' = d := by
              rw [← hlast]
              simp [hrd']
            exact ⟨r', d', hrd', hd' ▸ hd2⟩
        refine ⟨cfBranch (b :: t) 0, Or.inr ⟨b :: t, ⟨hbt_adm, hbt_can⟩, rfl⟩, ?_⟩
        exact (cfBranch_append hbt_adm.one_le (by norm_num : (-1 / 2 : ℝ) < 0)).symm
  · rintro (⟨hcan, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨w, ⟨hw, hcan⟩, List.prefix_refl w, rfl⟩
    · rcases hy with ⟨c, hc, rfl⟩ | ⟨u, hu, rfl⟩
      · left
        refine ⟨wordToSeq w c, fun j ↦ ?_, fun j hj ↦ wordToSeq_lt c hj,
          (infEvalInt_prepend_eq_cfBranch hw.one_le fun j ↦ (hc j).1).symm⟩
        by_cases hlt : j < w.length
        · rw [wordToSeq_lt c hlt]
          exact hw w[j] (List.getElem_mem hlt)
        · rw [wordToSeq_ge c (not_lt.mp hlt)]
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j + 1 - w.length by omega)
          rw [hk]
          exact hc k
      · right
        exact ⟨w ++ u, isCanonicalAdmissible_append_right hw hu, List.prefix_append w u,
          (cfBranch_append hu.1.one_le (by norm_num : (-1 / 2 : ℝ) < 0)).symm⟩

theorem boundedCFSetInf_inter_boundedCFCylinder {A : ℕ} {w : List ℕ}
    (hw : IsAdmissibleWord A w) :
    boundedCFSetInf A ∩ boundedCFCylinder A w = cfBranch w '' boundedCFSetInf A := by
  have hrat_not_inf : ∀ u : List ℕ, cfBranch u 0 ∉ boundedCFSetInf A := fun u hmem ↦ by
    have hirr := boundedCFSetInf_subset_irrational A _ hmem
    rw [cfBranch_zero] at hirr
    exact hirr ⟨(wordNum u : ℚ) / (wordDen u : ℚ), by
      push_cast
      rfl⟩
  ext x
  constructor
  · rintro ⟨hx_inf, hx_cyl⟩
    rw [boundedCFCylinder_eq hw] at hx_cyl
    rcases hx_cyl with ⟨_, rfl⟩ | ⟨y, hy_inf | hy_rat, rfl⟩
    · exact absurd hx_inf (hrat_not_inf w)
    · exact ⟨y, hy_inf, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := hy_rat
      rw [← cfBranch_append hu.1.one_le (by norm_num : (-1 / 2 : ℝ) < 0)] at hx_inf
      exact absurd hx_inf (hrat_not_inf (w ++ u))
  · rintro ⟨y, hy, rfl⟩
    have hcyl : cfBranch w y ∈ boundedCFCylinder A w := by
      rw [boundedCFCylinder_eq hw]
      exact Or.inr ⟨y, Or.inl hy, rfl⟩
    refine ⟨?_, hcyl⟩
    obtain ⟨c, hc, rfl⟩ := hy
    rw [← infEvalInt_prepend_eq_cfBranch hw.one_le fun j ↦ (hc j).1]
    refine ⟨wordToSeq w c, fun j ↦ ?_, rfl⟩
    by_cases hlt : j < w.length
    · rw [wordToSeq_lt c hlt]
      exact hw w[j] (List.getElem_mem hlt)
    · rw [wordToSeq_ge c (not_lt.mp hlt)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j + 1 - w.length by omega)
      rw [hk]
      exact hc k

theorem boundedCFCylinder_subset_of_isPrefix {A : ℕ} {u w : List ℕ} (h : u <+: w) :
    boundedCFCylinder A w ⊆ boundedCFCylinder A u := by
  rintro x (⟨c, hc, hpre, rfl⟩ | ⟨v, hv, hvpre, rfl⟩)
  · left
    obtain ⟨t, rfl⟩ := h
    refine ⟨c, hc, fun j hj ↦ ?_, rfl⟩
    rw [hpre j (lt_of_lt_of_le hj (by simp)), List.getElem_append_left hj]
  · right
    exact ⟨v, hv, h.trans hvpre, rfl⟩

theorem boundedCFCylinder_subset_cfBranch_Icc {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    boundedCFCylinder A w ⊆ cfBranch w '' Icc (0 : ℝ) 1 := by
  rw [boundedCFCylinder_eq hw]
  refine union_subset (fun _ ⟨_, h⟩ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩,
    h.symm⟩) (image_mono ((boundedCFSet_subset_Ioo_zero_one A).trans Ioo_subset_Icc_self))

private lemma isOpen_prefix_eq {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (f : ℕ → α) (M : ℕ) : IsOpen {g : ℕ → α | ∀ i < M, g i = f i} := by
  have hEq : {g : ℕ → α | ∀ i < M, g i = f i} =
      ⋂ i ∈ Finset.range M, (fun g : ℕ → α ↦ g i) ⁻¹' {f i} := by
        ext g
        simp [Finset.mem_range]
  rw [hEq]
  exact (Finset.range M).finite_toSet.isOpen_biInter fun i _ ↦
    (isOpen_discrete _).preimage (continuous_apply i)

private lemma diam_closedCylinder_le_inv_succ {a : ℕ → ℕ} {N : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ N + 1 → 1 ≤ a j) :
    Metric.diam (closedCylinder a (N + 1)) ≤ 1 / ((N : ℝ) + 1) := by
  refine (diam_closedCylinder_le_one_div_sq ha).trans ?_
  have hqn : (N : ℝ) + 1 ≤ cfDenSeq a (N + 1) := by exact_mod_cast le_cfDenSeq ha
  have hq1 : (1 : ℝ) ≤ cfDenSeq a (N + 1) := Nat.one_le_cast.mpr (one_le_cfDenSeq ha)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hq1])

/-- `boundedCFSetInf A` is compact in `ℝ`. -/
theorem isCompact_boundedCFSetInf (A : ℕ) : IsCompact (boundedCFSetInf A) := by
  by_cases hA : A = 0
  · subst hA
    have hempty : boundedCFSetInf 0 = ∅ := by
      ext x
      simp only [mem_boundedCFSetInf_iff, mem_empty_iff_false, iff_false]
      rintro ⟨c, hc, -⟩
      have := hc 0
      omega
    rw [hempty]
    exact isCompact_empty
  · let φ : (ℕ → Fin A) → ℝ := fun f ↦ infEvalInt 0 (fun j ↦ if j = 0 then 0 else (f (j - 1)).1 + 1)
    have hcont : Continuous φ := by
      rw [continuous_iff_continuousAt]
      intro f
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.mem_of_superset ((isOpen_prefix_eq f (N + 1)).mem_nhds fun _ _ ↦ rfl)
        fun g hg ↦ ?_
      let af : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (f (j - 1)).1 + 1
      let ag : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (g (j - 1)).1 + 1
      have haf : ∀ i, 1 ≤ i → 1 ≤ af i := fun i hi ↦ by simp [af, show i ≠ 0 by omega]
      have hag : ∀ i, 1 ≤ i → 1 ≤ ag i := fun i hi ↦ by simp [ag, show i ≠ 0 by omega]
      have hcongr : ∀ j, 1 ≤ j → j ≤ N + 1 → ag j = af j := fun j hj1 hj2 ↦ by
        simp only [ag, af, show j ≠ 0 by omega, ↓reduceIte]
        rw [hg (j - 1) (by omega)]
      have hmg : φ g ∈ closedCylinder af (N + 1) := by
        rw [← closedCylinder_congr hcongr]
        exact infEvalInt_zero_mem_closedCylinder hag (N + 1)
      have hdist : dist (φ g) (φ f) ≤ Metric.diam (closedCylinder af (N + 1)) :=
        Metric.dist_le_diam_of_mem (isCompact_closedCylinder af (N + 1)).isBounded hmg
          (infEvalInt_zero_mem_closedCylinder haf (N + 1))
      exact lt_of_le_of_lt (hdist.trans (diam_closedCylinder_le_inv_succ fun j hj _ ↦ haf j hj)) hN
    have hrange : range φ = boundedCFSetInf A := by
      ext x
      constructor
      · rintro ⟨f, rfl⟩
        refine ⟨fun j ↦ if j = 0 then 0 else (f (j - 1)).1 + 1, fun j ↦ ?_, rfl⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨Nat.succ_pos _, (f j).2⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨fun j ↦ ⟨c (j + 1) - 1, by
          have := hc j
          omega⟩, ?_⟩
        simp only [φ, infEvalInt_def]
        congr 1
        ext n
        simp only [finEvalInt_def]
        congr 1
        refine List.map_congr_left fun i _ ↦ ?_
        have := hc i
        simp
        omega
    rw [← hrange]
    exact isCompact_range hcont

private lemma cfDigit_cfBranch_zero {w : List ℕ} (hw1 : ∀ a ∈ w, 1 ≤ a) (hcan : IsCanonicalWord w) :
    (∀ j (hj : j < w.length), cfDigit (cfBranch w 0) (j + 1) = w[j]) ∧
      (∀ k, w.length ≤ k → cfDigit (cfBranch w 0) (k + 1) = 0) := by
  let a : ℕ → ℕ := wordToSeq w (fun _ ↦ 1)
  have ha : ∀ j, 1 ≤ j → j ≤ w.length → 1 ≤ a j := fun j hj1 hj2 ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [show a (i + 1) = w[i] from wordToSeq_lt _ (by omega)]
    exact hw1 w[i] (List.getElem_mem (by omega))
  have hlast : 2 ≤ a w.length := by
    obtain ⟨u, d, rfl, hd2⟩ := hcan
    have hlen : (u ++ [d]).length = u.length + 1 := by simp
    rw [hlen, show a (u.length + 1) = (u ++ [d])[u.length] from wordToSeq_lt _ (by simp)]
    simpa using hd2
  have hinv := cfDigit_eq_of_cylinderParamEval ha le_rfl zero_lt_one (Or.inr (Or.inr hlast))
  rw [← cfBranch_eq_cylinderParamEval w (fun _ ↦ 1) 0] at hinv
  refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · have := hinv.2 (j + 1) (by omega) (by omega)
    rwa [show a (j + 1) = w[j] from wordToSeq_lt _ hj] at this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [cfDigit_succ, add_comm, Function.iterate_add_apply, hinv.1]
    have hiter0 : ∀ m : ℕ, gaussMap^[m] (0 : ℝ) = 0 := fun m ↦
      Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, gaussMap_zero]) m
    rw [hiter0, gaussDigit_zero]
    rfl

private lemma cfBranch_zero_mem_closedCylinder_self {w : List ℕ} (hw1 : ∀ a ∈ w, 1 ≤ a) :
    cfBranch w 0 ∈ closedCylinder (wordToSeq w (fun _ ↦ 1)) w.length := by
  have ha : ∀ j, 1 ≤ j → j ≤ w.length → 1 ≤ wordToSeq w (fun _ ↦ 1) j := fun j hj1 hj2 ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [wordToSeq_lt _ (by omega)]
    exact hw1 w[i] (List.getElem_mem (by omega))
  rw [closedCylinder_eq_image ha]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, (cfBranch_eq_cylinderParamEval w (fun _ ↦ 1) 0).symm⟩

private def boundedCFCodeSet (A : ℕ) : Set (ℕ → Fin (A + 1)) :=
  {f | (∀ i, (f i).1 = 0 → (f (i + 1)).1 = 0) ∧ 1 ≤ (f 0).1 ∧
    (∀ i, (f (i + 1)).1 = 0 → (f i).1 ≠ 0 → 2 ≤ (f i).1)}

private lemma isClosed_boundedCFCodeSet (A : ℕ) : IsClosed (boundedCFCodeSet A) := by
  have hEq : boundedCFCodeSet A =
      (⋂ i : ℕ, (fun f : ℕ → Fin (A + 1) ↦ (f i, f (i + 1))) ⁻¹'
        {p | p.1.1 = 0 → p.2.1 = 0}) ∩
      ((fun f : ℕ → Fin (A + 1) ↦ f 0) ⁻¹' {x | 1 ≤ x.1}) ∩
      (⋂ i : ℕ, (fun f : ℕ → Fin (A + 1) ↦ (f i, f (i + 1))) ⁻¹'
        {p | p.2.1 = 0 → p.1.1 ≠ 0 → 2 ≤ p.1.1}) := by
          ext f
          simp [boundedCFCodeSet, and_assoc]
  rw [hEq]
  refine ((isClosed_iInter fun i ↦ (isClosed_discrete _).preimage
    ((continuous_apply i).prodMk (continuous_apply (i + 1)))).inter
    ((isClosed_discrete _).preimage (continuous_apply 0))).inter
    (isClosed_iInter fun i ↦ (isClosed_discrete _).preimage
      ((continuous_apply i).prodMk (continuous_apply (i + 1))))

private noncomputable def evalCode (A : ℕ) (f : ℕ → Fin (A + 1)) : ℝ := by
  classical
  exact if h : ∃ n, (f n).1 = 0 then
    cfBranch ((List.range (Nat.find h)).map fun i ↦ (f i).1) 0
  else infEvalInt 0 (fun j ↦ if j = 0 then 0 else (f (j - 1)).1)

private lemma evalCode_of_exists {A : ℕ} {f : ℕ → Fin (A + 1)} (h : ∃ n, (f n).1 = 0) :
    evalCode A f = cfBranch ((List.range (Nat.find h)).map fun i ↦ (f i).1) 0 := by
  classical
  unfold evalCode
  split_ifs
  rfl

private lemma evalCode_of_not_exists {A : ℕ} {f : ℕ → Fin (A + 1)} (h : ¬∃ n, (f n).1 = 0) :
    evalCode A f = infEvalInt 0 (fun j ↦ if j = 0 then 0 else (f (j - 1)).1) := by
  classical
  unfold evalCode
  split_ifs
  rfl

private lemma continuousOn_evalCode (A : ℕ) :
    ContinuousOn (evalCode A) (boundedCFCodeSet A) := by
  classical
  intro f _
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  by_cases hterm : ∃ n, (f n).1 = 0
  · let N := Nat.find hterm
    have hN0 : (f N).1 = 0 := Nat.find_spec hterm
    refine Filter.mem_of_superset
      (nhdsWithin_le_nhds ((isOpen_prefix_eq f (N + 1)).mem_nhds fun _ _ ↦ rfl)) fun g hg ↦ ?_
    have hterm_g : ∃ n, (g n).1 = 0 := ⟨N, by
      rw [hg N (Nat.lt_succ_self N)]
      exact hN0⟩
    have hfind_eq : Nat.find hterm_g = N := by
      refine le_antisymm (Nat.find_min' hterm_g (by
        rw [hg N (Nat.lt_succ_self N)]
        exact hN0)) ?_
      by_contra hlt
      have hg0 : (g (Nat.find hterm_g)).1 = 0 := Nat.find_spec hterm_g
      rw [hg _ (by omega)] at hg0
      exact Nat.find_min hterm (not_le.mp hlt) hg0
    have heq_eval : evalCode A g = evalCode A f := by
      rw [evalCode_of_exists hterm_g, evalCode_of_exists hterm]
      have hmap : List.map (fun i ↦ (g i).1) (List.range (Nat.find hterm_g)) =
          List.map (fun i ↦ (f i).1) (List.range (Nat.find hterm)) := by
        rw [hfind_eq]
        refine List.map_congr_left fun i hi ↦ ?_
        exact congrArg Fin.val (hg i (by
          have := List.mem_range.mp hi
          omega))
      rw [hmap]
    change dist (evalCode A g) (evalCode A f) < ε
    rw [heq_eval, dist_self]
    exact hε
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.mem_of_superset
      (nhdsWithin_le_nhds ((isOpen_prefix_eq f (N + 1)).mem_nhds fun _ _ ↦ rfl)) fun g hg ↦ ?_
    let af : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (f (j - 1)).1
    have haf : ∀ i, 1 ≤ i → 1 ≤ af i := fun i hi ↦ by
      simp only [af, show i ≠ 0 by omega, ↓reduceIte]
      have hne0 : (f (i - 1)).1 ≠ 0 := fun h0 ↦ hterm ⟨i - 1, h0⟩
      omega
    have hmf : evalCode A f ∈ closedCylinder af (N + 1) := by
      rw [evalCode_of_not_exists hterm]
      exact infEvalInt_zero_mem_closedCylinder haf (N + 1)
    have hmg : evalCode A g ∈ closedCylinder af (N + 1) := by
      by_cases htg : ∃ n, (g n).1 = 0
      · have hM_ge : N + 1 ≤ Nat.find htg := by
          by_contra hlt
          have hg0 := Nat.find_spec htg
          rw [hg _ (not_le.mp hlt)] at hg0
          exact hterm ⟨Nat.find htg, hg0⟩
        let wg : List ℕ := (List.range (Nat.find htg)).map fun i ↦ (g i).1
        have hwg1 : ∀ b ∈ wg, 1 ≤ b := fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
          have hne0 : (g i).1 ≠ 0 := fun h0 ↦ Nat.find_min htg (List.mem_range.mp hi) h0
          omega
        rw [evalCode_of_exists htg]
        change cfBranch wg 0 ∈ closedCylinder af (N + 1)
        have hlen_wg : wg.length = Nat.find htg := by simp [wg]
        have hsub := closedCylinder_mono_subset (a := wordToSeq wg (fun _ ↦ 1))
          (m := N + 1) (n := wg.length) (by omega) (fun j hj1 hj2 ↦ by
            obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
            rw [wordToSeq_lt _ (by omega)]
            exact hwg1 wg[i] (List.getElem_mem (by omega)))
          (cfBranch_zero_mem_closedCylinder_self hwg1)
        have hcongr : ∀ j, 1 ≤ j → j ≤ N + 1 → wordToSeq wg (fun _ ↦ 1) j = af j := by
          intro j hj1 hj2
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
          rw [wordToSeq_lt _ (by omega)]
          simp only [wg, af, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, List.getElem_map, List.getElem_range]
          rw [hg i (by omega)]
        rwa [closedCylinder_congr hcongr] at hsub
      · rw [evalCode_of_not_exists htg]
        let ag : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (g (j - 1)).1
        have hag : ∀ i, 1 ≤ i → 1 ≤ ag i := fun i hi ↦ by
          simp only [ag, show i ≠ 0 by omega, ↓reduceIte]
          have hne0 : (g (i - 1)).1 ≠ 0 := fun h0 ↦ htg ⟨i - 1, h0⟩
          omega
        have hcongr : ∀ j, 1 ≤ j → j ≤ N + 1 → ag j = af j := fun j hj1 hj2 ↦ by
          simp only [ag, af, show j ≠ 0 by omega, ↓reduceIte]
          rw [hg (j - 1) (by omega)]
        rw [← closedCylinder_congr hcongr]
        exact infEvalInt_zero_mem_closedCylinder hag (N + 1)
    have hdist : dist (evalCode A g) (evalCode A f) ≤ Metric.diam (closedCylinder af (N + 1)) :=
      Metric.dist_le_diam_of_mem (isCompact_closedCylinder af (N + 1)).isBounded hmg hmf
    exact lt_of_le_of_lt (hdist.trans (diam_closedCylinder_le_inv_succ fun j hj _ ↦ haf j hj)) hN

/-- `boundedCFSet A` is compact in `ℝ`. -/
theorem isCompact_boundedCFSet (A : ℕ) : IsCompact (boundedCFSet A) := by
  classical
  by_cases hA : A = 0
  · subst hA
    have hempty : boundedCFSet 0 = ∅ := by
      ext x
      simp only [mem_boundedCFSet_iff, mem_boundedCFSetInf_iff, mem_boundedCFSetRat_iff,
        mem_empty_iff_false, iff_false, not_or]
      refine ⟨fun ⟨c, hc, _⟩ ↦ by
        have := hc 0
        omega, fun ⟨w, hw, _⟩ ↦ ?_⟩
      obtain ⟨u, a, rfl, ha2⟩ := hw.2
      have := hw.1 a (by simp)
      omega
    rw [hempty]
    exact isCompact_empty
  · by_cases hA1 : A = 1
    · subst hA1
      have hrat_empty : boundedCFSetRat 1 = ∅ := by
        ext x
        simp only [mem_boundedCFSetRat_iff, mem_empty_iff_false, iff_false]
        rintro ⟨w, hw, -⟩
        obtain ⟨u, a, rfl, ha2⟩ := hw.2
        have := hw.1 a (by simp)
        omega
      rw [boundedCFSet_def, hrat_empty, union_empty]
      exact isCompact_boundedCFSetInf 1
    · have himg : evalCode A '' boundedCFCodeSet A = boundedCFSet A := by
        ext x
        constructor
        · rintro ⟨f, hf, rfl⟩
          by_cases hterm : ∃ n, (f n).1 = 0
          · right
            rw [evalCode_of_exists hterm]
            let N := Nat.find hterm
            have hN0 : (f N).1 = 0 := Nat.find_spec hterm
            have hN_pos : 1 ≤ N := by
              by_contra hlt
              have hN_eq0 : N = 0 := by omega
              have := hf.2.1
              rw [hN_eq0] at hN0
              omega
            let w : List ℕ := (List.range N).map fun i ↦ (f i).1
            refine ⟨w, ⟨?_, ?_⟩, rfl⟩
            · intro b hb
              rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
              have hne0 : (f i).1 ≠ 0 := fun h0 ↦ Nat.find_min hterm (List.mem_range.mp hi) h0
              exact ⟨by omega, Nat.lt_succ_iff.mp (f i).2⟩
            · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN_pos
              refine ⟨(List.range m).map fun i ↦ (f i).1, (f m).1, by simp [w, hm, List.range_succ],
                ?_⟩
              have hm_ne0 : (f m).1 ≠ 0 := fun h0 ↦ Nat.find_min hterm (by omega) h0
              exact hf.2.2 m (by
                rw [← hm]
                exact hN0) hm_ne0
          · left
            rw [evalCode_of_not_exists hterm]
            refine ⟨fun j ↦ if j = 0 then 0 else (f (j - 1)).1, fun j ↦ ?_, rfl⟩
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hne0 : (f j).1 ≠ 0 := fun h0 ↦ hterm ⟨j, h0⟩
            exact ⟨by omega, Nat.lt_succ_iff.mp (f j).2⟩
        · intro hx
          rcases hx with ⟨c, hc, rfl⟩ | ⟨w, hw, rfl⟩
          · let f : ℕ → Fin (A + 1) := fun i ↦ ⟨c (i + 1), by
            have := hc i
            omega⟩
            have hfS : f ∈ boundedCFCodeSet A :=
              ⟨fun i h0 ↦ by
                have := (hc i).1
                simp [f] at h0
                omega,
              by simpa [f] using (hc 0).1,
              fun i h0 _ ↦ by
                have := (hc (i + 1)).1
                simp [f] at h0
                omega⟩
            have hnot : ¬∃ n, (f n).1 = 0 := by
              rintro ⟨n, hn⟩
              have := (hc n).1
              simp [f] at hn
              omega
            refine ⟨f, hfS, ?_⟩
            rw [evalCode_of_not_exists hnot]
            simp only [infEvalInt_def]
            congr 1
            ext n
            simp [finEvalInt_def, f]
          · obtain ⟨u, d, rfl, hd2⟩ := hw.2
            let L := (u ++ [d]).length
            let f : ℕ → Fin (A + 1) := fun i ↦
              if h : i < L then
                ⟨(u ++ [d])[i], Nat.lt_succ_of_le (hw.1 _ (List.getElem_mem h)).2⟩
              else ⟨0, Nat.succ_pos A⟩
            have hf_lt : ∀ i (hi : i < L), (f i).1 = (u ++ [d])[i] := fun i hi ↦ by
              simp only [f, hi, ↓reduceDIte]
            have hf_ge : ∀ i, L ≤ i → (f i).1 = 0 := fun i hi ↦ by
              simp only [f, not_lt.mpr hi, ↓reduceDIte]
            have hfS : f ∈ boundedCFCodeSet A := by
              refine ⟨fun i h0 ↦ ?_, ?_, fun i h1 h2 ↦ ?_⟩
              · by_cases hi : i < L
                · exfalso
                  have := (hw.1 (u ++ [d])[i] (List.getElem_mem hi)).1
                  rw [hf_lt i hi] at h0
                  omega
                · exact hf_ge (i + 1) (by omega)
              · have h0lt : 0 < L := by simp [L]
                rw [hf_lt 0 h0lt]
                exact (hw.1 (u ++ [d])[0] (List.getElem_mem h0lt)).1
              · by_cases hi : i < L
                · by_cases hi1 : i + 1 < L
                  · exfalso
                    have := (hw.1 (u ++ [d])[i + 1] (List.getElem_mem hi1)).1
                    rw [hf_lt (i + 1) hi1] at h1
                    omega
                  · have hi_eq : i = u.length := by
                      simp [L] at hi hi1
                      omega
                    rw [hf_lt i hi]
                    simpa [hi_eq] using hd2
                · exfalso
                  exact h2 (hf_ge i (not_lt.mp hi))
            have hterm : ∃ n, (f n).1 = 0 := ⟨L, hf_ge L le_rfl⟩
            have hfind : Nat.find hterm = L := by
              refine le_antisymm (Nat.find_min' hterm (hf_ge L le_rfl)) ?_
              by_contra hlt
              have hlt' : Nat.find hterm < L := not_le.mp hlt
              have h0 := Nat.find_spec hterm
              rw [hf_lt _ hlt'] at h0
              have := (hw.1 _ (List.getElem_mem hlt')).1
              omega
            refine ⟨f, hfS, ?_⟩
            rw [evalCode_of_exists hterm, hfind]
            congr 1
            refine List.ext_getElem (by simp [L]) fun i _ h2 ↦ ?_
            simp only [List.getElem_map, List.getElem_range]
            exact hf_lt i h2
      rw [← himg]
      exact (isClosed_boundedCFCodeSet A).isCompact.image_of_continuousOn (continuousOn_evalCode A)

/-- Every symbolic cylinder `boundedCFCylinder A w` for an admissible word `w` is compact. -/
theorem isCompact_boundedCFCylinder {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    IsCompact (boundedCFCylinder A w) := by
  rw [boundedCFCylinder_eq hw]
  have h1 : IsCompact {x : ℝ | IsCanonicalWord w ∧ x = cfBranch w 0} := by
    by_cases hcan : IsCanonicalWord w
    · rw [show {x : ℝ | IsCanonicalWord w ∧ x = cfBranch w 0} = {cfBranch w 0} by
        ext x
        simp only [mem_ofPred_eq, hcan, true_and, mem_singleton_iff]]
      exact isCompact_singleton
    · rw [show {x : ℝ | IsCanonicalWord w ∧ x = cfBranch w 0} = ∅ by
        ext x
        simp only [mem_ofPred_eq, hcan, false_and, mem_empty_iff_false]]
      exact isCompact_empty
  have hcont : ContinuousOn (cfBranch w) (boundedCFSet A) :=
    (continuousOn_cfBranch hw.one_le).mono fun x hx ↦ by
      change (-1 / 2 : ℝ) < x
      linarith [(boundedCFSet_subset_Ioo_zero_one A hx).1]
  exact h1.union ((isCompact_boundedCFSet A).image_of_continuousOn hcont)

theorem countable_boundedCFSetRat (A : ℕ) : (boundedCFSetRat A).Countable :=
  (countable_range fun w : List ℕ ↦ cfBranch w 0).mono <| by
    rintro x ⟨w, _, rfl⟩
    exact ⟨w, rfl⟩

theorem dimH_boundedCFSet_eq (A : ℕ) : dimH (boundedCFSet A) = dimH (boundedCFSetInf A) := by
  rw [boundedCFSet_def, dimH_union, (countable_boundedCFSetRat A).dimH_zero]
  simp

theorem boundedCFSetInf_nonempty {A : ℕ} (hA : 1 ≤ A) : (boundedCFSetInf A).Nonempty :=
  ⟨infEvalInt 0 (fun _ ↦ 1), ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hA⟩, rfl⟩⟩

theorem boundedCFCylinder_nonempty {A : ℕ} (hA : 1 ≤ A) {w : List ℕ}
    (hw : IsAdmissibleWord A w) : (boundedCFCylinder A w).Nonempty := by
  obtain ⟨y, hy⟩ := boundedCFSetInf_nonempty hA
  rw [boundedCFCylinder_eq hw]
  exact ⟨cfBranch w y, Or.inr ⟨y, Or.inl hy, rfl⟩⟩

theorem diam_boundedCFCylinder_le {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    Metric.diam (boundedCFCylinder A w) ≤ ((wordDen w : ℝ) ^ 2)⁻¹ := by
  have hbdd : Bornology.IsBounded (cfBranch w '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_cfBranch hw.one_le).mono fun x hx ↦ by
        change (-1 / 2 : ℝ) < x
        linarith [hx.1])).isBounded
  refine (Metric.diam_mono (boundedCFCylinder_subset_cfBranch_Icc hw) hbdd).trans ?_
  rw [diam_cfBranch_Icc_eq hw.one_le, one_div]
  have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw.one_le)
  have hqp : (0 : ℝ) ≤ wordDenPrev w := Nat.cast_nonneg _
  exact inv_anti₀ (by positivity) (by nlinarith [hqp])

private lemma golden_lower_three_fifths : (3 / 5 : ℝ) ≤ infEvalInt 0 (fun _ ↦ 1) := by
  have h := finEvalInt_even_lt_infEvalInt 0 (fun _ _ ↦ le_rfl) 2
  have hev : finEvalInt 0 (fun _ : ℕ ↦ 1) (2 * 2) = 3 / 5 := by
    simp [finEvalInt_def, List.range_succ]
    norm_num
  linarith

private lemma two_ones_upper_two_fifths :
    infEvalInt 0 (fun j ↦ if j = 1 then 2 else 1) ≤ (2 / 5 : ℝ) := by
  let c : ℕ → ℕ := fun j ↦ if j = 1 then 2 else 1
  have hc : ∀ i, 1 ≤ i → 1 ≤ c i := fun i _ ↦ by
    dsimp [c]
    split_ifs
    · omega
    · omega
  have h := infEvalInt_lt_finEvalInt_odd 0 hc 1
  have hodd : finEvalInt 0 c (2 * 1 + 1) = 2 / 5 := by
    simp [finEvalInt_def, List.range_succ, c]
    norm_num
  linarith

theorem diam_boundedCFCylinder_ge {A : ℕ} (hA : 2 ≤ A) {w : List ℕ}
    (hw : IsAdmissibleWord A w) :
    (1 / 20 : ℝ) * ((wordDen w : ℝ) ^ 2)⁻¹ ≤ Metric.diam (boundedCFCylinder A w) := by
  let x₀ : ℝ := infEvalInt 0 (fun _ ↦ 1)
  let x₁ : ℝ := infEvalInt 0 (fun j ↦ if j = 1 then 2 else 1)
  have hx₀_mem : x₀ ∈ boundedCFSetInf A :=
    ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, (by decide : 1 ≤ 2).trans hA⟩, rfl⟩
  have hx₁_mem : x₁ ∈ boundedCFSetInf A :=
    ⟨fun j ↦ if j = 1 then 2 else 1, fun j ↦ by
      dsimp only
      split_ifs
      · omega
      · omega, rfl⟩
  have hx₀_Icc : x₀ ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (boundedCFSetInf_subset_Ioo_zero_one A hx₀_mem)
  have hx₁_Icc : x₁ ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (boundedCFSetInf_subset_Ioo_zero_one A hx₁_mem)
  have hgap : (1 / 5 : ℝ) ≤ |x₀ - x₁| := by
    have hlo : (3 / 5 : ℝ) ≤ x₀ := golden_lower_three_fifths
    have hhi : x₁ ≤ 2 / 5 := two_ones_upper_two_fifths
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hmem0 : cfBranch w x₀ ∈ boundedCFCylinder A w := by
    rw [boundedCFCylinder_eq hw]
    exact Or.inr ⟨x₀, Or.inl hx₀_mem, rfl⟩
  have hmem1 : cfBranch w x₁ ∈ boundedCFCylinder A w := by
    rw [boundedCFCylinder_eq hw]
    exact Or.inr ⟨x₁, Or.inl hx₁_mem, rfl⟩
  have hdist_le : |cfBranch w x₀ - cfBranch w x₁| ≤ Metric.diam (boundedCFCylinder A w) := by
    simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem
      (isCompact_boundedCFCylinder hw).isBounded hmem0 hmem1
  have hq : (0 : ℝ) < (wordDen w : ℝ) ^ 2 := by
    have := Nat.cast_pos (α := ℝ).mpr (wordDen_pos hw.one_le)
    positivity
  calc (1 / 20 : ℝ) * ((wordDen w : ℝ) ^ 2)⁻¹
      = (1 / 5 : ℝ) / (4 * (wordDen w : ℝ) ^ 2) := by
        field_simp
        ring
    _ ≤ |x₀ - x₁| / (4 * (wordDen w : ℝ) ^ 2) := div_le_div_of_nonneg_right hgap (by positivity)
    _ ≤ |cfBranch w x₀ - cfBranch w x₁| := abs_cfBranch_sub_ge hw.one_le hx₀_Icc hx₁_Icc
    _ ≤ Metric.diam (boundedCFCylinder A w) := hdist_le

theorem abs_sub_cfBranch_zero_le_of_mem_boundedCFCylinder {A : ℕ} {w : List ℕ}
    (hw : IsAdmissibleWord A w) {ξ : ℝ} (hξ : ξ ∈ boundedCFCylinder A w) :
    |ξ - cfBranch w 0| ≤ ((wordDen w : ℝ) ^ 2)⁻¹ := by
  obtain ⟨t, ht, rfl⟩ := boundedCFCylinder_subset_cfBranch_Icc hw hξ
  refine (abs_cfBranch_sub_le hw.one_le ht ⟨le_rfl, zero_le_one⟩).trans ?_
  rw [sub_zero, abs_of_nonneg ht.1, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) ht.2

end BoundedSets

/-! ### Canonical Finite CF Uniqueness, `canonicalWord`, and Finite Badness -/

section CanonicalAndBadness

/-- **Uniqueness of canonical finite continued fractions**. -/
theorem eq_of_cfBranch_zero_eq {w₁ w₂ : List ℕ}
    (h1 : ∀ a ∈ w₁, 1 ≤ a) (hc1 : IsCanonicalWord w₁)
    (h2 : ∀ a ∈ w₂, 1 ≤ a) (hc2 : IsCanonicalWord w₂)
    (heq : cfBranch w₁ 0 = cfBranch w₂ 0) : w₁ = w₂ := by
  obtain ⟨hpre1, hpost1⟩ := cfDigit_cfBranch_zero h1 hc1
  obtain ⟨hpre2, hpost2⟩ := cfDigit_cfBranch_zero h2 hc2
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdig0 : cfDigit (cfBranch w₁ 0) (w₁.length + 1) = 0 := hpost1 w₁.length le_rfl
      have hdig_pos : 1 ≤ cfDigit (cfBranch w₂ 0) (w₁.length + 1) := by
        rw [hpre2 w₁.length hlt]
        exact h2 _ (List.getElem_mem hlt)
      rw [heq] at hdig0
      omega
    · have hdig0 : cfDigit (cfBranch w₂ 0) (w₂.length + 1) = 0 := hpost2 w₂.length le_rfl
      have hdig_pos : 1 ≤ cfDigit (cfBranch w₁ 0) (w₂.length + 1) := by
        rw [hpre1 w₂.length hgt]
        exact h1 _ (List.getElem_mem hgt)
      rw [← heq] at hdig0
      omega
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  rw [← hpre1 i hi1, heq, hpre2 i hi2]

/-- Every `a ∈ boundedCFRationals A q` has a unique canonical `A`-admissible word `w`. -/
theorem exists_unique_canonicalWord_of_mem_boundedCFRationals {A q a : ℕ}
    (ha : a ∈ boundedCFRationals A q) :
    ∃! w : List ℕ, IsCanonicalAdmissible A w ∧ wordNum w = a ∧ wordDen w = q := by
  obtain ⟨ha0, haq, hcop, hmem⟩ := mem_boundedCFRationals_iff.mp ha
  have hrat : (a : ℝ) / q ∈ boundedCFSetRat A := by
    rcases hmem with hinf | hrat
    · exfalso
      exact boundedCFSetInf_subset_irrational A _ hinf
        ⟨(a : ℚ) / (q : ℚ), by
          push_cast
          rfl⟩
    · exact hrat
  obtain ⟨w, hw, heq⟩ := hrat
  rw [cfBranch_zero] at heq
  have hq_pos : 0 < q := by omega
  have hqw_pos : 0 < wordDen w := wordDen_pos hw.1.one_le
  have hmul_real : (a : ℝ) * (wordDen w : ℝ) = (wordNum w : ℝ) * (q : ℝ) := by
    field_simp [(Nat.cast_ne_zero (R := ℝ)).mpr hq_pos.ne',
      (Nat.cast_ne_zero (R := ℝ)).mpr hqw_pos.ne'] at heq
    linarith
  have hmul : a * wordDen w = wordNum w * q := by exact_mod_cast hmul_real
  have hcop_w : Nat.Coprime (wordNum w) (wordDen w) := coprime_wordNum_wordDen w
  have hdvd1 : q ∣ wordDen w := hcop.symm.dvd_of_dvd_mul_left ⟨wordNum w, by linarith⟩
  have hdvd2 : wordDen w ∣ q := hcop_w.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hq_eq : wordDen w = q := Nat.dvd_antisymm hdvd2 hdvd1
  have ha_eq : wordNum w = a := by
    have : a * q = wordNum w * q := by rwa [hq_eq] at hmul
    exact (Nat.mul_right_cancel hq_pos this).symm
  refine ⟨w, ⟨hw, ha_eq, hq_eq⟩, ?_⟩
  rintro w' ⟨hw', ha', hq'⟩
  refine eq_of_cfBranch_zero_eq hw'.1.one_le hw'.2 hw.1.one_le hw.2 ?_
  rw [cfBranch_zero, cfBranch_zero, ha', hq', ha_eq, hq_eq]

/-- The unique canonical `A`-admissible word of `a / q` when `a ∈ boundedCFRationals A q`. -/
noncomputable def canonicalWord (A q a : ℕ) : List ℕ := by
  classical
  exact if h : a ∈ boundedCFRationals A q then
    (exists_unique_canonicalWord_of_mem_boundedCFRationals h).choose
  else []

theorem canonicalWord_def (A q a : ℕ) :
    canonicalWord A q a =
      @dite (List ℕ) (a ∈ boundedCFRationals A q) (Classical.dec _)
        (fun h ↦ (exists_unique_canonicalWord_of_mem_boundedCFRationals h).choose)
        (fun _ ↦ []) := by
  classical
  have h : @dite (List ℕ) (a ∈ boundedCFRationals A q) (Classical.dec _)
      (fun h ↦ (exists_unique_canonicalWord_of_mem_boundedCFRationals h).choose)
      (fun _ ↦ []) = canonicalWord A q a := by
        unfold canonicalWord
        congr
  exact h.symm

private lemma canonicalWord_eq_choose {A q a : ℕ} (ha : a ∈ boundedCFRationals A q) :
    canonicalWord A q a = (exists_unique_canonicalWord_of_mem_boundedCFRationals ha).choose := by
  classical
  rw [canonicalWord_def]
  split_ifs
  rfl

theorem canonicalWord_isCanonicalAdmissible {A q a : ℕ} (ha : a ∈ boundedCFRationals A q) :
    IsCanonicalAdmissible A (canonicalWord A q a) := canonicalWord_eq_choose ha ▸
  (exists_unique_canonicalWord_of_mem_boundedCFRationals ha).choose_spec.1.1

theorem wordNum_canonicalWord {A q a : ℕ} (ha : a ∈ boundedCFRationals A q) :
    wordNum (canonicalWord A q a) = a := canonicalWord_eq_choose ha ▸
  (exists_unique_canonicalWord_of_mem_boundedCFRationals ha).choose_spec.1.2.1

theorem wordDen_canonicalWord {A q a : ℕ} (ha : a ∈ boundedCFRationals A q) :
    wordDen (canonicalWord A q a) = q := canonicalWord_eq_choose ha ▸
  (exists_unique_canonicalWord_of_mem_boundedCFRationals ha).choose_spec.1.2.2

theorem cfBranch_canonicalWord_zero {A q a : ℕ} (ha : a ∈ boundedCFRationals A q) :
    cfBranch (canonicalWord A q a) 0 = (a : ℝ) / q := by
  rw [cfBranch_zero, wordNum_canonicalWord ha, wordDen_canonicalWord ha]

theorem canonicalWord_eq_of_isCanonicalAdmissible {A q a : ℕ} {w : List ℕ}
    (ha : a ∈ boundedCFRationals A q) (hw : IsCanonicalAdmissible A w)
    (hp : wordNum w = a) (hq : wordDen w = q) : canonicalWord A q a = w := by
  rw [canonicalWord_eq_choose ha]
  exact ((exists_unique_canonicalWord_of_mem_boundedCFRationals ha).choose_spec.2 w
    ⟨hw, hp, hq⟩).symm

/-- Cylinder membership equivalence: for `a ∈ M_A(q)`,
`a ∈ M_A(q; F_A(u)) ↔ u <+: canonicalWord A q a`. -/
theorem mem_boundedCFRationalsIn_cylinder_iff {A q a : ℕ} {u : List ℕ}
    (ha : a ∈ boundedCFRationals A q) :
    a ∈ boundedCFRationalsIn A q (boundedCFCylinder A u) ↔ u <+: canonicalWord A q a := by
  rw [mem_boundedCFRationalsIn_iff, and_iff_right ha, mem_boundedCFCylinder_iff]
  constructor
  · rintro (⟨c, hc, -, heq⟩ | ⟨v, hv, huv, heq⟩)
    · exfalso
      have hirr := irrational_infEvalInt 0 (pos_of_succ_pos fun j ↦ (hc j).1)
      rw [← heq] at hirr
      exact hirr ⟨(a : ℚ) / (q : ℚ), by
        push_cast
        rfl⟩
    · have hcan := canonicalWord_isCanonicalAdmissible ha
      have hveq : v = canonicalWord A q a :=
        eq_of_cfBranch_zero_eq hv.1.one_le hv.2 hcan.1.one_le hcan.2
          (heq.symm.trans (cfBranch_canonicalWord_zero ha).symm)
      rwa [← hveq]
  · intro hpref
    exact Or.inr ⟨canonicalWord A q a, canonicalWord_isCanonicalAdmissible ha, hpref,
      (cfBranch_canonicalWord_zero ha).symm⟩

private lemma wordDen_take_succ {w : List ℕ} {j : ℕ} (hj : j < w.length) :
    wordDen (w.take (j + 1)) = w[j] * wordDen (w.take j) + wordDenPrev (w.take j) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, wordDen_append_singleton]

private lemma wordDen_take_succ_sub_wordNum_take {w : List ℕ} {j : ℕ} (hj : j < w.length) :
    (wordNum (w.take j) : ℤ) * wordDen (w.take (j + 1)) -
      (wordNum (w.take (j + 1)) : ℤ) * wordDen (w.take j) = (-1 : ℤ) ^ (j + 1) := by
  have hcas := wordNumPrev_mul_wordDen_sub (w.take (j + 1))
  have htake : w.take (j + 1) = w.take j ++ [w[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  rw [htake, wordNumPrev_append_singleton, wordDenPrev_append_singleton, List.length_append,
    List.length_take_of_le (by omega), List.length_singleton] at hcas
  rwa [htake]

private lemma word_convergent_err_eq {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {k : ℕ}
    (hk : k ≤ w.length) :
    (wordDen (w.take k) : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum (w.take k) : ℝ) =
      (-1 : ℝ) ^ k * cfBranch (w.drop k) 0 /
        ((wordDen (w.take k) : ℝ) + (wordDenPrev (w.take k) : ℝ) * cfBranch (w.drop k) 0) := by
  let u := w.take k
  let v := w.drop k
  have hu1 : ∀ b ∈ u, 1 ≤ b := fun b hb ↦ hw b (List.mem_of_mem_take hb)
  have hv1 : ∀ b ∈ v, 1 ≤ b := fun b hb ↦ hw b (List.mem_of_mem_drop hb)
  have hx_eq : (wordNum w : ℝ) / (wordDen w : ℝ) = cfBranch u (cfBranch v 0) := by
    rw [← cfBranch_zero, ← List.take_append_drop k w,
      cfBranch_append hv1 (by norm_num : (-1 / 2 : ℝ) < 0)]
  have hsub := cfBranch_sub hu1 (neg_half_lt_cfBranch hv1 (by norm_num : (-1 / 2 : ℝ) < 0))
    (by norm_num : (-1 / 2 : ℝ) < 0)
  rw [mul_zero, add_zero, sub_zero, List.length_take_of_le hk] at hsub
  change cfBranch u (cfBranch v 0) - cfBranch u 0 = _ at hsub
  rw [← hx_eq, cfBranch_zero] at hsub
  have hqu_pos : (0 : ℝ) < wordDen u := Nat.cast_pos.mpr (wordDen_pos hu1)
  have hdu_pos : 0 < (wordDen u : ℝ) + (wordDenPrev u : ℝ) * cfBranch v 0 :=
    cfBranch_den_pos hu1 (neg_half_lt_cfBranch hv1 (by norm_num : (-1 / 2 : ℝ) < 0))
  have hmul : (wordDen u : ℝ) * ((wordNum w : ℝ) / wordDen w - (wordNum u : ℝ) / wordDen u) =
      (wordDen u : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u : ℝ) := by
    field_simp [hqu_pos.ne']
  dsimp only [u, v] at hsub hqu_pos hdu_pos hmul
  rw [← hmul, hsub]
  field_simp [hqu_pos.ne', hdu_pos.ne']

private lemma word_convergent_sign_bracket {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a)
    {j : ℕ} (hj : j < w.length) :
    let x : ℝ := (wordNum w : ℝ) / (wordDen w : ℝ)
    let e_j : ℝ := (wordDen (w.take j) : ℝ) * x - (wordNum (w.take j) : ℝ)
    let e_j1 : ℝ := (wordDen (w.take (j + 1)) : ℝ) * x - (wordNum (w.take (j + 1)) : ℝ)
    (-1 : ℝ) ^ j * e_j > 0 ∧ (-1 : ℝ) ^ (j + 1) * e_j1 ≥ 0 ∧
      (wordDen (w.take (j + 1)) : ℝ) * |e_j| + (wordDen (w.take j) : ℝ) * |e_j1| = 1 := by
  dsimp only
  let u := w.take j
  let v := w.drop j
  let u1 := w.take (j + 1)
  let v1 := w.drop (j + 1)
  have hu1 : ∀ b ∈ u, 1 ≤ b := fun b hb ↦ hw b (List.mem_of_mem_take hb)
  have hv1 : ∀ b ∈ v, 1 ≤ b := fun b hb ↦ hw b (List.mem_of_mem_drop hb)
  have hu1_1 : ∀ b ∈ u1, 1 ≤ b := fun b hb ↦ hw b (List.mem_of_mem_take hb)
  have hv1_1 : ∀ b ∈ v1, 1 ≤ b := fun b hb ↦ hw b (List.mem_of_mem_drop hb)
  have hv_pos : 0 < cfBranch v 0 := by
    cases hv_cases : v with
    | nil =>
      exfalso
      have := congrArg List.length hv_cases
      simp [v] at this
      omega
    | cons b r =>
      rw [cfBranch_zero]
      have hq := wordDen_pos (hv_cases ▸ hv1)
      have hp : 0 < wordNum (b :: r) := by
        simpa [wordNum_def] using
          continuant_pos (fun c hc ↦ (hv_cases ▸ hv1) c (List.mem_cons_of_mem b hc))
      exact div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have hdu_pos : 0 < (wordDen u : ℝ) + (wordDenPrev u : ℝ) * cfBranch v 0 :=
    cfBranch_den_pos hu1 (neg_half_lt_cfBranch hv1 (by norm_num : (-1 / 2 : ℝ) < 0))
  have hdu1_pos : 0 < (wordDen u1 : ℝ) + (wordDenPrev u1 : ℝ) * cfBranch v1 0 :=
    cfBranch_den_pos hu1_1 (neg_half_lt_cfBranch hv1_1 (by norm_num : (-1 / 2 : ℝ) < 0))
  have hsign_j :
      (-1 : ℝ) ^ j * ((wordDen u : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u : ℝ)) > 0 := by
    rw [word_convergent_err_eq hw (by omega), mul_div_assoc', ← mul_assoc, ← pow_add,
      show j + j = 2 * j by omega, Even.neg_one_pow (even_two_mul j), one_mul]
    exact div_pos hv_pos hdu_pos
  have hsign_j1 : (-1 : ℝ) ^ (j + 1) *
      ((wordDen u1 : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u1 : ℝ)) ≥ 0 := by
    rw [word_convergent_err_eq hw (by omega), mul_div_assoc', ← mul_assoc, ← pow_add,
      show j + 1 + (j + 1) = 2 * (j + 1) by omega, Even.neg_one_pow (even_two_mul (j + 1)), one_mul]
    exact div_nonneg (by
      rw [cfBranch_zero]
      positivity) hdu1_pos.le
  have hcasR : (wordNum u : ℝ) * (wordDen u1 : ℝ) - (wordNum u1 : ℝ) * (wordDen u : ℝ) =
      (-1 : ℝ) ^ (j + 1) := by exact_mod_cast wordDen_take_succ_sub_wordNum_take hj
  have hcomb : (wordDen u1 : ℝ) * ((-1 : ℝ) ^ j * ((wordDen u : ℝ) * ((wordNum w : ℝ) /
      wordDen w) - (wordNum u : ℝ))) + (wordDen u : ℝ) * ((-1 : ℝ) ^ (j + 1) *
      ((wordDen u1 : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u1 : ℝ))) = 1 := by
    have hpow2 : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
      rw [← pow_add, show j + 1 + (j + 1) = 2 * (j + 1) by omega]
      exact Even.neg_one_pow (even_two_mul (j + 1))
    have hstep : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j + 1)) := by
      rw [pow_succ]
      ring
    rw [hstep]
    linear_combination ((-1 : ℝ) ^ (j + 1)) * hcasR + hpow2
  have habs_j : |(wordDen u : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u : ℝ)| =
      (-1 : ℝ) ^ j * ((wordDen u : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u : ℝ)) := by
    rw [← abs_of_pos hsign_j, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have habs_j1 : |(wordDen u1 : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u1 : ℝ)| =
      (-1 : ℝ) ^ (j + 1) *
        ((wordDen u1 : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum u1 : ℝ)) := by
    rw [← abs_of_nonneg hsign_j1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact ⟨hsign_j, hsign_j1, by
    rw [habs_j, habs_j1]
    exact hcomb⟩

private lemma word_convergent_err_mono {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a)
    {j : ℕ} (hj : j < w.length) :
    let x : ℝ := (wordNum w : ℝ) / (wordDen w : ℝ)
    |(wordDen (w.take (j + 1)) : ℝ) * x - (wordNum (w.take (j + 1)) : ℝ)| ≤
      |(wordDen (w.take j) : ℝ) * x - (wordNum (w.take j) : ℝ)| := by
  dsimp only
  let q_j := wordDen (w.take j)
  let q_j1 := wordDen (w.take (j + 1))
  let t1 : ℝ := cfBranch (w.drop (j + 1)) 0
  have hdrop1 : ∀ b ∈ w.drop (j + 1), 1 ≤ b := fun b hb ↦ hw b (List.mem_of_mem_drop hb)
  have ht1_0 : 0 ≤ t1 := by
    dsimp [t1]
    rw [cfBranch_zero]
    positivity
  have ht1_1 : t1 ≤ 1 := (cfBranch_mapsTo_Icc_zero_one hdrop1 ⟨le_rfl, zero_le_one⟩).2
  have hw_j1 : 1 ≤ w[j] := hw w[j] (List.getElem_mem hj)
  have ht0_eq : cfBranch (w.drop j) 0 = 1 / ((w[j] : ℝ) + t1) := by
    have hd : w.drop j = [w[j]] ++ w.drop (j + 1) := by
      rw [List.singleton_append]
      exact List.drop_eq_getElem_cons hj
    rw [hd, cfBranch_append hdrop1 (by norm_num : (-1 / 2 : ℝ) < 0), cfBranch_singleton]
  have hq1_pos : (0 : ℝ) < q_j1 :=
    Nat.cast_pos.mpr (wordDen_pos fun b hb ↦ hw b (List.mem_of_mem_take hb))
  have hden_pos : 0 < (q_j1 : ℝ) + (q_j : ℝ) * t1 := by positivity
  have hprev : wordDenPrev (w.take (j + 1)) = q_j := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
      wordDenPrev_append_singleton]
  have hej1 : |(q_j1 : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum (w.take (j + 1)) : ℝ)| =
      t1 / ((q_j1 : ℝ) + (q_j : ℝ) * t1) := by
    rw [word_convergent_err_eq hw (by omega), hprev, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg ht1_0, abs_of_pos hden_pos]
  have hej : |(q_j : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum (w.take j) : ℝ)| =
      1 / ((q_j1 : ℝ) + (q_j : ℝ) * t1) := by
    have hrec : (q_j1 : ℝ) = (w[j] : ℝ) * q_j + wordDenPrev (w.take j) := by
      exact_mod_cast wordDen_take_succ hj
    have hwt : (0 : ℝ) < (w[j] : ℝ) + t1 := by
      have : (1 : ℝ) ≤ w[j] := Nat.one_le_cast.mpr hw_j1
      linarith
    have hratio : cfBranch (w.drop j) 0 /
        ((q_j : ℝ) + (wordDenPrev (w.take j) : ℝ) * cfBranch (w.drop j) 0) =
        1 / ((q_j1 : ℝ) + (q_j : ℝ) * t1) := by
      rw [ht0_eq, hrec]
      field_simp [hwt.ne', hden_pos.ne']
      ring
    rw [word_convergent_err_eq hw (by omega), mul_div_assoc, hratio, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
  rw [hej1, hej]
  exact div_le_div_of_nonneg_right ht1_1 hden_pos.le

private lemma best_approx_take_le_distInt {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a)
    {j n : ℕ} (hj : j < w.length) (hn1 : 1 ≤ n) (hn_lt : n < wordDen (w.take (j + 1))) (m : ℤ) :
    |(wordDen (w.take j) : ℝ) * ((wordNum w : ℝ) / wordDen w) - (wordNum (w.take j) : ℝ)| ≤
      |(n : ℝ) * ((wordNum w : ℝ) / wordDen w) - m| := by
  let p_j := wordNum (w.take j)
  let q_j := wordDen (w.take j)
  let p_j1 := wordNum (w.take (j + 1))
  let q_j1 := wordDen (w.take (j + 1))
  let x : ℝ := (wordNum w : ℝ) / (wordDen w : ℝ)
  obtain ⟨hsign_j, hsign_j1, -⟩ := word_convergent_sign_bracket hw hj
  have hdet : (p_j : ℤ) * q_j1 - (p_j1 : ℤ) * q_j = (-1 : ℤ) ^ (j + 1) :=
    wordDen_take_succ_sub_wordNum_take hj
  let s : ℤ := (-1 : ℤ) ^ (j + 1)
  have hs2 : s * s = 1 := by
    simp only [s, ← mul_pow]
    simp
  let u : ℤ := s * (m * q_j1 - (n : ℤ) * p_j1)
  let v : ℤ := s * ((n : ℤ) * p_j - m * q_j)
  have hn_decomp : (n : ℤ) = u * q_j + v * q_j1 := by
    have : u * q_j + v * q_j1 =
        (n : ℤ) * (s * s) - (n : ℤ) * s * (s - ((p_j : ℤ) * q_j1 - (p_j1 : ℤ) * q_j)) := by
      dsimp only [u, v]
      ring
    rw [hdet, hs2, sub_self, mul_zero, sub_zero, mul_one] at this
    exact this.symm
  have hm_decomp : m = u * p_j + v * p_j1 := by
    have : u * p_j + v * p_j1 =
        m * (s * s) - m * s * (s - ((p_j : ℤ) * q_j1 - (p_j1 : ℤ) * q_j)) := by
      dsimp only [u, v]
      ring
    rw [hdet, hs2, sub_self, mul_zero, sub_zero, mul_one] at this
    exact this.symm
  have herr_decomp : (n : ℝ) * x - m =
      (u : ℝ) * ((q_j : ℝ) * x - p_j) + (v : ℝ) * ((q_j1 : ℝ) * x - p_j1) := by
    have hnR : (n : ℝ) = (u : ℝ) * q_j + (v : ℝ) * q_j1 := by exact_mod_cast hn_decomp
    have hmR : (m : ℝ) = (u : ℝ) * p_j + (v : ℝ) * p_j1 := by exact_mod_cast hm_decomp
    rw [hnR, hmR]
    ring
  have hq1_posZ : (0 : ℤ) < q_j1 :=
    Int.natCast_pos.mpr (wordDen_pos fun b hb ↦ hw b (List.mem_of_mem_take hb))
  have hu_ne0 : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_mul, zero_add] at hn_decomp
    have hv_pos : 0 < v := by
      by_contra hle
      have hmul_le : v * (q_j1 : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hq1_posZ.le
      have : (n : ℤ) ≤ 0 := hn_decomp ▸ hmul_le
      omega
    have hmul_ge : (q_j1 : ℤ) ≤ v * (q_j1 : ℤ) := le_mul_of_one_le_left hq1_posZ.le (by omega)
    have : (q_j1 : ℤ) ≤ n := hmul_ge.trans hn_decomp.symm.le
    have : q_j1 ≤ n := by exact_mod_cast this
    omega
  have huv_opp : u * v ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < u * v := not_le.mp hpos
    rcases lt_or_gt_of_ne hu_ne0 with hu_neg | hu_pos
    · have hv_neg : v < 0 := by nlinarith [hpos']
      have : (n : ℤ) < 0 := by nlinarith
      omega
    · have hv_pos : 0 < v := by nlinarith [hpos']
      have : (q_j1 : ℤ) < n := by nlinarith
      have : q_j1 < n := by exact_mod_cast this
      omega
  have hprod_nonneg :
      0 ≤ ((u : ℝ) * ((q_j : ℝ) * x - p_j)) * ((v : ℝ) * ((q_j1 : ℝ) * x - p_j1)) := by
    have hsign_prod : ((-1 : ℝ) ^ j * ((q_j : ℝ) * x - p_j)) *
        ((-1 : ℝ) ^ (j + 1) * ((q_j1 : ℝ) * x - p_j1)) ≥ 0 := mul_nonneg hsign_j.le hsign_j1
    have hpow_neg : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
      rw [← pow_add, show j + (j + 1) = 2 * j + 1 by omega]
      exact Odd.neg_one_pow (odd_two_mul_add_one j)
    have he_prod : ((q_j : ℝ) * x - p_j) * ((q_j1 : ℝ) * x - p_j1) ≤ 0 := by
      nlinarith [show ((-1 : ℝ) ^ j * ((q_j : ℝ) * x - p_j)) * ((-1 : ℝ) ^ (j + 1) *
        ((q_j1 : ℝ) * x - p_j1)) = -(((q_j : ℝ) * x - p_j) * ((q_j1 : ℝ) * x - p_j1)) from by
        linear_combination (((q_j : ℝ) * x - p_j) * ((q_j1 : ℝ) * x - p_j1)) * hpow_neg]
    have hid2 : ((u : ℝ) * ((q_j : ℝ) * x - p_j)) * ((v : ℝ) * ((q_j1 : ℝ) * x - p_j1)) =
        ((u : ℝ) * (v : ℝ)) * (((q_j : ℝ) * x - p_j) * ((q_j1 : ℝ) * x - p_j1)) := by ring
    rw [hid2]
    exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast huv_opp) he_prod
  have habs_add : |(u : ℝ) * ((q_j : ℝ) * x - p_j)| + |(v : ℝ) * ((q_j1 : ℝ) * x - p_j1)| =
      |(u : ℝ) * ((q_j : ℝ) * x - p_j) + (v : ℝ) * ((q_j1 : ℝ) * x - p_j1)| := by
    let A := (u : ℝ) * ((q_j : ℝ) * x - p_j)
    let B := (v : ℝ) * ((q_j1 : ℝ) * x - p_j1)
    have hsq : (|A| + |B|) ^ 2 = |A + B| ^ 2 := by
      rw [add_sq, sq_abs, sq_abs, sq_abs, mul_assoc 2, ← abs_mul, abs_of_nonneg hprod_nonneg]
      ring
    nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg (A + B)]
  have hu_ge1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu_ne0
  rw [herr_decomp, ← habs_add, abs_mul]
  nlinarith [abs_nonneg ((q_j : ℝ) * x - p_j), abs_nonneg ((v : ℝ) * ((q_j1 : ℝ) * x - p_j1))]

/-- **Finite badness lemma** (`lem:finite-badness`): for `a ∈ boundedCFRationals A q` and
`1 ≤ n < q`, `1 / (A + 2) ≤ n * Real.distInt (n * a / q)`. -/
theorem finite_badness_of_mem_boundedCFRationals {A q a n : ℕ}
    (ha : a ∈ boundedCFRationals A q) (hn1 : 1 ≤ n) (hnq : n < q) :
    1 / (A + 2 : ℝ) ≤ (n : ℝ) * Real.distInt ((n : ℝ) * a / q) := by
  classical
  let w := canonicalWord A q a
  have hw_can := canonicalWord_isCanonicalAdmissible ha
  have hw_num : wordNum w = a := wordNum_canonicalWord ha
  have hw_den : wordDen w = q := wordDen_canonicalWord ha
  have hex : ∃ k, n < wordDen (w.take k) := ⟨w.length, by simpa [hw_den] using hnq⟩
  let k := Nat.find hex
  have hk_gt : n < wordDen (w.take k) := Nat.find_spec hex
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by
    rw [h0, List.take_zero, wordDen_nil] at hk_gt
    omega
  obtain ⟨j, hjk⟩ := Nat.exists_eq_add_one_of_ne_zero hk_ne0
  rw [hjk] at hk_gt
  have hj_le_n : wordDen (w.take j) ≤ n := not_lt.mp (Nat.find_min hex (by omega : j < k))
  have hj_lt_len : j < w.length := by
    by_contra hge
    rw [List.take_of_length_le (not_lt.mp hge), hw_den] at hj_le_n
    omega
  let p_j := wordNum (w.take j)
  let q_j := wordDen (w.take j)
  let q_j1 := wordDen (w.take (j + 1))
  let x : ℝ := (a : ℝ) / q
  have hx_eq : x = (wordNum w : ℝ) / (wordDen w : ℝ) := by rw [hw_num, hw_den]
  obtain ⟨-, -, hsum1⟩ := word_convergent_sign_bracket hw_can.1.one_le hj_lt_len
  have he_le := word_convergent_err_mono hw_can.1.one_le hj_lt_len
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((n : ℝ) * a / q)
  have hbest := best_approx_take_le_distInt hw_can.1.one_le hj_lt_len hn1 hk_gt m
  rw [← hx_eq] at hsum1 he_le hbest
  have hm' : Real.distInt ((n : ℝ) * a / q) = |(n : ℝ) * x - m| := by
    simpa [x, mul_div_assoc] using hm
  have hq1_le : (q_j1 : ℝ) ≤ ((A : ℝ) + 1) * q_j := by
    have hnat : q_j1 ≤ (A + 1) * q_j := by
      change wordDen (w.take (j + 1)) ≤ (A + 1) * wordDen (w.take j)
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt_len, Option.toList_some]
      exact wordDen_append_singleton_le (hw_can.1.take j)
        (hw_can.1 w[j] (List.getElem_mem hj_lt_len)).2
    exact_mod_cast hnat
  have h1_le : 1 ≤ ((q_j : ℝ) + q_j1) * |(q_j : ℝ) * x - p_j| := by nlinarith [hsum1, he_le]
  have h2_le : 1 ≤ ((A : ℝ) + 2) * ((q_j : ℝ) * |(q_j : ℝ) * x - p_j|) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (q_j : ℝ) + q_j1 ≤ ((A : ℝ) + 2) * q_j)
      (abs_nonneg ((q_j : ℝ) * x - p_j))
    linarith
  have h3_le : (q_j : ℝ) * |(q_j : ℝ) * x - p_j| ≤ (n : ℝ) * Real.distInt ((n : ℝ) * a / q) := by
    rw [hm']
    exact mul_le_mul (Nat.cast_le.mpr hj_le_n) hbest (abs_nonneg _) (Nat.cast_nonneg n)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (A : ℝ) + 2)]
  nlinarith

end CanonicalAndBadness

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `boundedCFRationals`: `1 ∈ M_2(2)`, `1 ∉ M_2(3)`, `2 ∈ M_2(3)`. -/
private theorem boundedCFRationals_witness :
    1 ∈ boundedCFRationals 2 2 ∧ 1 ∉ boundedCFRationals 2 3 ∧ 2 ∈ boundedCFRationals 2 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_boundedCFRationals_iff]
    refine ⟨by omega, by omega, by decide,
      Or.inr ⟨[2], ⟨by simp [isAdmissibleWord_iff], isCanonicalWord_singleton.mpr le_rfl⟩, by simp⟩⟩
  · intro hmem
    obtain ⟨w, ⟨hw, hnum, hden⟩, -⟩ := exists_unique_canonicalWord_of_mem_boundedCFRationals hmem
    have hcf : cfBranch w 0 = (1 : ℝ) / 3 := by
      rw [cfBranch_zero, hnum, hden]
      norm_num
    have hdig1 : cfDigit (cfBranch w 0) 1 = 3 := by
      rw [hcf, cfDigit_succ, Function.iterate_zero_apply]
      have hd : gaussDigit ((1 : ℝ) / 3) = 3 := by
        rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]
        norm_num
      rw [hd]
      rfl
    have hlen : 0 < w.length := List.length_pos_of_ne_nil hw.2.ne_nil
    have hdig_w : cfDigit (cfBranch w 0) 1 = w[0] :=
      (cfDigit_cfBranch_zero hw.1.one_le hw.2).1 0 hlen
    have hw0_le : w[0] ≤ 2 := (hw.1 w[0] (List.getElem_mem hlen)).2
    omega
  · rw [mem_boundedCFRationals_iff]
    refine ⟨by omega, by omega, by decide,
      Or.inr ⟨[1, 2], ⟨by simp [isAdmissibleWord_iff], ⟨[1], 2, rfl, le_rfl⟩⟩,
        by rw [cfBranch_zero, wordNum_pair, wordDen_pair]⟩⟩

/-- Non-vacuity witness for `boundedCFSetInf`: `[0; 1, 1, …] ∈ boundedCFSetInf 2`. -/
private theorem boundedCFSetInf_goldenRatio_witness :
    infEvalInt 0 (fun _ ↦ 1) ∈ boundedCFSetInf 2 :=
  ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, Nat.le_succ 1⟩, rfl⟩

end Witnesses

end PaperLib.GenContFract
