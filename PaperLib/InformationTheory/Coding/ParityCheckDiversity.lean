module

public import PaperLib.InformationTheory.Coding.ExpanderCode.TannerGraph
public import PaperLib.InformationTheory.Coding.StorageCode.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Hamming

/-!
# Parity-Check Neighborhood Diversity, Unique Check Neighbors, and Code Redundancy

This module develops check-neighborhood diversity, unique check neighborhoods of variables, binary
support-indicator words, and linear code redundancy bounds for parity-check matrices
$H \in \mathbb{F}_2^{C \times V}$ on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers,
proved under standard Lean axioms.

## Main declarations

* `PaperLib.InformationTheory.codeRedundancy`, `PaperLib.InformationTheory.codeRedundancy_def`,
  `PaperLib.InformationTheory.codeRedundancy_le_one`,
  `PaperLib.InformationTheory.codeRedundancy_nonneg`,
  `PaperLib.InformationTheory.codeRedundancy_bot`,
  `PaperLib.InformationTheory.codeRedundancy_isEmpty`,
  `PaperLib.InformationTheory.codeRedundancy_eq_one_sub_graphCodeRate`.
* `PaperLib.Matrix.HasDiversityIndex`, `PaperLib.Matrix.hasDiversityIndex_def`,
  `PaperLib.Matrix.hasDiversityIndex_iff`, `PaperLib.Matrix.HasDiversityIndex.mono`,
  `PaperLib.Matrix.hasDiversityIndex_of_card_bounds`,
  `PaperLib.Matrix.not_hasDiversityIndex_of_dense_checkNeighbors`.
* `PaperLib.Matrix.uniqueVarNeighbors`, `PaperLib.Matrix.uniqueVarNeighbors_def`,
  `PaperLib.Matrix.mem_uniqueVarNeighbors`.
* `PaperLib.Matrix.supportIndicatorWord`, `PaperLib.Matrix.supportIndicatorWord_def`,
  `PaperLib.Matrix.supportIndicatorWord_apply`, `PaperLib.Matrix.supportIndicatorWord_empty`,
  `PaperLib.Matrix.hammingNorm_supportIndicatorWord`,
  `PaperLib.Matrix.supportIndicatorWord_ne_zero`,
  `PaperLib.Matrix.supportIndicatorWord_mem_checkedBy_iff`,
  `PaperLib.Matrix.not_mem_checkedBy_of_uniqueVarNeighbors_nonempty`,
  `PaperLib.Matrix.exists_supportIndicatorWord_eq_of_ne_zero`.
* `PaperLib.Matrix.one_sub_div_le_codeRate_checkedBy`,
  `PaperLib.Matrix.codeRedundancy_checkedBy_le`,
  `PaperLib.Matrix.checkedBy_nontrivial_of_card_lt`,
  `PaperLib.Matrix.le_hammingMinDist_checkedBy_of_uniqueVarNeighbors_of_odd_inter`.

## References

* S. Lin and D. J. Costello, *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
-/

public section

namespace PaperLib

namespace InformationTheory

/-! ### 1. Linear Code Redundancy -/

section CodeRedundancy

/-- Redundancy `1 - PaperLib.LinearCode.codeRate F C` of a linear code
`C : TauCeti.LinearCode F V`. -/
noncomputable def codeRedundancy (F : Type*) [Field F] {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode F V) : ℝ :=
  1 - PaperLib.LinearCode.codeRate F C

/-- Definitional expansion of `PaperLib.InformationTheory.codeRedundancy`. -/
theorem codeRedundancy_def (F : Type*) [Field F] {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode F V) :
    codeRedundancy F C = 1 - PaperLib.LinearCode.codeRate F C := by
  rw [codeRedundancy]

/-- The redundancy of a linear code is at most `1`. -/
theorem codeRedundancy_le_one (F : Type*) [Field F] {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode F V) : codeRedundancy F C ≤ 1 := by
  rw [codeRedundancy_def]
  linarith [PaperLib.LinearCode.codeRate_nonneg F C]

/-- The redundancy of a linear code is nonnegative. -/
theorem codeRedundancy_nonneg (F : Type*) [Field F] {V : Type*} [Fintype V]
    (C : TauCeti.LinearCode F V) : 0 ≤ codeRedundancy F C := by
  rw [codeRedundancy_def]
  linarith [PaperLib.LinearCode.codeRate_le_one F C]

/-- The zero code has redundancy `1`. -/
@[simp, grind =]
theorem codeRedundancy_bot (F : Type*) [Field F] {V : Type*} [Fintype V] :
    codeRedundancy F (⊥ : TauCeti.LinearCode F V) = 1 := by
  simp [codeRedundancy_def]

/-- Any linear code on an empty coordinate type has redundancy `1`. -/
@[simp, grind =]
theorem codeRedundancy_isEmpty (F : Type*) [Field F] {V : Type*} [Fintype V] [IsEmpty V]
    (C : TauCeti.LinearCode F V) : codeRedundancy F C = 1 := by
  simp [codeRedundancy_def]

/-- Over a finite field `F`, `codeRedundancy F C` equals
`1 - PaperLib.InformationTheory.graphCodeRate F C`. -/
theorem codeRedundancy_eq_one_sub_graphCodeRate (F : Type*) [Field F] [Fintype F]
    {V : Type*} [Fintype V] (C : TauCeti.LinearCode F V) :
    codeRedundancy F C = 1 - PaperLib.InformationTheory.graphCodeRate F (C : Set (V → F)) := by
  rw [codeRedundancy_def, PaperLib.InformationTheory.graphCodeRate_coe_eq_codeRate]

end CodeRedundancy

end InformationTheory

namespace Matrix

open Finset _root_.Matrix TauCeti

/-! ### 2. Check-Neighborhood Diversity Index -/

section DiversityIndex

/-- A binary parity-check matrix `H : Matrix C V (ZMod 2)` has diversity index at least `γ` if
every pair of distinct check nodes `x ≠ y` satisfies
`#(checkNeighbors H x \ checkNeighbors H y) ≥ γ * #(checkNeighbors H x)`. -/
def HasDiversityIndex {C V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix C V (ZMod 2)) (γ : ℝ) : Prop :=
  ∀ x y : C, x ≠ y →
    γ * ((checkNeighbors H x).card : ℝ) ≤
      ((checkNeighbors H x \ checkNeighbors H y).card : ℝ)

/-- Definitional expansion of `PaperLib.Matrix.HasDiversityIndex`. -/
theorem hasDiversityIndex_def {C V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix C V (ZMod 2)) (γ : ℝ) :
    HasDiversityIndex H γ =
      (∀ x y : C, x ≠ y →
        γ * ((checkNeighbors H x).card : ℝ) ≤
          ((checkNeighbors H x \ checkNeighbors H y).card : ℝ)) := by
  rw [HasDiversityIndex]

/-- Characterization of `PaperLib.Matrix.HasDiversityIndex`. -/
theorem hasDiversityIndex_iff {C V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {γ : ℝ} :
    HasDiversityIndex H γ ↔
      ∀ x y : C, x ≠ y →
        γ * ((checkNeighbors H x).card : ℝ) ≤
          ((checkNeighbors H x \ checkNeighbors H y).card : ℝ) := Iff.rfl

/-- Diversity index is antitone in the threshold parameter `γ`. -/
theorem HasDiversityIndex.mono {C V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {γ₁ γ₂ : ℝ} (h : HasDiversityIndex H γ₂) (hle : γ₁ ≤ γ₂) :
    HasDiversityIndex H γ₁ := by
  rw [hasDiversityIndex_iff] at h ⊢
  exact fun x y hxy ↦ (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans (h x y hxy)

/-- Algebraic diversity criterion: check-degree bounds
`|V| * p * (1 - θ) ≤ #(checkNeighbors H x) ≤ |V| * p * (1 + θ)` and pairwise difference bounds
`#(checkNeighbors H x \ checkNeighbors H y) ≥ |V| * p * (1 - θ) - |V| * p ^ 2 * (1 + θ)` ensure
`HasDiversityIndex H γ` whenever `γ ≤ (1 - θ) / (1 + θ) - p` (`0 ≤ p`, `0 ≤ θ`). -/
theorem hasDiversityIndex_of_card_bounds {C V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {p θ γ : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hR : ∀ x : C,
      (Fintype.card V : ℝ) * p * (1 - θ) ≤ ((checkNeighbors H x).card : ℝ) ∧
      ((checkNeighbors H x).card : ℝ) ≤ (Fintype.card V : ℝ) * p * (1 + θ))
    (hDiff : ∀ x y : C, x ≠ y →
      (Fintype.card V : ℝ) * p * (1 - θ) - (Fintype.card V : ℝ) * p ^ 2 * (1 + θ) ≤
        ((checkNeighbors H x \ checkNeighbors H y).card : ℝ))
    (hγ : γ ≤ (1 - θ) / (1 + θ) - p) :
    HasDiversityIndex H γ := by
  rw [hasDiversityIndex_iff]
  intro x y hxy
  have h1θ : 0 < 1 + θ := by linarith
  have hnp : 0 ≤ (Fintype.card V : ℝ) * p * (1 + θ) := by positivity
  rcases le_or_gt γ 0 with hγ0 | hγ0
  · exact (mul_nonpos_of_nonpos_of_nonneg hγ0 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · have h1 : γ * ((checkNeighbors H x).card : ℝ) ≤ γ * ((Fintype.card V : ℝ) * p * (1 + θ)) :=
      mul_le_mul_of_nonneg_left (hR x).2 hγ0.le
    have h2 : γ * ((Fintype.card V : ℝ) * p * (1 + θ)) ≤
        ((1 - θ) / (1 + θ) - p) * ((Fintype.card V : ℝ) * p * (1 + θ)) :=
      mul_le_mul_of_nonneg_right hγ hnp
    have h3 : ((1 - θ) / (1 + θ) - p) * ((Fintype.card V : ℝ) * p * (1 + θ)) =
        (Fintype.card V : ℝ) * p * (1 - θ) - (Fintype.card V : ℝ) * p ^ 2 * (1 + θ) := by
      field_simp [h1θ.ne']
    exact h1.trans ((h2.trans_eq h3).trans (hDiff x y hxy))

private lemma card_union_eq_card_add_card_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card = A.card + (B \ A).card := by
  have hdisj : Disjoint A (B \ A) :=
    Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp hb).2 ha
  rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_self_eq_union]

private lemma card_inter_le_of_div {α : Type*} [DecidableEq α] {γ : ℝ} (A B : Finset α)
    (hdiv : γ * (A.card : ℝ) ≤ ((A \ B).card : ℝ)) :
    ((A ∩ B).card : ℝ) ≤ (1 - γ) * (A.card : ℝ) := by
  have hsum : ((A ∩ B).card : ℝ) + ((A \ B).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_inter_add_card_sdiff A B
  linarith

/-- Dense check-neighborhood impossibility bound: if `1 ≤ |V|`, `k ≤ |C|`,
`((k : ℝ) - 1) * (1 - γ) ≤ 1`, `1 < ((k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2 * (1 - γ)) * α`, and
every check node has at least `α * |V|` variable neighbors, then `H` cannot have diversity index
`γ`. -/
theorem not_hasDiversityIndex_of_dense_checkNeighbors {C V : Type*}
    [Fintype V] [Fintype C] [DecidableEq V]
    {k : ℕ} {α γ : ℝ} (hV : 1 ≤ Fintype.card V) (hC : k ≤ Fintype.card C)
    (hγ : ((k : ℝ) - 1) * (1 - γ) ≤ 1)
    (hbound : 1 < ((k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2 * (1 - γ)) * α)
    (H : Matrix C V (ZMod 2))
    (hdense : ∀ x : C, α * Fintype.card V ≤ ((checkNeighbors H x).card : ℝ)) :
    ¬ HasDiversityIndex H γ := by
  intro hdiv
  rw [hasDiversityIndex_iff] at hdiv
  let e := Fintype.equivFin C
  let A : ℕ → Finset V := fun i ↦
    if hi : i < k then checkNeighbors H (e.symm ⟨i, lt_of_lt_of_le hi hC⟩) else ∅
  let U : ℕ → Finset V := fun m ↦ (Finset.range m).biUnion A
  have hU_ge : ∀ m ≤ k,
      ((m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 * (1 - γ)) * (α * (Fintype.card V : ℝ)) ≤
        ((U m).card : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [U]
    | succ m ih =>
      intro hm1
      have hm : m < k := Nat.lt_of_succ_le hm1
      have hU_succ : U (m + 1) = U m ∪ A m := by
        simp [U, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hcard_succ : ((U (m + 1)).card : ℝ) = ((U m).card : ℝ) + ((A m \ U m).card : ℝ) := by
        rw [hU_succ]
        exact_mod_cast card_union_eq_card_add_card_sdiff (U m) (A m)
      have hsub : A m ⊆ (A m \ U m) ∪ (Finset.range m).biUnion (fun j ↦ A m ∩ A j) := by
        intro v hv
        by_cases hvU : v ∈ U m
        · rw [Finset.mem_union]
          right
          rw [Finset.mem_biUnion] at hvU ⊢
          obtain ⟨j, hj, hvj⟩ := hvU
          exact ⟨j, hj, Finset.mem_inter.mpr ⟨hv, hvj⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvU⟩)
      have hcov_nat : (A m).card ≤
          (A m \ U m).card + ∑ j ∈ Finset.range m, (A m ∩ A j).card := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_biUnion_le (s := Finset.range m) (t := fun j ↦ A m ∩ A j)
        omega
      have hcov : ((A m).card : ℝ) ≤
          ((A m \ U m).card : ℝ) + ∑ j ∈ Finset.range m, ((A m ∩ A j).card : ℝ) := by
        exact_mod_cast hcov_nat
      have hinter_sum : ∑ j ∈ Finset.range m, ((A m ∩ A j).card : ℝ) ≤
          (m : ℝ) * (1 - γ) * ((A m).card : ℝ) := by
        have hterm : ∀ j ∈ Finset.range m,
            ((A m ∩ A j).card : ℝ) ≤ (1 - γ) * ((A m).card : ℝ) := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have hjk : j < k := lt_trans hjm hm
          have hne : e.symm ⟨m, lt_of_lt_of_le hm hC⟩ ≠ e.symm ⟨j, lt_of_lt_of_le hjk hC⟩ := by
            intro h
            have hfin := e.symm.injective h
            have hval : m = j := congrArg Fin.val hfin
            omega
          have hAm : A m = checkNeighbors H (e.symm ⟨m, lt_of_lt_of_le hm hC⟩) :=
            dite_eq_left hm
          have hAj : A j = checkNeighbors H (e.symm ⟨j, lt_of_lt_of_le hjk hC⟩) :=
            dite_eq_left hjk
          rw [hAm, hAj]
          exact card_inter_le_of_div _ _ (hdiv _ _ hne)
        calc
          ∑ j ∈ Finset.range m, ((A m ∩ A j).card : ℝ)
              ≤ ∑ _j ∈ Finset.range m, (1 - γ) * ((A m).card : ℝ) :=
            Finset.sum_le_sum hterm
          _ = (m : ℝ) * (1 - γ) * ((A m).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      have hsdiff : (1 - (m : ℝ) * (1 - γ)) * ((A m).card : ℝ) ≤ ((A m \ U m).card : ℝ) := by
        linarith
      have hcoeff_nonneg : 0 ≤ 1 - (m : ℝ) * (1 - γ) := by
        have hm_le : (m : ℝ) ≤ (k : ℝ) - 1 := by
          have : m + 1 ≤ k := hm1
          have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        rcases le_or_gt 0 (1 - γ) with h1γ | h1γ
        · have : (m : ℝ) * (1 - γ) ≤ ((k : ℝ) - 1) * (1 - γ) :=
            mul_le_mul_of_nonneg_right hm_le h1γ
          linarith
        · have : (m : ℝ) * (1 - γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) h1γ.le
          linarith
      have hAm_dense : α * (Fintype.card V : ℝ) ≤ ((A m).card : ℝ) := by
        simpa [A, hm] using hdense (e.symm ⟨m, lt_of_lt_of_le hm hC⟩)
      have hsdiff_dense :
          (1 - (m : ℝ) * (1 - γ)) * (α * (Fintype.card V : ℝ)) ≤ ((A m \ U m).card : ℝ) :=
        (mul_le_mul_of_nonneg_left hAm_dense hcoeff_nonneg).trans hsdiff
      have hih := ih (Nat.le_of_succ_le hm1)
      have halg :
          (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 * (1 - γ)) =
            ((m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 * (1 - γ)) + (1 - (m : ℝ) * (1 - γ)) := by
        push_cast
        ring
      rw [halg, add_mul, hcard_succ]
      linarith
  have hUk_ge := hU_ge k le_rfl
  have hUk_le : ((U k).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (U k).card_le_univ
  have hV_pos : (0 : ℝ) < Fintype.card V := by
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  nlinarith

end DiversityIndex

/-! ### 3. Unique Variable Neighbors and Support-Indicator Words -/

section SupportIndicator

/-- Unique check neighbors of variable `v : V` relative to a variable subset `S : Finset V`:
checks adjacent to `v` that are not adjacent to any other variable in `S`. -/
@[expose] def uniqueVarNeighbors {C V : Type*} [Fintype C] [DecidableEq C] [DecidableEq V]
    (H : Matrix C V (ZMod 2)) (S : Finset V) (v : V) : Finset C :=
  varNeighbors H v \ (S.erase v).biUnion (varNeighbors H)

/-- Definitional expansion of `PaperLib.Matrix.uniqueVarNeighbors`. -/
theorem uniqueVarNeighbors_def {C V : Type*} [Fintype C] [DecidableEq C] [DecidableEq V]
    (H : Matrix C V (ZMod 2)) (S : Finset V) (v : V) :
    uniqueVarNeighbors H S v = varNeighbors H v \ (S.erase v).biUnion (varNeighbors H) := rfl

/-- A check node `c` is a unique neighbor of `v` relative to `S` iff `H c v ≠ 0` and `H c u = 0`
for every other variable `u ∈ S \ {v}`. -/
theorem mem_uniqueVarNeighbors {C V : Type*} [Fintype C] [DecidableEq C] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {S : Finset V} {v : V} {c : C} :
    c ∈ uniqueVarNeighbors H S v ↔
      H c v ≠ 0 ∧ ∀ u ∈ S, u ≠ v → H c u = 0 := by
  simp only [uniqueVarNeighbors_def, Finset.mem_sdiff, mem_varNeighbors, Finset.mem_biUnion,
    Finset.mem_erase, not_exists, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u hu huv ↦ not_ne_iff.mp fun hne ↦ h2 u ⟨huv, hu⟩ hne⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun u ⟨huv, hu⟩ hne ↦ hne (h2 u hu huv)⟩⟩

/-- Binary indicator word `v(S) : V → ZMod 2` taking value `1` on `S` and `0` elsewhere. -/
@[expose] def supportIndicatorWord {V : Type*} [DecidableEq V] (S : Finset V) : V → ZMod 2 :=
  fun v ↦ if v ∈ S then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.supportIndicatorWord`. -/
theorem supportIndicatorWord_def {V : Type*} [DecidableEq V] (S : Finset V) :
    supportIndicatorWord S = fun v ↦ if v ∈ S then 1 else 0 := rfl

/-- Coordinatewise evaluation of `PaperLib.Matrix.supportIndicatorWord`. -/
@[simp, grind =]
theorem supportIndicatorWord_apply {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    supportIndicatorWord S v = if v ∈ S then 1 else 0 := rfl

/-- The support-indicator word of the empty set is `0`. -/
@[simp]
theorem supportIndicatorWord_empty {V : Type*} [DecidableEq V] :
    supportIndicatorWord (∅ : Finset V) = 0 := by
  ext v; simp

/-- The Hamming weight of `supportIndicatorWord S` is `S.card`. -/
@[simp]
theorem hammingNorm_supportIndicatorWord {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    hammingNorm (supportIndicatorWord S) = S.card := by
  rw [TauCeti.hammingNorm_eq_ncard_support]
  have hsupp : Function.support (supportIndicatorWord S) = (S : Set V) := by
    ext v; simp [Function.mem_support]
  rw [hsupp, Set.ncard_coe_finset]

/-- The support-indicator word of a nonempty variable set is nonzero. -/
theorem supportIndicatorWord_ne_zero {V : Type*} [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) : supportIndicatorWord S ≠ 0 := by
  obtain ⟨v, hv⟩ := hS
  intro h0
  have hcoord := congrFun h0 v
  simp [hv] at hcoord

/-- A support-indicator word `supportIndicatorWord S` belongs to `H.checkedBy` if and only if
every check neighborhood `checkNeighbors H c` intersects `S` in an even number of variables. -/
theorem supportIndicatorWord_mem_checkedBy_iff {C V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix C V (ZMod 2)} {S : Finset V} :
    supportIndicatorWord S ∈ H.checkedBy ↔
      ∀ c : C, Even (checkNeighbors H c ∩ S).card := by
  rw [mem_checkedBy_iff_even_card_inter]
  have hsupp : (Finset.univ.filter fun v ↦ supportIndicatorWord S v ≠ 0) = S := by ext v; simp
  rw [hsupp]

/-- If some `v ∈ S` has a nonempty unique check neighborhood `uniqueVarNeighbors H S v`, then
`supportIndicatorWord S` does not belong to `H.checkedBy`. -/
theorem not_mem_checkedBy_of_uniqueVarNeighbors_nonempty {C V : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {S : Finset V}
    (hS : ∃ v ∈ S, (uniqueVarNeighbors H S v).Nonempty) :
    supportIndicatorWord S ∉ H.checkedBy := by
  obtain ⟨v, hv, c, hc⟩ := hS
  rw [mem_uniqueVarNeighbors] at hc
  rw [supportIndicatorWord_mem_checkedBy_iff]
  push Not
  refine ⟨c, ?_⟩
  have hinter : checkNeighbors H c ∩ S = {v} := by
    ext u
    simp only [Finset.mem_inter, mem_checkNeighbors, Finset.mem_singleton]
    exact ⟨fun ⟨hcu, huS⟩ ↦ by by_contra huv; exact hcu (hc.2 u huS huv),
      fun h ↦ h ▸ ⟨hc.1, hv⟩⟩
  rw [hinter, Finset.card_singleton]
  decide

/-- Every nonzero binary word `x : V → ZMod 2` equals `supportIndicatorWord S` for a nonempty
subset `S : Finset V` with `S.card = hammingNorm x`. -/
theorem exists_supportIndicatorWord_eq_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ZMod 2} (hx : x ≠ 0) :
    ∃ S : Finset V, S.Nonempty ∧ S.card = hammingNorm x ∧ supportIndicatorWord S = x := by
  let S : Finset V := Finset.univ.filter fun v ↦ x v ≠ 0
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
  refine ⟨S, ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩, rfl, ?_⟩
  ext v
  rcases Nat.lt_succ_iff_lt_or_eq.mp (ZMod.val_lt (x v)) with h | h
  · have hv : x v = 0 := by rw [← ZMod.natCast_zmod_val (x v), show (x v).val = 0 by omega]; rfl
    simp [S, hv]
  · have hv : x v = 1 := by rw [← ZMod.natCast_zmod_val (x v), h]; rfl
    simp [S, hv]

end SupportIndicator

/-! ### 4. Rate, Redundancy, Nontriviality, and Distance of Parity-Check Codes -/

section CheckedByBounds

private lemma sub_le_finrank_checkedBy {C V F : Type*} [Field F] [Fintype V] [Fintype C]
    (H : Matrix C V F) :
    Fintype.card V - Fintype.card C ≤ Module.finrank F H.checkedBy := by
  rw [_root_.Matrix.finrank_checkedBy]
  have hrank : H.rank ≤ Fintype.card C := H.rank_le_card_height
  omega

/-- The rate of `H.checkedBy` is at least `1 - |C| / |V|` whenever `V` is nonempty. -/
theorem one_sub_div_le_codeRate_checkedBy {C V F : Type*} [Field F] [Fintype V] [Fintype C]
    [Nonempty V] (H : Matrix C V F) :
    1 - (Fintype.card C : ℝ) / (Fintype.card V : ℝ) ≤
      PaperLib.LinearCode.codeRate F H.checkedBy := by
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [PaperLib.LinearCode.codeRate_def, one_sub_div hV_pos.ne']
  have hnat : Fintype.card V ≤ Fintype.card C + Module.finrank F H.checkedBy := by
    have := sub_le_finrank_checkedBy H; omega
  have hreal : (Fintype.card V : ℝ) ≤
      (Fintype.card C : ℝ) + (Module.finrank F H.checkedBy : ℝ) := by exact_mod_cast hnat
  exact div_le_div_of_nonneg_right (by linarith) hV_pos.le

/-- The redundancy of `H.checkedBy` is at most `|C| / |V|` whenever `V` is nonempty. -/
theorem codeRedundancy_checkedBy_le {C V F : Type*} [Field F] [Fintype V] [Fintype C]
    [Nonempty V] (H : Matrix C V F) :
    PaperLib.InformationTheory.codeRedundancy F H.checkedBy ≤
      (Fintype.card C : ℝ) / (Fintype.card V : ℝ) := by
  rw [PaperLib.InformationTheory.codeRedundancy_def]
  linarith [one_sub_div_le_codeRate_checkedBy H]

/-- When `|C| < |V|`, `H.checkedBy` has positive dimension and is therefore nontrivial. -/
theorem checkedBy_nontrivial_of_card_lt {C V F : Type*} [Field F] [Fintype V] [Fintype C]
    (hCV : Fintype.card C < Fintype.card V) (H : Matrix C V F) :
    (H.checkedBy : Set (V → F)).Nontrivial := by
  have hdim : 0 < Module.finrank F H.checkedBy := by
    have := sub_le_finrank_checkedBy H; omega
  have hne : H.checkedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hnt : Nontrivial H.checkedBy := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : H.checkedBy)
  exact ⟨x, hx, 0, H.checkedBy.zero_mem, fun h ↦ hx0 (Subtype.ext h)⟩

/-- Two-stage minimum Hamming distance lower bound for binary parity-check codes: if every
nonempty variable set `S` of size `≤ t` has a unique check neighbor and every set `S` of size
`t + 1 ≤ |S| < d` intersects at least one check neighborhood in an odd number of variables, then
the minimum Hamming distance of `H.checkedBy` is at least `d`. -/
theorem le_hammingMinDist_checkedBy_of_uniqueVarNeighbors_of_odd_inter {C V : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : Matrix C V (ZMod 2)} {t d : ℕ} (hne : H.checkedBy ≠ ⊥)
    (hlow : ∀ S : Finset V, S.Nonempty → S.card ≤ t →
      ∃ v ∈ S, (uniqueVarNeighbors H S v).Nonempty)
    (hmed : ∀ S : Finset V, t + 1 ≤ S.card → S.card < d →
      ∃ c : C, Odd (checkNeighbors H c ∩ S).card) :
    d ≤ (H.checkedBy : Set (V → ZMod 2)).hammingMinDist := by
  have hE : H.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦
    hne (Submodule.ext fun x ↦ by simpa using congrArg (x ∈ ·) h)
  rw [show (H.checkedBy : Set (V → ZMod 2)) = (H.checkedBy.toAddSubgroup : Set (V → ZMod 2))
    from rfl, Set.le_hammingMinDist_iff_hammingNorm hE]
  intro x hx hx0
  obtain ⟨S, hS_ne, hS_card, rfl⟩ := exists_supportIndicatorWord_eq_of_ne_zero hx0
  rw [← hS_card]
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt S.card t with hle_t | hgt_t
  · exact not_mem_checkedBy_of_uniqueVarNeighbors_nonempty (hlow S hS_ne hle_t) hx
  · obtain ⟨c, hc⟩ := hmed S hgt_t hlt
    exact (Nat.not_odd_iff_even.mpr (supportIndicatorWord_mem_checkedBy_iff.mp hx c)) hc

end CheckedByBounds

/-! ### 5. Non-Vacuity Examples -/

section NonVacuityExamples

example : ∃ H : Matrix (Fin 3) (Fin 4) (ZMod 2), HasDiversityIndex H (1 / 2) := by
  let H : Matrix (Fin 3) (Fin 4) (ZMod 2) := _root_.Matrix.of fun c v ↦
    match c, v with
    | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 1 | 2, 3 => 1
    | _, _ => 0
  refine ⟨H, hasDiversityIndex_iff.mpr fun x y hxy ↦ ?_⟩
  have h1 : (checkNeighbors H x).card = 2 := by fin_cases x <;> decide
  have h2 : (checkNeighbors H x \ checkNeighbors H y).card = 1 := by
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
  rw [h1, h2]
  norm_num

example : ∃ H : Matrix (Fin 3) (Fin 4) (ZMod 2), ¬ HasDiversityIndex H (3 / 4) := by
  let H : Matrix (Fin 3) (Fin 4) (ZMod 2) := _root_.Matrix.of fun c v ↦
    match c, v with
    | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 1 | 2, 3 => 1
    | _, _ => 0
  refine ⟨H, fun hdiv ↦ ?_⟩
  have h := hasDiversityIndex_iff.mp hdiv 0 1 (by decide)
  have h1 : (checkNeighbors H 0).card = 2 := by decide
  have h2 : (checkNeighbors H 0 \ checkNeighbors H 1).card = 1 := by decide
  rw [h1, h2] at h
  norm_num at h

example :
    ∃ H : Matrix (Fin 3) (Fin 4) (ZMod 2),
      (∀ x : Fin 3, (1 / 2 : ℝ) * 4 ≤ ((checkNeighbors H x).card : ℝ)) ∧
      ¬ HasDiversityIndex H (3 / 4) := by
  let H : Matrix (Fin 3) (Fin 4) (ZMod 2) := _root_.Matrix.of fun _ _ ↦ 1
  have hdense : ∀ x : Fin 3, (1 / 2 : ℝ) * 4 ≤ ((checkNeighbors H x).card : ℝ) := fun x ↦ by
    have hcard : (checkNeighbors H x).card = 4 := by fin_cases x <;> decide
    rw [hcard]; norm_num
  exact ⟨H, hdense, not_hasDiversityIndex_of_dense_checkNeighbors (k := 3) (α := 1 / 2)
    (γ := 3 / 4) (by simp) (by simp) (by norm_num) (by norm_num) H (by simpa using hdense)⟩

end NonVacuityExamples

end Matrix

end PaperLib
