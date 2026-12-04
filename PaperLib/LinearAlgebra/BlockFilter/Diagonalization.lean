module

public import PaperLib.LinearAlgebra.BlockFilter.Filter
public import PaperLib.Order.Filter.OrderedUnion.Ellentuck

import Mathlib.Data.Fintype.Pi

/-!
# Combinatorial Diagonalization for `(p^+)`-Block Filters

This module develops diagonalization consequences for `(p^+)`-block filters over an arbitrary
field `F` and an `F`-vector space `E` equipped with an `ℕ`-indexed basis `e : Module.Basis ℕ F E`:

1. **Support-prefix tails (`BlockSeq.tailAfterFinPrefix`)**: the tail `X / a` obtained by skipping
   all entries of `X` whose support fails to lie strictly above all blocks of
   `a : PaperLib.Order.FinBlockPrefix`, coinciding with `BlockSeq.tailAfterPrefix X x` when
   `a = x.suppPrefix` and commuting with `suppSeq`.
2. **`FIN^{[<\infty]}`-indexed diagonalization
   (`Filter.IsPPlusBlockFilter.exists_tailAfterFinPrefix_diag`)**:
   diagonalization for `(p^+)`-block filters along `FIN^{[<\infty]}`, proved via Blass's local
   Milliken–Taylor theorem for closed sets
   (`PaperLib.Ultrafilter.IsStableOrderedUnion.exists_le_analytic_ramsey`) applied to the stable
   ordered-union ultrafilter `supp(ℱ)`.
3. **Max-support diagonalization and spreadness
   (`Filter.IsPPlusBlockFilter.exists_tailAfter_max_supp_diag`,
   `Filter.IsPPlusBlockFilter.isSpreadBlockFilter`)**: `X / max(supp(x_n)) ≤ X_{max(supp(x_n))}`
   diagonalizations and spreadness for `(p^+)`-block filters.
4. **Finite-field upgrade to strong `(p^+)` (`Filter.IsPPlusBlockFilter.isStrongPBlockFilter`,
   `Filter.IsPPlusBlockFilter.isStrongPPlusBlockFilter`)**: when `[Finite F]`, every `(p^+)`-block
   filter is a strong `(p^+)`-block filter.
5. **Concrete witnesses** on `ℕ →₀ ℚ` and `ℕ →₀ ZMod 3`.

## Main declarations

- `LinearAlgebra.BlockSeq.tailAfterFinPrefix`, `LinearAlgebra.BlockSeq.tailAfterFinPrefix_empty`,
  `LinearAlgebra.BlockSeq.tailAfterPrefix_eq_tailAfterFinPrefix`,
  `LinearAlgebra.BlockSeq.mem_span_tailAfterFinPrefix_iff`,
  `LinearAlgebra.BlockSeq.tailAfterFinPrefix_le`,
  `LinearAlgebra.BlockSeq.suppSeq_tailAfterFinPrefix`
- `Filter.IsPPlusBlockFilter.exists_tailAfterFinPrefix_diag`
- `Filter.IsPPlusBlockFilter.exists_tailAfter_max_supp_diag`
- `Filter.IsPPlusBlockFilter.isSpreadBlockFilter`
- `Filter.IsPPlusBlockFilter.isStrongPBlockFilter`,
  `Filter.IsPPlusBlockFilter.isStrongPPlusBlockFilter`
- `LinearAlgebra.tailAfterFinPrefix_rat_witness`,
  `LinearAlgebra.not_isSpreadBlockFilter_tailBlockFilter`,
  `LinearAlgebra.finite_blockPrefix_fiber_zmod3_witness`
-/

@[expose] public section

open Filter Set

namespace LinearAlgebra

/-! ### 1. Tails indexed by finite support prefixes in `PaperLib.Order.FinBlockPrefix` -/

section TailAfterFinPrefix

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- Tail `X / a` of `X : BlockSeq e` consisting of all entries of `X` whose supports lie strictly
above every block in `a : PaperLib.Order.FinBlockPrefix`. -/
noncomputable def tailAfterFinPrefix (X : BlockSeq e)
    (a : PaperLib.Order.FinBlockPrefix) : BlockSeq e :=
  if h : a.toList = [] then X
  else X.tailAfter ((a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h)))

lemma tailAfterFinPrefix_def (X : BlockSeq e) (a : PaperLib.Order.FinBlockPrefix) :
    X.tailAfterFinPrefix a =
      if h : a.toList = [] then X
      else X.tailAfter ((a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h))) :=
  rfl

@[simp, grind =]
lemma tailAfterFinPrefix_empty (X : BlockSeq e) :
    X.tailAfterFinPrefix PaperLib.Order.FinBlockPrefix.empty = X := by
  simp only [tailAfterFinPrefix_def, PaperLib.Order.FinBlockPrefix.toList_empty]
  exact dite_eq_left rfl

private lemma forall_le_getLast_max_fin {a : PaperLib.Order.FinBlockPrefix} (h : a.toList ≠ [])
    {s : Finset ℕ} (hs : s ∈ a.toList) {k : ℕ} (hk : k ∈ s) :
    k ≤ (a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hlen : 0 < a.toList.length := List.length_pos_iff.mpr h
  have hlast_eq : a.toList.getLast h = a.toList[a.toList.length - 1] := List.getLast_eq_getElem h
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
  · have hmem : (a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h)) ∈
        a.toList[a.toList.length - 1] := hlast_eq ▸ Finset.max'_mem _ _
    exact (a.isFinBlockList.lt_of_lt hlt (Nat.sub_lt hlen Nat.zero_lt_one) hk hmem).le
  · have hmem : k ∈ a.toList.getLast h := hlast_eq ▸ heq ▸ hk
    exact Finset.le_max' _ _ hmem

/-- Exact membership characterization of `(X.tailAfterFinPrefix a).span`. -/
theorem mem_span_tailAfterFinPrefix_iff (X : BlockSeq e)
    (a : PaperLib.Order.FinBlockPrefix) {v : E} :
    v ∈ (X.tailAfterFinPrefix a).span ↔
      v ∈ X.span ∧ ∀ s ∈ a.toList, ∀ i ∈ s, ∀ j ∈ supp e v, i < j := by
  by_cases h : a.toList = []
  · simp [tailAfterFinPrefix_def, h]
  · rw [tailAfterFinPrefix_def, dite_eq_right h, mem_span_tailAfter_iff]
    refine and_congr_right fun _ ↦ ⟨fun hgt s hs i hi j hj ↦ ?_, fun hlt j hj ↦ ?_⟩
    · exact (forall_le_getLast_max_fin h hs hi).trans_lt (hgt j hj)
    · exact hlt _ (List.getLast_mem h) _ (Finset.max'_mem _ _) j hj

lemma tailAfterFinPrefix_le (X : BlockSeq e) (a : PaperLib.Order.FinBlockPrefix) :
    X.tailAfterFinPrefix a ≤ X :=
  fun _ hv ↦ (X.mem_span_tailAfterFinPrefix_iff a).mp hv |>.1

/-- For `x : BlockPrefix e`, `X.tailAfterPrefix x` equals `X.tailAfterFinPrefix x.suppPrefix`. -/
theorem tailAfterPrefix_eq_tailAfterFinPrefix (X : BlockSeq e) (x : BlockPrefix e) :
    X.tailAfterPrefix x = X.tailAfterFinPrefix x.suppPrefix := by
  refine DFunLike.ext _ _ fun _ ↦ ?_
  by_cases hne : x.toList = []
  · have hsupp : ¬ x.supp.Nonempty := by simp [BlockPrefix.supp_nonempty_iff, hne]
    have hne' : x.suppPrefix.toList = [] := by simp [hne]
    rw [tailAfterPrefix_def, dite_eq_right hsupp, tailAfterFinPrefix_def, dite_eq_left hne']
  · have hsupp : x.supp.Nonempty := BlockPrefix.supp_nonempty_iff.mpr hne
    have hne' : x.suppPrefix.toList ≠ [] := by simpa using hne
    have hmax : x.supp.max' hsupp =
        (x.suppPrefix.toList.getLast hne').max'
          (x.suppPrefix.isFinBlockList.1 _ (List.getLast_mem hne')) := by
      have hgetLast : x.suppPrefix.toList.getLast hne' = supp e (x.toList.getLast hne) := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [BlockPrefix.toList_suppPrefix, List.length_map, List.getElem_map]
      refine _root_.le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ _ fun i hi ↦ ?_
        obtain ⟨w, hw, hiw⟩ := BlockPrefix.mem_supp_iff.mp hi
        exact forall_le_getLast_max_fin hne'
          (by rw [BlockPrefix.toList_suppPrefix]; exact List.mem_map_of_mem hw) hiw
      · refine Finset.le_max' _ _ (BlockPrefix.mem_supp_iff.mpr
          ⟨x.toList.getLast hne, List.getLast_mem hne, ?_⟩)
        rw [← hgetLast]
        exact Finset.max'_mem _ _
    rw [tailAfterPrefix_eq_tailAfter hsupp, tailAfterFinPrefix_def, dite_eq_right hne', hmax]

@[simp, grind =]
lemma suppSeq_tailAfterFinPrefix (X : BlockSeq e) (a : PaperLib.Order.FinBlockPrefix) :
    (X.tailAfterFinPrefix a).suppSeq = X.suppSeq.tailAfterPrefix a := by
  by_cases h : a.toList = []
  · rw [tailAfterFinPrefix_def, dite_eq_left h, PaperLib.Order.FinBlockSeq.tailAfterPrefix_def,
      dite_eq_left h]
  · rw [tailAfterFinPrefix_def, dite_eq_right h, PaperLib.Order.FinBlockSeq.tailAfterPrefix_def,
      dite_eq_right h, suppSeq_tailAfter]

lemma tailAfterFinPrefix_singleton_suppSeq (X : BlockSeq e) (n : ℕ) :
    X.tailAfterFinPrefix (PaperLib.Order.FinBlockPrefix.singleton (X.suppSeq.blockFinNat n)) =
      X.tailAfter (suppMax e (X n) (X.ne_zero n)) := by
  have hne :
      (PaperLib.Order.FinBlockPrefix.singleton (X.suppSeq.blockFinNat n)).toList ≠ [] := by simp
  rw [tailAfterFinPrefix_def, dite_eq_right hne]
  congr 1

end BlockSeq

end TailAfterFinPrefix

end LinearAlgebra

/-! ### 2. Diagonalization, spreadness, and finite-field strong `(p^+)` theorems -/

namespace Filter

open LinearAlgebra

section PPlusDiagonalization

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

private lemma isBlockFilter_exists_le_finset_inter {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsBlockFilter e ℱ) {ι : Type*} (S : Finset ι) (Z : ι → BlockSeq e)
    (hZ : ∀ i ∈ S, (Z i).span ∈ ℱ) (X₀ : BlockSeq e) (hX₀ : X₀.span ∈ ℱ) :
    ∃ W : BlockSeq e, W ≤ X₀ ∧ W.span ∈ ℱ ∧ ∀ i ∈ S, W ≤ Z i := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨X₀, le_rfl, hX₀, fun _ h ↦ by simp at h⟩
  | @insert a S ha ih =>
    obtain ⟨W₀, hW₀X, hW₀F, hW₀S⟩ :=
      ih (fun i hi ↦ hZ i (Finset.mem_insert_of_mem hi))
    obtain ⟨W, hWW₀, hWZa, hWF⟩ :=
      hℱ.exists_le_inter hW₀F (hZ a (Finset.mem_insert_self a S))
    refine ⟨W, hWW₀.trans hW₀X, hWF, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact hWZa
    · exact hWW₀.trans (hW₀S i hiS)

private def finPrefixOfSub {e : Module.Basis ℕ F E} (Y : BlockSeq e) {n k : ℕ} (hk : k ≤ n)
    (f : Fin n → ℕ) (hf : StrictMono f) : PaperLib.Order.FinBlockPrefix where
  toList := List.ofFn fun i : Fin k ↦ supp e (Y (f ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩))
  isFinBlockList' := by
    refine ⟨fun s hs ↦ ?_, fun i hi x hx y hy ↦ ?_⟩
    · rw [List.mem_ofFn] at hs
      obtain ⟨j, rfl⟩ := hs
      exact Y.supp_nonempty _
    · rw [List.length_ofFn] at hi
      simp only [List.getElem_ofFn] at hx hy
      exact Y.lt_of_lt (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))) hx hy

private noncomputable def thinPrefixPair {e : Module.Basis ℕ F E} (Y : BlockSeq e)
    (M : PaperLib.Order.FinBlockPrefix → ℕ) :
    ∀ n : ℕ, {p : Fin n → ℕ // StrictMono p}
  | 0 => ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | n + 1 =>
    let prev := thinPrefixPair Y M n
    let N : ℕ := (Finset.range (n + 1)).sup fun k ↦
      if hk : k ≤ n then M (finPrefixOfSub Y hk prev.1 prev.2) else 0
    let idxNext : ℕ :=
      if hpos : 0 < n then
        max (prev.1 ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ + 1) (Y.tailAfterIndex N)
      else Y.tailAfterIndex N
    let f : Fin (n + 1) → ℕ := fun i ↦ if hi : i.1 < n then prev.1 ⟨i.1, hi⟩ else idxNext
    ⟨f, by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      have hi1 : (i.castSucc : Fin (n + 1)).1 < n := by simp [i.isLt]
      have hcast : f i.castSucc = prev.1 i := by
        dsimp only [f]; rw [dite_eq_left hi1]; rfl
      rw [hcast]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
      · have hsucc_eq : f i.succ = prev.1 ⟨i.1 + 1, hlt⟩ := by
          dsimp only [f]; rw [dite_eq_left (by simpa using hlt)]; rfl
        rw [hsucc_eq]
        exact prev.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
      · have hsucc_lt : ¬ (i.succ : Fin (n + 1)).1 < n := by
          simp only [Fin.val_succ]; omega
        have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
        have hi_val : i.1 = n - 1 := by
          change i.1 + 1 = n at heq
          omega
        have hi_eq : i = ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := Fin.ext hi_val
        have hsucc_eq : f i.succ = idxNext := by
          dsimp only [f]; rw [dite_eq_right hsucc_lt]
        rw [hsucc_eq, hi_eq]
        dsimp only [idxNext]
        rw [dite_eq_left hpos]
        exact lt_max_of_lt_left (Nat.lt_succ_self _)⟩

private noncomputable def thinDiagIdx {e : Module.Basis ℕ F E} (Y : BlockSeq e)
    (M : PaperLib.Order.FinBlockPrefix → ℕ) (n : ℕ) : ℕ :=
  (thinPrefixPair Y M (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩

private lemma thinPrefixPair_agree {e : Module.Basis ℕ F E} (Y : BlockSeq e)
    (M : PaperLib.Order.FinBlockPrefix → ℕ) :
    ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (thinPrefixPair Y M n).1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hmn⟩ =
        (thinPrefixPair Y M m).1 i := by
  intro m n hmn i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hi_lt : i.1 < m + d := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m d)
    have hstep :
        (thinPrefixPair Y M (m + d + 1)).1 ⟨i.1, Nat.lt_succ_of_lt hi_lt⟩ =
          (thinPrefixPair Y M (m + d)).1 ⟨i.1, hi_lt⟩ := by
      rw [thinPrefixPair]; dsimp only; exact dite_eq_left hi_lt
    exact hstep.trans (ih (Nat.le_add_right m d))

private lemma thinDiagIdx_strictMono {e : Module.Basis ℕ F E} (Y : BlockSeq e)
    (M : PaperLib.Order.FinBlockPrefix → ℕ) : StrictMono (thinDiagIdx Y M) := by
  intro a b hab
  have ha_eq : thinDiagIdx Y M a =
      (thinPrefixPair Y M (b + 1)).1 ⟨a, hab.trans (Nat.lt_succ_self b)⟩ :=
    (thinPrefixPair_agree Y M (a + 1) (b + 1) (Nat.succ_le_succ hab.le)
      ⟨a, Nat.lt_succ_self a⟩).symm
  rw [ha_eq, thinDiagIdx]
  exact (thinPrefixPair Y M (b + 1)).2 (Fin.mk_lt_mk.mpr hab)

private lemma thinDiagIdx_ge_tailAfterIndex {e : Module.Basis ℕ F E} (Y : BlockSeq e)
    (M : PaperLib.Order.FinBlockPrefix → ℕ) (n : ℕ) :
    let Y' := Y.compStrictMono (thinDiagIdx_strictMono Y M)
    ∀ k ≤ n, Y.tailAfterIndex (M (Y'.suppSeq.take k)) ≤ thinDiagIdx Y M n := by
  intro Y' k hkn
  let prev := thinPrefixPair Y M n
  let g : ℕ → ℕ := fun j ↦
    if hj : j ≤ n then M (finPrefixOfSub Y hj prev.1 prev.2) else 0
  let N : ℕ := (Finset.range (n + 1)).sup g
  have htake_eq :
      Y'.suppSeq.take k = finPrefixOfSub Y hkn prev.1 prev.2 := by
    apply PaperLib.Order.FinBlockPrefix.ext
    rw [PaperLib.Order.FinBlockSeq.toList_take, finPrefixOfSub]
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    have hik : i < k := by simpa using hi₁
    have hi1 : i + 1 ≤ n := by omega
    simp only [List.getElem_ofFn, BlockSeq.suppSeq_apply, Y', BlockSeq.compStrictMono_apply]
    rw [thinDiagIdx, thinPrefixPair_agree Y M (i + 1) n hi1 ⟨i, Nat.lt_succ_self i⟩]
  have hk_range : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hM_le : M (Y'.suppSeq.take k) ≤ N := by
    have hgk : g k = M (Y'.suppSeq.take k) := by
      dsimp only [g]; rw [dite_eq_left hkn, htake_eq]
    rw [← hgk]
    exact Finset.le_sup (f := g) hk_range
  have htail_mono : Y.tailAfterIndex (M (Y'.suppSeq.take k)) ≤ Y.tailAfterIndex N := by
    rw [Y.tailAfterIndex_le_iff]
    intro a ha
    exact lt_of_le_of_lt hM_le ((Y.tailAfterIndex_le_iff N _).mp le_rfl a ha)
  have hdiag_ge : Y.tailAfterIndex N ≤ thinDiagIdx Y M n := by
    have hval : thinDiagIdx Y M n =
        if hpos : 0 < n then
          max (prev.1 ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ + 1) (Y.tailAfterIndex N)
        else Y.tailAfterIndex N := by
      rw [thinDiagIdx, thinPrefixPair]
      exact dite_eq_right (lt_irrefl n)
    rw [hval]
    split_ifs with hpos
    · exact le_max_right _ _
    · exact le_rfl
  exact htail_mono.trans hdiag_ge

/-- **`FIN^{[<\infty]}`-Diagonalization Theorem**: for every
`(p^+)`-block filter `ℱ` on `E` and every family `(Xfam a)_{a ∈ FinBlockPrefix}` with
`(Xfam a).span ∈ ℱ`, there exists `Y : BlockSeq e` with `Y.span ∈ ℱ` such that
`Y.tailAfterFinPrefix a ≤ Xfam a` whenever `a.IsPrefixOf Y.suppSeq`. -/
theorem IsPPlusBlockFilter.exists_tailAfterFinPrefix_diag {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPPlusBlockFilter e ℱ) (Xfam : PaperLib.Order.FinBlockPrefix → BlockSeq e)
    (hXfam : ∀ a : PaperLib.Order.FinBlockPrefix, (Xfam a).span ∈ ℱ) :
    ∃ Y : BlockSeq e, Y.span ∈ ℱ ∧
      ∀ a : PaperLib.Order.FinBlockPrefix,
        a.IsPrefixOf Y.suppSeq → Y.tailAfterFinPrefix a ≤ Xfam a := by
  classical
  obtain ⟨surj, hsurj⟩ := exists_surjective_nat PaperLib.Order.FinBlockPrefix
  obtain ⟨X₀, hX₀F, hX₀star⟩ := hℱ.isPBlockFilter.2 (fun n ↦ Xfam (surj n)) fun n ↦ hXfam (surj n)
  have hstar : ∀ a : PaperLib.Order.FinBlockPrefix, X₀.leStar (Xfam a) := fun a ↦ by
    obtain ⟨n, rfl⟩ := hsurj a
    exact hX₀star n
  choose M hM using fun a : PaperLib.Order.FinBlockPrefix ↦ BlockSeq.leStar_iff.mp (hstar a)
  let S : ℕ → Set PaperLib.Order.FinBlockSeq := fun n ↦
    {A : PaperLib.Order.FinBlockSeq |
      ∀ v ∈ X₀.span, supp e v = A n → ∀ k ≤ n, v ∈ (Xfam (A.take k)).span}
  let ℬ : Set PaperLib.Order.FinBlockSeq := X₀.suppSeq.downset ∩ ⋂ n : ℕ, S n
  have hS_closed : ∀ n : ℕ, IsClosed (S n) := fun n ↦ by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun A hA ↦ PaperLib.Order.FinBlockSeq.mem_nhds_iff_cylinder.mpr
      ⟨n + 1, fun B hB hBS ↦ hA fun v hvX hvA k hk ↦ ?_⟩
    have hAn : B n = A n := by
      have hpre := PaperLib.Order.FinBlockPrefix.isPrefixOf_iff_forall.mp hB n (by simp)
      simpa only [PaperLib.Order.FinBlockSeq.getElem_take] using hpre
    have htake : B.take k = A.take k := by
      apply PaperLib.Order.FinBlockPrefix.ext
      rw [PaperLib.Order.FinBlockSeq.toList_take, PaperLib.Order.FinBlockSeq.toList_take]
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      have hik : i < n + 1 := by simp only [List.length_ofFn] at hi₁; omega
      have hpre := PaperLib.Order.FinBlockPrefix.isPrefixOf_iff_forall.mp hB i (by simp [hik])
      simpa only [List.getElem_ofFn, PaperLib.Order.FinBlockSeq.getElem_take] using hpre
    rw [← htake]
    exact hBS v hvX (hvA.trans hAn.symm) k hk
  have hℬ_closed : IsClosed ℬ :=
    (PaperLib.Order.FinBlockSeq.isClosed_downset X₀.suppSeq).inter (isClosed_iInter hS_closed)
  obtain ⟨U, hUeq, hU_stable⟩ := hℱ.exists_ultrafilter_suppFilter
  have hX₀U : X₀.suppSeq.span ∈ U := by
    rw [← Ultrafilter.mem_coe, hUeq]
    exact suppSeq_span_mem_suppFilter hX₀F
  obtain ⟨B, hBX₀, hBU, hRam⟩ :=
    hU_stable.exists_le_analytic_ramsey hℬ_closed.analyticSet hX₀U
  have hBsub : B.downset ⊆ ℬ := hRam.elim id fun hdisj ↦ by
    exfalso
    have hBU' : B.span ∈ suppFilter e ℱ := by rwa [← Ultrafilter.mem_coe, hUeq] at hBU
    obtain ⟨Y₀, hY₀F, hY₀B⟩ := hℱ.isBlockFilter.mem_suppFilter_iff.mp hBU'
    obtain ⟨Y₁, hY₁Y₀, hY₁X₀, _⟩ := hℱ.isBlockFilter.exists_le_inter hY₀F hX₀F
    let Y' : BlockSeq e := Y₁.compStrictMono (thinDiagIdx_strictMono Y₁ M)
    have hY'Y₁ : Y' ≤ Y₁ :=
      BlockSeq.le_iff_forall_mem_span.mpr fun n ↦ Y₁.apply_mem_span (thinDiagIdx Y₁ M n)
    have hY'B : Y'.suppSeq ∈ B.downset :=
      (BlockSeq.le_imp_suppSeq_le hY'Y₁).trans
        ((BlockSeq.le_imp_suppSeq_le hY₁Y₀).trans
          (PaperLib.Order.FinBlockSeq.le_iff_span_subset.mpr hY₀B))
    have hY'ℬ : Y'.suppSeq ∈ ℬ := by
      refine ⟨hY'B.trans hBX₀, Set.mem_iInter.mpr fun n v hvX₀ hvsupp k hkn ↦ ?_⟩
      have hidx := thinDiagIdx_ge_tailAfterIndex Y₁ M n k hkn
      have hsupp_eq : supp e v = supp e (Y₁ (thinDiagIdx Y₁ M n)) := hvsupp
      have hgt : ∀ i ∈ supp e v, M (Y'.suppSeq.take k) < i := fun i hi ↦
        (Y₁.tailAfterIndex_le_iff _ _).mp hidx i (hsupp_eq ▸ hi)
      exact hM (Y'.suppSeq.take k) ((X₀.mem_span_tailAfter_iff _).mpr ⟨hvX₀, hgt⟩)
    exact Set.disjoint_left.mp hdisj hY'B hY'ℬ
  have hBU' : B.span ∈ suppFilter e ℱ := by rwa [← Ultrafilter.mem_coe, hUeq] at hBU
  obtain ⟨Y₂, hY₂F, hY₂B⟩ := hℱ.isBlockFilter.mem_suppFilter_iff.mp hBU'
  obtain ⟨Y, hYY₂, hYX₀, hYF⟩ := hℱ.isBlockFilter.exists_le_inter hY₂F hX₀F
  have hYℬ : Y.suppSeq ∈ ℬ := hBsub
    ((BlockSeq.le_imp_suppSeq_le hYY₂).trans
      (PaperLib.Order.FinBlockSeq.le_iff_span_subset.mpr hY₂B))
  refine ⟨Y, hYF, fun a ha ↦ BlockSeq.le_iff_forall_mem_span.mpr fun m ↦ ?_⟩
  have hmem := (Y.tailAfterFinPrefix a).apply_mem_span m
  obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, (Y.tailAfterFinPrefix a) m = Y j := by
    rw [BlockSeq.tailAfterFinPrefix_def] at hmem ⊢
    split_ifs with h
    · exact ⟨m, rfl⟩
    · exact ⟨Y.tailAfterIndex ((a.toList.getLast h).max' _) + m, rfl⟩
  have hkj : a.length ≤ j := by
    by_cases h : a.toList = []
    · have hlen0 : a.length = 0 := List.length_eq_zero_iff.mpr h
      omega
    · have hpos : 0 < a.length := List.length_pos_iff.mpr h
      have hlast_idx : a.length - 1 < a.length := Nat.sub_lt hpos zero_lt_one
      have hlast_eq : supp e (Y (a.length - 1)) = a.toList.getLast h := by
        have hget : a.toList.getLast h = a[a.length - 1] := by
          rw [List.getLast_eq_getElem]
          exact (PaperLib.Order.FinBlockPrefix.getElem_eq_getElem_toList
            a (a.length - 1) hlast_idx).symm
        rw [hget]
        exact PaperLib.Order.FinBlockPrefix.isPrefixOf_iff_forall.mp ha (a.length - 1) hlast_idx
      have hlt : a.length - 1 < j := by
        by_contra hle
        have hj_le : j ≤ a.length - 1 := not_lt.mp hle
        obtain ⟨b, hb⟩ := Y.supp_nonempty j
        have hb_lt := ((Y.mem_span_tailAfterFinPrefix_iff a).mp hmem).2 (a.toList.getLast h)
          (List.getLast_mem h)
        have hb_le : b ≤ suppMax e (Y (a.length - 1)) (Y.ne_zero (a.length - 1)) := by
          rcases hj_le.eq_or_lt with rfl | hjt
          · exact le_suppMax e _ hb
          · exact (Y.lt_of_lt hjt hb (suppMax_mem e (Y.ne_zero (a.length - 1)))).le
        have hmax_mem :
            suppMax e (Y (a.length - 1)) (Y.ne_zero (a.length - 1)) ∈ a.toList.getLast h := by
          rw [← hlast_eq]
          exact suppMax_mem e (Y.ne_zero (a.length - 1))
        have hlt' := hb_lt _ hmax_mem b (hj_eq ▸ hb)
        omega
      omega
  have htake_a : Y.suppSeq.take a.length = a := PaperLib.Order.FinBlockPrefix.isPrefixOf_iff.mp ha
  have hY_in := Set.mem_iInter.mp hYℬ.2 j (Y j) (hYX₀ (Y.apply_mem_span j)) rfl a.length hkj
  rw [htake_a] at hY_in
  exact hj_eq ▸ hY_in

/-- **Max-Support Diagonalization Corollary**: for any `(p^+)`-block filter `ℱ` and sequence
`(Xseq n)` in `ℱ`, there exists `Y : BlockSeq e` with `Y.span ∈ ℱ` such that
`Y.tailAfter (suppMax e (Y n) (Y.ne_zero n)) ≤ Xseq (suppMax ...)` for all `n`. -/
theorem IsPPlusBlockFilter.exists_tailAfter_max_supp_diag {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPPlusBlockFilter e ℱ) (Xseq : ℕ → BlockSeq e)
    (hXseq : ∀ n : ℕ, (Xseq n).span ∈ ℱ) :
    ∃ Y : BlockSeq e, Y.span ∈ ℱ ∧
      ∀ n : ℕ,
        Y.tailAfter (suppMax e (Y n) (Y.ne_zero n)) ≤
          Xseq (suppMax e (Y n) (Y.ne_zero n)) := by
  let maxEnd : PaperLib.Order.FinBlockPrefix → ℕ := fun a ↦
    if h : a.toList = [] then 0
    else (a.toList.getLast h).max' (a.isFinBlockList.1 _ (List.getLast_mem h))
  obtain ⟨Y, hYF, hdiag⟩ :=
    hℱ.exists_tailAfterFinPrefix_diag (fun a ↦ Xseq (maxEnd a)) fun a ↦ hXseq (maxEnd a)
  refine ⟨Y, hYF, fun n ↦ ?_⟩
  let a : PaperLib.Order.FinBlockPrefix := Y.suppSeq.take (n + 1)
  have ha_pre : a.IsPrefixOf Y.suppSeq :=
    PaperLib.Order.FinBlockPrefix.take_isPrefixOf Y.suppSeq (n + 1)
  have ha_len : a.length = n + 1 := PaperLib.Order.FinBlockSeq.length_take Y.suppSeq (n + 1)
  have ha_ne : a.toList ≠ [] :=
    List.ne_nil_of_length_pos (by rw [← PaperLib.Order.FinBlockPrefix.length_def, ha_len]; omega)
  have hlast : a.toList.getLast ha_ne = supp e (Y n) := by
    have hi : n < a.length := by rw [ha_len]; exact Nat.lt_succ_self n
    have hlen_pos : 0 < a.toList.length := List.length_pos_iff.mpr ha_ne
    have hidx : a.toList.length - 1 = n := by
      rw [← PaperLib.Order.FinBlockPrefix.length_def, ha_len, Nat.add_sub_cancel]
    have h1 : some (a.toList.getLast ha_ne) = a.toList[n]? := by
      rw [List.getLast_eq_getElem ha_ne,
        ← List.getElem?_eq_getElem (Nat.sub_lt hlen_pos Nat.zero_lt_one), hidx]
    have h2 : a.toList[n]? = some (a[n]'hi) := by
      rw [PaperLib.Order.FinBlockPrefix.getElem_eq_getElem_toList a n hi]
      exact List.getElem?_eq_getElem _
    have h3 : a.toList.getLast ha_ne = a[n]'hi := Option.some.inj (h1.trans h2)
    rw [h3]
    exact PaperLib.Order.FinBlockSeq.getElem_take Y.suppSeq (n + 1) n hi
  have hmax : (a.toList.getLast ha_ne).max' (a.isFinBlockList.1 _ (List.getLast_mem ha_ne)) =
      suppMax e (Y n) (Y.ne_zero n) := by
    simp only [hlast, suppMax_def]
  have hle := hdiag a ha_pre
  have htail_eq : Y.tailAfterFinPrefix a = Y.tailAfter (suppMax e (Y n) (Y.ne_zero n)) := by
    rw [BlockSeq.tailAfterFinPrefix_def, dite_eq_right ha_ne, hmax]
  have hmaxEnd_eq : maxEnd a = suppMax e (Y n) (Y.ne_zero n) := by
    dsimp only [maxEnd]; rw [dite_eq_right ha_ne, hmax]
  rwa [htail_eq, hmaxEnd_eq] at hle

/-- **Spreadness of `(p^+)`-block filters**: every `(p^+)`-block filter on `E` is spread
(`Filter.IsSpreadBlockFilter`). -/
theorem IsPPlusBlockFilter.isSpreadBlockFilter {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPPlusBlockFilter e ℱ) : IsSpreadBlockFilter e ℱ := by
  refine ⟨hℱ.isBlockFilter, fun I hI ↦ ?_⟩
  let B : PaperLib.Order.FinBlockSeq := ⟨I, hI.1⟩
  have hex : ∀ k : ℕ, ∃ m : ℕ, k ≤ B.maxAt m := fun k ↦
    ⟨k, k.le_trans (B.le_minAt k) (B.minAt_le_maxAt k)⟩
  let mIdx : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  let Xseq : ℕ → BlockSeq e := fun k ↦ (BlockSeq.basisSeq e).tailAfter (B.maxAt (mIdx k + 1))
  obtain ⟨Y₀, hY₀F, hdiag⟩ := hℱ.exists_tailAfter_max_supp_diag Xseq fun k ↦
    hℱ.isBlockFilter.isCoordBlockFilter.tailAfter_basisSeq_span_mem (B.maxAt (mIdx k + 1))
  let Y : BlockSeq e := Y₀.tailAfter (B.maxAt 0)
  refine ⟨Y, hℱ.isBlockFilter.tailAfter_span_mem hY₀F (B.maxAt 0), fun n ↦ ?_⟩
  let j : ℕ := Y₀.tailAfterIndex (B.maxAt 0) + n
  have hYn : Y n = Y₀ j := rfl
  have hYsucc : Y (n + 1) = Y₀ (j + 1) := rfl
  let k : ℕ := suppMax e (Y₀ j) (Y₀.ne_zero j)
  have hk_gt0 : B.maxAt 0 < k :=
    Y₀.lt_supp_tailAfter (B.maxAt 0) n k (hYn ▸ suppMax_mem e (Y₀.ne_zero j))
  have hk_le : k ≤ B.maxAt (mIdx k) := Nat.find_spec (hex k)
  refine ⟨fun a ha b hb ↦ ?_, mIdx k + 1, fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · have ha_le : a ≤ B.maxAt 0 := B.le_maxAt (by simpa [B] using ha)
    exact lt_of_le_of_lt ha_le (Y₀.lt_supp_tailAfter (B.maxAt 0) n b hb)
  · have ha_le : a ≤ k := le_suppMax e (Y₀.ne_zero j) (hYn ▸ ha)
    have hb_ge : B.minAt (mIdx k + 1) ≤ b := B.minAt_le (by simpa [B] using hb)
    exact (ha_le.trans hk_le).trans_lt
      ((B.maxAt_lt_minAt (Nat.lt_succ_self (mIdx k))).trans_le hb_ge)
  · have ha_le : a ≤ B.maxAt (mIdx k + 1) := B.le_maxAt (by simpa [B] using ha)
    have hgt_k : ∀ c ∈ supp e (Y₀ (j + 1)), k < c := fun c hc ↦
      Y₀.lt_of_lt (Nat.lt_succ_self j) (suppMax_mem e (Y₀.ne_zero j)) hc
    have hY_tail : Y₀ (j + 1) ∈ (Y₀.tailAfter k).span :=
      (Y₀.mem_span_tailAfter_iff k).mpr ⟨Y₀.apply_mem_span (j + 1), hgt_k⟩
    have hX_span : Y₀ (j + 1) ∈ (Xseq k).span := hdiag j hY_tail
    have hb_gt :=
      (((BlockSeq.basisSeq e).mem_span_tailAfter_iff (B.maxAt (mIdx k + 1))).mp hX_span).2 b
        (hYsucc ▸ hb)
    exact lt_of_le_of_lt ha_le hb_gt

/-- **Finite-Field Strong `(p^+)` Theorem**: when `F` is a finite field (`[Finite F]`), every
`(p^+)`-block filter on `E` is a strong `(p)`-block filter. -/
theorem IsPPlusBlockFilter.isStrongPBlockFilter [Finite F] {e : Module.Basis ℕ F E}
    {ℱ : Filter E} (hℱ : IsPPlusBlockFilter e ℱ) : IsStrongPBlockFilter e ℱ := by
  classical
  refine ⟨hℱ.isBlockFilter, fun Xfam hXfam ↦ ?_⟩
  have hfib_fin :
      ∀ a : PaperLib.Order.FinBlockPrefix, {x : BlockPrefix e | x.suppPrefix = a}.Finite :=
    fun a ↦ by
      let P : Type _ := {x : BlockPrefix e // x.suppPrefix = a}
      let Q : Type _ := ∀ i : Fin a.length, (↥(a[i.1]) → F)
      let φ : P → Q := fun x i k ↦
        e.repr (x.1.toList[i.1]'(by
          rw [← BlockPrefix.length_def, ← x.1.suppPrefix_length, x.2]; exact i.isLt)) k.1
      have hinj : Function.Injective φ := fun x y hxy ↦ by
        apply Subtype.ext
        apply BlockPrefix.ext
        have hxlen : x.1.toList.length = a.length := by
          rw [← BlockPrefix.length_def, ← x.1.suppPrefix_length, x.2]
        have hylen : y.1.toList.length = a.length := by
          rw [← BlockPrefix.length_def, ← y.1.suppPrefix_length, y.2]
        refine List.ext_getElem (hxlen.trans hylen.symm) fun i hi₁ hi₂ ↦ ?_
        have hia : i < a.length := hxlen ▸ hi₁
        refine e.repr.injective (Finsupp.ext fun k ↦ ?_)
        by_cases hk : k ∈ a[i]
        · exact congrFun (congrFun hxy ⟨i, hia⟩) ⟨k, hk⟩
        · have hx0 : e.repr (x.1.toList[i]) k = 0 := by
            by_contra hne
            have hk_supp : k ∈ supp e (x.1.toList[i]) := mem_supp_iff.mpr hne
            have hk_a : k ∈ a[i] := by
              have hget := congrArg (fun p : PaperLib.Order.FinBlockPrefix ↦ p.toList[i]?) x.2
              rw [BlockPrefix.toList_suppPrefix, List.getElem?_map,
                List.getElem?_eq_getElem hi₁,
                List.getElem?_eq_getElem (show i < a.toList.length from hia),
                Option.map_some, Option.some.injEq] at hget
              exact (hget.trans
                (PaperLib.Order.FinBlockPrefix.getElem_eq_getElem_toList a i hia).symm) ▸
                hk_supp
            exact hk hk_a
          have hy0 : e.repr (y.1.toList[i]) k = 0 := by
            by_contra hne
            have hk_supp : k ∈ supp e (y.1.toList[i]) := mem_supp_iff.mpr hne
            have hk_a : k ∈ a[i] := by
              have hget := congrArg (fun p : PaperLib.Order.FinBlockPrefix ↦ p.toList[i]?) y.2
              rw [BlockPrefix.toList_suppPrefix, List.getElem?_map,
                List.getElem?_eq_getElem hi₂,
                List.getElem?_eq_getElem (show i < a.toList.length from hia),
                Option.map_some, Option.some.injEq] at hget
              exact (hget.trans
                (PaperLib.Order.FinBlockPrefix.getElem_eq_getElem_toList a i hia).symm) ▸
                hk_supp
            exact hk hk_a
          exact hx0.trans hy0.symm
      have : Finite Q := inferInstance
      exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)
  have hXfam' : ∀ a : PaperLib.Order.FinBlockPrefix, ∃ Z : BlockSeq e,
      Z.span ∈ ℱ ∧ ∀ x ∈ (hfib_fin a).toFinset, Z ≤ Xfam x := fun a ↦ by
    obtain ⟨X₀, hX₀F, _⟩ := hℱ.isBlockFilter.exists_span_mem_subset (Filter.univ_mem (f := ℱ))
    obtain ⟨Z, _, hZF, hZle⟩ := isBlockFilter_exists_le_finset_inter hℱ.isBlockFilter
      (hfib_fin a).toFinset Xfam (fun x _ ↦ hXfam x) X₀ hX₀F
    exact ⟨Z, hZF, hZle⟩
  let X' : PaperLib.Order.FinBlockPrefix → BlockSeq e := fun a ↦ (hXfam' a).choose
  obtain ⟨Y, hYF, hYdiag⟩ := hℱ.exists_tailAfterFinPrefix_diag X' fun a ↦ (hXfam' a).choose_spec.1
  refine ⟨Y, hYF, fun x hx ↦ ?_⟩
  rw [Y.tailAfterPrefix_eq_tailAfterFinPrefix x]
  have hx_supp : x.suppPrefix.IsPrefixOf Y.suppSeq := hx.suppPrefix
  have h1 : Y.tailAfterFinPrefix x.suppPrefix ≤ X' x.suppPrefix := hYdiag x.suppPrefix hx_supp
  have h2 : X' x.suppPrefix ≤ Xfam x :=
    (hXfam' x.suppPrefix).choose_spec.2 x ((hfib_fin x.suppPrefix).mem_toFinset.mpr rfl)
  exact h1.trans h2

/-- When `[Finite F]`, every `(p^+)`-block filter on `E` is a strong `(p^+)`-block filter. -/
theorem IsPPlusBlockFilter.isStrongPPlusBlockFilter [Finite F] {e : Module.Basis ℕ F E}
    {ℱ : Filter E} (hℱ : IsPPlusBlockFilter e ℱ) : IsStrongPPlusBlockFilter e ℱ :=
  ⟨hℱ.isFullBlockFilter, hℱ.isStrongPBlockFilter⟩

end PPlusDiagonalization

end Filter

/-! ### 3. Concrete witnesses on `ℕ →₀ ℚ` and `ℕ →₀ ZMod 3` -/

namespace LinearAlgebra

section Witnesses

/-- Support-prefix tail witness on `ℕ →₀ ℚ`: `tailAfterFinPrefix` coincides with `tailAfterPrefix`
and drops the initial basis vectors covered by `{0, 2}`. -/
theorem tailAfterFinPrefix_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    let x : BlockPrefix e := BlockPrefix.singleton e (e 0 + e 2) fun h0 ↦ by
      have h := DFunLike.congr_fun h0 0
      simp [e, Finsupp.coe_basisSingleOne] at h
    (BlockSeq.basisSeq e).tailAfterPrefix x =
      (BlockSeq.basisSeq e).tailAfterFinPrefix x.suppPrefix ∧
    e 3 ∈ ((BlockSeq.basisSeq e).tailAfterFinPrefix x.suppPrefix).span ∧
    e 2 ∉ ((BlockSeq.basisSeq e).tailAfterFinPrefix x.suppPrefix).span := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let hne : e 0 + e 2 ≠ 0 := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 0
    simp [e, Finsupp.coe_basisSingleOne] at h
  let x : BlockPrefix e := BlockPrefix.singleton e (e 0 + e 2) hne
  refine ⟨(BlockSeq.basisSeq e).tailAfterPrefix_eq_tailAfterFinPrefix x, ?_, ?_⟩
  · rw [← (BlockSeq.basisSeq e).tailAfterPrefix_eq_tailAfterFinPrefix x,
      (BlockSeq.basisSeq e).mem_span_tailAfterPrefix_iff]
    refine ⟨(BlockSeq.basisSeq e).apply_mem_span 3, fun w hw a ha b hb ↦ ?_⟩
    rw [BlockPrefix.toList_singleton, List.mem_singleton] at hw
    subst hw
    have ha02 : a = 0 ∨ a = 2 := by
      rw [mem_supp_iff, map_add, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
        Finsupp.add_apply] at ha
      simp only [e, Finsupp.coe_basisSingleOne, Finsupp.single_apply] at ha
      by_cases h0 : 0 = a
      · exact Or.inl h0.symm
      · by_cases h2 : 2 = a
        · exact Or.inr h2.symm
        · exact False.elim (ha (by simp [h0, h2]))
    have hb3 : b = 3 := by
      rw [supp_basis, Finset.mem_singleton] at hb
      exact hb
    omega
  · intro hmem
    rw [← (BlockSeq.basisSeq e).tailAfterPrefix_eq_tailAfterFinPrefix x,
      (BlockSeq.basisSeq e).mem_span_tailAfterPrefix_iff] at hmem
    have h20 : (2 : ℕ) ∈ supp e (e 0 + e 2) := by
      rw [mem_supp_iff, map_add, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
        Finsupp.add_apply]
      simp [e, Finsupp.coe_basisSingleOne]
    have h22 : (2 : ℕ) ∈ supp e (e 2) := by simp
    have hlt := hmem.2 (e 0 + e 2) (by simp [x]) 2 h20 2 h22
    omega

/-- Negative witness: `Filter.tailBlockFilter e` is not spread (nor a block filter). -/
theorem not_isSpreadBlockFilter_tailBlockFilter {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (e : Module.Basis ℕ F E) :
    ¬ Filter.IsSpreadBlockFilter e (Filter.tailBlockFilter e) := fun h ↦
  Filter.not_isBlockFilter_tailBlockFilter e h.1

/-- Finite-field prefix-fiber witness on `ℕ →₀ ZMod 3`: over the singleton support `{0}`, all
vectors in `{v | supp e v = {0}}` correspond bijectively to nonzero scalars `(ZMod 3)ˣ`, and the
`BlockPrefix` fiber over `[⟨{0}⟩]` has finitely many elements (cardinally `2`). -/
theorem finite_blockPrefix_fiber_zmod3_witness :
    let e : Module.Basis ℕ (ZMod 3) (ℕ →₀ ZMod 3) := Finsupp.basisSingleOne
    let a : PaperLib.Order.FinBlockPrefix :=
      PaperLib.Order.FinBlockPrefix.singleton (PaperLib.Order.FinNat.singleton 0)
    ({x : BlockPrefix e | x.suppPrefix = a}).Finite ∧
      BlockPrefix.singleton e ((1 : ZMod 3) • e 0) (smul_ne_zero one_ne_zero (basis_ne_zero e 0)) ∈
        {x : BlockPrefix e | x.suppPrefix = a} ∧
      BlockPrefix.singleton e ((2 : ZMod 3) • e 0)
        (smul_ne_zero (by decide) (basis_ne_zero e 0)) ∈
        {x : BlockPrefix e | x.suppPrefix = a} := by
  let e : Module.Basis ℕ (ZMod 3) (ℕ →₀ ZMod 3) := Finsupp.basisSingleOne
  let a : PaperLib.Order.FinBlockPrefix :=
    PaperLib.Order.FinBlockPrefix.singleton (PaperLib.Order.FinNat.singleton 0)
  have hfin : ({x : BlockPrefix e | x.suppPrefix = a}).Finite := by
    let φ : {x : BlockPrefix e // x.suppPrefix = a} → (Fin 1 → ZMod 3) := fun x _ ↦
      e.repr (x.1.toList[0]'(by
        rw [← BlockPrefix.length_def, ← x.1.suppPrefix_length, x.2,
          PaperLib.Order.FinBlockPrefix.length_singleton]
        exact Nat.zero_lt_one)) 0
    have hinj : Function.Injective φ := fun x y hxy ↦ by
      apply Subtype.ext; apply BlockPrefix.ext
      have hxlen : x.1.toList.length = 1 := by
        rw [← BlockPrefix.length_def, ← x.1.suppPrefix_length, x.2,
          PaperLib.Order.FinBlockPrefix.length_singleton]
      have hylen : y.1.toList.length = 1 := by
        rw [← BlockPrefix.length_def, ← y.1.suppPrefix_length, y.2,
          PaperLib.Order.FinBlockPrefix.length_singleton]
      refine List.ext_getElem (hxlen.trans hylen.symm) fun i hi₁ _ ↦ ?_
      have hi0 : i = 0 := by omega
      subst hi0
      refine e.repr.injective (Finsupp.ext fun k ↦ ?_)
      by_cases hk : k = 0
      · subst hk; exact congrFun hxy 0
      · have hxsupp : supp e (x.1.toList[0]) = {0} := by
          have hget := congrArg (fun p : PaperLib.Order.FinBlockPrefix ↦ p.toList[0]?) x.2
          rw [BlockPrefix.toList_suppPrefix, List.getElem?_map, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem (show 0 < a.toList.length by simp [a]),
            Option.map_some, Option.some.injEq] at hget
          exact hget.trans (by simp [a])
        have hysupp : supp e (y.1.toList[0]) = {0} := by
          have hget := congrArg (fun p : PaperLib.Order.FinBlockPrefix ↦ p.toList[0]?) y.2
          rw [BlockPrefix.toList_suppPrefix, List.getElem?_map,
            List.getElem?_eq_getElem (show 0 < y.1.toList.length by omega),
            List.getElem?_eq_getElem (show 0 < a.toList.length by simp [a]),
            Option.map_some, Option.some.injEq] at hget
          exact hget.trans (by simp [a])
        have hx0 : e.repr (x.1.toList[0]) k = 0 := by
          by_contra hne; exact hk (Finset.mem_singleton.mp (hxsupp ▸ mem_supp_iff.mpr hne))
        have hy0 : e.repr (y.1.toList[0]) k = 0 := by
          by_contra hne; exact hk (Finset.mem_singleton.mp (hysupp ▸ mem_supp_iff.mpr hne))
        exact hx0.trans hy0.symm
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)
  refine ⟨hfin, ?_, ?_⟩
  · apply PaperLib.Order.FinBlockPrefix.ext
    rw [BlockPrefix.toList_suppPrefix, BlockPrefix.toList_singleton, List.map_singleton,
      supp_smul e one_ne_zero, supp_basis]
    rfl
  · apply PaperLib.Order.FinBlockPrefix.ext
    rw [BlockPrefix.toList_suppPrefix, BlockPrefix.toList_singleton, List.map_singleton,
      supp_smul e (by decide), supp_basis]
    rfl

end Witnesses

end LinearAlgebra
