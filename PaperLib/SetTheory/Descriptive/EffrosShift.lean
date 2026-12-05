module

public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import PaperLib.SetTheory.Descriptive.QuasiPolishBorel

import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Effros Borel Space on `[\omega]^\infty`, Pruned Trees, and Shift-Invariant Closed Subsets

This module develops the Effros Borel space $\mathcal{F}([\omega]^\infty)$ on
`Descriptive.InfSubNat`, its representation by pruned trees on finite subsets of $\mathbb{N}$, and
the closed Polish subspace $\mathcal{T}$ of shift-invariant closed subsets (Kechris 12.C, 13.4):
initial-segment trees $T_F$ (`Descriptive.infSubTreeOfSet`), tree bodies $[T]$
(`Descriptive.bodyOfInfSubTree`), pruned trees (`Descriptive.IsPrunedInfSubTree`), the canonical
order isomorphism `Descriptive.effrosOrderIsoPrunedTree` with
`TopologicalSpace.LowerPowerspace InfSubNat`, Borel $\sigma$-algebra generation and identification,
membership incidence closedness, and the shift-invariant Polish subspace $\mathcal{T}$
(`Descriptive.IsShiftInvariantInfSubTree`, `Descriptive.IsShiftInvariantEffros`,
`Descriptive.effrosShiftOrderIsoPrunedTree`) with `[Nontrivial]` and separation witnesses.

## Main declarations

- `Descriptive.infSubTreeOfSet`, `Descriptive.bodyOfInfSubTree`, `Descriptive.IsPrunedInfSubTree`,
  `Descriptive.exists_mem_bodyOfInfSubTree_of_tree_eq_true`,
  `Descriptive.isPrunedInfSubTree_infSubTreeOfSet`,
  `Descriptive.bodyOfInfSubTree_infSubTreeOfSet_eq_closure`,
  `IsClosed.bodyOfInfSubTree_infSubTreeOfSet`,
  `Descriptive.IsPrunedInfSubTree.infSubTreeOfSet_bodyOfInfSubTree`,
  `Descriptive.isGδ_setOf_isPrunedInfSubTree`, `Descriptive.instPolishSpacePrunedInfSubTree`.
- `Descriptive.effrosOrderIsoPrunedTree`,
  `Descriptive.borel_lowerPowerspace_infSubNat_eq_generateFrom_diamond_cylinder`,
  `Descriptive.borel_prunedInfSubTree_eq_generateFrom_eval_true`,
  `Descriptive.borel_lowerPowerspace_infSubNat_eq_comap_effrosOrderIsoPrunedTree`,
  `Descriptive.standardBorelSpace_borel_lowerPowerspace_infSubNat`,
  `Descriptive.isClosed_setOf_mem_bodyOfInfSubTree`,
  `Descriptive.isOpen_setOf_notMem_bodyOfInfSubTree`.
- `Descriptive.IsShiftInvariantInfSubTree`,
  `Descriptive.isShiftInvariantInfSubTree_iff_forall_nonempty_min`,
  `Descriptive.isShiftInvariant_bodyOfInfSubTree_iff`,
  `Descriptive.isShiftInvariant_iff_isShiftInvariantInfSubTree_infSubTreeOfSet`,
  `Descriptive.isClosed_setOf_isShiftInvariantInfSubTree`,
  `Descriptive.isGδ_setOf_pruned_and_shiftInvariant`,
  `Descriptive.instPolishSpaceShiftInvariantInfSubTree`,
  `Descriptive.borel_shiftInvariantInfSubTree_eq_generateFrom_cylinder`,
  `Descriptive.isClosed_setOf_mem_bodyOfInfSubTree_shift`,
  `Descriptive.isOpen_setOf_notMem_bodyOfInfSubTree_shift`,
  `Descriptive.IsShiftInvariantEffros`, `Descriptive.effrosShiftOrderIsoPrunedTree`,
  `Descriptive.measurableSet_setOf_isShiftInvariantEffros`, `Descriptive.prunedTreeEmpty`,
  `Descriptive.prunedTreeUniv`, `Descriptive.nonPrunedRootTree`, `Descriptive.singletonUnivTree`.
-/

@[expose] public section

open Set Filter TopologicalSpace Topology

namespace Descriptive

-- ### Initial-segment trees and pruned trees on `InfSubNat`

section PrunedInfSubTree

private lemma bool_le_iff_imp {a b : Bool} : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private lemma isClopen_eval_bool (s : Finset ℕ) (b : Bool) :
    IsClopen {T : Finset ℕ → Bool | T s = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage
    (continuous_apply (A := fun _ : Finset ℕ ↦ Bool) s)

private lemma isClopen_imp_eval_bool (s t : Finset ℕ) :
    IsClopen {T : Finset ℕ → Bool | T t = true → T s = true} := by
  have hEq : {T : Finset ℕ → Bool | T t = true → T s = true} =
      {T : Finset ℕ → Bool | T t = false} ∪ {T : Finset ℕ → Bool | T s = true} := by
    ext T; simp only [mem_ofPred_eq, mem_union]; cases T t <;> simp
  exact hEq ▸ (isClopen_eval_bool t false).union (isClopen_eval_bool s true)

/-- The initial-segment tree `T_F : Finset ℕ → Bool` of a subset `F : Set InfSubNat`, taking
value `true` on `s` iff some `X ∈ F` has `s` as an initial segment. -/
noncomputable def infSubTreeOfSet (F : Set InfSubNat) : Finset ℕ → Bool := by
  classical exact fun s ↦ decide (∃ X ∈ F, IsNatInitialSegment s (X : Set ℕ))

lemma infSubTreeOfSet_def (F : Set InfSubNat) :
    infSubTreeOfSet F =
      (by classical exact fun s ↦ decide (∃ X ∈ F, IsNatInitialSegment s (X : Set ℕ))) := rfl

@[simp, grind =]
lemma infSubTreeOfSet_eq_true_iff {F : Set InfSubNat} {s : Finset ℕ} :
    infSubTreeOfSet F s = true ↔ ∃ X ∈ F, IsNatInitialSegment s (X : Set ℕ) := by
  classical simp [infSubTreeOfSet]

@[simp, grind =]
lemma infSubTreeOfSet_eq_false_iff {F : Set InfSubNat} {s : Finset ℕ} :
    infSubTreeOfSet F s = false ↔ ∀ X ∈ F, ¬ IsNatInitialSegment s (X : Set ℕ) := by
  classical simp [infSubTreeOfSet]

lemma infSubTreeOfSet_eq_true_iff_inter_nonempty {F : Set InfSubNat} {s : Finset ℕ} :
    infSubTreeOfSet F s = true ↔ (F ∩ infSubCylinder s).Nonempty := by
  rw [infSubTreeOfSet_eq_true_iff]
  simp only [Set.Nonempty, mem_inter_iff, mem_infSubCylinder_iff]

lemma infSubTreeOfSet_mono {F G : Set InfSubNat} (h : F ⊆ G) :
    infSubTreeOfSet F ≤ infSubTreeOfSet G := fun _ ↦
  bool_le_iff_imp.mpr fun hs ↦
    let ⟨X, hXF, hXs⟩ := infSubTreeOfSet_eq_true_iff.mp hs
    infSubTreeOfSet_eq_true_iff.mpr ⟨X, h hXF, hXs⟩

/-- The body `[T] : Set InfSubNat` of `T : Finset ℕ → Bool`, consisting of all `X : InfSubNat`
whose finite initial prefixes `X.initialFinset m` belong to `T` for all `m : ℕ`. -/
noncomputable def bodyOfInfSubTree (T : Finset ℕ → Bool) : Set InfSubNat :=
  {X : InfSubNat | ∀ m : ℕ, T (X.initialFinset m) = true}

lemma bodyOfInfSubTree_def (T : Finset ℕ → Bool) :
    bodyOfInfSubTree T = {X : InfSubNat | ∀ m : ℕ, T (X.initialFinset m) = true} := rfl

@[simp, grind =]
lemma mem_bodyOfInfSubTree_iff {T : Finset ℕ → Bool} {X : InfSubNat} :
    X ∈ bodyOfInfSubTree T ↔ ∀ m : ℕ, T (X.initialFinset m) = true := Iff.rfl

lemma mem_bodyOfInfSubTree_iff_forall_initialSegment {T : Finset ℕ → Bool} {X : InfSubNat} :
    X ∈ bodyOfInfSubTree T ↔ ∀ s : Finset ℕ, IsNatInitialSegment s (X : Set ℕ) → T s = true := by
  refine ⟨fun hX s hs ↦ ?_, fun hX m ↦ hX _ (X.isNatInitialSegment_initialFinset m)⟩
  have hcoe : (s : Set ℕ) = (X.initialFinset s.card : Set ℕ) :=
    (isNatInitialSegment_coe_iff_eq_image_enum_Iio.mp hs).trans (X.coe_initialFinset s.card).symm
  rw [Finset.coe_injective hcoe]
  exact hX s.card

lemma mem_bodyOfInfSubTree_iff_forall_cylinder {T : Finset ℕ → Bool} {X : InfSubNat} :
    X ∈ bodyOfInfSubTree T ↔ ∀ s : Finset ℕ, X ∈ infSubCylinder s → T s = true := by
  rw [mem_bodyOfInfSubTree_iff_forall_initialSegment]
  simp only [mem_infSubCylinder_iff]

lemma bodyOfInfSubTree_mono {T₁ T₂ : Finset ℕ → Bool} (h : T₁ ≤ T₂) :
    bodyOfInfSubTree T₁ ⊆ bodyOfInfSubTree T₂ := fun _ hX m ↦ bool_le_iff_imp.mp (h _) (hX m)

/-- For every `T : Finset ℕ → Bool`, `bodyOfInfSubTree T` is closed in `InfSubNat`. -/
theorem isClosed_bodyOfInfSubTree (T : Finset ℕ → Bool) : IsClosed (bodyOfInfSubTree T) := by
  have hEq : bodyOfInfSubTree T = ⋂ s : Finset ℕ, ⋂ (_ : T s = false), (infSubCylinder s)ᶜ := by
    ext X
    simp only [mem_bodyOfInfSubTree_iff_forall_cylinder, mem_iInter, mem_compl_iff]
    refine ⟨fun h s hsf hXs ↦ Bool.noConfusion (hsf ▸ h s hXs), fun h s hXs ↦ ?_⟩
    cases hTs : T s
    · exact False.elim (h s hTs hXs)
    · rfl
  rw [hEq]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ (isClopen_infSubCylinder s).compl.isClosed

/-- A tree indicator `T : Finset ℕ → Bool` is a **pruned initial-segment tree** on `InfSubNat` if
it is downward-closed under `IsNatInitialSegment` and every `s` with `T s = true` strictly extends
to some initial-segment superset `t` with `s.card < t.card` and `T t = true`. -/
def IsPrunedInfSubTree (T : Finset ℕ → Bool) : Prop :=
  (∀ ⦃s t : Finset ℕ⦄, IsNatInitialSegment s ↑t → T t = true → T s = true) ∧
    (∀ s : Finset ℕ, T s = true →
      ∃ t : Finset ℕ, IsNatInitialSegment s ↑t ∧ s.card < t.card ∧ T t = true)

lemma isPrunedInfSubTree_def (T : Finset ℕ → Bool) :
    IsPrunedInfSubTree T =
      ((∀ ⦃s t : Finset ℕ⦄, IsNatInitialSegment s ↑t → T t = true → T s = true) ∧
        (∀ s : Finset ℕ, T s = true →
          ∃ t : Finset ℕ, IsNatInitialSegment s ↑t ∧ s.card < t.card ∧ T t = true)) := rfl

@[simp, grind =]
lemma isPrunedInfSubTree_iff {T : Finset ℕ → Bool} :
    IsPrunedInfSubTree T ↔
      (∀ ⦃s t : Finset ℕ⦄, IsNatInitialSegment s ↑t → T t = true → T s = true) ∧
        (∀ s : Finset ℕ, T s = true →
          ∃ t : Finset ℕ, IsNatInitialSegment s ↑t ∧ s.card < t.card ∧ T t = true) := Iff.rfl

private lemma isNatInitialSegment_initialFinset_of_le_card {u : Finset ℕ} {X : InfSubNat}
    (huX : IsNatInitialSegment u ↑X) {r : ℕ} (hru : r ≤ u.card) :
    IsNatInitialSegment (X.initialFinset r) ↑u := by
  have hu_img : (u : Set ℕ) = X.enum '' Set.Iio u.card :=
    isNatInitialSegment_coe_iff_eq_image_enum_Iio.mp huX
  rcases hru.eq_or_lt with rfl | hlt
  · exact Or.inl ((X.coe_initialFinset u.card).trans hu_img.symm)
  · refine Or.inr ⟨X.enum r, hu_img ▸ ⟨r, hlt, rfl⟩, Set.ext fun n ↦ ?_⟩
    simp only [Finset.mem_coe, InfSubNat.mem_initialFinset, mem_ofPred_eq]
    refine ⟨fun ⟨hnX, hnr⟩ ↦ ⟨?_, hnr⟩, fun ⟨hnu, hnr⟩ ↦ ⟨huX.subset hnu, hnr⟩⟩
    obtain ⟨i, rfl⟩ := X.mem_iff_exists_enum_eq.mp hnX
    rw [← Finset.mem_coe, hu_img]
    exact ⟨i, (X.enum_lt_enum.mp hnr).trans hlt, rfl⟩

/-- Dependent-Choice branch existence: if `T` is a pruned initial-segment tree and `T s = true`,
then `s` extends to an infinite branch `X ∈ bodyOfInfSubTree T`. -/
theorem exists_mem_bodyOfInfSubTree_of_tree_eq_true {T : Finset ℕ → Bool}
    (hT : IsPrunedInfSubTree T) {s : Finset ℕ} (hs : T s = true) :
    ∃ X ∈ bodyOfInfSubTree T, IsNatInitialSegment s (X : Set ℕ) := by
  let seq : ℕ → {u : Finset ℕ // T u = true} := Nat.rec ⟨s, hs⟩ fun _ prev ↦
    ⟨(hT.2 prev.1 prev.2).choose, (hT.2 prev.1 prev.2).choose_spec.2.2⟩
  have hstep (n : ℕ) :
      IsNatInitialSegment (seq n).1 ((seq (n + 1)).1 : Set ℕ) ∧
        (seq n).1.card < (seq (n + 1)).1.card :=
    ⟨(hT.2 (seq n).1 (seq n).2).choose_spec.1, (hT.2 (seq n).1 (seq n).2).choose_spec.2.1⟩
  have hseg {m n : ℕ} (hmn : m ≤ n) : IsNatInitialSegment (seq m).1 ((seq n).1 : Set ℕ) := by
    induction hmn with
    | refl => exact isNatInitialSegment_coe_self _
    | step _ ih => exact ih.trans (hstep _).1
  have hcard (n : ℕ) : n ≤ (seq n).1.card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hstep n).2)
  let Xset : Set ℕ := ⋃ n : ℕ, ((seq n).1 : Set ℕ)
  have hX_inf : Xset.Infinite := fun hfin ↦ by
    have hsub : (seq (hfin.toFinset.card + 1)).1 ⊆ hfin.toFinset := fun a ha ↦
      hfin.mem_toFinset.mpr (mem_iUnion.mpr ⟨hfin.toFinset.card + 1, ha⟩)
    have hle := (hcard (hfin.toFinset.card + 1)).trans (Finset.card_le_card hsub); omega
  let X : InfSubNat := ⟨Xset, hX_inf⟩
  have hseqX (m : ℕ) : IsNatInitialSegment (seq m).1 (X : Set ℕ) := by
    rcases (hstep m).1 with hEq | ⟨k, hk_mem, hk_eq⟩
    · exact False.elim ((hstep m).2.ne (congrArg Finset.card (Finset.coe_injective hEq)))
    · refine Or.inr ⟨k, mem_iUnion.mpr ⟨m + 1, hk_mem⟩, Set.ext fun a ↦ ?_⟩
      simp only [Finset.mem_coe, mem_ofPred_eq]
      refine ⟨fun ha ↦ ?_, fun ⟨haX, hak⟩ ↦ ?_⟩
      · rw [← Finset.mem_coe, hk_eq] at ha; exact ⟨mem_iUnion.mpr ⟨m + 1, ha.1⟩, ha.2⟩
      · obtain ⟨n, han⟩ := mem_iUnion.mp haX
        have haN : a ∈ (seq (max (m + 1) n)).1 := (hseg (le_max_right (m + 1) n)).subset han
        have ham1 : a ∈ (seq (m + 1)).1 :=
          (hseg (le_max_left (m + 1) n)).mem_of_lt hk_mem haN hak
        have ha' : a ∈ {b : ℕ | b ∈ ((seq (m + 1)).1 : Set ℕ) ∧ b < k} := ⟨ham1, hak⟩
        rwa [← hk_eq] at ha'
  refine ⟨X, fun r ↦ hT.1 (isNatInitialSegment_initialFinset_of_le_card (hseqX r) (hcard r))
    (seq r).2, hseqX 0⟩

/-- For any `F : Set InfSubNat`, `infSubTreeOfSet F` is a pruned initial-segment tree. -/
theorem isPrunedInfSubTree_infSubTreeOfSet (F : Set InfSubNat) :
    IsPrunedInfSubTree (infSubTreeOfSet F) := by
  refine ⟨fun s t hst ht ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨X, hXF, htX⟩ := infSubTreeOfSet_eq_true_iff.mp ht
    exact infSubTreeOfSet_eq_true_iff.mpr ⟨X, hXF, hst.trans htX⟩
  · obtain ⟨X, hXF, hsX⟩ := infSubTreeOfSet_eq_true_iff.mp hs
    have hs_eq : s = X.initialFinset s.card := Finset.coe_injective
      ((isNatInitialSegment_coe_iff_eq_image_enum_Iio.mp hsX).trans
        (X.coe_initialFinset s.card).symm)
    refine ⟨X.initialFinset (s.card + 1), ?_, ?_, ?_⟩
    · have hle : s.card ≤ (X.initialFinset (s.card + 1)).card := by
        rw [X.card_initialFinset]; exact Nat.le_succ s.card
      have hseg := isNatInitialSegment_initialFinset_of_le_card
        (X.isNatInitialSegment_initialFinset (s.card + 1)) hle
      rwa [← hs_eq] at hseg
    · rw [X.card_initialFinset]; exact Nat.lt_succ_self s.card
    · exact infSubTreeOfSet_eq_true_iff.mpr ⟨X, hXF, X.isNatInitialSegment_initialFinset _⟩

/-- For any `F : Set InfSubNat`, the body of `infSubTreeOfSet F` equals `closure F`. -/
theorem bodyOfInfSubTree_infSubTreeOfSet_eq_closure (F : Set InfSubNat) :
    bodyOfInfSubTree (infSubTreeOfSet F) = closure F := by
  refine Subset.antisymm (fun X hX ↦ mem_closure_iff.mpr fun U hU hXU ↦ ?_)
    (closure_minimal (fun X hXF m ↦ infSubTreeOfSet_eq_true_iff.mpr
      ⟨X, hXF, X.isNatInitialSegment_initialFinset m⟩) (isClosed_bodyOfInfSubTree _))
  obtain ⟨m, -, hm⟩ := hU.exists_initialFinset_infSubCylinder_subset hXU 0
  obtain ⟨Y, hYF, hYm⟩ := infSubTreeOfSet_eq_true_iff_inter_nonempty.mp (hX m)
  exact ⟨Y, hm hYm, hYF⟩

/-- If `F : Set InfSubNat` is closed, recovering the body of `infSubTreeOfSet F` returns `F`. -/
theorem _root_.IsClosed.bodyOfInfSubTree_infSubTreeOfSet {F : Set InfSubNat} (hF : IsClosed F) :
    bodyOfInfSubTree (infSubTreeOfSet F) = F := by
  rw [bodyOfInfSubTree_infSubTreeOfSet_eq_closure, hF.closure_eq]

/-- If `T : Finset ℕ → Bool` is a pruned initial-segment tree,
`infSubTreeOfSet (bodyOfInfSubTree T)` equals `T`. -/
theorem IsPrunedInfSubTree.infSubTreeOfSet_bodyOfInfSubTree {T : Finset ℕ → Bool}
    (hT : IsPrunedInfSubTree T) : infSubTreeOfSet (bodyOfInfSubTree T) = T := by
  ext s
  rw [Bool.eq_iff_iff, infSubTreeOfSet_eq_true_iff]
  refine ⟨fun ⟨X, hXT, hsX⟩ ↦ ?_, fun hs ↦ exists_mem_bodyOfInfSubTree_of_tree_eq_true hT hs⟩
  exact mem_bodyOfInfSubTree_iff_forall_initialSegment.mp hXT s hsX

/-- The set of pruned initial-segment trees is a $G_\delta$ subset of `Finset ℕ → Bool`. -/
theorem isGδ_setOf_isPrunedInfSubTree :
    IsGδ {T : Finset ℕ → Bool | IsPrunedInfSubTree T} := by
  have hEq : {T : Finset ℕ → Bool | IsPrunedInfSubTree T} =
      (⋂ p : {p : Finset ℕ × Finset ℕ // IsNatInitialSegment p.1 ↑p.2},
        {T : Finset ℕ → Bool | T p.1.2 = true → T p.1.1 = true}) ∩
      (⋂ s : Finset ℕ, {T : Finset ℕ → Bool | T s = false} ∪
        ⋃ t : {t : Finset ℕ // IsNatInitialSegment s ↑t ∧ s.card < t.card},
          {T : Finset ℕ → Bool | T t.1 = true}) := by
    ext T
    simp only [mem_ofPred_eq, isPrunedInfSubTree_iff, mem_inter_iff, mem_iInter, Subtype.forall,
      Prod.forall, mem_union, mem_iUnion, Subtype.exists]
    refine and_congr Iff.rfl (forall_congr' fun s ↦ ?_)
    cases hTs : T s
    · simp only [Bool.false_eq_true, false_implies, true_or]
    · simp only [true_implies, Bool.true_eq_false, false_or, exists_prop, and_assoc]
  rw [hEq]
  refine (IsGδ.iInter fun (p : {p : Finset ℕ × Finset ℕ // IsNatInitialSegment p.1 ↑p.2}) ↦
      (isClopen_imp_eval_bool p.1.1 p.1.2).isOpen.isGδ).inter
    (IsGδ.iInter fun s ↦ ((isClopen_eval_bool s false).isOpen.union
      (isOpen_iUnion fun (t : {t : Finset ℕ // IsNatInitialSegment s ↑t ∧ s.card < t.card}) ↦
        (isClopen_eval_bool t.1 true).isOpen)).isGδ)

/-- Polish space structure on the subtype of pruned initial-segment trees on `InfSubNat`. -/
instance instPolishSpacePrunedInfSubTree :
    PolishSpace {T : Finset ℕ → Bool // IsPrunedInfSubTree T} :=
  isGδ_setOf_isPrunedInfSubTree.polishSpace

end PrunedInfSubTree

-- ### Canonical Effros Borel space bridge with `LowerPowerspace InfSubNat`

section EffrosPrunedTreeBridge

/-- Canonical order isomorphism between `TopologicalSpace.LowerPowerspace InfSubNat` and pruned
initial-segment trees `{T : Finset ℕ → Bool // IsPrunedInfSubTree T}`. -/
noncomputable def effrosOrderIsoPrunedTree :
    TopologicalSpace.LowerPowerspace InfSubNat ≃o
      {T : Finset ℕ → Bool // IsPrunedInfSubTree T} where
  toFun F := ⟨infSubTreeOfSet (F : Set InfSubNat), isPrunedInfSubTree_infSubTreeOfSet F⟩
  invFun T := ⟨⟨bodyOfInfSubTree T.1, isClosed_bodyOfInfSubTree T.1⟩⟩
  left_inv F := LowerPowerspace.ext (Closeds.ext F.isClosed.bodyOfInfSubTree_infSubTreeOfSet)
  right_inv T := Subtype.ext T.2.infSubTreeOfSet_bodyOfInfSubTree
  map_rel_iff' {F₁ F₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ infSubTreeOfSet_mono h⟩
    have hsub :
        bodyOfInfSubTree (infSubTreeOfSet (F₁ : Set InfSubNat)) ⊆
          bodyOfInfSubTree (infSubTreeOfSet (F₂ : Set InfSubNat)) :=
      bodyOfInfSubTree_mono h
    rw [F₁.isClosed.bodyOfInfSubTree_infSubTreeOfSet,
      F₂.isClosed.bodyOfInfSubTree_infSubTreeOfSet] at hsub
    exact hsub

lemma effrosOrderIsoPrunedTree_apply (F : TopologicalSpace.LowerPowerspace InfSubNat) :
    effrosOrderIsoPrunedTree F =
      ⟨infSubTreeOfSet (F : Set InfSubNat), isPrunedInfSubTree_infSubTreeOfSet F⟩ := rfl

@[simp, grind =]
lemma effrosOrderIsoPrunedTree_apply_val (F : TopologicalSpace.LowerPowerspace InfSubNat) :
    (effrosOrderIsoPrunedTree F).1 = infSubTreeOfSet (F : Set InfSubNat) := rfl

@[simp, grind =]
lemma coe_effrosOrderIsoPrunedTree_symm_apply
    (T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T}) :
    ((effrosOrderIsoPrunedTree.symm T : TopologicalSpace.LowerPowerspace InfSubNat) :
      Set InfSubNat) = bodyOfInfSubTree T.1 := rfl

@[grind =]
lemma effrosOrderIsoPrunedTree_apply_eq_true_iff
    (F : TopologicalSpace.LowerPowerspace InfSubNat) (s : Finset ℕ) :
    (effrosOrderIsoPrunedTree F).1 s = true ↔
      ((F : Set InfSubNat) ∩ infSubCylinder s).Nonempty := by
  rw [effrosOrderIsoPrunedTree_apply_val, infSubTreeOfSet_eq_true_iff_inter_nonempty]

@[simp, grind =]
lemma mem_effrosOrderIsoPrunedTree_symm_iff
    (T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T}) (X : InfSubNat) :
    X ∈ effrosOrderIsoPrunedTree.symm T ↔ ∀ m : ℕ, T.1 (X.initialFinset m) = true := Iff.rfl

/-- The Effros Borel $\sigma$-algebra `borel (TopologicalSpace.LowerPowerspace InfSubNat)` is
generated by basic diamonds `LowerPowerspace.diamond (infSubCylinder s)`. -/
theorem borel_lowerPowerspace_infSubNat_eq_generateFrom_diamond_cylinder :
    borel (TopologicalSpace.LowerPowerspace InfSubNat) =
      MeasurableSpace.generateFrom
        (Set.range (fun s : Finset ℕ ↦
          TopologicalSpace.LowerPowerspace.diamond (infSubCylinder s))) := by
  classical
  refine le_antisymm (MeasurableSpace.generateFrom_le fun W hW ↦ ?_)
    (MeasurableSpace.generateFrom_le ?_)
  · obtain ⟨V, hV, rfl⟩ :=
      (LowerPowerspace.isEmbedding_basisEval
        isTopologicalBasis_range_infSubCylinder).isInducing.isOpen_iff.mp hW
    let mGen : MeasurableSpace (TopologicalSpace.LowerPowerspace InfSubNat) :=
      MeasurableSpace.generateFrom
        (Set.range (fun s : Finset ℕ ↦ LowerPowerspace.diamond (infSubCylinder s)))
    let cyl (J : Finset (Finset ℕ)) : Set (TopologicalSpace.LowerPowerspace InfSubNat) :=
      ⋂ s ∈ J, LowerPowerspace.diamond (infSubCylinder s)
    have hcyl_meas (J : Finset (Finset ℕ)) : @MeasurableSet _ mGen (cyl J) :=
      @Finset.measurableSet_biInter _ _ mGen _ J fun s _ ↦
        @MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨s, rfl⟩
    have hUnion : LowerPowerspace.basisEval infSubCylinder ⁻¹' V =
        ⋃ J : {J : Finset (Finset ℕ) //
          cyl J ⊆ LowerPowerspace.basisEval infSubCylinder ⁻¹' V}, cyl J.1 := by
      refine Subset.antisymm (fun F hFV ↦ ?_) (iUnion_subset fun J ↦ J.2)
      obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV _ hFV
      let J : Finset (Finset ℕ) := I.filter (fun s ↦ LowerPowerspace.basisEval infSubCylinder F s)
      have hFJ : F ∈ cyl J := by
        simp only [cyl, mem_iInter, Finset.mem_filter, J]
        intro s hs
        exact LowerPowerspace.mem_diamond.mpr
          ((LowerPowerspace.basisEval_apply infSubCylinder F s).mp hs.2)
      have hJsub : cyl J ⊆ LowerPowerspace.basisEval infSubCylinder ⁻¹' V := by
        intro G hGJ
        refine hIu fun s hsI ↦ ?_
        by_cases hFs : LowerPowerspace.basisEval infSubCylinder F s
        · have hsJ : s ∈ J := Finset.mem_filter.mpr ⟨hsI, hFs⟩
          have hGs : LowerPowerspace.basisEval infSubCylinder G s :=
            (LowerPowerspace.basisEval_apply infSubCylinder G s).mpr
              (LowerPowerspace.mem_diamond.mp (mem_iInter₂.mp hGJ s hsJ))
          have heq : LowerPowerspace.basisEval infSubCylinder G s =
              LowerPowerspace.basisEval infSubCylinder F s := propext ⟨fun _ ↦ hFs, fun _ ↦ hGs⟩
          exact heq ▸ (hu s hsI).2
        · have hfalse : False ∈ u s := (eq_false hFs) ▸ (hu s hsI).2
          exact (IsUpperSet.isOpen_iff_isUpperSet.mp (hu s hsI).1) False.elim hfalse
      exact mem_iUnion.mpr ⟨⟨J, hJsub⟩, hFJ⟩
    rw [hUnion]
    exact @MeasurableSet.iUnion _ _ mGen _ _ fun J ↦ hcyl_meas J.1
  · rintro _ ⟨s, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (LowerPowerspace.isOpen_diamond (isOpen_infSubCylinder s))

private lemma borel_subtype_pi_bool_eq_generateFrom (P : (Finset ℕ → Bool) → Prop) :
    borel {T : Finset ℕ → Bool // P T} =
      MeasurableSpace.generateFrom
        (Set.range (fun s : Finset ℕ ↦ {T : {T : Finset ℕ → Bool // P T} | T.1 s = true})) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun W hW ↦ ?_)
    (MeasurableSpace.generateFrom_le ?_)
  · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    let mGen : MeasurableSpace {T : Finset ℕ → Bool // P T} :=
      MeasurableSpace.generateFrom
        (Set.range (fun s : Finset ℕ ↦ {T : {T : Finset ℕ → Bool // P T} | T.1 s = true}))
    let cyl (p : Finset (Finset ℕ) × Finset (Finset ℕ)) : Set {T : Finset ℕ → Bool // P T} :=
      {T | (∀ s ∈ p.1, T.1 s = true) ∧ (∀ s ∈ p.2, T.1 s = false)}
    have hcyl_meas (p : Finset (Finset ℕ) × Finset (Finset ℕ)) : @MeasurableSet _ mGen (cyl p) := by
      have hEq : cyl p =
          (⋂ s ∈ p.1, {T : {T : Finset ℕ → Bool // P T} | T.1 s = true}) ∩
          (⋂ s ∈ p.2, {T : {T : Finset ℕ → Bool // P T} | T.1 s = true}ᶜ) := by
        ext T
        simp only [cyl, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Bool.eq_false_iff,
          ne_eq]
      rw [hEq]
      refine @MeasurableSet.inter _ mGen _ _ ?_ ?_
      · exact @Finset.measurableSet_biInter _ _ mGen _ p.1 fun s _ ↦
          @MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨s, rfl⟩
      · exact @Finset.measurableSet_biInter _ _ mGen _ p.2 fun s _ ↦
          @MeasurableSet.compl _ _ mGen (@MeasurableSpace.measurableSet_generateFrom _ _ _ ⟨s, rfl⟩)
    have hUnion : Subtype.val ⁻¹' V =
        ⋃ p : {p : Finset (Finset ℕ) × Finset (Finset ℕ) // cyl p ⊆ Subtype.val ⁻¹' V},
          cyl p.1 := by
      refine Subset.antisymm (fun T hTV ↦ ?_) (iUnion_subset fun p ↦ p.2)
      obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV T.1 hTV
      let p : Finset (Finset ℕ) × Finset (Finset ℕ) :=
        (I.filter (fun s ↦ T.1 s = true), I.filter (fun s ↦ T.1 s = false))
      have hTp : T ∈ cyl p :=
        ⟨fun _ hs ↦ (Finset.mem_filter.mp hs).2, fun _ hs ↦ (Finset.mem_filter.mp hs).2⟩
      have hpsub : cyl p ⊆ Subtype.val ⁻¹' V := fun T' hT' ↦ hIu fun s hsI ↦ by
        cases hTs : T.1 s
        · have hs' : T'.1 s = false := hT'.2 s (Finset.mem_filter.mpr ⟨hsI, hTs⟩)
          exact (hs' ▸ hTs ▸ (hu s hsI).2)
        · have hs' : T'.1 s = true := hT'.1 s (Finset.mem_filter.mpr ⟨hsI, hTs⟩)
          exact (hs' ▸ hTs ▸ (hu s hsI).2)
      exact mem_iUnion.mpr ⟨⟨p, hpsub⟩, hTp⟩
    rw [hUnion]
    exact @MeasurableSet.iUnion _ _ mGen _ _ fun p ↦ hcyl_meas p.1
  · rintro _ ⟨s, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ((isClopen_eval_bool s true).isOpen.preimage continuous_subtype_val)

/-- The Borel $\sigma$-algebra on `{T : Finset ℕ → Bool // IsPrunedInfSubTree T}` is generated by
the coordinate evaluation sets `{T | T.1 s = true}`. -/
theorem borel_prunedInfSubTree_eq_generateFrom_eval_true :
    borel {T : Finset ℕ → Bool // IsPrunedInfSubTree T} =
      MeasurableSpace.generateFrom
        (Set.range (fun s : Finset ℕ ↦
          {T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T} | T.1 s = true})) :=
  borel_subtype_pi_bool_eq_generateFrom IsPrunedInfSubTree

/-- Under `effrosOrderIsoPrunedTree`, the Effros Borel $\sigma$-algebra on
`TopologicalSpace.LowerPowerspace InfSubNat` coincides with the pullback of the Borel
$\sigma$-algebra on `{T : Finset ℕ → Bool // IsPrunedInfSubTree T}`. -/
theorem borel_lowerPowerspace_infSubNat_eq_comap_effrosOrderIsoPrunedTree :
    borel (TopologicalSpace.LowerPowerspace InfSubNat) =
      MeasurableSpace.comap effrosOrderIsoPrunedTree
        (borel {T : Finset ℕ → Bool // IsPrunedInfSubTree T}) := by
  rw [borel_lowerPowerspace_infSubNat_eq_generateFrom_diamond_cylinder,
    borel_prunedInfSubTree_eq_generateFrom_eval_true, MeasurableSpace.comap_generateFrom]
  congr 1
  ext W
  simp only [mem_image, mem_range, exists_exists_eq_and]
  refine exists_congr fun s ↦ ?_
  have hpre : effrosOrderIsoPrunedTree ⁻¹'
      {T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T} | T.1 s = true} =
      LowerPowerspace.diamond (infSubCylinder s) := by
    ext F
    rw [mem_preimage, mem_ofPred_eq, effrosOrderIsoPrunedTree_apply_eq_true_iff,
      LowerPowerspace.mem_diamond]
  rw [hpre]

/-- Standard Borel structure of `(TopologicalSpace.LowerPowerspace InfSubNat, borel _)`. -/
theorem standardBorelSpace_borel_lowerPowerspace_infSubNat :
    @StandardBorelSpace (TopologicalSpace.LowerPowerspace InfSubNat)
      (borel (TopologicalSpace.LowerPowerspace InfSubNat)) := by
  let _ : MeasurableSpace (TopologicalSpace.LowerPowerspace InfSubNat) := borel _
  have hb : BorelSpace (TopologicalSpace.LowerPowerspace InfSubNat) := ⟨rfl⟩
  exact @IsQuasiPolishSpace.standardBorelSpace (TopologicalSpace.LowerPowerspace InfSubNat) _ _ _ hb

private lemma isOpen_setOf_notMem_bodyOfInfSubTree_ambient :
    IsOpen {p : (Finset ℕ → Bool) × InfSubNat | p.2 ∉ bodyOfInfSubTree p.1} := by
  have hEq : {p : (Finset ℕ → Bool) × InfSubNat | p.2 ∉ bodyOfInfSubTree p.1} =
      ⋃ s : Finset ℕ, {T : Finset ℕ → Bool | T s = false} ×ˢ infSubCylinder s := by
    ext ⟨T, X⟩
    simp only [mem_ofPred_eq, mem_bodyOfInfSubTree_iff_forall_cylinder, not_forall, mem_iUnion,
      mem_prod, Bool.not_eq_true]
    exact ⟨fun ⟨s, hs, hTs⟩ ↦ ⟨s, hTs, hs⟩, fun ⟨s, hTs, hs⟩ ↦ ⟨s, hs, hTs⟩⟩
  rw [hEq]
  exact isOpen_iUnion fun s ↦ (isClopen_eval_bool s false).isOpen.prod (isOpen_infSubCylinder s)

private lemma isClosed_setOf_mem_bodyOfInfSubTree_ambient :
    IsClosed {p : (Finset ℕ → Bool) × InfSubNat | p.2 ∈ bodyOfInfSubTree p.1} :=
  isOpen_compl_iff.mp isOpen_setOf_notMem_bodyOfInfSubTree_ambient

/-- The membership incidence relation `{(T, X) | X ∈ bodyOfInfSubTree T.1}` is closed in
`{T : Finset ℕ → Bool // IsPrunedInfSubTree T} × InfSubNat`. -/
theorem isClosed_setOf_mem_bodyOfInfSubTree :
    IsClosed {p : {T : Finset ℕ → Bool // IsPrunedInfSubTree T} × InfSubNat |
      p.2 ∈ bodyOfInfSubTree p.1.1} :=
  isClosed_setOf_mem_bodyOfInfSubTree_ambient.preimage
    (continuous_subtype_val.prodMap continuous_id)

/-- The non-membership relation `{(T, X) | X ∉ bodyOfInfSubTree T.1}` is open in
`{T : Finset ℕ → Bool // IsPrunedInfSubTree T} × InfSubNat`. -/
theorem isOpen_setOf_notMem_bodyOfInfSubTree :
    IsOpen {p : {T : Finset ℕ → Bool // IsPrunedInfSubTree T} × InfSubNat |
      p.2 ∉ bodyOfInfSubTree p.1.1} :=
  isOpen_setOf_notMem_bodyOfInfSubTree_ambient.preimage
    (continuous_subtype_val.prodMap continuous_id)

end EffrosPrunedTreeBridge

-- ### Shift-invariant closed sets, pruned trees, and witnesses

section ShiftInvariantPrunedTrees

/-- A tree `T : Finset ℕ → Bool` is **shift-invariant** if whenever `n` lies strictly below every
element of `t` and `insert n t` belongs to `T`, `t` also belongs to `T`. -/
def IsShiftInvariantInfSubTree (T : Finset ℕ → Bool) : Prop :=
  ∀ (t : Finset ℕ) (n : ℕ), (∀ m ∈ t, n < m) → T (insert n t) = true → T t = true

lemma isShiftInvariantInfSubTree_def (T : Finset ℕ → Bool) :
    IsShiftInvariantInfSubTree T =
      ∀ (t : Finset ℕ) (n : ℕ), (∀ m ∈ t, n < m) → T (insert n t) = true → T t = true := rfl

@[simp, grind =]
lemma isShiftInvariantInfSubTree_iff {T : Finset ℕ → Bool} :
    IsShiftInvariantInfSubTree T ↔
      ∀ (t : Finset ℕ) (n : ℕ), (∀ m ∈ t, n < m) → T (insert n t) = true → T t = true := Iff.rfl

/-- For pruned trees, `IsShiftInvariantInfSubTree T` coincides with the nonempty `Finset.min'`
form `∀ t (ht : t.Nonempty) n < t.min' ht, T (insert n t) = true → T t = true`. -/
theorem isShiftInvariantInfSubTree_iff_forall_nonempty_min {T : Finset ℕ → Bool}
    (hT : IsPrunedInfSubTree T) :
    IsShiftInvariantInfSubTree T ↔
      ∀ (t : Finset ℕ) (ht : t.Nonempty) (n : ℕ),
        n < t.min' ht → T (insert n t) = true → T t = true := by
  refine ⟨fun h t ht n hn hins ↦ h t n (fun m hm ↦ hn.trans_le (Finset.min'_le t m hm)) hins,
    fun h t n hmn hins ↦ ?_⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact hT.1 (isNatInitialSegment_empty _) hins
  · exact h t ht n (hmn (t.min' ht) (Finset.min'_mem t ht)) hins

private lemma isNatInitialSegment_insert_min_of_shiftMap {t : Finset ℕ} {X : InfSubNat}
    (ht : IsNatInitialSegment t ↑(shiftMap X)) :
    (∀ m ∈ t, X.min < m) ∧ IsNatInitialSegment (insert X.min t) ↑X := by
  refine ⟨fun m hm ↦ (mem_shiftMap_iff_gt_min.mp (ht.subset hm)).2, ?_⟩
  obtain ⟨k, hkS, hk_eq⟩ := isNatInitialSegment_coe_iff_exists.mp ht
  obtain ⟨hkX, hmin_k⟩ := mem_shiftMap_iff_gt_min.mp hkS
  refine Or.inr ⟨k, hkX, Set.ext fun m ↦ ?_⟩
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, mem_ofPred_eq]
  refine ⟨?_, fun ⟨hmX, hmk⟩ ↦ ?_⟩
  · rintro (rfl | hm)
    · exact ⟨X.min_mem, hmin_k⟩
    · rw [← Finset.mem_coe, hk_eq] at hm; exact ⟨shiftMap_subset X hm.1, hm.2⟩
  · by_cases hmn : m = X.min
    · exact Or.inl hmn
    · refine Or.inr ?_; rw [← Finset.mem_coe, hk_eq]
      exact ⟨mem_shiftMap_iff.mpr ⟨hmX, hmn⟩, hmk⟩

private lemma min_eq_and_isNatInitialSegment_shiftMap_of_insert {t : Finset ℕ} {n : ℕ}
    {X : InfSubNat} (hmn : ∀ m ∈ t, n < m) (hins : IsNatInitialSegment (insert n t) ↑X) :
    X.min = n ∧ IsNatInitialSegment t ↑(shiftMap X) := by
  have hmin : X.min = n := le_antisymm (X.min_le (hins.subset (Finset.mem_insert_self n t))) <| by
    by_contra hlt
    have hlt' : X.min < n := not_le.mp hlt
    rcases Finset.mem_insert.mp (hins.mem_of_lt (Finset.mem_insert_self n t) X.min_mem hlt') with
      heq | hmt
    · exact hlt'.ne heq
    · exact (hmn X.min hmt).not_gt hlt'
  refine ⟨hmin, ?_⟩
  obtain ⟨k, hkX, hk_eq⟩ := isNatInitialSegment_coe_iff_exists.mp hins
  have hnk : n < k := by
    have hn' : n ∈ ((insert n t : Finset ℕ) : Set ℕ) := Finset.mem_insert_self n t
    rw [hk_eq] at hn'; exact hn'.2
  refine Or.inr ⟨k, mem_shiftMap_iff_gt_min.mpr ⟨hkX, hmin ▸ hnk⟩, Set.ext fun m ↦ ?_⟩
  simp only [Finset.mem_coe, mem_ofPred_eq]
  refine ⟨fun hm ↦ ?_, fun ⟨hmS, hmk⟩ ↦ ?_⟩
  · have hmk : m ∈ {a : ℕ | a ∈ X ∧ a < k} := by
      rw [← hk_eq]; exact Finset.mem_insert_of_mem hm
    exact ⟨SetLike.mem_coe.mpr (mem_shiftMap_iff.mpr ⟨hmk.1, hmin ▸ (hmn m hm).ne'⟩), hmk.2⟩
  · obtain ⟨hmX, hmne⟩ := mem_shiftMap_iff.mp (SetLike.mem_coe.mp hmS)
    have hm_ins : m ∈ ((insert n t : Finset ℕ) : Set ℕ) := by rw [hk_eq]; exact ⟨hmX, hmk⟩
    exact (Finset.mem_insert.mp hm_ins).resolve_left (hmin ▸ hmne)

/-- For any pruned initial-segment tree `T`, `bodyOfInfSubTree T` is shift-invariant iff `T` is
shift-invariant. -/
theorem isShiftInvariant_bodyOfInfSubTree_iff {T : Finset ℕ → Bool} (hT : IsPrunedInfSubTree T) :
    InfSubNat.IsShiftInvariant (bodyOfInfSubTree T) ↔ IsShiftInvariantInfSubTree T := by
  refine ⟨fun hS t n hmn hins ↦ ?_, fun hS X hX ↦ ?_⟩
  · obtain ⟨X, hXT, hXins⟩ := exists_mem_bodyOfInfSubTree_of_tree_eq_true hT hins
    exact mem_bodyOfInfSubTree_iff_forall_initialSegment.mp (hS hXT) t
      (min_eq_and_isNatInitialSegment_shiftMap_of_insert hmn hXins).2
  · rw [mem_bodyOfInfSubTree_iff_forall_initialSegment]
    intro t ht
    obtain ⟨hmn, hins⟩ := isNatInitialSegment_insert_min_of_shiftMap ht
    exact hS t X.min hmn (mem_bodyOfInfSubTree_iff_forall_initialSegment.mp hX _ hins)

/-- A closed subset `F ⊆ InfSubNat` is shift-invariant iff its initial-segment tree
`infSubTreeOfSet F` is shift-invariant. -/
theorem isShiftInvariant_iff_isShiftInvariantInfSubTree_infSubTreeOfSet {F : Set InfSubNat}
    (hF : IsClosed F) :
    InfSubNat.IsShiftInvariant F ↔ IsShiftInvariantInfSubTree (infSubTreeOfSet F) := by
  have h1 := isShiftInvariant_bodyOfInfSubTree_iff (isPrunedInfSubTree_infSubTreeOfSet F)
  rwa [hF.bodyOfInfSubTree_infSubTreeOfSet] at h1

/-- `{T : Finset ℕ → Bool | IsShiftInvariantInfSubTree T}` is closed in `Finset ℕ → Bool`. -/
theorem isClosed_setOf_isShiftInvariantInfSubTree :
    IsClosed {T : Finset ℕ → Bool | IsShiftInvariantInfSubTree T} := by
  have hEq : {T : Finset ℕ → Bool | IsShiftInvariantInfSubTree T} =
      ⋂ p : {p : Finset ℕ × ℕ // ∀ m ∈ p.1, p.2 < m},
        {T : Finset ℕ → Bool | T (insert p.1.2 p.1.1) = true → T p.1.1 = true} := by
    ext T
    simp only [mem_ofPred_eq, isShiftInvariantInfSubTree_iff, mem_iInter, Subtype.forall,
      Prod.forall]
  rw [hEq]
  exact isClosed_iInter fun p ↦ (isClopen_imp_eval_bool p.1.1 (insert p.1.2 p.1.1)).isClosed

/-- `{T : Finset ℕ → Bool | IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T}` is a $G_\delta$
subset of `Finset ℕ → Bool`. -/
theorem isGδ_setOf_pruned_and_shiftInvariant :
    IsGδ {T : Finset ℕ → Bool | IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} :=
  isGδ_setOf_isPrunedInfSubTree.inter isClosed_setOf_isShiftInvariantInfSubTree.isGδ

/-- Polish space structure on the subtype of pruned shift-invariant initial-segment trees. -/
instance instPolishSpaceShiftInvariantInfSubTree :
    PolishSpace {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} :=
  isGδ_setOf_pruned_and_shiftInvariant.polishSpace

/-- The Borel $\sigma$-algebra on `{T // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T}` is
generated by the cylinder sets `{T | T.1 s = true}`. -/
theorem borel_shiftInvariantInfSubTree_eq_generateFrom_cylinder :
    borel {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} =
      MeasurableSpace.generateFrom
        (Set.range (fun s : Finset ℕ ↦
          {T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} |
            T.1 s = true})) :=
  borel_subtype_pi_bool_eq_generateFrom
    (fun T ↦ IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T)

/-- Membership incidence is closed on pruned shift-invariant initial-segment trees. -/
theorem isClosed_setOf_mem_bodyOfInfSubTree_shift :
    IsClosed {p : {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} ×
      InfSubNat | p.2 ∈ bodyOfInfSubTree p.1.1} :=
  isClosed_setOf_mem_bodyOfInfSubTree_ambient.preimage
    (continuous_subtype_val.prodMap continuous_id)

/-- Non-membership incidence is open on pruned shift-invariant initial-segment trees. -/
theorem isOpen_setOf_notMem_bodyOfInfSubTree_shift :
    IsOpen {p : {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} ×
      InfSubNat | p.2 ∉ bodyOfInfSubTree p.1.1} :=
  isOpen_setOf_notMem_bodyOfInfSubTree_ambient.preimage
    (continuous_subtype_val.prodMap continuous_id)

/-- Predicate identifying shift-invariant elements of `TopologicalSpace.LowerPowerspace InfSubNat`.
-/
def IsShiftInvariantEffros (F : TopologicalSpace.LowerPowerspace InfSubNat) : Prop :=
  InfSubNat.IsShiftInvariant (F : Set InfSubNat)

lemma isShiftInvariantEffros_def (F : TopologicalSpace.LowerPowerspace InfSubNat) :
    IsShiftInvariantEffros F = InfSubNat.IsShiftInvariant (F : Set InfSubNat) := rfl

@[simp, grind =]
lemma isShiftInvariantEffros_iff {F : TopologicalSpace.LowerPowerspace InfSubNat} :
    IsShiftInvariantEffros F ↔ InfSubNat.IsShiftInvariant (F : Set InfSubNat) := Iff.rfl

/-- Canonical order isomorphism between shift-invariant closed subsets
`{F : TopologicalSpace.LowerPowerspace InfSubNat // IsShiftInvariantEffros F}` and pruned
shift-invariant initial-segment trees
`{T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T}`. -/
noncomputable def effrosShiftOrderIsoPrunedTree :
    {F : TopologicalSpace.LowerPowerspace InfSubNat // IsShiftInvariantEffros F} ≃o
      {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} where
  toFun F :=
    ⟨(effrosOrderIsoPrunedTree F.1).1, (effrosOrderIsoPrunedTree F.1).2,
      (isShiftInvariant_iff_isShiftInvariantInfSubTree_infSubTreeOfSet F.1.isClosed).mp F.2⟩
  invFun T :=
    ⟨effrosOrderIsoPrunedTree.symm ⟨T.1, T.2.1⟩,
      (isShiftInvariant_bodyOfInfSubTree_iff T.2.1).mpr T.2.2⟩
  left_inv F := Subtype.ext (effrosOrderIsoPrunedTree.left_inv F.1)
  right_inv T := Subtype.ext T.2.1.infSubTreeOfSet_bodyOfInfSubTree
  map_rel_iff' := effrosOrderIsoPrunedTree.map_rel_iff

lemma effrosShiftOrderIsoPrunedTree_apply
    (F : {F : TopologicalSpace.LowerPowerspace InfSubNat // IsShiftInvariantEffros F}) :
    effrosShiftOrderIsoPrunedTree F =
      ⟨infSubTreeOfSet (F.1 : Set InfSubNat), (effrosOrderIsoPrunedTree F.1).2,
        (isShiftInvariant_iff_isShiftInvariantInfSubTree_infSubTreeOfSet F.1.isClosed).mp F.2⟩ :=
  rfl

@[simp, grind =]
lemma effrosShiftOrderIsoPrunedTree_apply_val
    (F : {F : TopologicalSpace.LowerPowerspace InfSubNat // IsShiftInvariantEffros F}) :
    (effrosShiftOrderIsoPrunedTree F).1 = infSubTreeOfSet (F.1 : Set InfSubNat) := rfl

@[simp, grind =]
lemma coe_effrosShiftOrderIsoPrunedTree_symm_apply
    (T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T}) :
    ((effrosShiftOrderIsoPrunedTree.symm T).1 : Set InfSubNat) = bodyOfInfSubTree T.1 := rfl

@[grind =]
lemma effrosShiftOrderIsoPrunedTree_apply_eq_true_iff
    (F : {F : TopologicalSpace.LowerPowerspace InfSubNat // IsShiftInvariantEffros F})
    (s : Finset ℕ) :
    (effrosShiftOrderIsoPrunedTree F).1 s = true ↔
      ((F.1 : Set InfSubNat) ∩ infSubCylinder s).Nonempty := by
  rw [effrosShiftOrderIsoPrunedTree_apply_val, infSubTreeOfSet_eq_true_iff_inter_nonempty]

@[simp, grind =]
lemma mem_effrosShiftOrderIsoPrunedTree_symm_iff
    (T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T})
    (X : InfSubNat) :
    X ∈ (effrosShiftOrderIsoPrunedTree.symm T).1 ↔ ∀ m : ℕ, T.1 (X.initialFinset m) = true :=
  Iff.rfl

/-- The shift-invariant subspace $\mathcal{T} = \{F \mid \mathrm{IsShiftInvariantEffros}\;F\}$ is
measurable in `borel (TopologicalSpace.LowerPowerspace InfSubNat)`. -/
theorem measurableSet_setOf_isShiftInvariantEffros :
    @MeasurableSet (TopologicalSpace.LowerPowerspace InfSubNat)
      (borel (TopologicalSpace.LowerPowerspace InfSubNat))
      {F : TopologicalSpace.LowerPowerspace InfSubNat | IsShiftInvariantEffros F} := by
  rw [borel_lowerPowerspace_infSubNat_eq_comap_effrosOrderIsoPrunedTree]
  refine ⟨{T : {T : Finset ℕ → Bool // IsPrunedInfSubTree T} | IsShiftInvariantInfSubTree T.1},
    (MeasurableSpace.measurableSet_generateFrom
      (isClosed_setOf_isShiftInvariantInfSubTree.preimage
        continuous_subtype_val).isOpen_compl).of_compl, ?_⟩
  ext F
  simp only [mem_preimage, mem_ofPred_eq, effrosOrderIsoPrunedTree_apply_val,
    isShiftInvariantEffros_iff]
  exact (isShiftInvariant_iff_isShiftInvariantInfSubTree_infSubTreeOfSet F.isClosed).symm

-- ### Non-vacuity and separation witnesses

/-- The empty initial-segment tree `fun _ ↦ false`. -/
def prunedTreeEmpty : Finset ℕ → Bool := fun _ ↦ false

lemma prunedTreeEmpty_def : prunedTreeEmpty = fun _ : Finset ℕ ↦ false := rfl

@[simp, grind =] lemma prunedTreeEmpty_apply (s : Finset ℕ) : prunedTreeEmpty s = false := rfl

lemma isPrunedInfSubTree_prunedTreeEmpty : IsPrunedInfSubTree prunedTreeEmpty :=
  ⟨fun _ _ _ ht ↦ Bool.noConfusion ht, fun _ hs ↦ Bool.noConfusion hs⟩

lemma isShiftInvariantInfSubTree_prunedTreeEmpty : IsShiftInvariantInfSubTree prunedTreeEmpty :=
  fun _ _ _ hins ↦ Bool.noConfusion hins

@[simp, grind =]
lemma bodyOfInfSubTree_prunedTreeEmpty : bodyOfInfSubTree prunedTreeEmpty = ∅ := by
  ext X; simp only [mem_bodyOfInfSubTree_iff, prunedTreeEmpty_apply, Bool.false_eq_true,
    forall_const, mem_empty_iff_false]

/-- The full initial-segment tree `infSubTreeOfSet Set.univ`. -/
noncomputable def prunedTreeUniv : Finset ℕ → Bool := infSubTreeOfSet Set.univ

lemma prunedTreeUniv_def : prunedTreeUniv = infSubTreeOfSet Set.univ := rfl

@[simp, grind =]
lemma prunedTreeUniv_apply (s : Finset ℕ) : prunedTreeUniv s = true := by
  rw [prunedTreeUniv_def, infSubTreeOfSet_eq_true_iff]
  have hsY : FinsetLtInfSub s (InfSubNat.Ici (s.sup id + 1)) := fun a ha b hb ↦ by
    have h1 : a ≤ s.sup id := Finset.le_sup (f := id) ha
    have h2 : s.sup id + 1 ≤ b := InfSubNat.mem_Ici.mp hb; omega
  exact ⟨InfSubNat.appendFinset s _, trivial, InfSubNat.isNatInitialSegment_appendFinset hsY⟩

lemma isPrunedInfSubTree_prunedTreeUniv : IsPrunedInfSubTree prunedTreeUniv :=
  isPrunedInfSubTree_infSubTreeOfSet Set.univ

lemma isShiftInvariantInfSubTree_prunedTreeUniv : IsShiftInvariantInfSubTree prunedTreeUniv :=
  fun _ _ _ _ ↦ prunedTreeUniv_apply _

@[simp, grind =]
lemma bodyOfInfSubTree_prunedTreeUniv : bodyOfInfSubTree prunedTreeUniv = Set.univ :=
  isClosed_univ.bodyOfInfSubTree_infSubTreeOfSet

/-- Nontriviality witness for pruned initial-segment trees, witnessed by `prunedTreeEmpty` and
`prunedTreeUniv`. -/
instance instNontrivialPrunedInfSubTree :
    Nontrivial {T : Finset ℕ → Bool // IsPrunedInfSubTree T} :=
  ⟨⟨⟨prunedTreeEmpty, isPrunedInfSubTree_prunedTreeEmpty⟩,
    ⟨prunedTreeUniv, isPrunedInfSubTree_prunedTreeUniv⟩,
    fun h ↦ by have h0 := congrFun (congrArg Subtype.val h) ∅; simp at h0⟩⟩

/-- Nontriviality witness for pruned shift-invariant initial-segment trees, witnessed by
`prunedTreeEmpty` and `prunedTreeUniv`. -/
instance instNontrivialShiftInvariantInfSubTree :
    Nontrivial {T : Finset ℕ → Bool // IsPrunedInfSubTree T ∧ IsShiftInvariantInfSubTree T} :=
  ⟨⟨⟨prunedTreeEmpty, isPrunedInfSubTree_prunedTreeEmpty,
      isShiftInvariantInfSubTree_prunedTreeEmpty⟩,
    ⟨prunedTreeUniv, isPrunedInfSubTree_prunedTreeUniv, isShiftInvariantInfSubTree_prunedTreeUniv⟩,
    fun h ↦ by have h0 := congrFun (congrArg Subtype.val h) ∅; simp at h0⟩⟩

/-- Nontriviality witness for shift-invariant closed subsets in
`TopologicalSpace.LowerPowerspace InfSubNat`, witnessed by `⊥` and `⊤`. -/
instance instNontrivialShiftInvariantEffros :
    Nontrivial {F : TopologicalSpace.LowerPowerspace InfSubNat // IsShiftInvariantEffros F} :=
  ⟨⟨⟨⊥, InfSubNat.isShiftInvariant_empty⟩, ⟨⊤, InfSubNat.isShiftInvariant_univ⟩, fun h ↦ by
    have heq := congrArg (fun x ↦ (x.1 : Set InfSubNat)) h
    simp only [LowerPowerspace.coe_bot, LowerPowerspace.coe_top] at heq
    exact Set.empty_ne_univ heq⟩⟩

/-- Root-only tree `fun s ↦ decide (s = ∅)`: shift-invariant, yet fails `IsPrunedInfSubTree`. -/
def nonPrunedRootTree : Finset ℕ → Bool := fun s ↦ decide (s = ∅)

lemma nonPrunedRootTree_def : nonPrunedRootTree = fun s : Finset ℕ ↦ decide (s = ∅) := rfl

@[simp, grind =]
lemma nonPrunedRootTree_eq_true_iff {s : Finset ℕ} : nonPrunedRootTree s = true ↔ s = ∅ := by
  simp [nonPrunedRootTree]

lemma isShiftInvariantInfSubTree_nonPrunedRootTree :
    IsShiftInvariantInfSubTree nonPrunedRootTree := fun t n _ hins ↦ by
  simp only [nonPrunedRootTree_eq_true_iff] at hins
  exact False.elim (Finset.insert_ne_empty n t hins)

/-- Separation witness: `nonPrunedRootTree` fails `IsPrunedInfSubTree`. -/
theorem not_isPrunedInfSubTree_nonPrunedRootTree : ¬ IsPrunedInfSubTree nonPrunedRootTree := by
  intro h
  obtain ⟨t, _, ht_card, ht⟩ := h.2 ∅ (nonPrunedRootTree_eq_true_iff.mpr rfl)
  rw [nonPrunedRootTree_eq_true_iff] at ht; subst ht; simp at ht_card

/-- Initial-segment tree `infSubTreeOfSet {InfSubNat.univ}` of the closed singleton
`{InfSubNat.univ}`: pruned (`IsPrunedInfSubTree`), yet fails `IsShiftInvariantInfSubTree`. -/
noncomputable def singletonUnivTree : Finset ℕ → Bool := infSubTreeOfSet {InfSubNat.univ}

lemma singletonUnivTree_def : singletonUnivTree = infSubTreeOfSet {InfSubNat.univ} := rfl

lemma isPrunedInfSubTree_singletonUnivTree : IsPrunedInfSubTree singletonUnivTree :=
  isPrunedInfSubTree_infSubTreeOfSet {InfSubNat.univ}

/-- Separation witness: `singletonUnivTree` is pruned yet fails `IsShiftInvariantInfSubTree`. -/
theorem not_isShiftInvariantInfSubTree_singletonUnivTree :
    ¬ IsShiftInvariantInfSubTree singletonUnivTree := by
  intro h
  have h01 : singletonUnivTree (insert 0 ({1} : Finset ℕ)) = true := by
    rw [singletonUnivTree_def, infSubTreeOfSet_eq_true_iff]
    refine ⟨InfSubNat.univ, mem_singleton _, Or.inr ⟨2, trivial, Set.ext fun n ↦ ?_⟩⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      mem_ofPred_eq, InfSubNat.coe_univ, mem_univ, true_and]; omega
  have h1 : singletonUnivTree ({1} : Finset ℕ) = true :=
    h {1} 0 (fun m hm ↦ by simp only [Finset.mem_singleton] at hm; omega) h01
  rw [singletonUnivTree_def, infSubTreeOfSet_eq_true_iff] at h1
  obtain ⟨X, hX, hseg⟩ := h1; rw [mem_singleton_iff] at hX; subst hX
  exact not_isNatInitialSegment_singleton_one_univ hseg

/-- Separation witness on `TopologicalSpace.LowerPowerspace InfSubNat`: `{InfSubNat.univ}` fails
`IsShiftInvariantEffros`. -/
theorem not_isShiftInvariantEffros_singleton_univ :
    ¬ IsShiftInvariantEffros ⟨⟨{InfSubNat.univ}, isClosed_singleton⟩⟩ :=
  InfSubNat.not_isShiftInvariant_singleton InfSubNat.univ

end ShiftInvariantPrunedTrees

end Descriptive
