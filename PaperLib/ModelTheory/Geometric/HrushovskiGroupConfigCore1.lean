module

public import Mathlib.Tactic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Card
public import PaperLib.ModelTheory.Stability.Pregeometry
public import PaperLib.ModelTheory.Stability.MorleyRank
public import PaperLib.ModelTheory.Stability.Independence

@[expose] public section

namespace PaperLib.ModelTheory.Geometric.HrushovskiGroupConfig

open Filter Set

/-!
# Pregeometry Dimension, Group Configurations, and Germ Groups

This module develops foundational tools for geometric stability theory and generic group actions:

1. **Finite Pregeometry Dimension and Algebraic Independence**:
   Interalgebraicity (`IsInteralgebraic`), finite dimension (`HasPregeomDim`) with uniqueness and
   the addition formula, and algebraic independence (`IsAlgIndepOver`) with finite-dimensional
   symmetry.
2. **Abstract Group Configurations (Hrushovski Quadrangles)**:
   The structure `GroupConfig` and minimality predicate `GroupConfig.IsMinimal`, dimension
   identities, invariance under interalgebraicity (`GroupConfig.of_isInteralgebraic`), quadrangle
   involution symmetry (`GroupConfig.swapXY`), and the forward construction from an algebraic
   group action (`GroupConfig.of_groupAction`).
3. **Generic Partial Bijections and the Germ Group**:
   The structure `GenericEquiv ℱ` of `ℱ`-generic partial bijections and the quotient group
   `GermEquiv ℱ` modulo `ℱ`-almost-everywhere agreement.
4. **Generic Filters on Irreducible Spaces and Pregeometries**:
   The Zariski-open generic filter `irredGenericFilter` on an irreducible topological space and
   the co-closed filter `coClosedFilter` in a pregeometry, together with properness (`NeBot`)
   results.
-/

/-! ### Section 1: Finite Pregeometry Dimension and Algebraic Independence -/

section PregeometryDim

variable {α : Type*}

/-- Two subsets `X` and `Y` are interalgebraic over a base `B` in a closure operator `cl` if
they have the same closure over `B`. -/
def IsInteralgebraic (cl : ClosureOperator (Set α)) (B X Y : Set α) : Prop :=
  cl (B ∪ X) = cl (B ∪ Y)

theorem isInteralgebraic_refl (cl : ClosureOperator (Set α)) (B X : Set α) :
    IsInteralgebraic cl B X X := rfl

theorem isInteralgebraic_symm (cl : ClosureOperator (Set α)) {B X Y : Set α}
    (h : IsInteralgebraic cl B X Y) : IsInteralgebraic cl B Y X := h.symm

theorem isInteralgebraic_trans (cl : ClosureOperator (Set α)) {B X Y Z : Set α}
    (hXY : IsInteralgebraic cl B X Y) (hYZ : IsInteralgebraic cl B Y Z) :
    IsInteralgebraic cl B X Z := hXY.trans hYZ

theorem isInteralgebraic_iff_subset (cl : ClosureOperator (Set α)) (B X Y : Set α) :
    IsInteralgebraic cl B X Y ↔ X ⊆ cl (B ∪ Y) ∧ Y ⊆ cl (B ∪ X) := by
  constructor
  · intro h
    exact ⟨subset_union_right.trans ((cl.le_closure _).trans_eq h),
           subset_union_right.trans ((cl.le_closure _).trans_eq h.symm)⟩
  · rintro ⟨hX, hY⟩
    apply Subset.antisymm
    · exact (cl.monotone (union_subset (subset_union_left.trans (cl.le_closure _)) hX)).trans_eq
        (cl.idempotent _)
    · exact (cl.monotone (union_subset (subset_union_left.trans (cl.le_closure _)) hY)).trans_eq
        (cl.idempotent _)

/-- Interalgebraicity is preserved under union of sets over a common base. -/
lemma isInteralgebraic_union (cl : ClosureOperator (Set α)) {B X X' Y Y' : Set α}
    (hX : IsInteralgebraic cl B X X') (hY : IsInteralgebraic cl B Y Y') :
    IsInteralgebraic cl B (X ∪ Y) (X' ∪ Y') := by
  rw [isInteralgebraic_iff_subset] at hX hY ⊢
  refine ⟨union_subset ?_ ?_, union_subset ?_ ?_⟩
  · exact hX.1.trans (cl.monotone (union_subset_union_right B subset_union_left))
  · exact hY.1.trans (cl.monotone (union_subset_union_right B subset_union_right))
  · exact hX.2.trans (cl.monotone (union_subset_union_right B subset_union_left))
  · exact hY.2.trans (cl.monotone (union_subset_union_right B subset_union_right))

/-- A subset `X` has finite pregeometry dimension `n` over `B` if `X` admits a finite basis
of cardinality `n` over `B`. -/
def HasPregeomDim (cl : ClosureOperator (Set α)) (B X : Set α) (n : ℕ) : Prop :=
  ∃ I : Finset α, cl.IsBasisOver B X (I : Set α) ∧ I.card = n

theorem hasPregeomDim_empty (cl : ClosureOperator (Set α)) (B : Set α) :
    HasPregeomDim cl B ∅ 0 := by
  refine ⟨∅, ?_, Finset.card_empty⟩
  exact ⟨by simp,
    by simp [ClosureOperator.IsIndependentOver],
    by simp⟩

theorem hasPregeomDim_zero_iff (cl : ClosureOperator (Set α)) (B X : Set α) :
    HasPregeomDim cl B X 0 ↔ X ⊆ cl B := by
  constructor
  · rintro ⟨I, hI, hcard⟩
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hcard
    subst hI0
    rcases hI with ⟨_, _, hspan⟩
    simpa only [Finset.coe_empty, union_empty] using hspan
  · intro hX
    refine ⟨∅, ⟨by simp, ?_, ?_⟩, Finset.card_empty⟩
    · intro x hx
      simp at hx
    · simpa only [Finset.coe_empty, union_empty] using hX

/-- Steinitz exchange cardinality bound: if a finite set `I` is independent over `B` and
contained in `cl (B ∪ J)` for a finite set `J`, then `I.card ≤ J.card`. -/
lemma finset_exchange_card_le {cl : ClosureOperator (Set α)} (hexc : cl.HasSteinitzExchange)
    {B : Set α} (I : Finset α) (J : Finset α)
    (hI : cl.IsIndependentOver B (I : Set α))
    (hsub : (I : Set α) ⊆ cl (B ∪ (J : Set α))) :
    I.card ≤ J.card := hexc.card_le_card_of_isIndependentOver_of_subset_closure hI hsub

/-- Uniqueness of finite pregeometry dimension: any two finite bases of `X` over `B` have the
same cardinality. -/
theorem HasPregeomDim.unique {cl : ClosureOperator (Set α)} (hexc : cl.HasSteinitzExchange)
    {B X : Set α} (m : ℕ) (n : ℕ)
    (hm : HasPregeomDim cl B X m) (hn : HasPregeomDim cl B X n) : m = n := by
  rcases hm with ⟨I, ⟨hIX, hIind, hIspan⟩, rfl⟩
  rcases hn with ⟨J, ⟨hJX, hJind, hJspan⟩, rfl⟩
  exact le_antisymm
    (finset_exchange_card_le hexc I J hIind (hIX.trans hJspan))
    (finset_exchange_card_le hexc J I hJind (hJX.trans hIspan))

/-- Pregeometry dimension depends only on the closure over `B`. -/
theorem HasPregeomDim.of_closure_eq {cl : ClosureOperator (Set α)}
    (hc : cl.IsPregeometry) {B X : Set α} (Y : Set α) {n : ℕ}
    (hXY : cl (B ∪ X) = cl (B ∪ Y)) (hX : HasPregeomDim cl B X n) :
    HasPregeomDim cl B Y n := by
  classical
  rcases hX with ⟨I, ⟨hI_sub, hI_ind, hI_span⟩, hI_card⟩
  have hclI : cl (B ∪ (I : Set α)) = cl (B ∪ X) := by
    apply le_antisymm
    · exact cl.monotone (union_subset_union_right B hI_sub)
    · calc cl (B ∪ X)
        _ ≤ cl (cl (B ∪ (I : Set α))) :=
            cl.monotone (union_subset (subset_union_left.trans (cl.le_closure _)) hI_span)
        _ = cl (B ∪ (I : Set α)) := cl.idempotent _
  let P : ℕ → Prop := fun k =>
    ∃ J : Finset α, (J : Set α) ⊆ Y ∧ cl.IsIndependentOver B (J : Set α) ∧ J.card = k
  have hP0 : P 0 := ⟨∅, by simp, fun _ hx => by simp at hx, Finset.card_empty⟩
  have hP_le : ∀ m, P m → m ≤ n := by
    rintro m ⟨J, hJ_sub, hJ_ind, rfl⟩
    have hJI : (J : Set α) ⊆ cl (B ∪ (I : Set α)) := by
      rw [hclI, hXY]
      exact hJ_sub.trans (subset_union_right.trans (cl.le_closure _))
    exact (finset_exchange_card_le hc.hasSteinitzExchange J I hJ_ind hJI).trans_eq hI_card
  let k := Nat.findGreatest P n
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le n) hP0
  rcases hk with ⟨J, hJ_sub, hJ_ind, hJ_card⟩
  have hJ_span : Y ⊆ cl (B ∪ (J : Set α)) := by
    intro y hyY
    by_contra hy
    have hyJ : y ∉ J := fun h => hy (cl.le_closure _ (Or.inr h))
    have hJ'_ind : cl.IsIndependentOver B ((insert y J : Finset α) : Set α) := by
      rw [Finset.coe_insert]
      exact hJ_ind.insert hc.hasSteinitzExchange hy
    have hPk1 : P (k + 1) :=
      ⟨insert y J, by rw [Finset.coe_insert]; exact insert_subset hyY hJ_sub,
        hJ'_ind, by rw [Finset.card_insert_of_notMem hyJ, hJ_card]⟩
    have hle : k + 1 ≤ k := Nat.le_findGreatest (hP_le (k + 1) hPk1) hPk1
    omega
  have hclJ : cl (B ∪ (J : Set α)) = cl (B ∪ Y) := by
    apply le_antisymm
    · exact cl.monotone (union_subset_union_right B hJ_sub)
    · calc cl (B ∪ Y)
        _ ≤ cl (cl (B ∪ (J : Set α))) :=
            cl.monotone (union_subset (subset_union_left.trans (cl.le_closure _)) hJ_span)
        _ = cl (B ∪ (J : Set α)) := cl.idempotent _
  have hIJ : (I : Set α) ⊆ cl (B ∪ (J : Set α)) := by
    rw [hclJ, ← hXY]
    exact hI_sub.trans (subset_union_right.trans (cl.le_closure _))
  have hn_le : n ≤ J.card := hI_card ▸ finset_exchange_card_le hc.hasSteinitzExchange I J hI_ind hIJ
  have hk_le : J.card ≤ n := hP_le J.card ⟨J, hJ_sub, hJ_ind, rfl⟩
  exact ⟨J, ⟨hJ_sub, hJ_ind, hJ_span⟩, le_antisymm hk_le hn_le⟩

theorem HasPregeomDim.of_isInteralgebraic {cl : ClosureOperator (Set α)}
    (hc : cl.IsPregeometry) {B X : Set α} (Y : Set α) {n : ℕ}
    (hXY : IsInteralgebraic cl B X Y) (hX : HasPregeomDim cl B X n) :
    HasPregeomDim cl B Y n :=
  hX.of_closure_eq hc Y hXY

/-- Addition formula for pregeometry dimension: if `dim(X / B) = m` and `dim(Y / B ∪ X) = n`,
then `dim(X ∪ Y / B) = m + n`. -/
theorem HasPregeomDim.add {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} (X : Set α) (Y : Set α) {m n : ℕ}
    (hX : HasPregeomDim cl B X m) (hY : HasPregeomDim cl (B ∪ X) Y n) :
    HasPregeomDim cl B (X ∪ Y) (m + n) := by
  classical
  rcases hX with ⟨I, ⟨hI_sub, hI_ind, hI_span⟩, rfl⟩
  rcases hY with ⟨J, ⟨hJ_sub, hJ_ind, hJ_span⟩, rfl⟩
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro a haI haJ
    have haX : a ∈ X := hI_sub haI
    have ha_cl : a ∈ cl ((B ∪ X) ∪ ((J : Set α) \ {a})) :=
      cl.le_closure _ (Or.inl (Or.inr haX))
    exact hJ_ind a haJ ha_cl
  refine ⟨I ∪ J, ⟨?_, ?_, ?_⟩, Finset.card_union_of_disjoint hdisj⟩
  · rw [Finset.coe_union]
    exact Set.union_subset_union hI_sub hJ_sub
  · intro a ha
    rw [Finset.coe_union] at ha ⊢
    rcases ha with haI | haJ
    · have haux : ∀ S : Finset α, (S : Set α) ⊆ (J : Set α) →
          a ∉ cl (B ∪ (((I : Set α) \ {a}) ∪ (S : Set α))) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simpa using hI_ind a haI
        | @insert b S hbS ih =>
          intro hS_sub hmem
          have hS_sub' : (S : Set α) ⊆ (J : Set α) :=
            Set.Subset.trans (by simp) hS_sub
          have ha_not : a ∉ cl (B ∪ (((I : Set α) \ {a}) ∪ (S : Set α))) := ih hS_sub'
          have hmem' : a ∈ cl ((B ∪ (((I : Set α) \ {a}) ∪ (S : Set α))) ∪ {b}) := by
            convert hmem using 2
            ext x
            simp only [Finset.coe_insert, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
            tauto
          have hb_cl : b ∈ cl ((B ∪ (((I : Set α) \ {a}) ∪ (S : Set α))) ∪ {a}) :=
            hc.2 _ ⟨hmem', ha_not⟩
          have hbJ : b ∈ (J : Set α) := hS_sub (by simp)
          have hsub_cl : (B ∪ (((I : Set α) \ {a}) ∪ (S : Set α))) ∪ {a} ⊆
              (B ∪ X) ∪ ((J : Set α) \ {b}) := by
            intro x hx
            rcases hx with (hxB | ⟨hxI, _⟩ | hxS) | rfl
            · exact Or.inl (Or.inl hxB)
            · exact Or.inl (Or.inr (hI_sub hxI))
            · refine Or.inr ⟨hS_sub' hxS, ?_⟩
              rintro rfl
              exact hbS hxS
            · exact Or.inl (Or.inr (hI_sub haI))
          exact hJ_ind b hbJ (cl.monotone hsub_cl hb_cl)
      intro hmem
      apply haux J (Set.Subset.refl _)
      have heq : B ∪ (((I : Set α) ∪ (J : Set α)) \ {a}) =
          B ∪ (((I : Set α) \ {a}) ∪ (J : Set α)) := by
        ext x
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (hxB | ⟨hxI | hxJ, hxa⟩)
          · exact Or.inl hxB
          · exact Or.inr (Or.inl ⟨hxI, hxa⟩)
          · exact Or.inr (Or.inr hxJ)
        · rintro (hxB | ⟨hxI, hxa⟩ | hxJ)
          · exact Or.inl hxB
          · exact Or.inr ⟨Or.inl hxI, hxa⟩
          · refine Or.inr ⟨Or.inr hxJ, ?_⟩
            rintro rfl
            exact Finset.disjoint_left.mp hdisj haI hxJ
      rwa [← heq]
    · intro hmem
      have hsub : B ∪ (((I : Set α) ∪ (J : Set α)) \ {a}) ⊆
          (B ∪ X) ∪ ((J : Set α) \ {a}) := by
        intro x hx
        rcases hx with hxB | ⟨hxI | hxJ, hxa⟩
        · exact Or.inl (Or.inl hxB)
        · exact Or.inl (Or.inr (hI_sub hxI))
        · exact Or.inr ⟨hxJ, hxa⟩
      exact hJ_ind a haJ (cl.monotone hsub hmem)
  · rw [Finset.coe_union]
    have hBI_sub : cl (B ∪ (I : Set α)) ⊆ cl (B ∪ ((I : Set α) ∪ (J : Set α))) :=
      cl.monotone (Set.union_subset_union_right B Set.subset_union_left)
    have hX_sub : X ⊆ cl (B ∪ ((I : Set α) ∪ (J : Set α))) :=
      Set.Subset.trans hI_span hBI_sub
    have hY_sub : Y ⊆ cl (B ∪ ((I : Set α) ∪ (J : Set α))) := by
      have hsub : (B ∪ X) ∪ (J : Set α) ⊆ cl (B ∪ ((I : Set α) ∪ (J : Set α))) := by
        refine Set.union_subset (Set.union_subset ?_ hX_sub) ?_
        · exact Set.Subset.trans Set.subset_union_left (cl.le_closure _)
        · exact Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
            (cl.le_closure _)
      exact Set.Subset.trans hJ_span (by simpa only [cl.idempotent] using cl.monotone hsub)
    exact Set.union_subset hX_sub hY_sub

/-- Base monotonicity for pregeometry dimension: enlarging the base cannot increase dimension. -/
theorem HasPregeomDim.mono_base_le {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B B' X : Set α} (m : ℕ) (n : ℕ) (hBB' : B ⊆ B')
    (hB : HasPregeomDim cl B X m) (hB' : HasPregeomDim cl B' X n) :
    n ≤ m := by
  obtain ⟨I, hI, rfl⟩ := hB
  obtain ⟨J, hJ, rfl⟩ := hB'
  have hJ_ind : cl.IsIndependentOver B (J : Set α) :=
    fun a ha hmem => hJ.2.1 a ha (cl.monotone (Set.union_subset_union_left _ hBB') hmem)
  exact finset_exchange_card_le hc.2 J I hJ_ind (hJ.1.trans hI.2.2)

/-- Pregeometry algebraic independence: `X` is algebraically independent from `Y` over `B` if
every subset of `X` that is independent over `B` remains independent over `B ∪ Y`. -/
def IsAlgIndepOver (cl : ClosureOperator (Set α)) (X Y B : Set α) : Prop :=
  ∀ I : Set α, cl.IsIndependentOver B I → I ⊆ X → cl.IsIndependentOver (B ∪ Y) I

theorem isAlgIndepOver_self_left (cl : ClosureOperator (Set α)) (B Y : Set α) :
    IsAlgIndepOver cl B Y B := by
  intro I hI hsub a ha
  exact False.elim (hI a ha (cl.le_closure _ (by simp [hsub ha])))

theorem isAlgIndepOver_mono_left {cl : ClosureOperator (Set α)} (X' : Set α) {X Y B : Set α}
    (h : IsAlgIndepOver cl X Y B) (hX : X' ⊆ X) : IsAlgIndepOver cl X' Y B :=
  fun I hI hIX' => h I hI (hIX'.trans hX)

theorem isAlgIndepOver_mono_right {cl : ClosureOperator (Set α)} {X : Set α} (Y' : Set α)
    {Y B : Set α} (h : IsAlgIndepOver cl X Y B) (hY : Y' ⊆ Y) : IsAlgIndepOver cl X Y' B := by
  intro I hI hIX x hx hxmem
  exact h I hI hIX x hx (cl.monotone (by gcongr) hxmem)

theorem isAlgIndepOver_base_mono {cl : ClosureOperator (Set α)} {X Y B : Set α} (B' : Set α)
    (h : IsAlgIndepOver cl X Y B) (hB : B ⊆ B') (hB'Y : B' ⊆ B ∪ Y) :
    IsAlgIndepOver cl X Y B' := by
  intro I hI hIX
  have hIB : cl.IsIndependentOver B I := fun a ha hmem =>
    hI a ha (cl.monotone (Set.union_subset_union hB Set.Subset.rfl) hmem)
  have hEq : B' ∪ Y = B ∪ Y :=
    Set.Subset.antisymm (Set.union_subset hB'Y Set.subset_union_right)
      (Set.union_subset_union hB Set.Subset.rfl)
  rw [hEq]
  exact h I hIB hIX

theorem isAlgIndepOver_trans {cl : ClosureOperator (Set α)} {X : Set α} (Y : Set α) (Z : Set α)
    {B : Set α} (hXY : IsAlgIndepOver cl X Y B) (hXZ : IsAlgIndepOver cl X Z (B ∪ Y)) :
    IsAlgIndepOver cl X (Y ∪ Z) B := by
  intro I hI hIX
  rw [← Set.union_assoc]
  exact hXZ I (hXY I hI hIX) hIX

/-- For finite-dimensional sets, algebraic independence `IsAlgIndepOver cl X Y B` preserves
dimension over `B ∪ Y`. -/
theorem IsAlgIndepOver.dim_eq {cl : ClosureOperator (Set α)}
    (X : Set α) (Y : Set α) {B : Set α} {m : ℕ}
    (hind : IsAlgIndepOver cl X Y B) (hX : HasPregeomDim cl B X m) :
    HasPregeomDim cl (B ∪ Y) X m := by
  obtain ⟨I, ⟨hsub, hindI, hspan⟩, hcard⟩ := hX
  exact ⟨I, ⟨hsub, hind (I : Set α) hindI hsub,
    hspan.trans (cl.monotone (union_subset_union_left _ subset_union_left))⟩, hcard⟩

/-- Conversely, if `dim(X / B ∪ Y) = dim(X / B) = m`, then `X` is algebraically independent
from `Y` over `B`. -/
theorem IsAlgIndepOver.of_dim_eq {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    (X : Set α) (Y : Set α) {B : Set α} {m : ℕ}
    (hX : HasPregeomDim cl B X m) (hXY : HasPregeomDim cl (B ∪ Y) X m) :
    IsAlgIndepOver cl X Y B := by
  intro I hI hIX
  have hexc : cl.HasSteinitzExchange := (ClosureOperator.isPregeometry_def cl ▸ hc).2
  obtain ⟨J, hIJ, hJ⟩ := hc.exists_isBasisOver_superset hIX hI
  rw [ClosureOperator.isBasisOver_iff] at hJ
  obtain ⟨hJX, hJind, hXJ⟩ := hJ
  have ⟨I₀, hI₀, hI₀card⟩ := hX
  rw [ClosureOperator.isBasisOver_iff] at hI₀
  obtain ⟨_, _, hXI₀⟩ := hI₀
  have hJfin : J.Finite := by
    by_contra hJinf
    obtain ⟨F, hFJ, hFcard⟩ := Set.Infinite.exists_subset_card_eq hJinf (m + 1)
    have hFind : cl.IsIndependentOver B (F : Set α) := hJind.mono hFJ
    have hFsub : (F : Set α) ⊆ cl (B ∪ (I₀ : Set α)) := (hFJ.trans hJX).trans hXI₀
    have hle : F.card ≤ I₀.card := finset_exchange_card_le hexc F I₀ hFind hFsub
    omega
  let J_fin : Finset α := hJfin.toFinset
  have hJ_fin_coe : (J_fin : Set α) = J := hJfin.coe_toFinset
  have hJ_dim : HasPregeomDim cl B X J_fin.card :=
    ⟨J_fin, by rw [hJ_fin_coe, ClosureOperator.isBasisOver_iff]; exact ⟨hJX, hJind, hXJ⟩, rfl⟩
  have hJ_card : J_fin.card = m := hJ_dim.unique hexc J_fin.card m hX
  obtain ⟨K, hK⟩ := hc.exists_isBasisOver (B ∪ Y) J
  rw [ClosureOperator.isBasisOver_iff] at hK
  obtain ⟨hKJ, hKind, hJK⟩ := hK
  have hKfin : K.Finite := hJfin.subset hKJ
  let K_fin : Finset α := hKfin.toFinset
  have hK_fin_coe : (K_fin : Set α) = K := hKfin.coe_toFinset
  have hXK : X ⊆ cl ((B ∪ Y) ∪ K) := by
    calc X ⊆ cl (B ∪ J) := hXJ
      _ ⊆ cl (cl ((B ∪ Y) ∪ K)) := by
          apply cl.monotone
          apply Set.union_subset
          · exact (Set.subset_union_left.trans Set.subset_union_left).trans (cl.le_closure _)
          · exact hJK
      _ = cl ((B ∪ Y) ∪ K) := cl.idempotent _
  have hK_dim : HasPregeomDim cl (B ∪ Y) X K_fin.card :=
    ⟨K_fin, by rw [hK_fin_coe, ClosureOperator.isBasisOver_iff]; exact ⟨hKJ.trans hJX, hKind,
        hXK⟩, rfl⟩
  have hK_card : K_fin.card = m := hK_dim.unique hexc K_fin.card m hXY
  have hK_sub_J : K_fin ⊆ J_fin := fun x hx =>
    hJfin.mem_toFinset.2 (hKJ (hKfin.mem_toFinset.1 hx))
  have hKJ_eq : K_fin = J_fin := Finset.eq_of_subset_of_card_le hK_sub_J (by omega)
  have hK_eq_J : K = J := by
    rw [← hK_fin_coe, ← hJ_fin_coe, hKJ_eq]
  rw [hK_eq_J] at hKind
  exact hKind.mono hIJ

/-- Symmetry of algebraic independence for finite-dimensional sets, deduced from the
addition formula for pregeometry dimension. -/
theorem IsAlgIndepOver.symm_of_finiteDim {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    (X : Set α) (Y : Set α) {B : Set α} {m n k : ℕ}
    (hX : HasPregeomDim cl B X m) (hY : HasPregeomDim cl B Y n)
    (hYX : HasPregeomDim cl (B ∪ X) Y k)
    (hind : IsAlgIndepOver cl X Y B) :
    IsAlgIndepOver cl Y X B := by
  have hXY : HasPregeomDim cl (B ∪ Y) X m := hind.dim_eq X Y hX
  have h1 : HasPregeomDim cl B (X ∪ Y) (m + k) := hX.add hc X Y hYX
  have h2 : HasPregeomDim cl B (Y ∪ X) (n + m) := hY.add hc Y X hXY
  rw [Set.union_comm] at h2
  have hmk : m + k = n + m := h1.unique hc.2 (m + k) (n + m) h2
  have hkn : k = n := by omega
  exact IsAlgIndepOver.of_dim_eq hc Y X hY (hkn ▸ hYX)

/-- Singleton dimension lemma: a singleton `{x}` outside `cl B` has pregeometry dimension `1`
over `B`. -/
lemma hasPregeomDim_singleton_of_notMem (cl : ClosureOperator (Set α))
    (B : Set α) (x : α) (hx : x ∉ cl B) :
    HasPregeomDim cl B {x} 1 := by
  refine ⟨{x}, ?_, Finset.card_singleton x⟩
  simp only [Finset.coe_singleton]
  refine ⟨Subset.rfl, ?_, ?_⟩
  · intro y hy
    simp only [mem_singleton_iff] at hy
    subst hy
    simpa only [sdiff_self, union_empty] using hx
  · exact subset_union_right.trans (cl.le_closure _)

/-- Pair dimension lemma: a two-element independent set `{x, y}` has pregeometry dimension `2`
over `B`. -/
lemma hasPregeomDim_pair_of_indep (cl : ClosureOperator (Set α))
    (B : Set α) (x : α) (y : α) (hxy : x ≠ y)
    (hind : cl.IsIndependentOver B ({x, y} : Set α)) :
    HasPregeomDim cl B ({x, y} : Set α) 2 := by
  classical
  refine ⟨{x, y}, ?_, Finset.card_pair hxy⟩
  rw [Finset.coe_pair]
  refine ⟨Subset.rfl, hind, subset_union_right.trans (cl.le_closure _)⟩

/-- Triple dimension lemma: a three-element independent set `{x, y, z}` has pregeometry
dimension `3` over `B`. -/
lemma hasPregeomDim_triple_of_indep (cl : ClosureOperator (Set α))
    (B : Set α) (x : α) (y : α) (z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hind : cl.IsIndependentOver B ({x, y, z} : Set α)) :
    HasPregeomDim cl B ({x, y, z} : Set α) 3 := by
  classical
  refine ⟨{x, y, z}, ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton]
    exact ⟨Subset.rfl, hind, Set.subset_union_right.trans (cl.le_closure _)⟩
  · simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]

end PregeometryDim

/-! ### Section 2: Abstract Group Configurations (Hrushovski Quadrangles) -/

section GroupConfiguration

variable {α : Type*}

/-- An abstract group configuration (Hrushovski quadrangle) of dimensions `(n, m)` over a base
`B` in a closure operator `cl`. The six tuples `(a, b, c, x, y, z)` satisfy the four collinear
dependencies `{a, b, c}`, `{a, x, y}`, `{b, y, z}`, `{c, x, z}` and the standard generic
rank identities `dim(a, b) = 2n`, `dim(a, b, x) = 2n + m`, and pairwise independence of
`x, y, z`. -/
structure GroupConfig (cl : ClosureOperator (Set α)) (B : Set α) (n m : ℕ) where
  /-- First parameter tuple `a` of the group configuration. -/
  a : Set α
  /-- Second parameter tuple `b` of the group configuration. -/
  b : Set α
  /-- Third (composed) parameter tuple `c` of the group configuration. -/
  c : Set α
  /-- First point tuple `x` of the group configuration. -/
  x : Set α
  /-- Second point tuple `y` (image of `x` under `a`). -/
  y : Set α
  /-- Third point tuple `z` (image of `y` under `b` and of `x` under `c`). -/
  z : Set α
  dim_a : HasPregeomDim cl B a n
  dim_b : HasPregeomDim cl B b n
  dim_c : HasPregeomDim cl B c n
  dim_x : HasPregeomDim cl B x m
  dim_y : HasPregeomDim cl B y m
  dim_z : HasPregeomDim cl B z m
  c_in_ab : c ⊆ cl (B ∪ a ∪ b)
  b_in_ac : b ⊆ cl (B ∪ a ∪ c)
  a_in_bc : a ⊆ cl (B ∪ b ∪ c)
  y_in_ax : y ⊆ cl (B ∪ a ∪ x)
  x_in_ay : x ⊆ cl (B ∪ a ∪ y)
  z_in_by : z ⊆ cl (B ∪ b ∪ y)
  y_in_bz : y ⊆ cl (B ∪ b ∪ z)
  z_in_cx : z ⊆ cl (B ∪ c ∪ x)
  x_in_cz : x ⊆ cl (B ∪ c ∪ z)
  dim_ab : HasPregeomDim cl B (a ∪ b) (n + n)
  dim_abx : HasPregeomDim cl B (a ∪ b ∪ x) (n + n + m)
  dim_xy : HasPregeomDim cl B (x ∪ y) (m + m)
  dim_yz : HasPregeomDim cl B (y ∪ z) (m + m)
  dim_xz : HasPregeomDim cl B (x ∪ z) (m + m)

/-- A group configuration is minimal (a quadrangle of uniform rank `n`) if `n = m` and each
of `a, b, c` is also algebraic over the corresponding pair from `{x, y, z}`. -/
def GroupConfig.IsMinimal {cl : ClosureOperator (Set α)} {B : Set α} {n : ℕ}
    (G : GroupConfig cl B n n) : Prop :=
  G.a ⊆ cl (B ∪ G.x ∪ G.y) ∧ G.b ⊆ cl (B ∪ G.y ∪ G.z) ∧ G.c ⊆ cl (B ∪ G.x ∪ G.z)

/-- Helper: algebraic containment `Z ⊆ cl (B ∪ X ∪ Y)` is preserved under interalgebraicity. -/
lemma subset_cl_union_of_isInteralgebraic (cl : ClosureOperator (Set α))
    {B X X' Y Y' Z Z' : Set α}
    (hX : IsInteralgebraic cl B X X') (hY : IsInteralgebraic cl B Y Y')
    (hZ : IsInteralgebraic cl B Z Z') (hsub : Z ⊆ cl (B ∪ X ∪ Y)) :
    Z' ⊆ cl (B ∪ X' ∪ Y') := by
  have hXY : cl (B ∪ X ∪ Y) = cl (B ∪ X' ∪ Y') := by
    have h := isInteralgebraic_union cl hX hY
    simpa only [IsInteralgebraic, Set.union_assoc] using h
  have hBZ : B ∪ Z ⊆ cl (B ∪ X' ∪ Y') := by
    refine Set.union_subset ?_ (hXY ▸ hsub)
    exact (Set.subset_union_left.trans Set.subset_union_left).trans (cl.le_closure _)
  have hcl : cl (B ∪ Z) ⊆ cl (B ∪ X' ∪ Y') :=
    (cl.monotone hBZ).trans (cl.idempotent _).le
  exact (Set.subset_union_right.trans (cl.le_closure _)).trans (hZ ▸ hcl)

/-- The entire six-tuple of a group configuration is contained in the closure of `(a, b, x)`. -/
theorem GroupConfig.closure_all_eq_abx {cl : ClosureOperator (Set α)} {B : Set α} {n m : ℕ}
    (G : GroupConfig cl B n m) :
    cl (B ∪ (G.a ∪ G.b ∪ G.c ∪ G.x ∪ G.y ∪ G.z)) = cl (B ∪ (G.a ∪ G.b ∪ G.x)) := by
  apply Subset.antisymm
  · refine (cl.monotone ?_).trans (cl.idempotent _).le
    have hc : G.c ⊆ cl (B ∪ (G.a ∪ G.b ∪ G.x)) :=
      G.c_in_ab.trans (cl.monotone (by intro t ht; simp only [mem_union] at ht ⊢; tauto))
    have hy : G.y ⊆ cl (B ∪ (G.a ∪ G.b ∪ G.x)) :=
      G.y_in_ax.trans (cl.monotone (by intro t ht; simp only [mem_union] at ht ⊢; tauto))
    have hz : G.z ⊆ cl (B ∪ (G.a ∪ G.b ∪ G.x)) := by
      refine G.z_in_by.trans ((cl.monotone ?_).trans (cl.idempotent _).le)
      intro t ht
      simp only [mem_union] at ht
      rcases ht with (ht | ht) | ht
      · exact cl.le_closure _ (Or.inl ht)
      · exact cl.le_closure _ (Or.inr (Or.inl (Or.inr ht)))
      · exact hy ht
    intro t ht
    simp only [mem_union] at ht
    rcases ht with ht | (((((ht | ht) | ht) | ht) | ht) | ht)
    · exact cl.le_closure _ (Or.inl ht)
    · exact cl.le_closure _ (Or.inr (Or.inl (Or.inl ht)))
    · exact cl.le_closure _ (Or.inr (Or.inl (Or.inr ht)))
    · exact hc ht
    · exact cl.le_closure _ (Or.inr (Or.inr ht))
    · exact hy ht
    · exact hz ht
  · exact cl.monotone (by intro t ht; simp only [mem_union] at ht ⊢; tauto)

/-- The total pregeometry dimension of a group configuration of dimensions `(n, m)` is
`2n + m`. -/
theorem GroupConfig.dim_all {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    HasPregeomDim cl B (G.a ∪ G.b ∪ G.c ∪ G.x ∪ G.y ∪ G.z) (n + n + m)
        := G.dim_abx.of_closure_eq hc _ G.closure_all_eq_abx.symm

/-- The collinear triple `(a, b, c)` has pregeometry dimension `2n`. -/
theorem GroupConfig.dim_abc {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    HasPregeomDim cl B (G.a ∪ G.b ∪ G.c) (n + n) := by
  refine G.dim_ab.of_closure_eq hc (G.a ∪ G.b ∪ G.c) ?_
  apply le_antisymm
  · exact cl.monotone (Set.union_subset_union_right B Set.subset_union_left)
  · calc
      cl (B ∪ (G.a ∪ G.b ∪ G.c))
          ⊆ cl (cl (B ∪ (G.a ∪ G.b))) := by
            apply cl.monotone
            rw [← Set.union_assoc]
            refine Set.union_subset (cl.le_closure _) ?_
            rw [← Set.union_assoc]
            exact G.c_in_ab
      _ = cl (B ∪ (G.a ∪ G.b)) := cl.idempotent _

lemma GroupConfig.closure_ac_eq_ab {cl : ClosureOperator (Set α)} {B : Set α} {n m : ℕ}
    (G : GroupConfig cl B n m) :
    cl (B ∪ (G.a ∪ G.c)) = cl (B ∪ (G.a ∪ G.b)) := by
  refine (isInteralgebraic_iff_subset cl B (G.a ∪ G.c) (G.a ∪ G.b)).2 ⟨?_, ?_⟩
  · refine Set.union_subset
      ((Set.subset_union_left.trans Set.subset_union_right).trans (cl.le_closure _)) ?_
    rw [← Set.union_assoc]
    exact G.c_in_ab
  · refine Set.union_subset
      ((Set.subset_union_left.trans Set.subset_union_right).trans (cl.le_closure _)) ?_
    rw [← Set.union_assoc]
    exact G.b_in_ac

lemma GroupConfig.closure_acy_eq_abx {cl : ClosureOperator (Set α)} {B : Set α} {n m : ℕ}
    (G : GroupConfig cl B n m) :
    cl (B ∪ (G.a ∪ G.c ∪ G.y)) = cl (B ∪ (G.a ∪ G.b ∪ G.x)) := by
  apply le_antisymm
  · refine (cl.monotone ?_).trans (cl.idempotent _).le
    refine union_subset ?_ (union_subset (union_subset ?_ ?_) ?_)
    · exact subset_union_left.trans (cl.le_closure _)
    · exact ((subset_union_left.trans subset_union_left).trans subset_union_right).trans
        (cl.le_closure _)
    · refine G.c_in_ab.trans (cl.monotone ?_)
      intro u hu
      simp only [mem_union] at hu ⊢
      tauto
    · refine G.y_in_ax.trans (cl.monotone ?_)
      intro u hu
      simp only [mem_union] at hu ⊢
      tauto
  · refine (cl.monotone ?_).trans (cl.idempotent _).le
    refine union_subset ?_ (union_subset (union_subset ?_ ?_) ?_)
    · exact subset_union_left.trans (cl.le_closure _)
    · exact ((subset_union_left.trans subset_union_left).trans subset_union_right).trans
        (cl.le_closure _)
    · refine G.b_in_ac.trans (cl.monotone ?_)
      intro u hu
      simp only [mem_union] at hu ⊢
      tauto
    · refine G.x_in_ay.trans (cl.monotone ?_)
      intro u hu
      simp only [mem_union] at hu ⊢
      tauto

/-- Interalgebraicity invariance: replacing each of the six tuples of a group configuration by
an interalgebraic tuple over `B` yields another group configuration of the same dimensions. -/
@[nolint defsWithUnderscore]
def GroupConfig.of_isInteralgebraic {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m)
    {a' b' c' x' y' z' : Set α}
    (ha : IsInteralgebraic cl B G.a a') (hb : IsInteralgebraic cl B G.b b')
    (hc' : IsInteralgebraic cl B G.c c') (hx : IsInteralgebraic cl B G.x x')
    (hy : IsInteralgebraic cl B G.y y') (hz : IsInteralgebraic cl B G.z z') :
    GroupConfig cl B n m where
  a := a'
  b := b'
  c := c'
  x := x'
  y := y'
  z := z'
  dim_a := G.dim_a.of_isInteralgebraic hc a' ha
  dim_b := G.dim_b.of_isInteralgebraic hc b' hb
  dim_c := G.dim_c.of_isInteralgebraic hc c' hc'
  dim_x := G.dim_x.of_isInteralgebraic hc x' hx
  dim_y := G.dim_y.of_isInteralgebraic hc y' hy
  dim_z := G.dim_z.of_isInteralgebraic hc z' hz
  c_in_ab := subset_cl_union_of_isInteralgebraic cl ha hb hc' G.c_in_ab
  b_in_ac := subset_cl_union_of_isInteralgebraic cl ha hc' hb G.b_in_ac
  a_in_bc := subset_cl_union_of_isInteralgebraic cl hb hc' ha G.a_in_bc
  y_in_ax := subset_cl_union_of_isInteralgebraic cl ha hx hy G.y_in_ax
  x_in_ay := subset_cl_union_of_isInteralgebraic cl ha hy hx G.x_in_ay
  z_in_by := subset_cl_union_of_isInteralgebraic cl hb hy hz G.z_in_by
  y_in_bz := subset_cl_union_of_isInteralgebraic cl hb hz hy G.y_in_bz
  z_in_cx := subset_cl_union_of_isInteralgebraic cl hc' hx hz G.z_in_cx
  x_in_cz := subset_cl_union_of_isInteralgebraic cl hc' hz hx G.x_in_cz
  dim_ab := G.dim_ab.of_isInteralgebraic hc (a' ∪ b') (isInteralgebraic_union cl ha hb)
  dim_abx := G.dim_abx.of_isInteralgebraic hc (a' ∪ b' ∪ x')
    (isInteralgebraic_union cl (isInteralgebraic_union cl ha hb) hx)
  dim_xy := G.dim_xy.of_isInteralgebraic hc (x' ∪ y') (isInteralgebraic_union cl hx hy)
  dim_yz := G.dim_yz.of_isInteralgebraic hc (y' ∪ z') (isInteralgebraic_union cl hy hz)
  dim_xz := G.dim_xz.of_isInteralgebraic hc (x' ∪ z') (isInteralgebraic_union cl hx hz)

/-- Quadrangle involution symmetry: swapping `b ↔ c` and `x ↔ y` preserves group
configurations. -/
def GroupConfig.swapXY {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    GroupConfig cl B n m where
  a := G.a
  b := G.c
  c := G.b
  x := G.y
  y := G.x
  z := G.z
  dim_a := G.dim_a
  dim_b := G.dim_c
  dim_c := G.dim_b
  dim_x := G.dim_y
  dim_y := G.dim_x
  dim_z := G.dim_z
  c_in_ab := G.b_in_ac
  b_in_ac := G.c_in_ab
  a_in_bc := by
    simpa only [union_assoc, union_comm G.c G.b] using G.a_in_bc
  y_in_ax := G.x_in_ay
  x_in_ay := G.y_in_ax
  z_in_by := G.z_in_cx
  y_in_bz := G.x_in_cz
  z_in_cx := G.z_in_by
  x_in_cz := G.y_in_bz
  dim_ab := G.dim_ab.of_closure_eq hc (G.a ∪ G.c) G.closure_ac_eq_ab.symm
  dim_abx := G.dim_abx.of_closure_eq hc (G.a ∪ G.c ∪ G.y) G.closure_acy_eq_abx.symm
  dim_xy := by simpa only [union_comm] using G.dim_xy
  dim_yz := G.dim_xz
  dim_xz := G.dim_yz

/-- Forward direction: a group `G` whose multiplication and inversion are `cl`-algebraic over
a base `B` turns any independent generic triple `(a, b, x)` into a minimal group configuration
`(a, b, b * a, x, a * x, (b * a) * x)` of dimension `(1, 1)`. -/
theorem GroupConfig.of_groupAction {G : Type*} [Group G]
    (cl : ClosureOperator (Set G)) (hc : cl.IsPregeometry) (B : Set G)
    (hmul : ∀ g h : G, g * h ∈ cl (B ∪ {g, h}))
    (hinv : ∀ g : G, g⁻¹ ∈ cl (B ∪ {g}))
    {a b x : G}
    (hind : cl.IsIndependentOver B ({a, b, x} : Set G))
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    ∃ cfg : GroupConfig cl B 1 1,
      cfg.a = {a} ∧ cfg.b = {b} ∧ cfg.c = {b * a} ∧
      cfg.x = {x} ∧ cfg.y = {a * x} ∧ cfg.z = {(b * a) * x} ∧
      cfg.IsMinimal := by
  have cl_eq : ∀ {S T : Set G}, S ⊆ cl T → T ⊆ cl S → cl S = cl T := by
    intro S T h1 h2
    refine Subset.antisymm ?_ ?_
    · calc cl S ⊆ cl (cl T) := cl.monotone h1
        _ = cl T := cl.idempotent T
    · calc cl T ⊆ cl (cl S) := cl.monotone h2
        _ = cl S := cl.idempotent S
  have mul_mem : ∀ {S : Set G} {g h : G}, B ⊆ S → g ∈ cl S → h ∈ cl S → g * h ∈ cl S := by
    intro S g h hBS hg hh
    have hsub : B ∪ {g, h} ⊆ cl S :=
      union_subset (hBS.trans (cl.le_closure S)) (insert_subset hg (singleton_subset_iff.mpr hh))
    exact cl.idempotent S ▸ cl.monotone hsub (hmul g h)
  have inv_mem : ∀ {S : Set G} {g : G}, B ⊆ S → g ∈ cl S → g⁻¹ ∈ cl S := by
    intro S g hBS hg
    have hsub : B ∪ {g} ⊆ cl S :=
      union_subset (hBS.trans (cl.le_closure S)) (singleton_subset_iff.mpr hg)
    exact cl.idempotent S ▸ cl.monotone hsub (hinv g)
  have sub_B : ∀ u v : G, B ⊆ B ∪ {u} ∪ {v} := fun _ _ =>
    subset_union_left.trans subset_union_left
  have mem_l : ∀ u v : G, u ∈ cl (B ∪ {u} ∪ {v}) := fun _ _ =>
    cl.le_closure _ (Or.inl (Or.inr rfl))
  have mem_r : ∀ u v : G, v ∈ cl (B ∪ {u} ∪ {v}) := fun _ _ =>
    cl.le_closure _ (Or.inr rfl)
  have ha_ind : a ∉ cl (B ∪ {b, x}) := fun h =>
    hind a (by simp) (cl.monotone (union_subset_union_right B (by
      rintro u (rfl | rfl)
      · exact ⟨by simp, hab.symm⟩
      · exact ⟨by simp, hax.symm⟩)) h)
  have hb_ind : b ∉ cl (B ∪ {a, x}) := fun h =>
    hind b (by simp) (cl.monotone (union_subset_union_right B (by
      rintro u (rfl | rfl)
      · exact ⟨by simp, hab⟩
      · exact ⟨by simp, hbx.symm⟩)) h)
  have hx_ind : x ∉ cl (B ∪ {a, b}) := fun h =>
    hind x (by simp) (cl.monotone (union_subset_union_right B (by
      rintro u (rfl | rfl)
      · exact ⟨by simp, hax⟩
      · exact ⟨by simp, hbx⟩)) h)
  have ha_not : a ∉ cl B := fun h => ha_ind (cl.monotone subset_union_left h)
  have hb_not : b ∉ cl B := fun h => hb_ind (cl.monotone subset_union_left h)
  have hx_not : x ∉ cl B := fun h => hx_ind (cl.monotone subset_union_left h)
  have hc_not : b * a ∉ cl B := by
    intro h
    have hba : b * a ∈ cl (B ∪ {a, x}) := cl.monotone subset_union_left h
    have ha' : a ∈ cl (B ∪ {a, x}) := cl.le_closure _ (Or.inr (Or.inl rfl))
    have hb' : b ∈ cl (B ∪ {a, x}) := by
      simpa only [mul_inv_cancel_right] using
        mul_mem subset_union_left hba (inv_mem subset_union_left ha')
    exact hb_ind hb'
  have hy_not : a * x ∉ cl B := by
    intro h
    have hax' : a * x ∈ cl (B ∪ {b, x}) := cl.monotone subset_union_left h
    have hx' : x ∈ cl (B ∪ {b, x}) := cl.le_closure _ (Or.inr (Or.inr rfl))
    have ha' : a ∈ cl (B ∪ {b, x}) := by
      simpa only [mul_inv_cancel_right] using
        mul_mem subset_union_left hax' (inv_mem subset_union_left hx')
    exact ha_ind ha'
  have hz_not : b * a * x ∉ cl B := by
    intro h
    have hbax : b * a * x ∈ cl (B ∪ {a, x}) := cl.monotone subset_union_left h
    have ha' : a ∈ cl (B ∪ {a, x}) := cl.le_closure _ (Or.inr (Or.inl rfl))
    have hx' : x ∈ cl (B ∪ {a, x}) := cl.le_closure _ (Or.inr (Or.inr rfl))
    have hax' : a * x ∈ cl (B ∪ {a, x}) := mul_mem subset_union_left ha' hx'
    have hb' : b ∈ cl (B ∪ {a, x}) := by
      simpa [mul_assoc] using
        mul_mem subset_union_left hbax (inv_mem subset_union_left hax')
    exact hb_ind hb'
  have indep_pair : ∀ {u v : G}, u ≠ v → u ∉ cl (B ∪ {v}) → v ∉ cl (B ∪ {u}) →
      cl.IsIndependentOver B ({u, v} : Set G) := by
    intro u v huv hu hv w hw
    rcases hw with rfl | rfl
    · refine fun h => hu (cl.monotone (union_subset_union_right B ?_) h)
      rintro _ ⟨rfl | rfl, ht⟩
      · exact (ht rfl).elim
      · rfl
    · refine fun h => hv (cl.monotone (union_subset_union_right B ?_) h)
      rintro _ ⟨rfl | rfl, ht⟩
      · rfl
      · exact (ht rfl).elim
  have dim_ab : HasPregeomDim cl B ({a} ∪ {b}) (1 + 1) := by
    rw [singleton_union]
    exact hasPregeomDim_pair_of_indep cl B a b hab (indep_pair hab
      (fun ha => ha_ind (cl.monotone (union_subset_union_right B (by simp)) ha))
      (fun hb => hb_ind (cl.monotone (union_subset_union_right B (by simp)) hb)))
  have dim_abx : HasPregeomDim cl B ({a} ∪ {b} ∪ {x}) (1 + 1 + 1) := by
    rw [union_assoc, singleton_union, singleton_union]
    exact hasPregeomDim_triple_of_indep cl B a b x hab hax hbx hind
  have dim_xy : HasPregeomDim cl B ({x} ∪ {a * x}) (1 + 1) := by
    have hax_dim : HasPregeomDim cl B ({a, x} : Set G) (1 + 1) :=
      hasPregeomDim_pair_of_indep cl B a x hax (indep_pair hax
        (fun ha => ha_ind (cl.monotone (union_subset_union_right B (by simp)) ha))
        (fun hx => hx_ind (cl.monotone (union_subset_union_right B (by simp)) hx)))
    refine hax_dim.of_closure_eq hc ({x} ∪ {a * x}) (cl_eq ?_ ?_)
    · refine union_subset (subset_union_left.trans (cl.le_closure _))
        (insert_subset ?_ (singleton_subset_iff.mpr (cl.le_closure _ (Or.inr (Or.inl rfl)))))
      have hx' : x ∈ cl (B ∪ ({x} ∪ {a * x})) := cl.le_closure _ (Or.inr (Or.inl rfl))
      have hax' : a * x ∈ cl (B ∪ ({x} ∪ {a * x})) := cl.le_closure _ (Or.inr (Or.inr rfl))
      simpa only [mul_inv_cancel_right] using
        mul_mem subset_union_left hax' (inv_mem subset_union_left hx')
    · refine union_subset (subset_union_left.trans (cl.le_closure _))
        (union_subset (singleton_subset_iff.mpr (cl.le_closure _ (Or.inr (Or.inr rfl))))
          (singleton_subset_iff.mpr ?_))
      exact mul_mem subset_union_left
        (cl.le_closure _ (Or.inr (Or.inl rfl)))
        (cl.le_closure _ (Or.inr (Or.inr rfl)))
  have dim_yz : HasPregeomDim cl B ({a * x} ∪ {b * a * x}) (1 + 1) := by
    have hb_not_ax : b ∉ cl (B ∪ {a * x}) := by
      intro hb
      have hsub : B ∪ {a * x} ⊆ cl (B ∪ {a, x}) := by
        refine union_subset (subset_union_left.trans (cl.le_closure _)) ?_
        rw [singleton_subset_iff]
        exact mul_mem subset_union_left
          (cl.le_closure _ (Or.inr (Or.inl rfl)))
          (cl.le_closure _ (Or.inr (Or.inr rfl)))
      exact hb_ind (cl.idempotent _ ▸ cl.monotone hsub hb)
    have hax_not_b : a * x ∉ cl (B ∪ {b}) := by
      intro hax'
      have hax'' : a * x ∈ cl (B ∪ {b, x}) :=
        cl.monotone (union_subset_union_right B (by simp)) hax'
      have hx' : x ∈ cl (B ∪ {b, x}) := cl.le_closure _ (Or.inr (Or.inr rfl))
      have ha' : a ∈ cl (B ∪ {b, x}) := by
        simpa only [mul_inv_cancel_right] using
          mul_mem subset_union_left hax'' (inv_mem subset_union_left hx')
      exact ha_ind ha'
    have hne : b ≠ a * x := fun h => hb_not_ax (h ▸ cl.le_closure _ (Or.inr rfl))
    have hdim : HasPregeomDim cl B ({b, a * x} : Set G) (1 + 1) :=
      hasPregeomDim_pair_of_indep cl B b (a * x) hne (indep_pair hne hb_not_ax hax_not_b)
    refine hdim.of_closure_eq hc ({a * x} ∪ {b * a * x}) (cl_eq ?_ ?_)
    · refine union_subset (subset_union_left.trans (cl.le_closure _))
        (insert_subset ?_ (singleton_subset_iff.mpr (cl.le_closure _ (Or.inr (Or.inl rfl)))))
      have hax' : a * x ∈ cl (B ∪ ({a * x} ∪ {b * a * x})) :=
        cl.le_closure _ (Or.inr (Or.inl rfl))
      have hbax' : b * a * x ∈ cl (B ∪ ({a * x} ∪ {b * a * x})) :=
        cl.le_closure _ (Or.inr (Or.inr rfl))
      simpa [mul_assoc] using
        mul_mem subset_union_left hbax' (inv_mem subset_union_left hax')
    · refine union_subset (subset_union_left.trans (cl.le_closure _))
        (union_subset (singleton_subset_iff.mpr (cl.le_closure _ (Or.inr (Or.inr rfl))))
          (singleton_subset_iff.mpr ?_))
      have hb' : b ∈ cl (B ∪ {b, a * x}) := cl.le_closure _ (Or.inr (Or.inl rfl))
      have hax' : a * x ∈ cl (B ∪ {b, a * x}) := cl.le_closure _ (Or.inr (Or.inr rfl))
      simpa only [mul_assoc] using mul_mem subset_union_left hb' hax'
  have dim_xz : HasPregeomDim cl B ({x} ∪ {b * a * x}) (1 + 1) := by
    have hx_not_ba : x ∉ cl (B ∪ {b * a}) := by
      intro hx
      have hsub : B ∪ {b * a} ⊆ cl (B ∪ {a, b}) := by
        refine union_subset (subset_union_left.trans (cl.le_closure _)) ?_
        rw [singleton_subset_iff]
        exact mul_mem subset_union_left
          (cl.le_closure _ (Or.inr (Or.inr rfl)))
          (cl.le_closure _ (Or.inr (Or.inl rfl)))
      exact hx_ind (cl.idempotent _ ▸ cl.monotone hsub hx)
    have hba_not_x : b * a ∉ cl (B ∪ {x}) := by
      intro hba
      have hba' : b * a ∈ cl (B ∪ {a, x}) :=
        cl.monotone (union_subset_union_right B (by simp)) hba
      have ha' : a ∈ cl (B ∪ {a, x}) := cl.le_closure _ (Or.inr (Or.inl rfl))
      have hb' : b ∈ cl (B ∪ {a, x}) := by
        simpa only [mul_inv_cancel_right] using
          mul_mem subset_union_left hba' (inv_mem subset_union_left ha')
      exact hb_ind hb'
    have hne : x ≠ b * a := fun h => hx_not_ba (h ▸ cl.le_closure _ (Or.inr rfl))
    have hdim : HasPregeomDim cl B ({x, b * a} : Set G) (1 + 1) :=
      hasPregeomDim_pair_of_indep cl B x (b * a) hne (indep_pair hne hx_not_ba hba_not_x)
    refine hdim.of_closure_eq hc ({x} ∪ {b * a * x}) (cl_eq ?_ ?_)
    · refine union_subset (subset_union_left.trans (cl.le_closure _))
        (insert_subset (cl.le_closure _ (Or.inr (Or.inl rfl))) (singleton_subset_iff.mpr ?_))
      have hx' : x ∈ cl (B ∪ ({x} ∪ {b * a * x})) :=
        cl.le_closure _ (Or.inr (Or.inl rfl))
      have hbax' : b * a * x ∈ cl (B ∪ ({x} ∪ {b * a * x})) :=
        cl.le_closure _ (Or.inr (Or.inr rfl))
      simpa only [mul_inv_cancel_right] using
        mul_mem subset_union_left hbax' (inv_mem subset_union_left hx')
    · refine union_subset (subset_union_left.trans (cl.le_closure _))
        (union_subset (singleton_subset_iff.mpr (cl.le_closure _ (Or.inr (Or.inl rfl))))
          (singleton_subset_iff.mpr ?_))
      exact mul_mem subset_union_left
        (cl.le_closure _ (Or.inr (Or.inr rfl)))
        (cl.le_closure _ (Or.inr (Or.inl rfl)))
  refine ⟨{
    a := {a}
    b := {b}
    c := {b * a}
    x := {x}
    y := {a * x}
    z := {(b * a) * x}
    dim_a := hasPregeomDim_singleton_of_notMem cl B a ha_not
    dim_b := hasPregeomDim_singleton_of_notMem cl B b hb_not
    dim_c := hasPregeomDim_singleton_of_notMem cl B (b * a) hc_not
    dim_x := hasPregeomDim_singleton_of_notMem cl B x hx_not
    dim_y := hasPregeomDim_singleton_of_notMem cl B (a * x) hy_not
    dim_z := hasPregeomDim_singleton_of_notMem cl B ((b * a) * x) hz_not
    c_in_ab := singleton_subset_iff.mpr (mul_mem (sub_B a b) (mem_r a b) (mem_l a b))
    b_in_ac := singleton_subset_iff.mpr (by
      simpa only [mul_inv_cancel_right] using
        mul_mem (sub_B a (b * a)) (mem_r a (b * a)) (inv_mem (sub_B a (b * a)) (mem_l a (b * a))))
    a_in_bc := singleton_subset_iff.mpr (by
      simpa only [inv_mul_cancel_left] using
        mul_mem (sub_B b (b * a)) (inv_mem (sub_B b (b * a)) (mem_l b (b * a))) (mem_r b (b * a)))
    y_in_ax := singleton_subset_iff.mpr (mul_mem (sub_B a x) (mem_l a x) (mem_r a x))
    x_in_ay := singleton_subset_iff.mpr (by
      simpa only [inv_mul_cancel_left] using
        mul_mem (sub_B a (a * x)) (inv_mem (sub_B a (a * x)) (mem_l a (a * x))) (mem_r a (a * x)))
    z_in_by := singleton_subset_iff.mpr (by
      simpa only [mul_assoc] using mul_mem (sub_B b (a * x)) (mem_l b (a * x)) (mem_r b (a * x)))
    y_in_bz := singleton_subset_iff.mpr (by
      simpa only [mul_assoc, inv_mul_cancel_left] using
        mul_mem (sub_B b (b * a * x))
          (inv_mem (sub_B b (b * a * x)) (mem_l b (b * a * x))) (mem_r b (b * a * x)))
    z_in_cx := singleton_subset_iff.mpr
      (mul_mem (sub_B (b * a) x) (mem_l (b * a) x) (mem_r (b * a) x))
    x_in_cz := singleton_subset_iff.mpr (by
      simpa only [inv_mul_cancel_left] using
        mul_mem (sub_B (b * a) (b * a * x))
          (inv_mem (sub_B (b * a) (b * a * x)) (mem_l (b * a) (b * a * x)))
          (mem_r (b * a) (b * a * x)))
    dim_ab := dim_ab
    dim_abx := dim_abx
    dim_xy := dim_xy
    dim_yz := dim_yz
    dim_xz := dim_xz
  }, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact singleton_subset_iff.mpr (by
      simpa only [mul_inv_cancel_right] using
        mul_mem (sub_B x (a * x)) (mem_r x (a * x)) (inv_mem (sub_B x (a * x)) (mem_l x (a * x))))
  · exact singleton_subset_iff.mpr (by
      simpa [mul_assoc] using
        mul_mem (sub_B (a * x) (b * a * x))
          (mem_r (a * x) (b * a * x))
          (inv_mem (sub_B (a * x) (b * a * x)) (mem_l (a * x) (b * a * x))))
  · exact singleton_subset_iff.mpr (by
      simpa only [mul_inv_cancel_right] using
        mul_mem (sub_B x (b * a * x))
          (mem_r x (b * a * x))
          (inv_mem (sub_B x (b * a * x)) (mem_l x (b * a * x))))

end GroupConfiguration

/-! ### Section 3: Generic Partial Bijections and the Germ Group -/

section GermGroup

variable {X : Type*}

/-- A generic partial bijection with respect to a filter `ℱ` on `X`: a pair of maps
`(toFun, invFun)` preserving `ℱ` that are mutually inverse `ℱ`-almost everywhere. -/
structure GenericEquiv (ℱ : Filter X) where
  /-- Forward map of the generic partial bijection. -/
  toFun : X → X
  /-- Inverse map of the generic partial bijection. -/
  invFun : X → X
  tendsto_toFun : Tendsto toFun ℱ ℱ
  tendsto_invFun : Tendsto invFun ℱ ℱ
  left_inv : ∀ᶠ x in ℱ, invFun (toFun x) = x
  right_inv : ∀ᶠ x in ℱ, toFun (invFun x) = x

namespace GenericEquiv

variable {ℱ : Filter X}

/-- The identity generic bijection. -/
def refl (ℱ : Filter X) : GenericEquiv ℱ where
  toFun := id
  invFun := id
  tendsto_toFun := tendsto_id
  tendsto_invFun := tendsto_id
  left_inv := Eventually.of_forall fun _ => rfl
  right_inv := Eventually.of_forall fun _ => rfl

/-- The inverse of a generic bijection. -/
def symm (e : GenericEquiv ℱ) : GenericEquiv ℱ where
  toFun := e.invFun
  invFun := e.toFun
  tendsto_toFun := e.tendsto_invFun
  tendsto_invFun := e.tendsto_toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

lemma comp_left_inv (e1 : GenericEquiv ℱ) (e2 : GenericEquiv ℱ) :
    ∀ᶠ x in ℱ, (e2.invFun ∘ e1.invFun) ((e1.toFun ∘ e2.toFun) x) = x := by
  filter_upwards [e2.tendsto_toFun.eventually e1.left_inv, e2.left_inv] with x hx1 hx2
  simp only [Function.comp_apply, hx1, hx2]

lemma comp_right_inv (e1 : GenericEquiv ℱ) (e2 : GenericEquiv ℱ) :
    ∀ᶠ x in ℱ, (e1.toFun ∘ e2.toFun) ((e2.invFun ∘ e1.invFun) x) = x := by
  filter_upwards [e1.tendsto_invFun.eventually e2.right_inv, e1.right_inv] with x hx2 hx1
  simp only [Function.comp_apply, hx2, hx1]

/-- Composition of generic bijections: `(e1.comp e2).toFun = e1.toFun ∘ e2.toFun`. -/
def comp (e1 e2 : GenericEquiv ℱ) : GenericEquiv ℱ where
  toFun := e1.toFun ∘ e2.toFun
  invFun := e2.invFun ∘ e1.invFun
  tendsto_toFun := e1.tendsto_toFun.comp e2.tendsto_toFun
  tendsto_invFun := e2.tendsto_invFun.comp e1.tendsto_invFun
  left_inv := comp_left_inv e1 e2
  right_inv := comp_right_inv e1 e2

/-- Two generic bijections agreeing `ℱ`-almost everywhere have inverses agreeing
`ℱ`-almost everywhere. -/
lemma invFun_eventuallyEq (e1 : GenericEquiv ℱ) (e2 : GenericEquiv ℱ)
    (h : e1.toFun =ᶠ[ℱ] e2.toFun) :
    e1.invFun =ᶠ[ℱ] e2.invFun := by
  filter_upwards [e2.tendsto_invFun.eventually h, e2.tendsto_invFun.eventually e1.left_inv,
    e2.right_inv] with x hx1 hx2 hx3
  calc
    e1.invFun x = e1.invFun (e2.toFun (e2.invFun x)) := by rw [hx3]
    _ = e1.invFun (e1.toFun (e2.invFun x)) := by rw [hx1]
    _ = e2.invFun x := hx2

/-- Germ equivalence of generic bijections: agreement on a set in `ℱ`. -/
def setoid (ℱ : Filter X) : Setoid (GenericEquiv ℱ) where
  r e1 e2 := e1.toFun =ᶠ[ℱ] e2.toFun
  iseqv := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

lemma comp_congr (e1 : GenericEquiv ℱ) (e1' : GenericEquiv ℱ)
    (e2 : GenericEquiv ℱ) (e2' : GenericEquiv ℱ)
    (h1 : e1.toFun =ᶠ[ℱ] e1'.toFun) (h2 : e2.toFun =ᶠ[ℱ] e2'.toFun) :
    (e1.comp e2).toFun =ᶠ[ℱ] (e1'.comp e2').toFun := by
  filter_upwards [e2.tendsto_toFun.eventually h1, h2] with x hx1 hx2
  dsimp only [comp, Function.comp_apply]
  rw [hx1, hx2]

end GenericEquiv

/-- The germ group `GermEquiv ℱ` of `ℱ`-generic partial bijections modulo agreement on a set
in `ℱ`. -/
def GermEquiv (ℱ : Filter X) : Type _ :=
  Quotient (GenericEquiv.setoid ℱ)

namespace GermEquiv

variable {ℱ : Filter X}

/-- Quotient map from `GenericEquiv ℱ` to `GermEquiv ℱ`. -/
def mk (e : GenericEquiv ℱ) : GermEquiv ℱ :=
  Quotient.mk (GenericEquiv.setoid ℱ) e

lemma mk_eq_iff {e1 e2 : GenericEquiv ℱ} :
    mk e1 = mk e2 ↔ e1.toFun =ᶠ[ℱ] e2.toFun :=
  Quotient.eq (r := GenericEquiv.setoid ℱ)

instance : One (GermEquiv ℱ) := ⟨mk (GenericEquiv.refl ℱ)⟩

instance : Mul (GermEquiv ℱ) :=
  ⟨Quotient.lift₂ (fun e1 e2 => mk (e1.comp e2)) fun e1 e2 e1' e2' h1 h2 =>
    mk_eq_iff.mpr (GenericEquiv.comp_congr e1 e1' e2 e2' h1 h2)⟩

instance : Inv (GermEquiv ℱ) :=
  ⟨Quotient.lift (fun e => mk e.symm) fun e1 e2 h =>
    mk_eq_iff.mpr (GenericEquiv.invFun_eventuallyEq e1 e2 h)⟩

@[simp]
lemma mk_refl : mk (GenericEquiv.refl ℱ) = 1 := rfl

@[simp]
lemma mk_comp (e1 e2 : GenericEquiv ℱ) : mk (e1.comp e2) = mk e1 * mk e2 := rfl

@[simp]
lemma mk_symm (e : GenericEquiv ℱ) : mk e.symm = (mk e)⁻¹ := rfl

instance : Group (GermEquiv ℱ) where
  mul_assoc a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact mk_eq_iff.mpr EventuallyEq.rfl
  one_mul a := by
    induction a using Quotient.ind
    exact mk_eq_iff.mpr EventuallyEq.rfl
  mul_one a := by
    induction a using Quotient.ind
    exact mk_eq_iff.mpr EventuallyEq.rfl
  inv_mul_cancel a := by
    induction a using Quotient.ind with
    | _ e => exact mk_eq_iff.mpr e.left_inv

end GermEquiv

end GermGroup

/-! ### Section 4: Generic Filters on Irreducible Spaces and Pregeometries -/

section GenericFilters

lemma irred_inter_open_nonempty {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    (S : Set X) (T : Set X)
    (hS : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ S)
    (hT : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ T) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ S ∩ T := by
  obtain ⟨U, hU_open, hU_ne, hUS⟩ := hS
  obtain ⟨V, hV_open, hV_ne, hVT⟩ := hT
  refine ⟨U ∩ V, hU_open.inter hV_open, ?_, inter_subset_inter hUS hVT⟩
  simpa only [univ_inter] using
    PreirreducibleSpace.isPreirreducible_univ U V hU_open hV_open
      (by simpa only [univ_inter] using hU_ne)
      (by simpa only [univ_inter] using hV_ne)

/-- The generic Zariski-open filter on an irreducible topological space `X`: sets containing
a nonempty open subset. -/
def irredGenericFilter (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] : Filter X where
  sets := {S : Set X | ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ S}
  univ_sets := ⟨univ, isOpen_univ, univ_nonempty, Subset.rfl⟩
  sets_of_superset := fun ⟨U, hU, hne, hUS⟩ hST => ⟨U, hU, hne, hUS.trans hST⟩
  inter_sets := fun {S T} hS hT => irred_inter_open_nonempty S T hS hT

instance irredGenericFilter_neBot (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    (irredGenericFilter X).NeBot := by
  refine ⟨fun h => ?_⟩
  have hmem : (∅ : Set X) ∈ irredGenericFilter X := by
    rw [h]
    exact Filter.mem_bot
  rcases hmem with ⟨U, _, ⟨x, hx⟩, hsub⟩
  exact hsub hx

/-- A continuous dominant map on an irreducible topological space preserves the generic
Zariski-open filter. -/
theorem tendsto_irredGenericFilter_of_denseRange {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] (f : X → X) (hcont : Continuous f) (hdense : DenseRange f) :
    Tendsto f (irredGenericFilter X) (irredGenericFilter X) := by
  intro S ⟨U, hU, hne, hUS⟩
  obtain ⟨_, hyU, x, rfl⟩ := hdense.inter_open_nonempty U hU hne
  exact ⟨f ⁻¹' U, hU.preimage hcont, ⟨x, hyU⟩, preimage_mono hUS⟩

lemma coClosed_inter_sets {α : Type*} (cl : ClosureOperator (Set α)) (B X : Set α)
    (S : Set X) (T : Set X)
    (hS : ∃ F : Finset α, ∀ x : X, x.1 ∉ cl (B ∪ (F : Set α)) → x ∈ S)
    (hT : ∃ G : Finset α, ∀ x : X, x.1 ∉ cl (B ∪ (G : Set α)) → x ∈ T) :
    ∃ H : Finset α, ∀ x : X, x.1 ∉ cl (B ∪ (H : Set α)) → x ∈ S ∩ T := by
  classical
  rcases hS with ⟨F, hF⟩
  rcases hT with ⟨G, hG⟩
  refine ⟨F ∪ G, fun x hx => ⟨hF x ?_, hG x ?_⟩⟩
  · exact fun hmem => hx (cl.monotone
      (union_subset_union_right B (Finset.coe_subset.mpr Finset.subset_union_left)) hmem)
  · exact fun hmem => hx (cl.monotone
      (union_subset_union_right B (Finset.coe_subset.mpr Finset.subset_union_right)) hmem)

/-- The co-closed generic filter on a subset `X` in a closure operator `cl` over a base `B`:
subsets of `X` whose complement in `X` is contained in `cl (B ∪ F)` for some finite `F`. -/
def coClosedFilter {α : Type*} (cl : ClosureOperator (Set α)) (B X : Set α) : Filter X where
  sets := {S : Set X | ∃ F : Finset α, ∀ x : X, x.1 ∉ cl (B ∪ (F : Set α)) → x ∈ S}
  univ_sets := ⟨∅, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨F, hF⟩ hST => ⟨F, fun x hx => hST (hF x hx)⟩
  inter_sets := fun {S T} hS hT => coClosed_inter_sets cl B X S T hS hT

/-- When `X` has infinite pregeometry dimension over `B` (not covered by `cl (B ∪ F)` for any
finite `F`), the co-closed filter on `X` is proper (`NeBot`). -/
theorem coClosedFilter_neBot {α : Type*} (cl : ClosureOperator (Set α)) (B X : Set α)
    (hinf : ∀ F : Finset α, ¬ X ⊆ cl (B ∪ (F : Set α))) :
    (coClosedFilter cl B X).NeBot := by
  refine ⟨fun h => ?_⟩
  have hmem : (∅ : Set X) ∈ coClosedFilter cl B X := Filter.empty_mem_iff_bot.mpr h
  rcases hmem with ⟨F, hF⟩
  refine hinf F fun x hx => ?_
  by_contra hnot
  exact hF ⟨x, hx⟩ hnot

end GenericFilters

end PaperLib.ModelTheory.Geometric.HrushovskiGroupConfig
