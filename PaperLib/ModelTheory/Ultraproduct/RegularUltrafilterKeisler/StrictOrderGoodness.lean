module

public import PaperLib.ModelTheory.Ultraproduct.RegularUltrafilterKeisler.PrefixTreeLaminar

import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.Defs
import PaperLib.ModelTheory.Saturation.GoodUltraproduct
import PaperLib.ModelTheory.Saturation.KappaOneStep
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Small.Defs
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Shelah's Theorem VI.2.6: Strict Order Property and $\kappa^+$-Goodness

This module formalizes Shelah's characterization of $\kappa^+$-good ultrafilters via saturation
of theories with the strict order property (Shelah, *Classification Theory*, Theorem VI.2.6):
for every theory $T$ with the strict order property over a countable language and every
$\kappa$-regular ultrafilter $\mathcal{U}$ ($\kappa \ge \aleph_0$), $\mathcal{U}$ saturates $T$
at $\kappa^+$ if and only if $\mathcal{U}$ is $\kappa^+$-good.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isKappaGood_succ_of_isLambdaSaturated_ultrapower_of_hasStrictOrderProperty`:
  single-model form of Shelah's Theorem VI.2.6 (arbitrary language $L$).
- `isUltrafilterSaturating_iff_isKappaGood_of_hasStrictOrderProperty`:
  theory-level equivalence between $\kappa^+$-saturation and $\kappa^+$-goodness for theories with
  the strict order property over countable languages.
-/

public section

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace PaperLib.ModelTheory.GrothendieckKeislerVaught

universe u₁ v₁ u v w

/-! ### 1. Transfinite Construction for Shelah's Theorem VI.2.6 -/

section ShelahVI26

private lemma realize_sumElim_fin_ultrapower_iff {L : Language.{u₁, v₁}} {I : Type u}
    (U : Ultrafilter I) {M : Type w} [L.Structure M] [Nonempty M]
    {J : Type*} {m : ℕ} (paramFun : J → I → M) (cFun : I → Fin m → M)
    (ψ : L.Formula (J ⊕ Fin m)) :
    ψ.Realize (Sum.elim (fun j ↦ (paramFun j : FirstOrder.Language.Ultrapower U M))
      (fun r ↦ (fun i ↦ cFun i r : FirstOrder.Language.Ultrapower U M))) ↔
      ∀ᶠ i in (U : Filter I), ψ.Realize (Sum.elim (fun j ↦ paramFun j i) (cFun i)) := by
  let x : J ⊕ Fin m → I → M := Sum.elim paramFun (fun r i ↦ cFun i r)
  have heq : (fun z : J ⊕ Fin m ↦ (x z : FirstOrder.Language.Ultrapower U M)) =
      Sum.elim (fun j ↦ (paramFun j : FirstOrder.Language.Ultrapower U M))
        (fun r ↦ (fun i ↦ cFun i r : FirstOrder.Language.Ultrapower U M)) := by
    ext (j | r) <;> rfl
  have hcast := FirstOrder.Language.Ultraproduct.realize_formula_cast (u := U)
    (M := fun _ : I ↦ M) ψ x
  rw [heq] at hcast
  refine hcast.trans ⟨fun h ↦ h.mono fun i hi ↦ ?_, fun h ↦ h.mono fun i hi ↦ ?_⟩ <;>
  · have hsum : (fun z : J ⊕ Fin m ↦ x z i) =
        Sum.elim (fun j ↦ paramFun j i) (cFun i) := by
      ext (j | r) <;> rfl
    change ψ.Realize _ at hi ⊢
    first | rwa [← hsum] | rwa [hsum]

private structure ShelahCtx (I : Type u) (U : Ultrafilter I) (κ : Cardinal.{u}) where
  m_f : PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType) →o
    PaperLib.Filter.toSublattice (U : Filter I)
  E : κ.ord.ToType → Set I
  hE_mem : ∀ b, E b ∈ (U : Filter I)
  hE_fin : ∀ i, {b : κ.ord.ToType | i ∈ E b}.Finite

private noncomputable def ordOf (κ : Cardinal.{u}) (b : κ.ord.ToType) : Ordinal.{u} :=
  Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) b

private lemma ordOf_lt (κ : Cardinal.{u}) (b : κ.ord.ToType) : ordOf κ b < κ.ord := by
  simpa [ordOf, Ordinal.type_toType] using
    Ordinal.typein_lt_type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) b

private lemma ordOf_lt_iff {κ : Cardinal.{u}} {b₁ b₂ : κ.ord.ToType} :
    ordOf κ b₁ < ordOf κ b₂ ↔ b₁ < b₂ :=
  Ordinal.typein_lt_typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)

private lemma ordOf_inj {κ : Cardinal.{u}} {b₁ b₂ : κ.ord.ToType} :
    ordOf κ b₁ = ordOf κ b₂ ↔ b₁ = b₂ :=
  ⟨fun h ↦ (Ordinal.typein_inj _).mp h, fun h ↦ congrArg (ordOf κ) h⟩

private lemma exists_ordOf_eq (κ : Cardinal.{u}) {o : Ordinal.{u}} (ho : o < κ.ord) :
    ∃ b : κ.ord.ToType, ordOf κ b = o := by
  have ho' : o < Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) := by
    simpa [Ordinal.type_toType] using ho
  refine ⟨Ordinal.enum ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) ⟨o, ho'⟩, ?_⟩
  exact Ordinal.typein_enum _ ho'

section CtxOps

variable {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}}

private noncomputable def ShelahCtx.f (C : ShelahCtx I U κ) (s : Finset κ.ord.ToType) : Set I :=
  (C.m_f ((PaperLib.Filter.powcofEquivFinset _).symm s)).1

private lemma ShelahCtx.f_mem (C : ShelahCtx I U κ) (s : Finset κ.ord.ToType) :
    C.f s ∈ (U : Filter I) :=
  (C.m_f ((PaperLib.Filter.powcofEquivFinset _).symm s)).2

private lemma ShelahCtx.f_anti (C : ShelahCtx I U κ) {s₁ s₂ : Finset κ.ord.ToType}
    (h : s₁ ⊆ s₂) : C.f s₂ ⊆ C.f s₁ :=
  C.m_f.monotone (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h))

private noncomputable def ShelahCtx.f' (C : ShelahCtx I U κ) (s : Finset κ.ord.ToType) : Set I :=
  C.f s ∩ ⋂ b ∈ s, C.E b

private lemma ShelahCtx.f'_mem (C : ShelahCtx I U κ) (s : Finset κ.ord.ToType) :
    C.f' s ∈ (U : Filter I) :=
  Filter.inter_mem (C.f_mem s) ((Filter.biInter_finset_mem s).mpr fun b _ ↦ C.hE_mem b)

private lemma ShelahCtx.f'_anti (C : ShelahCtx I U κ) {s₁ s₂ : Finset κ.ord.ToType}
    (h : s₁ ⊆ s₂) : C.f' s₂ ⊆ C.f' s₁ := fun _ ⟨hf, hE⟩ ↦
  ⟨C.f_anti h hf, Set.mem_iInter₂.mpr fun b hb ↦ Set.mem_iInter₂.mp hE b (h hb)⟩

private noncomputable def ShelahCtx.e (C : ShelahCtx I U κ) (i : I) : Finset κ.ord.ToType :=
  (C.hE_fin i).toFinset

private lemma ShelahCtx.mem_e_iff (C : ShelahCtx I U κ) (i : I) (b : κ.ord.ToType) :
    b ∈ C.e i ↔ i ∈ C.E b := by
  simp [ShelahCtx.e]

private noncomputable def ShelahCtx.F (C : ShelahCtx I U κ) (i : I) :
    Finset (Finset κ.ord.ToType) := by
  classical
  exact insert ∅ ((C.e i).powerset.filter fun s ↦ i ∈ C.f' s)

private lemma ShelahCtx.mem_F_empty (C : ShelahCtx I U κ) (i : I) : ∅ ∈ C.F i := by
  classical
  exact Finset.mem_insert_self _ _

private lemma ShelahCtx.mem_F_iff_ne (C : ShelahCtx I U κ) (i : I) {s : Finset κ.ord.ToType}
    (hs : s ≠ ∅) : s ∈ C.F i ↔ i ∈ C.f' s := by
  classical
  simp only [ShelahCtx.F, Finset.mem_insert, hs, false_or, Finset.mem_filter,
    Finset.mem_powerset]
  exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦
    ⟨fun b hb ↦ (C.mem_e_iff i b).mpr (Set.mem_iInter₂.mp hi.2 b hb), hi⟩⟩

private lemma ShelahCtx.F_down (C : ShelahCtx I U κ) (i : I) ⦃s t : Finset κ.ord.ToType⦄
    (ht : t ∈ C.F i) (hst : s ⊆ t) : s ∈ C.F i := by
  by_cases hs : s = ∅
  · exact hs ▸ C.mem_F_empty i
  · have htne : t ≠ ∅ := fun h ↦ hs (Finset.subset_empty.mp (h ▸ hst))
    exact (C.mem_F_iff_ne i hs).mpr (C.f'_anti hst ((C.mem_F_iff_ne i htne).mp ht))

private lemma ShelahCtx.mem_F_eventually (C : ShelahCtx I U κ) (s : Finset κ.ord.ToType) :
    {i : I | s ∈ C.F i} ∈ (U : Filter I) := by
  by_cases hs : s = ∅
  · subst hs
    exact Filter.mem_of_superset Filter.univ_mem fun i _ ↦ C.mem_F_empty i
  · refine Filter.mem_of_superset (C.f'_mem s) fun i hi ↦ (C.mem_F_iff_ne i hs).mpr hi

end CtxOps

private lemma card_fin_lift_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (n : ℕ) :
    Cardinal.lift.{u, 0} #(Fin n) ≤ κ := by
  rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
  exact (Cardinal.natCast_lt_aleph0 (n := n)).le.trans hκ

private lemma card_idx1_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (α : Ordinal.{u}) (k : ℕ) :
    #(ULift.{w} ({b : κ.ord.ToType // ordOf κ b < α} × Fin 2 × Fin k)) <
      Order.succ (Cardinal.lift.{w} κ) := by
  rw [Order.lt_succ_iff, Cardinal.mk_uLift]
  refine Cardinal.lift_le.mpr ?_
  rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.lift_mul, Cardinal.lift_uzero,
    Cardinal.lift_id, Cardinal.lift_id]
  have h1 : #({b : κ.ord.ToType // ordOf κ b < α}) ≤ κ :=
    (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType κ)
  exact Cardinal.mul_le_of_le hκ (by simpa using h1)
    (Cardinal.mul_le_of_le hκ (card_fin_lift_le hκ 2) (card_fin_lift_le hκ k))

private lemma card_idx2_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (α : Ordinal.{u}) (k : ℕ) :
    #(ULift.{w} (({b : κ.ord.ToType // ordOf κ b < α} × Fin k) ⊕
      ({t : Finset κ.ord.ToType // ∀ b ∈ t, α ≤ ordOf κ b} × Fin k))) <
      Order.succ (Cardinal.lift.{w} κ) := by
  rw [Order.lt_succ_iff, Cardinal.mk_uLift]
  refine Cardinal.lift_le.mpr ?_
  have : Infinite κ.ord.ToType :=
    Cardinal.infinite_iff.mpr (hκ.trans_eq (Cardinal.mk_ord_toType κ).symm)
  have h1 : #({b : κ.ord.ToType // ordOf κ b < α}) ≤ κ :=
    (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType κ)
  have h2 : #({t : Finset κ.ord.ToType // ∀ b ∈ t, α ≤ ordOf κ b}) ≤ κ :=
    ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_finset_of_infinite _)).trans_eq
      (Cardinal.mk_ord_toType κ)
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_prod, Cardinal.mk_prod]
  exact Cardinal.add_le_of_le hκ
    (Cardinal.mul_le_of_le hκ (by simpa using h1) (card_fin_lift_le hκ k))
    (Cardinal.mul_le_of_le hκ (by simpa using h2) (card_fin_lift_le hκ k))

private structure TreeIntervals {β : Type*} [DecidableEq β]
    (F : Finset (Finset β)) {r : ℕ} (γ : Fin r → β) where
  N : ℕ
  L : { w : Finset β × Fin (r + 1) // w.1 ∈ F ∧ w.1 ⊆ prefMaskNat γ w.2.1 } → ℕ
  R : { w : Finset β × Fin (r + 1) // w.1 ∈ F ∧ w.1 ⊆ prefMaskNat γ w.2.1 } → ℕ
  N_pos : 0 < N
  bounds : ∀ w, L w < R w ∧ R w ≤ N
  mono : ∀ w₁ w₂, prefixExtLe γ w₁.1 w₂.1 → L w₁ ≤ L w₂ ∧ R w₂ ≤ R w₁
  disj : ∀ w₁ w₂, ¬ prefixExtLe γ w₁.1 w₂.1 → ¬ prefixExtLe γ w₂.1 w₁.1 →
    R w₁ ≤ L w₂ ∨ R w₂ ≤ L w₁

private noncomputable def mkTreeIntervals {β : Type*} [DecidableEq β]
    (F : Finset (Finset β)) (hF_down : ∀ ⦃s t : Finset β⦄, t ∈ F → s ⊆ t → s ∈ F)
    {r : ℕ} (γ : Fin r → β) (hγ : Function.Injective γ) : TreeIntervals F γ :=
  let h := exists_prefixTree_laminar_intervals F hF_down γ hγ
  let s1 := Classical.choose_spec h
  let s2 := Classical.choose_spec s1
  let s3 := Classical.choose_spec s2
  ⟨Classical.choose h, Classical.choose s1, Classical.choose s2, s3.1, s3.2.1, s3.2.2.1, s3.2.2.2⟩

private noncomputable def pickSOPChain {L : Language.{u₁, v₁}} {m k : ℕ}
    {φ : L.Formula (Fin m ⊕ Fin k)} {M : Type w} [L.Structure M]
    (hSOP : φ.HasStrictOrderProperty M) (n : ℕ) :
    { b : Fin n → Fin k → M //
      StrictMono fun r ↦ {a : Fin m → M | φ.Realize (Sum.elim a (b r))} } :=
  let h := FirstOrder.Language.Formula.hasStrictOrderChain_iff.mp
    ((FirstOrder.Language.Formula.hasStrictOrderProperty_iff.mp hSOP) n)
  ⟨Classical.choose h, Classical.choose_spec h⟩

private lemma mk_out_ultrapower {I : Type u} (U : Ultrafilter I) {M : Type w} {m : ℕ}
    (f : Fin m → FirstOrder.Language.Ultrapower U M) (g : I → Fin m → M)
    (hg : ∀ r i, g i r = Quotient.out (f r) i) :
    (fun r ↦ (fun i ↦ g i r : FirstOrder.Language.Ultrapower U M)) = f := by
  funext r
  have h1 : (fun i ↦ g i r) = Quotient.out (f r) := funext (hg r)
  change ((fun i ↦ g i r : I → M) : FirstOrder.Language.Ultrapower U M) = f r
  rw [h1]
  exact Quotient.out_eq (f r)

private structure ShelahData (L : Language.{u₁, v₁}) {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) (M : Type w) [L.Structure M]
    (I : Type u) (U : Ultrafilter I) (κ : Cardinal.{u}) extends ShelahCtx I U κ where
  hNe : Nonempty M
  hSOP : φ.HasStrictOrderProperty M
  hκ : ℵ₀ ≤ κ
  hsat : L.IsLambdaSaturated ((U : Filter I).Product fun _ : I ↦ M)
    (Order.succ (Cardinal.lift.{w} κ))

private structure LimitCtx (L : Language.{u₁, v₁}) {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) (M : Type w) [L.Structure M]
    (I : Type u) (U : Ultrafilter I) (κ : Cardinal.{u})
    extends ShelahData L φ M I U κ where
  α : Ordinal.{u}
  prev : Ordinal.{u} → I → Finset κ.ord.ToType

private abbrev TreeNode {β : Type*} [DecidableEq β] (F : Finset (Finset β)) {r : ℕ}
    (γ : Fin r → β) :=
  { w : Finset β × Fin (r + 1) // w.1 ∈ F ∧ w.1 ⊆ prefMaskNat γ w.2.1 }

private abbrev Cut1Idx (κ : Cardinal.{u}) (α : Ordinal.{u}) (k : ℕ) : Type (max u w) :=
  ULift.{w} ({b : κ.ord.ToType // ordOf κ b < α} × Fin 2 × Fin k)

private abbrev Cut2Idx (κ : Cardinal.{u}) (α : Ordinal.{u}) (k : ℕ) : Type (max u w) :=
  ULift.{w} (({b : κ.ord.ToType // ordOf κ b < α} × Fin k) ⊕
    ({t : Finset κ.ord.ToType // ∀ b ∈ t, α ≤ ordOf κ b} × Fin k))

private noncomputable def cut1Formula {L : Language.{u₁, v₁}} {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) {κ : Cardinal.{u}} (α : Ordinal.{u})
    (b : {b : κ.ord.ToType // ordOf κ b < α}) :
    L.Formula (Cut1Idx.{u, w} κ α k ⊕ Fin m) :=
  let rel (side : Fin 2) : L.Formula (Cut1Idx.{u, w} κ α k ⊕ Fin m) :=
    φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (ULift.up (b, side, j)))
  rel 1 ⊓ ∼(rel 0)

private noncomputable def cut2LowerFormula {L : Language.{u₁, v₁}} {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) {κ : Cardinal.{u}} (α : Ordinal.{u})
    (b : {b : κ.ord.ToType // ordOf κ b < α}) :
    L.Formula (Cut2Idx.{u, w} κ α k ⊕ Fin m) :=
  ∼(φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (ULift.up (Sum.inl (b, j)))))

private noncomputable def cut2UpperFormula {L : Language.{u₁, v₁}} {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) {κ : Cardinal.{u}} (α : Ordinal.{u})
    (t : {t : Finset κ.ord.ToType // ∀ b ∈ t, α ≤ ordOf κ b}) :
    L.Formula (Cut2Idx.{u, w} κ α k ⊕ Fin m) :=
  φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (ULift.up (Sum.inr (t, j))))

private noncomputable def cut2Type {L : Language.{u₁, v₁}} {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) {κ : Cardinal.{u}} (α : Ordinal.{u}) :
    Set (L.Formula (Cut2Idx.{u, w} κ α k ⊕ Fin m)) :=
  Set.range (cut2LowerFormula φ α) ∪ Set.range (cut2UpperFormula φ α)

section LimitStep

variable {L : Language.{u₁, v₁}} {m k : ℕ}
  {φ : L.Formula (Fin m ⊕ Fin k)} {M : Type w} [L.Structure M]
  {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}}

private lemma ShelahData.aleph0_le_succ (D : ShelahData L φ M I U κ) :
    (ℵ₀ : Cardinal.{max u w}) ≤ Order.succ (Cardinal.lift.{w} κ) := by
  have h : (ℵ₀ : Cardinal.{max u w}) ≤ Cardinal.lift.{w} κ := by
    simpa using Cardinal.lift_le.{w}.mpr D.hκ
  exact h.trans (Order.le_succ _)

private noncomputable def LimitCtx.slice (P : LimitCtx L φ M I U κ) (i : I) : Finset κ.ord.ToType :=
  (P.e i).filter fun b ↦ ordOf κ b < P.α

private noncomputable def LimitCtx.emb (P : LimitCtx L φ M I U κ) (i : I) :
    Fin (P.slice i).card ↪o κ.ord.ToType :=
  (P.slice i).orderEmbOfFin rfl

private noncomputable def LimitCtx.ti (P : LimitCtx L φ M I U κ) (i : I) :
    TreeIntervals (P.F i) (P.emb i) :=
  mkTreeIntervals (P.F i) (P.F_down i) (P.emb i) (P.emb i).injective

private noncomputable def LimitCtx.limD (P : LimitCtx L φ M I U κ) (i : I) :
    Fin ((P.ti i).N + 1) → Fin k → M :=
  (pickSOPChain P.hSOP ((P.ti i).N + 1)).1

private noncomputable def LimitCtx.level (P : LimitCtx L φ M I U κ) (i : I) (δ : Ordinal.{u}) :
    Fin ((P.slice i).card + 1) :=
  ⟨((P.slice i).filter fun b ↦ ordOf κ b < δ).card,
    Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩

private lemma LimitCtx.prefMaskNat_level (P : LimitCtx L φ M I U κ) (i : I) (δ : Ordinal.{u}) :
    prefMaskNat (P.emb i) (P.level i δ).1 = (P.slice i).filter fun b ↦ ordOf κ b < δ :=
  prefMaskNat_filter_orderEmb (P.slice i) (fun b ↦ ordOf κ b < δ)
    fun _ _ hxy hy ↦ lt_of_le_of_lt (by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact (ordOf_lt_iff.mpr hlt).le) hy

private lemma LimitCtx.level_mono (P : LimitCtx L φ M I U κ) (i : I) {δ₁ δ₂ : Ordinal.{u}}
    (h : δ₁ ≤ δ₂) : (P.level i δ₁).1 ≤ (P.level i δ₂).1 :=
  Finset.card_le_card fun b hb ↦ by
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.trans_le h⟩

private noncomputable def LimitCtx.node (P : LimitCtx L φ M I U κ) (i : I) (δ : Ordinal.{u}) :
    TreeNode (P.F i) (P.emb i) := by
  classical
  exact if h : P.prev δ i ∈ P.F i ∧ P.prev δ i ⊆ prefMaskNat (P.emb i) (P.level i δ).1 then
    ⟨(P.prev δ i, P.level i δ), h⟩
  else ⟨(∅, 0), P.mem_F_empty i, Finset.empty_subset _⟩

private lemma LimitCtx.node_eq_of_inv (P : LimitCtx L φ M I U κ) (i : I) {δ : Ordinal.{u}}
    (hδ : δ < P.α)
    (h1 : P.prev δ i ⊆ (P.e i).filter fun b ↦ ordOf κ b < δ)
    (h2 : P.prev δ i ∈ P.F i) :
    (P.node i δ).1 = (P.prev δ i, P.level i δ) := by
  classical
  have hsub : P.prev δ i ⊆ prefMaskNat (P.emb i) (P.level i δ).1 := by
    rw [P.prefMaskNat_level]
    intro b hb
    have hb' := Finset.mem_filter.mp (h1 hb)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb'.1, hb'.2.trans hδ⟩, hb'.2⟩
  dsimp only [LimitCtx.node]
  split_ifs with h
  · rfl
  · exact absurd ⟨h2, hsub⟩ h

private lemma LimitCtx.ti_R_lt (P : LimitCtx L φ M I U κ) (i : I) (w : TreeNode (P.F i) (P.emb i)) :
    (P.ti i).R w < (P.ti i).N + 1 :=
  Nat.lt_succ_of_le ((P.ti i).bounds w).2

private lemma LimitCtx.ti_L_lt (P : LimitCtx L φ M I U κ) (i : I) (w : TreeNode (P.F i) (P.emb i)) :
    (P.ti i).L w < (P.ti i).N + 1 :=
  ((P.ti i).bounds w).1.trans (P.ti_R_lt i w)

private noncomputable def LimitCtx.cut1Param (P : LimitCtx L φ M I U κ) (z : Cut1Idx.{u, w} κ P.α k)
    (i : I) : M :=
  let w := P.node i (ordOf κ z.down.1.1)
  if z.down.2.1 = 0 then P.limD i ⟨(P.ti i).L w, P.ti_L_lt i w⟩ z.down.2.2
  else P.limD i ⟨(P.ti i).R w, P.ti_R_lt i w⟩ z.down.2.2

private lemma LimitCtx.realize_cut1Formula (P : LimitCtx L φ M I U κ)
    (b : {b : κ.ord.ToType // ordOf κ b < P.α}) (i : I) (x : Fin m → M) :
    (cut1Formula.{u₁, v₁, u, w} φ P.α b).Realize (Sum.elim (fun z ↦ P.cut1Param z i) x) ↔
      let w := P.node i (ordOf κ b.1)
      φ.Realize (Sum.elim x (P.limD i ⟨(P.ti i).R w, P.ti_R_lt i w⟩)) ∧
      ¬ φ.Realize (Sum.elim x (P.limD i ⟨(P.ti i).L w, P.ti_L_lt i w⟩)) := by
  dsimp only [cut1Formula]
  rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel, Formula.realize_relabel]
  have heq (side : Fin 2) :
      Sum.elim (fun z ↦ P.cut1Param z i) x ∘
          Sum.elim Sum.inr (fun j ↦ Sum.inl (ULift.up (b, side, j))) =
        Sum.elim x (fun j ↦ P.cut1Param (ULift.up (b, side, j)) i) := by
    ext (a | j) <;> rfl
  rw [heq 1, heq 0]
  simp [LimitCtx.cut1Param]

private noncomputable def LimitCtx.cut1Choice (P : LimitCtx L φ M I U κ) : I → Fin m → M := by
  classical
  have : Nonempty M := P.hNe
  let par : Cut1Idx.{u, w} κ P.α k → FirstOrder.Language.Ultrapower U M :=
    fun z ↦ (P.cut1Param z : FirstOrder.Language.Ultrapower U M)
  exact if hp : L.IsFinitelySatisfiableOver par (Set.range (cut1Formula φ P.α)) then
    let c := Classical.choose (exists_realize_fin_of_isFinitelySatisfiableOver P.hsat
      P.aleph0_le_succ (card_idx1_lt P.hκ P.α k) par (Set.range (cut1Formula φ P.α)) hp)
    fun i r ↦ Quotient.out (c r) i
  else fun _ _ ↦ Classical.arbitrary M

private lemma LimitCtx.cut1Choice_spec (P : LimitCtx L φ M I U κ)
    (hp : L.IsFinitelySatisfiableOver
      (fun z ↦ (P.cut1Param z : FirstOrder.Language.Ultrapower U M))
      (Set.range (cut1Formula.{u₁, v₁, u, w} φ P.α)))
    (b : {b : κ.ord.ToType // ordOf κ b < P.α}) :
    ∀ᶠ i in (U : Filter I),
      let w := P.node i (ordOf κ b.1)
      φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).R w, P.ti_R_lt i w⟩)) ∧
      ¬ φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).L w, P.ti_L_lt i w⟩)) := by
  classical
  have : Nonempty M := P.hNe
  let par : Cut1Idx.{u, w} κ P.α k → FirstOrder.Language.Ultrapower U M :=
    fun z ↦ (P.cut1Param z : FirstOrder.Language.Ultrapower U M)
  let hEx := exists_realize_fin_of_isFinitelySatisfiableOver P.hsat P.aleph0_le_succ
    (card_idx1_lt P.hκ P.α k) par (Set.range (cut1Formula φ P.α)) hp
  have hc_real := Classical.choose_spec hEx (cut1Formula φ P.α b) (Set.mem_range_self b)
  have hceq := mk_out_ultrapower U (Classical.choose hEx) P.cut1Choice fun r i ↦ by
    dsimp only [LimitCtx.cut1Choice]
    split_ifs with h
    · rfl
    · exact absurd hp h
  rw [← hceq] at hc_real
  exact ((realize_sumElim_fin_ultrapower_iff U P.cut1Param P.cut1Choice
    (cut1Formula φ P.α b)).mp hc_real).mono fun i hi ↦ (P.realize_cut1Formula b i _).mp hi

private noncomputable def LimitCtx.wTilde (P : LimitCtx L φ M I U κ) (i : I) :
    TreeNode (P.F i) (P.emb i) := by
  classical
  let allNodes := ((P.F i) ×ˢ (Finset.univ : Finset (Fin ((P.slice i).card + 1)))).filter
    fun w ↦ w.1 ⊆ prefMaskNat (P.emb i) w.2.1
  let A := allNodes.filter fun w ↦ ∃ hw : w.1 ∈ P.F i ∧ w.1 ⊆ prefMaskNat (P.emb i) w.2.1,
    φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).R ⟨w, hw⟩, P.ti_R_lt i ⟨w, hw⟩⟩)) ∧
    ¬ φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).L ⟨w, hw⟩, P.ti_L_lt i ⟨w, hw⟩⟩))
  exact if hA : A.Nonempty then
    let hSup := Finset.exists_mem_eq_sup A hA fun u ↦ u.2.1
    have hw_all := Finset.mem_filter.mp (Finset.mem_filter.mp (Classical.choose_spec hSup).1).1
    ⟨Classical.choose hSup, (Finset.mem_product.mp hw_all.1).1, hw_all.2⟩
  else ⟨(∅, 0), P.mem_F_empty i, Finset.empty_subset _⟩

private lemma LimitCtx.prefixExtLe_wTilde (P : LimitCtx L φ M I U κ) (i : I)
    (w : TreeNode (P.F i) (P.emb i))
    (hc : φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).R w, P.ti_R_lt i w⟩)) ∧
      ¬ φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).L w, P.ti_L_lt i w⟩))) :
    prefixExtLe (P.emb i) w.1 (P.wTilde i).1 := by
  classical
  let allNodes := ((P.F i) ×ˢ (Finset.univ : Finset (Fin ((P.slice i).card + 1)))).filter
    fun u ↦ u.1 ⊆ prefMaskNat (P.emb i) u.2.1
  let A := allNodes.filter fun u ↦ ∃ hu : u.1 ∈ P.F i ∧ u.1 ⊆ prefMaskNat (P.emb i) u.2.1,
    φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).R ⟨u, hu⟩, P.ti_R_lt i ⟨u, hu⟩⟩)) ∧
    ¬ φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).L ⟨u, hu⟩, P.ti_L_lt i ⟨u, hu⟩⟩))
  have hwA : w.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨w.2.1, Finset.mem_univ _⟩, w.2.2⟩, w.2, hc⟩
  have hA : A.Nonempty := ⟨w.1, hwA⟩
  let hSup := Finset.exists_mem_eq_sup A hA fun u ↦ u.2.1
  let wt := Classical.choose hSup
  obtain ⟨hwt_sub, hwt_real⟩ := (Finset.mem_filter.mp (Classical.choose_spec hSup).1).2
  have hle_lvl : w.1.2.1 ≤ wt.2.1 := by
    rw [← (Classical.choose_spec hSup).2]
    exact Finset.le_sup (f := fun u : Finset κ.ord.ToType × Fin ((P.slice i).card + 1) ↦ u.2.1) hwA
  have hwt_eq : (P.wTilde i).1 = wt := by
    dsimp only [LimitCtx.wTilde]
    split_ifs with h
    · rfl
    · exact absurd hA h
  rw [hwt_eq]
  let wt' : TreeNode (P.F i) (P.emb i) := ⟨wt, hwt_sub⟩
  have hcomp : prefixExtLe (P.emb i) w.1 wt'.1 ∨ prefixExtLe (P.emb i) wt'.1 w.1 := by
    by_contra hnot
    push Not at hnot
    rcases (P.ti i).disj w wt' hnot.1 hnot.2 with hdisj | hdisj
    · exact hwt_real.2 ((pickSOPChain P.hSOP _).2.monotone
        (show (⟨(P.ti i).R w, P.ti_R_lt i w⟩ : Fin ((P.ti i).N + 1)) ≤
          ⟨(P.ti i).L wt', P.ti_L_lt i wt'⟩ from hdisj) hc.1)
    · exact hc.2 ((pickSOPChain P.hSOP _).2.monotone
        (show (⟨(P.ti i).R wt', P.ti_R_lt i wt'⟩ : Fin ((P.ti i).N + 1)) ≤
          ⟨(P.ti i).L w, P.ti_L_lt i w⟩ from hdisj) hwt_real.1)
  rcases hcomp with h12 | h21
  · exact h12
  · rw [prefixExtLe_iff] at h21 ⊢
    have hkeq : wt.2 = w.1.2 := le_antisymm h21.1 hle_lvl
    refine ⟨hkeq.symm.le, ?_⟩
    rw [h21.2, hkeq, Finset.inter_eq_left.mpr w.2.2, Finset.inter_eq_left.mpr w.2.2]

private noncomputable def LimitCtx.limE (P : LimitCtx L φ M I U κ) (i : I) :
    Fin ((P.wTilde i).1.2.1 + 2) → Fin k → M :=
  (pickSOPChain P.hSOP ((P.wTilde i).1.2.1 + 2)).1

private noncomputable def LimitCtx.bt (P : LimitCtx L φ M I U κ) (i : I)
    (t : Finset κ.ord.ToType) : ℕ := by
  classical
  let wt := (P.wTilde i).1
  let S_t := (Finset.range (wt.2.1 + 1)).filter fun l ↦ (wt.1 ∩ prefMaskNat (P.emb i) l) ∪ t ∈ P.F i
  exact if h : S_t.Nonempty then S_t.max' h else 0

private lemma LimitCtx.bt_le (P : LimitCtx L φ M I U κ) (i : I) (t : Finset κ.ord.ToType) :
    P.bt i t ≤ (P.wTilde i).1.2.1 := by
  classical
  dsimp only [LimitCtx.bt]
  split_ifs with h
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1)
  · exact Nat.zero_le _

private lemma LimitCtx.bt_spec (P : LimitCtx L φ M I U κ) (i : I) (t : Finset κ.ord.ToType)
    (ht : t ∈ P.F i) :
    let wt := (P.wTilde i).1
    (wt.1 ∩ prefMaskNat (P.emb i) (P.bt i t)) ∪ t ∈ P.F i ∧
    ∀ l ≤ wt.2.1, (wt.1 ∩ prefMaskNat (P.emb i) l) ∪ t ∈ P.F i → l ≤ P.bt i t := by
  classical
  let wt := (P.wTilde i).1
  let S_t := (Finset.range (wt.2.1 + 1)).filter fun l ↦ (wt.1 ∩ prefMaskNat (P.emb i) l) ∪ t ∈ P.F i
  have h0 : 0 ∈ S_t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
    simpa [prefMaskNat_zero] using ht⟩
  have hS : S_t.Nonempty := ⟨0, h0⟩
  have hbt : P.bt i t = S_t.max' hS := by
    dsimp only [LimitCtx.bt]
    split_ifs with h
    · rfl
    · exact absurd hS h
  refine ⟨?_, fun l hl hmem ↦ ?_⟩
  · rw [hbt]; exact (Finset.mem_filter.mp (Finset.max'_mem S_t hS)).2
  · rw [hbt]
    exact Finset.le_max' S_t l (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), hmem⟩)

private noncomputable def LimitCtx.cut2Param (P : LimitCtx L φ M I U κ) (z : Cut2Idx.{u, w} κ P.α k)
    (i : I) : M :=
  match z.down with
  | Sum.inl (b, j) =>
    let kTilde := (P.wTilde i).1.2.1
    let lvl := min (P.level i (ordOf κ b.1)).1 kTilde
    P.limE i ⟨lvl, by omega⟩ j
  | Sum.inr (t, j) =>
    let bt := P.bt i t.1
    have hbt : bt + 1 < (P.wTilde i).1.2.1 + 2 :=
      Nat.add_lt_add_right (Nat.lt_succ_of_le (P.bt_le i t.1)) 1
    P.limE i ⟨bt + 1, hbt⟩ j

private noncomputable def LimitCtx.cut2Choice (P : LimitCtx L φ M I U κ) : I → Fin m → M := by
  classical
  have : Nonempty M := P.hNe
  let p₂ := cut2Type.{u₁, v₁, u, w} (κ := κ) φ P.α
  let par : Cut2Idx.{u, w} κ P.α k → FirstOrder.Language.Ultrapower U M :=
    fun z ↦ (P.cut2Param z : FirstOrder.Language.Ultrapower U M)
  exact if hp : L.IsFinitelySatisfiableOver par p₂ then
    let c := Classical.choose (exists_realize_fin_of_isFinitelySatisfiableOver P.hsat
      P.aleph0_le_succ (card_idx2_lt P.hκ P.α k) par p₂ hp)
    fun i r ↦ Quotient.out (c r) i
  else fun _ _ ↦ Classical.arbitrary M

private lemma LimitCtx.cut2Choice_lower (P : LimitCtx L φ M I U κ)
    (hp₂ : L.IsFinitelySatisfiableOver
      (fun z ↦ (P.cut2Param z : FirstOrder.Language.Ultrapower U M))
      (cut2Type.{u₁, v₁, u, w} φ P.α))
    (b : {b : κ.ord.ToType // ordOf κ b < P.α}) :
    ∀ᶠ i in (U : Filter I),
      ¬ φ.Realize (Sum.elim (P.cut2Choice i)
        (P.limE i ⟨min (P.level i (ordOf κ b.1)).1 (P.wTilde i).1.2.1, by omega⟩)) := by
  classical
  have : Nonempty M := P.hNe
  let p₂ := cut2Type.{u₁, v₁, u, w} (κ := κ) φ P.α
  let par : Cut2Idx.{u, w} κ P.α k → FirstOrder.Language.Ultrapower U M :=
    fun z ↦ (P.cut2Param z : FirstOrder.Language.Ultrapower U M)
  let hEx := exists_realize_fin_of_isFinitelySatisfiableOver P.hsat P.aleph0_le_succ
    (card_idx2_lt P.hκ P.α k) par p₂ hp₂
  have hc_real := Classical.choose_spec hEx (cut2LowerFormula φ P.α b)
    (Or.inl (Set.mem_range_self b))
  have hceq := mk_out_ultrapower U (Classical.choose hEx) P.cut2Choice fun r i ↦ by
    dsimp only [LimitCtx.cut2Choice]
    split_ifs with h
    · rfl
    · exact absurd hp₂ h
  rw [← hceq] at hc_real
  refine ((realize_sumElim_fin_ultrapower_iff U P.cut2Param P.cut2Choice
    (cut2LowerFormula φ P.α b)).mp hc_real).mono fun i hi ↦ ?_
  rw [cut2LowerFormula, Formula.realize_not, Formula.realize_relabel] at hi
  have heq : Sum.elim (fun z ↦ P.cut2Param z i) (P.cut2Choice i) ∘
        Sum.elim Sum.inr (fun j ↦ Sum.inl (ULift.up (Sum.inl (b, j)))) =
      Sum.elim (P.cut2Choice i)
        (P.limE i ⟨min (P.level i (ordOf κ b.1)).1 (P.wTilde i).1.2.1, by omega⟩) := by
    ext (a | j) <;> rfl
  rwa [heq] at hi

private lemma LimitCtx.cut2Choice_upper (P : LimitCtx L φ M I U κ)
    (hp₂ : L.IsFinitelySatisfiableOver
      (fun z ↦ (P.cut2Param z : FirstOrder.Language.Ultrapower U M))
      (cut2Type.{u₁, v₁, u, w} φ P.α))
    (t : {t : Finset κ.ord.ToType // ∀ b ∈ t, P.α ≤ ordOf κ b}) :
    ∀ᶠ i in (U : Filter I),
      φ.Realize (Sum.elim (P.cut2Choice i)
        (P.limE i ⟨P.bt i t.1 + 1,
          Nat.add_lt_add_right (Nat.lt_succ_of_le (P.bt_le i t.1)) 1⟩)) := by
  classical
  have : Nonempty M := P.hNe
  let p₂ := cut2Type.{u₁, v₁, u, w} (κ := κ) φ P.α
  let par : Cut2Idx.{u, w} κ P.α k → FirstOrder.Language.Ultrapower U M :=
    fun z ↦ (P.cut2Param z : FirstOrder.Language.Ultrapower U M)
  let hEx := exists_realize_fin_of_isFinitelySatisfiableOver P.hsat P.aleph0_le_succ
    (card_idx2_lt P.hκ P.α k) par p₂ hp₂
  have hc_real := Classical.choose_spec hEx (cut2UpperFormula φ P.α t)
    (Or.inr (Set.mem_range_self t))
  have hceq := mk_out_ultrapower U (Classical.choose hEx) P.cut2Choice fun r i ↦ by
    dsimp only [LimitCtx.cut2Choice]
    split_ifs with h
    · rfl
    · exact absurd hp₂ h
  rw [← hceq] at hc_real
  refine ((realize_sumElim_fin_ultrapower_iff U P.cut2Param P.cut2Choice
    (cut2UpperFormula φ P.α t)).mp hc_real).mono fun i hi ↦ ?_
  rw [cut2UpperFormula, Formula.realize_relabel] at hi
  have heq : Sum.elim (fun z ↦ P.cut2Param z i) (P.cut2Choice i) ∘
        Sum.elim Sum.inr (fun j ↦ Sum.inl (ULift.up (Sum.inr (t, j)))) =
      Sum.elim (P.cut2Choice i)
        (P.limE i ⟨P.bt i t.1 + 1,
          Nat.add_lt_add_right (Nat.lt_succ_of_le (P.bt_le i t.1)) 1⟩) := by
    ext (a | j) <;> rfl
  rwa [heq] at hi

private noncomputable def LimitCtx.lStar (P : LimitCtx L φ M I U κ) (i : I) : ℕ := by
  classical
  let kTilde := (P.wTilde i).1.2.1
  let c₂ := P.cut2Choice i
  let Sstar := insert 0 ((Finset.range (kTilde + 1)).filter fun l ↦
    ∃ hl : l < kTilde + 2, ¬ φ.Realize (Sum.elim c₂ (P.limE i ⟨l, hl⟩)))
  exact Sstar.max' (Finset.insert_nonempty _ _)

private noncomputable def LimitCtx.limitSet (P : LimitCtx L φ M I U κ) (i : I) :
    Finset κ.ord.ToType := by
  classical
  exact (P.wTilde i).1.1 ∩ prefMaskNat (P.emb i) (P.lStar i)

private noncomputable def shelahSuccFn (C : ShelahCtx I U κ) (α₀ : Ordinal.{u})
    (hα₀ : α₀ < κ.ord) (u_prev : I → Finset κ.ord.ToType) (i : I) : Finset κ.ord.ToType := by
  classical
  let b₀ := Classical.choose (exists_ordOf_eq κ hα₀)
  exact if b₀ ∈ C.e i ∧ insert b₀ (u_prev i) ∈ C.F i then insert b₀ (u_prev i) else u_prev i

private noncomputable def shelahStep (D : ShelahData L φ M I U κ) (α : Ordinal.{u})
    (prev : ∀ δ < α, I → Finset κ.ord.ToType) : I → Finset κ.ord.ToType := by
  classical
  exact if hle : α ≤ κ.ord then
    if α = 0 then fun _ ↦ ∅
    else if hs : ∃ α₀ : Ordinal.{u}, α = α₀ + 1 then
      let α₀ := Classical.choose hs
      have hα₀ : α₀ < α := by
        rw [Classical.choose_spec hs, ← Order.succ_eq_add_one]
        exact Order.lt_succ α₀
      shelahSuccFn D.toShelahCtx α₀ (hα₀.trans_le hle) (prev α₀ hα₀)
    else
      LimitCtx.limitSet
        ⟨D, α, fun δ ↦ if hδ : δ < α then prev δ hδ else fun _ ↦ ∅⟩
  else fun _ ↦ ∅

private noncomputable def shelahSeq (D : ShelahData L φ M I U κ) :
    Ordinal.{u} → I → Finset κ.ord.ToType :=
  (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop)).fix (shelahStep D)

private lemma shelahSeq_zero (D : ShelahData L φ M I U κ) :
    shelahSeq D 0 = fun _ ↦ ∅ := by
  unfold shelahSeq
  rw [WellFounded.fix_eq]
  dsimp only [shelahStep]
  simp [_root_.zero_le]

private lemma shelahSeq_succ (D : ShelahData L φ M I U κ) {α₀ : Ordinal.{u}}
    (hα₀ : α₀ + 1 ≤ κ.ord) :
    shelahSeq D (α₀ + 1) =
      shelahSuccFn D.toShelahCtx α₀
        (lt_of_lt_of_le (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α₀) hα₀)
        (shelahSeq D α₀) := by
  have hs : ∃ x : Ordinal.{u}, α₀ + 1 = x + 1 := ⟨α₀, rfl⟩
  have hne : α₀ + 1 ≠ 0 := by
    rw [← Order.succ_eq_add_one]
    exact ne_of_gt (lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ α₀) (Order.lt_succ α₀))
  conv_lhs => unfold shelahSeq; rw [WellFounded.fix_eq]; dsimp only [shelahStep]
  simp only [hα₀, ↓reduceDIte, hne, ↓reduceIte, hs]
  have hch : Classical.choose hs = α₀ := by
    have heq : Order.succ α₀ = Order.succ (Classical.choose hs) := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one]
      exact Classical.choose_spec hs
    exact le_antisymm (Order.lt_succ_iff.mp (heq ▸ Order.lt_succ (Classical.choose hs)))
      (Order.lt_succ_iff.mp (heq.symm ▸ Order.lt_succ α₀))
  have hcongr : ∀ (β : Ordinal.{u}) (_ : β = α₀)
      (_ : β < α₀ + 1) (hlt₂ : β < κ.ord),
      shelahSuccFn D.toShelahCtx β hlt₂ ((wellFounded_lt.fix (shelahStep D)) β) =
      shelahSuccFn D.toShelahCtx α₀
        (lt_of_lt_of_le (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α₀) hα₀)
        (shelahSeq D α₀) := by
    rintro β rfl _ _
    rfl
  have hlt1 : Classical.choose hs < α₀ + 1 := by
    rw [hch, ← Order.succ_eq_add_one]; exact Order.lt_succ α₀
  exact hcongr (Classical.choose hs) hch hlt1 (hlt1.trans_le hα₀)

private lemma shelahSeq_limit (D : ShelahData L φ M I U κ) {α : Ordinal.{u}}
    (hlim : Order.IsSuccLimit α) (hle : α ≤ κ.ord) :
    shelahSeq D α =
      LimitCtx.limitSet ⟨D, α, fun δ ↦ if δ < α then shelahSeq D δ else fun _ ↦ ∅⟩ := by
  have hne : α ≠ 0 := hlim.ne_bot
  have hns : ¬ ∃ α₀ : Ordinal.{u}, α = α₀ + 1 := by
    rintro ⟨α₀, rfl⟩
    have hlt := hlim.succ_lt (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α₀)
    rw [Order.succ_eq_add_one] at hlt
    exact lt_irrefl _ hlt
  conv_lhs => unfold shelahSeq; rw [WellFounded.fix_eq]; dsimp only [shelahStep]
  simp only [hle, ↓reduceDIte, hne, ↓reduceIte, hns]
  rfl

private def ShelahInv (C : ShelahCtx I U κ) (u : Ordinal.{u} → I → Finset κ.ord.ToType)
    (α : Ordinal.{u}) : Prop :=
  (∀ i, u α i ⊆ ((C.e i).filter fun b ↦ ordOf κ b < α) ∧ u α i ∈ C.F i) ∧
  (∀ δ < α, {i : I | ((u α i).filter fun b ↦ ordOf κ b < δ) = u δ i} ∈ (U : Filter I)) ∧
  (∀ b : κ.ord.ToType, ordOf κ b < α → {i : I | b ∈ u α i} ∈ (U : Filter I)) ∧
  (∀ t : Finset κ.ord.ToType, (∀ b ∈ t, α ≤ ordOf κ b) →
    {i : I | u α i ∪ t ∈ C.F i} ∈ (U : Filter I))

private lemma shelahInv_zero (D : ShelahData L φ M I U κ) :
    ShelahInv D.toShelahCtx (shelahSeq D) 0 := by
  have hz := shelahSeq_zero D
  refine ⟨fun i ↦ ?_, fun δ hδ ↦ absurd hδ (not_lt_of_ge (zero_le : (0 : Ordinal.{u}) ≤ δ)),
    fun b hb ↦ absurd hb (not_lt_of_ge (zero_le : (0 : Ordinal.{u}) ≤ ordOf κ b)), fun t _ ↦ ?_⟩
  · rw [hz]; exact ⟨Finset.empty_subset _, D.mem_F_empty i⟩
  · simpa [hz] using D.mem_F_eventually t

private lemma shelahInv_succ (D : ShelahData L φ M I U κ) {α₀ : Ordinal.{u}}
    (hle : α₀ + 1 ≤ κ.ord) (ih : ShelahInv D.toShelahCtx (shelahSeq D) α₀) :
    ShelahInv D.toShelahCtx (shelahSeq D) (α₀ + 1) := by
  classical
  have hs := shelahSeq_succ D hle
  have hα₀ : α₀ < κ.ord :=
    lt_of_lt_of_le (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α₀) hle
  let b₀ := Classical.choose (exists_ordOf_eq κ hα₀)
  have hb₀ : ordOf κ b₀ = α₀ := Classical.choose_spec (exists_ordOf_eq κ hα₀)
  have hlt1 : α₀ < α₀ + 1 := by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α₀
  have hStepEq : ∀ i, shelahSeq D (α₀ + 1) i =
      if b₀ ∈ D.e i ∧ insert b₀ (shelahSeq D α₀ i) ∈ D.F i then
        insert b₀ (shelahSeq D α₀ i)
      else shelahSeq D α₀ i := by
    intro i; rw [hs]; rfl
  refine ⟨fun i ↦ ?_, fun δ hδ ↦ ?_, fun b hb ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hStepEq i]
    split_ifs with hcond
    · refine ⟨fun x hx ↦ ?_, hcond.2⟩
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact Finset.mem_filter.mpr ⟨hcond.1, hb₀ ▸ hlt1⟩
      · have hx' := Finset.mem_filter.mp ((ih.1 i).1 hx₀)
        exact Finset.mem_filter.mpr ⟨hx'.1, hx'.2.trans hlt1⟩
    · refine ⟨fun x hx ↦ ?_, (ih.1 i).2⟩
      have hx' := Finset.mem_filter.mp ((ih.1 i).1 hx)
      exact Finset.mem_filter.mpr ⟨hx'.1, hx'.2.trans hlt1⟩
  · have hδ' : δ ≤ α₀ := by rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hδ; exact hδ
    have hfilt : ∀ i,
        (shelahSeq D (α₀ + 1) i).filter (fun b ↦ ordOf κ b < δ) =
        (shelahSeq D α₀ i).filter (fun b ↦ ordOf κ b < δ) := fun i ↦ by
      rw [hStepEq i]
      split_ifs with hcond
      · ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxd⟩
          · exact absurd (hb₀ ▸ hxd) (not_lt.mpr hδ')
          · exact ⟨hx, hxd⟩
        · rintro ⟨hx, hxd⟩
          exact ⟨Or.inr hx, hxd⟩
      · rfl
    rcases eq_or_lt_of_le hδ' with rfl | hδlt
    · refine Filter.mem_of_superset Filter.univ_mem fun i _ ↦ ?_
      change (shelahSeq D (δ + 1) i).filter (fun b ↦ ordOf κ b < δ) = shelahSeq D δ i
      rw [hfilt i]
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      exact (Finset.mem_filter.mp ((ih.1 i).1 hx)).2
    · refine Filter.mem_of_superset (ih.2.1 δ hδlt) fun i hi ↦ ?_
      change (shelahSeq D (α₀ + 1) i).filter (fun b ↦ ordOf κ b < δ) = shelahSeq D δ i
      rw [hfilt i]; exact hi
  · have hb' : ordOf κ b ≤ α₀ := by
      rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hb; exact hb
    rcases eq_or_lt_of_le hb' with hbeq | hblt
    · have hbb₀ : b = b₀ := ordOf_inj.mp (hbeq.trans hb₀.symm)
      have he : {i : I | b₀ ∈ D.e i} ∈ (U : Filter I) := by
        simpa [ShelahCtx.mem_e_iff] using D.hE_mem b₀
      have hF : {i : I | shelahSeq D α₀ i ∪ {b₀} ∈ D.F i} ∈ (U : Filter I) :=
        ih.2.2.2 {b₀} fun x hx ↦ by rw [Finset.mem_singleton.mp hx, hb₀]
      refine Filter.mem_of_superset (Filter.inter_mem he hF) fun i ⟨hie, hiF⟩ ↦ ?_
      change shelahSeq D α₀ i ∪ {b₀} ∈ D.F i at hiF
      have hins : insert b₀ (shelahSeq D α₀ i) ∈ D.F i := by
        rw [Finset.union_comm, ← Finset.insert_eq] at hiF
        exact hiF
      change b ∈ shelahSeq D (α₀ + 1) i
      rw [hbb₀, hStepEq i]
      split_ifs with h
      · exact Finset.mem_insert_self _ _
      · exact absurd ⟨hie, hins⟩ h
    · refine Filter.mem_of_superset (ih.2.2.1 b hblt) fun i hi ↦ ?_
      change b ∈ shelahSeq D (α₀ + 1) i
      rw [hStepEq i]
      split_ifs
      · exact Finset.mem_insert_of_mem hi
      · exact hi
  · have ht' : ∀ b ∈ insert b₀ t, α₀ ≤ ordOf κ b := fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · exact hb₀.symm.le
      · exact hlt1.le.trans (ht b hbt)
    have he : {i : I | b₀ ∈ D.e i} ∈ (U : Filter I) := by
      simpa [ShelahCtx.mem_e_iff] using D.hE_mem b₀
    have hF : {i : I | shelahSeq D α₀ i ∪ insert b₀ t ∈ D.F i} ∈ (U : Filter I) :=
      ih.2.2.2 (insert b₀ t) ht'
    refine Filter.mem_of_superset (Filter.inter_mem he hF) fun i ⟨hie, hiF⟩ ↦ ?_
    change shelahSeq D α₀ i ∪ insert b₀ t ∈ D.F i at hiF
    have hinsF : insert b₀ (shelahSeq D α₀ i) ∈ D.F i :=
      D.F_down i hiF fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx₀
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ hx₀
    change shelahSeq D (α₀ + 1) i ∪ t ∈ D.F i
    rw [hStepEq i]
    split_ifs with h
    · convert hiF using 1
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    · exact absurd ⟨hie, hinsF⟩ h

private lemma LimitCtx.hp1 (P : LimitCtx L φ M I U κ)
    (ih : ∀ δ < P.α, ShelahInv P.toShelahCtx P.prev δ) :
    L.IsFinitelySatisfiableOver
      (fun z ↦ (P.cut1Param z : FirstOrder.Language.Ultrapower U M))
      (Set.range (cut1Formula.{u₁, v₁, u, w} φ P.α)) := by
  classical
  have : Nonempty M := P.hNe
  intro s hs
  by_cases hse : s = ∅
  · subst hse
    exact ⟨fun _ ↦ ((fun _ : I ↦ Classical.arbitrary M) : FirstOrder.Language.Ultrapower U M),
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · have h_ex : ∀ ψ : s, ∃ b : {b : κ.ord.ToType // ordOf κ b < P.α},
        cut1Formula φ P.α b = ψ.1 := fun ψ ↦ hs ψ.2
    let bOf : s → {b : κ.ord.ToType // ordOf κ b < P.α} := fun ψ ↦ Classical.choose (h_ex ψ)
    let B : Finset κ.ord.ToType := s.attach.image fun ψ ↦ (bOf ψ).1
    have hB_ne : B.Nonempty := by
      obtain ⟨ψ₀, hψ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hse
      exact ⟨(bOf ⟨ψ₀, hψ₀⟩).1, Finset.mem_image.mpr ⟨⟨ψ₀, hψ₀⟩, Finset.mem_attach _ _, rfl⟩⟩
    let b_max := B.max' hB_ne
    rcases Finset.mem_image.mp (Finset.max'_mem B hB_ne) with ⟨ψ_max, _, hψ_max⟩
    let δ_max := ordOf κ b_max
    have hδ_max : δ_max < P.α := by
      change ordOf κ (B.max' hB_ne) < P.α; rw [← hψ_max]; exact (bOf ψ_max).2
    have h_ev_all : ∀ ψ : s,
        {i : I | (P.prev δ_max i).filter (fun b ↦ ordOf κ b < ordOf κ (bOf ψ).1) =
          P.prev (ordOf κ (bOf ψ).1) i} ∈ (U : Filter I) := fun ψ ↦ by
      have hle_b : (bOf ψ).1 ≤ b_max :=
        Finset.le_max' B _ (Finset.mem_image.mpr ⟨ψ, Finset.mem_attach _ _, rfl⟩)
      rcases eq_or_lt_of_le hle_b with heq | hlt
      · refine Filter.mem_of_superset Filter.univ_mem fun i _ ↦ ?_
        change (P.prev δ_max i).filter (fun b ↦ ordOf κ b < ordOf κ (bOf ψ).1) =
          P.prev (ordOf κ (bOf ψ).1) i
        rw [heq]
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, (Finset.mem_filter.mp (((ih δ_max hδ_max).1 i).1 hx)).2⟩⟩
      · exact (ih δ_max hδ_max).2.1 _ (ordOf_lt_iff.mpr hlt)
    have hinter : (⋂ ψ ∈ s.attach, {i : I | (P.prev δ_max i).filter
        (fun b ↦ ordOf κ b < ordOf κ (bOf ψ).1) = P.prev (ordOf κ (bOf ψ).1) i}) ∈
        (U : Filter I) :=
      (Filter.biInter_finset_mem s.attach).mpr fun ψ _ ↦ h_ev_all ψ
    have h_fiber : ∀ i : I, ∃ x : Fin m → M,
        let w_max := P.node i δ_max
        φ.Realize (Sum.elim x (P.limD i ⟨(P.ti i).R w_max, P.ti_R_lt i w_max⟩)) ∧
        ¬ φ.Realize (Sum.elim x (P.limD i ⟨(P.ti i).L w_max, P.ti_L_lt i w_max⟩)) := fun i ↦ by
      let w_max := P.node i δ_max
      have hstrict := (pickSOPChain P.hSOP ((P.ti i).N + 1)).2
        (show (⟨(P.ti i).L w_max, P.ti_L_lt i w_max⟩ : Fin ((P.ti i).N + 1)) <
          ⟨(P.ti i).R w_max, P.ti_R_lt i w_max⟩ from ((P.ti i).bounds w_max).1)
      exact Set.exists_of_ssubset hstrict
    let xFun : I → Fin m → M := fun i ↦ Classical.choose (h_fiber i)
    refine ⟨fun r ↦ (fun i ↦ xFun i r : FirstOrder.Language.Ultrapower U M), fun ψ hψ ↦ ?_⟩
    rw [realize_sumElim_fin_ultrapower_iff]
    refine Filter.mem_of_superset hinter fun i hi ↦ ?_
    let ψ' : s := ⟨ψ, hψ⟩
    change ψ'.1.Realize (Sum.elim (fun j ↦ P.cut1Param j i) (xFun i))
    rw [← Classical.choose_spec (h_ex ψ'), P.realize_cut1Formula]
    have hiψ := Set.mem_iInter₂.mp hi ψ' (Finset.mem_attach _ _)
    have hext : prefixExtLe (P.emb i) (P.node i (ordOf κ (bOf ψ').1)).1
        (P.node i δ_max).1 := by
      rw [P.node_eq_of_inv i (bOf ψ').2 ((ih _ (bOf ψ').2).1 i).1 ((ih _ (bOf ψ').2).1 i).2,
        P.node_eq_of_inv i hδ_max ((ih δ_max hδ_max).1 i).1 ((ih δ_max hδ_max).1 i).2,
        prefixExtLe_iff]
      have hle_b : (bOf ψ').1 ≤ b_max :=
        Finset.le_max' B _ (Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩)
      have hle_δ : ordOf κ (bOf ψ').1 ≤ δ_max := by
        rcases eq_or_lt_of_le hle_b with heq | hlt
        · rw [heq]
        · exact (ordOf_lt_iff.mpr hlt).le
      refine ⟨P.level_mono i hle_δ, ?_⟩
      change P.prev (ordOf κ (bOf ψ').1) i =
        P.prev δ_max i ∩ prefMaskNat (P.emb i) (P.level i (ordOf κ (bOf ψ').1)).1
      rw [P.prefMaskNat_level, ← hiψ]
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, LimitCtx.slice]
      constructor
      · intro ⟨hx, hxd⟩
        exact ⟨hx, ⟨(Finset.mem_filter.mp (((ih δ_max hδ_max).1 i).1 hx)).1,
          hxd.trans (bOf ψ').2⟩, hxd⟩
      · rintro ⟨hx, ⟨_, _⟩, hxd⟩
        exact ⟨hx, hxd⟩
    have hLR := (P.ti i).mono _ _ hext
    have hx_spec := Classical.choose_spec (h_fiber i)
    have hmonoR := (pickSOPChain P.hSOP ((P.ti i).N + 1)).2.monotone
      (show (⟨(P.ti i).R (P.node i δ_max), P.ti_R_lt i _⟩ : Fin ((P.ti i).N + 1)) ≤
        ⟨(P.ti i).R (P.node i (ordOf κ (bOf ψ').1)), P.ti_R_lt i _⟩ from hLR.2)
    have hmonoL := (pickSOPChain P.hSOP ((P.ti i).N + 1)).2.monotone
      (show (⟨(P.ti i).L (P.node i (ordOf κ (bOf ψ').1)), P.ti_L_lt i _⟩ : Fin ((P.ti i).N + 1)) ≤
        ⟨(P.ti i).L (P.node i δ_max), P.ti_L_lt i _⟩ from hLR.1)
    exact ⟨hmonoR hx_spec.1, fun hbad ↦ hx_spec.2 (hmonoL hbad)⟩

private lemma LimitCtx.hp2 (P : LimitCtx L φ M I U κ) (hlim : Order.IsSuccLimit P.α)
    (hle : P.α ≤ κ.ord)
    (ih : ∀ δ < P.α, ShelahInv P.toShelahCtx P.prev δ)
    (hp₁ : L.IsFinitelySatisfiableOver
      (fun z ↦ (P.cut1Param z : FirstOrder.Language.Ultrapower U M))
      (Set.range (cut1Formula.{u₁, v₁, u, w} φ P.α))) :
    L.IsFinitelySatisfiableOver
      (fun z ↦ (P.cut2Param z : FirstOrder.Language.Ultrapower U M))
      (cut2Type.{u₁, v₁, u, w} φ P.α) := by
  classical
  have : Nonempty M := P.hNe
  intro s hs
  let lowers := s.filter fun ψ ↦ ψ ∈ Set.range (cut2LowerFormula φ P.α)
  let uppers := s.filter fun ψ ↦ ψ ∈ Set.range (cut2UpperFormula φ P.α)
  have hB_ex : ∀ ψ : lowers, ∃ b : {b : κ.ord.ToType // ordOf κ b < P.α},
      cut2LowerFormula φ P.α b = ψ.1 := fun ψ ↦ (Finset.mem_filter.mp ψ.2).2
  have hT_ex : ∀ ψ : uppers, ∃ t : {t : Finset κ.ord.ToType // ∀ b ∈ t, P.α ≤ ordOf κ b},
      cut2UpperFormula φ P.α t = ψ.1 := fun ψ ↦ (Finset.mem_filter.mp ψ.2).2
  let bOf : lowers → {b : κ.ord.ToType // ordOf κ b < P.α} := fun ψ ↦ Classical.choose (hB_ex ψ)
  let tOf : uppers → {t : Finset κ.ord.ToType // ∀ b ∈ t, P.α ≤ ordOf κ b} :=
    fun ψ ↦ Classical.choose (hT_ex ψ)
  let B : Finset κ.ord.ToType := lowers.attach.image fun ψ ↦ (bOf ψ).1
  let δ₀ : Ordinal.{u} := if hB : B.Nonempty then ordOf κ (B.max' hB) else 0
  have hδ₀ : δ₀ < P.α := by
    dsimp only [δ₀]; split_ifs with hB
    · rcases Finset.mem_image.mp (Finset.max'_mem B hB) with ⟨ψ, _, hψ⟩
      rw [← hψ]; exact (bOf ψ).2
    · exact hlim.pos
  obtain ⟨b₀, hb₀⟩ := exists_ordOf_eq κ (hδ₀.trans_le hle)
  have hcut1 := P.cut1Choice_spec hp₁ ⟨b₀, hb₀.symm ▸ hδ₀⟩
  have hF_all : ∀ ψ : uppers,
      {i : I | P.prev δ₀ i ∪ (tOf ψ).1 ∈ P.F i} ∈ (U : Filter I) := fun ψ ↦
    (ih δ₀ hδ₀).2.2.2 (tOf ψ).1 fun b hb ↦ hδ₀.le.trans ((tOf ψ).2 b hb)
  have hinter : ({i : I | let w := P.node i (ordOf κ b₀)
        φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).R w, P.ti_R_lt i w⟩)) ∧
        ¬ φ.Realize (Sum.elim (P.cut1Choice i) (P.limD i ⟨(P.ti i).L w, P.ti_L_lt i w⟩))} ∩
      ⋂ ψ ∈ uppers.attach, {i : I | P.prev δ₀ i ∪ (tOf ψ).1 ∈ P.F i}) ∈ (U : Filter I) :=
    Filter.inter_mem hcut1 ((Filter.biInter_finset_mem uppers.attach).mpr fun ψ _ ↦ hF_all ψ)
  let rUpper : I → ℕ := fun i ↦
    if hu : uppers.attach.Nonempty then
      uppers.attach.inf' hu (fun ψ ↦ P.bt i (tOf ψ).1) + 1
    else (P.wTilde i).1.2.1 + 1
  have hrUpper_le : ∀ i, rUpper i ≤ (P.wTilde i).1.2.1 + 1 := fun i ↦ by
    dsimp only [rUpper]; split_ifs with hu
    · obtain ⟨ψ₀, hψ₀⟩ := hu
      exact Nat.add_le_add_right
        ((Finset.inf'_le (f := fun ψ ↦ P.bt i (tOf ψ).1) hψ₀).trans (P.bt_le i (tOf ψ₀).1)) 1
    · exact le_rfl
  let k₀ : I → ℕ := fun i ↦ (P.level i δ₀).1
  have hx_ex : ∀ i, ∃ x : Fin m → M,
      ∀ hklt : k₀ i < rUpper i,
        φ.Realize (Sum.elim x (P.limE i ⟨rUpper i, Nat.lt_succ_of_le (hrUpper_le i)⟩)) ∧
        ¬ φ.Realize (Sum.elim x (P.limE i ⟨k₀ i, hklt.trans (Nat.lt_succ_of_le (hrUpper_le i))⟩)) :=
    fun i ↦ by
      by_cases hklt : k₀ i < rUpper i
      · obtain ⟨x, hx1, hx2⟩ := Set.exists_of_ssubset ((pickSOPChain P.hSOP _).2
          (show (⟨k₀ i, hklt.trans (Nat.lt_succ_of_le (hrUpper_le i))⟩ :
            Fin ((P.wTilde i).1.2.1 + 2)) <
            ⟨rUpper i, Nat.lt_succ_of_le (hrUpper_le i)⟩ from hklt))
        exact ⟨x, fun _ ↦ ⟨hx1, hx2⟩⟩
      · exact ⟨fun _ ↦ Classical.arbitrary M, fun h ↦ absurd h hklt⟩
  let xFun : I → Fin m → M := fun i ↦ Classical.choose (hx_ex i)
  refine ⟨fun r ↦ (fun i ↦ xFun i r : FirstOrder.Language.Ultrapower U M), fun ψ hψ ↦ ?_⟩
  rw [realize_sumElim_fin_ultrapower_iff]
  refine Filter.mem_of_superset hinter fun i ⟨hi1, hi2⟩ ↦ ?_
  have hnode := P.node_eq_of_inv i hδ₀ ((ih δ₀ hδ₀).1 i).1 ((ih δ₀ hδ₀).1 i).2
  have hext := P.prefixExtLe_wTilde i (P.node i (ordOf κ b₀)) hi1
  rw [hb₀, hnode, prefixExtLe_iff] at hext
  have hk₀_le : k₀ i ≤ (P.wTilde i).1.2.1 := hext.1
  have hk₀_lt : k₀ i < rUpper i := by
    dsimp only [rUpper]; split_ifs with hu
    · obtain ⟨ψ₀, hψ₀, hinf⟩ := Finset.exists_mem_eq_inf' hu (fun ψ ↦ P.bt i (tOf ψ).1)
      have hiF : P.prev δ₀ i ∪ (tOf ψ₀).1 ∈ P.F i := Set.mem_iInter₂.mp hi2 ψ₀ hψ₀
      have htF : (tOf ψ₀).1 ∈ P.F i := P.F_down i hiF Finset.subset_union_right
      have hprev_eq : P.prev δ₀ i = (P.wTilde i).1.1 ∩ prefMaskNat (P.emb i) (k₀ i) := hext.2
      rw [hprev_eq] at hiF
      have hk₀_le_bt := (P.bt_spec i (tOf ψ₀).1 htF).2 (k₀ i) hk₀_le hiF
      omega
    · omega
  have hx_spec := Classical.choose_spec (hx_ex i) hk₀_lt
  change ψ.Realize (Sum.elim (fun j ↦ P.cut2Param j i) (xFun i))
  rcases hs hψ with hlow | hup
  · let ψ' : lowers := ⟨ψ, Finset.mem_filter.mpr ⟨hψ, hlow⟩⟩
    change ψ'.1.Realize _
    rw [← Classical.choose_spec (hB_ex ψ'), cut2LowerFormula, Formula.realize_not,
      Formula.realize_relabel]
    have heq : Sum.elim (fun z ↦ P.cut2Param z i) (xFun i) ∘
        Sum.elim Sum.inr (fun j ↦ Sum.inl (ULift.up (Sum.inl (bOf ψ', j)))) =
        Sum.elim (xFun i) (P.limE i ⟨min (P.level i (ordOf κ (bOf ψ').1)).1 (P.wTilde i).1.2.1,
          by omega⟩) := by
      ext (a | j) <;> rfl
    rw [heq]
    have hB : B.Nonempty := ⟨(bOf ψ').1, Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩⟩
    have hle_b : (bOf ψ').1 ≤ B.max' hB :=
      Finset.le_max' B _ (Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩)
    have hle_δ : ordOf κ (bOf ψ').1 ≤ δ₀ := by
      have hδeq : δ₀ = ordOf κ (B.max' hB) := by dsimp only [δ₀]; simp only [hB, ↓reduceDIte]
      rw [hδeq]
      rcases eq_or_lt_of_le hle_b with heq' | hlt'
      · rw [heq']
      · exact (ordOf_lt_iff.mpr hlt').le
    have hmin_le : min (P.level i (ordOf κ (bOf ψ').1)).1 (P.wTilde i).1.2.1 ≤ k₀ i :=
      (min_le_left _ _).trans (P.level_mono i hle_δ)
    have hmono := (pickSOPChain P.hSOP _).2.monotone
      (show (⟨min (P.level i (ordOf κ (bOf ψ').1)).1 (P.wTilde i).1.2.1, by omega⟩ :
        Fin ((P.wTilde i).1.2.1 + 2)) ≤
        ⟨k₀ i, hk₀_lt.trans (Nat.lt_succ_of_le (hrUpper_le i))⟩ from hmin_le)
    exact fun hbad ↦ hx_spec.2 (hmono (a := xFun i) hbad)
  · let ψ' : uppers := ⟨ψ, Finset.mem_filter.mpr ⟨hψ, hup⟩⟩
    change ψ'.1.Realize _
    rw [← Classical.choose_spec (hT_ex ψ'), cut2UpperFormula, Formula.realize_relabel]
    have heq : Sum.elim (fun z ↦ P.cut2Param z i) (xFun i) ∘
        Sum.elim Sum.inr (fun j ↦ Sum.inl (ULift.up (Sum.inr (tOf ψ', j)))) =
        Sum.elim (xFun i) (P.limE i ⟨P.bt i (tOf ψ').1 + 1,
          Nat.add_lt_add_right (Nat.lt_succ_of_le (P.bt_le i _)) 1⟩) := by
      ext (a | j) <;> rfl
    rw [heq]
    have hu : uppers.attach.Nonempty := ⟨ψ', Finset.mem_attach _ _⟩
    have hr_eq : rUpper i = uppers.attach.inf' hu (fun u ↦ P.bt i (tOf u).1) + 1 := by
      dsimp only [rUpper]; simp only [hu, ↓reduceDIte]
    have hr_le : rUpper i ≤ P.bt i (tOf ψ').1 + 1 := by
      rw [hr_eq]
      exact Nat.add_le_add_right
        (Finset.inf'_le (f := fun u ↦ P.bt i (tOf u).1) (Finset.mem_attach _ _)) 1
    have hmono := (pickSOPChain P.hSOP _).2.monotone
      (show (⟨rUpper i, Nat.lt_succ_of_le (hrUpper_le i)⟩ : Fin ((P.wTilde i).1.2.1 + 2)) ≤
        ⟨P.bt i (tOf ψ').1 + 1,
          Nat.add_lt_add_right (Nat.lt_succ_of_le (P.bt_le i _)) 1⟩ from hr_le)
    exact hmono (a := xFun i) hx_spec.1

private lemma shelahInv_limit (D : ShelahData L φ M I U κ) {α : Ordinal.{u}}
    (hlim : Order.IsSuccLimit α) (hle : α ≤ κ.ord)
    (ih : ∀ δ < α, ShelahInv D.toShelahCtx (shelahSeq D) δ) :
    ShelahInv D.toShelahCtx (shelahSeq D) α := by
  classical
  let P : LimitCtx L φ M I U κ := ⟨D, α, fun δ ↦ if δ < α then shelahSeq D δ else fun _ ↦ ∅⟩
  have ih_prev : ∀ δ < P.α, ShelahInv D.toShelahCtx P.prev δ := fun δ hδ ↦ by
    refine ⟨fun i ↦ ?_, fun γ hγ ↦ ?_, fun b hb ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [P, hδ] using (ih δ hδ).1 i
    · simpa [P, hδ, hγ.trans hδ] using (ih δ hδ).2.1 γ hγ
    · simpa [P, hδ] using (ih δ hδ).2.2.1 b hb
    · simpa [P, hδ] using (ih δ hδ).2.2.2 t ht
  have hp₁ := P.hp1 ih_prev
  have hp₂ := P.hp2 hlim hle ih_prev hp₁
  have hlimEq : ∀ i, shelahSeq D α i = (P.wTilde i).1.1 ∩ prefMaskNat (P.emb i) (P.lStar i) := by
    intro i; rw [shelahSeq_limit D hlim hle]; rfl
  have hInv2 : ∀ δ < α, {i : I | (shelahSeq D α i).filter
      (fun b ↦ ordOf κ b < δ) = shelahSeq D δ i} ∈ (U : Filter I) := fun δ hδ ↦ by
    obtain ⟨b, hb⟩ := exists_ordOf_eq κ (hδ.trans_le hle)
    have hb_lt : ordOf κ b < P.α := hb.symm ▸ hδ
    have hcut1 := P.cut1Choice_spec hp₁ ⟨b, hb_lt⟩
    have hcut2 := P.cut2Choice_lower hp₂ ⟨b, hb_lt⟩
    refine Filter.mem_of_superset (Filter.inter_mem hcut1 hcut2) fun i ⟨hi1, hi2⟩ ↦ ?_
    have hprev : P.prev δ i = shelahSeq D δ i := by simp [P, hδ]
    have hnode := P.node_eq_of_inv i hδ ((ih_prev δ hδ).1 i).1 ((ih_prev δ hδ).1 i).2
    have hext := P.prefixExtLe_wTilde i (P.node i (ordOf κ b)) hi1
    rw [hb, hnode, prefixExtLe_iff] at hext
    have hkl : (P.level i δ).1 ≤ (P.wTilde i).1.2.1 := hext.1
    have hmin_eq : min (P.level i (ordOf κ b)).1 (P.wTilde i).1.2.1 = (P.level i δ).1 := by
      rw [hb]; exact min_eq_left hkl
    have hkl_star : (P.level i δ).1 ≤ P.lStar i := by
      dsimp only [LimitCtx.lStar]
      apply Finset.le_max'
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkl), by omega, ?_⟩)
      have hfin_eq : (⟨(P.level i δ).1, by omega⟩ : Fin ((P.wTilde i).1.2.1 + 2)) =
          ⟨min (P.level i (ordOf κ b)).1 (P.wTilde i).1.2.1, by omega⟩ :=
        Fin.ext hmin_eq.symm
      rw [hfin_eq]
      exact hi2
    change (shelahSeq D α i).filter (fun x ↦ ordOf κ x < δ) = shelahSeq D δ i
    rw [hlimEq i, ← hprev]
    have hfilt_eq : ((P.wTilde i).1.1 ∩ prefMaskNat (P.emb i) (P.lStar i)).filter
        (fun x ↦ ordOf κ x < δ) =
        ((P.wTilde i).1.1 ∩ prefMaskNat (P.emb i) (P.lStar i)) ∩
        prefMaskNat (P.emb i) (P.level i δ).1 := by
      rw [P.prefMaskNat_level]
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxd⟩
        refine ⟨⟨hx1, hx2⟩, ?_, hxd⟩
        rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
        exact Finset.orderEmbOfFin_mem (P.slice i) rfl j
      · rintro ⟨⟨hx1, hx2⟩, _, hxd⟩
        exact ⟨⟨hx1, hx2⟩, hxd⟩
    rw [hfilt_eq, Finset.inter_assoc, Finset.inter_eq_right.mpr (prefMaskNat_mono _ hkl_star),
      ← hext.2]
  refine ⟨fun i ↦ ?_, hInv2, fun b hb ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hlimEq i]
    refine ⟨fun x hx ↦ ?_, D.F_down i (P.wTilde i).2.1 Finset.inter_subset_left⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨j, _, rfl⟩
    exact Finset.orderEmbOfFin_mem (P.slice i) rfl j
  · have hsucc_lt : ordOf κ b + 1 < α := by
      rw [← Order.succ_eq_add_one]; exact hlim.succ_lt hb
    have hlt1 : ordOf κ b < ordOf κ b + 1 := by
      rw [← Order.succ_eq_add_one]; exact Order.lt_succ _
    refine Filter.mem_of_superset
      (Filter.inter_mem (hInv2 _ hsucc_lt) ((ih _ hsucc_lt).2.2.1 b hlt1))
      fun i ⟨hi1, hi2⟩ ↦ ?_
    change (shelahSeq D α i).filter (fun x ↦ ordOf κ x < ordOf κ b + 1) =
      shelahSeq D (ordOf κ b + 1) i at hi1
    change b ∈ shelahSeq D (ordOf κ b + 1) i at hi2
    change b ∈ shelahSeq D α i
    rw [← hi1] at hi2
    exact (Finset.mem_filter.mp hi2).1
  · have hcut2 := P.cut2Choice_upper hp₂ ⟨t, ht⟩
    have ht_ev : {i : I | t ∈ D.F i} ∈ (U : Filter I) := D.mem_F_eventually t
    refine Filter.mem_of_superset (Filter.inter_mem hcut2 ht_ev) fun i ⟨hi2, hiF⟩ ↦ ?_
    have hbt_spec := (P.bt_spec i t hiF).1
    have hstar_le : P.lStar i ≤ P.bt i t := by
      by_contra hlt
      have hgt : P.bt i t < P.lStar i := not_le.mp hlt
      have hpos : 0 < P.lStar i := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      let Sstar := insert 0 ((Finset.range ((P.wTilde i).1.2.1 + 1)).filter fun l ↦
        ∃ hl : l < (P.wTilde i).1.2.1 + 2,
          ¬ φ.Realize (Sum.elim (P.cut2Choice i) (P.limE i ⟨l, hl⟩)))
      have hmem : P.lStar i ∈ Sstar := Finset.max'_mem Sstar (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hmem with h0 | hfilt
      · exact absurd h0 hpos.ne'
      · obtain ⟨hl, hnot⟩ := (Finset.mem_filter.mp hfilt).2
        have hle_fin : (⟨P.bt i t + 1,
            Nat.add_lt_add_right (Nat.lt_succ_of_le (P.bt_le i t)) 1⟩ :
            Fin ((P.wTilde i).1.2.1 + 2)) ≤ ⟨P.lStar i, hl⟩ := Fin.mk_le_mk.mpr hgt
        have hmono := (pickSOPChain P.hSOP ((P.wTilde i).1.2.1 + 2)).2.monotone hle_fin
        exact hnot (hmono hi2)
    change shelahSeq D α i ∪ t ∈ D.F i
    rw [hlimEq i]
    exact D.F_down i hbt_spec
      (Finset.union_subset_union_left
        (Finset.inter_subset_inter_left (prefMaskNat_mono _ hstar_le)))

end LimitStep

/-- **Shelah's Theorem VI.2.6 (General Single-Model Form)**: if an `L`-structure `M` admits a
formula `φ : L.Formula (Fin m ⊕ Fin k)` with `φ.HasStrictOrderProperty M`, and `U` is a
`κ`-regular ultrafilter (`κ ≥ ℵ₀`) whose ultrapower `((U : Filter I).Product fun _ : I ↦ M)` is
`κ⁺`-saturated, then `U` is `(Order.succ κ)`-good (with zero countability hypothesis on `L`). -/
theorem isKappaGood_succ_of_isLambdaSaturated_ultrapower_of_hasStrictOrderProperty
    {L : Language.{u₁, v₁}} {m k : ℕ} {φ : L.Formula (Fin m ⊕ Fin k)}
    {M : Type w} [L.Structure M] [Nonempty M]
    (hSOP : φ.HasStrictOrderProperty M)
    {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hreg : PaperLib.Ultrafilter.IsRegular U κ)
    (hsat : FirstOrder.Language.IsLambdaSaturated L
      ((U : Filter I).Product fun _ : I ↦ M)
      (Order.succ (Cardinal.lift.{w} κ))) :
    PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) := by
  classical
  rw [PaperLib.Filter.isKappaGood_succ_iff]
  obtain ⟨α, hα, E₀, hE₀_mem, hE₀_fin⟩ := PaperLib.Ultrafilter.isRegular_iff.mp hreg
  obtain ⟨eα⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hα.symm)
  let E : κ.ord.ToType → Set I := fun b ↦ E₀ (eα b)
  have hE_mem : ∀ b, E b ∈ (U : Filter I) := fun b ↦ hE₀_mem (eα b)
  have hE_fin : ∀ i, {b : κ.ord.ToType | i ∈ E b}.Finite := fun i ↦
    (hE₀_fin i).preimage eα.injective.injOn
  intro m_f
  let D : ShelahData L φ M I U κ := ⟨⟨m_f, E, hE_mem, hE_fin⟩, inferInstance, hSOP, hκ, hsat⟩
  let u := shelahSeq D
  have hInv : ∀ α : Ordinal.{u}, α ≤ κ.ord → ShelahInv D.toShelahCtx u α := fun α ↦
    Ordinal.limitRecOn α
      (fun _ ↦ shelahInv_zero D)
      (fun α₀ ih₀ hle ↦ shelahInv_succ D hle
        (ih₀ (le_trans (by rw [← Order.succ_eq_add_one]; exact (Order.lt_succ α₀).le) hle)))
      (fun α' hlim ih' hle ↦ shelahInv_limit D hlim hle fun δ hδ ↦ ih' δ hδ (hδ.le.trans hle))
  have hκInv := hInv κ.ord le_rfl
  let gFun : ↥(PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)) → Set I :=
    fun s ↦ D.f ∅ ∩ ⋂ b ∈ PaperLib.Filter.powcofEquivFinset _ s, {i : I | b ∈ u κ.ord i}
  have hg_mem : ∀ s, gFun s ∈ (U : Filter I) := fun s ↦
    Filter.inter_mem (D.f_mem ∅)
      ((Filter.biInter_finset_mem _).mpr fun b _ ↦ hκInv.2.2.1 b (ordOf_lt κ b))
  have hpow_inf :
      ∀ s₁ s₂ : ↥(PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)),
      PaperLib.Filter.powcofEquivFinset _ (s₁ ⊓ s₂) =
        PaperLib.Filter.powcofEquivFinset _ s₁ ∪ PaperLib.Filter.powcofEquivFinset _ s₂ := by
    intro s₁ s₂
    apply (PaperLib.Filter.powcofEquivFinset _).symm.injective
    rw [Equiv.symm_apply_apply]
    ext b
    have h1 : s₁.1 = (↑(PaperLib.Filter.powcofEquivFinset _ s₁) : Set κ.ord.ToType)ᶜ :=
      congrArg Subtype.val ((PaperLib.Filter.powcofEquivFinset _).symm_apply_apply s₁).symm
    have h2 : s₂.1 = (↑(PaperLib.Filter.powcofEquivFinset _ s₂) : Set κ.ord.ToType)ᶜ :=
      congrArg Subtype.val ((PaperLib.Filter.powcofEquivFinset _).symm_apply_apply s₂).symm
    change b ∈ s₁.1 ∩ s₂.1 ↔
      b ∈ (↑(PaperLib.Filter.powcofEquivFinset _ s₁ ∪
        PaperLib.Filter.powcofEquivFinset _ s₂) : Set _)ᶜ
    rw [h1, h2]
    simp [Finset.coe_union]
  refine ⟨⟨fun s ↦ ⟨gFun s, hg_mem s⟩, fun s₁ s₂ ↦ Subtype.ext ?_⟩, fun s ↦ ?_⟩
  · change gFun (s₁ ⊓ s₂) = gFun s₁ ∩ gFun s₂
    dsimp only [gFun]
    rw [hpow_inf]
    ext i
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun ⟨hf, hall⟩ ↦
        ⟨⟨hf, fun b hb ↦ hall b (Or.inl hb)⟩, ⟨hf, fun b hb ↦ hall b (Or.inr hb)⟩⟩,
      fun ⟨⟨hf, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hf, fun b hb ↦ hb.elim (h1 b) (h2 b)⟩⟩
  · change gFun s ⊆ (D.m_f s).1
    have hms : (D.m_f s).1 = D.f (PaperLib.Filter.powcofEquivFinset _ s) := by
      dsimp only [ShelahCtx.f]
      rw [(PaperLib.Filter.powcofEquivFinset _).symm_apply_apply s]
    rw [hms]
    by_cases hs : PaperLib.Filter.powcofEquivFinset _ s = ∅
    · rw [hs]; exact Set.inter_subset_left
    · intro i ⟨_, hi⟩
      have hsub : PaperLib.Filter.powcofEquivFinset _ s ⊆ u κ.ord i :=
        fun b hb ↦ Set.mem_iInter₂.mp hi b hb
      have hiF : PaperLib.Filter.powcofEquivFinset _ s ∈ D.F i := D.F_down i (hκInv.1 i).2 hsub
      exact ((D.mem_F_iff_ne i hs).mp hiF).1

private noncomputable def strictOrderChainSentence {L : Language.{u₁, v₁}} {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) (r : ℕ) : L.Sentence :=
  Formula.iExs (Fin r × Fin k)
    (Formula.iInf fun p : { q : Fin r × Fin r // q.1 < q.2 } ↦
      let phiAt : Fin r → L.Formula ((Empty ⊕ (Fin r × Fin k)) ⊕ Fin m) := fun i ↦
        φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (Sum.inr (i, j)))
      Formula.iAlls (Fin m) (phiAt p.1.1 ⟹ phiAt p.1.2) ⊓
        Formula.iExs (Fin m) (phiAt p.1.2 ⊓ ∼(phiAt p.1.1)))

private lemma realize_strictOrderChainSentence_iff {L : Language.{u₁, v₁}} {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) (M : Type w) [L.Structure M] (r : ℕ) :
    M ⊨ strictOrderChainSentence φ r ↔ φ.HasStrictOrderChain M r := by
  simp only [strictOrderChainSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_iInf,
    Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
    Formula.realize_relabel, FirstOrder.Language.Formula.hasStrictOrderChain_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun i j ↦ b (i, j), fun i j hij ↦ ?_⟩
    have hp := hb ⟨(i, j), hij⟩
    have heq (i' : Fin r) (a : Fin m → M) :
        Sum.elim (Sum.elim (default : Empty → M) b) a ∘
          Sum.elim Sum.inr (fun j' ↦ Sum.inl (Sum.inr (i', j'))) =
          Sum.elim a (fun j' ↦ b (i', j')) := by
      ext (x | y) <;> rfl
    refine ⟨fun a ha ↦ ?_, fun hsub ↦ ?_⟩
    · change φ.Realize (Sum.elim a (fun j' ↦ b (j, j')))
      change φ.Realize (Sum.elim a (fun j' ↦ b (i, j'))) at ha
      rw [← heq j a]; exact hp.1 a (by rwa [heq i a])
    · obtain ⟨a, ha1, ha2⟩ := hp.2
      rw [heq j a] at ha1; rw [heq i a] at ha2
      exact ha2 (hsub ha1)
  · rintro ⟨b, hb⟩
    refine ⟨fun p ↦ b p.1 p.2, fun p ↦ ?_⟩
    have heq (i' : Fin r) (a : Fin m → M) :
        Sum.elim (Sum.elim (default : Empty → M) (fun q ↦ b q.1 q.2)) a ∘
          Sum.elim Sum.inr (fun j' ↦ Sum.inl (Sum.inr (i', j'))) =
          Sum.elim a (b i') := by
      ext (x | y) <;> rfl
    have hss := hb p.2
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [heq p.1.2 a]; rw [heq p.1.1 a] at ha; exact hss.le ha
    · obtain ⟨a, ha1, ha2⟩ := Set.exists_of_ssubset hss
      refine ⟨a, ?_, ?_⟩
      · rwa [heq p.1.2 a]
      · rwa [heq p.1.1 a]

private def equivOfStructureInduced {L : Language.{u₁, v₁}} {M : Type w} {N : Type v}
    [L.Structure M] (e : M ≃ N) :
    let : L.Structure N := e.inducedStructure
    M ≃[L] N :=
  let : L.Structure N := e.inducedStructure
  { toEquiv := e
    map_fun' := fun {n} f x ↦ by
      change e (Structure.funMap f x) = e (Structure.funMap f (e.symm ∘ (e ∘ x)))
      simp [Function.comp_def]
    map_rel' := fun {n} r x ↦ by
      change Structure.RelMap r (e.symm ∘ (e ∘ x)) ↔ Structure.RelMap r x
      simp [Function.comp_def] }

/-- **Shelah's Theorem VI.2.6 (Theory-Level Form)**: over a countable language `L`, if a theory
`T` has the strict order property (`HasStrictOrderProperty T`) and `U : Ultrafilter I` is
`κ`-regular (`κ ≥ ℵ₀`), then `U` saturates `T` at `κ⁺` if and only if `U` is
`(Order.succ κ)`-good. -/
theorem isUltrafilterSaturating_iff_isKappaGood_of_hasStrictOrderProperty
    {L : Language.{u₁, v₁}} [Countable L.Symbols] {T : L.Theory}
    (hSOP : HasStrictOrderProperty T)
    {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hreg : PaperLib.Ultrafilter.IsRegular U κ) :
    IsUltrafilterSaturating.{u₁, v₁, u, w} T U κ ↔
      PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) := by
  classical
  constructor
  · intro hsat
    rw [isUltrafilterSaturating_iff] at hsat
    rcases hasStrictOrderProperty_iff.mp hSOP with ⟨m, k, φ, M₀, _, _, hM₀, hφ⟩
    have hex_small : ∃ (S₀ : Type (max u₁ v₁)) (_ : L.Structure S₀) (_ : Nonempty S₀),
        Small.{0} S₀ ∧ L.ElementarilyEquivalent S₀ M₀ := by
      by_cases hle : #M₀ ≤ (ℵ₀ : Cardinal.{max u₁ v₁})
      · have : Countable M₀ := Cardinal.mk_le_aleph0_iff.mp hle
        exact ⟨M₀, inferInstance, inferInstance, Countable.toSmall M₀,
          FirstOrder.Language.elementarilyEquivalent_iff.mpr fun _ ↦ Iff.rfl⟩
      · have hL : Cardinal.lift.{0, max u₁ v₁} L.card ≤
            Cardinal.lift.{max u₁ v₁, 0} (ℵ₀ : Cardinal.{0}) := by
          have hL_le : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
          simpa using Cardinal.lift_le.{0}.mpr hL_le
        obtain ⟨S, _, hcard⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq L
          (∅ : Set M₀) (ℵ₀ : Cardinal.{0}) le_rfl (by simp) hL (by simpa using (not_le.mp hle).le)
        have hS_cnt : Countable S := by
          rw [← Cardinal.mk_le_aleph0_iff]
          simpa using hcard.le
        have hS_ne : Nonempty S := by
          rw [← Cardinal.mk_ne_zero_iff]
          intro hz
          rw [hz, Cardinal.lift_zero] at hcard
          exact absurd hcard.symm (by simp)
        exact ⟨S, inferInstance, hS_ne, Countable.toSmall S, S.elementarilyEquivalent⟩
    rcases hex_small with ⟨S₀, hStrS, hNeS, hSmallS, helS⟩
    let _ : L.Structure S₀ := hStrS
    have _ : Nonempty S₀ := hNeS
    have _ : Small.{0} S₀ := hSmallS
    let M' : Type w := ULift.{w} (Shrink.{0} S₀)
    let e : S₀ ≃ M' := (equivShrink S₀).trans _root_.Equiv.ulift.symm
    let _ : L.Structure M' := e.inducedStructure
    let eL : S₀ ≃[L] M' := equivOfStructureInduced e
    have _ : Nonempty M' := ⟨e (Classical.arbitrary S₀)⟩
    have helM' : L.ElementarilyEquivalent M' M₀ :=
      eL.toElementaryEmbedding.elementarilyEquivalent.symm.trans helS
    have hM'T : M' ⊨ T := helM'.symm.theory_model (MT := hM₀)
    have hφ' : φ.HasStrictOrderProperty M' := by
      rw [FirstOrder.Language.Formula.hasStrictOrderProperty_iff] at hφ ⊢
      intro r
      rw [← realize_strictOrderChainSentence_iff]
      exact (helM'.realize_sentence _).mpr
        ((realize_strictOrderChainSentence_iff φ M₀ r).mpr (hφ r))
    exact isKappaGood_succ_of_isLambdaSaturated_ultrapower_of_hasStrictOrderProperty hφ' hκ hreg
      (hsat M' hM'T)
  · exact fun hgood ↦ IsUltrafilterSaturating.of_isKappaGood T hκ hreg hgood

end ShelahVI26

/-! ### 2. Non-Degenerate Witnesses -/

section Witnesses

/-- In `(ℚ, ≤)`, the strict-order formula `x < y` satisfies `DefinesStrictPartialOrderIn`,
`Formula.HasStrictOrderProperty`, and `HasStrictOrderProperty Language.order.dlo`. -/
private theorem hasStrictOrderProperty_dlo_witness :
    @DefinesStrictPartialOrderIn Language.order (Fin 1)
      FirstOrder.Language.orderLtFormula ℚ (FirstOrder.Language.orderStructure ℚ) ∧
    @FirstOrder.Language.Formula.HasStrictOrderProperty Language.order (Fin 1) (Fin 1)
      FirstOrder.Language.orderLtFormula ℚ (FirstOrder.Language.orderStructure ℚ) ∧
    HasStrictOrderProperty Language.order.dlo := by
  let _ : Language.order.Structure ℚ := FirstOrder.Language.orderStructure ℚ
  have hdef : @DefinesStrictPartialOrderIn Language.order (Fin 1)
      FirstOrder.Language.orderLtFormula ℚ (FirstOrder.Language.orderStructure ℚ) := by
    rw [definesStrictPartialOrderIn_iff]
    refine ⟨fun x y hxy hyx ↦ ?_, fun x y z hxy hyz ↦ ?_, fun i _ ↦ (i : ℚ), fun i j hij ↦ ?_⟩
    · rw [FirstOrder.Language.realize_orderLtFormula_rat] at hxy hyx
      exact lt_asymm hxy hyx
    · rw [FirstOrder.Language.realize_orderLtFormula_rat] at hxy hyz ⊢
      exact lt_trans hxy hyz
    · rw [FirstOrder.Language.realize_orderLtFormula_rat]
      exact Nat.cast_lt.mpr hij
  refine ⟨hdef, hdef.hasStrictOrderProperty, ?_⟩
  rw [hasStrictOrderProperty_iff]
  exact ⟨1, 1, FirstOrder.Language.orderLtFormula, ℚ, FirstOrder.Language.orderStructure ℚ,
    inferInstance, Rat.model_dlo_order, hdef.hasStrictOrderProperty⟩

/-- Negative sharpness witness: `Language.empty.infiniteTheory` fails `HasStrictOrderProperty`. -/
private theorem not_hasStrictOrderProperty_emptyInfinite_witness :
    ¬ HasStrictOrderProperty Language.empty.infiniteTheory :=
  fun h ↦ h.not_isStable (FirstOrder.Language.Theory.isStable_of_empty _)

end Witnesses

end PaperLib.ModelTheory.GrothendieckKeislerVaught
