module

public import PaperLib.Topology.BooleanSpace.RegularExtension
public import PaperLib.Topology.BooleanSpace.VaughtTheorem

import Mathlib.Data.Finset.Card

/-!
# Type-Preserving Vaught Isomorphisms, Trim Sets, and Primitivity

Back-and-forth isomorphism and homeomorphism theorems for semi-trim and trim `PosetPartition`s on
second-countable Boolean spaces, proved under standard Lean axioms following Pierce (1972),
Hansoul (1985), and Apps (2023): two-space type-and-multiplicity-preserving Vaught relations,
isomorphism and pseudo-indecomposability of trim compact-open sets, and primitivity of compact-open
generalized Boolean algebras admitting semi-trim partitions.

## Main declarations

Inside `TopologicalSpace.PosetPartition`:
- `IsSemiTrim.exists_compactOpen_orderIso`, `IsTrim.exists_compactOpen_posetHomeomorph`,
  `IsTrim.exists_posetHomeomorph_of_compact`: two-space type-preserving order isomorphisms and
  part- and ideal-preserving homeomorphisms between compact-open subsets and compact spaces.
- `IsSemiTrim.nonempty_orderIso_of_isTrimSet`, `IsSemiTrim.nonempty_homeomorph_of_isTrimSet`,
  `IsTrim.exists_homeomorph_of_isTrimSet`, `IsSemiTrim.isPseudoIndecomposable_of_isTrimSet`,
  `IsTrim.isPseudoIndecomposable_of_isTrimSet`: isomorphism and pseudo-indecomposability of trim
  sets.
- `IsSemiTrim.isPrimitive`, `IsTrim.isPrimitive`: any second-countable Boolean space admitting a
  semi-trim or trim `P`-partition has a primitive algebra of compact-open sets.
-/

public section

universe u v w

namespace TopologicalSpace.PosetPartition

open PaperLib (IsBooleanSpace)
open scoped PaperLib

section StoneAndPartitionHelpers

private def boundedLatticeHomOfOrderIso {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) : BoundedLatticeHom A B where
  toFun := e
  map_sup' := e.map_sup
  map_inf' := e.map_inf
  map_top' := e.map_top
  map_bot' := e.map_bot

private noncomputable def clopensHomeomorphOfOrderIso {X : Type*} {Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    (e : Clopens X ≃o Clopens Y) : X ≃ₜ Y :=
  let f := boundedLatticeHomOfOrderIso e
  let g := boundedLatticeHomOfOrderIso e.symm
  let ψ : StoneSpectrum (Clopens X) ≃ₜ StoneSpectrum (Clopens Y) :=
    { toFun := StoneSpectrum.comap g
      invFun := StoneSpectrum.comap f
      left_inv U := SetLike.ext fun K ↦ by
        simp [StoneSpectrum.mem_comap, f, g, boundedLatticeHomOfOrderIso]
      right_inv V := SetLike.ext fun K ↦ by
        simp [StoneSpectrum.mem_comap, f, g, boundedLatticeHomOfOrderIso]
      continuous_toFun := (StoneSpectrum.comap g).continuous
      continuous_invFun := (StoneSpectrum.comap f).continuous }
  (StoneSpectrum.evalHomeomorph X).trans (ψ.trans (StoneSpectrum.evalHomeomorph Y).symm)

private lemma mem_clopensHomeomorphOfOrderIso_iff {X : Type*} {Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    (e : Clopens X ≃o Clopens Y) (x : X) (U : Clopens X) :
    clopensHomeomorphOfOrderIso e x ∈ (e U : Set Y) ↔ x ∈ (U : Set X) := by
  rw [SetLike.mem_coe, SetLike.mem_coe, ← StoneSpectrum.mem_evalPoint]
  dsimp [clopensHomeomorphOfOrderIso]
  rw [StoneSpectrum.evalPoint_evalHomeomorph_symm, StoneSpectrum.mem_comap]
  change e.symm (e U) ∈ StoneSpectrum.evalPoint X x ↔ x ∈ U
  rw [e.symm_apply_apply, StoneSpectrum.mem_evalPoint]

private noncomputable def compactOpenHomeomorphOfIicOrderIso {W : Type u} {Z : Type w}
    [TopologicalSpace W] [IsBooleanSpace W] [TopologicalSpace Z] [IsBooleanSpace Z]
    {A : CompactOpens W} {B : CompactOpens Z} (e : Set.Iic A ≃o Set.Iic B) :
    (A : Set W) ≃ₜ (B : Set Z) :=
  have _ : CompactSpace (A : Set W) := isCompact_iff_compactSpace.mp A.isCompact
  have _ : CompactSpace (B : Set Z) := isCompact_iff_compactSpace.mp B.isCompact
  have _ : ZeroDimensionalSpace (A : Set W) := _root_.IsBooleanSpace.toZeroDimensionalSpace
  have _ : ZeroDimensionalSpace (B : Set Z) := _root_.IsBooleanSpace.toZeroDimensionalSpace
  clopensHomeomorphOfOrderIso
    ((CompactOpens.subspaceClopensOrderIso A).symm.trans
      (e.trans (CompactOpens.subspaceClopensOrderIso B)))

private lemma mem_compactOpenHomeomorphOfIicOrderIso_iff {W : Type u} {Z : Type w}
    [TopologicalSpace W] [IsBooleanSpace W] [TopologicalSpace Z] [IsBooleanSpace Z]
    {A : CompactOpens W} {B : CompactOpens Z} (e : Set.Iic A ≃o Set.Iic B)
    (x : (A : Set W)) (u : Set.Iic A) :
    (compactOpenHomeomorphOfIicOrderIso e x : Z) ∈ ((e u).1 : Set Z) ↔
      (x : W) ∈ (u.1 : Set W) := by
  let _ : CompactSpace (A : Set W) := isCompact_iff_compactSpace.mp A.isCompact
  let _ : CompactSpace (B : Set Z) := isCompact_iff_compactSpace.mp B.isCompact
  let _ : ZeroDimensionalSpace (A : Set W) := _root_.IsBooleanSpace.toZeroDimensionalSpace
  let _ : ZeroDimensionalSpace (B : Set Z) := _root_.IsBooleanSpace.toZeroDimensionalSpace
  let ec := (CompactOpens.subspaceClopensOrderIso A).symm.trans
    (e.trans (CompactOpens.subspaceClopensOrderIso B))
  have h := mem_clopensHomeomorphOfOrderIso_iff ec x (CompactOpens.subspaceClopensOrderIso A u)
  have hec : ec (CompactOpens.subspaceClopensOrderIso A u) =
      CompactOpens.subspaceClopensOrderIso B (e u) := by simp [ec]
  rw [hec, CompactOpens.coe_subspaceClopensOrderIso_apply,
    CompactOpens.coe_subspaceClopensOrderIso_apply] at h
  exact h

private noncomputable def sigmaOpenCoverHomeomorph {W : Type u} [TopologicalSpace W]
    {ι : Type*} (U : ι → Set W) (hUo : ∀ i, IsOpen (U i))
    (hUdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hUcov : (⋃ i, U i) = Set.univ) : (Σ i, U i) ≃ₜ W := by
  let fn : (Σ i, U i) → W := fun p ↦ (p.2 : W)
  have hbij : Function.Bijective fn := by
    refine ⟨fun ⟨i, x, hx⟩ ⟨j, y, hy⟩ hxy ↦ ?_, fun w ↦ ?_⟩
    · dsimp [fn] at hxy
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hUdisj hne) hx (hxy ▸ hy)
      subst hij
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hxy))
    · obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp (hUcov ▸ Set.mem_univ w)
      exact ⟨⟨i, ⟨w, hwi⟩⟩, rfl⟩
  let eqv := Equiv.ofBijective fn hbij
  have hopen : ∀ O : Set (Σ i, U i), IsOpen O → IsOpen (fn '' O) := by
    intro O hO
    have heq : fn '' O =
        ⋃ i : ι, Subtype.val '' ((fun x : U i ↦ (⟨i, x⟩ : Σ j, U j)) ⁻¹' O) := by
      ext w; simp only [fn, Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
      exact ⟨fun ⟨⟨i, x⟩, hxO, hxw⟩ ↦ ⟨i, x, hxO, hxw⟩,
        fun ⟨i, x, hxO, hxw⟩ ↦ ⟨⟨i, x⟩, hxO, hxw⟩⟩
    rw [heq]
    exact isOpen_iUnion fun i ↦
      (hUo i).isOpenMap_subtype_val _ (hO.preimage continuous_sigmaMk)
  exact
    { toEquiv := eqv
      continuous_toFun := continuous_sigma fun _ ↦ continuous_subtype_val
      continuous_invFun := continuous_def.mpr fun O hO ↦ by
        change IsOpen (eqv.symm ⁻¹' O)
        have hpre : eqv.symm ⁻¹' O = fn '' O := by
          ext w
          refine ⟨fun hw ↦ ⟨eqv.symm w, hw, eqv.apply_symm_apply w⟩, ?_⟩
          rintro ⟨p, hpO, rfl⟩
          change eqv.symm (eqv p) ∈ O
          simpa using hpO
        rw [hpre]
        exact hopen O hO }

private def sigmaCongrRightHomeomorph {ι : Type*} {X : ι → Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (φ : ∀ i, X i ≃ₜ Y i) : (Σ i, X i) ≃ₜ (Σ i, Y i) where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ (φ i).toEquiv
  continuous_toFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (φ i).continuous
  continuous_invFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (φ i).symm.continuous

private noncomputable def homeomorphOfOpenPartition {W : Type u} {Z : Type w}
    [TopologicalSpace W] [TopologicalSpace Z] {ι : Type*}
    (U : ι → Set W) (V : ι → Set Z)
    (hUo : ∀ i, IsOpen (U i)) (hUdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hUcov : (⋃ i, U i) = Set.univ)
    (hVo : ∀ i, IsOpen (V i)) (hVdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (hVcov : (⋃ i, V i) = Set.univ)
    (φ : ∀ i, U i ≃ₜ V i) : W ≃ₜ Z :=
  (sigmaOpenCoverHomeomorph U hUo hUdisj hUcov).symm.trans
    ((sigmaCongrRightHomeomorph φ).trans (sigmaOpenCoverHomeomorph V hVo hVdisj hVcov))

private lemma homeomorphOfOpenPartition_apply_mem {W : Type u} {Z : Type w}
    [TopologicalSpace W] [TopologicalSpace Z] {ι : Type*}
    (U : ι → Set W) (V : ι → Set Z)
    (hUo : ∀ i, IsOpen (U i)) (hUdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hUcov : (⋃ i, U i) = Set.univ)
    (hVo : ∀ i, IsOpen (V i)) (hVdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (hVcov : (⋃ i, V i) = Set.univ)
    (φ : ∀ i, U i ≃ₜ V i) {i : ι} {w : W} (hw : w ∈ U i) :
    homeomorphOfOpenPartition U V hUo hUdisj hUcov hVo hVdisj hVcov φ w =
      (φ i ⟨w, hw⟩).1 := by
  let eU := sigmaOpenCoverHomeomorph U hUo hUdisj hUcov
  have hsymm : eU.symm w = ⟨i, ⟨w, hw⟩⟩ :=
    eU.injective (by rw [eU.apply_symm_apply]; rfl)
  change sigmaOpenCoverHomeomorph V hVo hVdisj hVcov
    (sigmaCongrRightHomeomorph φ (eU.symm w)) = (φ i ⟨w, hw⟩).1
  rw [hsymm]
  rfl

private lemma posetOrder_ideal_ext {P : Type v} [Order.PosetOrder P]
    {I J : Order.PosetOrder.Ideal P} (h : ∀ p : P, p ∈ I ↔ p ∈ J) : I = J := by
  cases I
  cases J
  congr 1
  ext p
  exact h p

end StoneAndPartitionHelpers

section TwoSpaceVaughtAndPrimitivity

variable {W : Type u} {P : Type v} {Z : Type w}
  [TopologicalSpace W] [Order.PosetOrder P] [TopologicalSpace Z]

private lemma compactOpens_disjoint_coe [T2Space W] {A B : CompactOpens W}
    (h : Disjoint A B) : Disjoint (A : Set W) (B : Set W) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  have hbot : A ⊓ B = ⊥ := disjoint_iff.mp h
  simpa using congrArg (fun K : CompactOpens W ↦ (K : Set W)) hbot

private lemma compactOpen_eq_bot_iff_type_empty {X : PosetPartition W P}
    (hX : X.HasTrimBasis) (u : CompactOpens W) :
    u = ⊥ ↔ X.type (u : Set W) = ∅ := by
  refine ⟨fun h ↦ by subst h; exact X.type_empty, fun hemp ↦ ?_⟩
  ext w
  simp only [CompactOpens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hwu
  obtain ⟨p, C, _, hCu, hC⟩ := hasTrimBasis_iff.mp hX w (u : Set W) u.isOpen hwu
  have hp : p ∈ X.type (u : Set W) :=
    X.type_mono hCu (mem_type.mpr hC.nonempty_inter_part)
  rw [hemp] at hp
  exact hp

private lemma minElems_upperClosure_singleton (p : P) :
    Order.PosetOrder.minElems (Order.PosetOrder.upperClosure ({p} : Set P)) = {p} := by
  ext q
  simp only [Order.PosetOrder.mem_minElems, Order.PosetOrder.mem_upperClosure,
    Set.mem_singleton_iff, exists_eq_left]
  refine ⟨fun ⟨hpq, hmin⟩ ↦ (hmin p (Order.PosetOrder.le_refl p) hpq).symm, fun h ↦ ?_⟩
  subst h
  exact ⟨Order.PosetOrder.le_refl q, fun r hqr hrq ↦ Order.PosetOrder.le_antisymm hrq hqr⟩

private def listSup {R : Type*} [SemilatticeSup R] [OrderBot R] (L : List R) : R :=
  L.foldr (· ⊔ ·) ⊥

private lemma listSup_cons {R : Type*} [SemilatticeSup R] [OrderBot R] (a : R) (L : List R) :
    listSup (a :: L) = a ⊔ listSup L := rfl

private lemma listSup_append {R : Type*} [SemilatticeSup R] [OrderBot R] (L₁ L₂ : List R) :
    listSup (L₁ ++ L₂) = listSup L₁ ⊔ listSup L₂ := by
  induction L₁ with
  | nil => simp [listSup]
  | cons a L₁ ih => rw [List.cons_append, listSup_cons, listSup_cons, ih, sup_assoc]

private lemma le_listSup_of_mem {R : Type*} [SemilatticeSup R] [OrderBot R]
    {a : R} {L : List R} (ha : a ∈ L) : a ≤ listSup L := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact le_sup_left
    · exact (ih ha').trans le_sup_right

private lemma coe_listSup (L : List (CompactOpens W)) :
    ((listSup L : CompactOpens W) : Set W) = ⋃ A ∈ L, (A : Set W) := by
  induction L with
  | nil => simp [listSup]
  | cons a L ih =>
    rw [listSup_cons, CompactOpens.coe_sup, ih]
    ext w; simp

private lemma disjoint_listSup_right [T2Space W] {A : CompactOpens W}
    {L : List (CompactOpens W)} :
    Disjoint A (listSup L) ↔ ∀ B ∈ L, Disjoint A B := by
  induction L with
  | nil => simp [listSup]
  | cons b L ih =>
    rw [listSup_cons, disjoint_sup_right, ih, List.forall_mem_cons]

private lemma disjoint_listSup_left [T2Space W] {L : List (CompactOpens W)}
    {B : CompactOpens W} :
    Disjoint (listSup L) B ↔ ∀ A ∈ L, Disjoint A B := by
  rw [disjoint_comm, disjoint_listSup_right]
  exact forall₂_congr fun _ _ ↦ disjoint_comm

private lemma listSup_type {X : PosetPartition W P} (L : List (P × CompactOpens W))
    (ht : ∀ x ∈ L, X.IsTrimSet x.1 x.2) :
    X.type ((listSup (L.map Prod.snd) : CompactOpens W) : Set W) =
      Order.PosetOrder.upperClosure {r | r ∈ L.map Prod.fst} := by
  induction L with
  | nil => ext p; simp [listSup]
  | cons x L' ih =>
    rw [List.map_cons, listSup_cons, CompactOpens.coe_sup, X.type_union,
      (isTrimSet_iff.mp (ht x List.mem_cons_self)).1,
      ih (fun y hy ↦ ht y (List.mem_cons_of_mem x hy))]
    ext p
    simp only [Set.mem_union, Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff,
      exists_eq_left, Set.mem_ofPred, List.map_cons, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun hp ↦ ⟨x.1, Or.inl rfl, hp⟩)
        (fun ⟨r, hr, hp⟩ ↦ ⟨r, Or.inr hr, hp⟩),
      fun ⟨r, hr, hp⟩ ↦ hr.elim (fun hrx ↦ Or.inl (hrx ▸ hp))
        (fun hrL ↦ Or.inr ⟨r, hrL, hp⟩)⟩

private lemma listSup_ncard [T2Space W] [DecidableEq P] {X : PosetPartition W P}
    (L : List (P × CompactOpens W))
    (hd : (L.map Prod.snd).Pairwise Disjoint)
    (ht : ∀ x ∈ L, X.IsTrimSet x.1 x.2)
    {q : P} (hq : q ∈ Order.PosetOrder.irreflexiveSet P)
    (hmin : ∀ r ∈ L.map Prod.fst, Order.PosetOrder.le r q → r = q) :
    (((listSup (L.map Prod.snd) : CompactOpens W) : Set W) ∩ X.part q).Finite ∧
      (((listSup (L.map Prod.snd) : CompactOpens W) : Set W) ∩ X.part q).ncard =
        (L.map Prod.fst).count q := by
  induction L with
  | nil => simp [listSup]
  | cons x L' ih =>
    rw [List.map_cons, List.pairwise_cons] at hd
    have hxtr := ht x List.mem_cons_self
    obtain ⟨hf', hc'⟩ := ih hd.2 (fun y hy ↦ ht y (List.mem_cons_of_mem x hy))
      (fun r hr ↦ hmin r (List.mem_cons_of_mem x.1 hr))
    have hdisj : Disjoint ((x.2 : Set W) ∩ X.part q)
        (((listSup (L'.map Prod.snd) : CompactOpens W) : Set W) ∩ X.part q) :=
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        (compactOpens_disjoint_coe (disjoint_listSup_right.mpr hd.1))
    rw [List.map_cons, listSup_cons, CompactOpens.coe_sup, Set.union_inter_distrib_right,
      List.map_cons]
    by_cases hxq : x.1 = q
    · subst hxq
      have hf0 : ((x.2 : Set W) ∩ X.part x.1).Finite :=
        ((isTrimSet_iff.mp hxtr).2 hq).finite
      have hc0 : ((x.2 : Set W) ∩ X.part x.1).ncard = 1 :=
        (isTrimSet_iff_ncard_eq_one.mp hxtr).2 hq
      simp only [List.count_cons_self]
      exact ⟨hf0.union hf',
        (Set.ncard_union_eq hdisj hf0 hf').trans (by rw [hc0, hc', Nat.add_comm])⟩
    · have hemp : (x.2 : Set W) ∩ X.part q = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro w ⟨hwx, hwq⟩
        have hqt : q ∈ X.type (x.2 : Set W) := mem_type.mpr ⟨w, hwx, hwq⟩
        rw [(isTrimSet_iff.mp hxtr).1, Order.PosetOrder.mem_upperClosure] at hqt
        obtain ⟨_, rfl, hle⟩ := hqt
        exact hxq (hmin x.1 List.mem_cons_self hle)
      rw [hemp, Set.empty_union]
      simp only [List.count_cons, beq_iff_eq, hxq, ite_false]
      exact ⟨hf', hc'⟩

omit [Order.PosetOrder P] in
private lemma count_flatMap_replicate [DecidableEq P] {L : List P} (hnd : L.Nodup)
    (f : P → ℕ) {q : P} :
    (L.flatMap fun x ↦ List.replicate (f x) x).count q = if q ∈ L then f q else 0 := by
  induction L with
  | nil => simp
  | cons a L' ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append, ih hnd.2]
    by_cases hqa : q = a
    · subst hqa; simp [hnd.1]
    · have h0 : (List.replicate (f a) a).count q = 0 :=
        List.count_eq_zero.mpr fun h ↦ hqa (List.eq_of_mem_replicate h)
      simp [h0, hqa]

private def typeCardRel (X : PosetPartition W P) (Y : PosetPartition Z P)
    (u : CompactOpens W) (v : CompactOpens Z) : Prop :=
  X.type (u : Set W) = Y.type (v : Set Z) ∧
    ∀ p ∈ Order.PosetOrder.minElems (X.type (u : Set W)) ∩ Order.PosetOrder.irreflexiveSet P,
      ((u : Set W) ∩ X.part p).ncard = ((v : Set Z) ∩ Y.part p).ncard

private lemma typeCardRel_symm {X : PosetPartition W P} {Y : PosetPartition Z P}
    {u : CompactOpens W} {v : CompactOpens Z} (h : typeCardRel X Y u v) :
    typeCardRel Y X v u :=
  ⟨h.1.symm, fun p hp ↦ (h.2 p (by rwa [h.1])).symm⟩

private lemma typeCardRel_of_isTrimSet {X : PosetPartition W P} {Y : PosetPartition Z P}
    {q : P} {A : CompactOpens W} {B : CompactOpens Z}
    (hA : X.IsTrimSet q A) (hB : Y.IsTrimSet q B) :
    typeCardRel X Y A B := by
  have htA := (isTrimSet_iff_ncard_eq_one.mp hA).1
  have htB := (isTrimSet_iff_ncard_eq_one.mp hB).1
  refine ⟨htA.trans htB.symm, fun p ⟨hpmin, hpirr⟩ ↦ ?_⟩
  rw [htA, minElems_upperClosure_singleton, Set.mem_singleton_iff] at hpmin
  subst hpmin
  rw [(isTrimSet_iff_ncard_eq_one.mp hA).2 hpirr, (isTrimSet_iff_ncard_eq_one.mp hB).2 hpirr]

private lemma typeCardRel_sup [IsBooleanSpace W] [IsBooleanSpace Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsSemiTrim) (hY : Y.IsSemiTrim)
    {u₁ u₂ : CompactOpens W} {v₁ v₂ : CompactOpens Z}
    (hu : Disjoint u₁ u₂) (hv : Disjoint v₁ v₂)
    (h₁ : typeCardRel X Y u₁ v₁) (h₂ : typeCardRel X Y u₂ v₂) :
    typeCardRel X Y (u₁ ⊔ u₂) (v₁ ⊔ v₂) := by
  have htype : X.type ((u₁ ⊔ u₂ : CompactOpens W) : Set W) =
      Y.type ((v₁ ⊔ v₂ : CompactOpens Z) : Set Z) := by
    rw [CompactOpens.coe_sup, CompactOpens.coe_sup, X.type_union, Y.type_union, h₁.1, h₂.1]
  refine ⟨htype, fun p ⟨hpmin, hpirr⟩ ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hfinX⟩ := hX.exists_finset_trim_partition (u₁ ⊔ u₂)
  obtain ⟨_, _, _, _, _, hfinY⟩ := hY.exists_finset_trim_partition (v₁ ⊔ v₂)
  have hfX := (hfinX p hpmin hpirr).1
  have hfY := (hfinY p (htype ▸ hpmin) hpirr).1
  have hfX1 := hfX.subset (Set.inter_subset_inter_left _ (le_sup_left : u₁ ≤ u₁ ⊔ u₂))
  have hfX2 := hfX.subset (Set.inter_subset_inter_left _ (le_sup_right : u₂ ≤ u₁ ⊔ u₂))
  have hfY1 := hfY.subset (Set.inter_subset_inter_left _ (le_sup_left : v₁ ≤ v₁ ⊔ v₂))
  have hfY2 := hfY.subset (Set.inter_subset_inter_left _ (le_sup_right : v₂ ≤ v₁ ⊔ v₂))
  have hdX : Disjoint ((u₁ : Set W) ∩ X.part p) ((u₂ : Set W) ∩ X.part p) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left (compactOpens_disjoint_coe hu)
  have hdY : Disjoint ((v₁ : Set Z) ∩ Y.part p) ((v₂ : Set Z) ∩ Y.part p) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left (compactOpens_disjoint_coe hv)
  have hc1 : ((u₁ : Set W) ∩ X.part p).ncard = ((v₁ : Set Z) ∩ Y.part p).ncard := by
    by_cases hp1 : p ∈ X.type (u₁ : Set W)
    · exact h₁.2 p ⟨⟨hp1, fun r hr hle ↦ hpmin.2 r
        (X.type_mono (le_sup_left : u₁ ≤ u₁ ⊔ u₂) hr) hle⟩, hpirr⟩
    · have hp1' : p ∉ Y.type (v₁ : Set Z) := h₁.1 ▸ hp1
      rw [Set.not_nonempty_iff_eq_empty.mp (mt mem_type.mpr hp1),
        Set.not_nonempty_iff_eq_empty.mp (mt mem_type.mpr hp1'),
        Set.ncard_empty, Set.ncard_empty]
  have hc2 : ((u₂ : Set W) ∩ X.part p).ncard = ((v₂ : Set Z) ∩ Y.part p).ncard := by
    by_cases hp2 : p ∈ X.type (u₂ : Set W)
    · exact h₂.2 p ⟨⟨hp2, fun r hr hle ↦ hpmin.2 r
        (X.type_mono (le_sup_right : u₂ ≤ u₁ ⊔ u₂) hr) hle⟩, hpirr⟩
    · have hp2' : p ∉ Y.type (v₂ : Set Z) := h₂.1 ▸ hp2
      rw [Set.not_nonempty_iff_eq_empty.mp (mt mem_type.mpr hp2),
        Set.not_nonempty_iff_eq_empty.mp (mt mem_type.mpr hp2'),
        Set.ncard_empty, Set.ncard_empty]
  rw [CompactOpens.coe_sup, Set.union_inter_distrib_right,
    CompactOpens.coe_sup, Set.union_inter_distrib_right,
    Set.ncard_union_eq hdX hfX1 hfX2, Set.ncard_union_eq hdY hfY1 hfY2, hc1, hc2]

private lemma peel_one [IsBooleanSpace Z] {Y : PosetPartition Z P} (hY : Y.IsSemiTrim)
    (pile : List (P × CompactOpens Z))
    (hd : (pile.map Prod.snd).Pairwise Disjoint)
    (ht : ∀ y ∈ pile, Y.IsTrimSet y.1 y.2)
    {q : P} (hq_idx : q ∈ Y.trimIndex) (hq_gt : ∃ p ∈ pile.map Prod.fst, p < q) :
    ∃ (B : CompactOpens Z) (pile' : List (P × CompactOpens Z)),
      Y.IsTrimSet q B ∧
      pile'.map Prod.fst = pile.map Prod.fst ∧
      (pile'.map Prod.snd).Pairwise Disjoint ∧
      (∀ y ∈ pile', Y.IsTrimSet y.1 y.2) ∧
      Disjoint B (listSup (pile'.map Prod.snd)) ∧
      B ⊔ listSup (pile'.map Prod.snd) = listSup (pile.map Prod.snd) := by
  induction pile with
  | nil => simp at hq_gt
  | cons pm rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hd
    by_cases hpq : pm.1 < q
    · obtain ⟨B, hBM, hBtr, hMBtr⟩ :=
        hY.exists_trimSet_le_and_sdiff (ht pm List.mem_cons_self) hpq hq_idx
      refine ⟨B, (pm.1, pm.2 \ B) :: rest, hBtr, rfl, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        exact ⟨fun C hC ↦ (hd.1 C hC).mono_left sdiff_le, hd.2⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hMBtr
        · exact ht y (List.mem_cons_of_mem pm hy')
      · rw [List.map_cons, listSup_cons, disjoint_sup_right]
        exact ⟨disjoint_sdiff_self_right,
          disjoint_listSup_right.mpr fun C hC ↦ (hd.1 C hC).mono_left hBM⟩
      · rw [List.map_cons, listSup_cons, List.map_cons, listSup_cons, ← sup_assoc,
          sup_sdiff_cancel' le_rfl hBM]
    · obtain ⟨p', hp'mem, hp'lt⟩ := hq_gt
      have hp'rest : p' ∈ rest.map Prod.fst := by
        rcases List.mem_cons.mp hp'mem with rfl | hmem
        · exact (hpq hp'lt).elim
        · exact hmem
      obtain ⟨B, rest', hBtr, hfst, hd', ht', hBdisj, hBsup⟩ :=
        ih hd.2 (fun y hy ↦ ht y (List.mem_cons_of_mem pm hy)) ⟨p', hp'rest, hp'lt⟩
      have hB_le : B ≤ listSup (rest.map Prod.snd) := hBsup ▸ le_sup_left
      have hpm_disj_rest : Disjoint pm.2 (listSup (rest.map Prod.snd)) :=
        disjoint_listSup_right.mpr hd.1
      refine ⟨B, pm :: rest', hBtr, by simp [hfst], ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        exact ⟨fun C hC ↦ hpm_disj_rest.mono_right
          ((le_listSup_of_mem hC).trans (hBsup ▸ le_sup_right)), hd'⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ht y List.mem_cons_self
        · exact ht' y hy'
      · rw [List.map_cons, listSup_cons, disjoint_sup_right]
        exact ⟨hpm_disj_rest.symm.mono_left hB_le, hBdisj⟩
      · rw [List.map_cons, listSup_cons, List.map_cons, listSup_cons]
        calc B ⊔ (pm.2 ⊔ listSup (rest'.map Prod.snd))
            = pm.2 ⊔ (B ⊔ listSup (rest'.map Prod.snd)) := by ac_rfl
          _ = pm.2 ⊔ listSup (rest.map Prod.snd) := by rw [hBsup]

private lemma peel_many [IsBooleanSpace Z] {Y : PosetPartition Z P} (hY : Y.IsSemiTrim)
    (reqs : List P) (pile : List (P × CompactOpens Z))
    (hd : (pile.map Prod.snd).Pairwise Disjoint)
    (ht : ∀ y ∈ pile, Y.IsTrimSet y.1 y.2)
    (hreqs : ∀ q ∈ reqs, q ∈ Y.trimIndex ∧ ∃ p ∈ pile.map Prod.fst, p < q) :
    ∃ (peeled pile' : List (P × CompactOpens Z)),
      peeled.map Prod.fst = reqs ∧
      pile'.map Prod.fst = pile.map Prod.fst ∧
      (peeled.map Prod.snd).Pairwise Disjoint ∧
      (pile'.map Prod.snd).Pairwise Disjoint ∧
      Disjoint (listSup (peeled.map Prod.snd)) (listSup (pile'.map Prod.snd)) ∧
      (∀ y ∈ peeled, Y.IsTrimSet y.1 y.2) ∧
      (∀ y ∈ pile', Y.IsTrimSet y.1 y.2) ∧
      listSup (peeled.map Prod.snd) ⊔ listSup (pile'.map Prod.snd) =
        listSup (pile.map Prod.snd) := by
  induction reqs generalizing pile with
  | nil =>
    exact ⟨[], pile, rfl, rfl, List.Pairwise.nil, hd, by simp [listSup],
      fun _ h ↦ by simp at h, ht, by simp [listSup]⟩
  | cons q reqs' ih =>
    obtain ⟨hq_idx, hq_gt⟩ := hreqs q List.mem_cons_self
    obtain ⟨B, pile₁, hBtr, hfst₁, hd₁, ht₁, hBdisj₁, hBsup₁⟩ :=
      peel_one hY pile hd ht hq_idx hq_gt
    have hreqs' : ∀ r ∈ reqs', r ∈ Y.trimIndex ∧ ∃ p ∈ pile₁.map Prod.fst, p < r := by
      intro r hr; rw [hfst₁]; exact hreqs r (List.mem_cons_of_mem q hr)
    obtain ⟨peeled', pile', hp_fst, hfst₂, hdp', hd₂, hdisj_pp, htp', ht₂, hsup₂⟩ :=
      ih pile₁ hd₁ ht₁ hreqs'
    have hB_disj_peeled' : Disjoint B (listSup (peeled'.map Prod.snd)) :=
      hBdisj₁.mono_right (hsup₂ ▸ le_sup_left)
    have hB_disj_pile' : Disjoint B (listSup (pile'.map Prod.snd)) :=
      hBdisj₁.mono_right (hsup₂ ▸ le_sup_right)
    refine ⟨(q, B) :: peeled', pile', by simp [hp_fst], hfst₂.trans hfst₁, ?_, hd₂, ?_,
      ?_, ht₂, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      exact ⟨disjoint_listSup_right.mp hB_disj_peeled', hdp'⟩
    · rw [List.map_cons, listSup_cons, disjoint_sup_left]
      exact ⟨hB_disj_pile', hdisj_pp⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hBtr
      · exact htp' y hy'
    · rw [List.map_cons, listSup_cons, sup_assoc, hsup₂, hBsup₁]

omit [Order.PosetOrder P] in
private lemma prepend_pile [T2Space Z] {a₁ a₂ p₁ p₂ : List (P × CompactOpens Z)}
    {E S : CompactOpens Z}
    (hda₁ : (a₁.map Prod.snd).Pairwise Disjoint) (hda₂ : (a₂.map Prod.snd).Pairwise Disjoint)
    (hda₁₂ : Disjoint (listSup (a₁.map Prod.snd)) (listSup (a₂.map Prod.snd)))
    (hsa : listSup (a₁.map Prod.snd) ⊔ listSup (a₂.map Prod.snd) = E)
    (hE_S : Disjoint E S)
    (hdp₁ : (p₁.map Prod.snd).Pairwise Disjoint) (hdp₂ : (p₂.map Prod.snd).Pairwise Disjoint)
    (hdp₁₂ : Disjoint (listSup (p₁.map Prod.snd)) (listSup (p₂.map Prod.snd)))
    (hsp : listSup (p₁.map Prod.snd) ⊔ listSup (p₂.map Prod.snd) = S) :
    (((a₁ ++ p₁).map Prod.snd).Pairwise Disjoint ∧
      ((a₂ ++ p₂).map Prod.snd).Pairwise Disjoint) ∧
    Disjoint (listSup ((a₁ ++ p₁).map Prod.snd)) (listSup ((a₂ ++ p₂).map Prod.snd)) ∧
    listSup ((a₁ ++ p₁).map Prod.snd) ⊔ listSup ((a₂ ++ p₂).map Prod.snd) = E ⊔ S := by
  have ha₁E : listSup (a₁.map Prod.snd) ≤ E := hsa ▸ le_sup_left
  have ha₂E : listSup (a₂.map Prod.snd) ≤ E := hsa ▸ le_sup_right
  have hp₁S : listSup (p₁.map Prod.snd) ≤ S := hsp ▸ le_sup_left
  have hp₂S : listSup (p₂.map Prod.snd) ≤ S := hsp ▸ le_sup_right
  simp only [List.map_append, List.pairwise_append, listSup_append]
  refine ⟨⟨⟨hda₁, hdp₁, fun x hx y hy ↦ hE_S.mono ((le_listSup_of_mem hx).trans ha₁E)
      ((le_listSup_of_mem hy).trans hp₁S)⟩,
    ⟨hda₂, hdp₂, fun x hx y hy ↦ hE_S.mono ((le_listSup_of_mem hx).trans ha₂E)
      ((le_listSup_of_mem hy).trans hp₂S)⟩⟩,
    Disjoint.sup_left (Disjoint.sup_right hda₁₂ (hE_S.mono ha₁E hp₂S))
      (Disjoint.sup_right (hE_S.symm.mono hp₁S ha₂E) hdp₁₂), ?_⟩
  calc (listSup (a₁.map Prod.snd) ⊔ listSup (p₁.map Prod.snd)) ⊔
        (listSup (a₂.map Prod.snd) ⊔ listSup (p₂.map Prod.snd))
      = (listSup (a₁.map Prod.snd) ⊔ listSup (a₂.map Prod.snd)) ⊔
        (listSup (p₁.map Prod.snd) ⊔ listSup (p₂.map Prod.snd)) := by ac_rfl
    _ = E ⊔ S := by rw [hsa, hsp]

private lemma split_pile [IsBooleanSpace Z] [DecidableEq P]
    {Y : PosetPartition Z P} (hY : Y.IsSemiTrim)
    {F F₁ F₂ : Set P} (LV : List (P × CompactOpens Z)) (n₁ n₂ : P → ℕ)
    (hd : (LV.map Prod.snd).Pairwise Disjoint)
    (ht : ∀ y ∈ LV, y.1 ∈ F ∧ Y.IsTrimSet y.1 y.2)
    (hrefl : ∀ p ∈ F, p ∉ Order.PosetOrder.irreflexiveSet P → p ∈ F₁ ∨ p ∈ F₂)
    (hirr : ∀ p ∈ F, p ∈ Order.PosetOrder.irreflexiveSet P →
      (n₁ p ≠ 0 → p ∈ F₁) ∧ (n₂ p ≠ 0 → p ∈ F₂))
    (hcnt : ∀ p ∈ F, p ∈ Order.PosetOrder.irreflexiveSet P →
      (LV.map Prod.fst).count p = n₁ p + n₂ p) :
    ∃ (pile1 pile2 : List (P × CompactOpens Z)),
      (pile1.map Prod.snd).Pairwise Disjoint ∧
      (pile2.map Prod.snd).Pairwise Disjoint ∧
      Disjoint (listSup (pile1.map Prod.snd)) (listSup (pile2.map Prod.snd)) ∧
      listSup (pile1.map Prod.snd) ⊔ listSup (pile2.map Prod.snd) =
        listSup (LV.map Prod.snd) ∧
      (∀ y ∈ pile1, y.1 ∈ F ∧ y.1 ∈ F₁ ∧ Y.IsTrimSet y.1 y.2) ∧
      (∀ y ∈ pile2, y.1 ∈ F ∧ y.1 ∈ F₂ ∧ Y.IsTrimSet y.1 y.2) ∧
      (∀ p ∈ F, p ∈ Order.PosetOrder.irreflexiveSet P →
        (pile1.map Prod.fst).count p = n₁ p ∧ (pile2.map Prod.fst).count p = n₂ p) ∧
      (∀ p ∈ LV.map Prod.fst, p ∉ Order.PosetOrder.irreflexiveSet P →
        (p ∈ F₁ → p ∈ pile1.map Prod.fst) ∧ (p ∈ F₂ → p ∈ pile2.map Prod.fst)) := by
  induction LV generalizing n₁ n₂ with
  | nil =>
    refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, by simp [listSup],
      by simp [listSup], by simp, by simp, fun p hpF hpirr ↦ ?_, by simp⟩
    have h0 := hcnt p hpF hpirr
    simp only [List.map_nil, List.count_nil] at h0 ⊢; omega
  | cons pe LV' ih =>
    rcases pe with ⟨p, E⟩
    rw [List.map_cons, List.pairwise_cons] at hd
    obtain ⟨hpF, hEtr⟩ := ht (p, E) List.mem_cons_self
    have hE_disj : Disjoint E (listSup (LV'.map Prod.snd)) := disjoint_listSup_right.mpr hd.1
    have ht' : ∀ y ∈ LV', y.1 ∈ F ∧ Y.IsTrimSet y.1 y.2 :=
      fun y hy ↦ ht y (List.mem_cons_of_mem (p, E) hy)
    by_cases hpirr : p ∈ Order.PosetOrder.irreflexiveSet P
    · have hcp := hcnt p hpF hpirr
      rw [List.map_cons, List.count_cons_self] at hcp
      by_cases hn1 : n₁ p ≠ 0
      · let n₁' := Function.update n₁ p (n₁ p - 1)
        obtain ⟨p1', p2', hd1, hd2, hdisj', hsup', hmem1, hmem2, hc', hrefl'⟩ :=
          ih n₁' n₂ hd.2 ht'
            (fun q hqF hqi ↦ if hqp : q = p then hqp ▸ ⟨fun _ ↦ (hirr p hpF hpirr).1 hn1,
              (hirr p hpF hpirr).2⟩ else by simpa [n₁', hqp] using hirr q hqF hqi)
            (fun q hqF hqi ↦ by
              by_cases hqp : q = p
              · subst hqp; simp only [n₁', Function.update_self]; omega
              · simpa [List.map_cons, List.count_cons, Ne.symm hqp, n₁', hqp] using
                  hcnt q hqF hqi)
        obtain ⟨⟨hd1', hd2'⟩, hd12', hs'⟩ := prepend_pile (a₁ := [(p, E)]) (a₂ := [])
          (by simp) (by simp) (by simp [listSup]) (by simp [listSup]) hE_disj hd1 hd2 hdisj' hsup'
        refine ⟨(p, E) :: p1', p2', hd1', hd2', hd12', hs',
          fun y hy ↦ (List.mem_cons.mp hy).elim
            (fun h ↦ h ▸ ⟨hpF, (hirr p hpF hpirr).1 hn1, hEtr⟩) (hmem1 y), hmem2,
          fun q hqF hqi ↦ ?_, fun q hq hqn ↦ ?_⟩
        · obtain ⟨hc1, hc2⟩ := hc' q hqF hqi
          by_cases hqp : q = p
          · subst hqp; simp only [n₁', Function.update_self] at hc1
            simp only [List.map_cons, List.count_cons_self]; exact ⟨by omega, hc2⟩
          · simp only [n₁', Function.update_of_ne hqp] at hc1
            simpa [List.map_cons, List.count_cons, Ne.symm hqp] using And.intro hc1 hc2
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact (hqn hpirr).elim
          · exact ⟨fun h1 ↦ List.mem_cons_of_mem p ((hrefl' q hq' hqn).1 h1),
              (hrefl' q hq' hqn).2⟩
      · push Not at hn1
        have hn2 : n₂ p ≠ 0 := by omega
        let n₂' := Function.update n₂ p (n₂ p - 1)
        obtain ⟨p1', p2', hd1, hd2, hdisj', hsup', hmem1, hmem2, hc', hrefl'⟩ :=
          ih n₁ n₂' hd.2 ht'
            (fun q hqF hqi ↦ if hqp : q = p then hqp ▸ ⟨(hirr p hpF hpirr).1,
              fun _ ↦ (hirr p hpF hpirr).2 hn2⟩ else by simpa [n₂', hqp] using hirr q hqF hqi)
            (fun q hqF hqi ↦ by
              by_cases hqp : q = p
              · subst hqp; simp only [n₂', Function.update_self]; omega
              · simpa [List.map_cons, List.count_cons, Ne.symm hqp, n₂', hqp] using
                  hcnt q hqF hqi)
        obtain ⟨⟨hd1', hd2'⟩, hd12', hs'⟩ := prepend_pile (a₁ := []) (a₂ := [(p, E)])
          (by simp) (by simp) (by simp [listSup]) (by simp [listSup]) hE_disj hd1 hd2 hdisj' hsup'
        refine ⟨p1', (p, E) :: p2', hd1', hd2', hd12', hs', hmem1,
          fun y hy ↦ (List.mem_cons.mp hy).elim
            (fun h ↦ h ▸ ⟨hpF, (hirr p hpF hpirr).2 hn2, hEtr⟩) (hmem2 y),
          fun q hqF hqi ↦ ?_, fun q hq hqn ↦ ?_⟩
        · obtain ⟨hc1, hc2⟩ := hc' q hqF hqi
          by_cases hqp : q = p
          · subst hqp; simp only [n₂', Function.update_self] at hc2
            simp only [List.map_cons, List.count_cons_self]; exact ⟨hc1, by omega⟩
          · simp only [n₂', Function.update_of_ne hqp] at hc2
            simpa [List.map_cons, List.count_cons, Ne.symm hqp] using And.intro hc1 hc2
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact (hqn hpirr).elim
          · exact ⟨(hrefl' q hq' hqn).1,
              fun h2 ↦ List.mem_cons_of_mem p ((hrefl' q hq' hqn).2 h2)⟩
    · have hprefl : p < p := by simpa [Order.PosetOrder.mem_irreflexiveSet] using hpirr
      obtain ⟨p1', p2', hd1, hd2, hdisj', hsup', hmem1, hmem2, hc', hrefl'⟩ :=
        ih n₁ n₂ hd.2 ht' hirr fun q hqF hqi ↦ by
          have hqp : q ≠ p := fun h ↦ hpirr (h ▸ hqi)
          simpa [List.map_cons, List.count_cons, Ne.symm hqp] using hcnt q hqF hqi
      have hc_skip : ∀ (a₁ a₂ : List (P × CompactOpens Z)),
          (∀ y ∈ a₁, y.1 = p) → (∀ y ∈ a₂, y.1 = p) →
          ∀ q ∈ F, q ∈ Order.PosetOrder.irreflexiveSet P →
            (((a₁ ++ p1').map Prod.fst).count q = n₁ q ∧
              ((a₂ ++ p2').map Prod.fst).count q = n₂ q) := by
        intro a₁ a₂ ha₁ ha₂ q hqF hqi
        have hqp : q ≠ p := fun h ↦ hpirr (h ▸ hqi)
        have hc0₁ : (a₁.map Prod.fst).count q = 0 := List.count_eq_zero.mpr fun h ↦
          let ⟨y, hy, hyq⟩ := List.mem_map.mp h; hqp (hyq.symm.trans (ha₁ y hy))
        have hc0₂ : (a₂.map Prod.fst).count q = 0 := List.count_eq_zero.mpr fun h ↦
          let ⟨y, hy, hyq⟩ := List.mem_map.mp h; hqp (hyq.symm.trans (ha₂ y hy))
        simp only [List.map_append, List.count_append, hc0₁, hc0₂, zero_add]
        exact hc' q hqF hqi
      by_cases hp1 : p ∈ F₁
      · by_cases hp2 : p ∈ F₂
        · obtain ⟨B, hBE, hBtr, hEBtr⟩ :=
            hY.exists_trimSet_le_and_sdiff hEtr hprefl hEtr.mem_trimIndex
          obtain ⟨⟨hd1', hd2'⟩, hd12', hs'⟩ := prepend_pile (a₁ := [(p, B)]) (a₂ := [(p, E \ B)])
            (by simp) (by simp) (by simp [listSup, disjoint_sdiff_self_right])
            (by simp [listSup, sup_sdiff_cancel' le_rfl hBE]) hE_disj hd1 hd2 hdisj' hsup'
          refine ⟨(p, B) :: p1', (p, E \ B) :: p2', hd1', hd2', hd12', hs',
            fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ ⟨hpF, hp1, hBtr⟩) (hmem1 y),
            fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ ⟨hpF, hp2, hEBtr⟩) (hmem2 y),
            hc_skip [(p, B)] [(p, E \ B)] (by simp) (by simp), fun q hq hqn ↦ ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨fun _ ↦ List.mem_cons_self, fun _ ↦ List.mem_cons_self⟩
          · exact ⟨fun h1 ↦ List.mem_cons_of_mem p ((hrefl' q hq' hqn).1 h1),
              fun h2 ↦ List.mem_cons_of_mem p ((hrefl' q hq' hqn).2 h2)⟩
        · obtain ⟨⟨hd1', hd2'⟩, hd12', hs'⟩ := prepend_pile (a₁ := [(p, E)]) (a₂ := [])
            (by simp) (by simp) (by simp [listSup]) (by simp [listSup]) hE_disj hd1 hd2 hdisj' hsup'
          refine ⟨(p, E) :: p1', p2', hd1', hd2', hd12', hs',
            fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ ⟨hpF, hp1, hEtr⟩) (hmem1 y),
            hmem2, hc_skip [(p, E)] [] (by simp) (by simp), fun q hq hqn ↦ ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨fun _ ↦ List.mem_cons_self, fun h2 ↦ (hp2 h2).elim⟩
          · exact ⟨fun h1 ↦ List.mem_cons_of_mem p ((hrefl' q hq' hqn).1 h1),
              (hrefl' q hq' hqn).2⟩
      · have hp2 : p ∈ F₂ := (hrefl p hpF hpirr).resolve_left hp1
        obtain ⟨⟨hd1', hd2'⟩, hd12', hs'⟩ := prepend_pile (a₁ := []) (a₂ := [(p, E)])
          (by simp) (by simp) (by simp [listSup]) (by simp [listSup]) hE_disj hd1 hd2 hdisj' hsup'
        refine ⟨p1', (p, E) :: p2', hd1', hd2', hd12', hs', hmem1,
          fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ ⟨hpF, hp2, hEtr⟩) (hmem2 y),
          hc_skip [] [(p, E)] (by simp) (by simp), fun q hq hqn ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨fun h1 ↦ (hp1 h1).elim, fun _ ↦ List.mem_cons_self⟩
        · exact ⟨(hrefl' q hq' hqn).1,
            fun h2 ↦ List.mem_cons_of_mem p ((hrefl' q hq' hqn).2 h2)⟩

private lemma typeCardRel_forth [IsBooleanSpace W] [IsBooleanSpace Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsSemiTrim) (hY : Y.IsSemiTrim)
    {u u₁ : CompactOpens W} {v : CompactOpens Z}
    (hu₁ : u₁ ≤ u)
    (hrel : typeCardRel X Y u v)
    (hidx : X.trimIndex ∩ X.type (u : Set W) = Y.trimIndex ∩ Y.type (v : Set Z)) :
    ∃ v₁ : CompactOpens Z, v₁ ≤ v ∧
      typeCardRel X Y u₁ v₁ ∧ typeCardRel X Y (u \ u₁) (v \ v₁) := by
  classical
  let u₂ : CompactOpens W := u \ u₁
  have hu_sup : u₁ ⊔ u₂ = u := sup_sdiff_cancel' le_rfl hu₁
  have hu_disj : Disjoint u₁ u₂ := disjoint_sdiff_self_right
  have htype_u : X.type (u : Set W) = X.type (u₁ : Set W) ∪ X.type (u₂ : Set W) := by
    rw [← hu_sup, CompactOpens.coe_sup, X.type_union]
  set F := Order.PosetOrder.minElems (Y.type (v : Set Z))
  have hFX : Order.PosetOrder.minElems (X.type (u : Set W)) = F := by rw [hrel.1]
  obtain ⟨_, _, hFv_eq⟩ := hY.finite_minElems_and_upperClosure v
  obtain ⟨hF₁fin, hF₁idx, hFu₁_eq⟩ := hX.finite_minElems_and_upperClosure u₁
  obtain ⟨hF₂fin, hF₂idx, hFu₂_eq⟩ := hX.finite_minElems_and_upperClosure u₂
  set F₁ := Order.PosetOrder.minElems (X.type (u₁ : Set W))
  set F₂ := Order.PosetOrder.minElems (X.type (u₂ : Set W))
  have hF₁Y : F₁ ⊆ Y.trimIndex := fun q hq ↦
    ((hidx ▸ (⟨hF₁idx hq, X.type_mono hu₁ hq.1⟩ : q ∈ X.trimIndex ∩ X.type u)) :
      q ∈ Y.trimIndex ∩ Y.type v).1
  have hF₂Y : F₂ ⊆ Y.trimIndex := fun r hr ↦
    ((hidx ▸ (⟨hF₂idx hr, X.type_mono sdiff_le hr.1⟩ : r ∈ X.trimIndex ∩ X.type u)) :
      r ∈ Y.trimIndex ∩ Y.type v).1
  have hF_in_F₁ : ∀ p ∈ F, p ∈ X.type (u₁ : Set W) ↔ p ∈ F₁ := fun p hpF ↦
    ⟨fun hp1 ↦ ⟨hp1, fun r hr hle ↦ (hFX.symm ▸ hpF).2 r (X.type_mono hu₁ hr) hle⟩, fun h ↦ h.1⟩
  have hF_in_F₂ : ∀ p ∈ F, p ∈ X.type (u₂ : Set W) ↔ p ∈ F₂ := fun p hpF ↦
    ⟨fun hp2 ↦ ⟨hp2, fun r hr hle ↦ (hFX.symm ▸ hpF).2 r (X.type_mono sdiff_le hr) hle⟩,
      fun h ↦ h.1⟩
  obtain ⟨_, _, _, _, _, hfu⟩ := hX.exists_finset_trim_partition u
  obtain ⟨_, _, _, _, _, hfu₁⟩ := hX.exists_finset_trim_partition u₁
  obtain ⟨_, _, _, _, _, hfu₂⟩ := hX.exists_finset_trim_partition u₂
  obtain ⟨sv, hsvd, hsvsup, hsvtr, _, _⟩ := hY.exists_finset_trim_partition v
  let LV : List (P × CompactOpens Z) :=
    sv.attach.toList.map fun C ↦ (Classical.choose (hsvtr C.1 C.2), C.1)
  have hLV_d : (LV.map Prod.snd).Pairwise Disjoint := by
    have hnd : (LV.map Prod.snd).Nodup := by
      rw [List.map_map]; simp only [Function.comp_def]
      exact (Finset.nodup_toList _).map Subtype.val_injective
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne ↦ ?_) hnd
    rw [List.map_map] at ha hb
    simp only [Function.comp_def, List.mem_map, Finset.mem_toList, Finset.mem_attach,
      true_and, Subtype.exists, exists_prop, exists_eq_right] at ha hb
    exact hsvd ha hb hne
  have hLV_t : ∀ y ∈ LV, y.1 ∈ F ∧ Y.IsTrimSet y.1 y.2 := by
    intro y hy
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hy
    exact Classical.choose_spec (hsvtr C.1 C.2)
  have hLV_sup : listSup (LV.map Prod.snd) = v := by
    rw [← hsvsup]; ext z
    rw [coe_listSup, CompactOpens.coe_finsetSup, List.map_map]
    simp
  have hF_mem_LV : ∀ p ∈ F, p ∈ LV.map Prod.fst := by
    intro p hpF
    have hpv : p ∈ Y.type ((listSup (LV.map Prod.snd) : CompactOpens Z) : Set Z) := by
      rw [hLV_sup]; exact hpF.1
    rw [listSup_type LV (fun y hy ↦ (hLV_t y hy).2), Order.PosetOrder.mem_upperClosure] at hpv
    obtain ⟨r, hrLV, hrp⟩ := hpv
    obtain ⟨y, hyLV, rfl⟩ := List.mem_map.mp hrLV
    exact hpF.2 y.1 (hLV_t y hyLV).1.1 hrp ▸ hrLV
  let n₁ : P → ℕ := fun p ↦ ((u₁ : Set W) ∩ X.part p).ncard
  let n₂ : P → ℕ := fun p ↦ ((u₂ : Set W) ∩ X.part p).ncard
  obtain ⟨pile1, pile2, hdp1_0, hdp2_0, hp12_disj, hp12_sup, hmem1, hmem2, hcnt12, hrefl12⟩ :=
    split_pile hY LV n₁ n₂ hLV_d hLV_t
      (fun p hpF _ ↦ by
        have hpu : p ∈ X.type (u : Set W) := (hFX.symm ▸ hpF).1
        rw [htype_u] at hpu
        exact hpu.imp (hF_in_F₁ p hpF).mp (hF_in_F₂ p hpF).mp)
      (fun p hpF _ ↦
        ⟨fun hne ↦ (hF_in_F₁ p hpF).mp (mem_type.mpr (Set.nonempty_of_ncard_ne_zero hne)),
         fun hne ↦ (hF_in_F₂ p hpF).mp (mem_type.mpr (Set.nonempty_of_ncard_ne_zero hne))⟩)
      (fun p hpF hpirr ↦ by
        have hpX : p ∈ Order.PosetOrder.minElems (X.type (u : Set W)) := hFX.symm ▸ hpF
        have hvc := (listSup_ncard LV hLV_d (fun y hy ↦ (hLV_t y hy).2) hpirr
          (fun r hr hle ↦ by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
            exact hpF.2 y.1 (hLV_t y hy).1.1 hle)).2
        rw [hLV_sup, ← hrel.2 p ⟨hpX, hpirr⟩, ← hu_sup, CompactOpens.coe_sup,
          Set.union_inter_distrib_right] at hvc
        have hfu_p := (hfu p hpX hpirr).1
        have hd_p : Disjoint ((u₁ : Set W) ∩ X.part p) ((u₂ : Set W) ∩ X.part p) :=
          Disjoint.mono Set.inter_subset_left Set.inter_subset_left
            (compactOpens_disjoint_coe hu_disj)
        rw [Set.ncard_union_eq hd_p
          (hfu_p.subset (Set.inter_subset_inter_left _ hu₁))
          (hfu_p.subset (Set.inter_subset_inter_left _ (sdiff_le : u₂ ≤ u)))] at hvc
        exact hvc.symm)
  let out₁ : List P := (hF₁fin.toFinset.filter (· ∉ F)).toList
  let mult₁ : P → ℕ := fun q ↦
    if q ∈ Order.PosetOrder.irreflexiveSet P then n₁ q else 1
  let reqs₁ : List P := out₁.flatMap fun q ↦ List.replicate (mult₁ q) q
  let out₂ : List P := (hF₂fin.toFinset.filter (· ∉ F)).toList
  let mult₂ : P → ℕ := fun r ↦
    if r ∈ Order.PosetOrder.irreflexiveSet P then n₂ r else 1
  let reqs₂ : List P := out₂.flatMap fun r ↦ List.replicate (mult₂ r) r
  have hreqs₁ : ∀ q ∈ reqs₁, q ∈ Y.trimIndex ∧ ∃ p ∈ pile2.map Prod.fst, p < q := by
    intro q hq
    simp only [reqs₁, out₁, List.mem_flatMap, List.mem_replicate, Finset.mem_toList,
      Finset.mem_filter, Set.Finite.mem_toFinset] at hq
    obtain ⟨_, ⟨hqF₁, hqnF⟩, _, rfl⟩ := hq
    obtain ⟨p, hpF, hpq⟩ := hFv_eq ▸ (hrel.1 ▸ X.type_mono hu₁ hqF₁.1 : q ∈ Y.type v)
    have hpne : p ≠ q := fun h ↦ hqnF (h ▸ hpF)
    have hpn1 : p ∉ X.type (u₁ : Set W) := fun hp1 ↦ hpne (hqF₁.2 p hp1 hpq)
    have hpu : p ∈ X.type (u : Set W) := by rw [hrel.1]; exact hpF.1
    rw [htype_u] at hpu
    have hp2 : p ∈ F₂ := (hF_in_F₂ p hpF).mp (hpu.resolve_left hpn1)
    refine ⟨hF₁Y hqF₁, p, ?_, hpq.resolve_right hpne⟩
    by_cases hpirr : p ∈ Order.PosetOrder.irreflexiveSet P
    · rw [← List.count_pos_iff, (hcnt12 p hpF hpirr).2]
      exact (Set.ncard_pos (hfu₂ p hp2 hpirr).1).mpr (mem_type.mp hp2.1)
    · exact (hrefl12 p (hF_mem_LV p hpF) hpirr).2 hp2
  have hreqs₂ : ∀ r ∈ reqs₂, r ∈ Y.trimIndex ∧ ∃ p ∈ pile1.map Prod.fst, p < r := by
    intro r hr
    simp only [reqs₂, out₂, List.mem_flatMap, List.mem_replicate, Finset.mem_toList,
      Finset.mem_filter, Set.Finite.mem_toFinset] at hr
    obtain ⟨_, ⟨hrF₂, hrnF⟩, _, rfl⟩ := hr
    obtain ⟨p, hpF, hpr⟩ := hFv_eq ▸ (hrel.1 ▸ X.type_mono sdiff_le hrF₂.1 : r ∈ Y.type v)
    have hpne : p ≠ r := fun h ↦ hrnF (h ▸ hpF)
    have hpn2 : p ∉ X.type (u₂ : Set W) := fun hp2 ↦ hpne (hrF₂.2 p hp2 hpr)
    have hpu : p ∈ X.type (u : Set W) := by rw [hrel.1]; exact hpF.1
    rw [htype_u] at hpu
    have hp1 : p ∈ F₁ := (hF_in_F₁ p hpF).mp (hpu.resolve_right hpn2)
    refine ⟨hF₂Y hrF₂, p, ?_, hpr.resolve_right hpne⟩
    by_cases hpirr : p ∈ Order.PosetOrder.irreflexiveSet P
    · rw [← List.count_pos_iff, (hcnt12 p hpF hpirr).1]
      exact (Set.ncard_pos (hfu₁ p hp1 hpirr).1).mpr (mem_type.mp hp1.1)
    · exact (hrefl12 p (hF_mem_LV p hpF) hpirr).1 hp1
  obtain ⟨peeled1, pile2', hp1_fst, hp2'_fst, hdp1, hdp2', hd_peel2, htp1, htp2', hsup_peel2⟩ :=
    peel_many hY reqs₁ pile2 hdp2_0 (fun y hy ↦ (hmem2 y hy).2.2) hreqs₁
  obtain ⟨peeled2, pile1', hp2_fst, hp1'_fst, hdp2, hdp1', hd_peel1, htp2, htp1', hsup_peel1⟩ :=
    peel_many hY reqs₂ pile1 hdp1_0 (fun y hy ↦ (hmem1 y hy).2.2) hreqs₂
  let LY₁ := pile1' ++ peeled1
  let LY₂ := pile2' ++ peeled2
  let v₁ := listSup (LY₁.map Prod.snd)
  let v₂ := listSup (LY₂.map Prod.snd)
  have hv₁₂_sup : v₁ ⊔ v₂ = v := by
    simp only [v₁, v₂, LY₁, LY₂, List.map_append, listSup_append]
    calc (listSup (pile1'.map Prod.snd) ⊔ listSup (peeled1.map Prod.snd)) ⊔
          (listSup (pile2'.map Prod.snd) ⊔ listSup (peeled2.map Prod.snd))
        = (listSup (peeled2.map Prod.snd) ⊔ listSup (pile1'.map Prod.snd)) ⊔
          (listSup (peeled1.map Prod.snd) ⊔ listSup (pile2'.map Prod.snd)) := by ac_rfl
      _ = listSup (pile1.map Prod.snd) ⊔ listSup (pile2.map Prod.snd) := by
          rw [hsup_peel1, hsup_peel2]
      _ = v := hp12_sup.trans hLV_sup
  have hv₁₂_disj : Disjoint v₁ v₂ := by
    simp only [v₁, v₂, LY₁, LY₂, List.map_append, listSup_append]
    exact Disjoint.sup_left
      (Disjoint.sup_right
        (hp12_disj.mono (hsup_peel1 ▸ le_sup_right) (hsup_peel2 ▸ le_sup_right))
        hd_peel1.symm)
      (Disjoint.sup_right hd_peel2
        (hp12_disj.symm.mono (hsup_peel2 ▸ le_sup_left) (hsup_peel1 ▸ le_sup_left)))
  have hv_sdiff : v \ v₁ = v₂ := by
    ext z
    have hd := Set.disjoint_left.mp (compactOpens_disjoint_coe hv₁₂_disj)
    have hs := congrArg (fun K : CompactOpens Z ↦ z ∈ (K : Set Z)) hv₁₂_sup
    simp only [CompactOpens.coe_sdiff, CompactOpens.coe_sup, Set.mem_sdiff,
      Set.mem_union] at hs ⊢
    exact ⟨fun ⟨hzv, hzn1⟩ ↦ (hs.mpr hzv).resolve_left hzn1,
      fun hzv2 ↦ ⟨hs.mp (Or.inr hzv2), fun hzv1 ↦ hd hzv1 hzv2⟩⟩
  have hcheck : ∀ (u₀ : CompactOpens W) (Fu : Set P)
      (hFu_eq : Fu = Order.PosetOrder.minElems (X.type (u₀ : Set W)))
      (hFu_fin : Fu.Finite) (htu : X.type (u₀ : Set W) = Order.PosetOrder.upperClosure Fu)
      (hfu₀ : ∀ q ∈ Order.PosetOrder.minElems (X.type (u₀ : Set W)),
        q ∈ Order.PosetOrder.irreflexiveSet P → ((u₀ : Set W) ∩ X.part q).Finite)
      (pile0 LY : List (P × CompactOpens Z))
      (_ : (LY.map Prod.snd).Pairwise Disjoint)
      (_ : ∀ y ∈ LY, Y.IsTrimSet y.1 y.2)
      (_ : ∀ y ∈ pile0, y.1 ∈ F ∧ y.1 ∈ Fu ∧ Y.IsTrimSet y.1 y.2)
      (_ : ∀ p ∈ F, p ∈ Order.PosetOrder.irreflexiveSet P →
        (pile0.map Prod.fst).count p = ((u₀ : Set W) ∩ X.part p).ncard)
      (_ : ∀ p ∈ F, p ∉ Order.PosetOrder.irreflexiveSet P →
        p ∈ Fu → p ∈ pile0.map Prod.fst)
      (_ : LY.map Prod.fst = pile0.map Prod.fst ++
        ((hFu_fin.toFinset.filter (· ∉ F)).toList.flatMap fun q ↦
          List.replicate
            (if q ∈ Order.PosetOrder.irreflexiveSet P then
              ((u₀ : Set W) ∩ X.part q).ncard else 1) q)),
      typeCardRel X Y u₀ (listSup (LY.map Prod.snd)) := by
    intro u₀ Fu hFu_eq hFu_fin htu hfu₀ pile0 LY hdY htY hmem0 hcnt0 hrefl0 hfstY
    let mult := fun q ↦
      if q ∈ Order.PosetOrder.irreflexiveSet P then ((u₀ : Set W) ∩ X.part q).ncard else 1
    have hset : {r | r ∈ LY.map Prod.fst} = Fu := by
      ext q
      rw [Set.mem_ofPred, hfstY, List.mem_append]
      refine ⟨fun h ↦ h.elim
        (fun h0 ↦ let ⟨y, hy, hyq⟩ := List.mem_map.mp h0; hyq ▸ (hmem0 y hy).2.1)
        (fun hout ↦ by
          simp only [List.mem_flatMap, List.mem_replicate, Finset.mem_toList,
            Finset.mem_filter, Set.Finite.mem_toFinset] at hout
          obtain ⟨r, ⟨hrFu, _⟩, _, rfl⟩ := hout; exact hrFu), fun hqFu ↦ ?_⟩
      by_cases hqF : q ∈ F
      · refine Or.inl ?_
        by_cases hqirr : q ∈ Order.PosetOrder.irreflexiveSet P
        · rw [← List.count_pos_iff, hcnt0 q hqF hqirr]
          exact (Set.ncard_pos (hfu₀ q (hFu_eq ▸ hqFu) hqirr)).mpr
            (mem_type.mp (hFu_eq ▸ hqFu).1)
        · exact hrefl0 q hqF hqirr hqFu
      · refine Or.inr ?_
        simp only [List.mem_flatMap, List.mem_replicate, Finset.mem_toList,
          Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨q, ⟨hqFu, hqF⟩, ?_, rfl⟩
        by_cases hqirr : q ∈ Order.PosetOrder.irreflexiveSet P
        · simp only [hqirr, ite_true]
          exact ((Set.ncard_pos (hfu₀ q (hFu_eq ▸ hqFu) hqirr)).mpr
            (mem_type.mp (hFu_eq ▸ hqFu).1)).ne'
        · simp [hqirr]
    have htype_eq : X.type (u₀ : Set W) =
        Y.type ((listSup (LY.map Prod.snd) : CompactOpens Z) : Set Z) := by
      rw [listSup_type LY htY, hset, htu]
    refine ⟨htype_eq, fun q ⟨hqmin, hqirr⟩ ↦ ?_⟩
    have hnc := (listSup_ncard LY hdY htY hqirr fun r hr hle ↦ by
      have hrFu : r ∈ Fu := hset ▸ hr
      exact hqmin.2 r (hFu_eq ▸ hrFu).1 hle).2
    rw [hnc, hfstY, List.count_append,
      count_flatMap_replicate (Finset.nodup_toList _) mult]
    by_cases hqF : q ∈ F
    · simp [hqF, hcnt0 q hqF hqirr]
    · have hq0 : (pile0.map Prod.fst).count q = 0 := List.count_eq_zero.mpr fun h0 ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h0; exact hqF (hmem0 y hy).1
      have hqFu : q ∈ Fu := hFu_eq ▸ hqmin
      have hqnlt : ¬ q < q := hqirr
      simp [hq0, hqFu, hqF, mult, Order.PosetOrder.mem_irreflexiveSet, hqnlt]
  have hd_Y1 : (LY₁.map Prod.snd).Pairwise Disjoint := by
    rw [List.map_append, List.pairwise_append]
    exact ⟨hdp1', hdp1, fun a ha b hb ↦ hp12_disj.mono
      ((le_listSup_of_mem ha).trans (hsup_peel1 ▸ le_sup_right))
      ((le_listSup_of_mem hb).trans (hsup_peel2 ▸ le_sup_left))⟩
  have hd_Y2 : (LY₂.map Prod.snd).Pairwise Disjoint := by
    rw [List.map_append, List.pairwise_append]
    exact ⟨hdp2', hdp2, fun a ha b hb ↦ hp12_disj.symm.mono
      ((le_listSup_of_mem ha).trans (hsup_peel2 ▸ le_sup_right))
      ((le_listSup_of_mem hb).trans (hsup_peel1 ▸ le_sup_left))⟩
  have hrel₁ : typeCardRel X Y u₁ v₁ :=
    hcheck u₁ F₁ rfl hF₁fin hFu₁_eq (fun q hq hqi ↦ (hfu₁ q hq hqi).1) pile1 LY₁ hd_Y1
      (fun y hy ↦ (List.mem_append.mp hy).elim (htp1' y) (htp1 y)) hmem1
      (fun p hpF hpi ↦ (hcnt12 p hpF hpi).1)
      (fun p hpF hpn hp1 ↦ (hrefl12 p (hF_mem_LV p hpF) hpn).1 hp1)
      (by simp [LY₁, hp1'_fst, hp1_fst, reqs₁, out₁, mult₁, n₁])
  have hrel₂ : typeCardRel X Y u₂ v₂ :=
    hcheck u₂ F₂ rfl hF₂fin hFu₂_eq (fun q hq hqi ↦ (hfu₂ q hq hqi).1) pile2 LY₂ hd_Y2
      (fun y hy ↦ (List.mem_append.mp hy).elim (htp2' y) (htp2 y)) hmem2
      (fun p hpF hpi ↦ (hcnt12 p hpF hpi).2)
      (fun p hpF hpn hp2 ↦ (hrefl12 p (hF_mem_LV p hpF) hpn).2 hp2)
      (by simp [LY₂, hp2'_fst, hp2_fst, reqs₂, out₂, mult₂, n₂])
  exact ⟨v₁, hv₁₂_sup ▸ le_sup_left, hrel₁, hv_sdiff.symm ▸ hrel₂⟩

private lemma typeCardRel_isTrimSet_iff {X : PosetPartition W P} {Y : PosetPartition Z P}
    {u : CompactOpens W} {v : CompactOpens Z} (h : typeCardRel X Y u v) (p : P) :
    X.IsTrimSet p u ↔ Y.IsTrimSet p v := by
  rw [isTrimSet_iff_ncard_eq_one, isTrimSet_iff_ncard_eq_one, h.1]
  refine and_congr_right fun htp ↦ forall_congr' fun hpirr ↦ ?_
  have hpmin : p ∈ Order.PosetOrder.minElems (X.type (u : Set W)) := by
    rw [h.1, htp, minElems_upperClosure_singleton]; rfl
  rw [h.2 p ⟨hpmin, hpirr⟩]

/-- Two-space type-and-multiplicity-preserving Vaught isomorphism theorem for semi-trim
`P`-partitions on second-countable Boolean spaces: if `A : CompactOpens W` and
`B : CompactOpens Z` have equal `type`, matching active trim indices inside that `type`, and
equal point counts on all discrete minimal indices of `type`, then `Set.Iic A ≃o Set.Iic B` via
an order isomorphism preserving `type`, discrete minimal cardinalities, and `p`-trim sets on
every compact-open sub-element. -/
theorem IsSemiTrim.exists_compactOpen_orderIso
    [IsBooleanSpace W] [SecondCountableTopology W]
    [IsBooleanSpace Z] [SecondCountableTopology Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsSemiTrim) (hY : Y.IsSemiTrim)
    (A : CompactOpens W) (B : CompactOpens Z)
    (htype : X.type (A : Set W) = Y.type (B : Set Z))
    (hidx : X.trimIndex ∩ X.type (A : Set W) = Y.trimIndex ∩ Y.type (B : Set Z))
    (hcard : ∀ p ∈ Order.PosetOrder.minElems (X.type (A : Set W)) ∩
        Order.PosetOrder.irreflexiveSet P,
      ((A : Set W) ∩ X.part p).ncard = ((B : Set Z) ∩ Y.part p).ncard) :
    ∃ e : Set.Iic A ≃o Set.Iic B,
      ∀ u : Set.Iic A,
        X.type (u.1 : Set W) = Y.type ((e u).1 : Set Z) ∧
        (∀ p ∈ Order.PosetOrder.minElems (X.type (u.1 : Set W)) ∩
            Order.PosetOrder.irreflexiveSet P,
          ((u.1 : Set W) ∩ X.part p).ncard = (((e u).1 : Set Z) ∩ Y.part p).ncard) ∧
        (∀ p : P, X.IsTrimSet p u.1 ↔ Y.IsTrimSet p (e u).1) := by
  have hR : BooleanAlgebra.IsVaughtRelation
      (fun (u : Set.Iic A) (v : Set.Iic B) ↦ typeCardRel X Y u.1 v.1) :=
    { rel_top := ⟨htype, hcard⟩
      eq_bot_iff {u v} h := by
        rw [Subtype.ext_iff, Subtype.ext_iff]
        change u.1 = ⊥ ↔ v.1 = ⊥
        rw [compactOpen_eq_bot_iff_type_empty (isSemiTrim_iff.mp hX).1,
          compactOpen_eq_bot_iff_type_empty (isSemiTrim_iff.mp hY).1, h.1]
      forth {u v} h u₁ hu₁ := by
        have hidx_u : X.trimIndex ∩ X.type (u.1 : Set W) =
            Y.trimIndex ∩ Y.type (v.1 : Set Z) := by
          have hsubX : X.type (u.1 : Set W) ⊆ X.type (A : Set W) := X.type_mono u.2
          have hsubY : Y.type (v.1 : Set Z) ⊆ Y.type (B : Set Z) := Y.type_mono v.2
          ext p
          simp only [Set.mem_inter_iff, ← h.1]
          refine ⟨fun ⟨hpX, hpu⟩ ↦ ⟨?_, hpu⟩, fun ⟨hpY, hpu⟩ ↦ ⟨?_, hpu⟩⟩
          · have hpA : p ∈ X.trimIndex ∩ X.type (A : Set W) := ⟨hpX, hsubX hpu⟩
            rw [hidx] at hpA; exact hpA.1
          · have hpB : p ∈ Y.trimIndex ∩ Y.type (B : Set Z) := ⟨hpY, hsubY (h.1 ▸ hpu)⟩
            rw [← hidx] at hpB; exact hpB.1
        obtain ⟨v₁, hv₁v, h₁, h₂⟩ := typeCardRel_forth hX hY hu₁ h hidx_u
        refine ⟨⟨v₁, hv₁v.trans v.2⟩, hv₁v, h₁, ?_⟩
        rw [Set.Iic.coe_sdiff, Set.Iic.coe_sdiff]
        exact h₂
      back {u v} h v₁ hv₁ := by
        have hidx_v : Y.trimIndex ∩ Y.type (v.1 : Set Z) =
            X.trimIndex ∩ X.type (u.1 : Set W) := by
          have hsubX : X.type (u.1 : Set W) ⊆ X.type (A : Set W) := X.type_mono u.2
          have hsubY : Y.type (v.1 : Set Z) ⊆ Y.type (B : Set Z) := Y.type_mono v.2
          ext p
          simp only [Set.mem_inter_iff, h.1]
          refine ⟨fun ⟨hpY, hpv⟩ ↦ ⟨?_, hpv⟩, fun ⟨hpX, hpv⟩ ↦ ⟨?_, hpv⟩⟩
          · have hpB : p ∈ Y.trimIndex ∩ Y.type (B : Set Z) := ⟨hpY, hsubY hpv⟩
            rw [← hidx] at hpB; exact hpB.1
          · have hpA : p ∈ X.trimIndex ∩ X.type (A : Set W) := ⟨hpX, hsubX (h.1.symm ▸ hpv)⟩
            rw [hidx] at hpA; exact hpA.1
        obtain ⟨u₁, hu₁u, h₁, h₂⟩ := typeCardRel_forth hY hX hv₁ (typeCardRel_symm h) hidx_v
        refine ⟨⟨u₁, hu₁u.trans u.2⟩, hu₁u, typeCardRel_symm h₁, ?_⟩
        rw [Set.Iic.coe_sdiff, Set.Iic.coe_sdiff]
        exact typeCardRel_symm h₂ }
  have _ : Countable (CompactOpens W) := _root_.IsBooleanSpace.instCountableCompactOpens W
  have _ : Countable (CompactOpens Z) := _root_.IsBooleanSpace.instCountableCompactOpens Z
  obtain ⟨e, he⟩ := hR.exists_orderIso_of_sup_closed fun {u₁ u₂ v₁ v₂} hu hv h₁ h₂ ↦ by
    have hu' : Disjoint u₁.1 u₂.1 := by
      rw [disjoint_iff] at hu ⊢; exact congrArg Subtype.val hu
    have hv' : Disjoint v₁.1 v₂.1 := by
      rw [disjoint_iff] at hv ⊢; exact congrArg Subtype.val hv
    exact typeCardRel_sup hX hY hu' hv' h₁ h₂
  exact ⟨e, fun u ↦ ⟨(he u).1, (he u).2, typeCardRel_isTrimSet_iff (he u)⟩⟩

private lemma trimIdeal_eq_of_iicOrderIso
    [IsBooleanSpace W] [IsBooleanSpace Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim)
    {A : CompactOpens W} {B : CompactOpens Z}
    (e : Set.Iic A ≃o Set.Iic B)
    (he_trim : ∀ (u : Set.Iic A) (p : P), X.IsTrimSet p u.1 ↔ Y.IsTrimSet p (e u).1)
    (w : (A : Set W)) :
    Y.trimIdeal hY (compactOpenHomeomorphOfIicOrderIso e w).1 = X.trimIdeal hX w.1 := by
  let φ := compactOpenHomeomorphOfIicOrderIso e
  refine posetOrder_ideal_ext fun p ↦ ⟨fun hpY ↦ ?_, fun hpX ↦ ?_⟩
  · rw [mem_trimIdeal, mem_trimTypeSet] at hpY
    obtain ⟨C, hwC, hCtr⟩ := hpY
    obtain ⟨r, D, hwD, hDCB, hDtr⟩ := hasTrimBasis_iff.mp (isTrim_iff.mp hY).1
      (φ w).1 ((C : Set Z) ∩ (B : Set Z)) (C.isOpen.inter B.isOpen) ⟨hwC, (φ w).2⟩
    have hpr : Order.PosetOrder.le p r := by
      have hr : r ∈ Y.type (C : Set Z) :=
        Y.type_mono (hDCB.trans Set.inter_subset_left) (mem_type.mpr hDtr.nonempty_inter_part)
      rw [(isTrimSet_iff.mp hCtr).1, Order.PosetOrder.mem_upperClosure] at hr
      obtain ⟨_, rfl, hle⟩ := hr; exact hle
    let uD : Set.Iic A := e.symm ⟨D, hDCB.trans Set.inter_subset_right⟩
    have heuD : e uD = ⟨D, hDCB.trans Set.inter_subset_right⟩ := e.apply_symm_apply _
    have hwuD : w.1 ∈ (uD.1 : Set W) := by
      rw [← mem_compactOpenHomeomorphOfIicOrderIso_iff e w uD, heuD]
      exact hwD
    have huDtr : X.IsTrimSet r uD.1 := (he_trim uD r).mpr (by rw [heuD]; exact hDtr)
    have hrX : r ∈ X.trimIdeal hX w.1 :=
      (mem_trimIdeal hX w.1).mpr (mem_trimTypeSet.mpr ⟨uD.1, hwuD, huDtr⟩)
    exact (X.trimIdeal hX w.1).lower hpr hrX
  · rw [mem_trimIdeal, mem_trimTypeSet] at hpX
    obtain ⟨C, hwC, hCtr⟩ := hpX
    obtain ⟨r, D, hwD, hDCA, hDtr⟩ := hasTrimBasis_iff.mp (isTrim_iff.mp hX).1
      w.1 ((C : Set W) ∩ (A : Set W)) (C.isOpen.inter A.isOpen) ⟨hwC, w.2⟩
    have hpr : Order.PosetOrder.le p r := by
      have hr : r ∈ X.type (C : Set W) :=
        X.type_mono (hDCA.trans Set.inter_subset_left) (mem_type.mpr hDtr.nonempty_inter_part)
      rw [(isTrimSet_iff.mp hCtr).1, Order.PosetOrder.mem_upperClosure] at hr
      obtain ⟨_, rfl, hle⟩ := hr; exact hle
    let uD : Set.Iic A := ⟨D, hDCA.trans Set.inter_subset_right⟩
    have hφD : (φ w : Z) ∈ ((e uD).1 : Set Z) :=
      (mem_compactOpenHomeomorphOfIicOrderIso_iff e w uD).mpr hwD
    have hvDtr : Y.IsTrimSet r (e uD).1 := (he_trim uD r).mp hDtr
    have hrY : r ∈ Y.trimIdeal hY (φ w).1 :=
      (mem_trimIdeal hY (φ w).1).mpr (mem_trimTypeSet.mpr ⟨(e uD).1, hφD, hvDtr⟩)
    exact (Y.trimIdeal hY (φ w).1).lower hpr hrY

/-- Two-space compact-open homeomorphism theorem for trim `P`-partitions on second-countable
Boolean spaces: if `A : CompactOpens W` and `B : CompactOpens Z` have equal `type` and matching
discrete minimal cardinalities, there is a homeomorphism `φ : (A : Set W) ≃ₜ (B : Set Z)`
preserving `trimIdeal` and every part `part p`. -/
theorem IsTrim.exists_compactOpen_posetHomeomorph
    [IsBooleanSpace W] [SecondCountableTopology W]
    [IsBooleanSpace Z] [SecondCountableTopology Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim)
    (A : CompactOpens W) (B : CompactOpens Z)
    (htype : X.type (A : Set W) = Y.type (B : Set Z))
    (hcard : ∀ p ∈ Order.PosetOrder.minElems (X.type (A : Set W)) ∩
        Order.PosetOrder.irreflexiveSet P,
      ((A : Set W) ∩ X.part p).ncard = ((B : Set Z) ∩ Y.part p).ncard) :
    ∃ φ : (A : Set W) ≃ₜ (B : Set Z),
      (∀ w : (A : Set W), Y.trimIdeal hY (φ w).1 = X.trimIdeal hX w.1) ∧
      (∀ (w : (A : Set W)) (p : P), (φ w : Z) ∈ Y.part p ↔ (w : W) ∈ X.part p) ∧
      (∀ p : P, Subtype.val '' (φ '' (Subtype.val ⁻¹' X.part p)) =
        (B : Set Z) ∩ Y.part p) := by
  have hidx : X.trimIndex ∩ X.type (A : Set W) = Y.trimIndex ∩ Y.type (B : Set Z) := by
    rw [hX.trimIndex_eq_univ, hY.trimIndex_eq_univ, htype]
  obtain ⟨e, he⟩ := IsSemiTrim.exists_compactOpen_orderIso hX.isSemiTrim hY.isSemiTrim
    A B htype hidx hcard
  let φ := compactOpenHomeomorphOfIicOrderIso e
  have hidl : ∀ w : (A : Set W), Y.trimIdeal hY (φ w).1 = X.trimIdeal hX w.1 :=
    trimIdeal_eq_of_iicOrderIso hX hY e (fun u p ↦ (he u).2.2 p)
  have hpart : ∀ (w : (A : Set W)) (p : P), (φ w : Z) ∈ Y.part p ↔ (w : W) ∈ X.part p := by
    intro w p
    rw [← hY.trimIdeal_eq_principal_iff, ← hX.trimIdeal_eq_principal_iff, hidl w]
  refine ⟨φ, hidl, hpart, fun p ↦ ?_⟩
  ext z
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
  refine ⟨fun ⟨b, ⟨a, ha, hab⟩, hbz⟩ ↦ ?_, fun ⟨hzB, hzp⟩ ↦ ?_⟩
  · subst hbz hab
    exact ⟨(φ a).2, (hpart a p).mpr ha⟩
  · let b : (B : Set Z) := ⟨z, hzB⟩
    refine ⟨b, ⟨φ.symm b, ?_, φ.apply_symm_apply b⟩, rfl⟩
    rw [← hpart (φ.symm b) p, φ.apply_symm_apply]
    exact hzp

/-- Compact-space `P`-homeomorphism uniqueness: two trim `P`-partitions of compact
second-countable Boolean spaces are `P`-homeomorphic (via a homeomorphism also preserving
`trimIdeal`) whenever they have equal cardinalities on all discrete minimal parts of `P`. -/
theorem IsTrim.exists_posetHomeomorph_of_compact
    [CompactSpace W] [IsBooleanSpace W] [SecondCountableTopology W]
    [CompactSpace Z] [IsBooleanSpace Z] [SecondCountableTopology Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim)
    (hcard : ∀ p ∈ Order.PosetOrder.minElems (Set.univ : Set P) ∩
        Order.PosetOrder.irreflexiveSet P,
      (X.part p).ncard = (Y.part p).ncard) :
    ∃ φ : W ≃ₜ Z, X.IsPosetHomeomorph Y φ ∧
      ∀ w : W, Y.trimIdeal hY (φ w) = X.trimIdeal hX w := by
  let topW : CompactOpens W := ⟨⟨Set.univ, isCompact_univ⟩, isOpen_univ⟩
  let topZ : CompactOpens Z := ⟨⟨Set.univ, isCompact_univ⟩, isOpen_univ⟩
  have htypeW : X.type (topW : Set W) = Set.univ := by
    ext p; simp only [topW, CompactOpens.coe_mk, mem_type, Set.mem_univ, iff_true]
    exact Set.univ_inter _ ▸ X.nonempty' p
  have htypeZ : Y.type (topZ : Set Z) = Set.univ := by
    ext p; simp only [topZ, CompactOpens.coe_mk, mem_type, Set.mem_univ, iff_true]
    exact Set.univ_inter _ ▸ Y.nonempty' p
  obtain ⟨φ₀, hidl₀, hpart₀, _⟩ := IsTrim.exists_compactOpen_posetHomeomorph hX hY
    topW topZ (htypeW.trans htypeZ.symm) (by
      rw [htypeW]
      intro p hp
      simpa [topW, topZ] using hcard p hp)
  let φ : W ≃ₜ Z :=
    (Homeomorph.Set.univ W).symm.trans (φ₀.trans (Homeomorph.Set.univ Z))
  have hφ_apply : ∀ w : W, φ w = (φ₀ ⟨w, trivial⟩).1 := fun _ ↦ rfl
  refine ⟨φ, isPosetHomeomorph_iff.mpr fun p ↦ ?_, fun w ↦ ?_⟩
  · ext z
    simp only [Set.mem_image]
    refine ⟨fun ⟨w, hwp, hwz⟩ ↦ ?_, fun hzp ↦ ?_⟩
    · subst hwz; rw [hφ_apply]
      exact (hpart₀ ⟨w, trivial⟩ p).mpr hwp
    · refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
      have hz := hpart₀ ⟨φ.symm z, trivial⟩ p
      rw [← hφ_apply, φ.apply_symm_apply] at hz
      exact hz.mp hzp
  · rw [hφ_apply]; exact hidl₀ ⟨w, trivial⟩

/-- Any two `p`-trim compact-open subsets in a semi-trim `P`-partition of a second-countable
Boolean space have order-isomorphic principal lower intervals. -/
theorem IsSemiTrim.nonempty_orderIso_of_isTrimSet
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) {p : P} {A B : CompactOpens W}
    (hA : X.IsTrimSet p A) (hB : X.IsTrimSet p B) :
    Nonempty (Set.Iic A ≃o Set.Iic B) := by
  have hrel := typeCardRel_of_isTrimSet hA hB
  obtain ⟨e, _⟩ := hX.exists_compactOpen_orderIso hX A B hrel.1 (by rw [hrel.1]) hrel.2
  exact ⟨e⟩

/-- Any two `p`-trim compact-open subsets in a semi-trim `P`-partition of a second-countable
Boolean space are homeomorphic as subspaces. -/
theorem IsSemiTrim.nonempty_homeomorph_of_isTrimSet
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) {p : P} {A B : CompactOpens W}
    (hA : X.IsTrimSet p A) (hB : X.IsTrimSet p B) :
    Nonempty ((A : Set W) ≃ₜ (B : Set W)) :=
  let ⟨e⟩ := hX.nonempty_orderIso_of_isTrimSet hA hB
  ⟨compactOpenHomeomorphOfIicOrderIso e⟩

/-- Across any two trim `P`-partitions on second-countable Boolean spaces, any `p`-trim set `A`
in `X` and `p`-trim set `B` in `Y` are related by a homeomorphism preserving `trimIdeal` and
every part `part q`. -/
theorem IsTrim.exists_homeomorph_of_isTrimSet
    [IsBooleanSpace W] [SecondCountableTopology W]
    [IsBooleanSpace Z] [SecondCountableTopology Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim) {p : P} {A : CompactOpens W} {B : CompactOpens Z}
    (hA : X.IsTrimSet p A) (hB : Y.IsTrimSet p B) :
    ∃ φ : (A : Set W) ≃ₜ (B : Set Z),
      (∀ w : (A : Set W), Y.trimIdeal hY (φ w).1 = X.trimIdeal hX w.1) ∧
      (∀ (w : (A : Set W)) (q : P), (φ w : Z) ∈ Y.part q ↔ (w : W) ∈ X.part q) := by
  have hrel := typeCardRel_of_isTrimSet hA hB
  obtain ⟨φ, hidl, hpart, _⟩ :=
    IsTrim.exists_compactOpen_posetHomeomorph hX hY A B hrel.1 hrel.2
  exact ⟨φ, hidl, hpart⟩

/-- Every `p`-trim compact-open subset in a semi-trim `P`-partition of a second-countable
Boolean space is pseudo-indecomposable in `CompactOpens W`. -/
theorem IsSemiTrim.isPseudoIndecomposable_of_isTrimSet
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) {p : P} {A : CompactOpens W}
    (hA : X.IsTrimSet p A) :
    GeneralizedBooleanAlgebra.IsPseudoIndecomposable A := by
  rw [GeneralizedBooleanAlgebra.isPseudoIndecomposable_iff]
  obtain ⟨w₀, hw₀A, hw₀p⟩ := hA.nonempty_inter_part
  refine ⟨fun hbot ↦ by simp [hbot] at hw₀A, fun D hDA ↦ ?_⟩
  have hsup : D ⊔ (A \ D) = A := sup_sdiff_cancel' le_rfl hDA
  by_cases hpirr : p ∈ Order.PosetOrder.irreflexiveSet P
  · by_cases hwD : w₀ ∈ (D : Set W)
    · exact Or.inl (hX.nonempty_orderIso_of_isTrimSet
        (hA.of_le_of_mem_part hw₀p hwD hDA) hA)
    · have hwAD : w₀ ∈ ((A \ D : CompactOpens W) : Set W) := ⟨hw₀A, hwD⟩
      exact Or.inr (hX.nonempty_orderIso_of_isTrimSet
        (hA.of_le_of_mem_part hw₀p hwAD sdiff_le) hA)
  · have hpA : p ∈ X.type (A : Set W) := mem_type.mpr ⟨w₀, hw₀A, hw₀p⟩
    rw [← hsup, CompactOpens.coe_sup, X.type_union] at hpA
    rcases hpA with hpD | hpAD
    · have hDtr : X.IsTrimSet p D := isTrimSet_iff.mpr
        ⟨Set.Subset.antisymm ((isTrimSet_iff.mp hA).1 ▸ X.type_mono hDA)
          (fun r ⟨_, heq, hpr⟩ ↦ Order.PosetOrder.isUpperSet_iff.mp
            (X.isUpperSet_type D.isOpen) (heq ▸ hpr) hpD),
         fun h ↦ (hpirr h).elim⟩
      exact Or.inl (hX.nonempty_orderIso_of_isTrimSet hDtr hA)
    · have hADtr : X.IsTrimSet p (A \ D) := isTrimSet_iff.mpr
        ⟨Set.Subset.antisymm ((isTrimSet_iff.mp hA).1 ▸ X.type_mono sdiff_le)
          (fun r ⟨_, heq, hpr⟩ ↦ Order.PosetOrder.isUpperSet_iff.mp
            (X.isUpperSet_type (A \ D).isOpen) (heq ▸ hpr) hpAD),
         fun h ↦ (hpirr h).elim⟩
      exact Or.inr (hX.nonempty_orderIso_of_isTrimSet hADtr hA)

/-- Every `p`-trim compact-open subset in a trim `P`-partition of a second-countable Boolean
space is pseudo-indecomposable in `CompactOpens W`. -/
theorem IsTrim.isPseudoIndecomposable_of_isTrimSet
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) {p : P} {A : CompactOpens W}
    (hA : X.IsTrimSet p A) :
    GeneralizedBooleanAlgebra.IsPseudoIndecomposable A :=
  hX.isSemiTrim.isPseudoIndecomposable_of_isTrimSet hA

/-- Primitivity from semi-trim partitions: if a second-countable Boolean space `W` admits a
semi-trim `P`-partition, then `CompactOpens W` is a primitive generalized Boolean algebra. -/
theorem IsSemiTrim.isPrimitive
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) :
    GeneralizedBooleanAlgebra.IsPrimitive (CompactOpens W) := by
  rw [GeneralizedBooleanAlgebra.isPrimitive_iff]
  intro A
  obtain ⟨s, hsd, hssup, hstr, _, _⟩ := hX.exists_finset_trim_partition A
  exact ⟨s, hsd, fun C hCs ↦
    let ⟨_, _, hCtr⟩ := hstr C hCs
    hX.isPseudoIndecomposable_of_isTrimSet hCtr, hssup⟩

/-- Primitivity from trim partitions: if a second-countable Boolean space `W` admits a trim
`P`-partition, then `CompactOpens W` is primitive. -/
theorem IsTrim.isPrimitive
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) :
    GeneralizedBooleanAlgebra.IsPrimitive (CompactOpens W) :=
  hX.isSemiTrim.isPrimitive

end TwoSpaceVaughtAndPrimitivity

end TopologicalSpace.PosetPartition
