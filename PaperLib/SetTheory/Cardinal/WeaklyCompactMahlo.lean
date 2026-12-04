module

public import PaperLib.SetTheory.Cardinal.ErdosCardinal
public import PaperLib.SetTheory.Combinatorics.SquarePrinciple.Mahlo

/-!
# Mahloness and Stationary Mahlo Limits Below Weakly Compact Cardinals

Proves under standard Lean axioms that every weakly compact cardinal $\kappa$ is Mahlo
(`Cardinal.IsWeaklyCompact.isMahlo`), a stationary limit of strongly inaccessible cardinals
(`Cardinal.IsWeaklyCompact.isStationary_isInaccessible`), and a stationary limit of Mahlo
cardinals (`Cardinal.IsWeaklyCompact.isStationary_isMahlo`), via a $\kappa$-tree ultrafilter
extension and minimal incompressible function argument on $\kappa$-sized families of functions
and subsets.

## Main declarations
* `Cardinal.IsWeaklyCompact.isMahlo`.
* `Cardinal.IsWeaklyCompact.isStationary_isInaccessible`.
* `Cardinal.IsWeaklyCompact.isStationary_isMahlo`.
-/

public section

open scoped Cardinal Ordinal

universe u

namespace Cardinal

open PaperLib.Ordinal PaperLib.Cardinal

private noncomputable def toOrd {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).1

private noncomputable abbrev mkOrd {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) : o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrd_lt {o : Ordinal.{u}} (x : o.ToType) : toOrd x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).2

@[simp] private lemma toOrd_mk {o a : Ordinal.{u}} (ha : a < o) : toOrd (mkOrd a ha) = a := by
  simp [toOrd]

private lemma toOrd_injective {o : Ordinal.{u}} : Function.Injective (toOrd (o := o)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk (o := o)).symm.injective (Subtype.ext h)

private lemma toOrd_lt_iff {o : Ordinal.{u}} {x y : o.ToType} : toOrd x < toOrd y ↔ x < y := by
  change ((Ordinal.ToType.mk (o := o)).symm x).1 < ((Ordinal.ToType.mk (o := o)).symm y).1 ↔ x < y
  exact Subtype.coe_lt_coe.trans (Ordinal.ToType.mk (o := o)).symm.lt_iff_lt

private lemma toOrd_le_iff {o : Ordinal.{u}} {x y : o.ToType} : toOrd x ≤ toOrd y ↔ x ≤ y := by
  change ((Ordinal.ToType.mk (o := o)).symm x).1 ≤ ((Ordinal.ToType.mk (o := o)).symm y).1 ↔ x ≤ y
  exact Subtype.coe_le_coe.trans (Ordinal.ToType.mk (o := o)).symm.le_iff_le

private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{u}} (a : κ.ord.ToType) :
    #(Set.Iio a) < κ := by
  have h1 := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h1

private lemma mk_Iic_ord_toType_lt {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (a : κ.ord.ToType) :
    #(Set.Iic a) < κ := by
  have hEq : Set.Iic a = insert a (Set.Iio a) := by ext x; simp [le_iff_eq_or_lt]
  rw [hEq]
  exact Cardinal.mk_insert_le.trans_lt
    (Cardinal.add_lt_of_lt hω (mk_Iio_ord_toType_lt a) (Cardinal.one_lt_aleph0.trans_le hω))

private lemma iSup_lt_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) {f : ι → Cardinal.{u}} (hf : ∀ i, f i < κ) :
    (⨆ i, f i) < κ :=
  Cardinal.lift_iSup_lt_of_lt_cof_ord (by
    rw [Cardinal.lift_id, Cardinal.lift_id, hκ.cof_ord]; exact hι) hf

private lemma ord_iSup_lt_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) {f : ι → Ordinal.{u}} (hf : ∀ i, f i < κ.ord) :
    (⨆ i, f i) < κ.ord :=
  Ordinal.lift_iSup_lt_of_lt_cof (by
    rw [Cardinal.lift_id, Ordinal.lift_id, hκ.cof_ord]; exact hι) hf

private lemma cardSum_lt_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) {f : ι → Cardinal.{u}} (hf : ∀ i, f i < κ) :
    Cardinal.sum f < κ := by
  have hle : Cardinal.sum f ≤ Cardinal.sum fun _ : ι ↦ ⨆ i, f i :=
    Cardinal.sum_le_sum f _ fun i ↦ le_ciSup Cardinal.bddAbove_of_small i
  rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id] at hle
  exact hle.trans_lt (Cardinal.mul_lt_of_lt hκ.aleph0_le hι (iSup_lt_of_isRegular hκ hι hf))

private lemma set_nonempty_of_mk_eq {α : Type u} {κ : Cardinal.{u}} {s : Set α}
    (hω : ℵ₀ < κ) (hs : #s = κ) : s.Nonempty :=
  Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (hs ▸ (Cardinal.aleph0_pos.trans hω).ne'))

private lemma exists_kappaComplete_branch_of_isWeaklyCompact {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompact) (A : κ.ord.ToType → Set κ.ord.ToType) :
    ∃ b : κ.ord.ToType → Bool,
      ∀ (I : Set κ.ord.ToType), #I < κ →
        #(⋂ i : I, if b i.1 then A i.1 else (A i.1)ᶜ : Set κ.ord.ToType) = κ := by
  classical
  let side (i : κ.ord.ToType) (v : Bool) : Set κ.ord.ToType := if v then A i else (A i)ᶜ
  let cell (s : Order.EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) : Set κ.ord.ToType :=
    ⋂ i : Set.Iio s.len, side i.1 (s.val i).down
  let S : Set (Order.EndExtensionTree κ.ord.ToType (ULift.{u} Bool)) := {s | #(cell s) = κ}
  have hTreeAll := Order.isSetTheoreticTree_endExtensionTree κ.ord.ToType (ULift.{u} Bool)
  have hTreeS : Order.IsSetTheoreticTree S := hTreeAll.subtype S
  have hdown : ∀ (s : Order.EndExtensionTree κ.ord.ToType (ULift.{u} Bool)),
      s ∈ S → ∀ (γ : κ.ord.ToType) (hγ : γ ≤ s.len), s.restrict γ hγ ∈ S := by
    intro s hs γ hγ
    refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_
    refine hs.symm.trans_le (Cardinal.mk_le_mk_of_subset fun x hx ↦ Set.mem_iInter.mpr fun i ↦ ?_)
    have hi := Set.mem_iInter.mp hx ⟨i.1, i.2.trans_le hγ⟩
    have hval := Order.EndExtensionTree.restrict_val s γ hγ i.1 i.2
    change x ∈ side i.1 ((s.restrict γ hγ).val ⟨i.1, i.2⟩).down
    rw [hval]
    exact hi
  have htype_Iio : ∀ a : κ.ord.ToType,
      Ordinal.type (LT.lt : Set.Iio a → _ → Prop) = toOrd a := fun a ↦ by
    have heqv : RelIso (LT.lt : Set.Iio a → _ → Prop) (LT.lt : (toOrd a).ToType → _ → Prop) :=
      { toFun := fun x ↦ mkOrd (toOrd x.1) (toOrd_lt_iff.mpr (Set.mem_Iio.mp x.2))
        invFun := fun y ↦ ⟨mkOrd (toOrd y) ((toOrd_lt y).trans (toOrd_lt a)),
          Set.mem_Iio.mpr <| toOrd_lt_iff.mp (by
            have h1 : toOrd (mkOrd (toOrd y) ((toOrd_lt y).trans (toOrd_lt a))) = toOrd y :=
              toOrd_mk _
            exact h1.trans_lt (toOrd_lt y))⟩
        left_inv := fun x ↦ Subtype.ext (toOrd_injective (by dsimp only; rw [toOrd_mk, toOrd_mk]))
        right_inv := fun y ↦ toOrd_injective (by dsimp only; rw [toOrd_mk, toOrd_mk])
        map_rel_iff' := fun {x y} ↦
          ((Ordinal.ToType.mk (o := toOrd a)).lt_iff_lt).trans
            (Subtype.mk_lt_mk.trans (toOrd_lt_iff.trans Subtype.coe_lt_coe)) }
    rw [Ordinal.type_eq.mpr ⟨heqv⟩]
    exact Ordinal.type_toType (toOrd a)
  have hht_S : ∀ s : S, Order.treeHeight hTreeS s = toOrd s.1.len := by
    intro s
    rw [Order.treeHeight_eq_type]
    let e : Set.Iio s ≃o Set.Iio s.1.len :=
      { toFun := fun t ↦ ⟨t.1.1.len, Order.EndExtensionTree.len_lt_of_lt t.2⟩
        invFun := fun γ ↦ ⟨⟨s.1.restrict γ.1 γ.2.le, hdown s.1 s.2 γ.1 γ.2.le⟩,
          Order.EndExtensionTree.restrict_lt s.1 γ.2⟩
        left_inv := fun t ↦
          Subtype.ext (Subtype.ext (Order.EndExtensionTree.eq_restrict_of_le t.2.le))
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by
          intro t₁ t₂
          constructor
          · intro hle
            have h1 : t₁.1.1 ≤ s.1 := t₁.2.le
            have h2 : t₂.1.1 ≤ s.1 := t₂.2.le
            change t₁.1.1 ≤ t₂.1.1
            rw [← Order.EndExtensionTree.eq_restrict_of_le h1,
              ← Order.EndExtensionTree.eq_restrict_of_le h2]
            exact (Order.EndExtensionTree.restrict_le_restrict_iff s.1 _ _).mpr hle
          · intro hle
            exact Order.EndExtensionTree.len_le_of_le hle }
    have hwl : IsWellOrder (Set.Iio s.1.len) LT.lt := inferInstance
    have hri : @RelIso (Set.Iio s) (Set.Iio s.1.len) (fun x y ↦ x.1 < y.1) LT.lt :=
      { toEquiv := e.toEquiv, map_rel_iff' := e.lt_iff_lt }
    rw [@Ordinal.type_eq _ _ _ _ (hTreeS s) hwl |>.mpr ⟨hri⟩]
    exact htype_Iio s.1.len
  have hlev_lt : ∀ α < κ.ord, #(Order.treeLevel hTreeS α) < κ := by
    intro α hα
    let full := Order.isKappaTree_endExtensionTree_ulift_bool κ
    have hfull_card := Order.mk_treeLevel_endExtensionTree_ulift_bool hα
    have hsub : Subtype.val '' (Order.treeLevel hTreeS α) ⊆
        Order.treeLevel full.isSetTheoreticTree α := by
      rintro _ ⟨s, hs, rfl⟩
      rw [Order.mem_treeLevel_iff] at hs ⊢
      have h1 : Order.treeHeight full.isSetTheoreticTree s.1 = Ordinal.typein LT.lt s.1.len := by
        simpa using Order.treeHeight_endExtensionTree_lift s.1
      rw [h1, ← Ordinal.type_Iio_lt, htype_Iio]
      exact (hht_S s).symm.trans hs
    rw [← Cardinal.mk_image_eq Subtype.val_injective]
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      (hfull_card ▸ hκ.isInaccessible.isStrongLimit.isStrongPrelimit (Cardinal.lt_ord.mp hα))
  have hlev_ne : ∀ α < κ.ord, (Order.treeLevel hTreeS α).Nonempty := by
    intro α hα
    let γ : κ.ord.ToType := mkOrd α hα
    let F : (Set.Iio γ → Bool) → Set κ.ord.ToType := fun f ↦ ⋂ i : Set.Iio γ, side i.1 (f i)
    have hcov : (⋃ f : (Set.Iio γ → Bool), F f) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨fun i ↦ decide (x ∈ A i.1), Set.mem_iInter.mpr fun i ↦ ?_⟩
      by_cases h : x ∈ A i.1 <;> simp [side, h]
    have hF_idx : #(Set.Iio γ → Bool) < κ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool]
      simpa using hκ.isInaccessible.isStrongLimit.isStrongPrelimit (mk_Iio_ord_toType_lt γ)
    have hex : ∃ f : (Set.Iio γ → Bool), #(F f) = κ := by
      by_contra! hnot
      have hlt_all : ∀ f : (Set.Iio γ → Bool), #(F f) < κ := fun f ↦
        lt_of_le_of_ne ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType κ)) (hnot f)
      have hsum : #(⋃ f : (Set.Iio γ → Bool), F f) < κ :=
        (Cardinal.mk_iUnion_le_sum_mk).trans_lt
          (cardSum_lt_of_isRegular hκ.isInaccessible.isRegular hF_idx hlt_all)
      rw [hcov, Cardinal.mk_univ, Cardinal.mk_ord_toType] at hsum
      exact lt_irrefl _ hsum
    obtain ⟨f, hf⟩ := hex
    let s : Order.EndExtensionTree κ.ord.ToType (ULift.{u} Bool) := ⟨γ, fun i ↦ ULift.up (f i)⟩
    have hsS : s ∈ S := by simpa [S, cell, F] using hf
    refine ⟨⟨s, hsS⟩, ?_⟩
    rw [Order.mem_treeLevel_iff, hht_S]
    simp [s, γ]
  have hlev_empty : Order.treeLevel hTreeS κ.ord = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
      (toOrd_lt s.1.len).ne ((hht_S s).symm.trans hs)
  have hKappa : Order.IsKappaTree κ S := ⟨hTreeS, hlev_ne, hlev_empty⟩
  obtain ⟨br, hbr⟩ := hκ.exists_isCofinalBranch hKappa hlev_lt
  have hbr_len : ∀ (γ : κ.ord.ToType), (hbr.nodeAt (toOrd γ) (toOrd_lt γ)).1.len = γ := fun γ ↦
    toOrd_injective ((hht_S _).symm.trans (hbr.treeHeight_nodeAt (toOrd γ) (toOrd_lt γ)))
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.isInaccessible.aleph0_lt.le
  let b : κ.ord.ToType → Bool := fun i ↦
    let γ : κ.ord.ToType := mkOrd (toOrd i + 1) (hlim.add_one_lt (toOrd_lt i))
    have hiγ : i < (hbr.nodeAt (toOrd γ) (toOrd_lt γ)).1.len := by
      rw [hbr_len γ]; exact toOrd_lt_iff.mp (by simp [γ])
    ((hbr.nodeAt (toOrd γ) (toOrd_lt γ)).1.val ⟨i, hiγ⟩).down
  refine ⟨b, fun I hI ↦ ?_⟩
  let supOrd : Ordinal.{u} := ⨆ i : I, toOrd i.1 + 1
  have hsup : supOrd < κ.ord :=
    ord_iSup_lt_of_isRegular hκ.isInaccessible.isRegular hI fun i ↦ hlim.add_one_lt (toOrd_lt i.1)
  let γ : κ.ord.ToType := mkOrd supOrd hsup
  let s : S := hbr.nodeAt (toOrd γ) (toOrd_lt γ)
  have hs_len : s.1.len = γ := hbr_len γ
  have hsub : cell s.1 ⊆ ⋂ i : I, side i.1 (b i.1) := by
    intro x hx
    refine Set.mem_iInter.mpr fun i ↦ ?_
    have hi_le : toOrd i.1 + 1 ≤ supOrd := Ordinal.le_iSup (fun j : I ↦ toOrd j.1 + 1) i
    have hi_lt : i.1 < s.1.len := by
      rw [hs_len]
      exact toOrd_lt_iff.mp ((lt_add_one (toOrd i.1)).trans_le (by simpa [γ] using hi_le))
    have hxi := Set.mem_iInter.mp hx ⟨i.1, hi_lt⟩
    let γi : κ.ord.ToType := mkOrd (toOrd i.1 + 1) (hlim.add_one_lt (toOrd_lt i.1))
    have hle_ord : toOrd γi ≤ toOrd γ := by simpa [γi, γ] using hi_le
    have hnode_le : (hbr.nodeAt (toOrd γi) (toOrd_lt γi)).1 ≤ s.1 :=
      hbr.nodeAt_mono (toOrd_lt γi) (toOrd_lt γ) hle_ord
    have hval_eq : (hbr.nodeAt (toOrd γi) (toOrd_lt γi)).1.val
        ⟨i.1, by rw [hbr_len γi]; exact toOrd_lt_iff.mp (by simp [γi])⟩ =
        s.1.val ⟨i.1, hi_lt⟩ := (Order.EndExtensionTree.le_iff.mp hnode_le).2 _ _
    simpa [b, γi, hval_eq] using hxi
  exact le_antisymm ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType κ))
    (s.2.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))

private def fnClosure {α : Type u} (F0 : Set (α → α))
    (ops1 : ℕ → (α → α) → (α → α))
    (ops2 : ℕ → (α → α) → (α → α) → (α → α)) : ℕ → Set (α → α)
  | 0 => F0
  | n + 1 =>
    fnClosure F0 ops1 ops2 n ∪
    (⋃ k : ℕ, (ops1 k) '' fnClosure F0 ops1 ops2 n) ∪
    (⋃ k : ℕ, (fun p : (α → α) × (α → α) ↦ ops2 k p.1 p.2) ''
      (fnClosure F0 ops1 ops2 n ×ˢ fnClosure F0 ops1 ops2 n))

private lemma mk_set_prod_eq {α β : Type u} (s : Set α) (t : Set β) :
    #(s ×ˢ t : Set (α × β)) = #s * #t := by
  have heq : (s ×ˢ t : Set (α × β)) ≃ (s × t) :=
    { toFun := fun ⟨p, hp⟩ ↦ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      invFun := fun ⟨a, b⟩ ↦ ⟨(a.1, b.1), a.2, b.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Cardinal.mk_congr heq, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]

private lemma mk_fnClosure_le {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ)
    {α : Type u} {F0 : Set (α → α)} (hF0 : #F0 ≤ κ)
    (ops1 : ℕ → (α → α) → (α → α))
    (ops2 : ℕ → (α → α) → (α → α) → (α → α)) :
    #(⋃ n : ℕ, fnClosure F0 ops1 ops2 n) ≤ κ := by
  have hstep : ∀ n : ℕ, #(fnClosure F0 ops1 ops2 n) ≤ κ := by
    intro n; induction n with
    | zero => exact hF0
    | succ n ih =>
      simp only [fnClosure]
      have h1 : #(⋃ k : ℕ, (ops1 k) '' fnClosure F0 ops1 ops2 n) ≤ κ := by
        have hEq : (⋃ k : ℕ, (ops1 k) '' fnClosure F0 ops1 ops2 n) =
            ⋃ k : ULift.{u} ℕ, (ops1 k.down) '' fnClosure F0 ops1 ops2 n := by
          ext f; simp
        rw [hEq]
        refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
        have hsum := Cardinal.sum_le_sum
          (fun k : ULift.{u} ℕ ↦ #((ops1 k.down) '' fnClosure F0 ops1 ops2 n))
          (fun _ : ULift.{u} ℕ ↦ κ) fun _ ↦ Cardinal.mk_image_le.trans ih
        refine hsum.trans ?_
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
          Cardinal.mk_nat, Cardinal.lift_aleph0]
        exact (mul_le_mul' hω le_rfl).trans_eq (Cardinal.mul_eq_self hω)
      have h2 : #(⋃ k : ℕ, (fun p : (α → α) × (α → α) ↦ ops2 k p.1 p.2) ''
          (fnClosure F0 ops1 ops2 n ×ˢ fnClosure F0 ops1 ops2 n)) ≤ κ := by
        have hEq : (⋃ k : ℕ, (fun p : (α → α) × (α → α) ↦ ops2 k p.1 p.2) ''
            (fnClosure F0 ops1 ops2 n ×ˢ fnClosure F0 ops1 ops2 n)) =
            ⋃ k : ULift.{u} ℕ, (fun p : (α → α) × (α → α) ↦ ops2 k.down p.1 p.2) ''
              (fnClosure F0 ops1 ops2 n ×ˢ fnClosure F0 ops1 ops2 n) := by
          ext f; simp
        rw [hEq]
        refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
        have hprod : #(fnClosure F0 ops1 ops2 n ×ˢ fnClosure F0 ops1 ops2 n) ≤ κ := by
          rw [mk_set_prod_eq]
          exact (mul_le_mul' ih ih).trans_eq (Cardinal.mul_eq_self hω)
        have hsum := Cardinal.sum_le_sum
          (fun k : ULift.{u} ℕ ↦ #((fun p : (α → α) × (α → α) ↦ ops2 k.down p.1 p.2) ''
            (fnClosure F0 ops1 ops2 n ×ˢ fnClosure F0 ops1 ops2 n)))
          (fun _ : ULift.{u} ℕ ↦ κ) fun _ ↦ Cardinal.mk_image_le.trans hprod
        refine hsum.trans ?_
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
          Cardinal.mk_nat, Cardinal.lift_aleph0]
        exact (mul_le_mul' hω le_rfl).trans_eq (Cardinal.mul_eq_self hω)
      refine (Cardinal.mk_union_le _ _).trans ?_
      refine (add_le_add ((Cardinal.mk_union_le _ _).trans
        ((add_le_add ih h1).trans_eq (Cardinal.add_eq_self hω))) h2).trans_eq
        (Cardinal.add_eq_self hω)
  have hEq : (⋃ n : ℕ, fnClosure F0 ops1 ops2 n) =
      ⋃ n : ULift.{u} ℕ, fnClosure F0 ops1 ops2 n.down := by
    ext f; simp
  rw [hEq]
  refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
  have hsum := Cardinal.sum_le_sum _ (fun _ : ULift.{u} ℕ ↦ κ) fun n ↦ hstep n.down
  refine hsum.trans ?_
  rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
    Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact (mul_le_mul' hω le_rfl).trans_eq (Cardinal.mul_eq_self hω)

private lemma exists_incompressible_of_isWeaklyCompact {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompact) (ℱ : Set (κ.ord.ToType → κ.ord.ToType)) (hℱ : #ℱ ≤ κ)
    (hid : id ∈ ℱ) (hconst : ∀ ξ : κ.ord.ToType, (fun _ ↦ ξ) ∈ ℱ)
    (𝒮 : Set (Set κ.ord.ToType)) (h𝒮 : #𝒮 ≤ κ) :
    ∃ (P : Set κ.ord.ToType → Prop) (f₀ : κ.ord.ToType → κ.ord.ToType),
      f₀ ∈ ℱ ∧
      (∀ f ∈ ℱ, ∀ g ∈ ℱ, (P {α | f α < g α} ∨ P {α | f α < g α}ᶜ) ∧
        (P {α | f α = g α} ∨ P {α | f α = g α}ᶜ)) ∧
      (∀ f ∈ ℱ, ∀ S ∈ 𝒮, P (f ⁻¹' S) ∨ P (f ⁻¹' S)ᶜ) ∧
      (∀ {I : Type u} (_ : #I < κ) (X : I → Set κ.ord.ToType),
        (∀ i, P (X i)) → #(⋂ i, X i : Set κ.ord.ToType) = κ) ∧
      (∀ ξ : κ.ord.ToType, P {α | ξ < f₀ α}) ∧
      (∀ g ∈ ℱ, P {α | g α < f₀ α} → ∃ ξ : κ.ord.ToType, P {α | g α = ξ}) := by
  classical
  let ℬ₁ : Set (Set κ.ord.ToType) :=
    (fun p : (κ.ord.ToType → κ.ord.ToType) × (κ.ord.ToType → κ.ord.ToType) ↦
      {α | p.1 α < p.2 α}) '' (ℱ ×ˢ ℱ)
  let ℬ₂ : Set (Set κ.ord.ToType) :=
    (fun p : (κ.ord.ToType → κ.ord.ToType) × (κ.ord.ToType → κ.ord.ToType) ↦
      {α | p.1 α = p.2 α}) '' (ℱ ×ˢ ℱ)
  let ℬ₃ : Set (Set κ.ord.ToType) :=
    (fun p : (κ.ord.ToType → κ.ord.ToType) × Set κ.ord.ToType ↦ p.1 ⁻¹' p.2) '' (ℱ ×ˢ 𝒮)
  let ℬ : Set (Set κ.ord.ToType) := ℬ₁ ∪ ℬ₂ ∪ ℬ₃
  have hω := hκ.isInaccessible.aleph0_lt.le
  have hℬ_le : #ℬ ≤ κ := by
    have h1 : #ℬ₁ ≤ κ := Cardinal.mk_image_le.trans <| by
      rw [mk_set_prod_eq]
      exact (mul_le_mul' hℱ hℱ).trans_eq (Cardinal.mul_eq_self hω)
    have h2 : #ℬ₂ ≤ κ := Cardinal.mk_image_le.trans <| by
      rw [mk_set_prod_eq]
      exact (mul_le_mul' hℱ hℱ).trans_eq (Cardinal.mul_eq_self hω)
    have h3 : #ℬ₃ ≤ κ := Cardinal.mk_image_le.trans <| by
      rw [mk_set_prod_eq]
      exact (mul_le_mul' hℱ h𝒮).trans_eq (Cardinal.mul_eq_self hω)
    exact (Cardinal.mk_union_le _ _).trans <|
      (add_le_add ((Cardinal.mk_union_le _ _).trans
        ((add_le_add h1 h2).trans_eq (Cardinal.add_eq_self hω))) h3).trans_eq
        (Cardinal.add_eq_self hω)
  have hℬ_ne : Nonempty ℬ := ⟨⟨{α | id α = id α}, Or.inl (Or.inr ⟨(id, id), ⟨hid, hid⟩, rfl⟩)⟩⟩
  have hle_mk : #ℬ ≤ #κ.ord.ToType := by rwa [Cardinal.mk_ord_toType]
  obtain ⟨inj⟩ := (Cardinal.le_def _ _).mp hle_mk
  let enum := Function.invFun inj
  have henum : Function.Surjective enum := Function.invFun_surjective inj.injective
  let A : κ.ord.ToType → Set κ.ord.ToType := fun i ↦ (enum i).1
  obtain ⟨b, hb⟩ := exists_kappaComplete_branch_of_isWeaklyCompact hκ A
  let P : Set κ.ord.ToType → Prop := fun X ↦
    ∃ i : κ.ord.ToType, X = if b i then A i else (A i)ᶜ
  have hP_inter : ∀ {I : Type u} (_ : #I < κ) (X : I → Set κ.ord.ToType),
      (∀ i, P (X i)) → #(⋂ i, X i : Set κ.ord.ToType) = κ := by
    intro I hI X hX
    let idx : I → κ.ord.ToType := fun i ↦ (hX i).choose
    let J : Set κ.ord.ToType := Set.range idx
    have hJ : #J < κ := Cardinal.mk_range_le.trans_lt hI
    have hEq : (⋂ i : I, X i) = ⋂ j : J, if b j.1 then A j.1 else (A j.1)ᶜ := by
      ext α
      simp only [Set.mem_iInter, J, Set.mem_range, Subtype.forall]
      constructor
      · rintro h _ ⟨i, rfl⟩; exact (hX i).choose_spec ▸ h i
      · intro h i; rw [(hX i).choose_spec]; exact h (idx i) ⟨i, rfl⟩
    rw [hEq]; exact hb J hJ
  have hP_mem : ∀ X ∈ ℬ, P X ∨ P Xᶜ := fun X hX ↦ by
    obtain ⟨i, hi⟩ := henum ⟨X, hX⟩
    have hAi : A i = X := congrArg Subtype.val hi
    cases hbi : b i
    · exact Or.inr ⟨i, by simp [hbi, hAi]⟩
    · exact Or.inl ⟨i, by simp [hbi, hAi]⟩
  have hP_id : ∀ ξ : κ.ord.ToType, P {α | ξ < id α} := fun ξ ↦ by
    have hmem : {α : κ.ord.ToType | ξ < id α} ∈ ℬ :=
      Or.inl (Or.inl ⟨(fun _ ↦ ξ, id), ⟨hconst ξ, hid⟩, rfl⟩)
    rcases hP_mem _ hmem with h | hc
    · exact h
    · exfalso
      have hcard := hP_inter (I := PUnit.{u + 1})
        (by simpa using Cardinal.one_lt_aleph0.trans hκ.isInaccessible.aleph0_lt)
        (fun _ ↦ {α | ξ < id α}ᶜ) (fun _ ↦ hc)
      have hsub : (⋂ _ : PUnit.{u + 1}, {α : κ.ord.ToType | ξ < id α}ᶜ) ⊆ Set.Iic ξ := by
        intro α hα
        have hnot : ¬ (ξ < α) := Set.mem_iInter.mp hα PUnit.unit
        exact not_lt.mp hnot
      exact not_lt_of_ge (hcard.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))
        (mk_Iic_ord_toType_lt hω ξ)
  let ltP (f g : ℱ) : Prop := P {α | f.1 α < g.1 α}
  have hwf : WellFounded ltP := by
    rw [WellFounded.wellFounded_iff_has_min]
    intro S hSne
    by_contra! hnoMin
    have hstep : ∀ x : S, ∃ y : S, ltP y.1 x.1 := fun x ↦
      let ⟨y, hyS, hlt⟩ := hnoMin x.1 x.2
      ⟨⟨y, hyS⟩, hlt⟩
    let chain : ℕ → S := Nat.rec ⟨hSne.some, hSne.some_mem⟩ fun _ x ↦ (hstep x).choose
    have hchain_lt : ∀ n : ℕ, ltP (chain (n + 1)).1 (chain n).1 := fun n ↦
      (hstep (chain n)).choose_spec
    have hcard := hP_inter (I := ULift.{u} ℕ)
      (by simpa using hκ.isInaccessible.aleph0_lt)
      (fun n ↦ {α | (chain (n.down + 1)).1.1 α < (chain n.down).1.1 α})
      (fun n ↦ hchain_lt n.down)
    obtain ⟨α, hα⟩ := set_nonempty_of_mk_eq hκ.isInaccessible.aleph0_lt hcard
    have hdesc : ∀ n : ℕ, (chain (n + 1)).1.1 α < (chain n).1.1 α := fun n ↦
      Set.mem_iInter.mp hα ⟨n⟩
    let T : Set κ.ord.ToType := Set.range fun n : ℕ ↦ (chain n).1.1 α
    have hTne : T.Nonempty := ⟨(chain 0).1.1 α, 0, rfl⟩
    obtain ⟨k, hk⟩ := WellFounded.min_mem wellFounded_lt T hTne
    exact WellFounded.not_lt_min wellFounded_lt T ⟨k + 1, rfl⟩ (hk ▸ hdesc k)
  let Big : Set ℱ := {f : ℱ | ∀ ξ : κ.ord.ToType, P {α | ξ < f.1 α}}
  have hBig_ne : Big.Nonempty := ⟨⟨id, hid⟩, hP_id⟩
  let f₀ : ℱ := WellFounded.min hwf Big hBig_ne
  have hf₀_big : ∀ ξ : κ.ord.ToType, P {α | ξ < f₀.1 α} := WellFounded.min_mem hwf Big hBig_ne
  refine ⟨P, f₀.1, f₀.2,
    fun f hf g hg ↦ ⟨hP_mem _ (Or.inl (Or.inl ⟨(f, g), ⟨hf, hg⟩, rfl⟩)),
      hP_mem _ (Or.inl (Or.inr ⟨(f, g), ⟨hf, hg⟩, rfl⟩))⟩,
    fun f hf S hS ↦ hP_mem _ (Or.inr ⟨(f, S), ⟨hf, hS⟩, rfl⟩),
    fun hI X hX ↦ hP_inter hI X hX, hf₀_big, fun g hg hlt ↦ ?_⟩
  have hnotBig : ⟨g, hg⟩ ∉ Big := fun hgb ↦ WellFounded.not_lt_min hwf Big hgb hlt
  simp only [Big, Set.mem_ofPred_eq, not_forall] at hnotBig
  obtain ⟨ξ₀, hnotξ₀⟩ := hnotBig
  have hle_P : P {α | ξ₀ < g α}ᶜ :=
    (hP_mem _ (Or.inl (Or.inl ⟨(fun _ ↦ ξ₀, g), ⟨hconst ξ₀, hg⟩, rfl⟩))).resolve_left hnotξ₀
  by_contra! hno_eq
  have hne_all : ∀ ζ : Set.Iic ξ₀, P {α | g α = ζ.1}ᶜ := fun ζ ↦
    (hP_mem _ (Or.inl (Or.inr ⟨(g, fun _ ↦ ζ.1), ⟨hg, hconst ζ.1⟩, rfl⟩))).resolve_left
      (hno_eq ζ.1)
  let I : Type u := Option (Set.Iic ξ₀)
  have hI_lt : #I < κ := by
    have h1 : #(Set.Iic ξ₀) < κ := mk_Iic_ord_toType_lt hω ξ₀
    have hEq : #I = #(Set.Iic ξ₀) + 1 := by simp [I]
    rw [hEq]
    exact Cardinal.add_lt_of_lt hω h1 (Cardinal.one_lt_aleph0.trans_le hω)
  let X : I → Set κ.ord.ToType := fun o ↦ match o with
    | none => {α | ξ₀ < g α}ᶜ
    | some ζ => {α | g α = ζ.1}ᶜ
  have hcard := hP_inter hI_lt X fun o ↦ by
    cases o with | none => exact hle_P | some ζ => exact hne_all ζ
  have hemp : (⋂ o : I, X o) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
    have hnot : ¬ (ξ₀ < g α) := Set.mem_iInter.mp hα none
    exact Set.mem_iInter.mp hα (some ⟨g α, not_lt.mp hnot⟩) rfl
  rw [hemp] at hcard
  exact (Cardinal.aleph0_pos.trans hκ.isInaccessible.aleph0_lt).ne
    ((Cardinal.mk_eq_zero _).symm.trans hcard)

private lemma isRegularInitial_iff_not_cof_lt {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α) :
    IsRegularInitial α ↔ ¬ (α.cof.ord < α) := by
  rw [isRegularInitial_iff]
  constructor
  · rintro ⟨hinit, hreg⟩ hlt
    have hcof : α.cof = α.card := by
      calc α.cof = α.card.ord.cof := congrArg Ordinal.cof hinit
        _ = α.card := hreg.cof_ord
    rw [hcof, ← hinit] at hlt
    exact lt_irrefl _ hlt
  · intro hnot
    have hge : α ≤ α.cof.ord := not_lt.mp hnot
    have hle1 : α.cof.ord ≤ α.card.ord := Cardinal.ord_le_ord.mpr (Ordinal.cof_le_card α)
    have hle2 : α.card.ord ≤ α := Cardinal.ord_card_le α
    have hinit : α = α.card.ord := (le_antisymm hle2 (hge.trans hle1)).symm
    have hcof : α.cof = α.card := Cardinal.ord_injective (le_antisymm hle1 (hinit ▸ hge))
    have hinf : ℵ₀ ≤ α.card := by
      rw [← Cardinal.ord_le_ord, ← hinit, Cardinal.ord_aleph0]
      exact Ordinal.omega0_le_of_isSuccLimit hlim
    exact ⟨hinit, hinf, by rw [← hinit, hcof]⟩

/-- Shared reflection helper: given a weakly compact `κ`, a club `C' ⊆ κ.ord.ToType` of limit
ordinals, and an extra `≤ κ`-sized family `𝒮₀` of subsets and a binary operation `extraOp`, there
exist a `κ`-complete truth assignment `P` and an incompressible `f₀` in the generated `κ`-sized
function family such that `P (f₀ ⁻¹' C')` and `P (f₀ ⁻¹' {x | IsRegularInitial (toOrd x)})`. -/
private lemma exists_incompressible_mem_club_and_reg {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompact) {C' : Set κ.ord.ToType} (hC' : IsClub C')
    (hC'lim : ∀ x ∈ C', Order.IsSuccLimit (toOrd x))
    (extraOp : (κ.ord.ToType → κ.ord.ToType) → (κ.ord.ToType → κ.ord.ToType) →
      (κ.ord.ToType → κ.ord.ToType))
    (𝒮₀ : Set (Set κ.ord.ToType)) (h𝒮₀ : #𝒮₀ ≤ κ) :
    ∃ (P : Set κ.ord.ToType → Prop) (ℱ : Set (κ.ord.ToType → κ.ord.ToType))
      (f₀ : κ.ord.ToType → κ.ord.ToType),
      f₀ ∈ ℱ ∧ (∀ ξ : κ.ord.ToType, (fun _ ↦ ξ) ∈ ℱ) ∧
      (∀ f ∈ ℱ, ∀ g ∈ ℱ, extraOp f g ∈ ℱ) ∧
      (∀ f ∈ ℱ, ∀ g ∈ ℱ, (P {α | f α < g α} ∨ P {α | f α < g α}ᶜ) ∧
        (P {α | f α = g α} ∨ P {α | f α = g α}ᶜ)) ∧
      (∀ f ∈ ℱ, ∀ S ∈ 𝒮₀, P (f ⁻¹' S) ∨ P (f ⁻¹' S)ᶜ) ∧
      (∀ {I : Type u} (_ : #I < κ) (X : I → Set κ.ord.ToType),
        (∀ i, P (X i)) → #(⋂ i, X i : Set κ.ord.ToType) = κ) ∧
      (∀ ξ : κ.ord.ToType, P {α | ξ < f₀ α}) ∧
      (∀ g ∈ ℱ, P {α | g α < f₀ α} → ∃ ξ : κ.ord.ToType, P {α | g α = ξ}) ∧
      P (f₀ ⁻¹' C') ∧
      P (f₀ ⁻¹' {x : κ.ord.ToType | IsRegularInitial (toOrd x)}) := by
  classical
  have hinc := hκ.isInaccessible
  let regSet : Set κ.ord.ToType := {x | IsRegularInitial (toOrd x)}
  let zeroOrd : κ.ord.ToType := mkOrd 0 (Cardinal.ord_pos.mpr
    (Cardinal.aleph0_pos.trans hinc.aleph0_lt))
  let prevC : κ.ord.ToType → κ.ord.ToType := fun α ↦
    if hne : (C' ∩ Set.Iio α).Nonempty then
      mkOrd (⨆ x : (C' ∩ Set.Iio α : Set κ.ord.ToType), toOrd x.1)
        ((Ordinal.iSup_le fun x ↦ (toOrd_lt_iff.mpr x.2.2).le).trans_lt (toOrd_lt α))
    else zeroOrd
  let γfn : κ.ord.ToType → κ.ord.ToType := fun α ↦
    if h : α ∈ C' ∧ α ∉ regSet then
      have hlt : (toOrd α).cof.ord < toOrd α := by
        by_contra hge; exact h.2 ((isRegularInitial_iff_not_cof_lt (hC'lim α h.1)).mpr hge)
      mkOrd (toOrd α).cof.ord (hlt.trans (toOrd_lt α))
    else α
  have hγ_lt : ∀ α ∈ C', α ∉ regSet → γfn α < α := fun α h1 h2 ↦ by
    have hlt : (toOrd α).cof.ord < toOrd α := by
      by_contra hge; exact h2 ((isRegularInitial_iff_not_cof_lt (hC'lim α h1)).mpr hge)
    simp only [γfn, h1, h2, not_false_eq_true, and_self, ↓reduceDIte]
    exact toOrd_lt_iff.mp (by simpa using hlt)
  have hcof_ex : ∀ α : κ.ord.ToType, α ∈ C' ∧ α ∉ regSet →
      ∃ h : κ.ord.ToType → κ.ord.ToType,
        (∀ ζ < γfn α, h ζ < α) ∧ ∀ β < α, ∃ ζ < γfn α, β ≤ h ζ := by
    intro α ⟨h1, h2⟩
    obtain ⟨s, hs_cof, hs_card⟩ := Order.exists_cof_eq (toOrd α).ToType
    have hEq_card : #(toOrd (γfn α)).ToType = #s := by
      rw [Cardinal.mk_toType, hs_card, ← Ordinal.cof_type, Ordinal.type_toType]
      simp [γfn, h1, h2]
    obtain ⟨e⟩ : Nonempty ((toOrd (γfn α)).ToType ≃ s) := Cardinal.eq.mp hEq_card
    let h : κ.ord.ToType → κ.ord.ToType := fun ζ ↦
      if hζ : toOrd ζ < toOrd (γfn α) then
        mkOrd (toOrd (e (mkOrd (toOrd ζ) hζ)).1) ((toOrd_lt _).trans (toOrd_lt α))
      else α
    refine ⟨h, fun ζ hζ ↦ ?_, fun β hβ ↦ ?_⟩
    · have hζ' : toOrd ζ < toOrd (γfn α) := toOrd_lt_iff.mpr hζ
      simp only [h, hζ', ↓reduceDIte]
      exact toOrd_lt_iff.mp (by simpa using toOrd_lt (e (mkOrd (toOrd ζ) hζ')).1)
    · have hβ' : toOrd β < toOrd α := toOrd_lt_iff.mpr hβ
      obtain ⟨y, hy_s, hβy⟩ := hs_cof (mkOrd (toOrd β) hβ')
      let ζ₀ := e.symm ⟨y, hy_s⟩
      have hζ₀_lt : toOrd ζ₀ < toOrd (γfn α) := toOrd_lt ζ₀
      let ζ : κ.ord.ToType := mkOrd (toOrd ζ₀) (hζ₀_lt.trans (toOrd_lt (γfn α)))
      refine ⟨ζ, toOrd_lt_iff.mp (by simpa [ζ] using hζ₀_lt), ?_⟩
      have hζ_lt' : toOrd ζ < toOrd (γfn α) := by simpa [ζ] using hζ₀_lt
      simp only [h, hζ_lt', ↓reduceDIte]
      have hmk : mkOrd (toOrd ζ) hζ_lt' = ζ₀ := toOrd_injective (by simp [ζ])
      rw [hmk, Equiv.apply_symm_apply]
      exact toOrd_le_iff.mp (by simpa using toOrd_le_iff.mpr hβy)
  let hfn : κ.ord.ToType → κ.ord.ToType → κ.ord.ToType := fun α ζ ↦
    if h : α ∈ C' ∧ α ∉ regSet then (hcof_ex α h).choose ζ else α
  let F0 : Set (κ.ord.ToType → κ.ord.ToType) :=
    {id} ∪ Set.range (fun ξ : κ.ord.ToType ↦ fun _ : κ.ord.ToType ↦ ξ)
  have hF0_le : #F0 ≤ κ := (Cardinal.mk_union_le _ _).trans <|
    (add_le_add
      (by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.le.trans hinc.aleph0_lt.le)
      (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ))).trans_eq
      (Cardinal.add_eq_self hinc.aleph0_lt.le)
  let ops1 : ℕ → (κ.ord.ToType → κ.ord.ToType) → (κ.ord.ToType → κ.ord.ToType) := fun k f ↦
    match k with | 0 => fun α ↦ γfn (f α) | _ => fun α ↦ prevC (f α)
  let ops2 : ℕ → (κ.ord.ToType → κ.ord.ToType) → (κ.ord.ToType → κ.ord.ToType) →
      (κ.ord.ToType → κ.ord.ToType) := fun k f g ↦
    match k with | 0 => fun α ↦ hfn (f α) (g α) | _ => extraOp f g
  let ℱ : Set (κ.ord.ToType → κ.ord.ToType) := ⋃ n : ℕ, fnClosure F0 ops1 ops2 n
  have hℱ_le : #ℱ ≤ κ := mk_fnClosure_le hinc.aleph0_lt.le hF0_le ops1 ops2
  have hℱ_id : id ∈ ℱ := Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
  have hℱ_const : ∀ ξ : κ.ord.ToType, (fun _ ↦ ξ) ∈ ℱ := fun ξ ↦
    Set.mem_iUnion.mpr ⟨0, Or.inr ⟨ξ, rfl⟩⟩
  have hℱ_op1 : ∀ k (f : κ.ord.ToType → κ.ord.ToType), f ∈ ℱ → ops1 k f ∈ ℱ := fun k f hf ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hf
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, f, hn, rfl⟩))⟩
  have hℱ_op2 : ∀ k (f g : κ.ord.ToType → κ.ord.ToType), f ∈ ℱ → g ∈ ℱ → ops2 k f g ∈ ℱ :=
    fun k f g hf hg ↦ by
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hf
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hg
      have hmono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
        fnClosure F0 ops1 ops2 m₁ ⊆ fnClosure F0 ops1 ops2 m₂ := by
        intro m₁ m₂ hm
        induction hm with
        | refl => exact Set.Subset.rfl
        | step _ ih => exact ih.trans (fun _ h ↦ Or.inl (Or.inl h))
      exact Set.mem_iUnion.mpr ⟨max n₁ n₂ + 1, Or.inr (Set.mem_iUnion.mpr
        ⟨k, (f, g), ⟨hmono (le_max_left _ _) hn₁, hmono (le_max_right _ _) hn₂⟩, rfl⟩)⟩
  let 𝒮 : Set (Set κ.ord.ToType) := {C', regSet} ∪ 𝒮₀
  have h𝒮_le : #𝒮 ≤ κ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    have h1 : #({C', regSet} : Set (Set κ.ord.ToType)) ≤ κ := by
      have h2 : #({C', regSet} : Set (Set κ.ord.ToType)) ≤ (2 : Cardinal.{u}) := by
        refine Cardinal.mk_insert_le.trans ?_
        rw [Cardinal.mk_singleton]; norm_num
      exact h2.trans ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hinc.aleph0_lt.le)
    exact (add_le_add h1 h𝒮₀).trans_eq (Cardinal.add_eq_self hinc.aleph0_lt.le)
  obtain ⟨P, f₀, hf₀, hP_ord, hP_S, hP_inter, hf₀_big, hf₀_min⟩ :=
    exists_incompressible_of_isWeaklyCompact hκ ℱ hℱ_le hℱ_id hℱ_const 𝒮 h𝒮_le
  have hP_fin : ∀ {n : ℕ} (X : Fin n → Set κ.ord.ToType),
      (∀ i, P (X i)) → (⋂ i, X i).Nonempty := by
    intro n X hX
    have hcard := hP_inter (I := ULift.{u} (Fin n))
      (by simpa using (Cardinal.natCast_lt_aleph0 (n := n)).trans hinc.aleph0_lt)
      (fun i ↦ X i.down) (fun i ↦ hX i.down)
    obtain ⟨α, hα⟩ := set_nonempty_of_mk_eq hinc.aleph0_lt hcard
    exact ⟨α, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hα ⟨i⟩⟩
  have hf₀_C' : P (f₀ ⁻¹' C') := by
    rcases hP_S f₀ hf₀ C' (Or.inl (Set.mem_insert _ _)) with h | hc
    · exact h
    · exfalso
      obtain ⟨η₀, hη₀C', _⟩ := hC'.2 zeroOrd
      have hprev_lt : ∀ α : κ.ord.ToType, α ∉ C' → (C' ∩ Set.Iio α).Nonempty → prevC α < α := by
        intro α hα hne
        have hle : prevC α ≤ α := by
          simp only [prevC, hne, ↓reduceDIte]
          refine toOrd_le_iff.mp ?_
          rw [toOrd_mk]
          exact Ordinal.iSup_le fun x ↦ (toOrd_lt_iff.mpr x.2.2).le
        refine lt_of_le_of_ne hle fun hEq ↦ hα ?_
        have hdir : DirectedOn (· ≤ ·) (C' ∩ Set.Iio α) := fun x hx y hy ↦
          (le_total x y).elim (fun h ↦ ⟨y, hy, h, le_rfl⟩) (fun h ↦ ⟨x, hx, le_rfl, h⟩)
        refine hC'.1 Set.inter_subset_left hne hdir ⟨fun x hx ↦ hx.2.le, fun b hb ↦ ?_⟩
        rw [← hEq]; simp only [prevC, hne, ↓reduceDIte]
        refine toOrd_le_iff.mp ?_
        rw [toOrd_mk]
        exact Ordinal.iSup_le fun x ↦ toOrd_le_iff.mpr (hb x.2)
      have hprev_lt_f₀ : P {α | prevC (f₀ α) < f₀ α} := by
        rcases (hP_ord (ops1 1 f₀) (hℱ_op1 1 f₀ hf₀) f₀ hf₀).1 with h | hnot
        · exact h
        · exfalso
          obtain ⟨α, hα⟩ := hP_fin ![(f₀ ⁻¹' C')ᶜ, {α | η₀ < f₀ α},
            {α | prevC (f₀ α) < f₀ α}ᶜ]
            (fun i ↦ by fin_cases i <;> first | assumption | exact hf₀_big η₀)
          exact (Set.mem_iInter.mp hα 2)
            (hprev_lt (f₀ α) (Set.mem_iInter.mp hα 0) ⟨η₀, hη₀C', Set.mem_iInter.mp hα 1⟩)
      obtain ⟨ξ, hξ⟩ := hf₀_min (ops1 1 f₀) (hℱ_op1 1 f₀ hf₀) hprev_lt_f₀
      obtain ⟨η, hηC', hξη⟩ := hC'.2 (mkOrd (toOrd ξ + 1)
        ((Cardinal.isSuccLimit_ord hinc.aleph0_lt.le).add_one_lt (toOrd_lt ξ)))
      have hξ_lt_η : ξ < η := (toOrd_lt_iff.mp (by simp)).trans_le hξη
      obtain ⟨α, hα⟩ := hP_fin ![{α | η < f₀ α}, {α | prevC (f₀ α) = ξ}]
        (fun i ↦ by fin_cases i <;> first | assumption | exact hf₀_big η)
      have hne : (C' ∩ Set.Iio (f₀ α)).Nonempty := ⟨η, hηC', Set.mem_iInter.mp hα 0⟩
      have h1 : η ≤ prevC (f₀ α) := by
        simp only [prevC, hne, ↓reduceDIte]
        refine toOrd_le_iff.mp ?_
        rw [toOrd_mk]
        exact Ordinal.le_iSup
          (fun x : (C' ∩ Set.Iio (f₀ α) : Set κ.ord.ToType) ↦ toOrd x.1)
          ⟨η, hηC', Set.mem_iInter.mp hα 0⟩
      exact (hξ_lt_η.trans_le (h1.trans_eq (Set.mem_iInter.mp hα 1))).false
  have hf₀_reg : P (f₀ ⁻¹' regSet) := by
    rcases hP_S f₀ hf₀ regSet (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))) with h | hc
    · exact h
    · exfalso
      have hγ_lt_f₀ : P {α | γfn (f₀ α) < f₀ α} := by
        rcases (hP_ord (ops1 0 f₀) (hℱ_op1 0 f₀ hf₀) f₀ hf₀).1 with h | hnot
        · exact h
        · exfalso
          obtain ⟨α, hα⟩ := hP_fin ![f₀ ⁻¹' C', (f₀ ⁻¹' regSet)ᶜ, {α | γfn (f₀ α) < f₀ α}ᶜ]
            (fun i ↦ by fin_cases i <;> assumption)
          exact (Set.mem_iInter.mp hα 2)
            (hγ_lt (f₀ α) (Set.mem_iInter.mp hα 0) (Set.mem_iInter.mp hα 1))
      obtain ⟨γ₀, hγ₀⟩ := hf₀_min (ops1 0 f₀) (hℱ_op1 0 f₀ hf₀) hγ_lt_f₀
      have hβ_ex : ∀ ζ : Set.Iio γ₀, ∃ β : κ.ord.ToType, P {α | hfn (f₀ α) ζ.1 = β} := fun ζ ↦ by
        have hk_mem : (fun α ↦ hfn (f₀ α) ζ.1) ∈ ℱ :=
          hℱ_op2 0 f₀ (fun _ ↦ ζ.1) hf₀ (hℱ_const ζ.1)
        have hk_lt : P {α | hfn (f₀ α) ζ.1 < f₀ α} := by
          rcases (hP_ord _ hk_mem f₀ hf₀).1 with h | hnot
          · exact h
          · exfalso
            obtain ⟨α, hα⟩ := hP_fin ![f₀ ⁻¹' C', (f₀ ⁻¹' regSet)ᶜ, {α | γfn (f₀ α) = γ₀},
              {α | hfn (f₀ α) ζ.1 < f₀ α}ᶜ] (fun i ↦ by fin_cases i <;> assumption)
            have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα 0
            have hαnr : f₀ α ∉ regSet := Set.mem_iInter.mp hα 1
            have hαγ : γfn (f₀ α) = γ₀ := Set.mem_iInter.mp hα 2
            have hlt := (hcof_ex (f₀ α) ⟨hαC', hαnr⟩).choose_spec.1 ζ.1 (hαγ.symm ▸ ζ.2)
            exact (Set.mem_iInter.mp hα 3) (by simpa [hfn, hαC', hαnr] using hlt)
        exact hf₀_min _ hk_mem hk_lt
      let supβ : Ordinal.{u} := ⨆ ζ : Set.Iio γ₀, toOrd (hβ_ex ζ).choose + 1
      have hsupβ_lt : supβ < κ.ord := ord_iSup_lt_of_isRegular hinc.isRegular
        (mk_Iio_ord_toType_lt γ₀) fun ζ ↦
          (Cardinal.isSuccLimit_ord hinc.aleph0_lt.le).add_one_lt (toOrd_lt _)
      let μ : κ.ord.ToType := mkOrd supβ hsupβ_lt
      let I : Type u := Option (Option (Option (Option (Set.Iio γ₀))))
      have hI_lt : #I < κ := by
        have hadd : ∀ c : Cardinal.{u}, c < κ → c + 1 < κ := fun c hc ↦
          Cardinal.add_lt_of_lt hinc.aleph0_lt.le hc (Cardinal.one_lt_aleph0.trans hinc.aleph0_lt)
        simpa [I] using hadd _ (hadd _ (hadd _ (hadd _ (mk_Iio_ord_toType_lt γ₀))))
      let X : I → Set κ.ord.ToType := fun i ↦ match i with
        | none => f₀ ⁻¹' C'
        | some none => (f₀ ⁻¹' regSet)ᶜ
        | some (some none) => {α | γfn (f₀ α) = γ₀}
        | some (some (some none)) => {α | μ < f₀ α}
        | some (some (some (some ζ))) => {α | hfn (f₀ α) ζ.1 = (hβ_ex ζ).choose}
      have hcard := hP_inter hI_lt X fun i ↦ by
        rcases i with _ | _ | _ | _ | ζ
        · exact hf₀_C'
        · exact hc
        · exact hγ₀
        · exact hf₀_big μ
        · exact (hβ_ex ζ).choose_spec
      obtain ⟨α, hα⟩ := set_nonempty_of_mk_eq hinc.aleph0_lt hcard
      have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα none
      have hαnr : f₀ α ∉ regSet := Set.mem_iInter.mp hα (some none)
      have hαγ : γfn (f₀ α) = γ₀ := Set.mem_iInter.mp hα (some (some none))
      have hμlt : μ < f₀ α := Set.mem_iInter.mp hα (some (some (some none)))
      obtain ⟨ζ, hζ_lt, hμle⟩ := (hcof_ex (f₀ α) ⟨hαC', hαnr⟩).choose_spec.2 μ hμlt
      have hζ_lt₀ : ζ < γ₀ := hαγ ▸ hζ_lt
      have hval : hfn (f₀ α) ζ = (hβ_ex ⟨ζ, hζ_lt₀⟩).choose :=
        Set.mem_iInter.mp hα (some (some (some (some ⟨ζ, hζ_lt₀⟩))))
      have hval_lt_μ : (hβ_ex ⟨ζ, hζ_lt₀⟩).choose < μ := toOrd_lt_iff.mp <| by
        have h1 := Ordinal.le_iSup (fun z : Set.Iio γ₀ ↦ toOrd (hβ_ex z).choose + 1) ⟨ζ, hζ_lt₀⟩
        exact (lt_add_one _).trans_le (by simpa [μ, supβ] using h1)
      have hval_eq : hfn (f₀ α) ζ = (hcof_ex (f₀ α) ⟨hαC', hαnr⟩).choose ζ :=
        dite_eq_left ⟨hαC', hαnr⟩
      rw [← hval_eq, hval] at hμle
      exact not_lt_of_ge hμle hval_lt_μ
  exact ⟨P, ℱ, f₀, hf₀, hℱ_const, fun f hf g hg ↦ hℱ_op2 1 f g hf hg, hP_ord,
    fun f hf S hS ↦ hP_S f hf S (Or.inr hS), hP_inter, hf₀_big, hf₀_min, hf₀_C', hf₀_reg⟩

private lemma isClub_isSuccLimit {κ : Cardinal.{u}} (hinc : κ.IsInaccessible) :
    IsClub {x : κ.ord.ToType | Order.IsSuccLimit (toOrd x)} := by
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hinc.aleph0_lt.le
  refine ⟨fun s hs ⟨d₀, hd₀⟩ _ z hlub ↦ ?_, fun a ↦ ?_⟩
  · change Order.IsSuccLimit (toOrd z)
    rw [Order.isSuccLimit_iff]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · obtain ⟨w, hw⟩ := not_isMin_iff.mp ((Order.isSuccLimit_iff _).mp (hs hd₀)).1
      exact not_isMin_iff.mpr ⟨w, hw.trans_le (toOrd_le_iff.mpr (hlub.1 hd₀))⟩
    · have hlt_z : b < toOrd z := hb.lt
      let bPt : κ.ord.ToType := mkOrd b (hlt_z.trans (toOrd_lt z))
      have hbPt_lt : bPt < z := toOrd_lt_iff.mp (by dsimp only [bPt]; rw [toOrd_mk]; exact hlt_z)
      have hex_d : ∃ d ∈ s, bPt < d := by
        by_contra! hall
        exact hbPt_lt.not_ge (hlub.2 hall)
      obtain ⟨d, hds, hbd⟩ := hex_d
      have hbd_ord : b < toOrd d := by
        have h1 := toOrd_lt_iff.mpr hbd
        dsimp only [bPt] at h1; rw [toOrd_mk] at h1; exact h1
      have hdz_ord : toOrd d ≤ toOrd z := toOrd_le_iff.mpr (hlub.1 hds)
      rcases hdz_ord.eq_or_lt with hEq | hdz_lt
      · exact ((Order.isSuccLimit_iff _).mp (hs hds)).2 b (hEq ▸ hb)
      · exact hb.2 hbd_ord hdz_lt
  · let seq : ℕ → κ.ord.ToType := Nat.rec a fun _ y ↦
      mkOrd (toOrd y + 1) (hlim.add_one_lt (toOrd_lt y))
    have hlt_step : ∀ n : ℕ, seq n < seq (n + 1) := fun n ↦
      toOrd_lt_iff.mp (by dsimp only [seq]; rw [toOrd_mk]; exact lt_add_one _)
    have hmono : StrictMono seq := strictMono_nat_of_lt_succ hlt_step
    have hsup_lt : (⨆ n : ℕ, toOrd (seq n)) < κ.ord :=
      Ordinal.lift_iSup_lt_of_lt_cof
        (by simpa [hinc.isRegular.cof_ord] using hinc.aleph0_lt)
        fun n ↦ toOrd_lt (seq n)
    let x : κ.ord.ToType := mkOrd (⨆ n : ℕ, toOrd (seq n)) hsup_lt
    have hx_eq : toOrd x = ⨆ n : ℕ, toOrd (seq n) := toOrd_mk hsup_lt
    refine ⟨x, ?_, toOrd_le_iff.mp (hx_eq ▸ Ordinal.le_iSup (fun n ↦ toOrd (seq n)) 0)⟩
    change Order.IsSuccLimit (toOrd x)
    rw [Order.isSuccLimit_iff, hx_eq]
    refine ⟨not_isMin_iff.mpr ⟨toOrd (seq 0),
      (toOrd_lt_iff.mpr (hlt_step 0)).trans_le (Ordinal.le_iSup (fun n ↦ toOrd (seq n)) 1)⟩,
      fun b hb ↦ ?_⟩
    have hex_n : ∃ n : ℕ, b < toOrd (seq n) := by
      by_contra! hall
      exact hb.lt.not_ge (Ordinal.iSup_le hall)
    obtain ⟨n, hn⟩ := hex_n
    exact hb.2 hn ((toOrd_lt_iff.mpr (hlt_step n)).trans_le
      (Ordinal.le_iSup (fun m ↦ toOrd (seq m)) (n + 1)))

/-- **Every weakly compact cardinal is Mahlo** (`Cardinal.IsWeaklyCompact.isMahlo`). -/
theorem IsWeaklyCompact.isMahlo {κ : Cardinal.{u}} (hκ : κ.IsWeaklyCompact) : IsMahlo κ := by
  classical
  have hinc := hκ.isInaccessible
  refine isMahlo_iff.mpr ⟨hinc.isStrongLimit,
    isWeaklyMahlo_iff.mpr ⟨hinc.aleph0_lt, hinc.isRegular, ?_⟩⟩
  intro C hC
  have hcof_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, hinc.isRegular.cof_ord]; exact hinc.aleph0_lt.ne'
  let C' : Set κ.ord.ToType := C ∩ {x | Order.IsSuccLimit (toOrd x)}
  have hC' : IsClub C' := hC.inter hcof_ne (isClub_isSuccLimit hinc)
  obtain ⟨P, _, f₀, _, _, _, _, _, hP_inter, _, _, hf₀_C', hf₀_reg⟩ :=
    exists_incompressible_mem_club_and_reg hκ hC' (fun _ h ↦ h.2) (fun f _ ↦ f) ∅
      (by simp)
  have hcard := hP_inter (I := ULift.{u} Bool)
    (by simpa using (Cardinal.natCast_lt_aleph0 (n := 2)).trans hinc.aleph0_lt)
    (fun b ↦ if b.down then f₀ ⁻¹' C' else f₀ ⁻¹' {x | IsRegularInitial (toOrd x)})
    (fun b ↦ by cases b.down <;> assumption)
  obtain ⟨α, hα⟩ := set_nonempty_of_mk_eq hinc.aleph0_lt hcard
  have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα ⟨true⟩
  have hαreg : IsRegularInitial (toOrd (f₀ α)) := Set.mem_iInter.mp hα ⟨false⟩
  exact ⟨f₀ α, hαreg, hαC'.1⟩

/-- Every weakly compact cardinal is a stationary limit of strongly inaccessible cardinals. -/
theorem IsWeaklyCompact.isStationary_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsWeaklyCompact) :
    IsStationary {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ ξ.card.IsInaccessible} :=
  hκ.isMahlo.isStationary_isInaccessible

/-- **Stationary Mahlo cardinals below a weakly compact cardinal**: for every weakly compact
cardinal $\kappa$, the set of Mahlo initial ordinals below $\kappa$ is stationary in
`κ.ord.ToType`. -/
theorem IsWeaklyCompact.isStationary_isMahlo {κ : Cardinal.{u}} (hκ : κ.IsWeaklyCompact) :
    IsStationary {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ IsMahlo ξ.card} := by
  classical
  have hinc := hκ.isInaccessible
  have hmahlo := hκ.isMahlo
  have hcof_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, hinc.isRegular.cof_ord]; exact hinc.aleph0_lt.ne'
  have : IsRegularCardinalOrder κ.ord.ToType :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hinc.isRegular.cof_ord]⟩
  intro C hC
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hinc.aleph0_lt.le
  let step : κ.ord.ToType → κ.ord.ToType := fun y ↦
    let β := toOrd y
    have hβ : β.card < κ := Cardinal.lt_ord.mp (toOrd_lt y)
    have hpow : (2 : Cardinal.{u}) ^ β.card < κ := hinc.isStrongLimit.isStrongPrelimit hβ
    mkOrd (max (β + 1) ((2 : Cardinal.{u}) ^ β.card).ord)
      (max_lt (hlim.add_one_lt (toOrd_lt y)) (Cardinal.ord_lt_ord.mpr hpow))
  let slimClub : Set κ.ord.ToType := {x | ∀ y < x, step y < x}
  have hslim_club : IsClub slimClub := by
    refine ⟨fun s hs hne _ z hlub y hy ↦ ?_, fun a ↦ ?_⟩
    · have hnot : ¬ ∀ x ∈ s, x ≤ y := fun hall ↦ not_lt_of_ge (hlub.2 hall) hy
      push Not at hnot
      obtain ⟨x, hxs, hyx⟩ := hnot
      exact (hs hxs y hyx).trans_le (hlub.1 hxs)
    · let seq : ℕ → κ.ord.ToType := Nat.rec a fun _ x ↦ step x
      have hlt_step : ∀ y : κ.ord.ToType, y < step y := fun y ↦ toOrd_lt_iff.mp <| by
        dsimp only [step]; rw [toOrd_mk]; exact (lt_add_one (toOrd y)).trans_le (le_max_left _ _)
      have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ hlt_step (seq n)
      have hsup_lt : (⨆ n : ℕ, toOrd (seq n)) < κ.ord :=
        Ordinal.lift_iSup_lt_of_lt_cof
          (by simpa [hinc.isRegular.cof_ord] using hinc.aleph0_lt)
          fun n ↦ toOrd_lt (seq n)
      let x : κ.ord.ToType := mkOrd (⨆ n : ℕ, toOrd (seq n)) hsup_lt
      have hx_eq : toOrd x = ⨆ n : ℕ, toOrd (seq n) := toOrd_mk hsup_lt
      refine ⟨x, fun y hy ↦ ?_,
        toOrd_le_iff.mp (hx_eq ▸ Ordinal.le_iSup (fun n ↦ toOrd (seq n)) 0)⟩
      have hnot : ¬ ∀ n : ℕ, toOrd (seq n) ≤ toOrd y := fun hall ↦
        not_le_of_gt (hx_eq ▸ toOrd_lt_iff.mpr hy) (Ordinal.iSup_le hall)
      push Not at hnot
      obtain ⟨n, hn⟩ := hnot
      have hy_lt : y < seq n := toOrd_lt_iff.mp hn
      have hstep_le : step y ≤ step (seq n) := toOrd_le_iff.mp <| by
        dsimp only [step]; rw [toOrd_mk, toOrd_mk]
        have hsucc : toOrd y + 1 ≤ toOrd (seq n) + 1 :=
          Order.add_one_le_of_lt ((toOrd_lt_iff.mpr hy_lt).trans (lt_add_one _))
        refine max_le (hsucc.trans (le_max_left _ _))
          ((Cardinal.ord_le_ord.mpr (Cardinal.power_le_power_left (by norm_num)
            (Ordinal.card_le_card (toOrd_lt_iff.mpr hy_lt).le))).trans (le_max_right _ _))
      have hsn1_lt : seq (n + 1) < x :=
        (hmono (Nat.lt_succ_self (n + 1))).trans_le
          (toOrd_le_iff.mp (hx_eq ▸ Ordinal.le_iSup (fun m ↦ toOrd (seq m)) (n + 2)))
      exact hstep_le.trans_lt hsn1_lt
  let ωPt : κ.ord.ToType := mkOrd Ordinal.omega0
    (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hinc.aleph0_lt)
  have hIoi_club : IsClub (Set.Ioi ωPt) :=
    ⟨fun _ hs ⟨w, hw⟩ _ _ hlub ↦ (hs hw).trans_le (hlub.1 hw), fun y ↦ by
      have hlt : max (toOrd ωPt) (toOrd y) + 1 < κ.ord :=
        hlim.add_one_lt (max_lt (toOrd_lt ωPt) (toOrd_lt y))
      refine ⟨mkOrd (max (toOrd ωPt) (toOrd y) + 1) hlt,
        toOrd_lt_iff.mp ?_, toOrd_le_iff.mp ?_⟩
      · rw [toOrd_mk hlt]; exact (le_max_left _ _).trans_lt (lt_add_one _)
      · rw [toOrd_mk hlt]; exact (le_max_right _ _).trans (lt_add_one _).le⟩
  let C' : Set κ.ord.ToType := C ∩ slimClub ∩ Set.Ioi ωPt
  have hC'_club : IsClub C' :=
    (hC.inter hcof_ne hslim_club).inter hcof_ne hIoi_club
  have hC'_slim : ∀ x ∈ C', (toOrd x).card.IsStrongLimit ∧ (toOrd x) = (toOrd x).card.ord ∧
      ℵ₀ < (toOrd x).card := fun x hx ↦ by
    have hsl : ∀ y < x, step y < x := hx.1.2
    have hstep_val : ∀ y : κ.ord.ToType,
        toOrd (step y) = max (toOrd y + 1) ((2 : Cardinal.{u}) ^ (toOrd y).card).ord :=
      fun y ↦ toOrd_mk _
    have hωx : Ordinal.omega0 < toOrd x := by
      have h1 := toOrd_lt_iff.mpr hx.2; dsimp only [ωPt] at h1; rw [toOrd_mk] at h1; exact h1
    have hinit : toOrd x = (toOrd x).card.ord := by
      refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (Cardinal.ord_card_le _)
      have h1 := toOrd_lt_iff.mpr (hsl (mkOrd (toOrd x).card.ord (hlt.trans (toOrd_lt x)))
        (toOrd_lt_iff.mp (by rw [toOrd_mk]; exact hlt)))
      rw [hstep_val, toOrd_mk, Cardinal.card_ord] at h1
      have h2 : ((2 : Cardinal.{u}) ^ (toOrd x).card).ord < toOrd x :=
        (le_max_right ((toOrd x).card.ord + 1)
          ((2 : Cardinal.{u}) ^ (toOrd x).card).ord).trans_lt h1
      have h3 : toOrd x < ((2 : Cardinal.{u}) ^ (toOrd x).card).ord := by
        have hlt_succ : toOrd x < (Order.succ (toOrd x).card).ord := by
          by_contra! hle
          have hc := Ordinal.card_le_card hle
          rw [Cardinal.card_ord] at hc
          exact (Order.lt_succ (toOrd x).card).not_ge hc
        exact hlt_succ.trans_le
          (Cardinal.ord_le_ord.mpr (Order.succ_le_of_lt (Cardinal.cantor (toOrd x).card)))
      exact lt_irrefl _ (h3.trans h2)
    have hpow : ∀ μ < (toOrd x).card, (2 : Cardinal.{u}) ^ μ < (toOrd x).card := fun μ hμ ↦ by
      have hμord : μ.ord < toOrd x := (Cardinal.ord_lt_ord.mpr hμ).trans_le (Cardinal.ord_card_le _)
      have h1 := toOrd_lt_iff.mpr (hsl (mkOrd μ.ord (hμord.trans (toOrd_lt x)))
        (toOrd_lt_iff.mp (by rw [toOrd_mk]; exact hμord)))
      rw [hstep_val, toOrd_mk, Cardinal.card_ord] at h1
      have h2 : ((2 : Cardinal.{u}) ^ μ).ord < toOrd x :=
        (le_max_right (μ.ord + 1) ((2 : Cardinal.{u}) ^ μ).ord).trans_lt h1
      rw [hinit] at h2
      exact Cardinal.ord_lt_ord.mp h2
    have hωc : ℵ₀ < (toOrd x).card := by
      rw [← Cardinal.ord_lt_ord, ← hinit, Cardinal.ord_aleph0]; exact hωx
    exact ⟨⟨(Cardinal.aleph0_pos.trans hωc).ne', hpow⟩, hinit, hωc⟩
  have hC'_lim : ∀ x ∈ C', Order.IsSuccLimit (toOrd x) := fun x hx ↦ by
    obtain ⟨_, hinit, hωc⟩ := hC'_slim x hx
    rw [hinit]; exact Cardinal.isSuccLimit_ord hωc.le
  by_contra! hnoMahlo
  let regSet : Set κ.ord.ToType := {x | IsRegularInitial (toOrd x)}
  have hD_ex : ∀ x : κ.ord.ToType, x ∈ C' → x ∈ regSet →
      ∃ D : Set κ.ord.ToType, D ⊆ Set.Iio x ∧
        (∀ y < x, ∃ z ∈ D, y ≤ z) ∧
        (∀ s ⊆ D, s.Nonempty → ∀ z < x, IsLUB s z → z ∈ D) ∧
        ∀ z ∈ D, ¬ IsRegularInitial (toOrd z) := by
    intro x hxC' hxReg
    obtain ⟨hsl, hinit, hωc⟩ := hC'_slim x hxC'
    have hnotM : ¬ IsMahlo (toOrd x).card := fun hM ↦
      Set.eq_empty_iff_forall_notMem.mp hnoMahlo x ⟨⟨hinit, hM⟩, hxC'.1.1⟩
    have hnotWM : ¬ IsWeaklyMahlo (toOrd x).card := fun hWM ↦ hnotM (isMahlo_iff.mpr ⟨hsl, hWM⟩)
    have hreg_card : (toOrd x).card.IsRegular := (isRegularInitial_iff.mp hxReg).2
    rw [isWeaklyMahlo_iff] at hnotWM; push Not at hnotWM
    have hnotStat := hnotWM hωc hreg_card
    simp only [IsStationary, not_forall] at hnotStat
    obtain ⟨E, hEclub, hEdisj⟩ := hnotStat
    let emb : (toOrd x).card.ord.ToType ≃o Set.Iio x :=
      { toFun := fun a ↦ ⟨mkOrd (toOrd a) ((toOrd_lt a).trans_le (hinit ▸ (toOrd_lt x).le)),
          toOrd_lt_iff.mp (by rw [toOrd_mk]; exact (toOrd_lt a).trans_eq hinit.symm)⟩
        invFun := fun a ↦ mkOrd (toOrd a.1) (by rw [← hinit]; exact toOrd_lt_iff.mpr a.2)
        left_inv := fun a ↦ toOrd_injective (by dsimp only; rw [toOrd_mk, toOrd_mk])
        right_inv := fun a ↦ Subtype.ext (toOrd_injective (by dsimp only; rw [toOrd_mk, toOrd_mk]))
        map_rel_iff' := fun {a b} ↦
          Subtype.mk_le_mk.trans
            (toOrd_le_iff.symm.trans (by rw [toOrd_mk, toOrd_mk]; exact toOrd_le_iff)) }
    let D : Set κ.ord.ToType := (fun a ↦ (emb a).1) '' E
    refine ⟨D, fun _ ⟨a, _, hEq⟩ ↦ hEq ▸ (emb a).2, fun y hy ↦ ?_, fun s hs hne z hz hlub ↦ ?_, ?_⟩
    · obtain ⟨a, haE, hle⟩ := hEclub.2 (emb.symm ⟨y, hy⟩)
      have hle' : (⟨y, hy⟩ : Set.Iio x) ≤ emb a := by
        simpa only [OrderIso.apply_symm_apply] using emb.le_iff_le.mpr hle
      exact ⟨(emb a).1, ⟨a, haE, rfl⟩, Subtype.coe_le_coe.mpr hle'⟩
    · let s' : Set (toOrd x).card.ord.ToType := (fun a ↦ (emb a).1) ⁻¹' s
      have hs'E : s' ⊆ E := fun a ha ↦ by
        obtain ⟨b, hbE, hEq⟩ := hs ha; exact (emb.injective (Subtype.ext hEq)) ▸ hbE
      have hs'_ne : s'.Nonempty := by
        obtain ⟨w, hw⟩ := hne; obtain ⟨a, _, rfl⟩ := hs hw; exact ⟨a, hw⟩
      have hdir' : DirectedOn (· ≤ ·) s' := fun a ha b hb ↦
        ⟨max a b, (le_total a b).elim
          (fun h ↦ by rw [max_eq_right h]; exact hb)
          (fun h ↦ by rw [max_eq_left h]; exact ha),
          le_max_left _ _, le_max_right _ _⟩
      have hlub' : IsLUB s' (emb.symm ⟨z, hz⟩) :=
        ⟨fun a ha ↦ emb.le_iff_le.mp (by
          rw [OrderIso.apply_symm_apply]; exact Subtype.mk_le_mk.mpr (hlub.1 ha)),
        fun b hb ↦ emb.le_iff_le.mp (by
          rw [OrderIso.apply_symm_apply]
          exact Subtype.mk_le_mk.mpr (hlub.2 fun w hw ↦ by
            obtain ⟨a, _, rfl⟩ := hs hw; exact Subtype.coe_le_coe.mpr (emb.le_iff_le.mpr (hb hw))))⟩
      exact ⟨emb.symm ⟨z, hz⟩, hEclub.1 hs'E hs'_ne hdir' hlub',
        congrArg Subtype.val (emb.apply_symm_apply ⟨z, hz⟩)⟩
    · rintro _ ⟨a, haE, rfl⟩ hreg_z
      have hreg_a : IsRegularInitial ((Ordinal.ToType.mk (o := (toOrd x).card.ord)).symm a).1 := by
        change IsRegularInitial (toOrd a)
        have h1 : toOrd (emb a).1 = toOrd a := toOrd_mk _
        rw [← h1]; exact hreg_z
      exact hEdisj ⟨a, hreg_a, haE⟩
  let Dof : κ.ord.ToType → Set κ.ord.ToType := fun x ↦
    if h : x ∈ C' ∧ x ∈ regSet then (hD_ex x h.1 h.2).choose else ∅
  let nextD : κ.ord.ToType → κ.ord.ToType → κ.ord.ToType := fun x y ↦
    if h : x ∈ C' ∧ x ∈ regSet then
      if hy : y < x then ((hD_ex x h.1 h.2).choose_spec.2.1 y hy).choose else x
    else x
  let 𝒮₀ : Set (Set κ.ord.ToType) :=
    Set.range (fun ξ : κ.ord.ToType ↦ {α : κ.ord.ToType | ξ ∈ Dof α})
  have h𝒮₀ : #𝒮₀ ≤ κ := Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)
  obtain ⟨P, ℱ, f₀, hf₀, hℱ_const, hℱ_extra, hP_ord, hP_S₀, hP_inter, hf₀_big, hf₀_min,
      hf₀_C', hf₀_reg⟩ :=
    exists_incompressible_mem_club_and_reg hκ hC'_club hC'_lim
      (fun f g α ↦ nextD (f α) (g α)) 𝒮₀ h𝒮₀
  have hP_fin : ∀ {n : ℕ} (X : Fin n → Set κ.ord.ToType),
      (∀ i, P (X i)) → (⋂ i, X i).Nonempty := by
    intro n X hX
    have hcard := hP_inter (I := ULift.{u} (Fin n))
      (by simpa using (Cardinal.natCast_lt_aleph0 (n := n)).trans hinc.aleph0_lt)
      (fun i ↦ X i.down) (fun i ↦ hX i.down)
    obtain ⟨α, hα⟩ := set_nonempty_of_mk_eq hinc.aleph0_lt hcard
    exact ⟨α, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hα ⟨i⟩⟩
  let D : Set κ.ord.ToType := {ξ | P (f₀ ⁻¹' {β | ξ ∈ Dof β})}
  have hD_club : IsClub D := by
    refine ⟨fun s hs hne _ z hlub ↦ ?_, fun y ↦ ?_⟩
    · rcases hP_S₀ f₀ hf₀ {β | z ∈ Dof β} ⟨z, rfl⟩ with h | hnot
      · exact h
      · exfalso
        have hs_lt : #s < κ :=
          (Cardinal.mk_le_mk_of_subset fun w hw ↦ hlub.1 hw).trans_lt
            (mk_Iic_ord_toType_lt hinc.aleph0_lt.le z)
        let I : Type u := Option (Option (Option (Option s)))
        have hI_lt : #I < κ := by
          have hadd : ∀ c : Cardinal.{u}, c < κ → c + 1 < κ := fun c hc ↦
            Cardinal.add_lt_of_lt hinc.aleph0_lt.le hc (Cardinal.one_lt_aleph0.trans hinc.aleph0_lt)
          simpa [I] using hadd _ (hadd _ (hadd _ (hadd _ hs_lt)))
        let X : I → Set κ.ord.ToType := fun i ↦ match i with
          | none => f₀ ⁻¹' C'
          | some none => f₀ ⁻¹' regSet
          | some (some none) => {α | z < f₀ α}
          | some (some (some none)) => (f₀ ⁻¹' {β | z ∈ Dof β})ᶜ
          | some (some (some (some w))) => f₀ ⁻¹' {β | w.1 ∈ Dof β}
        have hcard := hP_inter hI_lt X fun i ↦ by
          rcases i with _ | _ | _ | _ | w
          · exact hf₀_C'
          · exact hf₀_reg
          · exact hf₀_big z
          · exact hnot
          · exact hs w.2
        obtain ⟨α, hα⟩ := set_nonempty_of_mk_eq hinc.aleph0_lt hcard
        have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα none
        have hαreg : f₀ α ∈ regSet := Set.mem_iInter.mp hα (some none)
        have hz_lt : z < f₀ α := Set.mem_iInter.mp hα (some (some none))
        have hz_notD : z ∉ Dof (f₀ α) := Set.mem_iInter.mp hα (some (some (some none)))
        have hs_sub : s ⊆ Dof (f₀ α) := fun w hw ↦
          Set.mem_iInter.mp hα (some (some (some (some ⟨w, hw⟩))))
        have hz_inD : z ∈ Dof (f₀ α) := by
          have hcl := (hD_ex (f₀ α) hαC' hαreg).choose_spec.2.2.1 s
            (by simpa [Dof, hαC', hαreg] using hs_sub) hne z hz_lt hlub
          simpa [Dof, hαC', hαreg] using hcl
        exact hz_notD hz_inD
    · have hk_mem : (fun α ↦ nextD (f₀ α) y) ∈ ℱ :=
        hℱ_extra f₀ hf₀ (fun _ ↦ y) (hℱ_const y)
      have hk_lt : P {α | nextD (f₀ α) y < f₀ α} := by
        rcases (hP_ord _ hk_mem f₀ hf₀).1 with h | hnot
        · exact h
        · exfalso
          obtain ⟨α, hα⟩ := hP_fin ![f₀ ⁻¹' C', f₀ ⁻¹' regSet, {α | y < f₀ α},
            {α | nextD (f₀ α) y < f₀ α}ᶜ]
            (fun i ↦ by fin_cases i <;> first | assumption | exact hf₀_big y)
          have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα 0
          have hαreg : f₀ α ∈ regSet := Set.mem_iInter.mp hα 1
          have hy_lt : y < f₀ α := Set.mem_iInter.mp hα 2
          have hspec := (hD_ex (f₀ α) hαC' hαreg).choose_spec
          have hlt := hspec.1 (hspec.2.1 y hy_lt).choose_spec.1
          exact (Set.mem_iInter.mp hα 3) (by simpa [nextD, hαC', hαreg, hy_lt] using hlt)
      obtain ⟨z, hz⟩ := hf₀_min _ hk_mem hk_lt
      refine ⟨z, ?_, ?_⟩
      · rcases hP_S₀ f₀ hf₀ {β | z ∈ Dof β} ⟨z, rfl⟩ with h | hnot
        · exact h
        · exfalso
          obtain ⟨α, hα⟩ := hP_fin ![f₀ ⁻¹' C', f₀ ⁻¹' regSet, {α | y < f₀ α},
            {α | nextD (f₀ α) y = z}, (f₀ ⁻¹' {β | z ∈ Dof β})ᶜ]
            (fun i ↦ by fin_cases i <;> first | assumption | exact hf₀_big y)
          have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα 0
          have hαreg : f₀ α ∈ regSet := Set.mem_iInter.mp hα 1
          have hy_lt : y < f₀ α := Set.mem_iInter.mp hα 2
          have hnext_eq : nextD (f₀ α) y = z := Set.mem_iInter.mp hα 3
          have hmemD := ((hD_ex (f₀ α) hαC' hαreg).choose_spec.2.1 y hy_lt).choose_spec.1
          exact (Set.mem_iInter.mp hα 4)
            (hnext_eq ▸ by simpa [nextD, Dof, hαC', hαreg, hy_lt] using hmemD)
      · obtain ⟨α, hα⟩ := hP_fin ![f₀ ⁻¹' C', f₀ ⁻¹' regSet, {α | y < f₀ α},
          {α | nextD (f₀ α) y = z}]
          (fun i ↦ by fin_cases i <;> first | assumption | exact hf₀_big y)
        have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα 0
        have hαreg : f₀ α ∈ regSet := Set.mem_iInter.mp hα 1
        have hy_lt : y < f₀ α := Set.mem_iInter.mp hα 2
        have hnext_eq : nextD (f₀ α) y = z := Set.mem_iInter.mp hα 3
        have hy_le := ((hD_ex (f₀ α) hαC' hαreg).choose_spec.2.1 y hy_lt).choose_spec.2
        rw [← hnext_eq]; simpa [nextD, hαC', hαreg, hy_lt] using hy_le
  obtain ⟨z, hz_reg, hz_D⟩ := hmahlo.isWeaklyMahlo.isStationary hD_club
  obtain ⟨α, hα⟩ := hP_fin ![f₀ ⁻¹' C', f₀ ⁻¹' regSet, f₀ ⁻¹' {β | z ∈ Dof β}]
    (fun i ↦ by fin_cases i <;> assumption)
  have hαC' : f₀ α ∈ C' := Set.mem_iInter.mp hα 0
  have hαreg : f₀ α ∈ regSet := Set.mem_iInter.mp hα 1
  have hz_inD : z ∈ Dof (f₀ α) := Set.mem_iInter.mp hα 2
  exact (hD_ex (f₀ α) hαC' hαreg).choose_spec.2.2.2 z (by simpa [Dof, hαC', hαreg] using hz_inD)
    hz_reg

end Cardinal
