module

public import PaperLib.SetTheory.FineStructureDeterminacy.RelOrderDelta0
public import PaperLib.SetTheory.FineStructureDeterminacy.RelConstructible

/-!
# Transfinite Canonical Well-Ordering of $L[a]$ and $\Delta_0$ Sequence Characterization

This module iterates the $\Delta_0$-definable successor well-order `ZFSet.nextWellOrder` along the
ordinals to construct the canonical global well-ordering of $L[a]$ and proves its
$\mathcal{L}_{\in}$-definability and absoluteness across inner models:

1. **Transfinite stage well-orders (`ZFSet.relStageOrder`, `ZFSet.stageEntry`, `ZFSet.LSeq`)**:
   transfinite recursion along `Ordinal.limitRecOn`, monotonicity, end-extension, stage-separation,
   and `IsStrictWellOrderOn (relStageOrder a γ) (relConstructibleStage (a : ZFClass) γ)`.
2. **$\Delta_0$ sequence characterization (`ZFSet.isLSeqF`) and inner-model membership**:
   100% $\Delta_0$ characterization of `LSeq a β`, uniqueness in $V$, and
   `ZFSet.stage_and_LSeq_mem_of_isInnerModel`.
3. **Global well-order (`ZFSet.relConstructibleLT`, `ZFSet.relConstructibleLTF`)**:
   strict well-ordering of `relConstructibleClass (a : ZFClass)` and its $\mathcal{L}_{\in}$-
   definability in every inner model.

## Main declarations
* `ZFSet.relStageOrder`, `ZFSet.isStrictWellOrderOn_relStageOrder`, `ZFSet.stageEntry`,
  `ZFSet.LSeq`.
* `ZFSet.isLSeqF`, `ZFSet.realize_isLSeqF_zfSet`, `ZFSet.stage_and_LSeq_mem_of_isInnerModel`,
  `ZFSet.LSeq_mem_of_isInnerModel`, `ZFSet.relStageOrder_mem_of_isInnerModel`.
* `ZFSet.relConstructibleLT`, `ZFSet.wellFounded_relConstructibleLT`, `ZFSet.inLSeqOrderF`,
  `ZFSet.inLSeqStageF`, `ZFSet.relConstructibleLTF`, `ZFSet.realize_relConstructibleLTF_iff`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal

namespace ZFSet

/-! ### Section 1: Transfinite stage well-ordering `relStageOrder`, `stageEntry`, and `LSeq` -/

section TransfiniteStageOrder

/-- Canonical well-ordering of `relConstructibleStage (a : ZFClass) γ` built by iterating
`nextWellOrder` at successors and taking unions at limit ordinals. -/
noncomputable def relStageOrder (a : ZFSet.{u}) (γ : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn γ ∅
    (fun δ Wδ ↦ nextWellOrder a (relConstructibleStage (a : ZFClass.{u}) δ) Wδ)
    (fun _ _ IH ↦ iUnion fun δ : Set.Iio _ ↦ IH δ.1 δ.2)

@[simp]
lemma relStageOrder_zero (a : ZFSet.{u}) : relStageOrder a (0 : Ordinal.{u}) = ∅ :=
  Ordinal.limitRecOn_zero _ _ _

@[simp]
lemma relStageOrder_add_one (a : ZFSet.{u}) (γ : Ordinal.{u}) :
    relStageOrder a (γ + 1) =
      nextWellOrder a (relConstructibleStage (a : ZFClass.{u}) γ) (relStageOrder a γ) :=
  Ordinal.limitRecOn_add_one γ _ _ _

lemma relStageOrder_of_isSuccLimit (a : ZFSet.{u}) {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    relStageOrder a o = iUnion fun δ : Set.Iio o ↦ relStageOrder a δ.1 :=
  Ordinal.limitRecOn_limit o _ _ _ ho

lemma relStageOrder_subset_prod (a : ZFSet.{u}) (γ : Ordinal.{u}) :
    relStageOrder a γ ⊆
      prod (relConstructibleStage (a : ZFClass.{u}) γ)
        (relConstructibleStage (a : ZFClass.{u}) γ) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    rw [relStageOrder_zero]; intro p hp; exact (notMem_empty p hp).elim
  | add_one δ _ =>
    rw [relStageOrder_add_one, relConstructibleStage_add_one]
    intro p hp
    obtain ⟨x, y, rfl, hx, hy, _⟩ := mem_nextWellOrder_iff.mp hp
    exact pair_mem_prod.mpr ⟨hx, hy⟩
  | limit o ho ih =>
    rw [relStageOrder_of_isSuccLimit a ho]
    intro p hp
    obtain ⟨⟨δ, hδ⟩, hpδ⟩ := mem_iUnion.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (ih δ hδ hpδ)
    exact pair_mem_prod.mpr
      ⟨relConstructibleStage_subset_of_le _ hδ.le hx,
       relConstructibleStage_subset_of_le _ hδ.le hy⟩

lemma relStageOrder_subset_of_le (a : ZFSet.{u}) {γ δ : Ordinal.{u}} (h : γ ≤ δ) :
    relStageOrder a γ ⊆ relStageOrder a δ := by
  induction δ using Ordinal.limitRecOn with
  | zero =>
    have h0 : γ = 0 := le_antisymm h (bot_le : (0 : Ordinal.{u}) ≤ γ)
    subst h0; exact fun _ hp ↦ hp
  | add_one η ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact fun _ hp ↦ hp
    · have hle : γ ≤ η := Order.lt_add_one_iff.mp hlt
      intro p hp
      have hpη : p ∈ relStageOrder a η := ih hle hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (relStageOrder_subset_prod a η hpη)
      rw [relStageOrder_add_one]
      exact (nextWellOrder_endExtend (isTransitive_relConstructibleStage _ η) hx hy).mpr hpη
  | limit o ho _ =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact fun _ hp ↦ hp
    · intro p hp
      rw [relStageOrder_of_isSuccLimit a ho]
      exact mem_iUnion.mpr ⟨⟨γ, hlt⟩, hp⟩

lemma relStageOrder_endExtend_of_le (a : ZFSet.{u}) {γ δ : Ordinal.{u}} (h : γ ≤ δ)
    {x y : ZFSet.{u}}
    (hx : x ∈ relConstructibleStage (a : ZFClass.{u}) γ)
    (hy : y ∈ relConstructibleStage (a : ZFClass.{u}) γ) :
    pair x y ∈ relStageOrder a δ ↔ pair x y ∈ relStageOrder a γ := by
  refine ⟨?_, fun hp ↦ relStageOrder_subset_of_le a h hp⟩
  induction δ using Ordinal.limitRecOn with
  | zero =>
    have h0 : γ = 0 := le_antisymm h (bot_le : (0 : Ordinal.{u}) ≤ γ)
    subst h0; exact id
  | add_one η ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact id
    · have hle : γ ≤ η := Order.lt_add_one_iff.mp hlt
      intro hp
      rw [relStageOrder_add_one] at hp
      have hxη := relConstructibleStage_subset_of_le (a : ZFClass.{u}) hle hx
      have hyη := relConstructibleStage_subset_of_le (a : ZFClass.{u}) hle hy
      exact ih hle ((nextWellOrder_endExtend
        (isTransitive_relConstructibleStage _ η) hxη hyη).mp hp)
  | limit o ho ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact id
    · intro hp
      rw [relStageOrder_of_isSuccLimit a ho] at hp
      obtain ⟨⟨η, hη⟩, hpη⟩ := mem_iUnion.mp hp
      rcases le_total η γ with hηγ | hγη
      · exact relStageOrder_subset_of_le a hηγ hpη
      · exact ih η hη hγη hpη

lemma relStageOrder_lt_of_mem_not_mem (a : ZFSet.{u}) {γ δ : Ordinal.{u}} (h : γ < δ)
    {x y : ZFSet.{u}}
    (hx : x ∈ relConstructibleStage (a : ZFClass.{u}) γ)
    (hy : y ∈ relConstructibleStage (a : ZFClass.{u}) δ)
    (hyn : y ∉ relConstructibleStage (a : ZFClass.{u}) γ) :
    pair x y ∈ relStageOrder a δ := by
  induction δ using Ordinal.limitRecOn with
  | zero => exact (not_lt_zero h).elim
  | add_one η ih =>
    have hle : γ ≤ η := Order.lt_add_one_iff.mp h
    by_cases hyη : y ∈ relConstructibleStage (a : ZFClass.{u}) η
    · have hlt : γ < η := lt_of_le_of_ne hle fun hEq ↦ hyn (hEq ▸ hyη)
      exact relStageOrder_subset_of_le a le_self_add (ih hlt hyη)
    · rw [relStageOrder_add_one]
      rw [relConstructibleStage_add_one] at hy
      exact nextWellOrder_lt_of_mem_not_mem (isTransitive_relConstructibleStage _ η)
        (relConstructibleStage_subset_of_le _ hle hx) hy hyη
  | limit o ho ih =>
    rw [relConstructibleStage_of_isSuccLimit _ ho] at hy
    obtain ⟨⟨η, hη⟩, hyη⟩ := mem_iUnion.mp hy
    have hγη : γ < η := by
      by_contra hnot
      exact hyn (relConstructibleStage_subset_of_le _ (not_lt.mp hnot) hyη)
    exact relStageOrder_subset_of_le a hη.le (ih η hη hγη hyη)

/-- For every ordinal `γ`, `relStageOrder a γ` is a strict well-order on
`relConstructibleStage (a : ZFClass) γ`. -/
lemma isStrictWellOrderOn_relStageOrder (a : ZFSet.{u}) (γ : Ordinal.{u}) :
    IsStrictWellOrderOn (relStageOrder a γ) (relConstructibleStage (a : ZFClass.{u}) γ) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    rw [relStageOrder_zero, relConstructibleStage_zero]
    refine ⟨fun p hp ↦ (notMem_empty p hp).elim,
      fun x hx ↦ (notMem_empty x hx).elim,
      fun x hx ↦ (notMem_empty x hx).elim,
      fun x hx ↦ (notMem_empty x hx).elim, ?_⟩
    exact WellFounded.intro fun x ↦ (notMem_empty x.1 x.2).elim
  | add_one δ ih =>
    rw [relStageOrder_add_one, relConstructibleStage_add_one]
    exact isStrictWellOrderOn_nextWellOrder (isTransitive_relConstructibleStage _ δ) ih
  | limit o ho ih =>
    have hsub : ∀ p ∈ relStageOrder a o,
        ∃ x ∈ relConstructibleStage (a : ZFClass.{u}) o,
          ∃ y ∈ relConstructibleStage (a : ZFClass.{u}) o, p = pair x y :=
      fun p hp ↦ mem_prod.mp (relStageOrder_subset_prod a o hp)
    have hirr : ∀ x ∈ relConstructibleStage (a : ZFClass.{u}) o,
        pair x x ∉ relStageOrder a o := by
      intro x hx hxx
      rw [relConstructibleStage_of_isSuccLimit _ ho] at hx
      obtain ⟨⟨δ, hδ⟩, hxδ⟩ := mem_iUnion.mp hx
      exact (ih δ hδ).2.1 x hxδ
        ((relStageOrder_endExtend_of_le a hδ.le hxδ hxδ).mp hxx)
    have htr : ∀ x ∈ relConstructibleStage (a : ZFClass.{u}) o,
        ∀ y ∈ relConstructibleStage (a : ZFClass.{u}) o,
        ∀ z ∈ relConstructibleStage (a : ZFClass.{u}) o,
        pair x y ∈ relStageOrder a o → pair y z ∈ relStageOrder a o →
        pair x z ∈ relStageOrder a o := by
      intro x hx y hy z hz hxy hyz
      rw [relConstructibleStage_of_isSuccLimit _ ho] at hx hy hz
      obtain ⟨⟨δ1, hδ1⟩, hx1⟩ := mem_iUnion.mp hx
      obtain ⟨⟨δ2, hδ2⟩, hy2⟩ := mem_iUnion.mp hy
      obtain ⟨⟨δ3, hδ3⟩, hz3⟩ := mem_iUnion.mp hz
      let δ := max δ1 (max δ2 δ3)
      have hδ : δ < o := max_lt hδ1 (max_lt hδ2 hδ3)
      have hxδ : x ∈ relConstructibleStage (a : ZFClass.{u}) δ :=
        relConstructibleStage_subset_of_le _ (le_max_left δ1 (max δ2 δ3)) hx1
      have hyδ : y ∈ relConstructibleStage (a : ZFClass.{u}) δ :=
        relConstructibleStage_subset_of_le _
          ((le_max_left δ2 δ3).trans (le_max_right δ1 (max δ2 δ3))) hy2
      have hzδ : z ∈ relConstructibleStage (a : ZFClass.{u}) δ :=
        relConstructibleStage_subset_of_le _
          ((le_max_right δ2 δ3).trans (le_max_right δ1 (max δ2 δ3))) hz3
      exact (relStageOrder_endExtend_of_le a hδ.le hxδ hzδ).mpr
        ((ih δ hδ).2.2.1 x hxδ y hyδ z hzδ
          ((relStageOrder_endExtend_of_le a hδ.le hxδ hyδ).mp hxy)
          ((relStageOrder_endExtend_of_le a hδ.le hyδ hzδ).mp hyz))
    have htri : ∀ x ∈ relConstructibleStage (a : ZFClass.{u}) o,
        ∀ y ∈ relConstructibleStage (a : ZFClass.{u}) o,
        x = y ∨ pair x y ∈ relStageOrder a o ∨ pair y x ∈ relStageOrder a o := by
      intro x hx y hy
      rw [relConstructibleStage_of_isSuccLimit _ ho] at hx hy
      obtain ⟨⟨δ1, hδ1⟩, hx1⟩ := mem_iUnion.mp hx
      obtain ⟨⟨δ2, hδ2⟩, hy2⟩ := mem_iUnion.mp hy
      let δ := max δ1 δ2
      have hδ : δ < o := max_lt hδ1 hδ2
      have hxδ : x ∈ relConstructibleStage (a : ZFClass.{u}) δ :=
        relConstructibleStage_subset_of_le _ (le_max_left δ1 δ2) hx1
      have hyδ : y ∈ relConstructibleStage (a : ZFClass.{u}) δ :=
        relConstructibleStage_subset_of_le _ (le_max_right δ1 δ2) hy2
      rcases (ih δ hδ).2.2.2.1 x hxδ y hyδ with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (relStageOrder_subset_of_le a hδ.le h1))
      · exact Or.inr (Or.inr (relStageOrder_subset_of_le a hδ.le h2))
    refine ⟨hsub, hirr, htr, htri, ?_⟩
    rw [WellFounded.wellFounded_iff_has_min]
    intro S hSne
    let P : Ordinal.{u} → Prop :=
      fun δ ↦ δ < o ∧ ∃ x ∈ S, x.1 ∈ relConstructibleStage (a : ZFClass.{u}) δ
    have hPne : ∃ δ, P δ := by
      obtain ⟨x, hxS⟩ := hSne
      have hx :
          x.1 ∈ ZFSet.iUnion (fun γ : Set.Iio o ↦ relConstructibleStage (a : ZFClass.{u}) γ.1) :=
        (relConstructibleStage_of_isSuccLimit (a : ZFClass.{u}) ho) ▸ x.2
      obtain ⟨⟨δ, hδ⟩, hxδ⟩ := mem_iUnion.mp hx
      exact ⟨δ, hδ, x, hxS, hxδ⟩
    let δ0 := WellFounded.min Ordinal.lt_wf {δ | P δ} hPne
    have hδ0P : P δ0 := WellFounded.min_mem Ordinal.lt_wf {δ | P δ} hPne
    let S0 : Set {z // z ∈ relConstructibleStage (a : ZFClass.{u}) δ0} :=
      {z | ∃ hz : z.1 ∈ relConstructibleStage (a : ZFClass.{u}) o, ⟨z.1, hz⟩ ∈ S}
    have hS0ne : S0.Nonempty := by
      obtain ⟨x, hxS, hxδ0⟩ := hδ0P.2
      exact ⟨⟨x.1, hxδ0⟩, x.2, hxS⟩
    let m0 := (ih δ0 hδ0P.1).2.2.2.2.min S0 hS0ne
    have hm0S0 : m0 ∈ S0 := (ih δ0 hδ0P.1).2.2.2.2.min_mem S0 hS0ne
    obtain ⟨hm0o, hm0S⟩ := hm0S0
    refine ⟨⟨m0.1, hm0o⟩, hm0S, fun y hyS hymlt ↦ ?_⟩
    by_cases hyδ0 : y.1 ∈ relConstructibleStage (a : ZFClass.{u}) δ0
    · have hyS0 : (⟨y.1, hyδ0⟩ : {z // z ∈ relConstructibleStage (a : ZFClass.{u}) δ0}) ∈ S0 :=
        ⟨y.2, hyS⟩
      have hlt0 : pair y.1 m0.1 ∈ relStageOrder a δ0 :=
        (relStageOrder_endExtend_of_le a hδ0P.1.le hyδ0 m0.2).mp hymlt
      exact WellFounded.not_lt_min (ih δ0 hδ0P.1).2.2.2.2 S0 hyS0 hlt0
    · have hmlt : pair m0.1 y.1 ∈ relStageOrder a o :=
        relStageOrder_lt_of_mem_not_mem a hδ0P.1 m0.2 y.2 hyδ0
      exact hirr y.1 y.2 (htr y.1 y.2 m0.1 hm0o y.1 y.2 hymlt hmlt)

/-- Stage triple stored in `LSeq a β` at ordinal `γ`:
`(L_γ[a], (W_γ, aux_γ))`, where `aux_γ = stageAux a L_δ[a] W_δ` at successors `γ = δ + 1` and
`∅` at `0` and limit ordinals. -/
noncomputable def stageEntry (a : ZFSet.{u}) (γ : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn γ (pair ∅ (pair ∅ ∅))
    (fun δ _ ↦ pair (relConstructibleStage (a : ZFClass.{u}) (δ + 1))
      (pair (relStageOrder a (δ + 1))
        (stageAux a (relConstructibleStage (a : ZFClass.{u}) δ) (relStageOrder a δ))))
    (fun o _ _ ↦ pair (relConstructibleStage (a : ZFClass.{u}) o)
      (pair (relStageOrder a o) ∅))

@[simp]
lemma stageEntry_zero (a : ZFSet.{u}) : stageEntry a (0 : Ordinal.{u}) = pair ∅ (pair ∅ ∅) :=
  Ordinal.limitRecOn_zero _ _ _

@[simp]
lemma stageEntry_add_one (a : ZFSet.{u}) (δ : Ordinal.{u}) :
    stageEntry a (δ + 1) =
      pair (relConstructibleStage (a : ZFClass.{u}) (δ + 1))
        (pair (relStageOrder a (δ + 1))
          (stageAux a (relConstructibleStage (a : ZFClass.{u}) δ) (relStageOrder a δ))) :=
  Ordinal.limitRecOn_add_one δ _ _ _

lemma stageEntry_of_isSuccLimit (a : ZFSet.{u}) {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    stageEntry a o =
      pair (relConstructibleStage (a : ZFClass.{u}) o) (pair (relStageOrder a o) ∅) :=
  Ordinal.limitRecOn_limit o _ _ _ ho

lemma stageEntry_eq_pair (a : ZFSet.{u}) (γ : Ordinal.{u}) :
    ∃ aux : ZFSet.{u}, stageEntry a γ =
      pair (relConstructibleStage (a : ZFClass.{u}) γ) (pair (relStageOrder a γ) aux) := by
  induction γ using Ordinal.limitRecOn with
  | zero => exact ⟨∅, by simp⟩
  | add_one δ _ => exact ⟨_, stageEntry_add_one a δ⟩
  | limit o ho _ => exact ⟨∅, stageEntry_of_isSuccLimit a ho⟩

/-- Transfinite sequence `γ ↦ stageEntry a γ` on `β.toZFSet`. -/
noncomputable def LSeq (a : ZFSet.{u}) (β : Ordinal.{u}) : ZFSet.{u} :=
  iUnion fun γ : Set.Iio β ↦ {pair γ.1.toZFSet (stageEntry a γ.1)}

lemma mem_LSeq_iff {a : ZFSet.{u}} {β : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ LSeq a β ↔ ∃ γ < β, p = pair γ.toZFSet (stageEntry a γ) := by
  simp only [LSeq, mem_iUnion, mem_singleton, Subtype.exists, Set.mem_Iio, exists_prop]

lemma pair_mem_LSeq_iff {a : ZFSet.{u}} {β : Ordinal.{u}} {x y : ZFSet.{u}} :
    pair x y ∈ LSeq a β ↔ ∃ γ < β, x = γ.toZFSet ∧ y = stageEntry a γ := by
  rw [mem_LSeq_iff]
  constructor
  · rintro ⟨γ, hγ, hp⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hp
    exact ⟨γ, hγ, rfl, rfl⟩
  · rintro ⟨γ, hγ, rfl, rfl⟩
    exact ⟨γ, hγ, rfl⟩

lemma pair_toZFSet_mem_LSeq_iff {a : ZFSet.{u}} {β γ : Ordinal.{u}} {y : ZFSet.{u}} :
    pair γ.toZFSet y ∈ LSeq a β ↔ γ < β ∧ y = stageEntry a γ := by
  rw [pair_mem_LSeq_iff]
  constructor
  · rintro ⟨δ, hδ, hEq, rfl⟩
    have hEq' : γ = δ := Ordinal.toZFSet_injective hEq
    subst hEq'; exact ⟨hδ, rfl⟩
  · rintro ⟨hγ, rfl⟩; exact ⟨γ, hγ, rfl, rfl⟩

lemma isFn_LSeq (a : ZFSet.{u}) (β : Ordinal.{u}) : IsFn (LSeq a β) β.toZFSet := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨γ, hγ, rfl⟩ := mem_LSeq_iff.mp hp
    exact ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, stageEntry a γ, rfl⟩
  · intro x hx
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨stageEntry a γ, pair_toZFSet_mem_LSeq_iff.mpr ⟨hγ, rfl⟩⟩
  · intro x _ y1 y2 h1 h2
    obtain ⟨γ1, _, rfl, rfl⟩ := pair_mem_LSeq_iff.mp h1
    obtain ⟨γ2, _, hEq, rfl⟩ := pair_mem_LSeq_iff.mp h2
    have hγ := Ordinal.toZFSet_injective hEq
    subst hγ; rfl

@[simp]
lemma LSeq_zero (a : ZFSet.{u}) : LSeq a (0 : Ordinal.{u}) = ∅ := by
  ext p; simp [mem_LSeq_iff]

lemma LSeq_add_one (a : ZFSet.{u}) (β : Ordinal.{u}) :
    LSeq a (β + 1) = insert (pair β.toZFSet (stageEntry a β)) (LSeq a β) := by
  ext p
  simp only [mem_LSeq_iff, mem_insert_iff, Order.lt_add_one_iff, le_iff_lt_or_eq]
  constructor
  · rintro ⟨γ, hlt | rfl, rfl⟩
    · exact Or.inr ⟨γ, hlt, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨γ, hlt, rfl⟩)
    · exact ⟨β, Or.inr rfl, rfl⟩
    · exact ⟨γ, Or.inl hlt, rfl⟩

lemma LSeq_subset_of_le (a : ZFSet.{u}) {γ β : Ordinal.{u}} (h : γ ≤ β) :
    LSeq a γ ⊆ LSeq a β := by
  intro p hp
  obtain ⟨δ, hδ, rfl⟩ := mem_LSeq_iff.mp hp
  exact mem_LSeq_iff.mpr ⟨δ, hδ.trans_le h, rfl⟩

end TransfiniteStageOrder

/-! ### Section 2: 100% $\Delta_0$ formula `isLSeqF` and inner-model membership -/

section LSeqDelta0

variable {α : Type*}

/-- $\Delta_0$ formula expressing `e = pair ∅ (pair ∅ ∅)`. -/
def isLSeqZeroEntryF {n : ℕ} (e : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair e (isEmptyF (liftT (lastVar n)) ⊓
    bdExPair (lastVar (n + 1)) (isEmptyF (liftT (lastVar (n + 2))) ⊓ isEmptyF (lastVar (n + 3))))

lemma isDelta0_isLSeqZeroEntryF {n : ℕ} (e : Language.set.Term (α ⊕ Fin n)) :
    (isLSeqZeroEntryF e).IsDelta0 :=
  isDelta0_bdExPair _ ((isDelta0_isEmptyF _).inf
    (isDelta0_bdExPair _ ((isDelta0_isEmptyF _).inf (isDelta0_isEmptyF _))))

lemma realize_isLSeqZeroEntryF_zfSet {n : ℕ} (e : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isLSeqZeroEntryF e).Realize v xs ↔ e.realize (Sum.elim v xs) = pair ∅ (pair ∅ ∅) := by
  simp only [isLSeqZeroEntryF, realize_bdExPair_zfSet, realize_inf, realize_isEmptyF_zfSet,
    realize_liftT, realize_lastVar]
  constructor
  · rintro ⟨t, p2, he, ht, W, aux, hp2, hW, haux⟩
    rw [he, ht, hp2, hW, haux]
  · intro he
    exact ⟨∅, pair ∅ ∅, he, rfl, ∅, ∅, rfl, rfl, rfl⟩

/-- $\Delta_0$ helper unpacking `eCurr = pair t' (pair Wt' aux)` and checking `isNextStageF`. -/
def isEntryNextF {n : ℕ} (a w t Wt eCurr : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair eCurr (bdExPair (lastVar (n + 1)) (
    isNextStageF (liftT4 a) (liftT4 w) (liftT4 t) (liftT4 Wt)
      (liftT3 (lastVar n)) (liftT (lastVar (n + 2))) (lastVar (n + 3))))

lemma isDelta0_isEntryNextF {n : ℕ} (a w t Wt eCurr : Language.set.Term (α ⊕ Fin n)) :
    (isEntryNextF a w t Wt eCurr).IsDelta0 :=
  isDelta0_bdExPair _ (isDelta0_bdExPair _ (isDelta0_isNextStageF _ _ _ _ _ _ _))

lemma realize_isEntryNextF_zfSet {n : ℕ} (a w t Wt eCurr : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isEntryNextF a w t Wt eCurr).Realize v xs ↔
      eCurr.realize (Sum.elim v xs) =
        pair (relDefinablePowerset ((a.realize (Sum.elim v xs) : ZFSet.{u}) : ZFClass.{u})
            (t.realize (Sum.elim v xs)))
          (pair (nextWellOrder (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
              (Wt.realize (Sum.elim v xs)))
            (stageAux (a.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs))
              (Wt.realize (Sum.elim v xs)))) := by
  simp only [isEntryNextF, realize_bdExPair_zfSet, realize_lastVar]
  set av := a.realize (Sum.elim v xs)
  set tv := t.realize (Sum.elim v xs)
  set Wtv := Wt.realize (Sum.elim v xs)
  set ev := eCurr.realize (Sum.elim v xs)
  constructor
  · rintro ⟨t', p2, he, Wt', aux, hp2, hnext⟩
    rw [realize_isNextStageF_zfSet _ _ _ _ _ _ _ v _ (by simp only [realize_liftT, hw])] at hnext
    simp only [realize_liftT, realize_lastVar] at hnext
    obtain ⟨ht', hWt', haux⟩ := hnext
    rw [he, hp2, ht', hWt', haux]
  · intro he
    refine ⟨relDefinablePowerset (av : ZFClass.{u}) tv,
      pair (nextWellOrder av tv Wtv) (stageAux av tv Wtv), he,
      nextWellOrder av tv Wtv, stageAux av tv Wtv, rfl, ?_⟩
    rw [realize_isNextStageF_zfSet _ _ _ _ _ _ _ v _ (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
    exact ⟨rfl, rfl, rfl⟩

/-- $\Delta_0$ formula checking that `eCurr` is the successor stage entry of `ePrev`. -/
def isLSeqSuccEntryF {n : ℕ} (a w ePrev eCurr : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair ePrev (bdExPair (lastVar (n + 1)) (
    isEntryNextF (liftT4 a) (liftT4 w) (liftT3 (lastVar n)) (liftT (lastVar (n + 2)))
      (liftT4 eCurr)))

lemma isDelta0_isLSeqSuccEntryF {n : ℕ} (a w ePrev eCurr : Language.set.Term (α ⊕ Fin n)) :
    (isLSeqSuccEntryF a w ePrev eCurr).IsDelta0 :=
  isDelta0_bdExPair _ (isDelta0_bdExPair _ (isDelta0_isEntryNextF _ _ _ _ _))

lemma realize_isLSeqSuccEntryF_zfSet {n : ℕ} (a w ePrev eCurr : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isLSeqSuccEntryF a w ePrev eCurr).Realize v xs ↔
      ∃ t Wt aux0 : ZFSet.{u},
        ePrev.realize (Sum.elim v xs) = pair t (pair Wt aux0) ∧
        eCurr.realize (Sum.elim v xs) =
          pair (relDefinablePowerset ((a.realize (Sum.elim v xs) : ZFSet.{u}) : ZFClass.{u}) t)
            (pair (nextWellOrder (a.realize (Sum.elim v xs)) t Wt)
              (stageAux (a.realize (Sum.elim v xs)) t Wt)) := by
  simp only [isLSeqSuccEntryF, realize_bdExPair_zfSet, realize_lastVar]
  constructor
  · rintro ⟨t, p2, hp, Wt, aux0, hp2, hnext⟩
    rw [realize_isEntryNextF_zfSet _ _ _ _ _ v _ (by simp only [realize_liftT, hw])] at hnext
    simp only [realize_liftT, realize_lastVar] at hnext
    exact ⟨t, Wt, aux0, hp.trans (by rw [hp2]), hnext⟩
  · rintro ⟨t, Wt, aux0, hp, hnext⟩
    refine ⟨t, pair Wt aux0, hp, Wt, aux0, rfl, ?_⟩
    rw [realize_isEntryNextF_zfSet _ _ _ _ _ v _ (by simp only [realize_liftT, hw])]
    simp only [realize_liftT, realize_lastVar]
    exact hnext

/-- $\Delta_0$ formula expressing that `u` is the union of the first components of `F(δ)` for
`δ ∈ γ`. -/
def isFstUnionF {n : ℕ} (F γ u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll u (bdEx (liftT γ) (bdExApp (liftT2 F) (lastVar (n + 1)) (
    bdExPair (lastVar (n + 2)) ((liftT4 (lastVar n)).bdMem (liftT (lastVar (n + 3))))))) ⊓
  bdAll γ (bdAllApp (liftT F) (lastVar n) (
    bdAllPair (lastVar (n + 1)) (isSubsetF (liftT (lastVar (n + 2))) (liftT4 u))))

lemma isDelta0_isFstUnionF {n : ℕ} (F γ u : Language.set.Term (α ⊕ Fin n)) :
    (isFstUnionF F γ u).IsDelta0 :=
  (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExApp _ _
    (isDelta0_bdExPair _ (IsDelta0.mem _ _))))).inf
  (IsDelta0.bdAll _ (isDelta0_bdAllApp _ _ (isDelta0_bdAllPair _ (isDelta0_isSubsetF _ _))))

lemma realize_isFstUnionF_zfSet {n : ℕ} (F γ u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isFstUnionF F γ u).Realize v xs ↔
      ∀ z : ZFSet.{u}, z ∈ u.realize (Sum.elim v xs) ↔
        ∃ δ ∈ γ.realize (Sum.elim v xs), ∃ e t p2 : ZFSet.{u},
          pair δ e ∈ F.realize (Sum.elim v xs) ∧ e = pair t p2 ∧ z ∈ t := by
  simp only [isFstUnionF, realize_inf, realize_bdAll, realize_bdEx, realize_bdExApp_zfSet,
    realize_bdAllApp_zfSet, realize_bdExPair_zfSet, realize_bdAllPair_zfSet,
    realize_isSubsetF_zfSet, Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨h1, h2⟩ z
    constructor
    · intro hz
      obtain ⟨δ, hδ, e, hδe, t, p2, he, hzt⟩ := h1 z hz
      exact ⟨δ, hδ, e, t, p2, hδe, he, hzt⟩
    · rintro ⟨δ, hδ, e, t, p2, hδe, he, hzt⟩
      exact h2 δ hδ e hδe t p2 he hzt
  · intro h
    refine ⟨fun z hz ↦ ?_,
      fun δ hδ e hδe t p2 he z hzt ↦ (h z).mpr ⟨δ, hδ, e, t, p2, hδe, he, hzt⟩⟩
    obtain ⟨δ, hδ, e, t, p2, hδe, he, hzt⟩ := (h z).mp hz
    exact ⟨δ, hδ, e, hδe, t, p2, he, hzt⟩

/-- $\Delta_0$ formula expressing that `u` is the union of the second-then-first components of
`F(δ)` for `δ ∈ γ`. -/
def isSndFstUnionF {n : ℕ} (F γ u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdAll u (bdEx (liftT γ) (bdExApp (liftT2 F) (lastVar (n + 1)) (
    bdExPair (lastVar (n + 2)) (bdExPair (lastVar (n + 4)) (
      (liftT2 (liftT4 (lastVar n))).bdMem (liftT (lastVar (n + 5)))))))) ⊓
  bdAll γ (bdAllApp (liftT F) (lastVar n) (
    bdAllPair (lastVar (n + 1)) (bdAllPair (lastVar (n + 3)) (
      isSubsetF (liftT (lastVar (n + 4))) (liftT2 (liftT4 u))))))

lemma isDelta0_isSndFstUnionF {n : ℕ} (F γ u : Language.set.Term (α ⊕ Fin n)) :
    (isSndFstUnionF F γ u).IsDelta0 :=
  (IsDelta0.bdAll _ (IsDelta0.bdEx _ (isDelta0_bdExApp _ _
    (isDelta0_bdExPair _ (isDelta0_bdExPair _ (IsDelta0.mem _ _)))))).inf
  (IsDelta0.bdAll _ (isDelta0_bdAllApp _ _
    (isDelta0_bdAllPair _ (isDelta0_bdAllPair _ (isDelta0_isSubsetF _ _)))))

lemma realize_isSndFstUnionF_zfSet {n : ℕ} (F γ u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isSndFstUnionF F γ u).Realize v xs ↔
      ∀ z : ZFSet.{u}, z ∈ u.realize (Sum.elim v xs) ↔
        ∃ δ ∈ γ.realize (Sum.elim v xs), ∃ e t p2 W aux : ZFSet.{u},
          pair δ e ∈ F.realize (Sum.elim v xs) ∧ e = pair t p2 ∧ p2 = pair W aux ∧ z ∈ W := by
  simp only [isSndFstUnionF, realize_inf, realize_bdAll, realize_bdEx, realize_bdExApp_zfSet,
    realize_bdAllApp_zfSet, realize_bdExPair_zfSet, realize_bdAllPair_zfSet,
    realize_isSubsetF_zfSet, Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨h1, h2⟩ z
    constructor
    · intro hz
      obtain ⟨δ, hδ, e, hδe, t, p2, he, W, aux, hp2, hzW⟩ := h1 z hz
      exact ⟨δ, hδ, e, t, p2, W, aux, hδe, he, hp2, hzW⟩
    · rintro ⟨δ, hδ, e, t, p2, W, aux, hδe, he, hp2, hzW⟩
      exact h2 δ hδ e hδe t p2 he W aux hp2 hzW
  · intro h
    refine ⟨fun z hz ↦ ?_, fun δ hδ e hδe t p2 he W aux hp2 z hzW ↦
      (h z).mpr ⟨δ, hδ, e, t, p2, W, aux, hδe, he, hp2, hzW⟩⟩
    obtain ⟨δ, hδ, e, t, p2, W, aux, hδe, he, hp2, hzW⟩ := (h z).mp hz
    exact ⟨δ, hδ, e, hδe, t, p2, he, W, aux, hp2, hzW⟩

/-- $\Delta_0$ formula checking that `e` is the limit stage entry at `γ` relative to `F`. -/
def isLSeqLimEntryF {n : ℕ} (F γ e : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdExPair e (bdExPair (lastVar (n + 1)) (
    isFstUnionF (liftT4 F) (liftT4 γ) (liftT3 (lastVar n)) ⊓
    isSndFstUnionF (liftT4 F) (liftT4 γ) (liftT (lastVar (n + 2))) ⊓
    isEmptyF (lastVar (n + 3))))

lemma isDelta0_isLSeqLimEntryF {n : ℕ} (F γ e : Language.set.Term (α ⊕ Fin n)) :
    (isLSeqLimEntryF F γ e).IsDelta0 :=
  isDelta0_bdExPair _ (isDelta0_bdExPair _
    (((isDelta0_isFstUnionF _ _ _).inf (isDelta0_isSndFstUnionF _ _ _)).inf
      (isDelta0_isEmptyF _)))

lemma realize_isLSeqLimEntryF_zfSet {n : ℕ} (F γ e : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (isLSeqLimEntryF F γ e).Realize v xs ↔
      ∃ t W : ZFSet.{u}, e.realize (Sum.elim v xs) = pair t (pair W ∅) ∧
        (∀ z, z ∈ t ↔ ∃ δ ∈ γ.realize (Sum.elim v xs), ∃ eδ tδ p2,
          pair δ eδ ∈ F.realize (Sum.elim v xs) ∧ eδ = pair tδ p2 ∧ z ∈ tδ) ∧
        (∀ z, z ∈ W ↔ ∃ δ ∈ γ.realize (Sum.elim v xs), ∃ eδ tδ p2 Wδ aux,
          pair δ eδ ∈ F.realize (Sum.elim v xs) ∧ eδ = pair tδ p2 ∧ p2 = pair Wδ aux ∧
            z ∈ Wδ) := by
  simp only [isLSeqLimEntryF, realize_bdExPair_zfSet, realize_inf, realize_isFstUnionF_zfSet,
    realize_isSndFstUnionF_zfSet, realize_isEmptyF_zfSet, realize_lastVar, realize_liftT]
  constructor
  · rintro ⟨t, p2, he, W, aux, hp2, ⟨ht, hW⟩, haux⟩
    exact ⟨t, W, he.trans (by rw [hp2, haux]), ht, hW⟩
  · rintro ⟨t, W, he, ht, hW⟩
    exact ⟨t, pair W ∅, he, W, ∅, rfl, ⟨ht, hW⟩, rfl⟩

/-- 100% $\Delta_0$ formula characterizing `β = o.toZFSet ∧ F = LSeq a o` (when `w = ZFSet.omega`).
-/
def isLSeqF {n : ℕ} (F β a w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  isOrdF β ⊓ isFnF F β ⊓
  bdAll β (bdAllApp (liftT F) (lastVar n) (
    ((isEmptyF (liftT (lastVar n))).imp (isLSeqZeroEntryF (lastVar (n + 1)))) ⊓
    (bdAll (liftT (lastVar n)) (
      (isSuccF (lastVar (n + 2)) (liftT2 (lastVar n))).imp
        (bdAllApp (liftT3 F) (lastVar (n + 2))
          (isLSeqSuccEntryF (liftT4 a) (liftT4 w) (lastVar (n + 3))
            (liftT2 (lastVar (n + 1))))))) ⊓
    (((isZeroOrSuccF (liftT (lastVar n))).not).imp
      (isLSeqLimEntryF (liftT2 F) (liftT (lastVar n)) (lastVar (n + 1))))))

lemma isDelta0_isLSeqF {n : ℕ} (F β a w : Language.set.Term (α ⊕ Fin n)) :
    (isLSeqF F β a w).IsDelta0 :=
  ((isDelta0_isOrdF β).inf (isDelta0_isFnF F β)).inf
    (IsDelta0.bdAll _ (isDelta0_bdAllApp _ _
      ((((isDelta0_isEmptyF _).imp (isDelta0_isLSeqZeroEntryF _)).inf
        (IsDelta0.bdAll _ ((isDelta0_isSuccF _ _).imp
          (isDelta0_bdAllApp _ _ (isDelta0_isLSeqSuccEntryF _ _ _ _))))).inf
        ((isDelta0_isZeroOrSuccF _).not.imp (isDelta0_isLSeqLimEntryF _ _ _)))))

/-- Semantic characterization of `isLSeqF` in `ZFSet.{u}`: when `w` realizes `ZFSet.omega`,
`isLSeqF F β a w` holds iff `β` is a von Neumann ordinal `o.toZFSet` and `F = LSeq a o`. -/
lemma realize_isLSeqF_zfSet {n : ℕ} (F β a w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hw : w.realize (Sum.elim v xs) = ZFSet.omega) :
    (isLSeqF F β a w).Realize v xs ↔
      ∃ o : Ordinal.{u}, β.realize (Sum.elim v xs) = o.toZFSet ∧
        F.realize (Sum.elim v xs) = LSeq (a.realize (Sum.elim v xs)) o := by
  simp only [isLSeqF, realize_inf, realize_isOrdF_zfSet, realize_isFnF_zfSet, realize_bdAll,
    realize_bdAllApp_zfSet, realize_imp, realize_isEmptyF_zfSet, realize_isLSeqZeroEntryF_zfSet,
    realize_isSuccF_zfSet, realize_not, realize_isZeroOrSuccF_zfSet, realize_isLSeqLimEntryF_zfSet,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_lastVar, realize_liftT]
  set Fv := F.realize (Sum.elim v xs)
  set βv := β.realize (Sum.elim v xs)
  set av := a.realize (Sum.elim v xs)
  constructor
  · rintro ⟨⟨hord, hfn⟩, hstep⟩
    let o := βv.rank
    have hβo : βv = o.toZFSet := hord.toZFSet_rank_eq.symm
    have hagree : ∀ γ < o, pair γ.toZFSet (stageEntry av γ) ∈ Fv := by
      intro γ
      induction γ using Ordinal.limitRecOn with
      | zero =>
        intro h0
        have h0mem : (0 : Ordinal.{u}).toZFSet ∈ βv :=
          hβo ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h0
        obtain ⟨e, heF⟩ := hfn.2.1 _ h0mem
        have he0 : e = pair ∅ (pair ∅ ∅) := (hstep _ h0mem e heF).1.1 Ordinal.toZFSet_zero
        rwa [stageEntry_zero, ← he0]
      | add_one δ ih =>
        intro hlt
        have hδlt : δ < o := (lt_add_one δ).trans hlt
        have hδF : pair δ.toZFSet (stageEntry av δ) ∈ Fv := ih hδlt
        have hmem : (δ + 1).toZFSet ∈ βv := hβo ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
        obtain ⟨e, heF⟩ := hfn.2.1 _ hmem
        have hsucc := (hstep _ hmem e heF).1.2 δ.toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one δ))
          (Ordinal.toZFSet_add_one δ) (stageEntry av δ) hδF
        rw [realize_isLSeqSuccEntryF_zfSet _ _ _ _ v _ (by simp only [realize_liftT, hw])] at hsucc
        simp only [realize_liftT, realize_lastVar] at hsucc
        obtain ⟨t0, W0, aux0, hprev, heEq⟩ := hsucc
        obtain ⟨aux', hprev'⟩ := stageEntry_eq_pair av δ
        have hpeq := pair_inj.mp (hprev.symm.trans hprev')
        obtain ⟨rfl, h2eq⟩ := hpeq
        obtain ⟨rfl, rfl⟩ := pair_inj.mp h2eq
        have heS : e = stageEntry av (δ + 1) := by
          rw [heEq, stageEntry_add_one, relConstructibleStage_add_one, relStageOrder_add_one]
        rwa [← heS]
      | limit μ hμ ih =>
        intro hlt
        have hmem : μ.toZFSet ∈ βv := hβo ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
        obtain ⟨e, heF⟩ := hfn.2.1 _ hmem
        have hnotzs : ¬ (μ.toZFSet = ∅ ∨ ∃ w ∈ μ.toZFSet, μ.toZFSet = insert w w) := by
          rintro (h0 | ⟨w, hw, hsucc⟩)
          · exact hμ.ne_bot (Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm))
          · obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
            have hEq : μ = δ + 1 :=
              Ordinal.toZFSet_injective (hsucc.trans (Ordinal.toZFSet_add_one δ).symm)
            exact (hμ.succ_lt hδ).ne (by simpa [Order.succ_eq_add_one] using hEq.symm)
        obtain ⟨t, W, heEq, ht, hW⟩ := (hstep _ hmem e heF).2 hnotzs
        have htEq : t = relConstructibleStage (av : ZFClass.{u}) μ := by
          rw [relConstructibleStage_of_isSuccLimit _ hμ]
          ext z
          rw [ht, mem_iUnion]
          constructor
          · rintro ⟨d, hd, eδ, tδ, p2, hdF, heδ, hzt⟩
            obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
            have hδF : pair δ.toZFSet (stageEntry av δ) ∈ Fv := ih δ hδ (hδ.trans hlt)
            have hδβ : δ.toZFSet ∈ βv :=
              hβo ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδ.trans hlt)
            have heEq' : eδ = stageEntry av δ := hfn.2.2 _ hδβ _ _ hdF hδF
            obtain ⟨auxδ, hst⟩ := stageEntry_eq_pair av δ
            obtain ⟨rfl, _⟩ := pair_inj.mp (heδ.symm.trans (heEq'.trans hst))
            exact ⟨⟨δ, hδ⟩, hzt⟩
          · rintro ⟨⟨δ, hδ⟩, hzt⟩
            obtain ⟨auxδ, hst⟩ := stageEntry_eq_pair av δ
            exact ⟨δ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ, stageEntry av δ,
              relConstructibleStage (av : ZFClass.{u}) δ, pair (relStageOrder av δ) auxδ,
              ih δ hδ (hδ.trans hlt), hst, hzt⟩
        have hWEq : W = relStageOrder av μ := by
          rw [relStageOrder_of_isSuccLimit av hμ]
          ext z
          rw [hW, mem_iUnion]
          constructor
          · rintro ⟨d, hd, eδ, tδ, p2, Wδ, auxδ, hdF, heδ, hp2, hzW⟩
            obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
            have hδF : pair δ.toZFSet (stageEntry av δ) ∈ Fv := ih δ hδ (hδ.trans hlt)
            have hδβ : δ.toZFSet ∈ βv :=
              hβo ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδ.trans hlt)
            have heEq' : eδ = stageEntry av δ := hfn.2.2 _ hδβ _ _ hdF hδF
            obtain ⟨aux', hst⟩ := stageEntry_eq_pair av δ
            obtain ⟨_, hp2'⟩ := pair_inj.mp (heδ.symm.trans (heEq'.trans hst))
            obtain ⟨rfl, _⟩ := pair_inj.mp (hp2.symm.trans hp2')
            exact ⟨⟨δ, hδ⟩, hzW⟩
          · rintro ⟨⟨δ, hδ⟩, hzW⟩
            obtain ⟨auxδ, hst⟩ := stageEntry_eq_pair av δ
            exact ⟨δ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ, stageEntry av δ,
              relConstructibleStage (av : ZFClass.{u}) δ, pair (relStageOrder av δ) auxδ,
              relStageOrder av δ, auxδ, ih δ hδ (hδ.trans hlt), hst, rfl, hzW⟩
        have heS : e = stageEntry av μ := by
          rw [heEq, htEq, hWEq, stageEntry_of_isSuccLimit av hμ]
        rwa [← heS]
    refine ⟨o, hβo, ZFSet.ext fun p ↦ ?_⟩
    rw [mem_LSeq_iff]
    constructor
    · intro hp
      obtain ⟨x, hx, y, rfl⟩ := hfn.1 p hp
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hβo ▸ hx)
      have hy : y = stageEntry av γ := hfn.2.2 _ hx _ _ hp (hagree γ hγ)
      exact ⟨γ, hγ, by rw [hy]⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact hagree γ hγ
  · rintro ⟨o, hβo, hFL⟩
    refine ⟨⟨hβo ▸ isOrdinal_toZFSet o, hβo ▸ hFL ▸ isFn_LSeq av o⟩, ?_⟩
    intro x hx e heF
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hβo ▸ hx)
    have heEq : e = stageEntry av γ := (pair_toZFSet_mem_LSeq_iff.mp (hFL ▸ heF)).2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h0
      have hγ0 : γ = 0 := Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm)
      rw [heEq, hγ0, stageEntry_zero]
    · intro d hd hsucc eδ hdF
      obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
      have hγs : γ = δ + 1 :=
        Ordinal.toZFSet_injective (hsucc.trans (Ordinal.toZFSet_add_one δ).symm)
      have heδ : eδ = stageEntry av δ := (pair_toZFSet_mem_LSeq_iff.mp (hFL ▸ hdF)).2
      rw [realize_isLSeqSuccEntryF_zfSet _ _ _ _ v _ (by simp only [realize_liftT, hw])]
      simp only [realize_liftT, realize_lastVar]
      obtain ⟨auxδ, hst⟩ := stageEntry_eq_pair av δ
      refine ⟨relConstructibleStage (av : ZFClass.{u}) δ, relStageOrder av δ, auxδ,
        heδ.trans hst, ?_⟩
      rw [heEq, hγs, stageEntry_add_one, relConstructibleStage_add_one, relStageOrder_add_one]
    · intro hnotzs
      have hlim : IsSuccLimit γ := by
        rw [Order.isSuccLimit_iff]
        refine ⟨fun hbot ↦ ?_, ?_⟩
        · have hγ0 : γ = 0 := le_antisymm (hbot (bot_le : (0 : Ordinal.{u}) ≤ γ)) bot_le
          exact hnotzs (Or.inl (by rw [hγ0, Ordinal.toZFSet_zero]))
        · rw [Order.isSuccPrelimit_iff_succ_lt]
          intro δ hδ
          refine lt_of_le_of_ne (Order.succ_le_of_lt hδ) fun hEq ↦ hnotzs (Or.inr ?_)
          refine ⟨δ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ, ?_⟩
          rw [← hEq, Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
      refine ⟨relConstructibleStage (av : ZFClass.{u}) γ, relStageOrder av γ,
        heEq.trans (stageEntry_of_isSuccLimit av hlim), ?_, ?_⟩
      · intro z
        rw [relConstructibleStage_of_isSuccLimit _ hlim, mem_iUnion]
        constructor
        · rintro ⟨⟨δ, hδ⟩, hz⟩
          obtain ⟨auxδ, hst⟩ := stageEntry_eq_pair av δ
          exact ⟨δ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ, stageEntry av δ,
            relConstructibleStage (av : ZFClass.{u}) δ, pair (relStageOrder av δ) auxδ,
            hFL ▸ pair_toZFSet_mem_LSeq_iff.mpr ⟨hδ.trans hγ, rfl⟩, hst, hz⟩
        · rintro ⟨d, hd, eδ, tδ, p2, hdF, heδ, hz⟩
          obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
          have heδ' := (pair_toZFSet_mem_LSeq_iff.mp (hFL ▸ hdF)).2
          obtain ⟨auxδ, hst⟩ := stageEntry_eq_pair av δ
          obtain ⟨rfl, _⟩ := pair_inj.mp (heδ.symm.trans (heδ'.trans hst))
          exact ⟨⟨δ, hδ⟩, hz⟩
      · intro z
        rw [relStageOrder_of_isSuccLimit av hlim, mem_iUnion]
        constructor
        · rintro ⟨⟨δ, hδ⟩, hz⟩
          obtain ⟨auxδ, hst⟩ := stageEntry_eq_pair av δ
          exact ⟨δ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ, stageEntry av δ,
            relConstructibleStage (av : ZFClass.{u}) δ, pair (relStageOrder av δ) auxδ,
            relStageOrder av δ, auxδ,
            hFL ▸ pair_toZFSet_mem_LSeq_iff.mpr ⟨hδ.trans hγ, rfl⟩, hst, rfl, hz⟩
        · rintro ⟨d, hd, eδ, tδ, p2, Wδ, auxδ, hdF, heδ, hp2, hz⟩
          obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
          have heδ' := (pair_toZFSet_mem_LSeq_iff.mp (hFL ▸ hdF)).2
          obtain ⟨aux', hst⟩ := stageEntry_eq_pair av δ
          obtain ⟨_, hp2'⟩ := pair_inj.mp (heδ.symm.trans (heδ'.trans hst))
          obtain ⟨rfl, _⟩ := pair_inj.mp (hp2.symm.trans hp2')
          exact ⟨⟨δ, hδ⟩, hz⟩

/-- Every inner model containing `a` contains `L_β[a]`, `relStageOrder a β`, `stageEntry a β`,
and `LSeq a β` for all ordinals `β`. -/
theorem stage_and_LSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a : ZFSet.{u}} (ha : a ∈ M) (β : Ordinal.{u}) :
    relConstructibleStage (a : ZFClass.{u}) β ∈ M ∧
    relStageOrder a β ∈ M ∧
    stageEntry a β ∈ M ∧
    LSeq a β ∈ M := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    have h0 := hM.isRudimentaryClosed.empty_mem
    have hp := hM.isRudimentaryClosed.pair_mem h0 (hM.isRudimentaryClosed.pair_mem h0 h0)
    exact ⟨by simpa using h0, by simpa using h0, by simpa using hp, by simpa using h0⟩
  | add_one γ ih =>
    obtain ⟨hLγ, hWγ, hEγ, hFγ⟩ := ih
    have hL' : relConstructibleStage (a : ZFClass.{u}) (γ + 1) ∈ M := by
      rw [relConstructibleStage_add_one]
      exact relDefinablePowerset_mem_of_isInnerModel hM ha hLγ
    have hW' : relStageOrder a (γ + 1) ∈ M := by
      rw [relStageOrder_add_one]
      exact nextWellOrder_mem_of_isInnerModel hM ha hLγ hWγ
    have haux : stageAux a (relConstructibleStage (a : ZFClass.{u}) γ) (relStageOrder a γ) ∈ M :=
      stageAux_mem_of_isInnerModel hM ha hLγ hWγ
    have hE' : stageEntry a (γ + 1) ∈ M := by
      rw [stageEntry_add_one]
      exact hM.isRudimentaryClosed.pair_mem hL' (hM.isRudimentaryClosed.pair_mem hW' haux)
    have hF' : LSeq a (γ + 1) ∈ M := by
      rw [LSeq_add_one]
      exact hM.isRudimentaryClosed.insert_mem
        (hM.isRudimentaryClosed.pair_mem (hM.toZFSet_mem γ) hEγ) hFγ
    exact ⟨hL', hW', hE', hF'⟩
  | limit o ho ih =>
    have hFsub : (LSeq a o : ZFClass.{u}) ⊆ M := by
      intro p hp
      obtain ⟨γ, hγ, rfl⟩ := mem_LSeq_iff.mp hp
      exact hM.isRudimentaryClosed.pair_mem (hM.toZFSet_mem γ) (ih γ hγ).2.2.1
    let aM : M := ⟨a, ha⟩
    let wM : M := ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
    let oM : M := ⟨o.toZFSet, hM.toZFSet_mem o⟩
    let bodyF : Language.set.BoundedFormula M 3 :=
      (liftT (lastVar 1)).bdMem (Term.var (Sum.inl oM)) ⊓
      isLSeqF (lastVar 2) (liftT (lastVar 1)) (Term.var (Sum.inl aM)) (Term.var (Sum.inl wM)) ⊓
      (liftT2 (lastVar 0)).bdMem (lastVar 2)
    have hbodyΔ0 : bodyF.IsDelta0 :=
      ((IsDelta0.mem _ _).inf (isDelta0_isLSeqF _ _ _ _)).inf (IsDelta0.mem _ _)
    have hFo : LSeq a o ∈ M := by
      refine hM.mem_of_formula hFsub bodyF.ex.ex fun p ↦ ?_
      simp only [realize_ex]
      constructor
      · rintro ⟨d, F, hbody⟩
        have hV := (hbodyΔ0.realize_subtype_iff hM.isTransitiveClass id
          (Fin.snoc (Fin.snoc ![p] d) F)).mpr hbody
        rw [Function.comp_id, ZFClass.comp_snoc, ZFClass.comp_snoc, ZFClass.comp_finOne] at hV
        have hlv0 : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![p.1]) = p.1 := rfl
        simp only [bodyF, realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb,
          Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl,
          realize_liftT, realize_lastVar, hlv0] at hV
        obtain ⟨⟨hd, hseq⟩, hpF⟩ := hV
        rw [realize_isLSeqF_zfSet _ _ _ _ Subtype.val _ rfl] at hseq
        simp only [realize_liftT, realize_lastVar, Term.realize_var, Sum.elim_inl] at hseq
        obtain ⟨δ, hdEq, hFEq⟩ := hseq
        have hδlt : δ < o := Ordinal.toZFSet_mem_toZFSet_iff.mp (hdEq ▸ hd)
        exact LSeq_subset_of_le a hδlt.le (hFEq ▸ hpF)
      · intro hp
        obtain ⟨γ, hγ, hpEq⟩ := mem_LSeq_iff.mp hp
        have hγ1 : γ + 1 < o := ho.succ_lt hγ
        refine ⟨⟨(γ + 1).toZFSet, hM.toZFSet_mem (γ + 1)⟩,
          ⟨LSeq a (γ + 1), (ih (γ + 1) hγ1).2.2.2⟩, ?_⟩
        refine (hbodyΔ0.realize_subtype_iff hM.isTransitiveClass id _).mp ?_
        rw [Function.comp_id, ZFClass.comp_snoc, ZFClass.comp_snoc, ZFClass.comp_finOne]
        have hlv0 : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![p.1]) = p.1 := rfl
        simp only [bodyF, realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb,
          Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl,
          realize_liftT, realize_lastVar, hlv0]
        refine ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ1, ?_⟩,
          mem_LSeq_iff.mpr ⟨γ, lt_add_one γ, hpEq⟩⟩
        rw [realize_isLSeqF_zfSet _ _ _ _ Subtype.val _ rfl]
        simp only [realize_liftT, realize_lastVar, Term.realize_var, Sum.elim_inl]
        exact ⟨γ + 1, rfl, rfl⟩
    let FM : M := ⟨LSeq a o, hFo⟩
    have hLsub : (relConstructibleStage (a : ZFClass.{u}) o : ZFClass.{u}) ⊆ M := by
      intro z hz
      rw [relConstructibleStage_of_isSuccLimit _ ho] at hz
      obtain ⟨⟨γ, hγ⟩, hzγ⟩ := mem_iUnion.mp hz
      exact hM.isTransitiveClass.mem_of_mem (ih γ hγ).1 hzγ
    let φL : Language.set.BoundedFormula M 1 :=
      bdEx (Term.var (Sum.inl oM)) (bdExApp (Term.var (Sum.inl FM)) (lastVar 1) (
        bdExPair (lastVar 2) ((liftT4 (lastVar 0)).bdMem (liftT (lastVar 3)))))
    have hLo : relConstructibleStage (a : ZFClass.{u}) o ∈ M := by
      refine hM.mem_of_delta0 hLsub φL
        (IsDelta0.bdEx _ (isDelta0_bdExApp _ _ (isDelta0_bdExPair _ (IsDelta0.mem _ _))))
        fun z ↦ ?_
      have hlv0 : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![z]) = z := rfl
      simp only [φL, realize_bdEx, realize_bdExApp_zfSet, realize_bdExPair_zfSet,
        Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Term.realize_var, Sum.elim_inl, realize_liftT, realize_lastVar, hlv0]
      rw [relConstructibleStage_of_isSuccLimit _ ho, mem_iUnion]
      constructor
      · rintro ⟨d, hd, e, hdF, t, p2, he, hzt⟩
        obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
        have he' := (pair_toZFSet_mem_LSeq_iff.mp hdF).2
        obtain ⟨auxγ, hst⟩ := stageEntry_eq_pair a γ
        obtain ⟨rfl, _⟩ := pair_inj.mp (he.symm.trans (he'.trans hst))
        exact ⟨⟨γ, hγ⟩, hzt⟩
      · rintro ⟨⟨γ, hγ⟩, hzγ⟩
        obtain ⟨auxγ, hst⟩ := stageEntry_eq_pair a γ
        exact ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, stageEntry a γ,
          pair_toZFSet_mem_LSeq_iff.mpr ⟨hγ, rfl⟩,
          relConstructibleStage (a : ZFClass.{u}) γ, pair (relStageOrder a γ) auxγ, hst, hzγ⟩
    have hWsub : (relStageOrder a o : ZFClass.{u}) ⊆ M := by
      intro z hz
      rw [relStageOrder_of_isSuccLimit a ho] at hz
      obtain ⟨⟨γ, hγ⟩, hzγ⟩ := mem_iUnion.mp hz
      exact hM.isTransitiveClass.mem_of_mem (ih γ hγ).2.1 hzγ
    let φW : Language.set.BoundedFormula M 1 :=
      bdEx (Term.var (Sum.inl oM)) (bdExApp (Term.var (Sum.inl FM)) (lastVar 1) (
        bdExPair (lastVar 2) (bdExPair (lastVar 4)
          ((liftT2 (liftT4 (lastVar 0))).bdMem (liftT (lastVar 5))))))
    have hWo : relStageOrder a o ∈ M := by
      refine hM.mem_of_delta0 hWsub φW
        (IsDelta0.bdEx _ (isDelta0_bdExApp _ _
          (isDelta0_bdExPair _ (isDelta0_bdExPair _ (IsDelta0.mem _ _)))))
        fun z ↦ ?_
      have hlv0 : (lastVar (α := M) 0).realize (Sum.elim Subtype.val ![z]) = z := rfl
      simp only [φW, realize_bdEx, realize_bdExApp_zfSet, realize_bdExPair_zfSet,
        Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Term.realize_var, Sum.elim_inl, realize_liftT, realize_lastVar, hlv0]
      rw [relStageOrder_of_isSuccLimit a ho, mem_iUnion]
      constructor
      · rintro ⟨d, hd, e, hdF, t, p2, he, W, aux, hp2, hzW⟩
        obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
        have he' := (pair_toZFSet_mem_LSeq_iff.mp hdF).2
        obtain ⟨auxγ, hst⟩ := stageEntry_eq_pair a γ
        obtain ⟨_, hp2'⟩ := pair_inj.mp (he.symm.trans (he'.trans hst))
        obtain ⟨rfl, _⟩ := pair_inj.mp (hp2.symm.trans hp2')
        exact ⟨⟨γ, hγ⟩, hzW⟩
      · rintro ⟨⟨γ, hγ⟩, hzγ⟩
        obtain ⟨auxγ, hst⟩ := stageEntry_eq_pair a γ
        exact ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, stageEntry a γ,
          pair_toZFSet_mem_LSeq_iff.mpr ⟨hγ, rfl⟩,
          relConstructibleStage (a : ZFClass.{u}) γ, pair (relStageOrder a γ) auxγ, hst,
          relStageOrder a γ, auxγ, rfl, hzγ⟩
    have hEo : stageEntry a o ∈ M := by
      rw [stageEntry_of_isSuccLimit a ho]
      exact hM.isRudimentaryClosed.pair_mem hLo
        (hM.isRudimentaryClosed.pair_mem hWo hM.isRudimentaryClosed.empty_mem)
    exact ⟨hLo, hWo, hEo, hFo⟩

/-- Every inner model containing `a` contains the transfinite stage sequence `LSeq a β` for all
ordinals `β`. -/
theorem LSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a : ZFSet.{u}} (ha : a ∈ M) (β : Ordinal.{u}) : LSeq a β ∈ M :=
  (stage_and_LSeq_mem_of_isInnerModel hM ha β).2.2.2

/-- Every inner model containing `a` contains the stage well-ordering `relStageOrder a β` for all
ordinals `β`. -/
theorem relStageOrder_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a : ZFSet.{u}} (ha : a ∈ M) (β : Ordinal.{u}) : relStageOrder a β ∈ M :=
  (stage_and_LSeq_mem_of_isInnerModel hM ha β).2.1

end LSeqDelta0

/-! ### Section 3: Global well-order `relConstructibleLT` and $\mathcal{L}_{\in}$-definability -/

section GlobalWellOrder

variable {α : Type*}

/-- Global strict well-ordering on `relConstructibleClass (a : ZFClass)`. -/
def relConstructibleLT (a x y : ZFSet.{u}) : Prop :=
  ∃ γ : Ordinal.{u}, pair x y ∈ relStageOrder a γ

lemma relConstructibleLT_iff_mem_relStageOrder {a x y : ZFSet.{u}} {γ : Ordinal.{u}}
    (hx : x ∈ relConstructibleStage (a : ZFClass.{u}) γ)
    (hy : y ∈ relConstructibleStage (a : ZFClass.{u}) γ) :
    relConstructibleLT a x y ↔ pair x y ∈ relStageOrder a γ := by
  constructor
  · rintro ⟨δ, hδ⟩
    let μ := max γ δ
    have hμ : pair x y ∈ relStageOrder a μ := relStageOrder_subset_of_le a (le_max_right γ δ) hδ
    exact (relStageOrder_endExtend_of_le a (le_max_left γ δ) hx hy).mp hμ
  · intro h; exact ⟨γ, h⟩

lemma relConstructibleLT_irrefl (a x : ZFSet.{u}) : ¬ relConstructibleLT a x x := by
  rintro ⟨γ, hγ⟩
  obtain ⟨hx, _⟩ := pair_mem_prod.mp (relStageOrder_subset_prod a γ hγ)
  exact (isStrictWellOrderOn_relStageOrder a γ).2.1 x hx hγ

lemma relConstructibleLT_trans {a x y z : ZFSet.{u}}
    (hxy : relConstructibleLT a x y) (hyz : relConstructibleLT a y z) :
    relConstructibleLT a x z := by
  obtain ⟨γ1, h1⟩ := hxy
  obtain ⟨γ2, h2⟩ := hyz
  let γ := max γ1 γ2
  have h1' : pair x y ∈ relStageOrder a γ := relStageOrder_subset_of_le a (le_max_left γ1 γ2) h1
  have h2' : pair y z ∈ relStageOrder a γ := relStageOrder_subset_of_le a (le_max_right γ1 γ2) h2
  obtain ⟨hx, hy⟩ := pair_mem_prod.mp (relStageOrder_subset_prod a γ h1')
  obtain ⟨_, hz⟩ := pair_mem_prod.mp (relStageOrder_subset_prod a γ h2')
  exact ⟨γ, (isStrictWellOrderOn_relStageOrder a γ).2.2.1 x hx y hy z hz h1' h2'⟩

lemma relConstructibleLT_trichotomous {a x y : ZFSet.{u}}
    (hx : x ∈ relConstructibleClass (a : ZFClass.{u}))
    (hy : y ∈ relConstructibleClass (a : ZFClass.{u})) :
    x = y ∨ relConstructibleLT a x y ∨ relConstructibleLT a y x := by
  obtain ⟨γ1, hx1⟩ := mem_relConstructibleClass_iff.mp hx
  obtain ⟨γ2, hy2⟩ := mem_relConstructibleClass_iff.mp hy
  let γ := max γ1 γ2
  have hxγ : x ∈ relConstructibleStage (a : ZFClass.{u}) γ :=
    relConstructibleStage_subset_of_le _ (le_max_left γ1 γ2) hx1
  have hyγ : y ∈ relConstructibleStage (a : ZFClass.{u}) γ :=
    relConstructibleStage_subset_of_le _ (le_max_right γ1 γ2) hy2
  rcases (isStrictWellOrderOn_relStageOrder a γ).2.2.2.1 x hxγ y hyγ with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨γ, h1⟩)
  · exact Or.inr (Or.inr ⟨γ, h2⟩)

/-- The canonical global ordering `relConstructibleLT a` is well-founded on
`relConstructibleClass (a : ZFClass)`. -/
lemma wellFounded_relConstructibleLT (a : ZFSet.{u}) :
    WellFounded (fun x y : relConstructibleClass (a : ZFClass.{u}) ↦
      relConstructibleLT a x.1 y.1) := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hSne
  let P : Ordinal.{u} → Prop :=
    fun γ ↦ ∃ x ∈ S, x.1 ∈ relConstructibleStage (a : ZFClass.{u}) γ
  have hPne : ∃ γ, P γ := by
    obtain ⟨x, hxS⟩ := hSne
    obtain ⟨γ, hxγ⟩ := mem_relConstructibleClass_iff.mp x.2
    exact ⟨γ, x, hxS, hxγ⟩
  let γ0 := WellFounded.min Ordinal.lt_wf {γ | P γ} hPne
  have hγ0 : P γ0 := WellFounded.min_mem Ordinal.lt_wf {γ | P γ} hPne
  let S0 : Set {z // z ∈ relConstructibleStage (a : ZFClass.{u}) γ0} :=
    {z | ∃ hz : z.1 ∈ relConstructibleClass (a : ZFClass.{u}), ⟨z.1, hz⟩ ∈ S}
  have hS0ne : S0.Nonempty := by
    obtain ⟨x, hxS, hxγ0⟩ := hγ0
    exact ⟨⟨x.1, hxγ0⟩, x.2, hxS⟩
  let hW := isStrictWellOrderOn_relStageOrder a γ0
  let m0 := hW.2.2.2.2.min S0 hS0ne
  have hm0S0 : m0 ∈ S0 := hW.2.2.2.2.min_mem S0 hS0ne
  obtain ⟨hm0L, hm0S⟩ := hm0S0
  refine ⟨⟨m0.1, hm0L⟩, hm0S, fun y hyS hlt ↦ ?_⟩
  by_cases hyγ0 : y.1 ∈ relConstructibleStage (a : ZFClass.{u}) γ0
  · exact WellFounded.not_lt_min hW.2.2.2.2 S0 (x := ⟨y.1, hyγ0⟩) ⟨y.2, hyS⟩
      ((relConstructibleLT_iff_mem_relStageOrder hyγ0 m0.2).mp hlt)
  · obtain ⟨δ, hyδ⟩ := mem_relConstructibleClass_iff.mp y.2
    have hγδ : γ0 < δ := by
      by_contra hnot
      exact hyγ0 (relConstructibleStage_subset_of_le _ (not_lt.mp hnot) hyδ)
    have hmlt : relConstructibleLT a m0.1 y.1 :=
      ⟨δ, relStageOrder_lt_of_mem_not_mem a hγδ m0.2 hyδ hyγ0⟩
    exact relConstructibleLT_irrefl a y.1 (relConstructibleLT_trans hlt hmlt)

/-- $\Delta_0$ check that `pair x y` lies in the stage order of some `γ ∈ β` recorded by `F`. -/
def inLSeqOrderF {n : ℕ} (F β x y : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx β (bdExApp (liftT F) (lastVar n) (
    bdExPair (lastVar (n + 1)) (bdExPair (lastVar (n + 3))
      (isPairMemF (liftT2 (liftT4 x)) (liftT2 (liftT4 y)) (liftT (lastVar (n + 4)))))))

lemma isDelta0_inLSeqOrderF {n : ℕ} (F β x y : Language.set.Term (α ⊕ Fin n)) :
    (inLSeqOrderF F β x y).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExApp _ _
    (isDelta0_bdExPair _ (isDelta0_bdExPair _ (isDelta0_isPairMemF _ _ _))))

lemma realize_inLSeqOrderF_LSeq {n : ℕ} (F β x y : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) (o : Ordinal.{u})
    (hβ : β.realize (Sum.elim v xs) = o.toZFSet)
    (hF : F.realize (Sum.elim v xs) = LSeq a o) :
    (inLSeqOrderF F β x y).Realize v xs ↔
      ∃ γ < o, pair (x.realize (Sum.elim v xs)) (y.realize (Sum.elim v xs)) ∈
        relStageOrder a γ := by
  simp only [inLSeqOrderF, realize_bdEx, realize_bdExApp_zfSet, realize_bdExPair_zfSet,
    realize_isPairMemF_zfSet, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hβ, hF]
  constructor
  · rintro ⟨d, hd, e, hdF, t, p2, he, W, aux, hp2, hmem⟩
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
    have he' := (pair_toZFSet_mem_LSeq_iff.mp hdF).2
    obtain ⟨aux', hst⟩ := stageEntry_eq_pair a γ
    obtain ⟨_, hp2'⟩ := pair_inj.mp (he.symm.trans (he'.trans hst))
    obtain ⟨rfl, _⟩ := pair_inj.mp (hp2.symm.trans hp2')
    exact ⟨γ, hγ, hmem⟩
  · rintro ⟨γ, hγ, hmem⟩
    obtain ⟨aux, hst⟩ := stageEntry_eq_pair a γ
    exact ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, stageEntry a γ,
      pair_toZFSet_mem_LSeq_iff.mpr ⟨hγ, rfl⟩,
      relConstructibleStage (a : ZFClass.{u}) γ, pair (relStageOrder a γ) aux, hst,
      relStageOrder a γ, aux, rfl, hmem⟩

/-- $\Delta_0$ check that `x` lies in the stage `L_γ[a]` of some `γ ∈ β` recorded by `F`. -/
def inLSeqStageF {n : ℕ} (F β x : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  bdEx β (bdExApp (liftT F) (lastVar n) (
    bdExPair (lastVar (n + 1)) ((liftT4 x).bdMem (liftT (lastVar (n + 2))))))

lemma isDelta0_inLSeqStageF {n : ℕ} (F β x : Language.set.Term (α ⊕ Fin n)) :
    (inLSeqStageF F β x).IsDelta0 :=
  IsDelta0.bdEx _ (isDelta0_bdExApp _ _ (isDelta0_bdExPair _ (IsDelta0.mem _ _)))

lemma realize_inLSeqStageF_LSeq {n : ℕ} (F β x : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) (o : Ordinal.{u})
    (hβ : β.realize (Sum.elim v xs) = o.toZFSet)
    (hF : F.realize (Sum.elim v xs) = LSeq a o) :
    (inLSeqStageF F β x).Realize v xs ↔
      ∃ γ < o, x.realize (Sum.elim v xs) ∈ relConstructibleStage (a : ZFClass.{u}) γ := by
  simp only [inLSeqStageF, realize_bdEx, realize_bdExApp_zfSet, realize_bdExPair_zfSet,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_lastVar, realize_liftT, hβ, hF]
  constructor
  · rintro ⟨d, hd, e, hdF, t, p2, he, hmem⟩
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hd
    have he' := (pair_toZFSet_mem_LSeq_iff.mp hdF).2
    obtain ⟨aux', hst⟩ := stageEntry_eq_pair a γ
    obtain ⟨rfl, _⟩ := pair_inj.mp (he.symm.trans (he'.trans hst))
    exact ⟨γ, hγ, hmem⟩
  · rintro ⟨γ, hγ, hmem⟩
    obtain ⟨aux, hst⟩ := stageEntry_eq_pair a γ
    exact ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, stageEntry a γ,
      pair_toZFSet_mem_LSeq_iff.mpr ⟨hγ, rfl⟩,
      relConstructibleStage (a : ZFClass.{u}) γ, pair (relStageOrder a γ) aux, hst, hmem⟩

/-- $\mathcal{L}_{\in}$-formula defining `relConstructibleLT a x y` (with parameters `a` and `ω`).
-/
def relConstructibleLTF {n : ℕ} (a w x y : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (isLSeqF (lastVar (n + 1)) (liftT (lastVar n)) (liftT2 a) (liftT2 w) ⊓
    inLSeqOrderF (lastVar (n + 1)) (liftT (lastVar n)) (liftT2 x) (liftT2 y)).ex.ex

/-- In any inner model `M`, the $\mathcal{L}_{\in}$-formula `relConstructibleLTF a w x y` (with
`w` realizing `ZFSet.omega`) defines the global well-ordering `relConstructibleLT`. -/
lemma realize_relConstructibleLTF_iff {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {n : ℕ} (a w x y : Language.set.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M)
    (hw : (w.realize (Sum.elim v xs)).1 = ZFSet.omega) :
    (relConstructibleLTF a w x y).Realize v xs ↔
      relConstructibleLT (a.realize (Sum.elim v xs)).1
        (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 := by
  let body := isLSeqF (lastVar (n + 1)) (liftT (lastVar n)) (liftT2 a) (liftT2 w) ⊓
    inLSeqOrderF (lastVar (n + 1)) (liftT (lastVar n)) (liftT2 x) (liftT2 y)
  have hΔ0 : body.IsDelta0 := (isDelta0_isLSeqF _ _ _ _).inf (isDelta0_inLSeqOrderF _ _ _ _)
  change (body.ex.ex).Realize v xs ↔ _
  simp only [realize_ex]
  have hreal : ∀ β F : M, body.Realize v (Fin.snoc (Fin.snoc xs β) F) ↔
      (∃ o : Ordinal.{u}, β.1 = o.toZFSet ∧ F.1 = LSeq (a.realize (Sum.elim v xs)).1 o ∧
        ∃ γ < o, pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 ∈
          relStageOrder (a.realize (Sum.elim v xs)).1 γ) := by
    intro β F
    have habs := hΔ0.realize_subtype_iff hM.isTransitiveClass v (Fin.snoc (Fin.snoc xs β) F)
    rw [ZFClass.comp_snoc, ZFClass.comp_snoc] at habs
    rw [← habs]
    have hval : ∀ t : Language.set.Term (α ⊕ Fin n),
        t.realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs)) =
          (t.realize (Sum.elim v xs)).1 := by
      intro t; cases t with
      | var i => cases i <;> rfl
      | func f _ => exact Empty.elim f
    simp only [body, realize_inf]
    rw [realize_isLSeqF_zfSet _ _ _ _ _ _ (by simp only [realize_liftT, hval, hw])]
    simp only [realize_liftT, realize_lastVar, hval]
    constructor
    · rintro ⟨⟨o, hβ, hF⟩, hord⟩
      rw [realize_inLSeqOrderF_LSeq _ _ _ _ _ _ (a.realize (Sum.elim v xs)).1 o
        (by simp only [realize_liftT, realize_lastVar, hβ])
        (by simp only [realize_lastVar, hF])] at hord
      simp only [realize_liftT, hval] at hord
      exact ⟨o, hβ, hF, hord⟩
    · rintro ⟨o, hβ, hF, hord⟩
      refine ⟨⟨o, hβ, hF⟩, ?_⟩
      rw [realize_inLSeqOrderF_LSeq _ _ _ _ _ _ (a.realize (Sum.elim v xs)).1 o
        (by simp only [realize_liftT, realize_lastVar, hβ])
        (by simp only [realize_lastVar, hF])]
      simp only [realize_liftT, hval]
      exact hord
  constructor
  · rintro ⟨β, F, h⟩
    obtain ⟨_, _, _, γ, _, hmem⟩ := (hreal β F).mp h
    exact ⟨γ, hmem⟩
  · rintro ⟨γ, hmem⟩
    refine ⟨⟨(γ + 1).toZFSet, hM.toZFSet_mem (γ + 1)⟩,
      ⟨LSeq (a.realize (Sum.elim v xs)).1 (γ + 1),
        LSeq_mem_of_isInnerModel hM (a.realize (Sum.elim v xs)).2 (γ + 1)⟩, ?_⟩
    exact (hreal _ _).mpr ⟨γ + 1, rfl, rfl, γ, lt_add_one γ, hmem⟩

end GlobalWellOrder

end ZFSet

end
