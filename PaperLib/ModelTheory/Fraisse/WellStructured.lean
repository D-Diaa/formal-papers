module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Order
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import PaperLib.Order.WellQuasiOrder.Higman

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.Compare

/-!
# Well-Structured Relational Structures, Quantifier-Free Reducts, and Ordinal Ages

This module develops the theory of well-quasi-ordered labeled ages of first-order structures
(*$\omega$-well-structured* and *well-structured* structures in the sense of Pouzet and
Kříž–Sgall), quantifier-free (Boolean-combination) definability and reducts on shared carriers,
Pouzet's order-expansion conjecture, and well-structuredness for empty-signature structures,
countable dense linear orders without endpoints, and arbitrary well-ordered structures.

## Main declarations

- `PaperLib.WellQuasiOrdered.exists_finite_basis`,
  `PaperLib.WellQuasiOrdered.exists_finite_upward_basis`,
  `PaperLib.IsUpperSet.exists_finite_basis_of_wellQuasiOrderedLE`: finite bases of arbitrary and
  upward-closed subsets of well-quasi-ordered sets.
- `PaperLib.Order.exists_orderEmbedding_extend_finset`: extension of any order embedding `S ↪o β`
  from a finite subset `S : Finset α` of a countable linear order `α` to a global order embedding
  `α ↪o β` into a nonempty dense linear order `β` without endpoints.
- `PaperLib.FirstOrder.Language.AgeLabeling`, `PaperLib.FirstOrder.Language.AgeDom`,
  `PaperLib.FirstOrder.Language.IsOmegaWellStructured`,
  `PaperLib.FirstOrder.Language.IsWellStructured`,
  `PaperLib.FirstOrder.Language.IsWellStructured.wellQuasiOrdered`: finite labeled subsets,
  embedding domination quasi-orders, and universe-polymorphic well-structuredness.
- `PaperLib.FirstOrder.Language.IsQFDefinableRel`, `PaperLib.FirstOrder.Language.IsQFReduct`,
  `PaperLib.FirstOrder.Language.HasQFDefinableLinearOrder`,
  `PaperLib.FirstOrder.Language.HasQFDefinableWellOrder`,
  `PaperLib.FirstOrder.Language.PouzetWellStructuredConjecture`: quantifier-free
  Boolean-combination definability, reduct transfer of well-structuredness, definable
  linear/well-orders, and Pouzet's conjecture.
- `PaperLib.FirstOrder.Language.isWellStructured_of_finite`,
  `PaperLib.FirstOrder.Language.isWellStructured_empty`,
  `PaperLib.FirstOrder.Language.isWellStructured_order_of_denselyOrdered`,
  `PaperLib.FirstOrder.Language.isWellStructured_order_rat`,
  `PaperLib.FirstOrder.Language.isWellStructured_order_of_wellFoundedLT`: well-structuredness of
  finite structures, pure-equality structures, countable dense linear orders without endpoints,
  `ℚ`, and arbitrary well-ordered structures.
-/

public section

/-! ### 1. Finite Bases in Well-Quasi-Orders -/

namespace PaperLib.WellQuasiOrdered

open _root_.WellQuasiOrdered

/-- Every subset `U` of a type equipped with a well-quasi-ordered relation `r` admits a finite
subset `B ⊆ U` that `r`-dominates every element of `U`. -/
theorem exists_finite_basis {α : Type*} {r : α → α → Prop} (hr : WellQuasiOrdered r)
    (U : Set α) : ∃ B : Set α, B.Finite ∧ B ⊆ U ∧ ∀ x ∈ U, ∃ b ∈ B, r b x := by
  classical
  by_contra hno
  have hstep : ∀ L : List U, ∃ x : U, ∀ y ∈ L, ¬ r y.1 x.1 := by
    intro L
    by_contra hall
    push Not at hall
    let B : Finset α := (L.map Subtype.val).toFinset
    have hBU : (↑B : Set α) ⊆ U := by
      intro a ha
      rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨y, _, rfl⟩
      exact y.2
    refine hno ⟨B, B.finite_toSet, hBU, fun x hxU ↦ ?_⟩
    rcases hall ⟨x, hxU⟩ with ⟨y, hyL, hyx⟩
    exact ⟨y.1, List.mem_toFinset.mpr (List.mem_map_of_mem hyL), hyx⟩
  let prefixes : ℕ → List U := fun n ↦
    Nat.rec [] (fun _ L ↦ L ++ [(hstep L).choose]) n
  let elem : ℕ → U := fun n ↦ (hstep (prefixes n)).choose
  have hmem_prefix : ∀ {m n : ℕ}, m < n → elem m ∈ prefixes n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      change elem m ∈ prefixes k ++ [elem k]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact List.mem_append_left _ (ih hlt)
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨m, n, hmn, hrel⟩ := hr fun k ↦ (elem k).1
  exact (hstep (prefixes n)).choose_spec (elem m) (hmem_prefix hmn) hrel

/-- Every `r`-upward-closed subset `U` under a well-quasi-ordered relation `r` equals the upward
closure `{x | ∃ b ∈ B, r b x}` of some finite subset `B ⊆ U`. -/
theorem exists_finite_upward_basis {α : Type*} {r : α → α → Prop}
    (hr : WellQuasiOrdered r) {U : Set α} (hU : ∀ ⦃x y : α⦄, x ∈ U → r x y → y ∈ U) :
    ∃ B : Set α, B.Finite ∧ B ⊆ U ∧ U = {x | ∃ b ∈ B, r b x} := by
  obtain ⟨B, hBfin, hBU, hdom⟩ := exists_finite_basis hr U
  refine ⟨B, hBfin, hBU, Set.Subset.antisymm (fun x hx ↦ hdom x hx) ?_⟩
  rintro x ⟨b, hbB, hbx⟩
  exact hU (hBU hbB) hbx

end PaperLib.WellQuasiOrdered

namespace PaperLib.IsUpperSet

open _root_.IsUpperSet

/-- Every upper set `U` in a preordered type satisfying `WellQuasiOrderedLE` equals the upward
closure `{x | ∃ b ∈ B, b ≤ x}` of some finite subset `B ⊆ U`. -/
theorem exists_finite_basis_of_wellQuasiOrderedLE {α : Type*} [Preorder α] [WellQuasiOrderedLE α]
    {U : Set α} (hU : IsUpperSet U) :
    ∃ B : Set α, B.Finite ∧ B ⊆ U ∧ U = {x | ∃ b ∈ B, b ≤ x} :=
  PaperLib.WellQuasiOrdered.exists_finite_upward_basis wellQuasiOrdered_le
    fun _ _ hx hxy ↦ hU hxy hx

end PaperLib.IsUpperSet

/-! ### 2. Finite Order-Embedding Extension into Dense Linear Orders -/

namespace PaperLib.Order

open _root_.Order

/-- Every order embedding `f : S ↪o β` from a finite subset `S : Finset α` of a countable linear
order `α` into a nonempty dense linear order `β` without endpoints extends to an order embedding
`g : α ↪o β`. -/
theorem exists_orderEmbedding_extend_finset {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Countable α] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β]
    (S : Finset α) (f : S ↪o β) :
    ∃ g : α ↪o β, ∀ x : S, g x.1 = f x := by
  classical
  cases nonempty_encodable α
  let f₀ : PartialIso α β :=
    ⟨S.attach.image fun x ↦ (x.1, f x), by
      intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
      dsimp
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have h₁ : (x : α) < (y : α) := hlt
        have h₂ : f x < f y := f.strictMono hlt
        rw [(cmp_eq_lt_iff x.1 y.1).mpr h₁, (cmp_eq_lt_iff (f x) (f y)).mpr h₂]
      · simp
      · have h₁ : (y : α) < (x : α) := hgt
        have h₂ : f y < f x := f.strictMono hgt
        rw [(cmp_eq_gt_iff x.1 y.1).mpr h₁, (cmp_eq_gt_iff (f x) (f y)).mpr h₂]⟩
  let ourIdeal : Ideal (PartialIso α β) := idealOfCofinals f₀ (PartialIso.definedAtLeft β)
  let F := fun a : α ↦
    PartialIso.funOfIdeal a ourIdeal (cofinal_meets_idealOfCofinals f₀ _ a)
  refine ⟨OrderEmbedding.ofStrictMono (fun a ↦ (F a).val) (fun a₁ a₂ hlt ↦ ?_), fun x ↦ ?_⟩
  · rcases (F a₁).prop with ⟨p₁, hp₁, ha₁⟩
    rcases (F a₂).prop with ⟨p₂, hp₂, ha₂⟩
    rcases ourIdeal.directed _ hp₁ _ hp₂ with ⟨m, _, hm₁, hm₂⟩
    exact (lt_iff_lt_of_cmp_eq_cmp <| m.prop (a₁, _) (hm₁ ha₁) (a₂, _) (hm₂ ha₂)).mp hlt
  · change (F x.1).val = f x
    rcases (F x.1).prop with ⟨p, hp, hxp⟩
    have hf₀ : f₀ ∈ ourIdeal := mem_idealOfCofinals f₀ (PartialIso.definedAtLeft β)
    rcases ourIdeal.directed _ hp _ hf₀ with ⟨m, _, hmp, hmf₀⟩
    have hx₀ : (x.1, f x) ∈ f₀.val := Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩
    have hcmp := m.prop (x.1, (F x.1).val) (hmp hxp) (x.1, f x) (hmf₀ hx₀)
    change cmp x.1 x.1 = cmp (F x.1).val (f x) at hcmp
    rw [cmp_self_eq_eq] at hcmp
    exact (cmp_eq_eq_iff _ _).mp hcmp.symm

end PaperLib.Order

/-! ### 3. Labeled Finite Subsets and Well-Structured Structures -/

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-- A finite subset `dom : Finset A` of a carrier `A` equipped with a labeling `dom → Y`. -/
structure AgeLabeling (A Y : Type*) where
  /-- Underlying finite carrier subset. -/
  dom : Finset A
  /-- Labeling of elements of `dom` by values in `Y`. -/
  label : dom → Y

/-- Embedding domination quasi-order on `AgeLabeling A Y` induced by `L`-embeddings `A ↪[L] A` and
a binary relation `r` on `Y`. -/
@[expose]
def AgeDom (L : Language) {A Y : Type*} [L.Structure A] (r : Y → Y → Prop)
    (ℓ₁ ℓ₂ : AgeLabeling A Y) : Prop :=
  ∃ (ι : A ↪[L] A) (f : ℓ₁.dom → ℓ₂.dom),
    (∀ a : ℓ₁.dom, (f a : A) = ι a) ∧ ∀ a : ℓ₁.dom, r (ℓ₁.label a) (ℓ₂.label (f a))

/-- Unapplied propositional unfolding of `AgeDom`. -/
theorem ageDom_def (L : Language) {A Y : Type*} [L.Structure A] (r : Y → Y → Prop)
    (ℓ₁ ℓ₂ : AgeLabeling A Y) :
    AgeDom L r ℓ₁ ℓ₂ =
      ∃ (ι : A ↪[L] A) (f : ℓ₁.dom → ℓ₂.dom),
        (∀ a : ℓ₁.dom, (f a : A) = ι a) ∧ ∀ a : ℓ₁.dom, r (ℓ₁.label a) (ℓ₂.label (f a)) := by
  rfl

/-- Subset-inclusion characterization of `AgeDom`: there exists an `L`-embedding `ι : A ↪[L] A`
mapping `ℓ₁.dom` into `ℓ₂.dom` such that `r (ℓ₁.label a) (ℓ₂.label (ι a))` holds on `ℓ₁.dom`. -/
theorem ageDom_iff {L : Language} {A Y : Type*} [L.Structure A] {r : Y → Y → Prop}
    {ℓ₁ ℓ₂ : AgeLabeling A Y} :
    AgeDom L r ℓ₁ ℓ₂ ↔
      ∃ (ι : A ↪[L] A) (hι : ∀ a ∈ ℓ₁.dom, ι a ∈ ℓ₂.dom),
        ∀ a : ℓ₁.dom, r (ℓ₁.label a) (ℓ₂.label ⟨ι a, hι a a.2⟩) := by
  unfold AgeDom
  constructor
  · rintro ⟨ι, f, hfeq, hfrel⟩
    have hι : ∀ a ∈ ℓ₁.dom, ι a ∈ ℓ₂.dom := fun a ha ↦ by
      have := (f ⟨a, ha⟩).2
      rwa [hfeq ⟨a, ha⟩] at this
    refine ⟨ι, hι, fun a ↦ ?_⟩
    have hsub : (⟨ι a, hι a a.2⟩ : ℓ₂.dom) = f a := Subtype.ext (hfeq a).symm
    rw [hsub]
    exact hfrel a
  · rintro ⟨ι, hι, hrel⟩
    exact ⟨ι, fun a ↦ ⟨ι a, hι a a.2⟩, fun _ ↦ rfl, hrel⟩

/-- Reflexivity of `AgeDom` when `r` is reflexive. -/
theorem AgeDom.refl {L : Language} {A Y : Type*} [L.Structure A] {r : Y → Y → Prop} [Std.Refl r]
    (ℓ : AgeLabeling A Y) : AgeDom L r ℓ ℓ :=
  ⟨_root_.FirstOrder.Language.Embedding.refl L A, id, fun _ ↦ rfl, fun a ↦ refl_of r (ℓ.label a)⟩

/-- Transitivity of `AgeDom` when `r` is transitive. -/
theorem AgeDom.trans {L : Language} {A Y : Type*} [L.Structure A] {r : Y → Y → Prop}
    [IsTrans Y r] {ℓ₁ ℓ₂ ℓ₃ : AgeLabeling A Y}
    (h₁₂ : AgeDom L r ℓ₁ ℓ₂) (h₂₃ : AgeDom L r ℓ₂ ℓ₃) : AgeDom L r ℓ₁ ℓ₃ := by
  rcases h₁₂ with ⟨ι₁, f₁, heq₁, hrel₁⟩
  rcases h₂₃ with ⟨ι₂, f₂, heq₂, hrel₂⟩
  refine ⟨ι₂.comp ι₁, f₂ ∘ f₁, fun a ↦ ?_, fun a ↦ trans_of r (hrel₁ a) (hrel₂ (f₁ a))⟩
  simp [heq₂ (f₁ a), heq₁ a]

/-- Reflexive relation instance for `AgeDom` over a reflexive label relation. -/
@[expose]
instance instStdReflAgeDom {L : Language} {A Y : Type*} [L.Structure A] {r : Y → Y → Prop}
    [Std.Refl r] : Std.Refl (AgeDom L r (A := A)) :=
  ⟨AgeDom.refl⟩

/-- Transitive relation instance for `AgeDom` over a transitive label relation. -/
@[expose]
instance instIsTransAgeDom {L : Language} {A Y : Type*} [L.Structure A] {r : Y → Y → Prop}
    [IsTrans Y r] : IsTrans (AgeLabeling A Y) (AgeDom L r) :=
  ⟨fun _ _ _ ↦ AgeDom.trans⟩

/-- Preorder relation instance for `AgeDom` over a preordered label relation. -/
@[expose]
instance instIsPreorderAgeDom {L : Language} {A Y : Type*} [L.Structure A] {r : Y → Y → Prop}
    [IsPreorder Y r] : IsPreorder (AgeLabeling A Y) (AgeDom L r) where

/-- Monotonicity of `AgeDom` in the label relation `r`. -/
theorem AgeDom.mono_rel {L : Language} {A Y : Type*} [L.Structure A] {r s : Y → Y → Prop}
    (hrs : ∀ ⦃y₁ y₂ : Y⦄, r y₁ y₂ → s y₁ y₂) {ℓ₁ ℓ₂ : AgeLabeling A Y}
    (h : AgeDom L r ℓ₁ ℓ₂) : AgeDom L s ℓ₁ ℓ₂ := by
  rcases h with ⟨ι, f, heq, hrel⟩
  exact ⟨ι, f, heq, fun a ↦ hrs (hrel a)⟩

/-- An `L`-structure `A` is *$\omega$-well-structured* if `(ℕ, ≤)` induces a well-quasi-order on
`AgeLabeling A ℕ` via `AgeDom`. -/
@[expose]
def IsOmegaWellStructured (L : Language) (A : Type*) [L.Structure A] : Prop :=
  WellQuasiOrdered (AgeDom L (· ≤ · : ℕ → ℕ → Prop) (A := A))

/-- Definitional characterization of `IsOmegaWellStructured`. -/
@[simp]
theorem isOmegaWellStructured_iff {L : Language} {A : Type*} [L.Structure A] :
    IsOmegaWellStructured L A ↔
      WellQuasiOrdered (AgeDom L (· ≤ · : ℕ → ℕ → Prop) (A := A)) := by
  rfl

/-- An `L`-structure `A` is *well-structured* if every well-quasi-order `(Y, r)` induces a
well-quasi-order on `AgeLabeling A Y` via `AgeDom`. By countable range compression on finite
domains (`IsWellStructured.wellQuasiOrdered`), quantifying over `Y : Type` is equivalent to
quantifying over arbitrary universes `Y : Type*`. -/
@[expose]
def IsWellStructured (L : Language) (A : Type*) [L.Structure A] : Prop :=
  ∀ (Y : Type) (r : Y → Y → Prop), WellQuasiOrdered r → WellQuasiOrdered (AgeDom L r (A := A))

/-- Definitional characterization of `IsWellStructured`. -/
theorem isWellStructured_iff {L : Language} {A : Type*} [L.Structure A] :
    IsWellStructured L A ↔
      ∀ (Y : Type) (r : Y → Y → Prop),
        WellQuasiOrdered r → WellQuasiOrdered (AgeDom L r (A := A)) := by
  rfl

/-- Universe-polymorphic elimination for `IsWellStructured`: if `A` is well-structured, then
`AgeDom L r` is well-quasi-ordered for any `Y : Type*` in any universe and any well-quasi-ordered
relation `r` on `Y`. -/
theorem IsWellStructured.wellQuasiOrdered {L : Language} {A : Type*} [L.Structure A]
    (hA : IsWellStructured L A) {Y : Type*} {r : Y → Y → Prop} (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (AgeDom L r (A := A)) := by
  intro seq
  let S : Set Y := ⋃ n : ℕ, Set.range (seq n).label
  have hS : S.Countable := Set.countable_iUnion fun n ↦ Set.countable_range (seq n).label
  have : Countable S := hS.to_subtype
  obtain ⟨inj, hinj⟩ := exists_injective_nat S
  let Y₀ : Type := Set.range inj
  let e : S ≃ Y₀ := Equiv.ofInjective inj hinj
  let r₀ : Y₀ → Y₀ → Prop := fun x y ↦ r (e.symm x).1 (e.symm y).1
  have hr₀ : WellQuasiOrdered r₀ := hr.onFun (fun x : Y₀ ↦ (e.symm x).1) fun _ _ h ↦ h
  have hmemS : ∀ (n : ℕ) (a : (seq n).dom), (seq n).label a ∈ S :=
    fun n a ↦ Set.mem_iUnion.mpr ⟨n, ⟨a, rfl⟩⟩
  let seq₀ : ℕ → AgeLabeling A Y₀ := fun n ↦
    { dom := (seq n).dom
      label := fun a ↦ e ⟨(seq n).label a, hmemS n a⟩ }
  obtain ⟨m, n, hmn, ι, f, heq, hrel⟩ := hA Y₀ r₀ hr₀ seq₀
  refine ⟨m, n, hmn, ι, f, heq, fun a ↦ ?_⟩
  have ha := hrel a
  change r (e.symm (e ⟨(seq m).label a, hmemS m a⟩)).1
    (e.symm (e ⟨(seq n).label (f a), hmemS n (f a)⟩)).1 at ha
  have h₁ : (e.symm (e ⟨(seq m).label a, hmemS m a⟩)).1 = (seq m).label a :=
    congrArg Subtype.val (e.symm_apply_apply _)
  have h₂ : (e.symm (e ⟨(seq n).label (f a), hmemS n (f a)⟩)).1 = (seq n).label (f a) :=
    congrArg Subtype.val (e.symm_apply_apply _)
  rwa [h₁, h₂] at ha

/-- Every well-structured `L`-structure is $\omega$-well-structured. -/
theorem IsWellStructured.isOmegaWellStructured {L : Language} {A : Type*} [L.Structure A]
    (hA : IsWellStructured L A) : IsOmegaWellStructured L A :=
  hA ℕ (· ≤ ·) wellQuasiOrdered_le

private theorem exists_strictMono_subseq_finset {B Y : Type*} {r : Y → Y → Prop}
    (hr : WellQuasiOrdered r) (s : Finset B) (seq : ℕ → B → Y) :
    ∃ g : ℕ ↪o ℕ, ∀ ⦃m n : ℕ⦄, m < n → ∀ b ∈ s, r (seq (g m) b) (seq (g n) b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨RelEmbedding.refl (· ≤ ·), fun _ _ _ _ hb ↦ absurd hb (Finset.notMem_empty _)⟩
  | insert b₀ s _ ih =>
    obtain ⟨g₁, hg₁⟩ := ih
    obtain ⟨g₂, hg₂⟩ := hr.exists_strictMono_subseq fun k ↦ seq (g₁ k) b₀
    refine ⟨g₂.trans g₁, fun m n hmn b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hg₂ hmn
    · exact hg₁ (g₂.strictMono hmn) b hbs

/-- Every `L`-structure on a finite carrier `A` is well-structured. -/
theorem isWellStructured_of_finite (L : Language) (A : Type*) [L.Structure A] [Finite A] :
    IsWellStructured L A := by
  classical
  intro Y r hr seq
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨g₁, hg₁⟩ :=
    (Finite.wellQuasiOrdered (· = · : Finset A → Finset A → Prop)).exists_strictMono_subseq
      (fun n ↦ (seq n).dom)
  let B : Finset A := (seq (g₁ 0)).dom
  have hB : ∀ k : ℕ, (seq (g₁ (k + 1))).dom = B := fun k ↦ (hg₁ (Nat.zero_lt_succ k)).symm
  let seqB : ℕ → B → Y := fun k b ↦ (seq (g₁ (k + 1))).label ⟨b.1, (hB k).symm ▸ b.2⟩
  obtain ⟨g₂, hg₂⟩ := exists_strictMono_subseq_finset hr B.attach seqB
  have hlt : 0 < 1 := Nat.zero_lt_one
  refine ⟨g₁ (g₂ 0 + 1), g₁ (g₂ 1 + 1),
    g₁.strictMono (Nat.succ_lt_succ (g₂.strictMono hlt)),
    _root_.FirstOrder.Language.Embedding.refl L A,
    fun a ↦ ⟨a.1, by rw [hB (g₂ 1), ← hB (g₂ 0)]; exact a.2⟩,
    fun _ ↦ rfl, fun a ↦ ?_⟩
  let b : B := ⟨a.1, hB (g₂ 0) ▸ a.2⟩
  have hrel := hg₂ hlt b (Finset.mem_attach B b)
  dsimp [seqB, b] at hrel
  convert hrel

/-! ### 4. Quantifier-Free Definability, Reducts, Definable Orders, and Pouzet's Conjecture -/

/-- An `m`-ary relation `R : (Fin m → A) → Prop` on an `L`-structure `A` is *quantifier-free
`∅`-definable* (for relational languages, a Boolean combination of atomic relations and equality)
if there exists a quantifier-free formula `φ : L.Formula (Fin m)` realizing `R`. -/
@[expose]
def IsQFDefinableRel (L : Language) {A : Type*} [L.Structure A] {m : ℕ}
    (R : (Fin m → A) → Prop) : Prop :=
  ∃ φ : L.Formula (Fin m), φ.IsQF ∧ ∀ xs : Fin m → A, R xs ↔ φ.Realize xs

/-- Definitional characterization of `IsQFDefinableRel`. -/
theorem isQFDefinableRel_iff {L : Language} {A : Type*} [L.Structure A] {m : ℕ}
    {R : (Fin m → A) → Prop} :
    IsQFDefinableRel L R ↔
      ∃ φ : L.Formula (Fin m), φ.IsQF ∧ ∀ xs : Fin m → A, R xs ↔ φ.Realize xs := by
  rfl

/-- Every `L`-embedding `ι : A ↪[L] A` preserves and reflects all quantifier-free `∅`-definable
relations on `A`. -/
theorem IsQFDefinableRel.map_embedding {L : Language} {A : Type*} [L.Structure A] {m : ℕ}
    {R : (Fin m → A) → Prop} (hR : IsQFDefinableRel L R) (ι : A ↪[L] A) (xs : Fin m → A) :
    R (ι ∘ xs) ↔ R xs := by
  rcases hR with ⟨φ, hQF, hφ⟩
  rw [hφ (ι ∘ xs), hφ xs]
  have hdef : (ι ∘ (default : Fin 0 → A)) = default := Subsingleton.elim _ _
  have hemb := hQF.realize_embedding ι (v := xs) (xs := default)
  rw [hdef] at hemb
  exact hemb

/-- Binary equality `(xs 0 = xs 1)` is quantifier-free `∅`-definable in every `L`-structure. -/
theorem isQFDefinableRel_eq (L : Language) (A : Type*) [L.Structure A] :
    IsQFDefinableRel L (fun xs : Fin 2 → A ↦ xs 0 = xs 1) := by
  refine ⟨Term.bdEqual (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)),
    BoundedFormula.IsQF.of_isAtomic (.equal _ _), fun xs ↦ ?_⟩
  simp [Formula.Realize]

/-- Every atomic relation symbol `r : L.Relations m` is quantifier-free `∅`-definable. -/
theorem isQFDefinableRel_relMap {L : Language} {A : Type*} [L.Structure A] {m : ℕ}
    (r : L.Relations m) : IsQFDefinableRel L (Structure.RelMap (M := A) r) := by
  refine ⟨Relations.boundedFormula r fun i ↦ Term.var (Sum.inl i),
    BoundedFormula.IsQF.of_isAtomic (r.isAtomic _), fun xs ↦ ?_⟩
  simp [Formula.Realize]

/-- A relational `L'`-structure on `A` is a *quantifier-free reduct* of an `L`-structure on `A` if
every relation symbol of `L'` has a quantifier-free `∅`-definable interpretation in `(A, L)`. -/
@[expose]
def IsQFReduct (L' L : Language) (A : Type*) [Language.Structure L' A]
    [Language.Structure L A] : Prop :=
  ∀ ⦃m : ℕ⦄ (r : L'.Relations m), IsQFDefinableRel L (Structure.RelMap (M := A) r)

/-- Definitional characterization of `IsQFReduct`. -/
theorem isQFReduct_iff {L' L : Language} {A : Type*} [Language.Structure L' A]
    [Language.Structure L A] :
    IsQFReduct L' L A ↔
      ∀ ⦃m : ℕ⦄ (r : L'.Relations m), IsQFDefinableRel L (Structure.RelMap (M := A) r) := by
  rfl

/-- Reflexivity of `IsQFReduct`. -/
theorem IsQFReduct.refl (L : Language) (A : Type*) [L.Structure A] : IsQFReduct L L A :=
  fun _ r ↦ isQFDefinableRel_relMap r

/-- Every `L`-embedding `ι : A ↪[L] A` induces an `L'`-embedding `A ↪[L'] A` with the same
underlying function whenever `L'` is relational and `(A, L')` is a quantifier-free reduct of
`(A, L)`. -/
@[expose]
def Embedding.ofIsQFReduct {L' L : Language} {A : Type*} [L'.IsRelational]
    [Language.Structure L' A] [Language.Structure L A] (hred : IsQFReduct L' L A)
    (ι : A ↪[L] A) : A ↪[L'] A where
  toEmbedding := ι.toEmbedding
  map_fun' f := isEmptyElim f
  map_rel' r xs := (hred r).map_embedding ι xs

/-- Pointwise evaluation of `Embedding.ofIsQFReduct` agrees with the original `L`-embedding. -/
@[simp]
theorem Embedding.ofIsQFReduct_apply {L' L : Language} {A : Type*} [L'.IsRelational]
    [Language.Structure L' A] [Language.Structure L A] (hred : IsQFReduct L' L A)
    (ι : A ↪[L] A) (a : A) :
    Embedding.ofIsQFReduct hred ι a = ι a := by
  rfl

/-- Transitivity of `IsQFReduct` across relational languages. -/
theorem IsQFReduct.trans {L₁ L₂ L₃ : Language} {A : Type*} [L₂.IsRelational]
    [Language.Structure L₁ A] [Language.Structure L₂ A] [Language.Structure L₃ A]
    (h₁₂ : IsQFReduct L₁ L₂ A) (h₂₃ : IsQFReduct L₂ L₃ A) : IsQFReduct L₁ L₃ A := by
  intro m r
  obtain ⟨φ, hQF, hφ⟩ := h₁₂ r
  suffices ∀ {n : ℕ} (ψ : L₂.Formula (Fin n)), ψ.IsQF →
      ∃ θ : L₃.Formula (Fin n), θ.IsQF ∧ ∀ v : Fin n → A, ψ.Realize v ↔ θ.Realize v by
    obtain ⟨θ, hθQF, hθ⟩ := this φ hQF
    exact ⟨θ, hθQF, fun xs ↦ (hφ xs).trans (hθ xs)⟩
  intro n ψ hψ
  induction hψ with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun _ ↦ Iff.rfl⟩
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      have ht : ∀ t : L₂.Term (Fin n ⊕ Fin 0), ∃ a : Fin n, t = Term.var (Sum.inl a) := by
        intro t
        cases t with
        | var v =>
          cases v with
          | inl a => exact ⟨a, rfl⟩
          | inr i => exact Fin.elim0 i
        | func f _ => exact isEmptyElim f
      rcases ht t₁ with ⟨a₁, rfl⟩
      rcases ht t₂ with ⟨a₂, rfl⟩
      exact ⟨Term.bdEqual (Term.var (Sum.inl a₁)) (Term.var (Sum.inl a₂)),
        BoundedFormula.IsQF.of_isAtomic (.equal _ _), fun _ ↦ by simp [Formula.Realize]⟩
    | rel R ts =>
      have ht : ∀ i, ∃ a : Fin n, ts i = Term.var (Sum.inl a) := fun i ↦ by
        cases htsi : ts i with
        | var v =>
          cases v with
          | inl a => exact ⟨a, rfl⟩
          | inr j => exact Fin.elim0 j
        | func f _ => exact isEmptyElim f
      choose idx hidx using ht
      obtain ⟨η, hηQF, hη⟩ := h₂₃ R
      refine ⟨Formula.relabel idx η, ?_, fun v ↦ ?_⟩
      · simpa [Formula.relabel] using hηQF.relabel (Sum.inl ∘ idx)
      · rw [Formula.realize_relabel, ← hη (v ∘ idx)]
        have hts : (fun i ↦ (ts i).realize (Sum.elim v default)) = v ∘ idx := by
          ext i
          rw [hidx i]
          rfl
        simp [Formula.Realize, hts]
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨θ₁, hθ₁, h₁⟩
    rcases ih₂ with ⟨θ₂, hθ₂, h₂⟩
    exact ⟨θ₁.imp θ₂, hθ₁.imp hθ₂, fun v ↦ imp_congr (h₁ v) (h₂ v)⟩

/-- The empty-language structure `(A, =)` is a quantifier-free reduct of every `L`-structure on
`A`. -/
theorem isQFReduct_empty (L : Language) (A : Type*) [Language.Structure Language.empty A]
    [Language.Structure L A] : IsQFReduct Language.empty L A :=
  fun _ r ↦ isEmptyElim r

/-- Well-structuredness transfers from an `L`-structure on `A` to any relational quantifier-free
reduct `(A, L')`. -/
theorem IsQFReduct.isWellStructured {L' L : Language} {A : Type*} [L'.IsRelational]
    [Language.Structure L' A] [Language.Structure L A] (hred : IsQFReduct L' L A)
    (hA : IsWellStructured L A) : IsWellStructured L' A := by
  intro Y r hr seq
  obtain ⟨m, n, hmn, ι, f, heq, hrel⟩ := hA Y r hr seq
  exact ⟨m, n, hmn, Embedding.ofIsQFReduct hred ι, f, heq, hrel⟩

/-- $\omega$-well-structuredness transfers from an `L`-structure on `A` to any relational
quantifier-free reduct `(A, L')`. -/
theorem IsQFReduct.isOmegaWellStructured {L' L : Language} {A : Type*} [L'.IsRelational]
    [Language.Structure L' A] [Language.Structure L A] (hred : IsQFReduct L' L A)
    (hA : IsOmegaWellStructured L A) : IsOmegaWellStructured L' A := by
  intro seq
  obtain ⟨m, n, hmn, ι, f, heq, hrel⟩ := hA seq
  exact ⟨m, n, hmn, Embedding.ofIsQFReduct hred ι, f, heq, hrel⟩

/-- An `L`-structure `A` admits a quantifier-free `∅`-definable linear order (`totally ordered` in
relational-domain terminology). -/
@[expose]
def HasQFDefinableLinearOrder (L : Language) (A : Type*) [L.Structure A] : Prop :=
  ∃ inst : LinearOrder A,
    IsQFDefinableRel L (fun xs : Fin 2 → A ↦ @LE.le A inst.toLE (xs 0) (xs 1))

/-- An `L`-structure `A` admits a quantifier-free `∅`-definable well-order (`well ordered` in
relational-domain terminology). -/
@[expose]
def HasQFDefinableWellOrder (L : Language) (A : Type*) [L.Structure A] : Prop :=
  ∃ inst : LinearOrder A, @WellFoundedLT A inst.toLT ∧
    IsQFDefinableRel L (fun xs : Fin 2 → A ↦ @LE.le A inst.toLE (xs 0) (xs 1))

/-- Every structure with a quantifier-free definable well-order has a quantifier-free definable
linear order. -/
theorem HasQFDefinableWellOrder.hasQFDefinableLinearOrder {L : Language} {A : Type*}
    [L.Structure A] (h : HasQFDefinableWellOrder L A) : HasQFDefinableLinearOrder L A := by
  rcases h with ⟨inst, _, hdef⟩
  exact ⟨inst, hdef⟩

/-- Any linearly ordered `L.OrderedStructure` has a quantifier-free `∅`-definable linear order. -/
theorem hasQFDefinableLinearOrder_of_orderedStructure (L : Language) (A : Type*) [L.IsOrdered]
    [LinearOrder A] [L.Structure A] [L.OrderedStructure A] :
    HasQFDefinableLinearOrder L A := by
  refine ⟨inferInstance, Term.le (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)),
    BoundedFormula.IsQF.of_isAtomic (leSymb.isAtomic _), fun xs ↦ ?_⟩
  simp [Formula.Realize]

/-- Any well-ordered `L.OrderedStructure` has a quantifier-free `∅`-definable well-order. -/
theorem hasQFDefinableWellOrder_of_orderedStructure (L : Language) (A : Type*) [L.IsOrdered]
    [LinearOrder A] [WellFoundedLT A] [L.Structure A] [L.OrderedStructure A] :
    HasQFDefinableWellOrder L A := by
  refine ⟨inferInstance, inferInstance, Term.le (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)),
    BoundedFormula.IsQF.of_isAtomic (leSymb.isAtomic _), fun xs ↦ ?_⟩
  simp [Formula.Realize]

/-- **Pouzet's Conjecture** (Pouzet 1985, 2020): every countable $\omega$-well-structured
relational structure over a finite relational signature is a quantifier-free reduct of an
$\omega$-well-structured relational structure admitting a quantifier-free definable linear
order. -/
@[expose]
def PouzetWellStructuredConjecture : Prop :=
  ∀ (L : Language.{0, 0}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (A : Type) [Countable A] [L.Structure A],
    IsOmegaWellStructured L A →
      ∃ (L' : Language.{0, 0}) (_ : L'.IsRelational) (_ : Finite (Σ n, L'.Relations n))
        (_ : L'.Structure A),
        IsOmegaWellStructured L' A ∧ HasQFDefinableLinearOrder L' A ∧ IsQFReduct L L' A

/-- Definitional characterization of `PouzetWellStructuredConjecture`. -/
theorem pouzetWellStructuredConjecture_def :
    PouzetWellStructuredConjecture ↔
      ∀ (L : Language.{0, 0}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
        (A : Type) [Countable A] [L.Structure A],
        IsOmegaWellStructured L A →
          ∃ (L' : Language.{0, 0}) (_ : L'.IsRelational) (_ : Finite (Σ n, L'.Relations n))
            (_ : L'.Structure A),
            IsOmegaWellStructured L' A ∧ HasQFDefinableLinearOrder L' A ∧ IsQFReduct L L' A := by
  rfl

/-! ### 5. Pure-Equality Structures and Countable Dense Linear Orders -/

private theorem exists_injective_extend_finset {A : Type*} [Infinite A]
    (B₁ B₂ : Finset A) (f₀ : B₁ ↪ B₂) :
    ∃ g : A ↪ A, ∀ x : B₁, g x.1 = (f₀ x).1 := by
  classical
  let e : ℕ ↪ A := Infinite.natEmbedding A
  let S : Finset ℕ := (B₁ ∪ B₂).preimage e e.injective.injOn
  let K : ℕ := S.sup id + 1
  have hK : ∀ m : ℕ, K ≤ m → e m ∉ B₁ ∧ e m ∉ B₂ := by
    intro m hm
    have hnotS : m ∉ S := fun hmS ↦ by
      have hle : m ≤ S.sup id := Finset.le_sup (f := id) hmS
      omega
    have hnotU : e m ∉ B₁ ∪ B₂ := fun hU ↦ hnotS (Finset.mem_preimage.mpr hU)
    exact ⟨fun h₁ ↦ hnotU (Finset.mem_union_left _ h₁),
      fun h₂ ↦ hnotU (Finset.mem_union_right _ h₂)⟩
  let F : Finset A := (B₂ ∪ (Finset.range K).image e) \ B₁
  let φ : F ≃ Fin F.card := F.equivFin
  let g : A → A := fun x ↦
    if hx₁ : x ∈ B₁ then (f₀ ⟨x, hx₁⟩).1
    else if hxF : x ∈ F then e (K + (φ ⟨x, hxF⟩).1)
    else if hxe : ∃ m : ℕ, K ≤ m ∧ e m = x then e (hxe.choose + F.card)
    else x
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hcase : ∀ z : A,
        (∃ hz₁ : z ∈ B₁, g z = (f₀ ⟨z, hz₁⟩).1 ∧ g z ∈ B₂) ∨
        (z ∉ B₁ ∧ ∃ hzF : z ∈ F, g z = e (K + (φ ⟨z, hzF⟩).1)) ∨
        (z ∉ B₁ ∧ z ∉ F ∧ ∃ m : ℕ, K ≤ m ∧ e m = z ∧ g z = e (m + F.card)) ∨
        (z ∉ B₁ ∧ z ∉ F ∧ (¬ ∃ m : ℕ, K ≤ m ∧ e m = z) ∧ g z = z ∧ z ∉ B₂ ∧ z ∉ Set.range e) := by
      intro z
      by_cases hz₁ : z ∈ B₁
      · have hgz : g z = (f₀ ⟨z, hz₁⟩).1 := by simp [g, hz₁]
        exact Or.inl ⟨hz₁, hgz, hgz ▸ (f₀ ⟨z, hz₁⟩).2⟩
      · by_cases hzF : z ∈ F
        · exact Or.inr (Or.inl ⟨hz₁, hzF, by simp [g, hz₁, hzF]⟩)
        · by_cases hze : ∃ m : ℕ, K ≤ m ∧ e m = z
          · exact Or.inr (Or.inr (Or.inl
              ⟨hz₁, hzF, hze.choose, hze.choose_spec.1, hze.choose_spec.2,
                by simp [g, hz₁, hzF, hze]⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨hz₁, hzF, hze, by simp [g, hz₁, hzF, hze], ?_, ?_⟩))
            · intro hz₂
              exact hzF (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hz₂, hz₁⟩)
            · rintro ⟨m, rfl⟩
              by_cases hmK : m < K
              · exact hzF (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨m, Finset.mem_range.mpr hmK, rfl⟩), hz₁⟩)
              · exact hze ⟨m, by omega, rfl⟩
    rcases hcase x with ⟨_hx₁, hgx, hgxB₂⟩ | ⟨_hx₁, hxF, hgx⟩ | ⟨_hx₁, hxF, mx, hmxK, rfl, hgx⟩ |
        ⟨_hx₁, _hxF, _hxe, hgx, hxB₂, hxre⟩ <;>
      rcases hcase y with ⟨hy₁, hgy, hgyB₂⟩ | ⟨hy₁, hyF, hgy⟩ | ⟨hy₁, hyF, my, hmyK, rfl, hgy⟩ |
        ⟨hy₁, hyF, hye, hgy, hyB₂, hyre⟩
    · rw [hgx, hgy] at hxy
      exact congrArg Subtype.val (f₀.injective (Subtype.ext hxy))
    · exfalso
      rw [hxy, hgy] at hgxB₂
      exact (hK _ (Nat.le_add_right K _)).2 hgxB₂
    · exfalso
      rw [hxy, hgy] at hgxB₂
      exact (hK _ (by omega)).2 hgxB₂
    · exfalso
      rw [hxy, hgy] at hgxB₂
      exact hyB₂ hgxB₂
    · exfalso
      rw [← hxy, hgx] at hgyB₂
      exact (hK _ (Nat.le_add_right K _)).2 hgyB₂
    · rw [hgx, hgy] at hxy
      have hidx := e.injective hxy
      have hφ : φ ⟨x, hxF⟩ = φ ⟨y, hyF⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (φ.injective hφ)
    · exfalso
      rw [hgx, hgy] at hxy
      have hidx := e.injective hxy
      have _hlt : (φ ⟨x, hxF⟩).1 < F.card := (φ ⟨x, hxF⟩).2
      omega
    · exfalso
      exact hyre ⟨K + (φ ⟨x, hxF⟩).1, by rw [← hgx, hxy, hgy]⟩
    · exfalso
      rw [← hxy, hgx] at hgyB₂
      exact (hK _ (by omega)).2 hgyB₂
    · exfalso
      rw [hgx, hgy] at hxy
      have hidx := e.injective hxy
      have _hlt : (φ ⟨y, hyF⟩).1 < F.card := (φ ⟨y, hyF⟩).2
      omega
    · rw [hgx, hgy] at hxy
      have hidx := e.injective hxy
      congr 1
      omega
    · exfalso
      exact hyre ⟨mx + F.card, by rw [← hgx, hxy, hgy]⟩
    · exfalso
      rw [← hxy, hgx] at hgyB₂
      exact hxB₂ hgyB₂
    · exfalso
      exact hxre ⟨K + (φ ⟨y, hyF⟩).1, by rw [← hgy, ← hxy, hgx]⟩
    · exfalso
      exact hxre ⟨my + F.card, by rw [← hgy, ← hxy, hgx]⟩
    · rwa [← hgx, ← hgy]
  exact ⟨⟨g, hg_inj⟩, fun x ↦ by simp [g, x.2]⟩

/-- Every carrier `A` equipped with the empty-language structure `(A, =)` is well-structured. -/
theorem isWellStructured_empty (A : Type*) [Language.empty.Structure A] :
    IsWellStructured Language.empty A := by
  classical
  by_cases hfin : Finite A
  · exact isWellStructured_of_finite Language.empty A
  · have : Infinite A := not_finite_iff_infinite.mp hfin
    intro Y r hr seq
    let toWord : AgeLabeling A Y → List Y := fun ℓ ↦
      let eqv := ℓ.dom.equivFin
      List.ofFn fun i : Fin ℓ.dom.card ↦ ℓ.label (eqv.symm i)
    obtain ⟨m, n, hmn, hdom⟩ := hr.injectiveWordDom (toWord ∘ seq)
    dsimp [Function.comp_apply, toWord] at hdom
    rw [Order.injectiveWordDom_ofFn_iff] at hdom
    rcases hdom with ⟨emb, hemb⟩
    let eqm := (seq m).dom.equivFin
    let eqn := (seq n).dom.equivFin
    let f₀ : (seq m).dom ↪ (seq n).dom :=
      eqm.toEmbedding.trans (emb.trans eqn.symm.toEmbedding)
    obtain ⟨g, hg⟩ := exists_injective_extend_finset (seq m).dom (seq n).dom f₀
    let ι : A ↪[Language.empty] A :=
      { toEmbedding := g
        map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun R ↦ isEmptyElim R }
    refine ⟨m, n, hmn, ι, f₀, fun a ↦ (hg a).symm, fun a ↦ ?_⟩
    have ha := hemb (eqm a)
    simpa [f₀, eqm, eqn] using ha

/-- Every countable dense linear order without endpoints, viewed as an ordered
`Language.order`-structure, is well-structured. -/
theorem isWellStructured_order_of_denselyOrdered (A : Type*) [LinearOrder A] [Countable A]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Language.order.Structure A]
    [Language.order.OrderedStructure A] :
    IsWellStructured Language.order A := by
  by_cases hemp : IsEmpty A
  · exact isWellStructured_of_finite Language.order A
  · have : Nonempty A := not_isEmpty_iff.mp hemp
    intro Y r hr seq
    let toWord : AgeLabeling A Y → List Y := fun ℓ ↦
      let iso := ℓ.dom.orderIsoOfFin rfl
      List.ofFn fun i : Fin ℓ.dom.card ↦ ℓ.label (iso i)
    obtain ⟨m, n, hmn, hdom⟩ := hr.dominatedSubword (toWord ∘ seq)
    dsimp [Function.comp_apply, toWord] at hdom
    rw [Order.dominatedSubword_iff_exists_orderEmbedding] at hdom
    rcases hdom with ⟨emb, hemb⟩
    let isom := (seq m).dom.orderIsoOfFin rfl
    let ison := (seq n).dom.orderIsoOfFin rfl
    have hlen_m : (List.ofFn fun i : Fin (seq m).dom.card ↦ (seq m).label (isom i)).length =
        (seq m).dom.card := List.length_ofFn
    have hlen_n : (List.ofFn fun i : Fin (seq n).dom.card ↦ (seq n).label (ison i)).length =
        (seq n).dom.card := List.length_ofFn
    let embFin : Fin (seq m).dom.card ↪o Fin (seq n).dom.card :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(emb ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_m.symm⟩).1,
          Nat.lt_of_lt_of_eq (emb ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_m.symm⟩).2 hlen_n⟩)
        fun i j hij ↦ emb.strictMono hij
    have hemb' : ∀ i : Fin (seq m).dom.card,
        r ((seq m).label (isom i)) ((seq n).label (ison (embFin i))) := by
      intro i
      have hi := hemb ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_m.symm⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta] at hi
      exact hi
    let f₀ : (seq m).dom ↪o A :=
      isom.symm.toOrderEmbedding.trans
        (embFin.trans (ison.toOrderEmbedding.trans (OrderEmbedding.subtype _)))
    obtain ⟨g, hg⟩ := PaperLib.Order.exists_orderEmbedding_extend_finset (seq m).dom f₀
    let ι : A ↪[Language.order] A := StrongHomClass.toEmbedding g
    refine ⟨m, n, hmn, ι,
      fun a ↦ ison (embFin (isom.symm a)),
      fun a ↦ (hg a).symm,
      fun a ↦ ?_⟩
    simpa using hemb' (isom.symm a)

/-- The rational linear order `(ℚ, ≤)` is well-structured. -/
theorem isWellStructured_order_rat :
    @IsWellStructured Language.order ℚ (Language.orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  exact isWellStructured_order_of_denselyOrdered ℚ

/-! ### 6. Well-Ordered Structures and Ordinals -/

private def ordGapBase {k : ℕ} (ξ : Fin k → Ordinal) (i : Fin k) : Ordinal :=
  if hi : i.1 = 0 then 0 else ξ ⟨i.1 - 1, by omega⟩ + 1

private theorem ordGapBase_le {k : ℕ} {ξ : Fin k → Ordinal} (hξ : StrictMono ξ) (i : Fin k) :
    ordGapBase ξ i ≤ ξ i := by
  dsimp [ordGapBase]
  split_ifs with hi
  · exact zero_le
  · have hprev : (⟨i.1 - 1, by omega⟩ : Fin k) < i :=
      Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one
    exact Order.add_one_le_of_lt (hξ hprev)

private theorem strictMono_fin_le_length {k m : ℕ} (e : Fin k ↪o Fin m) : k ≤ m := by
  have h := Fintype.card_le_of_injective e e.injective
  simpa using h

private theorem exists_orderEmbedding_iio_of_gaps {α : Ordinal} {k m : ℕ} (hk : 0 < k)
    {ξ : Fin k → Ordinal} {η : Fin m → Ordinal}
    (hξ : StrictMono ξ) (hξ_lt : ∀ i, ξ i < α)
    (hη : StrictMono η) (hη_lt : ∀ j, η j < α)
    (e : Fin k ↪o Fin m)
    (hgap : ∀ i : Fin k, ξ i - ordGapBase ξ i ≤ η (e i) - ordGapBase η (e i))
    (htail :
      have hm : 0 < m := lt_of_lt_of_le hk (strictMono_fin_le_length e)
      α - (ξ ⟨k - 1, by omega⟩ + 1) ≤ α - (η ⟨m - 1, by omega⟩ + 1)) :
    ∃ ι₀ : Set.Iio α ↪o Set.Iio α, ∀ i : Fin k, (ι₀ ⟨ξ i, hξ_lt i⟩).1 = η (e i) := by
  classical
  have hm : 0 < m := lt_of_lt_of_le hk (strictMono_fin_le_length e)
  let upperSet : Ordinal → Finset (Fin k) := fun θ ↦ Finset.univ.filter fun i ↦ θ ≤ ξ i
  let mapOrd : Ordinal → Ordinal := fun θ ↦
    if hne : (upperSet θ).Nonempty then
      if θ = ξ ((upperSet θ).min' hne) then η (e ((upperSet θ).min' hne))
      else ordGapBase η (e ((upperSet θ).min' hne)) + (θ - ordGapBase ξ ((upperSet θ).min' hne))
    else
      (η ⟨m - 1, by omega⟩ + 1) + (θ - (ξ ⟨k - 1, by omega⟩ + 1))
  have hmap_eq_of_eq : ∀ {θ : Ordinal} (hne : (upperSet θ).Nonempty),
      θ = ξ ((upperSet θ).min' hne) → mapOrd θ = η (e ((upperSet θ).min' hne)) := by
    intro θ hne heq
    dsimp only [mapOrd]
    rw [dite_eq_left_of_eq_true (eq_true hne), ite_eq_left heq]
  have hmap_eq_of_ne : ∀ {θ : Ordinal} (hne : (upperSet θ).Nonempty),
      θ ≠ ξ ((upperSet θ).min' hne) →
        mapOrd θ =
          ordGapBase η (e ((upperSet θ).min' hne)) +
            (θ - ordGapBase ξ ((upperSet θ).min' hne)) := by
    intro θ hne hneq
    dsimp only [mapOrd]
    rw [dite_eq_left_of_eq_true (eq_true hne), ite_eq_right hneq]
  have hmap_eq_tail : ∀ {θ : Ordinal} (_hnot : ¬ (upperSet θ).Nonempty),
      mapOrd θ = (η ⟨m - 1, by omega⟩ + 1) + (θ - (ξ ⟨k - 1, by omega⟩ + 1)) := by
    intro θ hnot
    dsimp only [mapOrd]
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hmin_le : ∀ {θ : Ordinal} (hne : (upperSet θ).Nonempty),
      θ ≤ ξ ((upperSet θ).min' hne) := fun hne ↦
    (Finset.mem_filter.mp ((upperSet _).min'_mem hne)).2
  have hbase_le_of_min : ∀ {θ : Ordinal} (hne : (upperSet θ).Nonempty),
      ordGapBase ξ ((upperSet θ).min' hne) ≤ θ := by
    intro θ hne
    let i₀ := (upperSet θ).min' hne
    change ordGapBase ξ i₀ ≤ θ
    dsimp [ordGapBase]
    split_ifs with hi
    · exact zero_le
    · have hprev_lt : (⟨i₀.1 - 1, by omega⟩ : Fin k) < i₀ :=
        Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one
      have hnot_mem : (⟨i₀.1 - 1, by omega⟩ : Fin k) ∉ upperSet θ := fun hmem ↦
        not_lt_of_ge ((upperSet θ).min'_le _ hmem) hprev_lt
      have hlt_θ : ξ ⟨i₀.1 - 1, by omega⟩ < θ := by
        by_contra hge
        exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
      exact Order.add_one_le_of_lt hlt_θ
  have htail_base_le : ∀ {θ : Ordinal}, ¬ (upperSet θ).Nonempty → ξ ⟨k - 1, by omega⟩ + 1 ≤ θ := by
    intro θ hnot
    have hnot_mem : (⟨k - 1, by omega⟩ : Fin k) ∉ upperSet θ := fun hmem ↦ hnot ⟨_, hmem⟩
    have hlt_θ : ξ ⟨k - 1, by omega⟩ < θ := by
      by_contra hge
      exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
    exact Order.add_one_le_of_lt hlt_θ
  have hcaseA_bounds : ∀ {θ : Ordinal} (hne : (upperSet θ).Nonempty),
      ordGapBase η (e ((upperSet θ).min' hne)) ≤ mapOrd θ ∧
        mapOrd θ ≤ η (e ((upperSet θ).min' hne)) ∧
        (θ < ξ ((upperSet θ).min' hne) → mapOrd θ < η (e ((upperSet θ).min' hne))) := by
    intro θ hne
    let i₀ := (upperSet θ).min' hne
    have hθ_le : θ ≤ ξ i₀ := hmin_le hne
    have hbase : ordGapBase ξ i₀ ≤ θ := hbase_le_of_min hne
    by_cases heq : θ = ξ i₀
    · have hmap : mapOrd θ = η (e i₀) := hmap_eq_of_eq hne heq
      exact ⟨hmap ▸ ordGapBase_le hη (e i₀), hmap.le, fun hlt ↦ absurd heq hlt.ne⟩
    · have hlt : θ < ξ i₀ := lt_of_le_of_ne hθ_le heq
      have hmap : mapOrd θ = ordGapBase η (e i₀) + (θ - ordGapBase ξ i₀) :=
        hmap_eq_of_ne hne heq
      have hsub_lt : θ - ordGapBase ξ i₀ < ξ i₀ - ordGapBase ξ i₀ := by
        rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le hbase]
        exact hlt
      have hlt_η : ordGapBase η (e i₀) + (θ - ordGapBase ξ i₀) < η (e i₀) :=
        Ordinal.lt_sub.mp (lt_of_lt_of_le hsub_lt (hgap i₀))
      exact ⟨hmap ▸ le_self_add, hmap ▸ hlt_η.le, fun _ ↦ hmap ▸ hlt_η⟩
  have hlt_α : ∀ {θ : Ordinal}, θ < α → mapOrd θ < α := by
    intro θ hθα
    by_cases hne : (upperSet θ).Nonempty
    · exact lt_of_le_of_lt (hcaseA_bounds hne).2.1 (hη_lt _)
    · rw [hmap_eq_tail hne]
      have hbase : ξ ⟨k - 1, by omega⟩ + 1 ≤ θ := htail_base_le hne
      have hsub_lt : θ - (ξ ⟨k - 1, by omega⟩ + 1) < α - (ξ ⟨k - 1, by omega⟩ + 1) := by
        rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le hbase]
        exact hθα
      exact Ordinal.lt_sub.mp (lt_of_lt_of_le hsub_lt htail)
  have hstrict : ∀ {θ₁ θ₂ : Ordinal}, θ₁ < θ₂ → θ₂ < α → mapOrd θ₁ < mapOrd θ₂ := by
    intro θ₁ θ₂ h₁₂ _
    by_cases hne₂ : (upperSet θ₂).Nonempty
    · let i₂ := (upperSet θ₂).min' hne₂
      have hθ₁_mem : i₂ ∈ upperSet θ₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans h₁₂.le (hmin_le hne₂)⟩
      have hne₁ : (upperSet θ₁).Nonempty := ⟨i₂, hθ₁_mem⟩
      let i₁ := (upperSet θ₁).min' hne₁
      have hi₁₂ : i₁ ≤ i₂ := (upperSet θ₁).min'_le i₂ hθ₁_mem
      rcases lt_or_eq_of_le hi₁₂ with hlt_i | heq_i
      · have he_lt : e i₁ < e i₂ := e.strictMono hlt_i
        have he_ne_zero : (e i₂).1 ≠ 0 := by
          have : (e i₁).1 < (e i₂).1 := he_lt
          omega
        have he_prev : e i₁ ≤ ⟨(e i₂).1 - 1, by omega⟩ := by
          change (e i₁).1 ≤ (e i₂).1 - 1
          have : (e i₁).1 < (e i₂).1 := he_lt
          omega
        have hη_step : η (e i₁) + 1 ≤ ordGapBase η (e i₂) := by
          dsimp [ordGapBase]
          split_ifs with hz
          · exact absurd hz he_ne_zero
          · simpa only [Nat.cast_one] using
              (Ordinal.add_le_add_iff_right 1).mpr (hη.monotone he_prev)
        have h₁_le : mapOrd θ₁ ≤ η (e i₁) := (hcaseA_bounds hne₁).2.1
        have h₂_ge : ordGapBase η (e i₂) ≤ mapOrd θ₂ := (hcaseA_bounds hne₂).1
        exact lt_of_le_of_lt h₁_le (lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl)
          (le_trans hη_step h₂_ge))
      · have hθ₁_lt_ξ : θ₁ < ξ i₁ := heq_i ▸ lt_of_lt_of_le h₁₂ (hmin_le hne₂)
        by_cases heq₂ : θ₂ = ξ i₂
        · have hmap₂ : mapOrd θ₂ = η (e i₁) := by
            rw [hmap_eq_of_eq hne₂ heq₂]
            exact congrArg (fun j ↦ η (e j)) heq_i.symm
          rw [hmap₂]
          exact (hcaseA_bounds hne₁).2.2 hθ₁_lt_ξ
        · have hne_ξ₁ : θ₁ ≠ ξ i₁ := hθ₁_lt_ξ.ne
          have hmap₁ : mapOrd θ₁ = ordGapBase η (e i₁) + (θ₁ - ordGapBase ξ i₁) :=
            hmap_eq_of_ne hne₁ hne_ξ₁
          have hmap₂ : mapOrd θ₂ = ordGapBase η (e i₁) + (θ₂ - ordGapBase ξ i₁) := by
            rw [hmap_eq_of_ne hne₂ heq₂]
            change ordGapBase η (e i₂) + (θ₂ - ordGapBase ξ i₂) = _
            rw [← heq_i]
          rw [hmap₁, hmap₂]
          have hsub_lt : θ₁ - ordGapBase ξ i₁ < θ₂ - ordGapBase ξ i₁ := by
            rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le (hbase_le_of_min hne₁)]
            exact h₁₂
          exact (add_lt_add_iff_left _).mpr hsub_lt
    · rw [hmap_eq_tail hne₂]
      by_cases hne₁ : (upperSet θ₁).Nonempty
      · let i₁ := (upperSet θ₁).min' hne₁
        have h₁_le : mapOrd θ₁ ≤ η (e i₁) := (hcaseA_bounds hne₁).2.1
        have he_le : e i₁ ≤ ⟨m - 1, by omega⟩ := by
          change (e i₁).1 ≤ m - 1
          have := (e i₁).2
          omega
        have hη_le : η (e i₁) < η ⟨m - 1, by omega⟩ + 1 :=
          lt_of_le_of_lt (hη.monotone he_le) (Order.lt_add_one_iff.mpr le_rfl)
        exact lt_of_le_of_lt h₁_le (lt_of_lt_of_le hη_le le_self_add)
      · rw [hmap_eq_tail hne₁]
        have hsub_lt : θ₁ - (ξ ⟨k - 1, by omega⟩ + 1) < θ₂ - (ξ ⟨k - 1, by omega⟩ + 1) := by
          rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le (htail_base_le hne₁)]
          exact h₁₂
        exact (add_lt_add_iff_left _).mpr hsub_lt
  let ι₀ : Set.Iio α ↪o Set.Iio α :=
    OrderEmbedding.ofStrictMono
      (fun x ↦ ⟨mapOrd x.1, hlt_α x.2⟩)
      (fun x y hxy ↦ hstrict hxy y.2)
  refine ⟨ι₀, fun i ↦ ?_⟩
  have hi_mem : i ∈ upperSet (ξ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hne : (upperSet (ξ i)).Nonempty := ⟨i, hi_mem⟩
  have hmin_eq : (upperSet (ξ i)).min' hne = i := by
    apply le_antisymm ((upperSet (ξ i)).min'_le i hi_mem)
    exact hξ.le_iff_le.mp (hmin_le hne)
  change mapOrd (ξ i) = η (e i)
  rw [hmap_eq_of_eq hne (congrArg ξ hmin_eq.symm), hmin_eq]

/-- Every well-ordered structure `(A, ≤)` (equivalently, every ordinal viewed as a relational
order structure) is well-structured (Nash-Williams's theorem specialized to finitely supported
ordinal labelings). -/
theorem isWellStructured_order_of_wellFoundedLT.{u} (A : Type u) [LinearOrder A]
    [WellFoundedLT A] [Language.order.Structure A] [Language.order.OrderedStructure A] :
    IsWellStructured Language.order A := by
  classical
  intro Y r hr
  let α : Ordinal.{u} := Ordinal.type (· < · : A → A → Prop)
  let enumRel := Ordinal.enum (· < · : A → A → Prop)
  let eOrd : Set.Iio α ≃o A :=
    { toEquiv := enumRel.toEquiv
      map_rel_iff' := by
        intro x y
        rw [← not_lt, ← not_lt]
        exact not_congr enumRel.map_rel_iff }
  let Gap := {δ : Ordinal.{u} // δ ≤ α}
  let Code := Unit ⊕ (List (Gap × Y) × Gap)
  let pairRel : Gap × Y → Gap × Y → Prop := fun u v ↦ u.1 ≤ v.1 ∧ r u.2 v.2
  let codeRel : Code → Code → Prop :=
    Sum.LiftRel (fun _ _ : Unit ↦ True)
      (fun p q ↦ Order.DominatedSubword pairRel p.1 q.1 ∧ p.2 ≤ q.2)
  have hGapWQO : WellQuasiOrdered (· ≤ · : Gap → Gap → Prop) := wellQuasiOrdered_le
  have hCodeWQO : WellQuasiOrdered codeRel :=
    WellQuasiOrdered.sumLiftRel (Finite.wellQuasiOrdered _)
      (WellQuasiOrdered.prod_rel (WellQuasiOrdered.dominatedSubword (hGapWQO.prod_rel hr)) hGapWQO)
  let pull : AgeLabeling A Y → AgeLabeling (Set.Iio α) Y := fun ℓ ↦
    { dom := ℓ.dom.map eOrd.symm.toEmbedding
      label := fun x ↦
        ℓ.label ⟨eOrd x.1, by
          rcases Finset.mem_map.mp x.2 with ⟨a, ha, heq⟩
          simpa [← heq] using ha⟩ }
  let encode : AgeLabeling (Set.Iio α) Y → Code := fun ℓ ↦
    if hk : 0 < ℓ.dom.card then
      let iso := ℓ.dom.orderIsoOfFin rfl
      let ξ : Fin ℓ.dom.card → Ordinal.{u} := fun i ↦ (iso i).1.1
      Sum.inr
        (List.ofFn (fun i : Fin ℓ.dom.card ↦
          (⟨ξ i - ordGapBase ξ i, le_trans (Ordinal.sub_le_self _ _) (iso i).1.2.le⟩,
            ℓ.label (iso i))),
         ⟨α - (ξ ⟨ℓ.dom.card - 1, by omega⟩ + 1), Ordinal.sub_le_self _ _⟩)
    else
      Sum.inl ()
  refine hCodeWQO.onFun (encode ∘ pull) ?_
  intro ℓ₁ ℓ₂ hcode
  dsimp [Function.comp_apply, encode] at hcode
  split_ifs at hcode with hk₁ hk₂ hk₂
  · cases hcode with
    | inr hpair =>
      rcases hpair with ⟨hsub, htail⟩
      rw [Order.dominatedSubword_iff_exists_orderEmbedding] at hsub
      rcases hsub with ⟨emb, hemb⟩
      let iso₁ := (pull ℓ₁).dom.orderIsoOfFin rfl
      let iso₂ := (pull ℓ₂).dom.orderIsoOfFin rfl
      let ξ : Fin (pull ℓ₁).dom.card → Ordinal.{u} := fun i ↦ (iso₁ i).1.1
      let η : Fin (pull ℓ₂).dom.card → Ordinal.{u} := fun j ↦ (iso₂ j).1.1
      have hξ : StrictMono ξ := fun i j hij ↦ iso₁.strictMono hij
      have hη : StrictMono η := fun i j hij ↦ iso₂.strictMono hij
      have hlen₁ : (List.ofFn fun i : Fin (pull ℓ₁).dom.card ↦
          ((⟨ξ i - ordGapBase ξ i, le_trans (Ordinal.sub_le_self _ _) (iso₁ i).1.2.le⟩ : Gap),
            (pull ℓ₁).label (iso₁ i))).length = (pull ℓ₁).dom.card := List.length_ofFn
      have hlen₂ : (List.ofFn fun j : Fin (pull ℓ₂).dom.card ↦
          ((⟨η j - ordGapBase η j, le_trans (Ordinal.sub_le_self _ _) (iso₂ j).1.2.le⟩ : Gap),
            (pull ℓ₂).label (iso₂ j))).length = (pull ℓ₂).dom.card := List.length_ofFn
      let e : Fin (pull ℓ₁).dom.card ↪o Fin (pull ℓ₂).dom.card :=
        OrderEmbedding.ofStrictMono
          (fun i ↦ ⟨(emb ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen₁.symm⟩).1,
            Nat.lt_of_lt_of_eq (emb ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen₁.symm⟩).2 hlen₂⟩)
          fun i j hij ↦ emb.strictMono hij
      have hemb' : ∀ i : Fin (pull ℓ₁).dom.card,
          ξ i - ordGapBase ξ i ≤ η (e i) - ordGapBase η (e i) ∧
            r ((pull ℓ₁).label (iso₁ i)) ((pull ℓ₂).label (iso₂ (e i))) := by
        intro i
        have hi := hemb ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen₁.symm⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta, pairRel] at hi
        exact ⟨Subtype.mk_le_mk.mp hi.1, hi.2⟩
      obtain ⟨ι₀, hι₀⟩ := exists_orderEmbedding_iio_of_gaps hk₁ hξ (fun i ↦ (iso₁ i).1.2)
        hη (fun j ↦ (iso₂ j).1.2) e (fun i ↦ (hemb' i).1) htail
      let gA : A ↪o A :=
        eOrd.symm.toOrderEmbedding.trans (ι₀.trans eOrd.toOrderEmbedding)
      let ι : A ↪[Language.order] A := StrongHomClass.toEmbedding gA
      let f : ℓ₁.dom → ℓ₂.dom := fun a ↦
        let x₁ : (pull ℓ₁).dom := ⟨eOrd.symm a.1, Finset.mem_map_of_mem _ a.2⟩
        let x₂ : (pull ℓ₂).dom := iso₂ (e (iso₁.symm x₁))
        ⟨eOrd x₂.1, by
          rcases Finset.mem_map.mp x₂.2 with ⟨b, hb, heq⟩
          simpa [← heq] using hb⟩
      refine ⟨ι, f, fun a ↦ ?_, fun a ↦ ?_⟩
      · let x₁ : (pull ℓ₁).dom := ⟨eOrd.symm a.1, Finset.mem_map_of_mem _ a.2⟩
        let idx : Fin (pull ℓ₁).dom.card := iso₁.symm x₁
        have hx₁ : iso₁ idx = x₁ := iso₁.apply_symm_apply x₁
        have hval : ι₀ x₁.1 = (iso₂ (e idx)).1 := by
          apply Subtype.ext
          have := hι₀ idx
          simpa [ξ, η, hx₁] using this
        change eOrd (iso₂ (e idx)).1 = eOrd (ι₀ (eOrd.symm a.1))
        rw [← hval]
      · let x₁ : (pull ℓ₁).dom := ⟨eOrd.symm a.1, Finset.mem_map_of_mem _ a.2⟩
        let idx : Fin (pull ℓ₁).dom.card := iso₁.symm x₁
        have hrel := (hemb' idx).2
        have hx₁ : iso₁ idx = x₁ := iso₁.apply_symm_apply x₁
        rw [hx₁] at hrel
        dsimp [pull, x₁] at hrel
        have ha_eq : (⟨eOrd (eOrd.symm a.1), by simp [a.2]⟩ : ℓ₁.dom) = a := by
          ext
          exact eOrd.apply_symm_apply a.1
        rw [ha_eq] at hrel
        convert hrel using 2
  · cases hcode
  · cases hcode
  · have hcard₀ : ℓ₁.dom.card = 0 := by
      have : (pull ℓ₁).dom.card = ℓ₁.dom.card := Finset.card_map _
      omega
    have hemp₁ : ℓ₁.dom = ∅ := Finset.card_eq_zero.mp hcard₀
    refine ⟨_root_.FirstOrder.Language.Embedding.refl Language.order A,
      fun a ↦ False.elim (Finset.notMem_empty a.1 (hemp₁ ▸ a.2)),
      fun a ↦ False.elim (Finset.notMem_empty a.1 (hemp₁ ▸ a.2)),
      fun a ↦ False.elim (Finset.notMem_empty a.1 (hemp₁ ▸ a.2))⟩

end PaperLib.FirstOrder.Language
