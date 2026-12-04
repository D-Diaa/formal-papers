module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Non-Idempotent Intersection Types (Multi Types)

Non-idempotent intersection types (multi types) over a ground constant `norm`, using Mathlib's
`Multiset` for multi types and `V →₀ MultiType` for type contexts, proved under standard Lean
axioms.

## Main declarations

- `MultiTypes.PreLinearType`, `MultiTypes.PreLinearType.Equiv`, `MultiTypes.PreLinearType.setoid`,
  `MultiTypes.PreLinearType.depth`: list-based pre-linear types, permutation equivalence, and depth.
- `MultiTypes.LinearType`, `MultiTypes.MultiType`, `MultiTypes.LinearType.norm`,
  `MultiTypes.LinearType.arrow`, `MultiTypes.LinearType.depth`: canonical linear/multi types,
  constructor API (`norm_ne_arrow`, `arrow_inj`), depth bounds, `cases`, `casesOn`, `induction`.
- `MultiTypes.GenericType`, `MultiTypes.GenericType.IsTight`: generic types and tightness.
- `MultiTypes.TypeCtx`, `MultiTypes.TypeCtx.perm`, `MultiTypes.TypeCtx.swapVar`: finitely
  supported type contexts with permutation, swap, freshness-erasure, and support laws.
- `MultiTypes.exists_distinct_linearTypes`, `MultiTypes.exists_arrow_perm_eq`,
  `MultiTypes.exists_isTight_and_not_isTight`, `MultiTypes.exists_typeCtx_sum_support`:
  non-vacuity witnesses.
-/

public section

namespace MultiTypes

universe u

/-! ### Pre-linear types and permutation equivalence -/

/-- List-based pre-linear types generated from `norm` and list-argument arrows. -/
inductive PreLinearType : Type
  | norm : PreLinearType
  | arrow : List PreLinearType → PreLinearType → PreLinearType

/-- Recursive permutation equivalence on pre-linear types. -/
inductive PreLinearType.Equiv : PreLinearType → PreLinearType → Prop
  | norm : PreLinearType.Equiv .norm .norm
  | arrow {ms₁ ms₁' ms₂ : List PreLinearType} {l₁ l₂ : PreLinearType} :
      ms₁.Perm ms₁' →
      List.Forall₂ PreLinearType.Equiv ms₁' ms₂ →
      PreLinearType.Equiv l₁ l₂ →
      PreLinearType.Equiv (.arrow ms₁ l₁) (.arrow ms₂ l₂)

/-- Existential characterization of `PreLinearType.Equiv` on arrows. -/
theorem PreLinearType.equiv_arrow_iff {ms₁ ms₂ : List PreLinearType} {l₁ l₂ : PreLinearType} :
    PreLinearType.Equiv (.arrow ms₁ l₁) (.arrow ms₂ l₂) ↔
      (∃ ms₁', ms₁.Perm ms₁' ∧ List.Forall₂ PreLinearType.Equiv ms₁' ms₂) ∧
        PreLinearType.Equiv l₁ l₂ :=
  ⟨fun h => by cases h with | arrow hp hr hl => exact ⟨⟨_, hp, hr⟩, hl⟩,
   fun ⟨⟨_, hp, hr⟩, hl⟩ => .arrow hp hr hl⟩

private theorem exists_perm_forall₂_of_forall₂_perm {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys ys' : List β} (hrel : List.Forall₂ R xs ys) (hperm : ys.Perm ys') :
    ∃ xs', xs.Perm xs' ∧ List.Forall₂ R xs' ys' := by
  induction hperm generalizing xs with
  | nil => cases hrel; exact ⟨[], .nil, .nil⟩
  | cons _ _ ih =>
    cases hrel with
    | cons hxy hrest =>
      rcases ih hrest with ⟨xs', hpx, hrx⟩
      exact ⟨_ :: xs', hpx.cons _, .cons hxy hrx⟩
  | swap _ _ _ =>
    cases hrel with
    | cons h₁ hrel₁ =>
      cases hrel₁ with
      | cons h₂ hrest => exact ⟨_ :: _ :: _, List.Perm.swap _ _ _, .cons h₂ (.cons h₁ hrest)⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ hrel with ⟨xs₁, hp₁, hr₁⟩
    rcases ih₂ hr₁ with ⟨xs₂, hp₂, hr₂⟩
    exact ⟨xs₂, hp₁.trans hp₂, hr₂⟩

private theorem sizeOf_lt_arrow_left {t : PreLinearType} {ms : List PreLinearType}
    {l : PreLinearType} (ht : t ∈ ms) :
    sizeOf t < sizeOf (PreLinearType.arrow ms l) := by
  have h1 : sizeOf t < sizeOf ms := List.sizeOf_lt_of_mem ht
  simp only [PreLinearType.arrow.sizeOf_spec]; omega

private theorem sizeOf_lt_arrow_right (ms : List PreLinearType) (l : PreLinearType) :
    sizeOf l < sizeOf (PreLinearType.arrow ms l) := by
  simp only [PreLinearType.arrow.sizeOf_spec]; omega

/-- Reflexivity of `PreLinearType.Equiv`. -/
theorem PreLinearType.Equiv.refl (t : PreLinearType) : PreLinearType.Equiv t t := by
  cases t with
  | norm => exact .norm
  | arrow ms l =>
    have : sizeOf l < sizeOf (PreLinearType.arrow ms l) := sizeOf_lt_arrow_right ms l
    refine .arrow (List.Perm.refl ms) ?_ (PreLinearType.Equiv.refl l)
    exact List.forall₂_same.mpr fun x hx =>
      have : sizeOf x < sizeOf (PreLinearType.arrow ms l) := sizeOf_lt_arrow_left hx
      PreLinearType.Equiv.refl x
termination_by sizeOf t

/-- Symmetry of `PreLinearType.Equiv`. -/
theorem PreLinearType.Equiv.symm {t₁ t₂ : PreLinearType}
    (h : PreLinearType.Equiv t₁ t₂) : PreLinearType.Equiv t₂ t₁ := by
  cases h with
  | norm => exact .norm
  | @arrow ms₁ ms₁' ms₂ l₁ l₂ hperm hrel hl =>
    have hflip : ∀ {xs ys : List PreLinearType},
        (∀ x ∈ xs, sizeOf x < sizeOf (PreLinearType.arrow ms₁ l₁)) →
        List.Forall₂ PreLinearType.Equiv xs ys → List.Forall₂ PreLinearType.Equiv ys xs := by
      intro xs ys hsz hr
      induction hr with
      | nil => exact .nil
      | @cons x _ _ _ hxy _ ih =>
        have : sizeOf x < 1 + sizeOf ms₁ + sizeOf l₁ := by
          simpa only [PreLinearType.arrow.sizeOf_spec] using hsz x (List.mem_cons_self ..)
        exact .cons (PreLinearType.Equiv.symm hxy)
          (ih fun z hz => hsz z (List.mem_cons_of_mem _ hz))
    have hrel_symm := hflip (fun x hx => sizeOf_lt_arrow_left (hperm.mem_iff.mpr hx)) hrel
    rcases exists_perm_forall₂_of_forall₂_perm hrel_symm hperm.symm with ⟨ms₂', hperm₂, hrel₂⟩
    have : sizeOf l₁ < sizeOf (PreLinearType.arrow ms₁ l₁) := sizeOf_lt_arrow_right ms₁ l₁
    exact .arrow hperm₂ hrel₂ (PreLinearType.Equiv.symm hl)
termination_by sizeOf t₁

/-- Transitivity of `PreLinearType.Equiv`. -/
theorem PreLinearType.Equiv.trans {t₁ t₂ t₃ : PreLinearType}
    (h₁₂ : PreLinearType.Equiv t₁ t₂) (h₂₃ : PreLinearType.Equiv t₂ t₃) :
    PreLinearType.Equiv t₁ t₃ := by
  cases h₁₂ with
  | norm => exact h₂₃
  | @arrow ms₁ ms₁' ms₂ l₁ l₂ hperm₁ hrel₁ hl₁₂ =>
    cases h₂₃ with
    | @arrow _ ms₂' ms₃ _ l₃ hperm₂ hrel₂ hl₂₃ =>
      rcases exists_perm_forall₂_of_forall₂_perm hrel₁ hperm₂ with ⟨ms₁'', hperm₁', hrel₁'⟩
      have hperm_all : ms₁.Perm ms₁'' := hperm₁.trans hperm₁'
      have hcomp : ∀ {xs ys zs : List PreLinearType},
          (∀ x ∈ xs, sizeOf x < sizeOf (PreLinearType.arrow ms₁ l₁)) →
          List.Forall₂ PreLinearType.Equiv xs ys → List.Forall₂ PreLinearType.Equiv ys zs →
          List.Forall₂ PreLinearType.Equiv xs zs := by
        intro xs ys zs hsz hr₁ hr₂
        induction hr₁ generalizing zs with
        | nil => cases hr₂; exact .nil
        | @cons x _ _ _ hxy _ ih =>
          cases hr₂ with
          | @cons _ _ _ _ hyz hr₂' =>
            have : sizeOf x < sizeOf (PreLinearType.arrow ms₁ l₁) :=
              hsz x (List.mem_cons_self ..)
            exact .cons (PreLinearType.Equiv.trans hxy hyz)
              (ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw)) hr₂')
      have hrel_all :=
        hcomp (fun x hx => sizeOf_lt_arrow_left (hperm_all.mem_iff.mpr hx)) hrel₁' hrel₂
      have : sizeOf l₁ < sizeOf (PreLinearType.arrow ms₁ l₁) := sizeOf_lt_arrow_right ms₁ l₁
      exact .arrow hperm_all hrel_all (PreLinearType.Equiv.trans hl₁₂ hl₂₃)
termination_by sizeOf t₁

/-- `PreLinearType.Equiv` is an equivalence relation. -/
theorem PreLinearType.Equiv.equivalence : Equivalence PreLinearType.Equiv :=
  ⟨PreLinearType.Equiv.refl, PreLinearType.Equiv.symm, PreLinearType.Equiv.trans⟩

/-- The canonical setoid on `PreLinearType` induced by `PreLinearType.Equiv`. -/
@[expose] def PreLinearType.setoid : Setoid PreLinearType :=
  ⟨PreLinearType.Equiv, PreLinearType.Equiv.equivalence⟩

/-- Unfolding lemma for `PreLinearType.setoid`. -/
theorem PreLinearType.setoid_def :
    PreLinearType.setoid = ⟨PreLinearType.Equiv, PreLinearType.Equiv.equivalence⟩ := by rfl

/-- Characterization of setoid equivalence on `PreLinearType`. -/
@[simp] theorem PreLinearType.setoid_r_iff (t₁ t₂ : PreLinearType) :
    PreLinearType.setoid.r t₁ t₂ ↔ PreLinearType.Equiv t₁ t₂ := by rfl

private theorem foldr_max_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    l₁.foldr max 0 = l₂.foldr max 0 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.foldr_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem le_foldr_max_of_mem {n : ℕ} {l : List ℕ} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons _ _ ih =>
    simp only [List.mem_cons] at h; simp only [List.foldr_cons]
    rcases h with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

/-- Depth of a pre-linear type: `0` for `norm` and `1 + max` of child depths for an arrow. -/
def PreLinearType.depth : PreLinearType → ℕ
  | .norm => 0
  | .arrow ms l =>
    1 + max ((ms.attach.map fun ⟨t, ht⟩ =>
      have : sizeOf t < sizeOf (PreLinearType.arrow ms l) := sizeOf_lt_arrow_left ht
      PreLinearType.depth t).foldr max 0) l.depth
termination_by t => sizeOf t
decreasing_by
  · exact sizeOf_lt_arrow_left ht
  · exact sizeOf_lt_arrow_right ms l

/-- The depth of `PreLinearType.norm` is `0`. -/
@[simp] theorem PreLinearType.depth_norm : PreLinearType.norm.depth = 0 := by
  rw [PreLinearType.depth]

/-- Explicit depth formula for `PreLinearType.arrow`. -/
theorem PreLinearType.depth_arrow (ms : List PreLinearType) (l : PreLinearType) :
    (PreLinearType.arrow ms l).depth =
      1 + max ((ms.map PreLinearType.depth).foldr max 0) l.depth := by
  rw [PreLinearType.depth]
  have hmap : ∀ xs : List PreLinearType,
      (xs.attach.map fun ⟨t, _⟩ => PreLinearType.depth t) = xs.map PreLinearType.depth := by
    intro xs; induction xs with
    | nil => rfl
    | cons a _ ih => simp only [List.attach_cons, List.map_cons, List.map_map]; exact congrArg _ ih
  exact congrArg (fun k => 1 + max (k.foldr max 0) l.depth) (hmap ms)

/-- Equivalent pre-linear types have equal depth. -/
theorem PreLinearType.Equiv.depth_eq {t₁ t₂ : PreLinearType}
    (h : PreLinearType.Equiv t₁ t₂) : t₁.depth = t₂.depth := by
  cases h with
  | norm => rfl
  | @arrow ms₁ ms₁' ms₂ l₁ l₂ hperm hrel hl =>
    rw [PreLinearType.depth_arrow, PreLinearType.depth_arrow]
    have : sizeOf l₁ < sizeOf (PreLinearType.arrow ms₁ l₁) := sizeOf_lt_arrow_right ms₁ l₁
    have hl_eq : l₁.depth = l₂.depth := PreLinearType.Equiv.depth_eq hl
    have haux : ∀ {xs ys : List PreLinearType},
        (∀ x ∈ xs, sizeOf x < sizeOf (PreLinearType.arrow ms₁ l₁)) →
        List.Forall₂ PreLinearType.Equiv xs ys →
        xs.map PreLinearType.depth = ys.map PreLinearType.depth := by
      intro xs ys hsz hr; induction hr with
      | nil => rfl
      | @cons x _ _ _ hxy _ ih =>
        have : sizeOf x < 1 + sizeOf ms₁ + sizeOf l₁ := by
          simpa only [PreLinearType.arrow.sizeOf_spec] using hsz x (List.mem_cons_self ..)
        simp only [List.map_cons]
        rw [PreLinearType.Equiv.depth_eq hxy, ih fun z hz => hsz z (List.mem_cons_of_mem _ hz)]
    have hmap_eq := haux (fun x hx => sizeOf_lt_arrow_left (hperm.mem_iff.mpr hx)) hrel
    rw [foldr_max_perm (hperm.map PreLinearType.depth), hmap_eq, hl_eq]
termination_by sizeOf t₁

/-! ### Canonical linear types and multi types -/

/-- Canonical linear types, defined as pre-linear types modulo permutation equivalence. -/
@[expose] def LinearType : Type := Quotient PreLinearType.setoid

/-- Unfolding lemma for `LinearType`. -/
theorem LinearType_def : LinearType = Quotient PreLinearType.setoid := by rfl

/-- Multi types (non-idempotent intersection types) are finite multisets of linear types. -/
abbrev MultiType : Type := Multiset LinearType

/-- The ground constant linear type `norm`. -/
def LinearType.norm : LinearType := Quotient.mk PreLinearType.setoid .norm

/-- Unfolding lemma for `LinearType.norm`. -/
theorem LinearType.norm_def : LinearType.norm = Quotient.mk PreLinearType.setoid .norm := by rfl

/-- Arrow constructor `M ⊸ L` taking a multi type `M` and a linear type `L`. -/
noncomputable def LinearType.arrow (M : MultiType) (L : LinearType) : LinearType :=
  Quot.liftOn M
    (fun l => Quotient.mk PreLinearType.setoid (.arrow (l.map Quotient.out) L.out))
    (fun _ _ hperm => Quotient.sound <| PreLinearType.Equiv.arrow (hperm.map Quotient.out)
      (List.forall₂_same.mpr fun _ _ => PreLinearType.Equiv.refl _) (PreLinearType.Equiv.refl _))

/-- Evaluation of `LinearType.arrow` on a list representative of a multi type. -/
theorem LinearType.arrow_coe (l : List LinearType) (L : LinearType) :
    LinearType.arrow (↑l : MultiType) L =
      Quotient.mk PreLinearType.setoid (.arrow (l.map Quotient.out) L.out) := by rfl

/-- Unfolding lemma for `LinearType.arrow`. -/
theorem LinearType.arrow_def (M : MultiType) (L : LinearType) :
    LinearType.arrow M L =
      Quot.liftOn M
        (fun l => Quotient.mk PreLinearType.setoid (.arrow (l.map Quotient.out) L.out))
        (fun _ _ hperm => Quotient.sound <| PreLinearType.Equiv.arrow (hperm.map Quotient.out)
          (List.forall₂_same.mpr fun _ _ => PreLinearType.Equiv.refl _)
          (PreLinearType.Equiv.refl _)) := by rfl

/-- The ground constant `norm` is distinct from every arrow type. -/
theorem LinearType.norm_ne_arrow (M : MultiType) (L : LinearType) :
    LinearType.norm ≠ LinearType.arrow M L := by
  induction M using Quot.ind with
  | _ l =>
    intro h
    have heq : PreLinearType.Equiv .norm (.arrow (l.map Quotient.out) L.out) := Quotient.exact h
    cases heq

/-- Every arrow type is distinct from the ground constant `norm`. -/
theorem LinearType.arrow_ne_norm (M : MultiType) (L : LinearType) :
    LinearType.arrow M L ≠ LinearType.norm := (LinearType.norm_ne_arrow M L).symm

private theorem map_mk_eq_of_forall₂_equiv {xs ys : List PreLinearType}
    (h : List.Forall₂ PreLinearType.Equiv xs ys) :
    xs.map (Quotient.mk PreLinearType.setoid) = ys.map (Quotient.mk PreLinearType.setoid) := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => exact congrArg₂ List.cons (Quotient.sound hxy) ih

/-- Injectivity of the arrow constructor `LinearType.arrow`. -/
@[simp]
theorem LinearType.arrow_inj {M₁ M₂ : MultiType} {L₁ L₂ : LinearType} :
    LinearType.arrow M₁ L₁ = LinearType.arrow M₂ L₂ ↔ M₁ = M₂ ∧ L₁ = L₂ := by
  constructor
  · intro h
    induction M₁ using Quot.ind with
    | _ l₁ =>
      induction M₂ using Quot.ind with
      | _ l₂ =>
        have heq : PreLinearType.Equiv
            (.arrow (l₁.map Quotient.out) L₁.out)
            (.arrow (l₂.map Quotient.out) L₂.out) := Quotient.exact h
        cases heq with
        | @arrow _ ms₁' _ _ _ hperm hrel hl =>
          constructor
          · have hp : ((l₁.map Quotient.out).map (Quotient.mk PreLinearType.setoid)).Perm
                (ms₁'.map (Quotient.mk PreLinearType.setoid)) :=
              hperm.map (Quotient.mk PreLinearType.setoid)
            rw [map_mk_eq_of_forall₂_equiv hrel] at hp
            have hcancel : ∀ l : List LinearType,
                (l.map Quotient.out).map (Quotient.mk PreLinearType.setoid) = l := by
              intro l
              induction l with
              | nil => rfl
              | cons a _ ih => exact congrArg₂ List.cons (Quotient.out_eq a) ih
            rw [hcancel l₁, hcancel l₂] at hp
            exact Quot.sound hp
          · exact (Quotient.out_eq L₁).symm.trans ((Quotient.sound hl).trans (Quotient.out_eq L₂))
  · rintro ⟨rfl, rfl⟩; rfl

/-- Depth of a canonical linear type, lifted from `PreLinearType.depth`. -/
def LinearType.depth : LinearType → ℕ :=
  Quotient.lift PreLinearType.depth (fun _ _ h => PreLinearType.Equiv.depth_eq h)

/-- Unfolding lemma for `LinearType.depth`. -/
theorem LinearType.depth_def :
    LinearType.depth =
      Quotient.lift PreLinearType.depth (fun _ _ h => PreLinearType.Equiv.depth_eq h) := by rfl

/-- Evaluation of `LinearType.depth` on a quotient representative. -/
@[simp] theorem LinearType.depth_mk (t : PreLinearType) :
    LinearType.depth (Quotient.mk PreLinearType.setoid t) = t.depth := by rfl

/-- The depth of `LinearType.norm` is `0`. -/
@[simp] theorem LinearType.depth_norm : LinearType.norm.depth = 0 := PreLinearType.depth_norm

private theorem depth_eq_out_depth (L : LinearType) : L.depth = L.out.depth := by
  conv_lhs => rw [← Quotient.out_eq L]
  exact LinearType.depth_mk L.out

/-- The target of an arrow has strictly smaller depth than the arrow itself. -/
theorem LinearType.depth_lt_arrow_right (M : MultiType) (L : LinearType) :
    L.depth < (LinearType.arrow M L).depth := by
  induction M using Quot.ind with
  | _ l =>
    change L.depth < (PreLinearType.arrow (l.map Quotient.out) L.out).depth
    rw [PreLinearType.depth_arrow, depth_eq_out_depth L]; omega

/-- Every linear type in the argument multi type has strictly smaller depth than the arrow. -/
theorem LinearType.depth_lt_arrow_left {M : MultiType} {L L' : LinearType} (h : L' ∈ M) :
    L'.depth < (LinearType.arrow M L).depth := by
  induction M using Quot.ind with
  | _ l =>
    have hle : L'.out.depth ≤ ((l.map Quotient.out).map PreLinearType.depth).foldr max 0 :=
      le_foldr_max_of_mem (List.mem_map_of_mem (List.mem_map_of_mem h))
    change L'.depth < (PreLinearType.arrow (l.map Quotient.out) L.out).depth
    rw [PreLinearType.depth_arrow, depth_eq_out_depth L']; omega

/-- Every linear type is either `norm` or an arrow `M ⊸ L'`. -/
theorem LinearType.cases (L : LinearType) : L = .norm ∨ ∃ M L', L = .arrow M L' := by
  induction L using Quotient.ind with
  | _ t =>
    cases t with
    | norm => exact Or.inl rfl
    | arrow ms l =>
      refine Or.inr ⟨Multiset.ofList (ms.map (Quotient.mk PreLinearType.setoid)),
        Quotient.mk PreLinearType.setoid l, ?_⟩
      apply Quotient.sound
      refine PreLinearType.Equiv.arrow (List.Perm.refl ms) ?_
        (Quotient.exact (Quotient.out_eq (Quotient.mk PreLinearType.setoid l)).symm)
      induction ms with
      | nil => exact .nil
      | cons a _ ih =>
        exact .cons (Quotient.exact (Quotient.out_eq (Quotient.mk PreLinearType.setoid a)).symm) ih

/-- Case-analysis principle for `LinearType`. -/
theorem LinearType.casesOn {P : LinearType → Prop} (L : LinearType)
    (hnorm : P .norm) (harrow : ∀ (M : MultiType) (L' : LinearType), P (.arrow M L')) : P L := by
  rcases LinearType.cases L with rfl | ⟨M, L', rfl⟩
  · exact hnorm
  · exact harrow M L'

/-- Structural induction principle for `LinearType`, proved by strong induction on depth. -/
theorem LinearType.induction {P : LinearType → Prop} (hnorm : P .norm)
    (harrow : ∀ (M : MultiType) (L : LinearType), (∀ L' ∈ M, P L') → P L → P (.arrow M L)) :
    ∀ L, P L := by
  intro L
  suffices h : ∀ n, ∀ L' : LinearType, L'.depth = n → P L' from h L.depth L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L' hdepth
    rcases LinearType.cases L' with rfl | ⟨M, L'', rfl⟩
    · exact hnorm
    · exact harrow M L''
        (fun A hA => ih A.depth (hdepth ▸ LinearType.depth_lt_arrow_left hA) A rfl)
        (ih L''.depth (hdepth ▸ LinearType.depth_lt_arrow_right M L'') L'' rfl)

/-! ### Generic types and tightness -/

/-- A generic type is either a single linear type or a multi type. -/
inductive GenericType : Type
  | linear (L : LinearType) : GenericType
  | multi (M : MultiType) : GenericType

/-- A generic type is tight if it is `norm` or the singleton multi type `{norm}`. -/
def GenericType.IsTight (T : GenericType) : Prop := T = .linear .norm ∨ T = .multi {.norm}

/-- Unfolding lemma for `GenericType.IsTight`. -/
theorem GenericType.isTight_def :
    GenericType.IsTight = fun T => T = .linear .norm ∨ T = .multi {.norm} := by rfl

/-- Characterization of tightness for a generic type. -/
@[simp] theorem GenericType.isTight_iff (T : GenericType) :
    T.IsTight ↔ T = .linear .norm ∨ T = .multi {.norm} := by rfl

/-- A linear generic type is tight if and only if it is `norm`. -/
theorem GenericType.isTight_linear_iff (L : LinearType) :
    (GenericType.linear L).IsTight ↔ L = .norm := by simp

/-- A multi generic type is tight if and only if it is `{norm}`. -/
theorem GenericType.isTight_multi_iff (M : MultiType) :
    (GenericType.multi M).IsTight ↔ M = {.norm} := by simp

/-! ### Type contexts and permutation equivariance -/

/-- Finitely supported type contexts assigning a multi type to each variable in `V`. -/
abbrev TypeCtx (V : Type u) : Type u := V →₀ MultiType

namespace TypeCtx

variable {V : Type u}

/-- Action of a variable permutation `π` on a type context by domain transport. -/
def perm (π : Equiv.Perm V) (Γ : TypeCtx V) : TypeCtx V := Finsupp.equivMapDomain π Γ

/-- Unfolding lemma for `TypeCtx.perm`. -/
theorem perm_def (π : Equiv.Perm V) (Γ : TypeCtx V) : perm π Γ = Finsupp.equivMapDomain π Γ := by
  rfl

/-- Pointwise evaluation of a permuted type context. -/
@[simp] theorem perm_apply (π : Equiv.Perm V) (Γ : TypeCtx V) (x : V) :
    perm π Γ x = Γ (π.symm x) := Finsupp.equivMapDomain_apply π Γ x

/-- Permuting the empty type context yields the empty type context. -/
@[simp] theorem perm_zero (π : Equiv.Perm V) : perm π (0 : TypeCtx V) = 0 := by ext x; simp

/-- Permutation acts additively on sums of type contexts. -/
@[simp] theorem perm_add (π : Equiv.Perm V) (Γ Δ : TypeCtx V) :
    perm π (Γ + Δ) = perm π Γ + perm π Δ := by ext x; simp

/-- Permutation maps a singleton binding `x : M` to `π x : M`. -/
@[simp] theorem perm_single (π : Equiv.Perm V) (x : V) (M : MultiType) :
    perm π (Finsupp.single x M) = Finsupp.single (π x) M := Finsupp.equivMapDomain_single π x M

/-- Permutation commutes with erasing a variable from a type context. -/
@[simp] theorem perm_erase (π : Equiv.Perm V) (x : V) (Γ : TypeCtx V) :
    perm π (Γ.erase x) = (perm π Γ).erase (π x) := by
  classical
  ext y
  by_cases hy : y = π x
  · subst hy; simp
  · have hsymm : π.symm y ≠ x := fun h => hy (by rw [← h, Equiv.apply_symm_apply])
    simp [Finsupp.erase_ne hy, Finsupp.erase_ne hsymm]

/-- The identity permutation fixes every type context. -/
@[simp] theorem perm_one (Γ : TypeCtx V) : perm 1 Γ = Γ := by ext x; rw [perm_apply]; rfl

/-- Composition law for permutations acting on type contexts. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (Γ : TypeCtx V) :
    perm (π₁ * π₂) Γ = perm π₁ (perm π₂ Γ) := by
  ext x; rw [perm_apply, perm_apply, perm_apply]; rfl

/-- Applying a permutation followed by its inverse recovers the original context. -/
@[simp] theorem perm_symm_perm (π : Equiv.Perm V) (Γ : TypeCtx V) :
    perm π.symm (perm π Γ) = Γ := by ext x; simp

/-- Applying an inverse permutation followed by the permutation recovers the original context. -/
@[simp] theorem perm_perm_symm (π : Equiv.Perm V) (Γ : TypeCtx V) :
    perm π (perm π.symm Γ) = Γ := by ext x; simp

/-- The support of a permuted type context is the image of the original support. -/
theorem support_perm (π : Equiv.Perm V) (Γ : TypeCtx V) :
    (perm π Γ).support = Γ.support.map π.toEmbedding := by
  ext x
  simp only [Finsupp.mem_support_iff, perm_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hx => ⟨π.symm x, hx, Equiv.apply_symm_apply π x⟩,
    fun ⟨_, hy, h⟩ => by subst h; simpa only [Equiv.symm_apply_apply] using hy⟩

/-- Membership in the support of a permuted type context. -/
theorem mem_support_perm_iff (π : Equiv.Perm V) (Γ : TypeCtx V) (x : V) :
    x ∈ (perm π Γ).support ↔ π.symm x ∈ Γ.support := by simp

/-- Swapping two variables `x` and `y` in a type context. -/
def swapVar [DecidableEq V] (x y : V) (Γ : TypeCtx V) : TypeCtx V := perm (Equiv.swap x y) Γ

/-- Unfolding lemma for `TypeCtx.swapVar`. -/
theorem swapVar_def [DecidableEq V] (x y : V) (Γ : TypeCtx V) :
    swapVar x y Γ = perm (Equiv.swap x y) Γ := by rfl

/-- Swapping a variable with itself fixes the type context. -/
@[simp] theorem swapVar_self [DecidableEq V] (x : V) (Γ : TypeCtx V) : swapVar x x Γ = Γ := by
  rw [swapVar_def, Equiv.swap_self]; exact perm_one Γ

/-- Symmetry of variable swapping on type contexts. -/
theorem swapVar_comm [DecidableEq V] (x y : V) (Γ : TypeCtx V) :
    swapVar x y Γ = swapVar y x Γ := by rw [swapVar_def, swapVar_def, Equiv.swap_comm]

/-- Variable swapping is an involution on type contexts. -/
@[simp] theorem swapVar_swapVar [DecidableEq V] (x y : V) (Γ : TypeCtx V) :
    swapVar x y (swapVar x y Γ) = Γ := by
  rw [swapVar_def, swapVar_def, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Pointwise evaluation of a variable-swapped type context. -/
@[simp] theorem swapVar_apply [DecidableEq V] (x y : V) (Γ : TypeCtx V) (z : V) :
    swapVar x y Γ z = Γ (Equiv.swap x y z) := by rw [swapVar_def, perm_apply, Equiv.symm_swap]

/-- Evaluating `swapVar x y Γ` at `x` returns `Γ y`. -/
theorem swapVar_apply_left [DecidableEq V] (x y : V) (Γ : TypeCtx V) : swapVar x y Γ x = Γ y := by
  simp

/-- Evaluating `swapVar x y Γ` at `y` returns `Γ x`. -/
theorem swapVar_apply_right [DecidableEq V] (x y : V) (Γ : TypeCtx V) : swapVar x y Γ y = Γ x := by
  simp

/-- Swapping variables in the empty type context yields the empty type context. -/
@[simp] theorem swapVar_zero [DecidableEq V] (x y : V) : swapVar x y (0 : TypeCtx V) = 0 := by
  rw [swapVar_def, perm_zero]

/-- Variable swapping distributes over sums of type contexts. -/
@[simp] theorem swapVar_add [DecidableEq V] (x y : V) (Γ Δ : TypeCtx V) :
    swapVar x y (Γ + Δ) = swapVar x y Γ + swapVar x y Δ := by
  rw [swapVar_def, perm_add, ← swapVar_def, ← swapVar_def]

/-- Variable swapping on a singleton binding `z : M`. -/
@[simp] theorem swapVar_single [DecidableEq V] (x y z : V) (M : MultiType) :
    swapVar x y (Finsupp.single z M) = Finsupp.single (Equiv.swap x y z) M := by
  rw [swapVar_def, perm_single]

/-- Variable swapping commutes with erasing a variable from a type context. -/
@[simp] theorem swapVar_erase [DecidableEq V] (x y z : V) (Γ : TypeCtx V) :
    swapVar x y (Γ.erase z) = (swapVar x y Γ).erase (Equiv.swap x y z) := by
  rw [swapVar_def, perm_erase, ← swapVar_def]

/-- If `y` is fresh for `Γ`, then swapping `x` with `y` and erasing `y` yields `Γ.erase x`. -/
theorem swapVar_erase_of_notMem_support [DecidableEq V] {x y : V} {Γ : TypeCtx V}
    (hy : y ∉ Γ.support) : (swapVar x y Γ).erase y = Γ.erase x := by
  have hy0 : Γ y = 0 := Finsupp.notMem_support_iff.mp hy
  ext z
  by_cases hzy : z = y
  · subst hzy
    by_cases hyx : z = x
    · subst hyx; simp
    · simp [Finsupp.erase_ne hyx, hy0]
  · by_cases hzx : z = x
    · subst hzx; simp [Finsupp.erase_ne hzy, hy0]
    · simp [Finsupp.erase_ne hzy, Finsupp.erase_ne hzx, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private theorem multiset_add_eq_zero_iff {M₁ M₂ : MultiType} :
    M₁ + M₂ = 0 ↔ M₁ = 0 ∧ M₂ = 0 := by simp [← Multiset.card_eq_zero]

/-- The support of a sum of type contexts is the union of their supports. -/
theorem support_add [DecidableEq V] (Γ Δ : TypeCtx V) :
    (Γ + Δ).support = Γ.support ∪ Δ.support := by
  ext x
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union, ne_eq,
    multiset_add_eq_zero_iff, not_and_or]

/-- A type context is empty if and only if its support is empty. -/
theorem eq_zero_iff_support_empty (Γ : TypeCtx V) : Γ = 0 ↔ Γ.support = ∅ :=
  Finsupp.support_eq_empty.symm

/-- Erasing a variable outside the support of a type context leaves it unchanged. -/
theorem erase_eq_self_of_notMem_support {Γ : TypeCtx V} {x : V} (hx : x ∉ Γ.support) :
    Γ.erase x = Γ := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [Finsupp.notMem_support_iff.mp hx]
  · simp [Finsupp.erase_ne hy]

/-- A sum of two type contexts is empty if and only if both summands are empty. -/
theorem add_eq_zero_iff {Γ Δ : TypeCtx V} : Γ + Δ = 0 ↔ Γ = 0 ∧ Δ = 0 := by
  constructor
  · intro h
    constructor <;> ext x <;>
    · have hx := DFunLike.congr_fun h x
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply,
        multiset_add_eq_zero_iff] at hx
      first | exact hx.1 | exact hx.2
  · rintro ⟨rfl, rfl⟩; simp

end TypeCtx

/-! ### Non-vacuity and separation witnesses -/

/-- There exist distinct linear types separated strictly in depth. -/
theorem exists_distinct_linearTypes : ∃ L₁ L₂ : LinearType, L₁ ≠ L₂ ∧ L₁.depth < L₂.depth :=
  ⟨.norm, .arrow 0 .norm, LinearType.norm_ne_arrow 0 .norm, LinearType.depth_lt_arrow_right 0 .norm⟩

/-- Arrow types with swapped argument pairs are canonically equal. -/
theorem exists_arrow_perm_eq :
    ∃ L₁ L₂ L : LinearType, L₁ ≠ L₂ ∧
      LinearType.arrow ({L₁, L₂} : MultiType) L = LinearType.arrow ({L₂, L₁} : MultiType) L :=
  ⟨.norm, .arrow 0 .norm, .norm, LinearType.norm_ne_arrow 0 .norm,
    congrArg (LinearType.arrow · .norm)
      (Multiset.pair_comm LinearType.norm (LinearType.arrow 0 LinearType.norm))⟩

/-- Both tight and non-tight generic types exist. -/
theorem exists_isTight_and_not_isTight :
    (∃ T : GenericType, T.IsTight) ∧ (∃ T : GenericType, ¬ T.IsTight) :=
  ⟨⟨.linear .norm, Or.inl rfl⟩,
   ⟨.linear (.arrow 0 .norm), by
     rw [GenericType.isTight_linear_iff]
     exact LinearType.arrow_ne_norm 0 .norm⟩⟩

/-- Nonempty type contexts sum with exact union of supports. -/
theorem exists_typeCtx_sum_support :
    ∃ Γ Δ : TypeCtx ℕ, Γ ≠ 0 ∧ Δ ≠ 0 ∧ (Γ + Δ).support = {0, 1} := by
  refine ⟨Finsupp.single 0 ({.norm} : MultiType), Finsupp.single 1 ({.norm} : MultiType),
    ?_, ?_, ?_⟩
  · intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
  · intro h; have h1 := DFunLike.congr_fun h 1; simp at h1
  · ext n
    simp only [TypeCtx.support_add, Finset.mem_union, Finsupp.mem_support_iff,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = 1
      · subst h1; simp
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]

end MultiTypes
