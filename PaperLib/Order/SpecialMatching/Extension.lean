module

public import PaperLib.Order.SpecialMatching.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.SuccPred.Nat

/-!
# Extensions of Bounded Graded Posets by Maximal Partial Special Matchings

This module constructs and characterizes extensions of a bounded `ℕ`-graded poset `P` by a
maximal partial special matching `(F, M)` defined on an upper set `F` of `P`.

## Main declarations

- `Order.IsSpecialMatchingExtension`: definition of a minimal bounded `ℕ`-graded extension
  `(P', M', ι)` of `(P, F, M)` containing `P` as an order-embedded upper set.
- `Order.SpecialMatchingExt`: explicit carrier (`ofP x | dup x`, equivalent to
  `P ⊕ {x : P // x ∉ F}`) for the canonical extension, equipped with canonical `PartialOrder`,
  `BoundedOrder`, `LocallyFiniteOrder`, and `GradeOrder ℕ` instances (plus `GradeMinOrder ℕ` when
  `⊥ ∉ F`).
- `Order.SpecialMatchingExt.incl`, `Order.SpecialMatchingExt.matching`,
  `Order.SpecialMatchingExt.isSpecialMatching_matching`: canonical embedding and extended special
  matching.
- `Order.SpecialMatchingExt.covBy_ofP_ofP_iff`, `Order.SpecialMatchingExt.covBy_dup_dup_iff`,
  `Order.SpecialMatchingExt.covBy_dup_ofP_iff`, `Order.SpecialMatchingExt.not_covBy_ofP_dup`:
  exact five-case characterization of covering relations in `SpecialMatchingExt P F M hM`.
- `Order.SpecialMatchingExt.isSpecialMatchingExtension`,
  `Order.SpecialMatchingExt.orderIsoOfExtension`,
  `Order.SpecialMatchingExt.orderIsoOfExtension_unique`: existence and uniqueness of extensions.
- `Order.orderIsoSpecialMatchingExtOfCovByBot`: abstract graded poset corollary identifying any
  bounded `ℕ`-graded poset `Q` with `⊥ ⋖ u` and a special matching extending a maximal partial
  special matching on `Set.Ici u` with `SpecialMatchingExt (Set.Ici u) F M hM`.
- `Order.SpecialMatchingExt.isThinPoset`: thinness preservation under special matching extension.
- `Order.SpecialMatchingExt.hasUniqueMaxFlipClass`: preservation of unique max-flipclasses when
  every closed interval of `P` has a unique max-flipclass.
-/

@[expose] public section

namespace Order

open Set

/-! ### Definition of Special Matching Extension -/

/-- A poset `P'` with a special matching `M' : P' → P'` and an order embedding `ι : P ↪o P'` is
an extension of `(P, F, M)` if `Set.range ι` is an upper set of `P'`, `M'` agrees with `M` on `F`
under `ι`, and no proper order-connected bounded `M'`-invariant subset contains `Set.range ι`. -/
def IsSpecialMatchingExtension {P P' : Type*} [PartialOrder P] [PartialOrder P']
    (F : UpperSet P) (M : F → F) (ι : P ↪o P') (M' : P' → P') : Prop :=
  IsSpecialMatching M' ∧
  IsUpperSet (Set.range ι) ∧
  (∀ x : F, M' (ι x.1) = ι (M x).1) ∧
  (∀ S : Set P', Set.range ι ⊆ S → S.OrdConnected → (∀ z ∈ S, M' z ∈ S) →
    (∃ b ∈ S, ∀ z ∈ S, b ≤ z) → (∃ t ∈ S, ∀ z ∈ S, z ≤ t) → S = Set.univ)

theorem isSpecialMatchingExtension_def {P P' : Type*} [PartialOrder P] [PartialOrder P']
    {F : UpperSet P} {M : F → F} {ι : P ↪o P'} {M' : P' → P'} :
    IsSpecialMatchingExtension F M ι M' ↔
      IsSpecialMatching M' ∧
      IsUpperSet (Set.range ι) ∧
      (∀ x : F, M' (ι x.1) = ι (M x).1) ∧
      (∀ S : Set P', Set.range ι ⊆ S → S.OrdConnected → (∀ z ∈ S, M' z ∈ S) →
        (∃ b ∈ S, ∀ z ∈ S, b ≤ z) → (∃ t ∈ S, ∀ z ∈ S, z ≤ t) → S = Set.univ) :=
  Iff.rfl

/-- If `(F, M)` is already a total special matching (`F = ⊥`, carrier `Set.univ`), then
`(P, OrderIso.refl P, M)` is itself an extension of `(P, F, M)`. -/
theorem isSpecialMatchingExtension_self {P : Type*} [PartialOrder P]
    {M : (⊥ : UpperSet P) → (⊥ : UpperSet P)} (hM : IsSpecialMatching M) :
    IsSpecialMatchingExtension (⊥ : UpperSet P) M (OrderIso.refl P : P ↪o P)
      (fun x ↦ (M ⟨x, trivial⟩).1) := by
  have hcov : ∀ a b : (⊥ : UpperSet P), a ⋖ b ↔ (a : P) ⋖ (b : P) := fun a b ↦
    ((by simpa [Subtype.range_coe] using (⊥ : UpperSet P).upper.ordConnected :
      (Set.range (OrderEmbedding.subtype (· ∈ ((⊥ : UpperSet P) : Set P)))).OrdConnected
      ).apply_covBy_apply_iff _).symm
  have hM' : IsSpecialMatching (fun x : P ↦ (M ⟨x, trivial⟩).1) := by
    refine ⟨fun x ↦ congrArg Subtype.val (hM.involutive ⟨x, trivial⟩), fun x ↦ ?_,
      fun x y hxy hne ↦ ?_⟩
    · rw [← hcov ⟨(M ⟨x, trivial⟩).1, trivial⟩ ⟨x, trivial⟩,
          ← hcov ⟨x, trivial⟩ ⟨(M ⟨x, trivial⟩).1, trivial⟩]
      exact hM.covBy_or ⟨x, trivial⟩
    · exact hM.map_le_map_of_covBy ((hcov ⟨x, trivial⟩ ⟨y, trivial⟩).mpr hxy)
        fun h ↦ hne (congrArg Subtype.val h)
  have hrange : Set.range (OrderIso.refl P : P ↪o P) = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
  refine ⟨hM', hrange ▸ isUpperSet_univ, fun _ ↦ rfl, fun S hsub _ _ _ _ ↦
    Set.eq_univ_of_univ_subset (hrange ▸ hsub)⟩

/-! ### Explicit Construction `SpecialMatchingExt` -/

/-- The canonical extension of a graded poset `P` by a partial special matching `(F, M)` on an
upper set `F` of `P`. Its elements are `ofP x` for `x ∈ P` and `dup ⟨x, hx⟩` for `x ∉ F`. -/
inductive SpecialMatchingExt (P : Type*) [PartialOrder P] [GradeOrder ℕ P]
    (F : UpperSet P) (M : F → F) (_hM : IsSpecialMatching M) : Type _
  | ofP (x : P)
  | dup (x : {x : P // x ∉ F})

namespace SpecialMatchingExt

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
variable {F : UpperSet P} {M : F → F} {hM : IsSpecialMatching M}

private lemma covBy_iff_lt_and_grade_add_one {Q : Type*} [PartialOrder Q] [GradeOrder ℕ Q]
    {x y : Q} : x ⋖ y ↔ x < y ∧ grade ℕ y = grade ℕ x + 1 := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), Nat.covBy_iff_add_one_eq, eq_comm]

/-- An upper set `F` of an `ℕ`-graded poset inherits `GradeOrder ℕ`. -/
@[instance_reducible]
def upperSetGradeOrder (F : UpperSet P) : GradeOrder ℕ F :=
  GradeOrder.liftRight (OrderEmbedding.subtype (· ∈ (F : Set P)))
    (Subtype.strictMono_coe _) fun _ _ h ↦
    ((by simpa [Subtype.range_coe] using F.upper.ordConnected :
      (Set.range (OrderEmbedding.subtype (· ∈ (F : Set P)))).OrdConnected).apply_covBy_apply_iff
      (OrderEmbedding.subtype (· ∈ (F : Set P)))).mpr h

omit [GradeOrder ℕ P] in
private lemma upperSet_covBy_iff (F : UpperSet P) {u v : F} : u ⋖ v ↔ (u : P) ⋖ (v : P) :=
  ((by simpa [Subtype.range_coe] using F.upper.ordConnected :
    (Set.range (OrderEmbedding.subtype (· ∈ (F : Set P)))).OrdConnected).apply_covBy_apply_iff
    (OrderEmbedding.subtype (· ∈ (F : Set P)))).symm

/-- For `y ≤ z` in `F`, a special matching `M` satisfies `M y ≤ z ∨ M y ≤ M z`. -/
theorem map_le_or_map_le_map (hM : IsSpecialMatching M) {y z : F} (hyz : y ≤ z) :
    (M y : P) ≤ (z : P) ∨ (M y : P) ≤ (M z : P) := by
  let _ : GradeOrder ℕ F := upperSetGradeOrder F
  rcases hM.covBy_or z with hz | hz
  · exact Or.inl (hM.map_le_of_le_of_gradeOrder hyz hz)
  · exact Or.inr (hM.map_le_map_of_le_of_covBy_map_of_gradeOrder hyz hz)

/-- Explicit partial order relation on `SpecialMatchingExt P F M hM`. -/
def leRel (a b : SpecialMatchingExt P F M hM) : Prop :=
  match a, b with
  | .ofP x, .ofP y => x ≤ y
  | .dup x, .dup y => x.1 ≤ y.1
  | .ofP _, .dup _ => False
  | .dup x, .ofP y => x.1 ≤ y ∨ ∃ hy : y ∈ F, x.1 ≤ (M ⟨y, hy⟩).1

instance instPartialOrder : PartialOrder (SpecialMatchingExt P F M hM) where
  le := leRel
  le_refl a := by cases a <;> exact le_rfl
  le_trans a b c hab hbc := by
    cases a with
    | ofP x =>
      cases b with
      | ofP y => cases c with | ofP z => exact hab.trans hbc | dup z => exact False.elim hbc
      | dup y => exact False.elim hab
    | dup x =>
      cases b with
      | ofP y =>
        cases c with
        | ofP z =>
          rcases hab with hxy | ⟨hy, hxMy⟩
          · exact Or.inl (hxy.trans hbc)
          · have hz : z ∈ F := F.upper hbc hy
            rcases map_le_or_map_le_map hM (y := ⟨y, hy⟩) (z := ⟨z, hz⟩) hbc with h | h
            · exact Or.inl (hxMy.trans h)
            · exact Or.inr ⟨hz, hxMy.trans h⟩
        | dup z => exact False.elim hbc
      | dup y =>
        cases c with
        | ofP z =>
          rcases hbc with hyz | ⟨hz, hyMz⟩
          · exact Or.inl (hab.trans hyz)
          · exact Or.inr ⟨hz, hab.trans hyMz⟩
        | dup z => exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b
    · exact congrArg ofP (le_antisymm hab hba)
    · exact False.elim hab
    · exact False.elim hba
    · exact congrArg dup (Subtype.ext (le_antisymm hab hba))

@[simp]
theorem ofP_le_ofP_iff {x y : P} :
    (ofP x : SpecialMatchingExt P F M hM) ≤ ofP y ↔ x ≤ y := Iff.rfl

@[simp]
theorem dup_le_dup_iff {x y : {x : P // x ∉ F}} :
    (dup x : SpecialMatchingExt P F M hM) ≤ dup y ↔ x.1 ≤ y.1 := Iff.rfl

@[simp]
theorem not_ofP_le_dup {x : P} {y : {x : P // x ∉ F}} :
    ¬ ((ofP x : SpecialMatchingExt P F M hM) ≤ dup y) := id

theorem dup_le_ofP_iff {x : {x : P // x ∉ F}} {y : P} :
    (dup x : SpecialMatchingExt P F M hM) ≤ ofP y ↔
      x.1 ≤ y ∨ ∃ hy : y ∈ F, x.1 ≤ (M ⟨y, hy⟩).1 := Iff.rfl

theorem dup_lt_ofP_iff {x : {x : P // x ∉ F}} {y : P} :
    (dup x : SpecialMatchingExt P F M hM) < ofP y ↔
      (dup x : SpecialMatchingExt P F M hM) ≤ ofP y :=
  ⟨LT.lt.le, fun h ↦ lt_of_le_of_ne h (by simp)⟩

/-- Canonical order embedding `P ↪o SpecialMatchingExt P F M hM`. -/
def incl : P ↪o SpecialMatchingExt P F M hM where
  toFun := ofP
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem incl_apply (x : P) : incl (hM := hM) x = ofP x := rfl

/-- The range of `incl` is an upper set of `SpecialMatchingExt P F M hM`. -/
theorem isUpperSet_range_incl : IsUpperSet (Set.range (incl (hM := hM))) := by
  rintro _ b hab ⟨x, rfl⟩
  cases b with
  | ofP y => exact ⟨y, rfl⟩
  | dup y => exact False.elim hab

/-- Rank function on `SpecialMatchingExt P F M hM`: `grade ℕ x + 1` on `ofP x` and
`grade ℕ x.1` on `dup x`. -/
def extGrade : SpecialMatchingExt P F M hM → ℕ
  | .ofP x => grade ℕ x + 1
  | .dup x => grade ℕ x.1

@[simp]
theorem extGrade_ofP (x : P) : extGrade (ofP x : SpecialMatchingExt P F M hM) = grade ℕ x + 1 := rfl

@[simp]
theorem extGrade_dup (x : {x : P // x ∉ F}) :
    extGrade (dup x : SpecialMatchingExt P F M hM) = grade ℕ x.1 := rfl

/-- `extGrade` is strictly monotone on `SpecialMatchingExt P F M hM`. -/
theorem extGrade_strictMono : StrictMono (extGrade (hM := hM)) := by
  intro a b hab
  cases a with
  | ofP x =>
    cases b with
    | ofP y =>
      have hxy : x < y := lt_of_le_of_ne hab.le fun h ↦ hab.ne (congrArg ofP h)
      exact Nat.add_lt_add_right (grade_strictMono hxy) 1
    | dup y => exact False.elim hab.le
  | dup x =>
    cases b with
    | ofP y =>
      rcases hab.le with hxy | ⟨hy, hxMy⟩
      · exact Nat.lt_succ_of_le (grade_mono hxy)
      · have hne : x.1 ≠ (M ⟨y, hy⟩).1 := fun h ↦ x.2 (h ▸ (M ⟨y, hy⟩).2)
        have hgx : grade ℕ x.1 < grade ℕ (M ⟨y, hy⟩).1 :=
          grade_strictMono (lt_of_le_of_ne hxMy hne)
        rcases hM.covBy_or ⟨y, hy⟩ with hcov | hcov
        · have h1 : grade ℕ y = grade ℕ (M ⟨y, hy⟩).1 + 1 :=
            (covBy_iff_lt_and_grade_add_one.mp ((upperSet_covBy_iff F).mp hcov)).2
          simp only [extGrade]; omega
        · have h1 : grade ℕ (M ⟨y, hy⟩).1 = grade ℕ y + 1 :=
            (covBy_iff_lt_and_grade_add_one.mp ((upperSet_covBy_iff F).mp hcov)).2
          simp only [extGrade]; omega
    | dup y =>
      have hxy : x.1 < y.1 := lt_of_le_of_ne hab.le fun h ↦ hab.ne (congrArg dup (Subtype.ext h))
      exact grade_strictMono hxy

/-- Covering relations inside `P` are preserved and reflected by `ofP`. -/
theorem covBy_ofP_ofP_iff {x y : P} :
    (ofP x : SpecialMatchingExt P F M hM) ⋖ ofP y ↔ x ⋖ y :=
  isUpperSet_range_incl.ordConnected.apply_covBy_apply_iff incl

/-- Covering relations inside the duplicate copy `P \ F` coincide with covering relations in `P`. -/
theorem covBy_dup_dup_iff {x y : {x : P // x ∉ F}} :
    (dup x : SpecialMatchingExt P F M hM) ⋖ dup y ↔ x.1 ⋖ y.1 := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne h.le fun heq ↦ h.ne (congrArg dup (Subtype.ext heq)),
      fun z hxz hzy ↦ ?_⟩
    have hz : z ∉ F := fun hzF ↦ y.2 (F.upper hzy.le hzF)
    exact h.2 (lt_of_le_of_ne hxz.le fun heq ↦ hxz.ne (by cases heq; rfl))
      (lt_of_le_of_ne hzy.le fun heq ↦ hzy.ne (by cases heq; rfl) :
        (dup ⟨z, hz⟩ : SpecialMatchingExt P F M hM) < dup y)
  · intro h
    refine ⟨lt_of_le_of_ne h.le fun heq ↦ h.ne (by cases heq; rfl), fun w hxw hwy ↦ ?_⟩
    cases w with
    | ofP z => exact False.elim hwy.le
    | dup z =>
      have h1 : x.1 < z.1 := lt_of_le_of_ne hxw.le fun heq ↦ hxw.ne (congrArg dup (Subtype.ext heq))
      have h2 : z.1 < y.1 := lt_of_le_of_ne hwy.le fun heq ↦ hwy.ne (congrArg dup (Subtype.ext heq))
      exact h.2 h1 h2

/-- No element of `P` is covered by a duplicate in `P \ F`. -/
theorem not_covBy_ofP_dup {x : P} {y : {x : P // x ∉ F}} :
    ¬ ((ofP x : SpecialMatchingExt P F M hM) ⋖ dup y) := fun h ↦ False.elim h.le

/-- Every duplicate `dup x` is covered by `ofP x.1`. -/
theorem covBy_dup_ofP_self (x : {x : P // x ∉ F}) :
    (dup x : SpecialMatchingExt P F M hM) ⋖ ofP x.1 := by
  refine ⟨dup_lt_ofP_iff.mpr (Or.inl le_rfl), fun w hxw hwx ↦ ?_⟩
  have h1 := extGrade_strictMono hxw
  have h2 := extGrade_strictMono hwx
  simp only [extGrade] at h1 h2
  omega

/-- Exact characterization of cross-layer covering relations `dup x ⋖ ofP y`. -/
theorem covBy_dup_ofP_iff {x : {x : P // x ∉ F}} {y : P} :
    (dup x : SpecialMatchingExt P F M hM) ⋖ ofP y ↔
      x.1 = y ∨ ∃ hy : y ∈ F, y ⋖ (M ⟨y, hy⟩).1 ∧ x.1 ⋖ (M ⟨y, hy⟩).1 := by
  let _ : GradeOrder ℕ F := upperSetGradeOrder F
  constructor
  · intro h
    rcases h.le with hxy | ⟨hy, hxMy⟩
    · rcases hxy.eq_or_lt with heq | hlt
      · exact Or.inl heq
      · exfalso
        exact h.2 (dup_lt_ofP_iff.mpr (Or.inl le_rfl))
          (lt_of_le_of_ne hlt.le fun heq ↦ hlt.ne (by cases heq; rfl) :
            (ofP x.1 : SpecialMatchingExt P F M hM) < ofP y)
    · right
      rcases hM.covBy_or ⟨y, hy⟩ with hMy | hyM
      · exfalso
        have hMy' : (M ⟨y, hy⟩).1 ⋖ y := (upperSet_covBy_iff F).mp hMy
        have hne : x.1 ≠ (M ⟨y, hy⟩).1 := fun heq ↦ x.2 (heq ▸ (M ⟨y, hy⟩).2)
        have hlt : x.1 < y := (lt_of_le_of_ne hxMy hne).trans hMy'.lt
        exact h.2 (dup_lt_ofP_iff.mpr (Or.inl le_rfl))
          (lt_of_le_of_ne hlt.le fun heq ↦ hlt.ne (by cases heq; rfl) :
            (ofP x.1 : SpecialMatchingExt P F M hM) < ofP y)
      · refine ⟨hy, (upperSet_covBy_iff F).mp hyM, ?_⟩
        have hne : x.1 ≠ (M ⟨y, hy⟩).1 := fun heq ↦ x.2 (heq ▸ (M ⟨y, hy⟩).2)
        have hlt : x.1 < (M ⟨y, hy⟩).1 := lt_of_le_of_ne hxMy hne
        obtain ⟨z, hxz, hzM⟩ := exists_le_covBy_of_lt_of_gradeOrder hlt
        rcases hxz.eq_or_lt with rfl | hxz_lt
        · exact hzM
        · exfalso
          by_cases hzF : z ∈ F
          · have hMy_cov : M (M ⟨y, hy⟩) ⋖ M ⟨y, hy⟩ := by rwa [hM.involutive]
            have hzM' : (⟨z, hzF⟩ : F) ⋖ M ⟨y, hy⟩ := (upperSet_covBy_iff F).mpr hzM
            have hne_zy : (⟨z, hzF⟩ : F) ≠ ⟨y, hy⟩ := by
              intro heq
              have hzy_eq : z = y := congrArg Subtype.val heq
              have hxy' : x.1 < y := hzy_eq ▸ hxz_lt
              exact h.2 (dup_lt_ofP_iff.mpr (Or.inl le_rfl))
                (lt_of_le_of_ne hxy'.le fun h0 ↦ hxy'.ne (by cases h0; rfl) :
                  (ofP x.1 : SpecialMatchingExt P F M hM) < ofP y)
            have hMz_cov : M ⟨z, hzF⟩ ⋖ ⟨z, hzF⟩ := by
              rcases hM.covBy_or ⟨z, hzF⟩ with hz' | hz'
              · exact hz'
              · have heq := hM.map_eq_of_covBy_of_covBy_map_of_map_covBy hzM' hz' hMy_cov
                exact (hne_zy (hM.injective heq)).elim
            have hMz_lt_y : (M ⟨z, hzF⟩).1 < y := by
              have hle := hM.map_lt_map_of_covBy hzM' (fun heq ↦ asymm hMz_cov.lt (heq ▸ hzM'.lt))
              rwa [hM.involutive] at hle
            exact h.2 (dup_lt_ofP_iff.mpr (Or.inr ⟨(M ⟨z, hzF⟩).2, by
                rw [show (M (M ⟨z, hzF⟩)).1 = z from congrArg Subtype.val (hM.involutive _)]
                exact hxz_lt.le⟩))
              (lt_of_le_of_ne hMz_lt_y.le fun h0 ↦ hMz_lt_y.ne (by cases h0; rfl) :
                (ofP (M ⟨z, hzF⟩).1 : SpecialMatchingExt P F M hM) < ofP y)
          · exact h.2 (lt_of_le_of_ne hxz_lt.le fun h0 ↦ hxz_lt.ne (by cases h0; rfl))
              (dup_lt_ofP_iff.mpr (Or.inr ⟨hy, hzM.le⟩) :
                (dup ⟨z, hzF⟩ : SpecialMatchingExt P F M hM) < ofP y)
  · rintro (heq | ⟨hy, hyM, hxM⟩)
    · subst heq; exact covBy_dup_ofP_self x
    · refine ⟨dup_lt_ofP_iff.mpr (Or.inr ⟨hy, hxM.le⟩), fun w hxw hwy ↦ ?_⟩
      have h1 := extGrade_strictMono hxw
      have h2 := extGrade_strictMono hwy
      have hg1 := (covBy_iff_lt_and_grade_add_one.mp hyM).2
      have hg2 := (covBy_iff_lt_and_grade_add_one.mp hxM).2
      simp only [extGrade] at h1 h2
      omega

instance instGradeOrder : GradeOrder ℕ (SpecialMatchingExt P F M hM) where
  grade := extGrade
  grade_strictMono := extGrade_strictMono
  covBy_grade a b hab := by
    cases a with
    | ofP x =>
      cases b with
      | ofP y =>
        rw [Nat.covBy_iff_add_one_eq]
        have hxy := (covBy_iff_lt_and_grade_add_one.mp (covBy_ofP_ofP_iff.mp hab)).2
        simp only [extGrade]; omega
      | dup y => exact (not_covBy_ofP_dup hab).elim
    | dup x =>
      cases b with
      | ofP y =>
        rw [Nat.covBy_iff_add_one_eq]
        rcases covBy_dup_ofP_iff.mp hab with rfl | ⟨hy, hyM, hxM⟩
        · simp [extGrade]
        · have h1 := (covBy_iff_lt_and_grade_add_one.mp hyM).2
          have h2 := (covBy_iff_lt_and_grade_add_one.mp hxM).2
          simp only [extGrade]; omega
      | dup y =>
        rw [Nat.covBy_iff_add_one_eq]
        have hxy := (covBy_iff_lt_and_grade_add_one.mp (covBy_dup_dup_iff.mp hab)).2
        simp only [extGrade]; omega

@[simp]
theorem grade_ofP (x : P) :
    grade ℕ (ofP x : SpecialMatchingExt P F M hM) = grade ℕ x + 1 := rfl

@[simp]
theorem grade_dup (x : {x : P // x ∉ F}) :
    grade ℕ (dup x : SpecialMatchingExt P F M hM) = grade ℕ x.1 := rfl

/-- When `P` is bounded, `SpecialMatchingExt P F M hM` is a bounded order with bottom `ofP ⊥` when
`⊥ ∈ F` (`dup ⟨⊥, h⟩` when `⊥ ∉ F`) and top `ofP ⊤`. -/
noncomputable instance instBoundedOrder [BoundedOrder P] :
    BoundedOrder (SpecialMatchingExt P F M hM) where
  top := ofP ⊤
  le_top a := by cases a <;> [exact le_top; exact Or.inl le_top]
  bot := by
    classical
    exact if h : (⊥ : P) ∈ F then ofP ⊥ else dup ⟨⊥, h⟩
  bot_le a := by
    classical
    split_ifs with h
    · cases a with
      | ofP x => exact bot_le
      | dup x => exact (x.2 (F.upper bot_le h)).elim
    · cases a <;> [exact Or.inl bot_le; exact bot_le]

@[simp]
theorem top_def [BoundedOrder P] : (⊤ : SpecialMatchingExt P F M hM) = ofP ⊤ := rfl

@[simp]
theorem bot_of_mem [BoundedOrder P] (h : (⊥ : P) ∈ F) :
    (⊥ : SpecialMatchingExt P F M hM) = ofP ⊥ := by
  classical
  change (if h' : (⊥ : P) ∈ F then ofP ⊥ else dup ⟨⊥, h'⟩) = ofP ⊥
  simp [h]

@[simp]
theorem bot_of_notMem [BoundedOrder P] (h : (⊥ : P) ∉ F) :
    (⊥ : SpecialMatchingExt P F M hM) = dup ⟨⊥, h⟩ := by
  classical
  change (if h' : (⊥ : P) ∈ F then ofP ⊥ else dup ⟨⊥, h'⟩) = dup ⟨⊥, h⟩
  simp [h]

/-- When `P` is locally finite, `SpecialMatchingExt P F M hM` is locally finite. -/
noncomputable instance instLocallyFiniteOrder [LocallyFiniteOrder P] :
    LocallyFiniteOrder (SpecialMatchingExt P F M hM) := by
  classical
  refine LocallyFiniteOrder.ofFiniteIcc fun a b ↦ ?_
  cases a with
  | ofP x =>
    cases b with
    | ofP y =>
      refine ((Set.finite_Icc x y).image ofP).subset ?_
      rintro (z | z) ⟨hxz, hzy⟩
      · exact ⟨z, ⟨hxz, hzy⟩, rfl⟩
      · exact False.elim hxz
    | dup y =>
      have : Set.Icc (ofP x : SpecialMatchingExt P F M hM) (dup y) = ∅ := by
        ext (z | z)
        · simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
          intro _; exact not_ofP_le_dup
        · simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
          intro h; exact False.elim h
      rw [this]; exact Set.finite_empty
  | dup x =>
    cases b with
    | ofP y =>
      let B : Set P := Set.Icc x.1 y ∪ if hy : y ∈ F then Set.Icc x.1 (M ⟨y, hy⟩).1 else ∅
      have hBfin : B.Finite := by
        refine (Set.finite_Icc x.1 y).union ?_
        split_ifs
        · exact Set.finite_Icc x.1 _
        · exact Set.finite_empty
      let B' : Set P := B ∪ (fun w : F ↦ (M w).1) '' {w : F | w.1 ∈ B}
      have hB'fin : B'.Finite :=
        hBfin.union ((hBfin.preimage Subtype.val_injective.injOn).image _)
      have hfin_ofP : (ofP '' B' : Set (SpecialMatchingExt P F M hM)).Finite := hB'fin.image ofP
      have hfin_dup : ((dup : {z : P // z ∉ F} → SpecialMatchingExt P F M hM) ''
          {z : {z : P // z ∉ F} | z.1 ∈ B}).Finite :=
        (hBfin.preimage Subtype.val_injective.injOn).image dup
      refine (hfin_ofP.union hfin_dup).subset ?_
      rintro (z | z) ⟨hxz, hzy⟩
      · left
        refine ⟨z, ?_, rfl⟩
        rcases hxz with hxz' | ⟨hzF, hxMz⟩
        · exact Or.inl (Or.inl ⟨hxz', hzy⟩)
        · right
          have hy : y ∈ F := F.upper hzy hzF
          have hMzB : (M ⟨z, hzF⟩).1 ∈ B := by
            rcases map_le_or_map_le_map hM (y := ⟨z, hzF⟩) (z := ⟨y, hy⟩) hzy with h1 | h1
            · exact Or.inl ⟨hxMz, h1⟩
            · exact Or.inr (by simp [hy, hxMz, h1])
          exact ⟨M ⟨z, hzF⟩, hMzB, congrArg Subtype.val (hM.involutive ⟨z, hzF⟩)⟩
      · right
        refine ⟨z, ?_, rfl⟩
        have hxz' : x.1 ≤ z.1 := dup_le_dup_iff.mp hxz
        rcases hzy with hzy' | ⟨hy, hzMy⟩
        · exact Or.inl ⟨hxz', hzy'⟩
        · exact Or.inr (by simp [hy, hxz', hzMy])
    | dup y =>
      have hfin : ({z : {z : P // z ∉ F} | z.1 ∈ Set.Icc x.1 y.1}).Finite :=
        (Set.finite_Icc x.1 y.1).preimage Subtype.val_injective.injOn
      refine (hfin.image dup).subset ?_
      rintro (z | z) ⟨hxz, hzy⟩
      · exact False.elim hzy
      · exact ⟨z, ⟨hxz, hzy⟩, rfl⟩

/-- The canonical extended special matching on `SpecialMatchingExt P F M hM`. -/
noncomputable def matching : SpecialMatchingExt P F M hM → SpecialMatchingExt P F M hM
  | .ofP x => by
      classical
      exact if hx : x ∈ F then ofP (M ⟨x, hx⟩).1 else dup ⟨x, hx⟩
  | .dup x => ofP x.1

theorem matching_ofP_of_mem {x : P} (hx : x ∈ F) :
    matching (ofP x : SpecialMatchingExt P F M hM) = ofP (M ⟨x, hx⟩).1 := by
  classical
  simp [matching, hx]

theorem matching_ofP_of_notMem {x : P} (hx : x ∉ F) :
    matching (ofP x : SpecialMatchingExt P F M hM) = dup ⟨x, hx⟩ := by
  classical
  simp [matching, hx]

@[simp]
theorem matching_dup (x : {x : P // x ∉ F}) :
    matching (dup x : SpecialMatchingExt P F M hM) = ofP x.1 := rfl

/-- `SpecialMatchingExt.matching` is a special matching of `SpecialMatchingExt P F M hM`. -/
theorem isSpecialMatching_matching : IsSpecialMatching (matching (hM := hM)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    cases a with
    | ofP x =>
      by_cases hx : x ∈ F
      · rw [matching_ofP_of_mem hx, matching_ofP_of_mem (M ⟨x, hx⟩).2]
        exact congrArg ofP (congrArg Subtype.val (hM.involutive ⟨x, hx⟩))
      · rw [matching_ofP_of_notMem hx, matching_dup]
    | dup x => rw [matching_dup, matching_ofP_of_notMem x.2]
  · intro a
    cases a with
    | ofP x =>
      by_cases hx : x ∈ F
      · rw [matching_ofP_of_mem hx, covBy_ofP_ofP_iff, covBy_ofP_ofP_iff]
        exact (hM.covBy_or ⟨x, hx⟩).imp (upperSet_covBy_iff F).mp (upperSet_covBy_iff F).mp
      · rw [matching_ofP_of_notMem hx]; exact Or.inl (covBy_dup_ofP_self ⟨x, hx⟩)
    | dup x => rw [matching_dup]; exact Or.inr (covBy_dup_ofP_self x)
  · intro a b hab hne
    cases a with
    | ofP x =>
      cases b with
      | ofP y =>
        have hxy : x ⋖ y := covBy_ofP_ofP_iff.mp hab
        by_cases hx : x ∈ F
        · have hy : y ∈ F := F.upper hxy.le hx
          rw [matching_ofP_of_mem hx, matching_ofP_of_mem hy]
          rw [matching_ofP_of_mem hx] at hne
          exact hM.map_le_map_of_covBy
            ((upperSet_covBy_iff F (u := ⟨x, hx⟩) (v := ⟨y, hy⟩)).mpr hxy)
            fun h ↦ hne (congrArg (fun w : F ↦ (ofP w.1 : SpecialMatchingExt P F M hM)) h)
        · rw [matching_ofP_of_notMem hx]
          by_cases hy : y ∈ F
          · rw [matching_ofP_of_mem hy]
            exact Or.inr ⟨(M ⟨y, hy⟩).2, by
              rw [show (M (M ⟨y, hy⟩)).1 = y from congrArg Subtype.val (hM.involutive _)]
              exact hxy.le⟩
          · rw [matching_ofP_of_notMem hy]; exact hxy.le
      | dup y => exact (not_covBy_ofP_dup hab).elim
    | dup x =>
      cases b with
      | ofP y =>
        rw [matching_dup]
        rcases covBy_dup_ofP_iff.mp hab with heq | ⟨hy, _, hxM⟩
        · exact (hne (by rw [matching_dup, heq])).elim
        · rw [matching_ofP_of_mem hy]; exact hxM.le
      | dup y => rw [matching_dup, matching_dup]; exact (covBy_dup_dup_iff.mp hab).le

/-- Existence part of Theorem `est`: `(SpecialMatchingExt P F M hM, incl, matching)` is a
special matching extension of `(P, F, M)`. -/
theorem isSpecialMatchingExtension :
    IsSpecialMatchingExtension F M (incl (hM := hM)) (matching (hM := hM)) := by
  refine ⟨isSpecialMatching_matching, isUpperSet_range_incl,
    fun x ↦ matching_ofP_of_mem x.2, fun S hsub _ hinv _ _ ↦ ?_⟩
  ext a
  simp only [Set.mem_univ, iff_true]
  cases a with
  | ofP x => exact hsub ⟨x, rfl⟩
  | dup x =>
    have hm : matching (ofP x.1 : SpecialMatchingExt P F M hM) ∈ S := hinv _ (hsub ⟨x.1, rfl⟩)
    rwa [matching_ofP_of_notMem x.2] at hm

/-! ### Uniqueness of Special Matching Extensions -/

section Uniqueness

variable {P' : Type*} [BoundedOrder P] [PartialOrder P'] [BoundedOrder P'] [GradeOrder ℕ P']

omit [GradeOrder ℕ P] [BoundedOrder P] [BoundedOrder P'] in
/-- Helper: given `u ∉ F` with `ι u ⋖ M' (ι u)`, extending `F` by `Set.Ici u` contradicts
maximality of `(F, M)`. -/
private lemma contradiction_of_covBy_map_notMem (hMax : IsMaximalPartialSpecialMatching F M)
    {ι : P ↪o P'} {M' : P' → P'} (hM' : IsSpecialMatching M') (hUp : IsUpperSet (Set.range ι))
    (hAgree : ∀ x : F, M' (ι x.1) = ι (M x).1)
    {u : P} (hu : u ∉ F) (hu_cov : ι u ⋖ M' (ι u)) : False := by
  classical
  let F' : UpperSet P := ⟨(F : Set P) ∪ Set.Ici u, F.upper.union (IsUpperSet.Ici u)⟩
  have hF_ssub : (F : Set P) ⊂ (F' : Set P) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, fun heq ↦ hu ?_⟩
    change u ∈ (F : Set P); rw [heq]; exact Or.inr le_rfl
  have hinv : ∀ x : F', M' (ι x.1) ∈ ι '' (F' : Set P) := fun x ↦ by
    rcases x.2 with hxF | hux
    · exact ⟨(M ⟨x.1, hxF⟩).1, Or.inl (M ⟨x.1, hxF⟩).2, (hAgree ⟨x.1, hxF⟩).symm⟩
    · have hle : ι u ≤ M' (ι x.1) := hM'.le_map_of_le_of_gradeOrder (ι.monotone hux) hu_cov
      obtain ⟨y, hy⟩ := hUp hle ⟨u, rfl⟩
      exact ⟨y, Or.inr (ι.le_iff_le.mp (hy ▸ hle)), hy⟩
  have hord : (ι '' (F' : Set P)).OrdConnected := by
    have : IsUpperSet (ι '' (F' : Set P)) := by
      rintro _ b hab ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := hUp hab ⟨a, rfl⟩
      exact ⟨c, F'.upper (ι.le_iff_le.mp hab) ha, rfl⟩
    exact this.ordConnected
  have hM'res := hM'.restrict_of_ordConnected hord (by rintro _ ⟨x, hx, rfl⟩; exact hinv ⟨x, hx⟩)
  let e : F' ≃o (ι '' (F' : Set P)) :=
    { toFun := fun x ↦ ⟨ι x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x ↦ Subtype.ext (ι.injective (Classical.choose_spec
        (⟨x.1, x.2, rfl⟩ : ι x.1 ∈ ι '' (F' : Set P))).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
      map_rel_iff' := fun {a b} ↦ ι.le_iff_le }
  let M'' : F' → F' := fun x ↦ e.symm ⟨M' (ι x.1), hinv x⟩
  refine hMax.2 F' hF_ssub M'' (hM'res.conj e.symm) fun x ↦ ?_
  have h1 : (e (M'' ⟨x.1, hF_ssub.1 x.2⟩)).1 = M' (ι x.1) := by simp [M'', e.apply_symm_apply]
  exact ι.injective (by simpa [e] using h1.trans (hAgree x))

omit [GradeOrder ℕ P] [BoundedOrder P] [BoundedOrder P'] in
/-- In any extension `(P', ι, M')` of a maximal partial special matching `(F, M)`, every `w ∉ F`
satisfies `M' (ι w) ⋖ ι w` and `M' (ι w) ∉ Set.range ι`. -/
theorem extension_map_covBy_and_notMem_range
    (hMax : IsMaximalPartialSpecialMatching F M)
    {ι : P ↪o P'} {M' : P' → P'} (hExt : IsSpecialMatchingExtension F M ι M')
    {w : P} (hw : w ∉ F) : M' (ι w) ⋖ ι w ∧ M' (ι w) ∉ Set.range ι := by
  rcases hExt with ⟨hM', hUp, hAgree, _⟩
  have hdown : M' (ι w) ⋖ ι w :=
    (hM'.covBy_or (ι w)).resolve_right (contradiction_of_covBy_map_notMem hMax hM' hUp hAgree hw)
  refine ⟨hdown, fun ⟨u, hu⟩ ↦ ?_⟩
  have hu_notF : u ∉ F := fun huF ↦ by
    have h1 := hAgree ⟨u, huF⟩; rw [hu, hM'.involutive] at h1
    exact hw (ι.injective h1 ▸ (M ⟨u, huF⟩).2)
  exact contradiction_of_covBy_map_notMem hMax hM' hUp hAgree hu_notF
    (by rw [hu, hM'.involutive]; exact hdown)

omit [GradeOrder ℕ P] in
/-- In any extension `(P', ι, M')` of a maximal partial special matching `(F, M)` on a proper
upper set (`⊥ ∉ F`), `M' (ι ⊥) = ⊥` and every `z ∉ Set.range ι` satisfies `z ⋖ M' z` and
`M' z ∈ Set.range ι`. -/
theorem extension_structure_outside
    (hMax : IsMaximalPartialSpecialMatching F M) (hbot : (⊥ : P) ∉ F)
    {ι : P ↪o P'} {M' : P' → P'} (hExt : IsSpecialMatchingExtension F M ι M') :
    M' (ι ⊥) = ⊥ ∧ ∀ z : P', z ∉ Set.range ι → z ⋖ M' z ∧ M' z ∈ Set.range ι := by
  have hbot_cov : M' (ι ⊥) ⋖ ι ⊥ := (extension_map_covBy_and_notMem_range hMax hExt hbot).1
  rcases hExt with ⟨hM', hUp, _, hMin⟩
  have hbot_eq : M' (ι ⊥) = ⊥ := by
    have hS : Set.Ici (M' (ι ⊥)) = Set.univ := by
      refine hMin (Set.Ici (M' (ι ⊥)))
        (fun _ ⟨x, hx⟩ ↦ hx ▸ hbot_cov.le.trans (ι.monotone bot_le))
        Set.ordConnected_Ici
        (fun z hz ↦ hM'.le_map_of_le_of_gradeOrder hz (by rwa [hM'.involutive]))
        ⟨M' (ι ⊥), le_rfl, fun _ hz ↦ hz⟩ ⟨⊤, le_top, fun _ _ ↦ le_top⟩
    have hmem : (⊥ : P') ∈ Set.Ici (M' (ι ⊥)) := by rw [hS]; trivial
    exact le_antisymm hmem bot_le
  refine ⟨hbot_eq, fun z hz ↦ ?_⟩
  have hup : z ⋖ M' z := (hM'.covBy_or z).resolve_left fun hdown ↦ by
    have h1 : M' (⊥ : P') ≤ z := hM'.map_le_of_le_of_gradeOrder bot_le hdown
    rw [← hbot_eq, hM'.involutive] at h1
    exact hz (hUp h1 ⟨⊥, rfl⟩)
  have hmem : M' z ∈ Set.range ι := by
    have h1 := hM'.map_le_map_of_le_of_covBy_map_of_gradeOrder (x := ⊥) (y := z) bot_le hup
    rw [← hbot_eq, hM'.involutive] at h1
    exact hUp h1 ⟨⊥, rfl⟩
  exact ⟨hup, hmem⟩

/-- Uniqueness part of Theorem `est`: any extension `(P', ι, M')` of a maximal partial special
matching `(F, M)` is canonically order-isomorphic to
`SpecialMatchingExt P F M hMax.isSpecialMatching`. -/
noncomputable def orderIsoOfExtension
    (hMax : IsMaximalPartialSpecialMatching F M)
    {ι : P ↪o P'} {M' : P' → P'} (hExt : IsSpecialMatchingExtension F M ι M') :
    SpecialMatchingExt P F M hMax.isSpecialMatching ≃o P' := by
  classical
  have hM : IsSpecialMatching M := hMax.isSpecialMatching
  have hM' : IsSpecialMatching M' := hExt.1
  have hUp : IsUpperSet (Set.range ι) := hExt.2.1
  have hAgree : ∀ x : F, M' (ι x.1) = ι (M x).1 := hExt.2.2.1
  have hDown : ∀ (x : P), x ∉ F → M' (ι x) ⋖ ι x ∧ M' (ι x) ∉ Set.range ι := fun x hx ↦
    extension_map_covBy_and_notMem_range hMax hExt hx
  let toFun : SpecialMatchingExt P F M hM → P'
    | .ofP x => ι x
    | .dup x => M' (ι x.1)
  have hcov_ι : ∀ a b : P, ι a ⋖ ι b ↔ a ⋖ b := fun a b ↦ hUp.ordConnected.apply_covBy_apply_iff ι
  have hinj : Function.Injective toFun := by
    intro a b hab
    cases a with
    | ofP x =>
      cases b with
      | ofP y => exact congrArg ofP (ι.injective hab)
      | dup y => exact ((hDown y.1 y.2).2 ⟨x, hab⟩).elim
    | dup x =>
      cases b with
      | ofP y => exact ((hDown x.1 x.2).2 ⟨y, hab.symm⟩).elim
      | dup y => exact congrArg dup (Subtype.ext (ι.injective (hM'.injective hab)))
  have hsurj : Function.Surjective toFun := by
    by_cases hbot : (⊥ : P) ∈ F
    · have hS : Set.range ι = Set.univ := by
        refine hExt.2.2.2 (Set.range ι) Subset.rfl hUp.ordConnected ?_
          ⟨ι ⊥, ⟨⊥, rfl⟩, ?_⟩ ⟨ι ⊤, ⟨⊤, rfl⟩, ?_⟩
        · rintro _ ⟨x, rfl⟩
          exact ⟨(M ⟨x, F.upper bot_le hbot⟩).1, (hAgree ⟨x, F.upper bot_le hbot⟩).symm⟩
        · rintro _ ⟨x, rfl⟩; exact ι.monotone bot_le
        · rintro _ ⟨x, rfl⟩; exact ι.monotone le_top
      intro z
      have hz : z ∈ Set.range ι := by rw [hS]; trivial
      obtain ⟨x, rfl⟩ := hz
      exact ⟨ofP x, rfl⟩
    · have hOut := extension_structure_outside hMax hbot hExt
      intro z
      by_cases hz : z ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hz; exact ⟨ofP x, rfl⟩
      · obtain ⟨x, hx⟩ := (hOut.2 z hz).2
        have hx_notF : x ∉ F := fun hxF ↦ by
          have h1 := hAgree ⟨x, hxF⟩; rw [hx, hM'.involutive] at h1
          exact hz ⟨(M ⟨x, hxF⟩).1, h1.symm⟩
        exact ⟨dup ⟨x, hx_notF⟩, by change M' (ι x) = z; rw [hx, hM'.involutive]⟩
  have hcov_iff : ∀ a b : SpecialMatchingExt P F M hM, a ⋖ b ↔ toFun a ⋖ toFun b := by
    intro a b
    cases a with
    | ofP x =>
      cases b with
      | ofP y => exact covBy_ofP_ofP_iff.trans (hcov_ι x y).symm
      | dup y =>
        exact ⟨fun h ↦ (not_covBy_ofP_dup h).elim,
          fun h ↦ ((hDown y.1 y.2).2 (hUp h.le ⟨x, rfl⟩)).elim⟩
    | dup x =>
      cases b with
      | dup y =>
        rw [covBy_dup_dup_iff]
        change x.1 ⋖ y.1 ↔ M' (ι x.1) ⋖ M' (ι y.1)
        have hx' := (hDown x.1 x.2).1; have hy' := (hDown y.1 y.2).1
        refine ⟨fun hxy ↦ hM'.map_covBy_of_covBy ((hcov_ι x.1 y.1).mpr hxy)
            ⟨fun _ ↦ hy', fun _ ↦ hx'⟩, fun hMxy ↦ ?_⟩
        have h1 := hM'.map_covBy_of_covBy hMxy
          ⟨fun h ↦ (asymm hx'.lt (by rw [hM'.involutive] at h; exact h.lt)).elim,
           fun h ↦ (asymm hy'.lt (by rw [hM'.involutive] at h; exact h.lt)).elim⟩
        rw [hM'.involutive, hM'.involutive] at h1
        exact (hcov_ι x.1 y.1).mp h1
      | ofP y =>
        rw [covBy_dup_ofP_iff]
        change (x.1 = y ∨ ∃ hy : y ∈ F, y ⋖ (M ⟨y, hy⟩).1 ∧ x.1 ⋖ (M ⟨y, hy⟩).1) ↔
          M' (ι x.1) ⋖ ι y
        have hx' := (hDown x.1 x.2).1
        constructor
        · rintro (rfl | ⟨hy, hyM, hxM⟩)
          · exact hx'
          · have h1 : ι x.1 ⋖ M' (ι y) := by rw [hAgree ⟨y, hy⟩]; exact (hcov_ι _ _).mpr hxM
            have hyM' : ι y ⋖ M' (ι y) := by rw [hAgree ⟨y, hy⟩]; exact (hcov_ι _ _).mpr hyM
            have hMy_cov : M' (M' (ι y)) ⋖ M' (ι y) := by rwa [hM'.involutive]
            have h2 := hM'.map_covBy_of_covBy h1 ⟨fun _ ↦ hMy_cov, fun _ ↦ hx'⟩
            rwa [hM'.involutive] at h2
        · intro hcov
          by_cases hxy : x.1 = y
          · exact Or.inl hxy
          · right
            have hne : M' (M' (ι x.1)) ≠ ι y := by
              rw [hM'.involutive]; exact fun h ↦ hxy (ι.injective h)
            have h1 : ι x.1 < M' (ι y) := by
              have := hM'.map_lt_map_of_covBy hcov hne; rwa [hM'.involutive] at this
            have hyF : y ∈ F := by
              by_contra hy_notF; exact (hDown y hy_notF).2 (hUp h1.le ⟨x.1, rfl⟩)
            have hy_not_down : ¬ M' (ι y) ⋖ ι y := fun hy_down ↦ by
              have hx_up : M' (ι x.1) ⋖ M' (M' (ι x.1)) := by rwa [hM'.involutive]
              exact hne (hM'.map_eq_of_covBy_of_covBy_map_of_map_covBy hcov hx_up hy_down)
            have hyM' : ι y ⋖ M' (ι y) := (hM'.covBy_or (ι y)).resolve_left hy_not_down
            have hxM' : ι x.1 ⋖ M' (ι y) := by
              have h2 := hM'.map_covBy_of_covBy hcov
                ⟨fun h ↦ (asymm hx'.lt (by rw [hM'.involutive] at h; exact h.lt)).elim,
                 fun hy_down ↦ (hy_not_down hy_down).elim⟩
              rwa [hM'.involutive] at h2
            rw [hAgree ⟨y, hyF⟩] at hyM' hxM'
            exact ⟨hyF, (hcov_ι _ _).mp hyM', (hcov_ι _ _).mp hxM'⟩
  have hle_iff : ∀ a b : SpecialMatchingExt P F M hM, toFun a ≤ toFun b ↔ a ≤ b := fun a b ↦ by
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have haux : ∀ u v : P', Relation.ReflTransGen (· ⋖ ·) u v →
          ∀ a' b' : SpecialMatchingExt P F M hM, toFun a' = u → toFun b' = v → a' ≤ b' := by
        intro u v h
        induction h with
        | refl => intro a' b' ha' hb'; exact (hinj (ha'.trans hb'.symm)).le
        | @tail v w _ hvw ih =>
          intro a' c' ha' hc'
          obtain ⟨b', hb'⟩ := hsurj v
          exact (ih a' b' ha' hb').trans ((hcov_iff b' c').mpr (by rwa [hb', hc'])).le
      exact haux _ _ (reflTransGen_covBy_of_le_of_gradeOrder hab) a b rfl rfl
    · have hmono : ∀ x y, Relation.ReflTransGen (· ⋖ ·) x y → toFun x ≤ toFun y := by
        intro x y h
        induction h with
        | refl => exact le_rfl
        | @tail c d _ hcd ih => exact ih.trans ((hcov_iff c d).mp hcd).le
      exact hmono a b (reflTransGen_covBy_of_le_of_gradeOrder hab)
  exact OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      map_rel_iff' := fun {a b} ↦ by
        change toFun a < toFun b ↔ a < b
        simp only [lt_iff_le_not_ge, hle_iff] }

@[simp]
theorem orderIsoOfExtension_ofP (hMax : IsMaximalPartialSpecialMatching F M)
    {ι : P ↪o P'} {M' : P' → P'} (hExt : IsSpecialMatchingExtension F M ι M') (x : P) :
    orderIsoOfExtension hMax hExt (ofP x) = ι x := rfl

@[simp]
theorem orderIsoOfExtension_dup (hMax : IsMaximalPartialSpecialMatching F M)
    {ι : P ↪o P'} {M' : P' → P'} (hExt : IsSpecialMatchingExtension F M ι M')
    (x : {x : P // x ∉ F}) :
    orderIsoOfExtension hMax hExt (dup x) = M' (ι x.1) := rfl

/-- `orderIsoOfExtension` intertwines `SpecialMatchingExt.matching` and `M'`. -/
theorem orderIsoOfExtension_matching (hMax : IsMaximalPartialSpecialMatching F M)
    {ι : P ↪o P'} {M' : P' → P'}
    (hExt : IsSpecialMatchingExtension F M ι M')
    (a : SpecialMatchingExt P F M hMax.isSpecialMatching) :
    orderIsoOfExtension hMax hExt (matching a) =
      M' (orderIsoOfExtension hMax hExt a) := by
  cases a with
  | ofP x =>
    by_cases hx : x ∈ F
    · rw [matching_ofP_of_mem hx, orderIsoOfExtension_ofP, orderIsoOfExtension_ofP]
      exact (hExt.2.2.1 ⟨x, hx⟩).symm
    · rw [matching_ofP_of_notMem hx, orderIsoOfExtension_dup, orderIsoOfExtension_ofP]
  | dup x =>
    rw [matching_dup, orderIsoOfExtension_ofP, orderIsoOfExtension_dup, hExt.1.involutive]

/-- Any order isomorphism `SpecialMatchingExt P F M hM ≃o P'` fixing `P` pointwise and
intertwining the special matchings coincides with `orderIsoOfExtension`. -/
theorem orderIsoOfExtension_unique (hMax : IsMaximalPartialSpecialMatching F M)
    {ι : P ↪o P'} {M' : P' → P'}
    (hExt : IsSpecialMatchingExtension F M ι M')
    (e : SpecialMatchingExt P F M hMax.isSpecialMatching ≃o P')
    (heP : ∀ x : P, e (ofP x) = ι x)
    (heM : ∀ a, e (matching a) = M' (e a)) :
    e = orderIsoOfExtension hMax hExt := by
  ext a
  cases a with
  | ofP x => exact heP x
  | dup x =>
    have h1 := heM (ofP x.1)
    rw [matching_ofP_of_notMem x.2, heP x.1] at h1
    exact h1

end Uniqueness

end SpecialMatchingExt

/-! ### Abstract Graded Poset Corollary (`cor_ext`) -/

section CorExt

variable {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [GradeOrder ℕ Q]

/-- Principal filter `Set.Ici u` in a bounded poset inherits `BoundedOrder`. -/
@[instance_reducible]
def iciBoundedOrder (u : Q) : BoundedOrder (Set.Ici u) where
  bot := ⟨u, le_rfl⟩
  bot_le x := x.2
  top := ⟨⊤, le_top⟩
  le_top _ := le_top

/-- Principal filter `Set.Ici u` in an `ℕ`-graded poset inherits `GradeOrder ℕ`. -/
@[instance_reducible]
def iciGradeOrder (u : Q) : GradeOrder ℕ (Set.Ici u) :=
  GradeOrder.liftRight (OrderEmbedding.subtype (· ∈ Set.Ici u)) (Subtype.strictMono_coe _)
    fun _ _ h ↦ by
      have hr : (Set.range (OrderEmbedding.subtype (· ∈ Set.Ici u))).OrdConnected := by
        have h1 : Set.range (OrderEmbedding.subtype (· ∈ Set.Ici u)) = Set.Ici u :=
          Subtype.range_coe
        rw [h1]; exact Set.ordConnected_Ici
      exact (hr.apply_covBy_apply_iff _).mpr h

/-- Abstract graded poset version of Corollary `cor_ext`: if `Q` is a bounded `ℕ`-graded poset,
`⊥ ⋖ u`, `(F, M)` is a maximal partial special matching of `Set.Ici u` on a proper upper set
(`⟨u, le_rfl⟩ ∉ F`), and `M'` is a special matching of `Q` extending `M`, then
`SpecialMatchingExt (Set.Ici u) F M hMax.isSpecialMatching ≃o Q`. -/
noncomputable def orderIsoSpecialMatchingExtOfCovByBot {u : Q} (hu : (⊥ : Q) ⋖ u)
    {F : UpperSet (Set.Ici u)} {M : F → F}
    (hMax : IsMaximalPartialSpecialMatching F M) (hbot : (⟨u, le_rfl⟩ : Set.Ici u) ∉ F)
    {M' : Q → Q} (hM' : IsSpecialMatching M')
    (hAgree : ∀ x : F, M' x.1.1 = (M x).1.1) :
    @OrderIso
      (@SpecialMatchingExt (Set.Ici u) _ (iciGradeOrder u) F M hMax.isSpecialMatching) Q
      (@SpecialMatchingExt.instPartialOrder (Set.Ici u) _ (iciGradeOrder u) F M
        hMax.isSpecialMatching).toLE _ := by
  let _ : BoundedOrder (Set.Ici u) := iciBoundedOrder u
  let _ : GradeOrder ℕ (Set.Ici u) := iciGradeOrder u
  let ι : Set.Ici u ↪o Q := OrderEmbedding.subtype (· ∈ Set.Ici u)
  have hUp : IsUpperSet (Set.range ι) := by
    rw [show Set.range ι = Set.Ici u from Subtype.range_coe]; exact IsUpperSet.Ici u
  have hM'u : M' u = ⊥ := by
    have hdown : M' u ⋖ u := (hM'.covBy_or u).resolve_right fun hup ↦ by
      have hres := hM'.restrict_Ici_of_gradeOrder hup
      let F' : UpperSet (Set.Ici u) := ⊥
      have hssub : (F : Set (Set.Ici u)) ⊂ (F' : Set (Set.Ici u)) :=
        Set.ssubset_iff_subset_ne.mpr ⟨fun _ _ ↦ Set.mem_univ _, fun heq ↦
          hbot (show (⟨u, le_rfl⟩ : Set.Ici u) ∈ (F : Set (Set.Ici u)) by rw [heq]; trivial)⟩
      let e : Set.Ici u ≃o F' :=
        { toFun := fun x ↦ ⟨x, trivial⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      let M'' : F' → F' := fun x ↦ ⟨⟨M' x.1.1, hM'.le_map_of_le_of_gradeOrder x.1.2 hup⟩, trivial⟩
      exact hMax.2 F' hssub M'' (hres.conj e) fun x ↦ Subtype.ext (hAgree x)
    exact (hu.eq_or_eq bot_le hdown.le).resolve_right hdown.ne
  have hcov_all : ∀ w : Q, w ∈ Set.Ici u ∨ M' w ∈ Set.Ici u := fun w ↦ by
    by_cases hw : u ≤ w
    · exact Or.inl hw
    · right
      have hup : w ⋖ M' w := (hM'.covBy_or w).resolve_left fun hdown ↦ by
        have h1 : M' (⊥ : Q) ≤ w := hM'.map_le_of_le_of_gradeOrder bot_le hdown
        rw [← hM'u, hM'.involutive] at h1; exact hw h1
      have h1 := hM'.map_le_map_of_le_of_covBy_map_of_gradeOrder (x := ⊥) (y := w) bot_le hup
      rwa [← hM'u, hM'.involutive] at h1
  have hExt : IsSpecialMatchingExtension F M ι M' := by
    refine ⟨hM', hUp, hAgree, fun S hsub _ hinv _ _ ↦ ?_⟩
    ext w; simp only [Set.mem_univ, iff_true]
    rcases hcov_all w with hw | hMw
    · exact hsub ⟨⟨w, hw⟩, rfl⟩
    · have hmem : M' (M' w) ∈ S := hinv (M' w) (hsub ⟨⟨M' w, hMw⟩, rfl⟩)
      rwa [hM'.involutive] at hmem
  exact SpecialMatchingExt.orderIsoOfExtension hMax hExt

end CorExt

/-! ### Preservation of Thinness and Unique Max-Flipclasses -/

namespace SpecialMatchingExt

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
variable {F : UpperSet P} {M : F → F} {hM : IsSpecialMatching M}

private lemma covBy_dup_ofP_of_notMem {x : {x : P // x ∉ F}} {y : P} (hy : y ∉ F)
    (h : (dup x : SpecialMatchingExt P F M hM) ⋖ ofP y) : x.1 = y :=
  (covBy_dup_ofP_iff.mp h).resolve_right fun ⟨hyF, _, _⟩ ↦ hy hyF

private lemma not_covBy_dup_ofP_of_map_covBy {x : {x : P // x ∉ F}} {y : P} (hy : y ∈ F)
    (hMy : M ⟨y, hy⟩ ⋖ ⟨y, hy⟩) : ¬ ((dup x : SpecialMatchingExt P F M hM) ⋖ ofP y) := fun h ↦ by
  rcases covBy_dup_ofP_iff.mp h with rfl | ⟨_, hyM, _⟩
  · exact x.2 hy
  · exact asymm ((upperSet_covBy_iff F).mp hMy).lt hyM.lt

/-- Case 3 of thinness preservation: `y ∈ F` and `y ⋖ M y`. -/
private lemma isThin_case_dup_ofP_up (hThin : IsThinPoset P) {x : {x : P // x ∉ F}} {y : P}
    (hab : (dup x : SpecialMatchingExt P F M hM) ≤ ofP y)
    (hgr : grade ℕ (ofP y : SpecialMatchingExt P F M hM) =
      grade ℕ (dup x : SpecialMatchingExt P F M hM) + 2)
    (hy : y ∈ F) (hyM : ⟨y, hy⟩ ⋖ M ⟨y, hy⟩) :
    ∃ a b : SpecialMatchingExt P F M hM, a ≠ b ∧ Set.Ioo (dup x) (ofP y) = {a, b} := by
  have hyM' : y ⋖ (M ⟨y, hy⟩).1 := (upperSet_covBy_iff F).mp hyM
  have hx_le_My : x.1 ≤ (M ⟨y, hy⟩).1 := hab.elim (fun h ↦ h.trans hyM'.le) fun ⟨_, h⟩ ↦ h
  have hgrMy : grade ℕ (M ⟨y, hy⟩).1 = grade ℕ x.1 + 2 := by
    have h1 := (covBy_iff_lt_and_grade_add_one.mp hyM').2
    simp only [grade_ofP, grade_dup] at hgr; omega
  obtain ⟨u, v, huv, hoo⟩ :=
    (isThinPoset_iff_exists_Ioo_eq_pair.mp hThin) x.1 (M ⟨y, hy⟩).1 hx_le_My hgrMy
  let φ : P → SpecialMatchingExt P F M hM := fun p ↦ by
    classical
    exact if hp : p = y then ofP x.1
      else if hpF : p ∈ F then ofP (M ⟨p, hpF⟩).1
      else dup ⟨p, hpF⟩
  have hφ_mem : ∀ p ∈ Set.Ioo x.1 (M ⟨y, hy⟩).1,
      φ p ∈ Set.Ioo (dup x : SpecialMatchingExt P F M hM) (ofP y) := by
    intro p hp
    rw [mem_Ioo_iff_covBy_and_covBy hgrMy] at hp
    rw [mem_Ioo_iff_covBy_and_covBy hgr]
    classical
    by_cases hpy : p = y
    · subst hpy; simp only [φ, dite_true]; exact ⟨covBy_dup_ofP_self x, covBy_ofP_ofP_iff.mpr hp.1⟩
    · by_cases hpF : p ∈ F
      · simp only [φ, hpy, hpF, dite_false, dite_true]
        let _ : GradeOrder ℕ F := upperSetGradeOrder F
        have hMy_cov : M (M ⟨y, hy⟩) ⋖ M ⟨y, hy⟩ := by rwa [hM.involutive]
        have hpM_cov : (⟨p, hpF⟩ : F) ⋖ M ⟨y, hy⟩ := (upperSet_covBy_iff F).mpr hp.2
        have hMp_cov : M ⟨p, hpF⟩ ⋖ ⟨p, hpF⟩ := (hM.covBy_or ⟨p, hpF⟩).resolve_right fun h1 ↦
          hpy (congrArg Subtype.val (hM.injective
            (hM.map_eq_of_covBy_of_covBy_map_of_map_covBy hpM_cov h1 hMy_cov)))
        have hMp_cov_y : M ⟨p, hpF⟩ ⋖ ⟨y, hy⟩ := by
          have h1 := hM.map_covBy_of_covBy hpM_cov ⟨fun _ ↦ hMy_cov, fun _ ↦ hMp_cov⟩
          rwa [hM.involutive] at h1
        refine ⟨covBy_dup_ofP_iff.mpr (Or.inr ⟨(M ⟨p, hpF⟩).2, ?_, ?_⟩),
          covBy_ofP_ofP_iff.mpr ((upperSet_covBy_iff F).mp hMp_cov_y)⟩
        · rw [show (M (M ⟨p, hpF⟩)).1 = p from congrArg Subtype.val (hM.involutive _)]
          exact (upperSet_covBy_iff F).mp hMp_cov
        · rw [show (M (M ⟨p, hpF⟩)).1 = p from congrArg Subtype.val (hM.involutive _)]
          exact hp.1
      · simp only [φ, hpy, hpF, dite_false]
        exact ⟨covBy_dup_dup_iff.mpr hp.1, covBy_dup_ofP_iff.mpr (Or.inr ⟨hy, hyM', hp.2⟩)⟩
  have hφ_inj : ∀ p₁ p₂, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro p₁ p₂ heq
    classical
    by_cases h1 : p₁ = y <;> by_cases h2 : p₂ = y
    · exact h1.trans h2.symm
    · simp only [φ, h1, h2, dite_true, dite_false] at heq
      by_cases h2F : p₂ ∈ F
      · simp only [h2F, dite_true] at heq; exact (x.2 ((ofP.inj heq) ▸ (M ⟨p₂, h2F⟩).2)).elim
      · simp only [h2F, dite_false] at heq; cases heq
    · simp only [φ, h1, h2, dite_true, dite_false] at heq
      by_cases h1F : p₁ ∈ F
      · simp only [h1F, dite_true] at heq; exact (x.2 ((ofP.inj heq).symm ▸ (M ⟨p₁, h1F⟩).2)).elim
      · simp only [h1F, dite_false] at heq; cases heq
    · simp only [φ, h1, h2, dite_false] at heq
      by_cases h1F : p₁ ∈ F <;> by_cases h2F : p₂ ∈ F
      · simp only [h1F, h2F, dite_true] at heq
        exact congrArg Subtype.val (hM.injective (Subtype.ext (ofP.inj heq)))
      · simp only [h1F, h2F, dite_true, dite_false] at heq; cases heq
      · simp only [h1F, h2F, dite_true, dite_false] at heq; cases heq
      · simp only [h1F, h2F, dite_false] at heq; exact congrArg Subtype.val (dup.inj heq)
  refine ⟨φ u, φ v, fun heq ↦ huv (hφ_inj u v heq), ?_⟩
  ext w
  constructor
  · intro hw
    rw [mem_Ioo_iff_covBy_and_covBy hgr] at hw
    cases w with
    | ofP z =>
      rcases covBy_dup_ofP_iff.mp hw.1 with rfl | ⟨hzF, hzM, hxM⟩
      · have hy_mem : y ∈ ({u, v} : Set P) := hoo ▸ ⟨(covBy_ofP_ofP_iff.mp hw.2).lt, hyM'.lt⟩
        have hφy : φ y = ofP x.1 := by classical simp [φ]
        rcases hy_mem with rfl | rfl
        · exact Set.mem_insert_iff.mpr (Or.inl hφy.symm)
        · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr hφy.symm))
      · have hzy : z ⋖ y := covBy_ofP_ofP_iff.mp hw.2
        let _ : GradeOrder ℕ F := upperSetGradeOrder F
        have hMz_cov_My : M ⟨z, hzF⟩ ⋖ M ⟨y, hy⟩ :=
          hM.map_covBy_of_covBy ((upperSet_covBy_iff F).mpr hzy)
            ⟨fun h ↦ (asymm ((upperSet_covBy_iff F).mp h).lt hzM.lt).elim,
             fun h ↦ (asymm ((upperSet_covBy_iff F).mp h).lt hyM'.lt).elim⟩
        have hMz_mem : (M ⟨z, hzF⟩).1 ∈ ({u, v} : Set P) :=
          hoo ▸ ⟨hxM.lt, ((upperSet_covBy_iff F).mp hMz_cov_My).lt⟩
        have hMz_ne_y : (M ⟨z, hzF⟩).1 ≠ y := fun heq ↦ by
          have h1 : M ⟨z, hzF⟩ = ⟨y, hy⟩ := Subtype.ext heq
          have h2 : M ⟨y, hy⟩ = ⟨z, hzF⟩ := by rw [← h1, hM.involutive]
          have h3 : (M ⟨y, hy⟩).1 = z := congrArg Subtype.val h2
          have h4 : y < z := by rw [← h3]; exact hyM'.lt
          exact asymm hzy.lt h4
        have hφMz : φ (M ⟨z, hzF⟩).1 = ofP z := by
          classical
          simp only [φ, hMz_ne_y, (M ⟨z, hzF⟩).2, dite_false, dite_true]
          exact congrArg ofP (congrArg Subtype.val (hM.involutive ⟨z, hzF⟩))
        rcases hMz_mem with heq | heq
        · exact Set.mem_insert_iff.mpr (Or.inl (by rw [← heq, hφMz]))
        · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by rw [← heq, hφMz])))
    | dup z =>
      have hxz : x.1 ⋖ z.1 := covBy_dup_dup_iff.mp hw.1
      have hzM : z.1 ⋖ (M ⟨y, hy⟩).1 :=
        (covBy_dup_ofP_iff.mp hw.2).elim (fun h ↦ (z.2 (h ▸ hy)).elim) fun ⟨_, _, hzM⟩ ↦ hzM
      have hz_ne_y : z.1 ≠ y := fun h ↦ z.2 (h ▸ hy)
      have hφz : φ z.1 = dup z := by
        classical
        simp only [φ, hz_ne_y, z.2, dite_false]
      rcases (hoo ▸ ⟨hxz.lt, hzM.lt⟩ : z.1 ∈ ({u, v} : Set P)) with heq | heq
      · exact Set.mem_insert_iff.mpr (Or.inl (by rw [← heq, hφz]))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by rw [← heq, hφz])))
  · rintro (rfl | rfl)
    · exact hφ_mem u (hoo ▸ Set.mem_insert _ _)
    · exact hφ_mem v (hoo ▸ Set.mem_insert_of_mem _ rfl)

/-- Proposition (Thinness preservation): if `P` is a thin `ℕ`-graded poset and `(F, M)` is a
partial special matching of `P`, then `SpecialMatchingExt P F M hM` is thin. -/
theorem isThinPoset (hThin : IsThinPoset P) :
    IsThinPoset (SpecialMatchingExt P F M hM) := by
  rw [isThinPoset_iff_exists_Ioo_eq_pair]
  intro a b hab hgr
  cases a with
  | ofP x =>
    cases b with
    | ofP y =>
      have hgrP : grade ℕ y = grade ℕ x + 2 := by simp only [grade_ofP] at hgr; omega
      obtain ⟨u, v, huv, hoo⟩ :=
        (isThinPoset_iff_exists_Ioo_eq_pair.mp hThin) x y (ofP_le_ofP_iff.mp hab) hgrP
      refine ⟨ofP u, ofP v, fun h ↦ huv (ofP.inj h), ?_⟩
      ext w; rw [mem_Ioo_iff_covBy_and_covBy hgr]
      cases w with
      | ofP z =>
        simp only [covBy_ofP_ofP_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ofP.injEq]
        rw [← mem_Ioo_iff_covBy_and_covBy hgrP, hoo]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      | dup z =>
        exact ⟨fun ⟨h1, _⟩ ↦ (not_covBy_ofP_dup h1).elim, fun h ↦ by simp at h⟩
    | dup y => exact False.elim hab
  | dup x =>
    cases b with
    | dup y =>
      have hgrP : grade ℕ y.1 = grade ℕ x.1 + 2 := by simpa only [grade_dup] using hgr
      obtain ⟨u, v, huv, hoo⟩ :=
        (isThinPoset_iff_exists_Ioo_eq_pair.mp hThin) x.1 y.1 (dup_le_dup_iff.mp hab) hgrP
      have hu : u ∉ F := fun huF ↦
        y.2 (F.upper ((hoo ▸ Set.mem_insert _ _ : u ∈ Set.Ioo x.1 y.1).2.le) huF)
      have hv : v ∉ F := fun hvF ↦
        y.2 (F.upper ((hoo ▸ Set.mem_insert_of_mem _ rfl : v ∈ Set.Ioo x.1 y.1).2.le) hvF)
      refine ⟨dup ⟨u, hu⟩, dup ⟨v, hv⟩, fun h ↦ huv (congrArg Subtype.val (dup.inj h)), ?_⟩
      ext w; rw [mem_Ioo_iff_covBy_and_covBy hgr]
      cases w with
      | ofP z => exact ⟨fun ⟨_, h2⟩ ↦ (not_covBy_ofP_dup h2).elim, fun h ↦ by simp at h⟩
      | dup z =>
        simp only [covBy_dup_dup_iff, Set.mem_insert_iff, Set.mem_singleton_iff, dup.injEq,
          Subtype.ext_iff]
        rw [← mem_Ioo_iff_covBy_and_covBy hgrP, hoo]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    | ofP y =>
      have hgrP : grade ℕ y = grade ℕ x.1 + 1 := by simp only [grade_ofP, grade_dup] at hgr; omega
      by_cases hy : y ∈ F
      · rcases hM.covBy_or ⟨y, hy⟩ with hMy | hyM
        · have hMy' : (M ⟨y, hy⟩).1 ⋖ y := (upperSet_covBy_iff F).mp hMy
          have hx_le_y : x.1 ≤ y := hab.elim id fun ⟨_, h⟩ ↦ h.trans hMy'.le
          have hxy : x.1 ⋖ y := covBy_iff_lt_and_grade_add_one.mpr
            ⟨hx_le_y.lt_of_ne fun heq ↦ by subst heq; omega, hgrP⟩
          have hdup_My : (dup x : SpecialMatchingExt P F M hM) ⋖ ofP (M ⟨y, hy⟩).1 := by
            rw [covBy_dup_ofP_iff]
            right
            refine ⟨(M ⟨y, hy⟩).2, ?_, ?_⟩
            · rw [show (M (M ⟨y, hy⟩)).1 = y from congrArg Subtype.val (hM.involutive _)]
              exact hMy'
            · rw [show (M (M ⟨y, hy⟩)).1 = y from congrArg Subtype.val (hM.involutive _)]
              exact hxy
          refine ⟨ofP x.1, ofP (M ⟨y, hy⟩).1, fun h ↦ x.2 ((ofP.inj h) ▸ (M ⟨y, hy⟩).2), ?_⟩
          ext w; rw [mem_Ioo_iff_covBy_and_covBy hgr]
          cases w with
          | dup z =>
            exact ⟨fun ⟨_, h2⟩ ↦ (not_covBy_dup_ofP_of_map_covBy hy hMy h2).elim,
              fun h ↦ by simp at h⟩
          | ofP z =>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ofP.injEq]
            refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.elim
              (fun h ↦ h ▸ ⟨covBy_dup_ofP_self x, covBy_ofP_ofP_iff.mpr hxy⟩)
              (fun h ↦ h ▸ ⟨hdup_My, covBy_ofP_ofP_iff.mpr hMy'⟩)⟩
            have hzy : z ⋖ y := covBy_ofP_ofP_iff.mp h2
            rcases covBy_dup_ofP_iff.mp h1 with rfl | ⟨hzF, hzM, _⟩
            · exact Or.inl rfl
            · right
              let _ : GradeOrder ℕ F := upperSetGradeOrder F
              have heq := hM.map_eq_of_covBy_of_covBy_map_of_map_covBy
                ((upperSet_covBy_iff F (u := ⟨z, hzF⟩) (v := ⟨y, hy⟩)).mpr hzy)
                ((upperSet_covBy_iff F (u := ⟨z, hzF⟩) (v := M ⟨z, hzF⟩)).mpr hzM) hMy
              exact congrArg Subtype.val
                (show (⟨z, hzF⟩ : F) = M ⟨y, hy⟩ by rw [← heq, hM.involutive])
        · exact isThin_case_dup_ofP_up hThin hab hgr hy hyM
      · have hxy : x.1 ⋖ y := hab.elim
          (fun h ↦ covBy_iff_lt_and_grade_add_one.mpr
            ⟨h.lt_of_ne fun heq ↦ by subst heq; omega, hgrP⟩)
          fun ⟨hyF, _⟩ ↦ (hy hyF).elim
        refine ⟨ofP x.1, dup ⟨y, hy⟩, by simp, ?_⟩
        ext w; rw [mem_Ioo_iff_covBy_and_covBy hgr]
        cases w with
        | ofP z =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ofP.injEq, reduceCtorEq, or_false]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨covBy_dup_ofP_self x, covBy_ofP_ofP_iff.mpr hxy⟩⟩
          exact ((covBy_dup_ofP_iff.mp h1).resolve_right fun ⟨hzF, _, _⟩ ↦
            hy (F.upper (covBy_ofP_ofP_iff.mp h2).le hzF)).symm
        | dup z =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, dup.injEq, reduceCtorEq, false_or]
          exact ⟨fun ⟨_, h2⟩ ↦ Subtype.ext (covBy_dup_ofP_of_notMem hy h2),
            fun h ↦ h ▸ ⟨covBy_dup_dup_iff.mpr hxy, covBy_dup_ofP_self ⟨y, hy⟩⟩⟩

private def dupPrefixLen : List (SpecialMatchingExt P F M hM) → ℕ
  | [] => 0
  | .ofP _ :: _ => 0
  | .dup _ :: xs => dupPrefixLen xs + 1

private lemma liftOfPChain {z t : P} {ys : List (SpecialMatchingExt P F M hM)}
    (hzt : IsSaturatedChain (ofP z : SpecialMatchingExt P F M hM) (ofP t) (ofP z :: ys)) :
    ∃ lP : List P, IsSaturatedChain z t lP ∧ lP.map (incl (hM := hM)) = ofP z :: ys := by
  classical
  have hinP : ∀ w ∈ ofP z :: ys, ∃ p : P, w = ofP p := fun w hw ↦ by
    obtain ⟨p, hp⟩ := isUpperSet_range_incl (hzt.mem_Icc w hw).1 ⟨z, rfl⟩
    exact ⟨p, hp.symm⟩
  let lP : List P := (ofP z :: ys).pmap (fun w hw ↦ Classical.choose hw) hinP
  have hmap : lP.map (incl (hM := hM)) = ofP z :: ys := by
    have haux : ∀ (zs : List (SpecialMatchingExt P F M hM))
        (hzs : ∀ w ∈ zs, ∃ p : P, w = ofP p),
        (zs.pmap (fun w hw ↦ Classical.choose hw) hzs).map (incl (hM := hM)) = zs := by
      intro zs
      induction zs with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hzs
        simp only [List.pmap, List.map_cons, incl_apply]
        exact congrArg₂ List.cons
          (Classical.choose_spec (hzs w (List.mem_cons_self ..))).symm
          (ih fun u hu ↦ hzs u (List.mem_cons_of_mem _ hu))
    exact haux _ _
  refine ⟨lP, ⟨?_, ?_, ?_⟩, hmap⟩
  · exact List.isChain_of_isChain_map (incl (hM := hM))
      (fun _ _ h ↦ covBy_ofP_ofP_iff.mp h) (by rw [hmap]; exact hzt.1)
  · have h1 := congrArg List.head? hmap
    rw [List.head?_map] at h1
    cases hhd : lP.head? with
    | none => simp [hhd] at h1
    | some p =>
      simp only [hhd, Option.map_some, List.head?_cons, Option.some.injEq, incl_apply,
        ofP.injEq] at h1
      simp [h1]
  · have h1 := congrArg List.getLast? hmap
    rw [List.getLast?_map, hzt.2.2] at h1
    cases hsp : lP.getLast? with
    | none => simp [hsp] at h1
    | some p =>
      simp only [hsp, Option.map_some, Option.some.injEq, incl_apply, ofP.injEq] at h1
      simp [h1]

private lemma exists_flipEquiv_smaller_dupPrefix [BoundedOrder P]
    (hInt : HasUniqueIntervalMaxFlipClass P) {x : {x : P // x ∉ F}}
    {l : List (SpecialMatchingExt P F M hM)}
    (hl : IsSaturatedChain (dup x) (ofP (⊤ : P)) l) (hgt : 2 ≤ dupPrefixLen l) :
    ∃ l' : List (SpecialMatchingExt P F M hM),
      IsSaturatedChain (dup x) (ofP (⊤ : P)) l' ∧
      ChainFlipEquiv l l' ∧ dupPrefixLen l' < dupPrefixLen l := by
  have hex : ∃ (pre rest : List (SpecialMatchingExt P F M hM))
      (a b : {w : P // w ∉ F}) (z : P),
      (∀ w ∈ pre, ∃ u : {w : P // w ∉ F}, w = dup u) ∧
      l = pre ++ [dup a, dup b, ofP z] ++ rest := by
    suffices ∀ (m : List (SpecialMatchingExt P F M hM)) (u : {w : P // w ∉ F}),
        IsSaturatedChain (dup u) (ofP (⊤ : P)) m → 2 ≤ dupPrefixLen m →
        ∃ (pre rest : List (SpecialMatchingExt P F M hM))
          (a b : {w : P // w ∉ F}) (z : P),
          (∀ w ∈ pre, ∃ v : {w : P // w ∉ F}, w = dup v) ∧
          m = pre ++ [dup a, dup b, ofP z] ++ rest from this l x hl hgt
    intro m
    induction m with
    | nil => intro u hm; exact (hm.ne_nil rfl).elim
    | cons h1 tl1 ih =>
      intro u hm hlen
      rcases hm with ⟨hch, hhead, hlast⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases tl1 with
      | nil => simp [dupPrefixLen] at hlen
      | cons h2 tl2 =>
        cases h2 with
        | ofP z => simp [dupPrefixLen] at hlen
        | dup v =>
          cases tl2 with
          | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            cases hlast
          | cons h3 tl3 =>
            cases h3 with
            | ofP z => exact ⟨[], tl3, u, v, z, by simp, rfl⟩
            | dup w =>
              have hsub : IsSaturatedChain (dup v) (ofP (⊤ : P)) (dup v :: dup w :: tl3) :=
                ⟨(List.isChain_cons_cons.mp hch).2, rfl, by simpa using hlast⟩
              obtain ⟨pre, rest, a, b, z, hpre, heq⟩ :=
                ih v hsub (by simp only [dupPrefixLen]; omega)
              refine ⟨dup u :: pre, rest, a, b, z, fun y hy ↦ ?_, by simp [heq]⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨u, rfl⟩
              · exact hpre y hy'
  obtain ⟨pre, rest, a, b, z, hpre, hl_eq⟩ := hex
  have hch_l : (pre ++ dup a :: dup b :: ofP z :: rest).IsChain (· ⋖ ·) := by
    have := hl_eq ▸ hl.1; simpa [List.append_assoc] using this
  have hsplit := List.isChain_append_cons_cons.mp hch_l
  have hab : (dup a : SpecialMatchingExt P F M hM) ⋖ dup b := hsplit.2.1
  have hbz : (dup b : SpecialMatchingExt P F M hM) ⋖ ofP z :=
    (List.isChain_cons_cons.mp hsplit.2.2).1
  have habP : a.1 ⋖ b.1 := covBy_dup_dup_iff.mp hab
  have hlen_pre : ∀ (xs : List (SpecialMatchingExt P F M hM)),
      dupPrefixLen (pre ++ xs) = pre.length + dupPrefixLen xs := by
    intro xs
    clear hl_eq hch_l hsplit hab hbz hl hgt
    induction pre with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨v, rfl⟩ := hpre p (List.mem_cons_self ..)
      simp only [List.cons_append, dupPrefixLen, List.length_cons]
      have := ih fun w hw ↦ hpre w (List.mem_cons_of_mem _ hw)
      omega
  have hlen_l : dupPrefixLen l = pre.length + 2 := by
    rw [hl_eq, List.append_assoc, hlen_pre]; simp [dupPrefixLen]
  rcases covBy_dup_ofP_iff.mp hbz with heq | ⟨hzF, hzM, hbM⟩
  · subst heq
    let l' := pre ++ [dup a, ofP a.1, ofP b.1] ++ rest
    have hstep : ChainFlipStep l l' :=
      ⟨pre, rest, dup a, dup b, ofP a.1, ofP b.1, by simp, hab, hbz,
        covBy_dup_ofP_self a, covBy_ofP_ofP_iff.mpr habP, hl_eq, rfl⟩
    refine ⟨l', hstep.isSaturatedChain hl, .single hstep, ?_⟩
    rw [hlen_l]
    have : dupPrefixLen l' = pre.length + 1 := by
      change dupPrefixLen (pre ++ [dup a, ofP a.1, ofP b.1] ++ rest) = _
      rw [List.append_assoc, hlen_pre]; simp [dupPrefixLen]
    omega
  · have hzt_sat : IsSaturatedChain (ofP z) (ofP (⊤ : P)) (ofP z :: rest) := by
      refine ⟨(List.isChain_cons_cons.mp hsplit.2.2).2, rfl, ?_⟩
      have hlast := hl.2.2; rw [hl_eq, List.append_assoc] at hlast
      simpa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hlast
    obtain ⟨suffixP, hsuffixP_sat, hsuffixP_map⟩ := liftOfPChain hzt_sat
    obtain ⟨tailP, htailP⟩ :=
      exists_isSaturatedChain_of_le_of_gradeOrder (a := (M ⟨z, hzF⟩).1) (b := (⊤ : P)) le_top
    cases tailP with
    | nil => exact (htailP.ne_nil rfl).elim
    | cons m0 tailRest =>
      have hm0 : m0 = (M ⟨z, hzF⟩).1 := by
        have := htailP.2.1; simp only [List.head?_cons, Option.some.injEq] at this; exact this
      subst hm0
      have hgoodP : IsSaturatedChain z (⊤ : P) (z :: (M ⟨z, hzF⟩).1 :: tailRest) :=
        isSaturatedChain_cons_cons.mpr ⟨hzM, htailP⟩
      have hflip_suf : ChainFlipEquiv (ofP z :: rest)
          (ofP z :: ofP (M ⟨z, hzF⟩).1 :: tailRest.map (incl (hM := hM))) := by
        simpa [hsuffixP_map] using ((hInt z (⊤ : P) le_top).2 _ _ hsuffixP_sat hgoodP
          ).map_of_ordConnected (incl (hM := hM)) isUpperSet_range_incl.ordConnected
      let rest' : List (SpecialMatchingExt P F M hM) := tailRest.map (incl (hM := hM))
      let l₁ := pre ++ [dup a, dup b, ofP z, ofP (M ⟨z, hzF⟩).1] ++ rest'
      let l₂ := pre ++ [dup a, dup b, ofP b.1, ofP (M ⟨z, hzF⟩).1] ++ rest'
      let l₃ := pre ++ [dup a, ofP a.1, ofP b.1, ofP (M ⟨z, hzF⟩).1] ++ rest'
      have hf1 : ChainFlipEquiv l l₁ := by
        have h := hflip_suf.append_left (pre ++ [dup a, dup b])
        have heq_l : pre ++ [dup a, dup b] ++ ofP z :: rest = l := by
          rw [hl_eq]; simp [List.append_assoc]
        have heq_l1 : pre ++ [dup a, dup b] ++
            ofP z :: ofP (M ⟨z, hzF⟩).1 :: rest' = l₁ := by
          simp [l₁, List.append_assoc]
        rwa [heq_l, heq_l1] at h
      have hstep2 : ChainFlipStep l₁ l₂ :=
        ⟨pre ++ [dup a], rest', dup b, ofP z, ofP b.1, ofP (M ⟨z, hzF⟩).1,
          fun h ↦ b.2 (by cases h; exact hzF), hbz, covBy_ofP_ofP_iff.mpr hzM,
          covBy_dup_ofP_self b, covBy_ofP_ofP_iff.mpr hbM,
          by simp [l₁, List.append_assoc], by simp [l₂, List.append_assoc]⟩
      have hstep3 : ChainFlipStep l₂ l₃ :=
        ⟨pre, ofP (M ⟨z, hzF⟩).1 :: rest', dup a, dup b, ofP a.1, ofP b.1,
          by simp, hab, covBy_dup_ofP_self b, covBy_dup_ofP_self a, covBy_ofP_ofP_iff.mpr habP,
          by simp [l₂, List.append_assoc], by simp [l₃, List.append_assoc]⟩
      have hf_all : ChainFlipEquiv l l₃ := (hf1.trans (.single hstep2)).trans (.single hstep3)
      refine ⟨l₃, (hf_all.isSaturatedChain_iff).mp hl, hf_all, ?_⟩
      rw [hlen_l]
      have : dupPrefixLen l₃ = pre.length + 1 := by
        change dupPrefixLen (pre ++ [dup a, ofP a.1, ofP b.1, ofP (M ⟨z, hzF⟩).1] ++ rest') = _
        rw [List.append_assoc, hlen_pre]; simp [dupPrefixLen]
      omega

/-- Proposition (Unique max-flipclass preservation): if `P` is a bounded `ℕ`-graded poset whose
closed intervals all have a unique max-flipclass, then `SpecialMatchingExt P F M hM` has a unique
max-flipclass. -/
theorem hasUniqueMaxFlipClass [BoundedOrder P]
    (hInt : HasUniqueIntervalMaxFlipClass P) :
    HasUniqueMaxFlipClass (SpecialMatchingExt P F M hM) := by
  rw [hasUniqueMaxFlipClass_iff_of_gradeOrder]
  by_cases hbot : (⊥ : P) ∈ F
  · have hsat_iff : ∀ l : List (SpecialMatchingExt P F M hM),
        IsMaximalChain l ↔ IsSaturatedChain (ofP (⊥ : P)) (ofP (⊤ : P)) l := by
      intro l
      change IsSaturatedChain ⊥ ⊤ l ↔ _
      rw [bot_of_mem hbot, top_def]
    have hlift : ∀ l : List (SpecialMatchingExt P F M hM), IsMaximalChain l →
        ∃ lP : List P, IsMaximalChain lP ∧ lP.map (incl (hM := hM)) = l := by
      intro l hl
      have hl' := (hsat_iff l).mp hl
      cases l with
      | nil => exact (hl'.ne_nil rfl).elim
      | cons a ys =>
        have ha : a = ofP (⊥ : P) := by
          have := hl'.2.1; simp only [List.head?_cons, Option.some.injEq] at this; exact this
        subst ha
        exact liftOfPChain hl'
    intro l₁ l₂ hl₁ hl₂
    obtain ⟨lP₁, hlP₁, hmap₁⟩ := hlift l₁ hl₁
    obtain ⟨lP₂, hlP₂, hmap₂⟩ := hlift l₂ hl₂
    rw [← hmap₁, ← hmap₂]
    exact ((hInt ⊥ ⊤ bot_le).2 lP₁ lP₂ hlP₁ hlP₂).map_of_ordConnected
      (incl (hM := hM)) isUpperSet_range_incl.ordConnected
  · have hsat_iff : ∀ l : List (SpecialMatchingExt P F M hM),
        IsMaximalChain l ↔ IsSaturatedChain (dup ⟨⊥, hbot⟩) (ofP (⊤ : P)) l := by
      intro l
      change IsSaturatedChain ⊥ ⊤ l ↔ _
      rw [bot_of_notMem hbot, top_def]
    have hreduce : ∀ l : List (SpecialMatchingExt P F M hM),
        IsSaturatedChain (dup ⟨⊥, hbot⟩) (ofP (⊤ : P)) l →
        ∃ lP : List P, IsMaximalChain lP ∧
          ChainFlipEquiv l (dup ⟨⊥, hbot⟩ :: lP.map (incl (hM := hM))) := by
      suffices ∀ n (l : List (SpecialMatchingExt P F M hM)),
          IsSaturatedChain (dup ⟨⊥, hbot⟩) (ofP (⊤ : P)) l → dupPrefixLen l = n →
          ∃ lP : List P, IsMaximalChain lP ∧
            ChainFlipEquiv l (dup ⟨⊥, hbot⟩ :: lP.map (incl (hM := hM))) from
        fun l hl ↦ this _ l hl rfl
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro l hl hn
        by_cases h2 : 2 ≤ dupPrefixLen l
        · obtain ⟨l', hl', hfl, hlt⟩ := exists_flipEquiv_smaller_dupPrefix hInt hl h2
          obtain ⟨lP, hlP, hfl'⟩ := ih _ (hn ▸ hlt) l' hl' rfl
          exact ⟨lP, hlP, hfl.trans hfl'⟩
        · cases l with
          | nil => exact (hl.ne_nil rfl).elim
          | cons a xs =>
            have ha : a = dup ⟨⊥, hbot⟩ := by
              have := hl.2.1; simp only [List.head?_cons, Option.some.injEq] at this; exact this
            subst ha
            cases xs with
            | nil =>
              have hlast := hl.2.2; simp only [List.getLast?_singleton, Option.some.injEq] at hlast
              cases hlast
            | cons b ys =>
              cases b with
              | dup u => simp [dupPrefixLen] at h2
              | ofP z =>
                have hcov_bot : (dup ⟨⊥, hbot⟩ : SpecialMatchingExt P F M hM) ⋖ ofP z :=
                  (List.isChain_cons_cons.mp hl.1).1
                have hz_bot : z = ⊥ := by
                  rcases covBy_dup_ofP_iff.mp hcov_bot with h1 | ⟨_, hzM, hbotM⟩
                  · exact h1.symm
                  · exact (hbotM.eq_or_eq bot_le hzM.le).resolve_right hzM.ne
                subst hz_bot
                have hrest_sat :
                    IsSaturatedChain (ofP (⊥ : P)) (ofP (⊤ : P)) (ofP (⊥ : P) :: ys) :=
                  ⟨(List.isChain_cons_cons.mp hl.1).2, rfl, by
                    have hlast := hl.2.2
                    change (dup ⟨⊥, hbot⟩ :: ofP (⊥ : P) :: ys).getLast? =
                      some (ofP (⊤ : P)) at hlast
                    simpa using hlast⟩
                obtain ⟨lP, hlP_sat, hlP_map⟩ := liftOfPChain hrest_sat
                exact ⟨lP, hlP_sat, by rw [hlP_map]; exact .refl _⟩
    intro l₁ l₂ hl₁ hl₂
    obtain ⟨lP₁, hlP₁, hfl₁⟩ := hreduce l₁ ((hsat_iff l₁).mp hl₁)
    obtain ⟨lP₂, hlP₂, hfl₂⟩ := hreduce l₂ ((hsat_iff l₂).mp hl₂)
    have hflM : ChainFlipEquiv (dup ⟨⊥, hbot⟩ :: lP₁.map (incl (hM := hM)))
        (dup ⟨⊥, hbot⟩ :: lP₂.map (incl (hM := hM))) :=
      (((hInt ⊥ ⊤ bot_le).2 lP₁ lP₂ hlP₁ hlP₂).map_of_ordConnected
        (incl (hM := hM)) isUpperSet_range_incl.ordConnected).cons _
    exact (hfl₁.trans hflM).trans hfl₂.symm

end SpecialMatchingExt

/-- When `P` is a bounded `GradeMinOrder ℕ` and `⊥ ∉ F`, `SpecialMatchingExt P F M hM` is a
`GradeMinOrder ℕ`. -/
@[instance_reducible]
def SpecialMatchingExt.gradeMinOrder {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] {F : UpperSet P} {M : F → F} {hM : IsSpecialMatching M}
    (hbot : (⊥ : P) ∉ F) :
    GradeMinOrder ℕ (SpecialMatchingExt P F M hM) where
  toGradeOrder := SpecialMatchingExt.instGradeOrder
  isMin_grade a ha := by
    have heq : a = SpecialMatchingExt.dup ⟨⊥, hbot⟩ :=
      ha.eq_bot.trans (SpecialMatchingExt.bot_of_notMem hbot)
    subst heq
    exact isMin_bot.grade ℕ

end Order
