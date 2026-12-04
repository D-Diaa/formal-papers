module

public import PaperLib.Algebra.LeftBrace.StructureGroup
public import PaperLib.Algebra.YangBaxter.BraidedGroup
public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting
public import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Tactic.Basic

/-!
# Structure Monoids and Word Extensions of Set-Theoretic Yang--Baxter Maps

This module develops the word-level strand-sliding extension `YangBaxter.listSlideR` and
`YangBaxter.listExtendR` of any pair map $r : Y \times Y \to Y \times Y$, its descent modulo
arbitrary Thue equivalences, and the induced Yang--Baxter map $\bar{r}$ on the canonical structure
monoid `YangBaxter.StructureMonoid r` (from `PaperLib.Algebra.LeftBrace.StructureGroup`).

## Main declarations

* `YangBaxter.listSlideR`, `YangBaxter.listExtendR`: inductive strand-sliding extensions of
  $r : Y \times Y \to Y \times Y$ to `List Y × List Y`.
* `YangBaxter.isYBESolution_listExtendR`: the list extension satisfies the Yang--Baxter equation
  on `List Y × List Y` whenever `IsYBESolution r`.
* `YangBaxter.listSlideR_thueEquiv_of_step`, `YangBaxter.listExtendR_thueEquiv_left`,
  `YangBaxter.listExtendR_thueEquiv_right`: general Thue-congruence descent for `listSlideR` and
  `listExtendR`.
* `YangBaxter.structureMonoidR`, `YangBaxter.isYBESolution_structureMonoidR`: the well-defined
  Yang--Baxter map $\bar{r}$ on `YangBaxter.StructureMonoid r`, unitality, concatenation hexagons,
  and product preservation.
* `YangBaxter.exists_nontrivial_structureMonoid_injective`: nontriviality witness on `Fin 2`.
-/

public section

namespace YangBaxter

/-! ### Section 1: Strand-Sliding Extensions on Words -/

section ListExtend

variable {Y : Type*}

/-- Slide a single letter `x : Y` to the right past a word `bs : List Y` via `r`, returning the
transformed prefix list and the outgoing letter on the right. -/
def listSlideR (r : Y × Y → Y × Y) (x : Y) : List Y → List Y × Y
  | [] => ([], x)
  | b :: bs =>
      let p := r (x, b)
      let q := listSlideR r p.2 bs
      (p.1 :: q.1, q.2)

/-- Inductive extension of `r : Y × Y → Y × Y` to pairs of words `List Y × List Y`. -/
def listExtendR (r : Y × Y → Y × Y) : List Y → List Y → List Y × List Y
  | [], bs => (bs, [])
  | a :: as, bs =>
      let q := listExtendR r as bs
      let p := listSlideR r a q.1
      (p.1, p.2 :: q.2)

@[simp]
theorem listSlideR_nil (r : Y × Y → Y × Y) (x : Y) : listSlideR r x [] = ([], x) := by
  rfl

@[simp]
theorem listSlideR_cons (r : Y × Y → Y × Y) (x b : Y) (bs : List Y) :
    listSlideR r x (b :: bs) =
      ((r (x, b)).1 :: (listSlideR r (r (x, b)).2 bs).1,
        (listSlideR r (r (x, b)).2 bs).2) := by
  rfl

@[simp]
theorem listExtendR_nil_left (r : Y × Y → Y × Y) (bs : List Y) :
    listExtendR r [] bs = (bs, []) := by
  rfl

@[simp]
theorem listExtendR_cons_left (r : Y × Y → Y × Y) (a : Y) (as bs : List Y) :
    listExtendR r (a :: as) bs =
      ((listSlideR r a (listExtendR r as bs).1).1,
        (listSlideR r a (listExtendR r as bs).1).2 :: (listExtendR r as bs).2) := by
  rfl

theorem listSlideR_singleton (r : Y × Y → Y × Y) (x b : Y) :
    listSlideR r x [b] = ([ybeLeft r x b], ybeRight r b x) := by
  rfl

@[simp]
theorem listExtendR_nil_right (r : Y × Y → Y × Y) (as : List Y) :
    listExtendR r as [] = ([], as) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [listExtendR_cons_left, ih, listSlideR_nil]

theorem listExtendR_singleton (r : Y × Y → Y × Y) (a b : Y) :
    listExtendR r [a] [b] = ([ybeLeft r a b], [ybeRight r b a]) := by
  rfl

/-- Length preservation for `listSlideR`. -/
@[simp]
theorem length_listSlideR_fst (r : Y × Y → Y × Y) (x : Y) (bs : List Y) :
    (listSlideR r x bs).1.length = bs.length := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => simp only [listSlideR_cons, List.length_cons, ih]

/-- First-coordinate length preservation for `listExtendR`. -/
@[simp]
theorem length_listExtendR_fst (r : Y × Y → Y × Y) (as bs : List Y) :
    (listExtendR r as bs).1.length = bs.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [listExtendR_cons_left, length_listSlideR_fst, ih]

/-- Second-coordinate length preservation for `listExtendR`. -/
@[simp]
theorem length_listExtendR_snd (r : Y × Y → Y × Y) (as bs : List Y) :
    (listExtendR r as bs).2.length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [listExtendR_cons_left, List.length_cons, ih]

/-- Concatenation law on the right list argument of `listSlideR`. -/
theorem listSlideR_append (r : Y × Y → Y × Y) (x : Y) (bs₁ bs₂ : List Y) :
    listSlideR r x (bs₁ ++ bs₂) =
      ((listSlideR r x bs₁).1 ++ (listSlideR r (listSlideR r x bs₁).2 bs₂).1,
        (listSlideR r (listSlideR r x bs₁).2 bs₂).2) := by
  induction bs₁ generalizing x with
  | nil => simp only [List.nil_append, listSlideR_nil]
  | cons b bs₁ ih => simp only [List.cons_append, listSlideR_cons, ih]

/-- Left-concatenation hexagon for `listExtendR`. -/
theorem listExtendR_append_left (r : Y × Y → Y × Y) (as₁ as₂ bs : List Y) :
    listExtendR r (as₁ ++ as₂) bs =
      ((listExtendR r as₁ (listExtendR r as₂ bs).1).1,
        (listExtendR r as₁ (listExtendR r as₂ bs).1).2 ++ (listExtendR r as₂ bs).2) := by
  induction as₁ with
  | nil => simp only [List.nil_append, listExtendR_nil_left]
  | cons a as₁ ih => simp only [List.cons_append, listExtendR_cons_left, ih]

/-- Right-concatenation hexagon for `listExtendR`. -/
theorem listExtendR_append_right (r : Y × Y → Y × Y) (as bs₁ bs₂ : List Y) :
    listExtendR r as (bs₁ ++ bs₂) =
      ((listExtendR r as bs₁).1 ++ (listExtendR r (listExtendR r as bs₁).2 bs₂).1,
        (listExtendR r (listExtendR r as bs₁).2 bs₂).2) := by
  induction as generalizing bs₁ bs₂ with
  | nil => simp only [listExtendR_nil_left]
  | cons a as ih =>
      simp only [listExtendR_cons_left]
      rw [ih bs₁ bs₂, listSlideR_append]

private def listYBEPred (r : Y × Y → Y × Y) (x y z : List Y) : Prop :=
  let extL := fun a b ↦ (listExtendR r a b).1
  let extR := fun b a ↦ (listExtendR r a b).2
  extL (extL x y) (extL (extR y x) z) = extL x (extL y z) ∧
    extR (extL (extR y x) z) (extL x y) = extL (extR (extL y z) x) (extR z y) ∧
    extR z (extR y x) = extR (extR z y) (extR (extL y z) x)

private theorem listSlideR_ybe_step {r : Y × Y → Y × Y} (hybe : IsYBESolution r)
    (a b : Y) (cs : List Y) :
    (listSlideR r (r (a, b)).1 (listSlideR r (r (a, b)).2 cs).1).1 =
        (listSlideR r a (listSlideR r b cs).1).1 ∧
      ((listSlideR r (r (a, b)).1 (listSlideR r (r (a, b)).2 cs).1).2,
        (listSlideR r (r (a, b)).2 cs).2) =
        r ((listSlideR r a (listSlideR r b cs).1).2, (listSlideR r b cs).2) := by
  induction cs generalizing a b with
  | nil => simp only [listSlideR_nil, and_self]
  | cons c cs ih =>
      have h3 := (isYBESolution_iff_forall r).mp hybe a b c
      simp only [map12_apply, map23_apply, Prod.mk.injEq] at h3
      rcases h3 with ⟨h1, h2, h3'⟩
      obtain ⟨ih1, ih2⟩ := ih (r (a, (r (b, c)).1)).2 (r (b, c)).2
      rw [← h2, ← h3'] at ih1 ih2
      simp only [listSlideR_cons]
      exact ⟨congrArg₂ List.cons h1 ih1, ih2⟩

private theorem listYBEPred_singleton_singleton {r : Y × Y → Y × Y} (hybe : IsYBESolution r)
    (a b : Y) (cs : List Y) : listYBEPred r [a] [b] cs := by
  obtain ⟨h1, hsnd⟩ := listSlideR_ybe_step hybe a b cs
  have h2 := congrArg Prod.fst hsnd
  have h3 := congrArg Prod.snd hsnd
  simp only [listYBEPred, listExtendR_cons_left, listExtendR_nil_left]
  exact ⟨h1, congrArg (fun t ↦ [t]) h2, congrArg (fun t ↦ [t]) h3⟩

private theorem listExtendR_fst_append_left (r : Y × Y → Y × Y) (p q w : List Y) :
    (listExtendR r (p ++ q) w).1 = (listExtendR r p (listExtendR r q w).1).1 :=
  congrArg (fun s ↦ s.1) (listExtendR_append_left r p q w)

private theorem listExtendR_snd_append_left (r : Y × Y → Y × Y) (p q w : List Y) :
    (listExtendR r (p ++ q) w).2 =
      (listExtendR r p (listExtendR r q w).1).2 ++ (listExtendR r q w).2 :=
  congrArg (fun s ↦ s.2) (listExtendR_append_left r p q w)

private theorem listExtendR_fst_append_right (r : Y × Y → Y × Y) (p q₁ q₂ : List Y) :
    (listExtendR r p (q₁ ++ q₂)).1 =
      (listExtendR r p q₁).1 ++ (listExtendR r (listExtendR r p q₁).2 q₂).1 :=
  congrArg (fun s ↦ s.1) (listExtendR_append_right r p q₁ q₂)

private theorem listExtendR_snd_append_right (r : Y × Y → Y × Y) (p q₁ q₂ : List Y) :
    (listExtendR r p (q₁ ++ q₂)).2 =
      (listExtendR r (listExtendR r p q₁).2 q₂).2 :=
  congrArg (fun s ↦ s.2) (listExtendR_append_right r p q₁ q₂)

private theorem listYBEPred_append_mid (r : Y × Y → Y × Y) {x y₁ y₂ z : List Y}
    (hy₁ : listYBEPred r x y₁ (listExtendR r y₂ z).1)
    (hy₂ : listYBEPred r (listExtendR r x y₁).2 y₂ z) :
    listYBEPred r x (y₁ ++ y₂) z := by
  dsimp only [listYBEPred] at hy₁ hy₂ ⊢
  rcases hy₁ with ⟨h1a, h1b, h1c⟩
  rcases hy₂ with ⟨h2a, h2b, h2c⟩
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs =>
      rw [listExtendR_fst_append_right, listExtendR_snd_append_right,
        listExtendR_fst_append_left, h2a, h1a]
    conv_rhs => rw [listExtendR_fst_append_left]
  · conv_lhs =>
      rw [listExtendR_fst_append_right, listExtendR_snd_append_right,
        listExtendR_snd_append_left, h2a, h2b, h1b, h1c]
    conv_rhs =>
      rw [listExtendR_fst_append_left, listExtendR_snd_append_left, listExtendR_fst_append_right]
  · conv_lhs => rw [listExtendR_snd_append_right, h2c, h1c]
    conv_rhs =>
      rw [listExtendR_fst_append_left, listExtendR_snd_append_left, listExtendR_snd_append_right]

private theorem listYBEPred_append_left (r : Y × Y → Y × Y) {x₁ x₂ y z : List Y}
    (hx₁ : listYBEPred r x₁ (listExtendR r x₂ y).1 (listExtendR r (listExtendR r x₂ y).2 z).1)
    (hx₂ : listYBEPred r x₂ y z) :
    listYBEPred r (x₁ ++ x₂) y z := by
  dsimp only [listYBEPred] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨h1a, h1b, h1c⟩
  rcases hx₂ with ⟨h2a, h2b, h2c⟩
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs =>
      rw [listExtendR_fst_append_left, listExtendR_snd_append_left,
        listExtendR_fst_append_left, h1a, h2a]
    conv_rhs => rw [listExtendR_fst_append_left]
  · conv_lhs =>
      rw [listExtendR_fst_append_left, listExtendR_snd_append_left,
        listExtendR_fst_append_left, h1b, h2a, h2b]
    conv_rhs => rw [listExtendR_snd_append_left, listExtendR_fst_append_left]
  · conv_lhs =>
      rw [listExtendR_snd_append_left, listExtendR_snd_append_left, h1c, h2c, h2a, h2b]
    conv_rhs => rw [listExtendR_snd_append_left, listExtendR_snd_append_left]

private theorem listYBEPred_singleton_left {r : Y × Y → Y × Y} (hybe : IsYBESolution r)
    (a : Y) (bs cs : List Y) : listYBEPred r [a] bs cs := by
  induction bs generalizing a cs with
  | nil =>
      simp only [listYBEPred, listExtendR_nil_right, listExtendR_nil_left, and_self]
  | cons b bs ih =>
      rw [show b :: bs = [b] ++ bs from rfl]
      refine listYBEPred_append_mid r (listYBEPred_singleton_singleton hybe a b _) ?_
      have hlen : (listExtendR r [a] [b]).2.length = 1 := length_listExtendR_snd r [a] [b]
      obtain ⟨a', ha'⟩ := List.length_eq_one_iff.mp hlen
      rw [ha']
      exact ih a' cs

private theorem listYBEPred_all {r : Y × Y → Y × Y} (hybe : IsYBESolution r)
    (as bs cs : List Y) : listYBEPred r as bs cs := by
  induction as generalizing bs cs with
  | nil =>
      simp only [listYBEPred, listExtendR_nil_left, and_self]
  | cons a as ih =>
      rw [show a :: as = [a] ++ as from rfl]
      exact listYBEPred_append_left r (listYBEPred_singleton_left hybe a _ _) (ih bs cs)

/-- The list-extension `Function.uncurry (listExtendR r)` satisfies the Yang--Baxter equation on
`List Y × List Y` whenever `r` satisfies the Yang--Baxter equation on `Y × Y`. -/
theorem isYBESolution_listExtendR {r : Y × Y → Y × Y} (hybe : IsYBESolution r) :
    IsYBESolution (Function.uncurry (listExtendR r)) := by
  rw [isYBESolution_iff_forall]
  intro as bs cs
  have h := listYBEPred_all hybe as bs cs
  dsimp only [listYBEPred] at h
  rcases h with ⟨h1, h2, h3⟩
  simp only [map12_def, map23_def, Function.uncurry_apply_pair]
  exact Prod.ext h1 (Prod.ext h2 h3)

end ListExtend

/-! ### Section 2: General Rewriting Congruence Descent for `listExtendR` -/

section ListDescent

variable {Y : Type*}

/-- Descent of `listSlideR r x` across any Thue equivalence `PaperLib.FreeMonoid.ThueEquiv R`
preserved on single rewriting rules of `R`. -/
theorem listSlideR_thueEquiv_of_step {r : Y × Y → Y × Y}
    {R : FreeMonoid Y → FreeMonoid Y → Prop}
    (hstep : ∀ (x : Y) (l r₀ : FreeMonoid Y), R l r₀ →
      PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listSlideR r x l.toList).1)
          (FreeMonoid.ofList (listSlideR r x r₀.toList).1) ∧
        (listSlideR r x l.toList).2 = (listSlideR r x r₀.toList).2)
    (x : Y) {u v : FreeMonoid Y} (huv : PaperLib.FreeMonoid.ThueEquiv R u v) :
    PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listSlideR r x u.toList).1)
        (FreeMonoid.ofList (listSlideR r x v.toList).1) ∧
      (listSlideR r x u.toList).2 = (listSlideR r x v.toList).2 := by
  induction huv generalizing x with
  | refl _ => exact ⟨PaperLib.FreeMonoid.ThueEquiv.refl _, rfl⟩
  | symm _ _ _ ih =>
      obtain ⟨h1, h2⟩ := ih x
      exact ⟨h1.symm, h2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h1a, h1b⟩ := ih₁ x
      obtain ⟨h2a, h2b⟩ := ih₂ x
      exact ⟨h1a.trans h2a, h1b.trans h2b⟩
  | rel _ _ hrs =>
      rcases hrs with ⟨p, q, l, r₀, hlr, rfl, rfl⟩
      simp only [FreeMonoid.toList_mul, listSlideR_append, FreeMonoid.ofList_append]
      obtain ⟨h1, h2⟩ := hstep (listSlideR r x p.toList).2 l r₀ hlr
      rw [h2]
      refine ⟨?_, rfl⟩
      simpa only [mul_assoc] using
        (PaperLib.FreeMonoid.ThueEquiv.refl _).mul
          (h1.mul (PaperLib.FreeMonoid.ThueEquiv.refl _))

/-- Left-argument congruence of `listExtendR r` under `PaperLib.FreeMonoid.ThueEquiv R`. -/
theorem listExtendR_thueEquiv_left {r : Y × Y → Y × Y}
    {R : FreeMonoid Y → FreeMonoid Y → Prop}
    (hstepR : ∀ (l r₀ : FreeMonoid Y) (y : Y), R l r₀ →
      (listExtendR r l.toList [y]).1 = (listExtendR r r₀.toList [y]).1 ∧
        PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r l.toList [y]).2)
          (FreeMonoid.ofList (listExtendR r r₀.toList [y]).2))
    {u₁ u₂ : FreeMonoid Y} (hu : PaperLib.FreeMonoid.ThueEquiv R u₁ u₂) (v : FreeMonoid Y) :
    PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r u₁.toList v.toList).1)
        (FreeMonoid.ofList (listExtendR r u₂.toList v.toList).1) ∧
      PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r u₁.toList v.toList).2)
        (FreeMonoid.ofList (listExtendR r u₂.toList v.toList).2) := by
  have hsingle : ∀ (y : Y) {a b : FreeMonoid Y}, PaperLib.FreeMonoid.ThueEquiv R a b →
      (listExtendR r a.toList [y]).1 = (listExtendR r b.toList [y]).1 ∧
        PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r a.toList [y]).2)
          (FreeMonoid.ofList (listExtendR r b.toList [y]).2) := by
    intro y a b hab
    induction hab generalizing y with
    | refl _ => exact ⟨rfl, PaperLib.FreeMonoid.ThueEquiv.refl _⟩
    | symm _ _ _ ih =>
        obtain ⟨h1, h2⟩ := ih y
        exact ⟨h1.symm, h2.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
        obtain ⟨h1a, h1b⟩ := ih₁ y
        obtain ⟨h2a, h2b⟩ := ih₂ y
        exact ⟨h1a.trans h2a, h1b.trans h2b⟩
    | rel _ _ hrs =>
        rcases hrs with ⟨p, q, l, r₀, hlr, rfl, rfl⟩
        simp only [FreeMonoid.toList_mul, listExtendR_append_left, FreeMonoid.ofList_append]
        have hlen : (listExtendR r q.toList [y]).1.length = 1 :=
          length_listExtendR_fst r q.toList [y]
        obtain ⟨y', hy'⟩ := List.length_eq_one_iff.mp hlen
        rw [hy']
        obtain ⟨h1, h2⟩ := hstepR l r₀ y' hlr
        rw [h1]
        refine ⟨rfl, ?_⟩
        simpa only [mul_assoc] using
          (PaperLib.FreeMonoid.ThueEquiv.refl _).mul
            (h2.mul (PaperLib.FreeMonoid.ThueEquiv.refl _))
  have hlist : ∀ (bs : List Y),
      PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r u₁.toList bs).1)
          (FreeMonoid.ofList (listExtendR r u₂.toList bs).1) ∧
        PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r u₁.toList bs).2)
          (FreeMonoid.ofList (listExtendR r u₂.toList bs).2) := by
    intro bs
    induction bs generalizing u₁ u₂ with
    | nil =>
        simp only [listExtendR_nil_right, FreeMonoid.ofList_toList]
        exact ⟨PaperLib.FreeMonoid.ThueEquiv.refl _, hu⟩
    | cons y bs ih =>
        rw [show y :: bs = [y] ++ bs from rfl]
        simp only [listExtendR_append_right, FreeMonoid.ofList_append]
        obtain ⟨hs1, hs2⟩ := hsingle y hu
        have hb := ih hs2
        simp only at hb
        rw [hs1]
        exact ⟨(PaperLib.FreeMonoid.ThueEquiv.refl _).mul hb.1, hb.2⟩
  exact hlist v.toList

/-- Right-argument congruence of `listExtendR r` under `PaperLib.FreeMonoid.ThueEquiv R`. -/
theorem listExtendR_thueEquiv_right {r : Y × Y → Y × Y}
    {R : FreeMonoid Y → FreeMonoid Y → Prop}
    (hstepL : ∀ (x : Y) (l r₀ : FreeMonoid Y), R l r₀ →
      PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listSlideR r x l.toList).1)
          (FreeMonoid.ofList (listSlideR r x r₀.toList).1) ∧
        (listSlideR r x l.toList).2 = (listSlideR r x r₀.toList).2)
    (u : FreeMonoid Y) {v₁ v₂ : FreeMonoid Y} (hv : PaperLib.FreeMonoid.ThueEquiv R v₁ v₂) :
    PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r u.toList v₁.toList).1)
        (FreeMonoid.ofList (listExtendR r u.toList v₂.toList).1) ∧
      PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r u.toList v₁.toList).2)
        (FreeMonoid.ofList (listExtendR r u.toList v₂.toList).2) := by
  suffices h : ∀ (as : List Y) {w₁ w₂ : FreeMonoid Y}, PaperLib.FreeMonoid.ThueEquiv R w₁ w₂ →
      PaperLib.FreeMonoid.ThueEquiv R (FreeMonoid.ofList (listExtendR r as w₁.toList).1)
          (FreeMonoid.ofList (listExtendR r as w₂.toList).1) ∧
        (listExtendR r as w₁.toList).2 = (listExtendR r as w₂.toList).2 by
    obtain ⟨h1, h2⟩ := h u.toList hv
    exact ⟨h1, h2 ▸ PaperLib.FreeMonoid.ThueEquiv.refl _⟩
  intro as w₁ w₂ hw
  induction as generalizing w₁ w₂ with
  | nil =>
      rw [listExtendR_nil_left, listExtendR_nil_left, FreeMonoid.ofList_toList,
        FreeMonoid.ofList_toList]
      exact ⟨hw, rfl⟩
  | cons a as ih =>
      obtain ⟨h1, h2⟩ := ih hw
      obtain ⟨s1, s2⟩ := listSlideR_thueEquiv_of_step hstepL a h1
      simp only [listExtendR_cons_left]
      exact ⟨s1, congrArg₂ List.cons s2 h2⟩

end ListDescent

/-! ### Section 3: The Structure Monoid $M(X, r)$ and Its Yang--Baxter Map $\bar{r}$ -/

section StructureMonoid

variable {X : Type*}

private theorem listSlideR_ybeMonoidRel_step {r : X × X → X × X} (hybe : IsYBESolution r)
    (x : X) (l r₀ : FreeMonoid X) (h : ybeMonoidRel r l r₀) :
    PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r)
        (FreeMonoid.ofList (listSlideR r x l.toList).1)
        (FreeMonoid.ofList (listSlideR r x r₀.toList).1) ∧
      (listSlideR r x l.toList).2 = (listSlideR r x r₀.toList).2 := by
  rw [ybeMonoidRel_iff] at h
  rcases h with ⟨a, b, rfl, rfl⟩
  have h3 := (isYBESolution_iff_forall r).mp hybe x a b
  simp only [map12_apply, map23_apply, Prod.mk.injEq] at h3
  rcases h3 with ⟨hs, ht1, ht2⟩
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    listSlideR_cons, listSlideR_nil]
  refine ⟨PaperLib.FreeMonoid.ThueEquiv.of_rule
      ((ybeMonoidRel_iff r _ _).mpr ⟨(r (x, a)).1, (r ((r (x, a)).2, b)).1, rfl, ?_⟩),
    ht2⟩
  rw [show FreeMonoid.ofList [(r (x, (r (a, b)).1)).1,
        (r ((r (x, (r (a, b)).1)).2, (r (a, b)).2)).1] =
      FreeMonoid.of (r (x, (r (a, b)).1)).1 *
        FreeMonoid.of (r ((r (x, (r (a, b)).1)).2, (r (a, b)).2)).1 from rfl,
    ← hs, ← ht1]

private theorem listExtendR_ybeMonoidRel_stepR {r : X × X → X × X} (hybe : IsYBESolution r)
    (l r₀ : FreeMonoid X) (y : X) (h : ybeMonoidRel r l r₀) :
    (listExtendR r l.toList [y]).1 = (listExtendR r r₀.toList [y]).1 ∧
      PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r)
        (FreeMonoid.ofList (listExtendR r l.toList [y]).2)
        (FreeMonoid.ofList (listExtendR r r₀.toList [y]).2) := by
  rw [ybeMonoidRel_iff] at h
  rcases h with ⟨a, b, rfl, rfl⟩
  have h3 := (isYBESolution_iff_forall r).mp hybe a b y
  simp only [map12_apply, map23_apply, Prod.mk.injEq] at h3
  rcases h3 with ⟨hs, ht1, ht2⟩
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    listExtendR_cons_left, listExtendR_nil_left, listSlideR_cons, listSlideR_nil]
  refine ⟨congrArg (fun t ↦ [t]) hs.symm, PaperLib.FreeMonoid.ThueEquiv.of_rule
    ((ybeMonoidRel_iff r _ _).mpr ⟨(r (a, (r (b, y)).1)).2, (r (b, y)).2, rfl, ?_⟩)⟩
  rw [show FreeMonoid.ofList [(r ((r (a, b)).1, (r ((r (a, b)).2, y)).1)).2,
        (r ((r (a, b)).2, y)).2] =
      FreeMonoid.of (r ((r (a, b)).1, (r ((r (a, b)).2, y)).1)).2 *
        FreeMonoid.of (r ((r (a, b)).2, y)).2 from rfl,
    ht1, ht2]

private theorem listExtendR_ybeMonoidRel_congr {r : X × X → X × X} (hybe : IsYBESolution r)
    {u₁ u₂ v₁ v₂ : FreeMonoid X}
    (hu : PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r) u₁ u₂)
    (hv : PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r) v₁ v₂) :
    PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r)
        (FreeMonoid.ofList (listExtendR r u₁.toList v₁.toList).1)
        (FreeMonoid.ofList (listExtendR r u₂.toList v₂.toList).1) ∧
      PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r)
        (FreeMonoid.ofList (listExtendR r u₁.toList v₁.toList).2)
        (FreeMonoid.ofList (listExtendR r u₂.toList v₂.toList).2) := by
  have hl := listExtendR_thueEquiv_left (listExtendR_ybeMonoidRel_stepR hybe) hu v₁
  have hr := listExtendR_thueEquiv_right (listSlideR_ybeMonoidRel_step hybe) u₂ hv
  exact ⟨hl.1.trans hr.1, hl.2.trans hr.2⟩

/-- The canonical Yang--Baxter map $\bar{r} : M(X, r) \times M(X, r) \to M(X, r) \times M(X, r)$
descending `listExtendR r` to the structure monoid $M(X, r)$ when $r$ satisfies YBE. -/
def structureMonoidR {r : X × X → X × X} (hybe : IsYBESolution r) :
    StructureMonoid r × StructureMonoid r → StructureMonoid r × StructureMonoid r :=
  let e := StructureMonoid.equivPresentedMonoid r
  fun p ↦
    let q := Quotient.lift₂
      (fun u v : FreeMonoid X ↦
        (PresentedMonoid.mk (ybeMonoidRel r)
            (FreeMonoid.ofList (listExtendR r u.toList v.toList).1),
          PresentedMonoid.mk (ybeMonoidRel r)
            (FreeMonoid.ofList (listExtendR r u.toList v.toList).2)))
      (fun u₁ v₁ u₂ v₂ hu hv ↦ by
        have hu' : PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r) u₁ u₂ :=
          PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mp (Quotient.sound hu)
        have hv' : PaperLib.FreeMonoid.ThueEquiv (ybeMonoidRel r) v₁ v₂ :=
          PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mp (Quotient.sound hv)
        have h := listExtendR_ybeMonoidRel_congr hybe hu' hv'
        exact Prod.ext
          (PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mpr h.1)
          (PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mpr h.2))
      (e p.1) (e p.2)
    (e.symm q.1, e.symm q.2)

@[simp]
theorem structureMonoidR_mk {r : X × X → X × X} (hybe : IsYBESolution r)
    (u v : FreeMonoid X) :
    structureMonoidR hybe (StructureMonoid.mk r u, StructureMonoid.mk r v) =
      (StructureMonoid.mk r (FreeMonoid.ofList (listExtendR r u.toList v.toList).1),
        StructureMonoid.mk r (FreeMonoid.ofList (listExtendR r u.toList v.toList).2)) := by
  dsimp only [structureMonoidR]
  rw [StructureMonoid.equivPresentedMonoid_mk, StructureMonoid.equivPresentedMonoid_mk]
  change ((StructureMonoid.equivPresentedMonoid r).symm
      (PresentedMonoid.mk (ybeMonoidRel r) _),
    (StructureMonoid.equivPresentedMonoid r).symm
      (PresentedMonoid.mk (ybeMonoidRel r) _)) = _
  rw [← StructureMonoid.equivPresentedMonoid_mk, ← StructureMonoid.equivPresentedMonoid_mk,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

@[simp]
theorem structureMonoidR_of {r : X × X → X × X} (hybe : IsYBESolution r) (a b : X) :
    structureMonoidR hybe (StructureMonoid.of r a, StructureMonoid.of r b) =
      (StructureMonoid.of r (ybeLeft r a b), StructureMonoid.of r (ybeRight r b a)) := by
  rw [← StructureMonoid.mk_of, ← StructureMonoid.mk_of, structureMonoidR_mk]
  simp only [FreeMonoid.toList_of, listExtendR_singleton, FreeMonoid.ofList_singleton,
    StructureMonoid.mk_of]

@[simp]
theorem structureMonoidR_one_right {r : X × X → X × X} (hybe : IsYBESolution r)
    (a : StructureMonoid r) :
    structureMonoidR hybe (a, 1) = (1, a) := by
  obtain ⟨u, rfl⟩ := StructureMonoid.surjective_mk r a
  rw [← map_one (StructureMonoid.mk r), structureMonoidR_mk]
  simp only [FreeMonoid.toList_one, listExtendR_nil_right, FreeMonoid.ofList_toList,
    FreeMonoid.ofList_nil, map_one]

@[simp]
theorem structureMonoidR_one_left {r : X × X → X × X} (hybe : IsYBESolution r)
    (b : StructureMonoid r) :
    structureMonoidR hybe (1, b) = (b, 1) := by
  obtain ⟨v, rfl⟩ := StructureMonoid.surjective_mk r b
  rw [← map_one (StructureMonoid.mk r), structureMonoidR_mk]
  simp only [FreeMonoid.toList_one, listExtendR_nil_left, FreeMonoid.ofList_toList,
    FreeMonoid.ofList_nil, map_one]

/-- Right concatenation hexagon for `structureMonoidR`. -/
theorem structureMonoidR_mul_right {r : X × X → X × X} (hybe : IsYBESolution r)
    (a b c : StructureMonoid r) :
    structureMonoidR hybe (a, b * c) =
      ((structureMonoidR hybe (a, b)).1 *
          (structureMonoidR hybe ((structureMonoidR hybe (a, b)).2, c)).1,
        (structureMonoidR hybe ((structureMonoidR hybe (a, b)).2, c)).2) := by
  obtain ⟨u, rfl⟩ := StructureMonoid.surjective_mk r a
  obtain ⟨v, rfl⟩ := StructureMonoid.surjective_mk r b
  obtain ⟨w, rfl⟩ := StructureMonoid.surjective_mk r c
  rw [← map_mul (StructureMonoid.mk r) v w, structureMonoidR_mk, structureMonoidR_mk,
    structureMonoidR_mk, FreeMonoid.toList_mul, listExtendR_append_right,
    FreeMonoid.ofList_append, map_mul]

/-- Left concatenation hexagon for `structureMonoidR`. -/
theorem structureMonoidR_mul_left {r : X × X → X × X} (hybe : IsYBESolution r)
    (a b c : StructureMonoid r) :
    structureMonoidR hybe (a * b, c) =
      ((structureMonoidR hybe (a, (structureMonoidR hybe (b, c)).1)).1,
        (structureMonoidR hybe (a, (structureMonoidR hybe (b, c)).1)).2 *
          (structureMonoidR hybe (b, c)).2) := by
  obtain ⟨u, rfl⟩ := StructureMonoid.surjective_mk r a
  obtain ⟨v, rfl⟩ := StructureMonoid.surjective_mk r b
  obtain ⟨w, rfl⟩ := StructureMonoid.surjective_mk r c
  rw [← map_mul (StructureMonoid.mk r) u v, structureMonoidR_mk, structureMonoidR_mk,
    structureMonoidR_mk, FreeMonoid.toList_mul, listExtendR_append_left,
    FreeMonoid.ofList_append, map_mul]

/-- Product preservation in $M(X, r)$: $\bar{r}(a, b)_1 \cdot \bar{r}(a, b)_2 = a \cdot b$. -/
theorem structureMonoidR_mul_eq {r : X × X → X × X} (hybe : IsYBESolution r)
    (a b : StructureMonoid r) :
    (structureMonoidR hybe (a, b)).1 * (structureMonoidR hybe (a, b)).2 = a * b := by
  have hslide : ∀ (x : X) (bs : List X),
      StructureMonoid.of r x * StructureMonoid.mk r (FreeMonoid.ofList bs) =
        StructureMonoid.mk r (FreeMonoid.ofList (listSlideR r x bs).1) *
          StructureMonoid.of r (listSlideR r x bs).2 := by
    intro x bs
    induction bs generalizing x with
    | nil =>
        simp only [listSlideR_nil, FreeMonoid.ofList_nil, map_one, mul_one, one_mul]
    | cons b bs ih =>
        rw [listSlideR_cons]
        have hcons : FreeMonoid.ofList (b :: bs) = FreeMonoid.of b * FreeMonoid.ofList bs := rfl
        have hcons2 : FreeMonoid.ofList ((r (x, b)).1 :: (listSlideR r (r (x, b)).2 bs).1) =
            FreeMonoid.of (r (x, b)).1 *
              FreeMonoid.ofList (listSlideR r (r (x, b)).2 bs).1 := rfl
        rw [hcons, map_mul, ← mul_assoc, StructureMonoid.mk_of r b,
          StructureMonoid.of_mul_of_eq r x b, mul_assoc, ih (r (x, b)).2, hcons2, map_mul,
          mul_assoc, StructureMonoid.mk_of]
  obtain ⟨u, rfl⟩ := StructureMonoid.surjective_mk r a
  obtain ⟨v, rfl⟩ := StructureMonoid.surjective_mk r b
  rw [structureMonoidR_mk]
  have hlist : ∀ (as bs : List X),
      StructureMonoid.mk r (FreeMonoid.ofList (listExtendR r as bs).1) *
          StructureMonoid.mk r (FreeMonoid.ofList (listExtendR r as bs).2) =
        StructureMonoid.mk r (FreeMonoid.ofList as) *
          StructureMonoid.mk r (FreeMonoid.ofList bs) := by
    intro as
    induction as with
    | nil =>
        intro bs
        simp only [listExtendR_nil_left, FreeMonoid.ofList_nil, map_one, mul_one, one_mul]
    | cons a as ih =>
        intro bs
        rw [listExtendR_cons_left]
        have hcons : FreeMonoid.ofList (a :: as) = FreeMonoid.of a * FreeMonoid.ofList as := rfl
        have hcons2 : FreeMonoid.ofList
            ((listSlideR r a (listExtendR r as bs).1).2 :: (listExtendR r as bs).2) =
            FreeMonoid.of (listSlideR r a (listExtendR r as bs).1).2 *
              FreeMonoid.ofList (listExtendR r as bs).2 := rfl
        rw [hcons2, map_mul, ← mul_assoc, StructureMonoid.mk_of,
          ← hslide a (listExtendR r as bs).1, mul_assoc, ih bs, hcons, map_mul, mul_assoc,
          StructureMonoid.mk_of]
  simpa only [FreeMonoid.ofList_toList] using hlist u.toList v.toList

/-- The induced map `structureMonoidR hybe` satisfies the set-theoretic Yang--Baxter equation
on $M(X, r)$. -/
theorem isYBESolution_structureMonoidR {r : X × X → X × X} (hybe : IsYBESolution r) :
    IsYBESolution (structureMonoidR hybe) := by
  rw [isYBESolution_iff_forall]
  intro a b c
  obtain ⟨u, rfl⟩ := StructureMonoid.surjective_mk r a
  obtain ⟨v, rfl⟩ := StructureMonoid.surjective_mk r b
  obtain ⟨w, rfl⟩ := StructureMonoid.surjective_mk r c
  have hl := (isYBESolution_iff_forall _).mp (isYBESolution_listExtendR hybe)
    u.toList v.toList w.toList
  simp only [map12_apply, map23_apply, Function.uncurry_apply_pair] at hl
  have h1 := congrArg (fun t ↦ StructureMonoid.mk r (FreeMonoid.ofList t.1)) hl
  have h2 := congrArg (fun t ↦ StructureMonoid.mk r (FreeMonoid.ofList t.2.1)) hl
  have h3 := congrArg (fun t ↦ StructureMonoid.mk r (FreeMonoid.ofList t.2.2)) hl
  change map12 (structureMonoidR hybe) (map23 (structureMonoidR hybe) (map12
    (structureMonoidR hybe)
      (StructureMonoid.mk r u, StructureMonoid.mk r v, StructureMonoid.mk r w))) =
    map23 (structureMonoidR hybe) (map12 (structureMonoidR hybe) (map23
      (structureMonoidR hybe)
      (StructureMonoid.mk r u, StructureMonoid.mk r v, StructureMonoid.mk r w)))
  simp only [map12_apply, map23_apply, structureMonoidR_mk]
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Positive nontriviality witness: on `Fin 2` with `Prod.swap`, the structure monoid $M(X, r)$
is nontrivial, `StructureMonoid.of` is injective, and `structureMonoidR` satisfies YBE. -/
theorem exists_nontrivial_structureMonoid_injective :
    ∃ (X : Type) (_ : Nontrivial X) (r : X × X → X × X),
      Nontrivial (StructureMonoid r) ∧
      Function.Injective (StructureMonoid.of r) ∧
      ∃ hybe : IsYBESolution r, IsYBESolution (structureMonoidR hybe) :=
  ⟨Fin 2, inferInstance, Prod.swap,
    ⟨⟨StructureMonoid.of Prod.swap 0, StructureMonoid.of Prod.swap 1,
      fun h ↦ absurd (StructureMonoid.of_injective Prod.swap h) (by decide)⟩⟩,
    StructureMonoid.of_injective Prod.swap,
    isYBESolution_swap, isYBESolution_structureMonoidR isYBESolution_swap⟩

end StructureMonoid

end YangBaxter
