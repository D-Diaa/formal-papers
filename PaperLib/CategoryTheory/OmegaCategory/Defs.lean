module

public import Mathlib.CategoryTheory.Comma.Arrow

import Mathlib.Data.Fintype.Basic

/-!
# Street Single-Sorted One-Categories and Two-Categories

This module develops the foundational finite-dimensional layers of Street's single-sorted
algebraic hierarchy of strict higher categories, together with its canonical functorial bridge
from Mathlib categories via total arrow types:
1. **Single-Sorted $1$-Categories**:
   Axiomatized single-sorted $1$-category structures `CategoryTheory.StreetOneCat`, fixed-point
   $0$-cells `CategoryTheory.StreetOneCat.IsZeroCell`, discrete structures
   `CategoryTheory.StreetOneCat.discrete`, the canonical arrow-category construction
   `CategoryTheory.StreetOneCat.ofArrow` on `CategoryTheory.Arrow C`, and structure-preserving
   functors `CategoryTheory.IsStreetOneFunctor` and `CategoryTheory.StreetOneFunctor`.
2. **Single-Sorted $2$-Categories**:
   The mutual compatibility predicate `CategoryTheory.IsStreetTwoCat` (globularity, boundary
   functoriality of horizontal composition, and middle-four interchange) between two
   single-sorted $1$-category structures on a common carrier, together with derived vertical
   boundary preservation, horizontal $1$-cell closure, and discrete-level characterizations.

## Main declarations

- `CategoryTheory.StreetOneCat`, `CategoryTheory.StreetOneCat.IsZeroCell`,
  `CategoryTheory.StreetOneCat.discrete`, `CategoryTheory.StreetOneCat.ofArrow`
- `CategoryTheory.IsStreetOneFunctor`, `CategoryTheory.StreetOneFunctor`,
  `CategoryTheory.IsStreetOneFunctor.mapArrow`, `CategoryTheory.StreetOneFunctor.ofFunctor`
- `CategoryTheory.IsStreetTwoCat`, `CategoryTheory.isStreetTwoCat_iff_minimal`,
  `CategoryTheory.IsStreetTwoCat.src_low_comp_high`,
  `CategoryTheory.IsStreetTwoCat.tgt_low_comp_high`, `CategoryTheory.IsStreetTwoCat.interchange`,
  `CategoryTheory.IsStreetTwoCat.interchange_of_three`,
  `CategoryTheory.IsStreetTwoCat.isZeroCell_high_comp_low`,
  `CategoryTheory.isStreetTwoCat_discrete_right`, `CategoryTheory.isStreetTwoCat_discrete_left_iff`
-/

@[expose] public section

section StreetOneCategory

namespace CategoryTheory

/-- A single-sorted $1$-category structure on a carrier type `C` in Street's sense, consisting of
source and target maps `src, tgt : C → C` and partial composition `comp` on composable pairs
`(a, b)` with `src a = tgt b`, subject to idempotence and mutual absorption of `src` and `tgt`,
composite boundary laws, right and left unit laws along fixed points, and associativity. -/
structure StreetOneCat (C : Type*) where
  /-- The source map $s : C \to C$. -/
  src : C → C
  /-- The target map $t : C \to C$. -/
  tgt : C → C
  /-- Partial composition $a * b$ defined whenever $s(a) = t(b)$. -/
  comp : ∀ (a b : C), src a = tgt b → C
  /-- Idempotence of the source map: $s(s(a)) = s(a)$. -/
  src_src : ∀ a : C, src (src a) = src a
  /-- Target of a source: $t(s(a)) = s(a)$. -/
  tgt_src : ∀ a : C, tgt (src a) = src a
  /-- Idempotence of the target map: $t(t(a)) = t(a)$. -/
  tgt_tgt : ∀ a : C, tgt (tgt a) = tgt a
  /-- Source of a target: $s(t(a)) = t(a)$. -/
  src_tgt : ∀ a : C, src (tgt a) = tgt a
  /-- Source of a composite: $s(a * b) = s(b)$. -/
  src_comp : ∀ {a b : C} (h : src a = tgt b), src (comp a b h) = src b
  /-- Target of a composite: $t(a * b) = t(a)$. -/
  tgt_comp_eq : ∀ {a b : C} (h : src a = tgt b), tgt (comp a b h) = tgt a
  /-- Right identity law along target-fixed cells: $t(v) = v \implies a * v = a$. -/
  comp_right_id : ∀ {a v : C}, tgt v = v → ∀ (h : src a = tgt v), comp a v h = a
  /-- Left identity law along source-fixed cells: $s(u) = u \implies u * a = a$. -/
  comp_left_id : ∀ {u a : C}, src u = u → ∀ (h : src u = tgt a), comp u a h = a
  /-- Proof-irrelevant associativity of partial composition: $a * (b * c) = (a * b) * c$. -/
  comp_assoc' : ∀ {a b c : C} (hab : src a = tgt b) (hbc : src b = tgt c)
      (ha_bc : src a = tgt (comp b c hbc)) (hab_c : src (comp a b hab) = tgt c),
      comp a (comp b c hbc) ha_bc = comp (comp a b hab) c hab_c

namespace StreetOneCat

variable {C : Type*}

attribute [simp, grind =] src_src tgt_src tgt_tgt src_tgt src_comp tgt_comp_eq

/-- Source projection of `StreetOneCat.mk`. -/
@[simp]
lemma mk_src (s t : C → C) (m : ∀ a b : C, s a = t b → C)
    (hss : ∀ a : C, s (s a) = s a) (hts : ∀ a : C, t (s a) = s a)
    (htt : ∀ a : C, t (t a) = t a) (hst : ∀ a : C, s (t a) = t a)
    (hsc : ∀ {a b : C} (h : s a = t b), s (m a b h) = s b)
    (htc : ∀ {a b : C} (h : s a = t b), t (m a b h) = t a)
    (hr : ∀ {a v : C}, t v = v → ∀ (h : s a = t v), m a v h = a)
    (hl : ∀ {u a : C}, s u = u → ∀ (h : s u = t a), m u a h = a)
    (ha : ∀ {a b c : C} (hab : s a = t b) (hbc : s b = t c)
      (ha_bc : s a = t (m b c hbc)) (hab_c : s (m a b hab) = t c),
      m a (m b c hbc) ha_bc = m (m a b hab) c hab_c) :
    (StreetOneCat.mk s t m hss hts htt hst hsc htc hr hl ha).src = s := rfl

/-- Target projection of `StreetOneCat.mk`. -/
@[simp]
lemma mk_tgt (s t : C → C) (m : ∀ a b : C, s a = t b → C)
    (hss : ∀ a : C, s (s a) = s a) (hts : ∀ a : C, t (s a) = s a)
    (htt : ∀ a : C, t (t a) = t a) (hst : ∀ a : C, s (t a) = t a)
    (hsc : ∀ {a b : C} (h : s a = t b), s (m a b h) = s b)
    (htc : ∀ {a b : C} (h : s a = t b), t (m a b h) = t a)
    (hr : ∀ {a v : C}, t v = v → ∀ (h : s a = t v), m a v h = a)
    (hl : ∀ {u a : C}, s u = u → ∀ (h : s u = t a), m u a h = a)
    (ha : ∀ {a b c : C} (hab : s a = t b) (hbc : s b = t c)
      (ha_bc : s a = t (m b c hbc)) (hab_c : s (m a b hab) = t c),
      m a (m b c hbc) ha_bc = m (m a b hab) c hab_c) :
    (StreetOneCat.mk s t m hss hts htt hst hsc htc hr hl ha).tgt = t := rfl

/-- Partial composition projection of `StreetOneCat.mk`. -/
@[simp]
lemma mk_comp (s t : C → C) (m : ∀ a b : C, s a = t b → C)
    (hss : ∀ a : C, s (s a) = s a) (hts : ∀ a : C, t (s a) = s a)
    (htt : ∀ a : C, t (t a) = t a) (hst : ∀ a : C, s (t a) = t a)
    (hsc : ∀ {a b : C} (h : s a = t b), s (m a b h) = s b)
    (htc : ∀ {a b : C} (h : s a = t b), t (m a b h) = t a)
    (hr : ∀ {a v : C}, t v = v → ∀ (h : s a = t v), m a v h = a)
    (hl : ∀ {u a : C}, s u = u → ∀ (h : s u = t a), m u a h = a)
    (ha : ∀ {a b c : C} (hab : s a = t b) (hbc : s b = t c)
      (ha_bc : s a = t (m b c hbc)) (hab_c : s (m a b hab) = t c),
      m a (m b c hbc) ha_bc = m (m a b hab) c hab_c)
    (a b : C) (h : s a = t b) :
    (StreetOneCat.mk s t m hss hts htt hst hsc htc hr hl ha).comp a b h = m a b h := rfl

/-- Two single-sorted $1$-category structures on `C` are equal if their source, target, and
partial composition operations agree pointwise. -/
@[ext]
lemma ext {D₁ D₂ : StreetOneCat C} (hsrc : ∀ x, D₁.src x = D₂.src x)
    (htgt : ∀ x, D₁.tgt x = D₂.tgt x)
    (hcomp : ∀ (a b : C) (h₁ : D₁.src a = D₁.tgt b) (h₂ : D₂.src a = D₂.tgt b),
      D₁.comp a b h₁ = D₂.comp a b h₂) :
    D₁ = D₂ := by
  rcases D₁ with ⟨s₁, t₁, m₁, _, _, _, _, _, _, _, _, _⟩
  rcases D₂ with ⟨s₂, t₂, m₂, _, _, _, _, _, _, _, _, _⟩
  have hs : s₁ = s₂ := funext hsrc
  have ht : t₁ = t₂ := funext htgt
  subst hs ht
  have hm : m₁ = m₂ := funext fun a ↦ funext fun b ↦ funext fun h ↦ hcomp a b h h
  subst hm
  rfl

/-- Composition is proof-irrelevant in the composability witness `h : D.src a = D.tgt b`. -/
lemma comp_congr {D : StreetOneCat C} {a b : C} (h₁ h₂ : D.src a = D.tgt b) :
    D.comp a b h₁ = D.comp a b h₂ := rfl

/-- Equality congruence for `StreetOneCat.comp` across equal cells. -/
lemma comp_congr_cells {D : StreetOneCat C} {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : D.src a₁ = D.tgt b₁) (h₂ : D.src a₂ = D.tgt b₂) :
    D.comp a₁ b₁ h₁ = D.comp a₂ b₂ h₂ := by
  subst ha hb
  rfl

/-- Associativity of single-sorted composition $a * (b * c) = (a * b) * c$ with canonically
derived outer composability witnesses. -/
lemma comp_assoc (D : StreetOneCat C) {a b c : C}
    (hab : D.src a = D.tgt b) (hbc : D.src b = D.tgt c) :
    D.comp a (D.comp b c hbc) (hab.trans (D.tgt_comp_eq hbc).symm) =
      D.comp (D.comp a b hab) c ((D.src_comp hab).trans hbc) :=
  D.comp_assoc' hab hbc _ _

/-- In a single-sorted $1$-category, fixed points of `src` and fixed points of `tgt` coincide. -/
lemma src_eq_self_iff_tgt_eq_self (D : StreetOneCat C) (x : C) :
    D.src x = x ↔ D.tgt x = x :=
  ⟨fun hx ↦ (congrArg D.tgt hx.symm).trans ((D.tgt_src x).trans hx),
   fun hx ↦ (congrArg D.src hx.symm).trans ((D.src_tgt x).trans hx)⟩

/-- An element $x \in C$ is a $0$-cell (object or identity) of `D` if it is a fixed point of the
source map `D.src`. -/
def IsZeroCell (D : StreetOneCat C) (x : C) : Prop := D.src x = x

/-- Characterization of $0$-cells of a single-sorted $1$-category as fixed points of `src`. -/
@[simp, grind =]
lemma isZeroCell_iff (D : StreetOneCat C) (x : C) :
    D.IsZeroCell x ↔ D.src x = x := Iff.rfl

/-- A cell of a single-sorted $1$-category is a $0$-cell if and only if it is fixed by `tgt`. -/
lemma isZeroCell_iff_tgt_eq_self (D : StreetOneCat C) (x : C) :
    D.IsZeroCell x ↔ D.tgt x = x := D.src_eq_self_iff_tgt_eq_self x

/-- Every source $s(a)$ in a single-sorted $1$-category is a $0$-cell. -/
lemma isZeroCell_src (D : StreetOneCat C) (a : C) : D.IsZeroCell (D.src a) := D.src_src a

/-- Every target $t(a)$ in a single-sorted $1$-category is a $0$-cell. -/
lemma isZeroCell_tgt (D : StreetOneCat C) (a : C) : D.IsZeroCell (D.tgt a) := D.src_tgt a

/-- Every cell $a$ satisfies the right unit law $a * s(a) = a$. -/
lemma comp_src (D : StreetOneCat C) (a : C) :
    D.comp a (D.src a) (D.tgt_src a).symm = a :=
  D.comp_right_id (D.tgt_src a) (D.tgt_src a).symm

/-- Every cell $a$ satisfies the left unit law $t(a) * a = a$. -/
lemma tgt_comp (D : StreetOneCat C) (a : C) :
    D.comp (D.tgt a) a (D.src_tgt a) = a :=
  D.comp_left_id (D.src_tgt a) (D.src_tgt a)

/-- Composing any cell on the right with a $0$-cell yields the cell itself. -/
lemma comp_eq_of_isZeroCell (D : StreetOneCat C) {u v : C}
    (hv : D.IsZeroCell v) (h : D.src u = D.tgt v) :
    D.comp u v h = u :=
  D.comp_right_id ((D.isZeroCell_iff_tgt_eq_self v).mp hv) h

/-- Composing any cell on the left with a $0$-cell yields the cell itself. -/
lemma left_comp_eq_of_isZeroCell (D : StreetOneCat C) {u v : C}
    (hu : D.IsZeroCell u) (h : D.src u = D.tgt v) :
    D.comp u v h = v :=
  D.comp_left_id hu h

/-- If two $0$-cells are composable, they are equal. -/
lemma eq_of_isZeroCell_composable (D : StreetOneCat C) {u v : C}
    (hu : D.IsZeroCell u) (hv : D.IsZeroCell v) (h : D.src u = D.tgt v) : u = v :=
  hu.symm.trans (h.trans ((D.isZeroCell_iff_tgt_eq_self v).mp hv))

/-- Discrete single-sorted $1$-category on `C`, in which every element is its own source, target,
and composite. -/
def discrete (C : Type*) : StreetOneCat C where
  src x := x
  tgt x := x
  comp a _ _ := a
  src_src _ := rfl
  tgt_src _ := rfl
  tgt_tgt _ := rfl
  src_tgt _ := rfl
  src_comp h := h
  tgt_comp_eq _ := rfl
  comp_right_id _ _ := rfl
  comp_left_id _ h := h
  comp_assoc' _ _ _ _ := rfl

/-- Unfolding equation for `StreetOneCat.discrete`. -/
lemma discrete_def (C : Type*) :
    discrete C =
      { src := fun x ↦ x, tgt := fun x ↦ x, comp := fun a _ _ ↦ a,
        src_src := fun _ ↦ rfl, tgt_src := fun _ ↦ rfl,
        tgt_tgt := fun _ ↦ rfl, src_tgt := fun _ ↦ rfl,
        src_comp := fun h ↦ h, tgt_comp_eq := fun _ ↦ rfl,
        comp_right_id := fun _ _ ↦ rfl, comp_left_id := fun _ h ↦ h,
        comp_assoc' := fun _ _ _ _ ↦ rfl } := rfl

/-- Source map of `StreetOneCat.discrete C`. -/
@[simp, grind =]
lemma discrete_src (x : C) : (discrete C).src x = x := rfl

/-- Target map of `StreetOneCat.discrete C`. -/
@[simp, grind =]
lemma discrete_tgt (x : C) : (discrete C).tgt x = x := rfl

/-- Partial composition in `StreetOneCat.discrete C`. -/
@[simp, grind =]
lemma discrete_comp (a b : C) (h : (discrete C).src a = (discrete C).tgt b) :
    (discrete C).comp a b h = a := rfl

/-- Every element of a discrete single-sorted $1$-category is a $0$-cell. -/
lemma isZeroCell_discrete (x : C) : (discrete C).IsZeroCell x := rfl

end StreetOneCat

end CategoryTheory

end StreetOneCategory

section MathlibArrowBridge

namespace CategoryTheory

namespace StreetOneCat

private lemma arrow_hom_of_eq {C : Type*} [Category C] {f g : Arrow C} (h : f = g) :
    f.hom = eqToHom (congrArg Arrow.left h) ≫ g.hom ≫ eqToHom (congrArg Arrow.right h).symm := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Canonical single-sorted $1$-category structure on the total morphism type `Arrow C` of any
Mathlib category `C`: $0$-cells are identity arrows `Arrow.mk (𝟙 f.left)` and partial composition
concatenates composable morphisms in diagrammatic order. -/
def ofArrow (C : Type*) [Category C] : StreetOneCat (Arrow C) where
  src f := Arrow.mk (𝟙 f.left)
  tgt f := Arrow.mk (𝟙 f.right)
  comp a b h := Arrow.mk (b.hom ≫ eqToHom (congrArg Arrow.left h).symm ≫ a.hom)
  src_src _ := rfl
  tgt_src _ := rfl
  tgt_tgt _ := rfl
  src_tgt _ := rfl
  src_comp _ := rfl
  tgt_comp_eq _ := rfl
  comp_right_id {a v} hv h := by
    have hvl : v.right = v.left := congrArg Arrow.left hv
    have hvhom : v.hom = eqToHom hvl.symm := by
      have hh := arrow_hom_of_eq hv.symm
      simpa only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.comp_id,
        eqToHom_refl] using hh
    have hleft : (Arrow.mk (v.hom ≫ eqToHom (congrArg Arrow.left h).symm ≫ a.hom)).left =
        a.left := by
      simpa only [Arrow.mk_left] using hvl.symm.trans (congrArg Arrow.left h).symm
    refine Arrow.ext hleft rfl ?_
    simp only [Arrow.mk_hom, hvhom, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  comp_left_id {u a} hu h := by
    have hur : u.left = u.right := congrArg Arrow.right hu
    have hul : u.left = a.right := congrArg Arrow.left h
    have huhom : u.hom = eqToHom hur := by
      have hh := arrow_hom_of_eq hu.symm
      simpa only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.id_comp,
        eqToHom_refl] using hh
    have hright : (Arrow.mk (a.hom ≫ eqToHom (congrArg Arrow.left h).symm ≫ u.hom)).right =
        a.right := by
      simpa only [Arrow.mk_right] using hur.symm.trans hul
    refine Arrow.ext rfl hright ?_
    simp only [Arrow.mk_left, Arrow.mk_hom, huhom, eqToHom_trans, eqToHom_refl, Category.id_comp]
  comp_assoc' hab hbc _ _ := by
    refine Arrow.ext rfl rfl ?_
    simp only [Arrow.mk_hom, Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Source map of `StreetOneCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_src {C : Type*} [Category C] (f : Arrow C) :
    (ofArrow C).src f = Arrow.mk (𝟙 f.left) := rfl

/-- Target map of `StreetOneCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_tgt {C : Type*} [Category C] (f : Arrow C) :
    (ofArrow C).tgt f = Arrow.mk (𝟙 f.right) := rfl

/-- Partial composition in `StreetOneCat.ofArrow C`. -/
@[simp, grind =]
lemma ofArrow_comp {C : Type*} [Category C] (a b : Arrow C)
    (h : (ofArrow C).src a = (ofArrow C).tgt b) :
    (ofArrow C).comp a b h =
      Arrow.mk (b.hom ≫ eqToHom (congrArg Arrow.left h).symm ≫ a.hom) := rfl

/-- Unfolding equation for `StreetOneCat.ofArrow`. -/
lemma ofArrow_def (C : Type*) [Category C] :
    ofArrow C =
      { src := fun f ↦ Arrow.mk (𝟙 f.left), tgt := fun f ↦ Arrow.mk (𝟙 f.right),
        comp := fun a b h ↦ Arrow.mk (b.hom ≫ eqToHom (congrArg Arrow.left h).symm ≫ a.hom),
        src_src := (ofArrow C).src_src, tgt_src := (ofArrow C).tgt_src,
        tgt_tgt := (ofArrow C).tgt_tgt, src_tgt := (ofArrow C).src_tgt,
        src_comp := (ofArrow C).src_comp, tgt_comp_eq := (ofArrow C).tgt_comp_eq,
        comp_right_id := (ofArrow C).comp_right_id, comp_left_id := (ofArrow C).comp_left_id,
        comp_assoc' := (ofArrow C).comp_assoc' } := rfl

/-- An arrow in `Arrow C` is a $0$-cell of `StreetOneCat.ofArrow C` if and only if its domain and
codomain are equal and its underlying morphism is `eqToHom`. -/
lemma isZeroCell_ofArrow_iff {C : Type*} [Category C] (f : Arrow C) :
    (ofArrow C).IsZeroCell f ↔ ∃ h : f.left = f.right, f.hom = eqToHom h := by
  rw [isZeroCell_iff, ofArrow_src]
  constructor
  · intro hf
    refine ⟨congrArg Arrow.right hf, ?_⟩
    simpa only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.id_comp, eqToHom_refl] using
      arrow_hom_of_eq hf.symm
  · rintro ⟨hr, hhom⟩
    refine Arrow.ext rfl hr ?_
    simp only [Arrow.mk_hom, hhom, eqToHom_trans, eqToHom_refl, Category.id_comp]

end StreetOneCat

/-- Predicate asserting that a function `f : C → D` between carriers of single-sorted
$1$-categories preserves sources, targets, and composites. -/
def IsStreetOneFunctor {C D : Type*} (C₁ : StreetOneCat C) (D₁ : StreetOneCat D)
    (f : C → D) : Prop :=
  (∀ x : C, f (C₁.src x) = D₁.src (f x)) ∧
  (∀ x : C, f (C₁.tgt x) = D₁.tgt (f x)) ∧
  (∀ (a b : C) (h : C₁.src a = C₁.tgt b),
    ∃ h' : D₁.src (f a) = D₁.tgt (f b), f (C₁.comp a b h) = D₁.comp (f a) (f b) h')

/-- Unfolding characterization of `IsStreetOneFunctor`. -/
@[grind =]
lemma isStreetOneFunctor_iff {C D : Type*} (C₁ : StreetOneCat C) (D₁ : StreetOneCat D)
    (f : C → D) :
    IsStreetOneFunctor C₁ D₁ f ↔
      (∀ x : C, f (C₁.src x) = D₁.src (f x)) ∧
      (∀ x : C, f (C₁.tgt x) = D₁.tgt (f x)) ∧
      (∀ (a b : C) (h : C₁.src a = C₁.tgt b),
        ∃ h' : D₁.src (f a) = D₁.tgt (f b), f (C₁.comp a b h) = D₁.comp (f a) (f b) h') :=
  Iff.rfl

namespace IsStreetOneFunctor

variable {C D E : Type*} {C₁ : StreetOneCat C} {D₁ : StreetOneCat D}
  {E₁ : StreetOneCat E} {f : C → D} {g : D → E}

/-- A single-sorted $1$-functor preserves source cells: $f(s(x)) = s(f(x))$. -/
lemma map_src (hf : IsStreetOneFunctor C₁ D₁ f) (x : C) :
    f (C₁.src x) = D₁.src (f x) := hf.1 x

/-- A single-sorted $1$-functor preserves target cells: $f(t(x)) = t(f(x))$. -/
lemma map_tgt (hf : IsStreetOneFunctor C₁ D₁ f) (x : C) :
    f (C₁.tgt x) = D₁.tgt (f x) := hf.2.1 x

/-- A single-sorted $1$-functor preserves composability and partial composites. -/
lemma exists_map_comp (hf : IsStreetOneFunctor C₁ D₁ f) {a b : C} (h : C₁.src a = C₁.tgt b) :
    ∃ h' : D₁.src (f a) = D₁.tgt (f b), f (C₁.comp a b h) = D₁.comp (f a) (f b) h' :=
  hf.2.2 a b h

/-- A single-sorted $1$-functor preserves partial composites for any target composability
witness. -/
lemma map_comp (hf : IsStreetOneFunctor C₁ D₁ f) {a b : C} (h : C₁.src a = C₁.tgt b)
    (h' : D₁.src (f a) = D₁.tgt (f b)) :
    f (C₁.comp a b h) = D₁.comp (f a) (f b) h' := by
  obtain ⟨_, heq⟩ := hf.exists_map_comp h
  exact heq

/-- A single-sorted $1$-functor maps $0$-cells to $0$-cells. -/
lemma map_isZeroCell (hf : IsStreetOneFunctor C₁ D₁ f) {x : C} (hx : C₁.IsZeroCell x) :
    D₁.IsZeroCell (f x) := by
  rw [StreetOneCat.isZeroCell_iff] at hx ⊢
  rw [← hf.map_src x, hx]

/-- The identity map on `C` is a single-sorted $1$-functor. -/
lemma id (C₁ : StreetOneCat C) : IsStreetOneFunctor C₁ C₁ _root_.id :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ h ↦ ⟨h, rfl⟩⟩

/-- Composition of single-sorted $1$-functors is a single-sorted $1$-functor. -/
lemma comp (hf : IsStreetOneFunctor C₁ D₁ f) (hg : IsStreetOneFunctor D₁ E₁ g) :
    IsStreetOneFunctor C₁ E₁ (g ∘ f) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun a b h ↦ ?_⟩
  · simp only [Function.comp_apply, hf.map_src, hg.map_src]
  · simp only [Function.comp_apply, hf.map_tgt, hg.map_tgt]
  · obtain ⟨h₁, heq₁⟩ := hf.exists_map_comp h
    obtain ⟨h₂, heq₂⟩ := hg.exists_map_comp h₁
    exact ⟨h₂, by simp only [Function.comp_apply, heq₁, heq₂]⟩

/-- Every Mathlib functor `F : C ⥤ D` induces a single-sorted $1$-functor between
`StreetOneCat.ofArrow C` and `StreetOneCat.ofArrow D` via `F.mapArrow.obj`. -/
lemma mapArrow {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    IsStreetOneFunctor (StreetOneCat.ofArrow C) (StreetOneCat.ofArrow D) F.mapArrow.obj := by
  refine ⟨fun f ↦ ?_, fun f ↦ ?_, fun a b h ↦ ?_⟩
  · simp only [StreetOneCat.ofArrow_src, Functor.mapArrow_obj, Arrow.mk_left, Arrow.mk_hom,
      Functor.map_id]
  · simp only [StreetOneCat.ofArrow_tgt, Functor.mapArrow_obj, Arrow.mk_left, Arrow.mk_right,
      Arrow.mk_hom, Functor.map_id]
  · have hab : a.left = b.right := by
      simpa only [StreetOneCat.ofArrow_src, StreetOneCat.ofArrow_tgt, Arrow.mk_left] using
        congrArg Arrow.left h
    have h' : (StreetOneCat.ofArrow D).src (F.mapArrow.obj a) =
        (StreetOneCat.ofArrow D).tgt (F.mapArrow.obj b) := by
      simp only [StreetOneCat.ofArrow_src, StreetOneCat.ofArrow_tgt, Functor.mapArrow_obj,
        Arrow.mk_left, Arrow.mk_right]
      rw [hab]
    refine ⟨h', ?_⟩
    change Arrow.mk (F.map (b.hom ≫ eqToHom hab.symm ≫ a.hom)) =
      Arrow.mk (F.map b.hom ≫ eqToHom (congrArg F.obj hab.symm) ≫ F.map a.hom)
    simp only [Functor.map_comp, eqToHom_map]

end IsStreetOneFunctor

/-- Bundled functor between single-sorted $1$-categories `C₁` and `D₁`. -/
@[ext]
structure StreetOneFunctor {C D : Type*} (C₁ : StreetOneCat C) (D₁ : StreetOneCat D) where
  /-- Underlying function between cells. -/
  toFun : C → D
  /-- Preservation of sources: $f(s(x)) = s(f(x))$. -/
  map_src' : ∀ x : C, toFun (C₁.src x) = D₁.src (toFun x)
  /-- Preservation of targets: $f(t(x)) = t(f(x))$. -/
  map_tgt' : ∀ x : C, toFun (C₁.tgt x) = D₁.tgt (toFun x)
  /-- Preservation of partial composites. -/
  map_comp' : ∀ {a b : C} (h : C₁.src a = C₁.tgt b)
    (h' : D₁.src (toFun a) = D₁.tgt (toFun b)),
    toFun (C₁.comp a b h) = D₁.comp (toFun a) (toFun b) h'

namespace StreetOneFunctor

variable {C D E : Type*} {C₁ : StreetOneCat C} {D₁ : StreetOneCat D} {E₁ : StreetOneCat E}

/-- Underlying cell function of `StreetOneFunctor.mk`. -/
@[simp]
lemma mk_toFun (f : C → D) (hs : ∀ x : C, f (C₁.src x) = D₁.src (f x))
    (ht : ∀ x : C, f (C₁.tgt x) = D₁.tgt (f x))
    (hm : ∀ {a b : C} (h : C₁.src a = C₁.tgt b) (h' : D₁.src (f a) = D₁.tgt (f b)),
      f (C₁.comp a b h) = D₁.comp (f a) (f b) h') :
    (StreetOneFunctor.mk f hs ht hm).toFun = f := rfl

/-- The underlying map of a bundled `StreetOneFunctor` satisfies `IsStreetOneFunctor`. -/
lemma isStreetOneFunctor (F : StreetOneFunctor C₁ D₁) :
    IsStreetOneFunctor C₁ D₁ F.toFun := by
  refine ⟨F.map_src', F.map_tgt', fun a b h ↦ ?_⟩
  have h' : D₁.src (F.toFun a) = D₁.tgt (F.toFun b) := by
    rw [← F.map_src', ← F.map_tgt', h]
  exact ⟨h', F.map_comp' h h'⟩

/-- Constructs a bundled `StreetOneFunctor` from a function satisfying `IsStreetOneFunctor`. -/
def ofIsStreetOneFunctor (f : C → D) (hf : IsStreetOneFunctor C₁ D₁ f) :
    StreetOneFunctor C₁ D₁ where
  toFun := f
  map_src' := hf.map_src
  map_tgt' := hf.map_tgt
  map_comp' h h' := hf.map_comp h h'

/-- Underlying cell function of `StreetOneFunctor.ofIsStreetOneFunctor`. -/
@[simp, grind =]
lemma ofIsStreetOneFunctor_toFun (f : C → D) (hf : IsStreetOneFunctor C₁ D₁ f) :
    (ofIsStreetOneFunctor f hf).toFun = f := rfl

/-- Unfolding equation for `StreetOneFunctor.ofIsStreetOneFunctor`. -/
lemma ofIsStreetOneFunctor_def (f : C → D) (hf : IsStreetOneFunctor C₁ D₁ f) :
    ofIsStreetOneFunctor f hf =
      { toFun := f, map_src' := hf.map_src, map_tgt' := hf.map_tgt,
        map_comp' := fun h h' ↦ hf.map_comp h h' } := rfl

/-- Identity bundled `StreetOneFunctor` on `C₁`. -/
def id (C₁ : StreetOneCat C) : StreetOneFunctor C₁ C₁ :=
  ofIsStreetOneFunctor _root_.id (IsStreetOneFunctor.id C₁)

/-- Underlying cell function of `StreetOneFunctor.id`. -/
@[simp, grind =]
lemma id_toFun (C₁ : StreetOneCat C) : (id C₁).toFun = _root_.id := rfl

/-- Unfolding equation for `StreetOneFunctor.id`. -/
lemma id_def (C₁ : StreetOneCat C) :
    id C₁ = ofIsStreetOneFunctor _root_.id (IsStreetOneFunctor.id C₁) := rfl

/-- Composition of bundled `StreetOneFunctor`s. -/
def comp (F : StreetOneFunctor C₁ D₁) (G : StreetOneFunctor D₁ E₁) :
    StreetOneFunctor C₁ E₁ :=
  ofIsStreetOneFunctor (G.toFun ∘ F.toFun) (F.isStreetOneFunctor.comp G.isStreetOneFunctor)

/-- Underlying cell function of `StreetOneFunctor.comp`. -/
@[simp, grind =]
lemma comp_toFun (F : StreetOneFunctor C₁ D₁) (G : StreetOneFunctor D₁ E₁) :
    (F.comp G).toFun = G.toFun ∘ F.toFun := rfl

/-- Unfolding equation for `StreetOneFunctor.comp`. -/
lemma comp_def (F : StreetOneFunctor C₁ D₁) (G : StreetOneFunctor D₁ E₁) :
    F.comp G =
      ofIsStreetOneFunctor (G.toFun ∘ F.toFun) (F.isStreetOneFunctor.comp G.isStreetOneFunctor) :=
  rfl

/-- Canonical bundled `StreetOneFunctor` induced by a Mathlib functor `F : C ⥤ D`. -/
def ofFunctor {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    StreetOneFunctor (StreetOneCat.ofArrow C) (StreetOneCat.ofArrow D) :=
  ofIsStreetOneFunctor F.mapArrow.obj (IsStreetOneFunctor.mapArrow F)

/-- Underlying cell function of `StreetOneFunctor.ofFunctor`. -/
@[simp, grind =]
lemma ofFunctor_toFun {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    (StreetOneFunctor.ofFunctor F).toFun = F.mapArrow.obj := rfl

/-- Unfolding equation for `StreetOneFunctor.ofFunctor`. -/
lemma ofFunctor_def {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    ofFunctor F = ofIsStreetOneFunctor F.mapArrow.obj (IsStreetOneFunctor.mapArrow F) := rfl

end StreetOneFunctor

private def walkingArrowOneCat : StreetOneCat (Fin 3) where
  src | 0 => 0 | 1 => 1 | 2 => 0
  tgt | 0 => 0 | 1 => 1 | 2 => 1
  comp a b _ := if a = 1 then b else a
  src_src := by decide
  tgt_src := by decide
  tgt_tgt := by decide
  src_tgt := by decide
  src_comp {a b} h := by revert a b h; decide
  tgt_comp_eq {a b} h := by revert a b h; decide
  comp_right_id {a v} hv h := by revert a v hv h; decide
  comp_left_id {u a} hu h := by revert u a hu h; decide
  comp_assoc' {a b c} hab hbc ha_bc hab_c := by revert a b c hab hbc ha_bc hab_c; decide

/-- Non-vacuity witness: there exists a nontrivial carrier with a single-sorted $1$-category
structure containing both $0$-cells and non-$0$-cells. -/
lemma exists_nontrivial_streetOneCat :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOneCat C) (x y : C) (_ : D.IsZeroCell x),
      ¬ D.IsZeroCell y := by
  refine ⟨Fin 3, inferInstance, walkingArrowOneCat, 0, 2, rfl, ?_⟩
  rw [StreetOneCat.isZeroCell_iff]
  decide

private def walkingParallelArrowsOneCat : StreetOneCat (Fin 4) where
  src | 0 => 0 | 1 => 1 | _ => 0
  tgt | 0 => 0 | 1 => 1 | _ => 1
  comp a b _ := if a = 1 then b else a
  src_src := by decide
  tgt_src := by decide
  tgt_tgt := by decide
  src_tgt := by decide
  src_comp {a b} h := by revert a b h; decide
  tgt_comp_eq {a b} h := by revert a b h; decide
  comp_right_id {a v} hv h := by revert a v hv h; decide
  comp_left_id {u a} hu h := by revert u a hu h; decide
  comp_assoc' {a b c} hab hbc ha_bc hab_c := by revert a b c hab hbc ha_bc hab_c; decide

private def collapseParallelArrows : Fin 4 → Fin 4 | 3 => 2 | x => x

/-- Non-vacuity witness for `IsStreetOneFunctor`: there exists a non-discrete single-sorted
$1$-category on a nontrivial carrier together with a non-identity, non-constant $1$-functor
`f : C → C`. -/
lemma exists_nontrivial_isStreetOneFunctor :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOneCat C) (z x y : C) (_ : ¬ D.IsZeroCell z)
      (f : C → C) (_ : f ≠ _root_.id) (_ : f x ≠ f y),
      IsStreetOneFunctor D D f := by
  refine ⟨Fin 4, inferInstance, walkingParallelArrowsOneCat, 2, 0, 1, ?_,
    collapseParallelArrows, ?_, by decide, ?_⟩
  · rw [StreetOneCat.isZeroCell_iff]
    decide
  · intro h
    have h3 : collapseParallelArrows 3 = 3 := congrFun h 3
    exact absurd h3 (by decide)
  · rw [isStreetOneFunctor_iff]
    exact ⟨by decide, by decide, by decide⟩

/-- Non-tautology witness for `IsStreetOneFunctor` on a nontrivial carrier. -/
lemma exists_nontrivial_not_isStreetOneFunctor :
    ∃ (C : Type) (_ : Nontrivial C) (D : StreetOneCat C) (f : C → C),
      ¬ IsStreetOneFunctor D D f := by
  refine ⟨Fin 3, inferInstance, walkingArrowOneCat, fun _ ↦ 2, ?_⟩
  rw [isStreetOneFunctor_iff]
  intro h
  exact absurd (h.1 0) (by decide)

end CategoryTheory

end MathlibArrowBridge

section StreetTwoCategory

namespace CategoryTheory

/-- Mutual compatibility predicate asserting that two single-sorted $1$-category structures
`(D₀, D₁)` on a common carrier `C` form a single-sorted strict $2$-category in Street's sense:
every $0$-cell of `D₀` is a $0$-cell of `D₁`, the `D₀` boundary maps commute with the `D₁`
boundary maps in all four combinations (globularity), `D₁.src` and `D₁.tgt` distribute over
`D₀.comp` (boundary functoriality of horizontal composition), and `D₀.comp` and `D₁.comp` satisfy
the middle-four interchange law whenever all four inner composites are defined (interchange). -/
def IsStreetTwoCat {C : Type*} (D₀ D₁ : StreetOneCat C) : Prop :=
  (∀ x : C, D₀.IsZeroCell x → D₁.IsZeroCell x) ∧
  (∀ a : C, D₀.src (D₁.src a) = D₀.src a) ∧
  (∀ a : C, D₁.src (D₀.src a) = D₀.src a) ∧
  (∀ a : C, D₀.tgt (D₁.tgt a) = D₀.tgt a) ∧
  (∀ a : C, D₁.tgt (D₀.tgt a) = D₀.tgt a) ∧
  (∀ a : C, D₀.src (D₁.tgt a) = D₀.src a) ∧
  (∀ a : C, D₁.tgt (D₀.src a) = D₀.src a) ∧
  (∀ a : C, D₀.tgt (D₁.src a) = D₀.tgt a) ∧
  (∀ a : C, D₁.src (D₀.tgt a) = D₀.tgt a) ∧
  (∀ (a b : C) (h : D₀.src a = D₀.tgt b),
    ∃ h' : D₀.src (D₁.src a) = D₀.tgt (D₁.src b),
      D₁.src (D₀.comp a b h) = D₀.comp (D₁.src a) (D₁.src b) h') ∧
  (∀ (a b : C) (h : D₀.src a = D₀.tgt b),
    ∃ h' : D₀.src (D₁.tgt a) = D₀.tgt (D₁.tgt b),
      D₁.tgt (D₀.comp a b h) = D₀.comp (D₁.tgt a) (D₁.tgt b) h') ∧
  (∀ (a b c d : C) (hab : D₁.src a = D₁.tgt b) (hcd : D₁.src c = D₁.tgt d)
    (hac : D₀.src a = D₀.tgt c) (hbd : D₀.src b = D₀.tgt d),
    ∃ (h_outer₀ : D₀.src (D₁.comp a b hab) = D₀.tgt (D₁.comp c d hcd))
      (h_outer₁ : D₁.src (D₀.comp a c hac) = D₁.tgt (D₀.comp b d hbd)),
      D₀.comp (D₁.comp a b hab) (D₁.comp c d hcd) h_outer₀ =
        D₁.comp (D₀.comp a c hac) (D₀.comp b d hbd) h_outer₁)

/-- Unfolding characterization of `IsStreetTwoCat`. -/
@[grind =]
lemma isStreetTwoCat_iff {C : Type*} (D₀ D₁ : StreetOneCat C) :
    IsStreetTwoCat D₀ D₁ ↔
      (∀ x : C, D₀.IsZeroCell x → D₁.IsZeroCell x) ∧
      (∀ a : C, D₀.src (D₁.src a) = D₀.src a) ∧
      (∀ a : C, D₁.src (D₀.src a) = D₀.src a) ∧
      (∀ a : C, D₀.tgt (D₁.tgt a) = D₀.tgt a) ∧
      (∀ a : C, D₁.tgt (D₀.tgt a) = D₀.tgt a) ∧
      (∀ a : C, D₀.src (D₁.tgt a) = D₀.src a) ∧
      (∀ a : C, D₁.tgt (D₀.src a) = D₀.src a) ∧
      (∀ a : C, D₀.tgt (D₁.src a) = D₀.tgt a) ∧
      (∀ a : C, D₁.src (D₀.tgt a) = D₀.tgt a) ∧
      (∀ (a b : C) (h : D₀.src a = D₀.tgt b),
        ∃ h' : D₀.src (D₁.src a) = D₀.tgt (D₁.src b),
          D₁.src (D₀.comp a b h) = D₀.comp (D₁.src a) (D₁.src b) h') ∧
      (∀ (a b : C) (h : D₀.src a = D₀.tgt b),
        ∃ h' : D₀.src (D₁.tgt a) = D₀.tgt (D₁.tgt b),
          D₁.tgt (D₀.comp a b h) = D₀.comp (D₁.tgt a) (D₁.tgt b) h') ∧
      (∀ (a b c d : C) (hab : D₁.src a = D₁.tgt b) (hcd : D₁.src c = D₁.tgt d)
        (hac : D₀.src a = D₀.tgt c) (hbd : D₀.src b = D₀.tgt d),
        ∃ (h_outer₀ : D₀.src (D₁.comp a b hab) = D₀.tgt (D₁.comp c d hcd))
          (h_outer₁ : D₁.src (D₀.comp a c hac) = D₁.tgt (D₀.comp b d hbd)),
          D₀.comp (D₁.comp a b hab) (D₁.comp c d hcd) h_outer₀ =
            D₁.comp (D₀.comp a c hac) (D₀.comp b d hbd) h_outer₁) := Iff.rfl

namespace IsStreetTwoCat

variable {C : Type*} {D₀ D₁ : StreetOneCat C}

/-- Every lower $0$-cell of a single-sorted $2$-category is an upper $0$-cell. -/
lemma isZeroCell_high_of_low (h : IsStreetTwoCat D₀ D₁) {x : C} (hx : D₀.IsZeroCell x) :
    D₁.IsZeroCell x := h.1 x hx

/-- Globularity identity $s_0(s_1(a)) = s_0(a)$ in a single-sorted $2$-category. -/
lemma src_low_src_high (h : IsStreetTwoCat D₀ D₁) (a : C) : D₀.src (D₁.src a) = D₀.src a :=
  h.2.1 a

/-- Cross-level boundary identity $s_1(s_0(a)) = s_0(a)$ in a single-sorted $2$-category. -/
lemma src_high_src_low (h : IsStreetTwoCat D₀ D₁) (a : C) : D₁.src (D₀.src a) = D₀.src a :=
  h.2.2.1 a

/-- Globularity identity $t_0(t_1(a)) = t_0(a)$ in a single-sorted $2$-category. -/
lemma tgt_low_tgt_high (h : IsStreetTwoCat D₀ D₁) (a : C) : D₀.tgt (D₁.tgt a) = D₀.tgt a :=
  h.2.2.2.1 a

/-- Cross-level boundary identity $t_1(t_0(a)) = t_0(a)$ in a single-sorted $2$-category. -/
lemma tgt_high_tgt_low (h : IsStreetTwoCat D₀ D₁) (a : C) : D₁.tgt (D₀.tgt a) = D₀.tgt a :=
  h.2.2.2.2.1 a

/-- Globularity identity $s_0(t_1(a)) = s_0(a)$ in a single-sorted $2$-category. -/
lemma src_low_tgt_high (h : IsStreetTwoCat D₀ D₁) (a : C) : D₀.src (D₁.tgt a) = D₀.src a :=
  h.2.2.2.2.2.1 a

/-- Cross-level boundary identity $t_1(s_0(a)) = s_0(a)$ in a single-sorted $2$-category. -/
lemma tgt_high_src_low (h : IsStreetTwoCat D₀ D₁) (a : C) : D₁.tgt (D₀.src a) = D₀.src a :=
  h.2.2.2.2.2.2.1 a

/-- Globularity identity $t_0(s_1(a)) = t_0(a)$ in a single-sorted $2$-category. -/
lemma tgt_low_src_high (h : IsStreetTwoCat D₀ D₁) (a : C) : D₀.tgt (D₁.src a) = D₀.tgt a :=
  h.2.2.2.2.2.2.2.1 a

/-- Cross-level boundary identity $s_1(t_0(a)) = t_0(a)$ in a single-sorted $2$-category. -/
lemma src_high_tgt_low (h : IsStreetTwoCat D₀ D₁) (a : C) : D₁.src (D₀.tgt a) = D₀.tgt a :=
  h.2.2.2.2.2.2.2.2.1 a

/-- Upper sources of lower-composable cells are lower-composable, and `D₁.src` distributes over
`D₀.comp`. -/
lemma exists_src_high_comp_low (h : IsStreetTwoCat D₀ D₁) {a b : C}
    (hab : D₀.src a = D₀.tgt b) :
    ∃ h' : D₀.src (D₁.src a) = D₀.tgt (D₁.src b),
      D₁.src (D₀.comp a b hab) = D₀.comp (D₁.src a) (D₁.src b) h' :=
  h.2.2.2.2.2.2.2.2.2.1 a b hab

/-- Functoriality of `D₁.src` over `D₀.comp`. -/
lemma src_high_comp_low (h : IsStreetTwoCat D₀ D₁) {a b : C} (hab : D₀.src a = D₀.tgt b)
    (h' : D₀.src (D₁.src a) = D₀.tgt (D₁.src b)) :
    D₁.src (D₀.comp a b hab) = D₀.comp (D₁.src a) (D₁.src b) h' := by
  obtain ⟨_, heq⟩ := h.exists_src_high_comp_low hab
  exact heq

/-- Upper targets of lower-composable cells are lower-composable, and `D₁.tgt` distributes over
`D₀.comp`. -/
lemma exists_tgt_high_comp_low (h : IsStreetTwoCat D₀ D₁) {a b : C}
    (hab : D₀.src a = D₀.tgt b) :
    ∃ h' : D₀.src (D₁.tgt a) = D₀.tgt (D₁.tgt b),
      D₁.tgt (D₀.comp a b hab) = D₀.comp (D₁.tgt a) (D₁.tgt b) h' :=
  h.2.2.2.2.2.2.2.2.2.2.1 a b hab

/-- Functoriality of `D₁.tgt` over `D₀.comp`. -/
lemma tgt_high_comp_low (h : IsStreetTwoCat D₀ D₁) {a b : C} (hab : D₀.src a = D₀.tgt b)
    (h' : D₀.src (D₁.tgt a) = D₀.tgt (D₁.tgt b)) :
    D₁.tgt (D₀.comp a b hab) = D₀.comp (D₁.tgt a) (D₁.tgt b) h' := by
  obtain ⟨_, heq⟩ := h.exists_tgt_high_comp_low hab
  exact heq

/-- Derived compatibility of `D₀.src` with `D₁.comp`: vertical composition preserves $0$-sources. -/
lemma src_low_comp_high (h : IsStreetTwoCat D₀ D₁) {a b : C} (hab : D₁.src a = D₁.tgt b) :
    D₀.src (D₁.comp a b hab) = D₀.src a := by
  calc
    D₀.src (D₁.comp a b hab) = D₀.src (D₁.src (D₁.comp a b hab)) :=
      (h.src_low_src_high _).symm
    _ = D₀.src (D₁.src b) := by rw [D₁.src_comp hab]
    _ = D₀.src b := h.src_low_src_high b
    _ = D₀.src (D₁.tgt b) := (h.src_low_tgt_high b).symm
    _ = D₀.src (D₁.src a) := by rw [← hab]
    _ = D₀.src a := h.src_low_src_high a

/-- Derived compatibility of `D₀.tgt` with `D₁.comp`: vertical composition preserves $0$-targets. -/
lemma tgt_low_comp_high (h : IsStreetTwoCat D₀ D₁) {a b : C} (hab : D₁.src a = D₁.tgt b) :
    D₀.tgt (D₁.comp a b hab) = D₀.tgt a := by
  calc
    D₀.tgt (D₁.comp a b hab) = D₀.tgt (D₁.tgt (D₁.comp a b hab)) :=
      (h.tgt_low_tgt_high _).symm
    _ = D₀.tgt (D₁.tgt a) := by rw [D₁.tgt_comp_eq hab]
    _ = D₀.tgt a := h.tgt_low_tgt_high a

/-- Existence of outer composability witnesses and the middle-four interchange equality
$(a *_1 b) *_0 (c *_1 d) = (a *_0 c) *_1 (b *_0 d)$ when all four inner composites exist. -/
lemma exists_interchange (h : IsStreetTwoCat D₀ D₁) {a b c d : C}
    (hab : D₁.src a = D₁.tgt b) (hcd : D₁.src c = D₁.tgt d)
    (hac : D₀.src a = D₀.tgt c) (hbd : D₀.src b = D₀.tgt d) :
    ∃ (h_outer₀ : D₀.src (D₁.comp a b hab) = D₀.tgt (D₁.comp c d hcd))
      (h_outer₁ : D₁.src (D₀.comp a c hac) = D₁.tgt (D₀.comp b d hbd)),
      D₀.comp (D₁.comp a b hab) (D₁.comp c d hcd) h_outer₀ =
        D₁.comp (D₀.comp a c hac) (D₀.comp b d hbd) h_outer₁ :=
  h.2.2.2.2.2.2.2.2.2.2.2 a b c d hab hcd hac hbd

/-- Middle-four interchange law $(a *_1 b) *_0 (c *_1 d) = (a *_0 c) *_1 (b *_0 d)$ for arbitrary
outer composability witnesses. -/
lemma interchange (h : IsStreetTwoCat D₀ D₁) {a b c d : C}
    (hab : D₁.src a = D₁.tgt b) (hcd : D₁.src c = D₁.tgt d)
    (hac : D₀.src a = D₀.tgt c) (hbd : D₀.src b = D₀.tgt d)
    (h_outer₀ : D₀.src (D₁.comp a b hab) = D₀.tgt (D₁.comp c d hcd))
    (h_outer₁ : D₁.src (D₀.comp a c hac) = D₁.tgt (D₀.comp b d hbd)) :
    D₀.comp (D₁.comp a b hab) (D₁.comp c d hcd) h_outer₀ =
      D₁.comp (D₀.comp a c hac) (D₀.comp b d hbd) h_outer₁ := by
  obtain ⟨_, _, heq⟩ := h.exists_interchange hab hcd hac hbd
  exact heq

/-- Under globularity, the fourth composability condition $s_0(b) = t_0(d)$ in middle-four
interchange follows automatically from $s_1(a) = t_1(b)$, $s_1(c) = t_1(d)$, and
$s_0(a) = t_0(c)$. -/
lemma src_low_eq_tgt_low_of_composable (h : IsStreetTwoCat D₀ D₁) {a b c d : C}
    (hab : D₁.src a = D₁.tgt b) (hcd : D₁.src c = D₁.tgt d) (hac : D₀.src a = D₀.tgt c) :
    D₀.src b = D₀.tgt d := by
  calc
    D₀.src b = D₀.src (D₁.tgt b) := (h.src_low_tgt_high b).symm
    _ = D₀.src (D₁.src a) := by rw [← hab]
    _ = D₀.src a := h.src_low_src_high a
    _ = D₀.tgt c := hac
    _ = D₀.tgt (D₁.src c) := (h.tgt_low_src_high c).symm
    _ = D₀.tgt (D₁.tgt d) := by rw [hcd]
    _ = D₀.tgt d := h.tgt_low_tgt_high d

/-- Middle-four interchange law $(a *_1 b) *_0 (c *_1 d) = (a *_0 c) *_1 (b *_0 d)$ requiring
only the three source conditions $s_1(a) = t_1(b)$, $s_1(c) = t_1(d)$, and $s_0(a) = t_0(c)$. -/
lemma interchange_of_three (h : IsStreetTwoCat D₀ D₁) {a b c d : C}
    (hab : D₁.src a = D₁.tgt b) (hcd : D₁.src c = D₁.tgt d) (hac : D₀.src a = D₀.tgt c)
    (h_outer₀ : D₀.src (D₁.comp a b hab) = D₀.tgt (D₁.comp c d hcd))
    (h_outer₁ : D₁.src (D₀.comp a c hac) =
      D₁.tgt (D₀.comp b d (h.src_low_eq_tgt_low_of_composable hab hcd hac))) :
    D₀.comp (D₁.comp a b hab) (D₁.comp c d hcd) h_outer₀ =
      D₁.comp (D₀.comp a c hac)
        (D₀.comp b d (h.src_low_eq_tgt_low_of_composable hab hcd hac)) h_outer₁ :=
  h.interchange hab hcd hac (h.src_low_eq_tgt_low_of_composable hab hcd hac) h_outer₀ h_outer₁

/-- Horizontal composite of $1$-cells ($0$-cells for `D₁`) is again a $1$-cell ($0$-cell for
`D₁`). -/
lemma isZeroCell_high_comp_low (h : IsStreetTwoCat D₀ D₁) {a b : C}
    (ha : D₁.IsZeroCell a) (hb : D₁.IsZeroCell b) (hab : D₀.src a = D₀.tgt b) :
    D₁.IsZeroCell (D₀.comp a b hab) := by
  rw [StreetOneCat.isZeroCell_iff] at ha hb ⊢
  have h' : D₀.src (D₁.src a) = D₀.tgt (D₁.src b) := by rw [ha, hb, hab]
  rw [h.src_high_comp_low hab h']
  exact StreetOneCat.comp_congr_cells ha hb h' hab

end IsStreetTwoCat

/-- Equivalence of `IsStreetTwoCat` with Street's minimal axiom list ($s_1 s_0 = s_0 = s_0 s_1 =
s_0 t_1$, $t_0 = t_0 s_1 = t_0 t_1$, boundary functoriality of $*_0$, and three-hypothesis
middle-four interchange). -/
lemma isStreetTwoCat_iff_minimal {C : Type*} (D₀ D₁ : StreetOneCat C) :
    IsStreetTwoCat D₀ D₁ ↔
      (∀ a : C, D₁.src (D₀.src a) = D₀.src a) ∧
      (∀ a : C, D₀.src (D₁.src a) = D₀.src a) ∧
      (∀ a : C, D₀.src (D₁.tgt a) = D₀.src a) ∧
      (∀ a : C, D₀.tgt (D₁.src a) = D₀.tgt a) ∧
      (∀ a : C, D₀.tgt (D₁.tgt a) = D₀.tgt a) ∧
      (∀ (a b : C) (h : D₀.src a = D₀.tgt b),
        ∃ h' : D₀.src (D₁.src a) = D₀.tgt (D₁.src b),
          D₁.src (D₀.comp a b h) = D₀.comp (D₁.src a) (D₁.src b) h') ∧
      (∀ (a b : C) (h : D₀.src a = D₀.tgt b),
        ∃ h' : D₀.src (D₁.tgt a) = D₀.tgt (D₁.tgt b),
          D₁.tgt (D₀.comp a b h) = D₀.comp (D₁.tgt a) (D₁.tgt b) h') ∧
      (∀ (a b c d : C) (hab : D₁.src a = D₁.tgt b) (hcd : D₁.src c = D₁.tgt d)
        (hac : D₀.src a = D₀.tgt c),
        ∃ (hbd : D₀.src b = D₀.tgt d)
          (h_outer₀ : D₀.src (D₁.comp a b hab) = D₀.tgt (D₁.comp c d hcd))
          (h_outer₁ : D₁.src (D₀.comp a c hac) = D₁.tgt (D₀.comp b d hbd)),
          D₀.comp (D₁.comp a b hab) (D₁.comp c d hcd) h_outer₀ =
            D₁.comp (D₀.comp a c hac) (D₀.comp b d hbd) h_outer₁) := by
  constructor
  · intro h
    refine ⟨h.src_high_src_low, h.src_low_src_high,
      h.src_low_tgt_high, h.tgt_low_src_high, h.tgt_low_tgt_high,
      fun _ _ hab ↦ h.exists_src_high_comp_low hab,
      fun _ _ hab ↦ h.exists_tgt_high_comp_low hab, ?_⟩
    intro a b c d hab hcd hac
    have hbd := h.src_low_eq_tgt_low_of_composable hab hcd hac
    obtain ⟨ho₀, ho₁, heq⟩ := h.exists_interchange hab hcd hac hbd
    exact ⟨hbd, ho₀, ho₁, heq⟩
  · rintro ⟨hs1s0, hs0s1, hs0t1, ht0s1, ht0t1, hsc, htc, hint⟩
    have hz : ∀ x : C, D₀.IsZeroCell x → D₁.IsZeroCell x := fun x hx ↦ by
      rw [StreetOneCat.isZeroCell_iff] at hx ⊢
      rw [← hx, hs1s0 x]
    have hs1t0 : ∀ a : C, D₁.src (D₀.tgt a) = D₀.tgt a := fun a ↦ by
      rw [← D₀.src_tgt a, hs1s0 (D₀.tgt a), D₀.src_tgt a]
    have ht1t0 : ∀ a : C, D₁.tgt (D₀.tgt a) = D₀.tgt a := fun a ↦
      (D₁.src_eq_self_iff_tgt_eq_self (D₀.tgt a)).mp (hs1t0 a)
    have ht1s0 : ∀ a : C, D₁.tgt (D₀.src a) = D₀.src a := fun a ↦
      (D₁.src_eq_self_iff_tgt_eq_self (D₀.src a)).mp (hs1s0 a)
    refine ⟨hz, hs0s1, hs1s0, ht0t1, ht1t0, hs0t1, ht1s0, ht0s1, hs1t0, hsc, htc, ?_⟩
    intro a b c d hab hcd hac _
    obtain ⟨_, ho₀, ho₁, heq⟩ := hint a b c d hab hcd hac
    exact ⟨ho₀, ho₁, heq⟩

/-- Any single-sorted $1$-category `D` forms a single-sorted $2$-category
`(D, StreetOneCat.discrete C)` when equipped with discrete $2$-cells. -/
lemma isStreetTwoCat_discrete_right {C : Type*} (D : StreetOneCat C) :
    IsStreetTwoCat D (StreetOneCat.discrete C) := by
  refine ⟨fun _ _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ hab ↦ ⟨hab, rfl⟩, fun _ _ hab ↦ ⟨hab, rfl⟩, ?_⟩
  intro a b c d hab hcd hac hbd
  have hab' : a = b := hab
  have hcd' : c = d := hcd
  refine ⟨hac, ?_, rfl⟩
  exact StreetOneCat.comp_congr_cells hab' hcd' hac hbd

/-- A single-sorted $2$-category whose lower level is discrete forces the higher level to be
discrete as well. -/
lemma isStreetTwoCat_discrete_left_iff {C : Type*} (D₁ : StreetOneCat C) :
    IsStreetTwoCat (StreetOneCat.discrete C) D₁ ↔ D₁ = StreetOneCat.discrete C := by
  constructor
  · intro h
    refine StreetOneCat.ext (fun x ↦ ?_) (fun x ↦ ?_) (fun a b h₁ _ ↦ ?_)
    · exact h.isZeroCell_high_of_low (StreetOneCat.isZeroCell_discrete x)
    · exact (D₁.isZeroCell_iff_tgt_eq_self x).mp
        (h.isZeroCell_high_of_low (StreetOneCat.isZeroCell_discrete x))
    · exact D₁.comp_eq_of_isZeroCell
        (h.isZeroCell_high_of_low (StreetOneCat.isZeroCell_discrete b)) h₁
  · rintro rfl
    exact isStreetTwoCat_discrete_right (StreetOneCat.discrete C)

private def walkingGlobeTwoLow : StreetOneCat (Fin 5) where
  src | 0 => 0 | 1 => 1 | _ => 0
  tgt | 0 => 0 | 1 => 1 | _ => 1
  comp a b _ := if a = 1 then b else a
  src_src := by decide
  tgt_src := by decide
  tgt_tgt := by decide
  src_tgt := by decide
  src_comp {a b} h := by revert a b h; decide
  tgt_comp_eq {a b} h := by revert a b h; decide
  comp_right_id {a v} hv h := by revert a v hv h; decide
  comp_left_id {u a} hu h := by revert u a hu h; decide
  comp_assoc' {a b c} hab hbc ha_bc hab_c := by revert a b c hab hbc ha_bc hab_c; decide

private def walkingGlobeTwoHigh : StreetOneCat (Fin 5) where
  src | 4 => 2 | x => x
  tgt | 4 => 3 | x => x
  comp a b _ := if a = 3 then b else a
  src_src := by decide
  tgt_src := by decide
  tgt_tgt := by decide
  src_tgt := by decide
  src_comp {a b} h := by revert a b h; decide
  tgt_comp_eq {a b} h := by revert a b h; decide
  comp_right_id {a v} hv h := by revert a v hv h; decide
  comp_left_id {u a} hu h := by revert u a hu h; decide
  comp_assoc' {a b c} hab hbc ha_bc hab_c := by revert a b c hab hbc ha_bc hab_c; decide

/-- Non-vacuity witness for `IsStreetTwoCat` on a nontrivial carrier with non-discrete $1$-cells
and non-identity $2$-cells. -/
lemma exists_nontrivial_isStreetTwoCat :
    ∃ (C : Type) (_ : Nontrivial C) (D₀ D₁ : StreetOneCat C) (x y : C)
      (_ : ¬ D₀.IsZeroCell x) (_ : ¬ D₁.IsZeroCell y),
      IsStreetTwoCat D₀ D₁ := by
  refine ⟨Fin 5, inferInstance, walkingGlobeTwoLow, walkingGlobeTwoHigh, 2, 4, ?_, ?_, ?_⟩
  · rw [StreetOneCat.isZeroCell_iff]
    decide
  · rw [StreetOneCat.isZeroCell_iff]
    decide
  · rw [isStreetTwoCat_iff]
    refine ⟨?_, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    intro x hx
    rw [StreetOneCat.isZeroCell_iff] at hx ⊢
    revert x hx
    decide

/-- Non-tautology witness: two single-sorted $1$-category structures on a nontrivial carrier need
not satisfy `IsStreetTwoCat`. -/
lemma exists_nontrivial_not_isStreetTwoCat :
    ∃ (C : Type) (_ : Nontrivial C) (D₀ D₁ : StreetOneCat C),
      ¬ IsStreetTwoCat D₀ D₁ := by
  refine ⟨Fin 3, inferInstance, StreetOneCat.discrete (Fin 3), walkingArrowOneCat, ?_⟩
  rw [isStreetTwoCat_discrete_left_iff]
  intro h
  have h2 : walkingArrowOneCat.src 2 = 2 := congrArg (fun D ↦ D.src 2) h
  exact absurd h2 (by decide)

end CategoryTheory

end StreetTwoCategory
