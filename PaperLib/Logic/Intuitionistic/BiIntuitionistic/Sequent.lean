module

public import PaperLib.Logic.Intuitionistic.BiIntuitionistic.PropositionalSyntax
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Image

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Basic

/-!
# Labelled Nested Sequent Calculus and Path Splitting for Bi-Intuitionistic Logic

Cut-free labelled nested sequent calculus `BiIntDeriv` ($\mathbf{LNS}_{\mathrm{BiInt}}$) for
bi-intuitionistic propositional logic over an arbitrary world-label carrier `L : Type w` and
propositional variable carrier `V : Type u`, together with its structural metatheory and path
splitting:

1. **Labelled Sequent Calculus (`BiIntDeriv`, `BiIntProves`, `BiIntProvesAt`)**: G3-style labelled
   sequent derivations `BiIntDeriv R Γ Δ` with explicit reachability side conditions `BiIntRelReach`
   on `(id)`, `(→_L)`, and `(⥽_R)`, fresh eigenlabel side conditions on `(→_R)` and `(⥽_L)`,
   derivation height `BiIntDeriv.height`, and height-bounded derivability `BiIntProvesAt`.
2. **Height-Preserving Structural Rules and Path Splitting (`BiIntDeriv.substRelReach`)**: general
   reachability-preserving label substitution yielding height-preserving equivariance, weakening,
   arbitrary label substitution, reflexivity elimination (`elimRefl`), edge-to-path refinement
   (`edgeSplit`), shortcut elimination (`shortcutElim`), forward/backward bridge substitution
   (`bridgeSubstForward`, `bridgeSubstBackward`), and generalized identity (`BiIntProves.genId`).

## Main declarations

- `PaperLib.BiIntLogic.BiIntRelAtom.map`, `PaperLib.BiIntLogic.LabelledBiIntFormula.map`:
  label-renaming maps on relational atoms and labelled formulas.
- `PaperLib.BiIntLogic.BiIntDeriv`, `PaperLib.BiIntLogic.BiIntDeriv.height`,
  `PaperLib.BiIntLogic.BiIntProves`, `PaperLib.BiIntLogic.BiIntProvesAt`,
  `PaperLib.BiIntLogic.BiIntProvesAt.mono_height`,
  `PaperLib.BiIntLogic.BiIntProvesAt.toBiIntProves`: cut-free labelled sequent derivations and
  height-bounded derivability.
- `PaperLib.BiIntLogic.BiIntDeriv.substRelReach`, `PaperLib.BiIntLogic.BiIntProvesAt.equivariance`,
  `PaperLib.BiIntLogic.BiIntProvesAt.weaken`, `PaperLib.BiIntLogic.BiIntProves.weaken`,
  `PaperLib.BiIntLogic.BiIntProvesAt.subst`, `PaperLib.BiIntLogic.BiIntProves.subst`,
  `PaperLib.BiIntLogic.BiIntProvesAt.elimRefl`, `PaperLib.BiIntLogic.BiIntProves.elimRefl`,
  `PaperLib.BiIntLogic.BiIntProvesAt.edgeSplit`, `PaperLib.BiIntLogic.BiIntProvesAt.shortcutElim`,
  `PaperLib.BiIntLogic.BiIntProvesAt.bridgeSubstForward`,
  `PaperLib.BiIntLogic.BiIntProvesAt.bridgeSubstBackward`, `PaperLib.BiIntLogic.BiIntProves.genId`:
  height-preserving structural transformations, path splitting, and generalized identity.

## References

- R. Goré, L. Postniece, and A. Tiu, *Cut-Elimination and Proof Search for Bi-Intuitionistic Tense
  Logic* (2010), DOI: 10.48550/arxiv.1006.4793.
- T. Lyon, A. Tiu, R. Goré, and R. Clouston, *Syntactic Interpolation for Tense Logics and
  Bi-Intuitionistic Logic via Nested Sequents*, 28th EACSL Annual Conference on Computer Science
  Logic (CSL 2020), DOI: 10.4230/lipics.csl.2020.28.
- S. Negri and J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001,
  ISBN 978-0-521-79307-0.
-/

public section

namespace PaperLib.BiIntLogic

universe u w w₁ w₂ w₃

/-! ### Map Helpers on Relational Atoms and Labelled Formulas -/

namespace BiIntRelAtom

/-- Applies a label map `f : L₁ → L₂` to both endpoints of a relational atom. -/
@[expose] def map {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) (a : BiIntRelAtom L₁) :
    BiIntRelAtom L₂ :=
  ⟨f a.src, f a.dst⟩

/-- Definitional unfolding of `BiIntRelAtom.map`. -/
lemma map_def {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) (a : BiIntRelAtom L₁) :
    a.map f = ⟨f a.src, f a.dst⟩ := rfl

/-- Source projection of `BiIntRelAtom.map`. -/
@[simp, grind =]
lemma map_src {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) (a : BiIntRelAtom L₁) :
    (a.map f).src = f a.src := rfl

/-- Target projection of `BiIntRelAtom.map`. -/
@[simp, grind =]
lemma map_dst {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) (a : BiIntRelAtom L₁) :
    (a.map f).dst = f a.dst := rfl

/-- Action of `BiIntRelAtom.map` on a constructed atom `BiIntRelAtom.mk x y`. -/
@[simp, grind =]
lemma map_mk {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂) (x y : L₁) :
    (BiIntRelAtom.mk x y).map f = ⟨f x, f y⟩ := rfl

/-- Identity law for `BiIntRelAtom.map`. -/
@[simp, grind =]
lemma map_id {L : Type w} (a : BiIntRelAtom L) : a.map id = a := rfl

/-- Composition law for `BiIntRelAtom.map`. -/
@[simp, grind =]
lemma map_comp {L₁ : Type w₁} {L₂ : Type w₂} {L₃ : Type w₃}
    (g : L₂ → L₃) (f : L₁ → L₂) (a : BiIntRelAtom L₁) :
    (a.map f).map g = a.map (g ∘ f) := rfl

end BiIntRelAtom

namespace LabelledBiIntFormula

/-- Applies a label map `f : L₁ → L₂` to the world label of a labelled formula. -/
@[expose] def map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    (f : L₁ → L₂) (lf : LabelledBiIntFormula L₁ V) : LabelledBiIntFormula L₂ V :=
  ⟨f lf.label, lf.formula⟩

/-- Definitional unfolding of `LabelledBiIntFormula.map`. -/
lemma map_def {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    (f : L₁ → L₂) (lf : LabelledBiIntFormula L₁ V) :
    lf.map f = ⟨f lf.label, lf.formula⟩ := rfl

/-- Label projection of `LabelledBiIntFormula.map`. -/
@[simp, grind =]
lemma map_label {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    (f : L₁ → L₂) (lf : LabelledBiIntFormula L₁ V) :
    (lf.map f).label = f lf.label := rfl

/-- Formula projection of `LabelledBiIntFormula.map`. -/
@[simp, grind =]
lemma map_formula {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    (f : L₁ → L₂) (lf : LabelledBiIntFormula L₁ V) :
    (lf.map f).formula = lf.formula := rfl

/-- Action of `LabelledBiIntFormula.map` on a constructed labelled formula `⟨x, φ⟩`. -/
@[simp, grind =]
lemma map_mk {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    (f : L₁ → L₂) (x : L₁) (φ : BiIntFormula V) :
    (LabelledBiIntFormula.mk x φ).map f = ⟨f x, φ⟩ := rfl

/-- Identity law for `LabelledBiIntFormula.map`. -/
@[simp, grind =]
lemma map_id {L : Type w} {V : Type u} (lf : LabelledBiIntFormula L V) :
    lf.map id = lf := rfl

/-- Composition law for `LabelledBiIntFormula.map`. -/
@[simp, grind =]
lemma map_comp {L₁ : Type w₁} {L₂ : Type w₂} {L₃ : Type w₃} {V : Type u}
    (g : L₂ → L₃) (f : L₁ → L₂) (lf : LabelledBiIntFormula L₁ V) :
    (lf.map f).map g = lf.map (g ∘ f) := rfl

end LabelledBiIntFormula

/-! ### Cut-Free Labelled Sequent Calculus and Height-Bounded Derivability -/

/-- Cut-free labelled sequent derivations `BiIntDeriv R Γ Δ` for bi-intuitionistic logic over
label carrier `L : Type w` and propositional variable carrier `V : Type u`. -/
inductive BiIntDeriv {L : Type w} {V : Type u} [DecidableEq L] :
    List (BiIntRelAtom L) → List (LabelledBiIntFormula L V) →
    List (LabelledBiIntFormula L V) → Type (max w u) where
  /-- Initial atomic axiom `(id)` along reachability `BiIntRelReach R x y`. -/
  | id {R Γ Δ x y v} :
      ⟨x, .var v⟩ ∈ Γ → ⟨y, .var v⟩ ∈ Δ → BiIntRelReach R x y → BiIntDeriv R Γ Δ
  /-- Initial falsum left axiom `(⊥_L)`. -/
  | botL {R Γ Δ x} : ⟨x, .bot⟩ ∈ Γ → BiIntDeriv R Γ Δ
  /-- Initial verum right axiom `(⊤_R)`. -/
  | topR {R Γ Δ x} : ⟨x, .top⟩ ∈ Δ → BiIntDeriv R Γ Δ
  /-- Left conjunction rule `(∧_L)`. -/
  | andL {R Γ Δ x A B} :
      ⟨x, .and A B⟩ ∈ Γ → BiIntDeriv R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) Δ → BiIntDeriv R Γ Δ
  /-- Right conjunction rule `(∧_R)`. -/
  | andR {R Γ Δ x A B} :
      ⟨x, .and A B⟩ ∈ Δ → BiIntDeriv R Γ (⟨x, A⟩ :: Δ) →
      BiIntDeriv R Γ (⟨x, B⟩ :: Δ) → BiIntDeriv R Γ Δ
  /-- Left disjunction rule `(∨_L)`. -/
  | orL {R Γ Δ x A B} :
      ⟨x, .or A B⟩ ∈ Γ → BiIntDeriv R (⟨x, A⟩ :: Γ) Δ →
      BiIntDeriv R (⟨x, B⟩ :: Γ) Δ → BiIntDeriv R Γ Δ
  /-- Right disjunction rule `(∨_R)`. -/
  | orR {R Γ Δ x A B} :
      ⟨x, .or A B⟩ ∈ Δ → BiIntDeriv R Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ) → BiIntDeriv R Γ Δ
  /-- Left implication rule `(→_L)` along reachability `BiIntRelReach R x y`. -/
  | impL {R Γ Δ x y A B} :
      ⟨x, .imp A B⟩ ∈ Γ → BiIntRelReach R x y →
      BiIntDeriv R Γ (⟨y, A⟩ :: Δ) → BiIntDeriv R (⟨y, B⟩ :: Γ) Δ → BiIntDeriv R Γ Δ
  /-- Right implication rule `(→_R)` introducing a fresh world label `y ∉ biIntSeqLabels R Γ Δ`.
  -/
  | impR {R Γ Δ x y A B} :
      ⟨x, .imp A B⟩ ∈ Δ → y ∉ biIntSeqLabels R Γ Δ →
      BiIntDeriv (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) → BiIntDeriv R Γ Δ
  /-- Left exclusion rule `(⥽_L)` introducing a fresh world label `y ∉ biIntSeqLabels R Γ Δ`. -/
  | exclL {R Γ Δ x y A B} :
      ⟨x, .excl A B⟩ ∈ Γ → y ∉ biIntSeqLabels R Γ Δ →
      BiIntDeriv (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) → BiIntDeriv R Γ Δ
  /-- Right exclusion rule `(⥽_R)` along reachability `BiIntRelReach R y x`. -/
  | exclR {R Γ Δ x y A B} :
      ⟨x, .excl A B⟩ ∈ Δ → BiIntRelReach R y x →
      BiIntDeriv R Γ (⟨y, A⟩ :: Δ) → BiIntDeriv R (⟨y, B⟩ :: Γ) Δ → BiIntDeriv R Γ Δ

namespace BiIntDeriv

/-- Derivation tree height of `d : BiIntDeriv R Γ Δ` (`0` for axioms, `1 + max` of premise heights
for inference rules). -/
@[expose] def height {L : Type w} {V : Type u} [DecidableEq L] :
    {R : List (BiIntRelAtom L)} → {Γ Δ : List (LabelledBiIntFormula L V)} →
    BiIntDeriv R Γ Δ → ℕ
  | _, _, _, .id _ _ _ => 0
  | _, _, _, .botL _ => 0
  | _, _, _, .topR _ => 0
  | _, _, _, .andL _ d => d.height + 1
  | _, _, _, .andR _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, _, .orL _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, _, .orR _ d => d.height + 1
  | _, _, _, .impL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, _, .impR _ _ d => d.height + 1
  | _, _, _, .exclL _ _ d => d.height + 1
  | _, _, _, .exclR _ _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Height of an atomic axiom derivation `(id)` is `0`. -/
@[simp, grind =]
lemma height_id {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x y : L} {v : V}
    (hx : ⟨x, .var v⟩ ∈ Γ) (hy : ⟨y, .var v⟩ ∈ Δ) (hr : BiIntRelReach R x y) :
    (BiIntDeriv.id hx hy hr).height = 0 := rfl

/-- Height of a falsum left axiom derivation `(⊥_L)` is `0`. -/
@[simp, grind =]
lemma height_botL {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    (hx : ⟨x, .bot⟩ ∈ Γ) : (BiIntDeriv.botL (R := R) (Δ := Δ) hx).height = 0 := rfl

/-- Height of a verum right axiom derivation `(⊤_R)` is `0`. -/
@[simp, grind =]
lemma height_topR {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    (hx : ⟨x, .top⟩ ∈ Δ) : (BiIntDeriv.topR (R := R) (Γ := Γ) hx).height = 0 := rfl

/-- Height of an `(∧_L)` derivation is `d.height + 1`. -/
@[simp, grind =]
lemma height_andL {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    {A B : BiIntFormula V} (hx : ⟨x, .and A B⟩ ∈ Γ)
    (d : BiIntDeriv R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) Δ) :
    (BiIntDeriv.andL hx d).height = d.height + 1 := rfl

/-- Height of an `(∧_R)` derivation is `max d₁.height d₂.height + 1`. -/
@[simp, grind =]
lemma height_andR {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    {A B : BiIntFormula V} (hx : ⟨x, .and A B⟩ ∈ Δ)
    (d₁ : BiIntDeriv R Γ (⟨x, A⟩ :: Δ)) (d₂ : BiIntDeriv R Γ (⟨x, B⟩ :: Δ)) :
    (BiIntDeriv.andR hx d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Height of an `(∨_L)` derivation is `max d₁.height d₂.height + 1`. -/
@[simp, grind =]
lemma height_orL {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    {A B : BiIntFormula V} (hx : ⟨x, .or A B⟩ ∈ Γ)
    (d₁ : BiIntDeriv R (⟨x, A⟩ :: Γ) Δ) (d₂ : BiIntDeriv R (⟨x, B⟩ :: Γ) Δ) :
    (BiIntDeriv.orL hx d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Height of an `(∨_R)` derivation is `d.height + 1`. -/
@[simp, grind =]
lemma height_orR {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    {A B : BiIntFormula V} (hx : ⟨x, .or A B⟩ ∈ Δ)
    (d : BiIntDeriv R Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) :
    (BiIntDeriv.orR hx d).height = d.height + 1 := rfl

/-- Height of an `(→_L)` derivation is `max d₁.height d₂.height + 1`. -/
@[simp, grind =]
lemma height_impL {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x y : L}
    {A B : BiIntFormula V} (hx : ⟨x, .imp A B⟩ ∈ Γ) (hr : BiIntRelReach R x y)
    (d₁ : BiIntDeriv R Γ (⟨y, A⟩ :: Δ)) (d₂ : BiIntDeriv R (⟨y, B⟩ :: Γ) Δ) :
    (BiIntDeriv.impL hx hr d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Height of an `(→_R)` derivation is `d.height + 1`. -/
@[simp, grind =]
lemma height_impR {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x y : L}
    {A B : BiIntFormula V} (hx : ⟨x, .imp A B⟩ ∈ Δ) (hy : y ∉ biIntSeqLabels R Γ Δ)
    (d : BiIntDeriv (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)) :
    (BiIntDeriv.impR hx hy d).height = d.height + 1 := rfl

/-- Height of an `(⥽_L)` derivation is `d.height + 1`. -/
@[simp, grind =]
lemma height_exclL {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x y : L}
    {A B : BiIntFormula V} (hx : ⟨x, .excl A B⟩ ∈ Γ) (hy : y ∉ biIntSeqLabels R Γ Δ)
    (d : BiIntDeriv (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)) :
    (BiIntDeriv.exclL hx hy d).height = d.height + 1 := rfl

/-- Height of an `(⥽_R)` derivation is `max d₁.height d₂.height + 1`. -/
@[simp, grind =]
lemma height_exclR {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x y : L}
    {A B : BiIntFormula V} (hx : ⟨x, .excl A B⟩ ∈ Δ) (hr : BiIntRelReach R y x)
    (d₁ : BiIntDeriv R Γ (⟨y, A⟩ :: Δ)) (d₂ : BiIntDeriv R (⟨y, B⟩ :: Γ) Δ) :
    (BiIntDeriv.exclR hx hr d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

end BiIntDeriv

/-- Cut-free derivability `BiIntProves R Γ Δ` asserting the existence of a `BiIntDeriv R Γ Δ`
derivation tree. -/
@[expose] def BiIntProves {L : Type w} {V : Type u} [DecidableEq L]
    (R : List (BiIntRelAtom L)) (Γ Δ : List (LabelledBiIntFormula L V)) : Prop :=
  Nonempty (BiIntDeriv R Γ Δ)

/-- Definitional unfolding of `BiIntProves`. -/
lemma biIntProves_def {L : Type w} {V : Type u} [DecidableEq L]
    (R : List (BiIntRelAtom L)) (Γ Δ : List (LabelledBiIntFormula L V)) :
    BiIntProves R Γ Δ = Nonempty (BiIntDeriv R Γ Δ) := rfl

/-- Characterization of `BiIntProves R Γ Δ`. -/
@[simp, grind =]
theorem biIntProves_iff {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} :
    BiIntProves R Γ Δ ↔ Nonempty (BiIntDeriv R Γ Δ) := Iff.rfl

/-- Height-bounded cut-free derivability `BiIntProvesAt h R Γ Δ` asserting the existence of a
derivation `d : BiIntDeriv R Γ Δ` with `d.height ≤ h`. -/
@[expose] def BiIntProvesAt {L : Type w} {V : Type u} [DecidableEq L]
    (h : ℕ) (R : List (BiIntRelAtom L)) (Γ Δ : List (LabelledBiIntFormula L V)) : Prop :=
  ∃ d : BiIntDeriv R Γ Δ, d.height ≤ h

/-- Definitional unfolding of `BiIntProvesAt`. -/
lemma biIntProvesAt_def {L : Type w} {V : Type u} [DecidableEq L]
    (h : ℕ) (R : List (BiIntRelAtom L)) (Γ Δ : List (LabelledBiIntFormula L V)) :
    BiIntProvesAt h R Γ Δ = ∃ d : BiIntDeriv R Γ Δ, d.height ≤ h := rfl

/-- Characterization of `BiIntProvesAt h R Γ Δ`. -/
@[grind =]
theorem biIntProvesAt_iff {L : Type w} {V : Type u} [DecidableEq L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} :
    BiIntProvesAt h R Γ Δ ↔ ∃ d : BiIntDeriv R Γ Δ, d.height ≤ h := Iff.rfl

/-- Every derivation `d : BiIntDeriv R Γ Δ` witnesses `BiIntProvesAt d.height R Γ Δ`. -/
theorem BiIntDeriv.toBiIntProvesAt {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (d : BiIntDeriv R Γ Δ) : BiIntProvesAt d.height R Γ Δ :=
  ⟨d, le_rfl⟩

/-- Every derivation `d : BiIntDeriv R Γ Δ` witnesses `BiIntProves R Γ Δ`. -/
theorem BiIntDeriv.toBiIntProves {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (d : BiIntDeriv R Γ Δ) : BiIntProves R Γ Δ :=
  ⟨d⟩

/-- Monotonicity of height-bounded derivability: `h₁ ≤ h₂` and `BiIntProvesAt h₁ R Γ Δ` imply
`BiIntProvesAt h₂ R Γ Δ`. -/
theorem BiIntProvesAt.mono_height {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h₂ : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hle : h₁ ≤ h₂) (hp : BiIntProvesAt h₁ R Γ Δ) : BiIntProvesAt h₂ R Γ Δ :=
  let ⟨d, hd⟩ := hp
  ⟨d, le_trans hd hle⟩

/-- Forgetting the height bound turns `BiIntProvesAt h R Γ Δ` into `BiIntProves R Γ Δ`. -/
theorem BiIntProvesAt.toBiIntProves {L : Type w} {V : Type u} [DecidableEq L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hp : BiIntProvesAt h R Γ Δ) : BiIntProves R Γ Δ :=
  let ⟨d, _⟩ := hp
  ⟨d⟩

/-! ### Height-Preserving Substitution, Path Splitting, and Generalized Identity -/

/-- Any label map `f : L₁ → L₂` sending every edge `a ∈ R₁` to a reachable pair
`BiIntRelReach R₂ (f a.src) (f a.dst)` preserves reflexive-transitive reachability. -/
theorem BiIntRelReach.map_reach {L₁ : Type w₁} {L₂ : Type w₂}
    {R₁ : List (BiIntRelAtom L₁)} {R₂ : List (BiIntRelAtom L₂)}
    (f : L₁ → L₂) (hR : ∀ a ∈ R₁, BiIntRelReach R₂ (f a.src) (f a.dst))
    {x y : L₁} (h : BiIntRelReach R₁ x y) : BiIntRelReach R₂ (f x) (f y) := by
  induction h with
  | refl => exact BiIntRelReach.refl R₂ (f x)
  | tail _ hstep ih => exact BiIntRelReach.trans ih (hR ⟨_, _⟩ hstep)

/-- Functorial transport of `BiIntRelReach` along any label map `f : L₁ → L₂`. -/
theorem BiIntRelReach.map {L₁ : Type w₁} {L₂ : Type w₂} (f : L₁ → L₂)
    {R : List (BiIntRelAtom L₁)} {x y : L₁} (h : BiIntRelReach R x y) :
    BiIntRelReach (R.map (BiIntRelAtom.map f)) (f x) (f y) :=
  h.map_reach f fun a ha ↦ BiIntRelReach.single (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Image law for `biIntSeqLabels` under label renaming `f : L₁ → L₂`. -/
@[simp] theorem biIntSeqLabels_map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂] (f : L₁ → L₂)
    (R : List (BiIntRelAtom L₁)) (Γ Δ : List (LabelledBiIntFormula L₁ V)) :
    biIntSeqLabels (R.map (BiIntRelAtom.map f))
      (Γ.map (LabelledBiIntFormula.map f)) (Δ.map (LabelledBiIntFormula.map f)) =
      (biIntSeqLabels R Γ Δ).image f := by
  ext z
  simp only [mem_biIntSeqLabels, List.mem_map, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, h⟩ | ⟨_, ⟨lf, hlf, rfl⟩, h⟩ | ⟨_, ⟨lf, hlf, rfl⟩, h⟩)
    · rcases h with rfl | rfl
      · exact ⟨a.src, Or.inl ⟨a, ha, Or.inl rfl⟩, rfl⟩
      · exact ⟨a.dst, Or.inl ⟨a, ha, Or.inr rfl⟩, rfl⟩
    · exact ⟨lf.label, Or.inr (Or.inl ⟨lf, hlf, rfl⟩), h⟩
    · exact ⟨lf.label, Or.inr (Or.inr ⟨lf, hlf, rfl⟩), h⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨a, ha, rfl | rfl⟩ | ⟨lf, hlf, rfl⟩ | ⟨lf, hlf, rfl⟩
    · exact Or.inl ⟨a.map f, ⟨a, ha, rfl⟩, Or.inl rfl⟩
    · exact Or.inl ⟨a.map f, ⟨a, ha, rfl⟩, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨lf.map f, ⟨lf, hlf, rfl⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨lf.map f, ⟨lf, hlf, rfl⟩, rfl⟩)

private lemma map_formula_mem_subset {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    {f : L₁ → L₂} {Γ₁ : List (LabelledBiIntFormula L₁ V)} {Γ₂ : List (LabelledBiIntFormula L₂ V)}
    (hΓ : Γ₁.map (LabelledBiIntFormula.map f) ⊆ Γ₂) {x : L₁} {φ : BiIntFormula V}
    (hx : ⟨x, φ⟩ ∈ Γ₁) : ⟨f x, φ⟩ ∈ Γ₂ :=
  hΓ (List.mem_map.mpr ⟨⟨x, φ⟩, hx, rfl⟩)

private lemma map_formula_cons_subset {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    {f : L₁ → L₂} (x : L₁) (φ : BiIntFormula V)
    {Γ₁ : List (LabelledBiIntFormula L₁ V)} {Γ₂ : List (LabelledBiIntFormula L₂ V)}
    (hΓ : Γ₁.map (LabelledBiIntFormula.map f) ⊆ Γ₂) :
    (⟨x, φ⟩ :: Γ₁).map (LabelledBiIntFormula.map f) ⊆ ⟨f x, φ⟩ :: Γ₂ := by
  intro lf hlf
  rcases List.mem_cons.mp hlf with rfl | htl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hΓ htl)

private lemma map_id_self_subset {L : Type w} {V : Type u}
    (Γ : List (LabelledBiIntFormula L V)) : Γ.map (LabelledBiIntFormula.map id) ⊆ Γ := by
  intro lf hlf
  obtain ⟨lf₀, hlf₀, rfl⟩ := List.mem_map.mp hlf
  exact hlf₀

private lemma map_formula_cons_subset_of_notMem {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] {f : L₁ → L₂} {y : L₁} {y' : L₂} {φ : BiIntFormula V}
    {Γ₁ : List (LabelledBiIntFormula L₁ V)} {Γ₂ : List (LabelledBiIntFormula L₂ V)}
    (hy : ∀ lf ∈ Γ₁, lf.label ≠ y) (hΓ : Γ₁.map (LabelledBiIntFormula.map f) ⊆ Γ₂) :
    (⟨y, φ⟩ :: Γ₁).map (LabelledBiIntFormula.map (Function.update f y y')) ⊆ ⟨y', φ⟩ :: Γ₂ := by
  intro lf hlf
  rcases List.mem_cons.mp hlf with rfl | hmem
  · simp [LabelledBiIntFormula.map]
  · obtain ⟨lf₀, hlf₀, rfl⟩ := List.mem_map.mp hmem
    have hne : lf₀.label ≠ y := hy lf₀ hlf₀
    have heq : lf₀.map (Function.update f y y') = lf₀.map f := by
      cases lf₀
      simp [LabelledBiIntFormula.map, Function.update_of_ne hne]
    rw [heq]
    exact List.mem_cons_of_mem _ (hΓ (List.mem_map_of_mem hlf₀))

private lemma substRelReach_fresh_aux {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] {f : L₁ → L₂} {x y : L₁} {y' : L₂} {A B : BiIntFormula V}
    {R₁ : List (BiIntRelAtom L₁)} {R₂ : List (BiIntRelAtom L₂)}
    {Γ₁ Δ₁ : List (LabelledBiIntFormula L₁ V)} {Γ₂ Δ₂ : List (LabelledBiIntFormula L₂ V)}
    (hy : y ∉ biIntSeqLabels R₁ Γ₁ Δ₁) (hxy : x ≠ y)
    (hR : ∀ a ∈ R₁, BiIntRelReach R₂ (f a.src) (f a.dst))
    (hΓ : Γ₁.map (LabelledBiIntFormula.map f) ⊆ Γ₂)
    (hΔ : Δ₁.map (LabelledBiIntFormula.map f) ⊆ Δ₂)
    (e₁ : BiIntRelAtom L₁) (e₂ : BiIntRelAtom L₂)
    (he₁ : e₁ = ⟨x, y⟩ ∨ e₁ = ⟨y, x⟩) (he₂ : e₂ = ⟨f x, y'⟩ ∨ e₂ = ⟨y', f x⟩)
    (he12 : (e₁ = ⟨x, y⟩ ∧ e₂ = ⟨f x, y'⟩) ∨ (e₁ = ⟨y, x⟩ ∧ e₂ = ⟨y', f x⟩)) :
    (∀ a ∈ e₁ :: R₁, BiIntRelReach (e₂ :: R₂)
      (Function.update f y y' a.src) (Function.update f y y' a.dst)) ∧
    ((⟨y, A⟩ :: Γ₁).map (LabelledBiIntFormula.map (Function.update f y y')) ⊆ ⟨y', A⟩ :: Γ₂) ∧
    ((⟨y, B⟩ :: Δ₁).map (LabelledBiIntFormula.map (Function.update f y y')) ⊆
      ⟨y', B⟩ :: Δ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | haR
    · rcases he12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [Function.update_self, Function.update_of_ne hxy]
        exact BiIntRelReach.single List.mem_cons_self
    · have hs : a.src ≠ y := fun h ↦ by subst h; exact hy (src_mem_biIntSeqLabels haR)
      have hd : a.dst ≠ y := fun h ↦ by subst h; exact hy (dst_mem_biIntSeqLabels haR)
      simp only [Function.update_of_ne hs, Function.update_of_ne hd]
      exact BiIntRelReach.mono (List.subset_cons_self _ _) (hR a haR)
  · exact map_formula_cons_subset_of_notMem
      (fun lf hlf h ↦ by subst h; exact hy (label_mem_biIntSeqLabels_left hlf)) hΓ
  · exact map_formula_cons_subset_of_notMem
      (fun lf hlf h ↦ by subst h; exact hy (label_mem_biIntSeqLabels_right hlf)) hΔ

/-- Rename all world labels of a cut-free derivation along an injective map `f : L₁ → L₂`. -/
def BiIntDeriv.map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u} [DecidableEq L₁] [DecidableEq L₂]
    {R : List (BiIntRelAtom L₁)} {Γ Δ : List (LabelledBiIntFormula L₁ V)}
    (f : L₁ → L₂) (hf : Function.Injective f) :
    BiIntDeriv R Γ Δ →
      BiIntDeriv (R.map (BiIntRelAtom.map f))
        (Γ.map (LabelledBiIntFormula.map f)) (Δ.map (LabelledBiIntFormula.map f))
  | .id hx hy hr =>
    .id (List.mem_map.mpr ⟨_, hx, rfl⟩) (List.mem_map.mpr ⟨_, hy, rfl⟩) (hr.map f)
  | .botL hx => .botL (List.mem_map.mpr ⟨_, hx, rfl⟩)
  | .topR hy => .topR (List.mem_map.mpr ⟨_, hy, rfl⟩)
  | .andL hx d => .andL (List.mem_map.mpr ⟨_, hx, rfl⟩) (d.map f hf)
  | .andR hy d₁ d₂ => .andR (List.mem_map.mpr ⟨_, hy, rfl⟩) (d₁.map f hf) (d₂.map f hf)
  | .orL hx d₁ d₂ => .orL (List.mem_map.mpr ⟨_, hx, rfl⟩) (d₁.map f hf) (d₂.map f hf)
  | .orR hy d => .orR (List.mem_map.mpr ⟨_, hy, rfl⟩) (d.map f hf)
  | .impL hx hr d₁ d₂ =>
    .impL (List.mem_map.mpr ⟨_, hx, rfl⟩) (hr.map f) (d₁.map f hf) (d₂.map f hf)
  | .impR hy hfresh d =>
    .impR (List.mem_map.mpr ⟨_, hy, rfl⟩)
      (by simpa [biIntSeqLabels_map, hf.eq_iff] using hfresh) (d.map f hf)
  | .exclL hx hfresh d =>
    .exclL (List.mem_map.mpr ⟨_, hx, rfl⟩)
      (by simpa [biIntSeqLabels_map, hf.eq_iff] using hfresh) (d.map f hf)
  | .exclR hy hr d₁ d₂ =>
    .exclR (List.mem_map.mpr ⟨_, hy, rfl⟩) (hr.map f) (d₁.map f hf) (d₂.map f hf)

/-- Height preservation under `BiIntDeriv.map`. -/
@[simp] theorem BiIntDeriv.height_map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂]
    {R : List (BiIntRelAtom L₁)} {Γ Δ : List (LabelledBiIntFormula L₁ V)}
    (f : L₁ → L₂) (hf : Function.Injective f) (d : BiIntDeriv R Γ Δ) :
    (d.map f hf).height = d.height := by
  induction d with
  | id | botL | topR => rfl
  | andL _ _ ih => exact congrArg (· + 1) ih
  | andR _ _ _ ih₁ ih₂ => exact congrArg (· + 1) (congrArg₂ max ih₁ ih₂)
  | orL _ _ _ ih₁ ih₂ => exact congrArg (· + 1) (congrArg₂ max ih₁ ih₂)
  | orR _ _ ih => exact congrArg (· + 1) ih
  | impL _ _ _ _ ih₁ ih₂ => exact congrArg (· + 1) (congrArg₂ max ih₁ ih₂)
  | impR _ _ _ ih => exact congrArg (· + 1) ih
  | exclL _ _ _ ih => exact congrArg (· + 1) ih
  | exclR _ _ _ _ ih₁ ih₂ => exact congrArg (· + 1) (congrArg₂ max ih₁ ih₂)

/-- General height-preserving substitution along reachability: if `f : L₁ → L₂` maps every
relational atom in `R₁` to a reachable pair in `R₂`, `Γ₁` maps into `Γ₂`, and `Δ₁` maps into
`Δ₂`, then any derivation `d : BiIntDeriv R₁ Γ₁ Δ₁` yields a derivation of `R₂, Γ₂ ⇒ Δ₂` of
height at most `d.height`. -/
theorem BiIntDeriv.substRelReach {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂] [Infinite L₂]
    {R₁ : List (BiIntRelAtom L₁)} {Γ₁ Δ₁ : List (LabelledBiIntFormula L₁ V)}
    (d : BiIntDeriv R₁ Γ₁ Δ₁) (f : L₁ → L₂)
    {R₂ : List (BiIntRelAtom L₂)} {Γ₂ Δ₂ : List (LabelledBiIntFormula L₂ V)}
    (hR : ∀ a ∈ R₁, BiIntRelReach R₂ (f a.src) (f a.dst))
    (hΓ : Γ₁.map (LabelledBiIntFormula.map f) ⊆ Γ₂)
    (hΔ : Δ₁.map (LabelledBiIntFormula.map f) ⊆ Δ₂) :
    BiIntProvesAt d.height R₂ Γ₂ Δ₂ := by
  induction d generalizing L₂ f R₂ Γ₂ Δ₂ with
  | id hx hy hreach =>
    exact ⟨BiIntDeriv.id (map_formula_mem_subset hΓ hx) (map_formula_mem_subset hΔ hy)
      (hreach.map_reach f hR), le_rfl⟩
  | botL hx => exact ⟨BiIntDeriv.botL (map_formula_mem_subset hΓ hx), le_rfl⟩
  | topR hy => exact ⟨BiIntDeriv.topR (map_formula_mem_subset hΔ hy), le_rfl⟩
  | andL hx d ih =>
    obtain ⟨d', hd'⟩ := ih f hR
      (map_formula_cons_subset _ _ (map_formula_cons_subset _ _ hΓ)) hΔ
    exact ⟨BiIntDeriv.andL (map_formula_mem_subset hΓ hx) d', Nat.succ_le_succ hd'⟩
  | andR hy d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ f hR hΓ (map_formula_cons_subset _ _ hΔ)
    obtain ⟨d₂', hd₂'⟩ := ih₂ f hR hΓ (map_formula_cons_subset _ _ hΔ)
    exact ⟨BiIntDeriv.andR (map_formula_mem_subset hΔ hy) d₁' d₂',
      Nat.succ_le_succ (max_le (le_trans hd₁' (le_max_left _ _))
        (le_trans hd₂' (le_max_right _ _)))⟩
  | orL hx d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ f hR (map_formula_cons_subset _ _ hΓ) hΔ
    obtain ⟨d₂', hd₂'⟩ := ih₂ f hR (map_formula_cons_subset _ _ hΓ) hΔ
    exact ⟨BiIntDeriv.orL (map_formula_mem_subset hΓ hx) d₁' d₂',
      Nat.succ_le_succ (max_le (le_trans hd₁' (le_max_left _ _))
        (le_trans hd₂' (le_max_right _ _)))⟩
  | orR hy d ih =>
    obtain ⟨d', hd'⟩ := ih f hR hΓ
      (map_formula_cons_subset _ _ (map_formula_cons_subset _ _ hΔ))
    exact ⟨BiIntDeriv.orR (map_formula_mem_subset hΔ hy) d', Nat.succ_le_succ hd'⟩
  | impL hx hreach d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ f hR hΓ (map_formula_cons_subset _ _ hΔ)
    obtain ⟨d₂', hd₂'⟩ := ih₂ f hR (map_formula_cons_subset _ _ hΓ) hΔ
    exact ⟨BiIntDeriv.impL (map_formula_mem_subset hΓ hx) (hreach.map_reach f hR) d₁' d₂',
      Nat.succ_le_succ (max_le (le_trans hd₁' (le_max_left _ _))
        (le_trans hd₂' (le_max_right _ _)))⟩
  | @impR _ _ _ x y _ _ hy hx_fresh d ih =>
    obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R₂ Γ₂ Δ₂)
    obtain ⟨hR', hΓ', hΔ'⟩ := substRelReach_fresh_aux hx_fresh
      (fun hxy ↦ by subst hxy; exact hx_fresh (label_mem_biIntSeqLabels_right hy))
      hR hΓ hΔ ⟨x, y⟩ ⟨f x, y'⟩ (.inl rfl) (.inl rfl) (.inl ⟨rfl, rfl⟩)
    obtain ⟨d', hd'⟩ := ih (Function.update f y y') hR' hΓ' hΔ'
    exact ⟨BiIntDeriv.impR (map_formula_mem_subset hΔ hy) hy' d', Nat.succ_le_succ hd'⟩
  | @exclL _ _ _ x y _ _ hx hy_fresh d ih =>
    obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R₂ Γ₂ Δ₂)
    obtain ⟨hR', hΓ', hΔ'⟩ := substRelReach_fresh_aux hy_fresh
      (fun hxy ↦ by subst hxy; exact hy_fresh (label_mem_biIntSeqLabels_left hx))
      hR hΓ hΔ ⟨y, x⟩ ⟨y', f x⟩ (.inr rfl) (.inr rfl) (.inr ⟨rfl, rfl⟩)
    obtain ⟨d', hd'⟩ := ih (Function.update f y y') hR' hΓ' hΔ'
    exact ⟨BiIntDeriv.exclL (map_formula_mem_subset hΓ hx) hy' d', Nat.succ_le_succ hd'⟩
  | exclR hy hreach d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ f hR hΓ (map_formula_cons_subset _ _ hΔ)
    obtain ⟨d₂', hd₂'⟩ := ih₂ f hR (map_formula_cons_subset _ _ hΓ) hΔ
    exact ⟨BiIntDeriv.exclR (map_formula_mem_subset hΔ hy) (hreach.map_reach f hR) d₁' d₂',
      Nat.succ_le_succ (max_le (le_trans hd₁' (le_max_left _ _))
        (le_trans hd₂' (le_max_right _ _)))⟩

namespace BiIntProvesAt

/-- Height-preserving equivariance under injective label maps `f : L₁ → L₂`. -/
theorem equivariance {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂]
    {h : ℕ} {R : List (BiIntRelAtom L₁)} {Γ Δ : List (LabelledBiIntFormula L₁ V)}
    (f : L₁ → L₂) (hf : Function.Injective f) (hp : BiIntProvesAt h R Γ Δ) :
    BiIntProvesAt h (R.map (BiIntRelAtom.map f))
      (Γ.map (LabelledBiIntFormula.map f)) (Δ.map (LabelledBiIntFormula.map f)) :=
  let ⟨d, hd⟩ := hp
  ⟨d.map f hf, by simpa using hd⟩

/-- Height-preserving weakening under list inclusions `R₁ ⊆ R₂`, `Γ₁ ⊆ Γ₂`, `Δ₁ ⊆ Δ₂`. -/
theorem weaken {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R₁ R₂ : List (BiIntRelAtom L)} {Γ₁ Γ₂ Δ₁ Δ₂ : List (LabelledBiIntFormula L V)}
    (hR : R₁ ⊆ R₂) (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂)
    (hp : BiIntProvesAt h R₁ Γ₁ Δ₁) : BiIntProvesAt h R₂ Γ₂ Δ₂ :=
  let ⟨d, hd⟩ := hp
  (d.substRelReach id (fun a ha ↦ BiIntRelReach.single (by simpa using hR ha))
    (List.Subset.trans (map_id_self_subset Γ₁) hΓ)
    (List.Subset.trans (map_id_self_subset Δ₁) hΔ)).mono_height hd

/-- Height-preserving label substitution under an arbitrary map `θ : L → L`. -/
theorem subst {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (θ : L → L) (hp : BiIntProvesAt h R Γ Δ) :
    BiIntProvesAt h (R.map (BiIntRelAtom.map θ))
      (Γ.map (LabelledBiIntFormula.map θ)) (Δ.map (LabelledBiIntFormula.map θ)) :=
  let ⟨d, hd⟩ := hp
  (d.substRelReach θ (fun a ha ↦ BiIntRelReach.single (List.mem_map.mpr ⟨a, ha, rfl⟩))
    (List.Subset.refl _) (List.Subset.refl _)).mono_height hd

/-- Height-preserving elimination of a reflexive relational atom `⟨x, x⟩ :: R`. -/
theorem elimRefl {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {x : L} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hp : BiIntProvesAt h (⟨x, x⟩ :: R) Γ Δ) : BiIntProvesAt h R Γ Δ := by
  obtain ⟨d, hd⟩ := hp
  refine (d.substRelReach id (fun a ha ↦ ?_)
    (map_id_self_subset Γ) (map_id_self_subset Δ)).mono_height hd
  rcases List.mem_cons.mp ha with rfl | haR
  · exact BiIntRelReach.refl R x
  · simpa using BiIntRelReach.single haR

/-- Height-preserving edge-to-path refinement splitting `⟨x, z⟩` into `⟨x, w⟩ :: ⟨w, z⟩`. -/
theorem edgeSplit {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {x w z : L} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hp : BiIntProvesAt h (⟨x, z⟩ :: R) Γ Δ) :
    BiIntProvesAt h (⟨x, w⟩ :: ⟨w, z⟩ :: R) Γ Δ := by
  obtain ⟨d, hd⟩ := hp
  refine (d.substRelReach id (fun a ha ↦ ?_)
    (map_id_self_subset Γ) (map_id_self_subset Δ)).mono_height hd
  rcases List.mem_cons.mp ha with rfl | haR
  · exact BiIntRelReach.trans (BiIntRelReach.single List.mem_cons_self)
      (BiIntRelReach.single (List.mem_cons_of_mem _ List.mem_cons_self))
  · simpa using BiIntRelReach.single (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ haR))

/-- Height-preserving shortcut elimination: if `BiIntRelReach R x z` already holds in `R`, then
`⟨x, z⟩` may be removed from `⟨x, z⟩ :: R`. -/
theorem shortcutElim {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {x z : L} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hreach : BiIntRelReach R x z) (hp : BiIntProvesAt h (⟨x, z⟩ :: R) Γ Δ) :
    BiIntProvesAt h R Γ Δ := by
  obtain ⟨d, hd⟩ := hp
  refine (d.substRelReach id (fun a ha ↦ ?_)
    (map_id_self_subset Γ) (map_id_self_subset Δ)).mono_height hd
  rcases List.mem_cons.mp ha with rfl | haR
  · exact hreach
  · simpa using BiIntRelReach.single haR

private theorem bridgeSubst_aux {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {x y z : L} {A B : BiIntFormula V}
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hy : y ∉ biIntSeqLabels R Γ Δ) (e : BiIntRelAtom L)
    (he : (e = ⟨x, y⟩ ∧ BiIntRelReach R x z) ∨ (e = ⟨y, x⟩ ∧ BiIntRelReach R z x))
    (hp : BiIntProvesAt h (e :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)) :
    BiIntProvesAt h R (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ) := by
  obtain ⟨d, hd⟩ := hp
  have hyΓ : ∀ lf ∈ Γ, lf.label ≠ y :=
    fun lf hlf h1 ↦ by subst h1; exact hy (label_mem_biIntSeqLabels_left hlf)
  have hyΔ : ∀ lf ∈ Δ, lf.label ≠ y :=
    fun lf hlf h1 ↦ by subst h1; exact hy (label_mem_biIntSeqLabels_right hlf)
  have hΓ0 := map_formula_cons_subset_of_notMem (f := id) (y' := z) (φ := A)
    hyΓ (map_id_self_subset Γ)
  have hΔ0 := map_formula_cons_subset_of_notMem (f := id) (y' := z) (φ := B)
    hyΔ (map_id_self_subset Δ)
  have hΓ' : (⟨y, A⟩ :: Γ).map (LabelledBiIntFormula.map (Function.update id y z)) ⊆
      ⟨z, A⟩ :: Γ := by simpa using hΓ0
  have hΔ' : (⟨y, B⟩ :: Δ).map (LabelledBiIntFormula.map (Function.update id y z)) ⊆
      ⟨z, B⟩ :: Δ := by simpa using hΔ0
  refine (d.substRelReach (Function.update id y z) (fun a ha ↦ ?_) hΓ' hΔ').mono_height hd
  rcases List.mem_cons.mp ha with rfl | haR
  · rcases he with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
    · by_cases hxy : x = y
      · subst hxy; simp [BiIntRelReach.refl]
      · simp [Function.update_of_ne hxy, hr]
  · have hs : a.src ≠ y := fun h1 ↦ by subst h1; exact hy (src_mem_biIntSeqLabels haR)
    have hd' : a.dst ≠ y := fun h1 ↦ by subst h1; exact hy (dst_mem_biIntSeqLabels haR)
    simp only [Function.update_of_ne hs, Function.update_of_ne hd', id_eq]
    exact BiIntRelReach.single haR

/-- Height-preserving forward bridge substitution replacing a fresh forward successor `y` of `x`
with any label `z` satisfying `BiIntRelReach R x z`. -/
theorem bridgeSubstForward {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {x y z : L} {A B : BiIntFormula V}
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hy : y ∉ biIntSeqLabels R Γ Δ) (hreach : BiIntRelReach R x z)
    (hp : BiIntProvesAt h (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)) :
    BiIntProvesAt h R (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ) :=
  bridgeSubst_aux hy ⟨x, y⟩ (.inl ⟨rfl, hreach⟩) hp

/-- Height-preserving backward bridge substitution replacing a fresh predecessor `y` of `x` with
any label `z` satisfying `BiIntRelReach R z x`. -/
theorem bridgeSubstBackward {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {x y z : L} {A B : BiIntFormula V}
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hy : y ∉ biIntSeqLabels R Γ Δ) (hreach : BiIntRelReach R z x)
    (hp : BiIntProvesAt h (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)) :
    BiIntProvesAt h R (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ) :=
  bridgeSubst_aux hy ⟨y, x⟩ (.inr ⟨rfl, hreach⟩) hp

end BiIntProvesAt

/-- Weakening for `BiIntProves` under list inclusions `R₁ ⊆ R₂`, `Γ₁ ⊆ Γ₂`, `Δ₁ ⊆ Δ₂`. -/
theorem BiIntProves.weaken {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R₁ R₂ : List (BiIntRelAtom L)} {Γ₁ Γ₂ Δ₁ Δ₂ : List (LabelledBiIntFormula L V)}
    (hR : R₁ ⊆ R₂) (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂)
    (hp : BiIntProves R₁ Γ₁ Δ₁) : BiIntProves R₂ Γ₂ Δ₂ :=
  let ⟨d⟩ := hp
  (BiIntProvesAt.weaken hR hΓ hΔ ⟨d, le_rfl⟩).toBiIntProves

/-- Label substitution for `BiIntProves` under an arbitrary map `θ : L → L`. -/
theorem BiIntProves.subst {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (θ : L → L) (hp : BiIntProves R Γ Δ) :
    BiIntProves (R.map (BiIntRelAtom.map θ))
      (Γ.map (LabelledBiIntFormula.map θ)) (Δ.map (LabelledBiIntFormula.map θ)) :=
  let ⟨d⟩ := hp
  (BiIntProvesAt.subst θ ⟨d, le_rfl⟩).toBiIntProves

/-- Reflexivity elimination for `BiIntProves`. -/
theorem BiIntProves.elimRefl {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {x : L} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hp : BiIntProves (⟨x, x⟩ :: R) Γ Δ) : BiIntProves R Γ Δ :=
  let ⟨d⟩ := hp
  (BiIntProvesAt.elimRefl ⟨d, le_rfl⟩).toBiIntProves

/-- Generalized identity for arbitrary bi-intuitionistic formulas `φ`: whenever
`BiIntRelReach R x y`, `⟨x, φ⟩ ∈ Γ`, and `⟨y, φ⟩ ∈ Δ`, the sequent `R, Γ ⇒ Δ` is cut-free
derivable. -/
theorem BiIntProves.genId {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {φ : BiIntFormula V}
    (hreach : BiIntRelReach R x y) (hx : ⟨x, φ⟩ ∈ Γ) (hy : ⟨y, φ⟩ ∈ Δ) :
    BiIntProves R Γ Δ := by
  induction φ generalizing R Γ Δ x y with
  | var v => exact ⟨BiIntDeriv.id hx hy hreach⟩
  | top => exact ⟨BiIntDeriv.topR hy⟩
  | bot => exact ⟨BiIntDeriv.botL hx⟩
  | and A B ihA ihB =>
    obtain ⟨dA⟩ := ihA (R := R) (Γ := ⟨x, A⟩ :: ⟨x, B⟩ :: Γ) (Δ := ⟨y, A⟩ :: Δ)
      hreach List.mem_cons_self List.mem_cons_self
    obtain ⟨dB⟩ := ihB (R := R) (Γ := ⟨x, A⟩ :: ⟨x, B⟩ :: Γ) (Δ := ⟨y, B⟩ :: Δ)
      hreach (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    exact ⟨BiIntDeriv.andL hx (BiIntDeriv.andR hy dA dB)⟩
  | or A B ihA ihB =>
    obtain ⟨dA⟩ := ihA (R := R) (Γ := ⟨x, A⟩ :: Γ) (Δ := ⟨y, A⟩ :: ⟨y, B⟩ :: Δ)
      hreach List.mem_cons_self List.mem_cons_self
    obtain ⟨dB⟩ := ihB (R := R) (Γ := ⟨x, B⟩ :: Γ) (Δ := ⟨y, A⟩ :: ⟨y, B⟩ :: Δ)
      hreach List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨BiIntDeriv.orR hy (BiIntDeriv.orL hx dA dB)⟩
  | imp A B ihA ihB =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R Γ Δ)
    have hxz : BiIntRelReach (⟨y, z⟩ :: R) x z :=
      BiIntRelReach.trans (BiIntRelReach.mono (List.subset_cons_self _ _) hreach)
        (BiIntRelReach.single List.mem_cons_self)
    obtain ⟨dA⟩ := ihA (R := ⟨y, z⟩ :: R) (Γ := ⟨z, A⟩ :: Γ) (Δ := ⟨z, A⟩ :: ⟨z, B⟩ :: Δ)
      (BiIntRelReach.refl _ z) List.mem_cons_self List.mem_cons_self
    obtain ⟨dB⟩ := ihB (R := ⟨y, z⟩ :: R) (Γ := ⟨z, B⟩ :: ⟨z, A⟩ :: Γ) (Δ := ⟨z, B⟩ :: Δ)
      (BiIntRelReach.refl _ z) List.mem_cons_self List.mem_cons_self
    exact ⟨BiIntDeriv.impR hy hz
      (BiIntDeriv.impL (List.mem_cons_of_mem _ hx) hxz dA dB)⟩
  | excl A B ihA ihB =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R Γ Δ)
    have hzy : BiIntRelReach (⟨z, x⟩ :: R) z y :=
      BiIntRelReach.trans (BiIntRelReach.single List.mem_cons_self)
        (BiIntRelReach.mono (List.subset_cons_self _ _) hreach)
    obtain ⟨dA⟩ := ihA (R := ⟨z, x⟩ :: R) (Γ := ⟨z, A⟩ :: Γ) (Δ := ⟨z, A⟩ :: ⟨z, B⟩ :: Δ)
      (BiIntRelReach.refl _ z) List.mem_cons_self List.mem_cons_self
    obtain ⟨dB⟩ := ihB (R := ⟨z, x⟩ :: R) (Γ := ⟨z, B⟩ :: ⟨z, A⟩ :: Γ) (Δ := ⟨z, B⟩ :: Δ)
      (BiIntRelReach.refl _ z) List.mem_cons_self List.mem_cons_self
    exact ⟨BiIntDeriv.exclL hx hz
      (BiIntDeriv.exclR (List.mem_cons_of_mem _ hy) hzy dA dB)⟩

end PaperLib.BiIntLogic

