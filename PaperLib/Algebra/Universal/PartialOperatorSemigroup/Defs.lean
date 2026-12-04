module

public import PaperLib.Algebra.Universal.PartialClone
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Bounded

import Mathlib.Tactic.FinCases

/-!
# Partial-Operator Generalized Semigroups, Spaces, and Automorphisms

This module develops multi-ary total and partial operations closed under generalized (tree-style)
composition, restriction, generated spaces, quasi-spaces, morphisms, endomorphism submonoids, and
automorphism subgroups on a universe-polymorphic carrier type `D` using standard Lean axioms:

1. **Multi-ary total operations (`TotalOp`, `OperatorGenSemigroup`)**: positive-arity total
   operations `(Fin n → D) → D`, generalized composition `TotalOp.comp` via `finSigmaFinEquiv`,
   embedding `TotalOp.toPartialOp` into `UniversalAlgebra.PartialOp D`, and composition-closed
   families `OperatorGenSemigroup D`.
2. **Extensions for `UniversalAlgebra.PartialOp`**: fixed-arity evaluation `PartialOp.evalAt`,
   generalized composition `PartialOp.comp`, the restriction preorder `PartialOp.IsRestriction`,
   unary embeddings `PartialOp.ofUnary` and `PartialOp.ofPartialUnary`, and
   `TotalOp.toPartialOp_comp`.
3. **Partial-operator generalized semigroups (`PartialOperatorGenSemigroup D`)**: families closed
   under generalized composition up to restriction, with lift `OperatorGenSemigroup.toPartial`,
   exact composition closure `compClosure`, and the `Fin 4` counterexample
   `exists_inter_not_partialOperatorGenSemigroup` showing intersections need not remain closed.
4. **Spaces, quasi-spaces, morphisms, and symmetries**: `tSpan`, `IsTSpace`, `IsQuasiTSpace`,
   `qSpan`, `IsTMorphism`, `endSubmonoid`, `autSubgroup`, and the `Fin 3` witness
   `exists_nontrivial_tSpace_and_aut`.
-/

public section

namespace UniversalAlgebra

section TotalOps

variable {D : Type*}

/-- A multi-ary total operation on `D`, bundled with its positive arity `arity ≥ 1`. -/
@[ext]
structure TotalOp (D : Type*) where
  /-- The arity of the total operation. -/
  arity : ℕ
  /-- Positivity of the arity (`arity ≥ 1`). -/
  arity_pos : 1 ≤ arity
  /-- The underlying `arity`-ary total function. -/
  op : (Fin arity → D) → D

namespace TotalOp

/-- Generalized composition of a total operation `f` with an `f.arity`-indexed family `g` of
total operations, concatenating argument lists via `finSigmaFinEquiv`. -/
@[expose]
def comp (f : TotalOp D) (g : Fin f.arity → TotalOp D) : TotalOp D where
  arity := ∑ i : Fin f.arity, (g i).arity
  arity_pos :=
    let hi : (0 : ℕ) < f.arity := f.arity_pos
    le_trans (g ⟨0, hi⟩).arity_pos <|
      Finset.single_le_sum (f := fun i : Fin f.arity ↦ (g i).arity)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hi⟩ : Fin f.arity))
  op x := f.op fun i ↦ (g i).op fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)

@[simp]
theorem comp_arity (f : TotalOp D) (g : Fin f.arity → TotalOp D) :
    (f.comp g).arity = ∑ i : Fin f.arity, (g i).arity :=
  rfl

@[simp]
theorem comp_op_apply (f : TotalOp D) (g : Fin f.arity → TotalOp D)
    (x : Fin (∑ i : Fin f.arity, (g i).arity) → D) :
    (f.comp g).op x = f.op fun i ↦ (g i).op fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩) :=
  rfl

/-- Canonical embedding of a total operation `f : TotalOp D` as a `PartialOp D`. -/
@[expose]
def toPartialOp (f : TotalOp D) : PartialOp D :=
  ⟨f.arity, f.arity_pos, PFun.lift f.op⟩

@[simp]
theorem toPartialOp_arity (f : TotalOp D) : f.toPartialOp.arity = f.arity :=
  rfl

@[simp]
theorem mem_toPartialOp_op (f : TotalOp D) (x : Fin f.arity → D) (y : D) :
    y ∈ f.toPartialOp.op x ↔ f.op x = y := by
  simp [toPartialOp, PFun.coe_val, eq_comm]

@[simp]
theorem toPartialOp_dom (f : TotalOp D) : f.toPartialOp.op.Dom = Set.univ :=
  rfl

/-- The embedding `TotalOp.toPartialOp` is injective. -/
theorem toPartialOp_injective : Function.Injective (toPartialOp (D := D)) := by
  intro ⟨af, hfa, opf⟩ ⟨ag, hga, opg⟩ h
  simp only [toPartialOp, PartialOp.mk.injEq] at h
  obtain ⟨rfl, hop⟩ := h
  congr 1
  exact PFun.lift_injective (eq_of_heq hop)

end TotalOp

/-- An *operator generalized semigroup* on `D` is a set of positive-arity total operations
closed under generalized composition `TotalOp.comp`. -/
structure OperatorGenSemigroup (D : Type*) where
  /-- The underlying set of positive-arity total operations. -/
  carrier : Set (TotalOp D)
  /-- Closure under generalized composition `TotalOp.comp`. -/
  comp_mem' : ∀ {f : TotalOp D} {g : Fin f.arity → TotalOp D},
    f ∈ carrier → (∀ i, g i ∈ carrier) → f.comp g ∈ carrier

namespace OperatorGenSemigroup

/-- `OperatorGenSemigroup D` is a `SetLike` structure over `TotalOp D`. -/
instance instSetLike : SetLike (OperatorGenSemigroup D) (TotalOp D) where
  coe := OperatorGenSemigroup.carrier
  coe_injective p q h := by cases p; cases q; congr

@[simp]
theorem mem_carrier {T : OperatorGenSemigroup D} {f : TotalOp D} : f ∈ T.carrier ↔ f ∈ T :=
  Iff.rfl

/-- Two operator generalized semigroups are equal if they have the same elements. -/
@[ext]
theorem ext {T₁ T₂ : OperatorGenSemigroup D} (h : ∀ f, f ∈ T₁ ↔ f ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- Closure of an `OperatorGenSemigroup` under `TotalOp.comp`. -/
theorem comp_mem {T : OperatorGenSemigroup D} {f : TotalOp D} {g : Fin f.arity → TotalOp D}
    (hf : f ∈ T) (hg : ∀ i, g i ∈ T) : f.comp g ∈ T :=
  T.comp_mem' hf hg

end OperatorGenSemigroup

end TotalOps

namespace PartialOp

variable {D : Type*}

/-- Evaluate a partial operation `p` at an `n`-tuple `x : Fin n → D`, returning `Part.none` if
`p.arity ≠ n`. -/
def evalAt (p : PartialOp D) (n : ℕ) (x : Fin n → D) : Part D :=
  if h : p.arity = n then p.op (fun i ↦ x (Fin.cast h i)) else Part.none

/-- Definitional unfolding of `PartialOp.evalAt`. -/
theorem evalAt_def (p : PartialOp D) (n : ℕ) (x : Fin n → D) :
    p.evalAt n x = if h : p.arity = n then p.op (fun i ↦ x (Fin.cast h i)) else Part.none := by
  rfl

@[simp]
theorem evalAt_arity (p : PartialOp D) (x : Fin p.arity → D) :
    p.evalAt p.arity x = p.op x := by
  simp [evalAt]

@[simp]
theorem evalAt_of_ne (p : PartialOp D) {n : ℕ} (h : p.arity ≠ n) (x : Fin n → D) :
    p.evalAt n x = Part.none := by
  simp [evalAt_def, h]

/-- Membership characterization for `PartialOp.evalAt`. -/
theorem mem_evalAt_iff (p : PartialOp D) (n : ℕ) (x : Fin n → D) (y : D) :
    y ∈ p.evalAt n x ↔ ∃ h : p.arity = n, y ∈ p.op (fun i ↦ x (Fin.cast h i)) := by
  by_cases h : p.arity = n <;> simp [evalAt, h]

/-- Domain characterization for `PartialOp.evalAt`. -/
theorem dom_evalAt_iff (p : PartialOp D) (n : ℕ) (x : Fin n → D) :
    (p.evalAt n x).Dom ↔ ∃ h : p.arity = n, (p.op (fun i ↦ x (Fin.cast h i))).Dom := by
  simp only [Part.dom_iff_mem, mem_evalAt_iff]
  exact ⟨fun ⟨y, h, hy⟩ ↦ ⟨h, y, hy⟩, fun ⟨h, y, hy⟩ ↦ ⟨y, h, hy⟩⟩

/-- Generalized composition of a partial operation `f` with an `f.arity`-indexed family `g` of
partial operations via `finSigmaFinEquiv`. -/
@[expose]
def comp (f : PartialOp D) (g : Fin f.arity → PartialOp D) : PartialOp D where
  arity := ∑ i : Fin f.arity, (g i).arity
  arity_pos :=
    let hi : (0 : ℕ) < f.arity := f.arity_pos
    le_trans (g ⟨0, hi⟩).arity_pos <|
      Finset.single_le_sum (f := fun i : Fin f.arity ↦ (g i).arity)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hi⟩ : Fin f.arity))
  op x :=
    ⟨∃ h : ∀ i : Fin f.arity, (fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)) ∈ (g i).op.Dom,
      (fun i ↦ ((g i).op fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)).get (h i)) ∈ f.op.Dom,
      fun h ↦ (f.op fun i ↦ ((g i).op fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)).get
        (h.fst i)).get h.snd⟩

@[simp]
theorem comp_arity (f : PartialOp D) (g : Fin f.arity → PartialOp D) :
    (f.comp g).arity = ∑ i : Fin f.arity, (g i).arity :=
  rfl

/-- Output membership characterization for `PartialOp.comp`. -/
theorem mem_comp_iff (f : PartialOp D) (g : Fin f.arity → PartialOp D)
    (x : Fin (f.comp g).arity → D) (y : D) :
    y ∈ (f.comp g).op x ↔
      ∃ u : Fin f.arity → D,
        (∀ i, u i ∈ (g i).op (fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩))) ∧ y ∈ f.op u := by
  refine ⟨fun ⟨⟨hdom, hfdom⟩, hval⟩ ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ ((g i).op _).get (hdom i), fun i ↦ Part.get_mem (hdom i), ?_⟩
    exact hval ▸ Part.get_mem hfdom
  · have hdom : ∀ i, (fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)) ∈ (g i).op.Dom :=
      fun i ↦ Part.dom_iff_mem.mpr ⟨u i, hu i⟩
    have heq : (fun i ↦ ((g i).op fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)).get (hdom i)) = u :=
      funext fun i ↦ Part.mem_unique (Part.get_mem (hdom i)) (hu i)
    have hfdom : (fun i ↦ ((g i).op fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩)).get (hdom i)) ∈
        f.op.Dom := heq ▸ Part.dom_iff_mem.mpr ⟨y, hfu⟩
    exact ⟨⟨hdom, hfdom⟩, Part.mem_unique (heq ▸ Part.get_mem hfdom) hfu⟩

/-- Domain characterization for `PartialOp.comp`. -/
theorem dom_comp_iff (f : PartialOp D) (g : Fin f.arity → PartialOp D)
    (x : Fin (f.comp g).arity → D) :
    x ∈ (f.comp g).op.Dom ↔
      ∃ u : Fin f.arity → D,
        (∀ i, u i ∈ (g i).op (fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩))) ∧ u ∈ f.op.Dom := by
  rw [PFun.mem_dom]
  simp only [mem_comp_iff, PFun.mem_dom]
  exact ⟨fun ⟨y, u, hu, hfy⟩ ↦ ⟨u, hu, y, hfy⟩, fun ⟨u, hu, y, hfy⟩ ↦ ⟨y, u, hu, hfy⟩⟩

/-- `p` is a *restriction* of `q` if every input-output pair `(x, y)` of `p` witnesses an arity
equality `p.arity = q.arity` and belongs to the graph of `q`. When `p.op.Dom = ∅`, this holds
vacuously regardless of `q.arity`. -/
def IsRestriction (p q : PartialOp D) : Prop :=
  ∀ (x : Fin p.arity → D) (y : D), y ∈ p.op x →
    ∃ h : p.arity = q.arity, y ∈ q.op (fun i ↦ x (Fin.cast h.symm i))

/-- Definitional unfolding of `PartialOp.IsRestriction`. -/
theorem isRestriction_def (p q : PartialOp D) :
    p.IsRestriction q ↔
      ∀ (x : Fin p.arity → D) (y : D), y ∈ p.op x →
        ∃ h : p.arity = q.arity, y ∈ q.op (fun i ↦ x (Fin.cast h.symm i)) := by
  rfl

@[simp]
theorem isRestriction_refl (p : PartialOp D) : p.IsRestriction p := by
  rw [isRestriction_def]
  exact fun _ _ hy ↦ ⟨rfl, hy⟩

/-- Transitivity of `PartialOp.IsRestriction`. -/
theorem IsRestriction.trans {p q r : PartialOp D}
    (hpq : p.IsRestriction q) (hqr : q.IsRestriction r) : p.IsRestriction r := by
  rw [isRestriction_def] at hpq hqr ⊢
  intro x y hy
  obtain ⟨h₁, hq⟩ := hpq x y hy
  obtain ⟨h₂, hr⟩ := hqr _ y hq
  exact ⟨h₁.trans h₂, hr⟩

/-- Any partial operation with empty domain is a restriction of every partial operation. -/
theorem isRestriction_of_dom_empty {p q : PartialOp D} (hp : p.op.Dom = ∅) :
    p.IsRestriction q := by
  rw [isRestriction_def]
  intro x y hy
  have hx : x ∈ p.op.Dom := (PFun.mem_dom p.op x).mpr ⟨y, hy⟩
  rw [hp] at hx
  exact False.elim hx

/-- For partial operations of equal arity, `IsRestriction` coincides with `PFun.IsSubfunction`. -/
theorem isRestriction_iff_isSubfunction {p q : PartialOp D} (h : p.arity = q.arity) :
    p.IsRestriction q ↔
      PFun.IsSubfunction (fun x : Fin q.arity → D ↦ p.op (fun i ↦ x (Fin.cast h i))) q.op := by
  rw [isRestriction_def]
  rw [PFun.isSubfunction_def (f := fun x : Fin q.arity → D ↦ p.op (fun i ↦ x (Fin.cast h i)))
    (g := q.op)]
  refine ⟨fun hpq x y hy ↦ ?_, fun hsub x y hy ↦ ⟨h, ?_⟩⟩
  · obtain ⟨h', hq⟩ := hpq _ y hy
    simpa using hq
  · exact hsub (fun j ↦ x (Fin.cast h.symm j)) y (by simpa using hy)

/-- On operations constructed with a shared explicit arity `n`, `IsRestriction` reduces directly
to `PFun.IsSubfunction`. -/
theorem isRestriction_mk_iff_isSubfunction {n : ℕ} (hn : 1 ≤ n)
    (f g : (Fin n → D) →. D) :
    (⟨n, hn, f⟩ : PartialOp D).IsRestriction ⟨n, hn, g⟩ ↔ PFun.IsSubfunction f g := by
  simpa using isRestriction_iff_isSubfunction (p := ⟨n, hn, f⟩) (q := ⟨n, hn, g⟩) rfl

/-- Embed a total unary function `D → D` as a `1`-ary partial operation. -/
@[expose]
def ofUnary (f : D → D) : PartialOp D where
  arity := 1
  arity_pos := le_rfl
  op x := PFun.lift f (x 0)

@[simp]
theorem ofUnary_arity (f : D → D) : (ofUnary f).arity = 1 :=
  rfl

@[simp]
theorem mem_ofUnary_op (f : D → D) (x : Fin 1 → D) (y : D) :
    y ∈ (ofUnary f).op x ↔ f (x 0) = y := by
  simp [ofUnary, PFun.coe_val, eq_comm]

@[simp]
theorem ofUnary_dom (f : D → D) : (ofUnary f).op.Dom = Set.univ :=
  rfl

/-- Embed a unary partial function `D →. D` as a `1`-ary partial operation. -/
@[expose]
def ofPartialUnary (f : D →. D) : PartialOp D where
  arity := 1
  arity_pos := le_rfl
  op x := f (x 0)

@[simp]
theorem ofPartialUnary_arity (f : D →. D) : (ofPartialUnary f).arity = 1 :=
  rfl

@[simp]
theorem mem_ofPartialUnary_op (f : D →. D) (x : Fin 1 → D) (y : D) :
    y ∈ (ofPartialUnary f).op x ↔ y ∈ f (x 0) :=
  Iff.rfl

/-- `ofUnary f` agrees with `ofPartialUnary (PFun.lift f)`. -/
theorem ofPartialUnary_lift (f : D → D) : ofPartialUnary (PFun.lift f) = ofUnary f :=
  rfl

end PartialOp

private lemma partialOp_eq_of_arity_eq {D : Type*} {p q : PartialOp D} (ha : p.arity = q.arity)
    (hop : ∀ (x : Fin q.arity → D) (y : D),
      y ∈ p.op (fun i ↦ x (Fin.cast ha i)) ↔ y ∈ q.op x) : p = q := by
  cases p; cases q
  dsimp only at ha hop
  subst ha
  congr 1
  exact PFun.ext fun x y ↦ hop x y

/-- Embedding `TotalOp.toPartialOp` intertwines `TotalOp.comp` and `PartialOp.comp`. -/
theorem TotalOp.toPartialOp_comp {D : Type*} (f : TotalOp D) (g : Fin f.arity → TotalOp D) :
    (f.comp g).toPartialOp = f.toPartialOp.comp fun i ↦ (g i).toPartialOp := by
  refine partialOp_eq_of_arity_eq rfl fun x y ↦ ?_
  rw [PartialOp.mem_comp_iff]
  let x' : Fin (∑ i : Fin f.arity, (g i).arity) → D := x
  change y ∈ (f.comp g).toPartialOp.op x' ↔ _
  rw [TotalOp.mem_toPartialOp_op (f.comp g) x' y, TotalOp.comp_op_apply]
  refine ⟨fun hxy ↦ ⟨fun i ↦ (g i).op fun j ↦ x (finSigmaFinEquiv ⟨i, j⟩),
      fun _ ↦ (TotalOp.mem_toPartialOp_op _ _ _).mpr rfl,
      (TotalOp.mem_toPartialOp_op f _ _).mpr hxy⟩, fun ⟨u, hu, hfu⟩ ↦ ?_⟩
  have hu' : (fun i ↦ (g i).op fun j ↦ x' (finSigmaFinEquiv ⟨i, j⟩)) = u :=
    funext fun i ↦ (TotalOp.mem_toPartialOp_op (g i) _ _).mp (hu i)
  exact hu' ▸ (TotalOp.mem_toPartialOp_op f u y).mp hfu

section PartialOperatorGenSemigroups

variable {D : Type*}

/-- A *partial-operator generalized semigroup* on `D` is a set of positive-arity partial
operations closed under generalized composition up to restriction: whenever `f ∈ carrier` and
`g i ∈ carrier` for all `i`, there exists `h ∈ carrier` such that `f.comp g` is a restriction
of `h`. -/
structure PartialOperatorGenSemigroup (D : Type*) where
  /-- The underlying set of positive-arity partial operations. -/
  carrier : Set (PartialOp D)
  /-- Weak closure under generalized composition up to `PartialOp.IsRestriction`. -/
  comp_mem' : ∀ {f : PartialOp D} {g : Fin f.arity → PartialOp D},
    f ∈ carrier → (∀ i, g i ∈ carrier) → ∃ h ∈ carrier, (f.comp g).IsRestriction h

namespace PartialOperatorGenSemigroup

/-- `PartialOperatorGenSemigroup D` is a `SetLike` structure over `PartialOp D`. -/
instance instSetLike : SetLike (PartialOperatorGenSemigroup D) (PartialOp D) where
  coe := PartialOperatorGenSemigroup.carrier
  coe_injective p q h := by cases p; cases q; congr

@[simp]
theorem mem_carrier {T : PartialOperatorGenSemigroup D} {p : PartialOp D} :
    p ∈ T.carrier ↔ p ∈ T :=
  Iff.rfl

/-- Two partial-operator generalized semigroups are equal if they have the same elements. -/
@[ext]
theorem ext {T₁ T₂ : PartialOperatorGenSemigroup D} (h : ∀ p, p ∈ T₁ ↔ p ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- Weak composition closure of a `PartialOperatorGenSemigroup`. -/
theorem comp_mem {T : PartialOperatorGenSemigroup D} {f : PartialOp D}
    {g : Fin f.arity → PartialOp D} (hf : f ∈ T) (hg : ∀ i, g i ∈ T) :
    ∃ h ∈ T, (f.comp g).IsRestriction h :=
  T.comp_mem' hf hg

end PartialOperatorGenSemigroup

/-- Lift an `OperatorGenSemigroup D` to a `PartialOperatorGenSemigroup D` via
`TotalOp.toPartialOp`. -/
def OperatorGenSemigroup.toPartial (T : OperatorGenSemigroup D) :
    PartialOperatorGenSemigroup D where
  carrier := {p | ∃ f ∈ T, f.toPartialOp = p}
  comp_mem' := by
    rintro f g ⟨f₀, hf₀, rfl⟩ hg
    dsimp only [TotalOp.toPartialOp] at g hg
    choose g₀ hg₀ hg_eq using hg
    have hg_fun : (fun i ↦ (g₀ i).toPartialOp) = g := funext hg_eq
    refine ⟨(f₀.comp g₀).toPartialOp, ⟨f₀.comp g₀, T.comp_mem hf₀ hg₀, rfl⟩, ?_⟩
    rw [TotalOp.toPartialOp_comp f₀ g₀]
    change (PartialOp.comp ⟨f₀.arity, f₀.arity_pos, PFun.lift f₀.op⟩ g).IsRestriction
      (f₀.toPartialOp.comp fun i ↦ (g₀ i).toPartialOp)
    rw [← hg_fun]
    exact PartialOp.isRestriction_refl _

@[simp]
theorem OperatorGenSemigroup.mem_toPartial_iff (T : OperatorGenSemigroup D) (p : PartialOp D) :
    p ∈ T.toPartial ↔ ∃ f ∈ T, f.toPartialOp = p := by
  rfl

/-- A lifted total operation `f.toPartialOp` belongs to `T.toPartial` iff `f ∈ T`. -/
theorem OperatorGenSemigroup.mem_toPartial_toPartialOp (T : OperatorGenSemigroup D)
    (f : TotalOp D) : f.toPartialOp ∈ T.toPartial ↔ f ∈ T := by
  refine ⟨fun ⟨f₀, hf₀, h⟩ ↦ ?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
  rwa [← TotalOp.toPartialOp_injective h]

namespace PartialOperatorGenSemigroup

/-- Inductive closure of a set `G : Set (PartialOp D)` under exact generalized composition
`PartialOp.comp`. -/
inductive CompClosedMem (G : Set (PartialOp D)) : PartialOp D → Prop
  | basic {p : PartialOp D} (hp : p ∈ G) : CompClosedMem G p
  | comp {f : PartialOp D} {g : Fin f.arity → PartialOp D} :
      CompClosedMem G f → (∀ i, CompClosedMem G (g i)) → CompClosedMem G (f.comp g)

/-- The exact-composition closure of `G : Set (PartialOp D)` as a
`PartialOperatorGenSemigroup D`. -/
def compClosure (G : Set (PartialOp D)) : PartialOperatorGenSemigroup D where
  carrier := {p | CompClosedMem G p}
  comp_mem' hf hg := ⟨_, CompClosedMem.comp hf hg, PartialOp.isRestriction_refl _⟩

@[simp]
theorem mem_compClosure_iff (G : Set (PartialOp D)) (p : PartialOp D) :
    p ∈ compClosure G ↔ CompClosedMem G p := by
  rfl

/-- Every generator in `G` belongs to `compClosure G`. -/
theorem subset_compClosure (G : Set (PartialOp D)) :
    G ⊆ (compClosure G : Set (PartialOp D)) :=
  fun _ hp ↦ CompClosedMem.basic hp

/-- `compClosure G` is contained in every `PartialOperatorGenSemigroup` containing `G` that is
closed under exact composition `PartialOp.comp`. -/
theorem compClosure_minimal {G : Set (PartialOp D)} {T : PartialOperatorGenSemigroup D}
    (hGT : G ⊆ (T : Set (PartialOp D)))
    (hclosed : ∀ {f : PartialOp D} {g : Fin f.arity → PartialOp D},
      f ∈ T → (∀ i, g i ∈ T) → f.comp g ∈ T) :
    (compClosure G : Set (PartialOp D)) ⊆ (T : Set (PartialOp D)) := by
  intro p hp
  induction hp with
  | basic h => exact hGT h
  | comp _ _ ihf ihg => exact hclosed ihf ihg

/-- The intersection of all `PartialOperatorGenSemigroup` carriers containing `G`. Unlike exact
composition semigroups, this intersection need not itself form a `PartialOperatorGenSemigroup`.
-/
def sInterClosureCarrier (G : Set (PartialOp D)) : Set (PartialOp D) :=
  ⋂₀ {C : Set (PartialOp D) | (∃ T : PartialOperatorGenSemigroup D, T.carrier = C) ∧ G ⊆ C}

/-- Definitional unfolding of `sInterClosureCarrier`. -/
theorem sInterClosureCarrier_def (G : Set (PartialOp D)) :
    sInterClosureCarrier G =
      ⋂₀ {C : Set (PartialOp D) |
        (∃ T : PartialOperatorGenSemigroup D, T.carrier = C) ∧ G ⊆ C} := by
  rfl

/-- `G` is contained in `sInterClosureCarrier G`. -/
theorem subset_sInterClosureCarrier (G : Set (PartialOp D)) :
    G ⊆ sInterClosureCarrier G :=
  fun _ hx _ hC ↦ hC.2 hx

/-! ### Intersection Counterexample on `Fin 4` -/

private def mkUnary4 (op : Fin 4 → Part (Fin 4)) : PartialOp (Fin 4) where
  arity := 1
  arity_pos := le_rfl
  op x := op (x 0)

private def cexOpF (x : Fin 4) : Part (Fin 4) :=
  if x = 1 then Part.some 2 else Part.none

private def cexOpG (x : Fin 4) : Part (Fin 4) :=
  if x = 0 then Part.some 1 else Part.none

private def cexOpH1 (x : Fin 4) : Part (Fin 4) :=
  if x = 0 ∨ x = 3 then Part.some 2 else Part.none

private def cexOpH2 (x : Fin 4) : Part (Fin 4) :=
  if x = 0 then Part.some 2 else if x = 3 then Part.some 3 else Part.none

private lemma mem_cexOpF {x u : Fin 4} : u ∈ cexOpF x ↔ x = 1 ∧ u = 2 := by
  fin_cases x <;> simp [cexOpF]

private lemma mem_cexOpG {x u : Fin 4} : u ∈ cexOpG x ↔ x = 0 ∧ u = 1 := by
  fin_cases x <;> simp [cexOpG]

private lemma mem_cexOpH1 {x u : Fin 4} : u ∈ cexOpH1 x ↔ (x = 0 ∨ x = 3) ∧ u = 2 := by
  fin_cases x <;> simp [cexOpH1]

private lemma mem_cexOpH2 {x u : Fin 4} :
    u ∈ cexOpH2 x ↔ (x = 0 ∧ u = 2) ∨ (x = 3 ∧ u = 3) := by
  fin_cases x <;> simp [cexOpH2]

private lemma mkUnary4_comp_isRestriction {op₁ op₂ op₃ : Fin 4 → Part (Fin 4)}
    (h : ∀ x u y : Fin 4, u ∈ op₂ x → y ∈ op₁ u → y ∈ op₃ x)
    {g : Fin (mkUnary4 op₁).arity → PartialOp (Fin 4)}
    (hg : g ⟨0, (mkUnary4 op₁).arity_pos⟩ = mkUnary4 op₂) :
    ((mkUnary4 op₁).comp g).IsRestriction (mkUnary4 op₃) := by
  have harity : ((mkUnary4 op₁).comp g).arity = (mkUnary4 op₃).arity := by
    rw [PartialOp.comp_arity]
    change (∑ i : Fin 1, (g i).arity) = 1
    rw [Fin.sum_univ_one]
    exact congrArg PartialOp.arity hg
  intro x y hy
  obtain ⟨u, hu, hfy⟩ := (PartialOp.mem_comp_iff (mkUnary4 op₁) g x y).mp hy
  have hu0 := hu ⟨0, (mkUnary4 op₁).arity_pos⟩
  have heq : (fun j : Fin (g ⟨0, (mkUnary4 op₁).arity_pos⟩).arity ↦
      x (finSigmaFinEquiv ⟨⟨0, (mkUnary4 op₁).arity_pos⟩, j⟩)) =
      fun _ ↦ x (Fin.cast harity.symm ⟨0, (mkUnary4 op₃).arity_pos⟩) := by
    funext j
    congr 1
    ext
    have hj : (j : ℕ) = 0 := by
      have hlt := j.isLt
      have hga : (g ⟨0, (mkUnary4 op₁).arity_pos⟩).arity = 1 := by rw [hg]; rfl
      omega
    simp [finSigmaFinEquiv_apply, hj]
    rfl
  rw [heq] at hu0
  change u ⟨0, _⟩ ∈ (g ⟨0, _⟩).op _ at hu0
  rw [hg] at hu0
  exact ⟨harity, h _ _ y hu0 hfy⟩

private def cexSemigroup (opH : Fin 4 → Part (Fin 4))
    (hFG : ∀ x u y : Fin 4, u ∈ cexOpG x → y ∈ cexOpF u → y ∈ opH x)
    (hFH : ∀ x u y : Fin 4, u ∈ opH x → y ∈ cexOpF u → False)
    (hGH : ∀ x u y : Fin 4, u ∈ opH x → y ∈ cexOpG u → False)
    (hHF : ∀ x u y : Fin 4, u ∈ cexOpF x → y ∈ opH u → False)
    (hHG : ∀ x u y : Fin 4, u ∈ cexOpG x → y ∈ opH u → False)
    (hHH : ∀ x u y : Fin 4, u ∈ opH x → y ∈ opH u → y ∈ opH x) :
    PartialOperatorGenSemigroup (Fin 4) where
  carrier := {mkUnary4 cexOpF, mkUnary4 cexOpG, mkUnary4 opH}
  comp_mem' := by
    intro f g hf hg
    have hg' := hg ⟨0, f.arity_pos⟩
    rcases hf with rfl | rfl | rfl <;> rcases hg' with hg0 | hg0 | hg0
    · refine ⟨mkUnary4 cexOpF, Or.inl rfl, mkUnary4_comp_isRestriction (fun x u y hu hy ↦ ?_) hg0⟩
      rw [mem_cexOpF] at hu hy; omega
    · exact ⟨mkUnary4 opH, Or.inr (Or.inr rfl), mkUnary4_comp_isRestriction hFG hg0⟩
    · exact ⟨mkUnary4 cexOpF, Or.inl rfl,
        mkUnary4_comp_isRestriction (fun x u y hu hy ↦ False.elim (hFH x u y hu hy)) hg0⟩
    · refine ⟨mkUnary4 cexOpF, Or.inl rfl, mkUnary4_comp_isRestriction (fun x u y hu hy ↦ ?_) hg0⟩
      rw [mem_cexOpF] at hu; rw [mem_cexOpG] at hy; omega
    · refine ⟨mkUnary4 cexOpF, Or.inl rfl, mkUnary4_comp_isRestriction (fun x u y hu hy ↦ ?_) hg0⟩
      rw [mem_cexOpG] at hu hy; omega
    · exact ⟨mkUnary4 cexOpF, Or.inl rfl,
        mkUnary4_comp_isRestriction (fun x u y hu hy ↦ False.elim (hGH x u y hu hy)) hg0⟩
    · exact ⟨mkUnary4 cexOpF, Or.inl rfl,
        mkUnary4_comp_isRestriction (fun x u y hu hy ↦ False.elim (hHF x u y hu hy)) hg0⟩
    · exact ⟨mkUnary4 cexOpF, Or.inl rfl,
        mkUnary4_comp_isRestriction (fun x u y hu hy ↦ False.elim (hHG x u y hu hy)) hg0⟩
    · exact ⟨mkUnary4 opH, Or.inr (Or.inr rfl), mkUnary4_comp_isRestriction hHH hg0⟩

private def cexT1 : PartialOperatorGenSemigroup (Fin 4) :=
  cexSemigroup cexOpH1
    (fun x u y hu hy ↦ by
      rw [mem_cexOpG] at hu; rw [mem_cexOpF] at hy; rw [mem_cexOpH1]; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpH1] at hu; rw [mem_cexOpF] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpH1] at hu; rw [mem_cexOpG] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpF] at hu; rw [mem_cexOpH1] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpG] at hu; rw [mem_cexOpH1] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpH1] at hu hy; omega)

private def cexT2 : PartialOperatorGenSemigroup (Fin 4) :=
  cexSemigroup cexOpH2
    (fun x u y hu hy ↦ by
      rw [mem_cexOpG] at hu; rw [mem_cexOpF] at hy; rw [mem_cexOpH2]; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpH2] at hu; rw [mem_cexOpF] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpH2] at hu; rw [mem_cexOpG] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpF] at hu; rw [mem_cexOpH2] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpG] at hu; rw [mem_cexOpH2] at hy; omega)
    (fun x u y hu hy ↦ by rw [mem_cexOpH2] at hu hy ⊢; omega)

/-- On `Fin 4`, there exist two partial-operator generalized semigroups whose intersection fails
closure under composition up to restriction. -/
theorem exists_inter_not_partialOperatorGenSemigroup :
    ∃ T₁ T₂ : PartialOperatorGenSemigroup (Fin 4),
      ∃ f ∈ (T₁ : Set (PartialOp (Fin 4))) ∩ T₂,
        ∃ g : Fin f.arity → PartialOp (Fin 4),
          (∀ i, g i ∈ (T₁ : Set (PartialOp (Fin 4))) ∩ T₂) ∧
          ¬ ∃ h ∈ (T₁ : Set (PartialOp (Fin 4))) ∩ T₂, (f.comp g).IsRestriction h := by
  refine ⟨cexT1, cexT2, mkUnary4 cexOpF, ⟨Or.inl rfl, Or.inl rfl⟩, fun _ ↦ mkUnary4 cexOpG,
    fun _ ↦ ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩, ?_⟩
  rintro ⟨h, ⟨hh1, hh2⟩, hrest⟩
  have hcomp_mem : (2 : Fin 4) ∈ ((mkUnary4 cexOpF).comp fun _ ↦ mkUnary4 cexOpG).op (fun _ ↦ 0) :=
    (PartialOp.mem_comp_iff (mkUnary4 cexOpF) _ _ _).mpr ⟨fun _ ↦ 1,
      fun _ ↦ by simp [mkUnary4, cexOpG], by simp [mkUnary4, cexOpF]⟩
  obtain ⟨_, hyh⟩ := hrest _ _ hcomp_mem
  have hh_fg : h = mkUnary4 cexOpF ∨ h = mkUnary4 cexOpG := by
    rcases hh1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hh2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · have h3 : (2 : Fin 4) ∈ (mkUnary4 cexOpH1).op (fun _ ↦ 3) := by simp [mkUnary4, cexOpH1]
        rw [h2] at h3
        simp [mkUnary4, cexOpH2] at h3
  rcases hh_fg with rfl | rfl
  · simp [mkUnary4, cexOpF] at hyh
  · simp [mkUnary4, cexOpG] at hyh

/-- On `Fin 4`, there exists a set `G` whose `sInterClosureCarrier G` is not the carrier of any
`PartialOperatorGenSemigroup`. -/
theorem exists_sInterClosureCarrier_not_closed :
    ∃ G : Set (PartialOp (Fin 4)),
      ¬ ∃ T : PartialOperatorGenSemigroup (Fin 4),
        (T : Set (PartialOp (Fin 4))) = sInterClosureCarrier G := by
  obtain ⟨T₁, T₂, f, hf, g, hg, hfail⟩ := exists_inter_not_partialOperatorGenSemigroup
  refine ⟨(T₁ : Set (PartialOp (Fin 4))) ∩ T₂, ?_⟩
  rintro ⟨T, hT⟩
  have hsub1 : sInterClosureCarrier ((T₁ : Set (PartialOp (Fin 4))) ∩ T₂) ⊆ T₁ :=
    Set.sInter_subset_of_mem ⟨⟨T₁, rfl⟩, Set.inter_subset_left⟩
  have hsub2 : sInterClosureCarrier ((T₁ : Set (PartialOp (Fin 4))) ∩ T₂) ⊆ T₂ :=
    Set.sInter_subset_of_mem ⟨⟨T₂, rfl⟩, Set.inter_subset_right⟩
  have heq : (T : Set (PartialOp (Fin 4))) = (T₁ : Set (PartialOp (Fin 4))) ∩ T₂ :=
    Set.Subset.antisymm (hT ▸ Set.subset_inter hsub1 hsub2) (hT ▸ subset_sInterClosureCarrier _)
  obtain ⟨h, hhT, hrest⟩ := T.comp_mem (heq ▸ hf) (fun i ↦ heq ▸ hg i)
  exact hfail ⟨h, heq ▸ hhT, hrest⟩

end PartialOperatorGenSemigroup

end PartialOperatorGenSemigroups

namespace PartialOperatorGenSemigroup

section Spaces

variable {D : Type*}

/-- The *`T`-span* of `U : Set D` under a partial-operator generalized semigroup `T` is the set
of all outputs obtained by applying operations in `T` to tuples with entries in `U`. -/
def tSpan (T : PartialOperatorGenSemigroup D) (U : Set D) : Set D :=
  {a : D | ∃ f ∈ T, ∃ u : Fin f.arity → D, (∀ i, u i ∈ U) ∧ a ∈ f.op u}

/-- Definitional unfolding of `PartialOperatorGenSemigroup.tSpan`. -/
theorem tSpan_def (T : PartialOperatorGenSemigroup D) (U : Set D) :
    T.tSpan U = {a : D | ∃ f ∈ T, ∃ u : Fin f.arity → D, (∀ i, u i ∈ U) ∧ a ∈ f.op u} := by
  rfl

@[simp, grind =]
theorem mem_tSpan_iff (T : PartialOperatorGenSemigroup D) (U : Set D) (a : D) :
    a ∈ T.tSpan U ↔ ∃ f ∈ T, ∃ u : Fin f.arity → D, (∀ i, u i ∈ U) ∧ a ∈ f.op u := by
  rfl

/-- Monotonicity of `T.tSpan` in the generating subset `U`. -/
theorem tSpan_mono (T : PartialOperatorGenSemigroup D) {U₁ U₂ : Set D} (h : U₁ ⊆ U₂) :
    T.tSpan U₁ ⊆ T.tSpan U₂ := fun _ ha ↦
  let ⟨f, hf, u, hu, hy⟩ := (mem_tSpan_iff T U₁ _).mp ha
  (mem_tSpan_iff T U₂ _).mpr ⟨f, hf, u, fun i ↦ h (hu i), hy⟩

@[simp]
theorem tSpan_empty_set (T : PartialOperatorGenSemigroup D) : T.tSpan ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  obtain ⟨f, _, u, hu, _⟩ := (mem_tSpan_iff T ∅ a).mp ha
  exact hu ⟨0, f.arity_pos⟩

/-- If `T` has empty carrier, then `T.tSpan U` is empty for every `U`. -/
theorem tSpan_empty_carrier (T : PartialOperatorGenSemigroup D)
    (hT : (T : Set (PartialOp D)) = ∅) (U : Set D) : T.tSpan U = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  obtain ⟨f, hf, _⟩ := (mem_tSpan_iff T U a).mp ha
  have hf' : f ∈ (T : Set (PartialOp D)) := hf
  rw [hT] at hf'
  exact hf'

/-- A subset `S : Set D` is a *`T`-space* if `S = T.tSpan U` for some `U : Set D`. -/
def IsTSpace (T : PartialOperatorGenSemigroup D) (S : Set D) : Prop :=
  ∃ U : Set D, T.tSpan U = S

/-- Definitional unfolding of `PartialOperatorGenSemigroup.IsTSpace`. -/
theorem isTSpace_def (T : PartialOperatorGenSemigroup D) (S : Set D) :
    T.IsTSpace S ↔ ∃ U : Set D, T.tSpan U = S := by
  rfl

/-- Every `T`-span `T.tSpan U` is a `T`-space. -/
theorem isTSpace_tSpan (T : PartialOperatorGenSemigroup D) (U : Set D) :
    T.IsTSpace (T.tSpan U) :=
  ⟨U, rfl⟩

/-- The empty set is always a `T`-space. -/
theorem isTSpace_empty (T : PartialOperatorGenSemigroup D) : T.IsTSpace ∅ :=
  ⟨∅, tSpan_empty_set T⟩

/-- Every `T`-space `S` is closed under applying all partial operations in `T`. -/
theorem IsTSpace.apply_mem {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {f : PartialOp D} (hf : f ∈ T) {u : Fin f.arity → D} (hu : ∀ i, u i ∈ S)
    {y : D} (hy : y ∈ f.op u) : y ∈ S := by
  obtain ⟨U, rfl⟩ := hS
  have hmem : ∀ i : Fin f.arity, ∃ g ∈ T, ∃ v : Fin g.arity → D, (∀ j, v j ∈ U) ∧ u i ∈ g.op v :=
    fun i ↦ (mem_tSpan_iff T U (u i)).mp (hu i)
  choose g hg v hv huv using hmem
  let w : Fin (∑ i : Fin f.arity, (g i).arity) → D := fun k ↦
    let p := finSigmaFinEquiv.symm k; v p.1 p.2
  have hcomp_mem : y ∈ (f.comp g).op w :=
    (PartialOp.mem_comp_iff f g w y).mpr ⟨u, fun i ↦ by
      have hvi : (fun j ↦ w (finSigmaFinEquiv ⟨i, j⟩)) = v i :=
        funext fun j ↦ by dsimp only [w]; rw [Equiv.symm_apply_apply]
      exact hvi ▸ huv i, hy⟩
  obtain ⟨h, hhT, hrest⟩ := T.comp_mem hf hg
  obtain ⟨harity, hyh⟩ := hrest w y hcomp_mem
  exact (mem_tSpan_iff T U y).mpr ⟨h, hhT, fun k ↦ w (Fin.cast harity.symm k),
    fun _ ↦ hv _ _, hyh⟩

/-- A `T`-space `S` contains `T.tSpan S`. -/
theorem IsTSpace.tSpan_subset_self {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) : T.tSpan S ⊆ S := fun _ ha ↦
  let ⟨_, hf, _, hu, hy⟩ := (mem_tSpan_iff T S _).mp ha
  hS.apply_mem hf hu hy

/-- If `U ⊆ S` and `S` is a `T`-space, then `T.tSpan U ⊆ S`. -/
theorem IsTSpace.tSpan_subspace {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {U : Set D} (hUS : U ⊆ S) : T.tSpan U ⊆ S :=
  (T.tSpan_mono hUS).trans hS.tSpan_subset_self

/-- A subset `S : Set D` is a *quasi-`T`-space* if `T.tSpan S ⊆ S`. -/
def IsQuasiTSpace (T : PartialOperatorGenSemigroup D) (S : Set D) : Prop :=
  T.tSpan S ⊆ S

/-- Definitional unfolding of `PartialOperatorGenSemigroup.IsQuasiTSpace`. -/
theorem isQuasiTSpace_def (T : PartialOperatorGenSemigroup D) (S : Set D) :
    T.IsQuasiTSpace S ↔ T.tSpan S ⊆ S := by
  rfl

/-- Elementwise closure characterization of `IsQuasiTSpace`. -/
@[simp, grind =]
theorem isQuasiTSpace_iff (T : PartialOperatorGenSemigroup D) (S : Set D) :
    T.IsQuasiTSpace S ↔
      ∀ f ∈ T, ∀ u : Fin f.arity → D, (∀ i, u i ∈ S) → ∀ y, y ∈ f.op u → y ∈ S := by
  rw [isQuasiTSpace_def, Set.subset_def]
  simp only [mem_tSpan_iff]
  exact ⟨fun h f hf u hu y hy ↦ h y ⟨f, hf, u, hu, hy⟩,
    fun h y ⟨f, hf, u, hu, hy⟩ ↦ h f hf u hu y hy⟩

/-- Every `T`-space is a quasi-`T`-space. -/
theorem IsTSpace.isQuasiTSpace {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) : T.IsQuasiTSpace S :=
  hS.tSpan_subset_self

/-- A quasi-`T`-space `S` satisfying `S ⊆ T.tSpan S` is a `T`-space. -/
theorem IsQuasiTSpace.isTSpace_of_subset_tSpan {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsQuasiTSpace S) (hsub : S ⊆ T.tSpan S) : T.IsTSpace S :=
  ⟨S, Set.Subset.antisymm hS hsub⟩

/-- If `T` contains the unary identity operation `PartialOp.ofUnary id`, then every
quasi-`T`-space is a `T`-space. -/
theorem IsQuasiTSpace.isTSpace_of_id_mem {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsQuasiTSpace S) (hid : PartialOp.ofUnary id ∈ T) : T.IsTSpace S :=
  hS.isTSpace_of_subset_tSpan fun a ha ↦
    (mem_tSpan_iff T S a).mpr ⟨PartialOp.ofUnary id, hid, fun _ ↦ a, fun _ ↦ ha, by simp⟩

/-- Arbitrary indexed intersections of quasi-`T`-spaces are quasi-`T`-spaces. -/
theorem isQuasiTSpace_iInter {T : PartialOperatorGenSemigroup D} {ι : Sort*}
    (S : ι → Set D) (hS : ∀ i, T.IsQuasiTSpace (S i)) : T.IsQuasiTSpace (⋂ i, S i) := by
  rw [isQuasiTSpace_iff]
  intro f hf u hu y hy
  exact Set.mem_iInter.mpr fun i ↦
    (isQuasiTSpace_iff T (S i)).mp (hS i) f hf u (fun j ↦ Set.mem_iInter.mp (hu j) i) y hy

/-- Arbitrary set-indexed intersections of quasi-`T`-spaces are quasi-`T`-spaces. -/
theorem isQuasiTSpace_sInter {T : PartialOperatorGenSemigroup D} (ℱ : Set (Set D))
    (hℱ : ∀ S ∈ ℱ, T.IsQuasiTSpace S) : T.IsQuasiTSpace (⋂₀ ℱ) := by
  rw [isQuasiTSpace_iff]
  intro f hf u hu y hy
  exact Set.mem_sInter.mpr fun S hS ↦
    (isQuasiTSpace_iff T S).mp (hℱ S hS) f hf u (fun j ↦ Set.mem_sInter.mp (hu j) S hS) y hy

/-- The empty set is always a quasi-`T`-space. -/
theorem isQuasiTSpace_empty (T : PartialOperatorGenSemigroup D) : T.IsQuasiTSpace ∅ :=
  (isTSpace_empty T).isQuasiTSpace

/-- The universal set `Set.univ` is always a quasi-`T`-space. -/
theorem isQuasiTSpace_univ (T : PartialOperatorGenSemigroup D) : T.IsQuasiTSpace Set.univ :=
  (isQuasiTSpace_iff T Set.univ).mpr fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- The *quasi-`T`-span* of `X` inside `S`, defined as the intersection of all quasi-`T`-spaces
containing `X` and contained in `S`. When `S` is a quasi-`T`-space and `X ⊆ S`, this is the
smallest quasi-`T`-subspace of `S` containing `X`. -/
def qSpan (T : PartialOperatorGenSemigroup D) (S X : Set D) : Set D :=
  ⋂₀ {K : Set D | X ⊆ K ∧ T.IsQuasiTSpace K ∧ K ⊆ S}

/-- Definitional unfolding of `PartialOperatorGenSemigroup.qSpan`. -/
theorem qSpan_def (T : PartialOperatorGenSemigroup D) (S X : Set D) :
    T.qSpan S X = ⋂₀ {K : Set D | X ⊆ K ∧ T.IsQuasiTSpace K ∧ K ⊆ S} := by rfl

/-- Membership characterization for `PartialOperatorGenSemigroup.qSpan`. -/
theorem mem_qSpan_iff (T : PartialOperatorGenSemigroup D) (S X : Set D) (a : D) :
    a ∈ T.qSpan S X ↔ ∀ K : Set D, X ⊆ K → T.IsQuasiTSpace K → K ⊆ S → a ∈ K := by
  rw [qSpan_def, Set.mem_sInter]
  exact ⟨fun h K hXK hK hKS ↦ h K ⟨hXK, hK, hKS⟩, fun h K ⟨hXK, hK, hKS⟩ ↦ h K hXK hK hKS⟩

/-- `T.qSpan S X` is always a quasi-`T`-space. -/
theorem isQuasiTSpace_qSpan (T : PartialOperatorGenSemigroup D) (S X : Set D) :
    T.IsQuasiTSpace (T.qSpan S X) :=
  isQuasiTSpace_sInter _ fun _ hK ↦ hK.2.1

/-- `X` is contained in `T.qSpan S X`. -/
theorem subset_qSpan (T : PartialOperatorGenSemigroup D) (S X : Set D) :
    X ⊆ T.qSpan S X :=
  fun _ ha ↦ (mem_qSpan_iff T S X _).mpr fun _ hXK _ _ ↦ hXK ha

/-- Any subset of `X` is contained in `T.qSpan S X`. -/
theorem subset_qSpan_of_subset (T : PartialOperatorGenSemigroup D) {S X Y : Set D}
    (hYX : Y ⊆ X) : Y ⊆ T.qSpan S X :=
  hYX.trans (subset_qSpan T S X)

/-- Monotonicity of `qSpan` in the generating subset `X`. -/
theorem qSpan_mono (T : PartialOperatorGenSemigroup D) (S : Set D) {X₁ X₂ : Set D}
    (hX : X₁ ⊆ X₂) : T.qSpan S X₁ ⊆ T.qSpan S X₂ :=
  fun _ ha ↦ (mem_qSpan_iff T S X₂ _).mpr fun K hX₂K hK hKS ↦
    (mem_qSpan_iff T S X₁ _).mp ha K (hX.trans hX₂K) hK hKS

/-- When `S` is a quasi-`T`-space containing `X`, `T.qSpan S X` is contained in `S`. -/
theorem qSpan_subset_of_isQuasiTSpace (T : PartialOperatorGenSemigroup D) {S X : Set D}
    (hS : T.IsQuasiTSpace S) (hXS : X ⊆ S) : T.qSpan S X ⊆ S :=
  fun _ ha ↦ (mem_qSpan_iff T S X _).mp ha S hXS hS Set.Subset.rfl

/-- Minimality of `T.qSpan S X` among quasi-`T`-subspaces of `S` containing `X`. -/
theorem qSpan_minimal (T : PartialOperatorGenSemigroup D) {S X K : Set D}
    (hXK : X ⊆ K) (hK : T.IsQuasiTSpace K) (hKS : K ⊆ S) : T.qSpan S X ⊆ K :=
  fun _ ha ↦ (mem_qSpan_iff T S X _).mp ha K hXK hK hKS

end Spaces

section Morphisms

variable {D : Type*}

/-- A map `σ : S₁ → S₂` between subsets `S₁, S₂ : Set D` is a *`T`-morphism* if `S₁` and `S₂`
are `T`-spaces and `σ` preserves both domains of definition and outputs for every partial
operation in `T`. -/
def IsTMorphism (T : PartialOperatorGenSemigroup D) (S₁ S₂ : Set D) (σ : S₁ → S₂) : Prop :=
  T.IsTSpace S₁ ∧ T.IsTSpace S₂ ∧
    ∀ f ∈ T, ∀ a : Fin f.arity → S₁,
      ((f.op fun i ↦ (a i : D)).Dom ↔ (f.op fun i ↦ (σ (a i) : D)).Dom) ∧
      ∀ y, y ∈ f.op (fun i ↦ (a i : D)) → ∀ hy : y ∈ S₁,
        (σ ⟨y, hy⟩ : D) ∈ f.op (fun i ↦ (σ (a i) : D))

/-- Definitional unfolding of `PartialOperatorGenSemigroup.IsTMorphism`. -/
theorem isTMorphism_def (T : PartialOperatorGenSemigroup D) (S₁ S₂ : Set D) (σ : S₁ → S₂) :
    T.IsTMorphism S₁ S₂ σ ↔
      T.IsTSpace S₁ ∧ T.IsTSpace S₂ ∧
        ∀ f ∈ T, ∀ a : Fin f.arity → S₁,
          ((f.op fun i ↦ (a i : D)).Dom ↔ (f.op fun i ↦ (σ (a i) : D)).Dom) ∧
          ∀ y, y ∈ f.op (fun i ↦ (a i : D)) → ∀ hy : y ∈ S₁,
            (σ ⟨y, hy⟩ : D) ∈ f.op (fun i ↦ (σ (a i) : D)) := by
  rfl

/-- Characterization of `IsTMorphism` when `S₁` and `S₂` are already known to be `T`-spaces. -/
theorem isTMorphism_iff_of_isTSpace {T : PartialOperatorGenSemigroup D} {S₁ S₂ : Set D}
    (hS₁ : T.IsTSpace S₁) (hS₂ : T.IsTSpace S₂) (σ : S₁ → S₂) :
    T.IsTMorphism S₁ S₂ σ ↔
      ∀ f ∈ T, ∀ a : Fin f.arity → S₁,
        ((f.op fun i ↦ (a i : D)).Dom ↔ (f.op fun i ↦ (σ (a i) : D)).Dom) ∧
        ∀ y, y ∈ f.op (fun i ↦ (a i : D)) → ∀ hy : y ∈ S₁,
          (σ ⟨y, hy⟩ : D) ∈ f.op (fun i ↦ (σ (a i) : D)) := by
  rw [isTMorphism_def]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hS₁, hS₂, h⟩⟩

/-- The identity map on any `T`-space is a `T`-morphism. -/
theorem IsTMorphism.id {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S) :
    T.IsTMorphism S S _root_.id :=
  (isTMorphism_iff_of_isTSpace hS hS _root_.id).mpr fun _ _ _ ↦ ⟨Iff.rfl, fun _ hy _ ↦ hy⟩

/-- Composition of `T`-morphisms is a `T`-morphism. -/
theorem IsTMorphism.comp {T : PartialOperatorGenSemigroup D} {S₁ S₂ S₃ : Set D}
    {σ₁ : S₁ → S₂} {σ₂ : S₂ → S₃} (h₂ : T.IsTMorphism S₂ S₃ σ₂)
    (h₁ : T.IsTMorphism S₁ S₂ σ₁) : T.IsTMorphism S₁ S₃ (σ₂ ∘ σ₁) := by
  rw [isTMorphism_def] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₂.2.1, fun f hf a ↦ ?_⟩
  have h1 := h₁.2.2 f hf a
  have h2 := h₂.2.2 f hf (fun i ↦ σ₁ (a i))
  exact ⟨h1.1.trans h2.1, fun y hy hy₁ ↦ h2.2 _ (h1.2 y hy hy₁) (σ₁ ⟨y, hy₁⟩).2⟩

/-- The inverse of a bijective `T`-morphism is a `T`-morphism. -/
theorem IsTMorphism.symm {T : PartialOperatorGenSemigroup D} {S₁ S₂ : Set D}
    {σ : S₁ ≃ S₂} (hσ : T.IsTMorphism S₁ S₂ σ) : T.IsTMorphism S₂ S₁ σ.symm := by
  rw [isTMorphism_def] at hσ ⊢
  refine ⟨hσ.2.1, hσ.1, fun f hf b ↦ ?_⟩
  let a : Fin f.arity → S₁ := fun i ↦ σ.symm (b i)
  have hba : (fun i ↦ (σ (a i) : D)) = fun i ↦ (b i : D) := funext fun i ↦ by simp [a]
  have hfa := hσ.2.2 f hf a
  rw [hba] at hfa
  refine ⟨hfa.1.symm, fun y hy hy₂ ↦ ?_⟩
  have hdom : (f.op fun i ↦ (a i : D)).Dom := hfa.1.mpr (Part.dom_iff_mem.mpr ⟨y, hy⟩)
  let z : D := (f.op fun i ↦ (a i : D)).get hdom
  have hz : z ∈ f.op (fun i ↦ (a i : D)) := Part.get_mem hdom
  have hz₁ : z ∈ S₁ := hσ.1.apply_mem hf (fun i ↦ (a i).2) hz
  have hzeq : σ ⟨z, hz₁⟩ = ⟨y, hy₂⟩ := Subtype.ext (Part.mem_unique (hfa.2 z hz hz₁) hy)
  rwa [(Equiv.symm_apply_eq σ).mpr hzeq.symm]

/-- The image of a `T`-morphism `σ : S₁ → S₂` is a quasi-`T`-space in `D`. -/
theorem IsTMorphism.isQuasiTSpace_range {T : PartialOperatorGenSemigroup D} {S₁ S₂ : Set D}
    {σ : S₁ → S₂} (hσ : T.IsTMorphism S₁ S₂ σ) :
    T.IsQuasiTSpace (Set.range (Subtype.val ∘ σ)) := by
  rw [isQuasiTSpace_iff]
  intro f hf u hu y hy
  choose a ha using hu
  have hu' : (fun i ↦ (σ (a i) : D)) = u := funext ha
  have hσ_dom : (f.op fun i ↦ (σ (a i) : D)).Dom := hu' ▸ Part.dom_iff_mem.mpr ⟨y, hy⟩
  rw [isTMorphism_def] at hσ
  have hfa := hσ.2.2 f hf a
  have hadom : (f.op fun i ↦ (a i : D)).Dom := hfa.1.mpr hσ_dom
  let z : D := (f.op fun i ↦ (a i : D)).get hadom
  have hz : z ∈ f.op (fun i ↦ (a i : D)) := Part.get_mem hadom
  have hz₁ : z ∈ S₁ := hσ.1.apply_mem hf (fun i ↦ (a i).2) hz
  exact ⟨⟨z, hz₁⟩, Part.mem_unique (hu' ▸ hfa.2 z hz hz₁) hy⟩

/-- The submonoid of `Function.End S` consisting of `T`-morphisms `S → S` on a `T`-space `S`. -/
def endSubmonoid (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    Submonoid (Function.End S) where
  carrier := {σ : Function.End S | T.IsTMorphism S S σ}
  one_mem' := IsTMorphism.id hS
  mul_mem' h₁ h₂ := IsTMorphism.comp h₁ h₂

@[simp]
theorem mem_endSubmonoid_iff_isTMorphism (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (σ : Function.End S) :
    σ ∈ T.endSubmonoid hS ↔ T.IsTMorphism S S σ := by
  rfl

/-- Elementwise characterization of membership in `T.endSubmonoid hS`. -/
theorem mem_endSubmonoid_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (σ : Function.End S) :
    σ ∈ T.endSubmonoid hS ↔
      ∀ f ∈ T, ∀ a : Fin f.arity → S,
        ((f.op fun i ↦ (a i : D)).Dom ↔ (f.op fun i ↦ (σ (a i) : D)).Dom) ∧
        ∀ y, y ∈ f.op (fun i ↦ (a i : D)) → ∀ hy : y ∈ S,
          (σ ⟨y, hy⟩ : D) ∈ f.op (fun i ↦ (σ (a i) : D)) := by
  rw [mem_endSubmonoid_iff_isTMorphism]
  exact isTMorphism_iff_of_isTSpace hS hS (σ : S → S)

/-- The subgroup of `Equiv.Perm S` consisting of `T`-automorphisms of a `T`-space `S`. -/
def autSubgroup (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S | T.IsTMorphism S S σ}
  one_mem' := IsTMorphism.id hS
  mul_mem' h₁ h₂ := IsTMorphism.comp h₁ h₂
  inv_mem' h := IsTMorphism.symm h

@[simp]
theorem mem_autSubgroup_iff_isTMorphism (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (σ : Equiv.Perm S) :
    σ ∈ T.autSubgroup hS ↔ T.IsTMorphism S S σ := by
  rfl

/-- Elementwise characterization of membership in `T.autSubgroup hS`. -/
theorem mem_autSubgroup_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (σ : Equiv.Perm S) :
    σ ∈ T.autSubgroup hS ↔
      ∀ f ∈ T, ∀ a : Fin f.arity → S,
        ((f.op fun i ↦ (a i : D)).Dom ↔ (f.op fun i ↦ (σ (a i) : D)).Dom) ∧
        ∀ y, y ∈ f.op (fun i ↦ (a i : D)) → ∀ hy : y ∈ S,
          (σ ⟨y, hy⟩ : D) ∈ f.op (fun i ↦ (σ (a i) : D)) := by
  rw [mem_autSubgroup_iff_isTMorphism]
  exact isTMorphism_iff_of_isTSpace hS hS σ

/-- Every `T`-automorphism in `T.autSubgroup hS` induces an element of `T.endSubmonoid hS`. -/
theorem mem_endSubmonoid_of_mem_autSubgroup (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {σ : Equiv.Perm S} (hσ : σ ∈ T.autSubgroup hS) :
    (⇑σ : Function.End S) ∈ T.endSubmonoid hS :=
  hσ

/-! ### Non-Vacuity Witness on `Fin 3` -/

private def witnessOp : PartialOp (Fin 3) where
  arity := 2
  arity_pos := by decide
  op x := if x 0 = x 1 ∧ x 0 ≠ 2 then Part.some (if x 0 = 0 then 1 else 0) else Part.none

private def witnessSet : Set (Fin 3) := {x : Fin 3 | x ≠ 2}

private def witnessSwap (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else if x = 1 then 0 else 2

private lemma witnessSwap_invol (x : Fin 3) : witnessSwap (witnessSwap x) = x := by
  fin_cases x <;> decide

private lemma witnessSwap_mem {x : Fin 3} (hx : x ∈ witnessSet) :
    witnessSwap x ∈ witnessSet := by
  fin_cases x <;> simp_all [witnessSet, witnessSwap]

private def witnessPerm : Equiv.Perm witnessSet where
  toFun x := ⟨witnessSwap x.1, witnessSwap_mem x.2⟩
  invFun x := ⟨witnessSwap x.1, witnessSwap_mem x.2⟩
  left_inv x := Subtype.ext (witnessSwap_invol x.1)
  right_inv x := Subtype.ext (witnessSwap_invol x.1)

private lemma witness_compClosed_closed {f : PartialOp (Fin 3)}
    (hf : CompClosedMem {witnessOp} f) :
    ∀ {u : Fin f.arity → Fin 3}, (∀ i, u i ∈ witnessSet) →
      ∀ {y : Fin 3}, y ∈ f.op u → y ∈ witnessSet := by
  induction hf with
  | basic h =>
    have h' : _ = witnessOp := h
    subst h'
    intro u _ y hy
    simp only [witnessOp] at hy
    split_ifs at hy with hcond h0
    · simp only [Part.mem_some_iff] at hy; subst hy; simp [witnessSet]
    · simp only [Part.mem_some_iff] at hy; subst hy; simp [witnessSet]
    · exact False.elim (Part.notMem_none _ hy)
  | @comp f g _ _ ihf ihg =>
    intro u hu y hy
    obtain ⟨v, hv, hfv⟩ := (PartialOp.mem_comp_iff f g u y).mp hy
    exact ihf (fun i ↦ ihg i (fun _ ↦ hu _) (hv i)) hfv

private lemma witnessOp_swap_iff (u : Fin 2 → Fin 3) (hu0 : u 0 ∈ witnessSet)
    (hu1 : u 1 ∈ witnessSet) :
    ((witnessOp.op u).Dom ↔ (witnessOp.op (fun i ↦ witnessSwap (u i))).Dom) ∧
      ∀ y, y ∈ witnessOp.op u →
        witnessSwap y ∈ witnessOp.op (fun i ↦ witnessSwap (u i)) := by
  have hfin3 : ∀ x : Fin 3, x ∈ witnessSet → x = 0 ∨ x = 1 := by
    intro x hx
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hx rfl)
  rcases hfin3 (u 0) hu0 with h0 | h0 <;> rcases hfin3 (u 1) hu1 with h1 | h1
  all_goals
    refine ⟨by simp [witnessOp, witnessSwap, h0, h1], fun y hy ↦ ?_⟩
    fin_cases y <;> simp [witnessOp, witnessSwap, h0, h1] at hy ⊢

private lemma witnessPerm_invol (x : witnessSet) : witnessPerm (witnessPerm x) = x :=
  Subtype.ext (witnessSwap_invol x.1)

private lemma witness_compClosed_mem_perm {f : PartialOp (Fin 3)}
    (hf : CompClosedMem {witnessOp} f) :
    ∀ a : Fin f.arity → witnessSet, ∀ y, y ∈ f.op (fun i ↦ (a i : Fin 3)) →
      ∀ hy : y ∈ witnessSet,
        (witnessPerm ⟨y, hy⟩ : Fin 3) ∈ f.op (fun i ↦ (witnessPerm (a i) : Fin 3)) := by
  induction hf with
  | basic h =>
    have h' : _ = witnessOp := h
    subst h'
    intro a y hy _
    dsimp only [witnessOp] at a hy ⊢
    exact (witnessOp_swap_iff (fun i ↦ (a i : Fin 3)) (a 0).2 (a 1).2).2 y hy
  | @comp f g _ hg ihf ihg =>
    intro a y hy hyS
    obtain ⟨u, hu, hfy⟩ := (PartialOp.mem_comp_iff f g (fun k ↦ (a k : Fin 3)) y).mp hy
    have huS : ∀ i, u i ∈ witnessSet :=
      fun i ↦ witness_compClosed_closed (hg i) (fun _ ↦ (a _).2) (hu i)
    let u' : Fin f.arity → witnessSet := fun i ↦ ⟨u i, huS i⟩
    exact (PartialOp.mem_comp_iff f g (fun k ↦ (witnessPerm (a k) : Fin 3))
      (witnessPerm ⟨y, hyS⟩ : Fin 3)).mpr
      ⟨fun i ↦ (witnessPerm (u' i) : Fin 3),
        fun i ↦ ihg i (fun j ↦ a (finSigmaFinEquiv ⟨i, j⟩)) (u i) (hu i) (huS i),
        ihf u' y hfy hyS⟩

private lemma witness_compClosed_perm {f : PartialOp (Fin 3)}
    (hf : CompClosedMem {witnessOp} f) :
    ∀ a : Fin f.arity → witnessSet,
      ((f.op fun i ↦ (a i : Fin 3)).Dom ↔
        (f.op fun i ↦ (witnessPerm (a i) : Fin 3)).Dom) ∧
      ∀ y, y ∈ f.op (fun i ↦ (a i : Fin 3)) → ∀ hy : y ∈ witnessSet,
        (witnessPerm ⟨y, hy⟩ : Fin 3) ∈ f.op (fun i ↦ (witnessPerm (a i) : Fin 3)) := by
  have hmem := witness_compClosed_mem_perm hf
  have hdom : ∀ b : Fin f.arity → witnessSet,
      (f.op fun i ↦ (b i : Fin 3)).Dom →
      (f.op fun i ↦ (witnessPerm (b i) : Fin 3)).Dom := fun b hb ↦ by
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hb
    have hyS : y ∈ witnessSet := witness_compClosed_closed hf (fun i ↦ (b i).2) hy
    exact Part.dom_iff_mem.mpr ⟨_, hmem b y hy hyS⟩
  intro a
  refine ⟨⟨hdom a, fun h ↦ ?_⟩, hmem a⟩
  have h' := hdom (fun i ↦ witnessPerm (a i)) h
  have ha : (fun i ↦ (witnessPerm (witnessPerm (a i)) : Fin 3)) = fun i ↦ (a i : Fin 3) :=
    funext fun i ↦ by rw [witnessPerm_invol]
  rwa [ha] at h'

/-- Non-vacuity witness on `Fin 3`: there exist a partial-operator generalized semigroup `T`
containing a genuinely partial binary operation, a proper nontrivial `T`-space `S`, and a
nontrivial `T`-automorphism `σ ≠ 1` in `T.autSubgroup hS` (inducing a nontrivial `T`-morphism and
endomorphism). -/
theorem exists_nontrivial_tSpace_and_aut :
    ∃ (T : PartialOperatorGenSemigroup (Fin 3)) (S : Set (Fin 3)) (hS : T.IsTSpace S),
      (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∉ S ∧
      (∃ f ∈ T, f.arity = 2 ∧ f.op.Dom ≠ Set.univ) ∧
      ∃ σ ∈ T.autSubgroup hS, σ ≠ 1 := by
  let T := compClosure {witnessOp}
  have hS : T.IsTSpace witnessSet := by
    refine ⟨witnessSet, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨f, hf, u, hu, hfy⟩ := (mem_tSpan_iff T witnessSet y).mp hy
      exact witness_compClosed_closed hf hu hfy
    · intro y hy
      fin_cases y
      · refine (mem_tSpan_iff T witnessSet 0).mpr ⟨witnessOp, subset_compClosure _ rfl,
          ![1, 1], fun i ↦ ?_, by simp [witnessOp]⟩
        fin_cases i <;> simp only [witnessSet, Set.mem_ofPred_eq, ne_eq] <;> decide
      · refine (mem_tSpan_iff T witnessSet 1).mpr ⟨witnessOp, subset_compClosure _ rfl,
          ![0, 0], fun i ↦ ?_, by simp [witnessOp]⟩
        fin_cases i <;> simp only [witnessSet, Set.mem_ofPred_eq, ne_eq] <;> decide
      · exact False.elim (hy rfl)
  refine ⟨T, witnessSet, hS, by simp [witnessSet], by simp [witnessSet],
    by simp [witnessSet], ⟨witnessOp, subset_compClosure _ rfl, rfl, ?_⟩, witnessPerm, ?_, ?_⟩
  · intro hdom
    have hmem : (![0, 1] : Fin 2 → Fin 3) ∈ witnessOp.op.Dom := hdom ▸ Set.mem_univ _
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hmem
    simp [witnessOp] at hy
  · rw [mem_autSubgroup_iff]
    exact fun f hf a ↦ witness_compClosed_perm hf a
  · intro h1
    have h0 := congrArg
      (fun p : Equiv.Perm witnessSet ↦ (p ⟨0, by simp [witnessSet]⟩ : Fin 3)) h1
    simp [witnessPerm, witnessSwap] at h0

end Morphisms

end PartialOperatorGenSemigroup

end UniversalAlgebra
