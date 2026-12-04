module

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Dirichlet
public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Mealy

/-!
# Cofree Comonads and Free-Monad Module Action on Polynomial Functors

This module constructs the cofree comonad `PaperLib.PFunctor.Cofree` on `PFunctor.M`, defines
cofree coalgebras `PaperLib.PFunctor.CofreeObj` and the module action
`PaperLib.PFunctor.Free.actCofree` of the free monad with respect to the Dirichlet tensor product,
and establishes `PaperLib.PFunctor.Mealy.equivCofreePos` identifying Mealy machines with positions
of `Cofree [Q, id]` together with `PaperLib.PFunctor.Impl.coextend_transpose_fwd_eq_toMealy`.

## Main declarations

- `PaperLib.PFunctor.Cofree.Tree`, `PaperLib.PFunctor.Cofree.Path`, `PaperLib.PFunctor.Cofree`,
  `PaperLib.PFunctor.Cofree.counit`, `PaperLib.PFunctor.Cofree.proj`,
  `PaperLib.PFunctor.Cofree.coextend`: the cofree comonad on a polynomial functor, its counit, root
  projection, and co-Kleisli extension.
- `PaperLib.PFunctor.CofreeObj`, `PaperLib.PFunctor.cofreeObjPUnitEquiv`,
  `PaperLib.PFunctor.Free.actCofree`: cofree coalgebras over an arbitrary set and the free-monad
  module action `Ξ_{Q, R}`.
- `PaperLib.PFunctor.Mealy.equivCofreePos`, `PaperLib.PFunctor.Impl.toCofreeTranspose`,
  `PaperLib.PFunctor.Impl.coextend_transpose_fwd_eq_toMealy`: identification of `Mealy Q` with
  positions of `Cofree [Q, id]` and equivalence of co-Kleisli extension with `Impl.toMealy`.
-/

public section

namespace PaperLib.PFunctor

open _root_.PFunctor

universe u uA uB uC uD uE uF v v₁ v₂ w

section CofreeSection

namespace Cofree

/-- Infinite `P`-branching tree (position of the cofree comonad `PaperLib.PFunctor.Cofree P`),
realized via the final coalgebra `PFunctor.M P`. -/
@[ext]
structure Tree (P : _root_.PFunctor.{uA, uB}) : Type (max uA uB) where
  ofRaw ::
  /-- Underlying tree in `PFunctor.M P`. -/
  raw : _root_.PFunctor.M P

namespace Tree

variable {P : _root_.PFunctor.{uA, uB}}

/-- Root label of `t : Cofree.Tree P`. -/
@[expose]
def head (t : Tree P) : P.A :=
  (_root_.PFunctor.M.dest t.raw).fst

/-- Child subtrees of `t : Cofree.Tree P` indexed by `P.B t.head`. -/
@[expose]
def children (t : Tree P) (b : P.B t.head) : Tree P where
  raw := (_root_.PFunctor.M.dest t.raw).snd b

/-- Constructor assembling `Cofree.Tree P` from root label `a : P.A` and children
`f : P.B a → Cofree.Tree P`. -/
@[expose]
def mk (a : P.A) (f : P.B a → Tree P) : Tree P where
  raw := _root_.PFunctor.M.mk (Obj.mk a (fun b ↦ (f b).raw))

/-- Root label of `Cofree.Tree.mk a f` is `a`. -/
@[simp, grind =] theorem head_mk (a : P.A) (f : P.B a → Tree P) : (mk a f).head = a := by
  dsimp only [head, mk]; rw [_root_.PFunctor.M.dest_mk, Obj.fst_mk]

/-- Child subtree of `Cofree.Tree.mk a f` at `b` is `f b`. -/
@[simp, grind =] theorem children_mk (a : P.A) (f : P.B a → Tree P) (b : P.B a) :
    (mk a f).children b = f b := by
  ext
  exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp
    (_root_.PFunctor.M.dest_mk (Obj.mk a (fun i ↦ (f i).raw)))).2) b

/-- Eta expansion rule for `Cofree.Tree.mk`, `Cofree.Tree.head`, and `Cofree.Tree.children`. -/
@[simp, grind =] theorem mk_head_children (t : Tree P) : mk t.head t.children = t := by
  ext; dsimp only [mk, head, children]; rw [Obj.eta, _root_.PFunctor.M.mk_dest]

/-- Corecursor (anamorphism) for `Cofree.Tree P` from state space `S : Type w` and coalgebra
structure `stepS : S → P.Obj S`. -/
@[expose]
def corec {S : Type w} (stepS : S → P.Obj S) (s : S) : Tree P where
  raw := _root_.PFunctor.M.corec stepS s

/-- Root label of `Cofree.Tree.corec stepS s` is `(stepS s).fst`. -/
@[simp, grind =] theorem head_corec {S : Type w} (stepS : S → P.Obj S) (s : S) :
    (corec stepS s).head = (stepS s).fst := by
  dsimp only [head, corec]
  cases h : stepS s with
  | mk a g => rw [_root_.PFunctor.M.dest_corec, h, _root_.PFunctor.map_eq, Obj.fst_mk]; rfl

/-- Child subtree of `Cofree.Tree.corec stepS s` at `b` is `corec stepS ((stepS s).snd b)`. -/
@[simp, grind =] theorem children_corec {S : Type w} (stepS : S → P.Obj S) (s : S)
    (b : P.B (stepS s).fst) : (corec stepS s).children b = corec stepS ((stepS s).snd b) := by
  ext
  have hdest : _root_.PFunctor.M.dest (_root_.PFunctor.M.corec stepS s) =
      Obj.mk (stepS s).fst (fun i ↦ _root_.PFunctor.M.corec stepS ((stepS s).snd i)) := by
    rw [_root_.PFunctor.M.dest_corec]; conv_lhs => rhs; rw [← Obj.eta (stepS s)]
    rw [_root_.PFunctor.map_eq]; rfl
  exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hdest).2) b

private lemma dest_raw (t : Tree P) :
    _root_.PFunctor.M.dest t.raw = Obj.mk t.head (fun b ↦ (t.children b).raw) := by
  have hmk := congrArg Tree.raw (mk_head_children t)
  conv_lhs => rw [← hmk]
  exact _root_.PFunctor.M.dest_mk _

/-- Coinduction (bisimulation) principle for `Cofree.Tree P`. -/
theorem bisim (R : Tree P → Tree P → Prop)
    (h : ∀ t₁ t₂, R t₁ t₂ →
      ∃ hHead : t₁.head = t₂.head,
        ∀ b : P.B t₁.head, R (t₁.children b) (t₂.children (cast (congrArg P.B hHead) b))) :
    ∀ t₁ t₂, R t₁ t₂ → t₁ = t₂ := by
  intro t₁ t₂ ht
  apply Tree.ext
  refine _root_.PFunctor.M.bisim (fun x y ↦ R ⟨x⟩ ⟨y⟩) (fun x y hxy ↦ ?_) t₁.raw t₂.raw ht
  obtain ⟨hHead, hChild⟩ := h ⟨x⟩ ⟨y⟩ hxy
  have hfn : ∀ (a₁ a₂ : P.A) (ha : a₁ = a₂) (g : P.B a₂ → _root_.PFunctor.M P),
      Obj.mk a₂ g = Obj.mk a₁ (fun b ↦ g (cast (congrArg P.B ha) b)) := by
    rintro a₁ _ rfl g; rfl
  exact ⟨(⟨x⟩ : Tree P).head, fun b ↦ ((⟨x⟩ : Tree P).children b).raw,
    fun b ↦ ((⟨y⟩ : Tree P).children (cast (congrArg P.B hHead) b)).raw,
    dest_raw ⟨x⟩, (dest_raw ⟨y⟩).trans (hfn _ _ hHead _), hChild⟩

end Tree

/-- Finite rooted path in `t : Cofree.Tree P`, serving as the direction type of
`PaperLib.PFunctor.Cofree P` at position `t`. -/
inductive Path (P : _root_.PFunctor.{uA, uB}) : Tree P → Type (max uA uB) where
  /-- Empty path pointing to the root node of `t`. -/
  | root (t : Tree P) : Path P t
  /-- Step along child direction `b : P.B t.head` followed by a path in `t.children b`. -/
  | step {t : Tree P} (b : P.B t.head) (rest : Path P (t.children b)) : Path P t

/-- Subtree of `t : Cofree.Tree P` reached at the end of `p : Cofree.Path P t`. -/
@[expose]
def Tree.subtree {P : _root_.PFunctor.{uA, uB}} : ∀ {t : Tree P}, Path P t → Tree P
  | t, .root _ => t
  | _, .step _ rest => Tree.subtree rest

@[simp, grind =] lemma Tree.subtree_root {P : _root_.PFunctor.{uA, uB}} (t : Tree P) :
    Tree.subtree (Path.root t) = t := rfl

@[simp, grind =] lemma Tree.subtree_step {P : _root_.PFunctor.{uA, uB}} {t : Tree P}
    (b : P.B t.head) (rest : Path P (t.children b)) :
    Tree.subtree (Path.step b rest) = Tree.subtree rest := rfl

/-- Concatenate a path `p₁ : Path P t` with a continuation path `p₂ : Path P (Tree.subtree p₁)`. -/
@[expose]
def Path.append {P : _root_.PFunctor.{uA, uB}} :
    ∀ {t : Tree P} (p₁ : Path P t), Path P (Tree.subtree p₁) → Path P t
  | _, .root _, p₂ => p₂
  | _, .step b rest, p₂ => .step b (Path.append rest p₂)

@[simp, grind =] lemma Path.append_root {P : _root_.PFunctor.{uA, uB}} {t : Tree P} (p : Path P t) :
    Path.append (Path.root t) p = p := rfl

@[simp, grind =] lemma Path.append_step {P : _root_.PFunctor.{uA, uB}} {t : Tree P}
    (b : P.B t.head) (rest : Path P (t.children b)) (p : Path P (Tree.subtree rest)) :
    Path.append (Path.step b rest) p = Path.step b (Path.append rest p) := rfl

/-- Appending `Path.root (Tree.subtree p)` on the right is the identity on `p`. -/
@[simp, grind =] theorem Path.append_root_right {P : _root_.PFunctor.{uA, uB}} :
    ∀ {t : Tree P} (p : Path P t), Path.append p (Path.root (Tree.subtree p)) = p
  | _, .root _ => rfl
  | _, .step _ rest => by simp only [Tree.subtree_step, Path.append_step, append_root_right rest]

end Cofree

/-- Cofree comonad `PaperLib.PFunctor.Cofree P` generated by `P : PFunctor.{uA, uB}`, with
positions `Cofree.Tree P` and directions `Cofree.Path P`. -/
@[expose, implicit_reducible]
def Cofree (P : _root_.PFunctor.{uA, uB}) : _root_.PFunctor.{max uA uB, max uA uB} :=
  ⟨Cofree.Tree P, Cofree.Path P⟩

@[grind =] lemma cofree_A (P : _root_.PFunctor.{uA, uB}) : (Cofree P).A = Cofree.Tree P := rfl

@[grind =] lemma cofree_B (P : _root_.PFunctor.{uA, uB}) (t : Cofree.Tree P) :
    (Cofree P).B t = Cofree.Path P t := rfl

namespace Cofree

/-- Counit lens `Cofree P ⇒ PaperLib.PFunctor.id` extracting the root value via
`Cofree.Path.root`. -/
@[expose]
def counit (P : _root_.PFunctor.{uA, uB}) : Lens (Cofree P) PFunctor.id.{v} where
  fwd _ := PUnit.unit
  bwd t _ := Path.root t

@[simp, grind =] lemma counit_fwd (P : _root_.PFunctor.{uA, uB}) (t : Tree P) :
    (counit.{uA, uB, v} P).fwd t = PUnit.unit := rfl

@[simp, grind =] lemma counit_bwd (P : _root_.PFunctor.{uA, uB}) (t : Tree P)
    (u : PUnit.{v + 1}) : (counit.{uA, uB, v} P).bwd t u = Path.root t := rfl

/-- Root projection lens `Cofree P ⇒ P` extracting the root label `t.head` and single-step
paths `Path.step b (Path.root (t.children b))`. -/
@[expose]
def proj (P : _root_.PFunctor.{uA, uB}) : Lens (Cofree P) P where
  fwd t := t.head
  bwd t b := Path.step b (Path.root (t.children b))

@[simp, grind =] lemma proj_fwd (P : _root_.PFunctor.{uA, uB}) (t : Tree P) :
    (proj P).fwd t = t.head := rfl

@[simp, grind =] lemma proj_bwd (P : _root_.PFunctor.{uA, uB}) (t : Tree P) (b : P.B t.head) :
    (proj P).bwd t b = Path.step b (Path.root (t.children b)) := rfl

/-- Recursive backward path mediator for `Cofree.coextend`. -/
@[expose]
def coextendBwd {Q : _root_.PFunctor.{uC, uD}} {P : _root_.PFunctor.{uA, uB}}
    (f : Lens (Cofree Q) P) :
    ∀ {s : Tree P}, Path P s → ∀ t : Tree Q,
      s = Tree.corec (fun t' ↦ Obj.mk (f.fwd t') (fun b ↦ Tree.subtree (f.bwd t' b))) t →
      Path Q t
  | _, .root _, t, _ => Path.root t
  | s, .step b rest, t, hs =>
    let stepQ : Tree Q → P.Obj (Tree Q) :=
      fun u ↦ Obj.mk (f.fwd u) (fun d ↦ Tree.subtree (f.bwd u d))
    let b' : P.B (f.fwd t) := cast (congrArg (fun x : Tree P ↦ P.B x.head) hs) b
    let p₁ : Path Q t := f.bwd t b'
    let t' : Tree Q := Tree.subtree p₁
    have hchild : s.children b = Tree.corec stepQ t' := by
      subst hs
      exact Tree.children_corec stepQ t b
    Path.append p₁ (coextendBwd f rest t' hchild)

/-- Co-Kleisli extension `Cofree.coextend f : Lens (Cofree Q) (Cofree P)` of a lens
`f : Lens (Cofree Q) P`. -/
@[expose]
def coextend {Q : _root_.PFunctor.{uC, uD}} {P : _root_.PFunctor.{uA, uB}}
    (f : Lens (Cofree Q) P) : Lens (Cofree Q) (Cofree P) where
  fwd t := Tree.corec (fun t' ↦ Obj.mk (f.fwd t') (fun b ↦ Tree.subtree (f.bwd t' b))) t
  bwd t p := coextendBwd f p t rfl

@[simp, grind =] lemma coextend_fwd {Q : _root_.PFunctor.{uC, uD}} {P : _root_.PFunctor.{uA, uB}}
    (f : Lens (Cofree Q) P) (t : Tree Q) :
    (coextend f).fwd t =
      Tree.corec (fun t' ↦ Obj.mk (f.fwd t') (fun b ↦ Tree.subtree (f.bwd t' b))) t := rfl

/-- Head equation for `(Cofree.coextend f).fwd t`. -/
theorem coextend_fwd_head {Q : _root_.PFunctor.{uC, uD}} {P : _root_.PFunctor.{uA, uB}}
    (f : Lens (Cofree Q) P) (t : Tree Q) : ((coextend f).fwd t).head = f.fwd t := by
  simp only [coextend_fwd, Tree.head_corec, Obj.fst_mk]

/-- Children equation for `(Cofree.coextend f).fwd t`. -/
theorem coextend_fwd_children {Q : _root_.PFunctor.{uC, uD}} {P : _root_.PFunctor.{uA, uB}}
    (f : Lens (Cofree Q) P) (t : Tree Q) (b : P.B (f.fwd t)) :
    ((coextend f).fwd t).children b = (coextend f).fwd (Tree.subtree (f.bwd t b)) := by
  simp only [coextend_fwd]
  exact Tree.children_corec
    (fun t' ↦ Obj.mk (f.fwd t') (fun d ↦ Tree.subtree (f.bwd t' d))) t b

private lemma lens_eq_of_fwd {P₁ : _root_.PFunctor.{uA, uB}} {P₂ : _root_.PFunctor.{uC, uD}}
    {f g : Lens P₁ P₂} (hfwd : f.fwd = g.fwd)
    (hbwd : ∀ a b, HEq (f.bwd a b) (g.bwd a (cast (congrArg P₂.B (congrFun hfwd a)) b))) :
    f = g := by
  rcases f with ⟨f₀, f₁⟩; rcases g with ⟨g₀, g₁⟩; dsimp only at hfwd hbwd; subst hfwd
  congr 1; funext a b; exact eq_of_heq (hbwd a b)

/-- Universal projection law: postcomposing `Cofree.coextend f` with `Cofree.proj P` recovers
`f`. -/
@[simp, grind =] theorem proj_comp_coextend {Q : _root_.PFunctor.{uC, uD}}
    {P : _root_.PFunctor.{uA, uB}} (f : Lens (Cofree Q) P) :
    (proj P).comp (coextend f) = f := by
  refine lens_eq_of_fwd (funext (coextend_fwd_head f)) (fun t b ↦ ?_)
  dsimp only [Lens.comp_bwd, proj_fwd, proj_bwd, coextend, coextendBwd]
  exact heq_of_eq (Path.append_root_right (f.bwd t _))

/-- Counit preservation law for `Cofree.coextend`. -/
@[simp, grind =] theorem counit_comp_coextend {Q : _root_.PFunctor.{uC, uD}}
    {P : _root_.PFunctor.{uA, uB}} (f : Lens (Cofree Q) P) :
    (counit.{uA, uB, v} P).comp (coextend f) = counit.{uC, uD, v} Q := by
  refine lens_eq_of_fwd rfl (fun t u ↦ ?_)
  cases u
  rfl

end Cofree

end CofreeSection

section ActionAndMealySection

/-- Base polynomial functor `Y ↦ (X × P.A) × ...` whose final coalgebra realizes `CofreeObj P X`. -/
@[expose, implicit_reducible]
def CofreeObj.baseFunctor (P : _root_.PFunctor.{uA, uB}) (X : Type v) :
    _root_.PFunctor.{max uA v, uB} where
  A := X × P.A
  B xp := P.B xp.2

/-- Cofree coalgebra `CofreeObj P X` generated by `P : PFunctor.{uA, uB}` over `X : Type v`,
realized as the final coalgebra `PFunctor.M (CofreeObj.baseFunctor P X)`. -/
abbrev CofreeObj (P : _root_.PFunctor.{uA, uB}) (X : Type v) : Type (max uA uB v) :=
  _root_.PFunctor.M (CofreeObj.baseFunctor P X)

/-- Counit map extracting the root label in `X` from `w : CofreeObj P X`. -/
@[expose]
def counitObj {P : _root_.PFunctor.{uA, uB}} {X : Type v} (w : CofreeObj P X) : X :=
  (_root_.PFunctor.M.dest w).fst.1

/-- Tail map extracting the `P`-branching family of residual coalgebras from `w : CofreeObj P X`. -/
@[expose]
def tailObj {P : _root_.PFunctor.{uA, uB}} {X : Type v} (w : CofreeObj P X) :
    P.Obj (CofreeObj P X) :=
  Obj.mk (_root_.PFunctor.M.dest w).fst.2 (_root_.PFunctor.M.dest w).snd

/-- Constructor assembling `CofreeObj P X` from `x : X` and `p : P.Obj (CofreeObj P X)`. -/
@[expose]
def mkObj {P : _root_.PFunctor.{uA, uB}} {X : Type v} (x : X) (p : P.Obj (CofreeObj P X)) :
    CofreeObj P X :=
  _root_.PFunctor.M.mk (Obj.mk (x, p.fst) p.snd)

/-- Root label of `mkObj x p` is `x`. -/
@[simp, grind =] theorem counitObj_mkObj {P : _root_.PFunctor.{uA, uB}} {X : Type v}
    (x : X) (p : P.Obj (CofreeObj P X)) : counitObj (mkObj x p) = x := by
  dsimp only [counitObj, mkObj]
  rw [_root_.PFunctor.M.dest_mk, Obj.fst_mk]

/-- Residual coalgebra family of `mkObj x p` is `p`. -/
@[simp, grind =] theorem tailObj_mkObj {P : _root_.PFunctor.{uA, uB}} {X : Type v}
    (x : X) (p : P.Obj (CofreeObj P X)) : tailObj (mkObj x p) = p := by
  dsimp only [tailObj, mkObj]
  have hdest := _root_.PFunctor.M.dest_mk (Obj.mk (x, p.fst) p.snd :
    (CofreeObj.baseFunctor P X).Obj (CofreeObj P X))
  have hsnd : (_root_.PFunctor.M.dest (_root_.PFunctor.M.mk (Obj.mk (x, p.fst) p.snd :
      (CofreeObj.baseFunctor P X).Obj (CofreeObj P X)))).snd = p.snd :=
    eq_of_heq (Sigma.mk.inj_iff.mp hdest).2
  rw [hsnd]
  exact Obj.eta p

private lemma tailObj_corec {P : _root_.PFunctor.{uA, uB}} {X : Type v} {S : Type w}
    (stepS : S → (CofreeObj.baseFunctor P X).Obj S) (s : S) :
    tailObj (_root_.PFunctor.M.corec stepS s) =
      Obj.mk (stepS s).fst.2 (fun b ↦ _root_.PFunctor.M.corec stepS ((stepS s).snd b)) := by
  dsimp only [tailObj]
  have hdest : _root_.PFunctor.M.dest (_root_.PFunctor.M.corec stepS s) =
      Obj.mk (stepS s).fst (fun b ↦ _root_.PFunctor.M.corec stepS ((stepS s).snd b)) := by
    rw [_root_.PFunctor.M.dest_corec]
    conv_lhs => rhs; rw [← Obj.eta (stepS s)]
    rw [_root_.PFunctor.map_eq]
    rfl
  have hsnd : (_root_.PFunctor.M.dest (_root_.PFunctor.M.corec stepS s)).snd =
      fun b ↦ _root_.PFunctor.M.corec stepS ((stepS s).snd b) :=
    eq_of_heq (Sigma.mk.inj_iff.mp hdest).2
  rw [hsnd]
  rfl

private lemma snd_heq_apply {P : _root_.PFunctor.{uA, uB}} {α : Type w}
    {a₁ a₂ : P.A} (ha : a₁ = a₂) {f₁ : P.B a₁ → α} {f₂ : P.B a₂ → α}
    (hf : HEq f₁ f₂) (b : P.B a₁) :
    f₁ b = f₂ (cast (congrArg P.B ha) b) := by
  subst ha
  exact congrFun (eq_of_heq hf) b

/-- Canonical equivalence identifying `CofreeObj P PUnit.{v + 1}` with `Cofree.Tree P`. -/
@[expose]
def cofreeObjPUnitEquiv {P : _root_.PFunctor.{uA, uB}} :
    CofreeObj P PUnit.{v + 1} ≃ Cofree.Tree P where
  toFun := Cofree.Tree.corec tailObj
  invFun := _root_.PFunctor.M.corec (fun t : Cofree.Tree P ↦
    (Obj.mk (PUnit.unit, t.head) t.children :
      (CofreeObj.baseFunctor P PUnit.{v + 1}).Obj (Cofree.Tree P)))
  left_inv w := by
    let stepC : Cofree.Tree P → (CofreeObj.baseFunctor P PUnit.{v + 1}).Obj (Cofree.Tree P) :=
      fun t ↦ Obj.mk (PUnit.unit, t.head) t.children
    apply _root_.PFunctor.M.bisim (fun w₁ w₂ ↦
      ∃ x, w₁ = _root_.PFunctor.M.corec stepC (Cofree.Tree.corec tailObj x) ∧ w₂ = x)
    · rintro _ x ⟨x, rfl, rfl⟩
      refine ⟨(PUnit.unit, (tailObj x).fst),
        fun b ↦ _root_.PFunctor.M.corec stepC (Cofree.Tree.corec tailObj ((tailObj x).snd b)),
        (tailObj x).snd, ?_, rfl, fun b ↦ ⟨(tailObj x).snd b, rfl, rfl⟩⟩
      rw [_root_.PFunctor.M.dest_corec, _root_.PFunctor.map_eq]
      have hh := Cofree.Tree.head_corec tailObj x
      have hc := Cofree.Tree.children_corec tailObj x
      have hfn : ∀ {a₁ a₂ : P.A} (ha : a₁ = a₂) (g₁ : P.B a₁ → CofreeObj P PUnit.{v + 1})
          (g₂ : P.B a₂ → CofreeObj P PUnit.{v + 1}),
          (∀ b, g₁ b = g₂ (cast (congrArg P.B ha) b)) →
          (Obj.mk (PUnit.unit, a₁) g₁ :
            (CofreeObj.baseFunctor P PUnit.{v + 1}).Obj (CofreeObj P PUnit.{v + 1})) =
          Obj.mk (PUnit.unit, a₂) g₂ := by
        rintro a₁ _ rfl g₁ g₂ hg; congr 1; exact funext hg
      exact hfn hh _ _ (fun b ↦ congrArg (_root_.PFunctor.M.corec stepC) (hc b))
    · exact ⟨w, rfl, rfl⟩
  right_inv t := by
    let stepC : Cofree.Tree P → (CofreeObj.baseFunctor P PUnit.{v + 1}).Obj (Cofree.Tree P) :=
      fun t' ↦ Obj.mk (PUnit.unit, t'.head) t'.children
    apply Cofree.Tree.bisim (fun t₁ t₂ ↦
      ∃ y, t₁ = Cofree.Tree.corec tailObj (_root_.PFunctor.M.corec stepC y) ∧ t₂ = y)
    · rintro _ y ⟨y, rfl, rfl⟩
      have hHead : (Cofree.Tree.corec tailObj (_root_.PFunctor.M.corec stepC y)).head = y.head := by
        rw [Cofree.Tree.head_corec, tailObj_corec stepC y, Obj.fst_mk]
        rfl
      refine ⟨hHead, fun b ↦ ⟨y.children (cast (congrArg P.B hHead) b), ?_, rfl⟩⟩
      rw [Cofree.Tree.children_corec tailObj _ b]
      exact congrArg (Cofree.Tree.corec tailObj)
        (snd_heq_apply hHead (Sigma.mk.inj_iff.mp (tailObj_corec stepC y)).2 b)
    · exact ⟨t, rfl, rfl⟩

/-- Root label of `cofreeObjPUnitEquiv.symm t` is `PUnit.unit`. -/
@[simp, grind =] theorem counitObj_cofreeObjPUnitEquiv_symm {P : _root_.PFunctor.{uA, uB}}
    (t : Cofree.Tree P) : counitObj ((cofreeObjPUnitEquiv.{uA, uB, v}).symm t) = PUnit.unit := rfl

/-- Residual coalgebra family of `cofreeObjPUnitEquiv.symm t`. -/
@[simp, grind =] theorem tailObj_cofreeObjPUnitEquiv_symm {P : _root_.PFunctor.{uA, uB}}
    (t : Cofree.Tree P) : tailObj ((cofreeObjPUnitEquiv.{uA, uB, v}).symm t) =
      Obj.mk t.head (fun b ↦ (cofreeObjPUnitEquiv.{uA, uB, v}).symm (t.children b)) :=
  tailObj_corec (fun t' : Cofree.Tree P ↦
    (Obj.mk (PUnit.unit, t'.head) t'.children :
      (CofreeObj.baseFunctor P PUnit.{v + 1}).Obj (Cofree.Tree P))) t

/-- Module action `Ξ_{Q, R} : Free Q X → CofreeObj R Z → Free (dirichlet Q R) (X × Z)` zipping a
well-founded interaction tree over `Q` against a cofree coalgebra over `R`. -/
@[expose]
def Free.actCofree {Q : _root_.PFunctor.{uC, uD}} {R : _root_.PFunctor.{uE, uF}}
    {X : Type v} {Z : Type w} :
    Free Q X → CofreeObj R Z → Free (dirichlet Q R) (X × Z)
  | .pure x, w => .pure (x, counitObj w)
  | .callBind c k, w =>
    .callBind ((c, (tailObj w).fst) : (dirichlet Q R).A)
      (fun du ↦ Free.actCofree (k du.1) ((tailObj w).snd du.2))

@[simp, grind =] lemma Free.actCofree_pure {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} {X : Type v} {Z : Type w} (x : X) (w : CofreeObj R Z) :
    Free.actCofree (.pure x : Free Q X) w = .pure (x, counitObj w) := rfl

@[simp, grind =] lemma Free.actCofree_callBind {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} {X : Type v} {Z : Type w} (c : Q.A) (k : Q.B c → Free Q X)
    (w : CofreeObj R Z) :
    Free.actCofree (.callBind c k) w =
      .callBind ((c, (tailObj w).fst) : (dirichlet Q R).A)
        (fun du ↦ Free.actCofree (k du.1) ((tailObj w).snd du.2)) := rfl

/-- Functorial action of a lens `ℓ : Lens P Q` on free-monad trees `Free P E → Free Q E`. -/
@[expose]
def Free.mapLens {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}} {E : Type v}
    (ℓ : Lens P Q) : Free P E → Free Q E
  | .pure e => .pure e
  | .callBind a k => .callBind (ℓ.fwd a) (fun b ↦ Free.mapLens ℓ (k (ℓ.bwd a b)))

@[simp, grind =] lemma Free.mapLens_pure {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} {E : Type v} (ℓ : Lens P Q) (e : E) :
    Free.mapLens ℓ (.pure e : Free P E) = .pure e := rfl

@[simp, grind =] lemma Free.mapLens_callBind {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} {E : Type v} (ℓ : Lens P Q) (a : P.A) (k : P.B a → Free P E) :
    Free.mapLens ℓ (.callBind a k) =
      .callBind (ℓ.fwd a) (fun b ↦ Free.mapLens ℓ (k (ℓ.bwd a b))) := rfl

/-- Collapse a computation tree over `PaperLib.PFunctor.id` to its pure leaf value. -/
@[expose]
def Free.collapseId {E : Type v} : Free PFunctor.id.{u} E → E
  | .pure e => e
  | .callBind _ k => Free.collapseId (k PUnit.unit)

@[simp, grind =] lemma Free.collapseId_pure {E : Type v} (e : E) :
    Free.collapseId (.pure e : Free PFunctor.id.{u} E) = e := rfl

@[simp, grind =] lemma Free.collapseId_callBind {E : Type v}
    (a : PUnit.{u + 1}) (k : PUnit.{u + 1} → Free PFunctor.id.{u} E) :
    Free.collapseId (.callBind a k) = Free.collapseId (k PUnit.unit) := rfl

/-- Canonical equivalence identifying Mealy machines `Mealy Q` with positions
`(Cofree (internalHom Q PFunctor.id.{v})).A` of the cofree comonad on `[Q, id]`. -/
@[expose]
def Mealy.equivCofreePos (Q : _root_.PFunctor.{uC, uD}) :
    Mealy Q ≃ (Cofree (internalHom Q PFunctor.id.{v})).A where
  toFun := Cofree.Tree.corec (fun m : Mealy Q ↦
    ⟨({ fwd := fun _ ↦ PUnit.unit, bwd := fun c _ ↦ (m.step c).1 } : Lens Q PFunctor.id.{v}),
      fun cu : Σ _ : Q.A, PUnit.{v + 1} ↦ (m.step cu.1).2⟩)
  invFun := Mealy.corec (fun (t : Cofree.Tree (internalHom Q PFunctor.id.{v})) (c : Q.A) ↦
    ((t.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit, t.children ⟨c, PUnit.unit⟩))
  left_inv m := by
    let stepC : Mealy Q → (internalHom Q PFunctor.id.{v}).Obj (Mealy Q) := fun m' ↦
      ⟨({ fwd := fun _ ↦ PUnit.unit, bwd := fun c _ ↦ (m'.step c).1 } : Lens Q PFunctor.id.{v}),
        fun cu : Σ _ : Q.A, PUnit.{v + 1} ↦ (m'.step cu.1).2⟩
    let stepM : Cofree.Tree (internalHom Q PFunctor.id.{v}) →
        ∀ c : Q.A, Q.B c × Cofree.Tree (internalHom Q PFunctor.id.{v}) :=
      fun t c ↦ ((t.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit, t.children ⟨c, PUnit.unit⟩)
    apply Mealy.bisim (fun m₁ m₂ ↦
      ∃ x, m₁ = Mealy.corec stepM (Cofree.Tree.corec stepC x) ∧ m₂ = x)
    · rintro _ x ⟨x, rfl, rfl⟩ c
      refine ⟨?_, ⟨(x.step c).2, ?_, rfl⟩⟩
      · rw [Mealy.step_corec]; dsimp only [stepM]; rw [Cofree.Tree.head_corec]; rfl
      · rw [Mealy.step_corec]; dsimp only [stepM]; rw [Cofree.Tree.children_corec]; rfl
    · exact ⟨m, rfl, rfl⟩
  right_inv t := by
    let stepC : Mealy Q → (internalHom Q PFunctor.id.{v}).Obj (Mealy Q) := fun m' ↦
      ⟨({ fwd := fun _ ↦ PUnit.unit, bwd := fun c _ ↦ (m'.step c).1 } : Lens Q PFunctor.id.{v}),
        fun cu : Σ _ : Q.A, PUnit.{v + 1} ↦ (m'.step cu.1).2⟩
    let stepM : Cofree.Tree (internalHom Q PFunctor.id.{v}) →
        ∀ c : Q.A, Q.B c × Cofree.Tree (internalHom Q PFunctor.id.{v}) :=
      fun t' c ↦ ((t'.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit, t'.children ⟨c, PUnit.unit⟩)
    apply Cofree.Tree.bisim (fun t₁ t₂ ↦
      ∃ y, t₁ = Cofree.Tree.corec stepC (Mealy.corec stepM y) ∧ t₂ = y)
    · rintro _ y ⟨y, rfl, rfl⟩
      have hHead : (Cofree.Tree.corec stepC (Mealy.corec stepM y)).head = y.head := by
        rw [Cofree.Tree.head_corec]
        change ({ fwd := fun _ ↦ PUnit.unit, bwd := fun c _ ↦ _ } : Lens Q PFunctor.id.{v}) =
          (y.head : Lens Q PFunctor.id.{v})
        congr 1
      refine ⟨hHead, fun cu ↦ ?_⟩
      rcases cu with ⟨c, ⟨⟩⟩
      refine ⟨y.children ⟨c, PUnit.unit⟩, ?_, rfl⟩
      rw [Cofree.Tree.children_corec]
      rfl
    · exact ⟨t, rfl, rfl⟩

/-- Root lens of `Mealy.equivCofreePos Q m` extracts the one-step outputs of `m`. -/
@[simp, grind =] theorem Mealy.equivCofreePos_head (Q : _root_.PFunctor.{uC, uD}) (m : Mealy Q) :
    (Mealy.equivCofreePos.{uC, uD, v} Q m).head =
      { fwd := fun _ ↦ PUnit.unit, bwd := fun c _ ↦ (m.step c).1 } :=
  Cofree.Tree.head_corec _ m

/-- Child subtree of `Mealy.equivCofreePos Q m` at `(c, ())` corresponds to `(m.step c).2`. -/
@[simp, grind =] theorem Mealy.equivCofreePos_children (Q : _root_.PFunctor.{uC, uD}) (m : Mealy Q)
    (cu : (internalHom Q PFunctor.id.{v}).B (Mealy.equivCofreePos.{uC, uD, v} Q m).head) :
    (Mealy.equivCofreePos.{uC, uD, v} Q m).children cu =
      Mealy.equivCofreePos.{uC, uD, v} Q (m.step cu.1).2 := by
  let stepC : Mealy Q → (internalHom Q PFunctor.id.{v}).Obj (Mealy Q) := fun m' ↦
    ⟨({ fwd := fun _ ↦ PUnit.unit, bwd := fun c _ ↦ (m'.step c).1 } : Lens Q PFunctor.id.{v}),
      fun cu' : Σ _ : Q.A, PUnit.{v + 1} ↦ (m'.step cu'.1).2⟩
  exact Cofree.Tree.children_corec stepC m cu

/-- One-step transition of `(Mealy.equivCofreePos Q).symm t` on `c : Q.A`. -/
@[simp, grind =] theorem Mealy.equivCofreePos_symm_step (Q : _root_.PFunctor.{uC, uD})
    (t : Cofree.Tree (internalHom Q PFunctor.id.{v})) (c : Q.A) :
    ((Mealy.equivCofreePos.{uC, uD, v} Q).symm t).step c =
      ((t.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit,
        (Mealy.equivCofreePos.{uC, uD, v} Q).symm (t.children ⟨c, PUnit.unit⟩)) :=
  Mealy.step_corec _ t c

/-- Evaluate an interaction tree `x : Free Q E` against `t : Cofree.Tree [Q, id]`, returning the
final leaf value in `E` and the finite trace path in `t`. -/
@[expose]
def Free.evalCofreeHom {Q : _root_.PFunctor.{uC, uD}} {E : Type uE} :
    Free Q E → (t : Cofree.Tree (internalHom Q PFunctor.id.{v})) →
      E × Cofree.Path (internalHom Q PFunctor.id.{v}) t
  | .pure e, t => (e, Cofree.Path.root t)
  | .callBind c k, t =>
    let d := (t.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit
    let u : (internalHom Q PFunctor.id.{v}).B t.head := ⟨c, PUnit.unit⟩
    let res := Free.evalCofreeHom (k d) (t.children u)
    (res.1, Cofree.Path.step u res.2)

@[simp, grind =] lemma Free.evalCofreeHom_pure {Q : _root_.PFunctor.{uC, uD}} {E : Type uE} (e : E)
    (t : Cofree.Tree (internalHom Q PFunctor.id.{v})) :
    Free.evalCofreeHom (.pure e) t = (e, Cofree.Path.root t) := rfl

@[simp, grind =] lemma Free.evalCofreeHom_callBind {Q : _root_.PFunctor.{uC, uD}} {E : Type uE}
    (c : Q.A) (k : Q.B c → Free Q E) (t : Cofree.Tree (internalHom Q PFunctor.id.{v})) :
    Free.evalCofreeHom (.callBind c k) t =
      ((Free.evalCofreeHom (k ((t.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit))
        (t.children ⟨c, PUnit.unit⟩)).1,
        Cofree.Path.step (⟨c, PUnit.unit⟩ : (internalHom Q PFunctor.id.{v}).B t.head)
          (Free.evalCofreeHom (k ((t.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit))
            (t.children ⟨c, PUnit.unit⟩)).2) := rfl

/-- Evaluating `Free.actCofree x (cofreeObjPUnitEquiv.symm t)` along `internalHom.evalLens` and
`Free.collapseId` recovers `(Free.evalCofreeHom x t).1`. -/
theorem Free.collapseId_mapLens_evalLens_actCofree {Q : _root_.PFunctor.{uC, uD}} {E : Type uE}
    (x : Free Q E) (t : Cofree.Tree (internalHom Q PFunctor.id.{v})) :
    Free.collapseId (Free.mapLens (internalHom.evalLens Q PFunctor.id.{v})
      (Free.actCofree x ((cofreeObjPUnitEquiv.{max uC uD v, max uC v, w}).symm t))) =
      ((Free.evalCofreeHom x t).1, (PUnit.unit : PUnit.{w + 1})) := by
  induction x generalizing t with
  | pure _ => rfl
  | callBind c k ih =>
    simp only [Free.actCofree_callBind, Free.mapLens_callBind, internalHom.evalLens_fwd,
      internalHom.evalLens_bwd, Free.collapseId_callBind, Free.evalCofreeHom_callBind]
    exact ih ((t.head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit) (t.children ⟨c, PUnit.unit⟩)

private theorem Free.evalCofreeHom_equivCofreePos {Q : _root_.PFunctor.{uC, uD}} {E : Type uE}
    (x : Free Q E) (m : Mealy Q) :
    (Free.evalCofreeHom x (Mealy.equivCofreePos.{uC, uD, v} Q m)).1 = (Free.runMealy x m).1 ∧
      Cofree.Tree.subtree (Free.evalCofreeHom x (Mealy.equivCofreePos.{uC, uD, v} Q m)).2 =
        Mealy.equivCofreePos.{uC, uD, v} Q (Free.runMealy x m).2 := by
  induction x generalizing m with
  | pure _ => exact ⟨rfl, rfl⟩
  | callBind c k ih =>
    have hd : ((Mealy.equivCofreePos.{uC, uD, v} Q m).head : Lens Q PFunctor.id.{v}).bwd c
        PUnit.unit = (m.step c).1 := by rw [Mealy.equivCofreePos_head]
    have hc : (Mealy.equivCofreePos.{uC, uD, v} Q m).children ⟨c, PUnit.unit⟩ =
        Mealy.equivCofreePos.{uC, uD, v} Q (m.step c).2 :=
      Mealy.equivCofreePos_children Q m ⟨c, PUnit.unit⟩
    rw [Free.evalCofreeHom_callBind, Free.runMealy_callBind]
    dsimp only
    generalize
      ((Mealy.equivCofreePos.{uC, uD, v} Q m).head : Lens Q PFunctor.id.{v}).bwd c PUnit.unit =
        d at hd ⊢
    subst hd
    rw [Cofree.Tree.subtree_step, hc]
    exact ih (m.step c).1 (m.step c).2

/-- Curried co-Kleisli transpose `Impl.toCofreeTranspose f : Lens (Cofree [Q, id]) [P, id]` of
a Kleisli implementation `f : Impl P Q`. -/
@[expose]
def Impl.toCofreeTranspose {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    (f : Impl P Q) :
    Lens (Cofree (internalHom Q PFunctor.id.{v₁})) (internalHom P PFunctor.id.{v₂}) where
  fwd t := { fwd := fun _ ↦ PUnit.unit, bwd := fun a _ ↦ (Free.evalCofreeHom (f a) t).1 }
  bwd t au := (Free.evalCofreeHom (f au.1) t).2

@[simp, grind =] lemma Impl.toCofreeTranspose_fwd {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (f : Impl P Q)
    (t : Cofree.Tree (internalHom Q PFunctor.id.{v₁})) :
    (Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f).fwd t =
      { fwd := fun _ ↦ PUnit.unit, bwd := fun a _ ↦ (Free.evalCofreeHom (f a) t).1 } := rfl

@[simp, grind =] lemma Impl.toCofreeTranspose_bwd {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (f : Impl P Q)
    (t : Cofree.Tree (internalHom Q PFunctor.id.{v₁}))
    (au : (internalHom P PFunctor.id.{v₂}).B
      ((Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f).fwd t)) :
    (Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f).bwd t au =
      (Free.evalCofreeHom (f au.1) t).2 := rfl

/-- Characterization of `(Impl.toCofreeTranspose f).fwd` via the module action `Free.actCofree`
and internal hom evaluation `internalHom.evalLens`. -/
theorem Impl.toCofreeTranspose_fwd_bwd_eq_actCofree
    {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}} (f : Impl P Q)
    (t : Cofree.Tree (internalHom Q PFunctor.id.{v₁})) (a : P.A) :
    ((Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f).fwd t).bwd a PUnit.unit =
      (Free.collapseId (Free.mapLens (internalHom.evalLens Q PFunctor.id.{v₁})
        (Free.actCofree (f a)
          ((cofreeObjPUnitEquiv.{max uC uD v₁, max uC v₁, w}).symm t)))).1 := by
  rw [Impl.toCofreeTranspose_fwd, Free.collapseId_mapLens_evalLens_actCofree]

/-- Co-Kleisli extension along `Impl.toCofreeTranspose f` agrees with contravariant Mealy
execution `f.toMealy` under `Mealy.equivCofreePos`. -/
theorem Impl.coextend_transpose_fwd_eq_toMealy
    {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}} (f : Impl P Q) (m : Mealy Q) :
    (Mealy.equivCofreePos.{uA, uB, v₂} P).symm
      ((Cofree.coextend (Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f)).fwd
        (Mealy.equivCofreePos.{uC, uD, v₁} Q m)) =
      f.toMealy m := by
  have hTree : (Cofree.coextend (Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f)).fwd
      (Mealy.equivCofreePos.{uC, uD, v₁} Q m) =
      Mealy.equivCofreePos.{uA, uB, v₂} P (f.toMealy m) := by
    apply Cofree.Tree.bisim (fun t₁ t₂ ↦ ∃ m' : Mealy Q,
      t₁ = (Cofree.coextend (Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f)).fwd
        (Mealy.equivCofreePos.{uC, uD, v₁} Q m') ∧
      t₂ = Mealy.equivCofreePos.{uA, uB, v₂} P (f.toMealy m'))
    · rintro _ _ ⟨m', rfl, rfl⟩
      have hHead : ((Cofree.coextend (Impl.toCofreeTranspose.{uA, uB, uC, uD, v₁, v₂} f)).fwd
          (Mealy.equivCofreePos.{uC, uD, v₁} Q m')).head =
          (Mealy.equivCofreePos.{uA, uB, v₂} P (f.toMealy m')).head := by
        rw [Cofree.coextend_fwd_head, Impl.toCofreeTranspose_fwd, Mealy.equivCofreePos_head]
        change ({ fwd := fun _ ↦ PUnit.unit, bwd := _ } : Lens P PFunctor.id.{v₂}) =
          ({ fwd := fun _ ↦ PUnit.unit, bwd := _ } : Lens P PFunctor.id.{v₂})
        congr 1; funext a _u
        simp only [Impl.toMealy_step, (Free.evalCofreeHom_equivCofreePos (f a) m').1]
      refine ⟨hHead, fun au ↦ ⟨(Free.runMealy (f au.1) m').2, ?_, ?_⟩⟩
      · rw [Cofree.coextend_fwd_children, Impl.toCofreeTranspose_bwd,
          (Free.evalCofreeHom_equivCofreePos (f au.1) m').2]
      · rw [Mealy.equivCofreePos_children, Impl.toMealy_step]; rfl
    · exact ⟨m, rfl, rfl⟩
  rw [hTree, Equiv.symm_apply_apply]

end ActionAndMealySection

end PaperLib.PFunctor
