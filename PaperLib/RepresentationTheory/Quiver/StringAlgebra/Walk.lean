module

public import PaperLib.RepresentationTheory.Quiver.StringAlgebra.Monomial

/-!
# Quiver Walks, Generalized Walks, and Proper Prefixes of Paths

Undirected walks and generalized walks in a quiver `Q` modulo a two-sided ideal `I` of
`TauCeti.pathAlgebra k Q`, together with proper-prefix and initial/terminal arrow factorization
lemmas for `TauCeti.Quiver.TotalPath`:
1. Oriented walk steps `PaperLib.Quiver.WalkStep` (forward arrows `a ⟶ b` and formal inverses
   `b ⟶ a`), arrow walks `PaperLib.Quiver.Walk`, concatenation, formal inversion, path embedding,
   and contiguous subwalks (`PaperLib.Quiver.Walk.IsSubwalk`).
2. Generalized walk steps `PaperLib.Quiver.GeneralizedWalkStep` and generalized walks
   `PaperLib.Quiver.GeneralizedWalk` with steps in surviving paths `p : TauCeti.Quiver.TotalPath Q`
   outside `I` and their formal inverses, together with underlying arrow walks (`toWalk`).
3. Proper prefixes (`PaperLib.Quiver.TotalPath.IsProperPrefix`) and initial/terminal arrow
   decompositions for positive-length paths in `TauCeti.Quiver.TotalPath`.

## Main definitions

* `PaperLib.Quiver.WalkStep`, `PaperLib.Quiver.WalkStep.src`, `PaperLib.Quiver.WalkStep.tgt`,
  `PaperLib.Quiver.WalkStep.inv`
* `PaperLib.Quiver.Walk`, `PaperLib.Quiver.Walk.src`, `PaperLib.Quiver.Walk.tgt`,
  `PaperLib.Quiver.Walk.length`, `PaperLib.Quiver.Walk.ofStep`, `PaperLib.Quiver.Walk.comp`,
  `PaperLib.Quiver.Walk.inv`, `PaperLib.Quiver.Walk.ofPath`, `PaperLib.Quiver.Walk.IsSubwalk`
* `PaperLib.Quiver.GeneralizedWalkStep`, `PaperLib.Quiver.GeneralizedWalkStep.src`,
  `PaperLib.Quiver.GeneralizedWalkStep.tgt`, `PaperLib.Quiver.GeneralizedWalkStep.path`,
  `PaperLib.Quiver.GeneralizedWalkStep.inv`, `PaperLib.Quiver.GeneralizedWalkStep.toWalk`
* `PaperLib.Quiver.GeneralizedWalk`, `PaperLib.Quiver.GeneralizedWalk.src`,
  `PaperLib.Quiver.GeneralizedWalk.tgt`, `PaperLib.Quiver.GeneralizedWalk.length`,
  `PaperLib.Quiver.GeneralizedWalk.ofStep`, `PaperLib.Quiver.GeneralizedWalk.comp`,
  `PaperLib.Quiver.GeneralizedWalk.inv`, `PaperLib.Quiver.GeneralizedWalk.toWalk`
* `PaperLib.Quiver.TotalPath.IsProperPrefix`

## Main results

* `PaperLib.Quiver.WalkStep.inv_inv`, `PaperLib.Quiver.Walk.inv_comp`,
  `PaperLib.Quiver.Walk.inv_inv`, `PaperLib.Quiver.Walk.ofPath_comp`
* `PaperLib.Quiver.GeneralizedWalk.inv_comp`, `PaperLib.Quiver.GeneralizedWalk.toWalk_comp`
* `PaperLib.Quiver.TotalPath.isProperSubpath_of_isProperPrefix`,
  `PaperLib.Quiver.TotalPath.isProperPrefix_iff_length_lt`,
  `PaperLib.Quiver.TotalPath.eq_nil_of_isProperPrefix_ofHom`,
  `PaperLib.Quiver.TotalPath.exists_cons_of_length_pos`,
  `PaperLib.Quiver.TotalPath.exists_toPath_comp_of_length_pos`,
  `PaperLib.Quiver.TotalPath.exists_toPath_comp_of_firstArrow?_eq_some`,
  `PaperLib.Quiver.TotalPath.exists_cons_isPrefix_of_isProperPrefix`

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, LMS Student Texts 65, Cambridge
  University Press, 2006 (ISBN 978-0-521-58423-4).
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press, 1995
  (DOI: 10.1017/cbo9780511623608).
* M. C. R. Butler, C. M. Ringel, *Auslander–Reiten sequences with few middle terms and
  applications to string algebras*, Comm. Algebra 15 (1987), 145–179
  (DOI: 10.1080/00927878708823416).
* B. Wald, J. Waschbüsch, *Tame biserial algebras*, J. Algebra 95 (1985), 480–500
  (DOI: 10.1016/0021-8693(85)90119-x).
-/

public section

universe u v w

/-! ### Walks and generalized walks -/

namespace PaperLib.Quiver

open _root_.Quiver (Path)

section Walks

variable (Q : Type u) [_root_.Quiver.{v} Q]

/-- A single oriented step in a quiver `Q`: either a forward arrow `a ⟶ b` or a formal inverse
arrow `b ⟶ a`. -/
inductive WalkStep : Q → Q → Type v where
  | /-- A forward arrow step `e : a ⟶ b`. -/
    fwd {a b : Q} (e : a ⟶ b) : WalkStep a b
  | /-- A formal inverse arrow step `e : b ⟶ a` traversed from `a` to `b`. -/
    bwd {a b : Q} (e : b ⟶ a) : WalkStep a b

/-- A composable sequence of forward and backward arrow steps in a quiver `Q`. -/
inductive Walk : Q → Q → Type max u v where
  | /-- The stationary walk of length zero at a vertex `a`. -/
    nil {a : Q} : Walk a a
  | /-- Appending a step `s : WalkStep Q b c` to a walk `w : Walk Q a b`. -/
    cons {a b c : Q} (w : Walk a b) (s : WalkStep Q b c) : Walk a c

variable {Q}

namespace WalkStep

/-- The source vertex of a walk step. -/
def src {a b : Q} (_ : WalkStep Q a b) : Q := a

/-- The target vertex of a walk step. -/
def tgt {a b : Q} (_ : WalkStep Q a b) : Q := b

/-- Formal inverse of a walk step, swapping forward and backward orientation. -/
def inv {a b : Q} : WalkStep Q a b → WalkStep Q b a
  | .fwd e => .bwd e
  | .bwd e => .fwd e

/-- Defining equation for `PaperLib.Quiver.WalkStep.inv`. -/
theorem inv_def {a b : Q} (s : WalkStep Q a b) :
    s.inv = match s with | .fwd e => .bwd e | .bwd e => .fwd e := by cases s <;> rfl

/-- Inverting a forward step gives the corresponding backward step. -/
@[simp, grind =] theorem inv_fwd {a b : Q} (e : a ⟶ b) : (WalkStep.fwd e).inv = .bwd e := (rfl)

/-- Inverting a backward step gives the corresponding forward step. -/
@[simp, grind =] theorem inv_bwd {a b : Q} (e : b ⟶ a) : (WalkStep.bwd e).inv = .fwd e := (rfl)

/-- Step inversion is an involution. -/
@[simp, grind =] theorem inv_inv {a b : Q} : (s : WalkStep Q a b) → s.inv.inv = s
  | .fwd _ | .bwd _ => rfl

end WalkStep

namespace Walk

/-- The source vertex of a walk. -/
def src {a b : Q} (_ : Walk Q a b) : Q := a

/-- The target vertex of a walk. -/
def tgt {a b : Q} (_ : Walk Q a b) : Q := b

/-- The number of arrow steps in a walk. -/
def length {a b : Q} : Walk Q a b → ℕ
  | .nil => 0
  | .cons w _ => w.length + 1

/-- Defining equation for `PaperLib.Quiver.Walk.length`. -/
theorem length_def {a b : Q} (w : Walk Q a b) :
    w.length = match w with | .nil => 0 | .cons w' _ => w'.length + 1 := by cases w <;> rfl

/-- The stationary walk has length `0`. -/
@[simp, grind =] theorem length_nil (a : Q) : (Walk.nil : Walk Q a a).length = 0 := (rfl)

/-- Appending a step increases walk length by `1`. -/
@[simp, grind =] theorem length_cons {a b c : Q} (w : Walk Q a b) (s : WalkStep Q b c) :
    (w.cons s).length = w.length + 1 := (rfl)

/-- The single-step walk formed from `s : WalkStep Q a b`. -/
def ofStep {a b : Q} (s : WalkStep Q a b) : Walk Q a b := Walk.nil.cons s

/-- Defining equation for `PaperLib.Quiver.Walk.ofStep`. -/
theorem ofStep_def {a b : Q} (s : WalkStep Q a b) : ofStep s = Walk.nil.cons s := (rfl)

/-- A single-step walk has length `1`. -/
@[simp, grind =] theorem length_ofStep {a b : Q} (s : WalkStep Q a b) : (ofStep s).length = 1 :=
  (rfl)

/-- Diagrammatic concatenation of composable walks: `w₁.comp w₂` traverses `w₁` then `w₂`. -/
def comp {a b c : Q} : Walk Q a b → Walk Q b c → Walk Q a c
  | w, .nil => w
  | w, .cons w' s => (w.comp w').cons s

/-- Defining equation for `PaperLib.Quiver.Walk.comp`. -/
theorem comp_def {a b c : Q} (w₁ : Walk Q a b) (w₂ : Walk Q b c) :
    w₁.comp w₂ = match w₂ with | .nil => w₁ | .cons w' s => (w₁.comp w').cons s := by
  cases w₂ <;> rfl

/-- Concatenating with `Walk.nil` on the right is the identity. -/
@[simp, grind =] theorem comp_nil {a b : Q} (w : Walk Q a b) : w.comp Walk.nil = w := (rfl)

/-- Concatenating with `Walk.nil` on the left is the identity. -/
@[simp, grind =] theorem nil_comp {a b : Q} : (w : Walk Q a b) → Walk.nil.comp w = w
  | .nil => rfl
  | .cons w' s => congrArg (fun u => u.cons s) (nil_comp w')

/-- Appending a step on the right associates with walk concatenation. -/
@[simp, grind =] theorem comp_cons {a b c d : Q} (w₁ : Walk Q a b) (w₂ : Walk Q b c)
    (s : WalkStep Q c d) : w₁.comp (w₂.cons s) = (w₁.comp w₂).cons s := (rfl)

/-- Concatenation of walks is associative. -/
theorem comp_assoc {a b c d : Q} (w₁ : Walk Q a b) (w₂ : Walk Q b c) :
    (w₃ : Walk Q c d) → (w₁.comp w₂).comp w₃ = w₁.comp (w₂.comp w₃)
  | .nil => rfl
  | .cons w' s => congrArg (fun u => u.cons s) (comp_assoc w₁ w₂ w')

/-- Walk concatenation adds lengths. -/
@[simp, grind =] theorem length_comp {a b c : Q} (w₁ : Walk Q a b) :
    (w₂ : Walk Q b c) → (w₁.comp w₂).length = w₁.length + w₂.length
  | .nil => rfl
  | .cons w' _ => by simp [length_comp w₁ w', Nat.add_assoc]

/-- Formal inverse of a walk, reversing the step order and inverting each step. -/
def inv {a b : Q} : Walk Q a b → Walk Q b a
  | .nil => .nil
  | .cons w s => (ofStep s.inv).comp w.inv

/-- Defining equation for `PaperLib.Quiver.Walk.inv`. -/
theorem inv_def {a b : Q} (w : Walk Q a b) :
    w.inv = match w with | .nil => .nil | .cons w' s => (ofStep s.inv).comp w'.inv := by
  cases w <;> rfl

/-- The inverse of `Walk.nil` is `Walk.nil`. -/
@[simp, grind =] theorem inv_nil (a : Q) : (Walk.nil : Walk Q a a).inv = Walk.nil := (rfl)

/-- The inverse of `w.cons s` prepends `ofStep s.inv` before `w.inv`. -/
@[simp, grind =] theorem inv_cons {a b c : Q} (w : Walk Q a b) (s : WalkStep Q b c) :
    (w.cons s).inv = (ofStep s.inv).comp w.inv := (rfl)

/-- The inverse of a single-step walk `ofStep s` is `ofStep s.inv`. -/
@[simp, grind =] theorem inv_ofStep {a b : Q} (s : WalkStep Q a b) :
    (ofStep s).inv = ofStep s.inv := (rfl)

/-- Walk inversion reverses concatenation order. -/
@[simp, grind =] theorem inv_comp {a b c : Q} (w₁ : Walk Q a b) :
    (w₂ : Walk Q b c) → (w₁.comp w₂).inv = w₂.inv.comp w₁.inv
  | .nil => by simp
  | .cons w' s => by simp [inv_comp w₁ w', comp_assoc]

/-- Walk inversion is an involution. -/
@[simp, grind =] theorem inv_inv {a b : Q} : (w : Walk Q a b) → w.inv.inv = w
  | .nil => rfl
  | .cons w' s => by simp [inv_inv w', ofStep_def]

/-- Walk inversion preserves length. -/
@[simp, grind =] theorem length_inv {a b : Q} : (w : Walk Q a b) → w.inv.length = w.length
  | .nil => rfl
  | .cons w' s => by simp [length_inv w', Nat.add_comm]

/-- Embed a directed quiver path as a forward walk. -/
def ofPath {a b : Q} : Path a b → Walk Q a b
  | .nil => .nil
  | .cons p e => (ofPath p).cons (.fwd e)

/-- Defining equation for `PaperLib.Quiver.Walk.ofPath`. -/
theorem ofPath_def {a b : Q} (p : Path a b) :
    ofPath p = match p with | .nil => .nil | .cons q e => (ofPath q).cons (.fwd e) := by
  cases p <;> rfl

/-- `ofPath` sends `Path.nil` to `Walk.nil`. -/
@[simp, grind =] theorem ofPath_nil (a : Q) :
    ofPath (Path.nil : Path a a) = Walk.nil := (rfl)

/-- `ofPath` sends `p.cons e` to `(ofPath p).cons (.fwd e)`. -/
@[simp, grind =] theorem ofPath_cons {a b c : Q} (p : Path a b) (e : b ⟶ c) :
    ofPath (p.cons e) = (ofPath p).cons (.fwd e) := (rfl)

/-- `ofPath` preserves path concatenation. -/
@[simp, grind =] theorem ofPath_comp {a b c : Q} (p : Path a b) :
    (q : Path b c) → ofPath (p.comp q) = (ofPath p).comp (ofPath q)
  | .nil => rfl
  | .cons q' e => by simp [ofPath_comp p q']

/-- `ofPath` preserves length. -/
@[simp, grind =] theorem length_ofPath {a b : Q} :
    (p : Path a b) → (ofPath p).length = p.length
  | .nil => rfl
  | .cons p' _ => by simp [length_ofPath p']

/-- Contiguous subwalk relation: `w₁` is a subwalk of `w₂` if `w₂ = (p.comp w₁).comp q`. -/
def IsSubwalk {a b c d : Q} (w₁ : Walk Q a b) (w₂ : Walk Q c d) : Prop :=
  ∃ (p : Walk Q c a) (q : Walk Q b d), w₂ = (p.comp w₁).comp q

/-- Defining equation for `PaperLib.Quiver.Walk.IsSubwalk`. -/
theorem isSubwalk_def {a b c d : Q} (w₁ : Walk Q a b) (w₂ : Walk Q c d) :
    IsSubwalk w₁ w₂ = ∃ (p : Walk Q c a) (q : Walk Q b d), w₂ = (p.comp w₁).comp q := (rfl)

/-- `w₁` is a subwalk of `w₂` iff `w₂ = (p.comp w₁).comp q` for some walks `p, q`. -/
@[grind =] theorem isSubwalk_iff {a b c d : Q} {w₁ : Walk Q a b} {w₂ : Walk Q c d} :
    IsSubwalk w₁ w₂ ↔ ∃ (p : Walk Q c a) (q : Walk Q b d), w₂ = (p.comp w₁).comp q := Iff.rfl

/-- Reflexivity of `Walk.IsSubwalk`. -/
theorem IsSubwalk.refl {a b : Q} (w : Walk Q a b) : IsSubwalk w w := ⟨.nil, .nil, by simp⟩

/-- Transitivity of `Walk.IsSubwalk`. -/
theorem IsSubwalk.trans {a₁ b₁ a₂ b₂ a₃ b₃ : Q} {w₁ : Walk Q a₁ b₁} {w₂ : Walk Q a₂ b₂}
    {w₃ : Walk Q a₃ b₃} (h₁₂ : IsSubwalk w₁ w₂) (h₂₃ : IsSubwalk w₂ w₃) : IsSubwalk w₁ w₃ := by
  obtain ⟨p₁, q₁, rfl⟩ := h₁₂; obtain ⟨p₂, q₂, rfl⟩ := h₂₃
  exact ⟨p₂.comp p₁, q₁.comp q₂, by simp [comp_assoc]⟩

/-- Every subwalk has length at most that of the ambient walk. -/
theorem IsSubwalk.length_le {a b c d : Q} {w₁ : Walk Q a b} {w₂ : Walk Q c d}
    (h : IsSubwalk w₁ w₂) : w₁.length ≤ w₂.length := by
  obtain ⟨p, q, rfl⟩ := h; simp only [length_comp]; omega

/-- Walk inversion preserves the subwalk relation. -/
theorem IsSubwalk.inv {a b c d : Q} {w₁ : Walk Q a b} {w₂ : Walk Q c d}
    (h : IsSubwalk w₁ w₂) : IsSubwalk w₁.inv w₂.inv := by
  obtain ⟨p, q, rfl⟩ := h; exact ⟨q.inv, p.inv, by simp [comp_assoc]⟩

end Walk

end Walks

section GeneralizedWalks

open TauCeti

variable (k : Type w) (Q : Type u) [Semiring k] [_root_.Quiver.{v} Q] [Finite Q]
variable (I : Ideal (pathAlgebra k Q))

/-- A generalized walk step modulo an ideal `I`: either a surviving path `p : TotalPath Q`
(`ofPath p ∉ I`) traversed forward from `p.1` to `p.2.1`, or its formal inverse traversed from
`p.2.1` to `p.1`. -/
inductive GeneralizedWalkStep : Q → Q → Type max u v where
  | /-- Forward step along a surviving path `p` outside `I`. -/
    fwd (p : TauCeti.Quiver.TotalPath Q) (hp : (PathAlgebra.ofPath p : pathAlgebra k Q) ∉ I) :
      GeneralizedWalkStep p.1 p.2.1
  | /-- Formal inverse step along a surviving path `p` outside `I`. -/
    bwd (p : TauCeti.Quiver.TotalPath Q) (hp : (PathAlgebra.ofPath p : pathAlgebra k Q) ∉ I) :
      GeneralizedWalkStep p.2.1 p.1

/-- A composable sequence of generalized walk steps modulo `I`. -/
inductive GeneralizedWalk : Q → Q → Type max u v where
  | /-- The empty generalized walk at a vertex `a`. -/
    nil {a : Q} : GeneralizedWalk a a
  | /-- Appending a generalized step `s` to a generalized walk `w`. -/
    cons {a b c : Q} (w : GeneralizedWalk a b) (s : GeneralizedWalkStep k Q I b c) :
      GeneralizedWalk a c

variable {k Q I}

namespace GeneralizedWalkStep

/-- The source vertex of a generalized walk step. -/
def src {a b : Q} (_ : GeneralizedWalkStep k Q I a b) : Q := a

/-- The target vertex of a generalized walk step. -/
def tgt {a b : Q} (_ : GeneralizedWalkStep k Q I a b) : Q := b

/-- The underlying surviving path in `TotalPath Q` of a generalized walk step. -/
def path {a b : Q} : GeneralizedWalkStep k Q I a b → TauCeti.Quiver.TotalPath Q
  | .fwd p _ | .bwd p _ => p

/-- Proof that the underlying path of a generalized walk step lies outside `I`. -/
theorem notMem {a b : Q} :
    (s : GeneralizedWalkStep k Q I a b) → (PathAlgebra.ofPath s.path : pathAlgebra k Q) ∉ I
  | .fwd _ hp | .bwd _ hp => hp

/-- Formal inverse of a generalized walk step. -/
def inv {a b : Q} : GeneralizedWalkStep k Q I a b → GeneralizedWalkStep k Q I b a
  | .fwd p hp => .bwd p hp
  | .bwd p hp => .fwd p hp

/-- Defining equation for `PaperLib.Quiver.GeneralizedWalkStep.inv`. -/
theorem inv_def {a b : Q} (s : GeneralizedWalkStep k Q I a b) :
    s.inv = match s with | .fwd p hp => .bwd p hp | .bwd p hp => .fwd p hp := by cases s <;> rfl

/-- Inverting a forward generalized step yields the corresponding backward step. -/
@[simp, grind =] theorem inv_fwd (p : TauCeti.Quiver.TotalPath Q)
    (hp : (PathAlgebra.ofPath p : pathAlgebra k Q) ∉ I) :
    (GeneralizedWalkStep.fwd p hp).inv = .bwd p hp := (rfl)

/-- Inverting a backward generalized step yields the corresponding forward step. -/
@[simp, grind =] theorem inv_bwd (p : TauCeti.Quiver.TotalPath Q)
    (hp : (PathAlgebra.ofPath p : pathAlgebra k Q) ∉ I) :
    (GeneralizedWalkStep.bwd p hp).inv = .fwd p hp := (rfl)

/-- Generalized step inversion is an involution. -/
@[simp, grind =] theorem inv_inv {a b : Q} :
    (s : GeneralizedWalkStep k Q I a b) → s.inv.inv = s
  | .fwd _ _ | .bwd _ _ => rfl

/-- Underlying arrow walk of a generalized walk step. -/
def toWalk {a b : Q} : GeneralizedWalkStep k Q I a b → Walk Q a b
  | .fwd p _ => Walk.ofPath p.2.2
  | .bwd p _ => (Walk.ofPath p.2.2).inv

end GeneralizedWalkStep

namespace GeneralizedWalk

/-- The source vertex of a generalized walk. -/
def src {a b : Q} (_ : GeneralizedWalk k Q I a b) : Q := a

/-- The target vertex of a generalized walk. -/
def tgt {a b : Q} (_ : GeneralizedWalk k Q I a b) : Q := b

/-- The number of generalized steps in a generalized walk. -/
def length {a b : Q} : GeneralizedWalk k Q I a b → ℕ
  | .nil => 0
  | .cons w _ => w.length + 1

/-- Defining equation for `PaperLib.Quiver.GeneralizedWalk.length`. -/
theorem length_def {a b : Q} (w : GeneralizedWalk k Q I a b) :
    w.length = match w with | .nil => 0 | .cons w' _ => w'.length + 1 := by cases w <;> rfl

/-- The empty generalized walk has length `0`. -/
@[simp, grind =] theorem length_nil (a : Q) :
    (GeneralizedWalk.nil : GeneralizedWalk k Q I a a).length = 0 := (rfl)

/-- Appending a generalized step increases length by `1`. -/
@[simp, grind =] theorem length_cons {a b c : Q} (w : GeneralizedWalk k Q I a b)
    (s : GeneralizedWalkStep k Q I b c) : (w.cons s).length = w.length + 1 := (rfl)

/-- Single-step generalized walk formed from `s`. -/
def ofStep {a b : Q} (s : GeneralizedWalkStep k Q I a b) : GeneralizedWalk k Q I a b :=
  GeneralizedWalk.nil.cons s

/-- Defining equation for `PaperLib.Quiver.GeneralizedWalk.ofStep`. -/
theorem ofStep_def {a b : Q} (s : GeneralizedWalkStep k Q I a b) :
    ofStep s = GeneralizedWalk.nil.cons s := (rfl)

/-- A single-step generalized walk has length `1`. -/
@[simp, grind =] theorem length_ofStep {a b : Q} (s : GeneralizedWalkStep k Q I a b) :
    (ofStep s).length = 1 := (rfl)

/-- Diagrammatic concatenation of composable generalized walks. -/
def comp {a b c : Q} : GeneralizedWalk k Q I a b → GeneralizedWalk k Q I b c →
    GeneralizedWalk k Q I a c
  | w, .nil => w
  | w, .cons w' s => (w.comp w').cons s

/-- Defining equation for `PaperLib.Quiver.GeneralizedWalk.comp`. -/
theorem comp_def {a b c : Q} (w₁ : GeneralizedWalk k Q I a b) (w₂ : GeneralizedWalk k Q I b c) :
    w₁.comp w₂ = match w₂ with | .nil => w₁ | .cons w' s => (w₁.comp w').cons s := by
  cases w₂ <;> rfl

/-- Concatenating with `GeneralizedWalk.nil` on the right is the identity. -/
@[simp, grind =] theorem comp_nil {a b : Q} (w : GeneralizedWalk k Q I a b) :
    w.comp GeneralizedWalk.nil = w := (rfl)

/-- Concatenating with `GeneralizedWalk.nil` on the left is the identity. -/
@[simp, grind =] theorem nil_comp {a b : Q} :
    (w : GeneralizedWalk k Q I a b) → GeneralizedWalk.nil.comp w = w
  | .nil => rfl
  | .cons w' s => congrArg (fun u => u.cons s) (nil_comp w')

/-- Appending a step on the right associates with generalized walk concatenation. -/
@[simp, grind =] theorem comp_cons {a b c d : Q} (w₁ : GeneralizedWalk k Q I a b)
    (w₂ : GeneralizedWalk k Q I b c) (s : GeneralizedWalkStep k Q I c d) :
    w₁.comp (w₂.cons s) = (w₁.comp w₂).cons s := (rfl)

/-- Concatenation of generalized walks is associative. -/
theorem comp_assoc {a b c d : Q} (w₁ : GeneralizedWalk k Q I a b) (w₂ : GeneralizedWalk k Q I b c) :
    (w₃ : GeneralizedWalk k Q I c d) → (w₁.comp w₂).comp w₃ = w₁.comp (w₂.comp w₃)
  | .nil => rfl
  | .cons w' s => congrArg (fun u => u.cons s) (comp_assoc w₁ w₂ w')

/-- Generalized walk concatenation adds step lengths. -/
@[simp, grind =] theorem length_comp {a b c : Q} (w₁ : GeneralizedWalk k Q I a b) :
    (w₂ : GeneralizedWalk k Q I b c) → (w₁.comp w₂).length = w₁.length + w₂.length
  | .nil => rfl
  | .cons w' _ => by simp [length_comp w₁ w', Nat.add_assoc]

/-- Formal inverse of a generalized walk, reversing step order and inverting each step. -/
def inv {a b : Q} : GeneralizedWalk k Q I a b → GeneralizedWalk k Q I b a
  | .nil => .nil
  | .cons w s => (ofStep s.inv).comp w.inv

/-- Defining equation for `PaperLib.Quiver.GeneralizedWalk.inv`. -/
theorem inv_def {a b : Q} (w : GeneralizedWalk k Q I a b) :
    w.inv = match w with | .nil => .nil | .cons w' s => (ofStep s.inv).comp w'.inv := by
  cases w <;> rfl

/-- The inverse of `GeneralizedWalk.nil` is `GeneralizedWalk.nil`. -/
@[simp, grind =] theorem inv_nil (a : Q) :
    (GeneralizedWalk.nil : GeneralizedWalk k Q I a a).inv = GeneralizedWalk.nil := (rfl)

/-- The inverse of `w.cons s` prepends `ofStep s.inv` before `w.inv`. -/
@[simp, grind =] theorem inv_cons {a b c : Q} (w : GeneralizedWalk k Q I a b)
    (s : GeneralizedWalkStep k Q I b c) : (w.cons s).inv = (ofStep s.inv).comp w.inv := (rfl)

/-- The inverse of a single-step generalized walk `ofStep s` is `ofStep s.inv`. -/
@[simp, grind =] theorem inv_ofStep {a b : Q} (s : GeneralizedWalkStep k Q I a b) :
    (ofStep s).inv = ofStep s.inv := (rfl)

/-- Generalized walk inversion reverses concatenation order. -/
@[simp, grind =] theorem inv_comp {a b c : Q} (w₁ : GeneralizedWalk k Q I a b) :
    (w₂ : GeneralizedWalk k Q I b c) → (w₁.comp w₂).inv = w₂.inv.comp w₁.inv
  | .nil => by simp
  | .cons w' s => by simp [inv_comp w₁ w', comp_assoc]

/-- Generalized walk inversion is an involution. -/
@[simp, grind =] theorem inv_inv {a b : Q} : (w : GeneralizedWalk k Q I a b) → w.inv.inv = w
  | .nil => rfl
  | .cons w' s => by simp [inv_inv w', ofStep_def]

/-- Generalized walk inversion preserves step length. -/
@[simp, grind =] theorem length_inv {a b : Q} :
    (w : GeneralizedWalk k Q I a b) → w.inv.length = w.length
  | .nil => rfl
  | .cons w' s => by simp [length_inv w', Nat.add_comm]

/-- Underlying arrow walk obtained by expanding every generalized step into arrow steps. -/
def toWalk {a b : Q} : GeneralizedWalk k Q I a b → Walk Q a b
  | .nil => .nil
  | .cons w s => w.toWalk.comp s.toWalk

/-- Expanding `GeneralizedWalk.nil` gives `Walk.nil`. -/
@[simp, grind =] theorem toWalk_nil (a : Q) :
    (GeneralizedWalk.nil : GeneralizedWalk k Q I a a).toWalk = Walk.nil := (rfl)

/-- Expanding a concatenation concatenates the underlying arrow walks. -/
@[simp, grind =] theorem toWalk_comp {a b c : Q} (w₁ : GeneralizedWalk k Q I a b) :
    (w₂ : GeneralizedWalk k Q I b c) → (w₁.comp w₂).toWalk = w₁.toWalk.comp w₂.toWalk
  | .nil => by simp [toWalk]
  | .cons w' s => by simp [toWalk, toWalk_comp w₁ w', Walk.comp_assoc]

end GeneralizedWalk

end GeneralizedWalks

end PaperLib.Quiver

/-! ### Proper prefixes and decomposition helpers for `TotalPath` -/

namespace PaperLib.Quiver.TotalPath

open _root_.Quiver
open TauCeti.Quiver (TotalPath)
open TauCeti.Quiver.TotalPath

variable {V : Type u} [_root_.Quiver.{v} V]

/-- `IsProperPrefix r p` holds when `r` is a prefix of `p` and `r ≠ p`. -/
def IsProperPrefix (r p : TotalPath V) : Prop := IsPrefix r p ∧ r ≠ p

/-- Defining equation for `PaperLib.Quiver.TotalPath.IsProperPrefix`. -/
theorem isProperPrefix_def (r p : TotalPath V) :
    IsProperPrefix r p = (IsPrefix r p ∧ r ≠ p) := (rfl)

/-- `r` is a proper prefix of `p` iff `IsPrefix r p` and `r ≠ p`. -/
@[simp, grind =] theorem isProperPrefix_iff {r p : TotalPath V} :
    IsProperPrefix r p ↔ IsPrefix r p ∧ r ≠ p := Iff.rfl

/-- Every proper prefix is a proper subpath. -/
theorem isProperSubpath_of_isProperPrefix {r p : TotalPath V} (h : IsProperPrefix r p) :
    IsProperSubpath r p := isProperSubpath_iff.mpr ⟨isSubpath_of_isPrefix h.1, h.2⟩

/-- `r` is a proper prefix of `p` iff `IsPrefix r p` and `r.2.2.length < p.2.2.length`. -/
theorem isProperPrefix_iff_length_lt {r p : TotalPath V} :
    IsProperPrefix r p ↔ IsPrefix r p ∧ r.2.2.length < p.2.2.length :=
  ⟨fun h => ⟨h.1, (isProperSubpath_iff_length_lt.mp (isProperSubpath_of_isProperPrefix h)).2⟩,
    fun ⟨hp, hlt⟩ => ⟨hp, fun heq => Nat.ne_of_lt hlt (by rw [heq])⟩⟩

/-- Any proper prefix of a single-arrow path `ofHom a` is `nil v`. -/
theorem eq_nil_of_isProperPrefix_ofHom {v w : V} (a : v ⟶ w) {r : TotalPath V}
    (hr : IsProperPrefix r (ofHom a)) : r = nil v := by
  obtain ⟨hpre, hlt⟩ := isProperPrefix_iff_length_lt.mp hr
  obtain ⟨u, hu⟩ := isPrefix_iff.mp hpre
  have hlen := length_eq_add_of_mul?_eq_some hu
  rw [ofHom_def] at hlen hlt
  simp only [_root_.Quiver.Hom.toPath, _root_.Quiver.Path.length_cons,
    _root_.Quiver.Path.length_nil] at hlen hlt
  have hfst := fst_of_mul?_eq_some hu
  rw [ofHom_fst] at hfst
  rw [nil_def]
  exact eq_nil_iff.mpr ⟨hfst.symm, by omega⟩

/-- Factor a positive-length `TotalPath` as a prefix followed by its terminal arrow. -/
theorem exists_cons_of_length_pos {x : TotalPath V} (hx : 0 < x.2.2.length) :
    ∃ (z : V) (p' : Path x.1 z) (τ : z ⟶ x.2.1),
      x = ⟨x.1, x.2.1, p'.cons τ⟩ ∧ (ofHom τ).mul? ⟨x.1, z, p'⟩ = some x := by
  obtain ⟨a, b, p⟩ := x
  cases p with
  | nil => simp at hx
  | cons p' τ =>
    rename_i z
    refine ⟨z, p', τ, rfl, ?_⟩
    rw [ofHom_def, mul?_mk]; rfl

/-- Factor a positive-length `TotalPath` across its initial arrow. -/
theorem exists_toPath_comp_of_length_pos {x : TotalPath V} (hx : 0 < x.2.2.length) :
    ∃ (z : V) (a : x.1 ⟶ z) (q : Path z x.2.1),
      x = ⟨x.1, x.2.1, a.toPath.comp q⟩ ∧
        TotalPath.mul? ⟨z, x.2.1, q⟩ (ofHom a) = some x := by
  obtain ⟨s, t, p⟩ := x
  obtain ⟨z, a, q, rfl, -⟩ := p.length_ne_zero_iff_eq_comp.mp (Nat.ne_of_gt hx)
  refine ⟨z, a, q, rfl, ?_⟩
  rw [ofHom_def, mul?_mk]

/-- If `firstArrow? u = some ⟨v, w, a⟩`, then `u` starts at `v` with initial arrow `a`. -/
theorem exists_toPath_comp_of_firstArrow?_eq_some {u : TotalPath V} {v w : V} {a : v ⟶ w}
    (hu : firstArrow? u = some ⟨v, w, a⟩) :
    ∃ (_ : u.1 = v) (q : Path w u.2.1),
      u = ⟨v, u.2.1, a.toPath.comp q⟩ ∧
        TotalPath.mul? ⟨w, u.2.1, q⟩ (ofHom a) = some u := by
  have hpos : 0 < u.2.2.length := isSome_firstArrow?_iff.mp (by rw [hu]; rfl)
  obtain ⟨z, b, q, hu_eq, hmul⟩ := exists_toPath_comp_of_length_pos hpos
  have hfirst : firstArrow? u = some ⟨u.1, z, b⟩ := by
    conv_lhs => rw [hu_eq]
    rw [firstArrow?_mk, Path.firstArrow?_toPath_comp, Option.map_some]
  rw [hfirst, Option.some.injEq] at hu
  obtain ⟨rfl, h1⟩ := _root_.Quiver.Total.mk.inj hu
  obtain ⟨rfl, h2⟩ := h1
  obtain rfl := eq_of_heq h2
  exact ⟨rfl, q, hu_eq, hmul⟩

/-- Any proper prefix `r` of `p` extends by at least one arrow `b` inside `p`. -/
theorem exists_cons_isPrefix_of_isProperPrefix {r p : TotalPath V} (h : IsProperPrefix r p) :
    ∃ (z : V) (b : r.2.1 ⟶ z), IsPrefix ⟨r.1, z, r.2.2.cons b⟩ p := by
  obtain ⟨hpre, hlt⟩ := isProperPrefix_iff_length_lt.mp h
  obtain ⟨c, hc⟩ := isPrefix_iff.mp hpre
  have hlen := length_eq_add_of_mul?_eq_some hc
  obtain ⟨z, b, q', hc_eq, _⟩ := exists_toPath_comp_of_length_pos (by omega : 0 < c.2.2.length)
  obtain ⟨hrc, hp_eq⟩ := mul?_eq_some_iff.mp hc
  obtain ⟨sc, tc, pc⟩ := c
  obtain ⟨ar, br, pr⟩ := r
  dsimp only at hrc hp_eq hc_eq z b q'
  subst hrc
  refine ⟨z, b, isPrefix_iff.mpr ⟨⟨z, tc, q'⟩, ?_⟩⟩
  rw [mul?_mk, Option.some.injEq, hp_eq]
  obtain ⟨_, hpc⟩ := Sigma.mk.inj hc_eq
  obtain rfl : pc = b.toPath.comp q' := eq_of_heq (Sigma.mk.inj (eq_of_heq hpc)).2
  dsimp only
  exact congrArg (Sigma.mk ar) (congrArg (Sigma.mk tc)
    (_root_.Quiver.Path.comp_assoc pr b.toPath q'))

end PaperLib.Quiver.TotalPath
