/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.Parameterized
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The Degenerate Heisenberg Category

Over a commutative ring `R` and central charge `k : ℤ`, the **degenerate Heisenberg category**
`CategoryTheory.Heisenberg.DegenerateHeisenbergCat R k` is the strict `R`-linear monoidal
category presented by generating objects `E` (upward strand) and `F` (downward strand),
generating morphisms `dot : E ⟶ E`, `crossing : E ⊗ E ⟶ E ⊗ E`, `rightCup : 𝟙_ ⟶ F ⊗ E`,
`rightCap : E ⊗ F ⟶ 𝟙_`, and explicit matrix-inverse generators `leftCrossing`, `leftCup`,
and `leftCap` witnessing the inversion (Mackey) isomorphism between `E ⊗ F` and `F ⊗ E` up to
`|k|` copies of the monoidal unit.

This module constructs `DegenerateHeisenbergCat R k` as a quotient of formal `R`-linear monoidal
expressions `DegExpr R k` by the defining congruence relation `DegRel R k`, equips it with
`Category`, `Preadditive`, `CategoryTheory.Linear R`, `MonoidalCategory`, `MonoidalPreadditive`,
`MonoidalLinear R`, and `CategoryTheory.IsStrictMonoidal` instances, proves basic diagrammatic
consequences (reverse dot slide, dot sliding around the right cup and right cap, and additivity
of dot powers), and bridges the explicit matrix-inverse equations to `IsIso` of biproduct
morphisms in any preadditive category with finite biproducts. Categorical actions and symmetric
products are built directly on this presentation. All proofs use only standard Lean axioms.

## Main declarations

* `CategoryTheory.Heisenberg.StrandDir`, `CategoryTheory.Heisenberg.Obj`,
  `CategoryTheory.Heisenberg.E`, `CategoryTheory.Heisenberg.F`,
  `CategoryTheory.Heisenberg.unitObj`: strand orientations and object words.
* `CategoryTheory.Heisenberg.DegenerateHeisenbergCat`, `CategoryTheory.Heisenberg.DegGen`,
  `CategoryTheory.Heisenberg.DegExpr`, `CategoryTheory.Heisenberg.DegRel`: presented category,
  generators, formal `R`-linear monoidal expressions, and defining relations.
* `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.dot`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.crossing`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.rightCup`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.rightCap`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.rightCrossing`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.leftCrossing`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.leftCup`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.leftCap`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.dotPow`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.downDot`: generating and derived morphisms.
* `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.crossing_comp_dot_whiskerRight`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.rightCup_comp_downDot`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.dot_comp_rightCap`,
  `CategoryTheory.Heisenberg.DegenerateHeisenbergCat.dotPow_add`: algebraic consequences.
* `CategoryTheory.Heisenberg.isIso_biproduct_of_matrix_inv`,
  `CategoryTheory.Heisenberg.isIso_biproduct_lift_iff`,
  `CategoryTheory.Heisenberg.isIso_biproduct_desc_iff`: biproduct isomorphism bridge.
-/

public section

namespace CategoryTheory.Heisenberg

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w

/-! ### Strand orientations and object words -/

/-- Orientation of a generating strand in a Heisenberg or Kac–Moody monoidal category:
`up` represents the induction generator `E` and `down` represents the restriction generator `F`. -/
inductive StrandDir : Type where
  | up : StrandDir
  | down : StrandDir
  deriving DecidableEq

/-- Words of oriented strands indexing objects of strand-presented monoidal categories. -/
abbrev Obj : Type := List StrandDir

/-- The single upward strand object `E`. -/
abbrev E : Obj := [StrandDir.up]

/-- The single downward strand object `F`. -/
abbrev F : Obj := [StrandDir.down]

/-- The empty word representing the monoidal unit object. -/
abbrev unitObj : Obj := []

/-! ### Generators, formal expressions, and defining relations -/

/-- Generating morphisms of the degenerate Heisenberg category of central charge `k : ℤ`. -/
inductive DegGen (k : ℤ) : List StrandDir → List StrandDir → Type where
  /-- The upward dot endomorphism `E ⟶ E`. -/
  | dot : DegGen k [.up] [.up]
  /-- The upward crossing `E ⊗ E ⟶ E ⊗ E`. -/
  | crossing : DegGen k [.up, .up] [.up, .up]
  /-- The rightward cup (unit of the right adjunction `E ⊣ F`) `𝟙 ⟶ F ⊗ E`. -/
  | rightCup : DegGen k [] [.down, .up]
  /-- The rightward cap (counit of the right adjunction `E ⊣ F`) `E ⊗ F ⟶ 𝟙`. -/
  | rightCap : DegGen k [.up, .down] []
  /-- The inverse-matrix leftward crossing `F ⊗ E ⟶ E ⊗ F`. -/
  | leftCrossing : DegGen k [.down, .up] [.up, .down]
  /-- The `r`-th leftward cup `𝟙 ⟶ E ⊗ F` when `0 ≤ k`. -/
  | leftCup (hk : 0 ≤ k) (r : Fin k.toNat) : DegGen k [] [.up, .down]
  /-- The `r`-th leftward cap `F ⊗ E ⟶ 𝟙` when `k ≤ 0`. -/
  | leftCap (hk : k ≤ 0) (r : Fin (-k).toNat) : DegGen k [.down, .up] []

/-- Formal `R`-linear monoidal diagram expressions over the generators `DegGen k`. -/
inductive DegExpr (R : Type u) [CommRing R] (k : ℤ) :
    List StrandDir → List StrandDir → Type u where
  /-- A generating morphism. -/
  | gen {a b : List StrandDir} (g : DegGen k a b) : DegExpr R k a b
  /-- The identity expression on a strand word. -/
  | id (a : List StrandDir) : DegExpr R k a a
  /-- Vertical composition of expressions. -/
  | comp {a b c : List StrandDir} (f : DegExpr R k a b) (g : DegExpr R k b c) :
      DegExpr R k a c
  /-- Horizontal tensor product of expressions. -/
  | tensor {a b c d : List StrandDir} (f : DegExpr R k a b) (g : DegExpr R k c d) :
      DegExpr R k (a ++ c) (b ++ d)
  /-- The zero morphism expression. -/
  | zero (a b : List StrandDir) : DegExpr R k a b
  /-- Sum of two expressions. -/
  | add {a b : List StrandDir} (f g : DegExpr R k a b) : DegExpr R k a b
  /-- Negation of an expression. -/
  | neg {a b : List StrandDir} (f : DegExpr R k a b) : DegExpr R k a b
  /-- Scalar multiplication of an expression by `r : R`. -/
  | smul {a b : List StrandDir} (r : R) (f : DegExpr R k a b) : DegExpr R k a b

namespace DegExpr

variable {R : Type u} [CommRing R] {k : ℤ}

/-- Transport a formal expression along equalities of its source and target strand words. -/
def cast {a b a' b' : List StrandDir} (ha : a = a') (hb : b = b')
    (f : DegExpr R k a b) : DegExpr R k a' b' :=
  ha ▸ hb ▸ f

/-- Unfolding lemma for `DegExpr.cast`. -/
theorem cast_def {a b a' b' : List StrandDir} (ha : a = a') (hb : b = b')
    (f : DegExpr R k a b) : f.cast ha hb = ha ▸ hb ▸ f := by rfl

/-- `cast` along reflexive equalities is the identity. -/
@[simp]
theorem cast_rfl {a b : List StrandDir} (f : DegExpr R k a b) : f.cast rfl rfl = f := by rfl

/-- The `n`-fold power of the upward dot generator as a formal expression. -/
def dotPow : ℕ → DegExpr R k [.up] [.up]
  | 0 => .id [.up]
  | n + 1 => .comp (.gen .dot) (dotPow n)

/-- Zero-th dot power expression. -/
@[simp]
theorem dotPow_zero : (dotPow 0 : DegExpr R k [.up] [.up]) = .id [.up] := by rfl

/-- Successor dot power expression. -/
@[simp]
theorem dotPow_succ (n : ℕ) :
    (dotPow (n + 1) : DegExpr R k [.up] [.up]) = .comp (.gen .dot) (dotPow n) := by rfl

/-- Finite sum of formal expressions indexed by `Fin n`. -/
def finSum {a b : List StrandDir} :
    (n : ℕ) → (Fin n → DegExpr R k a b) → DegExpr R k a b
  | 0, _ => .zero a b
  | n + 1, f => .add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Empty finite sum expression. -/
@[simp]
theorem finSum_zero {a b : List StrandDir} (f : Fin 0 → DegExpr R k a b) :
    finSum 0 f = .zero a b := by rfl

/-- Recursive unfolding of `finSum` at `n + 1`. -/
@[simp]
theorem finSum_succ {a b : List StrandDir} (n : ℕ) (f : Fin (n + 1) → DegExpr R k a b) :
    finSum (n + 1) f = .add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)) := by rfl

/-- The rightward sideways crossing expression `E ⊗ F ⟶ F ⊗ E` defined as the mate of `crossing`
via `rightCup` and `rightCap`. -/
def rightCrossingExpr : DegExpr R k [.up, .down] [.down, .up] :=
  .comp (b := [.down, .up, .up, .down])
    (.comp (b := [.down, .up, .up, .down])
      (.tensor (.gen .rightCup) (.id [.up, .down]))
      (.tensor (.id [.down]) (.tensor (.gen .crossing) (.id [.down]))))
    (.tensor (.id [.down, .up]) (.gen .rightCap))

/-- Unfolding lemma for `rightCrossingExpr`. -/
theorem rightCrossingExpr_def :
    (rightCrossingExpr : DegExpr R k [.up, .down] [.down, .up]) =
      .comp (b := [.down, .up, .up, .down])
        (.comp (b := [.down, .up, .up, .down])
          (.tensor (.gen .rightCup) (.id [.up, .down]))
          (.tensor (.id [.down]) (.tensor (.gen .crossing) (.id [.down]))))
        (.tensor (.id [.down, .up]) (.gen .rightCap)) := by rfl

end DegExpr

/-- Defining relation on `DegExpr R k` imposing strict `R`-linear monoidal category axioms,
degenerate affine Hecke relations, right adjunction zigzags, and the central-charge `k`
inversion (Mackey) matrix relations. -/
inductive DegRel (R : Type u) [CommRing R] (k : ℤ) :
    ∀ {a b : List StrandDir}, DegExpr R k a b → DegExpr R k a b → Prop where
  | comp_left {a b c : List StrandDir} {f₁ f₂ : DegExpr R k a b} (g : DegExpr R k b c) :
      DegRel R k f₁ f₂ → DegRel R k (.comp f₁ g) (.comp f₂ g)
  | comp_right {a b c : List StrandDir} (f : DegExpr R k a b) {g₁ g₂ : DegExpr R k b c} :
      DegRel R k g₁ g₂ → DegRel R k (.comp f g₁) (.comp f g₂)
  | tensor_left {a₁ b₁ a₂ b₂ : List StrandDir} {f₁ f₂ : DegExpr R k a₁ b₁}
      (g : DegExpr R k a₂ b₂) :
      DegRel R k f₁ f₂ → DegRel R k (.tensor f₁ g) (.tensor f₂ g)
  | tensor_right {a₁ b₁ a₂ b₂ : List StrandDir} (f : DegExpr R k a₁ b₁)
      {g₁ g₂ : DegExpr R k a₂ b₂} :
      DegRel R k g₁ g₂ → DegRel R k (.tensor f g₁) (.tensor f g₂)
  | add_left {a b : List StrandDir} {f₁ f₂ : DegExpr R k a b} (g : DegExpr R k a b) :
      DegRel R k f₁ f₂ → DegRel R k (.add f₁ g) (.add f₂ g)
  | add_right {a b : List StrandDir} (f : DegExpr R k a b) {g₁ g₂ : DegExpr R k a b} :
      DegRel R k g₁ g₂ → DegRel R k (.add f g₁) (.add f g₂)
  | neg_congr {a b : List StrandDir} {f₁ f₂ : DegExpr R k a b} :
      DegRel R k f₁ f₂ → DegRel R k (.neg f₁) (.neg f₂)
  | smul_congr {a b : List StrandDir} (r : R) {f₁ f₂ : DegExpr R k a b} :
      DegRel R k f₁ f₂ → DegRel R k (.smul r f₁) (.smul r f₂)
  | add_assoc {a b : List StrandDir} (f g h : DegExpr R k a b) :
      DegRel R k (.add (.add f g) h) (.add f (.add g h))
  | zero_add {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.add (.zero a b) f) f
  | add_comm {a b : List StrandDir} (f g : DegExpr R k a b) :
      DegRel R k (.add f g) (.add g f)
  | neg_add_cancel {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.add (.neg f) f) (.zero a b)
  | one_smul {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.smul 1 f) f
  | mul_smul {a b : List StrandDir} (r s : R) (f : DegExpr R k a b) :
      DegRel R k (.smul (r * s) f) (.smul r (.smul s f))
  | smul_zero {a b : List StrandDir} (r : R) :
      DegRel R k (.smul r (.zero a b)) (.zero a b)
  | smul_add {a b : List StrandDir} (r : R) (f g : DegExpr R k a b) :
      DegRel R k (.smul r (.add f g)) (.add (.smul r f) (.smul r g))
  | add_smul {a b : List StrandDir} (r s : R) (f : DegExpr R k a b) :
      DegRel R k (.smul (r + s) f) (.add (.smul r f) (.smul s f))
  | zero_smul {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.smul 0 f) (.zero a b)
  | id_comp {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.comp (.id a) f) f
  | comp_id {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.comp f (.id b)) f
  | comp_assoc {a b c d : List StrandDir} (f : DegExpr R k a b) (g : DegExpr R k b c)
      (h : DegExpr R k c d) :
      DegRel R k (.comp (.comp f g) h) (.comp f (.comp g h))
  | add_comp {a b c : List StrandDir} (f g : DegExpr R k a b) (h : DegExpr R k b c) :
      DegRel R k (.comp (.add f g) h) (.add (.comp f h) (.comp g h))
  | comp_add {a b c : List StrandDir} (f : DegExpr R k a b) (g h : DegExpr R k b c) :
      DegRel R k (.comp f (.add g h)) (.add (.comp f g) (.comp f h))
  | smul_comp {a b c : List StrandDir} (r : R) (f : DegExpr R k a b) (g : DegExpr R k b c) :
      DegRel R k (.comp (.smul r f) g) (.smul r (.comp f g))
  | comp_smul {a b c : List StrandDir} (f : DegExpr R k a b) (r : R) (g : DegExpr R k b c) :
      DegRel R k (.comp f (.smul r g)) (.smul r (.comp f g))
  | id_tensor_id (a b : List StrandDir) :
      DegRel R k (.tensor (.id a) (.id b)) (.id (a ++ b))
  | interchange {a₁ b₁ c₁ a₂ b₂ c₂ : List StrandDir}
      (f₁ : DegExpr R k a₁ b₁) (f₂ : DegExpr R k b₁ c₁)
      (g₁ : DegExpr R k a₂ b₂) (g₂ : DegExpr R k b₂ c₂) :
      DegRel R k (.comp (.tensor f₁ g₁) (.tensor f₂ g₂))
        (.tensor (.comp f₁ f₂) (.comp g₁ g₂))
  | tensor_assoc {a₁ b₁ a₂ b₂ a₃ b₃ : List StrandDir}
      (f : DegExpr R k a₁ b₁) (g : DegExpr R k a₂ b₂) (h : DegExpr R k a₃ b₃) :
      DegRel R k (.tensor (.tensor f g) h)
        (DegExpr.cast (List.append_assoc a₁ a₂ a₃).symm (List.append_assoc b₁ b₂ b₃).symm
          (.tensor f (.tensor g h)))
  | tensor_unit_left {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.tensor (.id []) f) f
  | tensor_unit_right {a b : List StrandDir} (f : DegExpr R k a b) :
      DegRel R k (.tensor f (.id []))
        (DegExpr.cast (List.append_nil a).symm (List.append_nil b).symm f)
  | add_tensor {a₁ b₁ a₂ b₂ : List StrandDir} (f g : DegExpr R k a₁ b₁)
      (h : DegExpr R k a₂ b₂) :
      DegRel R k (.tensor (.add f g) h) (.add (.tensor f h) (.tensor g h))
  | tensor_add {a₁ b₁ a₂ b₂ : List StrandDir} (f : DegExpr R k a₁ b₁)
      (g h : DegExpr R k a₂ b₂) :
      DegRel R k (.tensor f (.add g h)) (.add (.tensor f g) (.tensor f h))
  | smul_tensor {a₁ b₁ a₂ b₂ : List StrandDir} (r : R) (f : DegExpr R k a₁ b₁)
      (g : DegExpr R k a₂ b₂) :
      DegRel R k (.tensor (.smul r f) g) (.smul r (.tensor f g))
  | tensor_smul {a₁ b₁ a₂ b₂ : List StrandDir} (f : DegExpr R k a₁ b₁) (r : R)
      (g : DegExpr R k a₂ b₂) :
      DegRel R k (.tensor f (.smul r g)) (.smul r (.tensor f g))
  | crossing_sq :
      DegRel R k (.comp (.gen .crossing) (.gen .crossing)) (.id [.up, .up])
  | braid :
      DegRel R k
        (.comp (b := [.up, .up, .up])
          (.comp (b := [.up, .up, .up])
            (.tensor (.gen .crossing) (.id [.up]))
            (.tensor (.id [.up]) (.gen .crossing)))
          (.tensor (.gen .crossing) (.id [.up])))
        (.comp (b := [.up, .up, .up])
          (.comp (b := [.up, .up, .up])
            (.tensor (.id [.up]) (.gen .crossing))
            (.tensor (.gen .crossing) (.id [.up])))
          (.tensor (.id [.up]) (.gen .crossing)))
  | dot_slide :
      DegRel R k
        (.comp (.tensor (.gen .dot) (.id [.up])) (.gen .crossing))
        (.add (.comp (.gen .crossing) (.tensor (.id [.up]) (.gen .dot))) (.id [.up, .up]))
  | right_zigzag_up :
      DegRel R k
        (.comp (b := [.up, .down, .up])
          (.tensor (.id [.up]) (.gen .rightCup)) (.tensor (.gen .rightCap) (.id [.up])))
        (.id [.up])
  | right_zigzag_down :
      DegRel R k
        (.comp (b := [.down, .up, .down])
          (.tensor (.gen .rightCup) (.id [.down])) (.tensor (.id [.down]) (.gen .rightCap)))
        (.id [.down])
  | inv_pos_EF (hk : 0 ≤ k) :
      DegRel R k
        (.add (.comp DegExpr.rightCrossingExpr (.gen .leftCrossing))
          (DegExpr.finSum k.toNat fun r =>
            .comp (.comp (.tensor (DegExpr.dotPow r.val) (.id [.down])) (.gen .rightCap))
              (.gen (.leftCup hk r))))
        (.id [.up, .down])
  | inv_pos_FE (hk : 0 ≤ k) :
      DegRel R k (.comp (.gen .leftCrossing) DegExpr.rightCrossingExpr) (.id [.down, .up])
  | inv_pos_cross_cap (hk : 0 ≤ k) (r : Fin k.toNat) :
      DegRel R k
        (.comp (.gen .leftCrossing)
          (.comp (.tensor (DegExpr.dotPow r.val) (.id [.down])) (.gen .rightCap)))
        (.zero [.down, .up] [])
  | inv_pos_cup_cross (hk : 0 ≤ k) (r : Fin k.toNat) :
      DegRel R k (.comp (.gen (.leftCup hk r)) DegExpr.rightCrossingExpr)
        (.zero [] [.down, .up])
  | inv_pos_cup_cap (hk : 0 ≤ k) (r s : Fin k.toNat) :
      DegRel R k
        (.comp (.gen (.leftCup hk r))
          (.comp (.tensor (DegExpr.dotPow s.val) (.id [.down])) (.gen .rightCap)))
        (if r = s then .id [] else .zero [] [])
  | inv_neg_FE (hk : k ≤ 0) :
      DegRel R k
        (.add (.comp (.gen .leftCrossing) DegExpr.rightCrossingExpr)
          (DegExpr.finSum (-k).toNat fun r =>
            .comp (.gen (.leftCap hk r))
              (.comp (.gen .rightCup) (.tensor (.id [.down]) (DegExpr.dotPow r.val)))))
        (.id [.down, .up])
  | inv_neg_EF (hk : k ≤ 0) :
      DegRel R k (.comp DegExpr.rightCrossingExpr (.gen .leftCrossing)) (.id [.up, .down])
  | inv_neg_cross_cap (hk : k ≤ 0) (r : Fin (-k).toNat) :
      DegRel R k (.comp DegExpr.rightCrossingExpr (.gen (.leftCap hk r)))
        (.zero [.up, .down] [])
  | inv_neg_cup_cross (hk : k ≤ 0) (r : Fin (-k).toNat) :
      DegRel R k
        (.comp (.comp (.gen .rightCup) (.tensor (.id [.down]) (DegExpr.dotPow r.val)))
          (.gen .leftCrossing))
        (.zero [] [.up, .down])
  | inv_neg_cup_cap (hk : k ≤ 0) (r s : Fin (-k).toNat) :
      DegRel R k
        (.comp (.comp (.gen .rightCup) (.tensor (.id [.down]) (DegExpr.dotPow r.val)))
          (.gen (.leftCap hk s)))
        (if r = s then .id [] else .zero [] [])

/-! ### The presented degenerate Heisenberg category -/

/-- Objects of the degenerate Heisenberg category of central charge `k : ℤ` over `R`, wrapping a
word `obj : List StrandDir` of oriented strands. -/
@[ext]
structure DegenerateHeisenbergCat (R : Type u) [CommRing R] (k : ℤ) : Type where of ::
  /-- The underlying word of strand orientations. -/
  obj : List StrandDir

namespace DegenerateHeisenbergCat

variable {R : Type u} [CommRing R] {k : ℤ}

/-- Extracting `obj` from `of w` recovers `w`. -/
@[simp]
theorem obj_of (w : List StrandDir) : (of w : DegenerateHeisenbergCat R k).obj = w := rfl

/-- Reconstructing `of X.obj` recovers `X`. -/
@[simp]
theorem of_obj (X : DegenerateHeisenbergCat R k) : of X.obj = X := rfl

/-- Category structure on `DegenerateHeisenbergCat R k`. -/
instance instCategory : Category.{u} (DegenerateHeisenbergCat R k) where
  Hom X Y := Quot (@DegRel R _ k X.obj Y.obj)
  id X := Quot.mk _ (.id X.obj)
  comp f g :=
    Quot.lift₂ (fun f' g' => Quot.mk _ (.comp f' g'))
      (fun f' _ _ h => Quot.sound (.comp_right f' h))
      (fun _ _ g' h => Quot.sound (.comp_left g' h)) f g
  id_comp f := by
    induction f using Quot.ind with | _ f' => exact Quot.sound (.id_comp f')
  comp_id f := by
    induction f using Quot.ind with | _ f' => exact Quot.sound (.comp_id f')
  assoc f g h := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    induction h using Quot.ind with | _ h' =>
    exact Quot.sound (.comp_assoc f' g' h')

/-- Preadditive structure on `DegenerateHeisenbergCat R k`. -/
instance instPreadditive : Preadditive (DegenerateHeisenbergCat R k) where
  homGroup X Y :=
    let _ : Add (X ⟶ Y) :=
      ⟨Quot.lift₂ (fun f' g' => Quot.mk _ (.add f' g'))
        (fun f' _ _ h => Quot.sound (.add_right f' h))
        (fun _ _ g' h => Quot.sound (.add_left g' h))⟩
    let _ : Zero (X ⟶ Y) := ⟨Quot.mk _ (.zero X.obj Y.obj)⟩
    let _ : Neg (X ⟶ Y) :=
      ⟨Quot.lift (fun f' => Quot.mk _ (.neg f'))
        (fun _ _ h => Quot.sound (.neg_congr h))⟩
    { add := (· + ·)
      zero := 0
      neg := (- ·)
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun f g h => by
        induction f using Quot.ind with | _ f' =>
        induction g using Quot.ind with | _ g' =>
        induction h using Quot.ind with | _ h' =>
        exact Quot.sound (.add_assoc f' g' h')
      zero_add := fun f => by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.zero_add f')
      add_zero := fun f => by
        induction f using Quot.ind with | _ f' =>
        exact (Quot.sound (.add_comm f' (.zero X.obj Y.obj))).trans (Quot.sound (.zero_add f'))
      add_comm := fun f g => by
        induction f using Quot.ind with | _ f' =>
        induction g using Quot.ind with | _ g' =>
        exact Quot.sound (.add_comm f' g')
      neg_add_cancel := fun f => by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.neg_add_cancel f') }
  add_comp _ _ _ f g h := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    induction h using Quot.ind with | _ h' =>
    exact Quot.sound (.add_comp f' g' h')
  comp_add _ _ _ f g h := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    induction h using Quot.ind with | _ h' =>
    exact Quot.sound (.comp_add f' g' h')

/-- `R`-linear category structure on `DegenerateHeisenbergCat R k`. -/
instance instLinear : CategoryTheory.Linear R (DegenerateHeisenbergCat R k) where
  homModule X Y :=
    { smul := fun r => Quot.lift (fun f' => Quot.mk _ (.smul r f'))
        (fun _ _ h => Quot.sound (.smul_congr r h))
      one_smul := fun f => by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.one_smul f')
      mul_smul := fun r s f => by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.mul_smul r s f')
      smul_zero := fun r => Quot.sound (.smul_zero r)
      smul_add := fun r f g => by
        induction f using Quot.ind with | _ f' =>
        induction g using Quot.ind with | _ g' =>
        exact Quot.sound (.smul_add r f' g')
      add_smul := fun r s f => by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.add_smul r s f')
      zero_smul := fun f => by
        induction f using Quot.ind with | _ f' => exact Quot.sound (.zero_smul f') }
  smul_comp _ _ _ r f g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.smul_comp r f' g')
  comp_smul _ _ _ f r g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.comp_smul f' r g')

/-- Quotient projection sending a formal expression to a morphism in `DegenerateHeisenbergCat`. -/
def homMk {a b : List StrandDir} (f : DegExpr R k a b) :
    (of a : DegenerateHeisenbergCat R k) ⟶ of b :=
  Quot.mk _ f

/-- Unfolding lemma for `homMk`. -/
theorem homMk_def {a b : List StrandDir} (f : DegExpr R k a b) :
    (homMk f : (of a : DegenerateHeisenbergCat R k) ⟶ of b) = Quot.mk _ f := by rfl

/-- Two formal expressions related by `DegRel` represent the same morphism. -/
theorem homMk_sound {a b : List StrandDir} {e₁ e₂ : DegExpr R k a b}
    (h : DegRel R k e₁ e₂) :
    (homMk e₁ : (of a : DegenerateHeisenbergCat R k) ⟶ of b) = homMk e₂ :=
  Quot.sound h

/-- `homMk` maps identity expressions to categorical identities. -/
@[simp]
theorem homMk_id (a : List StrandDir) :
    (homMk (.id a) : (of a : DegenerateHeisenbergCat R k) ⟶ of a) = 𝟙 (of a) := by rfl

/-- `homMk` preserves composition. -/
@[simp]
theorem homMk_comp {a b c : List StrandDir} (f : DegExpr R k a b) (g : DegExpr R k b c) :
    (homMk (.comp f g) : (of a : DegenerateHeisenbergCat R k) ⟶ of c) =
      homMk f ≫ homMk g := by rfl

/-- `homMk` preserves zero morphisms. -/
@[simp]
theorem homMk_zero (a b : List StrandDir) :
    (homMk (.zero a b) : (of a : DegenerateHeisenbergCat R k) ⟶ of b) = 0 := by rfl

/-- `homMk` preserves addition. -/
@[simp]
theorem homMk_add {a b : List StrandDir} (f g : DegExpr R k a b) :
    (homMk (.add f g) : (of a : DegenerateHeisenbergCat R k) ⟶ of b) =
      homMk f + homMk g := by rfl

/-- `homMk` preserves negation. -/
@[simp]
theorem homMk_neg {a b : List StrandDir} (f : DegExpr R k a b) :
    (homMk (.neg f) : (of a : DegenerateHeisenbergCat R k) ⟶ of b) = -homMk f := by rfl

/-- `homMk` preserves scalar multiplication. -/
@[simp]
theorem homMk_smul {a b : List StrandDir} (r : R) (f : DegExpr R k a b) :
    (homMk (.smul r f) : (of a : DegenerateHeisenbergCat R k) ⟶ of b) = r • homMk f := by rfl

/-- `homMk` sends formal `finSum` expressions to `Finset.sum` in the quotient hom module. -/
@[simp]
theorem homMk_finSum {a b : List StrandDir} (n : ℕ) (f : Fin n → DegExpr R k a b) :
    (homMk (DegExpr.finSum n f) : (of a : DegenerateHeisenbergCat R k) ⟶ of b) =
      ∑ r : Fin n, homMk (f r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [DegExpr.finSum_succ, homMk_add, ih, Fin.sum_univ_castSucc]

/-- Lift a relation-respecting map on formal expressions to morphisms in
`DegenerateHeisenbergCat R k`. -/
def homLift {α : Sort*} {X Y : DegenerateHeisenbergCat R k}
    (f : DegExpr R k X.obj Y.obj → α)
    (hf : ∀ g₁ g₂, DegRel R k g₁ g₂ → f g₁ = f g₂) : (X ⟶ Y) → α :=
  Quot.lift f hf

/-- Unfolding lemma for `homLift`. -/
theorem homLift_def {α : Sort*} {X Y : DegenerateHeisenbergCat R k}
    (f : DegExpr R k X.obj Y.obj → α)
    (hf : ∀ g₁ g₂, DegRel R k g₁ g₂ → f g₁ = f g₂) :
    homLift f hf = Quot.lift f hf := by rfl

/-- Evaluating `homLift` on `homMk e` returns `f e`. -/
@[simp]
theorem homLift_homMk {α : Sort*} {a b : List StrandDir}
    (f : DegExpr R k a b → α)
    (hf : ∀ g₁ g₂, DegRel R k g₁ g₂ → f g₁ = f g₂)
    (e : DegExpr R k a b) :
    homLift (X := of a) (Y := of b) f hf (homMk e) = f e := by rfl

/-- Induction principle for morphisms in `DegenerateHeisenbergCat R k`. -/
theorem hom_ind {X Y : DegenerateHeisenbergCat R k} {motive : (X ⟶ Y) → Prop}
    (h : ∀ e : DegExpr R k X.obj Y.obj, motive (homMk e)) (f : X ⟶ Y) : motive f :=
  Quot.ind h f

/-- Binary induction principle for pairs of morphisms in `DegenerateHeisenbergCat R k`. -/
theorem hom_ind₂ {X₁ Y₁ X₂ Y₂ : DegenerateHeisenbergCat R k}
    {motive : (X₁ ⟶ Y₁) → (X₂ ⟶ Y₂) → Prop}
    (h : ∀ (e₁ : DegExpr R k X₁.obj Y₁.obj) (e₂ : DegExpr R k X₂.obj Y₂.obj),
      motive (homMk e₁) (homMk e₂))
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : motive f g := by
  induction f using Quot.ind with | _ e₁ =>
  induction g using Quot.ind with | _ e₂ =>
  exact h e₁ e₂

private theorem homMk_cast {a b a' b' : List StrandDir} (ha : a = a') (hb : b = b')
    (f : DegExpr R k a b) :
    (homMk (f.cast ha hb) : (of a' : DegenerateHeisenbergCat R k) ⟶ of b') =
      eqToHom (congrArg of ha.symm) ≫ homMk f ≫ eqToHom (congrArg of hb) := by
  subst ha hb
  simp

/-- Horizontal tensor product of morphisms in `DegenerateHeisenbergCat R k`. -/
def tensorHomQ {X₁ Y₁ X₂ Y₂ : DegenerateHeisenbergCat R k}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (of (X₁.obj ++ X₂.obj) : DegenerateHeisenbergCat R k) ⟶ of (Y₁.obj ++ Y₂.obj) :=
  Quot.lift₂ (fun f' g' => Quot.mk _ (.tensor f' g'))
    (fun f' _ _ h => Quot.sound (.tensor_right f' h))
    (fun _ _ g' h => Quot.sound (.tensor_left g' h)) f g

private theorem tensorHomQ_eqToHom_id {X X' Y : DegenerateHeisenbergCat R k} (h : X = X') :
    tensorHomQ (eqToHom h) (𝟙 Y) =
      eqToHom (congrArg (fun Z : DegenerateHeisenbergCat R k => of (Z.obj ++ Y.obj)) h) := by
  subst h
  exact Quot.sound (.id_tensor_id X.obj Y.obj)

private theorem tensorHomQ_id_eqToHom {X Y Y' : DegenerateHeisenbergCat R k} (h : Y = Y') :
    tensorHomQ (𝟙 X) (eqToHom h) =
      eqToHom (congrArg (fun Z : DegenerateHeisenbergCat R k => of (X.obj ++ Z.obj)) h) := by
  subst h
  exact Quot.sound (.id_tensor_id X.obj Y.obj)

/-- Strict monoidal category structure on `DegenerateHeisenbergCat R k`. -/
instance instMonoidalCategory : MonoidalCategory (DegenerateHeisenbergCat R k) :=
  let _ : MonoidalCategoryStruct (DegenerateHeisenbergCat R k) :=
    { tensorObj := fun X Y => of (X.obj ++ Y.obj)
      tensorUnit := of []
      tensorHom := fun f g => tensorHomQ f g
      whiskerLeft := fun X _ _ f => tensorHomQ (𝟙 X) f
      whiskerRight := fun f Y => tensorHomQ f (𝟙 Y)
      associator := fun X Y Z => eqToIso (congrArg of (List.append_assoc X.obj Y.obj Z.obj))
      leftUnitor := fun X => eqToIso (congrArg of (List.nil_append X.obj))
      rightUnitor := fun X => eqToIso (congrArg of (List.append_nil X.obj)) }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by intro X Y; exact Quot.sound (.id_tensor_id X.obj Y.obj))
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      induction f₁ using Quot.ind with | _ f₁' =>
      induction g₁ using Quot.ind with | _ g₁' =>
      induction f₂ using Quot.ind with | _ f₂' =>
      induction g₂ using Quot.ind with | _ g₂' =>
      exact Quot.sound (.interchange f₁' g₁' f₂' g₂'))
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      induction f₁ using Quot.ind with | _ f₁' =>
      induction f₂ using Quot.ind with | _ f₂' =>
      induction f₃ using Quot.ind with | _ f₃' =>
      change homMk (.tensor (.tensor f₁' f₂') f₃') ≫
          eqToHom (congrArg of (List.append_assoc Y₁.obj Y₂.obj Y₃.obj)) =
        eqToHom (congrArg of (List.append_assoc X₁.obj X₂.obj X₃.obj)) ≫
          homMk (.tensor f₁' (.tensor f₂' f₃'))
      rw [homMk_sound (.tensor_assoc f₁' f₂' f₃'), homMk_cast]
      simp)
    (leftUnitor_naturality := fun f => by
      induction f using Quot.ind with | _ f' =>
      change homMk (.tensor (.id []) f') ≫ eqToHom rfl = eqToHom rfl ≫ homMk f'
      rw [homMk_sound (.tensor_unit_left f')]
      simp)
    (rightUnitor_naturality := fun {X Y} f => by
      induction f using Quot.ind with | _ f' =>
      change homMk (.tensor f' (.id [])) ≫ eqToHom (congrArg of (List.append_nil Y.obj)) =
        eqToHom (congrArg of (List.append_nil X.obj)) ≫ homMk f'
      rw [homMk_sound (.tensor_unit_right f'), homMk_cast]
      simp)
    (pentagon := fun W X Y Z => by
      change tensorHomQ (eqToHom (congrArg of (List.append_assoc W.obj X.obj Y.obj))) (𝟙 Z) ≫
          eqToHom (congrArg of (List.append_assoc W.obj (X.obj ++ Y.obj) Z.obj)) ≫
          tensorHomQ (𝟙 W) (eqToHom (congrArg of (List.append_assoc X.obj Y.obj Z.obj))) =
        eqToHom (congrArg of (List.append_assoc (W.obj ++ X.obj) Y.obj Z.obj)) ≫
          eqToHom (congrArg of (List.append_assoc W.obj X.obj (Y.obj ++ Z.obj)))
      rw [tensorHomQ_eqToHom_id, tensorHomQ_id_eqToHom]
      simp)
    (triangle := fun X Y => by
      change eqToHom (congrArg of (List.append_assoc X.obj [] Y.obj)) ≫
          tensorHomQ (𝟙 X) (eqToHom (congrArg of (List.nil_append Y.obj))) =
        tensorHomQ (eqToHom (congrArg of (List.append_nil X.obj))) (𝟙 Y)
      rw [tensorHomQ_id_eqToHom, tensorHomQ_eqToHom_id]
      simp)

/-- The tensor product on objects concatenates underlying strand words. -/
@[simp]
theorem tensorObj_obj (X Y : DegenerateHeisenbergCat R k) :
    (X ⊗ Y).obj = X.obj ++ Y.obj := rfl

/-- The monoidal unit has the empty strand word. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (DegenerateHeisenbergCat R k)).obj = [] := rfl

/-- Unfolding lemma for `tensorHomQ`. -/
theorem tensorHomQ_def {X₁ Y₁ X₂ Y₂ : DegenerateHeisenbergCat R k}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorHomQ f g = f ⊗ₘ g := rfl

/-- `homMk` preserves tensor products of morphisms. -/
@[simp]
theorem homMk_tensor {a₁ b₁ a₂ b₂ : List StrandDir}
    (f : DegExpr R k a₁ b₁) (g : DegExpr R k a₂ b₂) :
    (homMk (.tensor f g) : (of (a₁ ++ a₂) : DegenerateHeisenbergCat R k) ⟶ of (b₁ ++ b₂)) =
      (homMk f : of a₁ ⟶ of b₁) ⊗ₘ (homMk g : of a₂ ⟶ of b₂) := by rfl

/-- Monoidal preadditive structure on `DegenerateHeisenbergCat R k`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (DegenerateHeisenbergCat R k) where
  whiskerLeft_zero {X Y Z} := by
    have h0 : (0 : Y ⟶ Z) = (0 : R) • (0 : Y ⟶ Z) := by simp
    change tensorHomQ (𝟙 X) (0 : Y ⟶ Z) = 0
    rw [h0]
    exact (Quot.sound (.tensor_smul (.id X.obj) 0 (.zero Y.obj Z.obj))).trans
      (Quot.sound (.zero_smul _))
  zero_whiskerRight {X Y Z} := by
    have h0 : (0 : Y ⟶ Z) = (0 : R) • (0 : Y ⟶ Z) := by simp
    change tensorHomQ (0 : Y ⟶ Z) (𝟙 X) = 0
    rw [h0]
    exact (Quot.sound (.smul_tensor 0 (.zero Y.obj Z.obj) (.id X.obj))).trans
      (Quot.sound (.zero_smul _))
  whiskerLeft_add {X _ _} f g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.tensor_add (.id X.obj) f' g')
  add_whiskerRight {X _ _} f g := by
    induction f using Quot.ind with | _ f' =>
    induction g using Quot.ind with | _ g' =>
    exact Quot.sound (.add_tensor f' g' (.id X.obj))

/-- `R`-linear monoidal structure on `DegenerateHeisenbergCat R k`. -/
instance instMonoidalLinear : MonoidalLinear R (DegenerateHeisenbergCat R k) where
  whiskerLeft_smul X _ _ r f := by
    induction f using Quot.ind with | _ f' =>
    exact Quot.sound (.tensor_smul (.id X.obj) r f')
  smul_whiskerRight r _ _ f X := by
    induction f using Quot.ind with | _ f' =>
    exact Quot.sound (.smul_tensor r f' (.id X.obj))

/-- `DegenerateHeisenbergCat R k` is a strict monoidal category. -/
instance instIsStrictMonoidal : IsStrictMonoidal (DegenerateHeisenbergCat R k) where
  tensorObj_assoc X Y Z := congrArg of (List.append_assoc X.obj Y.obj Z.obj)
  tensorUnit_tensorObj X := congrArg of (List.nil_append X.obj)
  tensorObj_tensorUnit X := congrArg of (List.append_nil X.obj)
  associator_eq_eqToIso _ _ _ := rfl
  leftUnitor_eq_eqToIso _ := rfl
  rightUnitor_eq_eqToIso _ := rfl

/-! ### Generating and derived morphisms in `DegenerateHeisenbergCat R k` -/

/-- The upward generating object `E` in `DegenerateHeisenbergCat R k`. -/
abbrev objE : DegenerateHeisenbergCat R k := of E

/-- The downward generating object `F` in `DegenerateHeisenbergCat R k`. -/
abbrev objF : DegenerateHeisenbergCat R k := of F

/-- The generating objects `objE` and `objF` are distinct. -/
theorem objE_ne_objF : (objE : DegenerateHeisenbergCat R k) ≠ objF := by
  intro h
  have := congrArg obj h
  simp [E, F] at this

/-- The generating object `objE` is distinct from the monoidal unit. -/
theorem objE_ne_tensorUnit :
    (objE : DegenerateHeisenbergCat R k) ≠ 𝟙_ (DegenerateHeisenbergCat R k) := by
  intro h
  have := congrArg obj h
  simp [E] at this

/-- Iterated endomorphism power `x^n` in any category, defined recursively via composition. -/
def dotPowOf {D : Type v} [Category.{w} D] {X : D} (x : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => x ≫ dotPowOf x n

/-- Zero-th power of an endomorphism is the identity. -/
@[simp]
theorem dotPowOf_zero {D : Type v} [Category.{w} D] {X : D} (x : X ⟶ X) :
    dotPowOf x 0 = 𝟙 X := by rfl

/-- Successor power of an endomorphism. -/
@[simp]
theorem dotPowOf_succ {D : Type v} [Category.{w} D] {X : D} (x : X ⟶ X) (n : ℕ) :
    dotPowOf x (n + 1) = x ≫ dotPowOf x n := by rfl

/-- First power of an endomorphism. -/
theorem dotPowOf_one {D : Type v} [Category.{w} D] {X : D} (x : X ⟶ X) :
    dotPowOf x 1 = x := Category.comp_id x

/-- Powers of an endomorphism satisfy the additive exponent law `x^{m + n} = x^m ≫ x^n`. -/
theorem dotPowOf_add {D : Type v} [Category.{w} D] {X : D} (x : X ⟶ X) (m n : ℕ) :
    dotPowOf x (m + n) = dotPowOf x m ≫ dotPowOf x n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, dotPowOf_succ, dotPowOf_succ, ih, Category.assoc]

/-- The upward dot endomorphism `E ⟶ E` in `DegenerateHeisenbergCat R k`. -/
def dot : (objE : DegenerateHeisenbergCat R k) ⟶ objE :=
  homMk (.gen .dot)

/-- Unfolding lemma for `dot`. -/
theorem dot_def :
    (dot : (objE : DegenerateHeisenbergCat R k) ⟶ objE) = homMk (.gen .dot) := by rfl

/-- The upward crossing `E ⊗ E ⟶ E ⊗ E` in `DegenerateHeisenbergCat R k`. -/
def crossing : (objE ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objE :=
  homMk (.gen .crossing)

/-- Unfolding lemma for `crossing`. -/
theorem crossing_def :
    (crossing : (objE ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objE) =
      homMk (.gen .crossing) := by rfl

/-- The rightward cup `𝟙 ⟶ F ⊗ E` in `DegenerateHeisenbergCat R k`. -/
def rightCup : 𝟙_ (DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE :=
  homMk (.gen .rightCup)

/-- Unfolding lemma for `rightCup`. -/
theorem rightCup_def :
    (rightCup : 𝟙_ (DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) =
      homMk (.gen .rightCup) := by rfl

/-- The rightward cap `E ⊗ F ⟶ 𝟙` in `DegenerateHeisenbergCat R k`. -/
def rightCap : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ 𝟙_ (DegenerateHeisenbergCat R k) :=
  homMk (.gen .rightCap)

/-- Unfolding lemma for `rightCap`. -/
theorem rightCap_def :
    (rightCap : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ 𝟙_ (DegenerateHeisenbergCat R k)) =
      homMk (.gen .rightCap) := by rfl

/-- The rightward sideways crossing `E ⊗ F ⟶ F ⊗ E` in `DegenerateHeisenbergCat R k`. -/
def rightCrossing : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE :=
  homMk DegExpr.rightCrossingExpr

/-- Unfolding lemma for `rightCrossing`. -/
theorem rightCrossing_def :
    (rightCrossing : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) =
      homMk DegExpr.rightCrossingExpr := by rfl

/-- The leftward sideways crossing `F ⊗ E ⟶ E ⊗ F` in `DegenerateHeisenbergCat R k`. -/
def leftCrossing : (objF ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF :=
  homMk (.gen .leftCrossing)

/-- Unfolding lemma for `leftCrossing`. -/
theorem leftCrossing_def :
    (leftCrossing : (objF ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) =
      homMk (.gen .leftCrossing) := by rfl

/-- The `r`-th leftward cup `𝟙 ⟶ E ⊗ F` in `DegenerateHeisenbergCat R k` for `0 ≤ k`. -/
def leftCup (hk : 0 ≤ k) (r : Fin k.toNat) :
    𝟙_ (DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF :=
  homMk (.gen (.leftCup hk r))

/-- Unfolding lemma for `leftCup`. -/
theorem leftCup_def (hk : 0 ≤ k) (r : Fin k.toNat) :
    (leftCup hk r : 𝟙_ (DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) =
      homMk (.gen (.leftCup hk r)) := by rfl

/-- The `r`-th leftward cap `F ⊗ E ⟶ 𝟙` in `DegenerateHeisenbergCat R k` for `k ≤ 0`. -/
def leftCap (hk : k ≤ 0) (r : Fin (-k).toNat) :
    (objF ⊗ objE : DegenerateHeisenbergCat R k) ⟶ 𝟙_ (DegenerateHeisenbergCat R k) :=
  homMk (.gen (.leftCap hk r))

/-- Unfolding lemma for `leftCap`. -/
theorem leftCap_def (hk : k ≤ 0) (r : Fin (-k).toNat) :
    (leftCap hk r : (objF ⊗ objE : DegenerateHeisenbergCat R k) ⟶
      𝟙_ (DegenerateHeisenbergCat R k)) = homMk (.gen (.leftCap hk r)) := by rfl

/-- The `n`-th power of the upward dot endomorphism in `DegenerateHeisenbergCat R k`. -/
abbrev dotPow (n : ℕ) : (objE : DegenerateHeisenbergCat R k) ⟶ objE :=
  dotPowOf dot n

/-- `homMk` sends `DegExpr.dotPow n` to `dotPow n`. -/
@[simp]
theorem homMk_dotPow (n : ℕ) :
    (homMk (DegExpr.dotPow n) : (objE : DegenerateHeisenbergCat R k) ⟶ objE) = dotPow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DegExpr.dotPow_succ, homMk_comp, ih]
    dsimp only [dotPow]
    rw [dotPowOf_succ, dot_def]

/-- Additivity of dot powers: `dotPow (m + n) = dotPow m ≫ dotPow n`. -/
theorem dotPow_add (m n : ℕ) :
    (dotPow (m + n) : (objE : DegenerateHeisenbergCat R k) ⟶ objE) = dotPow m ≫ dotPow n :=
  dotPowOf_add dot m n

/-- The downward dot endomorphism `F ⟶ F`, defined as the right mate of `dot` via `rightCup`
and `rightCap`. -/
def downDot : (objF : DegenerateHeisenbergCat R k) ⟶ objF :=
  (λ_ objF).inv ≫ (rightCup ▷ objF) ≫ (α_ objF objE objF).hom ≫
    (objF ◁ (dot ▷ objF)) ≫ (objF ◁ rightCap) ≫ (ρ_ objF).hom

/-- Unfolding lemma for `downDot`. -/
theorem downDot_def :
    (downDot : (objF : DegenerateHeisenbergCat R k) ⟶ objF) =
      (λ_ objF).inv ≫ (rightCup ▷ objF) ≫ (α_ objF objE objF).hom ≫
        (objF ◁ (dot ▷ objF)) ≫ (objF ◁ rightCap) ≫ (ρ_ objF).hom := by rfl

/-! ### Defining relations and algebraic consequences -/

/-- Involution relation for the upward crossing: `crossing ≫ crossing = 𝟙 (E ⊗ E)`. -/
@[simp]
theorem crossing_comp_crossing :
    (crossing : (objE ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objE) ≫ crossing =
      𝟙 (objE ⊗ objE) := by
  have h := homMk_sound (.crossing_sq (R := R) (k := k))
  simp only [homMk_comp, homMk_id] at h
  rw [crossing_def]
  exact h

/-- Braid relation for the upward crossing on `E ⊗ (E ⊗ E)`. -/
theorem braid_relation :
    ((α_ (objE : DegenerateHeisenbergCat R k) objE objE).inv ≫
        (crossing ▷ objE) ≫ (α_ objE objE objE).hom) ≫
        (objE ◁ crossing) ≫
        ((α_ objE objE objE).inv ≫ (crossing ▷ objE) ≫ (α_ objE objE objE).hom) =
      (objE ◁ crossing) ≫
        ((α_ objE objE objE).inv ≫ (crossing ▷ objE) ≫ (α_ objE objE objE).hom) ≫
        (objE ◁ crossing) := by
  simpa [crossing_def, IsStrictMonoidal.associator_hom_eq, IsStrictMonoidal.associator_inv_eq,
    tensorHom_id, id_tensorHom, Category.assoc] using
    homMk_sound (.braid (R := R) (k := k))

/-- Left-to-right dot slide relation: `(dot ▷ E) ≫ crossing = crossing ≫ (E ◁ dot) + 𝟙`. -/
theorem dot_whiskerRight_comp_crossing :
    (dot ▷ objE : (objE ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objE) ≫ crossing =
      crossing ≫ (objE ◁ dot) + 𝟙 (objE ⊗ objE) := by
  have h := homMk_sound (.dot_slide (R := R) (k := k))
  simp only [homMk_comp, homMk_tensor, homMk_id, homMk_add, tensorHom_id, id_tensorHom] at h
  rw [dot_def, crossing_def]
  exact h

/-- Right-to-left dot slide relation derived from `crossing_comp_crossing` and
`dot_whiskerRight_comp_crossing`. -/
theorem crossing_comp_dot_whiskerRight :
    (crossing : (objE ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objE) ≫ (dot ▷ objE) =
      (objE ◁ dot) ≫ crossing + 𝟙 (objE ⊗ objE) := by
  calc
    crossing ≫ (dot ▷ objE)
        = crossing ≫ ((dot ▷ objE) ≫ crossing) ≫ crossing := by
          simp [Category.assoc]
    _ = crossing ≫ (crossing ≫ (objE ◁ dot) + 𝟙 (objE ⊗ objE)) ≫ crossing := by
          rw [dot_whiskerRight_comp_crossing]
    _ = (objE ◁ dot) ≫ crossing + 𝟙 (objE ⊗ objE) := by
          simp [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc]

/-- First right adjunction zigzag identity on `E`. -/
theorem right_zigzag_E :
    (ρ_ (objE : DegenerateHeisenbergCat R k)).inv ≫ (objE ◁ rightCup) ≫
        (α_ objE objF objE).inv ≫ (rightCap ▷ objE) ≫ (λ_ objE).hom = 𝟙 objE := by
  simpa [rightCup_def, rightCap_def, IsStrictMonoidal.associator_inv_eq,
    IsStrictMonoidal.leftUnitor_hom_eq, IsStrictMonoidal.rightUnitor_inv_eq,
    tensorHom_id, id_tensorHom] using
    homMk_sound (.right_zigzag_up (R := R) (k := k))

/-- Second right adjunction zigzag identity on `F`. -/
theorem right_zigzag_F :
    (λ_ (objF : DegenerateHeisenbergCat R k)).inv ≫ (rightCup ▷ objF) ≫
        (α_ objF objE objF).hom ≫ (objF ◁ rightCap) ≫ (ρ_ objF).hom = 𝟙 objF := by
  simpa [rightCup_def, rightCap_def, IsStrictMonoidal.associator_hom_eq,
    IsStrictMonoidal.leftUnitor_inv_eq, IsStrictMonoidal.rightUnitor_hom_eq,
    tensorHom_id, id_tensorHom] using
    homMk_sound (.right_zigzag_down (R := R) (k := k))

private theorem downDot_eq_homMk :
    (downDot : (objF : DegenerateHeisenbergCat R k) ⟶ objF) =
      (homMk (.tensor (.gen .rightCup) (.id [.down])) :
        (of [.down] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up, .down]) ≫
      (homMk (.tensor (.id [.down]) (.tensor (.gen .dot) (.id [.down]))) :
        (of [.down, .up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up, .down]) ≫
      (homMk (.tensor (.id [.down]) (.gen .rightCap)) :
        (of [.down, .up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.down]) := by
  rw [downDot_def, IsStrictMonoidal.leftUnitor_inv_eq, IsStrictMonoidal.rightUnitor_hom_eq,
    IsStrictMonoidal.associator_hom_eq, ← tensorHom_id, ← id_tensorHom, ← tensorHom_id,
    ← id_tensorHom]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, rightCup_def, dot_def, rightCap_def]
  rfl

private theorem homMk_slide {a₁ b₁ a₂ b₂ : List StrandDir}
    (f : DegExpr R k a₁ b₁) (g : DegExpr R k a₂ b₂) :
    (homMk (.tensor (.id a₁) g) :
      (of (a₁ ++ a₂) : DegenerateHeisenbergCat R k) ⟶ of (a₁ ++ b₂)) ≫
      homMk (.tensor f (.id b₂)) =
    homMk (.tensor f (.id a₂)) ≫ homMk (.tensor (.id b₁) g) := by
  calc
    _ = homMk (.tensor (.comp (.id a₁) f) (.comp g (.id b₂))) :=
        homMk_sound (.interchange (.id a₁) f g (.id b₂))
    _ = homMk (.tensor f g) := by
        rw [homMk_sound (.tensor_left _ (.id_comp f)),
          homMk_sound (.tensor_right _ (.comp_id g))]
    _ = homMk (.tensor (.comp f (.id b₁)) (.comp (.id a₂) g)) := by
        rw [homMk_sound (.tensor_left _ (.comp_id f)),
          homMk_sound (.tensor_right _ (.id_comp g))]
    _ = _ := (homMk_sound (.interchange f (.id b₁) (.id a₂) g)).symm

/-- Sliding a dot around the right cup: `rightCup ≫ (downDot ▷ E) = rightCup ≫ (F ◁ dot)`. -/
theorem rightCup_comp_downDot :
    (rightCup : 𝟙_ (DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) ≫ (downDot ▷ objE) =
      rightCup ≫ (objF ◁ dot) := by
  let d1 : DegExpr R k [.down] [.down, .up, .down] := .tensor (.gen .rightCup) (.id [.down])
  let d2 : DegExpr R k [.down, .up, .down] [.down, .up, .down] :=
    .tensor (.id [.down]) (.tensor (.gen .dot) (.id [.down]))
  let d3 : DegExpr R k [.down, .up, .down] [.down] := .tensor (.id [.down]) (.gen .rightCap)
  let dotF : DegExpr R k [.down, .up] [.down, .up] := .tensor (.id [.down]) (.gen .dot)
  have h1 : (homMk (.tensor d1 (.id [.up])) :
      (of [.down, .up] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up, .down, .up]) =
      homMk (.tensor (.gen .rightCup) (.id [.down, .up])) :=
    (homMk_sound (.tensor_assoc (.gen .rightCup) (.id [.down]) (.id [.up]))).trans
      (homMk_sound (.tensor_right (.gen .rightCup) (.id_tensor_id [.down] [.up])))
  have h2 : (homMk (.tensor d2 (.id [.up])) :
      (of [.down, .up, .down, .up] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up, .down, .up]) =
      homMk (.tensor dotF (.id [.down, .up])) := by
    refine (homMk_sound (.tensor_assoc (.id [.down]) (.tensor (.gen .dot) (.id [.down]))
      (.id [.up]))).trans ?_
    refine (homMk_sound (.tensor_right (.id [.down])
      (.tensor_assoc (.gen .dot) (.id [.down]) (.id [.up])))).trans ?_
    refine (homMk_sound (.tensor_right (.id [.down])
      (.tensor_right (.gen .dot) (.id_tensor_id [.down] [.up])))).trans ?_
    exact (homMk_sound (.tensor_assoc (.id [.down]) (.gen .dot) (.id [.down, .up]))).symm
  have h3 : (homMk (.tensor d3 (.id [.up])) :
      (of [.down, .up, .down, .up] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up]) =
      homMk (.tensor (.id [.down]) (.tensor (.gen .rightCap) (.id [.up]))) :=
    homMk_sound (.tensor_assoc (.id [.down]) (.gen .rightCap) (.id [.up]))
  have hcup : (homMk (.gen .rightCup) :
      (of [] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up]) ≫
      homMk (.tensor (.gen .rightCup) (.id [.down, .up])) =
      homMk (.gen .rightCup) ≫ homMk (.tensor (.id [.down, .up]) (.gen .rightCup)) := by
    have hs := homMk_slide (R := R) (k := k) (.gen .rightCup) (.gen .rightCup)
    rwa [homMk_sound (.tensor_unit_left (.gen .rightCup)),
      homMk_sound (.tensor_unit_right (.gen .rightCup))] at hs
  have hslide : (homMk (.tensor (.id [.down, .up]) (.gen .rightCup)) :
      (of [.down, .up] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up, .down, .up]) ≫
      homMk (.tensor dotF (.id [.down, .up])) =
      homMk dotF ≫ homMk (.tensor (.id [.down, .up]) (.gen .rightCup)) := by
    have hs := homMk_slide dotF (.gen .rightCup)
    rwa [homMk_sound (.tensor_unit_right dotF)] at hs
  have hzig : (homMk (.tensor (.id [.down, .up]) (.gen .rightCup)) :
      (of [.down, .up] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up, .down, .up]) ≫
      homMk (.tensor (.id [.down]) (.tensor (.gen .rightCap) (.id [.up]))) =
      𝟙 (of [.down, .up] : DegenerateHeisenbergCat R k) := by
    have hsplit : (homMk (.tensor (.id [.down, .up]) (.gen .rightCup)) :
        (of [.down, .up] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up, .down, .up]) =
        homMk (.tensor (.id [.down]) (.tensor (.id [.up]) (.gen .rightCup))) :=
      (homMk_sound (.tensor_left (.gen .rightCup) (.id_tensor_id [.down] [.up]))).symm.trans
        (homMk_sound (.tensor_assoc (.id [.down]) (.id [.up]) (.gen .rightCup)))
    rw [hsplit]
    refine (homMk_sound (.interchange (b₂ := [.up, .down, .up]) (.id [.down]) (.id [.down])
      (.tensor (.id [.up]) (.gen .rightCup)) (.tensor (.gen .rightCap) (.id [.up])))).trans ?_
    rw [homMk_sound (.tensor_left _ (.id_comp (.id [.down]))),
      homMk_sound (.tensor_right _ (.right_zigzag_up (R := R) (k := k)))]
    exact homMk_sound (.id_tensor_id [.down] [.up])
  have hstart : (rightCup : 𝟙_ (DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) ≫ (downDot ▷ objE) =
      (homMk (.gen .rightCup) :
        (of [] : DegenerateHeisenbergCat R k) ⟶ of [.down, .up]) ≫
        homMk (.tensor d1 (.id [.up])) ≫
        homMk (.tensor d2 (.id [.up])) ≫
        homMk (.tensor d3 (.id [.up])) := by
    rw [downDot_eq_homMk, comp_whiskerRight, comp_whiskerRight, ← tensorHom_id,
      ← tensorHom_id, ← tensorHom_id, rightCup_def]
    rfl
  rw [hstart, h1, h2, h3, ← Category.assoc, hcup, Category.assoc,
    ← Category.assoc (homMk (.tensor (.id [.down, .up]) (.gen .rightCup))),
    hslide, Category.assoc, hzig, Category.comp_id, ← id_tensorHom, rightCup_def, dot_def]
  rfl

/-- Sliding a dot around the right cap: `(dot ▷ F) ≫ rightCap = (E ◁ downDot) ≫ rightCap`. -/
theorem dot_comp_rightCap :
    (dot ▷ objF : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) ≫ rightCap =
      (objE ◁ downDot) ≫ rightCap := by
  let d1 : DegExpr R k [.down] [.down, .up, .down] := .tensor (.gen .rightCup) (.id [.down])
  let d2 : DegExpr R k [.down, .up, .down] [.down, .up, .down] :=
    .tensor (.id [.down]) (.tensor (.gen .dot) (.id [.down]))
  let d3 : DegExpr R k [.down, .up, .down] [.down] := .tensor (.id [.down]) (.gen .rightCap)
  let dotE : DegExpr R k [.up, .down] [.up, .down] := .tensor (.gen .dot) (.id [.down])
  have h1 : (homMk (.tensor (.id [.up]) d1) :
      (of [.up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down, .up, .down]) =
      homMk (.tensor (.tensor (.id [.up]) (.gen .rightCup)) (.id [.down])) :=
    (homMk_sound (.tensor_assoc (.id [.up]) (.gen .rightCup) (.id [.down]))).symm
  have h2 : (homMk (.tensor (.id [.up]) d2) :
      (of [.up, .down, .up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down, .up, .down]) =
      homMk (.tensor (.id [.up, .down]) dotE) :=
    (homMk_sound (.tensor_assoc (.id [.up]) (.id [.down]) dotE)).symm.trans
      (homMk_sound (.tensor_left dotE (.id_tensor_id [.up] [.down])))
  have h3 : (homMk (.tensor (.id [.up]) d3) :
      (of [.up, .down, .up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down]) =
      homMk (.tensor (.id [.up, .down]) (.gen .rightCap)) :=
    (homMk_sound (.tensor_assoc (.id [.up]) (.id [.down]) (.gen .rightCap))).symm.trans
      (homMk_sound (.tensor_left (.gen .rightCap) (.id_tensor_id [.up] [.down])))
  have hcap : (homMk (.tensor (.id [.up, .down]) (.gen .rightCap)) :
      (of [.up, .down, .up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down]) ≫
      homMk (.gen .rightCap) =
      homMk (.tensor (.gen .rightCap) (.id [.up, .down])) ≫ homMk (.gen .rightCap) := by
    have hs := homMk_slide (R := R) (k := k) (.gen .rightCap) (.gen .rightCap)
    rwa [homMk_sound (.tensor_unit_right (.gen .rightCap)),
      homMk_sound (.tensor_unit_left (.gen .rightCap))] at hs
  have hslide : (homMk (.tensor (.id [.up, .down]) dotE) :
      (of [.up, .down, .up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down, .up, .down]) ≫
      homMk (.tensor (.gen .rightCap) (.id [.up, .down])) =
      homMk (.tensor (.gen .rightCap) (.id [.up, .down])) ≫ homMk dotE := by
    have hs := homMk_slide (.gen .rightCap) dotE
    rwa [homMk_sound (.tensor_unit_left dotE)] at hs
  have hzig : (homMk (.tensor (.tensor (.id [.up]) (.gen .rightCup)) (.id [.down])) :
      (of [.up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down, .up, .down]) ≫
      homMk (.tensor (.gen .rightCap) (.id [.up, .down])) =
      𝟙 (of [.up, .down] : DegenerateHeisenbergCat R k) := by
    have hsplit : (homMk (.tensor (.gen .rightCap) (.id [.up, .down])) :
        (of [.up, .down, .up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down]) =
        homMk (.tensor (.tensor (.gen .rightCap) (.id [.up])) (.id [.down])) :=
      (homMk_sound (.tensor_right (.gen .rightCap) (.id_tensor_id [.up] [.down]))).symm.trans
        (homMk_sound (.tensor_assoc (.gen .rightCap) (.id [.up]) (.id [.down]))).symm
    rw [hsplit]
    refine (homMk_sound (.interchange (b₁ := [.up, .down, .up])
      (.tensor (.id [.up]) (.gen .rightCup)) (.tensor (.gen .rightCap) (.id [.up]))
      (.id [.down]) (.id [.down]))).trans ?_
    rw [homMk_sound (.tensor_left _ (.right_zigzag_up (R := R) (k := k))),
      homMk_sound (.tensor_right _ (.id_comp (.id [.down])))]
    exact homMk_sound (.id_tensor_id [.up] [.down])
  have hstart : (objE ◁ downDot :
      (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) ≫ rightCap =
      (homMk (.tensor (.id [.up]) d1) :
        (of [.up, .down] : DegenerateHeisenbergCat R k) ⟶ of [.up, .down, .up, .down]) ≫
        homMk (.tensor (.id [.up]) d2) ≫
        homMk (.tensor (.id [.up]) d3) ≫
        homMk (.gen .rightCap) := by
    rw [downDot_eq_homMk, whiskerLeft_comp, whiskerLeft_comp, ← id_tensorHom,
      ← id_tensorHom, ← id_tensorHom, rightCap_def, Category.assoc, Category.assoc]
    rfl
  symm
  rw [hstart, h1, h2, h3, hcap,
    ← Category.assoc (homMk (.tensor (.id [.up, .down]) dotE)),
    hslide, Category.assoc, ← Category.assoc, hzig, Category.id_comp, ← tensorHom_id,
    dot_def, rightCap_def]
  rfl

/-- Positive-charge inversion relation on `E ⊗ F`. -/
theorem inv_pos_EF (hk : 0 ≤ k) :
    (rightCrossing : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) ≫
        leftCrossing +
      ∑ r : Fin k.toNat, ((dotPow r.val ▷ objF) ≫ rightCap) ≫ leftCup hk r =
        𝟙 (objE ⊗ objF) := by
  have h := homMk_sound (.inv_pos_EF (R := R) hk)
  simp only [homMk_add, homMk_comp, homMk_finSum, homMk_tensor, homMk_dotPow, homMk_id,
    tensorHom_id] at h
  rw [rightCrossing_def, leftCrossing_def, rightCap_def]
  simp only [leftCup_def]
  exact h

/-- Positive-charge inversion relation on `F ⊗ E`. -/
theorem inv_pos_FE (hk : 0 ≤ k) :
    (leftCrossing : (objF ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) ≫
        rightCrossing = 𝟙 (objF ⊗ objE) := by
  have h := homMk_sound (.inv_pos_FE (R := R) hk)
  simp only [homMk_comp, homMk_id] at h
  rw [leftCrossing_def, rightCrossing_def]
  exact h

/-- Positive-charge orthogonality between `leftCrossing` and dotted right caps. -/
theorem inv_pos_cross_cap (hk : 0 ≤ k) (r : Fin k.toNat) :
    (leftCrossing : (objF ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) ≫
        ((dotPow r.val ▷ objF) ≫ rightCap) = 0 := by
  simpa [leftCrossing_def, rightCap_def, tensorHom_id] using
    homMk_sound (.inv_pos_cross_cap (R := R) hk r)

/-- Positive-charge orthogonality between `leftCup` and `rightCrossing`. -/
theorem inv_pos_cup_cross (hk : 0 ≤ k) (r : Fin k.toNat) :
    (leftCup hk r : 𝟙_ (DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) ≫ rightCrossing = 0 := by
  simpa [leftCup_def, rightCrossing_def] using
    homMk_sound (.inv_pos_cup_cross (R := R) hk r)

/-- Positive-charge orthogonality between `leftCup` and dotted right caps. -/
theorem inv_pos_cup_cap (hk : 0 ≤ k) (r s : Fin k.toNat) :
    (leftCup hk r : 𝟙_ (DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) ≫
        ((dotPow s.val ▷ objF) ≫ rightCap) =
      if r = s then 𝟙 (𝟙_ (DegenerateHeisenbergCat R k)) else 0 := by
  have h := homMk_sound (.inv_pos_cup_cap (R := R) hk r s)
  split_ifs at h ⊢ with hrs
  · simp only [homMk_comp, homMk_tensor, homMk_dotPow, homMk_id, tensorHom_id] at h
    rw [leftCup_def, rightCap_def]
    exact h
  · simpa [leftCup_def, rightCap_def, tensorHom_id] using h

/-- Negative-charge inversion relation on `F ⊗ E`. -/
theorem inv_neg_FE (hk : k ≤ 0) :
    (leftCrossing : (objF ⊗ objE : DegenerateHeisenbergCat R k) ⟶ objE ⊗ objF) ≫
        rightCrossing +
      ∑ r : Fin (-k).toNat, leftCap hk r ≫ (rightCup ≫ (objF ◁ dotPow r.val)) =
        𝟙 (objF ⊗ objE) := by
  have h := homMk_sound (.inv_neg_FE (R := R) hk)
  simp only [homMk_add, homMk_comp, homMk_finSum, homMk_tensor, homMk_dotPow, homMk_id,
    id_tensorHom] at h
  rw [rightCrossing_def, leftCrossing_def, rightCup_def]
  simp only [leftCap_def]
  exact h

/-- Negative-charge inversion relation on `E ⊗ F`. -/
theorem inv_neg_EF (hk : k ≤ 0) :
    (rightCrossing : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) ≫
        leftCrossing = 𝟙 (objE ⊗ objF) := by
  have h := homMk_sound (.inv_neg_EF (R := R) hk)
  simp only [homMk_comp, homMk_id] at h
  rw [rightCrossing_def, leftCrossing_def]
  exact h

/-- Negative-charge orthogonality between `rightCrossing` and `leftCap`. -/
theorem inv_neg_cross_cap (hk : k ≤ 0) (r : Fin (-k).toNat) :
    (rightCrossing : (objE ⊗ objF : DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) ≫
        leftCap hk r = 0 := by
  simpa [rightCrossing_def, leftCap_def] using
    homMk_sound (.inv_neg_cross_cap (R := R) hk r)

/-- Negative-charge orthogonality between dotted right cups and `leftCrossing`. -/
theorem inv_neg_cup_cross (hk : k ≤ 0) (r : Fin (-k).toNat) :
    (rightCup ≫ (objF ◁ dotPow r.val) :
        𝟙_ (DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) ≫ leftCrossing = 0 := by
  simpa [rightCup_def, leftCrossing_def, id_tensorHom] using
    homMk_sound (.inv_neg_cup_cross (R := R) hk r)

/-- Negative-charge orthogonality between dotted right cups and `leftCap`. -/
theorem inv_neg_cup_cap (hk : k ≤ 0) (r s : Fin (-k).toNat) :
    (rightCup ≫ (objF ◁ dotPow r.val) :
        𝟙_ (DegenerateHeisenbergCat R k) ⟶ objF ⊗ objE) ≫ leftCap hk s =
      if r = s then 𝟙 (𝟙_ (DegenerateHeisenbergCat R k)) else 0 := by
  have h := homMk_sound (.inv_neg_cup_cap (R := R) hk r s)
  split_ifs at h ⊢ with hrs
  · simp only [homMk_comp, homMk_tensor, homMk_dotPow, homMk_id, id_tensorHom] at h
    rw [rightCup_def, leftCap_def]
    exact h
  · simpa [rightCup_def, leftCap_def, id_tensorHom] using h

end DegenerateHeisenbergCat

/-! ### Biproduct matrix-inverse bridge -/

section BiproductBridge

variable {D : Type v} [Category.{w} D] [Preadditive D]
  [HasFiniteBiproducts D] [HasBinaryBiproducts D]

/-- In a preadditive category with finite biproducts, a column morphism
`biprod.lift f (biproduct.lift g) : A ⟶ B ⊞ ⨁_{r : Fin n} U` is an isomorphism if and only if
there exist row components `(f', g')` satisfying the explicit matrix-inverse equations. -/
theorem isIso_biproduct_lift_iff {n : ℕ} {A B U : D}
    (f : A ⟶ B) (g : Fin n → (A ⟶ U)) :
    IsIso (biprod.lift f (biproduct.lift g) : A ⟶ B ⊞ ⨁ fun _ : Fin n => U) ↔
      ∃ (f' : B ⟶ A) (g' : Fin n → (U ⟶ A)),
        f ≫ f' + ∑ r : Fin n, g r ≫ g' r = 𝟙 A ∧
        f' ≫ f = 𝟙 B ∧
        (∀ r, f' ≫ g r = 0) ∧
        (∀ r, g' r ≫ f = 0) ∧
        (∀ r s, g' r ≫ g s = if r = s then 𝟙 U else 0) := by
  constructor
  · intro h
    let invHom : (B ⊞ ⨁ fun _ : Fin n => U) ⟶ A := inv (biprod.lift f (biproduct.lift g))
    refine ⟨biprod.inl ≫ invHom,
      fun r => biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫ invHom,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hid : biprod.lift f (biproduct.lift g) ≫ invHom = 𝟙 A :=
        IsIso.hom_inv_id (biprod.lift f (biproduct.lift g))
      have hdesc : invHom = biprod.desc (biprod.inl ≫ invHom)
          (biproduct.desc fun r => biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫ invHom) := by
        apply biprod.hom_ext'
        · simp
        · apply biproduct.hom_ext'
          intro r; simp
      rw [hdesc, biprod.lift_desc, biproduct.lift_desc] at hid
      exact hid
    · calc (biprod.inl ≫ invHom) ≫ f
          = biprod.inl ≫ (invHom ≫ biprod.lift f (biproduct.lift g)) ≫ biprod.fst := by
              simp [Category.assoc]
        _ = 𝟙 B := by
              rw [IsIso.inv_hom_id]; simp
    · intro r
      calc (biprod.inl ≫ invHom) ≫ g r
          = biprod.inl ≫ (invHom ≫ biprod.lift f (biproduct.lift g)) ≫
              biprod.snd ≫ biproduct.π (fun _ : Fin n => U) r := by
              simp [Category.assoc]
        _ = 0 := by
              rw [IsIso.inv_hom_id]; simp
    · intro r
      calc (biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫ invHom) ≫ f
          = biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫
              (invHom ≫ biprod.lift f (biproduct.lift g)) ≫ biprod.fst := by
              simp [Category.assoc]
        _ = 0 := by
              rw [IsIso.inv_hom_id]; simp
    · intro r s
      calc (biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫ invHom) ≫ g s
          = biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫
              (invHom ≫ biprod.lift f (biproduct.lift g)) ≫
              biprod.snd ≫ biproduct.π (fun _ : Fin n => U) s := by
              simp [Category.assoc]
        _ = if r = s then 𝟙 U else 0 := by
              rw [IsIso.inv_hom_id]
              by_cases hrs : r = s
              · subst hrs; simp
              · simp [hrs, biproduct.ι_π_ne _ hrs]
  · rintro ⟨f', g', hA, hB, hfg, hgf, hgg⟩
    refine ⟨⟨biprod.desc f' (biproduct.desc g'), ?_, ?_⟩⟩
    · rw [biprod.lift_desc, biproduct.lift_desc]; exact hA
    · apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simpa [Category.assoc] using hB
        · apply biproduct.hom_ext; intro r; simpa [Category.assoc] using hfg r
      · apply biproduct.hom_ext'; intro r; apply biprod.hom_ext
        · simpa [Category.assoc] using hgf r
        · apply biproduct.hom_ext; intro s
          by_cases hrs : r = s
          · subst hrs; simpa [Category.assoc] using hgg r r
          · simpa [Category.assoc, hrs, biproduct.ι_π_ne _ hrs] using hgg r s

/-- Direct sufficiency form of `isIso_biproduct_lift_iff`: explicit matrix-inverse equations imply
that `biprod.lift f (biproduct.lift g)` is an isomorphism. -/
theorem isIso_biproduct_of_matrix_inv {n : ℕ} {A B U : D}
    (f : A ⟶ B) (g : Fin n → (A ⟶ U))
    (f' : B ⟶ A) (g' : Fin n → (U ⟶ A))
    (hA : f ≫ f' + ∑ r : Fin n, g r ≫ g' r = 𝟙 A)
    (hB : f' ≫ f = 𝟙 B)
    (hfg : ∀ r, f' ≫ g r = 0)
    (hgf : ∀ r, g' r ≫ f = 0)
    (hgg : ∀ r s, g' r ≫ g s = if r = s then 𝟙 U else 0) :
    IsIso (biprod.lift f (biproduct.lift g) : A ⟶ B ⊞ ⨁ fun _ : Fin n => U) :=
  (isIso_biproduct_lift_iff f g).mpr ⟨f', g', hA, hB, hfg, hgf, hgg⟩

/-- Dual biproduct isomorphism criterion for a row morphism
`biprod.desc f (biproduct.desc g) : B ⊞ ⨁_{r : Fin n} U ⟶ A`. -/
theorem isIso_biproduct_desc_iff {n : ℕ} {A B U : D}
    (f : B ⟶ A) (g : Fin n → (U ⟶ A)) :
    IsIso (biprod.desc f (biproduct.desc g) : (B ⊞ ⨁ fun _ : Fin n => U) ⟶ A) ↔
      ∃ (f' : A ⟶ B) (g' : Fin n → (A ⟶ U)),
        f' ≫ f + ∑ r : Fin n, g' r ≫ g r = 𝟙 A ∧
        f ≫ f' = 𝟙 B ∧
        (∀ r, f ≫ g' r = 0) ∧
        (∀ r, g r ≫ f' = 0) ∧
        (∀ r s, g r ≫ g' s = if r = s then 𝟙 U else 0) := by
  constructor
  · intro h
    let invHom : A ⟶ (B ⊞ ⨁ fun _ : Fin n => U) := inv (biprod.desc f (biproduct.desc g))
    refine ⟨invHom ≫ biprod.fst, fun r => invHom ≫ biprod.snd ≫ biproduct.π _ r,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hid : invHom ≫ biprod.desc f (biproduct.desc g) = 𝟙 A :=
        IsIso.inv_hom_id (biprod.desc f (biproduct.desc g))
      have hlift : invHom = biprod.lift (invHom ≫ biprod.fst)
          (biproduct.lift fun r => invHom ≫ biprod.snd ≫ biproduct.π _ r) := by
        apply biprod.hom_ext
        · simp
        · apply biproduct.hom_ext
          intro r; simp
      rw [hlift, biprod.lift_desc, biproduct.lift_desc] at hid
      exact hid
    · calc f ≫ invHom ≫ biprod.fst
          = biprod.inl ≫ (biprod.desc f (biproduct.desc g) ≫ invHom) ≫ biprod.fst := by
              simp only [← Category.assoc, biprod.inl_desc]
        _ = 𝟙 B := by
              rw [IsIso.hom_inv_id]; simp
    · intro r
      calc f ≫ invHom ≫ biprod.snd ≫ biproduct.π (fun _ : Fin n => U) r
          = biprod.inl ≫ (biprod.desc f (biproduct.desc g) ≫ invHom) ≫
              biprod.snd ≫ biproduct.π (fun _ : Fin n => U) r := by
              simp only [← Category.assoc, biprod.inl_desc]
        _ = 0 := by
              rw [IsIso.hom_inv_id]; simp
    · intro r
      calc g r ≫ invHom ≫ biprod.fst
          = biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫
              (biprod.desc f (biproduct.desc g) ≫ invHom) ≫ biprod.fst := by
              simp only [← Category.assoc, biprod.inr_desc, biproduct.ι_desc]
        _ = 0 := by
              rw [IsIso.hom_inv_id]; simp
    · intro r s
      calc g r ≫ invHom ≫ biprod.snd ≫ biproduct.π (fun _ : Fin n => U) s
          = biproduct.ι (fun _ : Fin n => U) r ≫ biprod.inr ≫
              (biprod.desc f (biproduct.desc g) ≫ invHom) ≫
              biprod.snd ≫ biproduct.π (fun _ : Fin n => U) s := by
              simp only [← Category.assoc, biprod.inr_desc, biproduct.ι_desc]
        _ = if r = s then 𝟙 U else 0 := by
              rw [IsIso.hom_inv_id]
              by_cases hrs : r = s
              · subst hrs; simp
              · simp [hrs, biproduct.ι_π_ne _ hrs]
  · rintro ⟨f', g', hA, hB, hfg, hgf, hgg⟩
    refine ⟨⟨biprod.lift f' (biproduct.lift g'), ?_, ?_⟩⟩
    · apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simpa [Category.assoc] using hB
        · apply biproduct.hom_ext; intro r; simpa [Category.assoc] using hfg r
      · apply biproduct.hom_ext'; intro r; apply biprod.hom_ext
        · simpa [Category.assoc] using hgf r
        · apply biproduct.hom_ext; intro s
          by_cases hrs : r = s
          · subst hrs; simpa [Category.assoc] using hgg r r
          · simpa [Category.assoc, hrs, biproduct.ι_π_ne _ hrs] using hgg r s
    · rw [biprod.lift_desc, biproduct.lift_desc]; exact hA

end BiproductBridge

end CategoryTheory.Heisenberg
