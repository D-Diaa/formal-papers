/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.DegenerateHeisenberg

/-!
# Generators, Formal Expressions, and Relations for the Quantum Heisenberg Category

Over a commutative ring `R`, an integer central charge `k : ℤ`, and unit parameters `z t : Rˣ`,
this module constructs the syntactic presentation data for the **quantum Heisenberg category**
(Brundan--Savage--Webster):

* **Generating morphisms** `CategoryTheory.Heisenberg.QuantGen`: invertible upward dot
  (`dot`, `dotInv`), invertible upward crossings (`posCrossing`, `negCrossing`), right adjunction
  unit and counit (`rightCup`, `rightCap`), and central-charge-dependent inversion-matrix
  generators (`negLeftCrossing`, `leftCup` for `0 ≤ k`; `posLeftCrossing`, `leftCap` for
  `k < 0`).
* **Formal `R`-linear monoidal expressions** `CategoryTheory.Heisenberg.QuantExpr`: expressions
  built from `QuantGen` via identities, vertical composition, horizontal tensor product, and
  `R`-linear combinations, together with finite sums `finSum`, natural and integer dot powers
  `dotPow`, `dotInvPow`, `dotZPow`, rightward sideways crossings `posRightCrossingExpr`,
  `negRightCrossingExpr`, and right-mate downward dots `downDotExpr`, `downDotInvExpr`.
* **Defining congruence relation** `CategoryTheory.Heisenberg.QuantRel`: strict `R`-linear
  monoidal category axioms, invertibility of dots and crossings, the Conway skein relation
  `posCrossing - negCrossing = z • 𝟙`, the positive braid relation, the quantum dot-slide
  relation `(dot ⊗ 𝟙) ≫ negCrossing = posCrossing ≫ (𝟙 ⊗ dot)`, right adjunction zigzags,
  the central-charge `k` matrix-inversion relations, and the curl/bubble normalization relations
  for `k > 0`, `k < 0`, and `k = 0`.

## Main declarations

* `CategoryTheory.Heisenberg.QuantGen`: generating morphisms of the quantum Heisenberg category.
* `CategoryTheory.Heisenberg.QuantExpr`: formal `R`-linear monoidal expressions over `QuantGen`.
* `CategoryTheory.Heisenberg.QuantExpr.cast`, `CategoryTheory.Heisenberg.QuantExpr.finSum`,
  `CategoryTheory.Heisenberg.QuantExpr.dotPow`, `CategoryTheory.Heisenberg.QuantExpr.dotInvPow`,
  `CategoryTheory.Heisenberg.QuantExpr.dotZPow`,
  `CategoryTheory.Heisenberg.QuantExpr.posRightCrossingExpr`,
  `CategoryTheory.Heisenberg.QuantExpr.negRightCrossingExpr`,
  `CategoryTheory.Heisenberg.QuantExpr.downDotExpr`,
  `CategoryTheory.Heisenberg.QuantExpr.downDotInvExpr`: derived formal expressions.
* `CategoryTheory.Heisenberg.QuantRel`: defining congruence relation on `QuantExpr`.
-/

public section

namespace CategoryTheory.Heisenberg

universe u

/-! ### Generating morphisms -/

/-- Generating morphisms of the quantum Heisenberg category of central charge `k : ℤ`. -/
inductive QuantGen (k : ℤ) : Obj → Obj → Type where
  /-- The upward dot endomorphism `E ⟶ E`. -/
  | dot : QuantGen k E E
  /-- The inverse upward dot endomorphism `E ⟶ E`. -/
  | dotInv : QuantGen k E E
  /-- The positive upward crossing `E ⊗ E ⟶ E ⊗ E`. -/
  | posCrossing : QuantGen k (E ++ E) (E ++ E)
  /-- The negative upward crossing `E ⊗ E ⟶ E ⊗ E`. -/
  | negCrossing : QuantGen k (E ++ E) (E ++ E)
  /-- The rightward cup (unit of the right adjunction `E ⊣ F`) `𝟙 ⟶ F ⊗ E`. -/
  | rightCup : QuantGen k unitObj (F ++ E)
  /-- The rightward cap (counit of the right adjunction `E ⊣ F`) `E ⊗ F ⟶ 𝟙`. -/
  | rightCap : QuantGen k (E ++ F) unitObj
  /-- The negative leftward crossing `F ⊗ E ⟶ E ⊗ F` when `0 ≤ k`. -/
  | negLeftCrossing (hk : 0 ≤ k) : QuantGen k (F ++ E) (E ++ F)
  /-- The `r`-th leftward cup `𝟙 ⟶ E ⊗ F` when `0 ≤ k`. -/
  | leftCup (hk : 0 ≤ k) (r : Fin k.toNat) : QuantGen k unitObj (E ++ F)
  /-- The positive leftward crossing `F ⊗ E ⟶ E ⊗ F` when `k < 0`. -/
  | posLeftCrossing (hk : k < 0) : QuantGen k (F ++ E) (E ++ F)
  /-- The `r`-th leftward cap `F ⊗ E ⟶ 𝟙` when `k < 0`. -/
  | leftCap (hk : k < 0) (r : Fin (-k).toNat) : QuantGen k (F ++ E) unitObj

/-! ### Formal `R`-linear monoidal expressions -/

/-- Formal `R`-linear monoidal diagram expressions over the generators `QuantGen k`. -/
inductive QuantExpr (R : Type u) [CommRing R] (k : ℤ) (z t : Rˣ) :
    Obj → Obj → Type u where
  /-- A generating morphism. -/
  | gen {a b : Obj} (g : QuantGen k a b) : QuantExpr R k z t a b
  /-- The identity expression on a strand word. -/
  | id (a : Obj) : QuantExpr R k z t a a
  /-- Vertical composition of expressions. -/
  | comp {a b c : Obj} (f : QuantExpr R k z t a b) (g : QuantExpr R k z t b c) :
      QuantExpr R k z t a c
  /-- Horizontal tensor product of expressions. -/
  | tensor {a b c d : Obj} (f : QuantExpr R k z t a b) (g : QuantExpr R k z t c d) :
      QuantExpr R k z t (a ++ c) (b ++ d)
  /-- The zero morphism expression. -/
  | zero (a b : Obj) : QuantExpr R k z t a b
  /-- Sum of two expressions. -/
  | add {a b : Obj} (f g : QuantExpr R k z t a b) : QuantExpr R k z t a b
  /-- Negation of an expression. -/
  | neg {a b : Obj} (f : QuantExpr R k z t a b) : QuantExpr R k z t a b
  /-- Scalar multiplication of an expression by `r : R`. -/
  | smul {a b : Obj} (r : R) (f : QuantExpr R k z t a b) : QuantExpr R k z t a b

namespace QuantExpr

variable {R : Type u} [CommRing R] {k : ℤ} {z t : Rˣ}

/-- Transport a formal expression along equalities of its source and target strand words. -/
@[expose]
def cast {a b a' b' : Obj} (ha : a = a') (hb : b = b')
    (f : QuantExpr R k z t a b) : QuantExpr R k z t a' b' :=
  ha ▸ hb ▸ f

/-- Unfolding lemma for `QuantExpr.cast`. -/
theorem cast_def {a b a' b' : Obj} (ha : a = a') (hb : b = b')
    (f : QuantExpr R k z t a b) : f.cast ha hb = ha ▸ hb ▸ f := by rfl

/-- `cast` along reflexive equalities is the identity. -/
@[simp]
theorem cast_rfl {a b : Obj} (f : QuantExpr R k z t a b) : f.cast rfl rfl = f := by rfl

/-- Finite sum of formal expressions indexed by `Fin n`. -/
def finSum {a b : Obj} : (n : ℕ) → (Fin n → QuantExpr R k z t a b) → QuantExpr R k z t a b
  | 0, _ => .zero a b
  | n + 1, f => .add (finSum n fun i ↦ f i.castSucc) (f (Fin.last n))

/-- Empty finite sum expression. -/
@[simp]
theorem finSum_zero {a b : Obj} (f : Fin 0 → QuantExpr R k z t a b) :
    finSum 0 f = .zero a b := by rfl

/-- Recursive unfolding of `finSum` at `n + 1`. -/
@[simp]
theorem finSum_succ {a b : Obj} (n : ℕ) (f : Fin (n + 1) → QuantExpr R k z t a b) :
    finSum (n + 1) f = .add (finSum n fun i ↦ f i.castSucc) (f (Fin.last n)) := by rfl

/-- The `n`-th natural power of the upward dot generator as a formal expression. -/
def dotPow : ℕ → QuantExpr R k z t E E
  | 0 => .id E
  | n + 1 => .comp (.gen .dot) (dotPow n)

/-- Zero-th dot power expression. -/
@[simp]
theorem dotPow_zero : (dotPow 0 : QuantExpr R k z t E E) = .id E := by rfl

/-- Successor dot power expression. -/
@[simp]
theorem dotPow_succ (n : ℕ) :
    (dotPow (n + 1) : QuantExpr R k z t E E) = .comp (.gen .dot) (dotPow n) := by rfl

/-- The `n`-th natural power of the inverse upward dot generator as a formal expression. -/
def dotInvPow : ℕ → QuantExpr R k z t E E
  | 0 => .id E
  | n + 1 => .comp (.gen .dotInv) (dotInvPow n)

/-- Zero-th inverse dot power expression. -/
@[simp]
theorem dotInvPow_zero : (dotInvPow 0 : QuantExpr R k z t E E) = .id E := by rfl

/-- Successor inverse dot power expression. -/
@[simp]
theorem dotInvPow_succ (n : ℕ) :
    (dotInvPow (n + 1) : QuantExpr R k z t E E) = .comp (.gen .dotInv) (dotInvPow n) := by rfl

/-- Integer power `x^n` of the upward dot generator as a formal expression. -/
def dotZPow : ℤ → QuantExpr R k z t E E
  | .ofNat n => dotPow n
  | .negSucc n => dotInvPow (n + 1)

/-- Integer dot power at nonnegative integers. -/
@[simp]
theorem dotZPow_ofNat (n : ℕ) :
    (dotZPow (n : ℤ) : QuantExpr R k z t E E) = dotPow n := by rfl

/-- Integer dot power at negative integers `-(n + 1)`. -/
@[simp]
theorem dotZPow_negSucc (n : ℕ) :
    (dotZPow (Int.negSucc n) : QuantExpr R k z t E E) = dotInvPow (n + 1) := by rfl

/-- The positive rightward sideways crossing expression `E ⊗ F ⟶ F ⊗ E`, defined as the right
mate of `posCrossing` via `rightCup` and `rightCap`. -/
def posRightCrossingExpr : QuantExpr R k z t (E ++ F) (F ++ E) :=
  .comp (b := [.down, .up, .up, .down])
    (.comp (b := [.down, .up, .up, .down])
      (.tensor (.gen .rightCup) (.id (E ++ F)))
      (.tensor (.id F) (.tensor (.gen .posCrossing) (.id F))))
    (.tensor (.id (F ++ E)) (.gen .rightCap))

/-- Unfolding lemma for `posRightCrossingExpr`. -/
theorem posRightCrossingExpr_def :
    (posRightCrossingExpr : QuantExpr R k z t (E ++ F) (F ++ E)) =
      .comp (b := [.down, .up, .up, .down])
        (.comp (b := [.down, .up, .up, .down])
          (.tensor (.gen .rightCup) (.id (E ++ F)))
          (.tensor (.id F) (.tensor (.gen .posCrossing) (.id F))))
        (.tensor (.id (F ++ E)) (.gen .rightCap)) := by rfl

/-- The negative rightward sideways crossing expression `E ⊗ F ⟶ F ⊗ E`, defined as the right
mate of `negCrossing` via `rightCup` and `rightCap`. -/
def negRightCrossingExpr : QuantExpr R k z t (E ++ F) (F ++ E) :=
  .comp (b := [.down, .up, .up, .down])
    (.comp (b := [.down, .up, .up, .down])
      (.tensor (.gen .rightCup) (.id (E ++ F)))
      (.tensor (.id F) (.tensor (.gen .negCrossing) (.id F))))
    (.tensor (.id (F ++ E)) (.gen .rightCap))

/-- Unfolding lemma for `negRightCrossingExpr`. -/
theorem negRightCrossingExpr_def :
    (negRightCrossingExpr : QuantExpr R k z t (E ++ F) (F ++ E)) =
      .comp (b := [.down, .up, .up, .down])
        (.comp (b := [.down, .up, .up, .down])
          (.tensor (.gen .rightCup) (.id (E ++ F)))
          (.tensor (.id F) (.tensor (.gen .negCrossing) (.id F))))
        (.tensor (.id (F ++ E)) (.gen .rightCap)) := by rfl

/-- The downward dot expression `F ⟶ F`, defined as the right mate of `dot`. -/
def downDotExpr : QuantExpr R k z t F F :=
  .comp (b := [.down, .up, .down])
    (.comp (b := [.down, .up, .down])
      (.tensor (.gen .rightCup) (.id F))
      (.tensor (.id F) (.tensor (.gen .dot) (.id F))))
    (.tensor (.id F) (.gen .rightCap))

/-- Unfolding lemma for `downDotExpr`. -/
theorem downDotExpr_def :
    (downDotExpr : QuantExpr R k z t F F) =
      .comp (b := [.down, .up, .down])
        (.comp (b := [.down, .up, .down])
          (.tensor (.gen .rightCup) (.id F))
          (.tensor (.id F) (.tensor (.gen .dot) (.id F))))
        (.tensor (.id F) (.gen .rightCap)) := by rfl

/-- The inverse downward dot expression `F ⟶ F`, defined as the right mate of `dotInv`. -/
def downDotInvExpr : QuantExpr R k z t F F :=
  .comp (b := [.down, .up, .down])
    (.comp (b := [.down, .up, .down])
      (.tensor (.gen .rightCup) (.id F))
      (.tensor (.id F) (.tensor (.gen .dotInv) (.id F))))
    (.tensor (.id F) (.gen .rightCap))

/-- Unfolding lemma for `downDotInvExpr`. -/
theorem downDotInvExpr_def :
    (downDotInvExpr : QuantExpr R k z t F F) =
      .comp (b := [.down, .up, .down])
        (.comp (b := [.down, .up, .down])
          (.tensor (.gen .rightCup) (.id F))
          (.tensor (.id F) (.tensor (.gen .dotInv) (.id F))))
        (.tensor (.id F) (.gen .rightCap)) := by rfl

end QuantExpr

/-! ### Defining congruence relation -/

/-- Defining congruence relation on `QuantExpr R k z t` imposing strict `R`-linear monoidal
category axioms, affine Hecke (skein, braid, dot-slide, and invertibility) relations, right
adjunction zigzags, central-charge `k` matrix-inversion relations, and curl/bubble
normalizations. -/
inductive QuantRel (R : Type u) [CommRing R] (k : ℤ) (z t : Rˣ) :
    ∀ {a b : Obj}, QuantExpr R k z t a b → QuantExpr R k z t a b → Prop where
  | comp_left {a b c : Obj} {f₁ f₂ : QuantExpr R k z t a b} (g : QuantExpr R k z t b c) :
      QuantRel R k z t f₁ f₂ → QuantRel R k z t (.comp f₁ g) (.comp f₂ g)
  | comp_right {a b c : Obj} (f : QuantExpr R k z t a b) {g₁ g₂ : QuantExpr R k z t b c} :
      QuantRel R k z t g₁ g₂ → QuantRel R k z t (.comp f g₁) (.comp f g₂)
  | tensor_left {a₁ b₁ a₂ b₂ : Obj} {f₁ f₂ : QuantExpr R k z t a₁ b₁}
      (g : QuantExpr R k z t a₂ b₂) :
      QuantRel R k z t f₁ f₂ → QuantRel R k z t (.tensor f₁ g) (.tensor f₂ g)
  | tensor_right {a₁ b₁ a₂ b₂ : Obj} (f : QuantExpr R k z t a₁ b₁)
      {g₁ g₂ : QuantExpr R k z t a₂ b₂} :
      QuantRel R k z t g₁ g₂ → QuantRel R k z t (.tensor f g₁) (.tensor f g₂)
  | add_left {a b : Obj} {f₁ f₂ : QuantExpr R k z t a b} (g : QuantExpr R k z t a b) :
      QuantRel R k z t f₁ f₂ → QuantRel R k z t (.add f₁ g) (.add f₂ g)
  | add_right {a b : Obj} (f : QuantExpr R k z t a b) {g₁ g₂ : QuantExpr R k z t a b} :
      QuantRel R k z t g₁ g₂ → QuantRel R k z t (.add f g₁) (.add f g₂)
  | neg_congr {a b : Obj} {f₁ f₂ : QuantExpr R k z t a b} :
      QuantRel R k z t f₁ f₂ → QuantRel R k z t (.neg f₁) (.neg f₂)
  | smul_congr {a b : Obj} (r : R) {f₁ f₂ : QuantExpr R k z t a b} :
      QuantRel R k z t f₁ f₂ → QuantRel R k z t (.smul r f₁) (.smul r f₂)
  | add_assoc {a b : Obj} (f g h : QuantExpr R k z t a b) :
      QuantRel R k z t (.add (.add f g) h) (.add f (.add g h))
  | zero_add {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.add (.zero a b) f) f
  | add_comm {a b : Obj} (f g : QuantExpr R k z t a b) :
      QuantRel R k z t (.add f g) (.add g f)
  | neg_add_cancel {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.add (.neg f) f) (.zero a b)
  | one_smul {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.smul 1 f) f
  | mul_smul {a b : Obj} (r s : R) (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.smul (r * s) f) (.smul r (.smul s f))
  | smul_zero {a b : Obj} (r : R) :
      QuantRel R k z t (.smul r (.zero a b)) (.zero a b)
  | smul_add {a b : Obj} (r : R) (f g : QuantExpr R k z t a b) :
      QuantRel R k z t (.smul r (.add f g)) (.add (.smul r f) (.smul r g))
  | add_smul {a b : Obj} (r s : R) (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.smul (r + s) f) (.add (.smul r f) (.smul s f))
  | zero_smul {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.smul 0 f) (.zero a b)
  | id_comp {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.comp (.id a) f) f
  | comp_id {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.comp f (.id b)) f
  | comp_assoc {a b c d : Obj} (f : QuantExpr R k z t a b) (g : QuantExpr R k z t b c)
      (h : QuantExpr R k z t c d) :
      QuantRel R k z t (.comp (.comp f g) h) (.comp f (.comp g h))
  | add_comp {a b c : Obj} (f g : QuantExpr R k z t a b) (h : QuantExpr R k z t b c) :
      QuantRel R k z t (.comp (.add f g) h) (.add (.comp f h) (.comp g h))
  | comp_add {a b c : Obj} (f : QuantExpr R k z t a b) (g h : QuantExpr R k z t b c) :
      QuantRel R k z t (.comp f (.add g h)) (.add (.comp f g) (.comp f h))
  | smul_comp {a b c : Obj} (r : R) (f : QuantExpr R k z t a b) (g : QuantExpr R k z t b c) :
      QuantRel R k z t (.comp (.smul r f) g) (.smul r (.comp f g))
  | comp_smul {a b c : Obj} (f : QuantExpr R k z t a b) (r : R) (g : QuantExpr R k z t b c) :
      QuantRel R k z t (.comp f (.smul r g)) (.smul r (.comp f g))
  | id_tensor_id (a b : Obj) :
      QuantRel R k z t (.tensor (.id a) (.id b)) (.id (a ++ b))
  | interchange {a₁ b₁ c₁ a₂ b₂ c₂ : Obj}
      (f₁ : QuantExpr R k z t a₁ b₁) (f₂ : QuantExpr R k z t b₁ c₁)
      (g₁ : QuantExpr R k z t a₂ b₂) (g₂ : QuantExpr R k z t b₂ c₂) :
      QuantRel R k z t (.comp (.tensor f₁ g₁) (.tensor f₂ g₂))
        (.tensor (.comp f₁ f₂) (.comp g₁ g₂))
  | tensor_assoc {a₁ b₁ a₂ b₂ a₃ b₃ : Obj}
      (f : QuantExpr R k z t a₁ b₁) (g : QuantExpr R k z t a₂ b₂)
      (h : QuantExpr R k z t a₃ b₃) :
      QuantRel R k z t (.tensor (.tensor f g) h)
        (QuantExpr.cast (List.append_assoc a₁ a₂ a₃).symm (List.append_assoc b₁ b₂ b₃).symm
          (.tensor f (.tensor g h)))
  | tensor_unit_left {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.tensor (.id unitObj) f) f
  | tensor_unit_right {a b : Obj} (f : QuantExpr R k z t a b) :
      QuantRel R k z t (.tensor f (.id unitObj))
        (QuantExpr.cast (List.append_nil a).symm (List.append_nil b).symm f)
  | add_tensor {a₁ b₁ a₂ b₂ : Obj} (f g : QuantExpr R k z t a₁ b₁)
      (h : QuantExpr R k z t a₂ b₂) :
      QuantRel R k z t (.tensor (.add f g) h) (.add (.tensor f h) (.tensor g h))
  | tensor_add {a₁ b₁ a₂ b₂ : Obj} (f : QuantExpr R k z t a₁ b₁)
      (g h : QuantExpr R k z t a₂ b₂) :
      QuantRel R k z t (.tensor f (.add g h)) (.add (.tensor f g) (.tensor f h))
  | smul_tensor {a₁ b₁ a₂ b₂ : Obj} (r : R) (f : QuantExpr R k z t a₁ b₁)
      (g : QuantExpr R k z t a₂ b₂) :
      QuantRel R k z t (.tensor (.smul r f) g) (.smul r (.tensor f g))
  | tensor_smul {a₁ b₁ a₂ b₂ : Obj} (f : QuantExpr R k z t a₁ b₁) (r : R)
      (g : QuantExpr R k z t a₂ b₂) :
      QuantRel R k z t (.tensor f (.smul r g)) (.smul r (.tensor f g))
  | dot_comp_dotInv :
      QuantRel R k z t (.comp (.gen .dot) (.gen .dotInv)) (.id E)
  | dotInv_comp_dot :
      QuantRel R k z t (.comp (.gen .dotInv) (.gen .dot)) (.id E)
  | posCrossing_comp_negCrossing :
      QuantRel R k z t (.comp (.gen .posCrossing) (.gen .negCrossing)) (.id (E ++ E))
  | negCrossing_comp_posCrossing :
      QuantRel R k z t (.comp (.gen .negCrossing) (.gen .posCrossing)) (.id (E ++ E))
  | skein :
      QuantRel R k z t (.add (.gen .posCrossing) (.neg (.gen .negCrossing)))
        (.smul (z : R) (.id (E ++ E)))
  | braid :
      QuantRel R k z t
        (.comp (b := [.up, .up, .up])
          (.comp (b := [.up, .up, .up])
            (.tensor (.gen .posCrossing) (.id E))
            (.tensor (.id E) (.gen .posCrossing)))
          (.tensor (.gen .posCrossing) (.id E)))
        (.comp (b := [.up, .up, .up])
          (.comp (b := [.up, .up, .up])
            (.tensor (.id E) (.gen .posCrossing))
            (.tensor (.gen .posCrossing) (.id E)))
          (.tensor (.id E) (.gen .posCrossing)))
  | dot_slide :
      QuantRel R k z t
        (.comp (.tensor (.gen .dot) (.id E)) (.gen .negCrossing))
        (.comp (.gen .posCrossing) (.tensor (.id E) (.gen .dot)))
  | right_zigzag_up :
      QuantRel R k z t
        (.comp (b := [.up, .down, .up])
          (.tensor (.id E) (.gen .rightCup)) (.tensor (.gen .rightCap) (.id E)))
        (.id E)
  | right_zigzag_down :
      QuantRel R k z t
        (.comp (b := [.down, .up, .down])
          (.tensor (.gen .rightCup) (.id F)) (.tensor (.id F) (.gen .rightCap)))
        (.id F)
  | inv_pos_EF (hk : 0 ≤ k) :
      QuantRel R k z t
        (.add (.comp QuantExpr.posRightCrossingExpr (.gen (.negLeftCrossing hk)))
          (QuantExpr.finSum k.toNat fun r ↦
            .comp (.comp (.tensor (QuantExpr.dotPow r.val) (.id F)) (.gen .rightCap))
              (.gen (.leftCup hk r))))
        (.id (E ++ F))
  | inv_pos_FE (hk : 0 ≤ k) :
      QuantRel R k z t (.comp (.gen (.negLeftCrossing hk)) QuantExpr.posRightCrossingExpr)
        (.id (F ++ E))
  | inv_pos_cross_cap (hk : 0 ≤ k) (r : Fin k.toNat) :
      QuantRel R k z t
        (.comp (.gen (.negLeftCrossing hk))
          (.comp (.tensor (QuantExpr.dotPow r.val) (.id F)) (.gen .rightCap)))
        (.zero (F ++ E) unitObj)
  | inv_pos_cup_cross (hk : 0 ≤ k) (r : Fin k.toNat) :
      QuantRel R k z t (.comp (.gen (.leftCup hk r)) QuantExpr.posRightCrossingExpr)
        (.zero unitObj (F ++ E))
  | inv_pos_cup_cap (hk : 0 ≤ k) (r s : Fin k.toNat) :
      QuantRel R k z t
        (.comp (.gen (.leftCup hk r))
          (.comp (.tensor (QuantExpr.dotPow s.val) (.id F)) (.gen .rightCap)))
        (if r = s then .id unitObj else .zero unitObj unitObj)
  | inv_neg_FE (hk : k < 0) :
      QuantRel R k z t
        (.add (.comp (.gen (.posLeftCrossing hk)) QuantExpr.negRightCrossingExpr)
          (QuantExpr.finSum (-k).toNat fun r ↦
            .comp (.gen (.leftCap hk r))
              (.comp (.gen .rightCup) (.tensor (.id F) (QuantExpr.dotPow r.val)))))
        (.id (F ++ E))
  | inv_neg_EF (hk : k < 0) :
      QuantRel R k z t (.comp QuantExpr.negRightCrossingExpr (.gen (.posLeftCrossing hk)))
        (.id (E ++ F))
  | inv_neg_cross_cap (hk : k < 0) (r : Fin (-k).toNat) :
      QuantRel R k z t (.comp QuantExpr.negRightCrossingExpr (.gen (.leftCap hk r)))
        (.zero (E ++ F) unitObj)
  | inv_neg_cup_cross (hk : k < 0) (r : Fin (-k).toNat) :
      QuantRel R k z t
        (.comp (.comp (.gen .rightCup) (.tensor (.id F) (QuantExpr.dotPow r.val)))
          (.gen (.posLeftCrossing hk)))
        (.zero unitObj (E ++ F))
  | inv_neg_cup_cap (hk : k < 0) (r s : Fin (-k).toNat) :
      QuantRel R k z t
        (.comp (.comp (.gen .rightCup) (.tensor (.id F) (QuantExpr.dotPow r.val)))
          (.gen (.leftCap hk s)))
        (if r = s then .id unitObj else .zero unitObj unitObj)
  | curl_pos (hk : 0 < k) :
      QuantRel R k z t
        (.comp (.gen (.leftCup hk.le ⟨k.toNat - 1, by omega⟩))
          (.comp (.tensor (.gen .dotInv) (.id F)) (.gen .rightCap)))
        (.smul (-(t : R) ^ 2) (.id unitObj))
  | curl_neg (hk : k < 0) :
      QuantRel R k z t
        (.comp (.gen .rightCup)
          (.comp (.tensor QuantExpr.downDotInvExpr (.id E))
            (.gen (.leftCap hk ⟨(-k).toNat - 1, by omega⟩))))
        (.smul (-((t⁻¹ : Rˣ) : R) ^ 2) (.id unitObj))
  | curl_zero (hk : k = 0) :
      QuantRel R k z t
        (.comp (.gen .rightCup)
          (.comp (.gen (.negLeftCrossing (le_of_eq hk.symm))) (.gen .rightCap)))
        (.smul ((1 - ((t⁻¹ : Rˣ) : R) ^ 2) * ((z⁻¹ : Rˣ) : R)) (.id unitObj))

end CategoryTheory.Heisenberg
