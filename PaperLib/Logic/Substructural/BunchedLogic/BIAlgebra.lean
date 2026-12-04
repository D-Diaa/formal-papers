module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Order.Heyting.Basic

/-!
# BI Algebras, Partial Commutative Monoids, Powerset BI Algebras, and BIS4 Algebras

This module develops the algebraic and resource-monoid foundations of the Logic of Bunched
Implications (`BI`) and its intuitionistic S4 modal extension (`BIS4`) over arbitrary
universe-polymorphic carriers:

1. **BI algebras (`BIAlgebra`)**: bounded Heyting algebras equipped with a commutative,
   associative, monotone separating conjunction `BIAlgebra.sep` with unit `BIAlgebra.emp` and a
   right-adjoint magic wand `BIAlgebra.wand` satisfying the residuation adjunction
   `BIAlgebra.sep a b ≤ c ↔ a ≤ BIAlgebra.wand b c`. We also construct the canonical cartesian BI
   algebra `CartesianBI H` on any `HeytingAlgebra H`.
2. **Partial commutative monoids and powerset BI algebras (`PCM`, `pcmEmp`, `pcmSep`, `pcmWand`)**:
   partial commutative monoids `(M, unit, mul)` with Kleisli-associative partial multiplication
   `M → M → Option M` (including the embedding `PCM.ofCommMonoid` of total commutative monoids),
   the Day-convolution residuated monoidal operations on `Set M` giving `BIAlgebra (Set M)`, and
   the canonical two-element strictly partial witness `ExclusiveResource`.
3. **BIS4 algebras (`BIS4Algebra`)**: BI algebras equipped with a monotone intuitionistic S4
   interior modality `BIS4Algebra.box` satisfying reflexivity (`box p ≤ p`), idempotence
   (`box p ≤ box (box p)`), preservation of `⊤` and `emp`, meet preservation, and lax monoidal
   compatibility `sep (box p) (box q) ≤ box (sep p q)`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `PaperLib.BunchedLogic.BIAlgebra`: algebraic semantics of the Logic of Bunched Implications.
* `PaperLib.BunchedLogic.CartesianBI`: wrapper endowing any `HeytingAlgebra` with a cartesian
  `BIAlgebra` structure (`emp = ⊤`, `sep = (· ⊓ ·)`, `wand = (· ⇨ ·)`).
* `PaperLib.BunchedLogic.PCM`: partial commutative monoid, with embedding `PCM.ofCommMonoid`.
* `PaperLib.BunchedLogic.pcmEmp`, `PaperLib.BunchedLogic.pcmSep`, `PaperLib.BunchedLogic.pcmWand`,
  `PaperLib.BunchedLogic.instBIAlgebraSet`: powerset BI algebra on `Set M` for `[PCM M]`.
* `PaperLib.BunchedLogic.ExclusiveResource`,
  `PaperLib.BunchedLogic.instPCMExclusiveResource`: strictly partial two-element
  exclusive-ownership PCM.
* `PaperLib.BunchedLogic.BIS4Algebra`: BI algebra with an intuitionistic S4 necessity modality.

## References

* O'Hearn and Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. 5(2):215–244, 1999.
* Bierman and de Paiva, *On an Intuitionistic Modal Logic*, Studia Logica 65:383–416, 2000.
* Alechina, Mendler, de Paiva, and Ritter, *Categorical and Kripke Semantics for Constructive S4
  Modal Logic*, CSL 2001, LNCS 2142, pp. 292–307, 2001.
* Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series
  26, Springer, 2002.
* Galatos and Jipsen, *Distributive Residuated Binars*, Algebra Universalis 78:213–228, 2017.
* Frumin, *Semantic Cut Elimination for the Logic of Bunched Implications, Formalized in Coq*,
  CPP 2022, ACM, pp. 291–306, 2022.
-/

public section

namespace PaperLib.BunchedLogic

open Set

/-! ### 1. BI Algebras -/

/-- A BI algebra is a bounded Heyting algebra equipped with a commutative, associative, monotone
separating conjunction `sep` with unit `emp` and a magic wand operation `wand` forming a
residuated pair: `sep a b ≤ c ↔ a ≤ wand b c`. -/
class BIAlgebra (B : Type*) [HeytingAlgebra B] where
  /-- Multiplicative unit `emp`. -/
  emp : B
  /-- Separating conjunction `*`. -/
  sep : B → B → B
  /-- Magic wand `-*` (right adjoint to `sep`). -/
  wand : B → B → B
  /-- Monotonicity of `sep` in both arguments. -/
  sep_mono : ∀ {a₁ a₂ b₁ b₂ : B}, a₁ ≤ a₂ → b₁ ≤ b₂ → sep a₁ b₁ ≤ sep a₂ b₂
  /-- Commutativity of `sep`. -/
  sep_comm : ∀ a b : B, sep a b = sep b a
  /-- Associativity of `sep`. -/
  sep_assoc : ∀ a b c : B, sep (sep a b) c = sep a (sep b c)
  /-- Left unit law for `emp` and `sep`. -/
  emp_sep : ∀ a : B, sep emp a = a
  /-- Residuation adjunction `sep a b ≤ c ↔ a ≤ wand b c`. -/
  sep_le_iff_le_wand : ∀ a b c : B, sep a b ≤ c ↔ a ≤ wand b c

namespace BIAlgebra

variable {B : Type*} [HeytingAlgebra B] [BIAlgebra B]

attribute [simp] emp_sep

/-- Right unit law for `sep` and `emp`. -/
@[simp]
theorem sep_emp (a : B) : sep a emp = a := by
  rw [sep_comm, emp_sep]

/-- Monotonicity of `sep` in its left argument. -/
theorem sep_mono_left {a₁ a₂ : B} (h : a₁ ≤ a₂) (b : B) : sep a₁ b ≤ sep a₂ b :=
  sep_mono h le_rfl

/-- Monotonicity of `sep` in its right argument. -/
theorem sep_mono_right (a : B) {b₁ b₂ : B} (h : b₁ ≤ b₂) : sep a b₁ ≤ sep a b₂ :=
  sep_mono le_rfl h

/-- Left-commutativity of `sep`. -/
theorem sep_left_comm (a b c : B) : sep a (sep b c) = sep b (sep a c) := by
  rw [← sep_assoc, sep_comm a b, sep_assoc]

/-- Right-commutativity of `sep`. -/
theorem sep_right_comm (a b c : B) : sep (sep a b) c = sep (sep a c) b := by
  rw [sep_assoc, sep_comm b c, ← sep_assoc]

/-- Symmetric residuation adjunction in the right factor: `sep a b ≤ c ↔ b ≤ wand a c`. -/
theorem sep_le_iff_le_wand_right (a b c : B) : sep a b ≤ c ↔ b ≤ wand a c := by
  rw [sep_comm, sep_le_iff_le_wand]

/-- Symmetry of the residuated magic wand adjunction: `a ≤ wand b c ↔ b ≤ wand a c`. -/
theorem le_wand_comm (a b c : B) : a ≤ wand b c ↔ b ≤ wand a c := by
  rw [← sep_le_iff_le_wand, sep_le_iff_le_wand_right]

/-- Elimination law (modus ponens) for `wand` on the left: `sep (wand a b) a ≤ b`. -/
theorem sep_wand_le (a b : B) : sep (wand a b) a ≤ b :=
  (sep_le_iff_le_wand (wand a b) a b).mpr le_rfl

/-- Elimination law (modus ponens) for `wand` on the right: `sep a (wand a b) ≤ b`. -/
theorem sep_wand_le' (a b : B) : sep a (wand a b) ≤ b := by
  rw [sep_comm]
  exact sep_wand_le a b

/-- Unit of the `sep`-`wand` adjunction on the left: `a ≤ wand b (sep a b)`. -/
theorem le_wand_sep (a b : B) : a ≤ wand b (sep a b) :=
  (sep_le_iff_le_wand a b (sep a b)).mp le_rfl

/-- Unit of the `sep`-`wand` adjunction on the right: `b ≤ wand a (sep a b)`. -/
theorem le_wand_sep' (a b : B) : b ≤ wand a (sep a b) :=
  (sep_le_iff_le_wand_right a b (sep a b)).mp le_rfl

/-- `wand` is antitonic in its first argument and monotonic in its second argument. -/
theorem wand_mono {a₁ a₂ b₁ b₂ : B} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    wand a₁ b₁ ≤ wand a₂ b₂ := by
  rw [← sep_le_iff_le_wand]
  calc
    sep (wand a₁ b₁) a₂ ≤ sep (wand a₁ b₁) a₁ := sep_mono le_rfl ha
    _ ≤ b₁ := sep_wand_le a₁ b₁
    _ ≤ b₂ := hb

/-- `wand` is antitonic in its left argument. -/
theorem wand_mono_left {a₁ a₂ : B} (ha : a₂ ≤ a₁) (b : B) : wand a₁ b ≤ wand a₂ b :=
  wand_mono ha le_rfl

/-- `wand` is monotonic in its right argument. -/
theorem wand_mono_right (a : B) {b₁ b₂ : B} (hb : b₁ ≤ b₂) : wand a b₁ ≤ wand a b₂ :=
  wand_mono le_rfl hb

/-- `sep` with `⊥` on the left yields `⊥` (since `sep · a` is a lower adjoint). -/
@[simp]
theorem sep_bot_left (a : B) : sep ⊥ a = ⊥ :=
  le_bot_iff.mp ((sep_le_iff_le_wand ⊥ a ⊥).mpr bot_le)

/-- `sep` with `⊥` on the right yields `⊥`. -/
@[simp]
theorem sep_bot_right (a : B) : sep a ⊥ = ⊥ := by
  rw [sep_comm, sep_bot_left]

/-- `wand` from `⊥` is `⊤`. -/
@[simp]
theorem bot_wand (a : B) : wand ⊥ a = ⊤ := by
  rw [← top_le_iff, ← sep_le_iff_le_wand, sep_bot_right]
  exact bot_le

/-- `wand` into `⊤` is `⊤`. -/
@[simp]
theorem wand_top (a : B) : wand a ⊤ = ⊤ := by
  rw [← top_le_iff, ← sep_le_iff_le_wand]
  exact le_top

/-- `wand` with `emp` on the left is the identity. -/
@[simp]
theorem emp_wand (a : B) : wand emp a = a := by
  apply le_antisymm
  · calc
      wand emp a = sep (wand emp a) emp := (sep_emp _).symm
      _ ≤ a := sep_wand_le emp a
  · rw [← sep_le_iff_le_wand, sep_emp]

/-- Deduction theorem for `emp` and `wand`: `emp ≤ wand a b ↔ a ≤ b`. -/
theorem le_emp_wand_iff (a b : B) : emp ≤ wand a b ↔ a ≤ b := by
  rw [← sep_le_iff_le_wand, emp_sep]

/-- `sep` distributes over binary suprema `⊔` in its left argument. -/
theorem sep_sup_left (a b c : B) : sep (a ⊔ b) c = sep a c ⊔ sep b c := by
  apply le_antisymm
  · rw [sep_le_iff_le_wand, sup_le_iff, ← sep_le_iff_le_wand, ← sep_le_iff_le_wand]
    exact ⟨le_sup_left, le_sup_right⟩
  · exact sup_le (sep_mono le_sup_left le_rfl) (sep_mono le_sup_right le_rfl)

/-- `sep` distributes over binary suprema `⊔` in its right argument. -/
theorem sep_sup_right (a b c : B) : sep a (b ⊔ c) = sep a b ⊔ sep a c := by
  rw [sep_comm a (b ⊔ c), sep_sup_left, sep_comm b a, sep_comm c a]

/-- Sub-distributivity of `sep` over `⊓` on the left. -/
theorem sep_inf_le_left (a b c : B) : sep (a ⊓ b) c ≤ sep a c ⊓ sep b c :=
  le_inf (sep_mono inf_le_left le_rfl) (sep_mono inf_le_right le_rfl)

/-- Sub-distributivity of `sep` over `⊓` on the right. -/
theorem sep_inf_le_right (a b c : B) : sep a (b ⊓ c) ≤ sep a b ⊓ sep a c :=
  le_inf (sep_mono le_rfl inf_le_left) (sep_mono le_rfl inf_le_right)

/-- `wand` preserves binary infima in its right argument. -/
theorem wand_inf (a b c : B) : wand a (b ⊓ c) = wand a b ⊓ wand a c := by
  apply le_antisymm
  · exact le_inf (wand_mono le_rfl inf_le_left) (wand_mono le_rfl inf_le_right)
  · rw [← sep_le_iff_le_wand, le_inf_iff, sep_le_iff_le_wand, sep_le_iff_le_wand]
    exact ⟨inf_le_left, inf_le_right⟩

/-- `wand` converts binary suprema in its left argument into binary infima. -/
theorem sup_wand (a b c : B) : wand (a ⊔ b) c = wand a c ⊓ wand b c := by
  apply le_antisymm
  · exact le_inf (wand_mono le_sup_left le_rfl) (wand_mono le_sup_right le_rfl)
  · rw [← sep_le_iff_le_wand, sep_comm, sep_sup_left]
    refine sup_le ?_ ?_
    · rw [sep_comm, sep_le_iff_le_wand]
      exact inf_le_left
    · rw [sep_comm, sep_le_iff_le_wand]
      exact inf_le_right

/-- Currying identity for `sep` and `wand`: `wand (sep a b) c = wand a (wand b c)`. -/
theorem wand_wand (a b c : B) : wand (sep a b) c = wand a (wand b c) := by
  apply le_antisymm
  · rw [← sep_le_iff_le_wand, ← sep_le_iff_le_wand, sep_assoc]
    exact sep_wand_le (sep a b) c
  · rw [← sep_le_iff_le_wand, ← sep_assoc, sep_le_iff_le_wand, sep_le_iff_le_wand]

end BIAlgebra

/-- Type wrapper endowing any `HeytingAlgebra H` with its cartesian `BIAlgebra` structure, where
`emp = ⊤`, `sep = (· ⊓ ·)`, and `wand = (· ⇨ ·)`. -/
@[ext]
structure CartesianBI (H : Type*) where
  /-- Wrap an element of `H` in `CartesianBI H`. -/
  ofHeyting ::
  /-- Extract the underlying element of `H`. -/
  toHeyting : H

namespace CartesianBI

variable {H : Type*}

/-- Canonical equivalence between `CartesianBI H` and `H`. -/
@[expose]
def equiv : CartesianBI H ≃ H where
  toFun := toHeyting
  invFun := ofHeyting
  left_inv _ := rfl
  right_inv _ := rfl

/-- `CartesianBI H` inherits the `HeytingAlgebra` structure of `H`. -/
instance instHeytingAlgebra [HeytingAlgebra H] : HeytingAlgebra (CartesianBI H) where
  le a b := a.toHeyting ≤ b.toHeyting
  lt a b := a.toHeyting < b.toHeyting
  le_refl a := le_refl a.toHeyting
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := CartesianBI.ext (le_antisymm h₁ h₂)
  sup a b := ⟨a.toHeyting ⊔ b.toHeyting⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ⟨a.toHeyting ⊓ b.toHeyting⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  compl a := ⟨a.toHeytingᶜ⟩
  himp a b := ⟨a.toHeyting ⇨ b.toHeyting⟩
  le_himp_iff _ _ _ := le_himp_iff
  himp_bot a := CartesianBI.ext (himp_bot a.toHeyting)

/-- Any `HeytingAlgebra H` carries a canonical cartesian `BIAlgebra` structure on `CartesianBI H`
with `emp = ⊤`, `sep = (· ⊓ ·)`, and `wand = (· ⇨ ·)`. -/
instance instBIAlgebra [HeytingAlgebra H] : BIAlgebra (CartesianBI H) where
  emp := ⊤
  sep a b := a ⊓ b
  wand a b := a ⇨ b
  sep_mono h₁ h₂ := inf_le_inf h₁ h₂
  sep_comm a b := inf_comm a b
  sep_assoc a b c := inf_assoc a b c
  emp_sep a := top_inf_eq a
  sep_le_iff_le_wand _ _ _ := le_himp_iff.symm

/-- Underlying element of `BIAlgebra.emp` in `CartesianBI H` is `⊤`. -/
@[simp]
theorem toHeyting_emp [HeytingAlgebra H] : (BIAlgebra.emp : CartesianBI H).toHeyting = ⊤ := rfl

/-- Underlying element of `BIAlgebra.sep a b` in `CartesianBI H` is
`a.toHeyting ⊓ b.toHeyting`. -/
@[simp]
theorem toHeyting_sep [HeytingAlgebra H] (a b : CartesianBI H) :
    (BIAlgebra.sep a b).toHeyting = a.toHeyting ⊓ b.toHeyting := rfl

/-- Underlying element of `BIAlgebra.wand a b` in `CartesianBI H` is
`a.toHeyting ⇨ b.toHeyting`. -/
@[simp]
theorem toHeyting_wand [HeytingAlgebra H] (a b : CartesianBI H) :
    (BIAlgebra.wand a b).toHeyting = a.toHeyting ⇨ b.toHeyting := rfl

end CartesianBI

/-! ### 2. Partial Commutative Monoids and Powerset BI Algebras -/

/-- A partial commutative monoid (PCM) is a type `M` equipped with a unit element `unit : M` and a
partial binary operation `mul : M → M → Option M` that is commutative, associative (in the Kleisli
sense for `Option`), and has `unit` as identity. -/
class PCM (M : Type*) where
  /-- Unit element `e` of the partial commutative monoid. -/
  unit : M
  /-- Partial multiplication `x · y`, returning `none` when undefined. -/
  mul : M → M → Option M
  /-- Commutativity of partial multiplication. -/
  mul_comm : ∀ x y : M, mul x y = mul y x
  /-- Associativity of partial multiplication. -/
  mul_assoc : ∀ x y z : M,
    (mul x y).bind (fun xy ↦ mul xy z) = (mul y z).bind (fun yz ↦ mul x yz)
  /-- Left unit law: `unit · x = some x`. -/
  unit_mul : ∀ x : M, mul unit x = some x

namespace PCM

variable {M : Type*} [PCM M]

attribute [simp] unit_mul

/-- Right unit law for a partial commutative monoid: `x · unit = some x`. -/
@[simp]
theorem mul_unit (x : M) : mul x unit = some x := by
  rw [mul_comm, unit_mul]

/-- Elementwise associativity of `PCM.mul` from left-associated to right-associated products. -/
theorem mul_assoc_some {x y z xy xyz : M} (hxy : mul x y = some xy)
    (hxyz : mul xy z = some xyz) :
    ∃ yz, mul y z = some yz ∧ mul x yz = some xyz := by
  have h := mul_assoc x y z
  rw [hxy, Option.bind_some, hxyz] at h
  cases hyz : mul y z with
  | none =>
    rw [hyz, Option.bind_none] at h
    cases h
  | some yz =>
    rw [hyz, Option.bind_some] at h
    exact ⟨yz, rfl, h.symm⟩

/-- Elementwise associativity of `PCM.mul` from right-associated to left-associated products. -/
theorem mul_assoc_some' {x y z yz xyz : M} (hyz : mul y z = some yz)
    (hxyz : mul x yz = some xyz) :
    ∃ xy, mul x y = some xy ∧ mul xy z = some xyz := by
  have h := mul_assoc x y z
  rw [hyz, Option.bind_some, hxyz] at h
  cases hxy : mul x y with
  | none =>
    rw [hxy, Option.bind_none] at h
    cases h
  | some xy =>
    rw [hxy, Option.bind_some] at h
    exact ⟨xy, rfl, h⟩

/-- Any total commutative monoid `M` is a partial commutative monoid with `unit = 1` and
`mul x y = some (x * y)`. -/
@[expose, instance_reducible]
def ofCommMonoid (M : Type*) [CommMonoid M] : PCM M where
  unit := 1
  mul x y := some (x * y)
  mul_comm x y := congrArg some (CommMonoid.mul_comm x y)
  mul_assoc x y z := by simp [Semigroup.mul_assoc]
  unit_mul x := congrArg some (one_mul x)

/-- Low-priority instance endowing any total `CommMonoid M` with its total `PCM M` structure. -/
instance (priority := 100) instOfCommMonoid (M : Type*) [CommMonoid M] : PCM M :=
  ofCommMonoid M

/-- The unit of `PCM.ofCommMonoid M` is `1`. -/
@[simp]
theorem ofCommMonoid_unit (M : Type*) [CommMonoid M] :
    (ofCommMonoid M).unit = 1 := rfl

/-- Partial multiplication in `PCM.ofCommMonoid M` is `some (x * y)`. -/
@[simp]
theorem ofCommMonoid_mul (M : Type*) [CommMonoid M] (x y : M) :
    (ofCommMonoid M).mul x y = some (x * y) := rfl

end PCM

section PowersetBI

variable {M : Type*} [PCM M]

/-- The powerset multiplicative unit `{e}` in `Set M`. -/
@[expose]
def pcmEmp : Set M := {PCM.unit}

/-- The powerset separating conjunction `X • Y = {z | ∃ x ∈ X, ∃ y ∈ Y, x · y = some z}`. -/
@[expose]
def pcmSep (X Y : Set M) : Set M :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, PCM.mul x y = some z}

/-- The powerset magic wand `X -• Y = {z | ∀ x ∈ X, ∀ w, z · x = some w → w ∈ Y}`. -/
@[expose]
def pcmWand (X Y : Set M) : Set M :=
  {z | ∀ x ∈ X, ∀ w, PCM.mul z x = some w → w ∈ Y}

/-- Definitional equation for `pcmEmp`. -/
theorem pcmEmp_def : (pcmEmp : Set M) = {PCM.unit} := rfl

/-- Definitional equation for `pcmSep`. -/
theorem pcmSep_def (X Y : Set M) :
    pcmSep X Y = {z | ∃ x ∈ X, ∃ y ∈ Y, PCM.mul x y = some z} := rfl

/-- Definitional equation for `pcmWand`. -/
theorem pcmWand_def (X Y : Set M) :
    pcmWand X Y = {z | ∀ x ∈ X, ∀ w, PCM.mul z x = some w → w ∈ Y} := rfl

/-- Membership in `pcmEmp`. -/
@[simp]
theorem mem_pcmEmp {z : M} : z ∈ (pcmEmp : Set M) ↔ z = PCM.unit :=
  Iff.rfl

/-- Membership in `pcmSep X Y`. -/
@[simp]
theorem mem_pcmSep {X Y : Set M} {z : M} :
    z ∈ pcmSep X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, PCM.mul x y = some z :=
  Iff.rfl

/-- Membership in `pcmWand X Y`. -/
@[simp]
theorem mem_pcmWand {X Y : Set M} {z : M} :
    z ∈ pcmWand X Y ↔ ∀ x ∈ X, ∀ w, PCM.mul z x = some w → w ∈ Y :=
  Iff.rfl

/-- `pcmSep` is monotone in both arguments. -/
theorem pcmSep_mono {X₁ X₂ Y₁ Y₂ : Set M} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    pcmSep X₁ Y₁ ⊆ pcmSep X₂ Y₂ := by
  rintro z ⟨x, hx, y, hy, hmul⟩
  exact ⟨x, hX hx, y, hY hy, hmul⟩

/-- `pcmSep` is commutative on `Set M`. -/
theorem pcmSep_comm (X Y : Set M) : pcmSep X Y = pcmSep Y X := by
  ext z
  simp only [mem_pcmSep]
  constructor
  · rintro ⟨x, hx, y, hy, hmul⟩
    exact ⟨y, hy, x, hx, by rw [PCM.mul_comm, hmul]⟩
  · rintro ⟨y, hy, x, hx, hmul⟩
    exact ⟨x, hx, y, hy, by rw [PCM.mul_comm, hmul]⟩

/-- `pcmSep` is associative on `Set M`. -/
theorem pcmSep_assoc (X Y Z : Set M) :
    pcmSep (pcmSep X Y) Z = pcmSep X (pcmSep Y Z) := by
  ext w
  simp only [mem_pcmSep]
  constructor
  · rintro ⟨xy, ⟨x, hx, y, hy, hxy⟩, z, hz, hxyz⟩
    obtain ⟨yz, hyz, hxyz'⟩ := PCM.mul_assoc_some hxy hxyz
    exact ⟨x, hx, yz, ⟨y, hy, z, hz, hyz⟩, hxyz'⟩
  · rintro ⟨x, hx, yz, ⟨y, hy, z, hz, hyz⟩, hxyz⟩
    obtain ⟨xy, hxy, hxyz'⟩ := PCM.mul_assoc_some' hyz hxyz
    exact ⟨xy, ⟨x, hx, y, hy, hxy⟩, z, hz, hxyz'⟩

/-- Left unit law for `pcmEmp` and `pcmSep`. -/
@[simp]
theorem pcmEmp_pcmSep (X : Set M) : pcmSep pcmEmp X = X := by
  ext z
  simp only [mem_pcmSep, mem_pcmEmp]
  constructor
  · rintro ⟨x, rfl, y, hy, hmul⟩
    rw [PCM.unit_mul, Option.some.injEq] at hmul
    exact hmul ▸ hy
  · intro hz
    exact ⟨PCM.unit, rfl, z, hz, PCM.unit_mul z⟩

/-- Right unit law for `pcmSep` and `pcmEmp`. -/
@[simp]
theorem pcmSep_pcmEmp (X : Set M) : pcmSep X pcmEmp = X := by
  rw [pcmSep_comm, pcmEmp_pcmSep]

/-- Residuation adjunction between `pcmSep` and `pcmWand` on `Set M`:
`pcmSep X Y ⊆ Z ↔ X ⊆ pcmWand Y Z`. -/
theorem pcmSep_subset_iff_subset_pcmWand (X Y Z : Set M) :
    pcmSep X Y ⊆ Z ↔ X ⊆ pcmWand Y Z := by
  constructor
  · intro h x hx y hy w hmul
    exact h ⟨x, hx, y, hy, hmul⟩
  · rintro h w ⟨x, hx, y, hy, hmul⟩
    exact h hx y hy w hmul

/-- Right residuation adjunction between `pcmSep` and `pcmWand`:
`pcmSep X Y ⊆ Z ↔ Y ⊆ pcmWand X Z`. -/
theorem pcmSep_subset_iff_subset_pcmWand_right (X Y Z : Set M) :
    pcmSep X Y ⊆ Z ↔ Y ⊆ pcmWand X Z := by
  rw [pcmSep_comm, pcmSep_subset_iff_subset_pcmWand]

/-- `pcmWand` is antitonic in its first argument and monotonic in its second argument. -/
theorem pcmWand_mono {X₁ X₂ Y₁ Y₂ : Set M} (hX : X₂ ⊆ X₁) (hY : Y₁ ⊆ Y₂) :
    pcmWand X₁ Y₁ ⊆ pcmWand X₂ Y₂ := by
  intro z hz x hx w hmul
  exact hY (hz x (hX hx) w hmul)

/-- Elimination law for `pcmWand` on the left: `pcmSep (pcmWand X Y) X ⊆ Y`. -/
theorem pcmSep_pcmWand_subset (X Y : Set M) : pcmSep (pcmWand X Y) X ⊆ Y :=
  (pcmSep_subset_iff_subset_pcmWand (pcmWand X Y) X Y).mpr Subset.rfl

/-- Elimination law for `pcmWand` on the right: `pcmSep X (pcmWand X Y) ⊆ Y`. -/
theorem pcmSep_pcmWand_subset' (X Y : Set M) : pcmSep X (pcmWand X Y) ⊆ Y := by
  rw [pcmSep_comm]
  exact pcmSep_pcmWand_subset X Y

/-- The powerset `Set M` of any partial commutative monoid `M` forms a `BIAlgebra`. -/
instance instBIAlgebraSet : BIAlgebra (Set M) where
  emp := pcmEmp
  sep := pcmSep
  wand := pcmWand
  sep_mono := pcmSep_mono
  sep_comm := pcmSep_comm
  sep_assoc := pcmSep_assoc
  emp_sep := pcmEmp_pcmSep
  sep_le_iff_le_wand := pcmSep_subset_iff_subset_pcmWand

/-- `BIAlgebra.emp` on `Set M` is `pcmEmp`. -/
@[simp]
theorem set_bi_emp_eq : (BIAlgebra.emp : Set M) = pcmEmp := rfl

/-- `BIAlgebra.sep` on `Set M` is `pcmSep`. -/
@[simp]
theorem set_bi_sep_eq (X Y : Set M) : BIAlgebra.sep X Y = pcmSep X Y := rfl

/-- `BIAlgebra.wand` on `Set M` is `pcmWand`. -/
@[simp]
theorem set_bi_wand_eq (X Y : Set M) : BIAlgebra.wand X Y = pcmWand X Y := rfl

/-- `pcmSep` with `∅` on the left is `∅`. -/
@[simp]
theorem pcmSep_empty_left (X : Set M) : pcmSep ∅ X = ∅ :=
  BIAlgebra.sep_bot_left X

/-- `pcmSep` with `∅` on the right is `∅`. -/
@[simp]
theorem pcmSep_empty_right (X : Set M) : pcmSep X ∅ = ∅ :=
  BIAlgebra.sep_bot_right X

/-- `pcmSep` distributes over set union on the left. -/
theorem pcmSep_union_left (X Y Z : Set M) :
    pcmSep (X ∪ Y) Z = pcmSep X Z ∪ pcmSep Y Z :=
  BIAlgebra.sep_sup_left X Y Z

/-- `pcmSep` distributes over set union on the right. -/
theorem pcmSep_union_right (X Y Z : Set M) :
    pcmSep X (Y ∪ Z) = pcmSep X Y ∪ pcmSep X Z :=
  BIAlgebra.sep_sup_right X Y Z

end PowersetBI

/-- Canonical two-element exclusive-ownership resource carrier (`zero` for empty permission, `one`
for exclusive ownership), witnessing a strictly partial `PCM` where `mul one one = none`. -/
inductive ExclusiveResource : Type
  /-- Empty resource permission (unit element). -/
  | zero : ExclusiveResource
  /-- Exclusive non-duplicable resource permission (`one · one` is undefined). -/
  | one : ExclusiveResource
  deriving DecidableEq

/-- Default inhabited instance for `ExclusiveResource`, given by `ExclusiveResource.zero`. -/
instance instInhabitedExclusiveResource : Inhabited ExclusiveResource := ⟨.zero⟩

/-- Strictly partial `PCM` structure on `ExclusiveResource` in which combining `one` with `one` is
undefined (`none`). -/
instance instPCMExclusiveResource : PCM ExclusiveResource where
  unit := .zero
  mul
    | .zero, y => some y
    | x, .zero => some x
    | .one, .one => none
  mul_comm x y := by cases x <;> cases y <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  unit_mul x := by cases x <;> rfl

/-- Separating conjunction of `{ExclusiveResource.one}` with itself in `Set ExclusiveResource` is
empty because `PCM.mul .one .one = none`. -/
theorem exclusiveResource_sep_one_one :
    BIAlgebra.sep ({ExclusiveResource.one} : Set ExclusiveResource) {.one} = ∅ := by
  ext z
  simp only [set_bi_sep_eq, mem_pcmSep, mem_singleton_iff, mem_empty_iff_false, iff_false]
  rintro ⟨x, rfl, y, rfl, hmul⟩
  cases hmul

/-! ### 3. BIS4 Algebras -/

/-- A BIS4 algebra is a BI algebra equipped with a monotone intuitionistic S4 necessity (interior)
modality `box` satisfying `box p ≤ p`, `box p ≤ box (box p)`, `⊤ = box ⊤`, `emp = box emp`,
`box p ⊓ box q ≤ box (p ⊓ q)`, and `sep (box p) (box q) ≤ box (sep p q)`. -/
class BIS4Algebra (B : Type*) [HeytingAlgebra B] extends BIAlgebra B where
  /-- The intuitionistic S4 necessity / interior modality `□`. -/
  box : B → B
  /-- Monotonicity of `box`. -/
  box_mono : ∀ {p q : B}, p ≤ q → box p ≤ box q
  /-- Reflexivity (elimination / T-law): `box p ≤ p`. -/
  box_le : ∀ p : B, box p ≤ p
  /-- Transitivity (idempotence / 4-law): `box p ≤ box (box p)`. -/
  box_idem : ∀ p : B, box p ≤ box (box p)
  /-- Necessitation of additive truth: `⊤ = box ⊤`. -/
  top_eq_box_top : (⊤ : B) = box ⊤
  /-- Necessitation of multiplicative unit: `emp = box emp`. -/
  emp_eq_box_emp : emp = box emp
  /-- Sub-multiplicativity over additive conjunction: `box p ⊓ box q ≤ box (p ⊓ q)`. -/
  box_inf_le : ∀ p q : B, box p ⊓ box q ≤ box (p ⊓ q)
  /-- Lax monoidal compatibility with separating conjunction:
  `sep (box p) (box q) ≤ box (sep p q)`. -/
  box_sep_le : ∀ p q : B, sep (box p) (box q) ≤ box (sep p q)

namespace BIS4Algebra

variable {B : Type*} [HeytingAlgebra B] [BIS4Algebra B]

/-- Idempotence of `box`: `box (box p) = box p`. -/
@[simp]
theorem box_box_eq (p : B) : box (box p) = box p :=
  le_antisymm (box_le (box p)) (box_idem p)

/-- Preservation of `⊤` by `box`: `box ⊤ = ⊤`. -/
@[simp]
theorem box_top : box (⊤ : B) = ⊤ :=
  top_eq_box_top.symm

/-- Preservation of `emp` by `box`: `box emp = emp`. -/
@[simp]
theorem box_emp : box (BIAlgebra.emp : B) = BIAlgebra.emp :=
  emp_eq_box_emp.symm

/-- Preservation of binary meets `⊓` by `box`: `box (p ⊓ q) = box p ⊓ box q`. -/
@[simp]
theorem box_inf_eq (p q : B) : box (p ⊓ q) = box p ⊓ box q :=
  le_antisymm (le_inf (box_mono inf_le_left) (box_mono inf_le_right)) (box_inf_le p q)

end BIS4Algebra

namespace CartesianBI

/-- Canonical trivial `BIS4Algebra` structure on `CartesianBI H` (`box = id`). -/
instance instBIS4Algebra {H : Type*} [HeytingAlgebra H] : BIS4Algebra (CartesianBI H) where
  box := id
  box_mono h := h
  box_le _ := le_rfl
  box_idem _ := le_rfl
  top_eq_box_top := rfl
  emp_eq_box_emp := rfl
  box_inf_le _ _ := le_rfl
  box_sep_le _ _ := le_rfl

end CartesianBI

end PaperLib.BunchedLogic
