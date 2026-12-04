/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Heyting.SemiHeyting.Pseudocomplement
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Order.Heyting.Hom

/-!
# Semi-Heyting Algebras and Dually Hemimorphic Semi-Heyting Algebras

This module formalizes Sankappanavar's variety of semi-Heyting algebras
(`PaperLib.SemiHeytingAlgebra`), their derived Heyting implication and pseudocomplementation
structures (Abad--Cornejo--Diaz Varela), morphisms and equivalences, dually hemimorphic
semi-Heyting algebras (`PaperLib.DuallyHemimorphicSemiHeyting`), and finite separating witnesses.

Deliberately, the conversions `PaperLib.SemiHeytingAlgebra.toHeytingAlgebra`,
`PaperLib.SemiHeytingAlgebra.toDistribLattice`,
`PaperLib.SemiHeytingAlgebra.toPseudocomplementedLattice`,
`PaperLib.HeytingAlgebra.toSemiHeytingAlgebra`, `PaperLib.BooleanAlgebra.toSemiHeytingAlgebra`,
`PaperLib.SemiHeytingAlgebra.prod`, `PaperLib.DuallyHemimorphicSemiHeyting.prod`, and
`PaperLib.BooleanAlgebra.toDuallyHemimorphicSemiHeyting` are `@[instance_reducible] def`s rather
than global instances so they never create typeclass diamonds with `HeytingAlgebra` or
`BooleanAlgebra` on the same carrier. Every conversion preserves the underlying lattice and
bounded order definitionally.

## Main declarations

- `PaperLib.SemiHeytingAlgebra`, `PaperLib.SemiHeytingAlgebra.ext`: Typeclass of bounded lattices
  with binary semi-Heyting implication `himp` satisfying `(SH2)-(SH4)`, together with
  extensionality on underlying order and implication.
- Derived Heyting, distributive lattice, and pseudocomplement structures:
  `PaperLib.SemiHeytingAlgebra.heytingImp`, `PaperLib.SemiHeytingAlgebra.toHeytingAlgebra`,
  `PaperLib.SemiHeytingAlgebra.toDistribLattice`, `PaperLib.SemiHeytingAlgebra.pcompl`,
  `PaperLib.SemiHeytingAlgebra.toPseudocomplementedLattice`,
  `PaperLib.SemiHeytingAlgebra.isDense_iff_exists_sup_pcompl`,
  `PaperLib.PseudocomplementedLattice.isDense_iff_exists_sup_pcompl`,
  `PaperLib.SemiHeytingAlgebra.IsHeyting`, and
  `PaperLib.SemiHeytingAlgebra.isHeyting_iff_heytingImp_eq_himp`.
- Canonical bridges and products: `PaperLib.HeytingAlgebra.toSemiHeytingAlgebra`,
  `PaperLib.BooleanAlgebra.toSemiHeytingAlgebra`, and `PaperLib.SemiHeytingAlgebra.prod`.
- Morphisms and equivalences: `PaperLib.SemiHeytingHom`, `PaperLib.SemiHeytingHomClass`,
  `PaperLib.SemiHeytingEquiv`, and `PaperLib.SemiHeytingHomClass.toHeytingHom`.
- Dually hemimorphic semi-Heyting algebras: `PaperLib.DuallyHemimorphicSemiHeyting`,
  `PaperLib.DuallyHemimorphicSemiHeyting.ext`, `PaperLib.DuallyHemimorphicSemiHeyting.dhNeg_anti`,
  `PaperLib.DuallyHemimorphicSemiHeyting.prod`,
  `PaperLib.BooleanAlgebra.toDuallyHemimorphicSemiHeyting`,
  `PaperLib.DuallyHemimorphicSemiHeytingHom`, `PaperLib.DuallyHemimorphicSemiHeytingHomClass`,
  and `PaperLib.DuallyHemimorphicSemiHeytingEquiv`.
- Finite separating witnesses: `PaperLib.NonHeytingTwo`, `PaperLib.NonHeytingTwo.not_isHeyting`,
  `PaperLib.NonHeytingTwo.isDense_iff_eq_top`, and
  `PaperLib.DuallyHemimorphicSemiHeyting.exists_not_dhNeg_inf`.

## References

- Hanamantagouda P. Sankappanavar, *Semi-Heyting algebras: an abstraction from Heyting algebras*,
  Actas del IX Congreso Dr. Antonio A. R. Monteiro, 2008, pp. 33–66, Zbl 1175.06003.
- Hanamantagouda P. Sankappanavar, *Expansions of Semi-Heyting Algebras I: Discriminator
  Varieties*, Studia Logica, 2011, `doi:10.1007/s11225-011-9322-6`.
- Juan Manuel Cornejo and Hanamantagouda P. Sankappanavar, *A Logic for Dually Hemimorphic
  Semi-Heyting Algebras and its Axiomatic Extensions*, Bulletin of the Section of Logic, 51
  (2022), 555–645, `doi:10.18778/0138-0680.2022.23`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`.
- B. A. Davey and H. A. Priestley, *Introduction to lattices and order*, Cambridge University
  Press, 2002, `doi:10.1017/CBO9780511809088`.
-/

public section

namespace PaperLib

/-! ### Definition and order/implication extensionality -/

/-- A **semi-Heyting algebra** is a bounded lattice equipped with a binary implication operation
`himp` ($x \Rightarrow y$) satisfying $x \wedge (x \Rightarrow y) = x \wedge y$,
$x \wedge (y \Rightarrow z) = x \wedge ((x \wedge y) \Rightarrow (x \wedge z))$, and
$x \Rightarrow x = \top$. -/
class SemiHeytingAlgebra (H : Type*) where
  /-- The underlying lattice structure. -/
  [toLattice : Lattice H]
  /-- The underlying bounded order structure. -/
  [toBoundedOrder : BoundedOrder H]
  /-- The binary semi-Heyting implication $x \Rightarrow y$. -/
  himp : H → H → H
  /-- Left-meet absorption: $x \wedge (x \Rightarrow y) = x \wedge y$. -/
  inf_himp_self : ∀ x y : H, x ⊓ himp x y = x ⊓ y
  /-- Meet distribution into implication:
  $x \wedge (y \Rightarrow z) = x \wedge ((x \wedge y) \Rightarrow (x \wedge z))$. -/
  inf_himp_inf : ∀ x y z : H, x ⊓ himp y z = x ⊓ himp (x ⊓ y) (x ⊓ z)
  /-- Reflexive implication equals top: $x \Rightarrow x = \top$. -/
  himp_self : ∀ x : H, himp x x = ⊤

attribute [instance_reducible, scoped instance] SemiHeytingAlgebra.toLattice
  SemiHeytingAlgebra.toBoundedOrder

namespace SemiHeytingAlgebra

/-- Scoped notation for semi-Heyting implication `SemiHeytingAlgebra.himp`. -/
scoped infixr:60 " ⇨ₛ " => SemiHeytingAlgebra.himp

attribute [simp, grind =] inf_himp_self himp_self

/-- Two `SemiHeytingAlgebra` structures on the same carrier coincide whenever their underlying
order relations and implication operations agree pointwise. -/
@[ext]
theorem ext {H : Type*} :
    ∀ {S₁ S₂ : SemiHeytingAlgebra H},
      (∀ x y : H, @LE.le H S₁.toLattice.toLE x y ↔ @LE.le H S₂.toLattice.toLE x y) →
      (∀ x y : H, S₁.himp x y = S₂.himp x y) → S₁ = S₂
  | { toLattice := l₁, toBoundedOrder := b₁, himp := f₁,
      inf_himp_self := h₁, inf_himp_inf := h₂, himp_self := h₃ },
    { toLattice := l₂, toBoundedOrder := b₂, himp := f₂,
      inf_himp_self := _, inf_himp_inf := _, himp_self := _ }, hle, hhimp => by
    have hl : l₁ = l₂ := Lattice.ext hle
    subst hl
    have hb : b₁ = b₂ :=
      @Subsingleton.elim _ (@BoundedOrder.instSubsingleton H l₁.toPartialOrder) b₁ b₂
    subst hb
    have hf : f₁ = f₂ := funext fun x ↦ funext fun y ↦ hhimp x y
    subst hf
    rfl

/-! ### Equational calculus and derived Heyting / pseudocomplement structures -/

section Calculus

variable {H : Type*} [SemiHeytingAlgebra H]

/-- Implication from $\top$ is the identity: $\top \Rightarrow x = x$. -/
@[simp, grind =]
theorem top_himp (x : H) : himp (⊤ : H) x = x := by
  have h := inf_himp_self (⊤ : H) x
  simpa using h

/-- Commuted meet absorption: $(x \Rightarrow y) \wedge x = x \wedge y$. -/
@[simp, grind =]
theorem himp_inf_self (x y : H) : himp x y ⊓ x = x ⊓ y := by
  rw [inf_comm, inf_himp_self]

/-- The meet $x \wedge y$ always lies below $x \Rightarrow y$. -/
theorem inf_le_himp (x y : H) : x ⊓ y ≤ himp x y := by
  rw [← inf_himp_self x y]
  exact inf_le_right

/-- If $x \Rightarrow y = \top$, then $x \le y$. -/
theorem le_of_himp_eq_top {x y : H} (h : himp x y = ⊤) : x ≤ y := by
  have hinf : x ⊓ y = x := by
    calc
      x ⊓ y = x ⊓ himp x y := (inf_himp_self x y).symm
      _ = x ⊓ ⊤ := by rw [h]
      _ = x := inf_top_eq x
  exact inf_eq_left.mp hinf

/-- The derived Heyting implication $x \Rightarrow_{\mathrm{H}} y := x \Rightarrow (x \wedge y)$
on a semi-Heyting algebra. -/
@[expose]
def heytingImp (x y : H) : H :=
  himp x (x ⊓ y)

/-- Definitional unfolding of `SemiHeytingAlgebra.heytingImp`. -/
theorem heytingImp_def (x y : H) : heytingImp x y = himp x (x ⊓ y) :=
  rfl

/-- Meet absorption for the derived Heyting implication:
$x \wedge (x \Rightarrow_{\mathrm{H}} y) = x \wedge y$. -/
@[simp, grind =]
theorem inf_heytingImp_self (x y : H) : x ⊓ heytingImp x y = x ⊓ y := by
  rw [heytingImp_def, inf_himp_self, ← inf_assoc, inf_idem]

/-- Residuation adjunction for the derived Heyting implication:
$a \le b \Rightarrow_{\mathrm{H}} c \iff a \wedge b \le c$. -/
theorem le_heytingImp_iff {a b c : H} : a ≤ heytingImp b c ↔ a ⊓ b ≤ c := by
  constructor
  · intro h
    have hle : a ⊓ b ≤ b ⊓ heytingImp b c :=
      le_inf inf_le_right (inf_le_left.trans h)
    rw [inf_heytingImp_self] at hle
    exact hle.trans inf_le_right
  · intro h
    have hab : a ⊓ (b ⊓ c) = a ⊓ b := by
      rw [← inf_assoc]
      exact inf_eq_left.mpr h
    have hcalc : a ⊓ heytingImp b c = a := by
      calc
        a ⊓ heytingImp b c = a ⊓ himp b (b ⊓ c) := rfl
        _ = a ⊓ himp (a ⊓ b) (a ⊓ (b ⊓ c)) := inf_himp_inf a b (b ⊓ c)
        _ = a ⊓ himp (a ⊓ b) (a ⊓ b) := by rw [hab]
        _ = a ⊓ ⊤ := by rw [himp_self]
        _ = a := inf_top_eq a
    exact inf_eq_left.mp hcalc

/-- Self-implication for `SemiHeytingAlgebra.heytingImp`. -/
@[simp, grind =]
theorem heytingImp_self (x : H) : heytingImp x x = ⊤ := by
  rw [heytingImp_def, inf_idem, himp_self]

/-- Characterization of the ambient order via derived Heyting implication. -/
theorem heytingImp_eq_top_iff {x y : H} : heytingImp x y = ⊤ ↔ x ≤ y := by
  rw [← top_le_iff, le_heytingImp_iff, top_inf_eq]

variable (H) in
/-- Every semi-Heyting algebra carries a derived `HeytingAlgebra` structure sharing the exact
same underlying bounded lattice (`toLattice` and `toBoundedOrder` are definitionally equal),
with Heyting implication `heytingImp b c = b ⇨ₛ (b ⊓ c)`. -/
@[expose, instance_reducible]
def toHeytingAlgebra : HeytingAlgebra H where
  __ := ‹SemiHeytingAlgebra H›.toLattice
  __ := ‹SemiHeytingAlgebra H›.toBoundedOrder
  himp := heytingImp
  compl x := heytingImp x ⊥
  le_himp_iff _ _ _ := le_heytingImp_iff
  himp_bot _ := rfl

/-- Evaluation of Heyting implication in `SemiHeytingAlgebra.toHeytingAlgebra`. -/
@[simp, grind =]
theorem toHeytingAlgebra_himp (x y : H) :
    @HImp.himp H (toHeytingAlgebra H).toHImp x y = heytingImp x y :=
  rfl

/-- Compatibility of the underlying ordering in `SemiHeytingAlgebra.toHeytingAlgebra`. -/
theorem toHeytingAlgebra_le_iff (x y : H) :
    @LE.le H (toHeytingAlgebra H).toLE x y ↔ x ≤ y :=
  Iff.rfl

variable (H) in
/-- Every semi-Heyting algebra is canonically a `DistribLattice` sharing the same underlying
lattice operations definitionally. -/
@[expose, instance_reducible]
def toDistribLattice : DistribLattice H :=
  (toHeytingAlgebra H).toDistribLattice

/-- Compatibility of the underlying ordering in `SemiHeytingAlgebra.toDistribLattice`. -/
theorem toDistribLattice_le_iff (x y : H) :
    @LE.le H (toDistribLattice H).toLE x y ↔ x ≤ y :=
  Iff.rfl

/-- Left distributivity of meet over join in a semi-Heyting algebra. -/
theorem inf_sup_left' (x y z : H) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  let _ := toDistribLattice H
  exact inf_sup_left x y z

/-- Right distributivity of meet over join in a semi-Heyting algebra. -/
theorem inf_sup_right' (x y z : H) : (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z) := by
  let _ := toDistribLattice H
  exact inf_sup_right x y z

/-- Left distributivity of join over meet in a semi-Heyting algebra. -/
theorem sup_inf_left' (x y z : H) : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := by
  let _ := toDistribLattice H
  exact sup_inf_left x y z

/-- Right distributivity of join over meet in a semi-Heyting algebra. -/
theorem sup_inf_right' (x y z : H) : (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) := by
  let _ := toDistribLattice H
  exact sup_inf_right x y z

/-- The pseudocomplement $x^* := x \Rightarrow \bot$ in a semi-Heyting algebra. -/
@[expose]
def pcompl (x : H) : H :=
  himp x ⊥

/-- Definitional unfolding of `SemiHeytingAlgebra.pcompl`. -/
theorem pcompl_def (x : H) : pcompl x = himp x ⊥ :=
  rfl

/-- In a semi-Heyting algebra, $x \Rightarrow_{\mathrm{H}} \bot$ equals $x \Rightarrow \bot$. -/
theorem pcompl_eq_heytingImp_bot (x : H) : heytingImp x ⊥ = pcompl x := by
  rw [heytingImp_def, inf_bot_eq, pcompl_def]

/-- Evaluation of complement in `SemiHeytingAlgebra.toHeytingAlgebra`. -/
@[simp, grind =]
theorem toHeytingAlgebra_compl (x : H) :
    @Compl.compl H (toHeytingAlgebra H).toCompl x = pcompl x :=
  pcompl_eq_heytingImp_bot x

/-- Absorption of pseudocomplement in a semi-Heyting algebra:
$x \wedge (x \wedge y)^* = x \wedge y^*$. -/
theorem inf_inf_pcompl (x y : H) : x ⊓ pcompl (x ⊓ y) = x ⊓ pcompl y := by
  calc
    x ⊓ pcompl (x ⊓ y) = x ⊓ himp (x ⊓ y) (x ⊓ ⊥) := by rw [pcompl_def, inf_bot_eq]
    _ = x ⊓ himp y ⊥ := (inf_himp_inf x y ⊥).symm
    _ = x ⊓ pcompl y := rfl

/-- Bottom pseudocomplement is top: $\bot^* = \top$. -/
@[simp, grind =]
theorem pcompl_bot : pcompl (⊥ : H) = ⊤ :=
  himp_self ⊥

/-- Top pseudocomplement is bottom: $\top^* = \bot$. -/
@[simp, grind =]
theorem pcompl_top : pcompl (⊤ : H) = ⊥ :=
  top_himp ⊥

variable (H) in
/-- Every semi-Heyting algebra carries a canonical `PseudocomplementedLattice` structure with
$x^* = x \Rightarrow \bot$, sharing the underlying bounded lattice definitionally. -/
@[expose, instance_reducible]
def toPseudocomplementedLattice : PseudocomplementedLattice H where
  toLattice := ‹SemiHeytingAlgebra H›.toLattice
  toBoundedOrder := ‹SemiHeytingAlgebra H›.toBoundedOrder
  pcompl := pcompl
  inf_inf_pcompl := inf_inf_pcompl
  pcompl_bot := pcompl_bot
  pcompl_top := pcompl_top

/-- Evaluation of pseudocomplementation in `SemiHeytingAlgebra.toPseudocomplementedLattice`. -/
@[simp, grind =]
theorem pcompl_toPseudocomplementedLattice (x : H) :
    @PseudocomplementedLattice.pcompl H (toPseudocomplementedLattice H) x = pcompl x :=
  rfl

/-- Meet of an element with its pseudocomplement is bottom: $x \wedge x^* = \bot$. -/
@[simp, grind =]
theorem inf_pcompl_self (x : H) : x ⊓ pcompl x = ⊥ := by
  let _ := toPseudocomplementedLattice H
  exact PseudocomplementedLattice.inf_pcompl_self x

/-- Meet of a pseudocomplement with the element is bottom: $x^* \wedge x = \bot$. -/
@[simp, grind =]
theorem pcompl_inf_self (x : H) : pcompl x ⊓ x = ⊥ := by
  rw [inf_comm, inf_pcompl_self]

/-- Left-disjointness characterizes comparison with a pseudocomplement:
$x \le y^* \iff x \wedge y = \bot$. -/
theorem le_pcompl_iff_inf_eq_bot {x y : H} : x ≤ pcompl y ↔ x ⊓ y = ⊥ := by
  let _ := toPseudocomplementedLattice H
  exact PseudocomplementedLattice.le_pcompl_iff_inf_eq_bot

/-- Disjointness implication: $x \wedge y = \bot$ implies $x \le y^*$. -/
theorem le_pcompl_of_inf_eq_bot {x y : H} (h : x ⊓ y = ⊥) : x ≤ pcompl y :=
  le_pcompl_iff_inf_eq_bot.mpr h

/-- Antitonicity of `pcompl` in a semi-Heyting algebra. -/
theorem pcompl_anti {x y : H} (hxy : x ≤ y) : pcompl y ≤ pcompl x := by
  let _ := toPseudocomplementedLattice H
  exact PseudocomplementedLattice.pcompl_anti hxy

/-- Glivenko--Frink identity for `pcompl`: $(x \vee y)^* = x^* \wedge y^*$. -/
@[simp, grind =]
theorem pcompl_sup (x y : H) : pcompl (x ⊔ y) = pcompl x ⊓ pcompl y := by
  let _ := toPseudocomplementedLattice H
  exact PseudocomplementedLattice.pcompl_sup x y

/-- Vanishing of $(x \vee x^*)^*$ in a semi-Heyting algebra. -/
@[grind =]
theorem pcompl_sup_pcompl (x : H) : pcompl (x ⊔ pcompl x) = ⊥ := by
  let _ := toPseudocomplementedLattice H
  exact PseudocomplementedLattice.pcompl_sup_pcompl x

/-- Density predicate in a semi-Heyting algebra: $x$ is dense if $x^* = \bot$. -/
@[expose]
def IsDense (x : H) : Prop :=
  pcompl x = ⊥

/-- Characterization of `SemiHeytingAlgebra.IsDense`. -/
@[simp, grind =]
theorem isDense_iff {x : H} : IsDense x ↔ pcompl x = ⊥ :=
  Iff.rfl

variable (H) in
/-- Set $\mathcal{D}_s(H) = \{x \in H \mid x^* = \bot\}$ of dense elements of `H`. -/
@[expose]
def denseSet : Set H :=
  {x : H | pcompl x = ⊥}

variable (H) in
/-- Definitional unfolding of `SemiHeytingAlgebra.denseSet`. -/
theorem denseSet_def :
    denseSet H = {x : H | pcompl x = ⊥} :=
  rfl

/-- Membership characterization for `SemiHeytingAlgebra.denseSet`. -/
@[simp, grind =]
theorem mem_denseSet_iff {x : H} : x ∈ denseSet H ↔ pcompl x = ⊥ :=
  Iff.rfl

/-- Agreement of `SemiHeytingAlgebra.denseSet` with `PseudocomplementedLattice.denseSet`. -/
theorem denseSet_eq_pcompl_denseSet :
    denseSet H = @PseudocomplementedLattice.denseSet H (toPseudocomplementedLattice H) :=
  rfl

end Calculus

end SemiHeytingAlgebra

/-- Characterization of dense elements in any `PseudocomplementedLattice`:
$x \in \mathcal{D}_s(A) \iff \exists y \in A,\; x = y \vee y^*$. -/
theorem PseudocomplementedLattice.isDense_iff_exists_sup_pcompl
    {A : Type*} [PseudocomplementedLattice A] {x : A} :
    PseudocomplementedLattice.IsDense x ↔
      ∃ y : A, x = y ⊔ PseudocomplementedLattice.pcompl y := by
  constructor
  · intro hx
    rw [PseudocomplementedLattice.isDense_iff] at hx
    exact ⟨x, by rw [hx, sup_bot_eq]⟩
  · rintro ⟨y, rfl⟩
    exact PseudocomplementedLattice.isDense_sup_pcompl y

namespace SemiHeytingAlgebra

section CalculusDense

variable {H : Type*} [SemiHeytingAlgebra H]

/-- Characterization of dense elements in a `SemiHeytingAlgebra`:
$x \in \mathcal{D}_s(H) \iff \exists y \in H,\; x = y \vee y^*$. -/
theorem isDense_iff_exists_sup_pcompl {x : H} :
    IsDense x ↔ ∃ y : H, x = y ⊔ pcompl y := by
  let _ := toPseudocomplementedLattice H
  exact PseudocomplementedLattice.isDense_iff_exists_sup_pcompl

/-- Every element $x \vee x^*$ is dense. -/
theorem isDense_sup_pcompl (x : H) : IsDense (x ⊔ pcompl x) :=
  isDense_iff_exists_sup_pcompl.mpr ⟨x, rfl⟩

/-- `⊤` is dense in every semi-Heyting algebra. -/
theorem isDense_top : IsDense (⊤ : H) :=
  pcompl_top

end CalculusDense

/-- A semi-Heyting algebra is a Heyting algebra iff $(x \wedge y) \Rightarrow x = \top$ for all
$x, y \in H$. -/
@[expose]
def IsHeyting (H : Type*) [SemiHeytingAlgebra H] : Prop :=
  ∀ x y : H, himp (x ⊓ y) x = ⊤

/-- Definitional characterization of `SemiHeytingAlgebra.IsHeyting`. -/
theorem isHeyting_iff (H : Type*) [SemiHeytingAlgebra H] :
    IsHeyting H ↔ ∀ x y : H, himp (x ⊓ y) x = ⊤ :=
  Iff.rfl

/-- A semi-Heyting algebra satisfies `(H)` iff its implication satisfies the Heyting
residuation equivalence `a ≤ x ⇨ₛ y ↔ a ⊓ x ≤ y`. -/
theorem IsHeyting.le_himp_iff {H : Type*} [SemiHeytingAlgebra H] (hH : IsHeyting H)
    {a x y : H} : a ≤ himp x y ↔ a ⊓ x ≤ y := by
  constructor
  · intro h
    have hle : a ⊓ x ≤ himp x y ⊓ x := inf_le_inf_right x h
    rw [himp_inf_self] at hle
    exact hle.trans inf_le_right
  · intro h
    have hsub : (a ⊓ y) ⊓ (a ⊓ x) = a ⊓ x :=
      inf_eq_right.mpr (le_inf inf_le_left h)
    have hcalc : a ⊓ himp x y = a := by
      calc
        a ⊓ himp x y = a ⊓ himp (a ⊓ x) (a ⊓ y) := inf_himp_inf a x y
        _ = a ⊓ himp ((a ⊓ y) ⊓ (a ⊓ x)) (a ⊓ y) := by rw [hsub]
        _ = a ⊓ ⊤ := by rw [hH (a ⊓ y) (a ⊓ x)]
        _ = a := inf_top_eq a
    exact inf_eq_left.mp hcalc

/-- A semi-Heyting algebra satisfies `(H)` iff its implication `himp` coincides with the derived
Heyting implication `heytingImp`. -/
theorem isHeyting_iff_heytingImp_eq_himp (H : Type*) [SemiHeytingAlgebra H] :
    IsHeyting H ↔ ∀ x y : H, heytingImp x y = himp x y := by
  constructor
  · intro hH x y
    apply le_antisymm
    · exact hH.le_himp_iff.mpr (le_heytingImp_iff.mp le_rfl)
    · exact le_heytingImp_iff.mpr (hH.le_himp_iff.mp le_rfl)
  · intro h x y
    rw [← h, heytingImp_eq_top_iff]
    exact inf_le_left

section Product

variable (H₁ H₂ : Type*) [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂]

/-- Product of two semi-Heyting algebras with coordinatewise implication. Marked
`@[instance_reducible]` to prevent typeclass diamonds on product carriers. -/
@[expose, instance_reducible]
def prod : SemiHeytingAlgebra (H₁ × H₂) where
  himp x y := (himp x.1 y.1, himp x.2 y.2)
  inf_himp_self x y := Prod.ext (inf_himp_self x.1 y.1) (inf_himp_self x.2 y.2)
  inf_himp_inf x y z := Prod.ext (inf_himp_inf x.1 y.1 z.1) (inf_himp_inf x.2 y.2 z.2)
  himp_self x := Prod.ext (himp_self x.1) (himp_self x.2)

/-- First coordinate of product implication. -/
@[simp, grind =]
theorem prod_himp_fst (x y : H₁ × H₂) :
    (@himp _ (prod H₁ H₂) x y).1 = himp x.1 y.1 :=
  rfl

/-- Second coordinate of product implication. -/
@[simp, grind =]
theorem prod_himp_snd (x y : H₁ × H₂) :
    (@himp _ (prod H₁ H₂) x y).2 = himp x.2 y.2 :=
  rfl

/-- First coordinate of product pseudocomplement. -/
@[simp, grind =]
theorem prod_pcompl_fst (x : H₁ × H₂) :
    (@pcompl _ (prod H₁ H₂) x).1 = pcompl x.1 :=
  rfl

/-- Second coordinate of product pseudocomplement. -/
@[simp, grind =]
theorem prod_pcompl_snd (x : H₁ × H₂) :
    (@pcompl _ (prod H₁ H₂) x).2 = pcompl x.2 :=
  rfl

end Product

end SemiHeytingAlgebra

/-! ### Bridges from Heyting and Boolean algebras -/

namespace HeytingAlgebra

/-- Equip any `HeytingAlgebra` with its canonical `SemiHeytingAlgebra` structure. Marked
`@[instance_reducible]` rather than a global instance to prevent diamonds. -/
@[expose, instance_reducible]
def toSemiHeytingAlgebra (H : Type*) [HeytingAlgebra H] : SemiHeytingAlgebra H where
  toLattice := ‹HeytingAlgebra H›.toLattice
  toBoundedOrder := ‹HeytingAlgebra H›.toBoundedOrder
  himp x y := x ⇨ y
  inf_himp_self x y := inf_himp_self x y
  inf_himp_inf x y z := by
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      rw [le_himp_iff]
      have hle : x ⊓ (y ⇨ z) ⊓ (x ⊓ y) ≤ x ⊓ (y ⊓ (y ⇨ z)) :=
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
      refine hle.trans (le_inf inf_le_left ?_)
      exact inf_le_right.trans inf_himp_le
    · refine le_inf inf_le_left ?_
      rw [le_himp_iff]
      have hle : x ⊓ ((x ⊓ y) ⇨ (x ⊓ z)) ⊓ y ≤ x ⊓ y ⊓ ((x ⊓ y) ⇨ (x ⊓ z)) :=
        le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          (inf_le_left.trans inf_le_right)
      exact hle.trans (inf_himp_le.trans inf_le_right)
  himp_self _ := himp_self

/-- Implication in `HeytingAlgebra.toSemiHeytingAlgebra` equals Heyting implication. -/
@[simp, grind =]
theorem himp_toSemiHeytingAlgebra {H : Type*} [HeytingAlgebra H] (x y : H) :
    @SemiHeytingAlgebra.himp H (toSemiHeytingAlgebra H) x y = x ⇨ y :=
  rfl

/-- Every `HeytingAlgebra` viewed as a semi-Heyting algebra satisfies `(H)`. -/
theorem isHeyting_toSemiHeytingAlgebra (H : Type*) [HeytingAlgebra H] :
    @SemiHeytingAlgebra.IsHeyting H (toSemiHeytingAlgebra H) := by
  intro x y
  rw [himp_toSemiHeytingAlgebra, himp_eq_top_iff]
  exact inf_le_left

end HeytingAlgebra

namespace BooleanAlgebra

/-- Equip any `BooleanAlgebra` with its canonical `SemiHeytingAlgebra` structure. Marked
`@[instance_reducible]` rather than a global instance to prevent diamonds. -/
@[expose, instance_reducible]
def toSemiHeytingAlgebra (B : Type*) [BooleanAlgebra B] : SemiHeytingAlgebra B :=
  HeytingAlgebra.toSemiHeytingAlgebra B

/-- Implication in `BooleanAlgebra.toSemiHeytingAlgebra` equals Boolean implication `xᶜ ⊔ y`. -/
theorem himp_toSemiHeytingAlgebra {B : Type*} [BooleanAlgebra B] (x y : B) :
    @SemiHeytingAlgebra.himp B (toSemiHeytingAlgebra B) x y = xᶜ ⊔ y :=
  show x ⇨ y = xᶜ ⊔ y from by rw [_root_.himp_eq, sup_comm]

/-- Every `BooleanAlgebra` viewed as a semi-Heyting algebra satisfies `(H)`. -/
theorem isHeyting_toSemiHeytingAlgebra (B : Type*) [BooleanAlgebra B] :
    @SemiHeytingAlgebra.IsHeyting B (toSemiHeytingAlgebra B) :=
  HeytingAlgebra.isHeyting_toSemiHeytingAlgebra B

end BooleanAlgebra

/-! ### Morphisms and equivalences of semi-Heyting algebras -/

section Hom

/-- A **semi-Heyting algebra homomorphism** is a bounded lattice homomorphism preserving binary
semi-Heyting implication `SemiHeytingAlgebra.himp`. -/
structure SemiHeytingHom (H₁ H₂ : Type*) [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂] extends
    BoundedLatticeHom H₁ H₂ where
  /-- A semi-Heyting homomorphism preserves `SemiHeytingAlgebra.himp`. -/
  protected map_himp' : ∀ a b : H₁, toFun (SemiHeytingAlgebra.himp a b) =
    SemiHeytingAlgebra.himp (toFun a) (toFun b)

/-- Typeclass asserting that `F` is a type of semi-Heyting algebra homomorphisms from `H₁` to
`H₂`. -/
class SemiHeytingHomClass (F H₁ H₂ : Type*) [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂]
    [FunLike F H₁ H₂] : Prop where
  /-- Underlying bounded lattice homomorphism structure. -/
  [toBoundedLatticeHomClass : BoundedLatticeHomClass F H₁ H₂]
  /-- Preservation of `SemiHeytingAlgebra.himp`. -/
  map_himp (f : F) : ∀ a b : H₁,
    f (SemiHeytingAlgebra.himp a b) = SemiHeytingAlgebra.himp (f a) (f b)

attribute [scoped instance] SemiHeytingHomClass.toBoundedLatticeHomClass
attribute [simp] SemiHeytingHomClass.map_himp

namespace SemiHeytingHom

variable {H₁ H₂ H₃ : Type*} [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂]
  [SemiHeytingAlgebra H₃]

instance instFunLike : FunLike (SemiHeytingHom H₁ H₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩ := g
    congr

instance instBoundedLatticeHomClass : BoundedLatticeHomClass (SemiHeytingHom H₁ H₂) H₁ H₂ where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

instance instSemiHeytingHomClass : SemiHeytingHomClass (SemiHeytingHom H₁ H₂) H₁ H₂ where
  map_himp f := f.map_himp'

/-- Extensionality for `SemiHeytingHom`. -/
@[ext]
theorem ext {f g : SemiHeytingHom H₁ H₂} (h : ∀ x : H₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `BoundedLatticeHom`. -/
@[simp]
theorem coe_toBoundedLatticeHom (f : SemiHeytingHom H₁ H₂) :
    (f.toBoundedLatticeHom : H₁ → H₂) = f :=
  rfl

/-- Coercion from a constructor `SemiHeytingHom.mk`. -/
@[simp]
theorem coe_mk (f : BoundedLatticeHom H₁ H₂)
    (hf : ∀ a b : H₁, f (SemiHeytingAlgebra.himp a b) = SemiHeytingAlgebra.himp (f a) (f b)) :
    (⟨f, hf⟩ : SemiHeytingHom H₁ H₂) = (f : H₁ → H₂) :=
  rfl

variable (H₁) in
/-- The identity homomorphism of a semi-Heyting algebra. -/
@[expose]
def id : SemiHeytingHom H₁ H₁ where
  __ := BoundedLatticeHom.id H₁
  map_himp' _ _ := rfl

/-- Evaluation of `SemiHeytingHom.id`. -/
@[simp]
theorem coe_id : (id H₁ : H₁ → H₁) = _root_.id :=
  rfl

/-- Composition of semi-Heyting algebra homomorphisms. -/
@[expose]
def comp (g : SemiHeytingHom H₂ H₃) (f : SemiHeytingHom H₁ H₂) : SemiHeytingHom H₁ H₃ where
  __ := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_himp' a b := by
    change g (f (SemiHeytingAlgebra.himp a b)) = SemiHeytingAlgebra.himp (g (f a)) (g (f b))
    rw [SemiHeytingHomClass.map_himp, SemiHeytingHomClass.map_himp]

/-- Coercion of a composition of semi-Heyting homomorphisms. -/
@[simp]
theorem coe_comp (g : SemiHeytingHom H₂ H₃) (f : SemiHeytingHom H₁ H₂) :
    (g.comp f : H₁ → H₃) = g ∘ f :=
  rfl

/-- Associativity of composition for `SemiHeytingHom`. -/
@[simp]
theorem comp_assoc {H₄ : Type*} [SemiHeytingAlgebra H₄] (h : SemiHeytingHom H₃ H₄)
    (g : SemiHeytingHom H₂ H₃) (f : SemiHeytingHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Left identity of composition for `SemiHeytingHom`. -/
@[simp]
theorem id_comp (f : SemiHeytingHom H₁ H₂) : (id H₂).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity of composition for `SemiHeytingHom`. -/
@[simp]
theorem comp_id (f : SemiHeytingHom H₁ H₂) : f.comp (id H₁) = f :=
  ext fun _ ↦ rfl

end SemiHeytingHom

section HomClass

variable {F H₁ H₂ : Type*} [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂]
  [FunLike F H₁ H₂] [SemiHeytingHomClass F H₁ H₂]

/-- Semi-Heyting homomorphisms preserve pseudocomplements. -/
@[simp]
theorem SemiHeytingHomClass.map_pcompl (f : F) (x : H₁) :
    f (SemiHeytingAlgebra.pcompl x) = SemiHeytingAlgebra.pcompl (f x) := by
  rw [SemiHeytingAlgebra.pcompl_def, SemiHeytingAlgebra.pcompl_def,
    SemiHeytingHomClass.map_himp, map_bot]

/-- Semi-Heyting homomorphisms preserve the derived Heyting implication `heytingImp`. -/
@[simp]
theorem SemiHeytingHomClass.map_heytingImp (f : F) (x y : H₁) :
    f (SemiHeytingAlgebra.heytingImp x y) = SemiHeytingAlgebra.heytingImp (f x) (f y) := by
  rw [SemiHeytingAlgebra.heytingImp_def, SemiHeytingAlgebra.heytingImp_def,
    SemiHeytingHomClass.map_himp, map_inf]

/-- Forgetful conversion from a `SemiHeytingHomClass` morphism to a `HeytingHom` on the derived
Heyting algebras. -/
@[expose, instance_reducible]
def SemiHeytingHomClass.toHeytingHom (f : F) :
    @HeytingHom H₁ H₂ (SemiHeytingAlgebra.toHeytingAlgebra H₁)
      (SemiHeytingAlgebra.toHeytingAlgebra H₂) :=
  let _ := SemiHeytingAlgebra.toHeytingAlgebra H₁
  let _ := SemiHeytingAlgebra.toHeytingAlgebra H₂
  { toFun := f
    map_sup' := map_sup f
    map_inf' := map_inf f
    map_bot' := map_bot f
    map_himp' := fun x y ↦ SemiHeytingHomClass.map_heytingImp f x y }

end HomClass

/-- A **semi-Heyting algebra isomorphism** is an order isomorphism preserving `himp`. -/
structure SemiHeytingEquiv (H₁ H₂ : Type*) [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂] extends
    H₁ ≃o H₂ where
  /-- Preservation of `SemiHeytingAlgebra.himp`. -/
  protected map_himp' : ∀ a b : H₁, toFun (SemiHeytingAlgebra.himp a b) =
    SemiHeytingAlgebra.himp (toFun a) (toFun b)

namespace SemiHeytingEquiv

variable {H₁ H₂ H₃ : Type*} [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂]
  [SemiHeytingAlgebra H₃]

instance instEquivLike : EquivLike (SemiHeytingEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₁
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₂
    congr

instance instOrderIsoClass : OrderIsoClass (SemiHeytingEquiv H₁ H₂) H₁ H₂ where
  map_le_map_iff e := e.map_rel_iff'

instance instSemiHeytingHomClass : SemiHeytingHomClass (SemiHeytingEquiv H₁ H₂) H₁ H₂ where
  toBoundedLatticeHomClass := inferInstance
  map_himp e := e.map_himp'

/-- Extensionality for `SemiHeytingEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : SemiHeytingEquiv H₁ H₂} (h : ∀ x : H₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `SemiHeytingHom` of a `SemiHeytingEquiv`. -/
@[expose]
def toSemiHeytingHom (e : SemiHeytingEquiv H₁ H₂) : SemiHeytingHom H₁ H₂ where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_himp' := e.map_himp'

/-- Coercion to `SemiHeytingHom` agrees pointwise. -/
@[simp]
theorem coe_toSemiHeytingHom (e : SemiHeytingEquiv H₁ H₂) :
    (e.toSemiHeytingHom : H₁ → H₂) = e :=
  rfl

variable (H₁) in
/-- Identity isomorphism of a semi-Heyting algebra. -/
@[expose]
def refl : SemiHeytingEquiv H₁ H₁ where
  __ := OrderIso.refl H₁
  map_himp' _ _ := rfl

/-- Evaluation of `SemiHeytingEquiv.refl`. -/
@[simp]
theorem coe_refl : (refl H₁ : H₁ → H₁) = id :=
  rfl

/-- Inverse of a semi-Heyting algebra isomorphism. -/
@[expose]
def symm (e : SemiHeytingEquiv H₁ H₂) : SemiHeytingEquiv H₂ H₁ where
  __ := e.toRelIso.symm
  map_himp' a b := by
    apply e.injective
    have ha : e (e.toRelIso.symm a) = a := e.right_inv a
    have hb : e (e.toRelIso.symm b) = b := e.right_inv b
    have hab : e (e.toRelIso.symm (SemiHeytingAlgebra.himp a b)) =
        SemiHeytingAlgebra.himp a b := e.right_inv _
    calc
      e (e.toRelIso.symm (SemiHeytingAlgebra.himp a b)) = SemiHeytingAlgebra.himp a b := hab
      _ = SemiHeytingAlgebra.himp (e (e.toRelIso.symm a)) (e (e.toRelIso.symm b)) := by rw [ha, hb]
      _ = e (SemiHeytingAlgebra.himp (e.toRelIso.symm a) (e.toRelIso.symm b)) :=
        (SemiHeytingHomClass.map_himp e _ _).symm

/-- Left cancellation `e.symm (e x) = x`. -/
@[simp]
theorem symm_apply_apply (e : SemiHeytingEquiv H₁ H₂) (x : H₁) : e.symm (e x) = x :=
  e.left_inv x

/-- Right cancellation `e (e.symm y) = y`. -/
@[simp]
theorem apply_symm_apply (e : SemiHeytingEquiv H₁ H₂) (y : H₂) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of semi-Heyting algebra isomorphisms. -/
@[expose]
def trans (e₁ : SemiHeytingEquiv H₁ H₂) (e₂ : SemiHeytingEquiv H₂ H₃) :
    SemiHeytingEquiv H₁ H₃ where
  __ := e₁.toRelIso.trans e₂.toRelIso
  map_himp' a b := by
    change e₂ (e₁ (SemiHeytingAlgebra.himp a b)) =
      SemiHeytingAlgebra.himp (e₂ (e₁ a)) (e₂ (e₁ b))
    rw [SemiHeytingHomClass.map_himp, SemiHeytingHomClass.map_himp]

/-- Coercion of `SemiHeytingEquiv.trans`. -/
@[simp]
theorem coe_trans (e₁ : SemiHeytingEquiv H₁ H₂) (e₂ : SemiHeytingEquiv H₂ H₃) :
    (e₁.trans e₂ : H₁ → H₃) = e₂ ∘ e₁ :=
  rfl

end SemiHeytingEquiv

end Hom

/-! ### Dually hemimorphic semi-Heyting algebras -/

/-- A **dually hemimorphic semi-Heyting algebra** is a semi-Heyting algebra equipped with a unary
dual hemimorphism `dhNeg` ($x^\dagger$) satisfying $\bot^\dagger = \top$, $\top^\dagger = \bot$,
and $(x \wedge y)^\dagger = x^\dagger \vee y^\dagger$. -/
class DuallyHemimorphicSemiHeyting (H : Type*) extends SemiHeytingAlgebra H where
  /-- The dual hemimorphism operation $x \mapsto x^\dagger$. -/
  dhNeg : H → H
  /-- Value at bottom: $\bot^\dagger = \top$. -/
  dhNeg_bot : dhNeg ⊥ = ⊤
  /-- Value at top: $\top^\dagger = \bot$. -/
  dhNeg_top : dhNeg ⊤ = ⊥
  /-- Meet-to-join dual hemimorphism law: $(x \wedge y)^\dagger = x^\dagger \vee y^\dagger$. -/
  dhNeg_inf : ∀ x y : H, dhNeg (x ⊓ y) = dhNeg x ⊔ dhNeg y

namespace DuallyHemimorphicSemiHeyting

attribute [simp, grind =] dhNeg_bot dhNeg_top

/-- Two `DuallyHemimorphicSemiHeyting` structures on the same carrier coincide whenever their
orderings, `himp` operations, and `dhNeg` operations agree pointwise. -/
@[ext]
theorem ext {H : Type*} :
    ∀ {D₁ D₂ : DuallyHemimorphicSemiHeyting H},
      (∀ x y : H, @LE.le H D₁.toLattice.toLE x y ↔ @LE.le H D₂.toLattice.toLE x y) →
      (∀ x y : H, D₁.himp x y = D₂.himp x y) →
      (∀ x : H, D₁.dhNeg x = D₂.dhNeg x) → D₁ = D₂
  | { toSemiHeytingAlgebra := s₁, dhNeg := f₁,
      dhNeg_bot := b₁, dhNeg_top := t₁, dhNeg_inf := i₁ },
    { toSemiHeytingAlgebra := s₂, dhNeg := f₂,
      dhNeg_bot := _, dhNeg_top := _, dhNeg_inf := _ }, hle, hhimp, hdh => by
    have hs : s₁ = s₂ := SemiHeytingAlgebra.ext hle hhimp
    subst hs
    have hf : f₁ = f₂ := funext hdh
    subst hf
    rfl

section Calculus

variable {H : Type*} [DuallyHemimorphicSemiHeyting H]

/-- Every dual hemimorphism reverses order: $a \le b$ implies $b^\dagger \le a^\dagger$. -/
theorem dhNeg_anti {a b : H} (hab : a ≤ b) : dhNeg b ≤ dhNeg a := by
  have h : a ⊓ b = a := inf_eq_left.mpr hab
  have hsup : dhNeg a ⊔ dhNeg b = dhNeg a := by
    rw [← dhNeg_inf, h]
  exact sup_eq_left.mp hsup

/-- Antitonicity of `dhNeg` as an `Antitone` predicate. -/
theorem antitone_dhNeg : Antitone (@dhNeg H _) :=
  fun _ _ h ↦ dhNeg_anti h

/-- Dual upper bound on joins: $(a \vee b)^\dagger \le a^\dagger \wedge b^\dagger$. -/
theorem dhNeg_sup_le (a b : H) : dhNeg (a ⊔ b) ≤ dhNeg a ⊓ dhNeg b :=
  le_inf (dhNeg_anti le_sup_left) (dhNeg_anti le_sup_right)

end Calculus

section Product

variable (H₁ H₂ : Type*) [DuallyHemimorphicSemiHeyting H₁] [DuallyHemimorphicSemiHeyting H₂]

/-- Coordinatewise product of dually hemimorphic semi-Heyting algebras. -/
@[expose, instance_reducible]
def prod : DuallyHemimorphicSemiHeyting (H₁ × H₂) where
  __ := SemiHeytingAlgebra.prod H₁ H₂
  dhNeg x := (dhNeg x.1, dhNeg x.2)
  dhNeg_bot := Prod.ext dhNeg_bot dhNeg_bot
  dhNeg_top := Prod.ext dhNeg_top dhNeg_top
  dhNeg_inf x y := Prod.ext (dhNeg_inf x.1 y.1) (dhNeg_inf x.2 y.2)

/-- First coordinate of product dual hemimorphism. -/
@[simp, grind =]
theorem prod_dhNeg_fst (x : H₁ × H₂) :
    (@dhNeg _ (prod H₁ H₂) x).1 = dhNeg x.1 :=
  rfl

/-- Second coordinate of product dual hemimorphism. -/
@[simp, grind =]
theorem prod_dhNeg_snd (x : H₁ × H₂) :
    (@dhNeg _ (prod H₁ H₂) x).2 = dhNeg x.2 :=
  rfl

end Product

end DuallyHemimorphicSemiHeyting

namespace BooleanAlgebra

/-- Every Boolean algebra is canonically a dually hemimorphic semi-Heyting algebra with
$x^\dagger = x^{\mathrm{c}}$. -/
@[expose, instance_reducible]
def toDuallyHemimorphicSemiHeyting (B : Type*) [BooleanAlgebra B] :
    DuallyHemimorphicSemiHeyting B where
  __ := BooleanAlgebra.toSemiHeytingAlgebra B
  dhNeg := compl
  dhNeg_bot := compl_bot
  dhNeg_top := compl_top
  dhNeg_inf _ _ := compl_inf

/-- Evaluation of `dhNeg` in `BooleanAlgebra.toDuallyHemimorphicSemiHeyting`. -/
@[simp, grind =]
theorem dhNeg_toDuallyHemimorphicSemiHeyting {B : Type*} [BooleanAlgebra B] (x : B) :
    @DuallyHemimorphicSemiHeyting.dhNeg B (toDuallyHemimorphicSemiHeyting B) x = xᶜ :=
  rfl

end BooleanAlgebra

section DuallyHemimorphicHom

/-- Homomorphism of dually hemimorphic semi-Heyting algebras preserving `dhNeg`. -/
structure DuallyHemimorphicSemiHeytingHom (H₁ H₂ : Type*)
    [DuallyHemimorphicSemiHeyting H₁] [DuallyHemimorphicSemiHeyting H₂] extends
    SemiHeytingHom H₁ H₂ where
  /-- Preservation of `DuallyHemimorphicSemiHeyting.dhNeg`. -/
  protected map_dhNeg' : ∀ a : H₁, toFun (DuallyHemimorphicSemiHeyting.dhNeg a) =
    DuallyHemimorphicSemiHeyting.dhNeg (toFun a)

/-- Typeclass asserting that `F` consists of homomorphisms of dually hemimorphic semi-Heyting
algebras. -/
class DuallyHemimorphicSemiHeytingHomClass (F H₁ H₂ : Type*)
    [DuallyHemimorphicSemiHeyting H₁] [DuallyHemimorphicSemiHeyting H₂] [FunLike F H₁ H₂] :
    Prop extends SemiHeytingHomClass F H₁ H₂ where
  /-- Preservation of `DuallyHemimorphicSemiHeyting.dhNeg`. -/
  map_dhNeg (f : F) : ∀ a : H₁,
    f (DuallyHemimorphicSemiHeyting.dhNeg a) = DuallyHemimorphicSemiHeyting.dhNeg (f a)

export DuallyHemimorphicSemiHeytingHomClass (map_dhNeg)

attribute [simp] map_dhNeg

namespace DuallyHemimorphicSemiHeytingHom

variable {H₁ H₂ H₃ : Type*} [DuallyHemimorphicSemiHeyting H₁] [DuallyHemimorphicSemiHeyting H₂]
  [DuallyHemimorphicSemiHeyting H₃]

instance instFunLike : FunLike (DuallyHemimorphicSemiHeytingHom H₁ H₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩, _⟩ := g
    congr

instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (DuallyHemimorphicSemiHeytingHom H₁ H₂) H₁ H₂ where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

instance instDuallyHemimorphicSemiHeytingHomClass :
    DuallyHemimorphicSemiHeytingHomClass (DuallyHemimorphicSemiHeytingHom H₁ H₂) H₁ H₂ where
  map_himp f := f.map_himp'
  map_dhNeg f := f.map_dhNeg'

/-- Extensionality for `DuallyHemimorphicSemiHeytingHom`. -/
@[ext]
theorem ext {f g : DuallyHemimorphicSemiHeytingHom H₁ H₂} (h : ∀ x : H₁, f x = g x) :
    f = g :=
  DFunLike.ext f g h

variable (H₁) in
/-- Identity homomorphism of a dually hemimorphic semi-Heyting algebra. -/
@[expose]
def id : DuallyHemimorphicSemiHeytingHom H₁ H₁ where
  __ := SemiHeytingHom.id H₁
  map_dhNeg' _ := rfl

/-- Coercion of `DuallyHemimorphicSemiHeytingHom.id`. -/
@[simp]
theorem coe_id : (id H₁ : H₁ → H₁) = _root_.id :=
  rfl

/-- Composition of homomorphisms of dually hemimorphic semi-Heyting algebras. -/
@[expose]
def comp (g : DuallyHemimorphicSemiHeytingHom H₂ H₃)
    (f : DuallyHemimorphicSemiHeytingHom H₁ H₂) :
    DuallyHemimorphicSemiHeytingHom H₁ H₃ where
  __ := g.toSemiHeytingHom.comp f.toSemiHeytingHom
  map_dhNeg' a := by
    change g (f (DuallyHemimorphicSemiHeyting.dhNeg a)) =
      DuallyHemimorphicSemiHeyting.dhNeg (g (f a))
    rw [map_dhNeg, map_dhNeg]

/-- Coercion of `DuallyHemimorphicSemiHeytingHom.comp`. -/
@[simp]
theorem coe_comp (g : DuallyHemimorphicSemiHeytingHom H₂ H₃)
    (f : DuallyHemimorphicSemiHeytingHom H₁ H₂) :
    (g.comp f : H₁ → H₃) = g ∘ f :=
  rfl

end DuallyHemimorphicSemiHeytingHom

/-- Isomorphism of dually hemimorphic semi-Heyting algebras. -/
structure DuallyHemimorphicSemiHeytingEquiv (H₁ H₂ : Type*)
    [DuallyHemimorphicSemiHeyting H₁] [DuallyHemimorphicSemiHeyting H₂] extends
    SemiHeytingEquiv H₁ H₂ where
  /-- Preservation of `DuallyHemimorphicSemiHeyting.dhNeg`. -/
  protected map_dhNeg' : ∀ a : H₁, toFun (DuallyHemimorphicSemiHeyting.dhNeg a) =
    DuallyHemimorphicSemiHeyting.dhNeg (toFun a)

namespace DuallyHemimorphicSemiHeytingEquiv

variable {H₁ H₂ H₃ : Type*} [DuallyHemimorphicSemiHeyting H₁] [DuallyHemimorphicSemiHeyting H₂]
  [DuallyHemimorphicSemiHeyting H₃]

instance instEquivLike : EquivLike (DuallyHemimorphicSemiHeytingEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨⟨_, _, _, _⟩, _⟩, _⟩, _⟩ := e₁
    obtain ⟨⟨⟨⟨_, _, _, _⟩, _⟩, _⟩, _⟩ := e₂
    congr

instance instOrderIsoClass : OrderIsoClass (DuallyHemimorphicSemiHeytingEquiv H₁ H₂) H₁ H₂ where
  map_le_map_iff e := e.map_rel_iff'

instance instDuallyHemimorphicSemiHeytingHomClass :
    DuallyHemimorphicSemiHeytingHomClass (DuallyHemimorphicSemiHeytingEquiv H₁ H₂) H₁ H₂ where
  toBoundedLatticeHomClass := inferInstance
  map_himp e := e.map_himp'
  map_dhNeg e := e.map_dhNeg'

/-- Extensionality for `DuallyHemimorphicSemiHeytingEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : DuallyHemimorphicSemiHeytingEquiv H₁ H₂} (h : ∀ x : H₁, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `DuallyHemimorphicSemiHeytingHom`. -/
@[expose]
def toDuallyHemimorphicSemiHeytingHom (e : DuallyHemimorphicSemiHeytingEquiv H₁ H₂) :
    DuallyHemimorphicSemiHeytingHom H₁ H₂ where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_himp' := e.map_himp'
  map_dhNeg' := e.map_dhNeg'

/-- Coercion to `DuallyHemimorphicSemiHeytingHom` agrees pointwise. -/
@[simp]
theorem coe_toDuallyHemimorphicSemiHeytingHom (e : DuallyHemimorphicSemiHeytingEquiv H₁ H₂) :
    (e.toDuallyHemimorphicSemiHeytingHom : H₁ → H₂) = e :=
  rfl

variable (H₁) in
/-- Identity isomorphism of a dually hemimorphic semi-Heyting algebra. -/
@[expose]
def refl : DuallyHemimorphicSemiHeytingEquiv H₁ H₁ where
  __ := SemiHeytingEquiv.refl H₁
  map_dhNeg' _ := rfl

/-- Evaluation of `DuallyHemimorphicSemiHeytingEquiv.refl`. -/
@[simp]
theorem coe_refl : (refl H₁ : H₁ → H₁) = id :=
  rfl

/-- Left cancellation `e.symm (e x) = x`. -/
@[simp]
theorem symm_apply_apply (e : DuallyHemimorphicSemiHeytingEquiv H₁ H₂) (x : H₁) :
    e.symm (e x) = x :=
  e.left_inv x

/-- Right cancellation `e (e.symm y) = y`. -/
@[simp]
theorem apply_symm_apply (e : DuallyHemimorphicSemiHeytingEquiv H₁ H₂) (y : H₂) :
    e (e.symm y) = y :=
  e.right_inv y

/-- Inverse isomorphism of dually hemimorphic semi-Heyting algebras. -/
@[expose]
def symm (e : DuallyHemimorphicSemiHeytingEquiv H₁ H₂) :
    DuallyHemimorphicSemiHeytingEquiv H₂ H₁ where
  __ := e.toSemiHeytingEquiv.symm
  map_dhNeg' a := by
    apply e.injective
    have ha : e (e.toSemiHeytingEquiv.symm a) = a := e.right_inv a
    have hda : e (e.toSemiHeytingEquiv.symm (DuallyHemimorphicSemiHeyting.dhNeg a)) =
        DuallyHemimorphicSemiHeyting.dhNeg a := e.right_inv _
    calc
      e (e.toSemiHeytingEquiv.symm (DuallyHemimorphicSemiHeyting.dhNeg a)) =
          DuallyHemimorphicSemiHeyting.dhNeg a := hda
      _ = DuallyHemimorphicSemiHeyting.dhNeg (e (e.toSemiHeytingEquiv.symm a)) := by rw [ha]
      _ = e (DuallyHemimorphicSemiHeyting.dhNeg (e.toSemiHeytingEquiv.symm a)) :=
        (DuallyHemimorphicSemiHeytingHomClass.map_dhNeg e _).symm

/-- Composition of isomorphisms of dually hemimorphic semi-Heyting algebras. -/
@[expose]
def trans (e₁ : DuallyHemimorphicSemiHeytingEquiv H₁ H₂)
    (e₂ : DuallyHemimorphicSemiHeytingEquiv H₂ H₃) :
    DuallyHemimorphicSemiHeytingEquiv H₁ H₃ where
  __ := e₁.toSemiHeytingEquiv.trans e₂.toSemiHeytingEquiv
  map_dhNeg' a := by
    change e₂ (e₁ (DuallyHemimorphicSemiHeyting.dhNeg a)) =
      DuallyHemimorphicSemiHeyting.dhNeg (e₂ (e₁ a))
    rw [map_dhNeg, map_dhNeg]

/-- Coercion of `DuallyHemimorphicSemiHeytingEquiv.trans`. -/
@[simp]
theorem coe_trans (e₁ : DuallyHemimorphicSemiHeytingEquiv H₁ H₂)
    (e₂ : DuallyHemimorphicSemiHeytingEquiv H₂ H₃) :
    (e₁.trans e₂ : H₁ → H₃) = e₂ ∘ e₁ :=
  rfl

end DuallyHemimorphicSemiHeytingEquiv

end DuallyHemimorphicHom

/-! ### Finite separating witnesses -/

/-- The canonical two-element non-Heyting semi-Heyting algebra on `{false < true}` with
implication `(a ⇨ₛ b) = (a == b)` (`0 ⇨ 0 = 1`, `0 ⇨ 1 = 0`, `1 ⇨ 0 = 0`, `1 ⇨ 1 = 1`),
equipped with the involutive dual hemimorphism `false† = true`, `true† = false`. -/
@[ext]
structure NonHeytingTwo where
  /-- Boolean value (`false = ⊥`, `true = ⊤`). -/
  val : Bool
  deriving DecidableEq

namespace NonHeytingTwo

/-- Bottom element `⊥` of `NonHeytingTwo`. -/
@[expose]
def zero : NonHeytingTwo := ⟨false⟩

/-- Top element `⊤` of `NonHeytingTwo`. -/
@[expose]
def one : NonHeytingTwo := ⟨true⟩

/-- Order equivalence between `NonHeytingTwo` and `Bool`. -/
@[expose]
def equivBool : NonHeytingTwo ≃ Bool where
  toFun := NonHeytingTwo.val
  invFun := NonHeytingTwo.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype NonHeytingTwo :=
  Fintype.ofEquiv Bool equivBool.symm

instance instNonempty : Nonempty NonHeytingTwo :=
  ⟨zero⟩

instance instNontrivial : Nontrivial NonHeytingTwo :=
  ⟨⟨zero, one, by decide⟩⟩

instance instLinearOrder : LinearOrder NonHeytingTwo :=
  LinearOrder.lift' NonHeytingTwo.val fun _ _ h ↦ NonHeytingTwo.ext h

instance instBoundedOrder : BoundedOrder NonHeytingTwo where
  top := one
  bot := zero
  le_top x := by cases x with | mk v => cases v <;> decide
  bot_le x := by cases x with | mk v => cases v <;> decide

/-- Ordering on `NonHeytingTwo` reduces to `Bool` ordering. -/
@[simp, grind =]
theorem le_iff {x y : NonHeytingTwo} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

/-- Top element of `NonHeytingTwo`. -/
@[simp, grind =]
theorem top_val : (⊤ : NonHeytingTwo).val = true :=
  rfl

/-- Bottom element of `NonHeytingTwo`. -/
@[simp, grind =]
theorem bot_val : (⊥ : NonHeytingTwo).val = false :=
  rfl

instance instSemiHeytingAlgebra : SemiHeytingAlgebra NonHeytingTwo where
  himp x y := ⟨x.val == y.val⟩
  inf_himp_self x y := by
    cases x with
    | mk xv => cases y with | mk yv => cases xv <;> cases yv <;> rfl
  inf_himp_inf x y z := by
    cases x with | mk xv => cases y with | mk yv => cases z with | mk zv =>
      cases xv <;> cases yv <;> cases zv <;> rfl
  himp_self x := by cases x with | mk xv => cases xv <;> rfl

/-- Evaluation of semi-Heyting implication on `NonHeytingTwo`. -/
@[simp, grind =]
theorem himp_val (x y : NonHeytingTwo) :
    (SemiHeytingAlgebra.himp x y).val = (x.val == y.val) :=
  rfl

instance instDuallyHemimorphicSemiHeyting : DuallyHemimorphicSemiHeyting NonHeytingTwo where
  dhNeg x := ⟨!x.val⟩
  dhNeg_bot := rfl
  dhNeg_top := rfl
  dhNeg_inf x y := by
    cases x with | mk xv => cases y with | mk yv => cases xv <;> cases yv <;> rfl

/-- Evaluation of dual hemimorphism on `NonHeytingTwo`. -/
@[simp, grind =]
theorem dhNeg_val (x : NonHeytingTwo) :
    (DuallyHemimorphicSemiHeyting.dhNeg x).val = !x.val :=
  rfl

/-- `NonHeytingTwo` is not a Heyting algebra because `(⊤ ⊓ ⊥) ⇨ₛ ⊤ = ⊥ ≠ ⊤`. -/
theorem not_isHeyting : ¬ SemiHeytingAlgebra.IsHeyting NonHeytingTwo := by
  intro h
  have hbot : (SemiHeytingAlgebra.himp (⊤ ⊓ ⊥ : NonHeytingTwo) ⊤) = ⊤ := h ⊤ ⊥
  have hval := congrArg NonHeytingTwo.val hbot
  revert hval
  decide

/-- The only dense element of `NonHeytingTwo` is `⊤`. -/
theorem isDense_iff_eq_top (x : NonHeytingTwo) :
    SemiHeytingAlgebra.IsDense x ↔ x = ⊤ := by
  rw [SemiHeytingAlgebra.isDense_iff, SemiHeytingAlgebra.pcompl_def]
  cases x with
  | mk xv =>
    cases xv with
    | false => decide
    | true => decide

end NonHeytingTwo

/-- Negative witness for `(DSM3)`: on `Bool × Bool`, there exists a unary map satisfying
$\bot \mapsto \top$ and $\top \mapsto \bot$ that violates `(x ⊓ y)† = x† ⊔ y†`. -/
theorem DuallyHemimorphicSemiHeyting.exists_not_dhNeg_inf :
    ∃ f : Bool × Bool → Bool × Bool,
      f ⊥ = ⊤ ∧ f ⊤ = ⊥ ∧ ∃ x y : Bool × Bool, f (x ⊓ y) ≠ f x ⊔ f y := by
  refine ⟨fun p ↦ if p = (false, false) then (true, true) else (false, false),
    rfl, rfl, (true, false), (false, true), ?_⟩
  decide

end PaperLib

