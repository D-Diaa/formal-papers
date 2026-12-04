/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.Nelson.Basic
public import PaperLib.Order.Heyting.SemiHeyting.Basic

/-!
# Semi-Nelson Algebras, Induced Nelson Structures, and the Quotient Semi-Heyting Algebra

This module formalizes Cornejo--Viglizzo's variety of semi-Nelson algebras
(`PaperLib.SemiNelsonAlgebra`), their raw-operation constructor
`PaperLib.SemiNelsonAlgebra.ofAxioms`, the induced `PaperLib.NelsonAlgebra` structure
`PaperLib.SemiNelsonAlgebra.toNelsonAlgebra` via $x \Rightarrow_{\mathrm{N}} y :=
x \Rightarrow_{\mathrm{SN}} (x \wedge y)$, the converse embedding
`PaperLib.NelsonAlgebra.toSemiNelsonAlgebra`, homomorphisms and equivalences
(`PaperLib.SemiNelsonHom`, `PaperLib.SemiNelsonHomClass`, `PaperLib.SemiNelsonEquiv`), uniqueness
and morphism preservation of centers (`PaperLib.SemiNelsonAlgebra.IsCentered`), and the congruence
quotient semi-Heyting algebra `PaperLib.SemiNelsonAlgebra.Quotient`
($\mathbf{sH}(A) = A / {\equiv}$) together with its functorial action
`PaperLib.SemiNelsonAlgebra.Quotient.mapHom`.

Deliberately, `PaperLib.SemiNelsonAlgebra.toNelsonAlgebra` and
`PaperLib.NelsonAlgebra.toSemiNelsonAlgebra` are marked `@[instance_reducible] def` rather than
global instances so they never create typeclass diamonds on carriers carrying both structures,
while sharing the underlying `KleeneLattice` definitionally.

## Main declarations

- `PaperLib.SemiNelsonAlgebra`, `PaperLib.SemiNelsonAlgebra.nImp`,
  `PaperLib.SemiNelsonAlgebra.ext`, `PaperLib.SemiNelsonAlgebra.ofAxioms`: typeclass of
  semi-Nelson algebras satisfying `(SN6)`–`(SN11)`, derived Nelson implication
  $x \Rightarrow_{\mathrm{N}} y = x \Rightarrow_{\mathrm{SN}} (x \wedge y)$, extensionality on
  underlying order and implication, and raw-operation constructor from axioms `(SN1)`–`(SN11)`.
- Derived Nelson structure and embedding: `PaperLib.SemiNelsonAlgebra.top_sImp`,
  `PaperLib.SemiNelsonAlgebra.top_nImp`, `PaperLib.SemiNelsonAlgebra.nImp_self`,
  `PaperLib.SemiNelsonAlgebra.sImp_self`, `PaperLib.SemiNelsonAlgebra.toNelsonAlgebra`,
  `PaperLib.NelsonAlgebra.nImp_inf_self`, `PaperLib.NelsonAlgebra.toSemiNelsonAlgebra`.
- Morphisms, equivalences, and centers: `PaperLib.SemiNelsonHom`, `PaperLib.SemiNelsonHomClass`,
  `PaperLib.SemiNelsonHomClass.toNelsonHom`, `PaperLib.SemiNelsonEquiv`,
  `PaperLib.SemiNelsonAlgebra.IsCentered`, `PaperLib.SemiNelsonAlgebra.IsCentered.unique`,
  `PaperLib.SemiNelsonAlgebra.IsCentered.map`.
- Congruence and quotient semi-Heyting algebra: `PaperLib.SemiNelsonAlgebra.equiv`,
  `PaperLib.SemiNelsonAlgebra.nImp_eq_top_of_sImp_eq_top`, `PaperLib.SemiNelsonAlgebra.equiv_iff`,
  `PaperLib.SemiNelsonAlgebra.nImp_eq_top_trans`, `PaperLib.SemiNelsonAlgebra.equivSetoid`,
  `PaperLib.SemiNelsonAlgebra.Quotient`, `PaperLib.SemiNelsonAlgebra.quotientMk`,
  `PaperLib.SemiNelsonAlgebra.Quotient.instSemiHeytingAlgebra`,
  `PaperLib.SemiNelsonAlgebra.Quotient.mapHom`.

## References

- Juan Manuel Cornejo and Ignacio D. Viglizzo, *Semi-Nelson algebras*, Order, 2016,
  `doi:10.1007/s11083-016-9416-x`.
- Juan Manuel Cornejo, Andrés Gallardo, and Ignacio D. Viglizzo, *A categorial equivalence for
  semi-Nelson algebras*, Soft Computing, 2021, `doi:10.1007/s00500-021-06198-y`.
- Hanamantagouda P. Sankappanavar, *Expansions of semi-Heyting algebras I: Discriminator
  varieties*, Studia Logica, 2011, `doi:10.1007/s11225-011-9322-6`.
- Roberto Cignoli, *The class of Kleene algebras satisfying an interpolation property and Nelson
  algebras*, Algebra Universalis, 1986, `doi:10.1007/bf01230621`.
-/

public section

namespace PaperLib

/-! ### Semi-Nelson algebras and raw-operation constructor -/

/-- A **semi-Nelson algebra** is a Kleene lattice equipped with a binary implication operation
`sImp` ($x \Rightarrow_{\mathrm{SN}} y$) whose derived implication
$x \Rightarrow_{\mathrm{N}} y := x \Rightarrow_{\mathrm{SN}} (x \wedge y)$ satisfies
Cornejo--Viglizzo's axioms `(SN6)`–`(SN11)`. -/
class SemiNelsonAlgebra (A : Type*) extends KleeneLattice A where
  /-- The binary semi-Nelson implication operation $x \Rightarrow_{\mathrm{SN}} y$. -/
  sImp : A → A → A
  /-- Weak absorption axiom `(SN6)`:
  $x \wedge (x \Rightarrow_{\mathrm{N}} y) = x \wedge (x' \vee y)$. -/
  inf_sImp_inf_self : ∀ x y : A,
    x ⊓ sImp x (x ⊓ y) = x ⊓ (InvolutionLattice.inv x ⊔ y)
  /-- Importation-exportation axiom `(SN7)`:
  $x \Rightarrow_{\mathrm{N}} (y \Rightarrow_{\mathrm{N}} z) =
  (x \wedge y) \Rightarrow_{\mathrm{N}} z$. -/
  sImp_inf_sImp_inf : ∀ x y z : A,
    sImp x (x ⊓ sImp y (y ⊓ z)) = sImp (x ⊓ y) ((x ⊓ y) ⊓ z)
  /-- Left implication congruence axiom `(SN8)`:
  $(x \Rightarrow_{\mathrm{N}} y) \Rightarrow_{\mathrm{N}}
  ((y \Rightarrow_{\mathrm{N}} x) \Rightarrow_{\mathrm{N}}
  ((x \Rightarrow_{\mathrm{SN}} z) \Rightarrow_{\mathrm{N}}
  (y \Rightarrow_{\mathrm{SN}} z))) = \top$. -/
  sImp_congr_left : ∀ x y z : A,
    let h := fun u v ↦ sImp u (u ⊓ v)
    h (h x y) (h (h y x) (h (sImp x z) (sImp y z))) = ⊤
  /-- Right implication congruence axiom `(SN9)`:
  $(x \Rightarrow_{\mathrm{N}} y) \Rightarrow_{\mathrm{N}}
  ((y \Rightarrow_{\mathrm{N}} x) \Rightarrow_{\mathrm{N}}
  ((z \Rightarrow_{\mathrm{SN}} x) \Rightarrow_{\mathrm{N}}
  (z \Rightarrow_{\mathrm{SN}} y))) = \top$. -/
  sImp_congr_right : ∀ x y z : A,
    let h := fun u v ↦ sImp u (u ⊓ v)
    h (h x y) (h (h y x) (h (sImp z x) (sImp z y))) = ⊤
  /-- Involution-implication upper bound axiom `(SN10)`:
  $(x \Rightarrow_{\mathrm{SN}} y)' \Rightarrow_{\mathrm{N}} (x \wedge y') = \top$. -/
  inv_sImp_le : ∀ x y : A,
    let h := fun u v ↦ sImp u (u ⊓ v)
    h (InvolutionLattice.inv (sImp x y)) (x ⊓ InvolutionLattice.inv y) = ⊤
  /-- Involution-implication lower bound axiom `(SN11)`:
  $(x \wedge y') \Rightarrow_{\mathrm{N}} (x \Rightarrow_{\mathrm{SN}} y)' = \top$. -/
  le_inv_sImp : ∀ x y : A,
    let h := fun u v ↦ sImp u (u ⊓ v)
    h (x ⊓ InvolutionLattice.inv y) (InvolutionLattice.inv (sImp x y)) = ⊤

namespace SemiNelsonAlgebra

/-- Scoped notation for semi-Nelson implication `SemiNelsonAlgebra.sImp`. -/
scoped infixr:60 " ⇨ₛₙ " => SemiNelsonAlgebra.sImp

/-- The derived Nelson implication
$x \Rightarrow_{\mathrm{N}} y := x \Rightarrow_{\mathrm{SN}} (x \wedge y)$
on a semi-Nelson algebra. -/
@[expose]
def nImp {A : Type*} [SemiNelsonAlgebra A] (x y : A) : A :=
  sImp x (x ⊓ y)

/-- Definitional unfolding of `SemiNelsonAlgebra.nImp`. -/
theorem nImp_def {A : Type*} [SemiNelsonAlgebra A] (x y : A) :
    nImp x y = sImp x (x ⊓ y) := rfl

section BasicAxioms

variable {A : Type*} [SemiNelsonAlgebra A]

/-- Weak absorption `(SN6)` expressed in terms of `SemiNelsonAlgebra.nImp`. -/
theorem inf_nImp_self (x y : A) :
    x ⊓ nImp x y = x ⊓ (InvolutionLattice.inv x ⊔ y) := inf_sImp_inf_self x y

/-- Importation-exportation `(SN7)` expressed in terms of `SemiNelsonAlgebra.nImp`. -/
theorem nImp_nImp (x y z : A) : nImp x (nImp y z) = nImp (x ⊓ y) z := sImp_inf_sImp_inf x y z

/-- Left implication congruence `(SN8)` expressed in terms of `SemiNelsonAlgebra.nImp`. -/
theorem nImp_sImp_congr_left (x y z : A) :
    nImp (nImp x y) (nImp (nImp y x) (nImp (sImp x z) (sImp y z))) = ⊤ := sImp_congr_left x y z

/-- Right implication congruence `(SN9)` expressed in terms of `SemiNelsonAlgebra.nImp`. -/
theorem nImp_sImp_congr_right (x y z : A) :
    nImp (nImp x y) (nImp (nImp y x) (nImp (sImp z x) (sImp z y))) = ⊤ := sImp_congr_right x y z

/-- Axiom `(SN10)` expressed in terms of `SemiNelsonAlgebra.nImp`. -/
theorem nImp_inv_sImp_inf (x y : A) :
    nImp (InvolutionLattice.inv (sImp x y)) (x ⊓ InvolutionLattice.inv y) = ⊤ := inv_sImp_le x y

/-- Axiom `(SN11)` expressed in terms of `SemiNelsonAlgebra.nImp`. -/
theorem nImp_inf_inv_sImp (x y : A) :
    nImp (x ⊓ InvolutionLattice.inv y) (InvolutionLattice.inv (sImp x y)) = ⊤ := le_inv_sImp x y

end BasicAxioms

/-- Cornejo--Viglizzo's eleven-axiom constructor for `SemiNelsonAlgebra` from raw operations
`(inf, sup, imp, neg, one)` satisfying `(SN1)`–`(SN11)`. -/
@[expose, instance_reducible]
def ofAxioms {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x y, inf x (imp x (inf x y)) = inf x (sup (neg x) y))
    (h7 : ∀ x y z, imp x (inf x (imp y (inf y z))) = imp (inf x y) (inf (inf x y) z))
    (h8 : ∀ x y z,
      let h := fun u v ↦ imp u (inf u v)
      h (h x y) (h (h y x) (h (imp x z) (imp y z))) = one)
    (h9 : ∀ x y z,
      let h := fun u v ↦ imp u (inf u v)
      h (h x y) (h (h y x) (h (imp z x) (imp z y))) = one)
    (h10 : ∀ x y,
      let h := fun u v ↦ imp u (inf u v)
      h (neg (imp x y)) (inf x (neg y)) = one)
    (h11 : ∀ x y,
      let h := fun u v ↦ imp u (inf u v)
      h (inf x (neg y)) (neg (imp x y)) = one) : SemiNelsonAlgebra A :=
  let d : DistribLattice A := DistribLattice.ofSholander inf sup h1 h2
  let i : InvolutionLattice A := @InvolutionLattice.ofInvInf A d.toLattice neg h3 h4
  let hle_top : ∀ y : A, @LE.le A d.toLE y one := fun y ↦ by
    let h : A → A → A := fun u v ↦ imp u (inf u v)
    let u : A := h y y
    have hy_idem : inf y y = y := @inf_idem A d.toSemilatticeInf y
    have hu_idem : inf u u = u := @inf_idem A d.toSemilatticeInf u
    have hsc_y : sup (neg y) y = sup y (neg y) := @sup_comm A d.toSemilatticeSup (neg y) y
    have hsc_u : sup (neg u) u = sup u (neg u) := @sup_comm A d.toSemilatticeSup (neg u) u
    have hyu : @LE.le A d.toLE y u := by
      change inf y u = y
      calc
        inf y u = inf y (imp y (inf y y)) := rfl
        _ = inf y (sup (neg y) y) := h6 y y
        _ = inf y (sup y (neg y)) := by rw [hsc_y]
        _ = y := h1 y (neg y)
    have hu_eq : imp y y = u := by
      change imp y y = imp y (inf y y)
      rw [hy_idem]
    have h8yyy : h u (h u (h u u)) = one := by
      have h8raw := h8 y y y
      dsimp only at h8raw
      rwa [hu_eq] at h8raw
    have h1_step : h u (h u u) = h u (h u (h u u)) := by
      change imp u (inf u (h u u)) = imp u (inf u (imp u (inf u (h u u))))
      rw [h7 u u (h u u), hu_idem]
    have h0_step : h u u = h u (h u u) := by
      change imp u (inf u u) = imp u (inf u (imp u (inf u u)))
      rw [h7 u u u]
      simp only [hu_idem]
    have huu : h u u = one := h0_step.trans (h1_step.trans h8yyy)
    have hu_one : @LE.le A d.toLE u one := by
      change inf u one = u
      calc
        inf u one = inf u (h u u) := by rw [huu]
        _ = inf u (imp u (inf u u)) := rfl
        _ = inf u (sup (neg u) u) := h6 u u
        _ = inf u (sup u (neg u)) := by rw [hsc_u]
        _ = u := h1 u (neg u)
    exact @le_trans A d.toPreorder y u one hyu hu_one
  let hbot_le : ∀ x : A, @LE.le A d.toLE (neg one) x := fun x ↦ by
    have hle : @LE.le A d.toLE (neg x) one := hle_top (neg x)
    have hanti : @LE.le A d.toLE (neg one) (neg (neg x)) := i.inv_antitone hle
    rwa [h3 x] at hanti
  let b : BoundedOrder A :=
    { top := one
      bot := neg one
      le_top := hle_top
      bot_le := hbot_le }
  { toDistribLattice := d
    toBoundedOrder := b
    inv := neg
    inv_antitone := i.inv_antitone
    inv_inv := h3
    kleene_cond := fun x y ↦ (h5 x y).symm
    sImp := imp
    inf_sImp_inf_self := h6
    sImp_inf_sImp_inf := h7
    sImp_congr_left := h8
    sImp_congr_right := h9
    inv_sImp_le := h10
    le_inv_sImp := h11 }

section OfAxiomsEval

variable {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
  (h1 : ∀ x y, inf x (sup x y) = x)
  (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
  (h3 : ∀ x, neg (neg x) = x)
  (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
  (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
  (h6 : ∀ x y, inf x (imp x (inf x y)) = inf x (sup (neg x) y))
  (h7 : ∀ x y z, imp x (inf x (imp y (inf y z))) = imp (inf x y) (inf (inf x y) z))
  (h8 : ∀ x y z, let h := fun u v ↦ imp u (inf u v)
    h (h x y) (h (h y x) (h (imp x z) (imp y z))) = one)
  (h9 : ∀ x y z, let h := fun u v ↦ imp u (inf u v)
    h (h x y) (h (h y x) (h (imp z x) (imp z y))) = one)
  (h10 : ∀ x y, let h := fun u v ↦ imp u (inf u v); h (neg (imp x y)) (inf x (neg y)) = one)
  (h11 : ∀ x y, let h := fun u v ↦ imp u (inf u v); h (inf x (neg y)) (neg (imp x y)) = one)

/-- Evaluation of meet in `SemiNelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_inf (x y : A) :
    @Min.min A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).toMin x y =
      inf x y :=
  rfl

/-- Evaluation of join in `SemiNelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_sup (x y : A) :
    @Max.max A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).toMax x y =
      sup x y :=
  rfl

/-- Evaluation of top element in `SemiNelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_top :
    @Top.top A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).toTop = one :=
  rfl

/-- Evaluation of bottom element in `SemiNelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_bot :
    @Bot.bot A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).toBot =
      neg one :=
  rfl

/-- Evaluation of involution in `SemiNelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_inv (x : A) :
    @InvolutionLattice.inv A
      (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).toInvolutionLattice x =
      neg x :=
  rfl

/-- Evaluation of semi-Nelson implication in `SemiNelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_sImp (x y : A) :
    @sImp A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) x y = imp x y :=
  rfl

/-- Order characterization in `SemiNelsonAlgebra.ofAxioms`. -/
theorem ofAxioms_le_iff (x y : A) :
    @LE.le A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).toLE x y ↔
      inf x y = x :=
  Iff.rfl

end OfAxiomsEval

/-! ### Derived Nelson algebra structure and extensionality -/

section DerivedNelson

variable {A : Type*} [SemiNelsonAlgebra A]

/-- Semi-Nelson implication from $\top$ is the identity:
$\top \Rightarrow_{\mathrm{SN}} x = x$. -/
@[simp, grind =]
theorem top_sImp (x : A) : sImp (⊤ : A) x = x := by
  have h := inf_sImp_inf_self (⊤ : A) x
  simpa only [top_inf_eq, InvolutionLattice.inv_top, bot_sup_eq] using h

/-- Derived Nelson implication from $\top$ is the identity:
$\top \Rightarrow_{\mathrm{N}} x = x$. -/
@[simp, grind =]
theorem top_nImp (x : A) : nImp (⊤ : A) x = x := by
  rw [nImp_def, top_inf_eq, top_sImp]

/-- Reflexivity of derived Nelson implication: $x \Rightarrow_{\mathrm{N}} x = \top$. -/
@[simp, grind =]
theorem nImp_self (x : A) : nImp x x = ⊤ := by
  have h := nImp_inv_sImp_inf (⊤ : A) (InvolutionLattice.inv x)
  simpa only [top_sImp, InvolutionLattice.inv_inv, top_inf_eq] using h

/-- Reflexivity of semi-Nelson implication: $x \Rightarrow_{\mathrm{SN}} x = \top$. -/
@[simp, grind =]
theorem sImp_self (x : A) : sImp x x = ⊤ := by
  simpa only [nImp_def, inf_idem] using nImp_self x

variable (A) in
/-- Every semi-Nelson algebra carries an induced `NelsonAlgebra` structure with weak Nelson
implication `nImp x y = x ⇨ₛₙ (x ⊓ y)`, sharing the underlying `KleeneLattice`
definitionally. Marked `@[instance_reducible]` rather than a global instance to prevent
typeclass diamonds. -/
@[expose, instance_reducible]
def toNelsonAlgebra : NelsonAlgebra A where
  __ := ‹SemiNelsonAlgebra A›.toKleeneLattice
  nImp := nImp
  nImp_self := nImp_self
  nImp_nImp := nImp_nImp
  inf_nImp_self := inf_nImp_self

/-- Evaluation of weak Nelson implication in `SemiNelsonAlgebra.toNelsonAlgebra`. -/
@[simp, grind =]
theorem toNelsonAlgebra_nImp (x y : A) :
    @NelsonAlgebra.nImp A (toNelsonAlgebra A) x y = nImp x y :=
  rfl

/-- Order compatibility in `SemiNelsonAlgebra.toNelsonAlgebra`. -/
theorem toNelsonAlgebra_le_iff (x y : A) :
    @LE.le A (toNelsonAlgebra A).toLE x y ↔ x ≤ y :=
  Iff.rfl

/-- Derived Nelson implication into $\top$ equals $\top$:
$x \Rightarrow_{\mathrm{N}} \top = \top$. -/
@[simp, grind =]
theorem nImp_top (x : A) : nImp x (⊤ : A) = ⊤ := by
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.nImp_top x

/-- Iterated self-implication collapses on the left:
$x \Rightarrow_{\mathrm{N}} (x \Rightarrow_{\mathrm{N}} y) = x \Rightarrow_{\mathrm{N}} y$. -/
@[simp, grind =]
theorem nImp_nImp_self (x y : A) : nImp x (nImp x y) = nImp x y := by
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.nImp_nImp_self x y

/-- Order implies top derived Nelson implication: if $x \le y$, then
$x \Rightarrow_{\mathrm{N}} y = \top$. -/
theorem nImp_eq_top_of_le {x y : A} (h : x ≤ y) : nImp x y = ⊤ := by
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.nImp_eq_top_of_le h

/-- Derived Nelson implication from $\bot$ equals $\top$:
$\bot \Rightarrow_{\mathrm{N}} x = \top$. -/
@[simp, grind =]
theorem bot_nImp (x : A) : nImp (⊥ : A) x = ⊤ :=
  nImp_eq_top_of_le bot_le

/-- Characterization of $x \Rightarrow_{\mathrm{N}} y = \top$ in a semi-Nelson algebra:
$x \Rightarrow_{\mathrm{N}} y = \top \iff x \le x' \vee y$. -/
theorem nImp_eq_top_iff_le_inv_sup {x y : A} :
    nImp x y = ⊤ ↔ x ≤ InvolutionLattice.inv x ⊔ y := by
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.nImp_eq_top_iff_le_inv_sup

/-- Order deduction from derived Nelson implication: if $x \Rightarrow_{\mathrm{N}} y = \top$ and
$y' \Rightarrow_{\mathrm{N}} x' = \top$, then $x \le y$. -/
theorem le_of_nImp_eq_top {x y : A} (hxy : nImp x y = ⊤)
    (hiyx : nImp (InvolutionLattice.inv y) (InvolutionLattice.inv x) = ⊤) : x ≤ y := by
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.le_of_nImp_eq_top hxy hiyx

/-- Order characterization via derived Nelson implication:
$x \le y \iff x \Rightarrow_{\mathrm{N}} y = \top \land y' \Rightarrow_{\mathrm{N}} x' = \top$. -/
theorem le_iff_nImp_eq_top {x y : A} :
    x ≤ y ↔
      nImp x y = ⊤ ∧ nImp (InvolutionLattice.inv y) (InvolutionLattice.inv x) = ⊤ := by
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.le_iff_nImp_eq_top

end DerivedNelson

/-- Two `SemiNelsonAlgebra` structures on the same carrier coincide whenever their underlying
order relations and semi-Nelson implications agree pointwise. -/
@[ext]
theorem ext {A : Type*} :
    ∀ {S₁ S₂ : SemiNelsonAlgebra A},
      (∀ x y : A, @LE.le A S₁.toLE x y ↔ @LE.le A S₂.toLE x y) →
      (∀ x y : A, S₁.sImp x y = S₂.sImp x y) → S₁ = S₂
  | { toKleeneLattice := k₁, sImp := f₁,
      inf_sImp_inf_self := in₁, sImp_inf_sImp_inf := sn₁,
      sImp_congr_left := cl₁, sImp_congr_right := cr₁,
      inv_sImp_le := il₁, le_inv_sImp := li₁ },
    { toKleeneLattice := k₂, sImp := f₂,
      inf_sImp_inf_self := in₂, sImp_inf_sImp_inf := sn₂,
      sImp_congr_left := cl₂, sImp_congr_right := cr₂,
      inv_sImp_le := il₂, le_inv_sImp := li₂ }, hle, hsImp => by
    let S₁ : SemiNelsonAlgebra A :=
      { toKleeneLattice := k₁, sImp := f₁,
        inf_sImp_inf_self := in₁, sImp_inf_sImp_inf := sn₁,
        sImp_congr_left := cl₁, sImp_congr_right := cr₁,
        inv_sImp_le := il₁, le_inv_sImp := li₁ }
    let S₂ : SemiNelsonAlgebra A :=
      { toKleeneLattice := k₂, sImp := f₂,
        inf_sImp_inf_self := in₂, sImp_inf_sImp_inf := sn₂,
        sImp_congr_left := cl₂, sImp_congr_right := cr₂,
        inv_sImp_le := il₂, le_inv_sImp := li₂ }
    have hl : k₁.toLattice = k₂.toLattice := Lattice.ext hle
    have hmin : k₁.toMin = k₂.toMin := congrArg (fun l : Lattice A ↦ l.toMin) hl
    have hN : @toNelsonAlgebra A S₁ = @toNelsonAlgebra A S₂ := by
      apply NelsonAlgebra.ext hle
      intro x y
      change f₁ x (@Min.min A k₁.toMin x y) = f₂ x (@Min.min A k₂.toMin x y)
      rw [hmin]
      exact hsImp x (@Min.min A k₂.toMin x y)
    have hk : k₁ = k₂ := congrArg (@NelsonAlgebra.toKleeneLattice A) hN
    have hf : f₁ = f₂ := funext fun x ↦ funext fun y ↦ hsImp x y
    subst hk
    subst hf
    rfl

end SemiNelsonAlgebra

/-! ### Canonical embedding of Nelson algebras into semi-Nelson algebras -/

namespace NelsonAlgebra

section ToSemiNelson

variable {A : Type*} [NelsonAlgebra A]

/-- In any Nelson algebra, $x \Rightarrow_{\mathrm{N}} (x \wedge y) = x \Rightarrow_{\mathrm{N}} y$.
-/
@[simp, grind =]
theorem nImp_inf_self (x y : A) : nImp x (x ⊓ y) = nImp x y := by
  apply le_antisymm
  · exact nImp_monotone_right inf_le_right
  · refine le_of_nImp_eq_top ?_ ?_
    · rw [nImp_nImp, inf_comm, inf_nImp_self, nImp_eq_top_iff_le_inv_sup]
      have hinv : InvolutionLattice.inv x ≤
          InvolutionLattice.inv (x ⊓ (InvolutionLattice.inv x ⊔ y)) :=
        InvolutionLattice.inv_antitone inf_le_left
      calc
        x ⊓ (InvolutionLattice.inv x ⊔ y)
            = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ y) := inf_sup_left _ _ _
        _ ≤ InvolutionLattice.inv x ⊔ (x ⊓ y) := sup_le_sup_right inf_le_right _
        _ ≤ InvolutionLattice.inv (x ⊓ (InvolutionLattice.inv x ⊔ y)) ⊔ (x ⊓ y) :=
          sup_le_sup_right hinv _
    · rw [nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inv]
      have hinv := congrArg InvolutionLattice.inv (inf_nImp_self x y)
      rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
        InvolutionLattice.inv_inv] at hinv
      calc
        InvolutionLattice.inv (nImp x (x ⊓ y))
            ≤ x ⊓ InvolutionLattice.inv (x ⊓ y) := inv_nImp_le_inf_inv x (x ⊓ y)
        _ = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv y) := by
          rw [InvolutionLattice.inv_inf, inf_sup_left]
        _ ≤ InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv y) :=
          sup_le_sup_right inf_le_right _
        _ = InvolutionLattice.inv x ⊔ InvolutionLattice.inv (nImp x y) := hinv.symm
        _ ≤ nImp x (x ⊓ y) ⊔ InvolutionLattice.inv (nImp x y) :=
          sup_le_sup_right (inv_le_nImp x (x ⊓ y)) _

private lemma nImp_eq_top_of_le_of_le_nImp {u a b c : A}
    (hua : u ≤ a) (huab : u ≤ nImp a b) (hubc : u ≤ nImp b c) : nImp u c = ⊤ := by
  have hux : u ≤ InvolutionLattice.inv u ⊔ b := by
    calc
      u ≤ a ⊓ nImp a b := le_inf hua huab
      _ = a ⊓ (InvolutionLattice.inv a ⊔ b) := inf_nImp_self a b
      _ ≤ InvolutionLattice.inv a ⊔ b := inf_le_right
      _ ≤ InvolutionLattice.inv u ⊔ b :=
        sup_le_sup_right (InvolutionLattice.inv_antitone hua) b
  have hu_ub : nImp u (u ⊓ b) = ⊤ := by
    rw [nImp_eq_top_iff_le_inv_sup, sup_inf_left]
    exact le_inf le_sup_right hux
  have hub_c : nImp (u ⊓ b) c = ⊤ := by
    rw [← nImp_nImp]
    exact nImp_eq_top_of_le hubc
  exact nImp_trans_eq_top hu_ub hub_c

variable (A) in
/-- Every `NelsonAlgebra` carries a canonical `SemiNelsonAlgebra` structure taking
`sImp := NelsonAlgebra.nImp` and sharing the underlying `KleeneLattice` definitionally. Marked
`@[instance_reducible]` rather than a global instance to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toSemiNelsonAlgebra : SemiNelsonAlgebra A where
  __ := (inferInstance : NelsonAlgebra A).toKleeneLattice
  sImp := nImp
  inf_sImp_inf_self x y := by rw [nImp_inf_self, inf_nImp_self]
  sImp_inf_sImp_inf x y z := by rw [nImp_inf_self, nImp_inf_self, nImp_inf_self, nImp_nImp]
  sImp_congr_left x y z := by
    dsimp only
    simp only [nImp_inf_self, nImp_nImp]
    exact nImp_eq_top_of_le_of_le_nImp (inf_le_right.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans inf_le_left)
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
  sImp_congr_right x y z := by
    dsimp only
    simp only [nImp_inf_self, nImp_nImp]
    exact nImp_eq_top_of_le_of_le_nImp (inf_le_right.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
      inf_le_left
  inv_sImp_le x y := by
    dsimp only
    rw [nImp_inf_self]
    exact nImp_eq_top_of_le (inv_nImp_le_inf_inv x y)
  le_inv_sImp x y := by
    dsimp only
    rw [nImp_inf_self, nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inf,
      InvolutionLattice.inv_inv]
    have hinv := congrArg InvolutionLattice.inv (inf_nImp_self x y)
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
      InvolutionLattice.inv_inv] at hinv
    calc
      x ⊓ InvolutionLattice.inv y ≤ InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv y) :=
        le_sup_right
      _ = InvolutionLattice.inv x ⊔ InvolutionLattice.inv (nImp x y) := hinv.symm
      _ ≤ (InvolutionLattice.inv x ⊔ y) ⊔ InvolutionLattice.inv (nImp x y) :=
        sup_le_sup_right le_sup_left _

/-- Evaluation of semi-Nelson implication in `NelsonAlgebra.toSemiNelsonAlgebra`. -/
@[simp, grind =]
theorem sImp_toSemiNelsonAlgebra (x y : A) :
    @SemiNelsonAlgebra.sImp A (toSemiNelsonAlgebra A) x y = nImp x y :=
  rfl

/-- Evaluation of derived Nelson implication in `NelsonAlgebra.toSemiNelsonAlgebra`. -/
@[simp, grind =]
theorem nImp_toSemiNelsonAlgebra (x y : A) :
    @SemiNelsonAlgebra.nImp A (toSemiNelsonAlgebra A) x y = nImp x y :=
  nImp_inf_self x y

variable (A) in
/-- Passing from a `NelsonAlgebra` to its canonical `SemiNelsonAlgebra` and back via
`SemiNelsonAlgebra.toNelsonAlgebra` recovers the original `NelsonAlgebra`. -/
theorem toNelsonAlgebra_toSemiNelsonAlgebra :
    @SemiNelsonAlgebra.toNelsonAlgebra A (toSemiNelsonAlgebra A) = ‹NelsonAlgebra A› :=
  NelsonAlgebra.ext (fun _ _ ↦ Iff.rfl) (fun x y ↦ nImp_toSemiNelsonAlgebra x y)

end ToSemiNelson

end NelsonAlgebra

/-! ### Morphisms, equivalences, and centers of semi-Nelson algebras -/

section Hom

/-- A **semi-Nelson algebra homomorphism** is a bounded lattice homomorphism preserving the
Kleene involution `InvolutionLattice.inv` and semi-Nelson implication
`SemiNelsonAlgebra.sImp`. -/
structure SemiNelsonHom (A B : Type*) [SemiNelsonAlgebra A] [SemiNelsonAlgebra B] extends
    BoundedLatticeHom A B where
  /-- Preservation of `InvolutionLattice.inv`. -/
  protected map_inv' : ∀ a : A,
    toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- Preservation of `SemiNelsonAlgebra.sImp`. -/
  protected map_sImp' : ∀ a b : A,
    toFun (SemiNelsonAlgebra.sImp a b) = SemiNelsonAlgebra.sImp (toFun a) (toFun b)

/-- Typeclass asserting that `F` is a type of semi-Nelson algebra homomorphisms from `A` to `B`. -/
class SemiNelsonHomClass (F A B : Type*) [SemiNelsonAlgebra A] [SemiNelsonAlgebra B]
    [FunLike F A B] : Prop where
  /-- Underlying bounded lattice homomorphism structure. -/
  toBoundedLatticeHomClass : BoundedLatticeHomClass F A B
  /-- Preservation of `InvolutionLattice.inv`. -/
  map_inv (f : F) : ∀ a : A, f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a)
  /-- Preservation of `SemiNelsonAlgebra.sImp`. -/
  map_sImp (f : F) : ∀ a b : A,
    f (SemiNelsonAlgebra.sImp a b) = SemiNelsonAlgebra.sImp (f a) (f b)

attribute [simp] SemiNelsonHomClass.map_inv SemiNelsonHomClass.map_sImp

namespace SemiNelsonHom

variable {A B C D : Type*} [SemiNelsonAlgebra A] [SemiNelsonAlgebra B] [SemiNelsonAlgebra C]
  [SemiNelsonAlgebra D]

/-- Coercion of a `SemiNelsonHom` to its underlying function. -/
instance instFunLike : FunLike (SemiNelsonHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩ := g
    congr

/-- Bundled `SemiNelsonHom` is a `BoundedLatticeHomClass`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (SemiNelsonHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Bundled `SemiNelsonHom` is a `SemiNelsonHomClass`. -/
instance instSemiNelsonHomClass : SemiNelsonHomClass (SemiNelsonHom A B) A B where
  toBoundedLatticeHomClass := inferInstance
  map_inv f := f.map_inv'
  map_sImp f := f.map_sImp'

/-- Extensionality for `SemiNelsonHom`. -/
@[ext]
theorem ext {f g : SemiNelsonHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `BoundedLatticeHom`. -/
@[simp]
theorem coe_toBoundedLatticeHom (f : SemiNelsonHom A B) :
    (f.toBoundedLatticeHom : A → B) = f :=
  rfl

/-- Coercion from the constructor `SemiNelsonHom.mk`. -/
@[simp]
theorem coe_mk (f : BoundedLatticeHom A B)
    (hi : ∀ a : A, f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a))
    (hs : ∀ a b : A,
      f (SemiNelsonAlgebra.sImp a b) = SemiNelsonAlgebra.sImp (f a) (f b)) :
    (⟨f, hi, hs⟩ : SemiNelsonHom A B) = (f : A → B) :=
  rfl

variable (A) in
/-- The identity homomorphism of a semi-Nelson algebra. -/
@[expose]
def id : SemiNelsonHom A A where
  __ := BoundedLatticeHom.id A
  map_inv' _ := rfl
  map_sImp' _ _ := rfl

/-- Evaluation of `SemiNelsonHom.id`. -/
@[simp]
theorem coe_id : (id A : A → A) = _root_.id :=
  rfl

/-- Composition of semi-Nelson algebra homomorphisms. -/
@[expose]
def comp (g : SemiNelsonHom B C) (f : SemiNelsonHom A B) : SemiNelsonHom A C where
  __ := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by
    change g (f (InvolutionLattice.inv a)) = InvolutionLattice.inv (g (f a))
    rw [SemiNelsonHomClass.map_inv, SemiNelsonHomClass.map_inv]
  map_sImp' a b := by
    change g (f (SemiNelsonAlgebra.sImp a b)) =
      SemiNelsonAlgebra.sImp (g (f a)) (g (f b))
    rw [SemiNelsonHomClass.map_sImp, SemiNelsonHomClass.map_sImp]

/-- Coercion of a composition of semi-Nelson homomorphisms. -/
@[simp]
theorem coe_comp (g : SemiNelsonHom B C) (f : SemiNelsonHom A B) :
    (g.comp f : A → C) = g ∘ f :=
  rfl

/-- Associativity of composition for `SemiNelsonHom`. -/
@[simp]
theorem comp_assoc (h : SemiNelsonHom C D) (g : SemiNelsonHom B C) (f : SemiNelsonHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Left identity of composition for `SemiNelsonHom`. -/
@[simp]
theorem id_comp (f : SemiNelsonHom A B) : (id B).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity of composition for `SemiNelsonHom`. -/
@[simp]
theorem comp_id (f : SemiNelsonHom A B) : f.comp (id A) = f :=
  ext fun _ ↦ rfl

end SemiNelsonHom

section HomClass

variable {F A B : Type*} [SemiNelsonAlgebra A] [SemiNelsonAlgebra B] [FunLike F A B]
  [SemiNelsonHomClass F A B]

/-- Semi-Nelson homomorphisms preserve the derived Nelson implication `SemiNelsonAlgebra.nImp`.
-/
@[simp]
theorem SemiNelsonHomClass.map_nImp (f : F) (x y : A) :
    f (SemiNelsonAlgebra.nImp x y) = SemiNelsonAlgebra.nImp (f x) (f y) := by
  let _ : BoundedLatticeHomClass F A B := SemiNelsonHomClass.toBoundedLatticeHomClass
  rw [SemiNelsonAlgebra.nImp_def, SemiNelsonAlgebra.nImp_def,
    SemiNelsonHomClass.map_sImp, map_inf]

/-- Forgetful conversion from a `SemiNelsonHomClass` morphism to a `NelsonHom` on the derived
Nelson algebras. -/
@[expose, instance_reducible]
def SemiNelsonHomClass.toNelsonHom (f : F) :
    @NelsonHom A B (SemiNelsonAlgebra.toNelsonAlgebra A)
      (SemiNelsonAlgebra.toNelsonAlgebra B) :=
  let _ : BoundedLatticeHomClass F A B := SemiNelsonHomClass.toBoundedLatticeHomClass
  let _ := SemiNelsonAlgebra.toNelsonAlgebra A
  let _ := SemiNelsonAlgebra.toNelsonAlgebra B
  { toFun := f
    map_sup' := map_sup f
    map_inf' := map_inf f
    map_top' := map_top f
    map_bot' := map_bot f
    map_inv' := SemiNelsonHomClass.map_inv f
    map_nImp' := fun x y ↦ SemiNelsonHomClass.map_nImp f x y }

/-- Coercion to function of `SemiNelsonHomClass.toNelsonHom` agrees with `f`. -/
theorem SemiNelsonHomClass.coe_toNelsonHom (f : F) :
    (@SemiNelsonHomClass.toNelsonHom F A B _ _ _ _ f : A → B) = f :=
  rfl

end HomClass

/-- A **semi-Nelson algebra isomorphism** is an order isomorphism preserving
`InvolutionLattice.inv` and `SemiNelsonAlgebra.sImp`. -/
structure SemiNelsonEquiv (A B : Type*) [SemiNelsonAlgebra A] [SemiNelsonAlgebra B] extends
    A ≃o B where
  /-- Preservation of `InvolutionLattice.inv`. -/
  protected map_inv' : ∀ a : A,
    toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- Preservation of `SemiNelsonAlgebra.sImp`. -/
  protected map_sImp' : ∀ a b : A,
    toFun (SemiNelsonAlgebra.sImp a b) = SemiNelsonAlgebra.sImp (toFun a) (toFun b)

namespace SemiNelsonEquiv

variable {A B C : Type*} [SemiNelsonAlgebra A] [SemiNelsonAlgebra B] [SemiNelsonAlgebra C]

/-- Equivalence coercion for `SemiNelsonEquiv`. -/
instance instEquivLike : EquivLike (SemiNelsonEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩ := e₁
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩ := e₂
    congr

/-- Every `SemiNelsonEquiv` is an `OrderIsoClass`. -/
instance instOrderIsoClass : OrderIsoClass (SemiNelsonEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- Every `SemiNelsonEquiv` is a `SemiNelsonHomClass`. -/
instance instSemiNelsonHomClass : SemiNelsonHomClass (SemiNelsonEquiv A B) A B where
  toBoundedLatticeHomClass := inferInstance
  map_inv e := e.map_inv'
  map_sImp e := e.map_sImp'

/-- Extensionality for `SemiNelsonEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : SemiNelsonEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `SemiNelsonHom` of a `SemiNelsonEquiv`. -/
@[expose]
def toSemiNelsonHom (e : SemiNelsonEquiv A B) : SemiNelsonHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_inv' := e.map_inv'
  map_sImp' := e.map_sImp'

/-- Coercion to `SemiNelsonHom` agrees pointwise. -/
@[simp]
theorem coe_toSemiNelsonHom (e : SemiNelsonEquiv A B) :
    (e.toSemiNelsonHom : A → B) = e :=
  rfl

variable (A) in
/-- Identity isomorphism of a semi-Nelson algebra. -/
@[expose]
def refl : SemiNelsonEquiv A A where
  __ := OrderIso.refl A
  map_inv' _ := rfl
  map_sImp' _ _ := rfl

/-- Evaluation of `SemiNelsonEquiv.refl`. -/
@[simp]
theorem coe_refl : (refl A : A → A) = id :=
  rfl

/-- Inverse of a semi-Nelson algebra isomorphism. -/
@[expose]
def symm (e : SemiNelsonEquiv A B) : SemiNelsonEquiv B A where
  __ := e.toRelIso.symm
  map_inv' a := by
    apply e.injective
    have ha : e (e.toRelIso.symm a) = a := e.right_inv a
    have hia : e (e.toRelIso.symm (InvolutionLattice.inv a)) = InvolutionLattice.inv a :=
      e.right_inv _
    calc
      e (e.toRelIso.symm (InvolutionLattice.inv a)) = InvolutionLattice.inv a := hia
      _ = InvolutionLattice.inv (e (e.toRelIso.symm a)) := by rw [ha]
      _ = e (InvolutionLattice.inv (e.toRelIso.symm a)) :=
        (SemiNelsonHomClass.map_inv e _).symm
  map_sImp' a b := by
    apply e.injective
    have ha : e (e.toRelIso.symm a) = a := e.right_inv a
    have hb : e (e.toRelIso.symm b) = b := e.right_inv b
    have hab : e (e.toRelIso.symm (SemiNelsonAlgebra.sImp a b)) =
        SemiNelsonAlgebra.sImp a b := e.right_inv _
    calc
      e (e.toRelIso.symm (SemiNelsonAlgebra.sImp a b)) = SemiNelsonAlgebra.sImp a b := hab
      _ = SemiNelsonAlgebra.sImp (e (e.toRelIso.symm a)) (e (e.toRelIso.symm b)) := by
        rw [ha, hb]
      _ = e (SemiNelsonAlgebra.sImp (e.toRelIso.symm a) (e.toRelIso.symm b)) :=
        (SemiNelsonHomClass.map_sImp e _ _).symm

/-- Left cancellation `e.symm (e x) = x`. -/
@[simp]
theorem symm_apply_apply (e : SemiNelsonEquiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x

/-- Right cancellation `e (e.symm y) = y`. -/
@[simp]
theorem apply_symm_apply (e : SemiNelsonEquiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of semi-Nelson algebra isomorphisms. -/
@[expose]
def trans (e₁ : SemiNelsonEquiv A B) (e₂ : SemiNelsonEquiv B C) : SemiNelsonEquiv A C where
  __ := e₁.toRelIso.trans e₂.toRelIso
  map_inv' a := by
    change e₂ (e₁ (InvolutionLattice.inv a)) = InvolutionLattice.inv (e₂ (e₁ a))
    rw [SemiNelsonHomClass.map_inv, SemiNelsonHomClass.map_inv]
  map_sImp' a b := by
    change e₂ (e₁ (SemiNelsonAlgebra.sImp a b)) =
      SemiNelsonAlgebra.sImp (e₂ (e₁ a)) (e₂ (e₁ b))
    rw [SemiNelsonHomClass.map_sImp, SemiNelsonHomClass.map_sImp]

/-- Coercion of `SemiNelsonEquiv.trans`. -/
@[simp]
theorem coe_trans (e₁ : SemiNelsonEquiv A B) (e₂ : SemiNelsonEquiv B C) :
    (e₁.trans e₂ : A → C) = e₂ ∘ e₁ :=
  rfl

end SemiNelsonEquiv

end Hom

namespace SemiNelsonAlgebra

section Centered

/-- An element $c \in A$ of a semi-Nelson algebra is **centered** (a center) if $c' = c$. -/
@[expose]
def IsCentered {A : Type*} [SemiNelsonAlgebra A] (c : A) : Prop :=
  InvolutionLattice.inv c = c

/-- Characterization of `SemiNelsonAlgebra.IsCentered`. -/
@[simp, grind =]
theorem isCentered_iff {A : Type*} [SemiNelsonAlgebra A] {c : A} :
    IsCentered c ↔ InvolutionLattice.inv c = c :=
  Iff.rfl

/-- Uniqueness of centers in a semi-Nelson algebra: any two centered elements coincide. -/
theorem IsCentered.unique {A : Type*} [SemiNelsonAlgebra A] {c₁ c₂ : A}
    (h₁ : IsCentered c₁) (h₂ : IsCentered c₂) : c₁ = c₂ := by
  apply le_antisymm
  · calc
      c₁ = c₁ ⊓ InvolutionLattice.inv c₁ := by rw [isCentered_iff.mp h₁, inf_idem]
      _ ≤ c₂ ⊔ InvolutionLattice.inv c₂ := PseudoKleeneAlgebra.kleene_cond c₁ c₂
      _ = c₂ := by rw [isCentered_iff.mp h₂, sup_idem]
  · calc
      c₂ = c₂ ⊓ InvolutionLattice.inv c₂ := by rw [isCentered_iff.mp h₂, inf_idem]
      _ ≤ c₁ ⊔ InvolutionLattice.inv c₁ := PseudoKleeneAlgebra.kleene_cond c₂ c₁
      _ = c₁ := by rw [isCentered_iff.mp h₁, sup_idem]

/-- Semi-Nelson homomorphisms preserve centered elements. -/
theorem IsCentered.map {F A B : Type*} [SemiNelsonAlgebra A] [SemiNelsonAlgebra B]
    [FunLike F A B] [SemiNelsonHomClass F A B] (f : F) {c : A} (hc : IsCentered c) :
    IsCentered (f c) := by
  rw [isCentered_iff, ← SemiNelsonHomClass.map_inv, isCentered_iff.mp hc]

end Centered

/-! ### Congruence and quotient semi-Heyting algebra `sH(A)` -/

section Congruence

variable {A : Type*} [SemiNelsonAlgebra A]

/-- The congruence relation $x \equiv y \iff (x \Rightarrow_{\mathrm{SN}} y = \top \land
y \Rightarrow_{\mathrm{SN}} x = \top)$ on a semi-Nelson algebra. -/
@[expose]
def equiv (x y : A) : Prop :=
  sImp x y = ⊤ ∧ sImp y x = ⊤

/-- Definitional unfolding of `SemiNelsonAlgebra.equiv`. -/
theorem equiv_def (x y : A) : equiv x y ↔ sImp x y = ⊤ ∧ sImp y x = ⊤ :=
  Iff.rfl

/-- If $a \Rightarrow_{\mathrm{SN}} b = \top$, then $a \Rightarrow_{\mathrm{N}} b = \top$. -/
theorem nImp_eq_top_of_sImp_eq_top {a b : A} (h : sImp a b = ⊤) : nImp a b = ⊤ := by
  have hc := nImp_sImp_congr_left a (⊤ : A) b
  rw [nImp_top, top_nImp, h, top_sImp, top_nImp, top_nImp] at hc
  exact hc

/-- Characterization of `SemiNelsonAlgebra.equiv` via derived Nelson implication:
$x \equiv y \iff (x \Rightarrow_{\mathrm{N}} y = \top \land y \Rightarrow_{\mathrm{N}} x = \top)$.
-/
theorem equiv_iff {x y : A} : equiv x y ↔ nImp x y = ⊤ ∧ nImp y x = ⊤ := by
  constructor
  · intro ⟨hxy, hyx⟩
    exact ⟨nImp_eq_top_of_sImp_eq_top hxy, nImp_eq_top_of_sImp_eq_top hyx⟩
  · intro ⟨hxy, hyx⟩
    have hyx' := nImp_sImp_congr_left x y x
    rw [hxy, top_nImp, hyx, top_nImp, sImp_self, top_nImp] at hyx'
    have hxy' := nImp_sImp_congr_left y x y
    rw [hyx, top_nImp, hxy, top_nImp, sImp_self, top_nImp] at hxy'
    exact ⟨hxy', hyx'⟩

/-- Transitivity of $a \Rightarrow_{\mathrm{N}} b = \top$ in a semi-Nelson algebra. -/
theorem nImp_eq_top_trans {a b c : A} (hab : nImp a b = ⊤) (hbc : nImp b c = ⊤) :
    nImp a c = ⊤ := by
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.nImp_trans_eq_top hab hbc

/-- Reflexivity of `SemiNelsonAlgebra.equiv`. -/
@[simp]
theorem equiv_refl (x : A) : equiv x x :=
  ⟨sImp_self x, sImp_self x⟩

/-- Symmetry of `SemiNelsonAlgebra.equiv`. -/
theorem equiv_symm {x y : A} (h : equiv x y) : equiv y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `SemiNelsonAlgebra.equiv`. -/
theorem equiv_trans {x y z : A} (hxy : equiv x y) (hyz : equiv y z) : equiv x z := by
  rw [equiv_iff] at hxy hyz ⊢
  exact ⟨nImp_eq_top_trans hxy.1 hyz.1, nImp_eq_top_trans hyz.2 hxy.2⟩

private lemma nImp_inf_eq_top {a b c d : A} (hab : nImp a b = ⊤) (hcd : nImp c d = ⊤) :
    nImp (a ⊓ c) (b ⊓ d) = ⊤ := by
  rw [nImp_eq_top_iff_le_inv_sup] at hab hcd ⊢
  calc
    a ⊓ c ≤ (InvolutionLattice.inv a ⊔ b) ⊓ (InvolutionLattice.inv c ⊔ d) :=
      inf_le_inf hab hcd
    _ = (InvolutionLattice.inv a ⊓ (InvolutionLattice.inv c ⊔ d)) ⊔
          (b ⊓ (InvolutionLattice.inv c ⊔ d)) := inf_sup_right _ _ _
    _ ≤ InvolutionLattice.inv a ⊔ ((b ⊓ InvolutionLattice.inv c) ⊔ (b ⊓ d)) :=
      sup_le_sup inf_le_left (inf_sup_left _ _ _).le
    _ ≤ InvolutionLattice.inv a ⊔ (InvolutionLattice.inv c ⊔ (b ⊓ d)) :=
      sup_le_sup_left (sup_le_sup_right inf_le_right _) _
    _ = InvolutionLattice.inv (a ⊓ c) ⊔ (b ⊓ d) := by
      rw [← sup_assoc, InvolutionLattice.inv_inf]

/-- Compatibility of `SemiNelsonAlgebra.equiv` with meet. -/
theorem equiv_inf {a b c d : A} (hab : equiv a b) (hcd : equiv c d) :
    equiv (a ⊓ c) (b ⊓ d) := by
  rw [equiv_iff] at hab hcd ⊢
  exact ⟨nImp_inf_eq_top hab.1 hcd.1, nImp_inf_eq_top hab.2 hcd.2⟩

private lemma le_inv_inf_sup {a b c d : A} (ha : a ≤ InvolutionLattice.inv a ⊔ b)
    (hc : c ≤ InvolutionLattice.inv c ⊔ d) :
    a ≤ InvolutionLattice.inv (a ⊔ c) ⊔ (b ⊔ d) := by
  have hc_sup : a ⊓ InvolutionLattice.inv a ≤ InvolutionLattice.inv c ⊔ (b ⊔ d) := by
    calc
      a ⊓ InvolutionLattice.inv a ≤ c ⊔ InvolutionLattice.inv c :=
        PseudoKleeneAlgebra.kleene_cond a c
      _ ≤ (InvolutionLattice.inv c ⊔ d) ⊔ InvolutionLattice.inv c :=
        sup_le_sup_right hc _
      _ = InvolutionLattice.inv c ⊔ d := by
        rw [sup_comm (InvolutionLattice.inv c) d, sup_assoc, sup_idem]
      _ ≤ InvolutionLattice.inv c ⊔ (b ⊔ d) := sup_le_sup_left le_sup_right _
  have ha_c : a ≤ InvolutionLattice.inv c ⊔ (b ⊔ d) := by
    calc
      a = a ⊓ (InvolutionLattice.inv a ⊔ b) := (inf_eq_left.mpr ha).symm
      _ = (a ⊓ InvolutionLattice.inv a) ⊔ (a ⊓ b) := inf_sup_left _ _ _
      _ ≤ (InvolutionLattice.inv c ⊔ (b ⊔ d)) ⊔ (b ⊔ d) :=
        sup_le_sup hc_sup (inf_le_right.trans le_sup_left)
      _ = InvolutionLattice.inv c ⊔ (b ⊔ d) := by rw [sup_assoc, sup_idem]
  have ha_a : a ≤ InvolutionLattice.inv a ⊔ (b ⊔ d) :=
    ha.trans (sup_le_sup_left le_sup_left _)
  rw [InvolutionLattice.inv_sup, sup_inf_right]
  exact le_inf ha_a ha_c

private lemma nImp_sup_eq_top {a b c d : A} (hab : nImp a b = ⊤) (hcd : nImp c d = ⊤) :
    nImp (a ⊔ c) (b ⊔ d) = ⊤ := by
  rw [nImp_eq_top_iff_le_inv_sup] at hab hcd ⊢
  refine sup_le (le_inv_inf_sup hab hcd) ?_
  rw [sup_comm a c, sup_comm b d]
  exact le_inv_inf_sup hcd hab

/-- Compatibility of `SemiNelsonAlgebra.equiv` with join. -/
theorem equiv_sup {a b c d : A} (hab : equiv a b) (hcd : equiv c d) :
    equiv (a ⊔ c) (b ⊔ d) := by
  rw [equiv_iff] at hab hcd ⊢
  exact ⟨nImp_sup_eq_top hab.1 hcd.1, nImp_sup_eq_top hab.2 hcd.2⟩

/-- Compatibility of `SemiNelsonAlgebra.equiv` with semi-Nelson implication. -/
theorem equiv_sImp {a b c d : A} (hab : equiv a b) (hcd : equiv c d) :
    equiv (sImp a c) (sImp b d) := by
  rw [equiv_iff] at hab hcd ⊢
  have hl1 := nImp_sImp_congr_left a b c
  rw [hab.1, top_nImp, hab.2, top_nImp] at hl1
  have hl2 := nImp_sImp_congr_left b a c
  rw [hab.2, top_nImp, hab.1, top_nImp] at hl2
  have hr1 := nImp_sImp_congr_right c d b
  rw [hcd.1, top_nImp, hcd.2, top_nImp] at hr1
  have hr2 := nImp_sImp_congr_right d c b
  rw [hcd.2, top_nImp, hcd.1, top_nImp] at hr2
  exact ⟨nImp_eq_top_trans hl1 hr1, nImp_eq_top_trans hr2 hl2⟩

/-- Semi-Nelson homomorphisms preserve the congruence `SemiNelsonAlgebra.equiv`. -/
theorem equiv.map {F B : Type*} [SemiNelsonAlgebra B] [FunLike F A B]
    [SemiNelsonHomClass F A B] (f : F) {a b : A} (h : equiv a b) : equiv (f a) (f b) := by
  let _ : BoundedLatticeHomClass F A B := SemiNelsonHomClass.toBoundedLatticeHomClass
  rw [equiv_def] at h ⊢
  exact ⟨by rw [← SemiNelsonHomClass.map_sImp, h.1, map_top],
    by rw [← SemiNelsonHomClass.map_sImp, h.2, map_top]⟩

variable (A) in
/-- Setoid of the congruence `SemiNelsonAlgebra.equiv` on a semi-Nelson algebra. -/
@[expose]
def equivSetoid : Setoid A where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

end Congruence

/-! ### Quotient semi-Heyting algebra `sH(A)` -/

section QuotientAlg

/-- The quotient carrier $\mathbf{sH}(A) = A / {\equiv}$ of a semi-Nelson algebra `A`. -/
abbrev Quotient (A : Type*) [SemiNelsonAlgebra A] : Type _ :=
  _root_.Quotient (equivSetoid A)

variable {A : Type*} [SemiNelsonAlgebra A]

/-- Canonical quotient projection $A \to \mathbf{sH}(A)$. -/
@[expose]
def quotientMk (a : A) : Quotient A :=
  _root_.Quotient.mk (equivSetoid A) a

/-- Equality in `SemiNelsonAlgebra.Quotient` is characterized by `SemiNelsonAlgebra.equiv`. -/
@[simp, grind =]
theorem quotientMk_eq_iff {a b : A} : quotientMk a = quotientMk b ↔ equiv a b :=
  _root_.Quotient.eq

/-- Surjectivity of `SemiNelsonAlgebra.quotientMk`. -/
theorem quotientMk_surjective : Function.Surjective (@quotientMk A _) :=
  _root_.Quotient.mk_surjective

end QuotientAlg

private lemma nImp_inf_right_eq_top {A : Type*} [SemiNelsonAlgebra A] {u x y : A}
    (hx : nImp u x = ⊤) (hy : nImp u y = ⊤) : nImp u (x ⊓ y) = ⊤ := by
  rw [nImp_eq_top_iff_le_inv_sup] at hx hy ⊢
  rw [sup_inf_left]
  exact le_inf hx hy

private lemma nImp_nImp_trans_eq_top {A : Type*} [SemiNelsonAlgebra A] {x u v w : A}
    (huv : nImp x (nImp u v) = ⊤) (hvw : nImp x (nImp v w) = ⊤) :
    nImp x (nImp u w) = ⊤ := by
  rw [nImp_nImp] at huv hvw ⊢
  exact nImp_eq_top_trans (nImp_inf_right_eq_top (nImp_eq_top_of_le inf_le_left) huv) hvw

private lemma nImp_sImp_congr_left_of_le_right {A : Type*} [SemiNelsonAlgebra A] {x a b c : A}
    (hba : b ≤ a) (hx : x ⊓ a ≤ b) : nImp x (nImp (sImp a c) (sImp b c)) = ⊤ := by
  have hc := nImp_sImp_congr_left a b c
  rw [nImp_eq_top_of_le hba, top_nImp] at hc
  exact nImp_eq_top_trans (by rw [nImp_nImp]; exact nImp_eq_top_of_le hx) hc

private lemma nImp_sImp_congr_left_of_le_left {A : Type*} [SemiNelsonAlgebra A] {x a b c : A}
    (hab : a ≤ b) (hx : x ⊓ b ≤ a) : nImp x (nImp (sImp a c) (sImp b c)) = ⊤ := by
  have hc := nImp_sImp_congr_left a b c
  rw [nImp_eq_top_of_le hab, top_nImp] at hc
  exact nImp_eq_top_trans (by rw [nImp_nImp]; exact nImp_eq_top_of_le hx) hc

private lemma nImp_sImp_congr_right_of_le_right {A : Type*} [SemiNelsonAlgebra A] {x a b c : A}
    (hba : b ≤ a) (hx : x ⊓ a ≤ b) : nImp x (nImp (sImp c a) (sImp c b)) = ⊤ := by
  have hc := nImp_sImp_congr_right a b c
  rw [nImp_eq_top_of_le hba, top_nImp] at hc
  exact nImp_eq_top_trans (by rw [nImp_nImp]; exact nImp_eq_top_of_le hx) hc

private lemma nImp_sImp_congr_right_of_le_left {A : Type*} [SemiNelsonAlgebra A] {x a b c : A}
    (hab : a ≤ b) (hx : x ⊓ b ≤ a) : nImp x (nImp (sImp c a) (sImp c b)) = ⊤ := by
  have hc := nImp_sImp_congr_right a b c
  rw [nImp_eq_top_of_le hab, top_nImp] at hc
  exact nImp_eq_top_trans (by rw [nImp_nImp]; exact nImp_eq_top_of_le hx) hc

/-- The quotient $\mathbf{sH}(A) = A / {\equiv}$ of a semi-Nelson algebra carries a canonical
`SemiHeytingAlgebra` structure. -/
instance Quotient.instSemiHeytingAlgebra {A : Type*} [SemiNelsonAlgebra A] :
    SemiHeytingAlgebra (Quotient A) :=
  let qSup : Quotient A → Quotient A → Quotient A :=
    _root_.Quotient.map₂ (· ⊔ ·) (fun _ _ hab _ _ hcd ↦ equiv_sup hab hcd)
  let qInf : Quotient A → Quotient A → Quotient A :=
    _root_.Quotient.map₂ (· ⊓ ·) (fun _ _ hab _ _ hcd ↦ equiv_inf hab hcd)
  let qHimp : Quotient A → Quotient A → Quotient A :=
    _root_.Quotient.map₂ sImp (fun _ _ hab _ _ hcd ↦ equiv_sImp hab hcd)
  have hInf_comm : ∀ x y : Quotient A, qInf x y = qInf y x := fun x y ↦
    _root_.Quotient.inductionOn₂ x y fun a b ↦ congrArg quotientMk (inf_comm a b)
  have hInf_assoc : ∀ x y z : Quotient A, qInf (qInf x y) z = qInf x (qInf y z) := fun x y z ↦
    _root_.Quotient.inductionOn₃ x y z fun a b c ↦ congrArg quotientMk (inf_assoc a b c)
  have hInf_idem : ∀ x : Quotient A, qInf x x = x := fun x ↦
    _root_.Quotient.inductionOn x fun a ↦ congrArg quotientMk (inf_idem a)
  have hInf_sup_self : ∀ x y : Quotient A, qInf x (qSup x y) = x := fun x y ↦
    _root_.Quotient.inductionOn₂ x y fun a b ↦ congrArg quotientMk (inf_sup_self (a := a) (b := b))
  have hSup_comm : ∀ x y : Quotient A, qSup x y = qSup y x := fun x y ↦
    _root_.Quotient.inductionOn₂ x y fun a b ↦ congrArg quotientMk (sup_comm a b)
  have hSup_inf_right : ∀ x y z : Quotient A,
      qInf (qSup x y) z = qSup (qInf x z) (qInf y z) := fun x y z ↦
    _root_.Quotient.inductionOn₃ x y z fun a b c ↦ congrArg quotientMk (inf_sup_right a b c)
  let qLat : Lattice (Quotient A) :=
    { le := fun x y ↦ qInf x y = x
      le_refl := hInf_idem
      le_trans := fun x y z hxy hyz ↦ by rw [← hxy, hInf_assoc, hyz]
      le_antisymm := fun x y hxy hyx ↦ by rw [← hxy, hInf_comm, hyx]
      sup := qSup
      le_sup_left := hInf_sup_self
      le_sup_right := fun x y ↦ by rw [hSup_comm]; exact hInf_sup_self y x
      sup_le := fun x y z hxz hyz ↦ by rw [hSup_inf_right, hxz, hyz]
      inf := qInf
      inf_le_left := fun x y ↦ by rw [hInf_assoc, hInf_comm y x, ← hInf_assoc, hInf_idem]
      inf_le_right := fun x y ↦ by rw [hInf_assoc, hInf_idem]
      le_inf := fun x y z hxy hxz ↦ by rw [← hInf_assoc, hxy, hxz] }
  let _ : Lattice (Quotient A) := qLat
  { toLattice := qLat
    toBoundedOrder :=
      { top := quotientMk ⊤
        bot := quotientMk ⊥
        le_top := fun x ↦ _root_.Quotient.inductionOn x fun a ↦ congrArg quotientMk (inf_top_eq a)
        bot_le := fun x ↦ _root_.Quotient.inductionOn x fun a ↦ congrArg quotientMk (bot_inf_eq a) }
    himp := qHimp
    inf_himp_self := fun x y ↦ by
      refine _root_.Quotient.inductionOn₂ x y fun a b ↦ ?_
      change quotientMk (a ⊓ sImp a b) = quotientMk (a ⊓ b)
      rw [quotientMk_eq_iff, equiv_iff]
      have h1 := nImp_sImp_congr_left a (⊤ : A) b
      rw [nImp_top, top_nImp, top_sImp, top_nImp, nImp_nImp] at h1
      have h2 := nImp_sImp_congr_left (⊤ : A) a b
      rw [top_nImp, nImp_top, top_nImp, top_sImp, nImp_nImp] at h2
      exact ⟨nImp_inf_right_eq_top (nImp_eq_top_of_le inf_le_left) h1,
        nImp_inf_right_eq_top (nImp_eq_top_of_le inf_le_left) h2⟩
    inf_himp_inf := fun x y z ↦ by
      refine _root_.Quotient.inductionOn₃ x y z fun a b c ↦ ?_
      change quotientMk (a ⊓ sImp b c) = quotientMk (a ⊓ sImp (a ⊓ b) (a ⊓ c))
      rw [quotientMk_eq_iff, equiv_iff]
      have hf1 := nImp_sImp_congr_left_of_le_right (c := c)
        (inf_le_right (a := a) (b := b)) le_rfl
      have hf2 := nImp_sImp_congr_right_of_le_right (c := a ⊓ b)
        (inf_le_right (a := a) (b := c)) le_rfl
      have hf := nImp_nImp_trans_eq_top hf1 hf2
      rw [nImp_nImp] at hf
      have hb1 := nImp_sImp_congr_left_of_le_left (c := a ⊓ c)
        (inf_le_right (a := a) (b := b)) le_rfl
      have hb2 := nImp_sImp_congr_right_of_le_left (c := b) (inf_le_right (a := a) (b := c)) le_rfl
      have hb := nImp_nImp_trans_eq_top hb1 hb2
      rw [nImp_nImp] at hb
      exact ⟨nImp_inf_right_eq_top (nImp_eq_top_of_le inf_le_left) hf,
        nImp_inf_right_eq_top (nImp_eq_top_of_le inf_le_left) hb⟩
    himp_self := fun x ↦ _root_.Quotient.inductionOn x fun a ↦ congrArg quotientMk (sImp_self a) }

section QuotientLemmas

variable {A : Type*} [SemiNelsonAlgebra A]

/-- The quotient projection maps $\top$ to $\top$. -/
@[simp, grind =]
theorem quotientMk_top : quotientMk (⊤ : A) = (⊤ : Quotient A) := rfl

/-- The quotient projection maps $\bot$ to $\bot$. -/
@[simp, grind =]
theorem quotientMk_bot : quotientMk (⊥ : A) = (⊥ : Quotient A) := rfl

/-- The quotient projection preserves join. -/
@[simp, grind =]
theorem quotientMk_sup (a b : A) : quotientMk (a ⊔ b) = quotientMk a ⊔ quotientMk b := rfl

/-- The quotient projection preserves meet. -/
@[simp, grind =]
theorem quotientMk_inf (a b : A) : quotientMk (a ⊓ b) = quotientMk a ⊓ quotientMk b := rfl

/-- The quotient projection sends semi-Nelson implication to semi-Heyting implication. -/
@[simp, grind =]
theorem quotientMk_himp (a b : A) :
    quotientMk (sImp a b) = SemiHeytingAlgebra.himp (quotientMk a) (quotientMk b) := rfl

/-- Order characterization in `SemiNelsonAlgebra.Quotient`:
$[a] \le [b] \iff (a \Rightarrow_{\mathrm{N}} b = \top)$. -/
@[simp, grind =]
theorem quotientMk_le_iff {a b : A} : quotientMk a ≤ quotientMk b ↔ nImp a b = ⊤ := by
  change quotientMk (a ⊓ b) = quotientMk a ↔ nImp a b = ⊤
  rw [quotientMk_eq_iff, equiv_iff]
  have hn : nImp a (a ⊓ b) = nImp a b := by
    let _ := toNelsonAlgebra A
    exact NelsonAlgebra.nImp_inf_self a b
  rw [hn]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨nImp_eq_top_of_le inf_le_left, h⟩⟩

end QuotientLemmas

namespace Quotient

/-- Functorial action of `SemiNelsonHom` on the quotient semi-Heyting algebras
$\mathbf{sH}(A) \to \mathbf{sH}(B)$. -/
@[expose]
def mapHom {A B : Type*} [SemiNelsonAlgebra A] [SemiNelsonAlgebra B]
    (f : SemiNelsonHom A B) : SemiHeytingHom (Quotient A) (Quotient B) where
  toFun := _root_.Quotient.map f (fun _ _ h ↦ equiv.map f h)
  map_sup' x y := _root_.Quotient.inductionOn₂ x y fun a b ↦ congrArg quotientMk (map_sup f a b)
  map_inf' x y := _root_.Quotient.inductionOn₂ x y fun a b ↦ congrArg quotientMk (map_inf f a b)
  map_top' := congrArg quotientMk (map_top f)
  map_bot' := congrArg quotientMk (map_bot f)
  map_himp' x y :=
    _root_.Quotient.inductionOn₂ x y fun a b ↦
      congrArg quotientMk (SemiNelsonHomClass.map_sImp f a b)

/-- Action of `SemiNelsonAlgebra.Quotient.mapHom` on equivalence classes. -/
@[simp, grind =]
theorem mapHom_apply {A B : Type*} [SemiNelsonAlgebra A] [SemiNelsonAlgebra B]
    (f : SemiNelsonHom A B) (a : A) : mapHom f (quotientMk a) = quotientMk (f a) := rfl

/-- `SemiNelsonAlgebra.Quotient.mapHom` preserves identity morphisms. -/
@[simp]
theorem mapHom_id (A : Type*) [SemiNelsonAlgebra A] :
    mapHom (SemiNelsonHom.id A) = SemiHeytingHom.id (Quotient A) := by
  ext x
  exact _root_.Quotient.inductionOn x fun _ ↦ rfl

/-- `SemiNelsonAlgebra.Quotient.mapHom` preserves composition of morphisms. -/
@[simp]
theorem mapHom_comp {A B C : Type*} [SemiNelsonAlgebra A] [SemiNelsonAlgebra B]
    [SemiNelsonAlgebra C] (g : SemiNelsonHom B C) (f : SemiNelsonHom A B) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext x
  exact _root_.Quotient.inductionOn x fun _ ↦ rfl

end Quotient

end SemiNelsonAlgebra

end PaperLib
