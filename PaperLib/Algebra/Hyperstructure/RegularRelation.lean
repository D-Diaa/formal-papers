module

public import PaperLib.Algebra.Hyperstructure.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.CompleteLattice.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Regular Relations, Strongly Regular Relations, and Fundamental Relations on Hypergroups

This module develops congruence relations and fundamental relations on additive Marty hypergroups
and canonical hypergroups (Koskas 1970, Freni 1991, Corsini and Leoreanu 2003, Davvaz and
Leoreanu-Fotea 2022):

1. **Setwise relation liftings (`Hyperop.RelSetBar`, `Hyperop.RelSetBarBar`) and regularity
   predicates (`Hyperop.IsRegularRel`, `Hyperop.IsStronglyRegularRel`)**: subset liftings
   $A \mathrel{\bar{\rho}} B$ and $A \mathrel{\bar{\bar{\rho}}} B$, bilateral compatibility
   characterizations, and the implication from strong regularity to regularity.
2. **Bundled regular and strongly regular relations (`AddRegularRel`, `AddStronglyRegularRel`)**:
   complete lattice structure on `AddRegularRel H` (with suprema via transitive closure), quotient
   `AddMartyHypergroup` and `AddCanonicalHypergroup` structures along regular relations, and
   quotient `AddGroup` and `AddCommGroup` structures along strongly regular relations.
3. **Fundamental relations (`Hyperop.betaStar`, `Hyperop.gammaStar`)**: finite-hypersum relations
   $\beta_n, \beta, \beta^*$ and permutation-hypersum relations $\gamma_n, \gamma, \gamma^*$,
   proving that $\beta^*$ is the smallest strongly regular equivalence relation on any
   `AddMartyHypergroup`, $\gamma^*$ is the smallest strongly regular equivalence relation with
   commutative quotient, and both are preserved by inclusion homomorphisms.

## Main declarations

- `Hyperop.RelSetBar`, `Hyperop.RelSetBarBar`, `Hyperop.IsRegularRel`,
  `Hyperop.IsStronglyRegularRel`: setwise liftings of binary relations and regularity predicates
  for hyperoperations.
- `AddRegularRel`, `AddRegularRel.instCompleteLattice`, `AddRegularRel.Quotient`,
  `AddRegularRel.mkQ`, `AddRegularRel.instAddMartyHypergroup`,
  `AddRegularRel.instAddCanonicalHypergroup`, `AddRegularRel.mkHom`: bundled regular equivalence
  relations, complete lattice, and quotient hypergroups.
- `AddStronglyRegularRel`, `AddStronglyRegularRel.toAddRegularRel`,
  `AddStronglyRegularRel.Quotient`, `AddStronglyRegularRel.mkQ`,
  `AddStronglyRegularRel.instAddGroup`, `AddStronglyRegularRel.instAddCommGroup`: bundled strongly
  regular equivalence relations and quotient groups.
- `Hyperop.betaRelN`, `Hyperop.betaRel`, `Hyperop.betaStar`, `Hyperop.gammaRelN`,
  `Hyperop.gammaRel`, `Hyperop.gammaStar`, `AddMartyHypergroup.betaStar_isStronglyRegularRel`,
  `AddMartyHypergroup.betaStar_le_of_isStronglyRegularRel`,
  `AddMartyHypergroup.gammaStar_isStronglyRegularRel`,
  `AddMartyHypergroup.gammaStar_le_of_comm`: fundamental relations $\beta^*$ and $\gamma^*$,
  their minimality properties, and preservation under inclusion homomorphisms.
-/

@[expose] public section

/-! ### Section 1: Setwise Relation Liftings and Regularity Predicates -/

namespace Hyperop

section SetLiftings
variable {H : Type*}

/-- Symmetric subset lifting $A \mathrel{\bar{r}} B$ of a binary relation $r$ on $H$: every
element of $A$ is $r$-related to some element of $B$, and every element of $B$ is $r$-related to
some element of $A$. -/
def RelSetBar (r : H → H → Prop) (A B : Set H) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, r a b) ∧ (∀ b ∈ B, ∃ a ∈ A, r a b)

/-- Definitional unfolding of `Hyperop.RelSetBar`. -/
lemma relSetBar_def (r : H → H → Prop) (A B : Set H) :
    RelSetBar r A B = ((∀ a ∈ A, ∃ b ∈ B, r a b) ∧ (∀ b ∈ B, ∃ a ∈ A, r a b)) := rfl

/-- Characterization of `Hyperop.RelSetBar`. -/
@[simp, grind =] lemma relSetBar_iff {r : H → H → Prop} {A B : Set H} :
    RelSetBar r A B ↔ (∀ a ∈ A, ∃ b ∈ B, r a b) ∧ (∀ b ∈ B, ∃ a ∈ A, r a b) := Iff.rfl

/-- Reflexivity of `RelSetBar r` when `r` is reflexive. -/
theorem RelSetBar.refl {r : H → H → Prop} (hr : ∀ x, r x x) (A : Set H) :
    RelSetBar r A A :=
  ⟨fun a ha ↦ ⟨a, ha, hr a⟩, fun b hb ↦ ⟨b, hb, hr b⟩⟩

/-- Symmetry of `RelSetBar r` when `r` is symmetric. -/
theorem RelSetBar.symm {r : H → H → Prop} (hr : ∀ x y, r x y → r y x) {A B : Set H}
    (h : RelSetBar r A B) : RelSetBar r B A :=
  ⟨fun b hb ↦ let ⟨a, ha, hab⟩ := h.2 b hb; ⟨a, ha, hr a b hab⟩,
   fun a ha ↦ let ⟨b, hb, hab⟩ := h.1 a ha; ⟨b, hb, hr a b hab⟩⟩

/-- Transitivity of `RelSetBar r` when `r` is transitive. -/
theorem RelSetBar.trans {r : H → H → Prop} (hr : ∀ x y z, r x y → r y z → r x z) {A B C : Set H}
    (hAB : RelSetBar r A B) (hBC : RelSetBar r B C) : RelSetBar r A C :=
  ⟨fun a ha ↦ let ⟨b, hb, hab⟩ := hAB.1 a ha; let ⟨c, hc, hbc⟩ := hBC.1 b hb;
      ⟨c, hc, hr a b c hab hbc⟩,
   fun c hc ↦ let ⟨b, hb, hbc⟩ := hBC.2 c hc; let ⟨a, ha, hab⟩ := hAB.2 b hb;
      ⟨a, ha, hr a b c hab hbc⟩⟩

/-- Monotonicity of `RelSetBar` under implication of underlying relations. -/
theorem RelSetBar.mono {r s : H → H → Prop} (hrs : ∀ a b, r a b → s a b) {A B : Set H}
    (h : RelSetBar r A B) : RelSetBar s A B :=
  ⟨fun a ha ↦ let ⟨b, hb, hab⟩ := h.1 a ha; ⟨b, hb, hrs a b hab⟩,
   fun b hb ↦ let ⟨a, ha, hab⟩ := h.2 b hb; ⟨a, ha, hrs a b hab⟩⟩

/-- Strong subset lifting $A \mathrel{\bar{\bar{r}}} B$ of a binary relation $r$ on $H$: every
element of $A$ is $r$-related to every element of $B$. -/
def RelSetBarBar (r : H → H → Prop) (A B : Set H) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, r a b

/-- Definitional unfolding of `Hyperop.RelSetBarBar`. -/
lemma relSetBarBar_def (r : H → H → Prop) (A B : Set H) :
    RelSetBarBar r A B = ∀ a ∈ A, ∀ b ∈ B, r a b := rfl

/-- Characterization of `Hyperop.RelSetBarBar`. -/
@[simp, grind =] lemma relSetBarBar_iff {r : H → H → Prop} {A B : Set H} :
    RelSetBarBar r A B ↔ ∀ a ∈ A, ∀ b ∈ B, r a b := Iff.rfl

/-- On nonempty sets, strong lifting `RelSetBarBar r A B` implies `RelSetBar r A B`. -/
theorem RelSetBarBar.toRelSetBar {r : H → H → Prop} {A B : Set H}
    (hA : A.Nonempty) (hB : B.Nonempty) (h : RelSetBarBar r A B) : RelSetBar r A B :=
  ⟨fun a ha ↦ let ⟨b, hb⟩ := hB; ⟨b, hb, h a ha b hb⟩,
   fun b hb ↦ let ⟨a, ha⟩ := hA; ⟨a, ha, h a ha b hb⟩⟩

/-- Symmetry of `RelSetBarBar r` when `r` is symmetric. -/
theorem RelSetBarBar.symm {r : H → H → Prop} (hr : ∀ x y, r x y → r y x) {A B : Set H}
    (h : RelSetBarBar r A B) : RelSetBarBar r B A :=
  fun b hb a ha ↦ hr a b (h a ha b hb)

/-- Transitivity of `RelSetBarBar r` across a nonempty middle set when `r` is transitive. -/
theorem RelSetBarBar.trans {r : H → H → Prop} (hr : ∀ x y z, r x y → r y z → r x z)
    {A B C : Set H} (hB : B.Nonempty) (hAB : RelSetBarBar r A B) (hBC : RelSetBarBar r B C) :
    RelSetBarBar r A C := fun a ha c hc ↦
  let ⟨b, hb⟩ := hB; hr a b c (hAB a ha b hb) (hBC b hb c hc)

/-- A binary relation $r$ is regular with respect to `hop` if $r(a, b)$ implies
$(a \circ x) \mathrel{\bar{r}} (b \circ x)$ and $(x \circ a) \mathrel{\bar{r}} (x \circ b)$ for
all $x \in H$. -/
def IsRegularRel (hop : H → H → Set H) (r : H → H → Prop) : Prop :=
  ∀ a b x : H, r a b → RelSetBar r (hop a x) (hop b x) ∧ RelSetBar r (hop x a) (hop x b)

/-- Definitional unfolding of `Hyperop.IsRegularRel`. -/
lemma isRegularRel_def (hop : H → H → Set H) (r : H → H → Prop) :
    IsRegularRel hop r =
      ∀ a b x : H, r a b → RelSetBar r (hop a x) (hop b x) ∧ RelSetBar r (hop x a) (hop x b) :=
  rfl

/-- Two-sided compatibility of a transitive regular relation: $r(a, b)$ and $r(c, d)$ imply
$(a \circ c) \mathrel{\bar{r}} (b \circ d)$. -/
theorem IsRegularRel.relSetBar_hop {hop : H → H → Set H} {r : H → H → Prop}
    (htrans : ∀ x y z, r x y → r y z → r x z) (hreg : IsRegularRel hop r) {a b c d : H}
    (hab : r a b) (hcd : r c d) : RelSetBar r (hop a c) (hop b d) :=
  ((hreg a b c hab).1).trans htrans (hreg c d b hcd).2

/-- A binary relation $r$ is strongly regular with respect to `hop` if $r(a, b)$ implies
$(a \circ x) \mathrel{\bar{\bar{r}}} (b \circ x)$ and
$(x \circ a) \mathrel{\bar{\bar{r}}} (x \circ b)$ for all $x \in H$. -/
def IsStronglyRegularRel (hop : H → H → Set H) (r : H → H → Prop) : Prop :=
  ∀ a b x : H, r a b → RelSetBarBar r (hop a x) (hop b x) ∧ RelSetBarBar r (hop x a) (hop x b)

/-- Definitional unfolding of `Hyperop.IsStronglyRegularRel`. -/
lemma isStronglyRegularRel_def (hop : H → H → Set H) (r : H → H → Prop) :
    IsStronglyRegularRel hop r =
      ∀ a b x : H, r a b →
        RelSetBarBar r (hop a x) (hop b x) ∧ RelSetBarBar r (hop x a) (hop x b) := rfl

/-- Two-sided compatibility of a transitive strongly regular relation under totality:
$r(a, b)$ and $r(c, d)$ imply $(a \circ c) \mathrel{\bar{\bar{r}}} (b \circ d)$. -/
theorem IsStronglyRegularRel.relSetBarBar_hop {hop : H → H → Set H} {r : H → H → Prop}
    (htot : IsTotal hop) (htrans : ∀ x y z, r x y → r y z → r x z)
    (hsreg : IsStronglyRegularRel hop r) {a b c d : H}
    (hab : r a b) (hcd : r c d) : RelSetBarBar r (hop a c) (hop b d) := by
  intro u hu v hv
  obtain ⟨w, hw⟩ := htot b c
  exact htrans u w v ((hsreg a b c hab).1 u hu w hw) ((hsreg c d b hcd).2 w hw v hv)

/-- Every strongly regular relation on a total hyperoperation is regular. -/
theorem IsStronglyRegularRel.isRegularRel {hop : H → H → Set H} {r : H → H → Prop}
    (htot : IsTotal hop) (hsreg : IsStronglyRegularRel hop r) : IsRegularRel hop r :=
  fun a b x hab ↦
    ⟨(hsreg a b x hab).1.toRelSetBar (htot a x) (htot b x),
     (hsreg a b x hab).2.toRelSetBar (htot x a) (htot x b)⟩

end SetLiftings
end Hyperop

/-! ### Section 2: Bundled Regular and Strongly Regular Relations on Marty Hypergroups -/

/-- A regular equivalence relation (congruence) on an additive Marty hypergroup `H`. -/
@[ext] structure AddRegularRel (H : Type*) [AddMartyHypergroup H] where
  /-- Underlying binary relation on `H`. -/
  r : H → H → Prop
  /-- Equivalence relation axioms. -/
  iseqv : Equivalence r
  /-- Regularity with respect to `HyperAdd.hadd`. -/
  isRegular' : Hyperop.IsRegularRel HyperAdd.hadd r

namespace AddRegularRel
section Basic
variable {H : Type*} [AddMartyHypergroup H]

/-- Coercion of `ρ : AddRegularRel H` to a binary predicate `H → H → Prop`. -/
instance instCoeFun : CoeFun (AddRegularRel H) (fun _ ↦ H → H → Prop) := ⟨AddRegularRel.r⟩

/-- Reflexivity of `ρ : AddRegularRel H`. -/
theorem refl (ρ : AddRegularRel H) (x : H) : ρ x x := ρ.iseqv.refl x

/-- Symmetry of `ρ : AddRegularRel H`. -/
theorem symm (ρ : AddRegularRel H) {x y : H} (h : ρ x y) : ρ y x := ρ.iseqv.symm h

/-- Transitivity of `ρ : AddRegularRel H`. -/
theorem trans (ρ : AddRegularRel H) {x y z : H} (h₁ : ρ x y) (h₂ : ρ y z) : ρ x z :=
  ρ.iseqv.trans h₁ h₂

/-- Regularity property of `ρ : AddRegularRel H`. -/
theorem isRegular (ρ : AddRegularRel H) : Hyperop.IsRegularRel HyperAdd.hadd ρ := ρ.isRegular'

/-- Two-sided setwise compatibility `(a + c) \bar{ρ} (b + d)` for `ρ : AddRegularRel H`. -/
theorem relSetBar_hadd (ρ : AddRegularRel H) {a b c d : H} (hab : ρ a b) (hcd : ρ c d) :
    Hyperop.RelSetBar ρ (HyperAdd.hadd a c) (HyperAdd.hadd b d) :=
  ρ.isRegular.relSetBar_hop (r := ρ) (fun _ _ _ h₁ h₂ ↦ ρ.iseqv.trans h₁ h₂) hab hcd

/-- Associated `Setoid H` of a regular equivalence relation `ρ : AddRegularRel H`. -/
def toSetoid (ρ : AddRegularRel H) : Setoid H := ⟨ρ.r, ρ.iseqv⟩

/-- Partial order on `AddRegularRel H` given by relation inclusion. -/
instance instPartialOrder : PartialOrder (AddRegularRel H) where
  le ρ σ := ∀ x y : H, ρ x y → σ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ x y h := h₂ x y (h₁ x y h)
  le_antisymm _ _ h₁ h₂ := AddRegularRel.ext (funext₂ fun x y ↦ propext ⟨h₁ x y, h₂ x y⟩)

/-- Ordering characterization `ρ ≤ σ ↔ ∀ x y, ρ x y → σ x y`. -/
@[simp, grind =] theorem le_iff {ρ σ : AddRegularRel H} :
    ρ ≤ σ ↔ ∀ x y : H, ρ x y → σ x y := Iff.rfl

end Basic

/-- Diagonal regular relation `Δ_H = {(x, x) | x ∈ H}`. -/
def diag (H : Type*) [AddMartyHypergroup H] : AddRegularRel H where
  r := (· = ·)
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  isRegular' a b x hab := by
    subst hab
    exact ⟨Hyperop.RelSetBar.refl (H := H) (fun _ ↦ rfl) _,
           Hyperop.RelSetBar.refl (H := H) (fun _ ↦ rfl) _⟩

/-- Universal regular relation `∇_H = H × H`. -/
def univ (H : Type*) [AddMartyHypergroup H] : AddRegularRel H where
  r _ _ := True
  iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  isRegular' a b x _ :=
    ⟨⟨fun _ _ ↦ let ⟨v, hv⟩ := AddMartyHypergroup.hadd_nonempty b x; ⟨v, hv, trivial⟩,
      fun _ _ ↦ let ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty a x; ⟨u, hu, trivial⟩⟩,
     ⟨fun _ _ ↦ let ⟨v, hv⟩ := AddMartyHypergroup.hadd_nonempty x b; ⟨v, hv, trivial⟩,
      fun _ _ ↦ let ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty x a; ⟨u, hu, trivial⟩⟩⟩

section Basic
variable {H : Type*} [AddMartyHypergroup H]

/-- Transitive-reflexive-symmetric closure preserves regularity when generators satisfy
`RelSetBar (EqvGen R)`. -/
theorem eqvGen_isRegular {R : H → H → Prop}
    (hreg : ∀ a b x : H, R a b →
      Hyperop.RelSetBar (Relation.EqvGen R) (HyperAdd.hadd a x) (HyperAdd.hadd b x) ∧
      Hyperop.RelSetBar (Relation.EqvGen R) (HyperAdd.hadd x a) (HyperAdd.hadd x b)) :
    Hyperop.IsRegularRel HyperAdd.hadd (Relation.EqvGen R) := by
  have heqv : Equivalence (Relation.EqvGen R) := Relation.EqvGen.is_equivalence R
  intro a b x hab
  induction hab with
  | rel a b h => exact hreg a b x h
  | refl a =>
    exact ⟨Hyperop.RelSetBar.refl heqv.refl _, Hyperop.RelSetBar.refl heqv.refl _⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm (fun _ _ ↦ heqv.symm), ih.2.symm (fun _ _ ↦ heqv.symm)⟩
  | trans a b c _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans (r := Relation.EqvGen R) (fun _ _ _ h₁ h₂ ↦ heqv.trans h₁ h₂) ih₂.1,
           ih₁.2.trans (r := Relation.EqvGen R) (fun _ _ _ h₁ h₂ ↦ heqv.trans h₁ h₂) ih₂.2⟩

/-- Supremum of a family of regular equivalence relations via transitive closure. -/
def sSupRel (𝒮 : Set (AddRegularRel H)) : AddRegularRel H where
  r := Relation.EqvGen (fun x y : H ↦ ∃ ρ ∈ 𝒮, ρ x y)
  iseqv := Relation.EqvGen.is_equivalence _
  isRegular' := eqvGen_isRegular fun a b x ⟨ρ, hρ, hab⟩ ↦
    ⟨((ρ.isRegular a b x hab).1).mono fun u v huv ↦ Relation.EqvGen.rel u v ⟨ρ, hρ, huv⟩,
     ((ρ.isRegular a b x hab).2).mono fun u v huv ↦ Relation.EqvGen.rel u v ⟨ρ, hρ, huv⟩⟩

/-- Complete lattice structure on `AddRegularRel H`. -/
instance instCompleteLattice : CompleteLattice (AddRegularRel H) where
  __ := instPartialOrder
  bot := diag H
  bot_le ρ x y h := h ▸ ρ.refl x
  top := univ H
  le_top _ _ _ _ := trivial
  sup ρ σ := sSupRel {ρ, σ}
  le_sup_left ρ σ x y h := Relation.EqvGen.rel x y ⟨ρ, Or.inl rfl, h⟩
  le_sup_right ρ σ x y h := Relation.EqvGen.rel x y ⟨σ, Or.inr rfl, h⟩
  sup_le ρ σ τ hρ hσ x y h := by
    induction h with
    | rel u v h =>
      rcases h with ⟨η, rfl | rfl, huv⟩
      · exact hρ u v huv
      · exact hσ u v huv
    | refl u => exact τ.refl u
    | symm u v _ ih => exact τ.symm ih
    | trans u v w _ _ ih₁ ih₂ => exact τ.trans ih₁ ih₂
  inf ρ σ := sSupRel {τ : AddRegularRel H | τ ≤ ρ ∧ τ ≤ σ}
  inf_le_left ρ σ x y h := by
    induction h with
    | rel u v h => rcases h with ⟨τ, ⟨hτ, _⟩, huv⟩; exact hτ u v huv
    | refl u => exact ρ.refl u
    | symm u v _ ih => exact ρ.symm ih
    | trans u v w _ _ ih₁ ih₂ => exact ρ.trans ih₁ ih₂
  inf_le_right ρ σ x y h := by
    induction h with
    | rel u v h => rcases h with ⟨τ, ⟨_, hτ⟩, huv⟩; exact hτ u v huv
    | refl u => exact σ.refl u
    | symm u v _ ih => exact σ.symm ih
    | trans u v w _ _ ih₁ ih₂ => exact σ.trans ih₁ ih₂
  le_inf ρ σ τ hσ hτ x y h := Relation.EqvGen.rel x y ⟨ρ, ⟨hσ, hτ⟩, h⟩
  sSup := sSupRel
  isLUB_sSup 𝒮 :=
    ⟨fun ρ hρ x y h ↦ Relation.EqvGen.rel x y ⟨ρ, hρ, h⟩,
     fun τ hτ x y h ↦ by
       induction h with
       | rel u v h => rcases h with ⟨ρ, hρ, huv⟩; exact hτ hρ u v huv
       | refl u => exact τ.refl u
       | symm u v _ ih => exact τ.symm ih
       | trans u v w _ _ ih₁ ih₂ => exact τ.trans ih₁ ih₂⟩
  sInf 𝒮 := sSupRel {τ : AddRegularRel H | ∀ ρ ∈ 𝒮, τ ≤ ρ}
  isGLB_sInf 𝒮 :=
    ⟨fun ρ hρ x y h ↦ by
       induction h with
       | rel u v h => rcases h with ⟨τ, hτ, huv⟩; exact hτ ρ hρ u v huv
       | refl u => exact ρ.refl u
       | symm u v _ ih => exact ρ.symm ih
       | trans u v w _ _ ih₁ ih₂ => exact ρ.trans ih₁ ih₂,
     fun τ hτ x y h ↦ Relation.EqvGen.rel x y ⟨τ, fun ρ hρ ↦ hτ hρ, h⟩⟩

/-- Binary supremum of regular equivalence relations is the transitive closure of their union. -/
theorem sup_eq_eqvGen (ρ σ : AddRegularRel H) (x y : H) :
    (ρ ⊔ σ) x y ↔ Relation.EqvGen (fun u v : H ↦ ρ u v ∨ σ u v) x y := by
  change Relation.EqvGen (fun u v : H ↦ ∃ η ∈ ({ρ, σ} : Set (AddRegularRel H)), η u v) x y ↔ _
  constructor
  · intro h
    induction h with
    | rel u v h =>
      rcases h with ⟨η, rfl | rfl, huv⟩
      · exact Relation.EqvGen.rel u v (Or.inl huv)
      · exact Relation.EqvGen.rel u v (Or.inr huv)
    | refl u => exact Relation.EqvGen.refl u
    | symm u v _ ih => exact Relation.EqvGen.symm u v ih
    | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans u v w ih₁ ih₂
  · intro h
    induction h with
    | rel u v h =>
      rcases h with huv | huv
      · exact Relation.EqvGen.rel u v ⟨ρ, Or.inl rfl, huv⟩
      · exact Relation.EqvGen.rel u v ⟨σ, Or.inr rfl, huv⟩
    | refl u => exact Relation.EqvGen.refl u
    | symm u v _ ih => exact Relation.EqvGen.symm u v ih
    | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans u v w ih₁ ih₂

end Basic

/-! #### Quotient Hypergroup Along a Regular Equivalence Relation -/

section QuotientHypergroup
variable {H : Type*} [AddMartyHypergroup H]

/-- Quotient carrier `H ⧸ ρ.toSetoid` modulo a regular equivalence relation `ρ`. -/
abbrev Quotient (ρ : AddRegularRel H) : Type _ := _root_.Quotient ρ.toSetoid

/-- Canonical projection `H → Quotient ρ`. -/
def mkQ (ρ : AddRegularRel H) (x : H) : Quotient ρ := _root_.Quotient.mk ρ.toSetoid x

/-- Surjectivity of `AddRegularRel.mkQ ρ`. -/
theorem mkQ_surjective (ρ : AddRegularRel H) : Function.Surjective (mkQ ρ) :=
  _root_.Quotient.mk_surjective

/-- Equivalence characterization `mkQ ρ x = mkQ ρ y ↔ ρ x y`. -/
@[simp, grind =] theorem mkQ_eq_mkQ_iff {ρ : AddRegularRel H} {x y : H} :
    mkQ ρ x = mkQ ρ y ↔ ρ x y := _root_.Quotient.eq

/-- Quotient hyperaddition on `Quotient ρ` sending `([x], [y])` to `mkQ ρ '' (x + y)`. -/
instance instHyperAdd (ρ : AddRegularRel H) : HyperAdd (Quotient ρ) where
  hadd := _root_.Quotient.lift₂
    (fun x y : H ↦ mkQ ρ '' HyperAdd.hadd x y) fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hbar := ρ.relSetBar_hadd hx hy
      ext q; simp only [Set.mem_image]; constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨v, hv, huv⟩ := hbar.1 u hu
        exact ⟨v, hv, (_root_.Quotient.sound huv).symm⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨u, hu, huv⟩ := hbar.2 v hv
        exact ⟨u, hu, _root_.Quotient.sound huv⟩

/-- Quotient hyperaddition on representatives: `hadd (mkQ ρ x) (mkQ ρ y) = mkQ ρ '' (x + y)`. -/
@[simp, grind =] theorem hadd_mkQ (ρ : AddRegularRel H) (x y : H) :
    HyperAdd.hadd (mkQ ρ x) (mkQ ρ y) = mkQ ρ '' HyperAdd.hadd x y := rfl

/-- Membership characterization for quotient hyperaddition along `ρ : AddRegularRel H`. -/
theorem mem_hadd_mkQ_iff {ρ : AddRegularRel H} {x y : H} {q : Quotient ρ} :
    q ∈ HyperAdd.hadd (mkQ ρ x) (mkQ ρ y) ↔ ∃ z ∈ HyperAdd.hadd x y, mkQ ρ z = q :=
  Set.mem_image _ _ _

/-- Quotient of an `AddMartyHypergroup` modulo a regular equivalence relation `ρ` is an
`AddMartyHypergroup` (Corsini's Corollary). -/
instance instAddMartyHypergroup (ρ : AddRegularRel H) : AddMartyHypergroup (Quotient ρ) where
  hadd_nonempty := _root_.Quotient.ind₂ fun x y ↦
    let ⟨z, hz⟩ := AddMartyHypergroup.hadd_nonempty x y; ⟨mkQ ρ z, z, hz, rfl⟩
  hadd_assoc q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ fun a b c ↦ by
    ext q; simp only [mem_haddRight_iff, mem_haddLeft_iff]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, z, hz, rfl⟩
      have hz' : z ∈ haddRight (HyperAdd.hadd a b) c := mem_haddRight_iff.mpr ⟨u, hu, hz⟩
      rw [AddMartyHypergroup.hadd_assoc] at hz'
      obtain ⟨v, hv, hzv⟩ := mem_haddLeft_iff.mp hz'
      exact ⟨mkQ ρ v, ⟨v, hv, rfl⟩, z, hzv, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, z, hz, rfl⟩
      have hz' : z ∈ haddLeft a (HyperAdd.hadd b c) := mem_haddLeft_iff.mpr ⟨v, hv, hz⟩
      rw [← AddMartyHypergroup.hadd_assoc] at hz'
      obtain ⟨u, hu, hzu⟩ := mem_haddRight_iff.mp hz'
      exact ⟨mkQ ρ u, ⟨u, hu, rfl⟩, z, hzu, rfl⟩
  reprod_left := _root_.Quotient.ind fun a ↦ Set.eq_univ_iff_forall.mpr <|
    _root_.Quotient.ind fun b ↦ by
      have hb : b ∈ haddLeft a Set.univ := by rw [AddMartyHypergroup.reprod_left]; trivial
      obtain ⟨x, _, hbx⟩ := mem_haddLeft_iff.mp hb
      exact mem_haddLeft_iff.mpr ⟨mkQ ρ x, Set.mem_univ _, b, hbx, rfl⟩
  reprod_right := _root_.Quotient.ind fun a ↦ Set.eq_univ_iff_forall.mpr <|
    _root_.Quotient.ind fun b ↦ by
      have hb : b ∈ haddRight Set.univ a := by rw [AddMartyHypergroup.reprod_right]; trivial
      obtain ⟨x, _, hbx⟩ := mem_haddRight_iff.mp hb
      exact mem_haddRight_iff.mpr ⟨mkQ ρ x, Set.mem_univ _, b, hbx, rfl⟩

end QuotientHypergroup

section QuotientCanonical
variable {H : Type*} [AddCanonicalHypergroup H]

/-- Every regular equivalence relation on a canonical hypergroup preserves negation:
`ρ x y → ρ (-x) (-y)`. -/
theorem neg_compat (ρ : AddRegularRel H) {x y : H} (hxy : ρ x y) : ρ (-x) (-y) := by
  obtain ⟨w, hw, h0w⟩ :=
    ((ρ.isRegular x y (-x) hxy).1).1 0 (Polygroup.zero_mem_hadd_neg x)
  have hnx : -x ∈ HyperAdd.hadd (-y) w := (Polygroup.mem_hadd_rev hw).2
  obtain ⟨u, hu, hnxu⟩ := ((ρ.isRegular 0 w (-y) h0w).2).2 (-x) hnx
  rw [Polygroup.hadd_zero, Set.mem_singleton_iff] at hu
  exact ρ.symm (hu ▸ hnxu)

/-- Zero element `mkQ ρ 0` on `Quotient ρ` for a canonical hypergroup `H`. -/
instance instZeroQuotient (ρ : AddRegularRel H) : Zero (Quotient ρ) := ⟨mkQ ρ 0⟩

/-- Class of `0` in `Quotient ρ`. -/
@[simp, grind =] theorem mkQ_zero (ρ : AddRegularRel H) : mkQ ρ 0 = 0 := rfl

/-- Negation `-mkQ ρ x = mkQ ρ (-x)` on `Quotient ρ` for a canonical hypergroup `H`. -/
instance instNegQuotient (ρ : AddRegularRel H) : Neg (Quotient ρ) where
  neg := _root_.Quotient.map (- ·) fun _ _ hxy ↦ ρ.neg_compat hxy

/-- Negation on representatives: `-mkQ ρ x = mkQ ρ (-x)`. -/
@[simp, grind =] theorem neg_mkQ (ρ : AddRegularRel H) (x : H) : -mkQ ρ x = mkQ ρ (-x) := rfl

/-- Quotient of an `AddCanonicalHypergroup` modulo a regular equivalence relation `ρ` is an
`AddCanonicalHypergroup`. -/
instance instAddCanonicalHypergroup (ρ : AddRegularRel H) :
    AddCanonicalHypergroup (Quotient ρ) where
  __ := instAddMartyHypergroup ρ
  zero_hadd := _root_.Quotient.ind fun x ↦ by
    change mkQ ρ '' HyperAdd.hadd 0 x = {mkQ ρ x}; simp
  hadd_zero := _root_.Quotient.ind fun x ↦ by
    change mkQ ρ '' HyperAdd.hadd x 0 = {mkQ ρ x}; simp
  mem_hadd_rev {q₁ q₂ q₃} hz := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ (fun x y z hz ↦ by
    rcases mem_hadd_mkQ_iff.mp hz with ⟨w, hw, hzw⟩
    have hw_rev := Polygroup.mem_hadd_rev hw
    have hz' : ρ z w := mkQ_eq_mkQ_iff.mp hzw.symm
    obtain ⟨u, hu, hxu⟩ := ((ρ.isRegular z w (-y) hz').1).2 x hw_rev.1
    obtain ⟨v, hv, hyv⟩ := ((ρ.isRegular z w (-x) hz').2).2 y hw_rev.2
    exact ⟨mem_hadd_mkQ_iff.mpr ⟨u, hu, mkQ_eq_mkQ_iff.mpr hxu⟩,
           mem_hadd_mkQ_iff.mpr ⟨v, hv, mkQ_eq_mkQ_iff.mpr hyv⟩⟩) hz
  hadd_comm := _root_.Quotient.ind₂ fun x y ↦ by
    change mkQ ρ '' HyperAdd.hadd x y = mkQ ρ '' HyperAdd.hadd y x
    rw [AddCanonicalHypergroup.hadd_comm]

/-- Canonical projection `mkHom ρ : HypergroupHom H (Quotient ρ)` is a good homomorphism. -/
def mkHom (ρ : AddRegularRel H) : HypergroupHom H (Quotient ρ) where
  toFun := mkQ ρ
  map_zero' := rfl
  image_hadd' _ _ := rfl

/-- Evaluation of `AddRegularRel.mkHom`. -/
@[simp, grind =] theorem mkHom_apply (ρ : AddRegularRel H) (x : H) : mkHom ρ x = mkQ ρ x := rfl

end QuotientCanonical
end AddRegularRel

/-! #### Strongly Regular Equivalence Relations and Quotient Groups -/

/-- A strongly regular equivalence relation on an additive Marty hypergroup `H`. -/
@[ext] structure AddStronglyRegularRel (H : Type*) [AddMartyHypergroup H] where
  /-- Underlying binary relation on `H`. -/
  r : H → H → Prop
  /-- Equivalence relation axioms. -/
  iseqv : Equivalence r
  /-- Strong regularity with respect to `HyperAdd.hadd`. -/
  isStronglyRegular' : Hyperop.IsStronglyRegularRel HyperAdd.hadd r

namespace AddStronglyRegularRel
section Basic
variable {H : Type*} [AddMartyHypergroup H]

/-- Coercion of `ρ : AddStronglyRegularRel H` to a binary predicate `H → H → Prop`. -/
instance instCoeFun : CoeFun (AddStronglyRegularRel H) (fun _ ↦ H → H → Prop) :=
  ⟨AddStronglyRegularRel.r⟩

/-- Reflexivity of `ρ : AddStronglyRegularRel H`. -/
theorem refl (ρ : AddStronglyRegularRel H) (x : H) : ρ x x := ρ.iseqv.refl x

/-- Symmetry of `ρ : AddStronglyRegularRel H`. -/
theorem symm (ρ : AddStronglyRegularRel H) {x y : H} (h : ρ x y) : ρ y x := ρ.iseqv.symm h

/-- Transitivity of `ρ : AddStronglyRegularRel H`. -/
theorem trans (ρ : AddStronglyRegularRel H) {x y z : H} (h₁ : ρ x y) (h₂ : ρ y z) : ρ x z :=
  ρ.iseqv.trans h₁ h₂

/-- Strong regularity property of `ρ : AddStronglyRegularRel H`. -/
theorem isStronglyRegular (ρ : AddStronglyRegularRel H) :
    Hyperop.IsStronglyRegularRel HyperAdd.hadd ρ := ρ.isStronglyRegular'

/-- Two-sided strong setwise compatibility `(a + c) \bar{\bar{ρ}} (b + d)`. -/
theorem relSetBarBar_hadd (ρ : AddStronglyRegularRel H) {a b c d : H} (hab : ρ a b) (hcd : ρ c d) :
    Hyperop.RelSetBarBar ρ (HyperAdd.hadd a c) (HyperAdd.hadd b d) :=
  ρ.isStronglyRegular.relSetBarBar_hop (r := ρ) AddMartyHypergroup.hadd_nonempty
    (fun _ _ _ h₁ h₂ ↦ ρ.iseqv.trans h₁ h₂) hab hcd

/-- Forgetful conversion from a strongly regular equivalence relation to `AddRegularRel H`. -/
def toAddRegularRel (ρ : AddStronglyRegularRel H) : AddRegularRel H where
  r := ρ.r
  iseqv := ρ.iseqv
  isRegular' := ρ.isStronglyRegular.isRegularRel AddMartyHypergroup.hadd_nonempty

/-- Associated `Setoid H` of `ρ : AddStronglyRegularRel H`. -/
def toSetoid (ρ : AddStronglyRegularRel H) : Setoid H := ⟨ρ.r, ρ.iseqv⟩

/-- Partial order on `AddStronglyRegularRel H` given by relation inclusion. -/
instance instPartialOrder : PartialOrder (AddStronglyRegularRel H) where
  le ρ σ := ∀ x y : H, ρ x y → σ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ x y h := h₂ x y (h₁ x y h)
  le_antisymm _ _ h₁ h₂ :=
    AddStronglyRegularRel.ext (funext₂ fun x y ↦ propext ⟨h₁ x y, h₂ x y⟩)

/-- Quotient carrier `H ⧸ ρ.toSetoid` modulo a strongly regular equivalence relation `ρ`. -/
abbrev Quotient (ρ : AddStronglyRegularRel H) : Type _ := _root_.Quotient ρ.toSetoid

/-- Canonical projection `H → Quotient ρ`. -/
def mkQ (ρ : AddStronglyRegularRel H) (x : H) : Quotient ρ := _root_.Quotient.mk ρ.toSetoid x

/-- Surjectivity of `AddStronglyRegularRel.mkQ ρ`. -/
theorem mkQ_surjective (ρ : AddStronglyRegularRel H) : Function.Surjective (mkQ ρ) :=
  _root_.Quotient.mk_surjective

/-- Equivalence characterization `mkQ ρ x = mkQ ρ y ↔ ρ x y`. -/
@[simp, grind =] theorem mkQ_eq_mkQ_iff {ρ : AddStronglyRegularRel H} {x y : H} :
    mkQ ρ x = mkQ ρ y ↔ ρ x y := _root_.Quotient.eq

/-- Every element in `HyperAdd.hadd x y` projects to the same class under `mkQ ρ`. -/
theorem mkQ_eq_of_mem_hadd (ρ : AddStronglyRegularRel H) {x y u v : H}
    (hu : u ∈ HyperAdd.hadd x y) (hv : v ∈ HyperAdd.hadd x y) : mkQ ρ u = mkQ ρ v :=
  mkQ_eq_mkQ_iff.mpr (ρ.relSetBarBar_hadd (ρ.refl x) (ρ.refl y) u hu v hv)

/-- Single-valued addition on `Quotient ρ` induced by `HyperAdd.hadd`. -/
noncomputable instance instAdd (ρ : AddStronglyRegularRel H) : Add (Quotient ρ) where
  add := _root_.Quotient.lift₂
    (fun x y : H ↦ mkQ ρ (AddMartyHypergroup.hadd_nonempty x y).choose)
    fun x₁ y₁ x₂ y₂ hx hy ↦ mkQ_eq_mkQ_iff.mpr <|
      ρ.relSetBarBar_hadd hx hy _ (AddMartyHypergroup.hadd_nonempty x₁ y₁).choose_spec
        _ (AddMartyHypergroup.hadd_nonempty x₂ y₂).choose_spec

/-- Compatibility of quotient addition with `HyperAdd.hadd`:
`z ∈ x + y → mkQ ρ x + mkQ ρ y = mkQ ρ z`. -/
theorem mkQ_add_mkQ_eq_of_mem (ρ : AddStronglyRegularRel H) {x y z : H}
    (hz : z ∈ HyperAdd.hadd x y) : mkQ ρ x + mkQ ρ y = mkQ ρ z :=
  ρ.mkQ_eq_of_mem_hadd (AddMartyHypergroup.hadd_nonempty x y).choose_spec hz

/-- `AddSemigroup` structure on `Quotient ρ`. -/
noncomputable instance instAddSemigroup (ρ : AddStronglyRegularRel H) :
    AddSemigroup (Quotient ρ) where
  add_assoc q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ fun a b c ↦ by
    change mkQ ρ a + mkQ ρ b + mkQ ρ c = mkQ ρ a + (mkQ ρ b + mkQ ρ c)
    obtain ⟨u, hu⟩ := AddMartyHypergroup.hadd_nonempty a b
    obtain ⟨z, hz⟩ := AddMartyHypergroup.hadd_nonempty u c
    have hz' : z ∈ haddLeft a (HyperAdd.hadd b c) := by
      rw [← AddMartyHypergroup.hadd_assoc]; exact mem_haddRight_iff.mpr ⟨u, hu, hz⟩
    obtain ⟨v, hv, hzv⟩ := mem_haddLeft_iff.mp hz'
    rw [ρ.mkQ_add_mkQ_eq_of_mem hu, ρ.mkQ_add_mkQ_eq_of_mem hz,
      ρ.mkQ_add_mkQ_eq_of_mem hv, ρ.mkQ_add_mkQ_eq_of_mem hzv]

/-- For a nonempty `AddMartyHypergroup H`, `Quotient ρ` carries a canonical `AddGroup` structure
for every strongly regular equivalence relation `ρ` (Corsini's Corollary). -/
noncomputable instance instAddGroup [Nonempty H] (ρ : AddStronglyRegularRel H) :
    AddGroup (Quotient ρ) := by
  classical
  have hdata : ∃ (e : Quotient ρ) (neg : Quotient ρ → Quotient ρ),
      (∀ x : Quotient ρ, e + x = x) ∧
      (∀ x : Quotient ρ, x + e = x) ∧
      (∀ x : Quotient ρ, neg x + x = e) := by
    let e₀ : H := Classical.arbitrary H
    have hleft_id : ∃ e : Quotient ρ, ∀ x : Quotient ρ, e + x = x := by
      have he₀ : e₀ ∈ haddRight Set.univ e₀ := by rw [AddMartyHypergroup.reprod_right]; trivial
      obtain ⟨e, _, he⟩ := mem_haddRight_iff.mp he₀
      refine ⟨mkQ ρ e, _root_.Quotient.ind fun x ↦ ?_⟩
      change mkQ ρ e + mkQ ρ x = mkQ ρ x
      have hx : x ∈ haddLeft e₀ Set.univ := by rw [AddMartyHypergroup.reprod_left]; trivial
      obtain ⟨y, _, hy⟩ := mem_haddLeft_iff.mp hx
      calc mkQ ρ e + mkQ ρ x = mkQ ρ e + (mkQ ρ e₀ + mkQ ρ y) := by
              rw [← ρ.mkQ_add_mkQ_eq_of_mem hy]
        _ = (mkQ ρ e + mkQ ρ e₀) + mkQ ρ y := ((instAddSemigroup ρ).add_assoc _ _ _).symm
        _ = mkQ ρ e₀ + mkQ ρ y := by rw [ρ.mkQ_add_mkQ_eq_of_mem he]
        _ = mkQ ρ x := ρ.mkQ_add_mkQ_eq_of_mem hy
    let e : Quotient ρ := hleft_id.choose
    have he_left : ∀ x : Quotient ρ, e + x = x := hleft_id.choose_spec
    have hleft_inv : ∀ x : Quotient ρ, ∃ y : Quotient ρ, y + x = e :=
      _root_.Quotient.ind fun x ↦ by
        change ∃ y : Quotient ρ, y + mkQ ρ x = e
        obtain ⟨eH, heH⟩ := _root_.Quotient.exists_rep e
        have hrep : eH ∈ haddRight Set.univ x := by rw [AddMartyHypergroup.reprod_right]; trivial
        obtain ⟨y, _, hy⟩ := mem_haddRight_iff.mp hrep
        exact ⟨mkQ ρ y, (ρ.mkQ_add_mkQ_eq_of_mem hy).trans heH⟩
    have he_right : ∀ x : Quotient ρ, x + e = x := fun x ↦ by
      obtain ⟨y, hy⟩ := hleft_inv x
      obtain ⟨z, hz⟩ := hleft_inv y
      calc x + e = e + (x + e) := (he_left _).symm
        _ = (z + y) + (x + e) := by rw [hz]
        _ = z + ((y + x) + e) := by simp only [(instAddSemigroup ρ).add_assoc]
        _ = z + (e + e) := by rw [hy]
        _ = z + e := by rw [he_left e]
        _ = z + (y + x) := by rw [hy]
        _ = (z + y) + x := ((instAddSemigroup ρ).add_assoc _ _ _).symm
        _ = e + x := by rw [hz]
        _ = x := he_left x
    exact ⟨e, fun x ↦ (hleft_inv x).choose, he_left, he_right, fun x ↦ (hleft_inv x).choose_spec⟩
  let _ : Zero (Quotient ρ) := ⟨hdata.choose⟩
  let _ : Neg (Quotient ρ) := ⟨hdata.choose_spec.choose⟩
  exact
    { add := (instAdd ρ).add
      add_assoc := (instAddSemigroup ρ).add_assoc
      zero := hdata.choose
      zero_add := hdata.choose_spec.choose_spec.1
      add_zero := hdata.choose_spec.choose_spec.2.1
      neg := hdata.choose_spec.choose
      neg_add_cancel := hdata.choose_spec.choose_spec.2.2
      nsmul := nsmulRec
      zsmul := zsmulRec }

/-- When `H` is nonempty and has commutative hyperaddition, `Quotient ρ` is an `AddCommGroup`. -/
@[instance_reducible] noncomputable def instAddCommGroup [Nonempty H] (ρ : AddStronglyRegularRel H)
    (hcomm : Hyperop.IsComm (HyperAdd.hadd (H := H))) : AddCommGroup (Quotient ρ) :=
  { toAddGroup := instAddGroup ρ
    add_comm := _root_.Quotient.ind₂ fun x y ↦ by
      change mkQ ρ x + mkQ ρ y = mkQ ρ y + mkQ ρ x
      obtain ⟨z, hz⟩ := AddMartyHypergroup.hadd_nonempty x y
      have hz' : z ∈ HyperAdd.hadd y x := hcomm y x ▸ hz
      rw [ρ.mkQ_add_mkQ_eq_of_mem hz, ρ.mkQ_add_mkQ_eq_of_mem hz'] }

end Basic
end AddStronglyRegularRel

/-! ### Section 3: Fundamental Relations $\beta^*$ and $\gamma^*$ -/

namespace Hyperop

section Fundamental
variable {H : Type*}

/-- Degree-$n$ fundamental relation $\beta_n$: $a \mathrel{\beta_n} b$ iff $a$ and $b$ both belong
to a common $n$-fold hypersum `hopList hop e l`. -/
def betaRelN (hop : H → H → Set H) (e : H) (n : ℕ) (a b : H) : Prop :=
  ∃ l : List H, l.length = n ∧ a ∈ hopList hop e l ∧ b ∈ hopList hop e l

/-- Fundamental relation $\beta = \bigcup_{n \ge 1} \beta_n$. -/
def betaRel (hop : H → H → Set H) (e : H) (a b : H) : Prop :=
  ∃ n ≥ 1, betaRelN hop e n a b

/-- Transitive closure $\beta^*$ of $\beta$ (smallest strongly regular relation on a hypergroup). -/
def betaStar (hop : H → H → Set H) (e : H) : H → H → Prop :=
  Relation.EqvGen (betaRel hop e)

/-- Degree-$n$ commutative fundamental relation $\gamma_n$: $a \mathrel{\gamma_n} b$ iff $a$
belongs to an $n$-fold hypersum of `l` and $b$ belongs to the hypersum of a permutation `l'` of
`l`. -/
def gammaRelN (hop : H → H → Set H) (e : H) (n : ℕ) (a b : H) : Prop :=
  ∃ l l' : List H, l.Perm l' ∧ l.length = n ∧ a ∈ hopList hop e l ∧ b ∈ hopList hop e l'

/-- Commutative fundamental relation $\gamma = \bigcup_{n \ge 1} \gamma_n$. -/
def gammaRel (hop : H → H → Set H) (e : H) (a b : H) : Prop :=
  ∃ n ≥ 1, gammaRelN hop e n a b

/-- Transitive closure $\gamma^*$ of $\gamma$ (smallest strongly regular relation with commutative
quotient). -/
def gammaStar (hop : H → H → Set H) (e : H) : H → H → Prop :=
  Relation.EqvGen (gammaRel hop e)

/-- Reflexivity of `betaRel hop e`. -/
theorem betaRel_refl (hop : H → H → Set H) (e x : H) : betaRel hop e x x :=
  ⟨1, le_rfl, [x], rfl, rfl, rfl⟩

/-- Symmetry of `betaRel hop e`. -/
theorem betaRel_symm {hop : H → H → Set H} {e a b : H} (h : betaRel hop e a b) :
    betaRel hop e b a :=
  let ⟨n, hn, l, hlen, ha, hb⟩ := h; ⟨n, hn, l, hlen, hb, ha⟩

/-- Every `betaRelN` relation implies `gammaRelN` via the trivial permutation `List.Perm.refl`. -/
theorem betaRelN.toGammaRelN {hop : H → H → Set H} {e : H} {n : ℕ} {a b : H}
    (h : betaRelN hop e n a b) : gammaRelN hop e n a b :=
  let ⟨l, hlen, ha, hb⟩ := h; ⟨l, l, List.Perm.refl l, hlen, ha, hb⟩

/-- Inclusion $\beta^* \le \gamma^*$. -/
theorem betaStar_le_gammaStar {hop : H → H → Set H} {e a b : H} (h : betaStar hop e a b) :
    gammaStar hop e a b := by
  induction h with
  | rel u v huv =>
    rcases huv with ⟨n, hn, huv'⟩
    exact Relation.EqvGen.rel u v ⟨n, hn, huv'.toGammaRelN⟩
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm u v ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans u v w ih₁ ih₂

end Fundamental
end Hyperop

namespace AddMartyHypergroup
section FundamentalTheorems
variable {H : Type*} [AddMartyHypergroup H]

private lemma haddList_cons_of_ne_nil (e x : H) {xs : List H} (hxs : xs ≠ []) :
    Hyperop.hopList HyperAdd.hadd e (x :: xs) =
      haddLeft x (Hyperop.hopList HyperAdd.hadd e xs) := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons y ys => rfl

private lemma haddList_append_of_ne_nil (e : H) {l₁ l₂ : List H}
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    Hyperop.hopList HyperAdd.hadd e (l₁ ++ l₂) =
      haddSet (Hyperop.hopList HyperAdd.hadd e l₁) (Hyperop.hopList HyperAdd.hadd e l₂) := by
  induction l₁ with
  | nil => exact absurd rfl hl₁
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.singleton_append, haddList_cons_of_ne_nil e x hl₂,
        Hyperop.hopList_singleton, haddSet_singleton_left]
    | cons y ys =>
      have hcons : y :: ys ≠ [] := List.cons_ne_nil _ _
      have happ : (y :: ys) ++ l₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hcons l₂
      rw [List.cons_append, haddList_cons_of_ne_nil e x happ,
        ih hcons, Hyperop.hopList_cons_cons, ← haddLeft_def, ← haddSet_singleton_left,
        ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

/-- Strong regularity of `Hyperop.betaStar HyperAdd.hadd e` on any `AddMartyHypergroup H`. -/
theorem betaStar_isStronglyRegularRel (e : H) :
    Hyperop.IsStronglyRegularRel HyperAdd.hadd (Hyperop.betaStar HyperAdd.hadd e) := by
  have hstep : ∀ a b x : H, Hyperop.betaRel HyperAdd.hadd e a b →
      Hyperop.RelSetBarBar (Hyperop.betaStar HyperAdd.hadd e)
        (HyperAdd.hadd a x) (HyperAdd.hadd b x) ∧
      Hyperop.RelSetBarBar (Hyperop.betaStar HyperAdd.hadd e)
        (HyperAdd.hadd x a) (HyperAdd.hadd x b) := by
    rintro a b x ⟨n, hn, l, hlen, ha, hb⟩
    have hl_ne : l ≠ [] := by intro h; simp [h] at hlen; omega
    refine ⟨fun u hu v hv ↦ Relation.EqvGen.rel u v
              ⟨n + 1, by omega, l ++ [x], by simp [hlen], ?_, ?_⟩,
            fun u hu v hv ↦ Relation.EqvGen.rel u v
              ⟨n + 1, by omega, x :: l, by simp [hlen], ?_, ?_⟩⟩
    · rw [haddList_append_of_ne_nil e hl_ne (List.cons_ne_nil x [])]
      exact mem_haddSet_iff.mpr ⟨a, ha, x, rfl, hu⟩
    · rw [haddList_append_of_ne_nil e hl_ne (List.cons_ne_nil x [])]
      exact mem_haddSet_iff.mpr ⟨b, hb, x, rfl, hv⟩
    · rw [haddList_cons_of_ne_nil e x hl_ne]
      exact mem_haddLeft_iff.mpr ⟨a, ha, hu⟩
    · rw [haddList_cons_of_ne_nil e x hl_ne]
      exact mem_haddLeft_iff.mpr ⟨b, hb, hv⟩
  have heqv := Relation.EqvGen.is_equivalence (Hyperop.betaRel HyperAdd.hadd e)
  intro a b x hab
  induction hab with
  | rel a b h => exact hstep a b x h
  | refl a =>
    refine ⟨fun u hu v hv ↦ Relation.EqvGen.rel u v ⟨2, by omega, [a, x], rfl, ?_, ?_⟩,
            fun u hu v hv ↦ Relation.EqvGen.rel u v ⟨2, by omega, [x, a], rfl, ?_, ?_⟩⟩
    · simpa [Hyperop.hopList_cons_cons, Hyperop.hopList_singleton, Hyperop.hopLeft_singleton]
        using hu
    · simpa [Hyperop.hopList_cons_cons, Hyperop.hopList_singleton, Hyperop.hopLeft_singleton]
        using hv
    · simpa [Hyperop.hopList_cons_cons, Hyperop.hopList_singleton, Hyperop.hopLeft_singleton]
        using hu
    · simpa [Hyperop.hopList_cons_cons, Hyperop.hopList_singleton, Hyperop.hopLeft_singleton]
        using hv
  | symm a b _ ih =>
    exact ⟨ih.1.symm (fun _ _ ↦ heqv.symm), ih.2.symm (fun _ _ ↦ heqv.symm)⟩
  | trans a b c _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans (r := Hyperop.betaStar HyperAdd.hadd e)
             (fun _ _ _ h₁ h₂ ↦ heqv.trans h₁ h₂) (AddMartyHypergroup.hadd_nonempty b x) ih₂.1,
           ih₁.2.trans (r := Hyperop.betaStar HyperAdd.hadd e)
             (fun _ _ _ h₁ h₂ ↦ heqv.trans h₁ h₂) (AddMartyHypergroup.hadd_nonempty x b) ih₂.2⟩

/-- Bundled `AddStronglyRegularRel` for $\beta^*$ on any `AddMartyHypergroup H`. -/
def betaStarRel (e : H) : AddStronglyRegularRel H where
  r := Hyperop.betaStar HyperAdd.hadd e
  iseqv := Relation.EqvGen.is_equivalence _
  isStronglyRegular' := betaStar_isStronglyRegularRel e

/-- Minimality of $\beta^*$: for every strongly regular equivalence relation `ρ`,
`betaStar e x y → ρ x y`. -/
theorem betaStar_le_of_isStronglyRegularRel (e : H) (ρ : AddStronglyRegularRel H)
    {x y : H} (h : Hyperop.betaStar HyperAdd.hadd e x y) : ρ x y := by
  have hlist : ∀ (l : List H), l ≠ [] →
      ∀ u ∈ Hyperop.hopList HyperAdd.hadd e l, ∀ v ∈ Hyperop.hopList HyperAdd.hadd e l,
        ρ u v := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons a xs ih =>
      intro _ u hu v hv
      cases xs with
      | nil =>
        rw [Hyperop.hopList_singleton, Set.mem_singleton_iff] at hu hv
        rw [hu, hv]; exact ρ.refl a
      | cons b ys =>
        rw [Hyperop.hopList_cons_cons, Hyperop.mem_hopLeft_iff] at hu hv
        rcases hu with ⟨u', hu', hu⟩
        rcases hv with ⟨v', hv', hv⟩
        exact ρ.relSetBarBar_hadd (ρ.refl a) (ih (List.cons_ne_nil b ys) u' hu' v' hv') u hu v hv
  induction h with
  | rel u v huv =>
    rcases huv with ⟨n, hn, l, hlen, hu, hv⟩
    have hl_ne : l ≠ [] := by intro h; simp [h] at hlen; omega
    exact hlist l hl_ne u hu v hv
  | refl u => exact ρ.refl u
  | symm u v _ ih => exact ρ.symm ih
  | trans u v w _ _ ih₁ ih₂ => exact ρ.trans ih₁ ih₂

/-- Strong regularity of `Hyperop.gammaStar HyperAdd.hadd e` on any `AddMartyHypergroup H`. -/
theorem gammaStar_isStronglyRegularRel (e : H) :
    Hyperop.IsStronglyRegularRel HyperAdd.hadd (Hyperop.gammaStar HyperAdd.hadd e) := by
  have hstep : ∀ a b x : H, Hyperop.gammaRel HyperAdd.hadd e a b →
      Hyperop.RelSetBarBar (Hyperop.gammaStar HyperAdd.hadd e)
        (HyperAdd.hadd a x) (HyperAdd.hadd b x) ∧
      Hyperop.RelSetBarBar (Hyperop.gammaStar HyperAdd.hadd e)
        (HyperAdd.hadd x a) (HyperAdd.hadd x b) := by
    rintro a b x ⟨n, hn, l, l', hperm, hlen, ha, hb⟩
    have hl_ne : l ≠ [] := by intro h; simp [h] at hlen; omega
    have hl'_ne : l' ≠ [] := by
      intro h; have hlen' := hperm.length_eq; rw [h, List.length_nil] at hlen'; omega
    refine ⟨fun u hu v hv ↦ Relation.EqvGen.rel u v
              ⟨n + 1, by omega, l ++ [x], l' ++ [x], hperm.append_right [x],
               by simp [hlen], ?_, ?_⟩,
            fun u hu v hv ↦ Relation.EqvGen.rel u v
              ⟨n + 1, by omega, x :: l, x :: l', hperm.cons x, by simp [hlen], ?_, ?_⟩⟩
    · rw [haddList_append_of_ne_nil e hl_ne (List.cons_ne_nil x [])]
      exact mem_haddSet_iff.mpr ⟨a, ha, x, rfl, hu⟩
    · rw [haddList_append_of_ne_nil e hl'_ne (List.cons_ne_nil x [])]
      exact mem_haddSet_iff.mpr ⟨b, hb, x, rfl, hv⟩
    · rw [haddList_cons_of_ne_nil e x hl_ne]
      exact mem_haddLeft_iff.mpr ⟨a, ha, hu⟩
    · rw [haddList_cons_of_ne_nil e x hl'_ne]
      exact mem_haddLeft_iff.mpr ⟨b, hb, hv⟩
  have heqv := Relation.EqvGen.is_equivalence (Hyperop.gammaRel HyperAdd.hadd e)
  intro a b x hab
  induction hab with
  | rel a b h => exact hstep a b x h
  | refl a =>
    exact ⟨fun u hu v hv ↦ Hyperop.betaStar_le_gammaStar
            ((betaStar_isStronglyRegularRel e a a x (Relation.EqvGen.refl a)).1 u hu v hv),
           fun u hu v hv ↦ Hyperop.betaStar_le_gammaStar
            ((betaStar_isStronglyRegularRel e a a x (Relation.EqvGen.refl a)).2 u hu v hv)⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm (fun _ _ ↦ heqv.symm), ih.2.symm (fun _ _ ↦ heqv.symm)⟩
  | trans a b c _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans (r := Hyperop.gammaStar HyperAdd.hadd e)
             (fun _ _ _ h₁ h₂ ↦ heqv.trans h₁ h₂) (AddMartyHypergroup.hadd_nonempty b x) ih₂.1,
           ih₁.2.trans (r := Hyperop.gammaStar HyperAdd.hadd e)
             (fun _ _ _ h₁ h₂ ↦ heqv.trans h₁ h₂) (AddMartyHypergroup.hadd_nonempty x b) ih₂.2⟩

/-- Bundled `AddStronglyRegularRel` for $\gamma^*$ on any `AddMartyHypergroup H`. -/
def gammaStarRel (e : H) : AddStronglyRegularRel H where
  r := Hyperop.gammaStar HyperAdd.hadd e
  iseqv := Relation.EqvGen.is_equivalence _
  isStronglyRegular' := gammaStar_isStronglyRegularRel e

/-- Commutativity of $\gamma^*$: for every $a \in x + y$ and $b \in y + x$,
`gammaStar e a b` holds, making the quotient `AddStronglyRegularRel.Quotient (gammaStarRel e)` an
`AddCommGroup`. -/
theorem gammaStar_comm (e x y : H) {a b : H}
    (ha : a ∈ HyperAdd.hadd x y) (hb : b ∈ HyperAdd.hadd y x) :
    Hyperop.gammaStar HyperAdd.hadd e a b :=
  Relation.EqvGen.rel a b ⟨2, by omega, [x, y], [y, x], List.Perm.swap y x [], rfl,
    by simpa [Hyperop.hopList_cons_cons, Hyperop.hopList_singleton, Hyperop.hopLeft_singleton]
      using ha,
    by simpa [Hyperop.hopList_cons_cons, Hyperop.hopList_singleton, Hyperop.hopLeft_singleton]
      using hb⟩

/-- Quotient `AddCommGroup` structure on `AddStronglyRegularRel.Quotient (gammaStarRel e)`. -/
@[instance_reducible] noncomputable def gammaStarCommGroup [Nonempty H] (e : H) :
    AddCommGroup (AddStronglyRegularRel.Quotient (gammaStarRel e)) :=
  { toAddGroup := AddStronglyRegularRel.instAddGroup (gammaStarRel e)
    add_comm := _root_.Quotient.ind₂ fun x y ↦ by
      change (gammaStarRel e).mkQ x + (gammaStarRel e).mkQ y =
        (gammaStarRel e).mkQ y + (gammaStarRel e).mkQ x
      obtain ⟨a, ha⟩ := AddMartyHypergroup.hadd_nonempty x y
      obtain ⟨b, hb⟩ := AddMartyHypergroup.hadd_nonempty y x
      rw [(gammaStarRel e).mkQ_add_mkQ_eq_of_mem ha, (gammaStarRel e).mkQ_add_mkQ_eq_of_mem hb]
      exact _root_.Quotient.sound (gammaStar_comm e x y ha hb) }

private theorem eval_hopList_eq_sum {G : Type*} [AddCommMonoid G]
    (f : H → G) (hf : ∀ x y z : H, z ∈ HyperAdd.hadd x y → f x + f y = f z)
    (e : H) (l : List H) (hl : l ≠ []) (u : H) (hu : u ∈ Hyperop.hopList HyperAdd.hadd e l) :
    f u = (l.map f).sum := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons a xs ih =>
    cases xs with
    | nil =>
      rw [Hyperop.hopList_singleton, Set.mem_singleton_iff] at hu
      simp [hu]
    | cons b ys =>
      rw [Hyperop.hopList_cons_cons, Hyperop.mem_hopLeft_iff] at hu
      rcases hu with ⟨v, hv, hu⟩
      rw [← hf a v u hu, ih (List.cons_ne_nil b ys) v hv]
      simp [List.sum_cons]

/-- Minimality of $\gamma^*$: if `ρ : AddStronglyRegularRel H` has commutative quotient
(`∀ x y a b, a ∈ x + y → b ∈ y + x → ρ a b`), then `gammaStar e x y → ρ x y`. -/
theorem gammaStar_le_of_comm [Nonempty H] (e : H) (ρ : AddStronglyRegularRel H)
    (hcomm : ∀ x y a b : H, a ∈ HyperAdd.hadd x y → b ∈ HyperAdd.hadd y x → ρ a b)
    {x y : H} (h : Hyperop.gammaStar HyperAdd.hadd e x y) : ρ x y := by
  let instCG : AddCommGroup (AddStronglyRegularRel.Quotient ρ) :=
    { toAddGroup := AddStronglyRegularRel.instAddGroup ρ
      add_comm := _root_.Quotient.ind₂ fun u v ↦ by
        change ρ.mkQ u + ρ.mkQ v = ρ.mkQ v + ρ.mkQ u
        obtain ⟨a, ha⟩ := AddMartyHypergroup.hadd_nonempty u v
        obtain ⟨b, hb⟩ := AddMartyHypergroup.hadd_nonempty v u
        rw [ρ.mkQ_add_mkQ_eq_of_mem ha, ρ.mkQ_add_mkQ_eq_of_mem hb]
        exact _root_.Quotient.sound (hcomm u v a b ha hb) }
  have hf : ∀ u v w : H, w ∈ HyperAdd.hadd u v → ρ.mkQ u + ρ.mkQ v = ρ.mkQ w :=
    fun _ _ _ hw ↦ ρ.mkQ_add_mkQ_eq_of_mem hw
  induction h with
  | rel u v huv =>
    rcases huv with ⟨n, hn, l, l', hperm, hlen, hu, hv⟩
    have hl_ne : l ≠ [] := by intro h; simp [h] at hlen; omega
    have hl'_ne : l' ≠ [] := by
      intro h; have hlen' := hperm.length_eq; rw [h, List.length_nil] at hlen'; omega
    apply AddStronglyRegularRel.mkQ_eq_mkQ_iff.mp
    rw [@eval_hopList_eq_sum H _ (AddStronglyRegularRel.Quotient ρ) instCG.toAddCommMonoid
          ρ.mkQ hf e l hl_ne u hu,
        @eval_hopList_eq_sum H _ (AddStronglyRegularRel.Quotient ρ) instCG.toAddCommMonoid
          ρ.mkQ hf e l' hl'_ne v hv]
    exact @List.Perm.sum_eq _ instCG.toAddCommMonoid _ _ (hperm.map ρ.mkQ)
  | refl u => exact ρ.refl u
  | symm u v _ ih => exact ρ.symm ih
  | trans u v w _ _ ih₁ ih₂ => exact ρ.trans ih₁ ih₂

end FundamentalTheorems
end AddMartyHypergroup

/-! #### Preservation of $\beta^*$ and $\gamma^*$ under Inclusion Homomorphisms -/

namespace HypergroupInclHom
section Preservation
variable {H K : Type*} [AddMartyHypergroup H] [Zero H] [AddMartyHypergroup K] [Zero K]

private theorem mem_hopList_map (f : HypergroupInclHom H K) (l : List H) :
    ∀ x ∈ Hyperop.hopList HyperAdd.hadd (0 : H) l,
      f x ∈ Hyperop.hopList HyperAdd.hadd (0 : K) (l.map f) := by
  induction l with
  | nil =>
    intro x hx
    rw [Hyperop.hopList_nil, Set.mem_singleton_iff] at hx
    subst hx; simp
  | cons a xs ih =>
    intro x hx
    cases xs with
    | nil =>
      rw [Hyperop.hopList_singleton, Set.mem_singleton_iff] at hx
      subst hx; simp
    | cons b ys =>
      rw [Hyperop.hopList_cons_cons, Hyperop.mem_hopLeft_iff] at hx
      rcases hx with ⟨u, hu, hx⟩
      simp only [List.map_cons, Hyperop.hopList_cons_cons, Hyperop.mem_hopLeft_iff]
      exact ⟨f u, ih u hu, f.mem_hadd_map hx⟩

/-- Inclusion homomorphisms preserve $\beta^*$. -/
theorem betaStar_map (f : HypergroupInclHom H K) {x y : H}
    (h : Hyperop.betaStar HyperAdd.hadd (0 : H) x y) :
    Hyperop.betaStar HyperAdd.hadd (0 : K) (f x) (f y) := by
  induction h with
  | rel u v huv =>
    rcases huv with ⟨n, hn, l, hlen, hu, hv⟩
    exact Relation.EqvGen.rel (f u) (f v)
      ⟨n, hn, l.map f, by simp [hlen], mem_hopList_map f l u hu, mem_hopList_map f l v hv⟩
  | refl u => exact Relation.EqvGen.refl (f u)
  | symm u v _ ih => exact Relation.EqvGen.symm (f u) (f v) ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans (f u) (f v) (f w) ih₁ ih₂

/-- Inclusion homomorphisms preserve $\gamma^*$. -/
theorem gammaStar_map (f : HypergroupInclHom H K) {x y : H}
    (h : Hyperop.gammaStar HyperAdd.hadd (0 : H) x y) :
    Hyperop.gammaStar HyperAdd.hadd (0 : K) (f x) (f y) := by
  induction h with
  | rel u v huv =>
    rcases huv with ⟨n, hn, l, l', hperm, hlen, hu, hv⟩
    exact Relation.EqvGen.rel (f u) (f v)
      ⟨n, hn, l.map f, l'.map f, hperm.map f, by simp [hlen],
       mem_hopList_map f l u hu, mem_hopList_map f l' v hv⟩
  | refl u => exact Relation.EqvGen.refl (f u)
  | symm u v _ ih => exact Relation.EqvGen.symm (f u) (f v) ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans (f u) (f v) (f w) ih₁ ih₂

end Preservation
end HypergroupInclHom

end
