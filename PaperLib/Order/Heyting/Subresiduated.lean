/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Heyting.Brouwerian
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Sublattice

/-!
# Subresiduated Lattices

This module formalizes Epstein--Horn's variety of subresiduated lattices (`SubresiduatedLattice`),
their equational and order-theoretic calculus (including the modal box $\square a := \top
\Rightarrow a$, the nested implication laws of Castiglioni--Fernández--Mallea--San Martín, and
pseudocomplementation $a^* := a \Rightarrow \bot$ with dense elements), the exact equivalence with
the pair presentation $(A, D)$ via the designated bounded sublattice `residuatedSublattice A`,
canonical bridges from `HeytingAlgebra`, `BooleanAlgebra`, and `IsHeytingLattice`, closure under
binary and indexed Cartesian products, morphisms and isomorphisms (`SubresiduatedHom`,
`SubresiduatedHomClass`, `SubresiduatedEquiv`), and a four-element non-Heyting witness on
`Bool × Bool`. All definitions and proofs are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `SubresiduatedLattice`: Typeclass of bounded distributive lattices equipped with strict
  implication `srimp` ($a \Rightarrow b$) satisfying the Epstein--Horn identities.
- `SubresiduatedLattice.residuatedSublattice`, `SubresiduatedLattice.ofSublattice`: The
  designated bounded sublattice $D_A = \{x \in A \mid (\top \Rightarrow x) = x\}$ and the pair
  constructor from a top-containing sublattice admitting relative pseudocomplements in `D`.
- `SubresiduatedLattice.pcompl`, `SubresiduatedLattice.denseSet`: Pseudocomplementation
  $a^* := a \Rightarrow \bot$ and the set of dense elements $\{a \in A \mid a^* = \bot\}$.
- `HeytingAlgebra.toSubresiduatedLattice`, `BooleanAlgebra.toSubresiduatedLattice`,
  `SubresiduatedLattice.IsHeyting`, `SubresiduatedLattice.IsHeyting.toHeytingAlgebra`,
  `SubresiduatedLattice.prod`, `SubresiduatedLattice.pi`: Canonical bridges and product closures.
- `SubresiduatedHom`, `SubresiduatedHomClass`, `SubresiduatedEquiv`: Morphisms and
  isomorphisms preserving bounded lattice operations and strict implication.
- `SubresiduatedLattice.twoElemSublattice`, `SubresiduatedLattice.boolProdTwo`: Four-element
  non-Heyting witness on `Bool × Bool`.

## Main results

- `SubresiduatedLattice.ext`: Order-and-implication extensionality for `SubresiduatedLattice`.
- `SubresiduatedLattice.srimp_anti_left`, `SubresiduatedLattice.srimp_mono_right`,
  `SubresiduatedLattice.srimp_top`, `SubresiduatedLattice.bot_srimp`,
  `SubresiduatedLattice.srimp_eq_top_of_le`, `SubresiduatedLattice.inf_le_of_le_srimp`,
  `SubresiduatedLattice.top_srimp_le`, `SubresiduatedLattice.top_srimp_srimp`,
  `SubresiduatedLattice.top_srimp_anti_le`, `SubresiduatedLattice.top_srimp_le_srimp_inf`,
  `SubresiduatedLattice.srimp_srimp_le`, `SubresiduatedLattice.top_srimp_srimp_comm`: Equational
  and modal-box calculus of strict implication.
- `SubresiduatedLattice.mem_residuatedSublattice_iff`,
  `SubresiduatedLattice.residuatedSublattice_eq_range`, `SubresiduatedLattice.le_srimp_iff_of_mem`,
  `SubresiduatedLattice.ofSublattice_residuatedSublattice_eq`: Characterization of the
  designated sublattice and round-trip recovery.
- `SubresiduatedLattice.inf_pcompl_self`, `SubresiduatedLattice.pcompl_sup`,
  `SubresiduatedLattice.pcompl_le_srimp`, `SubresiduatedLattice.srimp_eq_pcompl_of_inf_eq_bot`,
  `SubresiduatedLattice.pcompl_sup_pcompl_self`,
  `SubresiduatedLattice.mem_denseSet_iff_exists_sup_pcompl`: Pseudocomplement and dense-element
  identities.
- `SubresiduatedLattice.isHeyting_iff_top_srimp_eq`,
  `SubresiduatedLattice.IsHeyting.isHeytingLattice`,
  `SubresiduatedLattice.IsHeyting.heytingImp_eq_srimp`,
  `SubresiduatedLattice.IsHeyting.toHeytingAlgebra_himp`,
  `SubresiduatedLattice.IsHeyting.toHeytingAlgebra_compl`,
  `HeytingAlgebra.isHeyting_toSubresiduatedLattice`: Exact correspondence with Heyting algebras.
- `SubresiduatedLattice.not_isHeyting_boolProdTwo`,
  `SubresiduatedLattice.not_inf_closed_denseSet_boolProdTwo`: Separation from Heyting algebras
  and failure of meet-closure on dense elements.

## Implementation notes

Deliberately, the conversions `HeytingAlgebra.toSubresiduatedLattice`,
`BooleanAlgebra.toSubresiduatedLattice`, `SubresiduatedLattice.IsHeyting.toHeytingAlgebra`,
`SubresiduatedLattice.prod`, and `SubresiduatedLattice.pi` are `@[instance_reducible]` definitions
rather than global instances so they never create typeclass diamonds with `HeytingAlgebra`,
`BooleanAlgebra`, `IsHeytingLattice`, or custom subresiduated structures on the same carrier.

## References

- G. Epstein and A. Horn, *Logics Which Are Characterized by Subresiduated Lattices*,
  Math. Logic Quart. **22** (1976), 199--210 (`doi:10.1002/malq.19760220128`).
- S. A. Celani, A. L. Nagy, and H. J. San Martín, *Dualities for subresiduated lattices*,
  Algebra Universalis **82** (2021), Paper No. 59 (`doi:10.1007/s00012-021-00752-3`).
- L. Esakia, *Heyting Algebras: Duality Theory*, Trends in Logic, Springer, Cham, 2019
  (`doi:10.1007/978-3-030-12096-2`).
- J. L. Castiglioni, V. Fernández, H. Mallea, and H. J. San Martín, nested implication
  identities in subresiduated lattices.
-/

public section

/-! ### Definition and order-implication extensionality -/

/-- A **subresiduated lattice** is a bounded distributive lattice equipped with a binary strict
implication `srimp` ($a \Rightarrow b$) satisfying the Epstein--Horn identities. -/
class SubresiduatedLattice (A : Type*) extends DistribLattice A, BoundedOrder A where
  /-- The binary strict implication $a \Rightarrow b$. -/
  srimp : A → A → A
  /-- Left-join distributivity:
  $(a \vee b) \Rightarrow c = (a \Rightarrow c) \wedge (b \Rightarrow c)$. -/
  sup_srimp : ∀ a b c : A, srimp (a ⊔ b) c = srimp a c ⊓ srimp b c
  /-- Right-meet distributivity:
  $c \Rightarrow (a \wedge b) = (c \Rightarrow a) \wedge (c \Rightarrow b)$. -/
  srimp_inf : ∀ a b c : A, srimp c (a ⊓ b) = srimp c a ⊓ srimp c b
  /-- Transitivity inequality: $(a \Rightarrow b) \wedge (b \Rightarrow c) \le a \Rightarrow c$. -/
  srimp_trans_le : ∀ a b c : A, srimp a b ⊓ srimp b c ≤ srimp a c
  /-- Reflexivity: $a \Rightarrow a = \top$. -/
  srimp_self : ∀ a : A, srimp a a = ⊤
  /-- Modus ponens inequality: $a \wedge (a \Rightarrow b) \le b$. -/
  inf_srimp_le : ∀ a b : A, a ⊓ srimp a b ≤ b
  /-- Weakening inequality: $a \Rightarrow b \le c \Rightarrow (a \Rightarrow b)$. -/
  srimp_le_srimp : ∀ a b c : A, srimp a b ≤ srimp c (srimp a b)

namespace SubresiduatedLattice

/-- Scoped notation for strict implication `SubresiduatedLattice.srimp`. -/
scoped infixr:60 " ⇨ₛᵣ " => SubresiduatedLattice.srimp

attribute [simp, grind =] srimp_self

/-- Two `SubresiduatedLattice` structures on the same carrier coincide whenever their underlying
order relations and strict implications agree pointwise. -/
@[ext]
theorem ext {A : Type*} :
    ∀ {S₁ S₂ : SubresiduatedLattice A},
      (∀ x y : A, @LE.le A S₁.toLE x y ↔ @LE.le A S₂.toLE x y) →
      (∀ x y : A, S₁.srimp x y = S₂.srimp x y) → S₁ = S₂
  | { toDistribLattice := { toLattice := l₁, le_sup_inf := _ }, toBoundedOrder := b₁,
      srimp := f₁, sup_srimp := _, srimp_inf := _, srimp_trans_le := _,
      srimp_self := _, inf_srimp_le := _, srimp_le_srimp := _ },
    { toDistribLattice := { toLattice := l₂, le_sup_inf := _ }, toBoundedOrder := b₂,
      srimp := f₂, sup_srimp := _, srimp_inf := _, srimp_trans_le := _,
      srimp_self := _, inf_srimp_le := _, srimp_le_srimp := _ }, hle, hsrimp => by
    have hl : l₁ = l₂ := Lattice.ext hle
    subst hl
    have hb : b₁ = b₂ :=
      @Subsingleton.elim _ (@BoundedOrder.instSubsingleton A l₁.toPartialOrder) b₁ b₂
    subst hb
    have hf : f₁ = f₂ := funext fun x ↦ funext fun y ↦ hsrimp x y
    subst hf
    rfl

/-! ### Equational and order-theoretic calculus -/

section Calculus

variable {A : Type*} [SubresiduatedLattice A]

/-- Commuted modus ponens inequality: $(a \Rightarrow b) \wedge a \le b$. -/
theorem srimp_inf_self (a b : A) : srimp a b ⊓ a ≤ b := by
  rw [inf_comm]
  exact inf_srimp_le a b

/-- Antitonicity of strict implication in its first argument. -/
theorem srimp_anti_left {a₁ a₂ : A} (h : a₁ ≤ a₂) (b : A) : srimp a₂ b ≤ srimp a₁ b := by
  have hsup : a₁ ⊔ a₂ = a₂ := sup_of_le_right h
  rw [← hsup, sup_srimp]
  exact inf_le_left

/-- Monotonicity of strict implication in its second argument. -/
theorem srimp_mono_right (a : A) {b₁ b₂ : A} (h : b₁ ≤ b₂) : srimp a b₁ ≤ srimp a b₂ := by
  have hinf : b₁ ⊓ b₂ = b₁ := inf_of_le_left h
  rw [← hinf, srimp_inf b₁ b₂ a]
  exact inf_le_right

/-- Implication into $\top$ equals $\top$: $a \Rightarrow \top = \top$. -/
@[simp, grind =]
theorem srimp_top (a : A) : srimp a ⊤ = ⊤ :=
  top_unique ((srimp_self ⊤).symm.trans_le (srimp_anti_left le_top ⊤))

/-- Implication from $\bot$ equals $\top$: $\bot \Rightarrow a = \top$. -/
@[simp, grind =]
theorem bot_srimp (a : A) : srimp ⊥ a = ⊤ :=
  top_unique ((srimp_self ⊥).symm.trans_le (srimp_mono_right ⊥ bot_le))

/-- Order comparison implies top strict implication: if $a \le b$ then $a \Rightarrow b = \top$. -/
theorem srimp_eq_top_of_le {a b : A} (h : a ≤ b) : srimp a b = ⊤ :=
  top_unique ((srimp_self b).symm.trans_le (srimp_anti_left h b))

/-- Quasi-identity of subresiduated lattices: if $a \le b \Rightarrow c$ then $a \wedge b \le c$. -/
theorem inf_le_of_le_srimp {a b c : A} (h : a ≤ srimp b c) : a ⊓ b ≤ c :=
  (inf_le_inf_right b h).trans (srimp_inf_self b c)

/-- Modal box deflation: $\top \Rightarrow a \le a$. -/
theorem top_srimp_le (a : A) : srimp ⊤ a ≤ a := by
  have h := inf_srimp_le (⊤ : A) a
  rwa [top_inf_eq] at h

/-- Strict implications are fixed by $\top \Rightarrow (-)$:
$\top \Rightarrow (a \Rightarrow b) = a \Rightarrow b$. -/
@[simp, grind =]
theorem top_srimp_srimp (a b : A) : srimp ⊤ (srimp a b) = srimp a b :=
  le_antisymm (top_srimp_le (srimp a b)) (srimp_le_srimp a b ⊤)

/-- Modal box preserves bottom: $\top \Rightarrow \bot = \bot$. -/
@[simp, grind =]
theorem top_srimp_bot : srimp (⊤ : A) ⊥ = ⊥ :=
  le_bot_iff.mp (top_srimp_le ⊥)

/-- Modal box lies below any implication with the same consequent:
$\top \Rightarrow b \le a \Rightarrow b$. -/
theorem top_srimp_anti_le (a b : A) : srimp ⊤ b ≤ srimp a b :=
  srimp_anti_left le_top b

/-- Weakening into a meet: $\top \Rightarrow b \le a \Rightarrow (a \wedge b)$. -/
theorem top_srimp_le_srimp_inf (a b : A) : srimp ⊤ b ≤ srimp a (a ⊓ b) := by
  rw [srimp_inf, srimp_self, top_inf_eq]
  exact top_srimp_anti_le a b

/-! ### Designated bounded sublattice and pair characterization -/

variable (A) in
/-- The designated bounded sublattice $D_A = \{x \in A \mid (\top \Rightarrow x) = x\}$ of
residuated elements in a subresiduated lattice `A`. -/
@[expose]
def residuatedSublattice : Sublattice A where
  carrier := {x : A | srimp ⊤ x = x}
  supClosed' x hx y hy := by
    apply le_antisymm (top_srimp_le (x ⊔ y))
    calc
      x ⊔ y = srimp ⊤ x ⊔ srimp ⊤ y := by rw [hx, hy]
      _ ≤ srimp ⊤ (x ⊔ y) :=
        sup_le (srimp_mono_right ⊤ le_sup_left) (srimp_mono_right ⊤ le_sup_right)
  infClosed' x hx y hy := by
    change srimp ⊤ (x ⊓ y) = x ⊓ y
    rw [srimp_inf, hx, hy]

/-- Membership characterization for `residuatedSublattice A`. -/
@[simp, grind =]
theorem mem_residuatedSublattice_iff {x : A} : x ∈ residuatedSublattice A ↔ srimp ⊤ x = x :=
  Iff.rfl

/-- Bottom belongs to `residuatedSublattice A`. -/
theorem bot_mem_residuatedSublattice : (⊥ : A) ∈ residuatedSublattice A :=
  top_srimp_bot

/-- Top belongs to `residuatedSublattice A`. -/
theorem top_mem_residuatedSublattice : (⊤ : A) ∈ residuatedSublattice A :=
  srimp_self ⊤

/-- Every strict implication $a \Rightarrow b$ belongs to `residuatedSublattice A`. -/
theorem srimp_mem_residuatedSublattice (a b : A) : srimp a b ∈ residuatedSublattice A :=
  top_srimp_srimp a b

variable (A) in
/-- The underlying set of `residuatedSublattice A` equals the image of `srimp ⊤`. -/
theorem residuatedSublattice_eq_range :
    (residuatedSublattice A : Set A) = Set.range (srimp (⊤ : A)) := by
  ext x
  simp only [SetLike.mem_coe, mem_residuatedSublattice_iff, Set.mem_range]
  exact ⟨fun hx ↦ ⟨x, hx⟩, fun ⟨y, hy⟩ ↦ by rw [← hy, top_srimp_srimp]⟩

/-- Relative residuation on `residuatedSublattice A`: for $d \in D_A$, $d \le a \Rightarrow b$
if and only if $a \wedge d \le b$. -/
theorem le_srimp_iff_of_mem {a b d : A} (hd : d ∈ residuatedSublattice A) :
    d ≤ srimp a b ↔ a ⊓ d ≤ b := by
  constructor
  · intro h
    rw [inf_comm]
    exact inf_le_of_le_srimp h
  · intro h
    have hd_eq : srimp ⊤ d = d := hd
    calc
      d = srimp ⊤ d := hd_eq.symm
      _ ≤ srimp a (a ⊓ d) := top_srimp_le_srimp_inf a d
      _ ≤ srimp a b := srimp_mono_right a h

/-- Left-distributivity inequality for strict implication:
$a \Rightarrow (b \Rightarrow c) \le (a \Rightarrow b) \Rightarrow (a \Rightarrow c)$. -/
theorem srimp_srimp_le (a b c : A) :
    srimp a (srimp b c) ≤ srimp (srimp a b) (srimp a c) := by
  rw [le_srimp_iff_of_mem (srimp_mem_residuatedSublattice a (srimp b c))]
  rw [← srimp_inf]
  exact srimp_mono_right a (inf_srimp_le b c)

/-- Commutation of modal box antecedents:
$(\top \Rightarrow a) \Rightarrow ((\top \Rightarrow b) \Rightarrow c) =
(\top \Rightarrow b) \Rightarrow ((\top \Rightarrow a) \Rightarrow c)$. -/
theorem top_srimp_srimp_comm (a b c : A) :
    srimp (srimp ⊤ a) (srimp (srimp ⊤ b) c) = srimp (srimp ⊤ b) (srimp (srimp ⊤ a) c) := by
  suffices h : ∀ u v : A,
      srimp (srimp ⊤ u) (srimp (srimp ⊤ v) c) ≤ srimp (srimp ⊤ v) (srimp (srimp ⊤ u) c) from
    le_antisymm (h a b) (h b a)
  intro u v
  set x := srimp (srimp ⊤ u) (srimp (srimp ⊤ v) c)
  have hx : x ∈ residuatedSublattice A := srimp_mem_residuatedSublattice _ _
  have hv : srimp ⊤ v ∈ residuatedSublattice A := srimp_mem_residuatedSublattice ⊤ v
  rw [le_srimp_iff_of_mem hx, le_srimp_iff_of_mem ((residuatedSublattice A).inf_mem hv hx)]
  calc
    srimp ⊤ u ⊓ (srimp ⊤ v ⊓ x) = srimp ⊤ v ⊓ (srimp ⊤ u ⊓ x) := inf_left_comm _ _ _
    _ ≤ srimp ⊤ v ⊓ srimp (srimp ⊤ v) c := inf_le_inf_left _ (inf_srimp_le (srimp ⊤ u) _)
    _ ≤ c := inf_srimp_le (srimp ⊤ v) c

/-! ### Pseudocomplementation and dense elements -/

/-- The pseudocomplement $a^* := a \Rightarrow \bot$ in a subresiduated lattice. -/
@[expose]
def pcompl (a : A) : A :=
  srimp a ⊥

/-- Definitional unfolding of `SubresiduatedLattice.pcompl`. -/
theorem pcompl_def (a : A) : pcompl a = srimp a ⊥ :=
  rfl

/-- Meet of an element with its pseudocomplement is bottom: $a \wedge a^* = \bot$. -/
@[simp, grind =]
theorem inf_pcompl_self (a : A) : a ⊓ pcompl a = ⊥ :=
  le_bot_iff.mp (inf_srimp_le a ⊥)

/-- Meet of a pseudocomplement with the element is bottom: $a^* \wedge a = \bot$. -/
@[simp, grind =]
theorem pcompl_inf_self (a : A) : pcompl a ⊓ a = ⊥ := by
  rw [inf_comm, inf_pcompl_self]

/-- Bottom pseudocomplement is top: $\bot^* = \top$. -/
@[simp, grind =]
theorem pcompl_bot : pcompl (⊥ : A) = ⊤ :=
  srimp_self ⊥

/-- Top pseudocomplement is bottom: $\top^* = \bot$. -/
@[simp, grind =]
theorem pcompl_top : pcompl (⊤ : A) = ⊥ :=
  le_bot_iff.mp (top_srimp_le ⊥)

/-- Antitonicity of `pcompl`. -/
theorem pcompl_anti {a b : A} (h : a ≤ b) : pcompl b ≤ pcompl a :=
  srimp_anti_left h ⊥

/-- De Morgan join law for `pcompl`: $(a \vee b)^* = a^* \wedge b^*$. -/
@[simp, grind =]
theorem pcompl_sup (a b : A) : pcompl (a ⊔ b) = pcompl a ⊓ pcompl b :=
  sup_srimp a b ⊥

/-- Pseudocomplement lies below any strict implication with the same antecedent:
$a^* \le a \Rightarrow b$. -/
theorem pcompl_le_srimp (a b : A) : pcompl a ≤ srimp a b :=
  srimp_mono_right a bot_le

/-- Disjoint elements satisfy $d \Rightarrow c = d^*$. -/
theorem srimp_eq_pcompl_of_inf_eq_bot {c d : A} (h : c ⊓ d = ⊥) : srimp d c = pcompl d := by
  calc
    srimp d c = srimp d c ⊓ srimp d d := by rw [srimp_self, inf_top_eq]
    _ = srimp d (c ⊓ d) := (srimp_inf c d d).symm
    _ = pcompl d := by rw [h, pcompl_def]

/-- Vanishing of $(a \vee a^*)^*$ in a subresiduated lattice. -/
@[grind =]
theorem pcompl_sup_pcompl_self (a : A) : pcompl (a ⊔ pcompl a) = ⊥ := by
  rw [pcompl_sup, inf_pcompl_self]

variable (A) in
/-- The set $\mathrm{De}(A) = \{a \in A \mid a^* = \bot\}$ of dense elements of `A`. -/
@[expose]
def denseSet : Set A :=
  {a : A | pcompl a = ⊥}

/-- Membership characterization for `SubresiduatedLattice.denseSet`. -/
@[simp, grind =]
theorem mem_denseSet_iff {a : A} : a ∈ denseSet A ↔ pcompl a = ⊥ :=
  Iff.rfl

/-- Characterization of dense elements as elements of the form $b \vee b^*$. -/
theorem mem_denseSet_iff_exists_sup_pcompl {a : A} :
    a ∈ denseSet A ↔ ∃ b : A, a = b ⊔ pcompl b := by
  constructor
  · intro ha
    exact ⟨a, by rw [mem_denseSet_iff.mp ha, sup_bot_eq]⟩
  · rintro ⟨b, rfl⟩
    exact pcompl_sup_pcompl_self b

end Calculus

/-! ### Pair constructor from a bounded sublattice -/

section OfSublattice

/-- In any sublattice satisfying the relative pseudocomplement condition, `⊥ ∈ D` holds
automatically by specializing `(a, b) = (⊤, ⊥)`. -/
theorem bot_mem_of_forall_relPCompl {A : Type*} [DistribLattice A] [BoundedOrder A]
    (D : Sublattice A) (hmax : ∀ a b : A, ∃ d ∈ D, ∀ x ∈ D, x ≤ d ↔ a ⊓ x ≤ b) :
    (⊥ : A) ∈ D := by
  obtain ⟨d, hdD, hd⟩ := hmax ⊤ ⊥
  have hd_le : d ≤ ⊥ := by
    have h := (hd d hdD).mp le_rfl
    rwa [top_inf_eq] at h
  rw [le_bot_iff.mp hd_le] at hdD
  exact hdD

/-- Construct a `SubresiduatedLattice` from a bounded distributive lattice `A` and a top-containing
sublattice `D` in which every pair `(a, b)` admits a relative pseudocomplement in `D` (`⊥ ∈ D`
follows automatically). -/
@[expose, instance_reducible]
noncomputable def ofSublattice {A : Type*} [DistribLattice A] [BoundedOrder A]
    (D : Sublattice A) (htop : (⊤ : A) ∈ D)
    (hmax : ∀ a b : A, ∃ d ∈ D, ∀ x ∈ D, x ≤ d ↔ a ⊓ x ≤ b) :
    SubresiduatedLattice A :=
  let imp : A → A → A := fun a b ↦ (hmax a b).choose
  have himp_mem : ∀ a b : A, imp a b ∈ D := fun a b ↦ (hmax a b).choose_spec.1
  have himp_iff : ∀ (a b : A) {x : A}, x ∈ D → (x ≤ imp a b ↔ a ⊓ x ≤ b) :=
    fun a b _ hx ↦ (hmax a b).choose_spec.2 _ hx
  { __ := ‹DistribLattice A›
    __ := ‹BoundedOrder A›
    srimp := imp
    sup_srimp := fun a b c ↦ by
      have h1 : imp (a ⊔ b) c ∈ D := himp_mem (a ⊔ b) c
      have h2 : imp a c ⊓ imp b c ∈ D := D.inf_mem (himp_mem a c) (himp_mem b c)
      apply le_antisymm
      · rw [le_inf_iff]
        refine ⟨(himp_iff a c h1).mpr ?_, (himp_iff b c h1).mpr ?_⟩
        · exact (inf_le_inf_right _ le_sup_left).trans ((himp_iff (a ⊔ b) c h1).mp le_rfl)
        · exact (inf_le_inf_right _ le_sup_right).trans ((himp_iff (a ⊔ b) c h1).mp le_rfl)
      · rw [himp_iff (a ⊔ b) c h2, inf_sup_right, sup_le_iff]
        exact ⟨(inf_le_inf_left a inf_le_left).trans ((himp_iff a c (himp_mem a c)).mp le_rfl),
          (inf_le_inf_left b inf_le_right).trans ((himp_iff b c (himp_mem b c)).mp le_rfl)⟩
    srimp_inf := fun a b c ↦ by
      have h1 : imp c (a ⊓ b) ∈ D := himp_mem c (a ⊓ b)
      have h2 : imp c a ⊓ imp c b ∈ D := D.inf_mem (himp_mem c a) (himp_mem c b)
      apply le_antisymm
      · rw [le_inf_iff]
        exact ⟨(himp_iff c a h1).mpr (((himp_iff c (a ⊓ b) h1).mp le_rfl).trans inf_le_left),
          (himp_iff c b h1).mpr (((himp_iff c (a ⊓ b) h1).mp le_rfl).trans inf_le_right)⟩
      · rw [himp_iff c (a ⊓ b) h2, le_inf_iff]
        exact ⟨(inf_le_inf_left c inf_le_left).trans ((himp_iff c a (himp_mem c a)).mp le_rfl),
          (inf_le_inf_left c inf_le_right).trans ((himp_iff c b (himp_mem c b)).mp le_rfl)⟩
    srimp_trans_le := fun a b c ↦ by
      have h12 : imp a b ⊓ imp b c ∈ D := D.inf_mem (himp_mem a b) (himp_mem b c)
      rw [himp_iff a c h12]
      calc
        a ⊓ (imp a b ⊓ imp b c) = (a ⊓ imp a b) ⊓ imp b c := (inf_assoc _ _ _).symm
        _ ≤ b ⊓ imp b c := inf_le_inf_right _ ((himp_iff a b (himp_mem a b)).mp le_rfl)
        _ ≤ c := (himp_iff b c (himp_mem b c)).mp le_rfl
    srimp_self := fun a ↦ top_unique ((himp_iff a a htop).mpr inf_le_left)
    inf_srimp_le := fun a b ↦ (himp_iff a b (himp_mem a b)).mp le_rfl
    srimp_le_srimp := fun a b c ↦ (himp_iff c (imp a b) (himp_mem a b)).mpr inf_le_right }

/-- Evaluation of `srimp` in `SubresiduatedLattice.ofSublattice` via its defining universal
property on `D`. -/
theorem ofSublattice_le_srimp_iff {A : Type*} [DistribLattice A] [BoundedOrder A]
    (D : Sublattice A) (htop : (⊤ : A) ∈ D)
    (hmax : ∀ a b : A, ∃ d ∈ D, ∀ x ∈ D, x ≤ d ↔ a ⊓ x ≤ b)
    (a b : A) {x : A} (hx : x ∈ D) :
    x ≤ @srimp A (ofSublattice D htop hmax) a b ↔ a ⊓ x ≤ b :=
  (hmax a b).choose_spec.2 x hx

/-- Every strict implication in `SubresiduatedLattice.ofSublattice` belongs to `D`. -/
theorem ofSublattice_srimp_mem {A : Type*} [DistribLattice A] [BoundedOrder A]
    (D : Sublattice A) (htop : (⊤ : A) ∈ D)
    (hmax : ∀ a b : A, ∃ d ∈ D, ∀ x ∈ D, x ≤ d ↔ a ⊓ x ≤ b) (a b : A) :
    @srimp A (ofSublattice D htop hmax) a b ∈ D :=
  (hmax a b).choose_spec.1

/-- The designated sublattice of `SubresiduatedLattice.ofSublattice D ...` recovers `D`. -/
theorem ofSublattice_residuatedSublattice_eq {A : Type*} [DistribLattice A] [BoundedOrder A]
    (D : Sublattice A) (htop : (⊤ : A) ∈ D)
    (hmax : ∀ a b : A, ∃ d ∈ D, ∀ x ∈ D, x ≤ d ↔ a ⊓ x ≤ b) :
    @residuatedSublattice A (ofSublattice D htop hmax) = D := by
  let _ := ofSublattice D htop hmax
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_residuatedSublattice_iff]
  constructor
  · intro hx
    rw [← hx]
    exact ofSublattice_srimp_mem D htop hmax ⊤ x
  · intro hx
    exact le_antisymm (top_srimp_le x)
      ((ofSublattice_le_srimp_iff D htop hmax ⊤ x hx).mpr inf_le_right)

end OfSublattice

end SubresiduatedLattice

/-! ### Canonical bridges from Heyting and Boolean algebras, and products -/

/-- Every `HeytingAlgebra` carries a canonical `SubresiduatedLattice` structure with `srimp = (⇨)`,
sharing the underlying bounded distributive lattice definitionally. -/
@[expose, instance_reducible]
def HeytingAlgebra.toSubresiduatedLattice (A : Type*) [HeytingAlgebra A] :
    SubresiduatedLattice A where
  __ := ‹HeytingAlgebra A›.toDistribLattice
  __ := ‹HeytingAlgebra A›.toBoundedOrder
  srimp := (· ⇨ ·)
  sup_srimp := sup_himp_distrib
  srimp_inf a b c := himp_inf_distrib c a b
  srimp_trans_le a b c := by
    rw [le_himp_iff]
    calc
      (a ⇨ b) ⊓ (b ⇨ c) ⊓ a = ((a ⇨ b) ⊓ a) ⊓ (b ⇨ c) := inf_right_comm _ _ _
      _ ≤ b ⊓ (b ⇨ c) := inf_le_inf_right _ himp_inf_le
      _ ≤ c := inf_himp_le
  srimp_self _ := himp_self
  inf_srimp_le _ _ := inf_himp_le
  srimp_le_srimp _ _ _ := le_himp

/-- Evaluation of strict implication in `HeytingAlgebra.toSubresiduatedLattice`. -/
@[simp, grind =]
theorem HeytingAlgebra.toSubresiduatedLattice_srimp {A : Type*} [HeytingAlgebra A] (a b : A) :
    @SubresiduatedLattice.srimp A (HeytingAlgebra.toSubresiduatedLattice A) a b = a ⇨ b :=
  rfl

/-- Every `BooleanAlgebra` carries a canonical `SubresiduatedLattice` structure via its underlying
`HeytingAlgebra`. -/
@[expose, instance_reducible]
def BooleanAlgebra.toSubresiduatedLattice (A : Type*) [BooleanAlgebra A] :
    SubresiduatedLattice A :=
  HeytingAlgebra.toSubresiduatedLattice A

/-- Evaluation of strict implication in `BooleanAlgebra.toSubresiduatedLattice`. -/
@[simp, grind =]
theorem BooleanAlgebra.toSubresiduatedLattice_srimp {A : Type*} [BooleanAlgebra A] (a b : A) :
    @SubresiduatedLattice.srimp A (BooleanAlgebra.toSubresiduatedLattice A) a b = a ⇨ b :=
  rfl

namespace SubresiduatedLattice

/-- A subresiduated lattice is Heyting if and only if $\top \Rightarrow a = a$ for all $a \in A$. -/
@[expose]
def IsHeyting (A : Type*) [SubresiduatedLattice A] : Prop :=
  ∀ a : A, srimp ⊤ a = a

/-- Characterization of `SubresiduatedLattice.IsHeyting`. -/
theorem isHeyting_iff_top_srimp_eq {A : Type*} [SubresiduatedLattice A] :
    IsHeyting A ↔ ∀ a : A, srimp ⊤ a = a :=
  Iff.rfl

/-- Every Heyting subresiduated lattice is a canonical `IsHeytingLattice` (with `heytingImp`
agreeing with `srimp`). -/
theorem IsHeyting.isHeytingLattice {A : Type*} [SubresiduatedLattice A] (h : IsHeyting A) :
    IsHeytingLattice A where
  exists_himp a b := ⟨srimp a b, fun x ↦ (le_srimp_iff_of_mem (h x)).trans (by rw [inf_comm])⟩

/-- Under `SubresiduatedLattice.IsHeyting`, canonical `heytingImp` coincides with `srimp`. -/
@[simp, grind =]
theorem IsHeyting.heytingImp_eq_srimp {A : Type*} [SubresiduatedLattice A] (h : IsHeyting A)
    (a b : A) :
    @heytingImp A _ _ h.isHeytingLattice a b = srimp a b := by
  let _ := h.isHeytingLattice
  exact (eq_heytingImp_iff.mpr fun x ↦ (le_srimp_iff_of_mem (h x)).trans (by rw [inf_comm])).symm

/-- Canonical `HeytingAlgebra` structure induced by `SubresiduatedLattice.IsHeyting`, factored
through `IsHeytingLattice.toHeytingAlgebra` from `PaperLib.Order.Heyting.Brouwerian`. -/
@[expose, instance_reducible]
noncomputable def IsHeyting.toHeytingAlgebra {A : Type*} [SubresiduatedLattice A]
    (h : IsHeyting A) : HeytingAlgebra A :=
  @IsHeytingLattice.toHeytingAlgebra A _ _ h.isHeytingLattice

/-- Heyting implication in `IsHeyting.toHeytingAlgebra` agrees with `srimp`. -/
@[simp, grind =]
theorem IsHeyting.toHeytingAlgebra_himp {A : Type*} [SubresiduatedLattice A] (h : IsHeyting A)
    (a b : A) :
    @HImp.himp A h.toHeytingAlgebra.toHImp a b = srimp a b :=
  h.heytingImp_eq_srimp a b

/-- Heyting pseudocomplement in `IsHeyting.toHeytingAlgebra` agrees with `pcompl`. -/
@[simp, grind =]
theorem IsHeyting.toHeytingAlgebra_compl {A : Type*} [SubresiduatedLattice A] (h : IsHeyting A)
    (a : A) :
    @Compl.compl A h.toHeytingAlgebra.toCompl a = pcompl a :=
  h.heytingImp_eq_srimp a ⊥

end SubresiduatedLattice

/-- Every `HeytingAlgebra` satisfies `SubresiduatedLattice.IsHeyting` when viewed as a
subresiduated lattice. -/
theorem HeytingAlgebra.isHeyting_toSubresiduatedLattice (A : Type*) [HeytingAlgebra A] :
    @SubresiduatedLattice.IsHeyting A (HeytingAlgebra.toSubresiduatedLattice A) :=
  fun _ ↦ top_himp

namespace SubresiduatedLattice

/-- Binary Cartesian product of subresiduated lattices. -/
@[expose, instance_reducible]
def prod (A B : Type*) [SubresiduatedLattice A] [SubresiduatedLattice B] :
    SubresiduatedLattice (A × B) where
  srimp x y := (srimp x.1 y.1, srimp x.2 y.2)
  sup_srimp x y z := Prod.ext (sup_srimp x.1 y.1 z.1) (sup_srimp x.2 y.2 z.2)
  srimp_inf x y z := Prod.ext (srimp_inf x.1 y.1 z.1) (srimp_inf x.2 y.2 z.2)
  srimp_trans_le x y z :=
    ⟨srimp_trans_le x.1 y.1 z.1, srimp_trans_le x.2 y.2 z.2⟩
  srimp_self x := Prod.ext (srimp_self x.1) (srimp_self x.2)
  inf_srimp_le x y := ⟨inf_srimp_le x.1 y.1, inf_srimp_le x.2 y.2⟩
  srimp_le_srimp x y z := ⟨srimp_le_srimp x.1 y.1 z.1, srimp_le_srimp x.2 y.2 z.2⟩

/-- First coordinate of strict implication in `SubresiduatedLattice.prod`. -/
@[simp]
theorem fst_prod_srimp {A B : Type*} [SubresiduatedLattice A] [SubresiduatedLattice B]
    (x y : A × B) : (@srimp (A × B) (prod A B) x y).1 = srimp x.1 y.1 :=
  rfl

/-- Second coordinate of strict implication in `SubresiduatedLattice.prod`. -/
@[simp]
theorem snd_prod_srimp {A B : Type*} [SubresiduatedLattice A] [SubresiduatedLattice B]
    (x y : A × B) : (@srimp (A × B) (prod A B) x y).2 = srimp x.2 y.2 :=
  rfl

/-- Indexed Cartesian product of subresiduated lattices. -/
@[expose, instance_reducible]
def pi {ι : Type*} (A : ι → Type*) [∀ i, SubresiduatedLattice (A i)] :
    SubresiduatedLattice (∀ i, A i) where
  srimp x y i := srimp (x i) (y i)
  sup_srimp x y z := funext fun i ↦ sup_srimp (x i) (y i) (z i)
  srimp_inf x y z := funext fun i ↦ srimp_inf (x i) (y i) (z i)
  srimp_trans_le x y z i := srimp_trans_le (x i) (y i) (z i)
  srimp_self x := funext fun i ↦ srimp_self (x i)
  inf_srimp_le x y i := inf_srimp_le (x i) (y i)
  srimp_le_srimp x y z i := srimp_le_srimp (x i) (y i) (z i)

/-- Coordinate evaluation of strict implication in `SubresiduatedLattice.pi`. -/
@[simp]
theorem pi_srimp_apply {ι : Type*} {A : ι → Type*} [∀ i, SubresiduatedLattice (A i)]
    (x y : ∀ i, A i) (i : ι) : (@srimp (∀ i, A i) (pi A) x y) i = srimp (x i) (y i) :=
  rfl

end SubresiduatedLattice

/-! ### Morphisms and isomorphisms -/

section Hom

/-- A **subresiduated lattice homomorphism** is a bounded lattice homomorphism preserving
`srimp`. -/
structure SubresiduatedHom (A B : Type*) [SubresiduatedLattice A] [SubresiduatedLattice B] extends
    BoundedLatticeHom A B where
  /-- Preservation of `SubresiduatedLattice.srimp`. -/
  protected map_srimp' : ∀ a b : A,
    toFun (SubresiduatedLattice.srimp a b) = SubresiduatedLattice.srimp (toFun a) (toFun b)

/-- `SubresiduatedHomClass F A B` asserts that `F` is a type of subresiduated lattice
homomorphisms. -/
class SubresiduatedHomClass (F A B : Type*) [SubresiduatedLattice A] [SubresiduatedLattice B]
    [FunLike F A B] : Prop extends BoundedLatticeHomClass F A B where
  /-- Preservation of `SubresiduatedLattice.srimp`. -/
  map_srimp (f : F) : ∀ a b : A,
    f (SubresiduatedLattice.srimp a b) = SubresiduatedLattice.srimp (f a) (f b)

namespace SubresiduatedHom

variable {A B C : Type*} [SubresiduatedLattice A] [SubresiduatedLattice B]
  [SubresiduatedLattice C]

instance instFunLike : FunLike (SubresiduatedHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    congr 1
    exact DFunLike.coe_injective h

@[expose]
instance instSubresiduatedHomClass : SubresiduatedHomClass (SubresiduatedHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_srimp f := f.map_srimp'

/-- Extensionality for `SubresiduatedHom`. -/
@[ext]
theorem ext {f g : SubresiduatedHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `BoundedLatticeHom`. -/
@[simp]
theorem coe_toBoundedLatticeHom (f : SubresiduatedHom A B) :
    (f.toBoundedLatticeHom : A → B) = f :=
  rfl

/-- Coercion from `SubresiduatedHom.mk`. -/
@[simp]
theorem coe_mk (f : BoundedLatticeHom A B)
    (hf : ∀ a b : A,
      f (SubresiduatedLattice.srimp a b) = SubresiduatedLattice.srimp (f a) (f b)) :
    (⟨f, hf⟩ : SubresiduatedHom A B) = (f : A → B) :=
  rfl

variable (A) in
/-- Identity subresiduated lattice homomorphism. -/
@[expose]
def id : SubresiduatedHom A A where
  __ := BoundedLatticeHom.id A
  map_srimp' _ _ := rfl

/-- Evaluation of `SubresiduatedHom.id`. -/
@[simp]
theorem coe_id : (id A : A → A) = fun x ↦ x :=
  rfl

/-- Composition of subresiduated lattice homomorphisms. -/
@[expose]
def comp (g : SubresiduatedHom B C) (f : SubresiduatedHom A B) : SubresiduatedHom A C where
  __ := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_srimp' a b := by
    change g (f (SubresiduatedLattice.srimp a b)) =
      SubresiduatedLattice.srimp (g (f a)) (g (f b))
    rw [SubresiduatedHomClass.map_srimp, SubresiduatedHomClass.map_srimp]

/-- Coercion of a composition of subresiduated homomorphisms. -/
@[simp]
theorem coe_comp (g : SubresiduatedHom B C) (f : SubresiduatedHom A B) :
    (g.comp f : A → C) = g ∘ f :=
  rfl

/-- Associativity of composition for `SubresiduatedHom`. -/
@[simp]
theorem comp_assoc {D : Type*} [SubresiduatedLattice D] (h : SubresiduatedHom C D)
    (g : SubresiduatedHom B C) (f : SubresiduatedHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Left identity of composition for `SubresiduatedHom`. -/
@[simp]
theorem id_comp (f : SubresiduatedHom A B) : (id B).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity of composition for `SubresiduatedHom`. -/
@[simp]
theorem comp_id (f : SubresiduatedHom A B) : f.comp (id A) = f :=
  ext fun _ ↦ rfl

end SubresiduatedHom

/-- Subresiduated lattice homomorphisms preserve pseudocomplements. -/
@[simp]
theorem SubresiduatedHomClass.map_pcompl {F A B : Type*} [SubresiduatedLattice A]
    [SubresiduatedLattice B] [FunLike F A B] [SubresiduatedHomClass F A B] (f : F) (a : A) :
    f (SubresiduatedLattice.pcompl a) = SubresiduatedLattice.pcompl (f a) := by
  rw [SubresiduatedLattice.pcompl_def, SubresiduatedLattice.pcompl_def,
    SubresiduatedHomClass.map_srimp, map_bot]

/-- A **subresiduated lattice isomorphism** is an order isomorphism preserving `srimp`. -/
structure SubresiduatedEquiv (A B : Type*) [SubresiduatedLattice A] [SubresiduatedLattice B] extends
    A ≃o B where
  /-- Preservation of `SubresiduatedLattice.srimp`. -/
  protected map_srimp' : ∀ a b : A,
    toFun (SubresiduatedLattice.srimp a b) = SubresiduatedLattice.srimp (toFun a) (toFun b)

namespace SubresiduatedEquiv

variable {A B C : Type*} [SubresiduatedLattice A] [SubresiduatedLattice B]
  [SubresiduatedLattice C]

instance instEquivLike : EquivLike (SubresiduatedEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₁
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₂
    congr

@[expose]
instance instOrderIsoClass : OrderIsoClass (SubresiduatedEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

@[expose]
instance instSubresiduatedHomClass : SubresiduatedHomClass (SubresiduatedEquiv A B) A B where
  map_sup e := SupHomClass.map_sup e
  map_inf e := InfHomClass.map_inf e
  map_top e := BoundedLatticeHomClass.map_top e
  map_bot e := BoundedLatticeHomClass.map_bot e
  map_srimp e := e.map_srimp'

/-- Extensionality for `SubresiduatedEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : SubresiduatedEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `SubresiduatedHom` of a `SubresiduatedEquiv`. -/
@[expose]
def toSubresiduatedHom (e : SubresiduatedEquiv A B) : SubresiduatedHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_srimp' := e.map_srimp'

/-- Coercion to `SubresiduatedHom` agrees pointwise. -/
@[simp]
theorem coe_toSubresiduatedHom (e : SubresiduatedEquiv A B) :
    (e.toSubresiduatedHom : A → B) = e :=
  rfl

variable (A) in
/-- Identity isomorphism of a subresiduated lattice. -/
@[expose]
def refl : SubresiduatedEquiv A A where
  __ := OrderIso.refl A
  map_srimp' _ _ := rfl

/-- Evaluation of `SubresiduatedEquiv.refl`. -/
@[simp]
theorem coe_refl : (refl A : A → A) = fun x ↦ x :=
  rfl

/-- Inverse of a subresiduated lattice isomorphism. -/
@[expose]
def symm (e : SubresiduatedEquiv A B) : SubresiduatedEquiv B A where
  __ := e.toRelIso.symm
  map_srimp' a b := by
    apply e.injective
    have ha : e (e.toRelIso.symm a) = a := e.right_inv a
    have hb : e (e.toRelIso.symm b) = b := e.right_inv b
    have hab : e (e.toRelIso.symm (SubresiduatedLattice.srimp a b)) =
        SubresiduatedLattice.srimp a b := e.right_inv _
    calc
      e (e.toRelIso.symm (SubresiduatedLattice.srimp a b)) = SubresiduatedLattice.srimp a b := hab
      _ = SubresiduatedLattice.srimp (e (e.toRelIso.symm a)) (e (e.toRelIso.symm b)) := by
        rw [ha, hb]
      _ = e (SubresiduatedLattice.srimp (e.toRelIso.symm a) (e.toRelIso.symm b)) :=
        (SubresiduatedHomClass.map_srimp e _ _).symm

/-- Left cancellation `e.symm (e x) = x`. -/
@[simp]
theorem symm_apply_apply (e : SubresiduatedEquiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x

/-- Right cancellation `e (e.symm y) = y`. -/
@[simp]
theorem apply_symm_apply (e : SubresiduatedEquiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of subresiduated lattice isomorphisms. -/
@[expose]
def trans (e₁ : SubresiduatedEquiv A B) (e₂ : SubresiduatedEquiv B C) :
    SubresiduatedEquiv A C where
  __ := e₁.toRelIso.trans e₂.toRelIso
  map_srimp' a b := by
    change e₂ (e₁ (SubresiduatedLattice.srimp a b)) =
      SubresiduatedLattice.srimp (e₂ (e₁ a)) (e₂ (e₁ b))
    rw [SubresiduatedHomClass.map_srimp, SubresiduatedHomClass.map_srimp]

/-- Coercion of `SubresiduatedEquiv.trans`. -/
@[simp]
theorem coe_trans (e₁ : SubresiduatedEquiv A B) (e₂ : SubresiduatedEquiv B C) :
    (e₁.trans e₂ : A → C) = e₂ ∘ e₁ :=
  rfl

end SubresiduatedEquiv

end Hom

/-! ### Four-element non-Heyting witness -/

namespace SubresiduatedLattice

/-- The two-element bounded sublattice `{(false, false), (true, true)}` of `Bool × Bool`. -/
@[expose]
def twoElemSublattice : Sublattice (Bool × Bool) where
  carrier := {x : Bool × Bool | x = ⊥ ∨ x = ⊤}
  supClosed' x hx y hy := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  infClosed' x hx y hy := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- The four-element Boolean lattice `Bool × Bool` equipped with the two-element residuated
sublattice `{(false, false), (true, true)}`, forming a non-Heyting subresiduated lattice. -/
@[expose, instance_reducible]
noncomputable def boolProdTwo : SubresiduatedLattice (Bool × Bool) :=
  ofSublattice twoElemSublattice (Or.inr rfl) fun a b ↦ by
    classical
    refine ⟨if a ≤ b then ⊤ else ⊥, ?_, fun x hx ↦ ?_⟩
    · split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases hx with rfl | rfl <;> split_ifs with hab <;> simp_all

/-- Evaluation of strict implication in `SubresiduatedLattice.boolProdTwo`. -/
@[simp]
theorem boolProdTwo_srimp (a b : Bool × Bool) :
    @srimp (Bool × Bool) boolProdTwo a b = if a ≤ b then ⊤ else ⊥ := by
  let _ := boolProdTwo
  have hmem : @srimp (Bool × Bool) boolProdTwo a b ∈ twoElemSublattice :=
    ofSublattice_srimp_mem twoElemSublattice (Or.inr rfl) _ a b
  rcases hmem with hbot | htop
  · rw [hbot]
    split_ifs with hab
    · exfalso
      have htop_le : (⊤ : Bool × Bool) ≤ @srimp (Bool × Bool) boolProdTwo a b :=
        (ofSublattice_le_srimp_iff twoElemSublattice (Or.inr rfl) _ a b
          (Or.inr rfl)).mpr (by simpa using hab)
      rw [hbot] at htop_le
      exact absurd htop_le (by decide)
    · rfl
  · rw [htop]
    split_ifs with hab
    · rfl
    · exfalso
      have hle : a ≤ b := by
        have hinf := (ofSublattice_le_srimp_iff twoElemSublattice (Or.inr rfl) _ a b
          (Or.inr rfl)).mp htop.ge
        simpa using hinf
      exact hab hle

/-- `SubresiduatedLattice.boolProdTwo` is not a Heyting subresiduated lattice:
$\top \Rightarrow (\top, \bot) = \bot \ne (\top, \bot)$. -/
theorem not_isHeyting_boolProdTwo : ¬ @IsHeyting (Bool × Bool) boolProdTwo := by
  intro h
  have h1 := h (true, false)
  rw [boolProdTwo_srimp] at h1
  revert h1
  decide

/-- The dense elements of `SubresiduatedLattice.boolProdTwo` are not closed under meet:
`(true, false)` and `(false, true)` are dense, whereas their meet `(false, false)` is not. -/
theorem not_inf_closed_denseSet_boolProdTwo :
    ¬ InfClosed (@denseSet (Bool × Bool) boolProdTwo) := by
  intro hinf
  have h1 : (true, false) ∈ @denseSet (Bool × Bool) boolProdTwo := by
    rw [@mem_denseSet_iff _ boolProdTwo, @pcompl_def _ boolProdTwo, boolProdTwo_srimp]
    decide
  have h2 : (false, true) ∈ @denseSet (Bool × Bool) boolProdTwo := by
    rw [@mem_denseSet_iff _ boolProdTwo, @pcompl_def _ boolProdTwo, boolProdTwo_srimp]
    decide
  have h12 := hinf h1 h2
  rw [@mem_denseSet_iff _ boolProdTwo, @pcompl_def _ boolProdTwo, boolProdTwo_srimp] at h12
  revert h12
  decide

end SubresiduatedLattice
