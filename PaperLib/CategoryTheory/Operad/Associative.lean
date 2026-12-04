module

public import PaperLib.CategoryTheory.Operad.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Sigma
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Finite.Perm

/-!
# The Coordinate-Free Symmetric Associative Operad and Monoid Algebras

This module constructs the coordinate-free symmetric associative operad `Operad.assoc` whose
`I`-ary operations are linear orders on `I`, its nontrivial involutive order-reversal automorphism
`Operad.assocOp`, its `(Equiv.Perm (Fin n))ᵐᵒᵖ`-equivariant standard arity identification with
`Equiv.Perm (Fin n)` of factorial cardinality `n!`, and the classification of `assoc`-algebra
structures on a carrier `A : Type v` (`assoc.{v} ⟶ typeEnd A`) as `Monoid A` structures together
with morphism preservation, commutative factorization through `Operad.comm`, opposite-monoid
compatibility along `assocOp`, and the `Equiv.Perm (Fin 3)` separation witness proving
`¬ Nonempty (assoc.{v} ≅ comm.{v})`.

## Main declarations

- `CategoryTheory.Operad.pullbackLinearOrder`, `CategoryTheory.Operad.sigmaLexLinearOrder`,
  `CategoryTheory.Operad.dualLinearOrder`, `CategoryTheory.Operad.assoc`: pullback, lexicographic,
  and dual linear orders, assembling into the coordinate-free associative operad `assoc`.
- `CategoryTheory.Operad.assocStdOp`, `CategoryTheory.Operad.assocOp`,
  `CategoryTheory.Operad.assocOp_comp_assocOp`, `CategoryTheory.Operad.assocOpIso`,
  `CategoryTheory.Operad.assocOp_ne_id`: standard `Fin n` order operation, order-reversal
  involution `assoc ⟶ assoc`, and nontriviality on `Fin 2`.
- `CategoryTheory.Operad.orderIsoFin`, `CategoryTheory.Operad.assocArityEquivPerm`,
  `CategoryTheory.Operad.assocArityEquivULiftPerm`,
  `CategoryTheory.Operad.natCard_assoc_arity`: canonical increasing enumeration
  `Fin (Nat.card I) ≃ I`, right-`(Equiv.Perm (Fin n))ᵐᵒᵖ`-equivariant permutation realization, and
  factorial arity count `Nat.card (assoc.{v}.Op (Fin n)) = n.factorial`.
- `CategoryTheory.Operad.orderedProd`, `CategoryTheory.Operad.assocToTypeEndOfMonoid`,
  `CategoryTheory.Operad.monoidOfAssocToTypeEnd`,
  `CategoryTheory.Operad.assocHomTypeEndEquivMonoid`,
  `CategoryTheory.Operad.map_assocToTypeEndOfMonoid_iff`: equivalence between `assoc ⟶ typeEnd A`
  and `Monoid A` and characterization of monoid homomorphisms.
- `CategoryTheory.Operad.commToTypeEndOfCommMonoid`,
  `CategoryTheory.Operad.toComm_comp_commToTypeEndOfCommMonoid`,
  `CategoryTheory.Operad.exists_toComm_comp_eq_assocToTypeEndOfMonoid_iff`,
  `CategoryTheory.Operad.monoidOfAssocOpComp_mul`,
  `CategoryTheory.Operad.assocOp_comp_assocToTypeEndOfMonoid`,
  `CategoryTheory.Operad.not_exists_toComm_comp_perm_fin3`,
  `CategoryTheory.Operad.not_nonempty_iso_assoc_comm`: compatibility with `Operad.comm` and
  `MulOpposite`, and non-isomorphism `assoc ≇ comm` witnessed on `Equiv.Perm (Fin 3)`.
-/

@[expose] public section

namespace CategoryTheory

universe v

namespace Operad

section LinearOrderConstructions

/-- Pullback of a linear order `l` on `I` along a bijection `e : I' ≃ I`, characterized by
`x ≤ y ↔ e x ≤ e y`. -/
@[instance_reducible]
def pullbackLinearOrder {I I' : Type} (e : I' ≃ I) (l : LinearOrder I) : LinearOrder I' :=
  @LinearOrder.lift' I' I l e e.injective

/-- Characterization of `≤` in `pullbackLinearOrder e l`. -/
lemma pullbackLinearOrder_le_iff {I I' : Type} (e : I' ≃ I) (l : LinearOrder I) (x y : I') :
    (pullbackLinearOrder e l).le x y ↔ l.le (e x) (e y) := Iff.rfl

/-- Characterization of `<` in `pullbackLinearOrder e l`. -/
lemma pullbackLinearOrder_lt_iff {I I' : Type} (e : I' ≃ I) (l : LinearOrder I) (x y : I') :
    (pullbackLinearOrder e l).lt x y ↔ l.lt (e x) (e y) := Iff.rfl

/-- Pulling back a linear order along `Equiv.refl I` leaves it unchanged. -/
@[simp, grind =]
lemma pullbackLinearOrder_refl {I : Type} (l : LinearOrder I) :
    pullbackLinearOrder (Equiv.refl I) l = l :=
  LinearOrder.ext fun _ _ ↦ Iff.rfl

/-- Lexicographic linear order on `Σ i : I, J i` induced by an outer linear order `lI` on `I` and
fiberwise linear orders `lJ i` on `J i`. -/
@[instance_reducible]
def sigmaLexLinearOrder {I : Type} {J : I → Type} (lI : LinearOrder I)
    (lJ : ∀ i, LinearOrder (J i)) : LinearOrder (Σ i, J i) :=
  @LinearOrder.lift' (Σ i, J i) (_root_.Lex (Σ i, J i))
    (@Sigma.Lex.linearOrder I J lI lJ) toLex toLex.injective

/-- Characterization of `≤` in the lexicographic linear order `sigmaLexLinearOrder lI lJ`. -/
lemma sigmaLexLinearOrder_le_iff {I : Type} {J : I → Type} (lI : LinearOrder I)
    (lJ : ∀ i, LinearOrder (J i)) (p q : Σ i, J i) :
    (sigmaLexLinearOrder lI lJ).le p q ↔
      lI.lt p.1 q.1 ∨ ∃ h : p.1 = q.1, (lJ q.1).le (h ▸ p.2) q.2 :=
  Sigma.lex_iff

/-- Characterization of `<` in the lexicographic linear order `sigmaLexLinearOrder lI lJ`. -/
lemma sigmaLexLinearOrder_lt_iff {I : Type} {J : I → Type} (lI : LinearOrder I)
    (lJ : ∀ i, LinearOrder (J i)) (p q : Σ i, J i) :
    (sigmaLexLinearOrder lI lJ).lt p q ↔
      lI.lt p.1 q.1 ∨ ∃ h : p.1 = q.1, (lJ q.1).lt (h ▸ p.2) q.2 := by
  let _ := lI; let _ := lJ; let _ := sigmaLexLinearOrder lI lJ
  change toLex p < toLex q ↔ _; exact Sigma.lex_iff

/-- Opposite (dual) linear order on `I` reversing inequalities (`x ≤' y ↔ y ≤ x`). -/
@[instance_reducible]
def dualLinearOrder {I : Type} (l : LinearOrder I) : LinearOrder I :=
  @LinearOrder.lift' I Iᵒᵈ (@OrderDual.instLinearOrder I l) OrderDual.toDual
    OrderDual.toDual.injective

/-- Characterization of `≤` in `dualLinearOrder l`. -/
lemma dualLinearOrder_le_iff {I : Type} (l : LinearOrder I) (x y : I) :
    (dualLinearOrder l).le x y ↔ l.le y x := Iff.rfl

/-- Characterization of `<` in `dualLinearOrder l`. -/
lemma dualLinearOrder_lt_iff {I : Type} (l : LinearOrder I) (x y : I) :
    (dualLinearOrder l).lt x y ↔ l.lt y x := Iff.rfl

/-- Dualizing a linear order twice recovers the original linear order. -/
@[simp, grind =]
lemma dualLinearOrder_dualLinearOrder {I : Type} (l : LinearOrder I) :
    dualLinearOrder (dualLinearOrder l) = l :=
  LinearOrder.ext fun _ _ ↦ Iff.rfl

end LinearOrderConstructions

section AssociativeOperad

/-- The coordinate-free symmetric associative operad `assoc`, assigning to each finite input set
`I` the type `ULift.{v} (LinearOrder I)` of linear orders on `I`, with pullback reindexing and
lexicographic simultaneous composition. -/
def assoc : Operad.{v} where
  Op I := ULift.{v} (LinearOrder I)
  unit := ULift.up (inferInstanceAs (LinearOrder PUnit))
  reindex e θ := ULift.up (pullbackLinearOrder e θ.down)
  comp θ φ := ULift.up (sigmaLexLinearOrder θ.down (fun i ↦ (φ i).down))
  reindex_refl _ := congrArg ULift.up (LinearOrder.ext fun _ _ ↦ Iff.rfl)
  reindex_trans _ _ _ := congrArg ULift.up (LinearOrder.ext fun _ _ ↦ Iff.rfl)
  comp_assoc θ φ ψ := congrArg ULift.up <| LinearOrder.ext fun ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩ ↦ by
    rw [sigmaLexLinearOrder_le_iff, sigmaLexLinearOrder_lt_iff, pullbackLinearOrder_le_iff]
    change (_ ∨ _) ↔ (sigmaLexLinearOrder θ.down
      fun i ↦ sigmaLexLinearOrder (φ i).down (fun j ↦ (ψ i j).down)).le
      ⟨i₁, ⟨j₁, k₁⟩⟩ ⟨i₂, ⟨j₂, k₂⟩⟩
    rw [sigmaLexLinearOrder_le_iff]; dsimp only
    refine ⟨?_, ?_⟩
    · rintro ((hi | ⟨rfl, hj⟩) | ⟨h1, hk⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨rfl, (sigmaLexLinearOrder_le_iff _ _ _ _).mpr (Or.inl hj)⟩
      · cases h1; exact Or.inr ⟨rfl, (sigmaLexLinearOrder_le_iff _ _ _ _).mpr (Or.inr ⟨rfl, hk⟩)⟩
    · rintro (hi | ⟨rfl, hjk⟩)
      · exact Or.inl (Or.inl hi)
      · rcases (sigmaLexLinearOrder_le_iff _ _ _ _).mp hjk with hj | ⟨hj, hk⟩
        · exact Or.inl (Or.inr ⟨rfl, hj⟩)
        · dsimp only at hj hk; subst hj; exact Or.inr ⟨rfl, hk⟩
  unit_comp φ := congrArg ULift.up <| LinearOrder.ext fun x y ↦ by
    rw [pullbackLinearOrder_le_iff, sigmaLexLinearOrder_le_iff]
    dsimp only [Equiv.uniqueSigma, Equiv.coe_fn_symm_mk]
    exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl _ hlt).elim) fun ⟨_, hxy⟩ ↦ hxy,
      fun hxy ↦ Or.inr ⟨rfl, hxy⟩⟩
  comp_unit θ := congrArg ULift.up <| LinearOrder.ext fun x y ↦ by
    rw [pullbackLinearOrder_le_iff, sigmaLexLinearOrder_le_iff]
    dsimp only [Equiv.sigmaPUnit, Equiv.coe_fn_symm_mk]; let _ := θ.down
    exact ⟨fun h ↦ h.elim le_of_lt fun ⟨he, _⟩ ↦ le_of_eq he,
      fun h ↦ (lt_or_eq_of_le h).imp id fun he ↦ ⟨he, le_rfl⟩⟩
  reindex_comp := fun {_ _ _ _} σ {_ _} θ φ ↦
    congrArg ULift.up <| LinearOrder.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
      rw [sigmaLexLinearOrder_le_iff, pullbackLinearOrder_lt_iff,
        pullbackLinearOrder_le_iff, sigmaLexLinearOrder_le_iff]
      dsimp only [Equiv.sigmaCongrLeft_apply]
      exact or_congr_right ⟨fun ⟨h, hj⟩ ↦ by subst h; exact ⟨rfl, hj⟩,
        fun ⟨h, hj⟩ ↦ by cases σ.injective h; exact ⟨rfl, hj⟩⟩
  comp_reindex τ θ φ :=
    congrArg ULift.up <| LinearOrder.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
      rw [sigmaLexLinearOrder_le_iff, pullbackLinearOrder_le_iff, sigmaLexLinearOrder_le_iff]
      dsimp only [Equiv.sigmaCongrRight_apply]
      exact or_congr_right (exists_congr fun h ↦ by subst h; rfl)

/-- Unfolding of the operation types of `assoc`. -/
lemma assoc_op (I : Type) [Finite I] : assoc.{v}.Op I = ULift.{v, 0} (LinearOrder I) := rfl

/-- The underlying linear order of `assoc.unit` is the unique linear order on `PUnit`. -/
@[simp, grind =]
lemma assoc_unit_down : assoc.{v}.unit.down = inferInstanceAs (LinearOrder PUnit) := rfl

/-- Lowering a reindexed operation in `assoc` gives `pullbackLinearOrder`. -/
@[simp, grind =]
lemma assoc_reindex_down {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (θ : assoc.{v}.Op I) :
    (assoc.{v}.reindex e θ).down = pullbackLinearOrder e θ.down := rfl

/-- Lowering a simultaneous composite in `assoc` gives `sigmaLexLinearOrder`. -/
@[simp, grind =]
lemma assoc_comp_down {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : assoc.{v}.Op I) (φ : ∀ i, assoc.{v}.Op (J i)) :
    (assoc.{v}.comp θ φ).down = sigmaLexLinearOrder θ.down (fun i ↦ (φ i).down) := rfl

/-- Standard `n`-ary operation in `assoc.{v}.Op (Fin n)` given by the canonical linear order
`0 < 1 < ⋯ < n - 1` on `Fin n`. -/
def assocStdOp (n : ℕ) : assoc.{v}.Op (Fin n) :=
  ULift.up (inferInstanceAs (LinearOrder (Fin n)))

/-- Unfolding definition of `assocStdOp n`. -/
lemma assocStdOp_def (n : ℕ) :
    assocStdOp.{v} n = ULift.up (inferInstanceAs (LinearOrder (Fin n))) := rfl

/-- Lowering `assocStdOp n` recovers the standard `LinearOrder (Fin n)`. -/
@[simp, grind =]
lemma assocStdOp_down (n : ℕ) : (assocStdOp.{v} n).down = inferInstanceAs (LinearOrder (Fin n)) :=
  rfl

/-- Dualizing a lexicographic linear order on `Σ i, J i` dualizes both the outer and fiberwise
linear orders. -/
theorem dualLinearOrder_sigmaLex {I : Type} {J : I → Type}
    (lI : LinearOrder I) (lJ : ∀ i, LinearOrder (J i)) :
    dualLinearOrder (sigmaLexLinearOrder lI lJ) =
      sigmaLexLinearOrder (dualLinearOrder lI) (fun i ↦ dualLinearOrder (lJ i)) :=
  LinearOrder.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    rw [dualLinearOrder_le_iff, sigmaLexLinearOrder_le_iff, sigmaLexLinearOrder_le_iff,
      dualLinearOrder_lt_iff]
    dsimp only
    exact or_congr_right ⟨fun ⟨h, hj⟩ ↦ by subst h; exact ⟨rfl, hj⟩,
      fun ⟨h, hj⟩ ↦ by subst h; exact ⟨rfl, hj⟩⟩

/-- The opposite-order endomorphism `assocOp : assoc ⟶ assoc`, reversing every linear order on
each finite input set `I`. -/
def assocOp : assoc.{v} ⟶ assoc.{v} where
  app θ := ULift.up (dualLinearOrder θ.down)
  map_unit := congrArg ULift.up <| LinearOrder.ext fun x y ↦ by cases x; cases y; rfl
  map_reindex _ _ := congrArg ULift.up <| LinearOrder.ext fun _ _ ↦ Iff.rfl
  map_comp θ φ := congrArg ULift.up (dualLinearOrder_sigmaLex θ.down (fun i ↦ (φ i).down))

/-- Lowering `assocOp.app θ` yields `dualLinearOrder θ.down`. -/
@[simp, grind =]
lemma assocOp_app_down {I : Type} [Finite I] (θ : assoc.{v}.Op I) :
    (assocOp.{v}.app θ).down = dualLinearOrder θ.down := rfl

/-- Reversing linear orders twice is the identity morphism on `assoc`. -/
@[simp, grind =]
theorem assocOp_comp_assocOp : assocOp.{v} ≫ assocOp.{v} = 𝟙 assoc.{v} := by
  ext I _ θ
  exact congrArg ULift.up (dualLinearOrder_dualLinearOrder θ.down)

/-- The opposite-order involution packaged as an automorphism `assoc ≅ assoc` in `Operad.{v}`. -/
def assocOpIso : assoc.{v} ≅ assoc.{v} where
  hom := assocOp.{v}
  inv := assocOp.{v}
  hom_inv_id := assocOp_comp_assocOp
  inv_hom_id := assocOp_comp_assocOp

/-- The forward morphism of `assocOpIso` is `assocOp`. -/
@[simp, grind =]
lemma assocOpIso_hom : assocOpIso.{v}.hom = assocOp.{v} := rfl

/-- The inverse morphism of `assocOpIso` is `assocOp`. -/
@[simp, grind =]
lemma assocOpIso_inv : assocOpIso.{v}.inv = assocOp.{v} := rfl

/-- On `Fin 2`, `assocOp` sends the standard order `0 < 1` to the reversed order `1 < 0`, so it
does not fix `assocStdOp 2`. -/
theorem assocOp_fin_two_ne : assocOp.{v}.app (assocStdOp.{v} 2) ≠ assocStdOp.{v} 2 := by
  intro h
  have hle : (assocOp.{v}.app (assocStdOp.{v} 2)).down.le 0 1 ↔
      (assocStdOp.{v} 2).down.le 0 1 := by rw [h]
  change (1 : Fin 2) ≤ 0 ↔ (0 : Fin 2) ≤ 1 at hle
  exact absurd (hle.mpr (by decide)) (by decide)

/-- On `Fin 2`, `assocOp` coincides with reindexing `assocStdOp 2` along `Equiv.swap 0 1`. -/
theorem assocOp_app_assocStdOp_two :
    assocOp.{v}.app (assocStdOp.{v} 2) =
      assoc.{v}.reindex (Equiv.swap (0 : Fin 2) 1) (assocStdOp.{v} 2) := by
  refine congrArg ULift.up (LinearOrder.ext fun x y ↦ ?_)
  change y ≤ x ↔ Equiv.swap (0 : Fin 2) 1 x ≤ Equiv.swap (0 : Fin 2) 1 y
  fin_cases x <;> fin_cases y <;> decide

/-- The opposite-order automorphism `assocOp` is not equal to the identity morphism `𝟙 assoc`. -/
theorem assocOp_ne_id : assocOp.{v} ≠ 𝟙 assoc.{v} := fun h ↦
  assocOp_fin_two_ne (congrArg (fun f : assoc.{v} ⟶ assoc.{v} ↦ f.app (assocStdOp.{v} 2)) h)

end AssociativeOperad

section PermutationRealization

/-- Unique order-preserving bijection `Fin (Nat.card I) ≃ I` enumerating a finite set `I` in
strictly increasing `l`-order. -/
noncomputable def orderIsoFin {I : Type} [Finite I] (l : LinearOrder I) :
    Fin (Nat.card I) ≃ I :=
  let _ : LinearOrder I := l
  let _ : Fintype I := Fintype.ofFinite I
  (@Fintype.orderIsoFinOfCardEq I l _ (Nat.card I) Fintype.card_eq_nat_card).toEquiv

/-- Order-preservation characterization of `orderIsoFin l` for `≤`. -/
@[simp, grind =]
lemma orderIsoFin_le_iff {I : Type} [Finite I] (l : LinearOrder I)
    (a b : Fin (Nat.card I)) :
    l.le (orderIsoFin l a) (orderIsoFin l b) ↔ a ≤ b := by
  let _ : LinearOrder I := l
  let _ : Fintype I := Fintype.ofFinite I
  exact (@Fintype.orderIsoFinOfCardEq I l _ (Nat.card I) Fintype.card_eq_nat_card).map_rel_iff

/-- Order-preservation characterization of `orderIsoFin l` for `<`. -/
@[simp, grind =]
lemma orderIsoFin_lt_iff {I : Type} [Finite I] (l : LinearOrder I)
    (a b : Fin (Nat.card I)) :
    l.lt (orderIsoFin l a) (orderIsoFin l b) ↔ a < b := by
  let _ := l
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, orderIsoFin_le_iff, orderIsoFin_le_iff]

/-- Any bijection `e : Fin (Nat.card I) ≃ I` satisfying `l.le (e a) (e b) ↔ a ≤ b` equals
`orderIsoFin l`. -/
theorem orderIsoFin_unique {I : Type} [Finite I] (l : LinearOrder I)
    {e : Fin (Nat.card I) ≃ I} (he : ∀ a b, l.le (e a) (e b) ↔ a ≤ b) :
    e = orderIsoFin l := by
  let _ : LinearOrder I := l
  let iso₁ : @OrderIso (Fin (Nat.card I)) I _ l.toLE :=
    { toEquiv := e, map_rel_iff' := fun {a b} ↦ he a b }
  let iso₂ : @OrderIso (Fin (Nat.card I)) I _ l.toLE :=
    { toEquiv := orderIsoFin l, map_rel_iff' := fun {a b} ↦ orderIsoFin_le_iff l a b }
  have h : iso₁ = iso₂ := @Subsingleton.elim _
    (@OrderIso.subsingleton_of_wellFoundedLT (Fin (Nat.card I)) I _ _ l.toPreorder) iso₁ iso₂
  ext a
  exact DFunLike.congr_fun h a

/-- For the standard linear order on `Fin n`, `orderIsoFin` coincides with `finCongr`. -/
lemma orderIsoFin_std (n : ℕ) :
    orderIsoFin (inferInstanceAs (LinearOrder (Fin n))) = finCongr (Nat.card_fin n) :=
  (orderIsoFin_unique _ fun _ _ ↦ by simp).symm

/-- Naturality of `orderIsoFin` under pulling back a linear order along a bijection `e : I' ≃ I`. -/
lemma orderIsoFin_pullback {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) (l : LinearOrder I) :
    ((finCongr (Nat.card_congr e).symm).trans (orderIsoFin (pullbackLinearOrder e l))).trans e =
      orderIsoFin l := by
  refine orderIsoFin_unique l fun a b ↦ ?_
  dsimp only [Equiv.trans_apply]
  change (pullbackLinearOrder e l).le _ _ ↔ a ≤ b
  rw [orderIsoFin_le_iff]
  simp

/-- Dualizing a linear order precomposes `orderIsoFin` with `Fin.revPerm`. -/
lemma orderIsoFin_dual {I : Type} [Finite I] (l : LinearOrder I) :
    orderIsoFin (dualLinearOrder l) = Fin.revPerm.trans (orderIsoFin l) := by
  symm
  refine orderIsoFin_unique (dualLinearOrder l) fun a b ↦ ?_
  change l.le (orderIsoFin l (Fin.rev b)) (orderIsoFin l (Fin.rev a)) ↔ a ≤ b
  rw [orderIsoFin_le_iff, Fin.rev_le_rev]

/-- Canonical bijection between `assoc.{v}.Op (Fin n)` and `Equiv.Perm (Fin n)` sending each
linear order `θ` on `Fin n` to the unique order-isomorphism `(Fin n, ≤_std) ≃ (Fin n, θ.down)` and
with inverse `σ ↦ assoc.reindex σ.symm (assocStdOp n)`. -/
noncomputable def assocArityEquivPerm (n : ℕ) : assoc.{v}.Op (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun θ := (finCongr (Nat.card_fin n).symm).trans (orderIsoFin θ.down)
  invFun σ := assoc.{v}.reindex σ.symm (assocStdOp.{v} n)
  left_inv := fun ⟨l⟩ ↦ congrArg ULift.up <| LinearOrder.ext fun x y ↦ by
    set σ : Equiv.Perm (Fin n) := (finCongr (Nat.card_fin n).symm).trans (orderIsoFin l)
    have hσ : ∀ a b : Fin n, l.le (σ a) (σ b) ↔ a ≤ b := fun a b ↦ by
      dsimp only [σ, Equiv.trans_apply]
      rw [orderIsoFin_le_iff]; simp
    change σ.symm x ≤ σ.symm y ↔ l.le x y
    rw [← hσ (σ.symm x) (σ.symm y), σ.apply_symm_apply, σ.apply_symm_apply]
  right_inv σ := by
    let l := pullbackLinearOrder σ.symm (inferInstanceAs (LinearOrder (Fin n)))
    have huniq := orderIsoFin_unique l (e := (finCongr (Nat.card_fin n)).trans σ) (fun a b ↦ by
      change σ.symm (σ (finCongr (Nat.card_fin n) a)) ≤
        σ.symm (σ (finCongr (Nat.card_fin n) b)) ↔ a ≤ b
      simp)
    refine Equiv.ext fun a ↦ ?_
    have ha := Equiv.congr_fun huniq (finCongr (Nat.card_fin n).symm a)
    simpa [l] using ha.symm

/-- Evaluation formula for `assocArityEquivPerm n`. -/
lemma assocArityEquivPerm_apply (n : ℕ) (θ : assoc.{v}.Op (Fin n)) :
    assocArityEquivPerm.{v} n θ = (finCongr (Nat.card_fin n).symm).trans (orderIsoFin θ.down) :=
  rfl

/-- Inverse evaluation formula for `(assocArityEquivPerm n).symm`. -/
@[simp, grind =]
lemma assocArityEquivPerm_symm_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (assocArityEquivPerm.{v} n).symm σ = assoc.{v}.reindex σ.symm (assocStdOp.{v} n) := rfl

/-- `assocArityEquivPerm n` maps the standard order `assocStdOp n` to the identity permutation. -/
@[simp, grind =]
lemma assocArityEquivPerm_std (n : ℕ) : assocArityEquivPerm.{v} n (assocStdOp.{v} n) = 1 := by
  rw [assocArityEquivPerm_apply, assocStdOp_down, orderIsoFin_std]
  ext a; simp

/-- Reindexing `θ : assoc.Op (Fin n)` along `τ : Equiv.Perm (Fin n)` corresponds under
`assocArityEquivPerm n` to left-multiplying by `τ.symm`. -/
theorem assocArityEquivPerm_reindex (n : ℕ) (τ : Equiv.Perm (Fin n))
    (θ : assoc.{v}.Op (Fin n)) :
    assocArityEquivPerm.{v} n (assoc.{v}.reindex τ θ) = τ.symm * assocArityEquivPerm.{v} n θ := by
  apply (assocArityEquivPerm.{v} n).symm.injective
  rw [Equiv.symm_apply_apply, assocArityEquivPerm_symm_apply]
  have hmul : (τ.symm * assocArityEquivPerm.{v} n θ).symm =
      τ.trans (assocArityEquivPerm.{v} n θ).symm := by
    ext x; rfl
  rw [hmul, assoc.{v}.reindex_trans, ← assocArityEquivPerm_symm_apply, Equiv.symm_apply_apply]

/-- Compatibility of `assocArityEquivPerm n` with the right `(Equiv.Perm (Fin n))ᵐᵒᵖ`-action:
`s • θ` maps to `s.unop.symm * assocArityEquivPerm n θ`. -/
theorem assocArityEquivPerm_smul (n : ℕ) (s : (Equiv.Perm (Fin n))ᵐᵒᵖ)
    (θ : assoc.{v}.Op (Fin n)) :
    assocArityEquivPerm.{v} n (s • θ) = s.unop.symm * assocArityEquivPerm.{v} n θ :=
  assocArityEquivPerm_reindex n s.unop θ

/-- Universe-lifted permutation realization `assoc.{v}.Op (Fin n) ≃ ULift.{v} (Equiv.Perm (Fin n))`
within `Type v`. -/
noncomputable def assocArityEquivULiftPerm (n : ℕ) :
    assoc.{v}.Op (Fin n) ≃ ULift.{v} (Equiv.Perm (Fin n)) :=
  (assocArityEquivPerm.{v} n).trans Equiv.ulift.symm

/-- Lowering `assocArityEquivULiftPerm n θ` recovers `assocArityEquivPerm n θ`. -/
@[simp, grind =]
lemma assocArityEquivULiftPerm_down (n : ℕ) (θ : assoc.{v}.Op (Fin n)) :
    (assocArityEquivULiftPerm.{v} n θ).down = assocArityEquivPerm.{v} n θ := rfl

/-- Inverse evaluation formula for `(assocArityEquivULiftPerm n).symm`. -/
@[simp, grind =]
lemma assocArityEquivULiftPerm_symm_apply (n : ℕ) (σ : ULift.{v} (Equiv.Perm (Fin n))) :
    (assocArityEquivULiftPerm.{v} n).symm σ = assoc.{v}.reindex σ.down.symm (assocStdOp.{v} n) :=
  rfl

/-- Every `n`-ary operation space `assoc.{v}.Op (Fin n)` is finite. -/
instance instFiniteAssocOpFin (n : ℕ) : Finite (assoc.{v}.Op (Fin n)) :=
  Finite.of_equiv (Equiv.Perm (Fin n)) (assocArityEquivPerm.{v} n).symm

/-- Factorial cardinality of the `n`-ary operations of `assoc`: `|assoc(Fin n)| = n!`. -/
@[simp, grind =]
theorem natCard_assoc_arity (n : ℕ) :
    Nat.card (assoc.{v}.Op (Fin n)) = n.factorial := by
  rw [Nat.card_congr (assocArityEquivPerm.{v} n), Nat.card_perm, Nat.card_fin]

end PermutationRealization

section MonoidClassification

/-- Finite ordered product of a tuple `a : I → M` in a monoid `M` along a linear order `l` on `I`,
multiplying `a (orderIsoFin l 0) * ⋯ * a (orderIsoFin l (|I| - 1))`. -/
noncomputable def orderedProd {M : Type v} [Monoid M] {I : Type} [Finite I]
    (l : LinearOrder I) (a : I → M) : M :=
  (List.ofFn fun k : Fin (Nat.card I) ↦ a (orderIsoFin l k)).prod

/-- Unfolding definition of `orderedProd`. -/
lemma orderedProd_def {M : Type v} [Monoid M] {I : Type} [Finite I]
    (l : LinearOrder I) (a : I → M) :
    orderedProd l a = (List.ofFn fun k : Fin (Nat.card I) ↦ a (orderIsoFin l k)).prod := rfl

/-- Ordered product along the standard order on `Fin n` is `(List.ofFn a).prod`. -/
lemma orderedProd_fin_std {M : Type v} [Monoid M] {n : ℕ} (a : Fin n → M) :
    orderedProd (inferInstanceAs (LinearOrder (Fin n))) a = (List.ofFn a).prod := by
  rw [orderedProd_def, orderIsoFin_std,
    List.ofFn_congr (Nat.card_fin n) (fun k ↦ a (finCongr (Nat.card_fin n) k))]
  congr 1

/-- Ordered product over the empty index set `Fin 0` equals `1`. -/
@[simp, grind =]
lemma orderedProd_fin_zero {M : Type v} [Monoid M] (l : LinearOrder (Fin 0)) (a : Fin 0 → M) :
    orderedProd l a = 1 := by
  have hc : Nat.card (Fin 0) = 0 := Nat.card_fin 0
  rw [orderedProd_def, List.ofFn_congr hc (fun k ↦ a (orderIsoFin l k))]
  simp

/-- Ordered product over the singleton index set `PUnit` evaluates `a PUnit.unit`. -/
@[simp, grind =]
lemma orderedProd_punit {M : Type v} [Monoid M] (l : LinearOrder PUnit) (a : PUnit → M) :
    orderedProd l a = a PUnit.unit := by
  rw [orderedProd_def]
  have hc : Nat.card PUnit.{1} = 1 := Nat.card_unique
  rw [List.ofFn_congr hc (fun k : Fin (Nat.card PUnit) ↦ a (orderIsoFin l k))]
  simp

/-- Ordered product along the standard linear order on `Fin 2` multiplies `a 0 * a 1`. -/
lemma orderedProd_fin_two_std {M : Type v} [Monoid M] (a : Fin 2 → M) :
    orderedProd (inferInstanceAs (LinearOrder (Fin 2))) a = a 0 * a 1 := by
  rw [orderedProd_fin_std, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp

private lemma list_prod_flatMap {M α β : Type*} [Monoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).prod = (l.map fun a ↦ ((f a).map g).prod).prod := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

/-- Reindexing invariance of `orderedProd` along a bijection `e : I' ≃ I`. -/
lemma orderedProd_pullback {M : Type v} [Monoid M] {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (l : LinearOrder I) (a : I' → M) :
    orderedProd (pullbackLinearOrder e l) a = orderedProd l (a ∘ e.symm) := by
  rw [orderedProd_def, orderedProd_def]
  have hp := orderIsoFin_pullback e l
  rw [List.ofFn_congr (Nat.card_congr e)
    (fun k : Fin (Nat.card I') ↦ a (orderIsoFin (pullbackLinearOrder e l) k))]
  congr 1
  refine List.ofFn_inj.mpr (funext fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1
  have hk := Equiv.congr_fun hp k
  dsimp only [Equiv.trans_apply] at hk
  rw [← hk, e.symm_apply_apply]
  rfl

/-- Associativity of `orderedProd` over a lexicographically ordered sigma type `Σ i, J i`. -/
lemma orderedProd_sigmaLex {M : Type v} [Monoid M] {I : Type} [Finite I] (lI : LinearOrder I)
    {J : I → Type} [∀ i, Finite (J i)] (lJ : ∀ i, LinearOrder (J i)) (x : (Σ i, J i) → M) :
    orderedProd (sigmaLexLinearOrder lI lJ) x =
      orderedProd lI (fun i ↦ orderedProd (lJ i) (fun j ↦ x ⟨i, j⟩)) := by
  simp only [orderedProd_def]
  let _ : LinearOrder I := lI
  let _ : ∀ i, LinearOrder (J i) := lJ
  set eI := orderIsoFin lI
  set eJ := fun i ↦ orderIsoFin (lJ i)
  set e := orderIsoFin (sigmaLexLinearOrder lI lJ)
  set L₁ : List (_root_.Lex (Σ i, J i)) := List.ofFn (fun r ↦ toLex (e r))
  set L₂ : List (_root_.Lex (Σ i, J i)) :=
    (List.ofFn eI).flatMap fun i ↦ List.ofFn fun s ↦ toLex (⟨i, eJ i s⟩ : Σ i, J i)
  have hsort₁ : L₁.SortedLT := List.sortedLT_ofFn_iff.mpr fun a b hab ↦
    lt_of_le_of_ne ((orderIsoFin_le_iff (sigmaLexLinearOrder lI lJ) a b).mpr hab.le)
      fun h ↦ hab.ne (e.injective (toLex.injective h))
  have hsort₂ : L₂.SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_flatMap]
    refine ⟨fun i _ ↦ List.sortedLT_iff_pairwise.mp <| List.sortedLT_ofFn_iff.mpr fun a b hab ↦
      Sigma.Lex.right _ _ (lt_of_le_of_ne ((orderIsoFin_le_iff (lJ i) a b).mpr hab.le)
        fun h ↦ hab.ne ((eJ i).injective h)), List.pairwise_ofFn.mpr fun a b hab p hp q hq ↦ ?_⟩
    rw [List.mem_ofFn'] at hp hq
    rcases hp with ⟨_, rfl⟩; rcases hq with ⟨_, rfl⟩
    exact Sigma.Lex.left _ _ (lt_of_le_of_ne ((orderIsoFin_le_iff lI a b).mpr hab.le)
      fun h ↦ hab.ne (eI.injective h))
  have hmem : ∀ z, z ∈ L₁ ↔ z ∈ L₂ := fun z ↦ by
    simp only [L₁, L₂, List.mem_ofFn', Set.mem_range, List.mem_flatMap]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨e.symm (ofLex z), by simp⟩⟩
    obtain ⟨⟨iz, jz⟩, rfl⟩ := toLex.surjective z
    obtain ⟨r, rfl⟩ := eI.surjective iz
    obtain ⟨s, rfl⟩ := (eJ (eI r)).surjective jz
    exact ⟨eI r, ⟨r, rfl⟩, s, rfl⟩
  have hL : L₁ = L₂ := hsort₁.eq_of_mem_iff hsort₂ hmem
  have hmap := congrArg (fun L ↦ (L.map (fun p ↦ x (ofLex p))).prod) hL
  simpa [L₁, L₂, List.ofFn_eq_map, list_prod_flatMap, List.map_map, Function.comp_def] using hmap

/-- Canonical `assoc`-algebra structure `assoc ⟶ typeEnd A` induced by a `Monoid A` structure,
evaluating each linear order on `I` via `orderedProd`. -/
noncomputable def assocToTypeEndOfMonoid (A : Type v) [Monoid A] : assoc.{v} ⟶ typeEnd A where
  app θ a := orderedProd θ.down a
  map_unit := funext fun a ↦ orderedProd_punit _ a
  map_reindex e θ := funext fun a ↦ orderedProd_pullback e θ.down a
  map_comp θ φ := funext fun x ↦ orderedProd_sigmaLex θ.down (fun i ↦ (φ i).down) x

/-- Evaluation of `assocToTypeEndOfMonoid A` as `orderedProd`. -/
@[simp, grind =]
lemma assocToTypeEndOfMonoid_app (A : Type v) [Monoid A] {I : Type} [Finite I]
    (θ : assoc.{v}.Op I) (a : I → A) :
    (assocToTypeEndOfMonoid A).app θ a = orderedProd θ.down a := rfl

private abbrev splitSlot (a b : ℕ) (i : Fin 2) : Type :=
  if i = 0 then Fin a else Fin b

private instance (a b : ℕ) (i : Fin 2) : Finite (splitSlot a b i) := by
  dsimp [splitSlot]; split_ifs <;> infer_instance

private def splitOps (a b : ℕ) : ∀ i : Fin 2, assoc.{v}.Op (splitSlot a b i)
  | 0 => assocStdOp a
  | 1 => assocStdOp b

private def splitSumEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Σ i : Fin 2, splitSlot a b i where
  toFun | .inl j => ⟨0, j⟩ | .inr j => ⟨1, j⟩
  invFun | ⟨0, j⟩ => .inl j | ⟨1, j⟩ => .inr j
  left_inv := fun | .inl _ => rfl | .inr _ => rfl
  right_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private def splitEquiv (a b : ℕ) : Fin (a + b) ≃ Σ i : Fin 2, splitSlot a b i :=
  finSumFinEquiv.symm.trans (splitSumEquiv a b)

private lemma splitEquiv_inl (a b : ℕ) (j : Fin a) :
    splitEquiv a b (finSumFinEquiv (.inl j)) = ⟨0, j⟩ := by
  simp [splitEquiv, splitSumEquiv]

private lemma splitEquiv_inr (a b : ℕ) (j : Fin b) :
    splitEquiv a b (finSumFinEquiv (.inr j)) = ⟨1, j⟩ := by
  simp [splitEquiv, splitSumEquiv]

private lemma splitOps_reindex_comp (a b : ℕ) :
    assoc.{v}.reindex (splitEquiv a b) (assoc.{v}.comp (assocStdOp 2) (splitOps.{v} a b)) =
      assocStdOp (a + b) := by
  refine congrArg ULift.up (LinearOrder.ext fun x y ↦ ?_)
  change (sigmaLexLinearOrder _ _).le (splitEquiv a b x) (splitEquiv a b y) ↔ x ≤ y
  rw [sigmaLexLinearOrder_le_iff]
  obtain ⟨x' | x', rfl⟩ := finSumFinEquiv.surjective x <;>
  obtain ⟨y' | y', rfl⟩ := finSumFinEquiv.surjective y
  · rw [splitEquiv_inl, splitEquiv_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
    exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl (0 : Fin 2) hlt).elim)
        fun ⟨_, hle⟩ ↦ Fin.le_def.mpr hle,
      fun h ↦ Or.inr ⟨rfl, Fin.le_def.mp h⟩⟩
  · rw [splitEquiv_inl, splitEquiv_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    exact ⟨fun _ ↦ le_of_lt (Nat.lt_of_lt_of_le x'.isLt (Nat.le_add_right a y')),
      fun _ ↦ Or.inl Fin.zero_lt_one⟩
  · rw [splitEquiv_inr, splitEquiv_inl, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
    exact ⟨fun h ↦ False.elim (h.elim (fun hlt : (1 : Fin 2) < 0 ↦ absurd hlt (by decide))
        fun ⟨he, _⟩ ↦ by cases he),
      fun h ↦ False.elim (Nat.not_lt.mpr h (Nat.lt_of_lt_of_le y'.isLt (Nat.le_add_right a x')))⟩
  · rw [splitEquiv_inr, splitEquiv_inr, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
      Fin.natAdd_le_natAdd_iff]
    exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl (1 : Fin 2) hlt).elim) fun ⟨_, hle⟩ ↦ hle,
      fun h ↦ Or.inr ⟨rfl, h⟩⟩

private lemma app_assocStdOp_add {A : Type v} (α : assoc.{v} ⟶ typeEnd A) {a b : ℕ}
    (f : Fin (a + b) → A) :
    α.app (assocStdOp (a + b)) f =
      α.app (assocStdOp 2) (fun i ↦ if i = 0 then α.app (assocStdOp a) (fun j ↦ f (Fin.castAdd b j))
        else α.app (assocStdOp b) (fun j ↦ f (Fin.natAdd a j))) := by
  have h := congrFun (congrArg α.app (splitOps_reindex_comp.{v} a b)) f
  rw [α.map_reindex, α.map_comp] at h
  rw [← h]
  exact congrArg (α.app (assocStdOp 2)) <| funext fun i ↦ by fin_cases i <;> rfl

private lemma app_assocStdOp_one {A : Type v} (α : assoc.{v} ⟶ typeEnd A) (f : Fin 1 → A) :
    α.app (assocStdOp 1) f = f 0 := by
  let e : Fin 1 ≃ PUnit := Equiv.equivPUnit (Fin 1)
  have he : assoc.{v}.reindex e assoc.{v}.unit = assocStdOp 1 :=
    congrArg ULift.up (LinearOrder.ext fun x y ↦
      ⟨fun _ ↦ le_of_eq (Subsingleton.elim x y), fun _ ↦ trivial⟩)
  have h := congrFun (congrArg α.app he) f
  rw [α.map_reindex, α.map_unit] at h
  rw [← h]
  change f (e.symm PUnit.unit) = f 0
  rw [Subsingleton.elim (e.symm PUnit.unit) 0]

private lemma app_assocStdOp_congr {A : Type v} (α : assoc.{v} ⟶ typeEnd A) {m n : ℕ}
    (hm : m = n) (f : Fin n → A) :
    α.app (assocStdOp m) (f ∘ finCongr hm) = α.app (assocStdOp n) f := by
  subst hm; rfl

/-- `Monoid A` structure extracted from an operad morphism `α : assoc.{v} ⟶ typeEnd A`, with unit
`α.app (assocStdOp 0) Fin.elim0` and binary product
`a * b = α.app (assocStdOp 2) (fun i ↦ if i = 0 then a else b)`. -/
@[instance_reducible]
def monoidOfAssocToTypeEnd {A : Type v} (α : assoc.{v} ⟶ typeEnd A) : Monoid A where
  one := α.app (assocStdOp 0) Fin.elim0
  mul a b := α.app (assocStdOp 2) fun i ↦ if i = 0 then a else b
  one_mul a := by
    have h := app_assocStdOp_add α (a := 0) (b := 1) (fun _ ↦ a)
    have h1 : α.app (assocStdOp (0 + 1)) (fun _ ↦ a) = a :=
      (app_assocStdOp_congr α (Nat.zero_add 1) (fun _ : Fin 1 ↦ a)).trans (app_assocStdOp_one α _)
    rw [h1] at h
    refine Eq.trans ?_ h.symm
    refine congrArg (α.app (assocStdOp 2)) (funext fun i ↦ ?_)
    by_cases hi : i = 0
    · subst hi; exact congrArg (α.app (assocStdOp 0)) (funext fun j ↦ Fin.elim0 j)
    · simp only [hi, ↓reduceIte]
  mul_one a := by
    have h := app_assocStdOp_add α (a := 1) (b := 0) (fun _ ↦ a)
    rw [app_assocStdOp_one α (f := fun _ : Fin (1 + 0) ↦ a)] at h
    refine Eq.trans ?_ h.symm
    refine congrArg (α.app (assocStdOp 2)) (funext fun i ↦ ?_)
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]
    · simp only [hi, ↓reduceIte]
      exact congrArg (α.app (assocStdOp 0)) (funext fun j ↦ Fin.elim0 j)
  mul_assoc a b c := by
    let f : Fin 3 → A := ![a, b, c]
    have hL : α.app (assocStdOp 3) f =
        α.app (assocStdOp 2) (fun i ↦ if i = 0 then
          α.app (assocStdOp 2) (fun j ↦ if j = 0 then a else b) else c) := by
      rw [app_assocStdOp_add α (a := 2) (b := 1) f, app_assocStdOp_one α]
      refine congrArg (α.app (assocStdOp 2)) <| funext fun i ↦ ?_
      fin_cases i
      · exact congrArg (α.app (assocStdOp 2)) (funext fun j ↦ by fin_cases j <;> rfl)
      · rfl
    have hR : α.app (assocStdOp 3) f =
        α.app (assocStdOp 2) (fun i ↦ if i = 0 then a else
          α.app (assocStdOp 2) (fun j ↦ if j = 0 then b else c)) := by
      rw [← app_assocStdOp_congr α (show 1 + 2 = 3 by omega) f,
        app_assocStdOp_add α (a := 1) (b := 2), app_assocStdOp_one α]
      refine congrArg (α.app (assocStdOp 2)) <| funext fun i ↦ ?_
      fin_cases i
      · rfl
      · exact congrArg (α.app (assocStdOp 2)) (funext fun j ↦ by fin_cases j <;> rfl)
    exact hL.symm.trans hR

/-- The unit of `monoidOfAssocToTypeEnd α` is the nullary operation `assocStdOp 0`. -/
lemma monoidOfAssocToTypeEnd_one {A : Type v} (α : assoc.{v} ⟶ typeEnd A) :
    (monoidOfAssocToTypeEnd α).one = α.app (assocStdOp 0) Fin.elim0 := rfl

/-- Multiplication in `monoidOfAssocToTypeEnd α` evaluates `assocStdOp 2`. -/
lemma monoidOfAssocToTypeEnd_mul {A : Type v} (α : assoc.{v} ⟶ typeEnd A) (a b : A) :
    (monoidOfAssocToTypeEnd α).mul a b = α.app (assocStdOp 2) (fun i ↦ if i = 0 then a else b) :=
  rfl

private lemma app_assocStdOp_eq_prod {A : Type v} (α : assoc.{v} ⟶ typeEnd A) :
    ∀ {n : ℕ} (f : Fin n → A),
      α.app (assocStdOp n) f =
        @List.prod A (monoidOfAssocToTypeEnd α).toMul (monoidOfAssocToTypeEnd α).toOne
          (List.ofFn f)
  | 0, f => by
    let _ := monoidOfAssocToTypeEnd α
    rw [List.ofFn_zero, List.prod_nil]
    exact congrArg (α.app (assocStdOp 0)) (funext fun i ↦ Fin.elim0 i)
  | n + 1, f => by
    let _ := monoidOfAssocToTypeEnd α
    rw [List.ofFn_succ, List.prod_cons, ← app_assocStdOp_congr α (Nat.add_comm 1 n) f,
      app_assocStdOp_add α (a := 1) (b := n), app_assocStdOp_one α]
    change α.app (assocStdOp 2) _ = α.app (assocStdOp 2) _
    refine congrArg (α.app (assocStdOp 2)) <| funext fun i ↦ ?_
    fin_cases i
    · rfl
    · dsimp only [Fin.one_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
      rw [← app_assocStdOp_eq_prod α (fun j ↦ f j.succ)]
      exact congrArg (α.app (assocStdOp n)) (funext fun j ↦ congrArg f (Fin.ext (Nat.add_comm 1 j)))

/-- Extracting the monoid from `assocToTypeEndOfMonoid A` recovers the original `Monoid A`
instance. -/
@[simp, grind =]
theorem monoidOfAssocToTypeEnd_assocToTypeEndOfMonoid (A : Type v) [m : Monoid A] :
    monoidOfAssocToTypeEnd (assocToTypeEndOfMonoid A) = m := by
  refine Monoid.ext (funext fun a ↦ funext fun b ↦ ?_)
  change (assocToTypeEndOfMonoid A).app (assocStdOp 2) (fun i ↦ if i = 0 then a else b) = a * b
  rw [assocToTypeEndOfMonoid_app, assocStdOp_down, orderedProd_fin_two_std]
  simp

/-- Forming the `assoc`-algebra morphism of `monoidOfAssocToTypeEnd α` recovers `α` on all finite
input sets. -/
theorem assocToTypeEndOfMonoid_monoidOfAssocToTypeEnd {A : Type v}
    (α : assoc.{v} ⟶ typeEnd A) :
    @assocToTypeEndOfMonoid A (monoidOfAssocToTypeEnd α) = α := by
  let _ : Monoid A := monoidOfAssocToTypeEnd α
  ext I _ θ
  funext a
  let e : I ≃ Fin (Nat.card I) := (orderIsoFin θ.down).symm
  have hθ : θ = assoc.{v}.reindex e (assocStdOp (Nat.card I)) := by
    rcases θ with ⟨l⟩
    refine congrArg ULift.up (LinearOrder.ext fun x y ↦ ?_)
    change l.le x y ↔ e x ≤ e y
    rw [← orderIsoFin_le_iff l (e x) (e y)]
    simp [e]
  conv_rhs => rw [hθ, α.map_reindex]
  change (List.ofFn fun k ↦ a (orderIsoFin θ.down k)).prod =
    α.app (assocStdOp (Nat.card I)) (a ∘ e.symm)
  rw [app_assocStdOp_eq_prod α (a ∘ e.symm)]
  rfl

/-- Canonical bijection `(assoc.{v} ⟶ typeEnd A) ≃ Monoid A` classifying set-theoretic algebras
over the associative operad as monoids. -/
noncomputable def assocHomTypeEndEquivMonoid (A : Type v) :
    (assoc.{v} ⟶ typeEnd A) ≃ Monoid A where
  toFun := monoidOfAssocToTypeEnd
  invFun m := @assocToTypeEndOfMonoid A m
  left_inv := assocToTypeEndOfMonoid_monoidOfAssocToTypeEnd
  right_inv m := @monoidOfAssocToTypeEnd_assocToTypeEndOfMonoid A m

/-- Forward evaluation of `assocHomTypeEndEquivMonoid A`. -/
@[simp, grind =]
lemma assocHomTypeEndEquivMonoid_apply {A : Type v} (α : assoc.{v} ⟶ typeEnd A) :
    assocHomTypeEndEquivMonoid A α = monoidOfAssocToTypeEnd α := rfl

/-- Inverse evaluation of `assocHomTypeEndEquivMonoid A`. -/
@[simp, grind =]
lemma assocHomTypeEndEquivMonoid_symm_apply (A : Type v) (m : Monoid A) :
    (assocHomTypeEndEquivMonoid A).symm m = @assocToTypeEndOfMonoid A m := rfl

private lemma map_list_prod {A B : Type v} [Monoid A] [Monoid B] {f : A → B}
    (h1 : f 1 = 1) (hmul : ∀ x y, f (x * y) = f x * f y) :
    ∀ L : List A, f L.prod = (L.map f).prod
  | [] => by simp [h1]
  | x :: xs => by simp [hmul, map_list_prod h1 hmul xs]

/-- A map `f : A → B` between monoids commutes with all operations of `assocToTypeEndOfMonoid` if
and only if `f` preserves `1` and `*` (equivalently lifts to a `MonoidHom` `A →* B`). -/
theorem map_assocToTypeEndOfMonoid_iff {A B : Type v} [Monoid A] [Monoid B] (f : A → B) :
    (∀ {I : Type} [Finite I] (θ : assoc.{v}.Op I) (a : I → A),
      f ((assocToTypeEndOfMonoid A).app θ a) = (assocToTypeEndOfMonoid B).app θ (f ∘ a)) ↔
      f 1 = 1 ∧ ∀ x y : A, f (x * y) = f x * f y := by
  constructor
  · intro hf
    refine ⟨?_, fun x y ↦ ?_⟩
    · have h0 := hf (assocStdOp 0) Fin.elim0
      simpa using h0
    · have h2 := hf (assocStdOp 2) (fun i ↦ if i = 0 then x else y)
      simp only [assocToTypeEndOfMonoid_app, assocStdOp_down, orderedProd_fin_two_std,
        Function.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff] at h2
      exact h2
  · rintro ⟨h1, hmul⟩ I _ θ a
    simp only [assocToTypeEndOfMonoid_app, orderedProd_def, Function.comp_apply]
    rw [map_list_prod h1 hmul, List.map_ofFn]
    rfl

/-- Equivalent `MonoidHom`-lifting form of `map_assocToTypeEndOfMonoid_iff`. -/
theorem exists_monoidHom_iff_map_assocToTypeEndOfMonoid {A B : Type v} [Monoid A] [Monoid B]
    (f : A → B) :
    (∃ φ : A →* B, ⇑φ = f) ↔
      ∀ {I : Type} [Finite I] (θ : assoc.{v}.Op I) (a : I → A),
        f ((assocToTypeEndOfMonoid A).app θ a) = (assocToTypeEndOfMonoid B).app θ (f ∘ a) := by
  rw [map_assocToTypeEndOfMonoid_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨φ.map_one, φ.map_mul⟩,
    fun ⟨h1, hmul⟩ ↦ ⟨{ toFun := f, map_one' := h1, map_mul' := hmul }, rfl⟩⟩

end MonoidClassification

section CommutativeAndOppositeCompatibility

/-- Canonical `comm`-algebra structure `comm ⟶ typeEnd A` induced by a `CommMonoid A` structure,
evaluating the unique `I`-ary operation as the unordered finite product over `I`. -/
noncomputable def commToTypeEndOfCommMonoid (A : Type v) [CommMonoid A] :
    comm.{v} ⟶ typeEnd A where
  app {I} _ _ a := ∏ k : Fin (Nat.card I), a ((Finite.equivFin I).symm k)
  map_unit := by
    funext a
    have hc : Nat.card PUnit.{1} = 1 := Nat.card_unique
    have hp := Equiv.prod_comp (finCongr hc).symm (fun k ↦ a ((Finite.equivFin PUnit).symm k))
    rw [← hp]
    exact Fin.prod_univ_one _
  map_reindex {I I'} _ _ e _ := by
    funext a
    change (∏ k, a ((Finite.equivFin I').symm k)) = ∏ k, a (e.symm ((Finite.equivFin I).symm k))
    let f : Fin (Nat.card I') ≃ Fin (Nat.card I) :=
      ((Finite.equivFin I').symm.trans e).trans (Finite.equivFin I)
    simpa [f] using Equiv.prod_comp f (fun k ↦ a (e.symm ((Finite.equivFin I).symm k)))
  map_comp {I} _ {J} _ _ _ := by
    funext x
    let eI := Finite.equivFin I
    let eJ := fun i ↦ Finite.equivFin (J i)
    let eSig := Finite.equivFin (Σ i, J i)
    change (∏ k, x (eSig.symm k)) =
      ∏ k : Fin (Nat.card I), ∏ l : Fin (Nat.card (J (eI.symm k))), x ⟨eI.symm k, (eJ _).symm l⟩
    rw [← @Fintype.prod_sigma (Fin (Nat.card I)) (fun k ↦ Fin (Nat.card (J (eI.symm k))))
      A _ _ _ (fun p ↦ x ⟨eI.symm p.1, (eJ _).symm p.2⟩)]
    let g : (Σ k : Fin (Nat.card I), Fin (Nat.card (J (eI.symm k)))) ≃
        Fin (Nat.card (Σ i, J i)) :=
      (Equiv.sigmaCongr eI.symm fun k ↦ (eJ (eI.symm k)).symm).trans eSig
    simpa [g, Equiv.sigmaCongr] using (Equiv.prod_comp g (fun k ↦ x (eSig.symm k))).symm

/-- Evaluation of `commToTypeEndOfCommMonoid A` as a finite product over `Fin (Nat.card I)`. -/
@[simp, grind =]
lemma commToTypeEndOfCommMonoid_app (A : Type v) [CommMonoid A] {I : Type} [Finite I]
    (θ : comm.{v}.Op I) (a : I → A) :
    (commToTypeEndOfCommMonoid A).app θ a =
      ∏ k : Fin (Nat.card I), a ((Finite.equivFin I).symm k) := rfl

/-- Pulling back `commToTypeEndOfCommMonoid A` along the terminal morphism `toComm assoc` yields
`assocToTypeEndOfMonoid A` for every commutative monoid `A`. -/
@[simp, grind =]
theorem toComm_comp_commToTypeEndOfCommMonoid (A : Type v) [CommMonoid A] :
    toComm assoc.{v} ≫ commToTypeEndOfCommMonoid A = assocToTypeEndOfMonoid A := by
  ext I _ θ
  funext a
  rw [comp_app, commToTypeEndOfCommMonoid_app, assocToTypeEndOfMonoid_app,
    orderedProd_def, List.prod_ofFn]
  let f : Fin (Nat.card I) ≃ Fin (Nat.card I) :=
    (Finite.equivFin I).symm.trans (orderIsoFin θ.down).symm
  simpa [f] using (Equiv.prod_comp f (fun k ↦ a (orderIsoFin θ.down k)))

/-- For a monoid `A`, `assocToTypeEndOfMonoid A` factors through `toComm assoc : assoc ⟶ comm` if
and only if multiplication in `A` is commutative. -/
theorem exists_toComm_comp_eq_assocToTypeEndOfMonoid_iff (A : Type v) [Monoid A] :
    (∃ ψ : comm.{v} ⟶ typeEnd A, toComm assoc.{v} ≫ ψ = assocToTypeEndOfMonoid A) ↔
      ∀ a b : A, a * b = b * a := by
  constructor
  · rintro ⟨ψ, hψ⟩ a b
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let u : Fin 2 → A := fun i ↦ if i = 0 then a else b
    have h1 := congrFun (congrArg (fun k : assoc.{v} ⟶ typeEnd A ↦ k.app (assocStdOp 2)) hψ) u
    have h2 := congrFun
      (congrArg (fun k : assoc.{v} ⟶ typeEnd A ↦ k.app (assoc.{v}.reindex τ (assocStdOp 2))) hψ) u
    have hsame : (toComm assoc.{v} ≫ ψ).app (assocStdOp 2) u =
        (toComm assoc.{v} ≫ ψ).app (assoc.{v}.reindex τ (assocStdOp 2)) u := by
      rw [comp_app, comp_app, Subsingleton.elim
        ((toComm assoc.{v}).app (assocStdOp 2))
        ((toComm assoc.{v}).app (assoc.{v}.reindex τ (assocStdOp 2)))]
    have heq := (h1.symm.trans hsame).trans h2
    rw [(assocToTypeEndOfMonoid A).map_reindex, typeEnd_reindex_apply,
      assocToTypeEndOfMonoid_app, assocToTypeEndOfMonoid_app, assocStdOp_down,
      orderedProd_fin_two_std, orderedProd_fin_two_std] at heq
    simpa [u, τ] using heq
  · intro hcomm
    let cm : CommMonoid A := { ‹Monoid A› with mul_comm := hcomm }
    exact ⟨@commToTypeEndOfCommMonoid A cm, @toComm_comp_commToTypeEndOfCommMonoid A cm⟩

private lemma unop_prod_map_op {M : Type v} [Monoid M] :
    ∀ L : List M, MulOpposite.unop ((L.map MulOpposite.op).prod) = L.reverse.prod
  | [] => rfl
  | x :: xs => by simp [List.prod_append, unop_prod_map_op xs]

/-- Precomposing `assocToTypeEndOfMonoid A` with `assocOp` reverses binary multiplication,
recovering the opposite monoid structure `(a, b) ↦ b * a` on `A`. -/
theorem monoidOfAssocOpComp_mul (A : Type v) [Monoid A] (a b : A) :
    (monoidOfAssocToTypeEnd (assocOp.{v} ≫ assocToTypeEndOfMonoid A)).mul a b = b * a := by
  rw [monoidOfAssocToTypeEnd_mul, comp_app, assocOp_app_assocStdOp_two,
    (assocToTypeEndOfMonoid A).map_reindex, typeEnd_reindex_apply,
    assocToTypeEndOfMonoid_app, assocStdOp_down, orderedProd_fin_two_std]
  simp

/-- Precomposing `assocToTypeEndOfMonoid A` with `assocOp` evaluates every `I`-ary operation as
the `MulOpposite` ordered product. -/
theorem assocOp_comp_assocToTypeEndOfMonoid_apply (A : Type v) [Monoid A] {I : Type} [Finite I]
    (θ : assoc.{v}.Op I) (a : I → A) :
    (assocOp.{v} ≫ assocToTypeEndOfMonoid A).app θ a =
      MulOpposite.unop ((assocToTypeEndOfMonoid Aᵐᵒᵖ).app θ (MulOpposite.op ∘ a)) := by
  rw [comp_app, assocToTypeEndOfMonoid_app, assocToTypeEndOfMonoid_app, assocOp_app_down,
    orderedProd_def, orderedProd_def, orderIsoFin_dual]
  dsimp only [Function.comp_apply]
  have hmo : (List.ofFn fun k ↦ MulOpposite.op (a (orderIsoFin θ.down k))) =
      (List.ofFn fun k ↦ a (orderIsoFin θ.down k)).map MulOpposite.op := by
    rw [List.map_ofFn]; rfl
  rw [hmo, unop_prod_map_op]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.length_ofFn, List.getElem_ofFn, Equiv.trans_apply, Fin.revPerm_apply,
    List.getElem_reverse]
  congr 2
  ext
  simp only [Fin.val_rev]; omega

/-- Endomorphism-operad morphism `typeEnd X ⟶ typeEnd Y` induced by `e : X ≃ Y`. -/
def typeEndHomOfEquiv {X Y : Type v} (e : X ≃ Y) : typeEnd X ⟶ typeEnd Y where
  app θ y := e (θ (e.symm ∘ y))
  map_unit := by funext y; simp
  map_reindex _ _ := rfl
  map_comp θ φ := by
    funext y
    change e (θ (fun i ↦ φ i (fun j ↦ e.symm (y ⟨i, j⟩)))) =
      e (θ (fun i ↦ e.symm (e (φ i (fun j ↦ e.symm (y ⟨i, j⟩))))))
    simp

/-- Evaluation of `typeEndHomOfEquiv e` by conjugating with `e` and `e.symm`. -/
@[simp, grind =]
lemma typeEndHomOfEquiv_app {X Y : Type v} (e : X ≃ Y) {I : Type} [Finite I]
    (θ : (typeEnd X).Op I) (y : I → Y) :
    (typeEndHomOfEquiv e).app θ y = e (θ (e.symm ∘ y)) := rfl

/-- Equivalence of endomorphism operads `typeEnd X ≅ typeEnd Y` induced by a bijection `X ≃ Y`. -/
def typeEndIsoOfEquiv {X Y : Type v} (e : X ≃ Y) : typeEnd X ≅ typeEnd Y where
  hom := typeEndHomOfEquiv e
  inv := typeEndHomOfEquiv e.symm
  hom_inv_id := by
    ext I _ θ; funext x
    change e.symm (e (θ (fun i ↦ e.symm (e (x i))))) = θ x; simp
  inv_hom_id := by
    ext I _ θ; funext y
    change e (e.symm (θ (fun i ↦ e (e.symm (y i))))) = θ y; simp

/-- The forward morphism of `typeEndIsoOfEquiv e` is `typeEndHomOfEquiv e`. -/
@[simp, grind =]
lemma typeEndIsoOfEquiv_hom {X Y : Type v} (e : X ≃ Y) :
    (typeEndIsoOfEquiv e).hom = typeEndHomOfEquiv e := rfl

/-- The inverse morphism of `typeEndIsoOfEquiv e` is `typeEndHomOfEquiv e.symm`. -/
@[simp, grind =]
lemma typeEndIsoOfEquiv_inv {X Y : Type v} (e : X ≃ Y) :
    (typeEndIsoOfEquiv e).inv = typeEndHomOfEquiv e.symm := rfl

/-- Precomposing `assocToTypeEndOfMonoid A` with `assocOp` equals `assocToTypeEndOfMonoid Aᵐᵒᵖ`
conjugated by `MulOpposite.opEquiv : A ≃ Aᵐᵒᵖ`. -/
theorem assocOp_comp_assocToTypeEndOfMonoid (A : Type v) [Monoid A] :
    assocOp.{v} ≫ assocToTypeEndOfMonoid A =
      assocToTypeEndOfMonoid Aᵐᵒᵖ ≫ (typeEndIsoOfEquiv MulOpposite.opEquiv).inv := by
  ext I _ θ
  funext a
  exact assocOp_comp_assocToTypeEndOfMonoid_apply A θ a

/-- The `assoc`-algebra structure on `ULift.{v} (Equiv.Perm (Fin 3))` does not factor through
`toComm assoc : assoc ⟶ comm` because `(0 1)` and `(1 2)` do not commute in
`Equiv.Perm (Fin 3)`. -/
theorem not_exists_toComm_comp_perm_fin3 :
    ¬ ∃ ψ : comm.{v} ⟶ typeEnd (ULift.{v} (Equiv.Perm (Fin 3))),
      toComm assoc.{v} ≫ ψ = assocToTypeEndOfMonoid (ULift.{v} (Equiv.Perm (Fin 3))) := by
  rw [exists_toComm_comp_eq_assocToTypeEndOfMonoid_iff]
  intro hcomm
  have h := congrArg ULift.down
    (hcomm (ULift.up (Equiv.swap (0 : Fin 3) 1)) (ULift.up (Equiv.swap (1 : Fin 3) 2)))
  change Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 =
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 at h
  revert h; decide

/-- The associative operad `assoc` is not isomorphic to the commutative operad `comm`. -/
theorem not_nonempty_iso_assoc_comm : ¬ Nonempty (assoc.{v} ≅ comm.{v}) := by
  rintro ⟨e⟩
  have he : e.hom = toComm assoc.{v} := hom_ext_comm _ _
  exact not_exists_toComm_comp_perm_fin3
    ⟨e.inv ≫ assocToTypeEndOfMonoid (ULift.{v} (Equiv.Perm (Fin 3))), by
      rw [← he, ← Category.assoc, e.hom_inv_id, Category.id_comp]⟩

end CommutativeAndOppositeCompatibility

end Operad

end CategoryTheory
