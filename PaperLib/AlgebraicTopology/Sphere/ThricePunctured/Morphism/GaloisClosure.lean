/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.Morphism.Basic
public import PaperLib.Combinatorics.PermutationTriple.GaloisClosure

import TauCeti.AlgebraicTopology.ThricePuncturedSphere.ActionCover

/-!
# Action-Cover Realizations, Block Quotients, and Topological Galois Closures

This module realizes connected permutation triples, intermediate block quotients, and Galois
closures as connected fiber-numbered covers of the thrice-punctured sphere via action covers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Using the covering-morphism
equivalence from `PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.Morphism.Basic`, it
constructs surjective intermediate block-quotient and Galois-closure projections, proves
regularity, invariant preservation, genus-geometry trichotomy, and deck-group isomorphisms for
topological Galois closures, and constructs concrete separating covers in degrees `2`, `3`, `4`,
and `12`.

## Main definitions

- `PaperLib.PermutationTriple.toConnectedFiberNumberedCover`,
  `PaperLib.PermutationTriple.blockActionCover`, `PaperLib.PermutationTriple.galoisProjHom`:
  action-cover realizations of connected permutation triples and intermediate block quotients, and
  the Galois sheet evaluation morphism.
- `PaperLib.ConnectedFiberNumberedCover.blockQuotient`,
  `PaperLib.ConnectedFiberNumberedCover.blockQuotientProj`,
  `PaperLib.ConnectedFiberNumberedCover.galoisClosure`,
  `PaperLib.ConnectedFiberNumberedCover.galoisClosureProjAt`,
  `PaperLib.ConnectedFiberNumberedCover.galoisClosureProj`: intermediate block covers, topological
  Galois closures, and their canonical covering projections.
- `PaperLib.ConnectedFiberNumberedCover.deckGaloisClosureMulEquiv`,
  `PaperLib.ConnectedFiberNumberedCover.deckGaloisClosureMulEquivMonodromyGroup`: group
  isomorphisms identifying the deck group of the topological Galois closure with the opposite
  monodromy group and with the monodromy group itself.
- `PaperLib.ConnectedFiberNumberedCover.torusCover`,
  `PaperLib.ConnectedFiberNumberedCover.s3Cover`,
  `PaperLib.ConnectedFiberNumberedCover.cyclicThreeCover`,
  `PaperLib.ConnectedFiberNumberedCover.tetrahedralCover`: concrete connected covers in degrees
  `3` and `4` realizing the torus, symmetric `S₃`, cyclic `C₃`, and alternating `A₄` triples.

## Main results

- `PaperLib.ConnectedFiberNumberedCover.surjective_blockQuotientProj`,
  `PaperLib.ConnectedFiberNumberedCover.surjective_galoisClosureProj`,
  `PaperLib.ConnectedFiberNumberedCover.ncard_preimage_homToTripleHom_galoisClosureProj_mul`:
  surjectivity and uniform sheet-fiber cardinality of block-quotient and Galois projections.
- `PaperLib.ConnectedFiberNumberedCover.isRegular_galoisClosure`,
  `PaperLib.ConnectedFiberNumberedCover.natCard_deck_galoisClosure`,
  `PaperLib.ConnectedFiberNumberedCover.natCard_deck_galoisClosure_eq_card_monodromyGroup`:
  universal regularity and deck-group order of topological Galois closures.
- `PaperLib.ConnectedFiberNumberedCover.orderTriple_galoisClosure`,
  `PaperLib.ConnectedFiberNumberedCover.geometryType_galoisClosure`,
  `PaperLib.ConnectedFiberNumberedCover.genus_le_genus_galoisClosure`,
  `PaperLib.ConnectedFiberNumberedCover.geometryType_eq_spherical_iff_genus_galoisClosure_eq_zero`,
  `PaperLib.ConnectedFiberNumberedCover.geometryType_eq_euclidean_iff_genus_galoisClosure_eq_one`,
  `PaperLib.ConnectedFiberNumberedCover.geometryType_eq_hyperbolic_iff_two_le_genus_galoisClosure`:
  peripheral order and geometry preservation, genus monotonicity, and genus-geometry trichotomy.
- `PaperLib.ConnectedFiberNumberedCover.exists_galoisClosure_s3Cover_six`,
  `PaperLib.ConnectedFiberNumberedCover.isEmpty_hom_cyclicThreeCover_s3Cover`,
  `PaperLib.ConnectedFiberNumberedCover.exists_galoisClosure_tetrahedralCover_twelve`: concrete
  Galois-closure degree and genus jumps and covering-morphism obstructions.

## References

- Ernesto Girondo and Gabino González-Diez (2012), *Introduction to Compact Riemann Surfaces and
  Dessins d'Enfants*, London Mathematical Society Student Texts 79, Cambridge University Press,
  `doi:10.1017/CBO9781139048910`.
- Sergei K. Lando and Alexander K. Zvonkin (2004), *Graphs on Surfaces and Their Applications*,
  Encyclopaedia of Mathematical Sciences 141, Springer, `doi:10.1007/978-3-540-38361-1`.
- Allen Hatcher (2002), *Algebraic Topology*, Cambridge University Press, ISBN `0-521-79540-0`.
-/

public section
noncomputable section

open CategoryTheory Equiv Equiv.Perm Function MulAction
open TauCeti TauCeti.ThricePuncturedSphere
open scoped Pointwise

namespace PaperLib

/-! ### 1. Action-cover realizations, intermediate block covers, and Galois closures -/

namespace PermutationTriple

/-- Concrete realization of a connected permutation triple `t : TauCeti.PermutationTriple n` as a
fiber-numbered connected cover of the thrice-punctured sphere via `t.actionCover`. -/
def toConnectedFiberNumberedCover {n : ℕ} {t : TauCeti.PermutationTriple n}
    (ht : t.IsConnected) :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n :=
  have hp : PathConnectedSpace (t.actionCover : TopCat) :=
    (t.actionCover.isCoveringMap_proj.isConnected_monodromyTriple_iff t.actionCoverNumbering).mp
      (t.monodromyTriple_actionCover.symm ▸ ht)
  have : ConnectedSpace (t.actionCover : TopCat) := hp.connectedSpace
  ⟨ConnectedCoveringSpace.mk t.actionCover.proj t.actionCover.isCoveringMap_proj,
    t.actionCoverNumbering⟩

/-- The underlying monodromy triple of `toConnectedFiberNumberedCover ht` is `t`. -/
theorem coe_connectedTriple_toConnectedFiberNumberedCover {n : ℕ}
    {t : TauCeti.PermutationTriple n} (ht : t.IsConnected) :
    ((toConnectedFiberNumberedCover ht).connectedTriple : TauCeti.PermutationTriple n) = t := by
  rw [ConnectedFiberNumberedCover.coe_connectedTriple]
  exact t.monodromyTriple_actionCover

/-- The bundled connected monodromy triple of `toConnectedFiberNumberedCover ht` is `⟨t, ht⟩`. -/
@[simp]
theorem connectedTriple_toConnectedFiberNumberedCover {n : ℕ}
    {t : TauCeti.PermutationTriple n} (ht : t.IsConnected) :
    (toConnectedFiberNumberedCover ht).connectedTriple = ⟨t, ht⟩ :=
  Subtype.ext (coe_connectedTriple_toConnectedFiberNumberedCover ht)

/-- The intermediate block action cover associated to `t.blockQuotient B e`. -/
@[expose]
def blockActionCover {n k : ℕ} (t : TauCeti.PermutationTriple n) (B : Set (Fin n))
    (e : orbit t.monodromyGroup B ≃ Fin k) :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt k :=
  toConnectedFiberNumberedCover (t.isConnected_blockQuotient B e)

/-- The underlying monodromy triple of `blockActionCover t B e` is `t.blockQuotient B e`. -/
theorem coe_connectedTriple_blockActionCover {n k : ℕ} (t : TauCeti.PermutationTriple n)
    (B : Set (Fin n)) (e : orbit t.monodromyGroup B ≃ Fin k) :
    ((blockActionCover t B e).connectedTriple : TauCeti.PermutationTriple k) =
      t.blockQuotient B e :=
  coe_connectedTriple_toConnectedFiberNumberedCover _

/-- The Galois evaluation projection `t.galoisProj e x₀` packaged as a triple morphism
`Hom (t.galoisClosure e) t`. -/
@[expose]
def galoisProjHom {n M : ℕ} (t : TauCeti.PermutationTriple n) (e : t.monodromyGroup ≃ Fin M)
    (x₀ : Fin n) : TauCeti.PermutationTriple.Hom (t.galoisClosure e) t :=
  ⟨t.galoisProj e x₀, t.galoisProj_σ0 e x₀, t.galoisProj_σ1 e x₀⟩

/-- Pointwise evaluation of `galoisProjHom` applies `e.symm i` to `x₀`. -/
@[simp, grind =]
theorem galoisProjHom_apply {n M : ℕ} (t : TauCeti.PermutationTriple n)
    (e : t.monodromyGroup ≃ Fin M) (x₀ : Fin n) (i : Fin M) :
    galoisProjHom t e x₀ i = (e.symm i : Perm (Fin n)) x₀ :=
  t.galoisProj_apply e x₀ i

end PermutationTriple

namespace ConnectedFiberNumberedCover

/-- The intermediate block cover of `c` associated to `B` and translate numbering `e`. -/
@[expose]
def blockQuotient {n k : ℕ}
    (c : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
    (B : Set (Fin n))
    (e : orbit (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup B ≃ Fin k) :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt k :=
  PermutationTriple.blockActionCover (c.connectedTriple : TauCeti.PermutationTriple n) B e

/-- The underlying monodromy triple of `blockQuotient c B e` is `t.blockQuotient B e`. -/
theorem coe_connectedTriple_blockQuotient {n k : ℕ}
    (c : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
    (B : Set (Fin n))
    (e : orbit (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup B ≃ Fin k) :
    ((blockQuotient c B e).connectedTriple : TauCeti.PermutationTriple k) =
      (c.connectedTriple : TauCeti.PermutationTriple n).blockQuotient B e :=
  PermutationTriple.coe_connectedTriple_blockActionCover _ B e

section GaloisClosureDef

variable {n M : ℕ}
  (c : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
  (e : (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup ≃ Fin M)

/-- The **topological Galois closure** of `c` with respect to `e`, realizing `galoisClosure e`. -/
@[expose]
def galoisClosure :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt M :=
  PermutationTriple.toConnectedFiberNumberedCover
    ((c.connectedTriple : TauCeti.PermutationTriple n).isConnected_galoisClosure e)

/-- The underlying monodromy triple of `galoisClosure c e` is `t.galoisClosure e`. -/
theorem coe_connectedTriple_galoisClosure :
    ((galoisClosure c e).connectedTriple : TauCeti.PermutationTriple M) =
      (c.connectedTriple : TauCeti.PermutationTriple n).galoisClosure e :=
  PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover _

/-- Bundled connected monodromy triple of `galoisClosure c e`. -/
@[simp]
theorem connectedTriple_galoisClosure :
    (galoisClosure c e).connectedTriple =
      ⟨(c.connectedTriple : TauCeti.PermutationTriple n).galoisClosure e,
        (c.connectedTriple : TauCeti.PermutationTriple n).isConnected_galoisClosure e⟩ :=
  Subtype.ext (coe_connectedTriple_galoisClosure c e)

end GaloisClosureDef

/-! ### 2. Block-quotient projections and topological Galois closure properties -/

section BlockQuotientProj

variable {n k : ℕ}
  (c : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
  {B : Set (Fin n)}
  (hB : IsBlock (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup B)
  (hBne : B.Nonempty)
  (e : orbit (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup B ≃ Fin k)

/-- The canonical surjective intermediate covering morphism
`c.cover ⟶ (blockQuotient c B e).cover` induced by a nonempty block of imprimitivity `B` for
`c`. -/
def blockQuotientProj : c.cover ⟶ (blockQuotient c B e).cover :=
  let φ := TauCeti.PermutationTriple.Hom.ofBlockIndex c.connectedTriple.2.isPretransitive hB hBne e
  (homEquivTripleHom c (blockQuotient c B e)).symm
    ⟨φ, fun i ↦ by rw [coe_connectedTriple_blockQuotient]; exact φ.map_σ0 i,
      fun i ↦ by rw [coe_connectedTriple_blockQuotient]; exact φ.map_σ1 i⟩

/-- Sheet action of `blockQuotientProj c hB hBne e` equals `blockIndex`. -/
theorem homToTripleHom_blockQuotientProj_apply (i : Fin n) :
    homToTripleHom c (blockQuotient c B e) (blockQuotientProj c hB hBne e) i =
      (c.connectedTriple : TauCeti.PermutationTriple n).blockIndex
        c.connectedTriple.2.isPretransitive hB hBne e i := by
  change homToTripleHom c (blockQuotient c B e)
    ((homEquivTripleHom c (blockQuotient c B e)).symm _) i = _
  rw [homToTripleHom_homEquivTripleHom_symm]
  rfl

/-- The intermediate block-quotient morphism `blockQuotientProj c hB hBne e` is surjective. -/
theorem surjective_blockQuotientProj : Surjective (blockQuotientProj c hB hBne e).hom.left :=
  PaperLib.ConnectedCoveringSpace.surjective_hom_left _

end BlockQuotientProj

section GaloisClosure

variable {n M : ℕ}
  (c : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
  (e : (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup ≃ Fin M)

include e in
/-- The degree `M` of `galoisClosure c e` equals the cardinality of the monodromy group of `c`. -/
theorem degree_galoisClosure_eq :
    M = Nat.card (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup :=
  (c.connectedTriple : TauCeti.PermutationTriple n).degree_galoisClosure_eq e

include e in
/-- Every topological Galois closure has positive degree `M ≥ 1`. -/
theorem degree_galoisClosure_pos : 0 < M :=
  (c.connectedTriple : TauCeti.PermutationTriple n).degree_galoisClosure_pos e

/-- **Topological Galois closure regularity.** `(galoisClosure c e).cover.proj` is regular. -/
theorem isRegular_galoisClosure : Deck.IsRegular ⇑(galoisClosure c e).cover.proj := by
  rw [ConnectedFiberNumberedCover.isRegular_proj_iff, coe_connectedTriple_galoisClosure]
  exact (c.connectedTriple : TauCeti.PermutationTriple n).isRegular_galoisClosure e

/-- The deck group of `galoisClosure c e` has cardinality `M`. -/
@[simp]
theorem natCard_deck_galoisClosure :
    Nat.card (deck ⇑(galoisClosure c e).cover.proj) = M :=
  ((galoisClosure c e).isRegular_iff_card_deck).mp <| by
    rw [coe_connectedTriple_galoisClosure]
    exact (c.connectedTriple : TauCeti.PermutationTriple n).isRegular_galoisClosure e

/-- The deck group of `galoisClosure c e` has order equal to the monodromy group order of `c`. -/
theorem natCard_deck_galoisClosure_eq_card_monodromyGroup :
    Nat.card (deck ⇑(galoisClosure c e).cover.proj) =
      Nat.card (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup :=
  (natCard_deck_galoisClosure c e).trans (degree_galoisClosure_eq c e)

/-- The intermediate covering morphism `(galoisClosure c e).cover ⟶ c.cover` at sheet `x₀`. -/
def galoisClosureProjAt (x₀ : Fin n) : (galoisClosure c e).cover ⟶ c.cover :=
  let φ := PermutationTriple.galoisProjHom (c.connectedTriple : TauCeti.PermutationTriple n) e x₀
  (homEquivTripleHom (galoisClosure c e) c).symm
    ⟨φ, fun i ↦ by rw [coe_connectedTriple_galoisClosure]; exact φ.map_σ0 i,
      fun i ↦ by rw [coe_connectedTriple_galoisClosure]; exact φ.map_σ1 i⟩

/-- Sheet action of `galoisClosureProjAt c e x₀` agrees with `PermutationTriple.galoisProj`. -/
theorem homToTripleHom_galoisClosureProjAt_apply (x₀ : Fin n) (i : Fin M) :
    homToTripleHom (galoisClosure c e) c (galoisClosureProjAt c e x₀) i =
      (c.connectedTriple : TauCeti.PermutationTriple n).galoisProj e x₀ i := by
  change homToTripleHom (galoisClosure c e) c
    ((homEquivTripleHom (galoisClosure c e) c).symm _) i = _
  rw [homToTripleHom_homEquivTripleHom_symm]
  rfl

/-- The canonical intermediate covering morphism `(galoisClosure c e).cover ⟶ c.cover` at `0`. -/
@[expose]
def galoisClosureProj : (galoisClosure c e).cover ⟶ c.cover :=
  galoisClosureProjAt c e ⟨0, Nat.pos_of_ne_zero c.connectedTriple.2.ne_zero⟩

/-- Sheet action of `galoisClosureProj c e` evaluates `PermutationTriple.galoisProj` at `0`. -/
theorem homToTripleHom_galoisClosureProj_apply (i : Fin M) :
    homToTripleHom (galoisClosure c e) c (galoisClosureProj c e) i =
      (c.connectedTriple : TauCeti.PermutationTriple n).galoisProj e
        ⟨0, Nat.pos_of_ne_zero c.connectedTriple.2.ne_zero⟩ i :=
  homToTripleHom_galoisClosureProjAt_apply c e _ i

/-- The intermediate Galois covering morphism `galoisClosureProj c e` is surjective. -/
theorem surjective_galoisClosureProj : Surjective (galoisClosureProj c e).hom.left :=
  PaperLib.ConnectedCoveringSpace.surjective_hom_left (galoisClosureProj c e)

/-- Every sheet fiber of `galoisClosureProj c e` satisfies `ncard * n = M`. -/
theorem ncard_preimage_homToTripleHom_galoisClosureProj_mul (y : Fin n) :
    (homToTripleHom (galoisClosure c e) c (galoisClosureProj c e) ⁻¹' {y}).ncard * n = M :=
  ncard_preimage_homToTripleHom_mul_eq (galoisClosure c e) c (galoisClosureProj c e) y

/-- Passing from `c` to `galoisClosure c e` preserves the peripheral `orderTriple`. -/
theorem orderTriple_galoisClosure :
    ((galoisClosure c e).connectedTriple : TauCeti.PermutationTriple M).orderTriple =
      (c.connectedTriple : TauCeti.PermutationTriple n).orderTriple := by
  rw [coe_connectedTriple_galoisClosure, TauCeti.PermutationTriple.orderTriple_galoisClosure]

/-- Passing from `c` to `galoisClosure c e` preserves `geometryType`. -/
theorem geometryType_galoisClosure :
    ((galoisClosure c e).connectedTriple : TauCeti.PermutationTriple M).geometryType =
      (c.connectedTriple : TauCeti.PermutationTriple n).geometryType := by
  rw [coe_connectedTriple_galoisClosure, TauCeti.PermutationTriple.geometryType_galoisClosure]

/-- The genus of `c` is at most the genus of its Galois closure `galoisClosure c e`. -/
theorem genus_le_genus_galoisClosure :
    (c.connectedTriple : TauCeti.PermutationTriple n).genus ≤
      ((galoisClosure c e).connectedTriple : TauCeti.PermutationTriple M).genus := by
  rw [coe_connectedTriple_galoisClosure]
  exact TauCeti.PermutationTriple.genus_le_genus_galoisClosure c.connectedTriple.2 e

/-- `c` has spherical geometry type if and only if its Galois closure has genus `0`. -/
theorem geometryType_eq_spherical_iff_genus_galoisClosure_eq_zero :
    (c.connectedTriple : TauCeti.PermutationTriple n).geometryType = .spherical ↔
      ((galoisClosure c e).connectedTriple : TauCeti.PermutationTriple M).genus = 0 := by
  rw [coe_connectedTriple_galoisClosure]
  exact (c.connectedTriple :
    TauCeti.PermutationTriple n).geometryType_eq_spherical_iff_genus_galoisClosure_eq_zero e

/-- `c` has Euclidean geometry type if and only if its Galois closure has genus `1`. -/
theorem geometryType_eq_euclidean_iff_genus_galoisClosure_eq_one :
    (c.connectedTriple : TauCeti.PermutationTriple n).geometryType = .euclidean ↔
      ((galoisClosure c e).connectedTriple : TauCeti.PermutationTriple M).genus = 1 := by
  rw [coe_connectedTriple_galoisClosure]
  exact (c.connectedTriple :
    TauCeti.PermutationTriple n).geometryType_eq_euclidean_iff_genus_galoisClosure_eq_one e

/-- `c` has hyperbolic geometry type if and only if its Galois closure has genus `≥ 2`. -/
theorem geometryType_eq_hyperbolic_iff_two_le_genus_galoisClosure :
    (c.connectedTriple : TauCeti.PermutationTriple n).geometryType = .hyperbolic ↔
      2 ≤ ((galoisClosure c e).connectedTriple : TauCeti.PermutationTriple M).genus := by
  rw [coe_connectedTriple_galoisClosure]
  exact (c.connectedTriple :
    TauCeti.PermutationTriple n).geometryType_eq_hyperbolic_iff_two_le_genus_galoisClosure e

/-- **Deck group of the topological Galois closure.** Isomorphic to `monodromyGroupᵐᵒᵖ`. -/
def deckGaloisClosureMulEquiv :
    deck ⇑(galoisClosure c e).cover.proj ≃*
      (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroupᵐᵒᵖ :=
  (galoisClosure c e).deckMulEquiv.trans <|
    (MulEquiv.subgroupCongr (congrArg TauCeti.PermutationTriple.automorphismGroup
      (coe_connectedTriple_galoisClosure c e))).trans
      ((c.connectedTriple : TauCeti.PermutationTriple n).automorphismGroupGaloisClosureMulEquiv e)

/-- Evaluation of `deckGaloisClosureMulEquiv` on a deck transformation `φ`. -/
@[simp]
theorem deckGaloisClosureMulEquiv_apply (φ : deck ⇑(galoisClosure c e).cover.proj) :
    deckGaloisClosureMulEquiv c e φ =
      MulOpposite.op (e.symm ((galoisClosure c e).deckPerm φ (e 1))) := by
  rw [deckGaloisClosureMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    TauCeti.PermutationTriple.automorphismGroupGaloisClosureMulEquiv_apply,
    MulEquiv.subgroupCongr_apply, ConnectedFiberNumberedCover.coe_deckMulEquiv_apply]

/-- Deck permutation induced by `(deckGaloisClosureMulEquiv c e).symm g` acts by right
multiplication by `g.unop`. -/
@[simp]
theorem deckPerm_deckGaloisClosureMulEquiv_symm
    (g : (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroupᵐᵒᵖ) :
    (galoisClosure c e).deckPerm ((deckGaloisClosureMulEquiv c e).symm g) =
      e.permCongr (Equiv.mulRight g.unop) := by
  rw [deckGaloisClosureMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
    ← ConnectedFiberNumberedCover.coe_deckMulEquiv_apply, MulEquiv.apply_symm_apply,
    MulEquiv.subgroupCongr_symm_apply,
    TauCeti.PermutationTriple.coe_automorphismGroupGaloisClosureMulEquiv_symm_apply]

/-- The deck group of `galoisClosure c e` is isomorphic to the monodromy group of `c`. -/
def deckGaloisClosureMulEquivMonodromyGroup :
    deck ⇑(galoisClosure c e).cover.proj ≃*
      (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup :=
  (deckGaloisClosureMulEquiv c e).trans (MulEquiv.inv' _).symm

/-- Evaluation of `deckGaloisClosureMulEquivMonodromyGroup` on a deck transformation `φ`. -/
@[simp]
theorem deckGaloisClosureMulEquivMonodromyGroup_apply
    (φ : deck ⇑(galoisClosure c e).cover.proj) :
    deckGaloisClosureMulEquivMonodromyGroup c e φ =
      (e.symm ((galoisClosure c e).deckPerm φ (e 1)))⁻¹ := by
  rw [deckGaloisClosureMulEquivMonodromyGroup, MulEquiv.trans_apply,
    deckGaloisClosureMulEquiv_apply, MulEquiv.inv'_symm_apply]
  rfl

/-- Deck permutation induced by `(deckGaloisClosureMulEquivMonodromyGroup c e).symm g` acts by
right multiplication by `g⁻¹`. -/
@[simp]
theorem deckPerm_deckGaloisClosureMulEquivMonodromyGroup_symm
    (g : (c.connectedTriple : TauCeti.PermutationTriple n).monodromyGroup) :
    (galoisClosure c e).deckPerm ((deckGaloisClosureMulEquivMonodromyGroup c e).symm g) =
      e.permCongr (Equiv.mulRight g⁻¹) := by
  rw [deckGaloisClosureMulEquivMonodromyGroup, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, MulEquiv.inv'_apply, deckPerm_deckGaloisClosureMulEquiv_symm]
  rfl

end GaloisClosure

/-! ### 3. Concrete separating covers in degrees `2`, `3`, `4`, and `12` -/

/-- Any connected cover of degree `n ≥ 2` has a `[Nontrivial]` total space. -/
theorem nontrivial_totalSpace_of_one_lt {n : ℕ} (hn : 1 < n)
    (c : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n) :
    Nontrivial (c.cover : TopCat) :=
  ⟨(c.ν.symm ⟨0, by omega⟩).1, (c.ν.symm ⟨1, hn⟩).1, fun h ↦
    absurd (congrArg Fin.val (c.ν.symm.injective (Subtype.ext h) : (⟨0, by omega⟩ : Fin n) = _))
      zero_ne_one⟩

/-- The concrete degree-`4` Euclidean torus cover realizing `torusTriple`. -/
@[expose]
def torusCover :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt 4 :=
  PermutationTriple.toConnectedFiberNumberedCover TauCeti.PermutationTriple.isConnected_torusTriple

/-- The total space of `torusCover` is nontrivial. -/
scoped instance instNontrivialTorusCover : Nontrivial (torusCover.cover : TopCat) :=
  nontrivial_totalSpace_of_one_lt (by decide) torusCover

/-- The underlying monodromy triple of `torusCover` is `torusTriple`. -/
theorem coe_connectedTriple_torusCover :
    (torusCover.connectedTriple : TauCeti.PermutationTriple 4) =
      TauCeti.PermutationTriple.torusTriple :=
  PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover _

/-- `torusCover` admits a surjective morphism onto a connected degree-`2` genus-`0` cover. -/
theorem exists_surjective_hom_torusCover :
    ∃ (d : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt 2)
      (f : torusCover.cover ⟶ d.cover),
      (d.connectedTriple : TauCeti.PermutationTriple 2).genus = 0 ∧ Surjective f.hom.left := by
  obtain ⟨s, φ, hs, hgen, _, _, _⟩ := TauCeti.PermutationTriple.exists_surjective_hom_torusTriple
  let d := PermutationTriple.toConnectedFiberNumberedCover hs
  let φ' : TauCeti.PermutationTriple.Hom
      (torusCover.connectedTriple : TauCeti.PermutationTriple 4)
      (d.connectedTriple : TauCeti.PermutationTriple 2) :=
    ⟨φ, fun i ↦ by
        rw [coe_connectedTriple_torusCover,
          PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover]
        exact φ.map_σ0 i,
      fun i ↦ by
        rw [coe_connectedTriple_torusCover,
          PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover]
        exact φ.map_σ1 i⟩
  refine ⟨d, (homEquivTripleHom torusCover d).symm φ', ?_,
    PaperLib.ConnectedCoveringSpace.surjective_hom_left _⟩
  rwa [PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover]

/-- The concrete degree-`3` connected cover realizing `s3Triple`. -/
@[expose]
def s3Cover :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt 3 :=
  PermutationTriple.toConnectedFiberNumberedCover TauCeti.PermutationTriple.isConnected_s3Triple

/-- The total space of `s3Cover` is nontrivial. -/
scoped instance instNontrivialS3Cover : Nontrivial (s3Cover.cover : TopCat) :=
  nontrivial_totalSpace_of_one_lt (by decide) s3Cover

/-- The underlying monodromy triple of `s3Cover` is `s3Triple`. -/
theorem coe_connectedTriple_s3Cover :
    (s3Cover.connectedTriple : TauCeti.PermutationTriple 3) =
      TauCeti.PermutationTriple.s3Triple :=
  PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover _

/-- `s3Cover` is a non-regular degree-`3` cover of the thrice-punctured sphere. -/
theorem not_isRegular_s3Cover : ¬ Deck.IsRegular ⇑s3Cover.cover.proj := by
  rw [ConnectedFiberNumberedCover.isRegular_proj_iff, coe_connectedTriple_s3Cover]
  exact TauCeti.PermutationTriple.not_isRegular_s3Triple

/-- The deck group of `s3Cover` is trivial (`Nat.card = 1`). -/
@[simp]
theorem natCard_deck_s3Cover : Nat.card (deck ⇑s3Cover.cover.proj) = 1 := by
  rw [Nat.card_congr s3Cover.deckMulEquiv.toEquiv, coe_connectedTriple_s3Cover,
    TauCeti.PermutationTriple.automorphismGroup_s3Triple, Subgroup.card_bot]

/-- Any topological Galois closure of `s3Cover` has degree `6`. -/
theorem degree_galoisClosure_s3Cover {M : ℕ}
    (e : (s3Cover.connectedTriple : TauCeti.PermutationTriple 3).monodromyGroup ≃ Fin M) :
    M = 6 := by
  rw [degree_galoisClosure_eq s3Cover e, coe_connectedTriple_s3Cover,
    TauCeti.PermutationTriple.monodromyGroup_s3Triple, Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- `s3Cover` admits a degree-`6` regular Galois closure with deck group of order `6`. -/
theorem exists_galoisClosure_s3Cover_six :
    ∃ e : (s3Cover.connectedTriple : TauCeti.PermutationTriple 3).monodromyGroup ≃ Fin 6,
      Deck.IsRegular ⇑(galoisClosure s3Cover e).cover.proj ∧
        Nat.card (deck ⇑(galoisClosure s3Cover e).cover.proj) = 6 := by
  have hcard :
      Nat.card (s3Cover.connectedTriple : TauCeti.PermutationTriple 3).monodromyGroup = 6 := by
    rw [coe_connectedTriple_s3Cover, TauCeti.PermutationTriple.monodromyGroup_s3Triple,
      Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  let e := Finite.equivFinOfCardEq hcard
  exact ⟨e, isRegular_galoisClosure s3Cover e, natCard_deck_galoisClosure s3Cover e⟩

/-- The concrete degree-`3` connected cover realizing `cyclicTriple 3`. -/
@[expose]
def cyclicThreeCover :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt 3 :=
  PermutationTriple.toConnectedFiberNumberedCover
    (TauCeti.PermutationTriple.isConnected_cyclicTriple_iff.mpr (by decide : 3 ≠ 0))

/-- The total space of `cyclicThreeCover` is nontrivial. -/
scoped instance instNontrivialCyclicThreeCover : Nontrivial (cyclicThreeCover.cover : TopCat) :=
  nontrivial_totalSpace_of_one_lt (by decide) cyclicThreeCover

/-- The underlying monodromy triple of `cyclicThreeCover` is `cyclicTriple 3`. -/
theorem coe_connectedTriple_cyclicThreeCover :
    (cyclicThreeCover.connectedTriple : TauCeti.PermutationTriple 3) =
      TauCeti.PermutationTriple.cyclicTriple 3 :=
  PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover _

/-- `cyclicThreeCover` is a regular degree-`3` cover of the thrice-punctured sphere. -/
theorem isRegular_cyclicThreeCover : Deck.IsRegular ⇑cyclicThreeCover.cover.proj :=
  cyclicThreeCover.isRegular_proj_of_connectedTriple_eq_cyclicTriple
    coe_connectedTriple_cyclicThreeCover

/-- The deck group of `cyclicThreeCover` has order `3`. -/
@[simp]
theorem natCard_deck_cyclicThreeCover : Nat.card (deck ⇑cyclicThreeCover.cover.proj) = 3 :=
  cyclicThreeCover.card_deck_of_connectedTriple_eq_cyclicTriple
    coe_connectedTriple_cyclicThreeCover

/-- `cyclicThreeCover` admits `3` endomorphisms. -/
@[simp]
theorem natCard_hom_self_cyclicThreeCover :
    Nat.card (cyclicThreeCover.cover ⟶ cyclicThreeCover.cover) = 3 := by
  rw [Nat.card_congr (homEquivTripleHom cyclicThreeCover cyclicThreeCover),
    Nat.card_eq_fintype_card, coe_connectedTriple_cyclicThreeCover]
  exact TauCeti.PermutationTriple.card_hom_self_cyclicTriple_three

/-- No covering morphism exists from `cyclicThreeCover` to `s3Cover`. -/
@[scoped instance]
theorem isEmpty_hom_cyclicThreeCover_s3Cover :
    IsEmpty (cyclicThreeCover.cover ⟶ s3Cover.cover) := by
  have : IsEmpty (TauCeti.PermutationTriple.Hom
      (cyclicThreeCover.connectedTriple : TauCeti.PermutationTriple 3)
      (s3Cover.connectedTriple : TauCeti.PermutationTriple 3)) := by
    rw [coe_connectedTriple_cyclicThreeCover, coe_connectedTriple_s3Cover]
    exact TauCeti.PermutationTriple.isEmpty_hom_cyclicTriple_three_s3Triple
  exact Function.isEmpty (homEquivTripleHom cyclicThreeCover s3Cover)

/-- The concrete degree-`4` tetrahedral cover realizing `tetrahedralTriple`. -/
@[expose]
def tetrahedralCover :
    ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt 4 :=
  PermutationTriple.toConnectedFiberNumberedCover
    TauCeti.PermutationTriple.isConnected_tetrahedralTriple

/-- The total space of `tetrahedralCover` is nontrivial. -/
scoped instance instNontrivialTetrahedralCover : Nontrivial (tetrahedralCover.cover : TopCat) :=
  nontrivial_totalSpace_of_one_lt (by decide) tetrahedralCover

/-- The monodromy triple of `tetrahedralCover` is `tetrahedralTriple`. -/
theorem coe_connectedTriple_tetrahedralCover :
    (tetrahedralCover.connectedTriple : TauCeti.PermutationTriple 4) =
      TauCeti.PermutationTriple.tetrahedralTriple :=
  PermutationTriple.coe_connectedTriple_toConnectedFiberNumberedCover _

/-- `tetrahedralCover` is a non-regular genus-`0` Euclidean cover whose topological Galois closure
has degree `12` and genus `1`. -/
theorem exists_galoisClosure_tetrahedralCover_twelve :
    ¬ Deck.IsRegular ⇑tetrahedralCover.cover.proj ∧
      (tetrahedralCover.connectedTriple : TauCeti.PermutationTriple 4).genus = 0 ∧
      ∃ e :
          (tetrahedralCover.connectedTriple : TauCeti.PermutationTriple 4).monodromyGroup ≃ Fin 12,
        Deck.IsRegular ⇑(galoisClosure tetrahedralCover e).cover.proj ∧
          ((galoisClosure tetrahedralCover e).connectedTriple :
            TauCeti.PermutationTriple 12).genus = 1 := by
  have hnr : ¬ Deck.IsRegular ⇑tetrahedralCover.cover.proj := by
    rw [ConnectedFiberNumberedCover.isRegular_proj_iff, coe_connectedTriple_tetrahedralCover]
    exact TauCeti.PermutationTriple.not_isRegular_tetrahedralTriple
  have hg0 : (tetrahedralCover.connectedTriple : TauCeti.PermutationTriple 4).genus = 0 := by
    rw [coe_connectedTriple_tetrahedralCover]
    exact TauCeti.PermutationTriple.genus_tetrahedralTriple
  have hcard :
      Nat.card (tetrahedralCover.connectedTriple :
        TauCeti.PermutationTriple 4).monodromyGroup = 12 := by
    rw [coe_connectedTriple_tetrahedralCover]
    exact TauCeti.PermutationTriple.card_monodromyGroup_tetrahedralTriple
  let e := Finite.equivFinOfCardEq hcard
  refine ⟨hnr, hg0, e, isRegular_galoisClosure tetrahedralCover e, ?_⟩
  rw [← geometryType_eq_euclidean_iff_genus_galoisClosure_eq_one tetrahedralCover e,
    coe_connectedTriple_tetrahedralCover]
  exact TauCeti.PermutationTriple.geometryType_tetrahedralTriple

end ConnectedFiberNumberedCover

end PaperLib
