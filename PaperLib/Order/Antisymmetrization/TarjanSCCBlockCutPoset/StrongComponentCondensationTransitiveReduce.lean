module

public import PaperLib.Combinatorics.Digraph.TransitiveReduction
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Hom.CompleteLattice

/-!
# Strong Component Condensation, AGU Transitive Reduction, and Minimal Preorder Digraphs

This module establishes the structural interaction between digraph reachability, strong component
condensation, preorder antisymmetrization, order-ideal lattices, and minimum-arc equivalent
digraphs over standard Lean axioms:

1. **Hasse cover relations and Aho–Garey–Ullman uniqueness**:
   The general cover relation `Order.GreeneBollobasFishburn.hasseCoverRel` coincides with `(· ⋖ ·)`
   on strict orders, generates transitive reachability on finite acyclic digraphs, and gives the
   Aho–Garey–Ullman theorem
   `Order.GreeneBollobasFishburn.ahoGareyUllman_finiteDAG_uniqueTransitiveReduction`: every finite
   acyclic digraph `D` admits a unique unconstrained transitive reduction (even among arbitrary
   digraphs not constrained to be subdigraphs of `D`), which equals `Digraph.minimalEdges D` and
   uniquely minimizes `arcCount`.
2. **Universal property of preorder antisymmetrization and condensation isomorphism**:
   `Order.GreeneBollobasFishburn.preorderCondensation_universalPosetQuotient` and
   `Order.GreeneBollobasFishburn.preorderCondensationHomEquiv` show that
   `Antisymmetrization α (· ≤ ·)` is the universal partial-order quotient of a preorder `α`, while
   `Order.GreeneBollobasFishburn.sccOrderIsoAntisymmetrization` identifies the condensation poset
   `@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩` with the antisymmetrization of reflexive-
   transitive reachability.
3. **Order-ideal lattice isomorphisms**:
   `Order.GreeneBollobasFishburn.lowerSetOrderIsoAntisymmetrization` and
   `Order.GreeneBollobasFishburn.upperSetOrderIsoAntisymmetrization` show that the complete
   lattices of lower sets and upper sets of a preorder depend only on its antisymmetrization,
   preserving `⊥`, `⊤`, `⊔`, `⊓`, `sSup`, and `sInf`.
4. **Moylan / Aho–Garey–Ullman classification for arbitrary finite preorders**:
   `Order.GreeneBollobasFishburn.preorder_minimalEquivalentDigraph_classification` proves that the
   minimum arc count among digraphs generating a finite preorder `α` is
   `Order.GreeneBollobasFishburn.preorderMinEquivalentArcCount α`, achieved precisely by digraphs
   with no arcs in singleton blocks, a directed Hamiltonian cycle (`IsBlockHamiltonianCycle`) on
   each block of size at least `2`, and a unique representative arc for each Hasse cover of
   `Antisymmetrization α (· ≤ ·)`.
5. **Sharpness and non-vacuity witnesses**:
   Explicit `4`-vertex examples witness unique transitive reduction on a diamond DAG and
   non-uniqueness of minimum-arc equivalent digraphs in the presence of a `3`-element cycle block.
-/

public section

open Relation Set

namespace Order.GreeneBollobasFishburn

/-! ### Section 1: Hasse Cover Relations and Aho–Garey–Ullman Uniqueness -/

section HasseAndAGU

variable {V : Type*}

/-- The Hasse cover relation of a binary relation `R`: pairs `(u, v)` related by `R` with no
strictly intermediate witness `w` satisfying both `R u w` and `R w v`. -/
def hasseCoverRel (R : V → V → Prop) (u v : V) : Prop :=
  R u v ∧ ¬ ∃ w : V, R u w ∧ R w v

/-- Definitional unfolding of `hasseCoverRel`. -/
lemma hasseCoverRel_def (R : V → V → Prop) (u v : V) :
    hasseCoverRel R u v = (R u v ∧ ¬ ∃ w : V, R u w ∧ R w v) := by unfold hasseCoverRel; rfl

/-- Characterization of `hasseCoverRel`. -/
@[simp, grind =]
theorem hasseCoverRel_iff {R : V → V → Prop} {u v : V} :
    hasseCoverRel R u v ↔ R u v ∧ ¬ ∃ w : V, R u w ∧ R w v := by unfold hasseCoverRel; rfl

/-- On any type with a strict order relation, `hasseCoverRel (· < ·)` coincides with `CovBy`. -/
theorem hasseCoverRel_lt_iff_covBy [LT V] {u v : V} :
    hasseCoverRel (· < ·) u v ↔ u ⋖ v := by
  rw [hasseCoverRel_iff]
  exact ⟨fun ⟨huv, hno⟩ ↦ ⟨huv, fun c huc hcv ↦ hno ⟨c, huc, hcv⟩⟩,
    fun ⟨huv, hno⟩ ↦ ⟨huv, fun ⟨w, huw, hwv⟩ ↦ hno huw hwv⟩⟩

/-- Every relation whose transitive closure equals `R` must contain `hasseCoverRel R`. -/
theorem hasseCoverRel_le_of_transGen_eq {R F : V → V → Prop}
    (hF : TransGen F = R) : hasseCoverRel R ≤ F := fun u v huv ↦ by
  rw [hasseCoverRel_iff] at huv
  rcases TransGen.head'_iff.mp (hF ▸ huv.1) with ⟨w, huw, hwv⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwv'
  · exact huw
  · exact (huv.2 ⟨w, hF ▸ TransGen.single huw, hF ▸ hwv'⟩).elim

/-- Private helper: an acyclic digraph induces a partial order via `ReflTransGen D.Adj` whose
strict order is `TransGen D.Adj`. -/
@[instance_reducible]
private def acyclicPartialOrder {D : Digraph V} (hacyc : D.IsAcyclic) : PartialOrder V where
  le := ReflTransGen D.Adj
  lt := TransGen D.Adj
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm _ _ := hacyc.eq_of_reflTransGen
  lt_iff_le_not_ge u _ :=
    ⟨fun huv ↦ ⟨huv.to_reflTransGen, fun hvu ↦ hacyc u <|
        (reflTransGen_iff_eq_or_transGen.mp hvu).elim (fun e ↦ e ▸ huv) huv.trans⟩,
      fun ⟨huv, hnot⟩ ↦ (reflTransGen_iff_eq_or_transGen.mp huv).elim
        (fun e ↦ (hnot (e ▸ .refl)).elim) id⟩

/-- On any finite partial order, the transitive closure of `hasseCoverRel (· < ·)` is `(· < ·)`. -/
theorem transGen_hasseCoverRel_lt_eq [PartialOrder V] [Finite V] :
    TransGen (hasseCoverRel (· < · : V → V → Prop)) = (· < ·) := by
  have heq : hasseCoverRel (· < · : V → V → Prop) = (· ⋖ ·) :=
    funext fun _ ↦ funext fun _ ↦ propext hasseCoverRel_lt_iff_covBy
  rw [heq]
  exact Order.transGen_covBy_eq_lt_of_isIntervalFinite (Order.isIntervalFinite_of_finite V)

/-- On any finite acyclic digraph `D`, the transitive closure of
`hasseCoverRel (TransGen D.Adj)` equals `TransGen D.Adj`. -/
theorem transGen_hasseCoverRel_eq [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    TransGen (hasseCoverRel (TransGen D.Adj)) = TransGen D.Adj := by
  let _ : PartialOrder V := acyclicPartialOrder hacyc
  exact transGen_hasseCoverRel_lt_eq

/-- For any acyclic digraph `D`, the Hasse cover digraph of `TransGen D.Adj` coincides with
`Digraph.minimalEdges D`. -/
theorem hasseCoverRel_transGen_eq_minimalEdges {D : Digraph V} (hacyc : D.IsAcyclic) :
    (⟨hasseCoverRel (TransGen D.Adj)⟩ : Digraph V) = Digraph.minimalEdges D := by
  ext u v
  change hasseCoverRel (TransGen D.Adj) u v ↔ (Digraph.minimalEdges D).Adj u v
  rw [Digraph.minimalEdges_adj, hasseCoverRel_iff]
  constructor
  · intro huv
    refine ⟨hasseCoverRel_le_of_transGen_eq (R := TransGen D.Adj) rfl u v huv, ?_⟩
    rintro ⟨w, hwu, hwv, huw, hwv'⟩
    rw [Digraph.reachable_iff] at huw hwv'
    rcases reflTransGen_iff_eq_or_transGen.mp huw with rfl | huw'
    · exact hwu rfl
    · rcases reflTransGen_iff_eq_or_transGen.mp hwv' with rfl | hwv''
      · exact hwv rfl
      · exact huv.2 ⟨w, huw', hwv''⟩
  · rintro ⟨hadj, hno⟩
    exact ⟨.single hadj, fun ⟨w, huw, hwv⟩ ↦
      hno ⟨w, fun h ↦ hacyc u (h ▸ huw), fun h ↦ hacyc v (h ▸ hwv),
        Digraph.reachable_iff.mpr huw.to_reflTransGen,
        Digraph.reachable_iff.mpr hwv.to_reflTransGen⟩⟩

/-- A digraph `H` is an unconstrained transitive reduction of `D` if `H` has the same
reflexive-transitive reachability closure as `D` and is inclusion-minimal among all digraphs on
`V` with that reachability closure. -/
def IsUnconstrainedTransitiveReduction (D H : Digraph V) : Prop :=
  ReflTransGen H.Adj = ReflTransGen D.Adj ∧
    ∀ H' : Digraph V, H' ≤ H → ReflTransGen H'.Adj = ReflTransGen D.Adj → H' = H

/-- Definitional unfolding of `IsUnconstrainedTransitiveReduction`. -/
lemma isUnconstrainedTransitiveReduction_def (D H : Digraph V) :
    IsUnconstrainedTransitiveReduction D H =
      (ReflTransGen H.Adj = ReflTransGen D.Adj ∧
        ∀ H' : Digraph V, H' ≤ H → ReflTransGen H'.Adj = ReflTransGen D.Adj → H' = H) := by
  unfold IsUnconstrainedTransitiveReduction; rfl

/-- Characterization of `IsUnconstrainedTransitiveReduction`. -/
@[simp, grind =]
theorem isUnconstrainedTransitiveReduction_iff {D H : Digraph V} :
    IsUnconstrainedTransitiveReduction D H ↔
      ReflTransGen H.Adj = ReflTransGen D.Adj ∧
        ∀ H' : Digraph V, H' ≤ H → ReflTransGen H'.Adj = ReflTransGen D.Adj → H' = H := by
  unfold IsUnconstrainedTransitiveReduction; rfl

/-- The number of arcs of a finite digraph `D`, delegating to `Digraph.arcCount`. -/
noncomputable def arcCount [Fintype V] (D : Digraph V) : ℕ := D.arcCount

/-- Definitional unfolding of `arcCount`. -/
lemma arcCount_def [Fintype V] (D : Digraph V) : arcCount D = D.arcCount := by unfold arcCount; rfl

/-- `arcCount` coincides with `Digraph.arcCount`. -/
@[simp, grind =]
theorem arcCount_eq_digraph_arcCount [Fintype V] (D : Digraph V) :
    arcCount D = D.arcCount := by unfold arcCount; rfl

/-- `arcCount` equals the cardinality of the filtered product finset of arcs. -/
theorem arcCount_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    arcCount D = (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).card := by
  rw [arcCount_eq_digraph_arcCount]; exact Digraph.arcCount_eq_card_filter D

/-- `arcCount` is monotone with respect to subdigraph inclusion. -/
theorem arcCount_mono [Fintype V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    arcCount D₁ ≤ arcCount D₂ := by
  rw [arcCount_eq_digraph_arcCount, arcCount_eq_digraph_arcCount]; exact Digraph.arcCount_mono h

/-- If `D₁ ≤ D₂` on a finite vertex type and both have the same arc count, then `D₁ = D₂`. -/
theorem eq_of_le_of_arcCount_eq [Fintype V] {D₁ D₂ : Digraph V}
    (hle : D₁ ≤ D₂) (hcard : arcCount D₁ = arcCount D₂) : D₁ = D₂ := by
  have hncard : D₂.arcSet.ncard ≤ D₁.arcSet.ncard := by
    rw [← Digraph.arcCount_eq_ncard, ← Digraph.arcCount_eq_ncard]
    rw [arcCount_eq_digraph_arcCount, arcCount_eq_digraph_arcCount] at hcard; exact hcard.symm.le
  have hset : D₁.arcSet = D₂.arcSet :=
    Set.eq_of_subset_of_ncard_le (fun _ hp ↦ hle hp) hncard (Set.toFinite _)
  ext u v; simpa [Digraph.mem_arcSet_iff] using show (u, v) ∈ D₁.arcSet ↔ (u, v) ∈ D₂.arcSet by
    rw [hset]

/-- Private helper: dropping self-loops does not change reflexive-transitive reachability. -/
private lemma reflTransGen_loopless_eq (H : Digraph V) :
    ReflTransGen H.loopless.Adj = ReflTransGen H.Adj := by
  funext u v; apply propext; constructor
  · exact ReflTransGen.mono (fun _ _ h ↦ h.1) _ _
  · intro h; induction h with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      exact (Classical.em (x = y)).elim (fun e ↦ e ▸ ih) (fun hne ↦ ih.tail ⟨hxy, hne⟩)

/-- Private helper: if `D` is acyclic and `H` has the same reflexive-transitive closure as `D`,
then `H.loopless` has the same positive-length reachability as `D`. -/
private lemma transGen_loopless_eq_of_reflTransGen_eq {D H : Digraph V}
    (hacyc : D.IsAcyclic) (hreach : ReflTransGen H.Adj = ReflTransGen D.Adj) :
    TransGen H.loopless.Adj = TransGen D.Adj := by
  have hlr : ReflTransGen H.loopless.Adj = ReflTransGen D.Adj := by
    rw [reflTransGen_loopless_eq, hreach]
  have hsub : ∀ x y, H.loopless.Adj x y → TransGen D.Adj x y := fun x y hxy ↦
    (reflTransGen_iff_eq_or_transGen.mp (hlr ▸ ReflTransGen.single hxy)).elim
      (fun e ↦ (hxy.2 e.symm).elim) id
  funext u v; apply propext; constructor
  · intro h; induction h with
    | single hxy => exact hsub _ _ hxy
    | tail _ hxy ih => exact ih.trans (hsub _ _ hxy)
  · intro h
    exact (reflTransGen_iff_eq_or_transGen.mp (hlr.symm ▸ h.to_reflTransGen)).elim
      (fun e ↦ (hacyc _ (e ▸ h)).elim) id

/-- Private helper: equal `TransGen` implies equal `ReflTransGen`. -/
private lemma reflTransGen_eq_of_transGen_eq {R₁ R₂ : V → V → Prop}
    (h : TransGen R₁ = TransGen R₂) : ReflTransGen R₁ = ReflTransGen R₂ := by
  funext u v
  exact propext (by rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen, h])

/-- **Aho–Garey–Ullman Uniqueness and Minimality Theorem** for finite acyclic digraphs.
For every finite acyclic digraph `D`, let `H₀ := ⟨hasseCoverRel (TransGen D.Adj)⟩`. Then:
1. `H₀` has the same `TransGen` and `ReflTransGen` closures as `D`;
2. Every digraph `H` with `ReflTransGen H.Adj = ReflTransGen D.Adj` (without assuming `H ≤ D`)
   satisfies `H₀ ≤ H`, hence `arcCount H₀ ≤ arcCount H` with equality iff `H = H₀`;
3. `H₀` is the unique unconstrained transitive reduction of `D` and equals `Digraph.minimalEdges D`.
-/
theorem ahoGareyUllman_finiteDAG_uniqueTransitiveReduction [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) :
    let H₀ : Digraph V := ⟨hasseCoverRel (TransGen D.Adj)⟩
    (TransGen H₀.Adj = TransGen D.Adj ∧ ReflTransGen H₀.Adj = ReflTransGen D.Adj) ∧
    (∀ H : Digraph V, ReflTransGen H.Adj = ReflTransGen D.Adj →
      H₀ ≤ H ∧ arcCount H₀ ≤ arcCount H ∧ (arcCount H₀ = arcCount H ↔ H = H₀)) ∧
    ((∃! H : Digraph V, IsUnconstrainedTransitiveReduction D H) ∧
      IsUnconstrainedTransitiveReduction D H₀ ∧ H₀ = Digraph.minimalEdges D) := by
  intro H₀
  have htr : TransGen H₀.Adj = TransGen D.Adj := transGen_hasseCoverRel_eq hacyc
  have hrtr : ReflTransGen H₀.Adj = ReflTransGen D.Adj := reflTransGen_eq_of_transGen_eq htr
  have hle_all : ∀ H : Digraph V, ReflTransGen H.Adj = ReflTransGen D.Adj → H₀ ≤ H :=
    fun H hreach u v huv ↦
      (hasseCoverRel_le_of_transGen_eq
        (transGen_loopless_eq_of_reflTransGen_eq hacyc hreach) u v huv).1
  have hTR0 : IsUnconstrainedTransitiveReduction D H₀ :=
    isUnconstrainedTransitiveReduction_iff.mpr
      ⟨hrtr, fun H' hle hreach ↦ le_antisymm hle (hle_all H' hreach)⟩
  refine ⟨⟨htr, hrtr⟩, fun H hreach ↦ ?_, ⟨⟨H₀, hTR0, fun H hH ↦ ?_⟩, hTR0,
    hasseCoverRel_transGen_eq_minimalEdges hacyc⟩⟩
  · have hle : H₀ ≤ H := hle_all H hreach
    exact ⟨hle, arcCount_mono hle,
      ⟨fun hcard ↦ (eq_of_le_of_arcCount_eq hle hcard).symm, fun h ↦ h ▸ rfl⟩⟩
  · dsimp only at hH
    rw [isUnconstrainedTransitiveReduction_iff] at hH
    exact (hH.2 H₀ (hle_all H hH.1) hrtr).symm

end HasseAndAGU

/-! ### Section 2: Universal Property of Preorder Antisymmetrization and Condensation -/

section UniversalQuotientAndCondensation

/-- The canonical monotone quotient map `α →o Antisymmetrization α (· ≤ ·)`. -/
def toAntisymmetrizationOrderHom (α : Type*) [Preorder α] :
    α →o Antisymmetrization α (· ≤ ·) :=
  ⟨toAntisymmetrization (· ≤ ·), toAntisymmetrization_mono⟩

/-- Definitional unfolding of `toAntisymmetrizationOrderHom`. -/
lemma toAntisymmetrizationOrderHom_def (α : Type*) [Preorder α] :
    toAntisymmetrizationOrderHom α =
      ⟨toAntisymmetrization (· ≤ ·), toAntisymmetrization_mono⟩ := by
  unfold toAntisymmetrizationOrderHom; rfl

/-- Evaluation of `toAntisymmetrizationOrderHom`. -/
@[simp, grind =]
theorem toAntisymmetrizationOrderHom_apply {α : Type*} [Preorder α] (a : α) :
    toAntisymmetrizationOrderHom α a = toAntisymmetrization (· ≤ ·) a := by
  unfold toAntisymmetrizationOrderHom; rfl

/-- Private helper: lift a monotone map `α →o β` (for partial order `β`) to
`Antisymmetrization α (· ≤ ·) →o β`. -/
private def liftAntisymmetrizationHom {α β : Type*} [Preorder α] [PartialOrder β]
    (f : α →o β) : Antisymmetrization α (· ≤ ·) →o β where
  toFun q := Quotient.liftOn' q f fun _ _ h ↦ le_antisymm (f.mono h.1) (f.mono h.2)
  monotone' a b := Quotient.inductionOn₂' a b fun _ _ hab ↦ f.mono hab

/-- Explicit equivalence between monotone maps `α →o β` (into a partial order `β`) and monotone
maps out of the antisymmetrization `Antisymmetrization α (· ≤ ·) →o β`. -/
def preorderCondensationHomEquiv (α : Type*) [Preorder α] (β : Type*) [PartialOrder β] :
    (α →o β) ≃ (Antisymmetrization α (· ≤ ·) →o β) where
  toFun := liftAntisymmetrizationHom
  invFun g := g.comp (toAntisymmetrizationOrderHom α)
  left_inv f := by ext a; simp [liftAntisymmetrizationHom, toAntisymmetrizationOrderHom_apply]; rfl
  right_inv g := by
    ext q; exact Antisymmetrization.induction_on (· ≤ ·) q fun a ↦
      congrArg g (toAntisymmetrizationOrderHom_apply a)

/-- Evaluation of `preorderCondensationHomEquiv` on quotient classes. -/
@[simp, grind =]
theorem preorderCondensationHomEquiv_apply_mk {α β : Type*} [Preorder α] [PartialOrder β]
    (f : α →o β) (a : α) :
    preorderCondensationHomEquiv α β f (toAntisymmetrization (· ≤ ·) a) = f a := by
  unfold preorderCondensationHomEquiv liftAntisymmetrizationHom; rfl

/-- Evaluation of `(preorderCondensationHomEquiv α β).symm`. -/
@[simp, grind =]
theorem preorderCondensationHomEquiv_symm_apply {α β : Type*} [Preorder α] [PartialOrder β]
    (g : Antisymmetrization α (· ≤ ·) →o β) (a : α) :
    (preorderCondensationHomEquiv α β).symm g a = g (toAntisymmetrization (· ≤ ·) a) := by
  unfold preorderCondensationHomEquiv; exact congrArg g (toAntisymmetrizationOrderHom_apply a)

/-- **Universal Property of Preorder Antisymmetrization / Condensation**:
Every monotone map from a preorder `α` to a partial order `β` factors uniquely through the
canonical quotient map `toAntisymmetrizationOrderHom α : α →o Antisymmetrization α (· ≤ ·)`. -/
theorem preorderCondensation_universalPosetQuotient {α β : Type*} [Preorder α] [PartialOrder β]
    (f : α →o β) :
    ∃! g : Antisymmetrization α (· ≤ ·) →o β,
      g.comp (toAntisymmetrizationOrderHom α) = f := by
  refine ⟨preorderCondensationHomEquiv α β f, by ext a; simp, fun g hg ↦ ?_⟩
  ext q; refine Antisymmetrization.induction_on (· ≤ ·) q fun a ↦ ?_
  simpa using DFunLike.congr_fun hg a

/-- The reachability preorder on `V` induced by a digraph `D`, with `u ≤ v` given by
`ReflTransGen D.Adj u v`. -/
@[instance_reducible]
def reachabilityPreorder {V : Type*} (D : Digraph V) : Preorder V where
  le := ReflTransGen D.Adj
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans

/-- Definitional unfolding of the `≤` relation in `reachabilityPreorder D`. -/
theorem reachabilityPreorder_le_iff {V : Type*} (D : Digraph V) (u v : V) :
    @LE.le V (reachabilityPreorder D).toLE u v ↔ ReflTransGen D.Adj u v := by
  unfold reachabilityPreorder; rfl

/-- The canonical partial order on `Antisymmetrization V (ReflTransGen D.Adj)` induced by
`reachabilityPreorder D`. -/
@[instance_reducible]
def reachabilityAntisymmetrizationPartialOrder {V : Type*} (D : Digraph V) :
    PartialOrder (Antisymmetrization V (ReflTransGen D.Adj)) :=
  @instPartialOrderAntisymmetrization V (reachabilityPreorder D)

/-- Order isomorphism identifying the strongly connected component condensation poset
`@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩` with
`Antisymmetrization V (ReflTransGen D.Adj)`. -/
def sccOrderIsoAntisymmetrization {V : Type*} (D : Digraph V) :
    @OrderIso (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)
      (Antisymmetrization V (ReflTransGen D.Adj)) _
      (reachabilityAntisymmetrizationPartialOrder D).toLE where
  toFun c := Quotient.liftOn' c (toAntisymmetrization (ReflTransGen D.Adj)) fun u v h ↦ by
    have heq : @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u =
        @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v := Quotient.sound' h
    rw [Digraph.stronglyConnectedComponent_mk_eq_mk_iff] at heq
    exact (toAntisymmetrization_eq (r := ReflTransGen D.Adj) u v).mpr heq
  invFun q := Quotient.liftOn' q (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩) fun _ _ h ↦
    Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr h
  left_inv c := Quotient.inductionOn' c fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_rel_iff' {c₁ c₂} := Quotient.inductionOn₂' c₁ c₂ fun u v ↦
    (@toAntisymmetrization_le_toAntisymmetrization_iff V u v (reachabilityPreorder D)).trans
      Digraph.stronglyConnectedComponent_mk_le_mk_iff.symm

/-- Evaluation of `sccOrderIsoAntisymmetrization` on component classes. -/
@[simp, grind =]
theorem sccOrderIsoAntisymmetrization_apply_mk {V : Type*} (D : Digraph V) (u : V) :
    sccOrderIsoAntisymmetrization D (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u) =
      toAntisymmetrization (ReflTransGen D.Adj) u := by unfold sccOrderIsoAntisymmetrization; rfl

/-- Evaluation of `(sccOrderIsoAntisymmetrization D).symm` on antisymmetrization classes. -/
theorem sccOrderIsoAntisymmetrization_symm_apply_mk {V : Type*} (D : Digraph V) (u : V) :
    let _ : PartialOrder (Antisymmetrization V (ReflTransGen D.Adj)) :=
      reachabilityAntisymmetrizationPartialOrder D
    (sccOrderIsoAntisymmetrization D).symm (toAntisymmetrization (ReflTransGen D.Adj) u) =
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u := by
  unfold sccOrderIsoAntisymmetrization; rfl

end UniversalQuotientAndCondensation

/-! ### Section 3: Order-Ideal and Upper-Set Complete Lattice Isomorphisms -/

section LowerUpperSetIso

section Helpers

variable {α : Type*} [Preorder α]

/-- Private helper: surjectivity of `toAntisymmetrization`. -/
private lemma toAntisymmetrization_surjective :
    Function.Surjective (toAntisymmetrization (α := α) (· ≤ ·)) :=
  fun q ↦ Antisymmetrization.induction_on (· ≤ ·) q fun a ↦ ⟨a, rfl⟩

/-- Private helper: image of a lower set under `toAntisymmetrization` is a lower set. -/
private lemma isLowerSet_image_toAntisymmetrization {s : Set α} (hs : IsLowerSet s) :
    IsLowerSet (toAntisymmetrization (α := α) (· ≤ ·) '' s) := by
  rintro q₁ q₂ hle ⟨a, ha, rfl⟩
  refine Antisymmetrization.induction_on (· ≤ ·) q₂ (fun b hba ↦ ?_) hle
  exact ⟨b, hs (toAntisymmetrization_le_toAntisymmetrization_iff.mp hba) ha, rfl⟩

/-- Private helper: image of an upper set under `toAntisymmetrization` is an upper set. -/
private lemma isUpperSet_image_toAntisymmetrization {s : Set α} (hs : IsUpperSet s) :
    IsUpperSet (toAntisymmetrization (α := α) (· ≤ ·) '' s) := by
  rintro q₁ q₂ hle ⟨a, ha, rfl⟩
  refine Antisymmetrization.induction_on (· ≤ ·) q₂ (fun b hab ↦ ?_) hle
  exact ⟨b, hs (toAntisymmetrization_le_toAntisymmetrization_iff.mp hab) ha, rfl⟩

/-- Private helper: preimage of image under `toAntisymmetrization` recovers any lower set. -/
private lemma preimage_image_toAntisymmetrization_of_isLowerSet {s : Set α} (hs : IsLowerSet s) :
    toAntisymmetrization (α := α) (· ≤ ·) ⁻¹'
      (toAntisymmetrization (α := α) (· ≤ ·) '' s) = s :=
  Set.ext fun a ↦ ⟨fun ⟨_, hb, hba⟩ ↦ hs ((toAntisymmetrization_eq _ _ _).mp hba).ge hb,
    fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- Private helper: preimage of image under `toAntisymmetrization` recovers any upper set. -/
private lemma preimage_image_toAntisymmetrization_of_isUpperSet {s : Set α} (hs : IsUpperSet s) :
    toAntisymmetrization (α := α) (· ≤ ·) ⁻¹'
      (toAntisymmetrization (α := α) (· ≤ ·) '' s) = s :=
  Set.ext fun a ↦ ⟨fun ⟨_, hb, hba⟩ ↦ hs ((toAntisymmetrization_eq _ _ _).mp hba).le hb,
    fun ha ↦ ⟨a, ha, rfl⟩⟩

end Helpers

/-- Exact order (and complete lattice) isomorphism between `LowerSet α` and
`LowerSet (Antisymmetrization α (· ≤ ·))`. -/
def lowerSetOrderIsoAntisymmetrization (α : Type*) [Preorder α] :
    LowerSet α ≃o LowerSet (Antisymmetrization α (· ≤ ·)) where
  toFun L := ⟨toAntisymmetrization (α := α) (· ≤ ·) '' (L : Set α),
    isLowerSet_image_toAntisymmetrization L.lower⟩
  invFun M := ⟨toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' (M : Set _),
    M.lower.preimage toAntisymmetrization_mono⟩
  left_inv L := LowerSet.ext (preimage_image_toAntisymmetrization_of_isLowerSet L.lower)
  right_inv M := LowerSet.ext <|
    Set.image_preimage_eq (M : Set (Antisymmetrization α (· ≤ ·))) toAntisymmetrization_surjective
  map_rel_iff' {L₁ L₂} := by
    change toAntisymmetrization (α := α) (· ≤ ·) '' (L₁ : Set α) ⊆
        toAntisymmetrization (α := α) (· ≤ ·) '' (L₂ : Set α) ↔ (L₁ : Set α) ⊆ (L₂ : Set α)
    refine ⟨fun h a ha ↦ ?_, Set.image_mono⟩
    have hpre : a ∈ toAntisymmetrization (α := α) (· ≤ ·) ⁻¹'
        (toAntisymmetrization (α := α) (· ≤ ·) '' (L₂ : Set α)) := h ⟨a, ha, rfl⟩
    rwa [preimage_image_toAntisymmetrization_of_isLowerSet L₂.lower] at hpre

/-- Exact order (and complete lattice) isomorphism between `UpperSet α` and
`UpperSet (Antisymmetrization α (· ≤ ·))`. -/
def upperSetOrderIsoAntisymmetrization (α : Type*) [Preorder α] :
    UpperSet α ≃o UpperSet (Antisymmetrization α (· ≤ ·)) where
  toFun U := ⟨toAntisymmetrization (α := α) (· ≤ ·) '' (U : Set α),
    isUpperSet_image_toAntisymmetrization U.upper⟩
  invFun V := ⟨toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' (V : Set _),
    V.upper.preimage toAntisymmetrization_mono⟩
  left_inv U := UpperSet.ext (preimage_image_toAntisymmetrization_of_isUpperSet U.upper)
  right_inv V := UpperSet.ext <|
    Set.image_preimage_eq (V : Set (Antisymmetrization α (· ≤ ·))) toAntisymmetrization_surjective
  map_rel_iff' {U₁ U₂} := by
    rw [← UpperSet.coe_subset_coe, ← UpperSet.coe_subset_coe]
    change toAntisymmetrization (α := α) (· ≤ ·) '' (U₂ : Set α) ⊆
        toAntisymmetrization (α := α) (· ≤ ·) '' (U₁ : Set α) ↔ (U₂ : Set α) ⊆ (U₁ : Set α)
    refine ⟨fun h a ha ↦ ?_, Set.image_mono⟩
    have hpre : a ∈ toAntisymmetrization (α := α) (· ≤ ·) ⁻¹'
        (toAntisymmetrization (α := α) (· ≤ ·) '' (U₁ : Set α)) := h ⟨a, ha, rfl⟩
    rwa [preimage_image_toAntisymmetrization_of_isUpperSet U₁.upper] at hpre

section Api

variable {α : Type*} [Preorder α]

/-- Membership in `lowerSetOrderIsoAntisymmetrization α L` on quotient classes. -/
@[simp, grind =]
theorem mem_lowerSetOrderIsoAntisymmetrization_mk (L : LowerSet α) (a : α) :
    toAntisymmetrization (α := α) (· ≤ ·) a ∈ lowerSetOrderIsoAntisymmetrization α L ↔ a ∈ L := by
  unfold lowerSetOrderIsoAntisymmetrization
  change a ∈ toAntisymmetrization (α := α) (· ≤ ·) ⁻¹'
      (toAntisymmetrization (α := α) (· ≤ ·) '' (L : Set α)) ↔ a ∈ L
  rw [preimage_image_toAntisymmetrization_of_isLowerSet L.lower]; rfl

/-- Membership in `(lowerSetOrderIsoAntisymmetrization α).symm M`. -/
@[simp, grind =]
theorem mem_lowerSetOrderIsoAntisymmetrization_symm
    (M : LowerSet (Antisymmetrization α (· ≤ ·))) (a : α) :
    a ∈ (lowerSetOrderIsoAntisymmetrization α).symm M ↔
      toAntisymmetrization (α := α) (· ≤ ·) a ∈ M := by
        unfold lowerSetOrderIsoAntisymmetrization; rfl

/-- `lowerSetOrderIsoAntisymmetrization` preserves `⊥`, `⊤`, `⊔`, `⊓`, `sSup`, and `sInf`. -/
theorem lowerSetOrderIsoAntisymmetrization_preserves_completeLattice
    (L₁ L₂ : LowerSet α) (S : Set (LowerSet α)) :
    let e := lowerSetOrderIsoAntisymmetrization α
    e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧ e (L₁ ⊔ L₂) = e L₁ ⊔ e L₂ ∧ e (L₁ ⊓ L₂) = e L₁ ⊓ e L₂ ∧
      e (sSup S) = sSup (e '' S) ∧ e (sInf S) = sInf (e '' S) := by
  intro e; exact ⟨e.map_bot, e.map_top, e.map_sup L₁ L₂, e.map_inf L₁ L₂,
    (e.map_sSup S).trans sSup_image.symm, (e.map_sInf S).trans sInf_image.symm⟩

/-- Membership in `upperSetOrderIsoAntisymmetrization α U` on quotient classes. -/
@[simp, grind =]
theorem mem_upperSetOrderIsoAntisymmetrization_mk (U : UpperSet α) (a : α) :
    toAntisymmetrization (α := α) (· ≤ ·) a ∈ upperSetOrderIsoAntisymmetrization α U ↔ a ∈ U := by
  unfold upperSetOrderIsoAntisymmetrization
  change a ∈ toAntisymmetrization (α := α) (· ≤ ·) ⁻¹'
      (toAntisymmetrization (α := α) (· ≤ ·) '' (U : Set α)) ↔ a ∈ U
  rw [preimage_image_toAntisymmetrization_of_isUpperSet U.upper]; rfl

/-- Membership in `(upperSetOrderIsoAntisymmetrization α).symm V`. -/
@[simp, grind =]
theorem mem_upperSetOrderIsoAntisymmetrization_symm
    (V : UpperSet (Antisymmetrization α (· ≤ ·))) (a : α) :
    a ∈ (upperSetOrderIsoAntisymmetrization α).symm V ↔
      toAntisymmetrization (α := α) (· ≤ ·) a ∈ V := by
        unfold upperSetOrderIsoAntisymmetrization; rfl

/-- `upperSetOrderIsoAntisymmetrization` preserves `⊥`, `⊤`, `⊔`, `⊓`, `sSup`, and `sInf`. -/
theorem upperSetOrderIsoAntisymmetrization_preserves_completeLattice
    (U₁ U₂ : UpperSet α) (S : Set (UpperSet α)) :
    let e := upperSetOrderIsoAntisymmetrization α
    e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧ e (U₁ ⊔ U₂) = e U₁ ⊔ e U₂ ∧ e (U₁ ⊓ U₂) = e U₁ ⊓ e U₂ ∧
      e (sSup S) = sSup (e '' S) ∧ e (sInf S) = sInf (e '' S) := by
  intro e; exact ⟨e.map_bot, e.map_top, e.map_sup U₁ U₂, e.map_inf U₁ U₂,
    (e.map_sSup S).trans sSup_image.symm, (e.map_sInf S).trans sInf_image.symm⟩

end Api

end LowerUpperSetIso

/-! ### Section 4: Moylan / Aho–Garey–Ullman Classification for Finite Preorders -/

section PreorderMinimalDigraph

/-- Private helper: antisymmetrization of a finite preorder is finite. -/
private lemma finite_antisymmetrization (α : Type*) [Preorder α] [Finite α] :
    Finite (Antisymmetrization α (· ≤ ·)) :=
  Finite.of_surjective (toAntisymmetrization (α := α) (· ≤ ·)) toAntisymmetrization_surjective

/-- The antisymmetrization block (equivalence class) of `q : Antisymmetrization α (· ≤ ·)`. -/
def preorderBlock {α : Type*} [Preorder α] (q : Antisymmetrization α (· ≤ ·)) : Set α :=
  {a : α | toAntisymmetrization (· ≤ ·) a = q}

/-- Definitional unfolding of `preorderBlock`. -/
lemma preorderBlock_def {α : Type*} [Preorder α] (q : Antisymmetrization α (· ≤ ·)) :
    preorderBlock q = {a : α | toAntisymmetrization (· ≤ ·) a = q} := by
  unfold preorderBlock; rfl

/-- Membership in `preorderBlock`. -/
@[simp, grind =]
theorem mem_preorderBlock_iff {α : Type*} [Preorder α]
    {q : Antisymmetrization α (· ≤ ·)} {a : α} :
    a ∈ preorderBlock q ↔ toAntisymmetrization (· ≤ ·) a = q := by
  unfold preorderBlock; rfl

/-- Every antisymmetrization block is nonempty. -/
theorem preorderBlock_nonempty {α : Type*} [Preorder α] (q : Antisymmetrization α (· ≤ ·)) :
    (preorderBlock q).Nonempty :=
  Antisymmetrization.induction_on (· ≤ ·) q fun a ↦ ⟨a, rfl⟩

/-- A digraph `D` on `B` is a Hamiltonian cycle on `B` if it is the functional graph of a
single-cycle permutation `π : Equiv.Perm B` acting transitively on `B`. -/
def IsBlockHamiltonianCycle {B : Type*} (D : Digraph B) : Prop :=
  ∃ π : Equiv.Perm B,
    (∀ x y : B, D.Adj x y ↔ π x = y) ∧
    (∀ x y : B, ∃ n : ℕ, (π^[n]) x = y)

/-- Definitional unfolding of `IsBlockHamiltonianCycle`. -/
lemma isBlockHamiltonianCycle_def {B : Type*} (D : Digraph B) :
    IsBlockHamiltonianCycle D =
      ∃ π : Equiv.Perm B,
        (∀ x y : B, D.Adj x y ↔ π x = y) ∧
        (∀ x y : B, ∃ n : ℕ, (π^[n]) x = y) := by
  unfold IsBlockHamiltonianCycle; rfl

/-- Characterization of `IsBlockHamiltonianCycle`. -/
@[simp, grind =]
theorem isBlockHamiltonianCycle_iff {B : Type*} {D : Digraph B} :
    IsBlockHamiltonianCycle D ↔
      ∃ π : Equiv.Perm B,
        (∀ x y : B, D.Adj x y ↔ π x = y) ∧
        (∀ x y : B, ∃ n : ℕ, (π^[n]) x = y) := by
  unfold IsBlockHamiltonianCycle; rfl

/-- Private helper: a reachability path between distinct vertices has a first step leaving the
starting vertex. -/
private lemma exists_adj_ne_of_reflTransGen_ne {B : Type*} {D : Digraph B} {x y : B}
    (hxy : ReflTransGen D.Adj x y) (hne : x ≠ y) : ∃ z : B, z ≠ x ∧ D.Adj x z := by
  induction hxy using ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head a b hab _ ih =>
    by_cases hba : b = a
    · exact hba ▸ ih (hba.symm ▸ hne)
    · exact ⟨b, hba, hab⟩

/-- Private helper: arc count equals the sum of out-degrees on a finite digraph. -/
private lemma arcCount_eq_sum_outDegree {B : Type*} [Fintype B] (D : Digraph B) :
    arcCount D = ∑ x : B, D.outDegree x := by
  classical
  rw [arcCount_eq_card_filter]; simp_rw [Digraph.outDegree_eq_card_filter]
  let row : B → Finset (B × B) := fun x ↦
    (Finset.univ.filter fun y : B ↦ D.Adj x y).image fun y ↦ (x, y)
  have hbi : (Finset.univ.filter fun p : B × B ↦ D.Adj p.1 p.2) = Finset.univ.biUnion row := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, row]
    exact ⟨fun h ↦ ⟨u, v, h, rfl⟩,
      fun ⟨_, _, hxy, hEq⟩ ↦ by rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hxy⟩
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
      (Prod.mk.inj h).2
  · intro x _ y _ hxy; simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, row] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, hEq⟩
    exact hxy (Prod.mk.inj hEq).1.symm

/-- Private helper: on a finite type `B` of cardinality `≥ 2`, every element admits a distinct
element. -/
private lemma exists_ne_of_two_le_card {B : Type*} [Fintype B]
    (hcard : 2 ≤ Fintype.card B) (x : B) : ∃ y : B, y ≠ x := by
  by_contra hall; push Not at hall
  have : Fintype.card B ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  omega

/-- Private helper: every vertex of a strongly connected digraph on `≥ 2` vertices has
out-degree `≥ 1`. -/
private lemma one_le_outDegree_of_stronglyConnected {B : Type*} [Fintype B]
    (hcard : 2 ≤ Fintype.card B) {D : Digraph B}
    (hsc : ∀ x y : B, ReflTransGen D.Adj x y) (x : B) : 1 ≤ D.outDegree x := by
  obtain ⟨y, hyx⟩ := exists_ne_of_two_le_card hcard x
  obtain ⟨z, -, hxz⟩ := exists_adj_ne_of_reflTransGen_ne (hsc x y) hyx.symm
  exact Digraph.outDegree_pos_iff.mpr ⟨z, hxz⟩

/-- Private helper: every strongly connected digraph on a finite type `B` of size `≥ 2` has at
least `Fintype.card B` arcs. -/
private lemma card_le_arcCount_of_stronglyConnected {B : Type*} [Fintype B]
    (hcard : 2 ≤ Fintype.card B) {D : Digraph B}
    (hsc : ∀ x y : B, ReflTransGen D.Adj x y) : Fintype.card B ≤ arcCount D := by
  rw [arcCount_eq_sum_outDegree]
  calc Fintype.card B = ∑ _x : B, 1 := by simp
    _ ≤ ∑ x : B, D.outDegree x := Finset.sum_le_sum fun x _ ↦
      one_le_outDegree_of_stronglyConnected hcard hsc x

/-- Every `IsBlockHamiltonianCycle` on a finite type `B` with `2 ≤ Fintype.card B` is strongly
connected and has exactly `Fintype.card B` arcs; conversely, strong connectivity with
`arcCount D = Fintype.card B` forces `IsBlockHamiltonianCycle D` (and looplessness). -/
theorem isBlockHamiltonianCycle_iff_stronglyConnected_arcCount {B : Type*} [Fintype B]
    (hcard : 2 ≤ Fintype.card B) (D : Digraph B) :
    IsBlockHamiltonianCycle D ↔
      (∀ x y : B, ReflTransGen D.Adj x y) ∧ arcCount D = Fintype.card B := by
  constructor
  · rintro ⟨π, hadj, htrans⟩
    refine ⟨fun x y ↦ ?_, ?_⟩
    · obtain ⟨n, rfl⟩ := htrans x y
      induction n with
      | zero => exact .refl
      | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.tail ((hadj _ _).mpr rfl)
    · rw [arcCount_eq_sum_outDegree]
      have hout : ∀ x : B, D.outDegree x = 1 := fun x ↦ by
        classical
        rw [Digraph.outDegree_eq_card_filter,
          show (Finset.univ.filter fun y : B ↦ D.Adj x y) = {π x} by ext y; simp [hadj, eq_comm],
          Finset.card_singleton]
      simp [hout]
  · rintro ⟨hsc, harc⟩
    have hsum : ∑ _x : B, (1 : ℕ) = ∑ x : B, D.outDegree x := by
      rw [← arcCount_eq_sum_outDegree, harc]; simp
    have hout1 : ∀ x : B, D.outDegree x = 1 := fun x ↦
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ : B ↦ 1) (g := D.outDegree)
        fun v _ ↦ one_le_outDegree_of_stronglyConnected hcard hsc v).mp hsum x
        (Finset.mem_univ x)).symm
    have huniq : ∀ x : B, ∃! y : B, D.Adj x y := fun x ↦ by
      classical
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
        (by rw [← Digraph.outDegree_eq_card_filter, hout1 x] :
          (Finset.univ.filter fun y : B ↦ D.Adj x y).card = 1)
      exact ⟨y, (Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)).2, fun z hz ↦
        Finset.mem_singleton.mp (hy ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩
    choose f hf hadj_uniq using huniq
    have hadj_iff : ∀ x y : B, D.Adj x y ↔ f x = y := fun x y ↦
      ⟨fun h ↦ (hadj_uniq x y h).symm, fun h ↦ h ▸ hf x⟩
    have htrans : ∀ x y : B, ∃ n : ℕ, (f^[n]) x = y := fun x y ↦ by
      induction hsc x y with
      | refl => exact ⟨0, rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, (hadj_iff a b).mp hab]⟩
    have hsurj : Function.Surjective f := fun y ↦ by
      obtain ⟨x, hxy⟩ := exists_ne_of_two_le_card hcard y
      obtain ⟨n, hn⟩ := htrans x y
      cases n with
      | zero => exact (hxy hn).elim
      | succ m => exact ⟨(f^[m]) x, by rwa [Function.iterate_succ_apply'] at hn⟩
    exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
      hadj_iff, htrans⟩

/-- Every `IsBlockHamiltonianCycle` on a finite type with `2 ≤ Fintype.card B` is loopless. -/
theorem IsBlockHamiltonianCycle.isLoopless {B : Type*} [Fintype B]
    (hcard : 2 ≤ Fintype.card B) {D : Digraph B} (h : IsBlockHamiltonianCycle D) :
    D.IsLoopless := by
  rcases h with ⟨π, hadj, htrans⟩
  intro x hxx
  have hfix : π x = x := (hadj x x).mp hxx
  have hiter : ∀ n : ℕ, (π^[n]) x = x := fun n ↦ by
    induction n with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply', ih, hfix]
  obtain ⟨y, hyx⟩ := exists_ne_of_two_le_card hcard x
  obtain ⟨n, hn⟩ := htrans x y
  exact hyx (hn.symm.trans (hiter n))

/-- Every finite type `B` with `2 ≤ Fintype.card B` admits a directed Hamiltonian cycle digraph. -/
theorem exists_isBlockHamiltonianCycle {B : Type*} [Fintype B] (hcard : 2 ≤ Fintype.card B) :
    ∃ D : Digraph B, IsBlockHamiltonianCycle D := by
  let k : ℕ := Fintype.card B; have hk : 0 < k := by omega
  let e : B ≃ Fin k := Fintype.equivFin B
  let step : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
      invFun := fun i ↦ ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ hk⟩
      left_inv := fun i ↦ Fin.ext <| by
        change ((i.val + 1) % k + (k - 1)) % k = i.val
        rw [Nat.mod_add_mod, add_assoc, show 1 + (k - 1) = k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i ↦ Fin.ext <| by
        change ((i.val + (k - 1)) % k + 1) % k = i.val
        rw [Nat.mod_add_mod, add_assoc, show k - 1 + 1 = k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  let π : Equiv.Perm B := (e.trans step).trans e.symm
  have hπ_iter : ∀ (n : ℕ) (x : B),
      (π^[n]) x = e.symm ⟨((e x).val + n) % k, Nat.mod_lt _ hk⟩ := fun n ↦ by
    induction n with
    | zero =>
      intro x; simp only [Function.iterate_zero, id_eq, add_zero]
      rw [show (⟨(e x).val % k, Nat.mod_lt _ hk⟩ : Fin k) = e x from
        Fin.ext (Nat.mod_eq_of_lt (e x).isLt), e.symm_apply_apply]
    | succ m ih =>
      intro x; rw [Function.iterate_succ_apply', ih x]
      change e.symm (step (e (e.symm ⟨((e x).val + m) % k, Nat.mod_lt _ hk⟩))) = _
      rw [e.apply_symm_apply]
      exact congrArg e.symm <| Fin.ext (by
        change (((e x).val + m) % k + 1) % k = ((e x).val + (m + 1)) % k
        rw [Nat.mod_add_mod, add_assoc])
  refine ⟨⟨fun x y ↦ π x = y⟩, π, fun _ _ ↦ .rfl, fun x y ↦ ⟨(k - (e x).val) + (e y).val, ?_⟩⟩
  rw [hπ_iter, show (⟨((e x).val + (k - (e x).val + (e y).val)) % k, Nat.mod_lt _ hk⟩ : Fin k) = e y
    from Fin.ext (by
      change ((e x).val + (k - (e x).val + (e y).val)) % k = (e y).val
      rw [show (e x).val + (k - (e x).val + (e y).val) = k + (e y).val by have := (e x).isLt; omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (e y).isLt]), e.symm_apply_apply]

/-- The minimum arc count of a digraph generating a finite preorder `α`: the sum of block sizes
over all nontrivial blocks (`|B(q)| ≥ 2`) plus the number of Hasse covers in
`Antisymmetrization α (· ≤ ·)`. -/
noncomputable def preorderMinEquivalentArcCount (α : Type*) [Preorder α] [Fintype α] : ℕ :=
  let _ : Finite (Antisymmetrization α (· ≤ ·)) := finite_antisymmetrization α
  let _ : Fintype (Antisymmetrization α (· ≤ ·)) := Fintype.ofFinite _
  let _ := Classical.decPred fun q : Antisymmetrization α (· ≤ ·) ↦
    2 ≤ (preorderBlock q).ncard
  (Finset.univ.filter fun q : Antisymmetrization α (· ≤ ·) ↦
      2 ≤ (preorderBlock q).ncard).sum (fun q ↦ (preorderBlock q).ncard) +
    ({p : Antisymmetrization α (· ≤ ·) × Antisymmetrization α (· ≤ ·) | p.1 ⋖ p.2}).ncard

/-- Explicit formula for `preorderMinEquivalentArcCount α` with any `Fintype` and decidability
instances on `Antisymmetrization α (· ≤ ·)`. -/
theorem preorderMinEquivalentArcCount_eq (α : Type*) [Preorder α] [Fintype α]
    [Fintype (Antisymmetrization α (· ≤ ·))]
    [DecidablePred fun q : Antisymmetrization α (· ≤ ·) ↦ 2 ≤ (preorderBlock q).ncard]
    [DecidableRel (· ⋖ · : Antisymmetrization α (· ≤ ·) → Antisymmetrization α (· ≤ ·) → Prop)] :
    preorderMinEquivalentArcCount α =
      (Finset.univ.filter fun q : Antisymmetrization α (· ≤ ·) ↦
          2 ≤ (preorderBlock q).ncard).sum (fun q ↦ (preorderBlock q).ncard) +
        (Finset.univ.filter fun p :
            Antisymmetrization α (· ≤ ·) × Antisymmetrization α (· ≤ ·) ↦ p.1 ⋖ p.2).card := by
  unfold preorderMinEquivalentArcCount
  refine congrArg₂ (· + ·) (Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl) ?_
  rw [← Set.ncard_coe_finset]; congr 1; ext ⟨q₁, q₂⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

/-- Private helper: arc count of `H` induced on a block `preorderBlock q`. -/
private noncomputable def blockArcCount {α : Type*} [Preorder α] [Fintype α]
    (H : Digraph α) (q : Antisymmetrization α (· ≤ ·)) : ℕ :=
  let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
  arcCount (H.induce (preorderBlock q))

/-- Private helper: any path in `H` (with `ReflTransGen H.Adj = (· ≤ ·)`) between two vertices in
the same antisymmetrization block stays entirely within that block. -/
private lemma reflTransGen_induce_block_of_reflTransGen_eq {α : Type*} [Preorder α]
    {H : Digraph α} (hH : ReflTransGen H.Adj = (· ≤ ·))
    (q : Antisymmetrization α (· ≤ ·)) (u v : preorderBlock q) :
    ReflTransGen (H.induce (preorderBlock q)).Adj u v := by
  have hH_iff : ∀ x y : α, ReflTransGen H.Adj x y ↔ x ≤ y := fun x y ↦
    iff_of_eq (congrFun (congrFun hH x) y)
  have huv : ReflTransGen H.Adj u.1 v.1 := (hH_iff u.1 v.1).mpr <| by
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff, u.2, v.2]
  have haux : ∀ x y : α, ReflTransGen H.Adj x y →
      (hx : x ∈ preorderBlock q) → (hy : y ∈ preorderBlock q) →
      ReflTransGen (H.induce (preorderBlock q)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := fun x y hxy ↦ by
    induction hxy with
    | refl => intro _ _; exact .refl
    | @tail a b hxa hab ih =>
      intro hx hb
      have h1 : q ≤ toAntisymmetrization (· ≤ ·) a :=
        hx ▸ toAntisymmetrization_mono ((hH_iff x a).mp hxa)
      have h2 : toAntisymmetrization (· ≤ ·) a ≤ q :=
        hb ▸ toAntisymmetrization_mono ((hH_iff a b).mp (ReflTransGen.single hab))
      exact (ih hx (le_antisymm h2 h1)).tail (Digraph.induce_adj.mpr hab)
  exact haux u.1 v.1 huv u.2 v.2

/-- Private helper: projected inter-block digraph on `Antisymmetrization α (· ≤ ·)`. -/
private def interBlockProjDigraph {α : Type*} [Preorder α] (H : Digraph α) :
    Digraph (Antisymmetrization α (· ≤ ·)) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ u v : α,
    toAntisymmetrization (· ≤ ·) u = q₁ ∧ toAntisymmetrization (· ≤ ·) v = q₂ ∧ H.Adj u v

/-- Private helper: when `ReflTransGen H.Adj = (· ≤ ·)`, the projected inter-block digraph
generates the quotient partial order on `Antisymmetrization α (· ≤ ·)`. -/
private lemma reflTransGen_interBlockProjDigraph {α : Type*} [Preorder α]
    {H : Digraph α} (hH : ReflTransGen H.Adj = (· ≤ ·)) :
    ReflTransGen (interBlockProjDigraph H).Adj = (· ≤ ·) := by
  have hH_iff : ∀ x y : α, ReflTransGen H.Adj x y ↔ x ≤ y := fun x y ↦
    iff_of_eq (congrFun (congrFun hH x) y)
  funext q₁ q₂; apply propext; constructor
  · intro h; induction h with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      obtain ⟨-, u, v, rfl, rfl, huv⟩ := hstep
      exact ih.trans (toAntisymmetrization_mono ((hH_iff u v).mp (ReflTransGen.single huv)))
  · intro hle
    refine Antisymmetrization.induction_on (· ≤ ·) q₁ (fun u hle' ↦ ?_) hle
    refine Antisymmetrization.induction_on (· ≤ ·) q₂ (fun v huv_le ↦ ?_) hle'
    have huv : ReflTransGen H.Adj u v :=
      (hH_iff u v).mpr (toAntisymmetrization_le_toAntisymmetrization_iff.mp huv_le)
    clear huv_le; induction huv with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      by_cases hEq : toAntisymmetrization (· ≤ ·) a = toAntisymmetrization (· ≤ ·) b
      · exact hEq ▸ ih
      · exact ih.tail ⟨hEq, a, b, rfl, rfl, hab⟩

/-- Private helper: partition of `H.arcSet` into intra-block arcs and inter-block arcs. -/
private lemma arcCount_eq_intra_add_inter {α : Type*} [Preorder α] [Fintype α]
    [Fintype (Antisymmetrization α (· ≤ ·))] (H : Digraph α) :
    arcCount H =
      (∑ q : Antisymmetrization α (· ≤ ·), blockArcCount H q) +
      ({p : α × α | H.Adj p.1 p.2 ∧
        toAntisymmetrization (· ≤ ·) p.1 ≠ toAntisymmetrization (· ≤ ·) p.2}).ncard := by
  classical
  let intra : Set (α × α) := {p : α × α | H.Adj p.1 p.2 ∧
    toAntisymmetrization (· ≤ ·) p.1 = toAntisymmetrization (· ≤ ·) p.2}
  let inter : Set (α × α) := {p : α × α | H.Adj p.1 p.2 ∧
    toAntisymmetrization (· ≤ ·) p.1 ≠ toAntisymmetrization (· ≤ ·) p.2}
  have hunion : H.arcSet = intra ∪ inter := by
    ext ⟨u, v⟩; simp only [Digraph.mem_arcSet_iff, Set.mem_union, Set.mem_ofPred_eq, intra, inter]
    tauto
  have hdisj : Disjoint intra inter := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [arcCount_eq_digraph_arcCount, Digraph.arcCount_eq_ncard, hunion,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  congr 1
  have hcard_intra : intra.ncard = (Finset.univ.filter fun p : α × α ↦ H.Adj p.1 p.2 ∧
      toAntisymmetrization (· ≤ ·) p.1 = toAntisymmetrization (· ≤ ·) p.2).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ⟨u, v⟩; simp [intra]
  let blockArcs : Antisymmetrization α (· ≤ ·) → Finset (α × α) := fun q ↦
    Finset.univ.filter fun p : α × α ↦
      H.Adj p.1 p.2 ∧ p.1 ∈ preorderBlock q ∧ p.2 ∈ preorderBlock q
  have hbi : (Finset.univ.filter fun p : α × α ↦ H.Adj p.1 p.2 ∧
        toAntisymmetrization (· ≤ ·) p.1 = toAntisymmetrization (· ≤ ·) p.2) =
      Finset.univ.biUnion blockArcs := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_preorderBlock_iff, blockArcs]
    exact ⟨fun ⟨huv, hEq⟩ ↦ ⟨toAntisymmetrization (· ≤ ·) u, huv, rfl, hEq.symm⟩,
      fun ⟨_, huv, hu, hv⟩ ↦ ⟨huv, hu.trans hv.symm⟩⟩
  rw [hcard_intra, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    unfold blockArcCount; let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
    rw [arcCount_eq_card_filter]
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2.2.1⟩, ⟨p.2, (Finset.mem_filter.mp hp).2.2.2⟩))
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Digraph.induce_adj.mpr (Finset.mem_filter.mp hp).2.1⟩)
      (fun p₁ _ p₂ _ hEq ↦ by
        cases p₁; cases p₂; simp only [Prod.mk.injEq, Subtype.mk.injEq] at hEq
        exact Prod.ext hEq.1 hEq.2)
      (fun p hp ↦ ⟨(p.1.1, p.2.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Digraph.induce_adj.mp (Finset.mem_filter.mp hp).2, p.1.2, p.2.2⟩,
        by cases p; rfl⟩)
  · intro q₁ _ q₂ _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne (((Finset.mem_filter.mp hp₁).2.2.1).symm.trans (Finset.mem_filter.mp hp₂).2.2.1)

/-- Private helper: if a partial order has `D_lt := ⟨(· < ·)⟩`, its `ReflTransGen` is `(· ≤ ·)`. -/
private lemma reflTransGen_lt_eq_le {Q : Type*} [PartialOrder Q] :
    ReflTransGen (· < · : Q → Q → Prop) = (· ≤ ·) := by
  funext a b; apply propext
  refine ⟨fun h ↦ ?_, fun h ↦ (eq_or_lt_of_le h).elim (fun h ↦ h ▸ .refl) .single⟩
  induction h with | refl => exact le_rfl | tail _ hlt ih => exact ih.trans hlt.le

/-- **Moylan / Aho–Garey–Ullman Classification of Minimal Equivalent Digraphs of Finite Preorders**.
For every finite preorder `α`:
1. There exists a digraph `H` on `α` with `ReflTransGen H.Adj = (· ≤ ·)` achieving
   `arcCount H = preorderMinEquivalentArcCount α`;
2. Every digraph `H` on `α` with `ReflTransGen H.Adj = (· ≤ ·)` satisfies
   `preorderMinEquivalentArcCount α ≤ arcCount H`;
3. For any digraph `H` with `ReflTransGen H.Adj = (· ≤ ·)`, equality
   `arcCount H = preorderMinEquivalentArcCount α` holds if and only if:
   - singleton blocks (`(preorderBlock q).ncard = 1`) contain no intra-block arcs;
   - every nontrivial block (`2 ≤ (preorderBlock q).ncard`) induces a directed Hamiltonian cycle;
   - every inter-block arc projects to a Hasse cover `q₁ ⋖ q₂` in `Antisymmetrization α (· ≤ ·)`,
     and every Hasse cover `q₁ ⋖ q₂` has a unique representative arc in `H`. -/
theorem preorder_minimalEquivalentDigraph_classification {α : Type*} [Preorder α] [Fintype α] :
    (∃ H : Digraph α, ReflTransGen H.Adj = (· ≤ ·) ∧
      arcCount H = preorderMinEquivalentArcCount α) ∧
    (∀ H : Digraph α, ReflTransGen H.Adj = (· ≤ ·) →
      preorderMinEquivalentArcCount α ≤ arcCount H) ∧
    (∀ H : Digraph α, ReflTransGen H.Adj = (· ≤ ·) →
      (arcCount H = preorderMinEquivalentArcCount α ↔
        (∀ q : Antisymmetrization α (· ≤ ·),
          (preorderBlock q).ncard = 1 → H.induce (preorderBlock q) = ⊥) ∧
        (∀ q : Antisymmetrization α (· ≤ ·),
          2 ≤ (preorderBlock q).ncard →
            IsBlockHamiltonianCycle (H.induce (preorderBlock q))) ∧
        (∀ u v : α, H.Adj u v →
          toAntisymmetrization (· ≤ ·) u ≠ toAntisymmetrization (· ≤ ·) v →
          toAntisymmetrization (· ≤ ·) u ⋖ toAntisymmetrization (· ≤ ·) v) ∧
        (∀ q₁ q₂ : Antisymmetrization α (· ≤ ·), q₁ ⋖ q₂ →
          ∃! p : α × α, H.Adj p.1 p.2 ∧
            toAntisymmetrization (· ≤ ·) p.1 = q₁ ∧
            toAntisymmetrization (· ≤ ·) p.2 = q₂))) := by
  classical
  let Q := Antisymmetrization α (· ≤ ·)
  let _ : Finite Q := finite_antisymmetrization α
  let _ : Fintype Q := Fintype.ofFinite Q
  let π : α → Q := toAntisymmetrization (· ≤ ·)
  let covSet : Set (Q × Q) := {p : Q × Q | p.1 ⋖ p.2}
  let blockMin : Q → ℕ := fun q ↦ if 2 ≤ (preorderBlock q).ncard then (preorderBlock q).ncard else 0
  have hmin_eq : preorderMinEquivalentArcCount α = (∑ q : Q, blockMin q) + covSet.ncard := by
    rw [preorderMinEquivalentArcCount_eq]
    refine congrArg₂ (· + ·) (Finset.sum_filter _ _) ?_
    rw [← Set.ncard_coe_finset]; congr 1; ext ⟨q₁, q₂⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, covSet]; rfl
  have hcard_block : ∀ q : Q,
      let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
      Fintype.card (preorderBlock q) = (preorderBlock q).ncard := fun q ↦ by
    let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
    rw [Set.ncard_eq_toFinset_card' (preorderBlock q)]
    exact Fintype.card_of_subtype (preorderBlock q).toFinset fun _ ↦ Set.mem_toFinset
  have hblock_pos : ∀ q : Q, 1 ≤ (preorderBlock q).ncard := fun q ↦
    (Set.ncard_pos (Set.toFinite _)).mpr (preorderBlock_nonempty q)
  have hlt_tr : TransGen (· < · : Q → Q → Prop) = (· < ·) := by
    funext a b; exact propext ⟨fun h ↦ by
      induction h with | single hab => exact hab | tail _ hbc ih => exact ih.trans hbc, .single⟩
  have hDlt_acyc : (⟨(· < ·)⟩ : Digraph Q).IsAcyclic := fun q hqq ↦ by
    have h : TransGen (· < · : Q → Q → Prop) q q := hqq; rw [hlt_tr] at h; exact lt_irrefl q h
  have hH0_eq : (⟨hasseCoverRel (TransGen (⟨(· < ·)⟩ : Digraph Q).Adj)⟩ : Digraph Q) =
      ⟨(· ⋖ ·)⟩ := by
    ext q₁ q₂; change hasseCoverRel (TransGen (· < · : Q → Q → Prop)) q₁ q₂ ↔ q₁ ⋖ q₂
    rw [hlt_tr, hasseCoverRel_lt_iff_covBy]
  have hbound_and_eq : ∀ H : Digraph α, ReflTransGen H.Adj = (· ≤ ·) →
      preorderMinEquivalentArcCount α ≤ arcCount H ∧
      (arcCount H = preorderMinEquivalentArcCount α ↔
        (∀ q : Q, (preorderBlock q).ncard = 1 → H.induce (preorderBlock q) = ⊥) ∧
        (∀ q : Q, 2 ≤ (preorderBlock q).ncard →
          IsBlockHamiltonianCycle (H.induce (preorderBlock q))) ∧
        (∀ u v : α, H.Adj u v → π u ≠ π v → π u ⋖ π v) ∧
        (∀ q₁ q₂ : Q, q₁ ⋖ q₂ →
          ∃! p : α × α, H.Adj p.1 p.2 ∧ π p.1 = q₁ ∧ π p.2 = q₂)) := fun H hH ↦ by
    let inter : Set (α × α) := {p : α × α | H.Adj p.1 p.2 ∧ π p.1 ≠ π p.2}
    let proj : α × α → Q × Q := fun p ↦ (π p.1, π p.2)
    have hsplit : arcCount H = (∑ q : Q, blockArcCount H q) + inter.ncard :=
      arcCount_eq_intra_add_inter H
    have hblock_le : ∀ q : Q, blockMin q ≤ blockArcCount H q := fun q ↦ by
      unfold blockArcCount; let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
      dsimp only [blockMin]; split_ifs with h2
      · rw [← hcard_block q] at h2 ⊢
        exact card_le_arcCount_of_stronglyConnected h2
          (reflTransGen_induce_block_of_reflTransGen_eq hH q)
      · exact Nat.zero_le _
    have hintra_le : ∑ q : Q, blockMin q ≤ ∑ q : Q, blockArcCount H q :=
      Finset.sum_le_sum fun q _ ↦ hblock_le q
    have hproj_img : proj '' inter = (interBlockProjDigraph H).arcSet := by
      ext ⟨q₁, q₂⟩; constructor
      · rintro ⟨⟨u, v⟩, ⟨huv, hne⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩; exact ⟨h1 ▸ h2 ▸ hne, u, v, h1, h2, huv⟩
      · rintro ⟨hne, u, v, h1, h2, huv⟩
        exact ⟨(u, v), ⟨huv, by dsimp only [π]; rw [h1, h2]; exact hne⟩, Prod.ext h1 h2⟩
    have hreach_proj : ReflTransGen (interBlockProjDigraph H).Adj =
        ReflTransGen (⟨(· < ·)⟩ : Digraph Q).Adj := by
      rw [reflTransGen_interBlockProjDigraph hH, reflTransGen_lt_eq_le]
    have hAGU := (ahoGareyUllman_finiteDAG_uniqueTransitiveReduction hDlt_acyc).2.1
      (interBlockProjDigraph H) hreach_proj
    have hcov_sub : covSet ⊆ proj '' inter := by
      rw [hproj_img]; exact fun _ hp ↦ (hH0_eq ▸ hAGU.1 : (⟨(· ⋖ ·)⟩ : Digraph Q) ≤ _) hp
    have hinter_le1 : covSet.ncard ≤ (proj '' inter).ncard :=
      Set.ncard_le_ncard hcov_sub (Set.toFinite _)
    have hinter_le2 : (proj '' inter).ncard ≤ inter.ncard := Set.ncard_image_le (Set.toFinite _)
    refine ⟨by rw [hmin_eq, hsplit]; exact Nat.add_le_add hintra_le (hinter_le1.trans hinter_le2),
      ⟨fun hEq ↦ ?_, fun ⟨hsing, hham, hinter_cov, hcov_uniq⟩ ↦ ?_⟩⟩
    · rw [hsplit, hmin_eq] at hEq
      have hintra_eq : ∑ q : Q, blockArcCount H q = ∑ q : Q, blockMin q := by omega
      have hinter_eq : inter.ncard = covSet.ncard := by omega
      have hblock_eq : ∀ q : Q, blockArcCount H q = blockMin q := fun q ↦
        ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := blockMin) (g := blockArcCount H)
          (fun q _ ↦ hblock_le q)).mp hintra_eq.symm q (Finset.mem_univ q)).symm
      have himg_eq_cov : proj '' inter = covSet :=
        (Set.eq_of_subset_of_ncard_le hcov_sub (by omega) (Set.toFinite _)).symm
      have hinj : Set.InjOn proj inter := by
        rw [← Set.ncard_image_iff (Set.toFinite _), himg_eq_cov]; exact hinter_eq.symm
      refine ⟨fun q hq1 ↦ ?_, fun q hq2 ↦ ?_, fun u v huv hne ↦ ?_, fun q₁ q₂ hcov ↦ ?_⟩
      · let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
        have h0 : arcCount (H.induce (preorderBlock q)) = 0 := by
          change blockArcCount H q = 0; rw [hblock_eq q]; simp [blockMin, hq1]
        exact Digraph.arcCount_eq_zero_iff.mp h0
      · let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
        rw [isBlockHamiltonianCycle_iff_stronglyConnected_arcCount (by rwa [hcard_block q])]
        refine ⟨reflTransGen_induce_block_of_reflTransGen_eq hH q, ?_⟩
        change blockArcCount H q = _; rw [hblock_eq q, hcard_block q]; simp [blockMin, hq2]
      · have hmem : proj (u, v) ∈ proj '' inter := ⟨(u, v), ⟨huv, hne⟩, rfl⟩
        rwa [himg_eq_cov] at hmem
      · rcases (himg_eq_cov.symm ▸ hcov : (q₁, q₂) ∈ proj '' inter) with ⟨p, hp_inter, hp_eq⟩
        rcases Prod.mk.inj hp_eq with ⟨hp1, hp2⟩
        refine ⟨p, ⟨hp_inter.1, hp1, hp2⟩, fun p' ⟨hp'_adj, hp'1, hp'2⟩ ↦
          hinj ⟨hp'_adj, by rw [hp'1, hp'2]; exact hcov.ne⟩ hp_inter
            (Prod.ext (hp'1.trans hp1.symm) (hp'2.trans hp2.symm))⟩
    · rw [hsplit, hmin_eq]; congr 1
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        unfold blockArcCount; let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
        dsimp only [blockMin]; split_ifs with h2
        · rw [← hcard_block q]
          exact ((isBlockHamiltonianCycle_iff_stronglyConnected_arcCount
            (by rwa [hcard_block q]) _).mp (hham q h2)).2
        · rw [hsing q (by have := hblock_pos q; omega), arcCount_eq_digraph_arcCount,
            Digraph.arcCount_bot]
      · have himg_eq_cov : proj '' inter = covSet := by
          ext ⟨q₁, q₂⟩
          refine ⟨fun ⟨⟨u, v⟩, ⟨huv, hne⟩, hEq⟩ ↦ by
              rcases Prod.mk.inj hEq with ⟨h1, h2⟩; exact h1 ▸ h2 ▸ hinter_cov u v huv hne,
            fun hcov ↦ by
              obtain ⟨p, ⟨hp_adj, hp1, hp2⟩, _⟩ := hcov_uniq q₁ q₂ hcov
              exact ⟨p, ⟨hp_adj, by rw [hp1, hp2]; exact hcov.ne⟩, Prod.ext hp1 hp2⟩⟩
        have hinj : Set.InjOn proj inter := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
          rcases Prod.mk.inj hEq with ⟨h1, h2⟩
          obtain ⟨_, _, huniq⟩ := hcov_uniq (π p₁.1) (π p₁.2) (hinter_cov p₁.1 p₁.2 hp₁.1 hp₁.2)
          exact (huniq p₁ ⟨hp₁.1, rfl, rfl⟩).trans (huniq p₂ ⟨hp₂.1, h1.symm, h2.symm⟩).symm
        rw [← himg_eq_cov, (Set.ncard_image_iff (Set.toFinite _)).mpr hinj]
  have hexists : ∃ H : Digraph α, ReflTransGen H.Adj = (· ≤ ·) ∧
      arcCount H = preorderMinEquivalentArcCount α := by
    have hcycle_ex : ∀ q : Q, 2 ≤ (preorderBlock q).ncard →
        ∃ C : Digraph (preorderBlock q), IsBlockHamiltonianCycle C := fun q hq ↦ by
      let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
      exact exists_isBlockHamiltonianCycle (by rwa [hcard_block q])
    choose C hC using hcycle_ex
    let rep : Q → α := ofAntisymmetrization (· ≤ ·)
    have hrep : ∀ q : Q, π (rep q) = q := fun q ↦ toAntisymmetrization_ofAntisymmetrization _ q
    let H : Digraph α := ⟨fun u v ↦
      (∃ (q : Q) (hq : 2 ≤ (preorderBlock q).ncard)
          (hu : u ∈ preorderBlock q) (hv : v ∈ preorderBlock q), (C q hq).Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
      (π u ⋖ π v ∧ u = rep (π u) ∧ v = rep (π v))⟩
    have hH_same_block : ∀ (q : Q) (u v : α),
        u ∈ preorderBlock q → v ∈ preorderBlock q → ReflTransGen H.Adj u v := fun q u v hu hv ↦ by
      by_cases h2 : 2 ≤ (preorderBlock q).ncard
      · let _ : Fintype (preorderBlock q) := Fintype.ofFinite _
        have hsc := ((isBlockHamiltonianCycle_iff_stronglyConnected_arcCount
          (by rwa [hcard_block q]) (C q h2)).mp (hC q h2)).1 ⟨u, hu⟩ ⟨v, hv⟩
        have hlift : ∀ a b : preorderBlock q,
            ReflTransGen (C q h2).Adj a b → ReflTransGen H.Adj a.1 b.1 := fun a b hab ↦ by
          induction hab with
          | refl => exact .refl
          | @tail x y _ hxy ih => exact ih.tail (Or.inl ⟨q, h2, x.2, y.2, hxy⟩)
        exact hlift ⟨u, hu⟩ ⟨v, hv⟩ hsc
      · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (by have := hblock_pos q; omega :
          (preorderBlock q).ncard = 1)
        have hua : u = a := by rwa [ha] at hu
        have hva : v = a := by rwa [ha] at hv
        rw [hua, hva]
    have hH_reach : ReflTransGen H.Adj = (· ≤ ·) := by
      funext u v; apply propext; constructor
      · intro h; induction h with
        | refl => exact le_rfl
        | @tail a b _ hab ih =>
          rcases hab with ⟨_, _, ha, hb, _⟩ | ⟨hcov, _, _⟩
          · exact ih.trans (toAntisymmetrization_le_toAntisymmetrization_iff.mp
              (le_of_eq (ha.trans hb.symm)))
          · exact ih.trans (toAntisymmetrization_le_toAntisymmetrization_iff.mp hcov.le)
      · intro huv
        have hcov_tr : TransGen (· ⋖ · : Q → Q → Prop) = (· < ·) :=
          Order.transGen_covBy_eq_lt_of_isIntervalFinite (Order.isIntervalFinite_of_finite Q)
        have hcov_rtr : ReflTransGen (· ⋖ · : Q → Q → Prop) (π u) (π v) := by
          rcases eq_or_lt_of_le (toAntisymmetrization_mono huv) with hEq | hlt
          · rw [show π u = π v from hEq]
          · exact ((iff_of_eq (congrFun (congrFun hcov_tr (π u)) (π v))).mpr hlt).to_reflTransGen
        have hpath : ∀ q₁ q₂ : Q, ReflTransGen (· ⋖ · : Q → Q → Prop) q₁ q₂ →
            ∀ x y : α, x ∈ preorderBlock q₁ → y ∈ preorderBlock q₂ →
            ReflTransGen H.Adj x y := fun q₁ q₂ hq ↦ by
          induction hq with
          | refl => exact fun x y hx hy ↦ hH_same_block q₁ x y hx hy
          | @tail qa qb _ hcov ih =>
            intro x y hx hy
            exact ((ih x (rep qa) hx (hrep qa)).tail
              (Or.inr ⟨by rwa [hrep qa, hrep qb], by rw [hrep qa], by rw [hrep qb]⟩)).trans
              (hH_same_block qb (rep qb) y (hrep qb) hy)
        exact hpath (π u) (π v) hcov_rtr u v rfl rfl
    refine ⟨H, hH_reach, (hbound_and_eq H hH_reach).2.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro q hq1; ext u v; simp only [Digraph.induce_adj, Digraph.bot_adj, iff_false]
      rintro (⟨q', hq'2, hu', _, _⟩ | ⟨hcov, _, _⟩)
      · have hqq : q' = q := hu'.symm.trans u.2; subst hqq; omega
      · exact hcov.ne (u.2.trans v.2.symm)
    · intro q hq2
      have hind : H.induce (preorderBlock q) = C q hq2 := by
        ext u v; simp only [Digraph.induce_adj]
        refine ⟨fun h ↦ ?_, fun hadj ↦ Or.inl ⟨q, hq2, u.2, v.2, hadj⟩⟩
        rcases h with ⟨q', _, hu', _, hadj⟩ | ⟨hcov, _, _⟩
        · have hqq : q' = q := hu'.symm.trans u.2; subst hqq; exact hadj
        · exact (hcov.ne (u.2.trans v.2.symm)).elim
      rw [hind]; exact hC q hq2
    · intro u v huv hne
      rcases huv with ⟨_, _, hu, hv, _⟩ | ⟨hcov, _, _⟩
      · exact (hne (hu.trans hv.symm)).elim
      · exact hcov
    · intro q₁ q₂ hcov
      refine ⟨(rep q₁, rep q₂),
        ⟨Or.inr ⟨by rwa [hrep q₁, hrep q₂], by rw [hrep q₁], by rw [hrep q₂]⟩,
          hrep q₁, hrep q₂⟩, fun ⟨u, v⟩ ⟨huv, hu, hv⟩ ↦ ?_⟩
      rcases huv with ⟨_, _, hu', hv', _⟩ | ⟨_, hru, hrv⟩
      · exact (hcov.ne (hu.symm.trans (hu'.trans (hv'.symm.trans hv)))).elim
      · exact Prod.ext (by rw [hru, hu]) (by rw [hrv, hv])
  exact ⟨hexists, fun H hH ↦ (hbound_and_eq H hH).1, fun H hH ↦ (hbound_and_eq H hH).2⟩

end PreorderMinimalDigraph

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Private 4-vertex diamond DAG with a transitive shortcut edge `(0, 3)`. -/
private def diamondDAG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)

/-- Private 4-vertex diamond Hasse reduction without the shortcut edge `(0, 3)`. -/
private def diamondReduction : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

private instance instDecidableRelDiamondDAG : DecidableRel diamondDAG.Adj := by
  intro u v; unfold diamondDAG; infer_instance

private instance instDecidableRelDiamondReduction : DecidableRel diamondReduction.Adj := by
  intro u v; unfold diamondReduction; infer_instance

/-- Concrete `Fin 4` diamond DAG witness for `ahoGareyUllman_finiteDAG_uniqueTransitiveReduction`:
a `5`-arc acyclic digraph whose unique unconstrained transitive reduction has `4` arcs and
coincides with both `⟨hasseCoverRel (TransGen D.Adj)⟩` and `Digraph.minimalEdges D`. -/
theorem witness_diamondDAG_uniqueTransitiveReduction :
    ∃ D H₀ : Digraph (Fin 4),
      D.IsAcyclic ∧ arcCount D = 5 ∧ arcCount H₀ = 4 ∧
      H₀ = ⟨hasseCoverRel (TransGen D.Adj)⟩ ∧ H₀ = Digraph.minimalEdges D ∧
      IsUnconstrainedTransitiveReduction D H₀ ∧
      ∀ H : Digraph (Fin 4), IsUnconstrainedTransitiveReduction D H → H = H₀ := by
  have hlt : ∀ u v : Fin 4, diamondDAG.Adj u v → u < v := fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htr_lt : ∀ u v : Fin 4, TransGen diamondDAG.Adj u v → u < v := fun _ _ h ↦ by
    induction h with | single h => exact hlt _ _ h | tail _ h ih => exact ih.trans (hlt _ _ h)
  have hacyc : diamondDAG.IsAcyclic := fun u hu ↦ lt_irrefl u (htr_lt u u hu)
  have hreach_eq : ReflTransGen diamondReduction.Adj = ReflTransGen diamondDAG.Adj := by
    funext u v; apply propext; constructor
    · exact ReflTransGen.mono (fun _ _ h ↦ by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) _ _
    · intro h; induction h with
      | refl => exact .refl
      | tail _ hab ih =>
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih.tail (Or.inl ⟨rfl, rfl⟩)
        · exact ih.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact ih.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact ih.tail (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact (ih.tail (Or.inl ⟨rfl, rfl⟩)).tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hnot12 : ¬ ReflTransGen diamondDAG.Adj 1 2 := fun h ↦ by
    rcases reflTransGen_iff_eq_or_transGen.mp h with h12 | htr
    · exact absurd h12 (by decide)
    · rcases TransGen.head'_iff.mp htr with ⟨z, h1z, hz2⟩
      rcases h1z with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        try exact absurd h (by decide)
      rcases reflTransGen_iff_eq_or_transGen.mp hz2 with h32 | h32
      · exact absurd h32 (by decide)
      · have := htr_lt 3 2 h32; omega
  have hAGU := ahoGareyUllman_finiteDAG_uniqueTransitiveReduction hacyc
  have hbtwn : ∀ a b w : Fin 4, w ≠ a → w ≠ b →
      diamondDAG.Reachable a w → diamondDAG.Reachable w b → a < w ∧ w < b :=
        fun a b w hwa hwb h1 h2 ↦
    ⟨(reflTransGen_iff_eq_or_transGen.mp (Digraph.reachable_iff.mp h1)).elim
        (fun e ↦ (hwa e).elim) (htr_lt a w),
     (reflTransGen_iff_eq_or_transGen.mp (Digraph.reachable_iff.mp h2)).elim
        (fun e ↦ (hwb e.symm).elim) (htr_lt w b)⟩
  have hH0_eq : (⟨hasseCoverRel (TransGen diamondDAG.Adj)⟩ : Digraph (Fin 4)) =
      diamondReduction := by
    refine le_antisymm (hAGU.2.1 diamondReduction hreach_eq).1 fun u v huv ↦ ?_
    rw [hAGU.2.2.2.2, Digraph.minimalEdges_adj]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl ⟨rfl, rfl⟩, fun ⟨w, h0, h1, r1, r2⟩ ↦ by have := hbtwn 0 1 w h0 h1 r1 r2; omega⟩
    · refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun ⟨w, h0, h2, r1, r2⟩ ↦ ?_⟩
      have := hbtwn 0 2 w h0 h2 r1 r2
      exact hnot12 ((by omega : w = 1) ▸ Digraph.reachable_iff.mp r2)
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun ⟨w, h1, h3, r1, r2⟩ ↦ ?_⟩
      have := hbtwn 1 3 w h1 h3 r1 r2
      exact hnot12 ((by omega : w = 2) ▸ Digraph.reachable_iff.mp r1)
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        fun ⟨w, h2, h3, r1, r2⟩ ↦ by have := hbtwn 2 3 w h2 h3 r1 r2; omega⟩
  refine ⟨diamondDAG, diamondReduction, hacyc, by rw [arcCount_eq_card_filter]; decide,
    by rw [arcCount_eq_card_filter]; decide, hH0_eq.symm, hH0_eq ▸ hAGU.2.2.2.2,
    hH0_eq ▸ hAGU.2.2.2.1, fun H hH ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := hAGU.2.2.1
  rw [huniq H hH, ← huniq ⟨hasseCoverRel (TransGen diamondDAG.Adj)⟩ hAGU.2.2.2.1, hH0_eq]

/-- Private 4-vertex carrier for the 3-element cycle block + 1-element block preorder witness. -/
private inductive CycleBlockVert : Type | v0 | v1 | v2 | v3 deriving DecidableEq

private def cycleBlockRank : CycleBlockVert → Fin 2 | .v3 => 1 | _ => 0

private instance instFintypeCycleBlockVert : Fintype CycleBlockVert where
  elems := {.v0, .v1, .v2, .v3}
  complete x := by cases x <;> simp

private instance instPreorderCycleBlockVert : Preorder CycleBlockVert :=
  Preorder.lift cycleBlockRank

private def cycleBlockDigraph₁ : Digraph CycleBlockVert where
  Adj u v := (u = .v0 ∧ v = .v1) ∨ (u = .v1 ∧ v = .v2) ∨ (u = .v2 ∧ v = .v0) ∨ (u = .v0 ∧ v = .v3)

private def cycleBlockDigraph₂ : Digraph CycleBlockVert where
  Adj u v := (u = .v0 ∧ v = .v2) ∨ (u = .v2 ∧ v = .v1) ∨ (u = .v1 ∧ v = .v0) ∨ (u = .v0 ∧ v = .v3)

private instance instDecidableRelCycleBlockDigraph₁ : DecidableRel cycleBlockDigraph₁.Adj := by
  intro u v; unfold cycleBlockDigraph₁; infer_instance

private instance instDecidableRelCycleBlockDigraph₂ : DecidableRel cycleBlockDigraph₂.Adj := by
  intro u v; unfold cycleBlockDigraph₂; infer_instance

/-- Private helper: any digraph on `CycleBlockVert` respecting `≤` with a directed `3`-cycle on
`{v0, v1, v2}` and an arc `v0 → v3` generates the preorder `(· ≤ ·)`. -/
private lemma cycleBlock_reach_eq (D : Digraph CycleBlockVert)
    (hle : ∀ u v, D.Adj u v → u ≤ v)
    (hcyc : ∀ u v : CycleBlockVert, u ≠ .v3 → v ≠ .v3 → ReflTransGen D.Adj u v)
    (h03 : D.Adj .v0 .v3) : ReflTransGen D.Adj = (· ≤ ·) := by
  funext u v; apply propext; constructor
  · intro h; induction h with
    | refl => exact le_rfl | tail _ hab ih => exact ih.trans (hle _ _ hab)
  · intro huv
    cases u with
    | v3 => cases v with | v3 => exact .refl | _ => exact absurd huv (by decide)
    | _ => cases v with
      | v3 => exact (hcyc _ .v0 (by decide) (by decide)).tail h03
      | _ => exact hcyc _ _ (by decide) (by decide)

/-- Sharpness and non-uniqueness witness for `preorder_minimalEquivalentDigraph_classification`:
there exists a `4`-vertex preorder with a `3`-element cycle block and a `1`-element block whose
minimum equivalent arc count is `3 + 1 = 4`, achieved by two distinct minimal equivalent digraphs
(showing that acyclicity is sharp for uniqueness in Aho–Garey–Ullman). -/
theorem witness_preorder_cycleBlock_nonuniqueMinimal :
    ∃ (α : Type) (_ : Preorder α) (_ : Fintype α) (H₁ H₂ : Digraph α),
      Fintype.card α = 4 ∧ preorderMinEquivalentArcCount α = 4 ∧
      ReflTransGen H₁.Adj = (· ≤ ·) ∧ ReflTransGen H₂.Adj = (· ≤ ·) ∧
      arcCount H₁ = 4 ∧ arcCount H₂ = 4 ∧ H₁ ≠ H₂ := by
  have hH1_reach : ReflTransGen cycleBlockDigraph₁.Adj = (· ≤ ·) := by
    have e01 : cycleBlockDigraph₁.Adj .v0 .v1 := Or.inl ⟨rfl, rfl⟩
    have e12 : cycleBlockDigraph₁.Adj .v1 .v2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have e20 : cycleBlockDigraph₁.Adj .v2 .v0 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    refine cycleBlock_reach_eq cycleBlockDigraph₁ (fun _ _ h ↦ by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (fun u v hu hv ↦ ?_) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    cases u <;> cases v <;>
      first
      | exact (hu rfl).elim | exact (hv rfl).elim | exact .refl
      | exact .single e01 | exact .single e12 | exact .single e20
      | exact (ReflTransGen.single e01).tail e12 | exact (ReflTransGen.single e12).tail e20
      | exact (ReflTransGen.single e20).tail e01
  have hH2_reach : ReflTransGen cycleBlockDigraph₂.Adj = (· ≤ ·) := by
    have e02 : cycleBlockDigraph₂.Adj .v0 .v2 := Or.inl ⟨rfl, rfl⟩
    have e21 : cycleBlockDigraph₂.Adj .v2 .v1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have e10 : cycleBlockDigraph₂.Adj .v1 .v0 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    refine cycleBlock_reach_eq cycleBlockDigraph₂ (fun _ _ h ↦ by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (fun u v hu hv ↦ ?_) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    cases u <;> cases v <;>
      first
      | exact (hu rfl).elim | exact (hv rfl).elim | exact .refl
      | exact .single e02 | exact .single e21 | exact .single e10
      | exact (ReflTransGen.single e02).tail e21 | exact (ReflTransGen.single e21).tail e10
      | exact (ReflTransGen.single e10).tail e02
  have hc1 : arcCount cycleBlockDigraph₁ = 4 := by rw [arcCount_eq_card_filter]; decide
  have hc2 : arcCount cycleBlockDigraph₂ = 4 := by rw [arcCount_eq_card_filter]; decide
  have hne : cycleBlockDigraph₁ ≠ cycleBlockDigraph₂ := fun hEq ↦ by
    rcases (hEq ▸ Or.inl ⟨rfl, rfl⟩ : cycleBlockDigraph₂.Adj .v0 .v1) with
      ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have hmin4 : preorderMinEquivalentArcCount CycleBlockVert = 4 := by
    classical
    let Q := Antisymmetrization CycleBlockVert (· ≤ ·)
    let _ : Finite Q := finite_antisymmetrization CycleBlockVert
    let _ : Fintype Q := Fintype.ofFinite Q
    let q0 : Q := toAntisymmetrization (· ≤ ·) .v0
    let q3 : Q := toAntisymmetrization (· ≤ ·) .v3
    have hq0_eq : ∀ i : CycleBlockVert, i ≠ .v3 → toAntisymmetrization (· ≤ ·) i = q0 :=
      fun i hi ↦ (toAntisymmetrization_eq _ _ _).mpr <| by
        cases i <;> first | exact (hi rfl).elim | exact ⟨by decide, by decide⟩
    have hq0_ne_q3 : q0 ≠ q3 := fun h ↦ absurd ((toAntisymmetrization_eq _ _ _).mp h).2 (by decide)
    have hq0_lt_q3 : q0 < q3 := by change cycleBlockRank .v0 < cycleBlockRank .v3; decide
    have hq_cases : ∀ q : Q, q = q0 ∨ q = q3 := fun q ↦
      Antisymmetrization.induction_on (· ≤ ·) q fun i ↦ by
        cases i <;> first | exact Or.inr rfl | exact Or.inl (hq0_eq _ (by decide))
    have hblock0 : preorderBlock q0 = ({.v0, .v1, .v2} : Set CycleBlockVert) := by
      ext i; simp only [mem_preorderBlock_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases i <;> simp only [reduceCtorEq, or_self, or_true, true_or, iff_true, iff_false]
      · rfl
      · exact hq0_eq .v1 (by decide)
      · exact hq0_eq .v2 (by decide)
      · exact hq0_ne_q3.symm
    have hblock3 : preorderBlock q3 = ({.v3} : Set CycleBlockVert) := by
      ext i; simp only [mem_preorderBlock_iff, Set.mem_singleton_iff]
      cases i <;> simp only [reduceCtorEq, iff_true, iff_false]
      · exact hq0_ne_q3
      · rw [hq0_eq .v1 (by decide)]; exact hq0_ne_q3
      · rw [hq0_eq .v2 (by decide)]; exact hq0_ne_q3
      · rfl
    have hcard0 : (preorderBlock q0).ncard = 3 := by
      rw [hblock0, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
    have hcard3 : (preorderBlock q3).ncard = 1 := by rw [hblock3, Set.ncard_singleton]
    have hcov03 : q0 ⋖ q3 := by
      rw [← hasseCoverRel_lt_iff_covBy, hasseCoverRel_iff]
      exact ⟨hq0_lt_q3, fun ⟨w, hw1, hw2⟩ ↦ (hq_cases w).elim (fun e ↦ lt_irrefl _ (e ▸ hw1))
        (fun e ↦ lt_irrefl _ (e ▸ hw2))⟩
    have hfilt_blocks : (Finset.univ.filter fun q : Q ↦ 2 ≤ (preorderBlock q).ncard) = {q0} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hq_cases q with rfl | rfl <;> simp [hcard0, hcard3, hq0_ne_q3.symm]
    have hfilt_cov : (Finset.univ.filter fun p : Q × Q ↦ p.1 ⋖ p.2) = {(q0, q3)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      rcases hq_cases a with rfl | rfl <;> rcases hq_cases b with rfl | rfl
      · exact ⟨fun h ↦ (h.ne rfl).elim, fun ⟨_, h⟩ ↦ (hq0_ne_q3 h).elim⟩
      · exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ hcov03⟩
      · exact ⟨fun h ↦ (lt_asymm hq0_lt_q3 h.lt).elim, fun ⟨h, _⟩ ↦ (hq0_ne_q3.symm h).elim⟩
      · exact ⟨fun h ↦ (h.ne rfl).elim, fun ⟨h, _⟩ ↦ (hq0_ne_q3.symm h).elim⟩
    rw [preorderMinEquivalentArcCount_eq, hfilt_blocks, hfilt_cov,
      Finset.sum_singleton, Finset.card_singleton, hcard0]
  exact ⟨CycleBlockVert, instPreorderCycleBlockVert, instFintypeCycleBlockVert,
    cycleBlockDigraph₁, cycleBlockDigraph₂, rfl, hmin4, hH1_reach, hH2_reach, hc1, hc2, hne⟩

end Witnesses

end Order.GreeneBollobasFishburn
