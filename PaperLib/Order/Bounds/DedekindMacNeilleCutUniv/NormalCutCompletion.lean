module

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import PaperLib.Order.Lattice.MacNeilleCompletion
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Heyting.Regular

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.EReal.DedekindCut
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Set
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Operations
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Completion
import Mathlib.Order.Concept
import Mathlib.Order.Directed
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Bounded
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.OrderDual
import Mathlib.Order.Sublattice
import Mathlib.Order.SupClosed
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Ring

/-!
# Dedekind–MacNeille Completions, Join/Meet Density, and Glivenko Boolean Completeness

Formalization of Dedekind–MacNeille cut completions `MacNeilleCut P` via the polarity `(u, ℓ)`
under standard Lean axioms.

## Main declarations

1. **Polarity and `Order.MacNeilleHausdorffScattered.MacNeilleCut`**:
   `subset_lowerBounds_iff_subset_upperBounds`, Galois connections, `Order.dmClosure` lemmas,
   `MacNeilleCut P`, `SetLike`, `PartialOrder`, `CompleteLattice`, `Nontrivial`,
   `MacNeilleCut.closure`, and canonical `OrderIso` bridges (`macNeilleCutOrderIsoDedekindCut`,
   `macNeilleCutOrderIsoNormalCut`, `macNeilleCutOrderIsoAntisymmetrization`).
2. **Principal embedding, density, and bound preservation**:
   `macNeillePreorderHom`, `macNeillePrincipal : P ↪o MacNeilleCut P`,
   `biSup_macNeillePrincipal`, `biInf_macNeillePrincipal`, `macNeillePrincipal_isSupDense`,
   `macNeillePrincipal_isInfDense`, `macNeilleEmbedding_preservesAllExistingSupsInfs`, and
   lattice/bound preservation lemmas.
3. **Banaschewski–Bruns minimality and universal characterization**:
   `macNeilleLowerLift`, `macNeilleUpperLift`, `macNeilleCompletionMinimalRangeOrderIso`,
   `macNeilleCompletionMinimalUniversalOrderIso`,
   `macNeilleCompletion_minimalUniversal_orderIso`, uniqueness witness
   `macNeilleCompletionMinimalUniversalUnique`, and idempotence (`MacNeilleCut L ≃o L`,
   `MacNeilleCut (MacNeilleCut P) ≃o MacNeilleCut P`).
4. **Glivenko Boolean completeness and regularization**:
   `instCompleteBooleanAlgebraMacNeilleCut`, `macNeillePrincipalBooleanHom`,
   `macNeillePrincipalHeytingHom`, `macNeilleCompletion_booleanAlgebra_glivenko_complete`, and
   `glivenko_regular_macNeille_bridge` via `Heyting.Regular`.
5. **Concrete witnesses**:
   `macNeilleCut_int_bounds_nonPrincipal_witness`, `macNeilleCut_rat_orderIso_ereal_witness`,
   `finiteCofiniteNatSubalgebra`, and `finiteCofiniteNat_completion_witness`.

## Formalization notes

None.
-/

public section

namespace Order.MacNeilleHausdorffScattered

open Order Set

/-! ### 1. Polarity `(u, ℓ)` and `MacNeilleCut` -/

section Polarity

variable {P : Type*} [Preorder P]

/-- Polarity Galois equivalence: `S ⊆ lowerBounds T ↔ T ⊆ upperBounds S`. -/
theorem subset_lowerBounds_iff_subset_upperBounds (S T : Set P) :
    S ⊆ lowerBounds T ↔ T ⊆ upperBounds S :=
  ⟨fun h _ ht _ hs ↦ h hs ht, fun h _ hs _ ht ↦ h ht hs⟩

/-- Antitone Galois connection between `upperBounds` and `lowerBounds` on `Set P`. -/
theorem galoisConnection_upperBounds_lowerBounds :
    GaloisConnection (OrderDual.toDual ∘ (upperBounds : Set P → Set P))
      ((lowerBounds : Set P → Set P) ∘ OrderDual.ofDual) :=
  fun S T ↦ (subset_lowerBounds_iff_subset_upperBounds S (OrderDual.ofDual T)).symm

/-- Dual antitone Galois connection between `lowerBounds` and `upperBounds` on `Set P`. -/
theorem galoisConnection_lowerBounds_upperBounds :
    GaloisConnection (OrderDual.toDual ∘ (lowerBounds : Set P → Set P))
      ((upperBounds : Set P → Set P) ∘ OrderDual.ofDual) :=
  fun T S ↦ subset_lowerBounds_iff_subset_upperBounds (OrderDual.ofDual S) T

/-- Triple polarity identity on `upperBounds`: `(S^uℓ)^u = S^u`. -/
private theorem upperBounds_lowerBounds_upperBounds (S : Set P) :
    upperBounds (lowerBounds (upperBounds S)) = upperBounds S :=
  Order.upperBounds_dmClosure S

/-- Triple polarity identity on `lowerBounds`: `(T^ℓu)^ℓ = T^ℓ`. -/
private theorem lowerBounds_upperBounds_lowerBounds (T : Set P) :
    lowerBounds (upperBounds (lowerBounds T)) = lowerBounds T :=
  Set.Subset.antisymm (lowerBounds_mono_set (subset_upperBounds_lowerBounds T))
    (subset_lowerBounds_upperBounds (lowerBounds T))

/-- Membership characterization for `Order.dmClosure P S`. -/
theorem mem_dmClosure_iff_forall_upperBounds {S : Set P} {x : P} :
    x ∈ Order.dmClosure P S ↔ ∀ b ∈ upperBounds S, x ≤ b :=
  Order.mem_dmClosure_iff

/-- Monotonicity of `Order.dmClosure P`. -/
theorem dmClosure_mono_subset {S T : Set P} (h : S ⊆ T) :
    Order.dmClosure P S ⊆ Order.dmClosure P T :=
  Order.dmClosure_mono h

/-- Idempotence of `Order.dmClosure P`. -/
theorem dmClosure_idem (S : Set P) :
    Order.dmClosure P (Order.dmClosure P S) = Order.dmClosure P S :=
  Order.dmClosure_dmClosure S

end Polarity

universe u v

/-- A Dedekind–MacNeille cut of a preordered set `P`: a subset `carrier : Set P` satisfying the
normality fixed-point equation `(carrier^u)^ℓ = carrier`. -/
structure MacNeilleCut (P : Type u) [Preorder P] where
  /-- Underlying lower normal cut subset of `P`. -/
  carrier : Set P
  /-- Normality equation `lowerBounds (upperBounds carrier) = carrier`. -/
  closure_eq : lowerBounds (upperBounds carrier) = carrier

namespace MacNeilleCut

section PreorderStruct

variable {P : Type u} [Preorder P]

/-- `SetLike` instance on `MacNeilleCut P`, identifying each cut with its lower set `A.carrier`. -/
instance instSetLike : SetLike (MacNeilleCut P) P where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr!

/-- Extensionality on `MacNeilleCut P` via membership. -/
@[ext]
theorem ext {A B : MacNeilleCut P} (h : ∀ x : P, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

/-- Unfolding of `A.carrier` as the set coercion `(A : Set P)`. -/
@[simp, grind =]
theorem mem_carrier {A : MacNeilleCut P} {x : P} : x ∈ A.carrier ↔ x ∈ A := Iff.rfl

/-- Set-level equality between `A.carrier` and `(A : Set P)`. -/
theorem carrier_eq_coe (A : MacNeilleCut P) : A.carrier = (A : Set P) := rfl

/-- The upper set `A.upper` of a cut `A`, defined as `upperBounds A.carrier`. -/
@[expose]
def upper (A : MacNeilleCut P) : Set P := upperBounds A.carrier

/-- Unapplied definitional formula for `MacNeilleCut.upper`. -/
theorem upper_def : (upper : MacNeilleCut P → Set P) = fun A ↦ upperBounds A.carrier := rfl

/-- Evaluation of `MacNeilleCut.upper`. -/
@[grind =]
theorem upper_apply (A : MacNeilleCut P) : A.upper = upperBounds A.carrier := rfl

/-- Membership characterization for `A.upper`: `b ∈ A.upper ↔ ∀ a ∈ A, a ≤ b`. -/
@[simp, grind =]
theorem mem_upper_iff {A : MacNeilleCut P} {b : P} : b ∈ A.upper ↔ ∀ a ∈ A, a ≤ b := Iff.rfl

/-- The lower bounds of `A.upper` recover `A.carrier`. -/
@[simp, grind =]
theorem lowerBounds_upper (A : MacNeilleCut P) : lowerBounds A.upper = A.carrier := A.closure_eq

/-- Membership in `A` equals being bounded above by all elements of `A.upper`. -/
theorem mem_iff_forall_mem_upper {A : MacNeilleCut P} {a : P} :
    a ∈ A ↔ ∀ b ∈ A.upper, a ≤ b := by
  rw [← mem_carrier, ← A.lowerBounds_upper, mem_lowerBounds]

/-- The lower set `A.carrier` of a Dedekind–MacNeille cut is downward closed. -/
theorem isLowerSet (A : MacNeilleCut P) : IsLowerSet A.carrier := by
  rw [← A.closure_eq]
  exact fun _ _ hxy hy _ hb ↦ hxy.trans (hy hb)

/-- The upper set `A.upper` of a Dedekind–MacNeille cut is upward closed. -/
theorem isUpperSet_upper (A : MacNeilleCut P) : IsUpperSet A.upper :=
  fun _ _ hxy hx _ ha ↦ (hx ha).trans hxy

/-- Membership monotonicity downwards in `A`. -/
theorem mem_of_le {A : MacNeilleCut P} {x y : P} (hxy : x ≤ y) (hy : y ∈ A) : x ∈ A :=
  A.isLowerSet hxy hy

/-- Membership monotonicity upwards in `A.upper`. -/
theorem mem_upper_of_le {A : MacNeilleCut P} {x y : P} (hxy : x ≤ y) (hx : x ∈ A.upper) :
    y ∈ A.upper :=
  A.isUpperSet_upper hxy hx

/-- The Dedekind–MacNeille closure of a subset `S : Set P` as a `MacNeilleCut P`. -/
@[expose]
def closure (S : Set P) : MacNeilleCut P where
  carrier := lowerBounds (upperBounds S)
  closure_eq := Order.dmClosure_dmClosure S

/-- Unfolding of `MacNeilleCut.closure S` carrier. -/
@[simp, grind =]
theorem closure_carrier (S : Set P) :
    (closure S).carrier = lowerBounds (upperBounds S) := rfl

/-- Upper set of `MacNeilleCut.closure S` equals `upperBounds S`. -/
@[simp, grind =]
theorem closure_upper (S : Set P) : (closure S).upper = upperBounds S :=
  Order.upperBounds_dmClosure S

/-- Extensiveness of `MacNeilleCut.closure`: `S ⊆ (closure S).carrier`. -/
theorem subset_closure (S : Set P) : S ⊆ (closure S).carrier :=
  subset_lowerBounds_upperBounds S

/-- Applying `closure` to `A.carrier` returns `A`. -/
@[simp, grind =]
theorem closure_self (A : MacNeilleCut P) : closure A.carrier = A :=
  ext fun x ↦ by change x ∈ lowerBounds (upperBounds A.carrier) ↔ x ∈ A.carrier; rw [A.closure_eq]

/-- Partial order on `MacNeilleCut P` induced by inclusion of carriers. -/
instance instPartialOrder : PartialOrder (MacNeilleCut P) := .ofSetLike (MacNeilleCut P)

/-- Ordering characterization by carrier inclusion. -/
theorem le_iff_carrier_subset {A B : MacNeilleCut P} : A ≤ B ↔ A.carrier ⊆ B.carrier := Iff.rfl

/-- Strict ordering characterization by strict carrier inclusion. -/
theorem lt_iff_carrier_ssubset {A B : MacNeilleCut P} : A < B ↔ A.carrier ⊂ B.carrier :=
  SetLike.coe_ssubset_coe.symm

/-- Ordering characterization by reverse inclusion of upper sets. -/
theorem le_iff_upper_subset {A B : MacNeilleCut P} : A ≤ B ↔ B.upper ⊆ A.upper := by
  refine ⟨fun h ↦ upperBounds_mono_set h, fun h ↦ ?_⟩
  rw [le_iff_carrier_subset, ← A.closure_eq, ← B.closure_eq]
  exact lowerBounds_mono_set h

/-- Galois adjunction characterization: `closure S ≤ A ↔ S ⊆ A.carrier`. -/
@[simp, grind =]
theorem closure_le_iff {S : Set P} {A : MacNeilleCut P} : closure S ≤ A ↔ S ⊆ A.carrier := by
  refine ⟨fun h ↦ (subset_closure S).trans h, fun h ↦ ?_⟩
  rw [le_iff_carrier_subset, closure_carrier, ← A.closure_eq]
  exact lowerBounds_mono_set (upperBounds_mono_set h)

/-- Monotonicity of `MacNeilleCut.closure`. -/
theorem closure_mono {S T : Set P} (h : S ⊆ T) : closure S ≤ closure T :=
  closure_le_iff.mpr (h.trans (subset_closure T))

/-- Complete lattice structure on `MacNeilleCut P`. -/
instance instCompleteLattice : CompleteLattice (MacNeilleCut P) where
  __ := instPartialOrder
  sup A B := closure (A.carrier ∪ B.carrier)
  le_sup_left _ _ := Set.subset_union_left.trans (subset_closure _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_closure _)
  sup_le _ _ _ h₁ h₂ := closure_le_iff.mpr (Set.union_subset h₁ h₂)
  inf A B :=
    ⟨A.carrier ∩ B.carrier, Set.Subset.antisymm
      (fun _ hx ↦
        ⟨A.closure_eq ▸ lowerBounds_mono_set (upperBounds_mono_set Set.inter_subset_left) hx,
         B.closure_eq ▸ lowerBounds_mono_set (upperBounds_mono_set Set.inter_subset_right) hx⟩)
      (subset_lowerBounds_upperBounds _)⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  top := ⟨Set.univ, Order.dmClosure_univ⟩
  le_top _ := Set.subset_univ _
  bot := ⟨lowerBounds Set.univ, by exact lowerBounds_upperBounds_lowerBounds _⟩
  bot_le A _ hx := by
    change _ ∈ A.carrier
    rw [← A.closure_eq]
    exact fun b _ ↦ hx (Set.mem_univ b)
  sSup 𝒜 := closure (⋃ A ∈ 𝒜, A.carrier)
  isLUB_sSup _ :=
    ⟨fun _ hA ↦ (Set.subset_biUnion_of_mem hA).trans (subset_closure _),
     fun _ hB ↦ closure_le_iff.mpr (Set.iUnion₂_subset fun _ hA ↦ hB hA)⟩
  sInf 𝒜 :=
    ⟨⋂ A ∈ 𝒜, A.carrier, Set.Subset.antisymm
      (fun _ hx ↦ Set.mem_iInter₂.mpr fun A hA ↦
        A.closure_eq ▸
          lowerBounds_mono_set (upperBounds_mono_set (Set.biInter_subset_of_mem hA)) hx)
      (subset_lowerBounds_upperBounds _)⟩
  isGLB_sInf _ := ⟨fun _ hA ↦ Set.biInter_subset_of_mem hA, fun _ hB ↦ Set.subset_iInter₂ hB⟩

/-- Carrier of `sInf 𝒜` is the intersection of carriers. -/
@[simp, grind =]
theorem carrier_sInf (𝒜 : Set (MacNeilleCut P)) :
    (sInf 𝒜).carrier = ⋂ A ∈ 𝒜, A.carrier := rfl

/-- Carrier of `sSup 𝒜` is the double-polar closure of the union of carriers. -/
@[simp, grind =]
theorem carrier_sSup (𝒜 : Set (MacNeilleCut P)) :
    (sSup 𝒜).carrier = lowerBounds (upperBounds (⋃ A ∈ 𝒜, A.carrier)) := rfl

/-- Carrier of `A ⊓ B` is `A.carrier ∩ B.carrier`. -/
@[simp, grind =]
theorem carrier_inf (A B : MacNeilleCut P) : (A ⊓ B).carrier = A.carrier ∩ B.carrier := rfl

/-- Carrier of `A ⊔ B` is `lowerBounds (upperBounds (A.carrier ∪ B.carrier))`. -/
@[simp, grind =]
theorem carrier_sup (A B : MacNeilleCut P) :
    (A ⊔ B).carrier = lowerBounds (upperBounds (A.carrier ∪ B.carrier)) := rfl

/-- Carrier of `⊤` is `Set.univ`. -/
@[simp, grind =]
theorem carrier_top : (⊤ : MacNeilleCut P).carrier = Set.univ := rfl

/-- Carrier of `⊥` is `lowerBounds Set.univ`. -/
@[simp, grind =]
theorem carrier_bot : (⊥ : MacNeilleCut P).carrier = lowerBounds Set.univ := rfl

/-- Upper set of `sSup 𝒜` is the intersection of upper sets. -/
@[simp, grind =]
theorem upper_sSup (𝒜 : Set (MacNeilleCut P)) : (sSup 𝒜).upper = ⋂ A ∈ 𝒜, A.upper := by
  ext b
  simp only [upper_apply, carrier_sSup, upperBounds_lowerBounds_upperBounds, Set.mem_iInter]
  exact ⟨fun hb A hA _ ha ↦ hb (Set.mem_biUnion hA ha),
    fun hb _ hx ↦ let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp hx; hb A hA hxA⟩

/-- Upper set of `A ⊔ B` is `A.upper ∩ B.upper`. -/
@[simp, grind =]
theorem upper_sup (A B : MacNeilleCut P) : (A ⊔ B).upper = A.upper ∩ B.upper :=
  (closure_upper _).trans upperBounds_union

/-- Upper set of `⊥` is `Set.univ`. -/
@[simp, grind =]
theorem upper_bot : (⊥ : MacNeilleCut P).upper = Set.univ := by
  ext b; simp only [upper_apply, carrier_bot, Set.mem_univ, iff_true]
  exact fun _ ha ↦ ha (Set.mem_univ b)

/-- Carrier of `⨅ i, f i` is the indexed intersection of carriers. -/
@[simp, grind =]
theorem carrier_iInf {ι : Sort*} (f : ι → MacNeilleCut P) :
    (⨅ i, f i).carrier = ⋂ i, (f i).carrier := by
  change (sInf (Set.range f)).carrier = _; rw [carrier_sInf]; ext; simp

/-- Carrier of `⨆ i, f i` is the double-polar closure of the indexed union. -/
@[simp, grind =]
theorem carrier_iSup {ι : Sort*} (f : ι → MacNeilleCut P) :
    (⨆ i, f i).carrier = lowerBounds (upperBounds (⋃ i, (f i).carrier)) := by
  change (sSup (Set.range f)).carrier = _; rw [carrier_sSup]; congr 2; ext; simp

/-- Membership in `sInf 𝒜`. -/
theorem mem_sInf_iff {𝒜 : Set (MacNeilleCut P)} {x : P} : x ∈ sInf 𝒜 ↔ ∀ A ∈ 𝒜, x ∈ A := by
  simp only [← mem_carrier, carrier_sInf, Set.mem_iInter]

/-- Membership in `⨅ i, f i`. -/
theorem mem_iInf_iff {ι : Sort*} {f : ι → MacNeilleCut P} {x : P} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  simp only [← mem_carrier, carrier_iInf, Set.mem_iInter]

/-- Membership in `A ⊓ B`. -/
theorem mem_inf_iff {A B : MacNeilleCut P} {x : P} : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

/-- Membership in `⊤`. -/
@[simp]
theorem mem_top (x : P) : x ∈ (⊤ : MacNeilleCut P) := trivial

/-- Membership in `⊥`. -/
@[simp]
theorem mem_bot_iff {x : P} : x ∈ (⊥ : MacNeilleCut P) ↔ ∀ y : P, x ≤ y := by
  simp only [← mem_carrier, carrier_bot, mem_lowerBounds, Set.mem_univ, forall_true_left]

end PreorderStruct

section CanonicalBridges

/-- Canonical order isomorphism `MacNeilleCut P ≃o DedekindCut P` for any preorder `P`. -/
@[expose]
def macNeilleCutOrderIsoDedekindCut (P : Type u) [Preorder P] :
    MacNeilleCut P ≃o DedekindCut P where
  toFun A :=
    { extent := A.carrier, intent := A.upper, upperPolar_extent := rfl,
      lowerPolar_intent := A.closure_eq }
  invFun C := ⟨C.left, by rw [C.upperBounds_left, C.lowerBounds_right]⟩
  left_inv _ := MacNeilleCut.ext fun _ ↦ Iff.rfl
  right_inv _ := DedekindCut.ext rfl
  map_rel_iff' := DedekindCut.left_subset_left_iff

/-- Left set of `macNeilleCutOrderIsoDedekindCut P A` is `A.carrier`. -/
@[simp, grind =]
theorem left_macNeilleCutOrderIsoDedekindCut {P : Type u} [Preorder P] (A : MacNeilleCut P) :
    (macNeilleCutOrderIsoDedekindCut P A).left = A.carrier := rfl

/-- Right set of `macNeilleCutOrderIsoDedekindCut P A` is `A.upper`. -/
@[simp, grind =]
theorem right_macNeilleCutOrderIsoDedekindCut {P : Type u} [Preorder P] (A : MacNeilleCut P) :
    (macNeilleCutOrderIsoDedekindCut P A).right = A.upper := rfl

/-- Carrier of `(macNeilleCutOrderIsoDedekindCut P).symm C` is `C.left`. -/
@[simp, grind =]
theorem carrier_macNeilleCutOrderIsoDedekindCut_symm {P : Type u} [Preorder P]
    (C : DedekindCut P) :
    ((macNeilleCutOrderIsoDedekindCut P).symm C).carrier = C.left := rfl

/-- Canonical order isomorphism `MacNeilleCut P ≃o {S : Set P // Order.IsNormalCut S}` for any
partial order `P`. -/
@[expose]
def macNeilleCutOrderIsoNormalCut (P : Type u) [PartialOrder P] :
    MacNeilleCut P ≃o {S : Set P // Order.IsNormalCut S} where
  toFun A := ⟨A.carrier, A.closure_eq⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv _ := MacNeilleCut.ext fun _ ↦ Iff.rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Coercing `macNeilleCutOrderIsoNormalCut P A` to `Set P` gives `A.carrier`. -/
@[simp, grind =]
theorem coe_macNeilleCutOrderIsoNormalCut {P : Type u} [PartialOrder P] (A : MacNeilleCut P) :
    (macNeilleCutOrderIsoNormalCut P A : Set P) = A.carrier := rfl

/-- Carrier of `(macNeilleCutOrderIsoNormalCut P).symm S` is `(S : Set P)`. -/
@[simp, grind =]
theorem carrier_macNeilleCutOrderIsoNormalCut_symm {P : Type u} [PartialOrder P]
    (S : {S : Set P // Order.IsNormalCut S}) :
    ((macNeilleCutOrderIsoNormalCut P).symm S).carrier = (S : Set P) := rfl

/-- Canonical order isomorphism identifying `MacNeilleCut P` for any preorder `P` with
`MacNeilleCut (Antisymmetrization P (· ≤ ·))` of its poset reflection. -/
@[expose]
def macNeilleCutOrderIsoAntisymmetrization (P : Type u) [Preorder P] :
    MacNeilleCut P ≃o MacNeilleCut (Antisymmetrization P (· ≤ ·)) where
  toFun A :=
    ⟨toAntisymmetrization (α := P) (· ≤ ·) '' A.carrier, by
      ext q
      induction q using Antisymmetrization.induction_on with
      | h a =>
        refine ⟨fun hq ↦ ?_, fun h ↦ subset_lowerBounds_upperBounds _ h⟩
        have ha : a ∈ lowerBounds (upperBounds A.carrier) := fun b hb ↦
          toAntisymmetrization_le_toAntisymmetrization_iff.mp <| hq (by
            rintro _ ⟨x, hx, rfl⟩
            exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr (hb hx))
        rw [A.closure_eq] at ha
        exact ⟨a, ha, rfl⟩⟩
  invFun B :=
    ⟨toAntisymmetrization (α := P) (· ≤ ·) ⁻¹' B.carrier, by
      ext a
      refine ⟨fun ha ↦ ?_, fun ha ↦ subset_lowerBounds_upperBounds _ ha⟩
      change toAntisymmetrization (α := P) (· ≤ ·) a ∈ B.carrier
      rw [← B.closure_eq]
      intro q hq
      induction q using Antisymmetrization.induction_on with
      | h b =>
        exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr <| ha fun x hx ↦
          toAntisymmetrization_le_toAntisymmetrization_iff.mp (hq hx)⟩
  left_inv A := MacNeilleCut.ext fun x ↦
    ⟨fun ⟨y, hy, hxy⟩ ↦ A.isLowerSet
      (toAntisymmetrization_le_toAntisymmetrization_iff.mp hxy.symm.le) hy,
     fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv B := MacNeilleCut.ext fun q ↦ by
    induction q using Antisymmetrization.induction_on with
    | h x => exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  map_rel_iff' {A₁ A₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ Set.image_mono h⟩
    rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hxy⟩
    exact A₂.isLowerSet (toAntisymmetrization_le_toAntisymmetrization_iff.mp hxy.symm.le) hy

/-- Carrier of `macNeilleCutOrderIsoAntisymmetrization P A`. -/
@[simp, grind =]
theorem carrier_macNeilleCutOrderIsoAntisymmetrization {P : Type u} [Preorder P]
    (A : MacNeilleCut P) :
    (macNeilleCutOrderIsoAntisymmetrization P A).carrier =
      toAntisymmetrization (α := P) (· ≤ ·) '' A.carrier := rfl

/-- Carrier of `(macNeilleCutOrderIsoAntisymmetrization P).symm B`. -/
@[simp, grind =]
theorem carrier_macNeilleCutOrderIsoAntisymmetrization_symm {P : Type u} [Preorder P]
    (B : MacNeilleCut (Antisymmetrization P (· ≤ ·))) :
    ((macNeilleCutOrderIsoAntisymmetrization P).symm B).carrier =
      toAntisymmetrization (α := P) (· ≤ ·) ⁻¹' B.carrier := rfl

end CanonicalBridges

end MacNeilleCut

/-! ### 2. Principal Embedding, Join/Meet Density, and Preservation of Bounds -/

section PrincipalEmbedding

/-- For any preorder `P`, the canonical monotone principal map `P →o MacNeilleCut P` sending `y` to
the principal ideal `Set.Iic y`. -/
@[expose]
def macNeillePreorderHom (P : Type u) [Preorder P] : P →o MacNeilleCut P where
  toFun y := ⟨Set.Iic y, Set.Subset.antisymm (fun _ hx ↦ hx fun _ hz ↦ hz)
    (subset_lowerBounds_upperBounds _)⟩
  monotone' _ _ h := Set.Iic_subset_Iic.mpr h

/-- Carrier of `macNeillePreorderHom P y` is `Set.Iic y`. -/
@[simp, grind =]
theorem carrier_macNeillePreorderHom {P : Type u} [Preorder P] (y : P) :
    (macNeillePreorderHom P y).carrier = Set.Iic y := rfl

/-- Upper set of `macNeillePreorderHom P y` is `Set.Ici y`. -/
@[simp, grind =]
theorem upper_macNeillePreorderHom {P : Type u} [Preorder P] (y : P) :
    (macNeillePreorderHom P y).upper = Set.Ici y := by
  rw [MacNeilleCut.upper_apply, carrier_macNeillePreorderHom]
  exact Set.Subset.antisymm (fun _ hb ↦ hb Set.self_mem_Iic) (fun _ hb _ hz ↦ hz.trans hb)

/-- Principal cut `macNeillePreorderHom P y ≤ A` iff `y ∈ A`. -/
@[simp, grind =]
theorem macNeillePreorderHom_le_iff {P : Type u} [Preorder P] {y : P} {A : MacNeilleCut P} :
    macNeillePreorderHom P y ≤ A ↔ y ∈ A :=
  ⟨fun h ↦ h Set.self_mem_Iic, fun hy _ hz ↦ A.isLowerSet hz hy⟩

/-- Cut `A ≤ macNeillePreorderHom P y` iff `y ∈ A.upper`. -/
@[simp, grind =]
theorem le_macNeillePreorderHom_iff {P : Type u} [Preorder P] {A : MacNeilleCut P} {y : P} :
    A ≤ macNeillePreorderHom P y ↔ y ∈ A.upper := Iff.rfl

variable (P : Type u) [PartialOrder P]

/-- For a partial order `P`, the canonical principal ideal order embedding `P ↪o MacNeilleCut P`
sending `y` to `↓y = Set.Iic y`. -/
@[expose]
def macNeillePrincipal : P ↪o MacNeilleCut P where
  toFun y := macNeillePreorderHom P y
  inj' x y h := by
    have hsub : Set.Iic x = Set.Iic y := congrArg MacNeilleCut.carrier h
    have hx : x ∈ Set.Iic y := hsub ▸ Set.self_mem_Iic
    have hy : y ∈ Set.Iic x := hsub.symm ▸ Set.self_mem_Iic
    exact le_antisymm hx hy
  map_rel_iff' := Set.Iic_subset_Iic

variable {P}

/-- Unapplied relation between `macNeillePrincipal P` and `macNeillePreorderHom P`. -/
theorem macNeillePrincipal_toOrderHom :
    (macNeillePrincipal P).toOrderHom = macNeillePreorderHom P := rfl

/-- Carrier of `macNeillePrincipal P y` is `Set.Iic y`. -/
@[simp, grind =]
theorem carrier_macNeillePrincipal (y : P) : (macNeillePrincipal P y).carrier = Set.Iic y := rfl

/-- Upper set of `macNeillePrincipal P y` is `Set.Ici y`. -/
@[simp, grind =]
theorem upper_macNeillePrincipal (y : P) : (macNeillePrincipal P y).upper = Set.Ici y :=
  upper_macNeillePreorderHom y

/-- `macNeillePrincipal P y ≤ A ↔ y ∈ A`. -/
@[simp, grind =]
theorem macNeillePrincipal_le_iff {y : P} {A : MacNeilleCut P} :
    macNeillePrincipal P y ≤ A ↔ y ∈ A := macNeillePreorderHom_le_iff

/-- `A ≤ macNeillePrincipal P y ↔ y ∈ A.upper`. -/
@[simp, grind =]
theorem le_macNeillePrincipal_iff {A : MacNeilleCut P} {y : P} :
    A ≤ macNeillePrincipal P y ↔ y ∈ A.upper := Iff.rfl

/-- `macNeillePrincipal P x ≤ macNeillePrincipal P y ↔ x ≤ y`. -/
theorem macNeillePrincipal_le_macNeillePrincipal_iff {x y : P} :
    macNeillePrincipal P x ≤ macNeillePrincipal P y ↔ x ≤ y :=
  (macNeillePrincipal P).le_iff_le

/-- `MacNeilleCut P` is nontrivial whenever `P` is nontrivial. -/
instance MacNeilleCut.instNontrivial [Nontrivial P] : Nontrivial (MacNeilleCut P) :=
  (macNeillePrincipal P).injective.nontrivial

/-- Compatibility of `macNeillePrincipal` with `DedekindCut.principal`. -/
@[simp, grind =]
theorem macNeilleCutOrderIsoDedekindCut_principal (x : P) :
    MacNeilleCut.macNeilleCutOrderIsoDedekindCut P (macNeillePrincipal P x) =
      DedekindCut.principal x :=
  DedekindCut.ext (DedekindCut.left_principal x).symm

/-- Join-density formula: every cut `A` is the supremum of principal ideals `{↓a | a ∈ A}`. -/
theorem biSup_macNeillePrincipal (A : MacNeilleCut P) :
    (⨆ a ∈ A, macNeillePrincipal P a) = A :=
  le_antisymm (iSup₂_le fun _ ha ↦ macNeillePrincipal_le_iff.mpr ha) fun a ha ↦
    macNeillePrincipal_le_iff.mp (le_iSup₂_of_le a ha le_rfl)

/-- Meet-density formula: every cut `A` is the infimum of principal ideals `{↓b | b ∈ A.upper}`. -/
theorem biInf_macNeillePrincipal (A : MacNeilleCut P) :
    (⨅ b ∈ A.upper, macNeillePrincipal P b) = A := by
  refine le_antisymm ?_ (le_iInf₂ fun _ hb ↦ le_macNeillePrincipal_iff.mpr hb)
  rw [MacNeilleCut.le_iff_upper_subset]
  exact fun b hb ↦ le_macNeillePrincipal_iff.mp (iInf₂_le_of_le b hb le_rfl)

variable (P) in
/-- `Set.range (macNeillePrincipal P)` is join-dense (`IsSupDense`) in `MacNeilleCut P`. -/
theorem macNeillePrincipal_isSupDense : IsSupDense (Set.range (macNeillePrincipal P)) := by
  rw [isSupDense_iff]
  intro A
  refine ⟨macNeillePrincipal P '' A.carrier, Set.image_subset_range _ _, ?_⟩
  rw [sSup_image]; exact (biSup_macNeillePrincipal A).symm

variable (P) in
/-- `Set.range (macNeillePrincipal P)` is meet-dense (`IsInfDense`) in `MacNeilleCut P`. -/
theorem macNeillePrincipal_isInfDense : IsInfDense (Set.range (macNeillePrincipal P)) := by
  rw [isInfDense_iff]
  intro A
  refine ⟨macNeillePrincipal P '' A.upper, Set.image_subset_range _ _, ?_⟩
  rw [sInf_image]; exact (biInf_macNeillePrincipal A).symm

/-- `macNeillePrincipal P` preserves and reflects all existing least upper bounds (`IsLUB`). -/
theorem macNeillePrincipal_isLUB_iff {S : Set P} {x : P} :
    IsLUB S x ↔ IsLUB (macNeillePrincipal P '' S) (macNeillePrincipal P x) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact macNeillePrincipal_le_macNeillePrincipal_iff.mpr (h.1 hs)
    · intro A hA
      rw [macNeillePrincipal_le_iff, ← MacNeilleCut.mem_carrier, ← A.lowerBounds_upper]
      exact fun b hb ↦ h.2 fun s hs ↦
        hb (macNeillePrincipal_le_iff.mp (hA (Set.mem_image_of_mem _ hs)))
  · intro h
    refine ⟨fun s hs ↦ macNeillePrincipal_le_macNeillePrincipal_iff.mp
        (h.1 (Set.mem_image_of_mem _ hs)), fun y hy ↦ ?_⟩
    refine macNeillePrincipal_le_macNeillePrincipal_iff.mp (h.2 ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact macNeillePrincipal_le_macNeillePrincipal_iff.mpr (hy hs)

/-- `macNeillePrincipal P` preserves and reflects all existing greatest lower bounds (`IsGLB`). -/
theorem macNeillePrincipal_isGLB_iff {S : Set P} {x : P} :
    IsGLB S x ↔ IsGLB (macNeillePrincipal P '' S) (macNeillePrincipal P x) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact macNeillePrincipal_le_macNeillePrincipal_iff.mpr (h.1 hs)
    · intro A hA
      rw [le_macNeillePrincipal_iff]
      exact fun a ha ↦ h.2 fun s hs ↦
        (le_macNeillePrincipal_iff.mp (hA (Set.mem_image_of_mem _ hs))) ha
  · intro h
    refine ⟨fun s hs ↦ macNeillePrincipal_le_macNeillePrincipal_iff.mp
        (h.1 (Set.mem_image_of_mem _ hs)), fun y hy ↦ ?_⟩
    refine macNeillePrincipal_le_macNeillePrincipal_iff.mp (h.2 ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact macNeillePrincipal_le_macNeillePrincipal_iff.mpr (hy hs)

/-- **Preservation of all existing suprema and infima**: for every subset `S : Set P` and `x : P`,
`macNeillePrincipal P` preserves and reflects both `IsLUB S x` and `IsGLB S x`. -/
theorem macNeilleEmbedding_preservesAllExistingSupsInfs (S : Set P) (x : P) :
    (IsLUB S x ↔ IsLUB (macNeillePrincipal P '' S) (macNeillePrincipal P x)) ∧
      (IsGLB S x ↔ IsGLB (macNeillePrincipal P '' S) (macNeillePrincipal P x)) :=
  ⟨macNeillePrincipal_isLUB_iff, macNeillePrincipal_isGLB_iff⟩

/-- If `x` is the least upper bound of `S` in `P`, then `sSup (macNeillePrincipal P '' S)`
equals `macNeillePrincipal P x`. -/
theorem macNeillePrincipal_sSup_eq_of_isLUB {S : Set P} {x : P} (h : IsLUB S x) :
    sSup (macNeillePrincipal P '' S) = macNeillePrincipal P x :=
  (macNeillePrincipal_isLUB_iff.mp h).sSup_eq

/-- If `x` is the greatest lower bound of `S` in `P`, then `sInf (macNeillePrincipal P '' S)`
equals `macNeillePrincipal P x`. -/
theorem macNeillePrincipal_sInf_eq_of_isGLB {S : Set P} {x : P} (h : IsGLB S x) :
    sInf (macNeillePrincipal P '' S) = macNeillePrincipal P x :=
  (macNeillePrincipal_isGLB_iff.mp h).sInf_eq

/-- In a join-semilattice `L`, `macNeillePrincipal L` preserves binary joins. -/
@[simp, grind =]
theorem macNeillePrincipal_map_sup {L : Type u} [SemilatticeSup L] (x y : L) :
    macNeillePrincipal L (x ⊔ y) = macNeillePrincipal L x ⊔ macNeillePrincipal L y := by
  have h := macNeillePrincipal_sSup_eq_of_isLUB (isLUB_pair (a := x) (b := y))
  rw [Set.image_pair, sSup_pair] at h; exact h.symm

/-- In a meet-semilattice `L`, `macNeillePrincipal L` preserves binary meets. -/
@[simp, grind =]
theorem macNeillePrincipal_map_inf {L : Type u} [SemilatticeInf L] (x y : L) :
    macNeillePrincipal L (x ⊓ y) = macNeillePrincipal L x ⊓ macNeillePrincipal L y :=
  MacNeilleCut.ext fun _ ↦ le_inf_iff

/-- In a partial order with top, `macNeillePrincipal` preserves `⊤`. -/
@[simp, grind =]
theorem macNeillePrincipal_map_top [OrderTop P] : macNeillePrincipal P (⊤ : P) = ⊤ :=
  MacNeilleCut.ext fun x ↦ by change x ∈ Set.Iic (⊤ : P) ↔ x ∈ (⊤ : MacNeilleCut P); simp

/-- In a partial order with bottom, `macNeillePrincipal` preserves `⊥`. -/
@[simp, grind =]
theorem macNeillePrincipal_map_bot [OrderBot P] : macNeillePrincipal P (⊥ : P) = ⊥ :=
  MacNeilleCut.ext fun x ↦ by
    change x ∈ Set.Iic (⊥ : P) ↔ x ∈ (⊥ : MacNeilleCut P)
    simp only [Set.mem_Iic, MacNeilleCut.mem_bot_iff]
    exact ⟨fun hx y ↦ hx.trans bot_le, fun hx ↦ hx ⊥⟩

end PrincipalEmbedding

/-! ### 3. Banaschewski–Bruns Minimality and Uniqueness Universal Property -/

section BanaschewskiUniversal

variable {P : Type u} [PartialOrder P] {C : Type v} [CompleteLattice C]

/-- Lower Banaschewski–Bruns lift of an order embedding `f : P ↪o C`, mapping a cut `A` to
`sSup (f '' A.carrier)`. -/
@[expose]
def macNeilleLowerLift (f : P ↪o C) : MacNeilleCut P ↪o C :=
  OrderEmbedding.ofMapLEIff (fun A ↦ sSup (f '' A.carrier)) <| fun A B ↦ by
    refine ⟨fun h a ha ↦ ?_, fun h ↦ sSup_le_sSup (Set.image_mono h)⟩
    rw [← MacNeilleCut.mem_carrier, ← B.lowerBounds_upper]
    intro b hb; rw [← f.le_iff_le]
    refine (le_sSup (Set.mem_image_of_mem _ ha)).trans (h.trans (sSup_le ?_))
    rintro _ ⟨x, hx, rfl⟩; exact f.monotone (hb hx)

/-- Evaluation formula for `macNeilleLowerLift`. -/
@[simp, grind =]
theorem macNeilleLowerLift_apply (f : P ↪o C) (A : MacNeilleCut P) :
    macNeilleLowerLift f A = sSup (f '' A.carrier) := rfl

/-- `macNeilleLowerLift f` fixes `P` along `f`: `macNeilleLowerLift f (↓x) = f x`. -/
@[grind =]
theorem macNeilleLowerLift_principal (f : P ↪o C) (x : P) :
    macNeilleLowerLift f (macNeillePrincipal P x) = f x := by
  rw [macNeilleLowerLift_apply]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨x, Set.self_mem_Iic, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩; exact f.monotone hy

/-- Upper Banaschewski–Bruns lift of an order embedding `f : P ↪o C`, mapping a cut `A` to
`sInf (f '' A.upper)`. -/
@[expose]
def macNeilleUpperLift (f : P ↪o C) : MacNeilleCut P ↪o C :=
  OrderEmbedding.ofMapLEIff (fun A ↦ sInf (f '' A.upper)) <| fun A B ↦ by
    refine ⟨fun h ↦ ?_,
      fun h ↦ sInf_le_sInf (Set.image_mono (MacNeilleCut.le_iff_upper_subset.mp h))⟩
    rw [MacNeilleCut.le_iff_upper_subset]
    intro b hb; rw [MacNeilleCut.mem_upper_iff]; intro a ha; rw [← f.le_iff_le]
    refine le_trans (le_sInf ?_) (h.trans (sInf_le (Set.mem_image_of_mem _ hb)))
    rintro _ ⟨y, hy, rfl⟩; exact f.monotone (hy ha)

/-- Evaluation formula for `macNeilleUpperLift`. -/
@[simp, grind =]
theorem macNeilleUpperLift_apply (f : P ↪o C) (A : MacNeilleCut P) :
    macNeilleUpperLift f A = sInf (f '' A.upper) := rfl

/-- `macNeilleUpperLift f` fixes `P` along `f`: `macNeilleUpperLift f (↓x) = f x`. -/
@[grind =]
theorem macNeilleUpperLift_principal (f : P ↪o C) (x : P) :
    macNeilleUpperLift f (macNeillePrincipal P x) = f x := by
  rw [macNeilleUpperLift_apply]
  refine le_antisymm (sInf_le ⟨x, fun _ hy ↦ hy, rfl⟩) (le_sInf ?_)
  rintro _ ⟨y, hy, rfl⟩; exact f.monotone (hy Set.self_mem_Iic)

/-- Always `macNeilleLowerLift f A ≤ macNeilleUpperLift f A`. -/
theorem macNeilleLowerLift_le_macNeilleUpperLift (f : P ↪o C) (A : MacNeilleCut P) :
    macNeilleLowerLift f A ≤ macNeilleUpperLift f A := by
  rw [macNeilleLowerLift_apply, macNeilleUpperLift_apply]
  refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
  refine le_sInf ?_; rintro _ ⟨b, hb, rfl⟩
  exact f.monotone (hb ha)

/-- Composition of `macNeillePrincipal P` with `macNeilleLowerLift f` recovers `f`. -/
theorem macNeillePrincipal_trans_macNeilleLowerLift (f : P ↪o C) :
    (macNeillePrincipal P).trans (macNeilleLowerLift f) = f := by
  ext x; exact macNeilleLowerLift_principal f x

/-- Composition of `macNeillePrincipal P` with `macNeilleUpperLift f` recovers `f`. -/
theorem macNeillePrincipal_trans_macNeilleUpperLift (f : P ↪o C) :
    (macNeillePrincipal P).trans (macNeilleUpperLift f) = f := by
  ext x; exact macNeilleUpperLift_principal f x

/-- **Banaschewski minimality (canonical range isomorphism)**: for any order embedding `f : P ↪o C`
into a complete lattice `C`, `MacNeilleCut P` is order-isomorphic to `Set.range
(macNeilleLowerLift f) ⊆ C` via an isomorphism fixing `P` along `f`. -/
noncomputable def macNeilleCompletionMinimalRangeOrderIso (f : P ↪o C) :
    MacNeilleCut P ≃o Set.range (macNeilleLowerLift f) :=
  OrderIso.ofBijective (fun A ↦ ⟨macNeilleLowerLift f A, ⟨A, rfl⟩⟩)
    ⟨fun _ _ h ↦ (macNeilleLowerLift f).injective (congrArg Subtype.val h),
     fun ⟨_, A, hA⟩ ↦ ⟨A, Subtype.ext hA⟩⟩
    (fun _ _ ↦ (macNeilleLowerLift f).le_iff_le)

/-- `macNeilleCompletionMinimalRangeOrderIso f` sends `macNeillePrincipal P x` to
`⟨f x, ...⟩`. -/
@[simp, grind =]
theorem macNeilleCompletionMinimalRangeOrderIso_principal (f : P ↪o C) (x : P) :
    (macNeilleCompletionMinimalRangeOrderIso f (macNeillePrincipal P x) : C) = f x :=
  macNeilleLowerLift_principal f x

/-- When `f : P ↪o C` is meet-dense, the lower and upper Banaschewski–Bruns lifts coincide. -/
theorem macNeilleLowerLift_eq_macNeilleUpperLift (f : P ↪o C)
    (hInf : IsInfDense (Set.range f)) (A : MacNeilleCut P) :
    macNeilleLowerLift f A = macNeilleUpperLift f A := by
  refine le_antisymm (macNeilleLowerLift_le_macNeilleUpperLift f A) ?_
  rw [hInf.le_iff]
  rintro _ ⟨b, rfl⟩ hb
  have hbU : b ∈ A.upper := fun a ha ↦
    f.le_iff_le.mp ((le_sSup (Set.mem_image_of_mem f ha)).trans hb)
  exact sInf_le (Set.mem_image_of_mem f hbU)

private theorem image_preimage_le_eq {f : P ↪o C} (c : C) :
    f '' {x : P | f x ≤ c} = {y ∈ Set.range f | y ≤ c} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩

/-- When `f` is meet-dense, every `c : C` determines a normal cut `{x | f x ≤ c}`. -/
theorem isNormalCut_preimage_Iic_of_isInfDense (f : P ↪o C)
    (hInf : IsInfDense (Set.range f)) (c : C) :
    lowerBounds (upperBounds {x : P | f x ≤ c}) = {x : P | f x ≤ c} := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (subset_lowerBounds_upperBounds _)
  change f a ≤ c; rw [hInf.le_iff]
  rintro _ ⟨b, rfl⟩ hcb
  exact f.monotone (ha fun x hx ↦ f.le_iff_le.mp (hx.trans hcb))

/-- **Banaschewski's Universal Characterization**: given a partial order `P`, a complete lattice
`C`, and an order embedding `f : P ↪o C` whose image is both join-dense and meet-dense in `C`,
there is a canonical order isomorphism `MacNeilleCut P ≃o C` extending `f` along
`macNeillePrincipal P`. -/
@[expose]
def macNeilleCompletionMinimalUniversalOrderIso (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) :
    MacNeilleCut P ≃o C where
  toFun := macNeilleLowerLift f
  invFun c := ⟨{x : P | f x ≤ c}, isNormalCut_preimage_Iic_of_isInfDense f hInf c⟩
  left_inv A := MacNeilleCut.ext fun x ↦ by
    change f x ≤ macNeilleLowerLift f A ↔ x ∈ A
    rw [← macNeilleLowerLift_principal f x, (macNeilleLowerLift f).le_iff_le,
      macNeillePrincipal_le_iff]
  right_inv c := by
    change sSup (f '' {x : P | f x ≤ c}) = c
    rw [image_preimage_le_eq]
    exact (hSup.eq_sSup c).symm
  map_rel_iff' := (macNeilleLowerLift f).le_iff_le

/-- Forward evaluation of `macNeilleCompletionMinimalUniversalOrderIso`. -/
@[simp, grind =]
theorem macNeilleCompletionMinimalUniversalOrderIso_apply (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) (A : MacNeilleCut P) :
    macNeilleCompletionMinimalUniversalOrderIso f hSup hInf A = sSup (f '' A.carrier) := rfl

/-- Inverse carrier formula for `macNeilleCompletionMinimalUniversalOrderIso`. -/
@[simp, grind =]
theorem carrier_macNeilleCompletionMinimalUniversalOrderIso_symm (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) (c : C) :
    ((macNeilleCompletionMinimalUniversalOrderIso f hSup hInf).symm c).carrier =
      {x : P | f x ≤ c} := rfl

/-- `macNeilleCompletionMinimalUniversalOrderIso` fixes `P` along `f`. -/
@[grind =]
theorem macNeilleCompletionMinimalUniversalOrderIso_fixes (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) (x : P) :
    macNeilleCompletionMinimalUniversalOrderIso f hSup hInf (macNeillePrincipal P x) = f x :=
  macNeilleLowerLift_principal f x

/-- Rigidity: any two order isomorphisms `MacNeilleCut P ≃o C` agreeing on all principal cuts are
equal. -/
theorem orderIso_eq_of_eq_macNeillePrincipal {e₁ e₂ : MacNeilleCut P ≃o C}
    (h : ∀ x : P, e₁ (macNeillePrincipal P x) = e₂ (macNeillePrincipal P x)) :
    e₁ = e₂ := by
  ext A
  calc e₁ A = e₁ (⨆ a ∈ A, macNeillePrincipal P a) := by rw [biSup_macNeillePrincipal]
    _ = ⨆ a ∈ A, e₁ (macNeillePrincipal P a) := by
      rw [e₁.map_iSup]; congr 1; ext a; exact e₁.map_iSup _
    _ = ⨆ a ∈ A, e₂ (macNeillePrincipal P a) := by
      congr 1; ext a; congr 1; ext _; exact h a
    _ = e₂ (⨆ a ∈ A, macNeillePrincipal P a) := by
      rw [e₂.map_iSup]; congr 1; ext a; exact (e₂.map_iSup _).symm
    _ = e₂ A := by rw [biSup_macNeillePrincipal]

/-- **Banaschewski Uniqueness**: the subtype of order isomorphisms `e : MacNeilleCut P ≃o C`
fixing `P` along `f` is canonically `Unique`. -/
@[instance_reducible]
noncomputable def macNeilleCompletionMinimalUniversalUnique (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) :
    Unique {e : MacNeilleCut P ≃o C // ∀ x : P, e (macNeillePrincipal P x) = f x} where
  default := ⟨macNeilleCompletionMinimalUniversalOrderIso f hSup hInf,
    macNeilleCompletionMinimalUniversalOrderIso_fixes f hSup hInf⟩
  uniq e := Subtype.ext (orderIso_eq_of_eq_macNeillePrincipal fun x ↦ by
    rw [e.2 x, macNeilleCompletionMinimalUniversalOrderIso_fixes])

/-- **Banaschewski Universal Theorem**: any join-and-meet-dense embedding `f : P ↪o C` into a
complete lattice induces a unique order isomorphism `MacNeilleCut P ≃o C` fixing `P`. -/
theorem macNeilleCompletion_minimalUniversal_orderIso (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) :
    ∃! e : MacNeilleCut P ≃o C, ∀ x : P, e (macNeillePrincipal P x) = f x :=
  ⟨macNeilleCompletionMinimalUniversalOrderIso f hSup hInf,
   macNeilleCompletionMinimalUniversalOrderIso_fixes f hSup hInf,
   fun e he ↦ orderIso_eq_of_eq_macNeillePrincipal fun x ↦ by
     rw [he x, macNeilleCompletionMinimalUniversalOrderIso_fixes]⟩

/-- Nonemptiness of the `Unique` subtype of order isomorphisms `MacNeilleCut P ≃o C` fixing
`P`. -/
theorem macNeilleCompletion_minimalUniversal_orderIso_unique (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) :
    Nonempty (Unique {e : MacNeilleCut P ≃o C // ∀ x : P, e (macNeillePrincipal P x) = f x}) :=
  ⟨macNeilleCompletionMinimalUniversalUnique f hSup hInf⟩

/-- Existence-and-uniqueness formulation of Banaschewski's universal property. -/
theorem existsUnique_macNeilleCompletion_orderIso (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) :
    ∃! e : MacNeilleCut P ≃o C, ∀ x : P, e (macNeillePrincipal P x) = f x :=
  macNeilleCompletion_minimalUniversal_orderIso f hSup hInf

/-- When `L` is already a complete lattice, its Dedekind–MacNeille completion is canonically
order-isomorphic to `L` itself. -/
@[expose]
def macNeilleCutOrderIsoSelf (L : Type u) [CompleteLattice L] : MacNeilleCut L ≃o L :=
  macNeilleCompletionMinimalUniversalOrderIso (OrderEmbedding.id L)
    (isSupDense_iff.mpr fun z ↦ ⟨{z}, Set.singleton_subset_iff.mpr ⟨z, rfl⟩, sSup_singleton.symm⟩)
    (isInfDense_iff.mpr fun z ↦ ⟨{z}, Set.singleton_subset_iff.mpr ⟨z, rfl⟩, sInf_singleton.symm⟩)

/-- Forward evaluation of `macNeilleCutOrderIsoSelf L`. -/
@[simp, grind =]
theorem macNeilleCutOrderIsoSelf_apply {L : Type u} [CompleteLattice L] (A : MacNeilleCut L) :
    macNeilleCutOrderIsoSelf L A = sSup A.carrier := by
  rw [macNeilleCutOrderIsoSelf, macNeilleCompletionMinimalUniversalOrderIso_apply]
  change sSup (id '' A.carrier) = sSup A.carrier
  rw [Set.image_id]

/-- `macNeilleCutOrderIsoSelf L` maps `macNeillePrincipal L x` to `x`. -/
@[grind =]
theorem macNeilleCutOrderIsoSelf_principal {L : Type u} [CompleteLattice L] (x : L) :
    macNeilleCutOrderIsoSelf L (macNeillePrincipal L x) = x :=
  macNeilleCompletionMinimalUniversalOrderIso_fixes (OrderEmbedding.id L) _ _ x

end BanaschewskiUniversal

section MacNeilleIdem

/-- Idempotence of the Dedekind–MacNeille completion:
`MacNeilleCut (MacNeilleCut P) ≃o MacNeilleCut P`. -/
def macNeilleCutIdemOrderIso (P : Type u) [Preorder P] :
    MacNeilleCut (MacNeilleCut P) ≃o MacNeilleCut P :=
  macNeilleCutOrderIsoSelf (MacNeilleCut P)

end MacNeilleIdem

/-! ### 4. Glivenko Boolean Completeness of `MacNeilleCut B` and Regularization -/

section GlivenkoBoolean

variable {B : Type u} [BooleanAlgebra B]

private theorem mem_lowerBounds_compl_image {S : Set B} {x : B} :
    x ∈ lowerBounds (Compl.compl '' S) ↔ ∀ a ∈ S, x ≤ aᶜ := by simp [mem_lowerBounds]

private theorem upper_eq_compl_image_complPolar (A : MacNeilleCut B) :
    A.upper = Compl.compl '' lowerBounds (Compl.compl '' A.carrier) := by
  ext y; rw [MacNeilleCut.mem_upper_iff, Set.mem_image]
  refine ⟨fun hy ↦ ⟨yᶜ, fun b ⟨a, ha, hab⟩ ↦ hab ▸ compl_le_compl (hy a ha), compl_compl y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩ a ha
  exact le_compl_comm.mp (hx ⟨a, ha, rfl⟩)

private theorem lowerBounds_compl_image_lowerBounds_compl_image (A : MacNeilleCut B) :
    lowerBounds (Compl.compl '' lowerBounds (Compl.compl '' A.carrier)) = A.carrier := by
  ext x; rw [mem_lowerBounds_compl_image]
  constructor
  · intro hx; rw [← A.closure_eq]; intro b hb
    rw [← A.upper_apply, upper_eq_compl_image_complPolar A] at hb
    rcases hb with ⟨y, hy, rfl⟩; exact hx y hy
  · exact fun hx y hy ↦ le_compl_comm.mp (hy ⟨x, hx, rfl⟩)

/-- Complement instance on `MacNeilleCut B`, defined by
`(Aᶜ).carrier = lowerBounds (compl '' A.carrier)`, equivalently `{x : B | ∀ a ∈ A, x ≤ aᶜ}`. -/
instance instComplMacNeilleCut : Compl (MacNeilleCut B) where
  compl A := ⟨lowerBounds (Compl.compl '' A.carrier),
    by exact lowerBounds_upperBounds_lowerBounds (Compl.compl '' A.carrier)⟩

/-- Carrier of `Aᶜ` in `MacNeilleCut B`. -/
@[simp, grind =]
theorem carrier_compl (A : MacNeilleCut B) :
    (Aᶜ).carrier = lowerBounds (Compl.compl '' A.carrier) := rfl

/-- Membership characterization for `Aᶜ` in `MacNeilleCut B`: `x ∈ Aᶜ ↔ ∀ a ∈ A, x ≤ aᶜ`. -/
@[simp, grind =]
theorem mem_compl_iff {A : MacNeilleCut B} {x : B} : x ∈ Aᶜ ↔ ∀ a ∈ A, x ≤ aᶜ :=
  mem_lowerBounds_compl_image

/-- Disjointness of `A` and `Aᶜ` in `MacNeilleCut B`: `A ⊓ Aᶜ = ⊥`. -/
theorem inf_compl_eq_bot_cut (A : MacNeilleCut B) : A ⊓ Aᶜ = ⊥ := by
  ext x; rw [MacNeilleCut.mem_inf_iff, mem_compl_iff, MacNeilleCut.mem_bot_iff]
  refine ⟨fun ⟨hxA, hxc⟩ _ ↦ (le_compl_self.mp (hxc x hxA)).symm ▸ bot_le, fun hx ↦ ?_⟩
  exact ⟨(bot_le : (⊥ : MacNeilleCut B) ≤ A) (MacNeilleCut.mem_bot_iff.mpr hx), fun a _ ↦ hx aᶜ⟩

/-- Double complement of cuts: `(Aᶜ)ᶜ = A`. -/
theorem compl_compl_cut (A : MacNeilleCut B) : Aᶜᶜ = A :=
  MacNeilleCut.ext fun _ ↦ by
    rw [← MacNeilleCut.mem_carrier, carrier_compl, carrier_compl,
      lowerBounds_compl_image_lowerBounds_compl_image, MacNeilleCut.mem_carrier]

/-- Antitonicity equivalence for cut complements: `A ≤ C ↔ Cᶜ ≤ Aᶜ`. -/
theorem le_iff_compl_le_compl_cut {A C : MacNeilleCut B} : A ≤ C ↔ Cᶜ ≤ Aᶜ := by
  refine ⟨fun h x hx ↦ mem_compl_iff.mpr fun a ha ↦ (mem_compl_iff.mp hx) a (h ha), fun h a ha ↦ ?_⟩
  have ha' : a ∈ Aᶜᶜ := by rw [compl_compl_cut A]; exact ha
  rw [← compl_compl_cut C, mem_compl_iff]
  exact fun y hy ↦ (mem_compl_iff.mp ha') y (h hy)

/-- Codisjointness of `A` and `Aᶜ` in `MacNeilleCut B`: `A ⊔ Aᶜ = ⊤`. -/
theorem sup_compl_eq_top_cut (A : MacNeilleCut B) : A ⊔ Aᶜ = ⊤ := by
  rw [← compl_compl_cut (A ⊔ Aᶜ)]
  refine MacNeilleCut.ext fun x ↦ ⟨fun _ ↦ MacNeilleCut.mem_top x, fun _ ↦ ?_⟩
  rw [mem_compl_iff]
  intro y hy
  have hle : (A ⊔ Aᶜ)ᶜ ≤ ⊥ := (le_inf
    ((le_iff_compl_le_compl_cut.mp (le_sup_right : Aᶜ ≤ A ⊔ Aᶜ)).trans_eq (compl_compl_cut A))
    (le_iff_compl_le_compl_cut.mp (le_sup_left : A ≤ A ⊔ Aᶜ))).trans_eq (inf_compl_eq_bot_cut A)
  have hybot : y = ⊥ := bot_unique ((MacNeilleCut.mem_bot_iff.mp (hle hy) ⊥).trans le_rfl)
  rw [hybot, compl_bot]; exact le_top

private theorem closure_eq_himpCut (A U : MacNeilleCut B) :
    lowerBounds (upperBounds {y : B | ∀ a ∈ A, y ⊓ a ∈ U}) =
      {y : B | ∀ a ∈ A, y ⊓ a ∈ U} := by
  refine Set.Subset.antisymm (fun z hz a ha ↦ ?_) (subset_lowerBounds_upperBounds _)
  rw [MacNeilleCut.mem_iff_forall_mem_upper]; intro u hu
  have hub : u ⊔ aᶜ ∈ upperBounds {y : B | ∀ a ∈ A, y ⊓ a ∈ U} := fun y hy ↦ by
    have hyu : y ⊓ a ≤ u := (U.mem_iff_forall_mem_upper.mp (hy a ha)) u hu
    have h1 : y ≤ (y ⊓ a) ⊔ aᶜ := by
      have hdis : (y ⊓ a) ⊔ aᶜ = (y ⊔ aᶜ) ⊓ (a ⊔ aᶜ) := sup_inf_right y a aᶜ
      rw [hdis, sup_compl_eq_top, inf_top_eq]; exact le_sup_left
    exact h1.trans (sup_le_sup_right hyu aᶜ)
  have hza : z ⊓ a ≤ (u ⊔ aᶜ) ⊓ a := inf_le_inf_right a (hz hub)
  rw [inf_sup_right, compl_inf_eq_bot, sup_bot_eq] at hza
  exact hza.trans inf_le_left

/-- In `MacNeilleCut B`, the complete distributivity law `A ⊓ sSup 𝒜 = ⨆ C ∈ 𝒜, A ⊓ C` holds
explicitly. -/
theorem inf_sSup_eq_biSup_inf (A : MacNeilleCut B) (𝒜 : Set (MacNeilleCut B)) :
    A ⊓ sSup 𝒜 = ⨆ C ∈ 𝒜, A ⊓ C := by
  refine le_antisymm ?_ iSup_inf_le_inf_sSup
  let U : MacNeilleCut B := ⨆ C ∈ 𝒜, A ⊓ C
  let H : MacNeilleCut B := ⟨{y : B | ∀ a ∈ A, y ⊓ a ∈ U}, closure_eq_himpCut A U⟩
  have hsSup : sSup 𝒜 ≤ H := sSup_le fun C hC y hy a ha ↦
    (le_iSup₂ (f := fun C _ ↦ A ⊓ C) C hC)
      ⟨A.isLowerSet inf_le_right ha, C.isLowerSet inf_le_left hy⟩
  intro x ⟨hxA, hxS⟩
  have hxx : x ⊓ x ∈ U := hsSup hxS x hxA
  rwa [inf_idem] at hxx

/-- Complete Boolean algebra structure on `MacNeilleCut B` for any Boolean algebra `B`, where
`(Aᶜ).carrier = {x : B | ∀ a ∈ A, x ≤ aᶜ}`. -/
instance instCompleteBooleanAlgebraMacNeilleCut : CompleteBooleanAlgebra (MacNeilleCut B) where
  __ := MacNeilleCut.instCompleteLattice
  le_sup_inf A C D := by
    have h1 : (A ⊔ C) ⊓ (A ⊔ D) ≤ ⨆ X ∈ ({A, D} : Set (MacNeilleCut B)), (A ⊔ C) ⊓ X := by
      simpa only [sSup_pair] using (inf_sSup_eq_biSup_inf (A ⊔ C) {A, D}).le
    refine h1.trans (iSup₂_le ?_)
    intro X hX; rcases hX with rfl | hXD
    · exact inf_le_right.trans le_sup_left
    · have h2 : (A ⊔ C) ⊓ X ≤ ⨆ Y ∈ ({A, C} : Set (MacNeilleCut B)), X ⊓ Y := by
        simpa only [inf_comm X, sSup_pair] using (inf_sSup_eq_biSup_inf X {A, C}).le
      refine h2.trans (iSup₂_le ?_)
      intro Y hY; rcases hY with rfl | hYC
      · exact inf_le_right.trans le_sup_left
      · have hXC : X ⊓ Y = C ⊓ D := by rw [hXD, hYC, inf_comm]
        exact hXC ▸ le_sup_right
  compl := Compl.compl
  sdiff A C := A ⊓ Cᶜ
  himp A C := C ⊔ Aᶜ
  inf_compl_le_bot A := (inf_compl_eq_bot_cut A).le
  top_le_sup_compl A := (sup_compl_eq_top_cut A).ge
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Evaluation of relative difference in `MacNeilleCut B`. -/
@[simp, grind =]
theorem sdiff_eq_cut (A C : MacNeilleCut B) : A \ C = A ⊓ Cᶜ := rfl

/-- Evaluation of Heyting implication in `MacNeilleCut B`. -/
@[simp, grind =]
theorem himp_eq_cut (A C : MacNeilleCut B) : A ⇨ C = C ⊔ Aᶜ := rfl

/-- `macNeillePrincipal B` preserves complements:
`macNeillePrincipal B aᶜ = (macNeillePrincipal B a)ᶜ`. -/
@[simp, grind =]
theorem macNeillePrincipal_map_compl (a : B) :
    macNeillePrincipal B aᶜ = (macNeillePrincipal B a)ᶜ := by
  ext x; rw [mem_compl_iff]
  change x ≤ aᶜ ↔ ∀ y ≤ a, x ≤ yᶜ
  exact ⟨fun hx y hy ↦ hx.trans (compl_le_compl hy), fun h ↦ h a le_rfl⟩

/-- `macNeillePrincipal B` preserves relative complements `\`. -/
@[simp, grind =]
theorem macNeillePrincipal_map_sdiff (a b : B) :
    macNeillePrincipal B (a \ b) = macNeillePrincipal B a \ macNeillePrincipal B b := by
  rw [_root_.sdiff_eq, sdiff_eq_cut, macNeillePrincipal_map_inf, macNeillePrincipal_map_compl]

/-- `macNeillePrincipal B` preserves Heyting implication `⇨`. -/
@[simp, grind =]
theorem macNeillePrincipal_map_himp (a b : B) :
    macNeillePrincipal B (a ⇨ b) = macNeillePrincipal B a ⇨ macNeillePrincipal B b := by
  rw [_root_.himp_eq, himp_eq_cut, macNeillePrincipal_map_sup, macNeillePrincipal_map_compl]

variable (B) in
/-- Principal Boolean embedding `BoundedLatticeHom B (MacNeilleCut B)` sending `b ↦ ↓b`. -/
@[expose]
def macNeillePrincipalBooleanHom : BoundedLatticeHom B (MacNeilleCut B) where
  toFun := macNeillePrincipal B
  map_sup' := macNeillePrincipal_map_sup
  map_inf' := macNeillePrincipal_map_inf
  map_top' := macNeillePrincipal_map_top
  map_bot' := macNeillePrincipal_map_bot

/-- Evaluation of `macNeillePrincipalBooleanHom`. -/
@[simp, grind =]
theorem macNeillePrincipalBooleanHom_apply (b : B) :
    macNeillePrincipalBooleanHom B b = macNeillePrincipal B b := rfl

/-- Injectivity of `macNeillePrincipalBooleanHom B`. -/
theorem macNeillePrincipalBooleanHom_injective :
    Function.Injective (macNeillePrincipalBooleanHom B) :=
  (macNeillePrincipal B).injective

variable (B) in
/-- Principal Heyting algebra homomorphism `HeytingHom B (MacNeilleCut B)` sending `b ↦ ↓b`. -/
@[expose]
def macNeillePrincipalHeytingHom : HeytingHom B (MacNeilleCut B) where
  toFun := macNeillePrincipal B
  map_sup' := macNeillePrincipal_map_sup
  map_inf' := macNeillePrincipal_map_inf
  map_bot' := macNeillePrincipal_map_bot
  map_himp' := macNeillePrincipal_map_himp

/-- Evaluation of `macNeillePrincipalHeytingHom`. -/
@[simp, grind =]
theorem macNeillePrincipalHeytingHom_apply (b : B) :
    macNeillePrincipalHeytingHom B b = macNeillePrincipal B b := rfl

end GlivenkoBoolean

section GlivenkoTheorems

/-- **Glivenko's Boolean Completeness Theorem for `MacNeilleCut B`**:
1. `MacNeilleCut B` is a `CompleteBooleanAlgebra` with `(Aᶜ).carrier = {x | ∀ a ∈ A, x ≤ aᶜ}`.
2. `macNeillePrincipalBooleanHom B` is an injective Boolean/Heyting homomorphism whose image is
   join-dense and meet-dense and preserves all existing `sSup` and `sInf` in `B`.
3. Whenever `B` is already a complete lattice (compatible with `[BooleanAlgebra B]`),
   `MacNeilleCut B ≃o B` holds canonically. -/
theorem macNeilleCompletion_booleanAlgebra_glivenko_complete (B : Type u) [BooleanAlgebra B] :
    (∀ A : MacNeilleCut B, A ⊓ Aᶜ = ⊥ ∧ A ⊔ Aᶜ = ⊤ ∧
        ∀ 𝒜 : Set (MacNeilleCut B), A ⊓ sSup 𝒜 = ⨆ C ∈ 𝒜, A ⊓ C) ∧
      Function.Injective (macNeillePrincipalBooleanHom B) ∧
      IsSupDense (Set.range (macNeillePrincipal B)) ∧
      IsInfDense (Set.range (macNeillePrincipal B)) ∧
      (∀ (S : Set B) (x : B), IsLUB S x → sSup (macNeillePrincipalBooleanHom B '' S) =
          macNeillePrincipalBooleanHom B x) ∧
      (∀ (S : Set B) (x : B), IsGLB S x → sInf (macNeillePrincipalBooleanHom B '' S) =
          macNeillePrincipalBooleanHom B x) ∧
      ((∀ S : Set B, (∃ x : B, IsLUB S x) ∧ (∃ y : B, IsGLB S y)) →
        Nonempty (MacNeilleCut B ≃o B)) := by
  refine ⟨fun A ↦ ⟨inf_compl_eq_bot_cut A, sup_compl_eq_top_cut A, inf_sSup_eq_biSup_inf A⟩,
    macNeillePrincipalBooleanHom_injective, macNeillePrincipal_isSupDense B,
    macNeillePrincipal_isInfDense B, fun _ _ h ↦ macNeillePrincipal_sSup_eq_of_isLUB h,
    fun _ _ h ↦ macNeillePrincipal_sInf_eq_of_isGLB h, fun hComplete ↦ ?_⟩
  let hSup : ∀ S : Set B, ∃ x : B, IsLUB S x := fun S ↦ (hComplete S).1
  refine ⟨{
    toFun := fun A ↦ Classical.choose (hSup A.carrier)
    invFun := macNeillePrincipal B
    left_inv := fun A ↦ MacNeilleCut.ext fun x ↦ by
      let s : B := Classical.choose (hSup A.carrier)
      have hs : IsLUB A.carrier s := Classical.choose_spec (hSup A.carrier)
      have hmem : s ∈ A.carrier := A.closure_eq ▸ fun u hu ↦ hs.2 hu
      exact ⟨fun hx ↦ A.isLowerSet hx hmem, fun hx ↦ hs.1 hx⟩
    right_inv := fun b ↦
      (Classical.choose_spec (hSup (macNeillePrincipal B b).carrier)).unique isLUB_Iic
    map_rel_iff' := fun {A C} ↦ by
      let sA : B := Classical.choose (hSup A.carrier)
      let sC : B := Classical.choose (hSup C.carrier)
      have hsA : IsLUB A.carrier sA := Classical.choose_spec (hSup A.carrier)
      have hsC : IsLUB C.carrier sC := Classical.choose_spec (hSup C.carrier)
      have hmemA : sA ∈ A.carrier := A.closure_eq ▸ fun u hu ↦ hsA.2 hu
      have hmemC : sC ∈ C.carrier := C.closure_eq ▸ fun u hu ↦ hsC.2 hu
      exact ⟨fun hle a ha ↦ C.isLowerSet ((hsA.1 ha).trans hle) hmemC,
        fun hAC ↦ hsC.1 (hAC hmemA)⟩ }⟩

/-- Whenever `B` is already a `CompleteBooleanAlgebra`, its Dedekind–MacNeille completion
`MacNeilleCut B` is canonically order-isomorphic to `B`. -/
theorem macNeilleCut_completeBooleanAlgebra_orderIso_self (B : Type u)
    [CompleteBooleanAlgebra B] : Nonempty (MacNeilleCut B ≃o B) :=
  ⟨macNeilleCutOrderIsoSelf B⟩

/-- **Glivenko's Double-Negation Regularization Bridge**: for any Heyting algebra `H`,
`Heyting.Regular H` embeds densely into `MacNeilleCut (Heyting.Regular H)`, and
`Heyting.Regular.toRegular` preserves `⊔`, `⊓`, `⇨`, `⊥`, and `⊤`. -/
theorem glivenko_regular_macNeille_bridge (H : Type u) [HeytingAlgebra H] :
    (∀ a b : H,
      (Heyting.Regular.toRegular (a ⊔ b) =
          Heyting.Regular.toRegular a ⊔ Heyting.Regular.toRegular b) ∧
      (Heyting.Regular.toRegular (a ⊓ b) =
          Heyting.Regular.toRegular a ⊓ Heyting.Regular.toRegular b) ∧
      (Heyting.Regular.toRegular (a ⇨ b) =
          Heyting.Regular.toRegular a ⇨ Heyting.Regular.toRegular b)) ∧
    Heyting.Regular.toRegular (⊥ : H) = ⊥ ∧
    Heyting.Regular.toRegular (⊤ : H) = ⊤ ∧
    Function.Injective (macNeillePrincipalBooleanHom (Heyting.Regular H)) ∧
    IsSupDense (Set.range (macNeillePrincipal (Heyting.Regular H))) ∧
    IsInfDense (Set.range (macNeillePrincipal (Heyting.Regular H))) :=
  ⟨fun a b ↦
    ⟨Heyting.Regular.coe_injective (by
        change (a ⊔ b)ᶜᶜ = ((aᶜᶜ ⊔ bᶜᶜ : H))ᶜᶜ
        rw [compl_sup, compl_sup, compl_compl_compl, compl_compl_compl, ← compl_sup]),
     Heyting.Regular.coe_injective (compl_compl_inf_distrib a b),
     Heyting.Regular.coe_injective (compl_compl_himp_distrib a b)⟩,
   Heyting.Regular.coe_injective (by simp), Heyting.Regular.coe_injective (by simp),
   macNeillePrincipalBooleanHom_injective,
   macNeillePrincipal_isSupDense (Heyting.Regular H),
   macNeillePrincipal_isInfDense (Heyting.Regular H)⟩

end GlivenkoTheorems

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In `MacNeilleCut ℤ`, `⊥` and `⊤` are not principal cuts, while `macNeillePrincipal ℤ`
preserves all existing bounds. -/
theorem macNeilleCut_int_bounds_nonPrincipal_witness :
    ((⊥ : MacNeilleCut ℤ) ∉ Set.range (macNeillePrincipal ℤ)) ∧
    ((⊤ : MacNeilleCut ℤ) ∉ Set.range (macNeillePrincipal ℤ)) ∧
    (∀ (S : Set ℤ) (z : ℤ),
      (IsLUB S z ↔ IsLUB (macNeillePrincipal ℤ '' S) (macNeillePrincipal ℤ z)) ∧
      (IsGLB S z ↔ IsGLB (macNeillePrincipal ℤ '' S) (macNeillePrincipal ℤ z))) := by
  refine ⟨?_, ?_, fun S z ↦ macNeilleEmbedding_preservesAllExistingSupsInfs S z⟩
  · rintro ⟨n, hn⟩
    have hmem : n - 1 ∈ (⊥ : MacNeilleCut ℤ) :=
      hn ▸ macNeillePrincipal_le_iff.mp ((macNeillePrincipal ℤ).monotone (by omega))
    have hle : n - 1 ≤ n - 2 := (MacNeilleCut.mem_bot_iff.mp hmem) (n - 2)
    omega
  · rintro ⟨n, hn⟩
    have hmem : n + 1 ∈ macNeillePrincipal ℤ n := hn ▸ MacNeilleCut.mem_top (n + 1)
    change n + 1 ≤ n at hmem; omega

/-- The Dedekind–MacNeille completion of `ℚ` is order-isomorphic to `EReal`. -/
theorem macNeilleCut_rat_orderIso_ereal_witness : Nonempty (MacNeilleCut ℚ ≃o EReal) :=
  ⟨(MacNeilleCut.macNeilleCutOrderIsoDedekindCut ℚ).trans EReal.dedekindCutOrderIso⟩

/-- Concrete incomplete Boolean algebra: the finite–cofinite `BooleanSubalgebra (Set ℕ)`. -/
def finiteCofiniteNatSubalgebra : BooleanSubalgebra (Set ℕ) where
  carrier := {S : Set ℕ | S.Finite ∨ Sᶜ.Finite}
  supClosed' S hS T hT := by
    rcases hS with hS | hSc <;> rcases hT with hT | hTc
    · exact Or.inl (hS.union hT)
    · exact Or.inr (hTc.subset (by simp))
    · exact Or.inr (hSc.subset (by simp))
    · exact Or.inr (hSc.subset (by simp))
  infClosed' S hS T hT := by
    rcases hS with hS | hSc
    · exact Or.inl (hS.inter_of_left T)
    · rcases hT with hT | hTc
      · exact Or.inl (hT.inter_of_right S)
      · exact Or.inr (by rw [Set.compl_inter]; exact hSc.union hTc)
  compl_mem' {S} hS := by
    rcases hS with hS | hSc
    · exact Or.inr (by simpa using hS)
    · exact Or.inl (by simpa using hSc)
  bot_mem' := Or.inl Set.finite_empty

/-- Membership characterization for `finiteCofiniteNatSubalgebra`. -/
@[simp, grind =]
theorem mem_finiteCofiniteNatSubalgebra {S : Set ℕ} :
    S ∈ finiteCofiniteNatSubalgebra ↔ S.Finite ∨ Sᶜ.Finite := Iff.rfl

private theorem even_singletons_no_lub_finiteCofiniteNat :
    ¬ ∃ U : finiteCofiniteNatSubalgebra,
      IsLUB {S : finiteCofiniteNatSubalgebra | ∃ k : ℕ, (S : Set ℕ) = {2 * k}} U := by
  rintro ⟨U, hU⟩
  have heven_sub : {n : ℕ | Even n} ⊆ (U : Set ℕ) := by
    intro n hn; obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
    have hmem : (⟨{2 * k}, Or.inl (Set.finite_singleton (2 * k))⟩ :
        finiteCofiniteNatSubalgebra) ≤ U := hU.1 ⟨k, rfl⟩
    exact hmem (Set.mem_singleton (2 * k))
  rcases U.2 with hfin | hcfin
  · have hinf : ({n : ℕ | Even n}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
        (fun a b h ↦ by simp at h; omega) fun k ↦ ⟨k, by ring⟩
    exact hinf (hfin.subset heven_sub)
  · have hodd_inf : ((U : Set ℕ) ∩ {n : ℕ | Odd n}).Infinite := by
      have hsub : {n : ℕ | Odd n} \ (U : Set ℕ)ᶜ ⊆ (U : Set ℕ) ∩ {n : ℕ | Odd n} :=
        fun _ hn ↦ ⟨not_not.mp hn.2, hn.1⟩
      have hodd : ({n : ℕ | Odd n}).Infinite :=
        Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
          (fun a b h ↦ by simp at h; omega) fun k ↦ ⟨k, by ring⟩
      exact (hodd.sdiff hcfin).mono hsub
    obtain ⟨m, hmU, hmOdd⟩ := hodd_inf.nonempty
    let U' : finiteCofiniteNatSubalgebra :=
      ⟨(U : Set ℕ) \ {m}, Or.inr (by
        rw [show ((U : Set ℕ) \ {m})ᶜ = (U : Set ℕ)ᶜ ∪ {m} by ext x; simp; tauto]
        exact hcfin.union (Set.finite_singleton m))⟩
    have hU'_ub : U' ∈ upperBounds
        {S : finiteCofiniteNatSubalgebra | ∃ k : ℕ, (S : Set ℕ) = {2 * k}} := by
      rintro S ⟨k, hk⟩ n hn
      have hnS : n ∈ (U : Set ℕ) := (hU.1 ⟨k, hk⟩) hn
      have hne : n ≠ m := by
        have hnk : n = 2 * k := by simpa [hk] using hn
        intro hnm
        subst hnm
        rw [hnk] at hmOdd
        exact Nat.not_even_iff_odd.mpr hmOdd ⟨k, by omega⟩
      exact ⟨hnS, hne⟩
    exact ((hU.2 hU'_ub) hmU).2 rfl

/-- **Finite–Cofinite Boolean Completion Witness**:
`finiteCofiniteNatSubalgebra` is a concrete `BooleanSubalgebra (Set ℕ)` that is NOT complete,
while its completion `MacNeilleCut finiteCofiniteNatSubalgebra` is order-isomorphic to `Set ℕ`. -/
theorem finiteCofiniteNat_completion_witness :
    (¬ ∃ U : finiteCofiniteNatSubalgebra,
        IsLUB {S : finiteCofiniteNatSubalgebra | ∃ k : ℕ, (S : Set ℕ) = {2 * k}} U) ∧
    Nonempty (MacNeilleCut finiteCofiniteNatSubalgebra ≃o Set ℕ) := by
  refine ⟨even_singletons_no_lub_finiteCofiniteNat, ?_⟩
  let ι : finiteCofiniteNatSubalgebra ↪o Set ℕ :=
    orderEmbeddingOfInjective (BooleanSubalgebra.subtype finiteCofiniteNatSubalgebra)
      (BooleanSubalgebra.subtype_injective finiteCofiniteNatSubalgebra)
  have hSup : IsSupDense (Set.range ι) := by
    rw [isSupDense_iff]; intro S
    refine ⟨ι '' {A : finiteCofiniteNatSubalgebra | (A : Set ℕ) ⊆ S},
      Set.image_subset_range _ _, ?_⟩
    ext n; simp only [sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun hn ↦ ⟨{n}, ⟨⟨{n}, Or.inl (Set.finite_singleton n)⟩,
        Set.singleton_subset_iff.mpr hn, rfl⟩, Set.mem_singleton n⟩,
      fun ⟨_, ⟨_, hAS, rfl⟩, hnT⟩ ↦ hAS hnT⟩
  have hInf : IsInfDense (Set.range ι) := by
    rw [isInfDense_iff]; intro S
    refine ⟨ι '' {A : finiteCofiniteNatSubalgebra | S ⊆ (A : Set ℕ)},
      Set.image_subset_range _ _, ?_⟩
    ext n
    simp only [sInf_eq_sInter, Set.mem_sInter, Set.mem_image, Set.mem_ofPred_eq,
      forall_exists_index, and_imp]
    refine ⟨fun hn T A hSA hAT ↦ hAT ▸ hSA hn, fun h ↦ ?_⟩
    by_contra hn
    let A : finiteCofiniteNatSubalgebra :=
      ⟨({n} : Set ℕ)ᶜ, Or.inr (by rw [compl_compl]; exact Set.finite_singleton n)⟩
    have hSA : S ⊆ (A : Set ℕ) := fun m hm hmn ↦ hn (hmn ▸ hm)
    exact (h ({n}ᶜ) A hSA rfl) rfl
  exact ⟨macNeilleCompletionMinimalUniversalOrderIso ι hSup hInf⟩

end Witnesses

end Order.MacNeilleHausdorffScattered
