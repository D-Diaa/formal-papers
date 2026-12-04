module

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Algebra.Group.PseudogroupQuantale
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.MunnSemilattice
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma

/-!
# Natural Partial Order, ESN Inductive Groupoids, Munn's Theorem, and $\mathcal{I}(X)$

This module extends the canonical inverse semigroup carriers in
`PaperLib.Algebra.Group.{InverseSemigroup,PseudogroupQuantale}` and
`PaperLib.GroupTheory.Semigroup.{GreenRelations,MunnSemilattice}` with:

1. **Unique inverses & Wagner–Preston embedding** (`idempotents_commute_unique_inverse`,
   `wagnerPreston_injective_hom`): equivalence with regularity plus commuting idempotents,
   generalized inverse laws, and order-embedding and compatibility reflection of `wagnerPrestonHom`.
2. **Natural partial order & ESN inductive groupoid correspondence**: `domIdem`, `ranIdem`,
   `restrictElem`, `corestrictElem`, pseudoproduct reconstruction, `InductiveGroupoid.{u}`,
   `toInductiveGroupoid`, `InductiveGroupoid.toInverseSemigroup`, and the round-trip isomorphism
   `esnRoundTripEquiv : S ≃* (toInductiveGroupoid S).carrier`.
3. **Munn's congruence & Munn's theorem** (`munnCongr`, `munnRel`, `IsFundamental`,
   `isFundamental_iff_centralizer_idempotents`): kernel of `munnRepHom`, maximality among
   idempotent-separating congruences via Lallement's lemma, and the centralizer characterization.
4. **Structure of $\mathcal{I}(X)$**: `(SymmetricInverseMonoid X)ˣ ≃* Equiv.Perm X`,
   `Semigroup.IdempotentPoset (SymmetricInverseMonoid X) ≃o Set X`, and
   `card_symmetricInverseMonoid`.
5. **Non-vacuity & sharpness witnesses**: `SymmetricInverseMonoid (Fin 2)` (cardinality `7`,
   non-commutative, non-group, fundamental, nontrivial ESN groupoid), `groupToInverseSemigroup`,
   and negative witnesses on multiplicative `ℤ` and `SymmetricInverseMonoid (Fin 2)`.

Verified under standard Lean axioms.
-/

public section

namespace PaperLib.GroupTheory.InverseWreathCohom

open _root_.InverseSemigroup

/-! ### 1. Unique Inverses, Generalized Inverse Laws, and Wagner–Preston Embedding -/

section UniqueInversesAndWagnerPreston

/-- Canonical alias for the inverse semigroup typeclass. -/
abbrev InverseSemigroup := _root_.InverseSemigroup

/-- Canonical alias for the symmetric inverse monoid $\mathcal{I}(X)$ of partial bijections. -/
abbrev SymmetricInverseMonoid := _root_.InverseSemigroup.PartialPerm

/-- **Wagner–Preston characterization**: a semigroup $S$ has unique semigroup inverses if and
only if $S$ is regular and all idempotents in $S$ commute. -/
theorem idempotents_commute_unique_inverse {S : Type*} [Semigroup S] :
    Semigroup.HasUniqueInverses S ↔
      Semigroup.IsRegular S ∧ ∀ e f : S, e * e = e → f * f = f → e * f = f * e :=
  Semigroup.hasUniqueInverses_iff_isRegular_and_comm.trans
    ⟨fun ⟨hR, hC⟩ ↦ ⟨hR, fun _ _ he hf ↦ hC he hf⟩,
     fun ⟨hR, hC⟩ ↦ ⟨hR, fun _ _ he hf ↦ hC _ _ he hf⟩⟩

/-- Construct an `InverseSemigroup S` instance from regularity and commuting idempotents. -/
@[instance_reducible]
noncomputable def inverseSemigroupOfRegularComm {S : Type*} [Semigroup S]
    (hReg : Semigroup.IsRegular S)
    (hComm : ∀ e f : S, e * e = e → f * f = f → e * f = f * e) :
    InverseSemigroup S :=
  (idempotents_commute_unique_inverse.mpr ⟨hReg, hComm⟩).toInverseSemigroup

/-- Anti-multiplicative law $(x y)^* = y^* x^*$ in any inverse semigroup. -/
theorem star_mul_rev {S : Type*} [InverseSemigroup S] (x y : S) :
    star (x * y) = star y * star x := star_mul x y

/-- Involutivity law $(x^*)^* = x$ in any inverse semigroup. -/
theorem star_star_eq {S : Type*} [InverseSemigroup S] (x : S) : star (star x) = x := star_star x

/-- Every idempotent in an inverse semigroup equals its own generalized inverse. -/
theorem star_idempotent_eq {S : Type*} [InverseSemigroup S] {e : S} (he : e * e = e) :
    star e = e := star_eq_self_of_mem_idempotents he

/-- Unique generalized inverse laws on a semigroup satisfying `HasUniqueInverses`. -/
theorem unique_inverse_laws {S : Type*} [Semigroup S] (h : Semigroup.HasUniqueInverses S) :
    let inv := fun x : S ↦ Classical.choose (h x).exists
    (∀ x y : S, inv (x * y) = inv y * inv x) ∧
    (∀ x : S, inv (inv x) = x) ∧
    (∀ e : S, e * e = e → inv e = e) := by
  let _ : InverseSemigroup S := h.toInverseSemigroup
  have hinv : ∀ x : S, Classical.choose (h x).exists = star x := fun x ↦
    (h x).unique (Classical.choose_spec (h x).exists)
      (isSemigroupInverse_iff.mpr ⟨mul_star_mul_self x, star_mul_self_mul_star x⟩)
  exact ⟨fun x y ↦ by simp only [hinv, star_mul], fun x ↦ by simp only [hinv, star_star],
    fun e he ↦ by simp only [hinv, star_eq_self_of_mem_idempotents he]⟩

/-- The Wagner–Preston homomorphism is an order-embedding with respect to `NaturalLE`. -/
theorem wagnerPrestonHom_le_iff {S : Type*} [InverseSemigroup S] {a b : S} :
    wagnerPrestonHom a ≤ wagnerPrestonHom b ↔ NaturalLE a b := by
  rw [← PartialPerm.naturalLE_iff_le]
  refine ⟨fun h ↦ naturalLE_iff.mpr (wagnerPrestonHom_injective <| by
      rw [map_mul, map_mul, wagnerPrestonHom_star]; exact naturalLE_iff.mp h), fun h ↦ ?_⟩
  rw [naturalLE_iff] at h ⊢; conv_lhs => rw [h]
  rw [map_mul, map_mul, wagnerPrestonHom_star]

/-- The Wagner–Preston homomorphism preserves and reflects compatibility. -/
theorem wagnerPrestonHom_areCompatible_iff {S : Type*} [InverseSemigroup S] {a b : S} :
    AreCompatible (wagnerPrestonHom a) (wagnerPrestonHom b) ↔ AreCompatible a b := by
  have hi : ∀ x : S, wagnerPrestonHom x ∈ idempotents (SymmetricInverseMonoid S) ↔
      x ∈ idempotents S := fun x ↦ by
    rw [mem_idempotents_iff, mem_idempotents_iff, ← map_mul]
    exact wagnerPrestonHom_injective.eq_iff
  rw [areCompatible_iff, areCompatible_iff, ← wagnerPrestonHom_star, ← wagnerPrestonHom_star,
    ← map_mul, ← map_mul, hi, hi]

/-- **Wagner–Preston Representation Theorem**: for every inverse semigroup $S$, `wagnerPrestonHom`
is an injective star-preserving homomorphism into `SymmetricInverseMonoid S` that is an
order-embedding for `NaturalLE` and reflects compatibility. -/
theorem wagnerPreston_injective_hom (S : Type*) [InverseSemigroup S] :
    Function.Injective (wagnerPrestonHom : S →ₙ* SymmetricInverseMonoid S) ∧
    (∀ a : S, wagnerPrestonHom (star a) = star (wagnerPrestonHom a)) ∧
    (∀ a b : S, NaturalLE a b ↔ wagnerPrestonHom a ≤ wagnerPrestonHom b) ∧
    (∀ a b : S, AreCompatible a b ↔
      AreCompatible (wagnerPrestonHom a) (wagnerPrestonHom b)) :=
  ⟨wagnerPrestonHom_injective, wagnerPrestonHom_star,
    fun _ _ ↦ wagnerPrestonHom_le_iff.symm, fun _ _ ↦ wagnerPrestonHom_areCompatible_iff.symm⟩

end UniqueInversesAndWagnerPreston

/-! ### 2. Natural Partial Order, Restriction/Corestriction, and ESN Inductive Groupoids -/

section DomainRangeRestriction

variable {S : Type*} [InverseSemigroup S]

/-- Domain idempotent projection $d(a) = a^* a \in E(S)$. -/
@[expose] def domIdem (a : S) : Semigroup.IdempotentPoset S :=
  ⟨star a * a, star_mul_self_mem_idempotents a⟩

/-- Underlying element of `domIdem a`. -/
@[simp, grind =] theorem val_domIdem (a : S) : (domIdem a).val = star a * a := rfl

/-- Range idempotent projection $r(a) = a a^* \in E(S)$. -/
@[expose] def ranIdem (a : S) : Semigroup.IdempotentPoset S :=
  ⟨a * star a, mul_star_self_mem_idempotents a⟩

/-- Underlying element of `ranIdem a`. -/
@[simp, grind =] theorem val_ranIdem (a : S) : (ranIdem a).val = a * star a := rfl

/-- Domain projection of `star a` is `ranIdem a`. -/
@[simp, grind =] theorem domIdem_star (a : S) : domIdem (star a) = ranIdem a :=
  Semigroup.IdempotentPoset.ext (by simp only [val_domIdem, star_star, val_ranIdem])

/-- Range projection of `star a` is `domIdem a`. -/
@[simp, grind =] theorem ranIdem_star (a : S) : ranIdem (star a) = domIdem a :=
  Semigroup.IdempotentPoset.ext (by simp only [val_ranIdem, star_star, val_domIdem])

/-- Domain projection of an idempotent is itself. -/
@[simp, grind =] theorem domIdem_of_idempotent (e : Semigroup.IdempotentPoset S) :
    domIdem e.val = e := Semigroup.IdempotentPoset.ext <| by
  rw [val_domIdem, star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]

/-- Range projection of an idempotent is itself. -/
@[simp, grind =] theorem ranIdem_of_idempotent (e : Semigroup.IdempotentPoset S) :
    ranIdem e.val = e := Semigroup.IdempotentPoset.ext <| by
  rw [val_ranIdem, star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]

/-- Right multiplication by `domIdem a` fixes `a`. -/
@[grind =] theorem mul_domIdem (a : S) : a * (domIdem a).val = a := by
  rw [val_domIdem, ← mul_assoc, InverseSemigroup.mul_star_mul_self]

/-- Left multiplication by `ranIdem a` fixes `a`. -/
@[grind =] theorem ranIdem_mul (a : S) : (ranIdem a).val * a = a := by
  rw [val_ranIdem, InverseSemigroup.mul_star_mul_self]

/-- Domain projection is monotone under `NaturalLE`. -/
theorem domIdem_mono {a b : S} (h : NaturalLE a b) : domIdem a ≤ domIdem b := by
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left, val_domIdem, val_domIdem]
  obtain ⟨e, he, rfl⟩ := (exists_mul_idempotent_iff a b).mpr h
  have hsb := star_mul_self_mem_idempotents b
  rw [star_mul, star_eq_self_of_mem_idempotents he]
  calc e * star b * (b * e) * (star b * b) = e * ((star b * b) * e) * (star b * b) := by
        simp only [mul_assoc]
    _ = e * (e * ((star b * b) * (star b * b))) := by
        rw [InverseSemigroup.comm_of_idempotent hsb he]; simp only [mul_assoc]
    _ = e * star b * (b * e) := by
        rw [mem_idempotents_iff.mp hsb, InverseSemigroup.comm_of_idempotent he hsb]
        simp only [mul_assoc]

/-- Range projection is monotone under `NaturalLE`. -/
theorem ranIdem_mono {a b : S} (h : NaturalLE a b) : ranIdem a ≤ ranIdem b := by
  simpa only [domIdem_star] using domIdem_mono h.star_mono

/-- Restriction $a|_e = a e$ of an element $a \in S$ by an idempotent $e \in E(S)$. -/
@[expose] def restrictElem (a : S) (e : Semigroup.IdempotentPoset S) : S := a * e.val

/-- Definitional formula for `restrictElem`. -/
lemma restrictElem_def (a : S) (e : Semigroup.IdempotentPoset S) : restrictElem a e = a * e.val :=
  rfl

/-- Corestriction ${}_e|a = e a$ of an element $a \in S$ by an idempotent $e \in E(S)$. -/
@[expose] def corestrictElem (e : Semigroup.IdempotentPoset S) (a : S) : S := e.val * a

/-- Definitional formula for `corestrictElem`. -/
lemma corestrictElem_def (e : Semigroup.IdempotentPoset S) (a : S) :
    corestrictElem e a = e.val * a := rfl

/-- Restricting `a` to its own domain idempotent returns `a`. -/
@[simp, grind =] theorem restrictElem_domIdem (a : S) : restrictElem a (domIdem a) = a :=
  mul_domIdem a

/-- Corestricting `a` to its own range idempotent returns `a`. -/
@[simp, grind =] theorem corestrictElem_ranIdem (a : S) : corestrictElem (ranIdem a) a = a :=
  ranIdem_mul a

/-- Restriction is below the original element in the natural partial order. -/
theorem restrictElem_le (a : S) (e : Semigroup.IdempotentPoset S) :
    NaturalLE (restrictElem a e) a :=
  (exists_mul_idempotent_iff (a * e.val) a).mp ⟨e.val, e.isIdempotent, rfl⟩

/-- Corestriction is below the original element in the natural partial order. -/
theorem corestrictElem_le (e : Semigroup.IdempotentPoset S) (a : S) :
    NaturalLE (corestrictElem e a) a :=
  (exists_idempotent_mul_iff (e.val * a) a).mp ⟨e.val, e.isIdempotent, rfl⟩

/-- Domain idempotent of `restrictElem a e` is `domIdem a ⊓ e`. -/
@[simp, grind =] theorem domIdem_restrictElem (a : S) (e : Semigroup.IdempotentPoset S) :
    domIdem (restrictElem a e) = domIdem a ⊓ e := by
  ext; simp only [val_domIdem, restrictElem_def, star_mul,
    star_eq_self_of_mem_idempotents e.isIdempotent, Semigroup.IdempotentPoset.val_inf]
  have ha := star_mul_self_mem_idempotents a
  rw [mul_assoc, ← mul_assoc (star a), InverseSemigroup.comm_of_idempotent ha e.isIdempotent,
    ← mul_assoc e.val, e.isIdempotent.eq, InverseSemigroup.comm_of_idempotent e.isIdempotent ha]

/-- Range idempotent of `corestrictElem e a` is `e ⊓ ranIdem a`. -/
@[simp, grind =] theorem ranIdem_corestrictElem (e : Semigroup.IdempotentPoset S) (a : S) :
    ranIdem (corestrictElem e a) = e ⊓ ranIdem a := by
  ext; simp only [val_ranIdem, corestrictElem_def, star_mul,
    star_eq_self_of_mem_idempotents e.isIdempotent, Semigroup.IdempotentPoset.val_inf]
  rw [mul_assoc, ← mul_assoc a,
    InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents a) e.isIdempotent,
    ← mul_assoc e.val, e.isIdempotent.eq]

/-- Domain idempotent of `restrictElem a e` equals `e` when `e ≤ domIdem a`. -/
@[grind =] theorem domIdem_restrictElem_of_le {a : S} {e : Semigroup.IdempotentPoset S}
    (he : e ≤ domIdem a) : domIdem (restrictElem a e) = e := by
  rw [domIdem_restrictElem, inf_of_le_right he]

/-- Range idempotent of `corestrictElem e a` equals `e` when `e ≤ ranIdem a`. -/
@[grind =] theorem ranIdem_corestrictElem_of_le {a : S} {e : Semigroup.IdempotentPoset S}
    (he : e ≤ ranIdem a) : ranIdem (corestrictElem e a) = e := by
  rw [ranIdem_corestrictElem, inf_of_le_left he]

private lemma naturalLE_of_idempotent_le {e f : Semigroup.IdempotentPoset S} (hef : e ≤ f) :
    NaturalLE e.val f.val := by
  rw [naturalLE_iff, star_eq_self_of_mem_idempotents e.isIdempotent,
    (Semigroup.IdempotentPoset.le_iff.mp hef).2, e.isIdempotent.eq]

/-- Restriction is monotone in both arguments under `NaturalLE` and `≤`. -/
theorem restrictElem_mono {a b : S} {e f : Semigroup.IdempotentPoset S}
    (hab : NaturalLE a b) (hef : e ≤ f) : NaturalLE (restrictElem a e) (restrictElem b f) :=
  hab.mul_mono (naturalLE_of_idempotent_le hef)

/-- Corestriction is monotone in both arguments under `≤` and `NaturalLE`. -/
theorem corestrictElem_mono {e f : Semigroup.IdempotentPoset S} {a b : S}
    (hef : e ≤ f) (hab : NaturalLE a b) : NaturalLE (corestrictElem e a) (corestrictElem f b) :=
  (naturalLE_of_idempotent_le hef).mul_mono hab

/-- Uniqueness of restriction: for `e ≤ domIdem a`,
`b ≤ a ∧ domIdem b = e ↔ b = restrictElem a e`. -/
theorem restrictElem_unique_iff {a b : S} {e : Semigroup.IdempotentPoset S}
    (he : e ≤ domIdem a) :
    (NaturalLE b a ∧ domIdem b = e) ↔ b = restrictElem a e :=
  ⟨fun ⟨hba, hbd⟩ ↦ ((naturalLE_iff.mp hba).trans (mul_assoc a (star b) b)).trans <| by
      rw [← val_domIdem b, congrArg Semigroup.IdempotentPoset.val hbd]; rfl,
   fun h ↦ h ▸ ⟨restrictElem_le a e, domIdem_restrictElem_of_le he⟩⟩

/-- Uniqueness of corestriction: for `e ≤ ranIdem a`,
`b ≤ a ∧ ranIdem b = e ↔ b = corestrictElem e a`. -/
theorem corestrictElem_unique_iff {a b : S} {e : Semigroup.IdempotentPoset S}
    (he : e ≤ ranIdem a) :
    (NaturalLE b a ∧ ranIdem b = e) ↔ b = corestrictElem e a :=
  ⟨fun ⟨hba, hbr⟩ ↦ (((naturalLE_tfae b a).out 1 3).mp hba : b = b * star b * a).trans <| by
      rw [← val_ranIdem b, congrArg Semigroup.IdempotentPoset.val hbr]; rfl,
   fun h ↦ h ▸ ⟨corestrictElem_le e a, ranIdem_corestrictElem_of_le he⟩⟩

/-- Domain idempotent of a composable product `a * b` (when `domIdem a = ranIdem b`) is
`domIdem b`. -/
theorem domIdem_mul_of_dom_eq_ran {a b : S} (h : domIdem a = ranIdem b) :
    domIdem (a * b) = domIdem b := by
  ext; have hv : star a * a = b * star b := congrArg Semigroup.IdempotentPoset.val h
  simp only [val_domIdem, star_mul]
  calc star b * star a * (a * b) = star b * ((star a * a) * b) := by simp only [mul_assoc]
    _ = star b * b := by rw [hv, InverseSemigroup.mul_star_mul_self b]

/-- Range idempotent of a composable product `a * b` (when `domIdem a = ranIdem b`) is
`ranIdem a`. -/
theorem ranIdem_mul_of_dom_eq_ran {a b : S} (h : domIdem a = ranIdem b) :
    ranIdem (a * b) = ranIdem a := by
  ext; have hv : star a * a = b * star b := congrArg Semigroup.IdempotentPoset.val h
  simp only [val_ranIdem, star_mul]
  calc a * b * (star b * star a) = a * ((b * star b) * star a) := by simp only [mul_assoc]
    _ = a * star a := by rw [← hv, star_mul_self_mul_star a]

/-- **ESN pseudoproduct reconstruction**: every product $a b$ in $S$ decomposes as a composable
groupoid product `(restrictElem a e) * (corestrictElem e b)` with `e = domIdem a ⊓ ranIdem b`. -/
theorem esn_pseudoproduct_eq_mul (a b : S) :
    let e := domIdem a ⊓ ranIdem b
    a * b = restrictElem a e * corestrictElem e b := by
  intro e; rw [restrictElem_def, corestrictElem_def]
  change a * b = (a * ((star a * a) * (b * star b))) * (((star a * a) * (b * star b)) * b)
  calc a * b = (a * star a * a) * (b * star b * b) := by
        rw [InverseSemigroup.mul_star_mul_self a, InverseSemigroup.mul_star_mul_self b]
    _ = a * (((star a * a) * (b * star b)) * ((star a * a) * (b * star b))) * b := by
        rw [mem_idempotents_iff.mp (mul_mem_idempotents (star_mul_self_mem_idempotents a)
          (mul_star_self_mem_idempotents b))]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- Composability of the ESN pseudoproduct factors `(restrictElem a e)` and
`(corestrictElem e b)` at `e = domIdem a ⊓ ranIdem b`. -/
theorem esn_pseudoproduct_composable (a b : S) :
    let e := domIdem a ⊓ ranIdem b
    domIdem (restrictElem a e) = e ∧ e = ranIdem (corestrictElem e b) :=
  ⟨domIdem_restrictElem_of_le inf_le_left, (ranIdem_corestrictElem_of_le inf_le_right).symm⟩

end DomainRangeRestriction

/-! ### 2b. Ehresmann–Schein–Nambooripad (ESN) Inductive Groupoid Structure & Correspondence -/

section InductiveGroupoidStructure

/-- Universe-polymorphic **inductive groupoid** (Lawson 1998, Ch. 4): a carrier type equipped with
a partial order, inversion `inv`, domain/range identity projections `dom` and `ran`, restricted
multiplication on composable pairs `dom a = ran b`, a meet-semilattice on `{e // dom e = e}`,
and unique restriction and corestriction axioms. -/
structure InductiveGroupoid.{u} where
  /-- Underlying type of morphisms. -/
  carrier : Type u
  /-- Partial order on morphisms. -/
  partialOrder : PartialOrder carrier
  /-- Groupoid inversion. -/
  inv : carrier → carrier
  /-- Domain identity projection. -/
  dom : carrier → carrier
  /-- Range identity projection. -/
  ran : carrier → carrier
  /-- Restricted composition on composable pairs `dom a = ran b`. -/
  compMul : ∀ a b : carrier, dom a = ran b → carrier
  /-- `dom a` is an identity. -/
  dom_dom : ∀ a : carrier, dom (dom a) = dom a
  /-- `ran (dom a) = dom a`. -/
  ran_dom : ∀ a : carrier, ran (dom a) = dom a
  /-- `dom (ran a) = ran a`. -/
  dom_ran : ∀ a : carrier, dom (ran a) = ran a
  /-- `ran (ran a) = ran a`. -/
  ran_ran : ∀ a : carrier, ran (ran a) = ran a
  /-- Domain of a composable product. -/
  dom_compMul : ∀ {a b : carrier} (h : dom a = ran b), dom (compMul a b h) = dom b
  /-- Range of a composable product. -/
  ran_compMul : ∀ {a b : carrier} (h : dom a = ran b), ran (compMul a b h) = ran a
  /-- Associativity of restricted composition. -/
  compMul_assoc : ∀ {a b c : carrier} (hab : dom a = ran b) (hbc : dom b = ran c),
    compMul (compMul a b hab) c (by rw [dom_compMul hab, hbc]) =
      compMul a (compMul b c hbc) (by rw [hab, ran_compMul hbc])
  /-- Right identity law `a ∘ dom a = a`. -/
  compMul_dom : ∀ a : carrier, compMul a (dom a) (ran_dom a).symm = a
  /-- Left identity law `ran a ∘ a = a`. -/
  ran_compMul_self : ∀ a : carrier, compMul (ran a) a (dom_ran a) = a
  /-- Domain of `inv a` equals `ran a`. -/
  dom_inv : ∀ a : carrier, dom (inv a) = ran a
  /-- Range of `inv a` equals `dom a`. -/
  ran_inv : ∀ a : carrier, ran (inv a) = dom a
  /-- Inversion is involutive. -/
  inv_inv : ∀ a : carrier, inv (inv a) = a
  /-- Right inverse law `a ∘ inv a = ran a`. -/
  compMul_inv_self : ∀ a : carrier, compMul a (inv a) (ran_inv a).symm = ran a
  /-- Left inverse law `inv a ∘ a = dom a`. -/
  inv_compMul_self : ∀ a : carrier, compMul (inv a) a (dom_inv a) = dom a
  /-- Inversion is anti-multiplicative on composable pairs. -/
  inv_compMul : ∀ {a b : carrier} (h : dom a = ran b),
    inv (compMul a b h) = compMul (inv b) (inv a) (by rw [dom_inv, ran_inv, h])
  /-- Inversion is monotone (`OG1`). -/
  inv_mono : ∀ {a b : carrier}, partialOrder.le a b → partialOrder.le (inv a) (inv b)
  /-- Restricted composition is monotone on composable pairs (`OG2`). -/
  compMul_mono : ∀ {a₁ a₂ b₁ b₂ : carrier} (h₁ : dom a₁ = ran b₁) (h₂ : dom a₂ = ran b₂),
    partialOrder.le a₁ a₂ → partialOrder.le b₁ b₂ →
      partialOrder.le (compMul a₁ b₁ h₁) (compMul a₂ b₂ h₂)
  /-- Binary meet on the subtype of identities `{e : carrier // dom e = e}`. -/
  idemInf : {e : carrier // dom e = e} → {e : carrier // dom e = e} → {e : carrier // dom e = e}
  /-- `idemInf e f ≤ e`. -/
  idemInf_le_left : ∀ e f : {e : carrier // dom e = e}, partialOrder.le (idemInf e f).1 e.1
  /-- `idemInf e f ≤ f`. -/
  idemInf_le_right : ∀ e f : {e : carrier // dom e = e}, partialOrder.le (idemInf e f).1 f.1
  /-- Universal property of binary meet on identities. -/
  le_idemInf : ∀ e f g : {e : carrier // dom e = e},
    partialOrder.le g.1 e.1 → partialOrder.le g.1 f.1 → partialOrder.le g.1 (idemInf e f).1
  /-- Unique restriction axiom (`OG3`). -/
  existsUnique_restrict : ∀ (a e : carrier), dom e = e → partialOrder.le e (dom a) →
    ∃! b : carrier, partialOrder.le b a ∧ dom b = e
  /-- Unique corestriction axiom (`OG3'`). -/
  existsUnique_corestrict : ∀ (e a : carrier), dom e = e → partialOrder.le e (ran a) →
    ∃! b : carrier, partialOrder.le b a ∧ ran b = e

namespace InductiveGroupoid

/-- An element `e : I.carrier` is an *identity* of `I` if `I.dom e = e`. -/
abbrev IsIdentity.{u} (I : InductiveGroupoid.{u}) (e : I.carrier) : Prop := I.dom e = e

/-- Subtype of identities of an inductive groupoid `I`. -/
abbrev Identity.{u} (I : InductiveGroupoid.{u}) := {e : I.carrier // I.dom e = e}

/-- Scoped partial order on the carrier of an inductive groupoid `I`. -/
scoped instance instPartialOrderCarrier.{u} (I : InductiveGroupoid.{u}) :
    PartialOrder I.carrier := I.partialOrder

/-- The identities of an inductive groupoid form a meet-semilattice under the induced order. -/
@[instance_reducible]
def identitiesSemilattice.{u} (I : InductiveGroupoid.{u}) : SemilatticeInf I.Identity :=
  { @Subtype.partialOrder I.carrier I.partialOrder (fun e ↦ I.dom e = e) with
    inf := I.idemInf, inf_le_left := I.idemInf_le_left, inf_le_right := I.idemInf_le_right,
    le_inf := fun _ _ _ h₁ h₂ ↦ I.le_idemInf _ _ _ h₁ h₂ }

private lemma compMul_congr.{u} {I : InductiveGroupoid.{u}} {a₁ a₂ b₁ b₂ : I.carrier}
    (h₁ : I.dom a₁ = I.ran b₁) (h₂ : I.dom a₂ = I.ran b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    I.compMul a₁ b₁ h₁ = I.compMul a₂ b₂ h₂ := by subst ha hb; rfl

private lemma ran_eq_of_isIdentity.{u} {I : InductiveGroupoid.{u}} {e : I.carrier}
    (he : I.IsIdentity e) : I.ran e = e := by rw [← he, I.ran_dom]

private lemma dom_mono.{u} (I : InductiveGroupoid.{u}) {a b : I.carrier} (h : a ≤ b) :
    I.dom a ≤ I.dom b := by
  rw [← I.inv_compMul_self a, ← I.inv_compMul_self b]
  exact I.compMul_mono (I.dom_inv a) (I.dom_inv b) (I.inv_mono h) h

private lemma ran_mono.{u} (I : InductiveGroupoid.{u}) {a b : I.carrier} (h : a ≤ b) :
    I.ran a ≤ I.ran b := by
  rw [← I.compMul_inv_self a, ← I.compMul_inv_self b]
  exact I.compMul_mono (I.ran_inv a).symm (I.ran_inv b).symm h (I.inv_mono h)

/-- Unique restriction of `a` to an identity `e ≤ I.dom a` in an `InductiveGroupoid`. -/
noncomputable def restrict.{u} (I : InductiveGroupoid.{u}) (a e : I.carrier) (he : I.IsIdentity e)
    (hle : e ≤ I.dom a) : I.carrier := Classical.choose (I.existsUnique_restrict a e he hle)

/-- Restriction is bounded above by the original element. -/
theorem restrict_le.{u} (I : InductiveGroupoid.{u}) (a e : I.carrier) (he : I.IsIdentity e)
    (hle : e ≤ I.dom a) : I.restrict a e he hle ≤ a :=
  (Classical.choose_spec (I.existsUnique_restrict a e he hle)).1.1

/-- Domain of `I.restrict a e he hle` is `e`. -/
@[simp, grind =] theorem dom_restrict.{u} (I : InductiveGroupoid.{u}) (a e : I.carrier)
    (he : I.IsIdentity e) (hle : e ≤ I.dom a) : I.dom (I.restrict a e he hle) = e :=
  (Classical.choose_spec (I.existsUnique_restrict a e he hle)).1.2

/-- Uniqueness of restriction in an `InductiveGroupoid`. -/
theorem restrict_unique.{u} (I : InductiveGroupoid.{u}) {a b e : I.carrier} (he : I.IsIdentity e)
    (hle : e ≤ I.dom a) (hba : b ≤ a) (hbd : I.dom b = e) : b = I.restrict a e he hle :=
  (Classical.choose_spec (I.existsUnique_restrict a e he hle)).2 b ⟨hba, hbd⟩

/-- Unique corestriction of `a` to an identity `e ≤ I.ran a` in an `InductiveGroupoid`. -/
noncomputable def corestrict.{u} (I : InductiveGroupoid.{u}) (e a : I.carrier) (he : I.IsIdentity e)
    (hle : e ≤ I.ran a) : I.carrier := Classical.choose (I.existsUnique_corestrict e a he hle)

/-- Corestriction is bounded above by the original element. -/
theorem corestrict_le.{u} (I : InductiveGroupoid.{u}) (e a : I.carrier) (he : I.IsIdentity e)
    (hle : e ≤ I.ran a) : I.corestrict e a he hle ≤ a :=
  (Classical.choose_spec (I.existsUnique_corestrict e a he hle)).1.1

/-- Range of `I.corestrict e a he hle` is `e`. -/
@[simp, grind =] theorem ran_corestrict.{u} (I : InductiveGroupoid.{u}) (e a : I.carrier)
    (he : I.IsIdentity e) (hle : e ≤ I.ran a) : I.ran (I.corestrict e a he hle) = e :=
  (Classical.choose_spec (I.existsUnique_corestrict e a he hle)).1.2

/-- Uniqueness of corestriction in an `InductiveGroupoid`. -/
theorem corestrict_unique.{u} (I : InductiveGroupoid.{u}) {e a b : I.carrier} (he : I.IsIdentity e)
    (hle : e ≤ I.ran a) (hba : b ≤ a) (hbr : I.ran b = e) : b = I.corestrict e a he hle :=
  (Classical.choose_spec (I.existsUnique_corestrict e a he hle)).2 b ⟨hba, hbr⟩

private lemma inv_restrict.{u} (I : InductiveGroupoid.{u}) (a e : I.carrier) (he : I.IsIdentity e)
    (hle : e ≤ I.dom a) : I.inv (I.restrict a e he hle) =
      I.corestrict e (I.inv a) he (hle.trans_eq (I.ran_inv a).symm) :=
  I.corestrict_unique he _ (I.inv_mono (I.restrict_le a e he hle))
    (by rw [I.ran_inv, I.dom_restrict])

private lemma inv_corestrict.{u} (I : InductiveGroupoid.{u}) (e a : I.carrier) (he : I.IsIdentity e)
    (hle : e ≤ I.ran a) : I.inv (I.corestrict e a he hle) =
      I.restrict (I.inv a) e he (hle.trans_eq (I.dom_inv a).symm) :=
  I.restrict_unique he _ (I.inv_mono (I.corestrict_le e a he hle))
    (by rw [I.dom_inv, I.ran_corestrict])

private lemma restrict_of_isIdentity.{u} (I : InductiveGroupoid.{u}) {g e : I.carrier}
    (hg : I.IsIdentity g) (he : I.IsIdentity e) (hle : e ≤ I.dom g) :
    I.restrict g e he hle = e := (I.restrict_unique he hle (hg ▸ hle) he).symm

private lemma corestrict_of_isIdentity.{u} (I : InductiveGroupoid.{u}) {g e : I.carrier}
    (hg : I.IsIdentity g) (he : I.IsIdentity e) (hle : e ≤ I.ran g) :
    I.corestrict e g he hle = e :=
  (I.corestrict_unique he hle (ran_eq_of_isIdentity hg ▸ hle) (ran_eq_of_isIdentity he)).symm

private lemma restrict_compMul.{u} (I : InductiveGroupoid.{u}) {x y e : I.carrier}
    (hxy : I.dom x = I.ran y) (he : I.IsIdentity e) (hle : e ≤ I.dom (I.compMul x y hxy)) :
    let y' := I.restrict y e he (hle.trans_eq (I.dom_compMul hxy))
    let x' := I.restrict x (I.ran y') (I.dom_ran y')
      ((I.ran_mono (I.restrict_le y e he _)).trans_eq hxy.symm)
    I.restrict (I.compMul x y hxy) e he hle = I.compMul x' y' (I.dom_restrict x (I.ran y') _ _) :=
  (I.restrict_unique he hle (I.compMul_mono _ hxy (I.restrict_le x _ _ _) (I.restrict_le y _ _ _))
    (by rw [I.dom_compMul]; exact I.dom_restrict y e he _)).symm

private lemma corestrict_compMul.{u} (I : InductiveGroupoid.{u}) {x y e : I.carrier}
    (hxy : I.dom x = I.ran y) (he : I.IsIdentity e) (hle : e ≤ I.ran (I.compMul x y hxy)) :
    let x' := I.corestrict e x he (hle.trans_eq (I.ran_compMul hxy))
    let y' := I.corestrict (I.dom x') y (I.dom_dom x')
      ((I.dom_mono (I.corestrict_le e x he _)).trans_eq hxy)
    I.corestrict e (I.compMul x y hxy) he hle =
      I.compMul x' y' (I.ran_corestrict (I.dom x') y _ _).symm :=
  (I.corestrict_unique he hle (I.compMul_mono _ hxy (I.corestrict_le e x _ _)
    (I.corestrict_le _ y _ _)) (by rw [I.ran_compMul]; exact I.ran_corestrict e x he _)).symm

private lemma restrict_restrict_le.{u} (I : InductiveGroupoid.{u}) (a : I.carrier)
    {e₁ e₂ : I.Identity} (hle : e₁.1 ≤ I.dom a) (h21 : e₂.1 ≤ e₁.1) :
    I.restrict a e₂.1 e₂.2 (h21.trans hle) ≤ I.restrict a e₁.1 e₁.2 hle := by
  have hsub : I.restrict a e₂.1 e₂.2 (h21.trans hle) =
      I.restrict (I.restrict a e₁.1 e₁.2 hle) e₂.1 e₂.2 (by rw [I.dom_restrict]; exact h21) :=
    (I.restrict_unique e₂.2 (h21.trans hle) ((I.restrict_le _ e₂.1 e₂.2 _).trans
      (I.restrict_le a e₁.1 e₁.2 hle)) (I.dom_restrict _ e₂.1 e₂.2 _)).symm
  rw [hsub]; exact I.restrict_le _ e₂.1 e₂.2 _

private lemma ran_restrict_idemInf.{u} (I : InductiveGroupoid.{u}) (a : I.carrier)
    {e₁ e₂ : I.Identity} (hle₁ : e₁.1 ≤ I.dom a) (hle₂ : e₂.1 ≤ I.dom a) :
    I.ran (I.restrict a (I.idemInf e₁ e₂).1 (I.idemInf e₁ e₂).2
        ((I.idemInf_le_left e₁ e₂).trans hle₁)) =
      (I.idemInf ⟨I.ran (I.restrict a e₁.1 e₁.2 hle₁), I.dom_ran _⟩
        ⟨I.ran (I.restrict a e₂.1 e₂.2 hle₂), I.dom_ran _⟩).1 := by
  let m := I.idemInf e₁ e₂
  let r₁ : I.Identity := ⟨I.ran (I.restrict a e₁.1 e₁.2 hle₁), I.dom_ran _⟩
  let r₂ : I.Identity := ⟨I.ran (I.restrict a e₂.1 e₂.2 hle₂), I.dom_ran _⟩
  refine le_antisymm (I.le_idemInf r₁ r₂ ⟨I.ran (I.restrict a m.1 m.2 _), I.dom_ran _⟩
    (I.ran_mono (I.restrict_restrict_le a hle₁ (I.idemInf_le_left e₁ e₂)))
    (I.ran_mono (I.restrict_restrict_le a hle₂ (I.idemInf_le_right e₁ e₂)))) ?_
  let u := I.idemInf r₁ r₂
  have hu_ra : u.1 ≤ I.ran a :=
    (I.idemInf_le_left r₁ r₂).trans (I.ran_mono (I.restrict_le a e₁.1 e₁.2 hle₁))
  let y := I.corestrict u.1 a u.2 hu_ra
  have hdy : ∀ (e : I.Identity) (hle : e.1 ≤ I.dom a),
      u.1 ≤ I.ran (I.restrict a e.1 e.2 hle) → I.dom y ≤ e.1 := fun e hle hue ↦ by
    have hy_eq : y = I.corestrict u.1 (I.restrict a e.1 e.2 hle) u.2 hue :=
      (I.corestrict_unique u.2 hu_ra ((I.corestrict_le u.1 _ u.2 hue).trans
        (I.restrict_le a e.1 e.2 hle)) (I.ran_corestrict u.1 _ u.2 hue)).symm
    rw [hy_eq]; simpa only [I.dom_restrict] using I.dom_mono (I.corestrict_le u.1 _ u.2 hue)
  have hdy_m : I.dom y ≤ m.1 := I.le_idemInf e₁ e₂ ⟨I.dom y, I.dom_dom y⟩
    (hdy e₁ hle₁ (I.idemInf_le_left r₁ r₂)) (hdy e₂ hle₂ (I.idemInf_le_right r₁ r₂))
  have hy_res : y = I.restrict a (I.dom y) (I.dom_dom y)
      (I.dom_mono (I.corestrict_le u.1 a u.2 _)) :=
    I.restrict_unique (I.dom_dom y) _ (I.corestrict_le u.1 a u.2 _) rfl
  have hle_m : y ≤ I.restrict a m.1 m.2 ((I.idemInf_le_left e₁ e₂).trans hle₁) := by
    rw [hy_res]; exact I.restrict_restrict_le a (e₂ := ⟨I.dom y, I.dom_dom y⟩)
      ((I.idemInf_le_left e₁ e₂).trans hle₁) hdy_m
  simpa only [y, I.ran_corestrict] using I.ran_mono hle_m

/-- Pseudoproduct $a \otimes b = (a|_e) \circ ({}_e|b)$ where $e = d(a) \sqcap r(b)$. -/
noncomputable def pseudoproduct.{u} (I : InductiveGroupoid.{u}) (a b : I.carrier) : I.carrier :=
  let e := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran b, I.dom_ran b⟩
  I.compMul (I.restrict a e.1 e.2 (I.idemInf_le_left _ _))
    (I.corestrict e.1 b e.2 (I.idemInf_le_right _ _)) (by rw [I.dom_restrict, I.ran_corestrict])

/-- On composable pairs `I.dom a = I.ran b`, the pseudoproduct coincides with `I.compMul`. -/
theorem pseudoproduct_eq_compMul.{u} (I : InductiveGroupoid.{u}) {a b : I.carrier}
    (hab : I.dom a = I.ran b) : I.pseudoproduct a b = I.compMul a b hab := by
  let ea : I.Identity := ⟨I.dom a, I.dom_dom a⟩; let eb : I.Identity := ⟨I.ran b, I.dom_ran b⟩
  have heq : (I.idemInf ea eb).1 = ea.1 := congrArg Subtype.val <|
    le_antisymm (I.idemInf_le_left ea eb) (I.le_idemInf ea eb _ le_rfl hab.le)
  exact compMul_congr _ hab
    ((I.restrict_unique (I.idemInf ea eb).2 (I.idemInf_le_left ea eb) le_rfl heq.symm).symm)
    ((I.corestrict_unique (I.idemInf ea eb).2 (I.idemInf_le_right ea eb) le_rfl
      (hab.symm.trans heq.symm)).symm)

/-- Inversion is anti-multiplicative with respect to `pseudoproduct`. -/
theorem inv_pseudoproduct.{u} (I : InductiveGroupoid.{u}) (a b : I.carrier) :
    I.inv (I.pseudoproduct a b) = I.pseudoproduct (I.inv b) (I.inv a) := by
  let e1 := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran b, I.dom_ran b⟩
  let e2 := I.idemInf ⟨I.dom (I.inv b), I.dom_dom _⟩ ⟨I.ran (I.inv a), I.dom_ran _⟩
  have he : e1.1 = e2.1 := le_antisymm
    (I.le_idemInf _ _ e1 ((I.idemInf_le_right _ _).trans_eq (I.dom_inv b).symm)
      ((I.idemInf_le_left _ _).trans_eq (I.ran_inv a).symm))
    (I.le_idemInf _ _ e2 ((I.idemInf_le_right _ _).trans_eq (I.ran_inv a))
      ((I.idemInf_le_left _ _).trans_eq (I.dom_inv b)))
  rw [pseudoproduct, I.inv_compMul, pseudoproduct]
  exact compMul_congr _ _
    (I.restrict_unique e2.2 (I.idemInf_le_left _ _)
      (by rw [I.inv_corestrict]; exact I.restrict_le _ _ _ _)
      (by rw [I.dom_inv, I.ran_corestrict]; exact he))
    (I.corestrict_unique e2.2 (I.idemInf_le_right _ _)
      (by rw [I.inv_restrict]; exact I.corestrict_le _ _ _ _)
      (by rw [I.ran_inv, I.dom_restrict]; exact he))

/-- Associativity of the pseudoproduct in any `InductiveGroupoid`. -/
theorem pseudoproduct_assoc.{u} (I : InductiveGroupoid.{u}) (x y z : I.carrier) :
    I.pseudoproduct (I.pseudoproduct x y) z = I.pseudoproduct x (I.pseudoproduct y z) := by
  let e₁ := I.idemInf ⟨I.dom x, I.dom_dom x⟩ ⟨I.ran y, I.dom_ran y⟩
  let e₂ := I.idemInf ⟨I.dom y, I.dom_dom y⟩ ⟨I.ran z, I.dom_ran z⟩
  let x₁ := I.restrict x e₁.1 e₁.2 (I.idemInf_le_left _ _)
  let y₁ := I.corestrict e₁.1 y e₁.2 (I.idemInf_le_right _ _)
  let y₂ := I.restrict y e₂.1 e₂.2 (I.idemInf_le_left _ _)
  let z₂ := I.corestrict e₂.1 z e₂.2 (I.idemInf_le_right _ _)
  let u := I.idemInf ⟨I.dom (I.pseudoproduct x y), I.dom_dom _⟩ ⟨I.ran z, I.dom_ran z⟩
  have hdom_xy : I.dom (I.pseudoproduct x y) = I.dom y₁ := I.dom_compMul _
  have hran_yz : I.ran (I.pseudoproduct y z) = I.ran y₂ := I.ran_compMul _
  have hu_dxy : u.1 ≤ I.dom (I.pseudoproduct x y) := I.idemInf_le_left _ _
  have hu_dy₁ : u.1 ≤ I.dom y₁ := hu_dxy.trans_eq hdom_xy
  have hu_dy : u.1 ≤ I.dom y := hu_dy₁.trans (I.dom_mono (I.corestrict_le _ y _ _))
  have hu_eq : u = I.idemInf ⟨I.dom y₁, I.dom_dom y₁⟩ e₂ := le_antisymm
    (I.le_idemInf _ e₂ u hu_dy₁ (I.le_idemInf _ _ u hu_dy (I.idemInf_le_right _ _)))
    (I.le_idemInf _ _ _ ((I.idemInf_le_left _ e₂).trans_eq hdom_xy.symm)
      ((I.idemInf_le_right _ e₂).trans (I.idemInf_le_right _ _)))
  let b := I.restrict y u.1 u.2 hu_dy; let v : I.Identity := ⟨I.ran b, I.dom_ran b⟩
  have hv_inf : v = I.idemInf e₁ ⟨I.ran y₂, I.dom_ran y₂⟩ := by
    have h1 := I.ran_restrict_idemInf y (e₁ := ⟨I.dom y₁, I.dom_dom y₁⟩) (e₂ := e₂)
      (I.dom_mono (I.corestrict_le e₁.1 y e₁.2 _)) (I.idemInf_le_left ⟨I.dom y, I.dom_dom y⟩ _)
    have hleft : I.ran (I.restrict y (I.dom y₁) (I.dom_dom y₁)
        (I.dom_mono (I.corestrict_le e₁.1 y e₁.2 _))) = e₁.1 := by
      rw [← I.restrict_unique (I.dom_dom _) (I.dom_mono (I.corestrict_le e₁.1 y e₁.2 _))
        (I.corestrict_le e₁.1 y e₁.2 _) rfl, I.ran_corestrict]
    have hcongr : b = I.restrict y (I.idemInf ⟨I.dom y₁, I.dom_dom y₁⟩ e₂).1 (I.idemInf _ _).2
        ((I.idemInf_le_left _ _).trans (I.dom_mono (I.corestrict_le e₁.1 y e₁.2 _))) :=
      I.restrict_unique (I.idemInf _ _).2 _ (I.restrict_le y u.1 u.2 hu_dy)
        (by rw [I.dom_restrict]; exact congrArg Subtype.val hu_eq)
    apply Subtype.ext; change I.ran b = _; rw [hcongr, h1]
    exact le_antisymm (I.le_idemInf e₁ ⟨I.ran y₂, I.dom_ran y₂⟩ _
        ((I.idemInf_le_left _ _).trans_eq hleft) (I.idemInf_le_right _ _))
      (I.le_idemInf _ ⟨I.ran y₂, I.dom_ran y₂⟩ _
        ((I.idemInf_le_left e₁ _).trans_eq hleft.symm) (I.idemInf_le_right e₁ _))
  let w := I.idemInf ⟨I.dom x, I.dom_dom x⟩ ⟨I.ran (I.pseudoproduct y z), I.dom_ran _⟩
  have hw_dx : w.1 ≤ I.dom x := I.idemInf_le_left _ _
  have hw_ryz : w.1 ≤ I.ran (I.pseudoproduct y z) := I.idemInf_le_right _ _
  have hw_ry₂ : w.1 ≤ I.ran y₂ := hw_ryz.trans_eq hran_yz
  have hw_v : w = v := hv_inf.symm ▸ le_antisymm
    (I.le_idemInf e₁ ⟨I.ran y₂, I.dom_ran y₂⟩ w (I.le_idemInf _ _ w hw_dx
      (hw_ry₂.trans (I.ran_mono (I.restrict_le y e₂.1 e₂.2 _)))) hw_ry₂)
    (I.le_idemInf _ _ _ ((I.idemInf_le_left e₁ _).trans (I.idemInf_le_left _ _))
      ((I.idemInf_le_right e₁ ⟨I.ran y₂, I.dom_ran y₂⟩).trans_eq hran_yz.symm))
  let a := I.restrict x v.1 v.2 ((congrArg Subtype.val hw_v) ▸ hw_dx)
  let c := I.corestrict u.1 z u.2 (I.idemInf_le_right _ _)
  have hab : I.dom a = I.ran b := I.dom_restrict x v.1 v.2 _
  have hbc : I.dom b = I.ran c :=
    (I.dom_restrict y u.1 u.2 hu_dy).trans (I.ran_corestrict u.1 z u.2 _).symm
  have hLHS : I.restrict (I.pseudoproduct x y) u.1 u.2 hu_dxy = I.compMul a b hab := by
    have hb_eq : I.restrict y₁ u.1 u.2 hu_dy₁ = b := I.restrict_unique u.2 hu_dy
      ((I.restrict_le y₁ u.1 u.2 hu_dy₁).trans (I.corestrict_le e₁.1 y e₁.2 _))
      (I.dom_restrict y₁ u.1 u.2 hu_dy₁)
    have hrx₁ : I.ran (I.restrict y₁ u.1 u.2 hu_dy₁) ≤ I.dom x₁ :=
      (I.ran_mono (I.restrict_le y₁ u.1 u.2 hu_dy₁)).trans_eq
        (by rw [I.dom_restrict, I.ran_corestrict])
    exact (I.restrict_compMul (by rw [I.dom_restrict, I.ran_corestrict]) u.2 hu_dxy).trans
      (compMul_congr _ hab (I.restrict_unique v.2 ((congrArg Subtype.val hw_v) ▸ hw_dx)
        ((I.restrict_le x₁ _ (I.dom_ran _) hrx₁).trans (I.restrict_le x e₁.1 e₁.2 _))
        (by rw [I.dom_restrict, hb_eq])) hb_eq)
  have hRHS : I.corestrict w.1 (I.pseudoproduct y z) w.2 hw_ryz = I.compMul b c hbc := by
    have hb_eq : I.corestrict w.1 y₂ w.2 hw_ry₂ = b :=
      (I.corestrict_unique v.2 (I.ran_mono (I.restrict_le y u.1 u.2 hu_dy))
        ((I.corestrict_le w.1 y₂ w.2 _).trans (I.restrict_le y e₂.1 e₂.2 _))
        (by rw [I.ran_corestrict, hw_v])).trans
        ((I.corestrict_unique (I.dom_ran _) (I.ran_mono (I.restrict_le y u.1 u.2 hu_dy))
          (I.restrict_le y u.1 u.2 hu_dy) rfl).symm)
    have hdz₂ : I.dom (I.corestrict w.1 y₂ w.2 hw_ry₂) ≤ I.ran z₂ :=
      (I.dom_mono (I.corestrict_le w.1 y₂ w.2 hw_ry₂)).trans_eq
        (by rw [I.dom_restrict, I.ran_corestrict])
    exact (I.corestrict_compMul (by rw [I.dom_restrict, I.ran_corestrict]) w.2 hw_ryz).trans
      (compMul_congr _ hbc hb_eq (I.corestrict_unique u.2 (I.idemInf_le_right _ _)
        ((I.corestrict_le (I.dom (I.corestrict w.1 y₂ w.2 hw_ry₂)) z₂ (I.dom_dom _) hdz₂).trans
          (I.corestrict_le e₂.1 z e₂.2 _)) (by rw [I.ran_corestrict, hb_eq, I.dom_restrict])))
  have ha_rhs : I.restrict x w.1 w.2 hw_dx = a :=
    I.restrict_unique v.2 _ (I.restrict_le x w.1 w.2 hw_dx) (by rw [I.dom_restrict, hw_v])
  calc I.pseudoproduct (I.pseudoproduct x y) z =
        I.compMul (I.compMul a b hab) c (by rw [I.dom_compMul hab, hbc]) :=
        compMul_congr _ _ hLHS rfl
    _ = I.compMul a (I.compMul b c hbc) (by rw [hab, I.ran_compMul hbc]) := I.compMul_assoc hab hbc
    _ = I.pseudoproduct x (I.pseudoproduct y z) := (compMul_congr _ _ ha_rhs hRHS).symm

/-- On two identities `e, f`, `pseudoproduct e f` equals their meet
`(I.idemInf ⟨e, he⟩ ⟨f, hf⟩).1`. -/
theorem pseudoproduct_of_isIdentity.{u} (I : InductiveGroupoid.{u}) {e f : I.carrier}
    (he : I.IsIdentity e) (hf : I.IsIdentity f) :
    I.pseudoproduct e f = (I.idemInf ⟨e, he⟩ ⟨f, hf⟩).1 := by
  let m := I.idemInf ⟨e, he⟩ ⟨f, hf⟩
  let m' := I.idemInf ⟨I.dom e, I.dom_dom e⟩ ⟨I.ran f, I.dom_ran f⟩
  have hm' : m'.1 = m.1 := le_antisymm
    (I.le_idemInf _ _ m' ((I.idemInf_le_left _ _).trans_eq he)
      ((I.idemInf_le_right _ _).trans_eq (ran_eq_of_isIdentity hf)))
    (I.le_idemInf _ _ m ((I.idemInf_le_left _ _).trans_eq he.symm)
      ((I.idemInf_le_right _ _).trans_eq (ran_eq_of_isIdentity hf).symm))
  rw [pseudoproduct]
  exact ((compMul_congr _ (by rw [m.2, ran_eq_of_isIdentity m.2])
    ((I.restrict_of_isIdentity he m'.2 (I.idemInf_le_left _ _)).trans hm')
    ((I.corestrict_of_isIdentity hf m'.2 (I.idemInf_le_right _ _)).trans hm')).trans
    (compMul_congr _ (I.dom_ran m.1) (ran_eq_of_isIdentity m.2).symm rfl)).trans
    (I.ran_compMul_self m.1)

/-- An element is idempotent under `pseudoproduct` iff it is an identity of `I`. -/
theorem pseudoproduct_self_eq_iff.{u} (I : InductiveGroupoid.{u}) {a : I.carrier} :
    I.pseudoproduct a a = a ↔ I.IsIdentity a := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ (I.pseudoproduct_of_isIdentity ha ha).trans <| le_antisymm
    (I.idemInf_le_left ⟨a, ha⟩ ⟨a, ha⟩) (I.le_idemInf ⟨a, ha⟩ ⟨a, ha⟩ ⟨a, ha⟩ le_rfl le_rfl)⟩
  let e := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran a, I.dom_ran a⟩
  have hel := I.idemInf_le_left ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran a, I.dom_ran a⟩
  have her := I.idemInf_le_right ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran a, I.dom_ran a⟩
  have hce : I.dom (I.restrict a e.1 e.2 hel) = I.ran (I.corestrict e.1 a e.2 her) := by
    rw [I.dom_restrict, I.ran_corestrict]
  have ha_res : I.restrict a e.1 e.2 hel = a :=
    (I.corestrict_unique (I.dom_ran a) le_rfl (I.restrict_le a e.1 e.2 hel)
      (by rw [← I.ran_compMul hce]; exact congrArg I.ran ha)).trans
      (I.corestrict_unique (I.dom_ran a) le_rfl le_rfl rfl).symm
  have ha_cor : I.corestrict e.1 a e.2 her = a :=
    (I.restrict_unique (I.dom_dom a) le_rfl (I.corestrict_le e.1 a e.2 her)
      (by rw [← I.dom_compMul hce]; exact congrArg I.dom ha)).trans
      (I.restrict_unique (I.dom_dom a) le_rfl le_rfl rfl).symm
  have hcomp : I.dom a = I.ran a :=
    ((congrArg I.dom ha_res.symm).trans (I.dom_restrict a e.1 e.2 _)).trans
      ((I.ran_corestrict e.1 a e.2 _).symm.trans (congrArg I.ran ha_cor))
  rw [I.pseudoproduct_eq_compMul hcomp] at ha
  have h_eq : a = I.ran a := calc
    a = I.compMul a (I.dom a) (I.ran_dom a).symm := (I.compMul_dom a).symm
    _ = I.compMul a (I.compMul a (I.inv a) (I.ran_inv a).symm) (by rw [I.ran_compMul, hcomp]) :=
        compMul_congr _ _ rfl (hcomp.trans (I.compMul_inv_self a).symm)
    _ = I.compMul (I.compMul a a hcomp) (I.inv a) (by rw [I.dom_compMul, I.ran_inv, hcomp]) :=
        (I.compMul_assoc hcomp (I.ran_inv a).symm).symm
    _ = I.ran a := (compMul_congr _ _ ha rfl).trans (I.compMul_inv_self a)
  change I.dom a = a; rw [h_eq, I.dom_ran]

/-- `(a ⊗ a⁻¹) ⊗ a = a` in every inductive groupoid. -/
theorem pseudoproduct_inv_pseudoproduct.{u} (I : InductiveGroupoid.{u}) (a : I.carrier) :
    I.pseudoproduct (I.pseudoproduct a (I.inv a)) a = a := by
  rw [I.pseudoproduct_eq_compMul (I.ran_inv a).symm, I.compMul_inv_self a,
    I.pseudoproduct_eq_compMul (I.dom_ran a), I.ran_compMul_self a]

/-- Right pseudoproduct with an identity `e` is restriction to `dom a ⊓ e`. -/
theorem pseudoproduct_of_right_isIdentity.{u} (I : InductiveGroupoid.{u}) (a : I.carrier)
    {e : I.carrier} (he : I.IsIdentity e) :
    I.pseudoproduct a e =
      I.restrict a (I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨e, he⟩).1
        (I.idemInf _ _).2 (I.idemInf_le_left _ _) := by
  let m := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨e, he⟩
  let m' := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran e, I.dom_ran e⟩
  have hm : m'.1 = m.1 := le_antisymm
    (I.le_idemInf _ _ m' (I.idemInf_le_left _ _)
      ((I.idemInf_le_right _ _).trans_eq (ran_eq_of_isIdentity he)))
    (I.le_idemInf _ _ m (I.idemInf_le_left _ _)
      ((I.idemInf_le_right _ _).trans_eq (ran_eq_of_isIdentity he).symm))
  let a' := I.restrict a m'.1 m'.2 (I.idemInf_le_left _ _)
  have hmul : I.pseudoproduct a e = a' :=
    ((compMul_congr _ (by rw [I.dom_restrict, ran_eq_of_isIdentity m'.2]) rfl
      (I.corestrict_of_isIdentity he m'.2 (I.idemInf_le_right _ _))).trans
      (compMul_congr _ (I.ran_dom a').symm rfl (I.dom_restrict a m'.1 m'.2 _).symm)).trans
      (I.compMul_dom a')
  exact hmul.trans (I.restrict_unique m.2 (I.idemInf_le_left _ _) (I.restrict_le a m'.1 m'.2 _)
    (by rw [I.dom_restrict, hm]))

/-- **ESN inverse semigroup construction**: every inductive groupoid `I` yields an inverse semigroup
on `I.carrier` with multiplication `I.pseudoproduct` and involution `I.inv`. -/
@[instance_reducible]
noncomputable def toInverseSemigroup.{u} (I : InductiveGroupoid.{u}) :
    InverseSemigroup I.carrier where
  mul := I.pseudoproduct; mul_assoc := I.pseudoproduct_assoc
  star := I.inv; star_involutive := I.inv_inv; star_mul := I.inv_pseudoproduct
  mul_star_mul_self := I.pseudoproduct_inv_pseudoproduct
  comm_of_idempotent {e f} he hf := by
    have he' := I.pseudoproduct_self_eq_iff.mp he; have hf' := I.pseudoproduct_self_eq_iff.mp hf
    change I.pseudoproduct e f = I.pseudoproduct f e
    rw [I.pseudoproduct_of_isIdentity he' hf', I.pseudoproduct_of_isIdentity hf' he']
    exact congrArg Subtype.val <| le_antisymm
      (I.le_idemInf ⟨f, hf'⟩ ⟨e, he'⟩ _ (I.idemInf_le_right _ _) (I.idemInf_le_left _ _))
      (I.le_idemInf ⟨e, he'⟩ ⟨f, hf'⟩ _ (I.idemInf_le_right _ _) (I.idemInf_le_left _ _))

/-- The natural partial order of `I.toInverseSemigroup` agrees with `I.partialOrder.le`. -/
theorem naturalLE_toInverseSemigroup_iff.{u} (I : InductiveGroupoid.{u}) {a b : I.carrier} :
    @NaturalLE I.carrier I.toInverseSemigroup a b ↔ I.partialOrder.le a b := by
  let _ : InverseSemigroup I.carrier := I.toInverseSemigroup
  rw [naturalLE_iff]
  have hprod : b * star a * a = I.pseudoproduct b (I.dom a) := by
    change I.pseudoproduct (I.pseudoproduct b (I.inv a)) a = _
    rw [I.pseudoproduct_assoc, I.pseudoproduct_eq_compMul (I.dom_inv a), I.inv_compMul_self]
  rw [hprod, I.pseudoproduct_of_right_isIdentity b (I.dom_dom a)]
  refine ⟨fun ha ↦ ha ▸ I.restrict_le b _ _ _, fun hab ↦ I.restrict_unique _ _ hab <|
    (le_antisymm (I.idemInf_le_right _ _) (I.le_idemInf ⟨I.dom b, I.dom_dom b⟩
      ⟨I.dom a, I.dom_dom a⟩ ⟨I.dom a, I.dom_dom a⟩ (I.dom_mono hab) le_rfl)).symm⟩

end InductiveGroupoid

/-- Scoped `InverseSemigroup` instance on `I.carrier` from
`InductiveGroupoid.toInverseSemigroup`. -/
noncomputable scoped instance instInverseSemigroupCarrier.{u} (I : InductiveGroupoid.{u}) :
    InverseSemigroup I.carrier := I.toInverseSemigroup

/-- Carrier wrapper for the inductive groupoid associated to an inverse semigroup `S`, avoiding
any typeclass diamond between `[InverseSemigroup S]` and `I.toInverseSemigroup`. -/
@[ext] structure ESNCarrier.{u} (S : Type u) : Type u where
  /-- Underlying element of `S`. -/
  val : S

/-- Partial order on `ESNCarrier S` induced by `NaturalLE` on `S`. -/
@[instance_reducible]
def esnCarrierPartialOrder.{u} (S : Type u) [InverseSemigroup S] :
    PartialOrder (ESNCarrier S) where
  le a b := NaturalLE a.val b.val; le_refl a := NaturalLE.refl a.val
  le_trans _ _ _ := NaturalLE.trans; le_antisymm _ _ h1 h2 := ESNCarrier.ext (h1.antisymm h2)

private lemma esn_mem_idempotents.{u} {S : Type u} [InverseSemigroup S] {e : ESNCarrier S}
    (he : ⟨star e.val * e.val⟩ = e) : e.val ∈ idempotents S := by
  simpa only [← mem_idempotents_iff] using
    (congrArg ESNCarrier.val he).symm ▸ star_mul_self_mem_idempotents e.val

private lemma esn_le_domIdem.{u} {S : Type u} [InverseSemigroup S] {e a : S}
    (he : e ∈ idempotents S) (hle : NaturalLE e (star a * a)) :
    (⟨e, he⟩ : Semigroup.IdempotentPoset S) ≤ domIdem a := by
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left, val_domIdem]
  have h1 := naturalLE_iff.mp hle
  rwa [star_eq_self_of_mem_idempotents he, mul_assoc, mem_idempotents_iff.mp he,
    InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents a) he, eq_comm] at h1

private lemma esn_le_ranIdem.{u} {S : Type u} [InverseSemigroup S] {e a : S}
    (he : e ∈ idempotents S) (hle : NaturalLE e (a * star a)) :
    (⟨e, he⟩ : Semigroup.IdempotentPoset S) ≤ ranIdem a := by
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left, val_ranIdem]
  have h1 := naturalLE_iff.mp hle
  rwa [star_eq_self_of_mem_idempotents he, mul_assoc, mem_idempotents_iff.mp he,
    InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents a) he, eq_comm] at h1

/-- **ESN inductive groupoid construction**: every inverse semigroup $S$ yields an
`InductiveGroupoid.{u}` on `ESNCarrier S` with natural partial order, `inv = star`,
`dom a = star a * a`, `ran a = a * star a`, and restricted multiplication on `dom a = ran b`. -/
noncomputable def toInductiveGroupoid.{u} (S : Type u) [InverseSemigroup S] :
    InductiveGroupoid.{u} where
  carrier := ESNCarrier S; partialOrder := esnCarrierPartialOrder S
  inv a := ⟨star a.val⟩; dom a := ⟨star a.val * a.val⟩; ran a := ⟨a.val * star a.val⟩
  compMul a b _ := ⟨a.val * b.val⟩
  dom_dom a := ESNCarrier.ext <| by
    dsimp only; rw [star_mul, star_star, mul_assoc, ← mul_assoc a.val, mul_star_mul_self]
  ran_dom a := ESNCarrier.ext <| by
    dsimp only; rw [star_mul, star_star, mul_assoc, ← mul_assoc a.val, mul_star_mul_self]
  dom_ran a := ESNCarrier.ext <| by
    dsimp only
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star a.val), star_mul_self_mul_star]
  ran_ran a := ESNCarrier.ext <| by
    dsimp only
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star a.val), star_mul_self_mul_star]
  dom_compMul hab := ESNCarrier.ext <| congrArg Semigroup.IdempotentPoset.val
    (domIdem_mul_of_dom_eq_ran (Semigroup.IdempotentPoset.ext (congrArg ESNCarrier.val hab)))
  ran_compMul hab := ESNCarrier.ext <| congrArg Semigroup.IdempotentPoset.val
    (ranIdem_mul_of_dom_eq_ran (Semigroup.IdempotentPoset.ext (congrArg ESNCarrier.val hab)))
  compMul_assoc _ _ := ESNCarrier.ext (mul_assoc _ _ _)
  compMul_dom a := ESNCarrier.ext <| by dsimp only; rw [← mul_assoc, mul_star_mul_self]
  ran_compMul_self a := ESNCarrier.ext (mul_star_mul_self a.val)
  dom_inv a := ESNCarrier.ext (by dsimp only; rw [star_star])
  ran_inv a := ESNCarrier.ext (by dsimp only; rw [star_star])
  inv_inv a := ESNCarrier.ext (star_star a.val)
  compMul_inv_self _ := rfl; inv_compMul_self _ := rfl
  inv_compMul _ := ESNCarrier.ext (star_mul _ _); inv_mono h := NaturalLE.star_mono h
  compMul_mono _ _ ha hb := NaturalLE.mul_mono ha hb
  idemInf e f := ⟨⟨e.1.val * f.1.val⟩, by
    have hef := mul_mem_idempotents (esn_mem_idempotents e.2) (esn_mem_idempotents f.2)
    dsimp only; rw [star_eq_self_of_mem_idempotents hef, mem_idempotents_iff.mp hef]⟩
  idemInf_le_left e f :=
    (exists_mul_idempotent_iff _ e.1.val).mp ⟨f.1.val, esn_mem_idempotents f.2, rfl⟩
  idemInf_le_right e f :=
    (exists_idempotent_mul_iff _ f.1.val).mp ⟨e.1.val, esn_mem_idempotents e.2, rfl⟩
  le_idemInf _ _ g hge hgf := by
    change NaturalLE g.1.val _; simpa only [mem_idempotents_iff.mp (esn_mem_idempotents g.2)]
      using hge.mul_mono hgf
  existsUnique_restrict a e he hle := by
    have he_i := esn_mem_idempotents he; have hle' := esn_le_domIdem he_i hle
    exact ⟨⟨restrictElem a.val ⟨e.val, he_i⟩⟩, ⟨restrictElem_le a.val _, ESNCarrier.ext
        (congrArg Semigroup.IdempotentPoset.val (domIdem_restrictElem_of_le hle'))⟩,
      fun b ⟨hba, hbd⟩ ↦ ESNCarrier.ext ((restrictElem_unique_iff hle').mp
        ⟨hba, Semigroup.IdempotentPoset.ext (congrArg ESNCarrier.val hbd)⟩)⟩
  existsUnique_corestrict e a he hle := by
    have he_i := esn_mem_idempotents he; have hle' := esn_le_ranIdem he_i hle
    exact ⟨⟨corestrictElem ⟨e.val, he_i⟩ a.val⟩, ⟨corestrictElem_le _ a.val, ESNCarrier.ext
        (congrArg Semigroup.IdempotentPoset.val (ranIdem_corestrictElem_of_le hle'))⟩,
      fun b ⟨hba, hbr⟩ ↦ ESNCarrier.ext ((corestrictElem_unique_iff hle').mp
        ⟨hba, Semigroup.IdempotentPoset.ext (congrArg ESNCarrier.val hbr)⟩)⟩

open scoped PaperLib.GroupTheory.InverseWreathCohom in
/-- **ESN round-trip semigroup isomorphism**: for any inverse semigroup $S$, `S` is multiplicatively
isomorphic to `(toInductiveGroupoid S).carrier` endowed with the pseudoproduct multiplication of
`InductiveGroupoid.toInverseSemigroup`. -/
noncomputable def esnRoundTripEquiv.{u} (S : Type u) [InverseSemigroup S] :
    S ≃* (toInductiveGroupoid S).carrier where
  toFun s := ⟨s⟩; invFun x := x.val; left_inv _ := rfl; right_inv _ := rfl
  map_mul' a b := by
    let I := toInductiveGroupoid S
    let e := I.idemInf ⟨I.dom ⟨a⟩, I.dom_dom ⟨a⟩⟩ ⟨I.ran ⟨b⟩, I.dom_ran ⟨b⟩⟩
    have he_i : e.1.val ∈ idempotents S := esn_mem_idempotents e.2
    let a' := I.restrict ⟨a⟩ e.1 e.2 (I.idemInf_le_left _ _)
    let b' := I.corestrict e.1 ⟨b⟩ e.2 (I.idemInf_le_right _ _)
    have ha' : a' = ⟨a * e.1.val⟩ := ESNCarrier.ext <|
      (restrictElem_unique_iff (esn_le_domIdem he_i (I.idemInf_le_left _ _))).mp
        ⟨I.restrict_le ⟨a⟩ e.1 e.2 _,
          Semigroup.IdempotentPoset.ext (congrArg ESNCarrier.val (I.dom_restrict ⟨a⟩ e.1 e.2 _))⟩
    have hb' : b' = ⟨e.1.val * b⟩ := ESNCarrier.ext <|
      (corestrictElem_unique_iff (esn_le_ranIdem he_i (I.idemInf_le_right _ _))).mp
        ⟨I.corestrict_le e.1 ⟨b⟩ e.2 _,
          Semigroup.IdempotentPoset.ext (congrArg ESNCarrier.val (I.ran_corestrict e.1 ⟨b⟩ e.2 _))⟩
    have hcomp : I.dom a' = I.ran b' :=
      (I.dom_restrict ⟨a⟩ e.1 e.2 _).trans (I.ran_corestrict e.1 ⟨b⟩ e.2 _).symm
    change (⟨a * b⟩ : ESNCarrier S) = I.compMul a' b' hcomp
    rw [InductiveGroupoid.compMul_congr hcomp (ha' ▸ hb' ▸ hcomp) ha' hb']
    exact ESNCarrier.ext (esn_pseudoproduct_eq_mul a b)

end InductiveGroupoidStructure

/-! ### 3. Munn's Congruence and Munn's Theorem -/

section MunnCongruenceAndTheorem

/-- **Munn's congruence relation** $\mu$: $a \mathrel{\mu} b$ iff
$a^* e a = b^* e b$ for all idempotents $e \in E(S)$. -/
@[expose] def munnRel {S : Type*} [InverseSemigroup S] (a b : S) : Prop :=
  ∀ e ∈ idempotents S, star a * e * a = star b * e * b

/-- Simp characterization of `munnRel`. -/
@[grind =] theorem munnRel_iff {S : Type*} [InverseSemigroup S] {a b : S} :
    munnRel a b ↔ ∀ e ∈ idempotents S, star a * e * a = star b * e * b := Iff.rfl

/-- **Munn's congruence** `munnCongr S` bundled as a `Con S`. -/
def munnCongr (S : Type*) [InverseSemigroup S] : Con S where
  r := munnRel
  iseqv :=
    ⟨fun _ _ _ ↦ rfl, fun h e he ↦ (h e he).symm, fun h₁ h₂ e he ↦ (h₁ e he).trans (h₂ e he)⟩
  mul' {a₁ b₁ a₂ b₂} h₁ h₂ e he := by
    calc star (a₁ * a₂) * e * (a₁ * a₂)
        = star a₂ * (star a₁ * e * a₁) * a₂ := by simp only [star_mul, mul_assoc]
      _ = star a₂ * (star b₁ * e * b₁) * a₂ := by rw [h₁ e he]
      _ = star b₂ * (star b₁ * e * b₁) * b₂ := h₂ (star b₁ * e * b₁) (conj_mem_idempotents b₁ he)
      _ = star (b₁ * b₂) * e * (b₁ * b₂) := by simp only [star_mul, mul_assoc]

/-- Simp characterization of membership in `munnCongr S`. -/
@[simp, grind =] theorem munnCongr_iff {S : Type*} [InverseSemigroup S] {a b : S} :
    munnCongr S a b ↔ munnRel a b := Iff.rfl

private lemma star_mul_self_eq_of_munnRel {S : Type*} [InverseSemigroup S] {a b : S}
    (h : munnRel a b) : star a * a = star b * b := by
  have step : ∀ {x y : S}, munnRel x y → (star y * y) * (star x * x) = star x * x :=
    fun {x y} hxy ↦ by
      have h1 := hxy (x * star x) (mul_star_self_mem_idempotents x)
      have hx : star x * (x * star x) * x = star x * x := by
        rw [← mul_assoc (star x), star_mul_self_mul_star]
      calc (star y * y) * (star x * x) = (star y * y) * (star y * (x * star x) * y) := by
            rw [← h1, hx]
        _ = (star y * y * star y) * (x * star x) * y := by simp only [mul_assoc]
        _ = star x * x := by rw [star_mul_self_mul_star y, ← h1, hx]
  exact (step h).symm.trans ((InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents b)
    (star_mul_self_mem_idempotents a)).trans (step (fun e he ↦ (h e he).symm)))

private lemma mul_star_self_eq_of_munnRel {S : Type*} [InverseSemigroup S] {a b : S}
    (h : munnRel a b) : a * star a = b * star b := by
  have hss := star_mul_self_eq_of_munnRel h
  have step : ∀ {x y : S}, munnRel x y → star x * x = star y * y →
      (y * star y) * (x * star x) = y * star y := fun {x y} hxy hxy_ss ↦ by
    have h1 := hxy (x * star x) (mul_star_self_mem_idempotents x)
    have hx : star x * (x * star x) * x = star x * x := by
      rw [← mul_assoc (star x), star_mul_self_mul_star]
    calc (y * star y) * (x * star x) = ((y * star y) * (y * star y)) * (x * star x) := by
          rw [mem_idempotents_iff.mp (mul_star_self_mem_idempotents y)]
      _ = y * (star y * (x * star x) * y) * star y := by
          rw [mul_assoc (y * star y), InverseSemigroup.comm_of_idempotent
            (mul_star_self_mem_idempotents y) (mul_star_self_mem_idempotents x)]
          simp only [mul_assoc]
      _ = y * (star x * x) * star y := by rw [← h1, hx]
      _ = y * star y := by rw [hxy_ss, ← mul_assoc y, InverseSemigroup.mul_star_mul_self]
  exact (step (fun e he ↦ (h e he).symm) hss.symm).symm.trans ((InverseSemigroup.comm_of_idempotent
    (mul_star_self_mem_idempotents a) (mul_star_self_mem_idempotents b)).trans (step h hss))

/-- Symmetry between right conjugation `star a * e * a` and left conjugation `a * e * star a`. -/
theorem munnRel_iff_conj_left {S : Type*} [InverseSemigroup S] {a b : S} :
    munnRel a b ↔ ∀ e ∈ idempotents S, a * e * star a = b * e * star b := by
  have fwd : ∀ {x y : S}, munnRel x y → ∀ e ∈ idempotents S, x * e * star x = y * e * star y := by
    intro x y hxy e he
    have hss := star_mul_self_eq_of_munnRel hxy; have hms := mul_star_self_eq_of_munnRel hxy
    have hce : x * e * star x ∈ idempotents S := by
      simpa only [star_star] using conj_mem_idempotents (star x) he
    have abs : ∀ z : S, (z * star z) * (z * e * star z) * (z * star z) = z * e * star z := fun z ↦
      by calc (z * star z) * (z * e * star z) * (z * star z) =
            (z * star z * z) * e * (star z * z * star z) := by simp only [mul_assoc]
        _ = z * e * star z := by rw [InverseSemigroup.mul_star_mul_self z, star_mul_self_mul_star z]
    calc x * e * star x = (y * star y) * (x * e * star x) * (y * star y) := by
          rw [← hms, abs x]
      _ = y * (star y * (x * e * star x) * y) * star y := by simp only [mul_assoc]
      _ = y * ((star x * x) * e * (star x * x)) * star y := by
          rw [← hxy _ hce]; simp only [mul_assoc]
      _ = (y * star y) * (y * e * star y) * (y * star y) := by rw [hss]; simp only [mul_assoc]
      _ = y * e * star y := abs y
  exact ⟨fun h e he ↦ fwd h e he, fun h e he ↦ by
    have hs : munnRel (star a) (star b) := fun f hf ↦ by simpa only [star_star] using h f hf
    simpa only [star_star] using fwd hs e he⟩

/-- **Kernel of the Munn representation**: `munnRel a b` holds if and only if `a` and `b` have
the same image under `InverseSemigroup.munnRepHom S`. -/
theorem munnRel_iff_munnRepHom_eq {S : Type*} [InverseSemigroup S] {a b : S} :
    munnRel a b ↔ munnRepHom S a = munnRepHom S b := by
  constructor
  · intro h
    refine Subtype.ext (MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun e f ↦ ?_))
    rw [unop_coe_munnRepHom, unop_coe_munnRepHom, toPEquiv_munnPartialPerm,
      toPEquiv_munnPartialPerm, mem_munnPEquiv_iff, mem_munnPEquiv_iff,
      Semigroup.IdempotentPoset.le_iff_mul_eq_left, Semigroup.IdempotentPoset.le_iff_mul_eq_left]
    dsimp only
    rw [star_mul_self_eq_of_munnRel h, (munnRel_iff_conj_left.mp h) e.val e.isIdempotent]
  · intro h; rw [munnRel_iff_conj_left]; intro e he
    have hu : munnPartialPerm a = munnPartialPerm b :=
      congrArg (fun u : semilatticePartialIso (Semigroup.IdempotentPoset S) ↦ u.1.unop) h
    have hd : (munnPartialPerm a).dom = (munnPartialPerm b).dom := by rw [hu]
    have ha_d : star a * a = star b * b := congrArg Semigroup.IdempotentPoset.val <| le_antisymm
      (a := (⟨star a * a, star_mul_self_mem_idempotents a⟩ : Semigroup.IdempotentPoset S))
      (b := ⟨star b * b, star_mul_self_mem_idempotents b⟩)
      (by rw [← Set.mem_Iic, ← dom_munnPartialPerm b, ← hd, dom_munnPartialPerm a, Set.mem_Iic])
      (by rw [← Set.mem_Iic, ← dom_munnPartialPerm a, hd, dom_munnPartialPerm b, Set.mem_Iic])
    have hsub : (⟨e * (star a * a), mul_mem_idempotents he (star_mul_self_mem_idempotents a)⟩ :
        Semigroup.IdempotentPoset S) ≤ ⟨star a * a, star_mul_self_mem_idempotents a⟩ := by
      rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]; dsimp only
      rw [mul_assoc, mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]
    have hsub_b : (⟨e * (star a * a), mul_mem_idempotents he (star_mul_self_mem_idempotents a)⟩ :
        Semigroup.IdempotentPoset S) ≤ ⟨star b * b, star_mul_self_mem_idempotents b⟩ := by
      rw [← Set.mem_Iic, ← dom_munnPartialPerm b, ← hd, dom_munnPartialPerm a, Set.mem_Iic]
      exact hsub
    have hev := congrArg (fun f : PartialPerm (Semigroup.IdempotentPoset S) ↦
      f.toPEquiv ⟨e * (star a * a), mul_mem_idempotents he (star_mul_self_mem_idempotents a)⟩) hu
    rw [toPEquiv_munnPartialPerm, toPEquiv_munnPartialPerm, munnPEquiv_apply_of_le hsub,
      munnPEquiv_apply_of_le hsub_b, Option.some.injEq, Semigroup.IdempotentPoset.ext_iff] at hev
    have wrap : ∀ z : S, z * e * star z = z * (e * (star z * z)) * star z := fun z ↦ by
      calc z * e * star z = (z * star z * z) * e * (star z * z * star z) := by
            rw [InverseSemigroup.mul_star_mul_self z, star_mul_self_mul_star z]
        _ = z * ((star z * z) * e) * (star z * z * star z) := by simp only [mul_assoc]
        _ = z * (e * (star z * z)) * star z := by
            rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents z) he,
              star_mul_self_mul_star z]
    dsimp only at hev; rw [wrap a, wrap b, hev, ha_d]

/-- `munnRel` is idempotent-separating: any two related idempotents are equal. -/
theorem munnRel_idempotent_separating {S : Type*} [InverseSemigroup S] {e f : S}
    (he : e ∈ idempotents S) (hf : f ∈ idempotents S) (h : munnRel e f) : e = f := by
  have hss := star_mul_self_eq_of_munnRel h
  rwa [star_eq_self_of_mem_idempotents he, star_eq_self_of_mem_idempotents hf,
    mem_idempotents_iff.mp he, mem_idempotents_iff.mp hf] at hss

/-- A congruence `c : Con S` on an inverse semigroup is *idempotent-separating* if any two
related idempotents are equal. -/
@[expose] def IsIdempotentSeparating {S : Type*} [InverseSemigroup S] (c : Con S) : Prop :=
  ∀ ⦃e f : S⦄, e ∈ idempotents S → f ∈ idempotents S → c e f → e = f

/-- Simp characterization of `IsIdempotentSeparating`. -/
@[grind =] theorem isIdempotentSeparating_iff {S : Type*} [InverseSemigroup S] {c : Con S} :
    IsIdempotentSeparating c ↔
      ∀ ⦃e f : S⦄, e ∈ idempotents S → f ∈ idempotents S → c e f → e = f := Iff.rfl

private lemma lallement_idempotent_lift {S : Type*} [InverseSemigroup S] (c : Con S) {u : S}
    (hu : c (u * u) u) : ∃ e ∈ idempotents S, c e u := by
  refine ⟨u * star (u * u) * u, ?_, ?_⟩
  · rw [mem_idempotents_iff]
    calc (u * star (u * u) * u) * (u * star (u * u) * u) =
          u * (star (u * u) * (u * u) * star (u * u)) * u := by simp only [mul_assoc]
      _ = u * star (u * u) * u := by rw [star_mul_self_mul_star (u * u)]
  · have h1 := c.mul (c.mul (c.symm hu) (c.refl (star (u * u)))) (c.symm hu)
    rw [InverseSemigroup.mul_star_mul_self (u * u)] at h1; exact c.trans h1 hu

private lemma con_star_of_rel {S : Type*} [InverseSemigroup S] (c : Con S) {a b : S}
    (h : c a b) : c (star a) (star b) := by
  have hcq : ∀ x y : S, c (x * x) x → c (y * y) y → c (x * y) (y * x) := fun x y hx hy ↦ by
    obtain ⟨ex, hex, hcx⟩ := lallement_idempotent_lift c hx
    obtain ⟨ey, hey, hcy⟩ := lallement_idempotent_lift c hy
    have hxy := c.mul (c.symm hcx) (c.symm hcy)
    rw [InverseSemigroup.comm_of_idempotent hex hey] at hxy; exact c.trans hxy (c.mul hcy hcx)
  have hab : c (a * star b * a) a := by
    have h1 := c.mul (c.mul h (c.refl (star b))) h
    rw [InverseSemigroup.mul_star_mul_self b] at h1; exact c.trans h1 (c.symm h)
  have hba : c (star b * a * star b) (star b) := by
    have h1 := c.mul (c.mul (c.refl (star b)) h) (c.refl (star b))
    rwa [star_mul_self_mul_star b] at h1
  have he1 : c ((star b * a) * (star b * a)) (star b * a) := by
    have h1 := c.mul (c.refl (star b)) h; have h2 := c.mul h1 h1
    rw [mem_idempotents_iff.mp (star_mul_self_mem_idempotents b)] at h2
    exact c.trans h2 (c.symm h1)
  have hf2 : c ((a * star b) * (a * star b)) (a * star b) := by
    have h1 := c.mul h (c.refl (star b)); have h2 := c.mul h1 h1
    rw [mem_idempotents_iff.mp (mul_star_self_mem_idempotents b)] at h2
    exact c.trans h2 (c.symm h1)
  have hc1 := hcq (star b * a) (star a * a) he1
    (by rw [mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]; exact c.refl _)
  have hc2 := hcq (a * star a) (a * star b)
    (by rw [mem_idempotents_iff.mp (mul_star_self_mem_idempotents a)]; exact c.refl _) hf2
  have hs1 : c (star b) (star a * a * star b) := by
    have hA : star b * a * star b = (star b * a) * (star a * a) * star b := by
      have : star b * (a * star a * a) * star b = (star b * a) * (star a * a) * star b := by
        simp only [mul_assoc]
      rwa [InverseSemigroup.mul_star_mul_self a] at this
    exact c.trans (c.symm hba) <| by
      rw [hA]; refine c.trans (c.mul hc1 (c.refl (star b))) ?_
      simpa only [mul_assoc] using c.mul (c.mul (c.refl (star a)) hab) (c.refl (star b))
  have hs2 : c (star a * a * star b) (star a) := by
    have hA : star a * a * star b = star a * ((a * star a) * (a * star b)) := by
      have : star a * (a * star a * a) * star b = star a * ((a * star a) * (a * star b)) := by
        simp only [mul_assoc]
      rwa [InverseSemigroup.mul_star_mul_self a] at this
    rw [hA]; refine c.trans (c.mul (c.refl (star a)) hc2) ?_
    have hC := c.mul (c.mul (c.refl (star a)) hab) (c.refl (star a))
    rw [star_mul_self_mul_star a] at hC; simpa only [mul_assoc] using hC
  exact c.symm (c.trans hs1 hs2)

/-- **Maximality of Munn's congruence**: any idempotent-separating congruence `c` on `S` is
contained in `munnCongr S`. -/
theorem le_munnCongr_of_isIdempotentSeparating {S : Type*} [InverseSemigroup S]
    {c : Con S} (hc : IsIdempotentSeparating c) {a b : S} (hab : c a b) :
    munnRel a b := fun e he ↦
  hc (conj_mem_idempotents a he) (conj_mem_idempotents b he)
    (c.mul (c.mul (con_star_of_rel c hab) (c.refl e)) hab)

/-- Order version of maximality of `munnCongr S` among idempotent-separating congruences. -/
theorem le_munnCongr_iff_isIdempotentSeparating {S : Type*} [InverseSemigroup S] (c : Con S) :
    c ≤ munnCongr S ↔ IsIdempotentSeparating c :=
  ⟨fun h _ _ he hf hcef ↦ munnRel_idempotent_separating he hf (h hcef),
   fun hc _ _ hab ↦ le_munnCongr_of_isIdempotentSeparating hc hab⟩

/-- An inverse semigroup $S$ is **fundamental** if its Munn representation
`InverseSemigroup.munnRepHom S` is injective. -/
@[expose] def IsFundamental (S : Type*) [InverseSemigroup S] : Prop :=
  Function.Injective (munnRepHom S)

/-- Characterization of `IsFundamental`. -/
@[simp, grind =] theorem isFundamental_iff (S : Type*) [InverseSemigroup S] :
    IsFundamental S ↔ Function.Injective (munnRepHom S) := Iff.rfl

/-- An inverse semigroup is fundamental if and only if `munnCongr S = ⊥`. -/
theorem isFundamental_iff_munnCongr_eq_bot (S : Type*) [InverseSemigroup S] :
    IsFundamental S ↔ munnCongr S = ⊥ :=
  ⟨fun h ↦ le_antisymm (fun _ _ hab ↦ h (munnRel_iff_munnRepHom_eq.mp hab)) bot_le,
   fun h _ _ hab ↦ (congrArg (fun ρ : Con S ↦ ρ _ _) h).mp (munnRel_iff_munnRepHom_eq.mpr hab)⟩

/-- **Munn's Theorem (congruence form)**: an inverse semigroup is fundamental if and only if
every idempotent-separating congruence on `S` is trivial (`⊥`). -/
theorem isFundamental_iff_forall_idempotentSeparating_eq_bot (S : Type*) [InverseSemigroup S] :
    IsFundamental S ↔ ∀ c : Con S, IsIdempotentSeparating c → c = ⊥ := by
  rw [isFundamental_iff_munnCongr_eq_bot]
  exact ⟨fun hb c hc ↦ le_antisymm (((le_munnCongr_iff_isIdempotentSeparating c).mpr hc).trans
      hb.le) bot_le, fun h ↦ h (munnCongr S) fun _ _ he hf ↦ munnRel_idempotent_separating he hf⟩

/-- **Munn's Theorem (centralizer of idempotents)**: an inverse semigroup $S$ is fundamental if
and only if every element commuting with all idempotents of $S$ is itself an idempotent. -/
theorem isFundamental_iff_centralizer_idempotents (S : Type*) [InverseSemigroup S] :
    IsFundamental S ↔ ∀ s : S, (∀ e ∈ idempotents S, s * e = e * s) → s ∈ idempotents S := by
  constructor
  · intro hF s hcomm
    have hm : munnRel s (star s * s) := fun e he ↦ by
      rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents s)]
      calc star s * e * s = star s * (s * e) := by rw [mul_assoc, ← hcomm e he]
        _ = (star s * s) * e * (star s * s) := by
          rw [← mul_assoc (star s), mul_assoc (star s * s) e,
            InverseSemigroup.comm_of_idempotent he (star_mul_self_mem_idempotents s),
            ← mul_assoc (star s * s), mem_idempotents_iff.mp (star_mul_self_mem_idempotents s)]
    exact (hF (munnRel_iff_munnRepHom_eq.mp hm)) ▸ star_mul_self_mem_idempotents s
  · intro hC a b hab
    have hm := munnRel_iff_munnRepHom_eq.mpr hab
    have hss := star_mul_self_eq_of_munnRel hm; have hms := mul_star_self_eq_of_munnRel hm
    have hx := hC (a * star b) fun e he ↦ by
      have hce := InverseSemigroup.comm_of_idempotent he (mul_star_self_mem_idempotents b)
      calc (a * star b) * e = a * (star b * ((b * star b) * e)) := by
            conv_lhs => rw [← star_mul_self_mul_star b]
            simp only [mul_assoc]
        _ = a * (star b * e * b) * star b := by rw [← hce]; simp only [mul_assoc]
        _ = (a * star a) * e * (a * star b) := by rw [← hm e he]; simp only [mul_assoc]
        _ = e * (b * star b) * (a * star b) := by rw [hms, ← hce]
        _ = e * (a * star b) := by
            rw [← hms, mul_assoc e, ← mul_assoc (a * star a) a,
              InverseSemigroup.mul_star_mul_self a]
    have hxe : a * star b = a * star a := by
      calc a * star b = (a * star b) * star (a * star b) := by
            rw [star_eq_self_of_mem_idempotents hx, mem_idempotents_iff.mp hx]
        _ = a * (star a * a) * star a := by simp only [star_mul, star_star, mul_assoc, hss]
        _ = a * star a := by rw [← mul_assoc a, InverseSemigroup.mul_star_mul_self a]
    calc a = a * (star b * b) := by rw [← hss, ← mul_assoc, InverseSemigroup.mul_star_mul_self a]
      _ = b := by rw [← mul_assoc, hxe, hms, InverseSemigroup.mul_star_mul_self b]

/-- Every symmetric inverse monoid $\mathcal{I}(X)$ is fundamental. -/
theorem isFundamental_symmetricInverseMonoid (X : Type*) :
    IsFundamental (SymmetricInverseMonoid X) := by
  rw [isFundamental_iff_centralizer_idempotents]
  intro f hcomm; rw [PartialPerm.mem_idempotents_iff_eq]; intro x y hy
  have h1 := hcomm (PartialPerm.partialId ({y} : Set X)) (PartialPerm.partialId_mem_idempotents _)
  have hx : y ∈ (f * PartialPerm.partialId ({y} : Set X)).toPEquiv x := by
    rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    exact ⟨y, hy, PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨Set.mem_singleton y, rfl⟩⟩
  rw [h1, PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hx
  rcases hx with ⟨_, hz, hzf⟩; obtain ⟨hzy, rfl⟩ := PartialPerm.mem_toPEquiv_partialId_iff.mp hz
  rw [Set.mem_singleton_iff] at hzy; subst hzy; exact f.toPEquiv.inj hy hzf

end MunnCongruenceAndTheorem

/-! ### 4. Structure of the Symmetric Inverse Monoid $\mathcal{I}(X)$ -/

section SymmetricInverseMonoidStructure

private lemma isUnit_partialPerm_iff_dom_ran_univ {X : Type*} {f : SymmetricInverseMonoid X} :
    IsUnit f ↔ f.dom = Set.univ ∧ f.ran = Set.univ := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨Set.eq_univ_iff_forall.mpr fun x ↦
      PartialPerm.dom_mul_subset _ _ (by
        rw [u.mul_inv, PartialPerm.one_eq_partialId_univ, PartialPerm.dom_partialId]
        exact Set.mem_univ x),
    Set.eq_univ_iff_forall.mpr fun y ↦
      PartialPerm.ran_mul_subset _ _ (by
        rw [u.inv_mul, PartialPerm.one_eq_partialId_univ, PartialPerm.ran_partialId]
        exact Set.mem_univ y)⟩,
    fun ⟨hd, hr⟩ ↦ ⟨⟨f, star f, by rw [PartialPerm.mul_star_self_eq_partialId_dom, hd,
      PartialPerm.one_eq_partialId_univ], by rw [PartialPerm.star_mul_self_eq_partialId_ran, hr,
      PartialPerm.one_eq_partialId_univ]⟩, rfl⟩⟩

private lemma perm_mul_symm_eq_one {X : Type*} (σ : Equiv.Perm X) :
    (⟨σ.toPEquiv⟩ : PartialPerm X) * ⟨σ.symm.toPEquiv⟩ = 1 := PartialPerm.ext_mem_iff fun x y ↦ by
  rw [PartialPerm.toPEquiv_mul, PartialPerm.one_eq_partialId_univ,
    PartialPerm.mem_toPEquiv_partialId_iff, PEquiv.mem_trans]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Set.mem_univ, true_and]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ by subst h1 h2; exact (Equiv.symm_apply_apply σ x).symm,
    fun h ↦ ⟨σ x, rfl, by rw [Equiv.symm_apply_apply, h]⟩⟩

/-- Group isomorphism between the unit group $(\mathcal{I}(X))^\times$ and `Equiv.Perm X`,
sending a unit $u$ to the permutation $y \mapsto u^{-1}(y)$ (matching left-to-right composition in
$\mathcal{I}(X)$ with function composition in `Equiv.Perm X`). -/
noncomputable def unitsMulEquivPerm (X : Type*) :
    (SymmetricInverseMonoid X)ˣ ≃* Equiv.Perm X where
  toFun u :=
    let hu := isUnit_partialPerm_iff_dom_ran_univ.mp (Units.isUnit u)
    { toFun := fun y ↦ (u : SymmetricInverseMonoid X).symmApplyOfMemRan (hu.2 ▸ Set.mem_univ y)
      invFun := fun x ↦ (u : SymmetricInverseMonoid X).applyOfMemDom (hu.1 ▸ Set.mem_univ x)
      left_inv := fun _ ↦ PartialPerm.applyOfMemDom_symmApplyOfMemRan _ _
      right_inv := fun _ ↦ PartialPerm.symmApplyOfMemRan_applyOfMemDom _ _ }
  invFun σ := ⟨⟨σ.symm.toPEquiv⟩, ⟨σ.toPEquiv⟩, perm_mul_symm_eq_one σ.symm,
    perm_mul_symm_eq_one σ⟩
  left_inv u := Units.ext <| PartialPerm.ext_mem_iff fun x y ↦ by
    dsimp only; rw [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    have hu := isUnit_partialPerm_iff_dom_ran_univ.mp (Units.isUnit u)
    exact ⟨fun h ↦ h ▸ (u : SymmetricInverseMonoid X).applyOfMemDom_mem (hu.1 ▸ Set.mem_univ x),
      fun h ↦ (u : SymmetricInverseMonoid X).applyOfMemDom_eq_of_mem (hu.1 ▸ Set.mem_univ x) h⟩
  right_inv σ := by
    ext y; dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
    exact PartialPerm.symmApplyOfMemRan_eq_of_mem _ _ (by simp)
  map_mul' u v := by
    ext y; dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
    have huv := isUnit_partialPerm_iff_dom_ran_univ.mp (Units.isUnit (u * v))
    have hu := isUnit_partialPerm_iff_dom_ran_univ.mp (Units.isUnit u)
    have hv := isUnit_partialPerm_iff_dom_ran_univ.mp (Units.isUnit v)
    refine PartialPerm.symmApplyOfMemRan_eq_of_mem _ (huv.2 ▸ Set.mem_univ y) ?_
    rw [Units.val_mul, PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    let vy := (v : PartialPerm X).symmApplyOfMemRan (hv.2 ▸ Set.mem_univ y)
    have hvy : vy ∈ (u : PartialPerm X).ran := by rw [hu.2]; exact Set.mem_univ vy
    exact ⟨vy, (u : PartialPerm X).symmApplyOfMemRan_mem hvy,
      (v : PartialPerm X).symmApplyOfMemRan_mem (hv.2 ▸ Set.mem_univ y)⟩

/-- Order isomorphism between the idempotent semilattice of $\mathcal{I}(X)$ and `Set X`
(sending each idempotent `e` to `e.val.dom`). -/
@[expose] noncomputable def idempotentPosetOrderIsoSet (X : Type*) :
    Semigroup.IdempotentPoset (SymmetricInverseMonoid X) ≃o Set X where
  toFun e := e.val.dom; right_inv A := PartialPerm.dom_partialId A
  invFun A := ⟨PartialPerm.partialId A, PartialPerm.partialId_mem_idempotents A⟩
  left_inv e := Semigroup.IdempotentPoset.ext
    (PartialPerm.mem_idempotents_iff_eq_partialId.mp e.isIdempotent).symm
  map_rel_iff' {e f} := by
    change e.val.dom ⊆ f.val.dom ↔ e ≤ f
    rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left,
      PartialPerm.mem_idempotents_iff_eq_partialId.mp e.isIdempotent,
      PartialPerm.mem_idempotents_iff_eq_partialId.mp f.isIdempotent,
      PartialPerm.partialId_mul_partialId, PartialPerm.partialId_inj, Set.inter_eq_left]
    simp only [PartialPerm.dom_partialId]

/-- Evaluation formula for `idempotentPosetOrderIsoSet`. -/
@[simp, grind =] lemma idempotentPosetOrderIsoSet_apply {X : Type*}
    (e : Semigroup.IdempotentPoset (SymmetricInverseMonoid X)) :
    idempotentPosetOrderIsoSet X e = e.val.dom := rfl

/-- Inverse evaluation formula for `idempotentPosetOrderIsoSet`. -/
@[simp, grind =] lemma idempotentPosetOrderIsoSet_symm_apply {X : Type*} (A : Set X) :
    (idempotentPosetOrderIsoSet X).symm A =
      ⟨PartialPerm.partialId A, PartialPerm.partialId_mem_idempotents A⟩ := rfl

/-- Meet in `IdempotentPoset (SymmetricInverseMonoid X)` corresponds to set intersection. -/
@[grind =] theorem idempotentPosetOrderIsoSet_inf {X : Type*}
    (e f : Semigroup.IdempotentPoset (SymmetricInverseMonoid X)) :
    idempotentPosetOrderIsoSet X (e ⊓ f) =
      idempotentPosetOrderIsoSet X e ∩ idempotentPosetOrderIsoSet X f :=
  map_inf (idempotentPosetOrderIsoSet X) e f

private noncomputable def sigmaToPartialPerm {X : Type*} [DecidableEq X]
    (s t : Finset X) (e : s ≃ t) : PartialPerm X :=
  ⟨{ toFun := fun x ↦ if hx : x ∈ s then some (e ⟨x, hx⟩).1 else none
     invFun := fun y ↦ if hy : y ∈ t then some (e.symm ⟨y, hy⟩).1 else none
     inv := fun x y ↦ by
       constructor <;> intro h <;> split_ifs at h with h1 <;> rcases h with ⟨⟩
       · simp only [(e.symm ⟨y, h1⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
       · simp only [(e ⟨x, h1⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] }⟩

private lemma sigma_equiv_eq {X : Type*} {s₁ s₂ t₁ t₂ : Finset X}
    {e₁ : s₁ ≃ t₁} {e₂ : s₂ ≃ t₂} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (he : ∀ (x : X) (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂), (e₁ ⟨x, hx₁⟩).1 = (e₂ ⟨x, hx₂⟩).1) :
    (⟨s₁, t₁, e₁⟩ : Σ (s : Finset X) (t : Finset X), (s ≃ t)) = ⟨s₂, t₂, e₂⟩ := by
  subst hs ht; congr 2; exact Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (he x hx hx)

/-- Explicit bijection between `SymmetricInverseMonoid X` and partial bijections between finite
subsets `(s : Finset X) × (t : Finset X) × (s ≃ t)` for `[Fintype X] [DecidableEq X]`. -/
noncomputable def symmetricInverseMonoidEquivSigma (X : Type*) [Fintype X] [DecidableEq X] :
    SymmetricInverseMonoid X ≃ Σ (s : Finset X) (t : Finset X), (s ≃ t) where
  toFun f :=
    have := Classical.propDecidable
    ⟨Finset.univ.filter (· ∈ f.dom), Finset.univ.filter (· ∈ f.ran),
      { toFun := fun ⟨_, hx⟩ ↦ ⟨f.applyOfMemDom (Finset.mem_filter.mp hx).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.applyOfMemDom_mem_ran _⟩⟩
        invFun := fun ⟨_, hy⟩ ↦ ⟨f.symmApplyOfMemRan (Finset.mem_filter.mp hy).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.symmApplyOfMemRan_mem_dom _⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (PartialPerm.symmApplyOfMemRan_applyOfMemDom f _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (PartialPerm.applyOfMemDom_symmApplyOfMemRan f _) }⟩
  invFun p := sigmaToPartialPerm p.1 p.2.1 p.2.2
  left_inv f := PartialPerm.ext_mem_iff fun x y ↦ by
    classical
    change (sigmaToPartialPerm _ _ _).toPEquiv.toFun x = some y ↔ y ∈ f.toPEquiv x
    dsimp only [sigmaToPartialPerm]; split_ifs with hx
    · have hxd := (Finset.mem_filter.mp hx).2; simp only [Option.some.injEq]
      exact ⟨fun h ↦ h ▸ f.applyOfMemDom_mem hxd, fun hy ↦ f.applyOfMemDom_eq_of_mem hxd hy⟩
    · exact ⟨False.elim, fun hy ↦ hx (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, PartialPerm.mem_dom_iff.mpr ⟨y, hy⟩⟩)⟩
  right_inv p := by
    classical
    rcases p with ⟨s, t, e⟩
    have hs : Finset.univ.filter (· ∈ (sigmaToPartialPerm s t e).dom) = s := by
      ext x; rw [Finset.mem_filter, PartialPerm.mem_dom_iff]; simp only [Finset.mem_univ, true_and]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨(e ⟨x, hx⟩).1, (by
        change (if hx' : x ∈ s then some (e ⟨x, hx'⟩).1 else none) = _; simp [hx])⟩⟩
      change (if hx : x ∈ s then some (e ⟨x, hx⟩).1 else none) = some y at hy
      split_ifs at hy with hx; exact hx
    have ht : Finset.univ.filter (· ∈ (sigmaToPartialPerm s t e).ran) = t := by
      ext y; rw [Finset.mem_filter, PartialPerm.mem_ran_iff]; simp only [Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (by
        change (if hx' : _ ∈ s then some (e ⟨_, hx'⟩).1 else none) = _
        simp [(e.symm ⟨y, hy⟩).2])⟩⟩
      change (if hx' : x ∈ s then some (e ⟨x, hx'⟩).1 else none) = some y at hx
      split_ifs at hx with hx'; rcases hx with ⟨⟩; exact (e ⟨x, hx'⟩).2
    refine sigma_equiv_eq hs ht fun x hx₁ hx₂ ↦ PartialPerm.applyOfMemDom_eq_of_mem _
      (Finset.mem_filter.mp hx₁).2 (by
        change (if hx' : x ∈ s then some (e ⟨x, hx'⟩).1 else none) = _; simp [hx₂])

/-- **Cardinality of the finite symmetric inverse monoid**:
$|\mathcal{I}(X)| = \sum_{k=0}^{|X|} \binom{|X|}{k}^2 k!$. -/
theorem card_symmetricInverseMonoid (X : Type*) [Fintype X] :
    Nat.card (SymmetricInverseMonoid X) =
      ∑ k ∈ Finset.range (Fintype.card X + 1), (Fintype.card X).choose k ^ 2 * k.factorial := by
  classical
  rw [Nat.card_congr (symmetricInverseMonoidEquivSigma X), Nat.card_eq_fintype_card,
    Fintype.card_sigma]; simp only [Fintype.card_sigma]
  have hcard : ∀ (s t : Finset X),
      Fintype.card (s ≃ t) = if s.card = t.card then s.card.factorial else 0 := fun s t ↦ by
    split_ifs with h
    · rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq (Fintype.card_coe s))
        (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans h.symm))),
        Fintype.card_perm, Fintype.card_fin]
    · exact Fintype.card_eq_zero_iff.mpr
        ⟨fun e ↦ h (by simpa only [Fintype.card_coe] using Fintype.card_congr e)⟩
  simp_rw [hcard]
  have hinner : ∀ s : Finset X,
      (∑ t : Finset X, if s.card = t.card then s.card.factorial else 0) =
        (Fintype.card X).choose s.card * s.card.factorial := fun s ↦ by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun t : Finset X ↦ s.card = t.card) =
        Finset.univ.powersetCard s.card by ext t; simp [Finset.mem_powersetCard, eq_comm],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card X + 1))
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]),
    show (Finset.univ.filter fun s : Finset X ↦ s.card = k) = Finset.univ.powersetCard k by
      ext s; simp [Finset.mem_powersetCard],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, sq, mul_assoc]

end SymmetricInverseMonoidStructure

/-! ### 5. Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- The symmetric inverse monoid on `Fin 2` has cardinality `7`. -/
theorem card_symmetricInverseMonoid_fin_two :
    Nat.card (SymmetricInverseMonoid (Fin 2)) = 7 := by
  rw [card_symmetricInverseMonoid (Fin 2), Fintype.card_fin]; decide

/-- Positive witness: `SymmetricInverseMonoid (Fin 2)` is non-commutative. -/
theorem exists_not_comm_symmetricInverseMonoid_fin_two :
    ∃ a b : SymmetricInverseMonoid (Fin 2), a * b ≠ b * a := by
  refine ⟨⟨PEquiv.single 0 1⟩, ⟨PEquiv.single 0 0⟩, fun h ↦ ?_⟩
  have hmem : (1 : Fin 2) ∈ ((⟨PEquiv.single 0 0⟩ : SymmetricInverseMonoid (Fin 2)) *
      ⟨PEquiv.single 0 1⟩).toPEquiv 0 := by
    rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    exact ⟨0, (PEquiv.mem_single_iff 0 0 0 0).mpr ⟨rfl, rfl⟩,
      (PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩⟩
  rw [← h, PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hmem
  rcases hmem with ⟨y, hy1, hy2⟩; obtain ⟨_, rfl⟩ := (PEquiv.mem_single_iff 0 0 y 1).mp hy1
  exact absurd ((PEquiv.mem_single_iff 1 0 1 0).mp hy2).1 (by decide)

/-- Positive witness: `SymmetricInverseMonoid (Fin 2)` has a non-idempotent element. -/
theorem exists_nonIdempotent_symmetricInverseMonoid_fin_two :
    ∃ a : SymmetricInverseMonoid (Fin 2), a ∉ idempotents (SymmetricInverseMonoid (Fin 2)) :=
  ⟨⟨PEquiv.single 0 1⟩, fun h ↦ absurd (PartialPerm.mem_idempotents_iff_eq.mp h 0 1
    ((PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩)) (by decide)⟩

/-- Positive witness: `SymmetricInverseMonoid (Fin 2)` has multiple distinct idempotents. -/
theorem exists_two_idempotents_symmetricInverseMonoid_fin_two :
    ∃ e f : SymmetricInverseMonoid (Fin 2),
      e ∈ idempotents (SymmetricInverseMonoid (Fin 2)) ∧
      f ∈ idempotents (SymmetricInverseMonoid (Fin 2)) ∧ e ≠ f := by
  refine ⟨PartialPerm.partialId ({0} : Set (Fin 2)), PartialPerm.partialId ({1} : Set (Fin 2)),
    PartialPerm.partialId_mem_idempotents _, PartialPerm.partialId_mem_idempotents _, fun h ↦ ?_⟩
  rw [PartialPerm.partialId_inj] at h
  exact absurd (Set.mem_singleton_iff.mp (h ▸ Set.mem_singleton (0 : Fin 2))) (by decide)

/-- Positive witness: `SymmetricInverseMonoid (Fin 2)` is fundamental. -/
theorem isFundamental_symmetricInverseMonoid_fin_two :
    IsFundamental (SymmetricInverseMonoid (Fin 2)) := isFundamental_symmetricInverseMonoid (Fin 2)

/-- Positive witness: `toInductiveGroupoid (SymmetricInverseMonoid (Fin 2))` is a nontrivial
inductive groupoid containing a non-identity morphism between two distinct identities. -/
private theorem nontrivial_esn_inductiveGroupoid_witness :
    let I := toInductiveGroupoid (SymmetricInverseMonoid (Fin 2))
    ∃ a : I.carrier, I.dom a ≠ I.ran a ∧ I.inv a ≠ a := by
  let a : SymmetricInverseMonoid (Fin 2) := ⟨PEquiv.single 0 1⟩
  refine ⟨⟨a⟩, fun hdom ↦ ?_, fun hinv ↦ ?_⟩
  · have hv : star a * a = a * star a := congrArg ESNCarrier.val hdom
    have h0 : (0 : Fin 2) ∈ (a * star a).toPEquiv 0 := by
      rw [PartialPerm.mul_star_self_eq_partialId_dom, PartialPerm.mem_toPEquiv_partialId_iff]
      exact ⟨PartialPerm.mem_dom_iff.mpr ⟨1, (PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩⟩, rfl⟩
    rw [← hv, PartialPerm.star_mul_self_eq_partialId_ran,
      PartialPerm.mem_toPEquiv_partialId_iff] at h0
    obtain ⟨x, hx⟩ := PartialPerm.mem_ran_iff.mp h0.1
    exact absurd ((PEquiv.mem_single_iff x 0 0 1).mp hx).2 (by decide)
  · have hv : star a = a := congrArg ESNCarrier.val hinv
    have hmem : (0 : Fin 2) ∈ (star a).toPEquiv 1 := by
      rw [PartialPerm.toPEquiv_star]
      exact (PEquiv.mem_iff_mem a.toPEquiv).mpr ((PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩)
    rw [hv] at hmem; exact absurd ((PEquiv.mem_single_iff 1 0 0 1).mp hmem).1 (by decide)

/-- Every group `G` forms an inverse semigroup with involution `Inv.inv`. -/
@[instance_reducible]
def groupToInverseSemigroup (G : Type*) [Group G] : InverseSemigroup G where
  mul := (· * ·); mul_assoc := mul_assoc; star := Inv.inv
  star_involutive := inv_inv; star_mul := mul_inv_rev
  mul_star_mul_self a := by rw [mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    rw [mul_left_cancel (he.trans (mul_one e).symm), mul_left_cancel (hf.trans (mul_one f).symm)]

/-- In a group `G`, the unique idempotent is `1`. -/
theorem mem_idempotents_groupToInverseSemigroup_iff {G : Type*} [Group G] {e : G} :
    e ∈ idempotents G ↔ e = 1 :=
  ⟨fun he ↦ mul_left_cancel (he.trans (mul_one e).symm), fun he ↦ he ▸ mul_one 1⟩

/-- Negative witness: multiplicative `ℤ` is not regular, does not have unique inverses, and
admits no `InverseSemigroup` structure extending standard integer multiplication. -/
theorem not_inverseSemigroup_int :
    ¬ Semigroup.IsRegular ℤ ∧ ¬ Semigroup.HasUniqueInverses ℤ ∧
    ¬ ∃ I : InverseSemigroup ℤ, I.toSemigroup = (inferInstance : Semigroup ℤ) := by
  refine ⟨Semigroup.not_isRegular_int, Semigroup.not_hasUniqueInverses_int, fun ⟨I, hI⟩ ↦ ?_⟩
  have hm : ∀ x y : ℤ, I.toMul.mul x y = x * y :=
    fun x y ↦ congrArg (fun sg : Semigroup ℤ ↦ sg.toMul.mul x y) hI
  exact Semigroup.not_isRegular_int fun a ↦ ⟨I.toStar.star a, by
    have h := I.mul_star_mul_self a; change I.toMul.mul (I.toMul.mul a _) a = a at h
    rwa [hm, hm] at h⟩

/-- Negative witness: `SymmetricInverseMonoid (Fin 2)` admits no `Group` structure extending its
semigroup multiplication. -/
theorem not_group_symmetricInverseMonoid_fin_two :
    ¬ ∃ G : Group (SymmetricInverseMonoid (Fin 2)),
      G.toSemigroup = (inferInstance : Semigroup (SymmetricInverseMonoid (Fin 2))) := by
  rintro ⟨G, hG⟩
  obtain ⟨e, f, he, hf, hef⟩ := exists_two_idempotents_symmetricInverseMonoid_fin_two
  have hm : ∀ x y, G.toMul.mul x y = x * y :=
    fun x y ↦ congrArg (fun sg : Semigroup _ ↦ sg.toMul.mul x y) hG
  have id1 : ∀ g ∈ idempotents (SymmetricInverseMonoid (Fin 2)), g = G.toOne.one := fun g hg ↦ by
    have hi : G.toMul.mul (G.toInv.inv g) g = G.toOne.one := @inv_mul_cancel _ G g
    calc g = G.toMul.mul G.toOne.one g := (@one_mul _ G.toMulOneClass g).symm
      _ = G.toMul.mul (G.toInv.inv g) (G.toMul.mul g g) := by
          rw [← hi]; exact @mul_assoc _ G.toSemigroup _ _ _
      _ = G.toOne.one := by rw [(hm g g).trans hg, hi]
  exact hef ((id1 e he).trans (id1 f hf).symm)

end Witnesses

end PaperLib.GroupTheory.InverseWreathCohom
