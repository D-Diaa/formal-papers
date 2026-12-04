module

public import PaperLib.CategoryTheory.Abelian.ObjectLength.Basic
public import PaperLib.CategoryTheory.Abelian.ObjectLength.ModuleBridge
public import PaperLib.CategoryTheory.Abelian.ObjectLength.Socle
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Uniserial, Biserial, Multiserial, and Special Multiserial Modules and Rings

This module develops the module-level and ring-level hierarchy of uniserial, biserial,
special biserial, multiserial, and special multiserial modules and rings over arbitrary
associative unital rings, forming the representation-theoretic foundation for Brauer graph
algebras and Brauer configuration algebras:

1. **Modules (`namespace Module`)**: `IsUniserial`, `IsMultiserial`, `IsSpecialMultiserial`,
   `IsBiserial`, `IsSpecialBiserial`, with `.of_fintype`, `.of_card_le_two`, and
   `.of_natCard_le_two`.
2. **Rings (`namespace Ring`)**: `IsLeftMultiserial`, `IsLeftSpecialMultiserial`, `IsLeftBiserial`,
   `IsLeftSpecialBiserial` via complete primitive orthogonal idempotent decompositions.
3. **Permanence & invariance**: uniseriality of simple/submodule/quotient modules and cyclicity over
   division rings; radical-zero and semisimple special biseriality; full implication diamonds;
   `[IsLocalRing R]` and `[IsArtinianRing R]` criteria; semilinear, linear, and ring transfers.

Concrete `ℚ`-algebra separation witnesses showing that all reverse implications fail are developed
in `PaperLib.RepresentationTheory.BrauerConfiguration.MultiserialExamples`.

## Main declarations

* `Module.IsMultiserial`, `Module.IsSpecialMultiserial`, `Module.IsBiserial`,
  `Module.IsSpecialBiserial`, with `_iff`, `.of_fintype`, `.of_card_le_two`, and
  `.of_natCard_le_two`.
* `Ring.IsLeftMultiserial`, `Ring.IsLeftSpecialMultiserial`, `Ring.IsLeftBiserial`,
  `Ring.IsLeftSpecialBiserial`, and their `_iff`, `.of_fintype`, and `.of_finite` APIs.
* `Module.IsUniserial.of_subsingleton`, `Module.IsUniserial.of_isSimpleModule`,
  `Module.IsUniserial.instSubmodule`, `Module.IsUniserial.instQuotient`,
  `Module.IsUniserial.exists_span_singleton_eq_top`,
  `Module.IsSpecialBiserial.of_jacobson_eq_bot`, `Module.jacobson_eq_bot_of_isSemisimpleModule`,
  `Module.IsSpecialBiserial.of_isSemisimpleModule`.
* `Module.IsUniserial.isSpecialBiserial`, `Module.IsSpecialBiserial.isBiserial`,
  `Module.IsSpecialBiserial.isSpecialMultiserial`, `Module.IsBiserial.isMultiserial`,
  `Module.IsSpecialMultiserial.isMultiserial`, `Ring.IsLeftSpecialBiserial.isLeftBiserial`,
  `Ring.IsLeftSpecialBiserial.isLeftSpecialMultiserial`,
  `Ring.IsLeftBiserial.isLeftMultiserial`, `Ring.IsLeftSpecialMultiserial.isLeftMultiserial`,
  `Ring.IsLeftSpecialBiserial.of_isLocalRing_of_isUniserial`,
  `Ring.isLeftMultiserial_iff_of_complete_primitive`,
  `Ring.isLeftSpecialMultiserial_iff_of_complete_primitive`,
  `Ring.isLeftBiserial_iff_of_complete_primitive`,
  `Ring.isLeftSpecialBiserial_iff_of_complete_primitive`.
* `LinearMap.isUniserial_iff_of_bijective`, `LinearMap.isMultiserial_iff_of_bijective`,
  `LinearMap.isSpecialMultiserial_iff_of_bijective`, `LinearMap.isBiserial_iff_of_bijective`,
  `LinearMap.isSpecialBiserial_iff_of_bijective`, `LinearEquiv.isUniserial_iff`,
  `LinearEquiv.isMultiserial_iff`, `LinearEquiv.isSpecialMultiserial_iff`,
  `LinearEquiv.isBiserial_iff`, `LinearEquiv.isSpecialBiserial_iff`,
  `RingEquiv.isLeftMultiserial_iff`, `RingEquiv.isLeftSpecialMultiserial_iff`,
  `RingEquiv.isLeftBiserial_iff`, `RingEquiv.isLeftSpecialBiserial_iff`.
-/

public section

/-! ### 1. Module-Level Uniserial, Biserial, and Multiserial Classes -/

namespace Module

section ModuleDefs

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is **multiserial** if its Jacobson radical `Module.jacobson R M` is the
supremum of a finite family of uniserial submodules of `M`. -/
class IsMultiserial : Prop where
  /-- Existence of a `Fin m`-indexed family of uniserial submodules summing to the radical. -/
  exists_fin_uniserial_iSup_eq_jacobson :
    ∃ (m : ℕ) (V : Fin m → Submodule R M),
      (∀ i, IsUniserial R (V i)) ∧ (⨆ i, V i) = Module.jacobson R M

/-- Existential characterization of `Module.IsMultiserial`. -/
@[grind =] theorem isMultiserial_iff :
    IsMultiserial R M ↔
      ∃ (m : ℕ) (V : Fin m → Submodule R M),
        (∀ i, IsUniserial R (V i)) ∧ (⨆ i, V i) = Module.jacobson R M :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- An `R`-module `M` is **special multiserial** if its Jacobson radical `Module.jacobson R M` is
the supremum of a finite family `V : Fin m → Submodule R M` of uniserial submodules whose distinct
pairwise intersections `V i ⊓ V j` (`i ≠ j`) are `⊥` or simple `R`-modules. -/
class IsSpecialMultiserial : Prop where
  /-- Existence of a `Fin m`-indexed uniserial decomposition of `Module.jacobson R M` whose
  off-diagonal pairwise intersections are zero or simple. -/
  exists_fin_uniserial_iSup_eq_jacobson_inf :
    ∃ (m : ℕ) (V : Fin m → Submodule R M),
      (∀ i, IsUniserial R (V i)) ∧ (⨆ i, V i) = Module.jacobson R M ∧
        ∀ i j, i ≠ j → V i ⊓ V j = ⊥ ∨ IsSimpleModule R ↥(V i ⊓ V j)

/-- Existential characterization of `Module.IsSpecialMultiserial`. -/
@[grind =] theorem isSpecialMultiserial_iff :
    IsSpecialMultiserial R M ↔
      ∃ (m : ℕ) (V : Fin m → Submodule R M),
        (∀ i, IsUniserial R (V i)) ∧ (⨆ i, V i) = Module.jacobson R M ∧
          ∀ i j, i ≠ j → V i ⊓ V j = ⊥ ∨ IsSimpleModule R ↥(V i ⊓ V j) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- An `R`-module `M` is **biserial** if `Module.jacobson R M = U ⊔ V` for two uniserial submodules
`U, V` of `M`. -/
class IsBiserial : Prop where
  /-- Existence of two uniserial submodules whose supremum equals `Module.jacobson R M`. -/
  exists_uniserial_sup_eq_jacobson :
    ∃ U V : Submodule R M, IsUniserial R U ∧ IsUniserial R V ∧ U ⊔ V = Module.jacobson R M

/-- Existential characterization of `Module.IsBiserial`. -/
@[grind =] theorem isBiserial_iff :
    IsBiserial R M ↔
      ∃ U V : Submodule R M, IsUniserial R U ∧ IsUniserial R V ∧ U ⊔ V = Module.jacobson R M :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- An `R`-module `M` is **special biserial** if `Module.jacobson R M = U ⊔ V` for two uniserial
submodules `U, V` of `M` whose intersection `U ⊓ V` is `⊥` or a simple `R`-module. -/
class IsSpecialBiserial : Prop where
  /-- Existence of two uniserial submodules summing to `Module.jacobson R M` with zero or simple
  intersection. -/
  exists_uniserial_sup_eq_jacobson_inf :
    ∃ U V : Submodule R M,
      IsUniserial R U ∧ IsUniserial R V ∧ U ⊔ V = Module.jacobson R M ∧
        (U ⊓ V = ⊥ ∨ IsSimpleModule R ↥(U ⊓ V))

/-- Existential characterization of `Module.IsSpecialBiserial`. -/
@[grind =] theorem isSpecialBiserial_iff :
    IsSpecialBiserial R M ↔
      ∃ U V : Submodule R M,
        IsUniserial R U ∧ IsUniserial R V ∧ U ⊔ V = Module.jacobson R M ∧
          (U ⊓ V = ⊥ ∨ IsSimpleModule R ↥(U ⊓ V)) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end ModuleDefs

section ModuleIndexing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Construct `Module.IsMultiserial R M` from a finite-type family of uniserial submodules summing
to `Module.jacobson R M` (accepts any `[Finite ι]`, including any `[Fintype ι]`). -/
theorem IsMultiserial.of_fintype {ι : Type*} [Finite ι] (V : ι → Submodule R M)
    (hunis : ∀ i, IsUniserial R (V i)) (hsup : (⨆ i, V i) = Module.jacobson R M) :
    IsMultiserial R M := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  exact ⟨⟨Fintype.card ι, V ∘ e.symm, fun i ↦ hunis (e.symm i),
    by simpa only [Function.comp_apply, e.symm.iSup_comp] using hsup⟩⟩

/-- Construct `Module.IsSpecialMultiserial R M` from a finite-type family of uniserial submodules
summing to `Module.jacobson R M` with `⊥` or simple off-diagonal intersections. -/
theorem IsSpecialMultiserial.of_fintype {ι : Type*} [Finite ι] (V : ι → Submodule R M)
    (hunis : ∀ i, IsUniserial R (V i)) (hsup : (⨆ i, V i) = Module.jacobson R M)
    (hinter : ∀ i j, i ≠ j → V i ⊓ V j = ⊥ ∨ IsSimpleModule R ↥(V i ⊓ V j)) :
    IsSpecialMultiserial R M := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  exact ⟨⟨Fintype.card ι, V ∘ e.symm, fun i ↦ hunis (e.symm i),
    by simpa only [Function.comp_apply, e.symm.iSup_comp] using hsup,
    fun i j hij ↦ hinter (e.symm i) (e.symm j) (e.symm.injective.ne hij)⟩⟩

end ModuleIndexing

end Module

/-! ### 2. Ring-Level Left Multiserial and Left Biserial Classes -/

namespace Ring

section RingDefs

variable (R : Type*) [Ring R]

/-- A ring `R` is **left multiserial** if `1 : R` decomposes into a finite complete family of
primitive orthogonal idempotents generating multiserial projective left ideals. -/
class IsLeftMultiserial : Prop where
  /-- Existence of a complete primitive orthogonal idempotent family with multiserial summands. -/
  exists_fin_primitive_isMultiserial :
    ∃ (n : ℕ) (e : Fin n → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
        ∀ i, Module.IsMultiserial R (Ideal.span {e i} : Ideal R)

/-- Existential characterization of `Ring.IsLeftMultiserial`. -/
@[grind =] theorem isLeftMultiserial_iff :
    IsLeftMultiserial R ↔
      ∃ (n : ℕ) (e : Fin n → R),
        CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
          ∀ i, Module.IsMultiserial R (Ideal.span {e i} : Ideal R) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- A ring `R` is **left special multiserial** if `1 : R` decomposes into a finite complete family
of primitive orthogonal idempotents generating special multiserial projective left ideals. -/
class IsLeftSpecialMultiserial : Prop where
  /-- Existence of a complete primitive orthogonal idempotent family with special multiserial
  summands. -/
  exists_fin_primitive_isSpecialMultiserial :
    ∃ (n : ℕ) (e : Fin n → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
        ∀ i, Module.IsSpecialMultiserial R (Ideal.span {e i} : Ideal R)

/-- Existential characterization of `Ring.IsLeftSpecialMultiserial`. -/
@[grind =] theorem isLeftSpecialMultiserial_iff :
    IsLeftSpecialMultiserial R ↔
      ∃ (n : ℕ) (e : Fin n → R),
        CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
          ∀ i, Module.IsSpecialMultiserial R (Ideal.span {e i} : Ideal R) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- A ring `R` is **left biserial** if `1 : R` decomposes into a finite complete family of
primitive orthogonal idempotents generating biserial projective left ideals. -/
class IsLeftBiserial : Prop where
  /-- Existence of a complete primitive orthogonal idempotent family with biserial summands. -/
  exists_fin_primitive_isBiserial :
    ∃ (n : ℕ) (e : Fin n → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
        ∀ i, Module.IsBiserial R (Ideal.span {e i} : Ideal R)

/-- Existential characterization of `Ring.IsLeftBiserial`. -/
@[grind =] theorem isLeftBiserial_iff :
    IsLeftBiserial R ↔
      ∃ (n : ℕ) (e : Fin n → R),
        CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
          ∀ i, Module.IsBiserial R (Ideal.span {e i} : Ideal R) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- A ring `R` is **left special biserial** if `1 : R` decomposes into a finite complete family of
primitive orthogonal idempotents generating special biserial projective left ideals. -/
class IsLeftSpecialBiserial : Prop where
  /-- Existence of a complete primitive orthogonal idempotent family with special biserial
  summands. -/
  exists_fin_primitive_isSpecialBiserial :
    ∃ (n : ℕ) (e : Fin n → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
        ∀ i, Module.IsSpecialBiserial R (Ideal.span {e i} : Ideal R)

/-- Existential characterization of `Ring.IsLeftSpecialBiserial`. -/
@[grind =] theorem isLeftSpecialBiserial_iff :
    IsLeftSpecialBiserial R ↔
      ∃ (n : ℕ) (e : Fin n → R),
        CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
          ∀ i, Module.IsSpecialBiserial R (Ideal.span {e i} : Ideal R) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end RingDefs

section RingIndexing

variable {R : Type*} [Ring R]

private lemma exists_fin_complete_primitive_of_fintype {ι : Type*} [Fintype ι]
    (P : Ideal R → Prop) (e : ι → R) (hcoi : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, P (Ideal.span {e i} : Ideal R)) :
    ∃ (n : ℕ) (f : Fin n → R),
      CompleteOrthogonalIdempotents f ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (f i)) ∧
        ∀ i, P (Ideal.span {f i} : Ideal R) := by
  let σ := Fintype.equivFin ι
  exact ⟨Fintype.card ι, e ∘ σ.symm, (CompleteOrthogonalIdempotents.equiv σ.symm).mpr hcoi,
    fun i ↦ hprim (σ.symm i), fun i ↦ hmod (σ.symm i)⟩

private lemma exists_fin_complete_primitive_of_finite {ι : Type*} [Finite ι]
    (P : Ideal R → Prop) (e : ι → R) (hortho : Pairwise (e · * e · = 0)) (hsum : ∑ᶠ i, e i = 1)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, P (Ideal.span {e i} : Ideal R)) :
    ∃ (n : ℕ) (f : Fin n → R),
      CompleteOrthogonalIdempotents f ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (f i)) ∧
        ∀ i, P (Ideal.span {f i} : Ideal R) := by
  let _ := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype] at hsum
  exact exists_fin_complete_primitive_of_fintype P e
    (CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨hortho, hsum⟩) hprim hmod

/-- Construct `Ring.IsLeftMultiserial R` from a `Fintype`-indexed complete primitive orthogonal
idempotent family with multiserial left ideals. -/
theorem IsLeftMultiserial.of_fintype {ι : Type*} [Fintype ι] (e : ι → R)
    (hcoi : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsMultiserial R (Ideal.span {e i} : Ideal R)) : IsLeftMultiserial R :=
  ⟨exists_fin_complete_primitive_of_fintype (fun I ↦ Module.IsMultiserial R ↥I) e hcoi hprim hmod⟩

/-- Construct `Ring.IsLeftMultiserial R` from a `Finite`-indexed primitive orthogonal idempotent
family with `∑ᶠ i, e i = 1` and multiserial left ideals. -/
theorem IsLeftMultiserial.of_finite {ι : Type*} [Finite ι] (e : ι → R)
    (hortho : Pairwise (e · * e · = 0)) (hsum : ∑ᶠ i, e i = 1)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsMultiserial R (Ideal.span {e i} : Ideal R)) : IsLeftMultiserial R :=
  ⟨exists_fin_complete_primitive_of_finite (fun I ↦ Module.IsMultiserial R ↥I)
    e hortho hsum hprim hmod⟩

/-- Construct `Ring.IsLeftSpecialMultiserial R` from a `Fintype`-indexed complete primitive
orthogonal idempotent family with special multiserial left ideals. -/
theorem IsLeftSpecialMultiserial.of_fintype {ι : Type*} [Fintype ι] (e : ι → R)
    (hcoi : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsSpecialMultiserial R (Ideal.span {e i} : Ideal R)) :
    IsLeftSpecialMultiserial R :=
  ⟨exists_fin_complete_primitive_of_fintype (fun I ↦ Module.IsSpecialMultiserial R ↥I)
    e hcoi hprim hmod⟩

/-- Construct `Ring.IsLeftSpecialMultiserial R` from a `Finite`-indexed primitive orthogonal
idempotent family with `∑ᶠ i, e i = 1` and special multiserial left ideals. -/
theorem IsLeftSpecialMultiserial.of_finite {ι : Type*} [Finite ι] (e : ι → R)
    (hortho : Pairwise (e · * e · = 0)) (hsum : ∑ᶠ i, e i = 1)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsSpecialMultiserial R (Ideal.span {e i} : Ideal R)) :
    IsLeftSpecialMultiserial R :=
  ⟨exists_fin_complete_primitive_of_finite (fun I ↦ Module.IsSpecialMultiserial R ↥I)
    e hortho hsum hprim hmod⟩

/-- Construct `Ring.IsLeftBiserial R` from a `Fintype`-indexed complete primitive orthogonal
idempotent family with biserial left ideals. -/
theorem IsLeftBiserial.of_fintype {ι : Type*} [Fintype ι] (e : ι → R)
    (hcoi : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsBiserial R (Ideal.span {e i} : Ideal R)) : IsLeftBiserial R :=
  ⟨exists_fin_complete_primitive_of_fintype (fun I ↦ Module.IsBiserial R ↥I) e hcoi hprim hmod⟩

/-- Construct `Ring.IsLeftBiserial R` from a `Finite`-indexed primitive orthogonal idempotent
family with `∑ᶠ i, e i = 1` and biserial left ideals. -/
theorem IsLeftBiserial.of_finite {ι : Type*} [Finite ι] (e : ι → R)
    (hortho : Pairwise (e · * e · = 0)) (hsum : ∑ᶠ i, e i = 1)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsBiserial R (Ideal.span {e i} : Ideal R)) : IsLeftBiserial R :=
  ⟨exists_fin_complete_primitive_of_finite (fun I ↦ Module.IsBiserial R ↥I)
    e hortho hsum hprim hmod⟩

/-- Construct `Ring.IsLeftSpecialBiserial R` from a `Fintype`-indexed complete primitive orthogonal
idempotent family with special biserial left ideals. -/
theorem IsLeftSpecialBiserial.of_fintype {ι : Type*} [Fintype ι] (e : ι → R)
    (hcoi : CompleteOrthogonalIdempotents e) (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsSpecialBiserial R (Ideal.span {e i} : Ideal R)) :
    IsLeftSpecialBiserial R :=
  ⟨exists_fin_complete_primitive_of_fintype (fun I ↦ Module.IsSpecialBiserial R ↥I)
    e hcoi hprim hmod⟩

/-- Construct `Ring.IsLeftSpecialBiserial R` from a `Finite`-indexed primitive orthogonal
idempotent family with `∑ᶠ i, e i = 1` and special biserial left ideals. -/
theorem IsLeftSpecialBiserial.of_finite {ι : Type*} [Finite ι] (e : ι → R)
    (hortho : Pairwise (e · * e · = 0)) (hsum : ∑ᶠ i, e i = 1)
    (hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hmod : ∀ i, Module.IsSpecialBiserial R (Ideal.span {e i} : Ideal R)) :
    IsLeftSpecialBiserial R :=
  ⟨exists_fin_complete_primitive_of_finite (fun I ↦ Module.IsSpecialBiserial R ↥I)
    e hortho hsum hprim hmod⟩

end RingIndexing

end Ring

/-! ### 3. Uniserial Permanence, Radical-Zero Modules, and the Module Hierarchy Diamond -/

namespace Module

section UniserialPermanence

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace IsUniserial

/-- Any order embedding `Submodule R M ↪o Submodule S P` pulls uniseriality back from `P` to `M`. -/
theorem of_orderEmbedding {S : Type*} [Ring S] {P : Type*} [AddCommGroup P]
    [Module S P] [IsUniserial S P] (f : Submodule R M ↪o Submodule S P) : IsUniserial R M :=
  ⟨fun N₁ N₂ ↦ by simpa only [f.le_iff_le] using IsUniserial.le_total (f N₁) (f N₂)⟩

/-- Every subsingleton `R`-module is uniserial. -/
instance (priority := 100) of_subsingleton [Subsingleton M] : IsUniserial R M :=
  ⟨fun N₁ N₂ ↦ Or.inl (Subsingleton.elim N₁ N₂).le⟩

/-- Every simple `R`-module is uniserial, since its only submodules are `⊥` and `⊤`. -/
instance (priority := 100) of_isSimpleModule [IsSimpleModule R M] : IsUniserial R M :=
  ⟨fun N₁ N₂ ↦ (eq_bot_or_eq_top N₁).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩

/-- Uniseriality pulls back along an injective `R`-linear map `f : N →ₗ[R] M`. -/
theorem of_injective [IsUniserial R M] {f : N →ₗ[R] M} (hf : Function.Injective f) :
    IsUniserial R N :=
  ⟨fun L₁ L₂ ↦ by
    simpa only [Submodule.map_le_map_iff_of_injective hf] using
      IsUniserial.le_total (L₁.map f) (L₂.map f)⟩

/-- Every submodule of a uniserial `R`-module is uniserial. -/
instance instSubmodule [IsUniserial R M] (L : Submodule R M) : IsUniserial R L :=
  IsUniserial.submodule L

/-- Uniseriality pushes forward along a surjective `R`-linear map `f : M →ₗ[R] N`. -/
theorem of_surjective [IsUniserial R M] {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    IsUniserial R N :=
  ⟨fun L₁ L₂ ↦ by
    simpa only [Submodule.comap_le_comap_iff_of_surjective hf] using
      IsUniserial.le_total (L₁.comap f) (L₂.comap f)⟩

/-- Every quotient module of a uniserial `R`-module is uniserial. -/
instance instQuotient [IsUniserial R M] (L : Submodule R M) : IsUniserial R (M ⧸ L) :=
  IsUniserial.quotient L

end IsUniserial

end UniserialPermanence

section DivisionRingUniserial

/-- Every uniserial left vector space over a division ring `K` is cyclic (`K ∙ v = ⊤`). -/
theorem IsUniserial.exists_span_singleton_eq_top {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [IsUniserial K V] : ∃ v : V, (K ∙ v) = ⊤ := by
  by_cases hne : ∃ v : V, v ≠ 0
  · obtain ⟨v, hv⟩ := hne
    refine ⟨v, eq_top_iff.mpr fun w _ ↦ ?_⟩
    rcases IsUniserial.le_total (K ∙ w) (K ∙ v) with hle | hle
    · exact hle (Submodule.mem_span_singleton_self w)
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle (Submodule.mem_span_singleton_self v))
      have hc0 : c ≠ 0 := by rintro rfl; exact hv (by simpa using hc.symm)
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩
  · push Not at hne
    exact ⟨0, eq_top_iff.mpr fun w _ ↦ by simp [hne w]⟩

end DivisionRingUniserial

section ModuleHierarchy

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma iSup_fin_two_eq_sup {α : Type*} [CompleteLattice α] (W : Fin 2 → α) :
    (⨆ k : Fin 2, W k) = W 0 ⊔ W 1 :=
  le_antisymm (iSup_le fun i ↦ by fin_cases i <;> simp)
    (sup_le (le_iSup W 0) (le_iSup W 1))

/-- Any `R`-module with `Module.jacobson R M = ⊥` is special biserial (`U = ⊥, V = ⊥`). -/
theorem IsSpecialBiserial.of_jacobson_eq_bot (hjac : Module.jacobson R M = ⊥) :
    IsSpecialBiserial R M :=
  ⟨⟨⊥, ⊥, inferInstance, inferInstance, by simp [hjac], Or.inl (bot_inf_eq _)⟩⟩

variable (R M) in
/-- Every semisimple `R`-module has vanishing Jacobson radical `Module.jacobson R M = ⊥`. -/
theorem jacobson_eq_bot_of_isSemisimpleModule [IsSemisimpleModule R M] :
    Module.jacobson R M = ⊥ := by
  rw [TauCeti.Module.jacobson_eq_radical]
  obtain ⟨C, hC⟩ := exists_isCompl (Order.radical (Submodule R M))
  have htop : C = ⊤ := Order.radical_nongenerating hC.symm.sup_eq_top
  simpa [htop] using hC.inf_eq_bot

namespace IsSpecialBiserial

/-- Every semisimple `R`-module is special biserial. -/
instance (priority := 100) of_isSemisimpleModule [IsSemisimpleModule R M] :
    IsSpecialBiserial R M :=
  .of_jacobson_eq_bot (jacobson_eq_bot_of_isSemisimpleModule R M)

end IsSpecialBiserial

namespace IsUniserial

/-- Every uniserial `R`-module is special biserial (`U = Module.jacobson R M, V = ⊥`). -/
instance (priority := 100) isSpecialBiserial [IsUniserial R M] :
    IsSpecialBiserial R M :=
  ⟨⟨Module.jacobson R M, ⊥, inferInstance, inferInstance, sup_bot_eq _, Or.inl (inf_bot_eq _)⟩⟩

end IsUniserial

namespace IsSpecialBiserial

/-- Every special biserial `R`-module is biserial. -/
instance (priority := 100) isBiserial [h : IsSpecialBiserial R M] :
    IsBiserial R M :=
  let ⟨U, V, hU, hV, hsup, _⟩ := h.1; ⟨⟨U, V, hU, hV, hsup⟩⟩

/-- Every special biserial `R`-module is special multiserial (indexed by `Fin 2` via `![U, V]`). -/
instance (priority := 100) isSpecialMultiserial [h : IsSpecialBiserial R M] :
    IsSpecialMultiserial R M := by
  obtain ⟨U, V, hU, hV, hsup, hinter⟩ := h.1
  refine ⟨⟨2, ![U, V], fun i ↦ by fin_cases i; exacts [hU, hV],
    (iSup_fin_two_eq_sup ![U, V]).trans hsup, fun i j hij ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hinter
  · have hcomm : ![U, V] ⟨1, by decide⟩ ⊓ ![U, V] ⟨0, by decide⟩ = U ⊓ V := by simp [inf_comm]
    exact hcomm ▸ hinter
  · exact False.elim (hij rfl)

end IsSpecialBiserial

namespace IsBiserial

/-- Every biserial `R`-module is multiserial (indexed by `Fin 2` via `![U, V]`). -/
instance (priority := 100) isMultiserial [h : IsBiserial R M] :
    IsMultiserial R M := by
  obtain ⟨U, V, hU, hV, hsup⟩ := h.1
  exact ⟨⟨2, ![U, V], fun i ↦ by fin_cases i; exacts [hU, hV],
    (iSup_fin_two_eq_sup ![U, V]).trans hsup⟩⟩

end IsBiserial

namespace IsSpecialMultiserial

/-- Every special multiserial `R`-module is multiserial. -/
instance (priority := 100) isMultiserial [h : IsSpecialMultiserial R M] :
    IsMultiserial R M :=
  let ⟨m, V, hunis, hsup, _⟩ := h.1; ⟨⟨m, V, hunis, hsup⟩⟩

end IsSpecialMultiserial

/-- If `Module.jacobson R M` is a supremum of uniserial submodules indexed by `ι` with
`Fintype.card ι ≤ 2` and `⊥` or simple off-diagonal intersections, then `M` is special biserial. -/
theorem IsSpecialBiserial.of_card_le_two {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ 2)
    (V : ι → Submodule R M) (hunis : ∀ i, IsUniserial R (V i))
    (hsup : (⨆ i, V i) = Module.jacobson R M)
    (hinter : ∀ i j, i ≠ j → V i ⊓ V j = ⊥ ∨ IsSimpleModule R ↥(V i ⊓ V j)) :
    IsSpecialBiserial R M := by
  let e := Fintype.equivFin ι
  set n := Fintype.card ι
  have hsup' : (⨆ k : Fin n, V (e.symm k)) = Module.jacobson R M := by
    simpa only [e.symm.iSup_comp] using hsup
  interval_cases n
  · rw [iSup_of_empty] at hsup'; exact .of_jacobson_eq_bot hsup'.symm
  · rw [ciSup_unique] at hsup'
    exact ⟨⟨V (e.symm 0), ⊥, hunis (e.symm 0), inferInstance,
      (sup_bot_eq _).trans hsup', Or.inl (inf_bot_eq _)⟩⟩
  · rw [iSup_fin_two_eq_sup] at hsup'
    exact ⟨⟨V (e.symm 0), V (e.symm 1), hunis (e.symm 0), hunis (e.symm 1), hsup',
      hinter (e.symm 0) (e.symm 1) (e.symm.injective.ne (by decide))⟩⟩

/-- `Finite`-indexed variant of `Module.IsSpecialBiserial.of_card_le_two` using `Nat.card ι ≤ 2`. -/
theorem IsSpecialBiserial.of_natCard_le_two {ι : Type*} [Finite ι] (hcard : Nat.card ι ≤ 2)
    (V : ι → Submodule R M) (hunis : ∀ i, IsUniserial R (V i))
    (hsup : (⨆ i, V i) = Module.jacobson R M)
    (hinter : ∀ i j, i ≠ j → V i ⊓ V j = ⊥ ∨ IsSimpleModule R ↥(V i ⊓ V j)) :
    IsSpecialBiserial R M := by
  let _ := Fintype.ofFinite ι; rw [Nat.card_eq_fintype_card] at hcard
  exact .of_card_le_two hcard V hunis hsup hinter

/-- Two-branch collapse criterion for `Module.IsBiserial` when `Fintype.card ι ≤ 2`. -/
theorem IsBiserial.of_card_le_two {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ 2)
    (V : ι → Submodule R M) (hunis : ∀ i, IsUniserial R (V i))
    (hsup : (⨆ i, V i) = Module.jacobson R M) : IsBiserial R M := by
  let e := Fintype.equivFin ι
  set n := Fintype.card ι
  have hsup' : (⨆ k : Fin n, V (e.symm k)) = Module.jacobson R M := by
    simpa only [e.symm.iSup_comp] using hsup
  interval_cases n
  · rw [iSup_of_empty] at hsup'; exact (IsSpecialBiserial.of_jacobson_eq_bot hsup'.symm).isBiserial
  · rw [ciSup_unique] at hsup'
    exact ⟨⟨V (e.symm 0), ⊥, hunis (e.symm 0), inferInstance, (sup_bot_eq _).trans hsup'⟩⟩
  · rw [iSup_fin_two_eq_sup] at hsup'
    exact ⟨⟨V (e.symm 0), V (e.symm 1), hunis (e.symm 0), hunis (e.symm 1), hsup'⟩⟩

/-- `Finite`-indexed variant of `Module.IsBiserial.of_card_le_two` using `Nat.card ι ≤ 2`. -/
theorem IsBiserial.of_natCard_le_two {ι : Type*} [Finite ι] (hcard : Nat.card ι ≤ 2)
    (V : ι → Submodule R M) (hunis : ∀ i, IsUniserial R (V i))
    (hsup : (⨆ i, V i) = Module.jacobson R M) : IsBiserial R M := by
  let _ := Fintype.ofFinite ι; rw [Nat.card_eq_fintype_card] at hcard
  exact .of_card_le_two hcard V hunis hsup

end ModuleHierarchy

end Module

/-! ### 4. Semilinear Bijection, Linear Equivalence, and Submodule Top Transfers -/

section SemilinearTransfers

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S} [RingHomSurjective σ]

private def restrictMapSemilinear (f : M →ₛₗ[σ] N) (P : Submodule R M) : P →ₛₗ[σ] P.map f where
  toFun x := ⟨f x.1, Submodule.mem_map_of_mem x.2⟩
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_smul' r x := Subtype.ext (f.map_smulₛₗ r x.1)

private lemma bijective_restrictMapSemilinear {f : M →ₛₗ[σ] N} (hf : Function.Bijective f)
    (P : Submodule R M) : Function.Bijective (restrictMapSemilinear f P) := by
  refine ⟨fun x y h ↦ Subtype.ext (hf.1 (congrArg Subtype.val h)), fun y ↦ ?_⟩
  obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp y.2; exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩

/-- A bijective `σ`-semilinear map (`[RingHomSurjective σ]`) preserves and reflects
`Module.IsUniserial`. -/
theorem LinearMap.isUniserial_iff_of_bijective (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.IsUniserial R M ↔ Module.IsUniserial S N := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  exact ⟨fun _ ↦ .of_orderEmbedding e.symm.toOrderEmbedding,
    fun _ ↦ .of_orderEmbedding e.toOrderEmbedding⟩

private lemma map_isUniserial_iff_of_bijective {f : M →ₛₗ[σ] N} (hf : Function.Bijective f)
    (P : Submodule R M) :
    Module.IsUniserial R P ↔ Module.IsUniserial S ↥(Submodule.orderIsoMapComapOfBijective f hf P) :=
  (restrictMapSemilinear f P).isUniserial_iff_of_bijective (bijective_restrictMapSemilinear hf P)

private lemma symm_isUniserial_of_bijective {f : M →ₛₗ[σ] N} (hf : Function.Bijective f)
    {Q : Submodule S N} (hQ : Module.IsUniserial S Q) :
    Module.IsUniserial R ↥((Submodule.orderIsoMapComapOfBijective f hf).symm Q) := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  refine (map_isUniserial_iff_of_bijective hf (e.symm Q)).mpr ?_
  change Module.IsUniserial S ↥(e (e.symm Q))
  exact (e.apply_symm_apply Q).symm ▸ hQ

private lemma map_zero_or_simple_iff_of_bijective {f : M →ₛₗ[σ] N} (hf : Function.Bijective f)
    (P Q : Submodule R M) :
    (P ⊓ Q = ⊥ ∨ IsSimpleModule R ↥(P ⊓ Q)) ↔
      (Submodule.orderIsoMapComapOfBijective f hf P ⊓
          Submodule.orderIsoMapComapOfBijective f hf Q = ⊥ ∨
        IsSimpleModule S ↥(Submodule.orderIsoMapComapOfBijective f hf P ⊓
          Submodule.orderIsoMapComapOfBijective f hf Q)) := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  change (P ⊓ Q = ⊥ ∨ IsSimpleModule R ↥(P ⊓ Q)) ↔ (e P ⊓ e Q = ⊥ ∨ IsSimpleModule S ↥(e P ⊓ e Q))
  rw [← e.map_inf, ← e.map_bot, e.eq_iff_eq]
  exact or_congr Iff.rfl ((restrictMapSemilinear f (P ⊓ Q)).isSimpleModule_iff_of_bijective
    (bijective_restrictMapSemilinear hf (P ⊓ Q)))

private lemma symm_zero_or_simple_of_bijective {f : M →ₛₗ[σ] N} (hf : Function.Bijective f)
    {P Q : Submodule S N} (h : P ⊓ Q = ⊥ ∨ IsSimpleModule S ↥(P ⊓ Q)) :
    (Submodule.orderIsoMapComapOfBijective f hf).symm P ⊓
        (Submodule.orderIsoMapComapOfBijective f hf).symm Q = ⊥ ∨
      IsSimpleModule R ↥((Submodule.orderIsoMapComapOfBijective f hf).symm P ⊓
        (Submodule.orderIsoMapComapOfBijective f hf).symm Q) := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  refine (map_zero_or_simple_iff_of_bijective hf (e.symm P) (e.symm Q)).mpr ?_
  change e (e.symm P) ⊓ e (e.symm Q) = ⊥ ∨ IsSimpleModule S ↥(e (e.symm P) ⊓ e (e.symm Q))
  rw [e.apply_symm_apply, e.apply_symm_apply]; exact h

/-- A bijective `σ`-semilinear map (`[RingHomSurjective σ]`) preserves and reflects
`Module.IsMultiserial`. -/
theorem LinearMap.isMultiserial_iff_of_bijective (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.IsMultiserial R M ↔ Module.IsMultiserial S N := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  have hjac : e (Module.jacobson R M) = Module.jacobson S N := Module.map_jacobson_of_bijective hf
  rw [Module.isMultiserial_iff, Module.isMultiserial_iff]
  refine ⟨fun ⟨m, V, hV, hsup⟩ ↦ ⟨m, fun i ↦ e (V i),
      fun i ↦ (map_isUniserial_iff_of_bijective hf (V i)).mp (hV i),
      by rw [← e.map_iSup, hsup, hjac]⟩,
    fun ⟨m, W, hW, hsup⟩ ↦ ⟨m, fun i ↦ e.symm (W i),
      fun i ↦ symm_isUniserial_of_bijective hf (hW i),
      e.injective (by
        rw [e.map_iSup, hjac, ← hsup]; exact iSup_congr fun i ↦ e.apply_symm_apply (W i))⟩⟩

/-- A bijective `σ`-semilinear map (`[RingHomSurjective σ]`) preserves and reflects
`Module.IsSpecialMultiserial`. -/
theorem LinearMap.isSpecialMultiserial_iff_of_bijective (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) :
    Module.IsSpecialMultiserial R M ↔ Module.IsSpecialMultiserial S N := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  have hjac : e (Module.jacobson R M) = Module.jacobson S N := Module.map_jacobson_of_bijective hf
  rw [Module.isSpecialMultiserial_iff, Module.isSpecialMultiserial_iff]
  refine ⟨fun ⟨m, V, hV, hsup, hinter⟩ ↦
      ⟨m, fun i ↦ e (V i), fun i ↦ (map_isUniserial_iff_of_bijective hf (V i)).mp (hV i),
        by rw [← e.map_iSup, hsup, hjac],
        fun i j hij ↦ (map_zero_or_simple_iff_of_bijective hf (V i) (V j)).mp (hinter i j hij)⟩,
    fun ⟨m, W, hW, hsup, hinter⟩ ↦
      ⟨m, fun i ↦ e.symm (W i), fun i ↦ symm_isUniserial_of_bijective hf (hW i),
        e.injective (by
          rw [e.map_iSup, hjac, ← hsup]; exact iSup_congr fun i ↦ e.apply_symm_apply (W i)),
        fun i j hij ↦ symm_zero_or_simple_of_bijective hf (hinter i j hij)⟩⟩

/-- A bijective `σ`-semilinear map (`[RingHomSurjective σ]`) preserves and reflects
`Module.IsBiserial`. -/
theorem LinearMap.isBiserial_iff_of_bijective (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.IsBiserial R M ↔ Module.IsBiserial S N := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  have hjac : e (Module.jacobson R M) = Module.jacobson S N := Module.map_jacobson_of_bijective hf
  rw [Module.isBiserial_iff, Module.isBiserial_iff]
  exact ⟨fun ⟨U, V, hU, hV, hsup⟩ ↦
      ⟨e U, e V, (map_isUniserial_iff_of_bijective hf U).mp hU,
        (map_isUniserial_iff_of_bijective hf V).mp hV, by rw [← e.map_sup, hsup, hjac]⟩,
    fun ⟨U, V, hU, hV, hsup⟩ ↦
      ⟨e.symm U, e.symm V, symm_isUniserial_of_bijective hf hU,
        symm_isUniserial_of_bijective hf hV,
        e.injective (by rw [e.map_sup, e.apply_symm_apply, e.apply_symm_apply, hjac, hsup])⟩⟩

/-- A bijective `σ`-semilinear map (`[RingHomSurjective σ]`) preserves and reflects
`Module.IsSpecialBiserial`. -/
theorem LinearMap.isSpecialBiserial_iff_of_bijective (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) :
    Module.IsSpecialBiserial R M ↔ Module.IsSpecialBiserial S N := by
  let e := Submodule.orderIsoMapComapOfBijective f hf
  have hjac : e (Module.jacobson R M) = Module.jacobson S N := Module.map_jacobson_of_bijective hf
  rw [Module.isSpecialBiserial_iff, Module.isSpecialBiserial_iff]
  exact ⟨fun ⟨U, V, hU, hV, hsup, hinter⟩ ↦
      ⟨e U, e V, (map_isUniserial_iff_of_bijective hf U).mp hU,
        (map_isUniserial_iff_of_bijective hf V).mp hV, by rw [← e.map_sup, hsup, hjac],
        (map_zero_or_simple_iff_of_bijective hf U V).mp hinter⟩,
    fun ⟨U, V, hU, hV, hsup, hinter⟩ ↦
      ⟨e.symm U, e.symm V, symm_isUniserial_of_bijective hf hU,
        symm_isUniserial_of_bijective hf hV,
        e.injective (by rw [e.map_sup, e.apply_symm_apply, e.apply_symm_apply, hjac, hsup]),
        symm_zero_or_simple_of_bijective hf hinter⟩⟩

end SemilinearTransfers

section LinearEquivTransfers

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects `Module.IsUniserial`. -/
theorem LinearEquiv.isUniserial_iff (e : M ≃ₗ[R] N) :
    Module.IsUniserial R M ↔ Module.IsUniserial R N :=
  e.toLinearMap.isUniserial_iff_of_bijective e.bijective

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects `Module.IsMultiserial`. -/
theorem LinearEquiv.isMultiserial_iff (e : M ≃ₗ[R] N) :
    Module.IsMultiserial R M ↔ Module.IsMultiserial R N :=
  e.toLinearMap.isMultiserial_iff_of_bijective e.bijective

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects
`Module.IsSpecialMultiserial`. -/
theorem LinearEquiv.isSpecialMultiserial_iff (e : M ≃ₗ[R] N) :
    Module.IsSpecialMultiserial R M ↔ Module.IsSpecialMultiserial R N :=
  e.toLinearMap.isSpecialMultiserial_iff_of_bijective e.bijective

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects `Module.IsBiserial`. -/
theorem LinearEquiv.isBiserial_iff (e : M ≃ₗ[R] N) :
    Module.IsBiserial R M ↔ Module.IsBiserial R N :=
  e.toLinearMap.isBiserial_iff_of_bijective e.bijective

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects `Module.IsSpecialBiserial`. -/
theorem LinearEquiv.isSpecialBiserial_iff (e : M ≃ₗ[R] N) :
    Module.IsSpecialBiserial R M ↔ Module.IsSpecialBiserial R N :=
  e.toLinearMap.isSpecialBiserial_iff_of_bijective e.bijective

/-- The top submodule `(⊤ : Submodule R M)` is uniserial if and only if `M` is uniserial. -/
@[simp] theorem Submodule.isUniserial_top_iff :
    Module.IsUniserial R (⊤ : Submodule R M) ↔ Module.IsUniserial R M :=
  (Submodule.topEquiv (R := R) (M := M)).isUniserial_iff

/-- The top submodule `(⊤ : Submodule R M)` is multiserial if and only if `M` is multiserial. -/
@[simp] theorem Submodule.isMultiserial_top_iff :
    Module.IsMultiserial R (⊤ : Submodule R M) ↔ Module.IsMultiserial R M :=
  (Submodule.topEquiv (R := R) (M := M)).isMultiserial_iff

/-- The top submodule `(⊤ : Submodule R M)` is special multiserial if and only if `M` is special
multiserial. -/
@[simp] theorem Submodule.isSpecialMultiserial_top_iff :
    Module.IsSpecialMultiserial R (⊤ : Submodule R M) ↔ Module.IsSpecialMultiserial R M :=
  (Submodule.topEquiv (R := R) (M := M)).isSpecialMultiserial_iff

/-- The top submodule `(⊤ : Submodule R M)` is biserial if and only if `M` is biserial. -/
@[simp] theorem Submodule.isBiserial_top_iff :
    Module.IsBiserial R (⊤ : Submodule R M) ↔ Module.IsBiserial R M :=
  (Submodule.topEquiv (R := R) (M := M)).isBiserial_iff

/-- The top submodule `(⊤ : Submodule R M)` is special biserial if and only if `M` is special
biserial. -/
@[simp] theorem Submodule.isSpecialBiserial_top_iff :
    Module.IsSpecialBiserial R (⊤ : Submodule R M) ↔ Module.IsSpecialBiserial R M :=
  (Submodule.topEquiv (R := R) (M := M)).isSpecialBiserial_iff

end LinearEquivTransfers

/-! ### 5. Ring-Level Hierarchy, Local and Artinian Rings, and Ring Isomorphism Transfers -/

namespace Ring

section RingHierarchy

variable {R : Type*} [Ring R]

namespace IsLeftSpecialBiserial

/-- Every left special biserial ring is left biserial. -/
instance (priority := 100) isLeftBiserial [h : IsLeftSpecialBiserial R] :
    IsLeftBiserial R :=
  let ⟨n, e, hcoi, hprim, hmod⟩ := h.1; ⟨⟨n, e, hcoi, hprim, fun i ↦ (hmod i).isBiserial⟩⟩

/-- Every left special biserial ring is left special multiserial. -/
instance (priority := 100) isLeftSpecialMultiserial
    [h : IsLeftSpecialBiserial R] : IsLeftSpecialMultiserial R :=
  let ⟨n, e, hcoi, hprim, hmod⟩ := h.1
  ⟨⟨n, e, hcoi, hprim, fun i ↦ (hmod i).isSpecialMultiserial⟩⟩

end IsLeftSpecialBiserial

namespace IsLeftBiserial

/-- Every left biserial ring is left multiserial. -/
instance (priority := 100) isLeftMultiserial [h : IsLeftBiserial R] :
    IsLeftMultiserial R :=
  let ⟨n, e, hcoi, hprim, hmod⟩ := h.1; ⟨⟨n, e, hcoi, hprim, fun i ↦ (hmod i).isMultiserial⟩⟩

end IsLeftBiserial

namespace IsLeftSpecialMultiserial

/-- Every left special multiserial ring is left multiserial. -/
instance (priority := 100) isLeftMultiserial
    [h : IsLeftSpecialMultiserial R] : IsLeftMultiserial R :=
  let ⟨n, e, hcoi, hprim, hmod⟩ := h.1; ⟨⟨n, e, hcoi, hprim, fun i ↦ (hmod i).isMultiserial⟩⟩

end IsLeftSpecialMultiserial

end RingHierarchy

section LocalRingCharacterization

variable {R : Type*} [Ring R] [IsLocalRing R]

private lemma local_left_prop_iff (P : Ideal R → Prop) :
    (∃ (n : ℕ) (e : Fin n → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
        ∀ i, P (Ideal.span {e i} : Ideal R)) ↔ P (⊤ : Ideal R) := by
  refine ⟨fun ⟨n, e, hcoi, hprim, hP⟩ ↦ ?_, fun htop ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (zero_ne_one (α := R) (by simpa using hcoi.complete))
    · let i₀ : Fin n := ⟨0, hn⟩
      have hei : e i₀ = 1 :=
        ((hprim i₀).isIdempotentElem.eq_zero_or_eq_one_of_isLocalRing.resolve_left
          (hprim i₀).ne_zero)
      simpa only [hei, Ideal.span_singleton_one] using hP i₀
  · refine ⟨1, fun _ : Fin 1 ↦ (1 : R),
      (CompleteOrthogonalIdempotents.unique_iff (I := Fin 1)).mpr rfl,
      fun _ ↦ TauCeti.isPrimitiveIdempotent_one, fun _ ↦ ?_⟩
    simpa only [Ideal.span_singleton_one] using htop

/-- Over a local ring `R`, `Ring.IsLeftMultiserial R` ↔ `Module.IsMultiserial R R`. -/
theorem isLeftMultiserial_iff_isMultiserial : IsLeftMultiserial R ↔ Module.IsMultiserial R R :=
  (isLeftMultiserial_iff R).trans <| (local_left_prop_iff (fun I ↦ Module.IsMultiserial R ↥I)).trans
    Submodule.isMultiserial_top_iff

/-- Over a local ring `R`, `Ring.IsLeftSpecialMultiserial R` is equivalent to
`Module.IsSpecialMultiserial R R`. -/
theorem isLeftSpecialMultiserial_iff_isSpecialMultiserial :
    IsLeftSpecialMultiserial R ↔ Module.IsSpecialMultiserial R R := by
  rw [isLeftSpecialMultiserial_iff, local_left_prop_iff (Module.IsSpecialMultiserial R ↥·),
    Submodule.isSpecialMultiserial_top_iff]

/-- Over a local ring `R`, `Ring.IsLeftBiserial R` is equivalent to `Module.IsBiserial R R`. -/
theorem isLeftBiserial_iff_isBiserial : IsLeftBiserial R ↔ Module.IsBiserial R R :=
  (isLeftBiserial_iff R).trans <| (local_left_prop_iff (fun I ↦ Module.IsBiserial R ↥I)).trans
    Submodule.isBiserial_top_iff

/-- Over a local ring `R`, `Ring.IsLeftSpecialBiserial R` is equivalent to
`Module.IsSpecialBiserial R R`. -/
theorem isLeftSpecialBiserial_iff_isSpecialBiserial :
    IsLeftSpecialBiserial R ↔ Module.IsSpecialBiserial R R := by
  rw [isLeftSpecialBiserial_iff, local_left_prop_iff (Module.IsSpecialBiserial R ↥·),
    Submodule.isSpecialBiserial_top_iff]

namespace IsLeftSpecialBiserial

/-- Any local ring whose left regular module is uniserial is left special biserial. -/
instance (priority := 100) of_isLocalRing_of_isUniserial
    [Module.IsUniserial R R] : IsLeftSpecialBiserial R :=
  isLeftSpecialBiserial_iff_isSpecialBiserial.mpr inferInstance

end IsLeftSpecialBiserial

end LocalRingCharacterization

section ArtinianKrullSchmidt

variable {R : Type*} [Ring R] [IsArtinianRing R] {ι : Type*} [Fintype ι] {e : ι → R}

private lemma artinian_left_prop_iff (P : Ideal R → Prop)
    (hcongr : ∀ {I J : Ideal R}, (↥I ≃ₗ[R] ↥J) → (P I ↔ P J))
    (he : CompleteOrthogonalIdempotents e) (hpe : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)) :
    (∃ (n : ℕ) (f : Fin n → R),
      CompleteOrthogonalIdempotents f ∧ (∀ j, TauCeti.IsPrimitiveIdempotent (f j)) ∧
        ∀ j, P (Ideal.span {f j} : Ideal R)) ↔ ∀ i, P (Ideal.span {e i} : Ideal R) := by
  refine ⟨fun ⟨n, f, hf, hpf, hP⟩ i ↦ ?_,
    fun h ↦ exists_fin_complete_primitive_of_fintype P e he hpe h⟩
  obtain ⟨σ, hφ⟩ := he.exists_equiv_linearEquiv_span_singleton hf hpe hpf
  obtain ⟨φ⟩ := hφ i; exact (hcongr φ).mpr (hP (σ i))

/-- Over a left Artinian ring, `Ring.IsLeftMultiserial R` may be checked on any fixed complete
family of primitive orthogonal idempotents. -/
theorem isLeftMultiserial_iff_of_complete_primitive (he : CompleteOrthogonalIdempotents e)
    (hpe : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)) :
    IsLeftMultiserial R ↔ ∀ i, Module.IsMultiserial R (Ideal.span {e i} : Ideal R) :=
  (isLeftMultiserial_iff R).trans <|
    artinian_left_prop_iff (fun I ↦ Module.IsMultiserial R ↥I)
      (fun φ ↦ φ.isMultiserial_iff) he hpe

/-- Over a left Artinian ring, `Ring.IsLeftSpecialMultiserial R` may be checked on any fixed
complete family of primitive orthogonal idempotents. -/
theorem isLeftSpecialMultiserial_iff_of_complete_primitive (he : CompleteOrthogonalIdempotents e)
    (hpe : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)) :
    IsLeftSpecialMultiserial R ↔
      ∀ i, Module.IsSpecialMultiserial R (Ideal.span {e i} : Ideal R) :=
  (isLeftSpecialMultiserial_iff R).trans <|
    artinian_left_prop_iff (fun I ↦ Module.IsSpecialMultiserial R ↥I)
      (fun φ ↦ φ.isSpecialMultiserial_iff) he hpe

/-- Over a left Artinian ring, `Ring.IsLeftBiserial R` may be checked on any fixed complete family
of primitive orthogonal idempotents. -/
theorem isLeftBiserial_iff_of_complete_primitive (he : CompleteOrthogonalIdempotents e)
    (hpe : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)) :
    IsLeftBiserial R ↔ ∀ i, Module.IsBiserial R (Ideal.span {e i} : Ideal R) :=
  (isLeftBiserial_iff R).trans <|
    artinian_left_prop_iff (fun I ↦ Module.IsBiserial R ↥I) (fun φ ↦ φ.isBiserial_iff) he hpe

/-- Over a left Artinian ring, `Ring.IsLeftSpecialBiserial R` may be checked on any fixed complete
family of primitive orthogonal idempotents. -/
theorem isLeftSpecialBiserial_iff_of_complete_primitive (he : CompleteOrthogonalIdempotents e)
    (hpe : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)) :
    IsLeftSpecialBiserial R ↔ ∀ i, Module.IsSpecialBiserial R (Ideal.span {e i} : Ideal R) :=
  (isLeftSpecialBiserial_iff R).trans <|
    artinian_left_prop_iff (fun I ↦ Module.IsSpecialBiserial R ↥I)
      (fun φ ↦ φ.isSpecialBiserial_iff) he hpe

end ArtinianKrullSchmidt

end Ring

section RingEquivTransfers

private def spanSingletonSemilinear {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S) (a : R) :
    (Ideal.span {a} : Ideal R) →ₛₗ[σ.toRingHom] (Ideal.span {σ a} : Ideal S) where
  toFun x := ⟨σ x.1, by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
    exact Ideal.mem_span_singleton'.mpr ⟨σ r, by rw [← map_mul, hr]⟩⟩
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)
  map_smul' r x := Subtype.ext (map_mul σ r x.1)

private lemma bijective_spanSingletonSemilinear {R S : Type*} [Ring R] [Ring S]
    (σ : R ≃+* S) (a : R) : Function.Bijective (spanSingletonSemilinear σ a) := by
  refine ⟨fun x y h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)), fun y ↦ ?_⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp y.2
  refine ⟨⟨σ.symm y.1, Ideal.mem_span_singleton'.mpr ⟨σ.symm s, ?_⟩⟩,
    Subtype.ext (σ.apply_symm_apply y.1)⟩
  exact σ.injective (by rw [map_mul, σ.apply_symm_apply, σ.apply_symm_apply, hs])

private lemma ringEquiv_iff {R S : Type*} [Ring R] [Ring S]
    (PR : Ideal R → Prop) (PS : Ideal S → Prop) (σ : R ≃+* S)
    (h₁ : ∀ a : R, PR (Ideal.span {a}) → PS (Ideal.span {σ a}))
    (h₂ : ∀ b : S, PS (Ideal.span {b}) → PR (Ideal.span {σ.symm b})) :
    (∃ (n : ℕ) (e : Fin n → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧
        ∀ i, PR (Ideal.span {e i})) ↔
      ∃ (n : ℕ) (f : Fin n → S),
        CompleteOrthogonalIdempotents f ∧ (∀ i, TauCeti.IsPrimitiveIdempotent (f i)) ∧
          ∀ i, PS (Ideal.span {f i}) :=
  ⟨fun ⟨n, e, hc, hp, hP⟩ ↦ ⟨n, σ.toRingHom ∘ e, hc.map σ.toRingHom, fun i ↦ (hp i).map σ,
    fun i ↦ h₁ (e i) (hP i)⟩,
   fun ⟨n, f, hc, hp, hP⟩ ↦ ⟨n, σ.symm.toRingHom ∘ f, hc.map σ.symm.toRingHom,
    fun i ↦ (hp i).map σ.symm, fun i ↦ h₂ (f i) (hP i)⟩⟩

/-- A ring isomorphism `σ : R ≃+* S` preserves and reflects `Ring.IsLeftMultiserial`. -/
theorem RingEquiv.isLeftMultiserial_iff {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S) :
    Ring.IsLeftMultiserial R ↔ Ring.IsLeftMultiserial S := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  exact (Ring.isLeftMultiserial_iff R).trans <| (ringEquiv_iff
    (fun I ↦ Module.IsMultiserial R ↥I) (fun J ↦ Module.IsMultiserial S ↥J) σ
    (fun a ↦ ((spanSingletonSemilinear σ a).isMultiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ a)).mp)
    (fun b ↦ ((spanSingletonSemilinear σ.symm b).isMultiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ.symm b)).mp)).trans (Ring.isLeftMultiserial_iff S).symm

/-- A ring isomorphism `σ : R ≃+* S` preserves and reflects `Ring.IsLeftSpecialMultiserial`. -/
theorem RingEquiv.isLeftSpecialMultiserial_iff {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S) :
    Ring.IsLeftSpecialMultiserial R ↔ Ring.IsLeftSpecialMultiserial S := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  exact (Ring.isLeftSpecialMultiserial_iff R).trans <| (ringEquiv_iff
    (fun I ↦ Module.IsSpecialMultiserial R ↥I) (fun J ↦ Module.IsSpecialMultiserial S ↥J) σ
    (fun a ↦ ((spanSingletonSemilinear σ a).isSpecialMultiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ a)).mp)
    (fun b ↦ ((spanSingletonSemilinear σ.symm b).isSpecialMultiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ.symm b)).mp)).trans
    (Ring.isLeftSpecialMultiserial_iff S).symm

/-- A ring isomorphism `σ : R ≃+* S` preserves and reflects `Ring.IsLeftBiserial`. -/
theorem RingEquiv.isLeftBiserial_iff {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S) :
    Ring.IsLeftBiserial R ↔ Ring.IsLeftBiserial S := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  exact (Ring.isLeftBiserial_iff R).trans <| (ringEquiv_iff
    (fun I ↦ Module.IsBiserial R ↥I) (fun J ↦ Module.IsBiserial S ↥J) σ
    (fun a ↦ ((spanSingletonSemilinear σ a).isBiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ a)).mp)
    (fun b ↦ ((spanSingletonSemilinear σ.symm b).isBiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ.symm b)).mp)).trans (Ring.isLeftBiserial_iff S).symm

/-- A ring isomorphism `σ : R ≃+* S` preserves and reflects `Ring.IsLeftSpecialBiserial`. -/
theorem RingEquiv.isLeftSpecialBiserial_iff {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S) :
    Ring.IsLeftSpecialBiserial R ↔ Ring.IsLeftSpecialBiserial S := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  exact (Ring.isLeftSpecialBiserial_iff R).trans <| (ringEquiv_iff
    (fun I ↦ Module.IsSpecialBiserial R ↥I) (fun J ↦ Module.IsSpecialBiserial S ↥J) σ
    (fun a ↦ ((spanSingletonSemilinear σ a).isSpecialBiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ a)).mp)
    (fun b ↦ ((spanSingletonSemilinear σ.symm b).isSpecialBiserial_iff_of_bijective
      (bijective_spanSingletonSemilinear σ.symm b)).mp)).trans
    (Ring.isLeftSpecialBiserial_iff S).symm

end RingEquivTransfers
