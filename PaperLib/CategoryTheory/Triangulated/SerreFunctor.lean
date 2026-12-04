module

public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import PaperLib.CategoryTheory.Triangulated.Semiorthogonal
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.CategoryTheory.GradedObject

import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# Bondal–Kapranov Serre Functors, Trace Duality, and Fractional Calabi–Yau Categories

Bondal–Kapranov Serre functors, canonical trace functionals, Yoneda uniqueness of Serre functors,
automatic $\mathrm{Hom}$-finiteness and orthogonal complement admissibility over a field,
Calabi–Yau and fractional Calabi–Yau structures on $k$-linear and pretriangulated categories, and
concrete non-vacuity witnesses on finite-dimensional and graded vector spaces.

## Main declarations

- `CategoryTheory.SerreFunctor`: Bondal–Kapranov Serre functor on a $k$-linear category $C$,
  extending a $k$-linear autoequivalence `C ≌ C` with bifunctorial $k$-linear trace dualities
  `homEquiv X Y : Module.Dual k (X ⟶ Y) ≃ₗ[k] (Y ⟶ S.functor.obj X)`.
- `CategoryTheory.SerreFunctor.trace`, `CategoryTheory.SerreFunctor.homEquiv_symm_apply`,
  `CategoryTheory.SerreFunctor.trace_comp_map`: canonical trace functional, pairing reconstruction,
  and cyclic trace symmetry.
- `CategoryTheory.SerreFunctor.uniqueHom`, `CategoryTheory.SerreFunctor.uniqueIso`,
  `CategoryTheory.SerreFunctor.existsUnique_natTrans_intertwine`,
  `CategoryTheory.SerreFunctor.existsUnique_natIso_intertwine`: canonical Yoneda uniqueness natural
  isomorphism between any two Serre functors intertwining their duality pairings.
- `CategoryTheory.SerreFunctor.CalabiYauStructure`,
  `CategoryTheory.SerreFunctor.FractionalCalabiYauStructure`,
  `CategoryTheory.SerreFunctor.IsCalabiYau`, `CategoryTheory.SerreFunctor.IsFractionalCalabiYau`,
  `CategoryTheory.SerreFunctor.CalabiYauStructure.toFractional`,
  `CategoryTheory.SerreFunctor.CalabiYauStructure.transport`,
  `CategoryTheory.SerreFunctor.FractionalCalabiYauStructure.transport`,
  `CategoryTheory.SerreFunctor.FractionalCalabiYauStructure.scale`: Calabi–Yau and fractional
  Calabi–Yau structures and predicates, unit embedding, Yoneda invariance, and scaling.
- `CategoryTheory.SerreFunctor.finiteDimensional_hom`, `CategoryTheory.SerreFunctor.finite_hom`,
  `CategoryTheory.SerreFunctor.bidualHomEquiv`, `CategoryTheory.SerreFunctor.hom_eq_zero_iff`,
  `CategoryTheory.SerreFunctor.leftOrthogonal_iff_rightOrthogonal_obj`,
  `CategoryTheory.SerreFunctor.rightOrthogonal_iff_leftOrthogonal_inverse_obj`,
  `CategoryTheory.SerreFunctor.isRightAdmissible_rightOrthogonal`,
  `CategoryTheory.SerreFunctor.isLeftAdmissible_leftOrthogonal`,
  `CategoryTheory.SerreFunctor.isTwoSidedAdmissible_rightOrthogonal`,
  `CategoryTheory.SerreFunctor.isTwoSidedAdmissible_leftOrthogonal`: automatic
  $\mathrm{Hom}$-finiteness over a field, natural biduality, morphism-vanishing duality,
  orthogonal exchange, and two-sided
  admissibility of left and right orthogonal complements.
- `CategoryTheory.idSerreFunctorFGModuleCat`, `CategoryTheory.isEmpty_serreFunctor_moduleCat_rat`,
  `CategoryTheory.idSerreFunctorGradedFGModuleCat`,
  `CategoryTheory.isCalabiYau_zero_idSerreFunctorGradedFGModuleCat`,
  `CategoryTheory.isFractionalCalabiYau_zero_two_idSerreFunctorGradedFGModuleCat`,
  `CategoryTheory.not_isCalabiYau_one_idSerreFunctorGradedFGModuleCat`,
  `CategoryTheory.not_isFractionalCalabiYau_one_two_idSerreFunctorGradedFGModuleCat`:
  domain-authentic `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

namespace CategoryTheory

open Limits Pretriangulated ZeroObject
open PaperLib.CategoryTheory (shiftFunctorIterIso)
open PaperLib.CategoryTheory.Functor (iter iterOneIso iterMulIso iterMapIso)

universe u_k v u

section CommRing

variable (k : Type u_k) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- A Bondal–Kapranov Serre functor on a $k$-linear category $C$ over a commutative ring $k$ is a
$k$-linear autoequivalence `C ≌ C` equipped with $k$-linear isomorphisms
`homEquiv X Y : Module.Dual k (X ⟶ Y) ≃ₗ[k] (Y ⟶ functor.obj X)` natural in both variables. -/
structure SerreFunctor extends C ≌ C where
  /-- The underlying forward endofunctor of a Serre functor is additive. -/
  [functor_additive : functor.Additive]
  /-- The underlying forward endofunctor of a Serre functor is $k$-linear. -/
  [functor_linear : functor.Linear k]
  /-- The Serre duality $k$-linear isomorphism
  $\mathrm{Hom}_k(\mathrm{Hom}_C(X, Y), k) \simeq_k \mathrm{Hom}_C(Y, S(X))$. -/
  homEquiv (X Y : C) : Module.Dual k (X ⟶ Y) ≃ₗ[k] (Y ⟶ functor.obj X)
  /-- Naturality of `homEquiv` in the first variable along $f : X' \to X$. -/
  homEquiv_naturality_left {X' X : C} (f : X' ⟶ X) (Y : C) (φ : Module.Dual k (X' ⟶ Y)) :
    homEquiv X Y (φ.comp (Linear.leftComp k Y f)) = homEquiv X' Y φ ≫ functor.map f
  /-- Naturality of `homEquiv` in the second variable along $g : Y \to Y'$. -/
  homEquiv_naturality_right (X : C) {Y Y' : C} (g : Y ⟶ Y') (ψ : Module.Dual k (X ⟶ Y')) :
    homEquiv X Y (ψ.comp (Linear.rightComp k X g)) = g ≫ homEquiv X Y' ψ

attribute [instance] SerreFunctor.functor_additive SerreFunctor.functor_linear

namespace SerreFunctor

section Basic

variable {k C} (S : SerreFunctor k C)

/-- The quasi-inverse functor of a Serre functor is additive. -/
instance instAdditiveInverse : S.inverse.Additive := S.toEquivalence.inverse_additive

/-- The quasi-inverse functor of a Serre functor is $k$-linear. -/
instance instLinearInverse : S.inverse.Linear k := S.toEquivalence.inverseLinear (R := k)

/-- The canonical trace functional $\mathrm{tr}_X : \mathrm{Hom}_C(X, S(X)) \to_k k$ associated to
a Serre functor $S$, defined as the inverse Serre duality image of $\mathrm{id}_{S(X)}$. -/
noncomputable def trace (X : C) : Module.Dual k (X ⟶ S.functor.obj X) :=
  (S.homEquiv X (S.functor.obj X)).symm (𝟙 (S.functor.obj X))

/-- Unfolding identity for `CategoryTheory.SerreFunctor.trace`. -/
theorem trace_def (X : C) :
    S.trace X = (S.homEquiv X (S.functor.obj X)).symm (𝟙 (S.functor.obj X)) := rfl

/-- Applying `homEquiv` to the canonical trace functional recovers `𝟙 (S.functor.obj X)`. -/
@[simp, grind =] theorem homEquiv_trace (X : C) :
    S.homEquiv X (S.functor.obj X) (S.trace X) = 𝟙 (S.functor.obj X) :=
  (S.homEquiv X (S.functor.obj X)).apply_symm_apply (𝟙 (S.functor.obj X))

/-- **Pairing reconstruction from the canonical trace functional**: for every $u : Y \to S(X)$ and
$v : X \to Y$, the inverse Serre duality pairing evaluates to $\mathrm{tr}_X(v \gg u)$. -/
@[simp, grind =] theorem homEquiv_symm_apply {X Y : C} (u : Y ⟶ S.functor.obj X) (v : X ⟶ Y) :
    (S.homEquiv X Y).symm u v = S.trace X (v ≫ u) := by
  have h := S.homEquiv_naturality_right X u (S.trace X)
  rw [homEquiv_trace, Category.comp_id] at h
  exact LinearMap.congr_fun ((S.homEquiv X Y).symm_apply_eq.mpr h.symm) v

/-- Evaluating the canonical trace functional on `v ≫ S.homEquiv X Y φ` recovers `φ v`. -/
@[simp, grind =] theorem trace_comp_homEquiv {X Y : C} (φ : Module.Dual k (X ⟶ Y)) (v : X ⟶ Y) :
    S.trace X (v ≫ S.homEquiv X Y φ) = φ v := by
  rw [← S.homEquiv_symm_apply, LinearEquiv.symm_apply_apply]

/-- **Cyclic trace symmetry**: $\mathrm{tr}_X(u \gg S(f)) = \mathrm{tr}_{X'}(f \gg u)$ for all
$f : X' \to X$ and $u : X \to S(X')$. -/
@[simp, grind =] theorem trace_comp_map {X' X : C} (f : X' ⟶ X) (u : X ⟶ S.functor.obj X') :
    S.trace X (u ≫ S.functor.map f) = S.trace X' (f ≫ u) := by
  have h := S.homEquiv_naturality_left f (S.functor.obj X') (S.trace X')
  rw [homEquiv_trace, Category.id_comp] at h
  have h_eval :=
    LinearMap.congr_fun ((S.homEquiv X (S.functor.obj X')).symm_apply_eq.mpr h.symm) u
  simpa [homEquiv_symm_apply] using h_eval

/-- Symmetric form of cyclic trace symmetry:
$\mathrm{tr}_{X'}(f \gg u) = \mathrm{tr}_X(u \gg S(f))$ for $f : X' \to X$ and
$u : X \to S(X')$. -/
theorem trace_map_comp {X' X : C} (f : X' ⟶ X) (u : X ⟶ S.functor.obj X') :
    S.trace X' (f ≫ u) = S.trace X (u ≫ S.functor.map f) :=
  (S.trace_comp_map f u).symm

end Basic

/-! ### Canonical Yoneda uniqueness of Serre functors -/

section Uniqueness

variable {k C} (S₁ S₂ : SerreFunctor k C)

/-- The canonical natural transformation `S₁.functor ⟶ S₂.functor` between two Serre functors
intertwining their duality pairings, with components
`S₂.homEquiv X (S₁.functor.obj X) (S₁.trace X)`. -/
noncomputable def uniqueHom : S₁.functor ⟶ S₂.functor where
  app X := S₂.homEquiv X (S₁.functor.obj X) (S₁.trace X)
  naturality {X' X} f := by
    apply (S₂.homEquiv X (S₁.functor.obj X')).symm.injective
    ext v; simp only [homEquiv_symm_apply]
    rw [← Category.assoc v, S₂.trace_comp_homEquiv, S₁.trace_comp_map,
      ← Category.assoc v, S₂.trace_comp_map, ← Category.assoc f, S₂.trace_comp_homEquiv]

/-- The component of `S₁.uniqueHom S₂` at `X` is `S₂.homEquiv X (S₁.functor.obj X) (S₁.trace X)`. -/
@[simp, grind =] theorem uniqueHom_app (X : C) :
    (S₁.uniqueHom S₂).app X = S₂.homEquiv X (S₁.functor.obj X) (S₁.trace X) := rfl

/-- The canonical natural transformation `S₁.uniqueHom S₂` intertwines `S₁.homEquiv` and
`S₂.homEquiv`. -/
@[grind =] theorem homEquiv_comp_uniqueHom_app (X Y : C) (φ : Module.Dual k (X ⟶ Y)) :
    S₁.homEquiv X Y φ ≫ (S₁.uniqueHom S₂).app X = S₂.homEquiv X Y φ := by
  have h := S₂.homEquiv_naturality_right X (S₁.homEquiv X Y φ) (S₁.trace X)
  have hφ : (S₁.trace X).comp (Linear.rightComp k X (S₁.homEquiv X Y φ)) = φ := by
    ext v; simp [Linear.rightComp_apply]
  rw [hφ] at h; exact h.symm

/-- The canonical intertwining natural transformation from a Serre functor to itself is the
identity. -/
@[simp, grind =] theorem uniqueHom_self (S : SerreFunctor k C) :
    S.uniqueHom S = 𝟙 S.functor := by ext X; simp

/-- Composition of canonical intertwining natural transformations between Serre functors. -/
@[simp, grind =] theorem uniqueHom_comp (S₃ : SerreFunctor k C) :
    S₁.uniqueHom S₂ ≫ S₂.uniqueHom S₃ = S₁.uniqueHom S₃ := by
  ext X; simp only [NatTrans.comp_app]
  simpa [uniqueHom_app] using S₂.homEquiv_comp_uniqueHom_app S₃ X (S₁.functor.obj X) (S₁.trace X)

/-- Any natural transformation `α : S₁.functor ⟶ S₂.functor` intertwining `homEquiv` coincides with
`S₁.uniqueHom S₂`. -/
theorem eq_uniqueHom_of_intertwine (α : S₁.functor ⟶ S₂.functor)
    (hα : ∀ (X Y : C) (φ : Module.Dual k (X ⟶ Y)),
      S₁.homEquiv X Y φ ≫ α.app X = S₂.homEquiv X Y φ) :
    α = S₁.uniqueHom S₂ := by
  ext X
  have h := hα X (S₁.functor.obj X) (S₁.trace X)
  rwa [homEquiv_trace, Category.id_comp] at h

/-- **Existence and uniqueness of intertwining natural transformations**: for any two Serre functors
`S₁` and `S₂` on $C$, there exists a unique natural transformation `S₁.functor ⟶ S₂.functor`
intertwining their Serre duality equivalences. -/
theorem existsUnique_natTrans_intertwine :
    ∃! α : S₁.functor ⟶ S₂.functor, ∀ (X Y : C) (φ : Module.Dual k (X ⟶ Y)),
      S₁.homEquiv X Y φ ≫ α.app X = S₂.homEquiv X Y φ :=
  ⟨S₁.uniqueHom S₂, S₁.homEquiv_comp_uniqueHom_app S₂, S₁.eq_uniqueHom_of_intertwine S₂⟩

/-- The canonical natural isomorphism `S₁.functor ≅ S₂.functor` between any two Serre functors on
$C$ intertwining their duality equivalences. -/
noncomputable def uniqueIso : S₁.functor ≅ S₂.functor where
  hom := S₁.uniqueHom S₂
  inv := S₂.uniqueHom S₁
  hom_inv_id := by rw [uniqueHom_comp, uniqueHom_self]
  inv_hom_id := by rw [uniqueHom_comp, uniqueHom_self]

/-- The forward morphism of `S₁.uniqueIso S₂` is `S₁.uniqueHom S₂`. -/
@[simp, grind =] theorem uniqueIso_hom : (S₁.uniqueIso S₂).hom = S₁.uniqueHom S₂ := rfl

/-- The inverse morphism of `S₁.uniqueIso S₂` is `S₂.uniqueHom S₁`. -/
@[simp, grind =] theorem uniqueIso_inv : (S₁.uniqueIso S₂).inv = S₂.uniqueHom S₁ := rfl

/-- The canonical intertwining isomorphism from a Serre functor to itself is `Iso.refl`. -/
@[simp, grind =] theorem uniqueIso_refl (S : SerreFunctor k C) :
    S.uniqueIso S = Iso.refl S.functor := by ext X; simp

/-- The inverse of `S₁.uniqueIso S₂` is `S₂.uniqueIso S₁`. -/
@[simp, grind =] theorem uniqueIso_symm : (S₁.uniqueIso S₂).symm = S₂.uniqueIso S₁ := rfl

/-- Composition of canonical intertwining isomorphisms between Serre functors. -/
@[simp, grind =] theorem uniqueIso_trans (S₃ : SerreFunctor k C) :
    (S₁.uniqueIso S₂).trans (S₂.uniqueIso S₃) = S₁.uniqueIso S₃ := by
  ext : 1; exact S₁.uniqueHom_comp S₂ S₃

/-- **Canonical Yoneda uniqueness of Serre functors**: for any two Serre functors `S₁` and `S₂` on
$C$, there exists a unique natural isomorphism `S₁.functor ≅ S₂.functor` intertwining their Serre
duality equivalences. -/
theorem existsUnique_natIso_intertwine :
    ∃! α : S₁.functor ≅ S₂.functor, ∀ (X Y : C) (φ : Module.Dual k (X ⟶ Y)),
      S₁.homEquiv X Y φ ≫ α.hom.app X = S₂.homEquiv X Y φ := by
  refine ⟨S₁.uniqueIso S₂, S₁.homEquiv_comp_uniqueHom_app S₂, fun α hα ↦ ?_⟩
  ext : 1; exact S₁.eq_uniqueHom_of_intertwine S₂ α.hom hα

end Uniqueness

/-! ### Calabi–Yau and fractional Calabi–Yau structures -/

section CalabiYau

variable {k C} [HasShift C ℤ]

/-- A Calabi–Yau structure of integer dimension $d \in \mathbb{Z}$ relative to a Serre functor $S$
on $C$ is a natural isomorphism `S.functor ≅ shiftFunctor C d`. -/
@[ext] structure CalabiYauStructure (S : SerreFunctor k C) (d : ℤ) where
  /-- The underlying natural isomorphism `S.functor ≅ shiftFunctor C d`. -/
  iso : S.functor ≅ shiftFunctor C d

/-- Predicate asserting that a Serre functor $S$ admits a Calabi–Yau structure of integer
dimension $d \in \mathbb{Z}$. -/
class IsCalabiYau (S : SerreFunctor k C) (d : ℤ) : Prop where
  /-- Existence of a natural isomorphism `S.functor ≅ shiftFunctor C d`. -/
  nonempty_structure : Nonempty (S.CalabiYauStructure d)

/-- Unfolding characterization of `IsCalabiYau`. -/
@[simp, grind =] theorem isCalabiYau_iff (S : SerreFunctor k C) (d : ℤ) :
    S.IsCalabiYau d ↔ Nonempty (S.CalabiYauStructure d) :=
  ⟨fun h ↦ h.nonempty_structure, fun h ↦ ⟨h⟩⟩

/-- A fractional Calabi–Yau structure of fractional dimension $p / q$ ($p \in \mathbb{Z}$,
$q \in \mathbb{N}$) relative to a Serre functor $S$ on $C$ is a natural isomorphism
`iter S.functor q ≅ shiftFunctor C p`. -/
@[ext] structure FractionalCalabiYauStructure (S : SerreFunctor k C) (p : ℤ) (q : ℕ) where
  /-- The underlying natural isomorphism `iter S.functor q ≅ shiftFunctor C p`. -/
  iso : iter S.functor q ≅ shiftFunctor C p

/-- Predicate asserting that a Serre functor $S$ admits a fractional Calabi–Yau structure of
fractional dimension $p / q$ ($p \in \mathbb{Z}$, $q \in \mathbb{N}$). -/
class IsFractionalCalabiYau (S : SerreFunctor k C) (p : ℤ) (q : ℕ) : Prop where
  /-- Existence of a natural isomorphism `iter S.functor q ≅ shiftFunctor C p`. -/
  nonempty_structure : Nonempty (S.FractionalCalabiYauStructure p q)

/-- Unfolding characterization of `IsFractionalCalabiYau`. -/
@[simp, grind =] theorem isFractionalCalabiYau_iff (S : SerreFunctor k C) (p : ℤ) (q : ℕ) :
    S.IsFractionalCalabiYau p q ↔ Nonempty (S.FractionalCalabiYauStructure p q) :=
  ⟨fun h ↦ h.nonempty_structure, fun h ↦ ⟨h⟩⟩

/-- Every Calabi–Yau structure of integer dimension $d$ induces a fractional Calabi–Yau structure
of fractional dimension $d / 1$. -/
def CalabiYauStructure.toFractional {S : SerreFunctor k C} {d : ℤ} (cy : S.CalabiYauStructure d) :
    S.FractionalCalabiYauStructure d 1 where
  iso := iterOneIso S.functor ≪≫ cy.iso

/-- Unfolding identity for `CategoryTheory.SerreFunctor.CalabiYauStructure.toFractional`. -/
theorem CalabiYauStructure.toFractional_def {S : SerreFunctor k C} {d : ℤ}
    (cy : S.CalabiYauStructure d) :
    cy.toFractional = ⟨iterOneIso S.functor ≪≫ cy.iso⟩ := rfl

/-- The underlying natural isomorphism of `cy.toFractional`. -/
@[simp, grind =] theorem CalabiYauStructure.toFractional_iso {S : SerreFunctor k C} {d : ℤ}
    (cy : S.CalabiYauStructure d) :
    cy.toFractional.iso = iterOneIso S.functor ≪≫ cy.iso := rfl

/-- Every $d$-Calabi–Yau Serre functor is fractional Calabi–Yau of dimension $d / 1$. -/
instance instIsFractionalCalabiYauOne (S : SerreFunctor k C) (d : ℤ) [S.IsCalabiYau d] :
    S.IsFractionalCalabiYau d 1 :=
  ⟨⟨(Classical.choice (IsCalabiYau.nonempty_structure (S := S) (d := d))).toFractional⟩⟩

/-- Transport a Calabi–Yau structure of dimension $d$ across the canonical Yoneda isomorphism
between two Serre functors `S₁` and `S₂`. -/
noncomputable def CalabiYauStructure.transport {S₁ S₂ : SerreFunctor k C} {d : ℤ}
    (cy : S₁.CalabiYauStructure d) : S₂.CalabiYauStructure d where
  iso := S₂.uniqueIso S₁ ≪≫ cy.iso

/-- Unfolding identity for `CategoryTheory.SerreFunctor.CalabiYauStructure.transport`. -/
theorem CalabiYauStructure.transport_def {S₁ S₂ : SerreFunctor k C} {d : ℤ}
    (cy : S₁.CalabiYauStructure d) :
    cy.transport (S₂ := S₂) = ⟨S₂.uniqueIso S₁ ≪≫ cy.iso⟩ := rfl

/-- The underlying natural isomorphism of `cy.transport`. -/
@[simp, grind =] theorem CalabiYauStructure.transport_iso {S₁ S₂ : SerreFunctor k C} {d : ℤ}
    (cy : S₁.CalabiYauStructure d) :
    (cy.transport (S₂ := S₂)).iso = S₂.uniqueIso S₁ ≪≫ cy.iso := rfl

/-- Existence of a $d$-Calabi–Yau structure is independent of the choice of Serre functor. -/
theorem isCalabiYau_iff_of_serreFunctor (S₁ S₂ : SerreFunctor k C) (d : ℤ) :
    S₁.IsCalabiYau d ↔ S₂.IsCalabiYau d :=
  ⟨fun ⟨⟨cy⟩⟩ ↦ ⟨⟨cy.transport⟩⟩, fun ⟨⟨cy⟩⟩ ↦ ⟨⟨cy.transport⟩⟩⟩

/-- Transport a fractional Calabi–Yau structure of dimension $p / q$ across the canonical Yoneda
isomorphism between two Serre functors `S₁` and `S₂`. -/
noncomputable def FractionalCalabiYauStructure.transport {S₁ S₂ : SerreFunctor k C} {p : ℤ}
    {q : ℕ} (fcy : S₁.FractionalCalabiYauStructure p q) :
    S₂.FractionalCalabiYauStructure p q where
  iso := iterMapIso (S₂.uniqueIso S₁) q ≪≫ fcy.iso

/-- Unfolding identity for `CategoryTheory.SerreFunctor.FractionalCalabiYauStructure.transport`. -/
theorem FractionalCalabiYauStructure.transport_def {S₁ S₂ : SerreFunctor k C} {p : ℤ} {q : ℕ}
    (fcy : S₁.FractionalCalabiYauStructure p q) :
    fcy.transport (S₂ := S₂) = ⟨iterMapIso (S₂.uniqueIso S₁) q ≪≫ fcy.iso⟩ := rfl

/-- The underlying natural isomorphism of `fcy.transport`. -/
@[simp, grind =] theorem FractionalCalabiYauStructure.transport_iso {S₁ S₂ : SerreFunctor k C}
    {p : ℤ} {q : ℕ} (fcy : S₁.FractionalCalabiYauStructure p q) :
    (fcy.transport (S₂ := S₂)).iso = iterMapIso (S₂.uniqueIso S₁) q ≪≫ fcy.iso := rfl

/-- Existence of a fractional Calabi–Yau structure of dimension $p / q$ is independent of the
choice of Serre functor. -/
theorem isFractionalCalabiYau_iff_of_serreFunctor (S₁ S₂ : SerreFunctor k C) (p : ℤ) (q : ℕ) :
    S₁.IsFractionalCalabiYau p q ↔ S₂.IsFractionalCalabiYau p q :=
  ⟨fun ⟨⟨fcy⟩⟩ ↦ ⟨⟨fcy.transport⟩⟩, fun ⟨⟨fcy⟩⟩ ↦ ⟨⟨fcy.transport⟩⟩⟩

/-- Scaling a fractional Calabi–Yau structure of dimension $p / q$ by $m \in \mathbb{N}$ produces a
fractional Calabi–Yau structure of dimension $(m p) / (m q)$. -/
noncomputable def FractionalCalabiYauStructure.scale {S : SerreFunctor k C} {p : ℤ} {q : ℕ}
    (fcy : S.FractionalCalabiYauStructure p q) (m : ℕ) :
    S.FractionalCalabiYauStructure ((m : ℤ) * p) (m * q) where
  iso := (Nat.mul_comm m q ▸ iterMulIso S.functor q m) ≪≫
    iterMapIso fcy.iso m ≪≫ shiftFunctorIterIso C p m

/-- Unfolding identity for `CategoryTheory.SerreFunctor.FractionalCalabiYauStructure.scale`. -/
theorem FractionalCalabiYauStructure.scale_def {S : SerreFunctor k C} {p : ℤ} {q : ℕ}
    (fcy : S.FractionalCalabiYauStructure p q) (m : ℕ) :
    fcy.scale m = ⟨(Nat.mul_comm m q ▸ iterMulIso S.functor q m) ≪≫
      iterMapIso fcy.iso m ≪≫ shiftFunctorIterIso C p m⟩ := rfl

/-- The underlying natural isomorphism of `fcy.scale m`. -/
@[simp, grind =] theorem FractionalCalabiYauStructure.scale_iso {S : SerreFunctor k C} {p : ℤ}
    {q : ℕ} (fcy : S.FractionalCalabiYauStructure p q) (m : ℕ) :
    (fcy.scale m).iso = (Nat.mul_comm m q ▸ iterMulIso S.functor q m) ≪≫
      iterMapIso fcy.iso m ≪≫ shiftFunctorIterIso C p m := rfl

/-- Scaling `IsFractionalCalabiYau p q` by $m \in \mathbb{N}$ yields
`IsFractionalCalabiYau ((m : ℤ) * p) (m * q)`. -/
theorem IsFractionalCalabiYau.scale {S : SerreFunctor k C} {p : ℤ} {q : ℕ}
    [S.IsFractionalCalabiYau p q] (m : ℕ) :
    S.IsFractionalCalabiYau ((m : ℤ) * p) (m * q) :=
  ⟨⟨(Classical.choice
    (IsFractionalCalabiYau.nonempty_structure (S := S) (p := p) (q := q))).scale m⟩⟩

end CalabiYau

end SerreFunctor

end CommRing

/-! ### Automatic $\mathrm{Hom}$-finiteness, biduality, and admissibility over a field -/

section Field

variable {k : Type u_k} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

namespace SerreFunctor

section HomFinitenessAndOrthogonals

/-- **Automatic $\mathrm{Hom}$-finiteness**: on a $k$-linear category over a field $k$ admitting a
Serre functor $S$, every morphism space `X ⟶ Y` is finite-dimensional over $k$. -/
theorem finiteDimensional_hom (S : SerreFunctor k C) (X Y : C) :
    FiniteDimensional k (X ⟶ Y) := by
  let eBidual : (X ⟶ Y) ≃ₗ[k] Module.Dual k (Module.Dual k (X ⟶ Y)) :=
    (S.functor.homLinearEquiv k X Y ≪≫ₗ (S.homEquiv Y (S.functor.obj X)).symm) ≪≫ₗ
      (S.homEquiv X Y).dualMap
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  by_contra! h
  have h₁ : Cardinal.lift.{u_k, v} (Module.rank k (X ⟶ Y)) <
      Module.rank k (Module.Dual k (X ⟶ Y)) :=
    lift_rank_lt_rank_dual h
  have h₂ : Module.rank k (Module.Dual k (X ⟶ Y)) <
      Module.rank k (Module.Dual k (Module.Dual k (X ⟶ Y))) := by
    convert lift_rank_lt_rank_dual (le_trans (by simpa using h) h₁.le)
    rw [Cardinal.lift_id'.{u_k, v}]
  have heq := eBidual.lift_rank_eq
  rw [← Cardinal.lift_umax.{v, u_k}] at h₁
  rw [Cardinal.lift_id'.{v, u_k}] at heq
  exact lt_irrefl _ (heq ▸ lt_trans h₁ h₂)

/-- Every morphism space `X ⟶ Y` in a $k$-linear category over a field $k$ admitting a Serre
functor is a finitely generated $k$-module. -/
theorem finite_hom (S : SerreFunctor k C) (X Y : C) : Module.Finite k (X ⟶ Y) :=
  S.finiteDimensional_hom X Y

/-- **Natural biduality equivalence**: over a field $k$, evaluation induces a natural $k$-linear
isomorphism `(X ⟶ Y) ≃ₗ[k] Module.Dual k (Y ⟶ S.functor.obj X)` sending `v : X ⟶ Y` to the linear
form `u ↦ S.trace X (v ≫ u)`. -/
noncomputable def bidualHomEquiv (S : SerreFunctor k C) (X Y : C) :
    (X ⟶ Y) ≃ₗ[k] Module.Dual k (Y ⟶ S.functor.obj X) :=
  have := S.finiteDimensional_hom X Y
  Module.evalEquiv k (X ⟶ Y) ≪≫ₗ (S.homEquiv X Y).dualMap.symm

/-- Unfolding identity for `CategoryTheory.SerreFunctor.bidualHomEquiv`. -/
theorem bidualHomEquiv_def (S : SerreFunctor k C) (X Y : C) :
    S.bidualHomEquiv X Y =
      (have := S.finiteDimensional_hom X Y
      Module.evalEquiv k (X ⟶ Y) ≪≫ₗ (S.homEquiv X Y).dualMap.symm) := rfl

/-- Explicit trace formula for `bidualHomEquiv`. -/
@[simp, grind =] theorem bidualHomEquiv_apply (S : SerreFunctor k C) {X Y : C} (v : X ⟶ Y)
    (u : Y ⟶ S.functor.obj X) :
    S.bidualHomEquiv X Y v u = S.trace X (v ≫ u) := by simp [bidualHomEquiv]

/-- Naturality of `bidualHomEquiv` in the first variable along $f : X' \to X$. -/
@[grind =] theorem bidualHomEquiv_naturality_left (S : SerreFunctor k C) {X' X : C}
    (f : X' ⟶ X) (Y : C) (v : X ⟶ Y) (u : Y ⟶ S.functor.obj X') :
    S.bidualHomEquiv X' Y (f ≫ v) u = S.bidualHomEquiv X Y v (u ≫ S.functor.map f) := by
  simp only [bidualHomEquiv_apply]
  rw [Category.assoc f v u, ← S.trace_comp_map f (v ≫ u), Category.assoc v u]

/-- Naturality of `bidualHomEquiv` in the second variable along $g : Y \to Y'$. -/
@[grind =] theorem bidualHomEquiv_naturality_right (S : SerreFunctor k C) (X : C)
    {Y Y' : C} (g : Y ⟶ Y') (v : X ⟶ Y) (u : Y' ⟶ S.functor.obj X) :
    S.bidualHomEquiv X Y' (v ≫ g) u = S.bidualHomEquiv X Y v (g ≫ u) := by
  simp [Category.assoc]

/-- Over a field $k$, `(X ⟶ Y)` is a subsingleton if and only if `(Y ⟶ S.functor.obj X)` is a
subsingleton. -/
theorem subsingleton_hom_iff (S : SerreFunctor k C) (X Y : C) :
    Subsingleton (X ⟶ Y) ↔ Subsingleton (Y ⟶ S.functor.obj X) := by
  rw [← Module.subsingleton_dual_iff k (V := X ⟶ Y)]
  exact (S.homEquiv X Y).toEquiv.subsingleton_congr

/-- **Morphism-vanishing duality**: over a field $k$, all morphisms $X \to Y$ vanish if and only if
all morphisms $Y \to S(X)$ vanish. -/
theorem hom_eq_zero_iff (S : SerreFunctor k C) (X Y : C) :
    (∀ f : X ⟶ Y, f = 0) ↔ ∀ g : Y ⟶ S.functor.obj X, g = 0 := by
  rw [← subsingleton_iff_forall_eq 0, ← subsingleton_iff_forall_eq 0]
  exact S.subsingleton_hom_iff X Y

/-- Simp normal form of Serre orthogonal exchange for `S.functor.obj X`. -/
@[simp, grind =] theorem rightOrthogonal_functor_obj_iff (S : SerreFunctor k C)
    (P : ObjectProperty C) (X : C) :
    P.rightOrthogonal (S.functor.obj X) ↔ P.leftOrthogonal X := by
  refine ⟨fun hSX Z f hZ ↦ (S.hom_eq_zero_iff X Z).mpr (fun g ↦ hSX g hZ) f,
    fun hX Z g hZ ↦ (S.hom_eq_zero_iff X Z).mp (fun f ↦ hX f hZ) g⟩

/-- **Orthogonal exchange under $S$**: $X \in {}^{\perp}\mathcal{P}$ if and only if
$S(X) \in \mathcal{P}^{\perp}$. -/
theorem leftOrthogonal_iff_rightOrthogonal_obj (S : SerreFunctor k C) (P : ObjectProperty C)
    (X : C) :
    P.leftOrthogonal X ↔ P.rightOrthogonal (S.functor.obj X) :=
  (S.rightOrthogonal_functor_obj_iff P X).symm

/-- Simp normal form of Serre orthogonal exchange for `S.inverse.obj Y`. -/
@[simp, grind =] theorem leftOrthogonal_inverse_obj_iff (S : SerreFunctor k C)
    (P : ObjectProperty C) (Y : C) :
    P.leftOrthogonal (S.inverse.obj Y) ↔ P.rightOrthogonal Y := by
  rw [S.leftOrthogonal_iff_rightOrthogonal_obj]
  exact ⟨P.rightOrthogonal.prop_of_iso (S.counitIso.app Y),
    P.rightOrthogonal.prop_of_iso (S.counitIso.app Y).symm⟩

/-- **Orthogonal exchange under $S^{-1}$**: $Y \in \mathcal{P}^{\perp}$ if and only if
$S^{-1}(Y) \in {}^{\perp}\mathcal{P}$. -/
theorem rightOrthogonal_iff_leftOrthogonal_inverse_obj (S : SerreFunctor k C)
    (P : ObjectProperty C) (Y : C) :
    P.rightOrthogonal Y ↔ P.leftOrthogonal (S.inverse.obj Y) :=
  (S.leftOrthogonal_inverse_obj_iff P Y).symm

end HomFinitenessAndOrthogonals

section Admissibility

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **Right admissibility of the right orthogonal**: if $C$ admits a triangulated Serre functor $S$
over a field $k$ and $\mathcal{P} \subseteq C$ is a two-sided admissible triangulated subcategory,
then $\mathcal{P}^{\perp}$ is right admissible. -/
theorem isRightAdmissible_rightOrthogonal (S : SerreFunctor k C) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (P : ObjectProperty C) [P.IsTriangulated] [P.IsTwoSidedAdmissible] :
    P.rightOrthogonal.IsRightAdmissible := by
  rw [ObjectProperty.isRightAdmissible_iff_isSemiorthogonalDecomposition]
  refine { exists_distTriang := fun Z ↦ ?_ }
  let T := ObjectProperty.sodTriangle P P.leftOrthogonal (S.inverse.obj Z)
  have hT : T ∈ distTriang C :=
    ObjectProperty.sodTriangle_distinguished P P.leftOrthogonal (S.inverse.obj Z)
  have hW : P.leftOrthogonal T.obj₁ :=
    ObjectProperty.sodRightObj_prop P P.leftOrthogonal (S.inverse.obj Z)
  have hX : P T.obj₃ := ObjectProperty.sodLeftObj_prop P P.leftOrthogonal (S.inverse.obj Z)
  have hSW : P.rightOrthogonal (S.functor.obj T.obj₁) :=
    (S.leftOrthogonal_iff_rightOrthogonal_obj P T.obj₁).mp hW
  have hSX : P.rightOrthogonal.rightOrthogonal (S.functor.obj T.obj₃) :=
    fun Y g hY ↦ (S.hom_eq_zero_iff T.obj₃ Y).mp (fun f ↦ hY f hX) g
  let eZ : S.functor.obj T.obj₂ ≅ Z := S.counitIso.app Z
  let T' : Triangle C := Triangle.mk (S.functor.map T.mor₁ ≫ eZ.hom)
    (eZ.inv ≫ S.functor.map T.mor₂)
    (S.functor.map T.mor₃ ≫ (S.functor.commShiftIso (1 : ℤ)).hom.app T.obj₁)
  have hIso : T' ≅ S.functor.mapTriangle.obj T :=
    Triangle.isoMk _ _ (Iso.refl _) eZ.symm (Iso.refl _)
      (by simp [T']) (by simp [T']) (by simp [T'])
  exact ⟨S.functor.obj T.obj₁, S.functor.obj T.obj₃, T'.mor₁, T'.mor₂, T'.mor₃, hSW, hSX,
    isomorphic_distinguished _ (S.functor.map_distinguished T hT) _ hIso⟩

/-- **Two-sided admissibility of the right orthogonal**: if $C$ admits a triangulated Serre functor
$S$ over a field $k$ and $\mathcal{P} \subseteq C$ is a two-sided admissible triangulated
subcategory, then $\mathcal{P}^{\perp}$ is two-sided admissible. -/
theorem isTwoSidedAdmissible_rightOrthogonal (S : SerreFunctor k C) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (P : ObjectProperty C) [P.IsTriangulated] [P.IsTwoSidedAdmissible] :
    P.rightOrthogonal.IsTwoSidedAdmissible :=
  have := S.isRightAdmissible_rightOrthogonal P
  ⟨⟩

/-- **Left admissibility of the left orthogonal**: if $C$ admits a triangulated Serre functor $S$
over a field $k$ and $\mathcal{P} \subseteq C$ is a two-sided admissible isomorphism-closed
triangulated subcategory, then ${}^{\perp}\mathcal{P}$ is left admissible. -/
theorem isLeftAdmissible_leftOrthogonal (S : SerreFunctor k C) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] [P.IsTwoSidedAdmissible] :
    P.leftOrthogonal.IsLeftAdmissible := by
  let _ : S.inverse.CommShift ℤ := S.toEquivalence.commShiftInverse ℤ
  let _ : S.toEquivalence.CommShift ℤ := S.toEquivalence.commShift_of_functor ℤ
  have _ : S.toEquivalence.IsTriangulated := Equivalence.IsTriangulated.mk' S.toEquivalence ‹_›
  rw [ObjectProperty.isLeftAdmissible_iff_isSemiorthogonalDecomposition]
  refine { exists_distTriang := fun Z ↦ ?_ }
  let T := ObjectProperty.sodTriangle P.rightOrthogonal P (S.functor.obj Z)
  have hT : T ∈ distTriang C :=
    ObjectProperty.sodTriangle_distinguished P.rightOrthogonal P (S.functor.obj Z)
  have hU : P T.obj₁ := ObjectProperty.sodRightObj_prop P.rightOrthogonal P (S.functor.obj Z)
  have hV : P.rightOrthogonal T.obj₃ :=
    ObjectProperty.sodLeftObj_prop P.rightOrthogonal P (S.functor.obj Z)
  have hSV : P.leftOrthogonal (S.inverse.obj T.obj₃) :=
    (S.rightOrthogonal_iff_leftOrthogonal_inverse_obj P T.obj₃).mp hV
  have hSU : P.leftOrthogonal.leftOrthogonal (S.inverse.obj T.obj₁) := by
    rw [S.leftOrthogonal_iff_rightOrthogonal_obj]
    refine P.leftOrthogonal.rightOrthogonal.prop_of_iso (S.counitIso.app T.obj₁).symm ?_
    rwa [ObjectProperty.rightOrthogonal_leftOrthogonal_eq_self P]
  let eZ : Z ≅ S.inverse.obj T.obj₂ := S.unitIso.app Z
  let T' : Triangle C := Triangle.mk (S.inverse.map T.mor₁ ≫ eZ.inv)
    (eZ.hom ≫ S.inverse.map T.mor₂)
    (S.inverse.map T.mor₃ ≫ (S.inverse.commShiftIso (1 : ℤ)).hom.app T.obj₁)
  have hIso : T' ≅ S.inverse.mapTriangle.obj T :=
    Triangle.isoMk _ _ (Iso.refl _) eZ (Iso.refl _)
      (by simp [T']) (by simp [T']) (by simp [T'])
  exact ⟨S.inverse.obj T.obj₁, S.inverse.obj T.obj₃, T'.mor₁, T'.mor₂, T'.mor₃, hSU, hSV,
    isomorphic_distinguished _ (S.inverse.map_distinguished T hT) _ hIso⟩

/-- **Two-sided admissibility of the left orthogonal**: if $C$ admits a triangulated Serre functor
$S$ over a field $k$ and $\mathcal{P} \subseteq C$ is a two-sided admissible isomorphism-closed
triangulated subcategory, then ${}^{\perp}\mathcal{P}$ is two-sided admissible. -/
theorem isTwoSidedAdmissible_leftOrthogonal (S : SerreFunctor k C) [S.functor.CommShift ℤ]
    [S.functor.IsTriangulated] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] [P.IsTwoSidedAdmissible] :
    P.leftOrthogonal.IsTwoSidedAdmissible :=
  have := S.isLeftAdmissible_leftOrthogonal P
  ⟨⟩

end Admissibility

end SerreFunctor

end Field

end CategoryTheory

end

/-! ### Domain-authentic positive and negative witnesses -/

public section

namespace CategoryTheory

open Limits ZeroObject

universe u_k v

section Witnesses

private noncomputable def fgModuleTraceHomLinear (k : Type u_k) [Field k]
    (M N : FGModuleCat.{v} k) : (N ⟶ M) →ₗ[k] Module.Dual k (M ⟶ N) where
  toFun u := (LinearMap.trace k M).comp
    ((TauCeti.FGModuleCat.homLinearEquivOfIsScalarTower k M (M := M)).toLinearMap.comp
      (Linear.rightComp k M u))
  map_add' _ _ := by ext; simp [Preadditive.comp_add]
  map_smul' _ _ := by ext; simp [Linear.comp_smul]

private theorem fgModuleTraceHomLinear_bijective (k : Type u_k) [Field k]
    (M N : FGModuleCat.{v} k) : Function.Bijective (fgModuleTraceHomLinear k M N) := by
  have h_inj : Function.Injective (fgModuleTraceHomLinear k M N) := by
    intro u₁ u₂ h
    have h0 : fgModuleTraceHomLinear k M N (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    suffices hsub : u₁ - u₂ = 0 from sub_eq_zero.mp hsub
    by_contra hu
    have hu' : (u₁ - u₂).hom.hom ≠ 0 :=
      fun h_eq ↦ hu (FGModuleCat.hom_ext (by simpa using h_eq))
    have ⟨x, hx⟩ : ∃ x : N, (u₁ - u₂).hom.hom x ≠ 0 := by
      by_contra! hall; exact hu' (LinearMap.ext hall)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hx
    let v : M ⟶ N := FGModuleCat.ofHom (φ.smulRight x)
    have hv := LinearMap.congr_fun h0 v
    simp only [fgModuleTraceHomLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      Linear.rightComp_apply, LinearEquiv.coe_coe,
      TauCeti.FGModuleCat.homLinearEquivOfIsScalarTower_apply, LinearMap.zero_apply] at hv
    have hcomp : (v ≫ (u₁ - u₂)).hom.hom = φ.smulRight ((u₁ - u₂).hom.hom x) := by
      ext m
      change (u₁ - u₂).hom.hom (φ m • x) = φ m • (u₁ - u₂).hom.hom x
      exact map_smul _ _ _
    rw [hcomp, LinearMap.trace_smulRight, hφ] at hv
    exact one_ne_zero hv
  have hdim : Module.finrank k (N ⟶ M) = Module.finrank k (Module.Dual k (M ⟶ N)) := by
    have hd : Module.finrank k (Module.Dual k (M ⟶ N)) = Module.finrank k (M ⟶ N) :=
      Subspace.dual_finrank_eq
    have hMN : Module.finrank k (M ⟶ N) = Module.finrank k M * Module.finrank k N := by
      rw [(TauCeti.FGModuleCat.homLinearEquivOfIsScalarTower k M (M := N)).finrank_eq,
        Module.finrank_linearMap]
    have hNM : Module.finrank k (N ⟶ M) = Module.finrank k N * Module.finrank k M := by
      rw [(TauCeti.FGModuleCat.homLinearEquivOfIsScalarTower k N (M := M)).finrank_eq,
        Module.finrank_linearMap]
    rw [hd, hMN, hNM, mul_comm]
  exact ⟨h_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp h_inj⟩

/-- The nondegenerate endomorphism-trace duality isomorphism
$\mathrm{Hom}_k(\mathrm{Hom}(M, N), k) \simeq_k \mathrm{Hom}(N, M)$ on finite-dimensional
$k$-vector spaces `M, N : FGModuleCat k`. -/
noncomputable def fgModuleTraceHomEquiv (k : Type u_k) [Field k] (M N : FGModuleCat.{v} k) :
    Module.Dual k (M ⟶ N) ≃ₗ[k] (N ⟶ M) :=
  (LinearEquiv.ofBijective (fgModuleTraceHomLinear k M N)
    (fgModuleTraceHomLinear_bijective k M N)).symm

/-- Explicit endomorphism-trace formula for `(fgModuleTraceHomEquiv k M N).symm`. -/
@[simp, grind =] theorem fgModuleTraceHomEquiv_symm_apply (k : Type u_k) [Field k]
    {M N : FGModuleCat.{v} k} (u : N ⟶ M) (v : M ⟶ N) :
    (fgModuleTraceHomEquiv k M N).symm u v = LinearMap.trace k M (v ≫ u).hom.hom := by
  simp [fgModuleTraceHomEquiv, fgModuleTraceHomLinear]

/-- The canonical identity Bondal–Kapranov Serre functor on `FGModuleCat k` over a field $k$, whose
duality pairing is induced by `LinearMap.trace`. -/
@[expose] noncomputable def idSerreFunctorFGModuleCat (k : Type u_k) [Field k] :
    SerreFunctor k (FGModuleCat.{v} k) where
  functor := 𝟭 (FGModuleCat.{v} k)
  inverse := 𝟭 (FGModuleCat.{v} k)
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  homEquiv := fgModuleTraceHomEquiv k
  homEquiv_naturality_left {M' M} f N φ := by
    apply (fgModuleTraceHomEquiv k M N).symm.injective
    ext v
    rw [LinearEquiv.symm_apply_apply, fgModuleTraceHomEquiv_symm_apply, Functor.id_map,
      LinearMap.comp_apply, Linear.leftComp_apply]
    have hφ :=
      LinearMap.congr_fun ((fgModuleTraceHomEquiv k M' N).symm_apply_apply φ).symm (f ≫ v)
    rw [fgModuleTraceHomEquiv_symm_apply] at hφ
    rw [hφ, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp,
      FGModuleCat.hom_hom_comp, ← LinearMap.comp_assoc,
      LinearMap.trace_comp_comm' (M := M') (N := M), LinearMap.comp_assoc]
  homEquiv_naturality_right M {N N'} g ψ := by
    apply (fgModuleTraceHomEquiv k M N).symm.injective
    ext v
    rw [LinearEquiv.symm_apply_apply, fgModuleTraceHomEquiv_symm_apply,
      LinearMap.comp_apply, Linear.rightComp_apply]
    have hψ :=
      LinearMap.congr_fun ((fgModuleTraceHomEquiv k M N').symm_apply_apply ψ).symm (v ≫ g)
    rw [fgModuleTraceHomEquiv_symm_apply] at hψ
    rw [hψ, Category.assoc]

/-- The underlying functor of `idSerreFunctorFGModuleCat k` is the identity functor. -/
@[simp, grind =] theorem idSerreFunctorFGModuleCat_functor (k : Type u_k) [Field k] :
    (idSerreFunctorFGModuleCat.{u_k, v} k).functor = 𝟭 (FGModuleCat.{v} k) := rfl

/-- The duality equivalence of `idSerreFunctorFGModuleCat k` is `fgModuleTraceHomEquiv k`. -/
@[simp, grind =] theorem idSerreFunctorFGModuleCat_homEquiv (k : Type u_k) [Field k]
    (M N : FGModuleCat.{v} k) :
    (idSerreFunctorFGModuleCat.{u_k, v} k).homEquiv M N = fgModuleTraceHomEquiv k M N := rfl

/-- Evaluating the canonical trace functional of `idSerreFunctorFGModuleCat k` recovers the
linear-algebraic endomorphism trace `LinearMap.trace k M`. -/
theorem idSerreFunctorFGModuleCat_trace_apply (k : Type u_k) [Field k] (M : FGModuleCat.{v} k)
    (u : M ⟶ M) :
    (idSerreFunctorFGModuleCat.{u_k, v} k).trace M u = LinearMap.trace k M u.hom.hom := by
  change (fgModuleTraceHomEquiv k M M).symm (𝟙 M) u = LinearMap.trace k M u.hom.hom
  rw [fgModuleTraceHomEquiv_symm_apply, Category.comp_id]

/-- In `FGModuleCat ℚ`, the chosen zero object is distinct from the $1$-dimensional
$\mathbb{Q}$-vector space `FGModuleCat.of ℚ ℚ`. -/
theorem zero_ne_of_rat_fgModuleCat : (0 : FGModuleCat.{0} ℚ) ≠ FGModuleCat.of ℚ ℚ :=
  fun h ↦ not_subsingleton ℚ
    (FGModuleCat.isZero_iff_subsingleton.mp (h ▸ Limits.isZero_zero (FGModuleCat.{0} ℚ)))

/-- The category `FGModuleCat ℚ` of finite-dimensional $\mathbb{Q}$-vector spaces is nontrivial. -/
local instance instNontrivialFGModuleCat : Nontrivial (FGModuleCat.{0} ℚ) :=
  ⟨⟨0, FGModuleCat.of ℚ ℚ, zero_ne_of_rat_fgModuleCat⟩⟩

/-- **Negative witness for `SerreFunctor`**: the full module category `ModuleCat.{u_k} k` over a
field $k$ admits no Bondal–Kapranov Serre functor because the countable free module `ℕ →₀ k` has an
infinite-dimensional endomorphism algebra. -/
theorem isEmpty_serreFunctor_moduleCat (k : Type u_k) [Field k] :
    IsEmpty (SerreFunctor k (ModuleCat.{u_k} k)) := by
  refine ⟨fun S ↦ ?_⟩
  let V : ModuleCat.{u_k} k := ModuleCat.of k (ℕ →₀ k)
  have hfin : Module.Finite k (V ⟶ V) := S.finite_hom V V
  let emb : (ℕ →₀ k) →ₗ[k] (V ⟶ V) :=
    { toFun := fun g ↦ ModuleCat.ofHom (Finsupp.lsum k fun n ↦
        LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (Finsupp.single n (g n)))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hinj : Function.Injective emb := by
    intro g₁ g₂ hg; ext n
    have hn := congrArg (fun x : ℕ →₀ k ↦ x n)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) (Finsupp.single n 1))
    change ((Finsupp.lsum k fun m ↦ LinearMap.smulRight (LinearMap.id : k →ₗ[k] k)
      (Finsupp.single m (g₁ m))) (Finsupp.single n 1)) n =
      ((Finsupp.lsum k fun m ↦ LinearMap.smulRight (LinearMap.id : k →ₗ[k] k)
      (Finsupp.single m (g₂ m))) (Finsupp.single n 1)) n at hn
    simpa using hn
  have hfin_finsupp : FiniteDimensional k (ℕ →₀ k) := FiniteDimensional.of_injective emb hinj
  have hfin_nat : Finite ℕ :=
    @Fintype.finite _ (FiniteDimensional.fintypeBasisIndex (Finsupp.basisSingleOne :
      Module.Basis ℕ k (ℕ →₀ k)))
  exact not_finite ℕ

/-- Concrete negative witness over $\mathbb{Q}$: `ModuleCat.{0} ℚ` admits no Serre functor. -/
theorem isEmpty_serreFunctor_moduleCat_rat : IsEmpty (SerreFunctor ℚ (ModuleCat.{0} ℚ)) :=
  isEmpty_serreFunctor_moduleCat ℚ

/-- Pointwise trace duality isomorphism
$\mathrm{Hom}_k(\mathrm{Hom}(X, Y), k) \simeq_k \mathrm{Hom}(Y, X)$ on finitely graded objects in
`FGModuleCat k`. -/
noncomputable def gradedFGModuleHomEquiv (k : Type u_k) [Field k] {β : Type} [Fintype β]
    [DecidableEq β] (X Y : GradedObject β (FGModuleCat.{v} k)) :
    Module.Dual k (X ⟶ Y) ≃ₗ[k] (Y ⟶ X) :=
  (LinearMap.lsum k (fun b : β ↦ X b ⟶ Y b) k).symm ≪≫ₗ
    LinearEquiv.piCongrRight fun b ↦ fgModuleTraceHomEquiv k (X b) (Y b)

/-- Explicit summed endomorphism-trace formula for `(gradedFGModuleHomEquiv k X Y).symm`. -/
@[simp, grind =] theorem gradedFGModuleHomEquiv_symm_apply (k : Type u_k) [Field k] {β : Type}
    [Fintype β] [DecidableEq β] {X Y : GradedObject β (FGModuleCat.{v} k)}
    (u : Y ⟶ X) (v : X ⟶ Y) :
    (gradedFGModuleHomEquiv k X Y).symm u v =
      ∑ b : β, LinearMap.trace k (X b) (v b ≫ u b).hom.hom := by
  rw [gradedFGModuleHomEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, LinearMap.lsum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun b _ ↦ fgModuleTraceHomEquiv_symm_apply k (u b) (v b)

/-- The canonical identity Serre functor on the shifted graded category
`GradedObjectWithShift s (FGModuleCat k)` over a finite abelian grading group $\beta$. -/
@[expose] noncomputable def idSerreFunctorGradedFGModuleCat (k : Type u_k) [Field k]
    {β : Type} [Fintype β] [DecidableEq β] [AddCommGroup β] (s : β) :
    SerreFunctor k (GradedObjectWithShift s (FGModuleCat.{v} k)) where
  functor := 𝟭 (GradedObjectWithShift s (FGModuleCat.{v} k))
  inverse := 𝟭 (GradedObjectWithShift s (FGModuleCat.{v} k))
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  homEquiv := gradedFGModuleHomEquiv k
  homEquiv_naturality_left {X' X} f Y φ := by
    apply (gradedFGModuleHomEquiv k X Y).symm.injective
    ext v
    rw [LinearEquiv.symm_apply_apply, gradedFGModuleHomEquiv_symm_apply, Functor.id_map,
      LinearMap.comp_apply, Linear.leftComp_apply]
    have hφ :=
      LinearMap.congr_fun ((gradedFGModuleHomEquiv k X' Y).symm_apply_apply φ).symm (f ≫ v)
    rw [gradedFGModuleHomEquiv_symm_apply] at hφ; rw [hφ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change LinearMap.trace k (X' b) ((f b ≫ v b) ≫ _).hom.hom =
      LinearMap.trace k (X b) (v b ≫ (_ ≫ f b)).hom.hom
    rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp,
      FGModuleCat.hom_hom_comp, ← LinearMap.comp_assoc,
      LinearMap.trace_comp_comm' (M := X' b) (N := X b), LinearMap.comp_assoc]
  homEquiv_naturality_right X {Y Y'} g ψ := by
    apply (gradedFGModuleHomEquiv k X Y).symm.injective
    ext v
    rw [LinearEquiv.symm_apply_apply, gradedFGModuleHomEquiv_symm_apply,
      LinearMap.comp_apply, Linear.rightComp_apply]
    have hψ :=
      LinearMap.congr_fun ((gradedFGModuleHomEquiv k X Y').symm_apply_apply ψ).symm (v ≫ g)
    rw [gradedFGModuleHomEquiv_symm_apply] at hψ; rw [hψ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change LinearMap.trace k (X b) ((v b ≫ g b) ≫ _).hom.hom =
      LinearMap.trace k (X b) (v b ≫ (g b ≫ _)).hom.hom
    rw [Category.assoc]

/-- The underlying functor of `idSerreFunctorGradedFGModuleCat k s` is the identity functor. -/
@[simp, grind =] theorem idSerreFunctorGradedFGModuleCat_functor (k : Type u_k) [Field k]
    {β : Type} [Fintype β] [DecidableEq β] [AddCommGroup β] (s : β) :
    (idSerreFunctorGradedFGModuleCat.{u_k, v} k s).functor =
      𝟭 (GradedObjectWithShift s (FGModuleCat.{v} k)) := rfl

/-- The duality equivalence of `idSerreFunctorGradedFGModuleCat k s` is
`gradedFGModuleHomEquiv k`. -/
@[simp, grind =] theorem idSerreFunctorGradedFGModuleCat_homEquiv (k : Type u_k) [Field k]
    {β : Type} [Fintype β] [DecidableEq β] [AddCommGroup β] (s : β)
    (X Y : GradedObjectWithShift s (FGModuleCat.{v} k)) :
    (idSerreFunctorGradedFGModuleCat.{u_k, v} k s).homEquiv X Y =
      gradedFGModuleHomEquiv k X Y := rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-graded category
`GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)` is nontrivial. -/
local instance instNontrivialGradedFGModuleCatZModTwo :
    Nontrivial (GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)) := by
  refine ⟨⟨fun _ ↦ 0, (GradedObject.single₀ (ZMod 2)).obj (FGModuleCat.of ℚ ℚ), fun h ↦ ?_⟩⟩
  exact zero_ne_of_rat_fgModuleCat (congrFun h (0 : ZMod 2))

/-- **Positive witness for `IsCalabiYau`**: the identity Serre functor on
`GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)` is $0$-Calabi–Yau. -/
theorem isCalabiYau_zero_idSerreFunctorGradedFGModuleCat :
    (idSerreFunctorGradedFGModuleCat.{0, 0} ℚ (1 : ZMod 2)).IsCalabiYau 0 :=
  ⟨⟨⟨(shiftFunctorZero (GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)) ℤ).symm⟩⟩⟩

/-- **Positive witness for `IsFractionalCalabiYau`**: the identity Serre functor on
`GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)` is fractional Calabi–Yau of dimension
$0 / 2$. -/
theorem isFractionalCalabiYau_zero_two_idSerreFunctorGradedFGModuleCat :
    (idSerreFunctorGradedFGModuleCat.{0, 0} ℚ (1 : ZMod 2)).IsFractionalCalabiYau 0 2 :=
  ⟨⟨⟨PaperLib.CategoryTheory.Functor.idIterIso _ 2 ≪≫
    (shiftFunctorZero (GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)) ℤ).symm⟩⟩⟩

/-- **Negative witness for `IsCalabiYau`**: the identity Serre functor on
`GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)` is not $1$-Calabi–Yau, because the odd
shift swaps the degree-$0$ and degree-$1$ components. -/
theorem not_isCalabiYau_one_idSerreFunctorGradedFGModuleCat :
    ¬ (idSerreFunctorGradedFGModuleCat.{0, 0} ℚ (1 : ZMod 2)).IsCalabiYau 1 := by
  rintro ⟨⟨⟨e⟩⟩⟩
  let X : GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ) :=
    (GradedObject.single₀ (ZMod 2)).obj (FGModuleCat.of ℚ ℚ)
  let eX : X ≅ (shiftFunctor _ (1 : ℤ)).obj X := e.app X
  have heval : X 0 ≅ X (0 + (1 : ℤ) • (1 : ZMod 2)) :=
    (GradedObject.eval (0 : ZMod 2)).mapIso eX
  have h1 : (0 : ZMod 2) + (1 : ℤ) • (1 : ZMod 2) = (1 : ZMod 2) := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have hInit : IsInitial (X 1) :=
    GradedObject.isInitialSingleObjApply 0 (FGModuleCat.of ℚ ℚ) 1 hne
  have hz1 : IsZero (X 1) :=
    Limits.IsZero.of_iso (Limits.isZero_zero _) (HasZeroObject.zeroIsoIsInitial hInit).symm
  have hz0 : IsZero (X 0) := hz1.of_iso (heval ≪≫ eqToIso (congrArg X h1))
  have hzQ : IsZero (FGModuleCat.of ℚ ℚ) :=
    hz0.of_iso (GradedObject.singleObjApplyIso 0 (FGModuleCat.of ℚ ℚ)).symm
  exact not_subsingleton ℚ (FGModuleCat.isZero_iff_subsingleton.mp hzQ)

/-- **Negative witness for `IsFractionalCalabiYau`**: the identity Serre functor on
`GradedObjectWithShift (1 : ZMod 2) (FGModuleCat.{0} ℚ)` is not fractional Calabi–Yau of dimension
$1 / 2$. -/
theorem not_isFractionalCalabiYau_one_two_idSerreFunctorGradedFGModuleCat :
    ¬ (idSerreFunctorGradedFGModuleCat.{0, 0} ℚ (1 : ZMod 2)).IsFractionalCalabiYau 1 2 := by
  rintro ⟨⟨⟨e⟩⟩⟩
  exact not_isCalabiYau_one_idSerreFunctorGradedFGModuleCat
    ⟨⟨⟨(PaperLib.CategoryTheory.Functor.idIterIso _ 2).symm ≪≫ e⟩⟩⟩

end Witnesses

end CategoryTheory

end
