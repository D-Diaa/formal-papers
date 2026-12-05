module

public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Quotient

import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Classifying Families, Universal Coarse Moduli Schemes, and Rigidifier Quotients

For a moduli problem `P : ModuliProblem B` over `EllObj B`, this module formulates the categorical
and coarse moduli universal properties in `Scheme / B`, proves that Katz and Mazur's rigidifier
quotient `M(P, Q) / M(P, Q, Q)` is a coarse moduli scheme canonically independent of `Q` (and
isomorphic to `U.base` when `P` is represented by `U`), and constructs the coarse moduli schemes
`Y(N)_{B, M}` of `[Γ(N)]`-level structures (`3 ≤ N`) over an affine base `B` via `[Γ₁(M)]_naive`.

## Main declarations

- `IsBaseIso`, `moduliClassSetoid`, `ModuliClass`, `ModuliClass.mk`, `ModuliClass.map`,
  `ModuliClass.toHom`: `S`-isomorphism relation, quotient, functoriality, and descent.
- `ClassifyingFamily`, `IsCategoricalModuli`, `IsCoarseModuli`: classifying families and
  categorical/coarse moduli universal properties, with `IsCategoricalModuli.desc` and
  `IsCategoricalModuli.isoOfIsCategoricalModuli`.
- `RelRepData.doubleQuotientClassifyingFamily`, `RelRepData.doubleQuotientDesc`,
  `RelRepData.isCategoricalModuli_doubleQuotient`, `RelRepData.doubleQuotientIso`,
  `RelRepData.bijective_moduliClass_toDoubleQuotient`, `RelRepData.isCoarseModuli_doubleQuotient`:
  universal coarse moduli theorem and rigidifier independence for `M(P, Q) / M(P, Q, Q)`.
- `representableClassifyingFamily`, `isCategoricalModuli_representable`,
  `moduliClassEquivOfRepresentableBy`, `isCoarseModuli_representable`,
  `RelRepData.representableIsoDoubleQuotient`: fine representable specialization and comparison.
- `coarseY`, `coarseYStructureMap`, `coarseYClassifyingFamily`, `isCoarseModuli_coarseY`,
  `coarseYIso`: coarse moduli schemes `Y(N)_{B, M}` (`3 ≤ N`, `4 ≤ M`) and canonical comparison.
- `isCoarseModuli_gammaOne_spec_rat_four`, `isCoarseModuli_coarseY_spec_rat_three_four`,
  `not_isRigid_tensorUnit_spec_rat`, `not_isCoarseModuli_structureMapFamily_tensorUnit`: witnesses.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem
/-! ### `S`-isomorphism classes of level structures -/

section ModuliClass
variable {B S : Scheme.{u}} (P : ModuliProblem B) (sB : S ⟶ B)

/-- Two `P`-equipped elliptic curves `(E₁ / S, α₁)` and `(E₂ / S, α₂)` over `(S, sB : S ⟶ B)` are
`S`-isomorphic if some arrow `σ : (S, E₁) ⟶ (S, E₂)` in `EllObj B` over `𝟙 S` pulls `α₂` to `α₁`. -/
def IsBaseIso (a b : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)) : Prop :=
  ∃ σ : (⟨S, sB, a.1⟩ : EllObj B) ⟶ ⟨S, sB, b.1⟩, σ.base = 𝟙 S ∧ P.map σ.op b.2 = a.2

variable {P sB}
/-- Unfolding characterization of `IsBaseIso P sB`. -/
@[grind =] theorem isBaseIso_iff {a b : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)} :
    IsBaseIso P sB a b ↔
      ∃ σ : (⟨S, sB, a.1⟩ : EllObj B) ⟶ ⟨S, sB, b.1⟩, σ.base = 𝟙 S ∧ P.map σ.op b.2 = a.2 :=
  (Iff.rfl)

/-- Reflexivity of `S`-isomorphism of `P`-equipped elliptic curves. -/
theorem isBaseIso_refl (a : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)) :
    IsBaseIso P sB a a := ⟨𝟙 _, rfl, by rw [op_id, Functor.map_id_apply]⟩

/-- Symmetry of `S`-isomorphism: every arrow over `𝟙 S` in `EllObj B` is an isomorphism. -/
theorem isBaseIso_symm {a b : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)}
    (h : IsBaseIso P sB a b) : IsBaseIso P sB b a := by
  obtain ⟨σ, hσ, hmap⟩ := h
  have : IsIso σ := (EllObj.isIso_iff_isIso_base _ _).2 (by rw [hσ]; exact IsIso.id S)
  refine ⟨inv σ, (cancel_epi σ.base).mp ?_, ?_⟩
  · rw [← EllObj.comp_base, IsIso.hom_inv_id, EllObj.id_base, Category.comp_id]; exact hσ.symm
  · rw [← hmap, ← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id, Functor.map_id_apply]

/-- Transitivity of `S`-isomorphism of `P`-equipped elliptic curves. -/
theorem isBaseIso_trans {a b c : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)}
    (hab : IsBaseIso P sB a b) (hbc : IsBaseIso P sB b c) : IsBaseIso P sB a c := by
  obtain ⟨σ, hσ, hmap₁⟩ := hab; obtain ⟨τ, hτ, hmap₂⟩ := hbc
  exact ⟨σ ≫ τ, by rw [EllObj.comp_base, hσ, hτ, Category.id_comp],
    by rw [op_comp, Functor.map_comp_apply, hmap₂, hmap₁]⟩

variable (P sB) in
/-- Setoid of `S`-isomorphism on pairs `(E / S, α)` over `(S, sB : S ⟶ B)`. -/
def moduliClassSetoid : Setoid (Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)) :=
  ⟨IsBaseIso P sB, isBaseIso_refl, isBaseIso_symm, isBaseIso_trans⟩

/-- Equivalence relation of `moduliClassSetoid P sB` is `IsBaseIso P sB`. -/
@[simp] theorem moduliClassSetoid_rel {a b : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)} :
    (moduliClassSetoid P sB).r a b ↔ IsBaseIso P sB a b := (Iff.rfl)

variable (P sB) in
/-- `S`-isomorphism classes of pairs `(E / S, α)` with `α ∈ P(S, E)` over `(S, sB : S ⟶ B)`. -/
@[expose] def ModuliClass : Type (u + 1) := Quotient (moduliClassSetoid P sB)

/-- Definitional formula for `ModuliClass P sB` as the quotient by `moduliClassSetoid P sB`. -/
theorem moduliClass_def (P : ModuliProblem B) (sB : S ⟶ B) :
    ModuliClass P sB = Quotient (moduliClassSetoid P sB) := (rfl)

/-- The `S`-isomorphism class of `(E / S, α)` over `(S, sB : S ⟶ B)`. -/
def ModuliClass.mk (E : EllipticCurveGeom S) (α : P.obj (op ⟨S, sB, E⟩)) : ModuliClass P sB :=
  Quotient.mk (moduliClassSetoid P sB) ⟨E, α⟩

/-- Definitional formula for `ModuliClass.mk E α` as a quotient class. -/
theorem ModuliClass.mk_def (E : EllipticCurveGeom S) (α : P.obj (op ⟨S, sB, E⟩)) :
    ModuliClass.mk E α = Quotient.mk (moduliClassSetoid P sB) ⟨E, α⟩ := (rfl)

/-- Two pairs represent the same class in `ModuliClass P sB` iff they are `S`-isomorphic. -/
@[simp, grind =] theorem ModuliClass.mk_eq_mk_iff {E₁ E₂ : EllipticCurveGeom S}
    {α₁ : P.obj (op ⟨S, sB, E₁⟩)} {α₂ : P.obj (op ⟨S, sB, E₂⟩)} :
    ModuliClass.mk E₁ α₁ = ModuliClass.mk E₂ α₂ ↔ IsBaseIso P sB ⟨E₁, α₁⟩ ⟨E₂, α₂⟩ := Quotient.eq

/-- Induction principle for `ModuliClass P sB`. -/
theorem ModuliClass.ind {motive : ModuliClass P sB → Prop}
    (h : ∀ (E : EllipticCurveGeom S) (α : P.obj (op ⟨S, sB, E⟩)), motive (ModuliClass.mk E α))
    (c : ModuliClass P sB) : motive c := Quotient.ind (fun ⟨E, α⟩ ↦ h E α) c

/-- Pushforward of `S`-isomorphism classes along a morphism `φ : P' ⟶ P` of moduli problems. -/
def ModuliClass.map {P' : ModuliProblem B} (φ : P' ⟶ P) : ModuliClass P' sB → ModuliClass P sB :=
  Quotient.map (fun a ↦ ⟨a.1, φ.app (op ⟨S, sB, a.1⟩) a.2⟩) fun _ _ ⟨σ, hσ, hmap⟩ ↦
    ⟨σ, hσ, (NatTrans.naturality_apply φ σ.op _).symm.trans (congrArg (φ.app _) hmap)⟩

/-- Evaluation of `ModuliClass.map φ` on a class `ModuliClass.mk E α`. -/
@[simp, grind =] theorem ModuliClass.map_mk {P' : ModuliProblem B} (φ : P' ⟶ P)
    (E : EllipticCurveGeom S) (α : P'.obj (op ⟨S, sB, E⟩)) :
    ModuliClass.map φ (ModuliClass.mk E α) = ModuliClass.mk E (φ.app (op ⟨S, sB, E⟩) α) := (rfl)
end ModuliClass

/-! ### Classifying families over `Sch / B` -/

section ClassifyingFamily
variable {B : Scheme.{u}}

/-- A `B`-scheme classifying family from `P : ModuliProblem B` to `(Z, zB : Z ⟶ B)`, assigning to
every `X = (S, E)` in `EllObj B` and every `α ∈ P(X)` a `B`-morphism `X.base ⟶ Z` natural in `X`. -/
@[ext]
structure ClassifyingFamily (P : ModuliProblem B) {Z : Scheme.{u}} (zB : Z ⟶ B) where
  /-- The classifying `B`-scheme morphism attached to a `P`-structure `α` on `X`. -/
  toSchemeHom : ∀ {X : EllObj B}, P.obj (op X) → (X.base ⟶ Z)
  /-- Every classifying morphism commutes with the `B`-structure morphisms. -/
  comp_structureMap : ∀ {X : EllObj B} (α : P.obj (op X)), toSchemeHom α ≫ zB = X.structureMap
  /-- Naturality of the classifying morphism along arrows `f : Y ⟶ X` of `EllObj B`. -/
  naturality : ∀ {X Y : EllObj B} (f : Y ⟶ X) (α : P.obj (op X)),
    toSchemeHom (P.map f.op α) = f.base ≫ toSchemeHom α

attribute [reassoc (attr := simp)] ClassifyingFamily.comp_structureMap
attribute [simp] ClassifyingFamily.naturality

namespace ClassifyingFamily
variable {P P' P'' : ModuliProblem B} {Z Z' Z'' : Scheme.{u}}
  {zB : Z ⟶ B} {zB' : Z' ⟶ B} {zB'' : Z'' ⟶ B}

/-- Postcomposition of `Φ : P.ClassifyingFamily zB` with a `B`-morphism `g : Z ⟶ Z'`. -/
def comp (Φ : P.ClassifyingFamily zB) (g : Z ⟶ Z') (hg : g ≫ zB' = zB) :
    P.ClassifyingFamily zB' where
  toSchemeHom α := Φ.toSchemeHom α ≫ g
  comp_structureMap α := by rw [Category.assoc, hg, Φ.comp_structureMap]
  naturality f α := by rw [Φ.naturality, Category.assoc]

/-- Definitional formula for `ClassifyingFamily.comp`. -/
theorem comp_def (Φ : P.ClassifyingFamily zB) (g : Z ⟶ Z') (hg : g ≫ zB' = zB) :
    Φ.comp g hg = ⟨fun α ↦ Φ.toSchemeHom α ≫ g, fun α ↦ by simp [hg], fun f α ↦ by simp⟩ := (rfl)

/-- Underlying scheme morphism of `Φ.comp g hg` at `α`. -/
@[simp, grind =] theorem comp_toSchemeHom (Φ : P.ClassifyingFamily zB) (g : Z ⟶ Z')
    (hg : g ≫ zB' = zB) {X : EllObj B} (α : P.obj (op X)) :
    (Φ.comp g hg).toSchemeHom α = Φ.toSchemeHom α ≫ g := (rfl)

/-- Postcomposing a classifying family with `𝟙 Z` leaves it unchanged. -/
@[simp] theorem comp_id (Φ : P.ClassifyingFamily zB) : Φ.comp (𝟙 Z) (Category.id_comp zB) = Φ := by
  ext; exact Category.comp_id _

/-- Associativity of postcomposition of classifying families with `B`-morphisms. -/
theorem comp_assoc (Φ : P.ClassifyingFamily zB) (g : Z ⟶ Z') (hg : g ≫ zB' = zB)
    (g' : Z' ⟶ Z'') (hg' : g' ≫ zB'' = zB') :
    (Φ.comp g hg).comp g' hg' = Φ.comp (g ≫ g') (by rw [Category.assoc, hg', hg]) := by
  ext; exact Category.assoc _ _ _

/-- Precomposition of `Φ : P.ClassifyingFamily zB` with a morphism `ψ : P' ⟶ P`. -/
def comap (Φ : P.ClassifyingFamily zB) (ψ : P' ⟶ P) : P'.ClassifyingFamily zB where
  toSchemeHom {X} α := Φ.toSchemeHom (ψ.app (op X) α)
  comp_structureMap := fun α ↦ Φ.comp_structureMap (ψ.app _ α)
  naturality f α :=
    (congrArg Φ.toSchemeHom (NatTrans.naturality_apply ψ f.op α)).trans
      (Φ.naturality f (ψ.app _ α))

/-- Definitional formula for `ClassifyingFamily.comap`. -/
theorem comap_def (Φ : P.ClassifyingFamily zB) (ψ : P' ⟶ P) :
    Φ.comap ψ = ⟨fun {X} α ↦ Φ.toSchemeHom (ψ.app (op X) α),
      fun α ↦ Φ.comp_structureMap (ψ.app _ α),
      fun f α ↦ (congrArg Φ.toSchemeHom (NatTrans.naturality_apply ψ f.op α)).trans
        (Φ.naturality f (ψ.app _ α))⟩ := (rfl)

/-- Underlying scheme morphism of `Φ.comap ψ` at `α`. -/
@[simp, grind =] theorem comap_toSchemeHom (Φ : P.ClassifyingFamily zB) (ψ : P' ⟶ P)
    {X : EllObj B} (α : P'.obj (op X)) :
    (Φ.comap ψ).toSchemeHom α = Φ.toSchemeHom (ψ.app (op X) α) := (rfl)

/-- Precomposing a classifying family with `𝟙 P` leaves it unchanged. -/
@[simp] theorem comap_id (Φ : P.ClassifyingFamily zB) : Φ.comap (𝟙 P) = Φ := by ext; rfl

/-- Contravariant functoriality of `ClassifyingFamily.comap` along morphisms of moduli problems. -/
theorem comap_comp (Φ : P.ClassifyingFamily zB) (ψ' : P'' ⟶ P') (ψ : P' ⟶ P) :
    Φ.comap (ψ' ≫ ψ) = (Φ.comap ψ).comap ψ' := by ext; rfl

/-- Every classifying family assigns the same `B`-morphism `S ⟶ Z` to `S`-isomorphic pairs. -/
theorem toSchemeHom_eq_of_isBaseIso (Φ : P.ClassifyingFamily zB) {S : Scheme.{u}}
    {sB : S ⟶ B} {a b : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩)}
    (h : IsBaseIso P sB a b) : Φ.toSchemeHom a.2 = Φ.toSchemeHom b.2 := by
  obtain ⟨σ, hσ, hmap⟩ := h
  have hnat := Φ.naturality σ b.2
  rw [hmap, hσ] at hnat
  exact hnat.trans (Category.id_comp _)

/-- The canonical classifying family to `(B, 𝟙 B)` sending every structure to `X.structureMap`. -/
def structureMapFamily (P : ModuliProblem B) : P.ClassifyingFamily (𝟙 B) where
  toSchemeHom {X} _ := X.structureMap
  comp_structureMap _ := Category.comp_id _
  naturality f _ := f.base_structureMap.symm

/-- Underlying scheme morphism of `structureMapFamily P` at `α`. -/
@[simp, grind =] theorem structureMapFamily_toSchemeHom (P : ModuliProblem B)
    {X : EllObj B} (α : P.obj (op X)) :
    (structureMapFamily P).toSchemeHom α = X.structureMap := (rfl)
end ClassifyingFamily

/-- Descent of `Φ : P.ClassifyingFamily zB` to `ModuliClass P sB → {f : S ⟶ Z // f ≫ zB = sB}`. -/
def ModuliClass.toHom {P : ModuliProblem B} {Z S : Scheme.{u}} {zB : Z ⟶ B} {sB : S ⟶ B}
    (Φ : P.ClassifyingFamily zB) : ModuliClass P sB → {f : S ⟶ Z // f ≫ zB = sB} :=
  Quotient.lift
    (fun a : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩) ↦
      ⟨Φ.toSchemeHom (X := ⟨S, sB, a.1⟩) a.2, Φ.comp_structureMap (X := ⟨S, sB, a.1⟩) a.2⟩)
    (fun _ _ h ↦ Subtype.ext (Φ.toSchemeHom_eq_of_isBaseIso (moduliClassSetoid_rel.mp h)))

/-- Definitional formula for `ModuliClass.toHom Φ` via `Quotient.lift`. -/
theorem ModuliClass.toHom_def {P : ModuliProblem B} {Z S : Scheme.{u}} {zB : Z ⟶ B} {sB : S ⟶ B}
    (Φ : P.ClassifyingFamily zB) (c : ModuliClass P sB) :
    c.toHom Φ =
      Quotient.lift
        (fun a : Σ E : EllipticCurveGeom S, P.obj (op ⟨S, sB, E⟩) ↦
          ⟨Φ.toSchemeHom (X := ⟨S, sB, a.1⟩) a.2, Φ.comp_structureMap (X := ⟨S, sB, a.1⟩) a.2⟩)
        (fun _ _ h ↦ Subtype.ext (Φ.toSchemeHom_eq_of_isBaseIso (moduliClassSetoid_rel.mp h))) c :=
  (rfl)

/-- Evaluation of `ModuliClass.toHom Φ` on `ModuliClass.mk E α`. -/
@[simp, grind =] theorem ModuliClass.toHom_mk_coe {P : ModuliProblem B} {Z S : Scheme.{u}}
    {zB : Z ⟶ B} {sB : S ⟶ B} (Φ : P.ClassifyingFamily zB) (E : EllipticCurveGeom S)
    (α : P.obj (op ⟨S, sB, E⟩)) :
    ((ModuliClass.mk E α).toHom Φ : S ⟶ Z) = Φ.toSchemeHom α := (rfl)

/-- Compatibility of `ModuliClass.toHom` with postcomposition `Φ.comp g hg`. -/
@[simp] theorem ModuliClass.toHom_comp_coe {P : ModuliProblem B} {Z Z' S : Scheme.{u}}
    {zB : Z ⟶ B} {zB' : Z' ⟶ B} {sB : S ⟶ B}
    (Φ : P.ClassifyingFamily zB) (g : Z ⟶ Z') (hg : g ≫ zB' = zB) (c : ModuliClass P sB) :
    (c.toHom (Φ.comp g hg) : S ⟶ Z') = (c.toHom Φ : S ⟶ Z) ≫ g := by
  induction c using ModuliClass.ind; simp

/-- Compatibility of `ModuliClass.toHom` with `ModuliClass.map ψ` and `Φ.comap ψ`. -/
@[simp] theorem ModuliClass.map_toHom_coe {P' P : ModuliProblem B} {Z S : Scheme.{u}}
    {zB : Z ⟶ B} {sB : S ⟶ B} (Φ : P.ClassifyingFamily zB) (ψ : P' ⟶ P) (c : ModuliClass P' sB) :
    ((c.map ψ).toHom Φ : S ⟶ Z) = (c.toHom (Φ.comap ψ) : S ⟶ Z) := by
  induction c using ModuliClass.ind; simp
end ClassifyingFamily

/-! ### Categorical and coarse moduli schemes -/

section ModuliPredicates
variable {B : Scheme.{u}} {P : ModuliProblem B}

/-- `π : P.ClassifyingFamily mB` makes `(M, mB : M ⟶ B)` a categorical moduli scheme for `P` if
every classifying family `Φ : P.ClassifyingFamily zB` factors uniquely through `π` over `B`. -/
def IsCategoricalModuli {M : Scheme.{u}} {mB : M ⟶ B} (π : P.ClassifyingFamily mB) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ ⦃zB : Z ⟶ B⦄ (Φ : P.ClassifyingFamily zB),
    ∃! φ : M ⟶ Z, φ ≫ zB = mB ∧
      ∀ {X : EllObj B} (α : P.obj (op X)), π.toSchemeHom α ≫ φ = Φ.toSchemeHom α

/-- Unfolding characterization of `IsCategoricalModuli π`. -/
@[grind =] theorem isCategoricalModuli_iff {M : Scheme.{u}} {mB : M ⟶ B}
    (π : P.ClassifyingFamily mB) :
    IsCategoricalModuli π ↔
      ∀ ⦃Z : Scheme.{u}⦄ ⦃zB : Z ⟶ B⦄ (Φ : P.ClassifyingFamily zB),
        ∃! φ : M ⟶ Z, φ ≫ zB = mB ∧
          ∀ {X : EllObj B} (α : P.obj (op X)), π.toSchemeHom α ≫ φ = Φ.toSchemeHom α := (Iff.rfl)

namespace IsCategoricalModuli
variable {M M' Z : Scheme.{u}} {mB : M ⟶ B} {mB' : M' ⟶ B} {zB : Z ⟶ B}
  {π : P.ClassifyingFamily mB} {π' : P.ClassifyingFamily mB'}

/-- The unique `B`-morphism `M ⟶ Z` factoring `Φ` through `(M, mB, π)`. -/
def desc (hπ : IsCategoricalModuli π) (Φ : P.ClassifyingFamily zB) : M ⟶ Z := (hπ Φ).choose

/-- The descended morphism `hπ.desc Φ` commutes with the `B`-structure morphisms. -/
@[reassoc (attr := simp)] theorem desc_comp_structureMap (hπ : IsCategoricalModuli π)
    (Φ : P.ClassifyingFamily zB) : hπ.desc Φ ≫ zB = mB := (hπ Φ).choose_spec.1.1

/-- The descended morphism `hπ.desc Φ` factors `Φ.toSchemeHom` through `π.toSchemeHom`. -/
@[reassoc (attr := simp)] theorem toSchemeHom_comp_desc (hπ : IsCategoricalModuli π)
    (Φ : P.ClassifyingFamily zB) {X : EllObj B} (α : P.obj (op X)) :
    π.toSchemeHom α ≫ hπ.desc Φ = Φ.toSchemeHom α := (hπ Φ).choose_spec.1.2 α

/-- Postcomposing `π` with `hπ.desc Φ` recovers `Φ`. -/
@[simp] theorem comp_desc (hπ : IsCategoricalModuli π) (Φ : P.ClassifyingFamily zB) :
    π.comp (hπ.desc Φ) (hπ.desc_comp_structureMap Φ) = Φ := by
  ext; exact hπ.toSchemeHom_comp_desc Φ _

/-- Uniqueness of the `B`-morphism factoring `Φ` through `(M, mB, π)`. -/
theorem desc_unique (hπ : IsCategoricalModuli π) (Φ : P.ClassifyingFamily zB) {φ : M ⟶ Z}
    (hφB : φ ≫ zB = mB)
    (hφ : ∀ {X : EllObj B} (α : P.obj (op X)), π.toSchemeHom α ≫ φ = Φ.toSchemeHom α) :
    φ = hπ.desc Φ := (hπ Φ).choose_spec.2 φ ⟨hφB, hφ⟩

/-- Two `B`-morphisms out of `(M, mB, π)` agree once they agree on all `π.toSchemeHom α`. -/
theorem hom_ext (hπ : IsCategoricalModuli π) {φ ψ : M ⟶ Z}
    (hφB : φ ≫ zB = mB) (hψB : ψ ≫ zB = mB)
    (h : ∀ {X : EllObj B} (α : P.obj (op X)), π.toSchemeHom α ≫ φ = π.toSchemeHom α ≫ ψ) :
    φ = ψ :=
  (hπ.desc_unique (π.comp ψ hψB) hφB fun α ↦ h α).trans
    (hπ.desc_unique (π.comp ψ hψB) hψB fun _ ↦ by simp).symm

/-- The unique factoring morphism of `π` through itself is `𝟙 M`. -/
@[simp] theorem desc_self (hπ : IsCategoricalModuli π) : hπ.desc π = 𝟙 M :=
  (hπ.desc_unique π (Category.id_comp mB) fun _ ↦ Category.comp_id _).symm

/-- Canonical `B`-scheme isomorphism between any two categorical moduli schemes for `P`. -/
def isoOfIsCategoricalModuli (hπ : IsCategoricalModuli π) (hπ' : IsCategoricalModuli π') :
    M ≅ M' where
  hom := hπ.desc π'
  inv := hπ'.desc π
  hom_inv_id := hπ.hom_ext (by simp) (Category.id_comp mB) fun α ↦ by
    rw [← Category.assoc, hπ.toSchemeHom_comp_desc, hπ'.toSchemeHom_comp_desc, Category.comp_id]
  inv_hom_id := hπ'.hom_ext (by simp) (Category.id_comp mB') fun α ↦ by
    rw [← Category.assoc, hπ'.toSchemeHom_comp_desc, hπ.toSchemeHom_comp_desc, Category.comp_id]

/-- Forward morphism of `hπ.isoOfIsCategoricalModuli hπ'`. -/
@[simp] theorem isoOfIsCategoricalModuli_hom (hπ : IsCategoricalModuli π)
    (hπ' : IsCategoricalModuli π') : (hπ.isoOfIsCategoricalModuli hπ').hom = hπ.desc π' := (rfl)

/-- Inverse morphism of `hπ.isoOfIsCategoricalModuli hπ'`. -/
@[simp] theorem isoOfIsCategoricalModuli_inv (hπ : IsCategoricalModuli π)
    (hπ' : IsCategoricalModuli π') : (hπ.isoOfIsCategoricalModuli hπ').inv = hπ'.desc π := (rfl)

/-- Transport of `IsCategoricalModuli` along a `B`-scheme isomorphism. -/
theorem of_iso (hπ : IsCategoricalModuli π) (e : M ≅ M') (he : e.hom ≫ mB' = mB) :
    IsCategoricalModuli (π.comp e.hom he) := by
  rw [isCategoricalModuli_iff]; intro W wB Φ
  have he' : e.inv ≫ mB = mB' := by rw [← he, Iso.inv_hom_id_assoc]
  refine ⟨e.inv ≫ hπ.desc Φ, ⟨by rw [Category.assoc, hπ.desc_comp_structureMap, he'], fun α ↦ ?_⟩,
    fun ψ ⟨hψB, hψ⟩ ↦ ?_⟩
  · rw [ClassifyingFamily.comp_toSchemeHom, Category.assoc, Iso.hom_inv_id_assoc,
      hπ.toSchemeHom_comp_desc]
  · rw [Iso.eq_inv_comp]
    exact hπ.desc_unique Φ (by rw [Category.assoc, hψB, he]) fun α ↦ by
      simpa [Category.assoc] using hψ α
end IsCategoricalModuli

/-- `π : P.ClassifyingFamily mB` makes `(M, mB : M ⟶ B)` a coarse moduli scheme for `P` if it is a
categorical moduli scheme and `ModuliClass.toHom π` is bijective on geometric points over every
algebraically closed field `K`. -/
def IsCoarseModuli {M : Scheme.{u}} {mB : M ⟶ B} (π : P.ClassifyingFamily mB) : Prop :=
  IsCategoricalModuli π ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (xB : Spec (.of K) ⟶ B),
      Function.Bijective (ModuliClass.toHom (sB := xB) π)

/-- Unfolding characterization of `IsCoarseModuli π`. -/
@[grind =] theorem isCoarseModuli_iff {M : Scheme.{u}} {mB : M ⟶ B}
    (π : P.ClassifyingFamily mB) :
    IsCoarseModuli π ↔
      IsCategoricalModuli π ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K] (xB : Spec (.of K) ⟶ B),
          Function.Bijective (ModuliClass.toHom (sB := xB) π) := (Iff.rfl)

/-- Every coarse moduli scheme is a categorical moduli scheme. -/
theorem IsCoarseModuli.isCategoricalModuli {M : Scheme.{u}} {mB : M ⟶ B}
    {π : P.ClassifyingFamily mB} (hπ : IsCoarseModuli π) : IsCategoricalModuli π := hπ.1

/-- Geometric-point bijectivity of a coarse moduli scheme over any algebraically closed field. -/
theorem IsCoarseModuli.bijective_toHom {M : Scheme.{u}} {mB : M ⟶ B}
    {π : P.ClassifyingFamily mB} (hπ : IsCoarseModuli π)
    (K : Type u) [Field K] [IsAlgClosed K] (xB : Spec (.of K) ⟶ B) :
    Function.Bijective (ModuliClass.toHom (sB := xB) π) := hπ.2 K xB

/-- Transport of `IsCoarseModuli` along a `B`-scheme isomorphism. -/
theorem IsCoarseModuli.of_iso {M M' : Scheme.{u}} {mB : M ⟶ B} {mB' : M' ⟶ B}
    {π : P.ClassifyingFamily mB} (hπ : IsCoarseModuli π) (e : M ≅ M') (he : e.hom ≫ mB' = mB) :
    IsCoarseModuli (π.comp e.hom he) := by
  refine ⟨hπ.isCategoricalModuli.of_iso e he, fun K _ _ xB ↦ ?_⟩
  have he' : e.inv ≫ mB = mB' := by rw [← he, Iso.inv_hom_id_assoc]
  let postEquiv : {f : Spec (.of K) ⟶ M // f ≫ mB = xB} ≃
      {f : Spec (.of K) ⟶ M' // f ≫ mB' = xB} :=
    { toFun f := ⟨f.1 ≫ e.hom, by rw [Category.assoc, he, f.2]⟩
      invFun g := ⟨g.1 ≫ e.inv, by rw [Category.assoc, he', g.2]⟩
      left_inv f := Subtype.ext (by simp)
      right_inv g := Subtype.ext (by simp) }
  have hEq : ModuliClass.toHom (sB := xB) (π.comp e.hom he) =
      postEquiv ∘ ModuliClass.toHom (sB := xB) π := by
    ext c; exact ModuliClass.toHom_comp_coe π e.hom he c
  rw [hEq]; exact postEquiv.bijective.comp (hπ.bijective_toHom K xB)
end ModuliPredicates

/-! ### Fine representable specialization -/

section Representable
variable {B : Scheme.{u}} {P : ModuliProblem B} {U : EllObj B}

/-- The Yoneda classifying family on `(U.base, U.structureMap)` for `R_P : P.RepresentableBy U`,
sending `α ∈ P(X)` to the base morphism of its classifying arrow `X ⟶ U`. -/
def representableClassifyingFamily (R_P : P.RepresentableBy U) :
    P.ClassifyingFamily U.structureMap where
  toSchemeHom α := (R_P.homEquiv.symm α).base
  comp_structureMap α := (R_P.homEquiv.symm α).base_structureMap
  naturality f α :=
    (congrArg EllObj.Hom.base (R_P.comp_homEquiv_symm α f).symm).trans (EllObj.comp_base _ _)

/-- Underlying scheme morphism of `representableClassifyingFamily R_P` at `α`. -/
@[simp, grind =] theorem representableClassifyingFamily_toSchemeHom (R_P : P.RepresentableBy U)
    {X : EllObj B} (α : P.obj (op X)) :
    (representableClassifyingFamily R_P).toSchemeHom α = (R_P.homEquiv.symm α).base := (rfl)

/-- The Yoneda classifying morphism of `R_P.homEquiv k` is the base morphism `k.base`. -/
@[reassoc] theorem representableClassifyingFamily_homEquiv (R_P : P.RepresentableBy U)
    {X : EllObj B} (k : X ⟶ U) :
    (representableClassifyingFamily R_P).toSchemeHom (R_P.homEquiv k) = k.base := by simp

/-- If `P` is represented by `U : EllObj B`, then `(U.base, U.structureMap)` with its Yoneda
classifying family is a categorical moduli scheme for `P` over `B`. -/
theorem isCategoricalModuli_representable (R_P : P.RepresentableBy U) :
    IsCategoricalModuli (representableClassifyingFamily R_P) := by
  rw [isCategoricalModuli_iff]; intro Z zB Φ
  refine ⟨Φ.toSchemeHom (R_P.homEquiv (𝟙 U)), ⟨Φ.comp_structureMap _, fun α ↦ ?_⟩,
    fun ψ ⟨_, hψ⟩ ↦ by simpa using hψ (R_P.homEquiv (𝟙 U))⟩
  rw [representableClassifyingFamily_toSchemeHom, ← Φ.naturality, ← R_P.homEquiv_comp,
    Category.comp_id, Equiv.apply_symm_apply]

private def representableModuliClassFromHom (R_P : P.RepresentableBy U)
    {S : Scheme.{u}} {sB : S ⟶ B} (f : S ⟶ U.base) (hf : f ≫ U.structureMap = sB) :
    ModuliClass P sB :=
  ModuliClass.mk (U.curve.baseChange f)
    (R_P.homEquiv (U.baseChangeHom (T := Over.mk sB) (Over.homMk f hf)))

/-- For `R_P : P.RepresentableBy U` and any `B`-scheme `(S, sB : S ⟶ B)`, the Yoneda classifying
family induces an equivalence `ModuliClass P sB ≃ {f : S ⟶ U.base // f ≫ U.structureMap = sB}`. -/
def moduliClassEquivOfRepresentableBy (R_P : P.RepresentableBy U)
    {S : Scheme.{u}} (sB : S ⟶ B) :
    ModuliClass P sB ≃ {f : S ⟶ U.base // f ≫ U.structureMap = sB} where
  toFun := ModuliClass.toHom (representableClassifyingFamily R_P)
  invFun f := representableModuliClassFromHom R_P f.1 f.2
  left_inv := ModuliClass.ind fun E α ↦ by
    have hsub : (ModuliClass.mk E α).toHom (representableClassifyingFamily R_P) =
        ⟨(R_P.homEquiv.symm α).base, (R_P.homEquiv.symm α).base_structureMap⟩ :=
      Subtype.ext (by rw [ModuliClass.toHom_mk_coe, representableClassifyingFamily_toSchemeHom])
    change representableModuliClassFromHom R_P
      ((ModuliClass.mk E α).toHom (representableClassifyingFamily R_P)).1
      ((ModuliClass.mk E α).toHom (representableClassifyingFamily R_P)).2 = ModuliClass.mk E α
    rw [hsub]; dsimp only [representableModuliClassFromHom]
    let k : (⟨S, sB, E⟩ : EllObj B) ⟶ U := R_P.homEquiv.symm α
    let ov : Over.mk sB ⟶ (EllObj.forget B).obj U := Over.homMk k.base k.base_structureMap
    let g : U.baseChange ov ⟶ U := U.baseChangeHom ov
    let σ := EllObj.Hom.lift g k (𝟙 S)
      ((Category.id_comp g.base).trans (EllObj.baseChangeHom_base U ov))
    refine (ModuliClass.mk_eq_mk_iff.mpr ⟨σ, EllObj.Hom.lift_base _ _ _ _, ?_⟩).symm
    have hcomp : σ ≫ g = k := EllObj.Hom.lift_comp _ _ _ _
    have h1 := R_P.homEquiv_comp σ g
    rw [hcomp] at h1
    exact h1.symm.trans (Equiv.apply_symm_apply _ _)
  right_inv f := Subtype.ext <| by
    dsimp only [representableModuliClassFromHom]; rw [ModuliClass.toHom_mk_coe]
    let ov : Over.mk sB ⟶ (EllObj.forget B).obj U := Over.homMk f.1 f.2
    exact (representableClassifyingFamily_homEquiv R_P (U.baseChangeHom ov)).trans
      (EllObj.baseChangeHom_base U ov)

/-- Forward map of `moduliClassEquivOfRepresentableBy R_P sB` agrees with `ModuliClass.toHom`. -/
@[simp] theorem moduliClassEquivOfRepresentableBy_apply_coe (R_P : P.RepresentableBy U)
    {S : Scheme.{u}} (sB : S ⟶ B) (c : ModuliClass P sB) :
    (moduliClassEquivOfRepresentableBy R_P sB c : S ⟶ U.base) =
      (c.toHom (representableClassifyingFamily R_P) : S ⟶ U.base) := (rfl)

/-- Inverse map of `moduliClassEquivOfRepresentableBy R_P sB` pulls back `U` along `f`. -/
@[simp] theorem moduliClassEquivOfRepresentableBy_symm_apply (R_P : P.RepresentableBy U)
    {S : Scheme.{u}} (sB : S ⟶ B) (f : {f : S ⟶ U.base // f ≫ U.structureMap = sB}) :
    (moduliClassEquivOfRepresentableBy R_P sB).symm f =
      ModuliClass.mk (U.curve.baseChange f.1)
        (R_P.homEquiv (U.baseChangeHom (T := Over.mk sB) (Over.homMk f.1 f.2))) := (rfl)

/-- If `P` is represented by `U : EllObj B`, then `(U.base, U.structureMap)` with its Yoneda
classifying family is a coarse moduli scheme for `P` over `B`. -/
theorem isCoarseModuli_representable (R_P : P.RepresentableBy U) :
    IsCoarseModuli (representableClassifyingFamily R_P) :=
  ⟨isCategoricalModuli_representable R_P, fun _ _ _ xB ↦
    (moduliClassEquivOfRepresentableBy R_P xB).bijective⟩
end Representable

/-! ### Universal coarse moduli theorem for rigidifier quotients -/

namespace RelRepData
section CategoricalQuotient
variable {B : Scheme.{u}} {P Q : ModuliProblem B} (D : Q.RelRepData)
  {V : EllObj B} (R : (P ⊗ Q).RepresentableBy V)

private lemma universal_classifyingFamily_condition {Z : Scheme.{u}} {zB : Z ⟶ B}
    (Φ : P.ClassifyingFamily zB) :
    (D.rep V).hom ≫ Φ.toSchemeHom ((fst P Q).app (op V) (R.homEquiv (𝟙 V))) =
      (D.doubleSnd R).base ≫ Φ.toSchemeHom ((fst P Q).app (op V) (R.homEquiv (𝟙 V))) := by
  set αV : P.obj (op V) := (fst P Q).app (op V) (R.homEquiv (𝟙 V))
  have h1 := Φ.naturality (V.baseChangeFunctorHom (D.rep V)) αV
  have h2 := Φ.naturality (D.doubleSnd R) αV
  rw [EllObj.baseChangeFunctorHom_base] at h1
  have heq : P.map (V.baseChangeFunctorHom (D.rep V)).op αV = P.map (D.doubleSnd R).op αV := by
    have ha := congrArg Prod.fst (R.homEquiv_comp (V.baseChangeFunctorHom (D.rep V)) (𝟙 V))
    have hb := congrArg Prod.fst (R.homEquiv_comp (D.doubleSnd R) (𝟙 V))
    simp only [Category.comp_id, Functor.Monoidal.tensorObj_map_apply_fst] at ha hb
    have hd := D.fst_homEquiv_comp_doubleSnd R (𝟙 _)
    simp only [Category.id_comp] at hd
    exact ha.symm.trans (hd.symm.trans hb)
  exact h1.symm.trans ((congrArg Φ.toSchemeHom heq).trans h2)

section WithQuotientHypotheses
variable [IsAffine V.base] [IsFinite (D.rep V).hom] [Flat (D.rep V).hom]
  [LocallyOfFinitePresentation (D.rep V).hom]

/-- The unique `B`-morphism `D.doubleQuotient R ⟶ Z` descending `Φ : P.ClassifyingFamily zB`
along the rigidifier coequalizer `D.doubleQuotientπ R`. -/
def doubleQuotientDesc (hP : P.IsRigid) {Z : Scheme.{u}} {zB : Z ⟶ B}
    (Φ : P.ClassifyingFamily zB) : D.doubleQuotient R ⟶ Z :=
  (D.isColimitDoubleQuotientCofork R hP).desc
    (Cofork.ofπ (Φ.toSchemeHom ((fst P Q).app (op V) (R.homEquiv (𝟙 V))))
      (universal_classifyingFamily_condition D R Φ))

/-- Composition of `D.doubleQuotientπ R` with `D.doubleQuotientDesc R hP Φ`. -/
@[reassoc (attr := simp)] theorem doubleQuotientπ_doubleQuotientDesc (hP : P.IsRigid)
    {Z : Scheme.{u}} {zB : Z ⟶ B} (Φ : P.ClassifyingFamily zB) :
    D.doubleQuotientπ R ≫ D.doubleQuotientDesc R hP Φ =
      Φ.toSchemeHom ((fst P Q).app (op V) (R.homEquiv (𝟙 V))) :=
  (D.isColimitDoubleQuotientCofork R hP).fac _ WalkingParallelPair.one

/-- The descended morphism `D.doubleQuotientDesc R hP Φ` is a `B`-morphism. -/
@[reassoc (attr := simp)] theorem doubleQuotientDesc_comp_structureMap (hP : P.IsRigid)
    {Z : Scheme.{u}} {zB : Z ⟶ B} (Φ : P.ClassifyingFamily zB) :
    D.doubleQuotientDesc R hP Φ ≫ zB = D.doubleQuotientStructureMap R hP := by
  have : Epi (D.doubleQuotientπ R) := Cofork.IsColimit.epi (D.isColimitDoubleQuotientCofork R hP)
  refine (cancel_epi (D.doubleQuotientπ R)).mp ?_
  rw [doubleQuotientπ_doubleQuotientDesc_assoc, Φ.comp_structureMap,
    doubleQuotientπ_doubleQuotientStructureMap]

/-- The fppf-descended classifying family from `P` to `D.doubleQuotient R` over `B`. -/
def doubleQuotientClassifyingFamily
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (hP : P.IsRigid) :
    P.ClassifyingFamily (D.doubleQuotientStructureMap R hP) where
  toSchemeHom α := D.toDoubleQuotient R hf hl hs α
  comp_structureMap α := D.toDoubleQuotient_doubleQuotientStructureMap R hf hl hs hP α
  naturality f α := D.toDoubleQuotient_map R hf hl hs f α

/-- Underlying scheme morphism of `D.doubleQuotientClassifyingFamily` at `α`. -/
@[simp, grind =] theorem doubleQuotientClassifyingFamily_toSchemeHom
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (hP : P.IsRigid) {X : EllObj B} (α : P.obj (op X)) :
    (D.doubleQuotientClassifyingFamily R hf hl hs hP).toSchemeHom α =
      D.toDoubleQuotient R hf hl hs α := (rfl)

/-- Factorization of `Φ.toSchemeHom α` through `D.toDoubleQuotient` and `D.doubleQuotientDesc`. -/
@[reassoc (attr := simp)] theorem toDoubleQuotient_doubleQuotientDesc
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (hP : P.IsRigid)
    {Z : Scheme.{u}} {zB : Z ⟶ B} (Φ : P.ClassifyingFamily zB) {X : EllObj B} (α : P.obj (op X)) :
    D.toDoubleQuotient R hf hl hs α ≫ D.doubleQuotientDesc R hP Φ = Φ.toSchemeHom α := by
  have := D.hasProperty_iff.mp hf X
  have := D.hasProperty_iff.mp hl X
  have := D.hasProperty_iff.mp hs X
  have hEpi : Epi (D.rep X).hom := inferInstance
  have : Epi (X.baseChangeFunctorHom (D.rep X)).base := by
    rw [EllObj.baseChangeFunctorHom_base]; exact hEpi
  refine (cancel_epi (X.baseChangeFunctorHom (D.rep X)).base).mp ?_
  have hcomp := D.comp_toDoubleQuotient R hf hl hs α
    (X.baseChangeFunctorHom (D.rep X)) (D.universal X)
  let r := R.homEquiv.symm (P.map (X.baseChangeFunctorHom (D.rep X)).op α, D.universal X)
  have hr : P.map r.op ((fst P Q).app (op V) (R.homEquiv (𝟙 V))) =
      P.map (X.baseChangeFunctorHom (D.rep X)).op α := by
    have h1 := congrArg Prod.fst (R.homEquiv_comp r (𝟙 V))
    simp only [Category.comp_id, Functor.Monoidal.tensorObj_map_apply_fst] at h1
    exact h1.symm.trans (congrArg Prod.fst (R.homEquiv.apply_symm_apply _))
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ D.doubleQuotientDesc R hP Φ) hcomp).trans
      ((Category.assoc _ _ _).trans ?_))
  rw [doubleQuotientπ_doubleQuotientDesc]
  exact (Φ.naturality r _).symm.trans
    ((congrArg Φ.toSchemeHom hr).trans (Φ.naturality (X.baseChangeFunctorHom (D.rep X)) α))

/-- Uniqueness of the descended morphism out of `D.doubleQuotient R` factoring `Φ`. -/
theorem doubleQuotientDesc_unique
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (hP : P.IsRigid)
    {Z : Scheme.{u}} {zB : Z ⟶ B} (Φ : P.ClassifyingFamily zB) {ψ : D.doubleQuotient R ⟶ Z}
    (hψ : ∀ {X : EllObj B} (α : P.obj (op X)),
      D.toDoubleQuotient R hf hl hs α ≫ ψ = Φ.toSchemeHom α) :
    ψ = D.doubleQuotientDesc R hP Φ := by
  have : Epi (D.doubleQuotientπ R) := Cofork.IsColimit.epi (D.isColimitDoubleQuotientCofork R hP)
  refine (cancel_epi (D.doubleQuotientπ R)).mp ?_
  have hπ := D.toDoubleQuotient_fst_homEquiv R hf hl hs (𝟙 V)
  rw [EllObj.id_base, Category.id_comp] at hπ
  exact (by rw [← hπ]; exact hψ _ : D.doubleQuotientπ R ≫ ψ = _).trans
    (doubleQuotientπ_doubleQuotientDesc D R hP Φ).symm

/-- Universal categorical quotient property of Katz and Mazur's rigidifier quotient:
for rigid `P`, affine `V.base = M(P, Q)`, finite locally free `(D.rep V).hom`, and an fppf
surjective rigidifier `Q`, `(D.doubleQuotient R, D.doubleQuotientStructureMap R hP)` with
`D.doubleQuotientClassifyingFamily R hf hl hs hP` is a categorical moduli scheme for `P`. -/
theorem isCategoricalModuli_doubleQuotient
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (hP : P.IsRigid) :
    IsCategoricalModuli (D.doubleQuotientClassifyingFamily R hf hl hs hP) := by
  rw [isCategoricalModuli_iff]; intro _ _ Φ
  exact ⟨D.doubleQuotientDesc R hP Φ,
    ⟨D.doubleQuotientDesc_comp_structureMap R hP Φ, fun α ↦ by
      rw [doubleQuotientClassifyingFamily_toSchemeHom]
      exact D.toDoubleQuotient_doubleQuotientDesc R hf hl hs hP Φ α⟩,
    fun _ ⟨_, hψ⟩ ↦ D.doubleQuotientDesc_unique R hf hl hs hP Φ fun α ↦ by simpa using hψ α⟩
end WithQuotientHypotheses
end CategoricalQuotient

/-! ### Canonical independence of the rigidifier and representable comparison -/

section IndependenceAndComparison
variable {B : Scheme.{u}} {P Q₁ Q₂ : ModuliProblem B} (D₁ : Q₁.RelRepData) (D₂ : Q₂.RelRepData)
  {V₁ V₂ : EllObj B} (R₁ : (P ⊗ Q₁).RepresentableBy V₁) (R₂ : (P ⊗ Q₂).RepresentableBy V₂)
  [IsAffine V₁.base] [IsFinite (D₁.rep V₁).hom] [Flat (D₁.rep V₁).hom]
  [LocallyOfFinitePresentation (D₁.rep V₁).hom]
  [IsAffine V₂.base] [IsFinite (D₂.rep V₂).hom] [Flat (D₂.rep V₂).hom]
  [LocallyOfFinitePresentation (D₂.rep V₂).hom]
  (hf₁ : D₁.HasProperty @Flat) (hl₁ : D₁.HasProperty @LocallyOfFinitePresentation)
  (hs₁ : D₁.HasProperty @Surjective) (hf₂ : D₂.HasProperty @Flat)
  (hl₂ : D₂.HasProperty @LocallyOfFinitePresentation) (hs₂ : D₂.HasProperty @Surjective)
  (hP : P.IsRigid)

/-- Canonical `B`-scheme isomorphism between any two rigidifier quotients `D₁.doubleQuotient R₁`
and `D₂.doubleQuotient R₂` for the same rigid moduli problem `P`. -/
def doubleQuotientIso : D₁.doubleQuotient R₁ ≅ D₂.doubleQuotient R₂ :=
  (D₁.isCategoricalModuli_doubleQuotient R₁ hf₁ hl₁ hs₁ hP).isoOfIsCategoricalModuli
    (D₂.isCategoricalModuli_doubleQuotient R₂ hf₂ hl₂ hs₂ hP)

/-- The canonical isomorphism `doubleQuotientIso` commutes with the `B`-structure morphisms. -/
@[reassoc (attr := simp)] theorem doubleQuotientIso_hom_structureMap :
    (doubleQuotientIso D₁ D₂ R₁ R₂ hf₁ hl₁ hs₁ hf₂ hl₂ hs₂ hP).hom ≫
      D₂.doubleQuotientStructureMap R₂ hP = D₁.doubleQuotientStructureMap R₁ hP :=
  (D₁.isCategoricalModuli_doubleQuotient R₁ hf₁ hl₁ hs₁ hP).desc_comp_structureMap
    (D₂.doubleQuotientClassifyingFamily R₂ hf₂ hl₂ hs₂ hP)

/-- The canonical isomorphism `doubleQuotientIso` commutes with `toDoubleQuotient`. -/
@[reassoc (attr := simp)] theorem toDoubleQuotient_doubleQuotientIso_hom
    {X : EllObj B} (α : P.obj (op X)) :
    D₁.toDoubleQuotient R₁ hf₁ hl₁ hs₁ α ≫
      (doubleQuotientIso D₁ D₂ R₁ R₂ hf₁ hl₁ hs₁ hf₂ hl₂ hs₂ hP).hom =
        D₂.toDoubleQuotient R₂ hf₂ hl₂ hs₂ α := by
  simpa [doubleQuotientIso] using
    (D₁.isCategoricalModuli_doubleQuotient R₁ hf₁ hl₁ hs₁ hP).toSchemeHom_comp_desc
      (D₂.doubleQuotientClassifyingFamily R₂ hf₂ hl₂ hs₂ hP) α

/-- Uniqueness of the `B`-isomorphism between two rigidifier quotients commuting with the
classifying morphisms of `P`-structures. -/
theorem doubleQuotientIso_unique {θ : D₁.doubleQuotient R₁ ⟶ D₂.doubleQuotient R₂}
    (hθB : θ ≫ D₂.doubleQuotientStructureMap R₂ hP = D₁.doubleQuotientStructureMap R₁ hP)
    (hθ : ∀ {X : EllObj B} (α : P.obj (op X)),
      D₁.toDoubleQuotient R₁ hf₁ hl₁ hs₁ α ≫ θ = D₂.toDoubleQuotient R₂ hf₂ hl₂ hs₂ α) :
    θ = (doubleQuotientIso D₁ D₂ R₁ R₂ hf₁ hl₁ hs₁ hf₂ hl₂ hs₂ hP).hom := by
  rw [doubleQuotientIso, IsCategoricalModuli.isoOfIsCategoricalModuli_hom]
  exact (D₁.isCategoricalModuli_doubleQuotient R₁ hf₁ hl₁ hs₁ hP).desc_unique
    (D₂.doubleQuotientClassifyingFamily R₂ hf₂ hl₂ hs₂ hP) hθB fun α ↦ by simpa using hθ α
end IndependenceAndComparison

section RepresentableComparison
variable {B : Scheme.{u}} {P Q : ModuliProblem B} {U V : EllObj B}
  (R_P : P.RepresentableBy U) (D : Q.RelRepData) (R : (P ⊗ Q).RepresentableBy V)
  [IsAffine V.base] [IsFinite (D.rep V).hom] [Flat (D.rep V).hom]
  [LocallyOfFinitePresentation (D.rep V).hom]

/-- When `P` is already represented by `U : EllObj B`, its representing base `U.base` is
canonically `B`-isomorphic to any rigidifier quotient `D.doubleQuotient R` of `P`. -/
def representableIsoDoubleQuotient
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) : U.base ≅ D.doubleQuotient R :=
  (isCategoricalModuli_representable R_P).isoOfIsCategoricalModuli
    (D.isCategoricalModuli_doubleQuotient R hf hl hs (isRigid_of_representableBy R_P))

/-- `representableIsoDoubleQuotient` commutes with the `B`-structure morphisms. -/
@[reassoc (attr := simp)] theorem representableIsoDoubleQuotient_hom_structureMap
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) :
    (D.representableIsoDoubleQuotient R_P R hf hl hs).hom ≫
      D.doubleQuotientStructureMap R (isRigid_of_representableBy R_P) = U.structureMap := by
  rw [representableIsoDoubleQuotient, IsCategoricalModuli.isoOfIsCategoricalModuli_hom]
  exact (isCategoricalModuli_representable R_P).desc_comp_structureMap
    (D.doubleQuotientClassifyingFamily R hf hl hs (isRigid_of_representableBy R_P))

/-- `representableIsoDoubleQuotient` intertwines the Yoneda base map and `toDoubleQuotient`. -/
@[reassoc (attr := simp)] theorem representableIsoDoubleQuotient_comp_toDoubleQuotient
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) {X : EllObj B} (α : P.obj (op X)) :
    (R_P.homEquiv.symm α).base ≫ (D.representableIsoDoubleQuotient R_P R hf hl hs).hom =
      D.toDoubleQuotient R hf hl hs α := by
  rw [representableIsoDoubleQuotient, IsCategoricalModuli.isoOfIsCategoricalModuli_hom]
  simpa using (isCategoricalModuli_representable R_P).toSchemeHom_comp_desc
    (D.doubleQuotientClassifyingFamily R hf hl hs (isRigid_of_representableBy R_P)) α
end RepresentableComparison

/-! ### Geometric-point bijectivity over algebraically closed fields -/

section GeometricPoints
variable {B : Scheme.{u}} {P Q : ModuliProblem B}

private lemma exists_section_of_locallyOfFiniteType_of_surjective
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π] [Surjective π] :
    ∃ s : Spec (.of K) ⟶ Y, s ≫ π = 𝟙 (Spec (.of K)) := by
  obtain ⟨y, -⟩ := Surjective.surj (f := π) (IsLocalRing.closedPoint K)
  obtain ⟨s, hsπ, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem π ⟨y, trivial⟩
  exact ⟨s, hsπ⟩

private lemma nonempty_rigidifier_over_algClosed (D : Q.RelRepData)
    (hl : D.HasProperty @LocallyOfFinitePresentation) (hs : D.HasProperty @Surjective)
    {K : Type u} [Field K] [IsAlgClosed K] (xB : Spec (.of K) ⟶ B)
    (E : EllipticCurveGeom (Spec (.of K))) : Nonempty (Q.obj (op ⟨Spec (.of K), xB, E⟩)) := by
  let X : EllObj B := ⟨Spec (.of K), xB, E⟩
  have : LocallyOfFinitePresentation (D.rep X).hom := D.hasProperty_iff.mp hl X
  have : Surjective (D.rep X).hom := D.hasProperty_iff.mp hs X
  obtain ⟨s, hsπ⟩ := exists_section_of_locallyOfFiniteType_of_surjective (D.rep X).hom
  let k : Over.mk (𝟙 X.base) ⟶ D.rep X := Over.homMk s (by simpa [X] using hsπ)
  exact ⟨Q.map (EllObj.isoBaseChange (𝟙 X)).hom.op ((D.representableBy X).homEquiv k)⟩

variable (D : Q.RelRepData) {V : EllObj B} (R : (P ⊗ Q).RepresentableBy V)
  [IsAffine V.base] [IsFinite (D.rep V).hom] [Flat (D.rep V).hom]
  [LocallyOfFinitePresentation (D.rep V).hom]

/-- Over every algebraically closed field `K` and `xB : Spec (.of K) ⟶ B`,
`D.doubleQuotientClassifyingFamily` induces a bijection from `ModuliClass P xB` onto `B`-morphisms
`Spec (.of K) ⟶ D.doubleQuotient R`. -/
theorem bijective_moduliClass_toDoubleQuotient
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (hP : P.IsRigid)
    {K : Type u} [Field K] [IsAlgClosed K] (xB : Spec (.of K) ⟶ B) :
    Function.Bijective
      (ModuliClass.toHom (sB := xB) (D.doubleQuotientClassifyingFamily R hf hl hs hP)) := by
  refine ⟨ModuliClass.ind fun E₁ α₁ ↦ ModuliClass.ind fun E₂ α₂ hEq ↦ ?_, fun ⟨y, hyB⟩ ↦ ?_⟩
  · let X₁ : EllObj B := ⟨Spec (.of K), xB, E₁⟩
    let X₂ : EllObj B := ⟨Spec (.of K), xB, E₂⟩
    have hto : D.toDoubleQuotient R hf hl hs α₁ = D.toDoubleQuotient R hf hl hs α₂ := by
      simpa using congrArg Subtype.val hEq
    obtain ⟨d₁⟩ := nonempty_rigidifier_over_algClosed D hl hs xB E₁
    obtain ⟨d₂⟩ := nonempty_rigidifier_over_algClosed D hl hs xB E₂
    let f₁ : X₁ ⟶ V := R.homEquiv.symm (α₁, d₁)
    let f₂ : X₂ ⟶ V := R.homEquiv.symm (α₂, d₂)
    have hf₁ : D.toDoubleQuotient R hf hl hs α₁ = f₁.base ≫ D.doubleQuotientπ R := by
      have h := D.comp_toDoubleQuotient R hf hl hs α₁ (𝟙 X₁) d₁
      rwa [EllObj.id_base, Category.id_comp, op_id, Functor.map_id_apply] at h
    have hf₂ : D.toDoubleQuotient R hf hl hs α₂ = f₂.base ≫ D.doubleQuotientπ R := by
      have h := D.comp_toDoubleQuotient R hf hl hs α₂ (𝟙 X₂) d₂
      rwa [EllObj.id_base, Category.id_comp, op_id, Functor.map_id_apply] at h
    have hπ : f₁.base ≫ D.doubleQuotientπ R = 𝟙 (Spec (.of K)) ≫ f₂.base ≫ D.doubleQuotientπ R := by
      rw [Category.id_comp, ← hf₁, ← hf₂, hto]
    obtain ⟨σ, hσ, hmap⟩ := (D.base_comp_doubleQuotientπ_eq_iff R hP f₁ f₂ (𝟙 _)).mp hπ
    rw [congrArg Prod.fst (R.homEquiv.apply_symm_apply (α₁, d₁)),
      congrArg Prod.fst (R.homEquiv.apply_symm_apply (α₂, d₂))] at hmap
    exact ModuliClass.mk_eq_mk_iff.mpr ⟨σ, hσ, hmap⟩
  · have : Surjective (D.doubleQuotientπ R) := D.surjective_doubleQuotientπ R hP
    have : LocallyOfFinitePresentation (D.doubleQuotientπ R) :=
      D.locallyOfFinitePresentation_doubleQuotientπ R hP
    obtain ⟨s, hsπ⟩ := exists_section_of_locallyOfFiniteType_of_surjective
      (pullback.fst y (D.doubleQuotientπ R))
    let y' : Spec (.of K) ⟶ V.base := s ≫ pullback.snd y (D.doubleQuotientπ R)
    have hy' : y' ≫ D.doubleQuotientπ R = y := by
      dsimp only [y']; rw [Category.assoc, ← pullback.condition, ← Category.assoc, hsπ,
        Category.id_comp]
    have hy'B : y' ≫ V.structureMap = xB := by
      rw [← D.doubleQuotientπ_doubleQuotientStructureMap R hP, ← Category.assoc, hy', hyB]
    let ov : Over.mk xB ⟶ (EllObj.forget B).obj V := Over.homMk y' hy'B
    let g : V.baseChange ov ⟶ V := V.baseChangeHom ov
    let αK : P.obj (op ⟨Spec (.of K), xB, V.curve.baseChange y'⟩) := (R.homEquiv g).1
    refine ⟨ModuliClass.mk (V.curve.baseChange y') αK, Subtype.ext ?_⟩
    rw [ModuliClass.toHom_mk_coe, doubleQuotientClassifyingFamily_toSchemeHom]
    exact ((D.toDoubleQuotient_fst_homEquiv R hf hl hs g).trans
      (congrArg (· ≫ D.doubleQuotientπ R) (EllObj.baseChangeHom_base V ov))).trans hy'

/-- Katz and Mazur's rigidifier quotient `D.doubleQuotient R = M(P, Q) / M(P, Q, Q)` is a coarse
moduli scheme for `P` over `B` whenever `P` is rigid, `V.base = M(P, Q)` is affine,
`(D.rep V).hom` is finite locally free, and `Q` is flat, locally of finite presentation, and
surjective over `EllObj B`. -/
theorem isCoarseModuli_doubleQuotient
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (hP : P.IsRigid) :
    IsCoarseModuli (D.doubleQuotientClassifyingFamily R hf hl hs hP) :=
  ⟨D.isCategoricalModuli_doubleQuotient R hf hl hs hP,
    fun _ _ _ xB ↦ D.bijective_moduliClass_toDoubleQuotient R hf hl hs hP xB⟩
end GeometricPoints
end RelRepData

/-! ### Coarse moduli schemes `Y(N)_{B, M}` via auxiliary `[Γ₁(M)]_naive` rigidifiers -/

section CoarseModularCurve
/-- When `M` is invertible on `B`, `[Γ₁(M)]_naive` is flat over `EllObj B`. -/
theorem hasProperty_flat_gammaOneNaiveRelRepData {B : Scheme.{u}} {M : ℕ} [NeZero M]
    (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := M)).HasProperty @Flat :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦ by
    have := (RelRepData.hasProperty_iff _).mp (hasProperty_etale_gammaOneNaiveRelRepData hM) X
    infer_instance

/-- When `M` is invertible on `B`, `[Γ₁(M)]_naive` is locally finitely presented over `EllObj B`. -/
theorem hasProperty_lfp_gammaOneNaiveRelRepData {B : Scheme.{u}} {M : ℕ} [NeZero M]
    (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := M)).HasProperty @LocallyOfFinitePresentation :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦ by
    have := (RelRepData.hasProperty_iff _).mp (hasProperty_etale_gammaOneNaiveRelRepData hM) X
    infer_instance

/-- The object of `EllObj B` obtained by base changing `EllObj.yOne B M` to the Drinfeld-basis
scheme of `[Γ(N)]`. -/
abbrev gammaYOneObj (B : Scheme.{u}) (N M : ℕ) [NeZero N] [NeZero M] : EllObj B :=
  (EllObj.yOne B M).baseChangeFunctor.obj ((gammaRelRepData B N).rep (EllObj.yOne B M))

variable (B : Scheme.{u}) (N M : ℕ) [NeZero N] [NeZero M]

/-- Representation of `[Γ(N)] ⊗ [Γ₁(M)]_naive` (`4 ≤ M`) over the Drinfeld-basis scheme on
`EllObj.yOne B M`. -/
def gammaTensorGammaOneNaiveRepresentableBy (hM4 : 4 ≤ M) :
    (gamma B N ⊗ gammaOneNaive B M).RepresentableBy (gammaYOneObj B N M) :=
  (gammaRelRepData B N).tensorRepresentableBy (gammaOneNaiveRepresentableBy hM4)

/-- The coarse moduli scheme `Y(N)_{B, M}` of Drinfeld `[Γ(N)]`-level structures over `B`,
constructed as `M([Γ(N)], [Γ₁(M)]_naive) / M([Γ(N)], [Γ₁(M)]_naive, [Γ₁(M)]_naive)` for `4 ≤ M`. -/
abbrev coarseY (hM4 : 4 ≤ M) : Scheme.{u} :=
  (gammaOneNaiveRelRepData (B := B) (N := M)).doubleQuotient
    (gammaTensorGammaOneNaiveRepresentableBy B N M hM4)

section OverAffineBase
variable {B N M} [IsAffine B]

private lemma gammaYOne_quotient_hyps (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    IsAffine (gammaYOneObj B N M).base ∧
      IsFinite ((gammaOneNaiveRelRepData (B := B) (N := M)).rep (gammaYOneObj B N M)).hom ∧
      Flat ((gammaOneNaiveRelRepData (B := B) (N := M)).rep (gammaYOneObj B N M)).hom ∧
      LocallyOfFinitePresentation
        ((gammaOneNaiveRelRepData (B := B) (N := M)).rep (gammaYOneObj B N M)).hom := by
  have : IsAffine (EllObj.yOne B M).base := EllObj.isAffine_yOne_base B M hM
  have : IsFinite ((gammaRelRepData B N).rep (EllObj.yOne B M)).hom :=
    (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaRelRepData B N) _
  have hAff : IsAffine (((gammaRelRepData B N).rep (EllObj.yOne B M)).left) :=
    isAffine_of_isAffineHom ((gammaRelRepData B N).rep (EllObj.yOne B M)).hom
  exact ⟨hAff,
    (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaOneNaiveRelRepData hM) _,
    (RelRepData.hasProperty_iff _).mp (hasProperty_flat_gammaOneNaiveRelRepData hM) _,
    (RelRepData.hasProperty_iff _).mp (hasProperty_lfp_gammaOneNaiveRelRepData hM) _⟩

variable (B N M)

/-- The `B`-structure morphism `Y(N)_{B, M} ⟶ B` of `coarseY B N M hM4`, for `3 ≤ N` and `4 ≤ M`
invertible in every residue field of the affine base `B`. -/
def coarseYStructureMap (hN3 : 3 ≤ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hM4 : 4 ≤ M) (hM : ∀ b : B, (M : B.residueField b) ≠ 0) : coarseY B N M hM4 ⟶ B :=
  have := (gammaYOne_quotient_hyps (N := N) hM).1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.2.1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.2.2
  (gammaOneNaiveRelRepData (B := B) (N := M)).doubleQuotientStructureMap
    (gammaTensorGammaOneNaiveRepresentableBy B N M hM4) (isRigid_gamma B N hN hN3)

/-- The classifying family of `[Γ(N)]`-level structures into `Y(N)_{B, M}`. -/
def coarseYClassifyingFamily (hN3 : 3 ≤ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hM4 : 4 ≤ M) (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    (gamma B N).ClassifyingFamily (coarseYStructureMap B N M hN3 hN hM4 hM) :=
  have := (gammaYOne_quotient_hyps (N := N) hM).1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.2.1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.2.2
  (gammaOneNaiveRelRepData (B := B) (N := M)).doubleQuotientClassifyingFamily
    (gammaTensorGammaOneNaiveRepresentableBy B N M hM4)
    (hasProperty_flat_gammaOneNaiveRelRepData hM) (hasProperty_lfp_gammaOneNaiveRelRepData hM)
    (hasProperty_surjective_gammaOneNaiveRelRepData hM) (isRigid_gamma B N hN hN3)

/-- Underlying scheme morphism of `coarseYClassifyingFamily` at `α`. -/
@[simp, grind =] theorem coarseYClassifyingFamily_toSchemeHom (hN3 : 3 ≤ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (hM4 : 4 ≤ M)
    (hM : ∀ b : B, (M : B.residueField b) ≠ 0) {X : EllObj B} (α : (gamma B N).obj (op X)) :
    (coarseYClassifyingFamily B N M hN3 hN hM4 hM).toSchemeHom α =
      (gammaOneNaiveRelRepData (B := B) (N := M)).toDoubleQuotient
        (gammaTensorGammaOneNaiveRepresentableBy B N M hM4)
        (hasProperty_flat_gammaOneNaiveRelRepData hM) (hasProperty_lfp_gammaOneNaiveRelRepData hM)
        (hasProperty_surjective_gammaOneNaiveRelRepData hM) α := (rfl)

/-- `Y(N)_{B, M}` is a coarse moduli scheme for `[Γ(N)]` over an affine scheme `B` when `3 ≤ N`
and `4 ≤ M` are invertible in every residue field of `B`. -/
theorem isCoarseModuli_coarseY (hN3 : 3 ≤ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hM4 : 4 ≤ M) (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    IsCoarseModuli (coarseYClassifyingFamily B N M hN3 hN hM4 hM) := by
  have := (gammaYOne_quotient_hyps (N := N) hM).1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.2.1
  have := (gammaYOne_quotient_hyps (N := N) hM).2.2.2
  exact (gammaOneNaiveRelRepData (B := B) (N := M)).isCoarseModuli_doubleQuotient
    (gammaTensorGammaOneNaiveRepresentableBy B N M hM4)
    (hasProperty_flat_gammaOneNaiveRelRepData hM) (hasProperty_lfp_gammaOneNaiveRelRepData hM)
    (hasProperty_surjective_gammaOneNaiveRelRepData hM) (isRigid_gamma B N hN hN3)

/-- `Y(N)_{B, M}` is a categorical moduli scheme for `[Γ(N)]` over an affine scheme `B` when
`3 ≤ N` and `4 ≤ M` are invertible in every residue field of `B`. -/
theorem isCategoricalModuli_coarseY (hN3 : 3 ≤ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (hM4 : 4 ≤ M) (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    IsCategoricalModuli (coarseYClassifyingFamily B N M hN3 hN hM4 hM) :=
  (isCoarseModuli_coarseY B N M hN3 hN hM4 hM).isCategoricalModuli

section CoarseYIso
variable (hN3 : 3 ≤ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
  {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
  (hM₁4 : 4 ≤ M₁) (hM₁ : ∀ b : B, (M₁ : B.residueField b) ≠ 0)
  (hM₂4 : 4 ≤ M₂) (hM₂ : ∀ b : B, (M₂ : B.residueField b) ≠ 0)

/-- Canonical `B`-scheme isomorphism `Y(N)_{B, M₁} ≅ Y(N)_{B, M₂}` between the coarse moduli
schemes constructed via any two auxiliary rigidifier levels `M₁, M₂ ≥ 4` invertible on `B`. -/
def coarseYIso : coarseY B N M₁ hM₁4 ≅ coarseY B N M₂ hM₂4 :=
  (isCategoricalModuli_coarseY B N M₁ hN3 hN hM₁4 hM₁).isoOfIsCategoricalModuli
    (isCategoricalModuli_coarseY B N M₂ hN3 hN hM₂4 hM₂)

/-- The canonical isomorphism `coarseYIso` commutes with the `B`-structure morphisms. -/
@[reassoc (attr := simp)] theorem coarseYIso_hom_structureMap :
    (coarseYIso B N hN3 hN hM₁4 hM₁ hM₂4 hM₂).hom ≫
      coarseYStructureMap B N M₂ hN3 hN hM₂4 hM₂ = coarseYStructureMap B N M₁ hN3 hN hM₁4 hM₁ := by
  rw [coarseYIso, IsCategoricalModuli.isoOfIsCategoricalModuli_hom]
  exact (isCategoricalModuli_coarseY B N M₁ hN3 hN hM₁4 hM₁).desc_comp_structureMap
    (coarseYClassifyingFamily B N M₂ hN3 hN hM₂4 hM₂)

/-- The canonical `B`-isomorphism `coarseYIso` commutes with the classifying morphisms of
`[Γ(N)]`-level structures. -/
@[reassoc] theorem coarseYClassifyingFamily_comp_coarseYIso_hom
    {X : EllObj B} (α : (gamma B N).obj (op X)) :
    (coarseYClassifyingFamily B N M₁ hN3 hN hM₁4 hM₁).toSchemeHom α ≫
      (coarseYIso B N hN3 hN hM₁4 hM₁ hM₂4 hM₂).hom =
        (coarseYClassifyingFamily B N M₂ hN3 hN hM₂4 hM₂).toSchemeHom α := by
  rw [coarseYIso, IsCategoricalModuli.isoOfIsCategoricalModuli_hom]
  exact (isCategoricalModuli_coarseY B N M₁ hN3 hN hM₁4 hM₁).toSchemeHom_comp_desc
    (coarseYClassifyingFamily B N M₂ hN3 hN hM₂4 hM₂) α

/-- The canonical isomorphism `coarseYIso` intertwines the two `toDoubleQuotient` maps. -/
@[reassoc (attr := simp)] theorem toDoubleQuotient_coarseYIso_hom
    {X : EllObj B} (α : (gamma B N).obj (op X)) :
    (gammaOneNaiveRelRepData (B := B) (N := M₁)).toDoubleQuotient
        (gammaTensorGammaOneNaiveRepresentableBy B N M₁ hM₁4)
        (hasProperty_flat_gammaOneNaiveRelRepData hM₁) (hasProperty_lfp_gammaOneNaiveRelRepData hM₁)
        (hasProperty_surjective_gammaOneNaiveRelRepData hM₁) α ≫
      (coarseYIso B N hN3 hN hM₁4 hM₁ hM₂4 hM₂).hom =
    (gammaOneNaiveRelRepData (B := B) (N := M₂)).toDoubleQuotient
      (gammaTensorGammaOneNaiveRepresentableBy B N M₂ hM₂4)
      (hasProperty_flat_gammaOneNaiveRelRepData hM₂) (hasProperty_lfp_gammaOneNaiveRelRepData hM₂)
      (hasProperty_surjective_gammaOneNaiveRelRepData hM₂) α :=
  coarseYClassifyingFamily_comp_coarseYIso_hom B N hN3 hN hM₁4 hM₁ hM₂4 hM₂ α

/-- Uniqueness of the `B`-isomorphism `Y(N)_{B, M₁} ⟶ Y(N)_{B, M₂}` commuting with the classifying
morphisms of `[Γ(N)]`-level structures. -/
theorem coarseYIso_unique {θ : coarseY B N M₁ hM₁4 ⟶ coarseY B N M₂ hM₂4}
    (hθB : θ ≫ coarseYStructureMap B N M₂ hN3 hN hM₂4 hM₂ =
      coarseYStructureMap B N M₁ hN3 hN hM₁4 hM₁)
    (hθ : ∀ {X : EllObj B} (α : (gamma B N).obj (op X)),
      (coarseYClassifyingFamily B N M₁ hN3 hN hM₁4 hM₁).toSchemeHom α ≫ θ =
        (coarseYClassifyingFamily B N M₂ hN3 hN hM₂4 hM₂).toSchemeHom α) :
    θ = (coarseYIso B N hN3 hN hM₁4 hM₁ hM₂4 hM₂).hom := by
  rw [coarseYIso, IsCategoricalModuli.isoOfIsCategoricalModuli_hom]
  exact (isCategoricalModuli_coarseY B N M₁ hN3 hN hM₁4 hM₁).desc_unique
    (coarseYClassifyingFamily B N M₂ hN3 hN hM₂4 hM₂) hθB hθ
end CoarseYIso
end OverAffineBase
end CoarseModularCurve

/-! ### Non-vacuity and sharpness witnesses over `Spec ℚ` -/

section Witnesses
open WeierstrassCurve

/-- Positive fine-moduli witness: `Y₁(4)_{ℚ}` is a coarse moduli scheme for `[Γ₁(4)]` over
`Spec ℚ`. -/
theorem isCoarseModuli_gammaOne_spec_rat_four :
    IsCoarseModuli (representableClassifyingFamily
      (gammaOneRepresentableBy (B := Spec (.of ℚ)) (N := 4)
        (hN := fun b ↦ Spec.natCast_residueField_ne_zero (by norm_num : (4 : ℚ) ≠ 0) b)
        (le_refl 4))) := isCoarseModuli_representable _

/-- Positive rigidifier-quotient witness: `Y(3)_{ℚ, 4}` is a coarse moduli scheme for `[Γ(3)]` over
`Spec ℚ`. -/
theorem isCoarseModuli_coarseY_spec_rat_three_four :
    IsCoarseModuli (coarseYClassifyingFamily (Spec (.of ℚ)) 3 4 (le_refl 3)
      (fun b ↦ Spec.natCast_residueField_ne_zero (by norm_num : (3 : ℚ) ≠ 0) b) (le_refl 4)
      (fun b ↦ Spec.natCast_residueField_ne_zero (by norm_num : (4 : ℚ) ≠ 0) b)) :=
  isCoarseModuli_coarseY (Spec (.of ℚ)) 3 4 (le_refl 3)
    (fun b ↦ Spec.natCast_residueField_ne_zero (by norm_num : (3 : ℚ) ≠ 0) b) (le_refl 4)
    (fun b ↦ Spec.natCast_residueField_ne_zero (by norm_num : (4 : ℚ) ≠ 0) b)

/-- The negation involution `[-1]` of `X = (S, E)` as an automorphism over `𝟙 S` in `EllObj B`. -/
def negEnd {B : Scheme.{u}} (X : EllObj B) : X ⟶ X where
  base := 𝟙 X.base
  base_structureMap := Category.id_comp _
  total := X.curve.neg
  isPullback := IsPullback.of_horiz_isIso ⟨by simp⟩
  zero_total := by simp

/-- The base morphism of the negation endomorphism `negEnd X` is `𝟙 X.base`. -/
@[simp] theorem negEnd_base {B : Scheme.{u}} (X : EllObj B) : (negEnd X).base = 𝟙 X.base := (rfl)

/-- The total-space morphism of the negation endomorphism `negEnd X` is `X.curve.neg`. -/
@[simp] theorem negEnd_total {B : Scheme.{u}} (X : EllObj B) : (negEnd X).total = X.curve.neg :=
  (rfl)

private def ratWeierstrassCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 1⟩

private instance instIsEllipticRatWeierstrassCurve : ratWeierstrassCurve.IsElliptic := by
  rw [isElliptic_iff]; norm_num [ratWeierstrassCurve, Δ, b₂, b₄, b₆, b₈]

private def ratEllCurve : EllObj (Spec (.of ℚ)) :=
  ⟨Spec (.of ℚ), 𝟙 _, ratWeierstrassCurve.toEllipticCurveGeom⟩

private lemma negEnd_ratEllCurve_ne_id : negEnd ratEllCurve ≠ 𝟙 ratEllCurve := fun h ↦ by
  have heq : ratWeierstrassCurve.toAffine.Equation 0 1 := by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [ratWeierstrassCurve]
  have hp : ratWeierstrassCurve.projModelAffinePoint heq ≫ ratWeierstrassCurve.projModelNeg =
      ratWeierstrassCurve.projModelAffinePoint heq := by
    have := congrArg (fun f ↦ ratWeierstrassCurve.projModelAffinePoint heq ≫
      (toEllipticCurveGeomIso ratWeierstrassCurve).inv ≫ f ≫
        (toEllipticCurveGeomIso ratWeierstrassCurve).hom) (congrArg EllObj.Hom.total h)
    simpa [ratEllCurve, neg_toEllipticCurveGeomIso_hom] using this
  rw [projModelAffinePoint_projModelNeg, projModelAffinePoint_inj] at hp
  norm_num [ratWeierstrassCurve, WeierstrassCurve.Affine.negY] at hp

/-- Negative rigidity witness over `Spec ℚ`: `[Γ(1)] = 𝟙_` is not rigid, because `[-1]` on
`y² = x³ - x + 1` over `ℚ` is non-identity over `𝟙 (Spec ℚ)` while fixing the unique structure. -/
theorem not_isRigid_tensorUnit_spec_rat :
    ¬ (𝟙_ (ModuliProblem (Spec (.of ℚ)))).IsRigid := fun hR ↦
  negEnd_ratEllCurve_ne_id ((isRigid_iff _).mp hR (negEnd ratEllCurve) rfl PUnit.unit rfl)

/-- Negative coarse-moduli witness over `Spec ℚ`: `Spec ℚ` with `structureMapFamily` is not a
coarse moduli scheme for `[Γ(1)]`, since curves of `j = 0` and `j = 1728` over `ℚ̅` are
non-isomorphic yet share the unique `ℚ`-morphism `Spec ℚ̅ ⟶ Spec ℚ`. -/
theorem not_isCoarseModuli_structureMapFamily_tensorUnit :
    ¬ IsCoarseModuli
      (ClassifyingFamily.structureMapFamily (𝟙_ (ModuliProblem (Spec (.of ℚ))))) := by
  intro hC
  let K := AlgebraicClosure ℚ
  let xB : Spec (.of K) ⟶ Spec (.of ℚ) := Spec.algebraMap ℚ K
  let W₀ : WeierstrassCurve K := ⟨0, 0, 1, 0, 0⟩
  let W₁ : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩
  have : W₀.IsElliptic := by rw [isElliptic_iff]; norm_num [W₀, Δ, b₂, b₄, b₆, b₈]
  have : W₁.IsElliptic := by rw [isElliptic_iff]; norm_num [W₁, Δ, b₂, b₄, b₆, b₈]
  let c₀ : ModuliClass (𝟙_ (ModuliProblem (Spec (.of ℚ)))) xB :=
    ModuliClass.mk W₀.toEllipticCurveGeom PUnit.unit
  let c₁ : ModuliClass (𝟙_ (ModuliProblem (Spec (.of ℚ)))) xB :=
    ModuliClass.mk W₁.toEllipticCurveGeom PUnit.unit
  have heqHom : c₀.toHom (ClassifyingFamily.structureMapFamily _) =
      c₁.toHom (ClassifyingFamily.structureMapFamily _) := Subtype.ext (by simp [c₀, c₁])
  obtain ⟨σ, hσ, -⟩ := ModuliClass.mk_eq_mk_iff.mp ((hC.bijective_toHom K xB).injective heqHom)
  have hj : W₀.toEllipticCurveGeom.j = W₁.toEllipticCurveGeom.j := by
    simpa [hσ] using (EllipticCurveGeom.appTop_j_of_isPullback σ.isPullback σ.zero_total).symm
  rw [j_toEllipticCurveGeom, j_toEllipticCurveGeom] at hj
  have hj' : W₀.j = W₁.j :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).1 hj
  have hj0 : W₀.j = 0 := by
    rw [WeierstrassCurve.j]; simp [show W₀.c₄ = 0 by norm_num [W₀, c₄, b₂, b₄]]
  have hj1 : W₁.j = 1728 := by
    rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, WeierstrassCurve.coe_Δ']
    norm_num [W₁, c₄, Δ, b₂, b₄, b₆, b₈]
  rw [hj0] at hj'; norm_num [hj1] at hj'
end Witnesses
end TauCeti.AlgebraicGeometry.ModuliProblem
