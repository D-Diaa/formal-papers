module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Cohomological `δ`-Functors Between Abelian Categories

This module introduces Grothendieck's cohomological `δ`-functors `DeltaFunctor C D` between
abelian categories `C` and `D`, their morphisms and category structure, universal `δ`-functors
and uniqueness up to canonical isomorphism, the construction of `δ`-functors from exact cochain
functors via the long exact homology sequence, and exact functors concentrated in degree `0`
(including a concrete universal witness on `ModuleCat.{0} ℤ`).

## Main declarations

- `PaperLib.CategoryTheory.DeltaFunctor`: a cohomological `δ`-functor `T : DeltaFunctor C D`,
  consisting of additive functors `T.obj n : C ⥤ D` (`n : ℕ`), natural connecting morphisms
  `T.δ hS n : (T.obj n).obj S.X₃ ⟶ (T.obj (n + 1)).obj S.X₁`, and the associated long exact
  cohomology sequence for every short exact sequence `S` in `C`.
- `PaperLib.CategoryTheory.DeltaFunctor.exact_map`,
  `PaperLib.CategoryTheory.DeltaFunctor.preservesFiniteLimits_zero`: exactness of
  `S.map (T.obj n)` and left-exactness (`PreservesFiniteLimits (T.obj 0)`).
- `PaperLib.CategoryTheory.DeltaFunctor.Hom`,
  `PaperLib.CategoryTheory.DeltaFunctor.instCategory`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoMk`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoApp`,
  `PaperLib.CategoryTheory.DeltaFunctor.isIso_iff_forall_isIso`: morphisms, category structure,
  and degreewise characterization of isomorphisms of `δ`-functors.
- `PaperLib.CategoryTheory.DeltaFunctor.IsUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.extendOfUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.ext_of_isUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoOfUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoOfUniversal_unique`: Grothendieck's universal
  `δ`-functors and uniqueness up to unique isomorphism extending a given degree-`0` isomorphism.
- `PaperLib.CategoryTheory.DeltaFunctor.ofExactCochainFunctor`: the `δ`-functor induced by an
  additive exact functor `G : C ⥤ CochainComplex D ℕ` via cohomology functors and snake-lemma
  connecting morphisms.
- `PaperLib.CategoryTheory.DeltaFunctor.ofExactFunctor`,
  `PaperLib.CategoryTheory.DeltaFunctor.isUniversal_ofExactFunctor`,
  `PaperLib.CategoryTheory.DeltaFunctor.idModuleCatInt`,
  `PaperLib.CategoryTheory.DeltaFunctor.isUniversal_idModuleCatInt`: an exact functor
  concentrated in degree `0` is a universal `δ`-functor, instantiated on `𝟭 (ModuleCat.{0} ℤ)`.

## References

- A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tohoku Math. J. **9** (1957),
  119–221. DOI: `10.2748/tmj/1178244839`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994. DOI: `10.1017/cbo9781139644136`,
  ISBN `0-521-43500-5`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  1977. ISBN `0-387-90244-9`.
-/

public section

universe u₁ v₁ u₂ v₂

open CategoryTheory
open Category Limits ZeroObject

namespace PaperLib.CategoryTheory

/-! ### 1. Definition and basic properties of `δ`-functors -/

/-- A cohomological `δ`-functor between abelian categories `C` and `D` consists of a sequence of
additive functors `obj n : C ⥤ D` (`n : ℕ`) together with natural connecting morphisms
`δ hS n : (obj n).obj S.X₃ ⟶ (obj (n + 1)).obj S.X₁` for each short exact sequence `S` in `C`,
yielding a long exact sequence starting with a monomorphism `(obj 0).map S.f`. -/
structure DeltaFunctor (C : Type u₁) [Category.{v₁} C] [Abelian C]
    (D : Type u₂) [Category.{v₂} D] [Abelian D] where
  /-- The degree-`n` component functor `T^n : C ⥤ D`. -/
  obj : ℕ → C ⥤ D
  /-- Every component functor `T^n` is additive. -/
  additive : ∀ n, (obj n).Additive := by infer_instance
  /-- The connecting morphism `δ^n : T^n(X₃) ⟶ T^{n+1}(X₁)` for a short exact sequence `S`. -/
  δ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ n : ℕ, (obj n).obj S.X₃ ⟶ (obj (n + 1)).obj S.X₁
  /-- Left-exactness at degree `0`: `T^0(S.f)` is a monomorphism for every short exact `S`. -/
  mono_map_f_zero : ∀ {S : ShortComplex C}, S.ShortExact → Mono ((obj 0).map S.f)
  /-- The composition `T^n(S.f) ≫ T^n(S.g)` vanishes for every short exact `S`. -/
  map_f_comp_map_g : ∀ {S : ShortComplex C}, S.ShortExact → ∀ n : ℕ,
    (obj n).map S.f ≫ (obj n).map S.g = 0
  /-- Exactness of `T^n(X₁) ⟶ T^n(X₂) ⟶ T^n(X₃)` for every short exact `S` and `n : ℕ`. -/
  exact_map_f_map_g : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (ShortComplex.mk ((obj n).map S.f) ((obj n).map S.g) (map_f_comp_map_g hS n)).Exact
  /-- The composition `T^n(S.g) ≫ δ^n` vanishes for every short exact `S` and `n : ℕ`. -/
  map_g_comp_δ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (obj n).map S.g ≫ δ hS n = 0
  /-- Exactness of `T^n(X₂) ⟶ T^n(X₃) ⟶ T^{n+1}(X₁)` for every short exact `S` and `n : ℕ`. -/
  exact_map_g_δ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (ShortComplex.mk ((obj n).map S.g) (δ hS n) (map_g_comp_δ hS n)).Exact
  /-- The composition `δ^n ≫ T^{n+1}(S.f)` vanishes for every short exact `S` and `n : ℕ`. -/
  δ_comp_map_f : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    δ hS n ≫ (obj (n + 1)).map S.f = 0
  /-- Exactness of `T^n(X₃) ⟶ T^{n+1}(X₁) ⟶ T^{n+1}(X₂)` for every short exact `S` and `n : ℕ`. -/
  exact_δ_map_f : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    (ShortComplex.mk (δ hS n) ((obj (n + 1)).map S.f) (δ_comp_map_f hS n)).Exact
  /-- Naturality of connecting morphisms with respect to morphisms of short exact sequences. -/
  δ_naturality : ∀ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact)
    (hS₂ : S₂.ShortExact) (n : ℕ),
    δ hS₁ n ≫ (obj (n + 1)).map φ.τ₁ = (obj n).map φ.τ₃ ≫ δ hS₂ n

attribute [instance] DeltaFunctor.additive
attribute [reassoc (attr := simp)]
  DeltaFunctor.map_f_comp_map_g DeltaFunctor.map_g_comp_δ DeltaFunctor.δ_comp_map_f
attribute [reassoc] DeltaFunctor.δ_naturality

namespace DeltaFunctor

section Basic

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Applying the `n`-th functor of a `δ`-functor `T` to a short exact sequence `S` produces an
exact short complex `S.map (T.obj n)`. -/
theorem exact_map (T : DeltaFunctor C D) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (S.map (T.obj n)).Exact :=
  T.exact_map_f_map_g hS n

/-- The degree-`0` functor `T.obj 0` of any `δ`-functor `T : DeltaFunctor C D` is left exact
(preserves finite limits). -/
theorem preservesFiniteLimits_zero (T : DeltaFunctor C D) :
    PreservesFiniteLimits (T.obj 0) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (T.obj 0)).2 fun _ hS ↦
    ⟨T.exact_map hS 0, T.mono_map_f_zero hS⟩

end Basic

/-! ### 2. Morphisms and category structure -/

section Category

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- A morphism `θ : T ⟶ U` of `δ`-functors consists of natural transformations
`app n : T.obj n ⟶ U.obj n` commuting with the connecting morphisms `δ`. -/
@[ext]
structure Hom (T U : DeltaFunctor C D) where
  /-- The degree-`n` natural transformation `T.obj n ⟶ U.obj n`. -/
  app : ∀ n : ℕ, T.obj n ⟶ U.obj n
  /-- Compatibility with the connecting morphisms `δ`. -/
  comm_δ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
    T.δ hS n ≫ (app (n + 1)).app S.X₁ = (app n).app S.X₃ ≫ U.δ hS n

attribute [reassoc] Hom.comm_δ

/-- The identity morphism of a `δ`-functor. -/
@[expose, simps]
def Hom.id (T : DeltaFunctor C D) : Hom T T where
  app n := 𝟙 (T.obj n)
  comm_δ _ _ := by simp

/-- Composition of morphisms of `δ`-functors. -/
@[expose, simps]
def Hom.comp {T U V : DeltaFunctor C D} (θ : Hom T U) (η : Hom U V) : Hom T V where
  app n := θ.app n ≫ η.app n
  comm_δ hS n := by
    simp only [NatTrans.comp_app, θ.comm_δ_assoc hS n, η.comm_δ hS n, assoc]

/-- The category structure on `DeltaFunctor C D`. -/
instance instCategory : Category (DeltaFunctor C D) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by ext n; exact id_comp _
  comp_id _ := by ext n; exact comp_id _
  assoc _ _ _ := by ext n; exact assoc _ _ _

/-- Two morphisms of `δ`-functors are equal if all their degree-`n` components agree. -/
@[ext]
lemma hom_ext {T U : DeltaFunctor C D} {θ₁ θ₂ : T ⟶ U}
    (h : ∀ n : ℕ, θ₁.app n = θ₂.app n) : θ₁ = θ₂ :=
  Hom.ext (funext h)

@[simp]
lemma id_app (T : DeltaFunctor C D) (n : ℕ) : (𝟙 T : T ⟶ T).app n = 𝟙 (T.obj n) := rfl

@[simp]
lemma comp_app {T U V : DeltaFunctor C D} (θ : T ⟶ U) (η : U ⟶ V) (n : ℕ) :
    (θ ≫ η).app n = θ.app n ≫ η.app n := rfl

lemma comp_app_assoc {T U V : DeltaFunctor C D} {F : C ⥤ D} (θ : T ⟶ U) (η : U ⟶ V) (n : ℕ)
    (α : V.obj n ⟶ F) :
    (θ ≫ η).app n ≫ α = θ.app n ≫ η.app n ≫ α := by
  rw [comp_app, assoc]

/-- Construct an isomorphism `T ≅ U` of `δ`-functors from degreewise functor isomorphisms
`e n : T.obj n ≅ U.obj n` commuting with the connecting morphisms `δ`. -/
@[expose]
def isoMk {T U : DeltaFunctor C D} (e : ∀ n : ℕ, T.obj n ≅ U.obj n)
    (comm_δ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
      T.δ hS n ≫ (e (n + 1)).hom.app S.X₁ = (e n).hom.app S.X₃ ≫ U.δ hS n) : T ≅ U where
  hom :=
    { app := fun n ↦ (e n).hom
      comm_δ := comm_δ }
  inv :=
    { app := fun n ↦ (e n).inv
      comm_δ := fun {S} hS n ↦ by
        calc
          U.δ hS n ≫ (e (n + 1)).inv.app S.X₁
              = (e n).inv.app S.X₃ ≫ ((e n).hom.app S.X₃ ≫ U.δ hS n) ≫
                  (e (n + 1)).inv.app S.X₁ := by
                simp [Iso.inv_hom_id_app_assoc, assoc]
          _ = (e n).inv.app S.X₃ ≫ (T.δ hS n ≫ (e (n + 1)).hom.app S.X₁) ≫
                (e (n + 1)).inv.app S.X₁ := by
                rw [← comm_δ hS n]
          _ = (e n).inv.app S.X₃ ≫ T.δ hS n := by
                simp [assoc, Iso.hom_inv_id_app] }
  hom_inv_id := hom_ext fun n ↦ (e n).hom_inv_id
  inv_hom_id := hom_ext fun n ↦ (e n).inv_hom_id

@[simp]
lemma isoMk_hom_app {T U : DeltaFunctor C D} (e : ∀ n : ℕ, T.obj n ≅ U.obj n)
    (comm_δ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
      T.δ hS n ≫ (e (n + 1)).hom.app S.X₁ = (e n).hom.app S.X₃ ≫ U.δ hS n) (n : ℕ) :
    (isoMk e comm_δ).hom.app n = (e n).hom := rfl

@[simp]
lemma isoMk_inv_app {T U : DeltaFunctor C D} (e : ∀ n : ℕ, T.obj n ≅ U.obj n)
    (comm_δ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
      T.δ hS n ≫ (e (n + 1)).hom.app S.X₁ = (e n).hom.app S.X₃ ≫ U.δ hS n) (n : ℕ) :
    (isoMk e comm_δ).inv.app n = (e n).inv := rfl

/-- Extract the degree-`n` functor isomorphism `T.obj n ≅ U.obj n` from an isomorphism
`e : T ≅ U` of `δ`-functors. -/
@[expose, simps]
def isoApp {T U : DeltaFunctor C D} (e : T ≅ U) (n : ℕ) : T.obj n ≅ U.obj n where
  hom := e.hom.app n
  inv := e.inv.app n
  hom_inv_id := by rw [← comp_app, e.hom_inv_id, id_app]
  inv_hom_id := by rw [← comp_app, e.inv_hom_id, id_app]

/-- Every degree-`n` component of an isomorphism of `δ`-functors is an isomorphism. -/
instance isIso_app {T U : DeltaFunctor C D} (θ : T ⟶ U) [IsIso θ] (n : ℕ) :
    IsIso (θ.app n) :=
  (inferInstance : IsIso (isoApp (asIso θ) n).hom)

/-- A morphism `θ : T ⟶ U` of `δ`-functors is an isomorphism if and only if each degree-`n`
component `θ.app n` is an isomorphism in `C ⥤ D`. -/
theorem isIso_iff_forall_isIso {T U : DeltaFunctor C D} (θ : T ⟶ U) :
    IsIso θ ↔ ∀ n : ℕ, IsIso (θ.app n) := by
  refine ⟨fun _ n ↦ inferInstance, fun h ↦ ?_⟩
  let e : T ≅ U :=
    isoMk (fun n ↦ @asIso _ _ _ _ (θ.app n) (h n)) (fun hS n ↦ θ.comm_δ hS n)
  have hθ : θ = e.hom := hom_ext fun _ ↦ rfl
  rw [hθ]
  infer_instance

end Category

/-! ### 3. Universal `δ`-functors -/

section Universal

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- A `δ`-functor `T : DeltaFunctor C D` is *universal* if for every `δ`-functor
`U : DeltaFunctor C D`, every natural transformation `θ₀ : T.obj 0 ⟶ U.obj 0` extends uniquely
to a morphism `θ : T ⟶ U` of `δ`-functors with `θ.app 0 = θ₀`. -/
@[expose]
def IsUniversal (T : DeltaFunctor C D) : Prop :=
  ∀ (U : DeltaFunctor C D) (θ₀ : T.obj 0 ⟶ U.obj 0), ∃! θ : T ⟶ U, θ.app 0 = θ₀

/-- Definitional expansion of `T.IsUniversal`. -/
lemma isUniversal_def (T : DeltaFunctor C D) :
    T.IsUniversal =
      ∀ (U : DeltaFunctor C D) (θ₀ : T.obj 0 ⟶ U.obj 0), ∃! θ : T ⟶ U, θ.app 0 = θ₀ := rfl

@[grind =]
lemma isUniversal_iff (T : DeltaFunctor C D) :
    T.IsUniversal ↔
      ∀ (U : DeltaFunctor C D) (θ₀ : T.obj 0 ⟶ U.obj 0), ∃! θ : T ⟶ U, θ.app 0 = θ₀ := Iff.rfl

/-- Universality of `δ`-functors is preserved under isomorphism. -/
theorem IsUniversal.of_iso {T U : DeltaFunctor C D} (hT : T.IsUniversal) (e : T ≅ U) :
    U.IsUniversal := by
  intro V θ₀
  obtain ⟨η, hη₀, hη_uniq⟩ := hT V (e.hom.app 0 ≫ θ₀)
  refine ⟨e.inv ≫ η, ?_, fun θ hθ ↦ ?_⟩
  · dsimp only
    rw [comp_app, hη₀, ← comp_app_assoc, e.inv_hom_id, id_app, id_comp]
  · have h_eq : e.hom ≫ θ = η := hη_uniq (e.hom ≫ θ) (by dsimp only; rw [comp_app, hθ])
    calc
      θ = e.inv ≫ e.hom ≫ θ := by rw [e.inv_hom_id_assoc]
      _ = e.inv ≫ η := by rw [h_eq]

/-- Isomorphic `δ`-functors have equivalent universality properties. -/
theorem isUniversal_iff_of_iso {T U : DeltaFunctor C D} (e : T ≅ U) :
    T.IsUniversal ↔ U.IsUniversal :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Given a universal `δ`-functor `T`, another `δ`-functor `U`, and a natural transformation
`θ₀ : T.obj 0 ⟶ U.obj 0`, `extendOfUniversal hT θ₀` is the unique morphism `T ⟶ U` whose
degree-`0` component is `θ₀`. -/
@[expose]
noncomputable def extendOfUniversal {T U : DeltaFunctor C D} (hT : T.IsUniversal)
    (θ₀ : T.obj 0 ⟶ U.obj 0) : T ⟶ U :=
  (hT U θ₀).choose

@[simp]
lemma extendOfUniversal_app_zero {T U : DeltaFunctor C D} (hT : T.IsUniversal)
    (θ₀ : T.obj 0 ⟶ U.obj 0) :
    (extendOfUniversal hT θ₀).app 0 = θ₀ :=
  (hT U θ₀).choose_spec.1

/-- Two morphisms out of a universal `δ`-functor are equal if their degree-`0` components
agree. -/
theorem ext_of_isUniversal {T U : DeltaFunctor C D} (hT : T.IsUniversal) {θ₁ θ₂ : T ⟶ U}
    (h₀ : θ₁.app 0 = θ₂.app 0) : θ₁ = θ₂ :=
  (hT U (θ₂.app 0)).unique h₀ rfl

/-- Any morphism `θ : T ⟶ U` out of a universal `δ`-functor `T` with `θ.app 0 = θ₀` equals
`extendOfUniversal hT θ₀`. -/
theorem extendOfUniversal_unique {T U : DeltaFunctor C D} (hT : T.IsUniversal)
    (θ₀ : T.obj 0 ⟶ U.obj 0) {θ : T ⟶ U} (h₀ : θ.app 0 = θ₀) :
    θ = extendOfUniversal hT θ₀ :=
  ext_of_isUniversal hT (by rw [h₀, extendOfUniversal_app_zero])

@[simp]
lemma extendOfUniversal_id {T : DeltaFunctor C D} (hT : T.IsUniversal) :
    extendOfUniversal hT (𝟙 (T.obj 0)) = 𝟙 T :=
  ext_of_isUniversal hT (by simp)

/-- Postcomposition compatibility for `extendOfUniversal`. -/
lemma extendOfUniversal_comp {T U V : DeltaFunctor C D} (hT : T.IsUniversal)
    (θ₀ : T.obj 0 ⟶ U.obj 0) (η : U ⟶ V) :
    extendOfUniversal hT (θ₀ ≫ η.app 0) = extendOfUniversal hT θ₀ ≫ η :=
  ext_of_isUniversal hT (by simp)

/-- Given two universal `δ`-functors `T` and `U` and a degree-`0` isomorphism
`e₀ : T.obj 0 ≅ U.obj 0`, `isoOfUniversal hT hU e₀` is the unique isomorphism `T ≅ U` whose
degree-`0` component is `e₀`. -/
@[expose]
noncomputable def isoOfUniversal {T U : DeltaFunctor C D} (hT : T.IsUniversal)
    (hU : U.IsUniversal) (e₀ : T.obj 0 ≅ U.obj 0) : T ≅ U where
  hom := extendOfUniversal hT e₀.hom
  inv := extendOfUniversal hU e₀.inv
  hom_inv_id := ext_of_isUniversal hT (by simp)
  inv_hom_id := ext_of_isUniversal hU (by simp)

/-- The forward morphism of `isoOfUniversal hT hU e₀` is `extendOfUniversal hT e₀.hom`. -/
lemma isoOfUniversal_hom {T U : DeltaFunctor C D} (hT : T.IsUniversal) (hU : U.IsUniversal)
    (e₀ : T.obj 0 ≅ U.obj 0) :
    (isoOfUniversal hT hU e₀).hom = extendOfUniversal hT e₀.hom := rfl

/-- The inverse morphism of `isoOfUniversal hT hU e₀` is `extendOfUniversal hU e₀.inv`. -/
lemma isoOfUniversal_inv {T U : DeltaFunctor C D} (hT : T.IsUniversal) (hU : U.IsUniversal)
    (e₀ : T.obj 0 ≅ U.obj 0) :
    (isoOfUniversal hT hU e₀).inv = extendOfUniversal hU e₀.inv := rfl

@[simp]
lemma isoOfUniversal_hom_app_zero {T U : DeltaFunctor C D} (hT : T.IsUniversal)
    (hU : U.IsUniversal) (e₀ : T.obj 0 ≅ U.obj 0) :
    (isoOfUniversal hT hU e₀).hom.app 0 = e₀.hom :=
  extendOfUniversal_app_zero hT e₀.hom

@[simp]
lemma isoOfUniversal_inv_app_zero {T U : DeltaFunctor C D} (hT : T.IsUniversal)
    (hU : U.IsUniversal) (e₀ : T.obj 0 ≅ U.obj 0) :
    (isoOfUniversal hT hU e₀).inv.app 0 = e₀.inv :=
  extendOfUniversal_app_zero hU e₀.inv

/-- Uniqueness of the isomorphism between two universal `δ`-functors extending a given
degree-`0` isomorphism `e₀ : T.obj 0 ≅ U.obj 0`. -/
theorem isoOfUniversal_unique {T U : DeltaFunctor C D} (hT : T.IsUniversal)
    (hU : U.IsUniversal) (e₀ : T.obj 0 ≅ U.obj 0) (e : T ≅ U) (h₀ : e.hom.app 0 = e₀.hom) :
    e = isoOfUniversal hT hU e₀ :=
  Iso.ext (ext_of_isUniversal hT (by rw [h₀, isoOfUniversal_hom_app_zero]))

end Universal

/-! ### 4. `δ`-functor associated to an exact cochain functor -/

section Cochain

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Given an additive functor `G : C ⥤ CochainComplex D ℕ` that sends every short exact sequence
in `C` to a short exact sequence of cochain complexes in `D`, taking cohomology in each degree
`n : ℕ` together with the homology-sequence connecting morphisms yields a `δ`-functor
`DeltaFunctor C D`. -/
@[expose]
noncomputable def ofExactCochainFunctor (G : C ⥤ CochainComplex D ℕ) [G.Additive]
    (hG : ∀ {S : ShortComplex C}, S.ShortExact → (S.map G).ShortExact) :
    DeltaFunctor C D where
  obj n := G ⋙ HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  additive _ := inferInstance
  δ hS n := (hG hS).δ n (n + 1) rfl
  mono_map_f_zero {S} hS := by
    have : Mono (G.map S.f) := (hG hS).mono_f
    exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (G.map S.f) 0
      (fun i hi ↦ Nat.succ_ne_zero i hi)
  map_f_comp_map_g {S} _ n := by
    rw [← Functor.map_comp, S.zero, Functor.map_zero]
  exact_map_f_map_g hS n := (hG hS).homology_exact₂ n
  map_g_comp_δ hS n := (hG hS).comp_δ n (n + 1) rfl
  exact_map_g_δ hS n := (hG hS).homology_exact₃ n (n + 1) rfl
  δ_comp_map_f hS n := (hG hS).δ_comp n (n + 1) rfl
  exact_δ_map_f hS n := (hG hS).homology_exact₁ n (n + 1) rfl
  δ_naturality φ hS₁ hS₂ n := by
    exact HomologicalComplex.HomologySequence.δ_naturality
      (G.mapShortComplex.map φ) (hG hS₁) (hG hS₂) n (n + 1) rfl

@[simp]
lemma ofExactCochainFunctor_obj (G : C ⥤ CochainComplex D ℕ) [G.Additive]
    (hG : ∀ {S : ShortComplex C}, S.ShortExact → (S.map G).ShortExact) (n : ℕ) :
    (ofExactCochainFunctor G hG).obj n =
      G ⋙ HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n := rfl

@[simp]
lemma ofExactCochainFunctor_δ (G : C ⥤ CochainComplex D ℕ) [G.Additive]
    (hG : ∀ {S : ShortComplex C}, S.ShortExact → (S.map G).ShortExact)
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (ofExactCochainFunctor G hG).δ hS n = (hG hS).δ n (n + 1) rfl := rfl

end Cochain

/-! ### 5. Exact functors concentrated in degree `0` and a concrete witness -/

section ExactFunctor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- An additive exact functor `F : C ⥤ D` (i.e., `[F.Additive] [F.PreservesHomology]`) defines a
`δ`-functor concentrated in degree `0`, with `obj 0 = F`, `obj (n + 1) = 0`, and `δ = 0`. -/
@[expose]
noncomputable def ofExactFunctor (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    DeltaFunctor C D where
  obj
    | 0 => F
    | _ + 1 => 0
  additive
    | 0 => inferInstance
    | _ + 1 => inferInstance
  δ _ _ := 0
  mono_map_f_zero {S} hS := by
    exact ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).1
      (Functor.preservesFiniteLimits_of_preservesHomology F) S hS).2
  map_f_comp_map_g {S} _
    | 0 => by rw [← F.map_comp, S.zero, F.map_zero]
    | _ + 1 => by simp
  exact_map_f_map_g {S} hS
    | 0 => by
      exact ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).1
        (Functor.preservesFiniteLimits_of_preservesHomology F) S hS).1
    | _ + 1 => ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero (C ⥤ D)).obj _)
  map_g_comp_δ _ _ := comp_zero
  exact_map_g_δ {S} hS
    | 0 => by
      have := ((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).1
        (Functor.preservesFiniteColimits_of_preservesHomology F) S hS).2
      exact (ShortComplex.exact_iff_epi _ rfl).2 this
    | _ + 1 => ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero (C ⥤ D)).obj _)
  δ_comp_map_f _ _ := zero_comp
  exact_δ_map_f _ _ := ShortComplex.exact_of_isZero_X₂ _ ((isZero_zero (C ⥤ D)).obj _)
  δ_naturality _ _ _ _ := by simp

@[simp]
lemma ofExactFunctor_obj_zero (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    (ofExactFunctor F).obj 0 = F := rfl

@[simp]
lemma ofExactFunctor_obj_succ (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (n : ℕ) :
    (ofExactFunctor F).obj (n + 1) = 0 := rfl

@[simp]
lemma ofExactFunctor_δ (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (ofExactFunctor F).δ hS n = 0 := rfl

/-- Any additive exact functor `F : C ⥤ D`, viewed as a `δ`-functor concentrated in degree `0`,
is a universal `δ`-functor. -/
theorem isUniversal_ofExactFunctor (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    (ofExactFunctor F).IsUniversal := by
  intro U θ₀
  refine ⟨{ app := fun | 0 => θ₀ | _ + 1 => 0, comm_δ := fun {S} hS n ↦ ?_ }, rfl, fun η hη ↦ ?_⟩
  · cases n with
    | zero =>
      have : Epi (((ofExactFunctor F).obj 0).map S.g) :=
        ((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).1
          (Functor.preservesFiniteColimits_of_preservesHomology F) S hS).2
      dsimp only
      rw [ofExactFunctor_δ, zero_comp, ← cancel_epi (((ofExactFunctor F).obj 0).map S.g),
        comp_zero, θ₀.naturality_assoc S.g, U.map_g_comp_δ hS 0, comp_zero]
    | succ k =>
      dsimp only
      rw [ofExactFunctor_δ, zero_comp, NatTrans.app_zero, zero_comp]
  · ext n X
    cases n with
    | zero =>
      exact NatTrans.congr_app hη X
    | succ k =>
      exact ((isZero_zero (C ⥤ D)).obj X).eq_of_src _ _

end ExactFunctor

section ConcreteWitness

/-- The identity `δ`-functor on `ModuleCat.{0} ℤ`, concentrated in degree `0`. -/
@[expose]
noncomputable def idModuleCatInt : DeltaFunctor (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) :=
  ofExactFunctor (𝟭 (ModuleCat.{0} ℤ))

/-- Definitional expansion of `idModuleCatInt`. -/
lemma idModuleCatInt_def :
    idModuleCatInt = ofExactFunctor (𝟭 (ModuleCat.{0} ℤ)) := rfl

@[simp]
lemma idModuleCatInt_obj_zero :
    idModuleCatInt.obj 0 = 𝟭 (ModuleCat.{0} ℤ) := rfl

@[simp]
lemma idModuleCatInt_obj_succ (n : ℕ) :
    idModuleCatInt.obj (n + 1) = 0 := rfl

@[simp]
lemma idModuleCatInt_δ {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.ShortExact) (n : ℕ) :
    idModuleCatInt.δ hS n = 0 := rfl

/-- The identity `δ`-functor on `ModuleCat.{0} ℤ` is a concrete universal `δ`-functor. -/
theorem isUniversal_idModuleCatInt : idModuleCatInt.IsUniversal :=
  isUniversal_ofExactFunctor (𝟭 (ModuleCat.{0} ℤ))

end ConcreteWitness

end DeltaFunctor

end PaperLib.CategoryTheory
