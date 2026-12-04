module

public import PaperLib.CategoryTheory.AInfinity.Unital
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Unital
public import TauCeti.CategoryTheory.AInfinity.Functor.QuasiEquivalence
public import TauCeti.CategoryTheory.AInfinity.StrictFunctor.SingleObj

import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Heisenberg

/-!
# Full Single-Object Equivalence for General `A∞` Morphisms and `A∞` Functors

This module establishes the full equivalence between general `A∞` morphisms of uncurved `A∞`
algebras and `A∞` functors between their single-object `A∞` categories, together with compatibility
for identities, compositions, strict morphisms, cohomological units, quasi-fully faithful functors,
quasi-equivalences, strictly unital and cohomologically unital morphisms, and non-strict functor
witnesses.

## Main declarations

- `TauCeti.AInfinitySingleObj.inducedTotalHomEquiv`,
  `TauCeti.AInfinitySingleObj.toInducedStrictHom`,
  `TauCeti.AInfinitySingleObj.fromInducedStrictHom`: degree-preserving linear equivalence and
  mutually inverse strict `A∞` algebra isomorphisms between `ℬ` and the total `A∞` algebra of
  `(aInfinityCategory ℬ).induced σ` along any object map `σ`.
- `TauCeti.AInfinityHom.toFunctor`, `TauCeti.AInfinityFunctor.toAInfinityHomSingleObj`,
  `TauCeti.AInfinityHom.functorEquiv`, `TauCeti.AInfinityFunctor.ext_singleObj`: canonical
  bijection `AInfinityHom 𝒜 ℬ ≃ AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)` and
  componentwise extensionality on single-object categories.
- `TauCeti.AInfinityHom.toFunctor_id`, `TauCeti.AInfinityHom.toFunctor_comp`,
  `TauCeti.AInfinityStrictHom.toStrictFunctor_toAInfinityFunctor`: compatibility with identities,
  compositions, and strict functors.
- `TauCeti.AInfinitySingleObj.cohomologicalUnits`,
  `TauCeti.AInfinitySingleObj.algebraCohomologicalUnit`,
  `TauCeti.AInfinitySingleObj.cohomologicallyUnital_aInfinityCategory_iff`: identification of
  cohomological units on `𝒜` and `aInfinityCategory 𝒜`.
- `TauCeti.AInfinityHom.isQuasiFullyFaithful_toFunctor_iff`,
  `TauCeti.AInfinityHom.isQuasiEquivalence_toFunctor_iff`,
  `TauCeti.AInfinityHom.isStrictlyUnital_toFunctor_iff`,
  `TauCeti.AInfinityHom.isUnital_toFunctor_iff`: equivalence of quasi-isomorphisms with quasi-fully
  faithful functors (and quasi-equivalences when cohomologically unital) and of strict/cohomological
  unitality.
- `TauCeti.AInfinitySingleObj.exists_functor_not_strict_nontrivial`: non-vacuity witness exhibiting
  a non-strict `A∞` functor between single-object `A∞` categories over any nontrivial commutative
  ring.
-/

public section

namespace TauCeti

universe uR uA uB uC

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver AInfinitySingleObj

/-! ### Part 1: Induced Single-Object Total Algebra Equivalence -/

namespace AInfinitySingleObj

section InducedEquiv

variable {R : Type uR} [CommRing R]
  {A : Type uA} {B : Type uB}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {𝒜 : AInfinityAlgebra R A} (ℬ : AInfinityAlgebra R B)

/-- Canonical strict `A∞` morphism from `𝒜` to the total `A∞` algebra of its single-object
category `aInfinityCategory 𝒜`. -/
noncomputable def toTotalStrictHom (𝒜 : AInfinityAlgebra R A) :
    AInfinityStrictHom 𝒜 (aInfinityCategory 𝒜).toAInfinityAlgebra where
  toLinearMap := (totalHomEquiv 𝒜).toLinearMap
  map_mem' {p a} ha := by
    rw [(aInfinityCategory 𝒜).grading_eq, LinearEquiv.coe_coe, totalHomEquiv_apply,
      homInclusion_mem_totalGrading_piece_iff]
    exact ha
  map_m' n := MultilinearMap.ext fun x ↦ by
    rw [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      toAInfinityAlgebra_aInfinityCategory, AInfinityAlgebra.map_m_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- The underlying linear map of `toTotalStrictHom 𝒜` is `totalHomEquiv 𝒜`. -/
@[simp]
theorem toTotalStrictHom_toLinearMap (𝒜 : AInfinityAlgebra R A) :
    (toTotalStrictHom 𝒜).toLinearMap = (totalHomEquiv 𝒜).toLinearMap := by
  rfl

/-- Applying `toTotalStrictHom 𝒜` embeds `a : A` into the unique Hom summand of
`aInfinityCategory 𝒜`. -/
@[simp]
theorem toTotalStrictHom_apply (𝒜 : AInfinityAlgebra R A) (a : A) :
    toTotalStrictHom 𝒜 a = homInclusion (R := R) (star 𝒜) (star 𝒜) a :=
  totalHomEquiv_apply 𝒜 a

/-- Canonical inverse strict `A∞` morphism from the total `A∞` algebra of `aInfinityCategory 𝒜`
back to `𝒜`. -/
noncomputable def fromTotalStrictHom (𝒜 : AInfinityAlgebra R A) :
    AInfinityStrictHom (aInfinityCategory 𝒜).toAInfinityAlgebra 𝒜 where
  toLinearMap := (totalHomEquiv 𝒜).symm.toLinearMap
  map_mem' {p x} hx := by
    rw [(aInfinityCategory 𝒜).grading_eq] at hx
    rw [LinearEquiv.coe_coe, totalHomEquiv_symm_apply]
    exact homProjection_mem_piece hx (star 𝒜) (star 𝒜)
  map_m' n := MultilinearMap.ext fun x ↦ by
    rw [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      toAInfinityAlgebra_aInfinityCategory, AInfinityAlgebra.map_m_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- The underlying linear map of `fromTotalStrictHom 𝒜` is `(totalHomEquiv 𝒜).symm`. -/
@[simp]
theorem fromTotalStrictHom_toLinearMap (𝒜 : AInfinityAlgebra R A) :
    (fromTotalStrictHom 𝒜).toLinearMap = (totalHomEquiv 𝒜).symm.toLinearMap := by
  rfl

/-- Applying `fromTotalStrictHom 𝒜` projects onto the unique Hom summand of
`aInfinityCategory 𝒜`. -/
@[simp]
theorem fromTotalStrictHom_apply (𝒜 : AInfinityAlgebra R A)
    (x : TotalHom R (AInfinitySingleObj 𝒜)) :
    fromTotalStrictHom 𝒜 x = homProjection (R := R) (star 𝒜) (star 𝒜) x :=
  totalHomEquiv_symm_apply 𝒜 x

/-- Left-inverse cancellation for `fromTotalStrictHom 𝒜` and `toTotalStrictHom 𝒜`. -/
@[simp]
theorem fromTotalStrictHom_comp_toTotalStrictHom (𝒜 : AInfinityAlgebra R A) :
    (fromTotalStrictHom 𝒜).comp (toTotalStrictHom 𝒜) = AInfinityStrictHom.id 𝒜 := by
  ext a
  simp

/-- Right-inverse cancellation for `toTotalStrictHom 𝒜` and `fromTotalStrictHom 𝒜`. -/
@[simp]
theorem toTotalStrictHom_comp_fromTotalStrictHom (𝒜 : AInfinityAlgebra R A) :
    (toTotalStrictHom 𝒜).comp (fromTotalStrictHom 𝒜) =
      AInfinityStrictHom.id (aInfinityCategory 𝒜).toAInfinityAlgebra := by
  refine AInfinityStrictHom.ext fun x ↦ ?_
  rw [AInfinityStrictHom.comp_apply, AInfinityStrictHom.id_apply,
    fromTotalStrictHom_apply, ← totalHomEquiv_symm_apply, toTotalStrictHom_apply,
    ← totalHomEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Along any object map `σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ`, the induced quiver has
a unique object `⟨star 𝒜⟩`. -/
instance instUniqueInducedQuiver (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    Unique (InducedQuiver (AInfinitySingleObj ℬ) σ) where
  default := ⟨star 𝒜⟩
  uniq X := InducedQuiver.ext (Subsingleton.elim X.obj (star 𝒜))

/-- Degree-preserving `R`-linear equivalence between `B` and the total morphism module of the
category `(aInfinityCategory ℬ).induced σ` induced along any object map
`σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ`. -/
noncomputable def inducedTotalHomEquiv (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    B ≃ₗ[R] TotalHom R (InducedQuiver (AInfinitySingleObj ℬ) σ) :=
  let huniq : ∀ p : InducedQuiver (AInfinitySingleObj ℬ) σ ×
      InducedQuiver (AInfinitySingleObj ℬ) σ,
      p ≠ (⟨star 𝒜⟩, ⟨star 𝒜⟩) → Subsingleton (homModule (R := R) p.1 p.2) :=
    fun p hp ↦ absurd (Subsingleton.elim p (⟨star 𝒜⟩, ⟨star 𝒜⟩)) hp
  by
    classical
    exact (DirectSum.componentLinearEquiv (R := R)
      (fun p : InducedQuiver (AInfinitySingleObj ℬ) σ × InducedQuiver (AInfinitySingleObj ℬ) σ ↦
        homModule (R := R) p.1 p.2) (⟨star 𝒜⟩, ⟨star 𝒜⟩) huniq).symm

/-- Applying `inducedTotalHomEquiv ℬ σ` includes `b : B` into the unique Hom summand of the
induced quiver. -/
@[simp]
theorem inducedTotalHomEquiv_apply (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) (b : B) :
    inducedTotalHomEquiv ℬ σ b =
      homInclusion (R := R) (C := InducedQuiver (AInfinitySingleObj ℬ) σ) ⟨star 𝒜⟩ ⟨star 𝒜⟩ b := by
  classical
  rw [inducedTotalHomEquiv, homInclusion_eq_lof]
  exact DirectSum.componentLinearEquiv_symm_apply
    (fun p : InducedQuiver (AInfinitySingleObj ℬ) σ × InducedQuiver (AInfinitySingleObj ℬ) σ ↦
      homModule (R := R) p.1 p.2) _ _ b

/-- Applying `(inducedTotalHomEquiv ℬ σ).symm` projects onto the unique Hom summand of the induced
quiver. -/
@[simp]
theorem inducedTotalHomEquiv_symm_apply (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ)
    (x : TotalHom R (InducedQuiver (AInfinitySingleObj ℬ) σ)) :
    (inducedTotalHomEquiv ℬ σ).symm x =
      homProjection (R := R) (C := InducedQuiver (AInfinitySingleObj ℬ) σ) ⟨star 𝒜⟩ ⟨star 𝒜⟩ x := by
  rw [LinearEquiv.symm_apply_eq, inducedTotalHomEquiv_apply]
  refine totalHom_ext fun X Y ↦ ?_
  obtain rfl := Subsingleton.elim X ⟨star 𝒜⟩
  obtain rfl := Subsingleton.elim Y ⟨star 𝒜⟩
  rw [homProjection_homInclusion]

/-- `inducedTotalHomEquiv` identifies the grading of `ℬ` with the total grading of the induced
quiver. -/
theorem map_grading_inducedTotalHomEquiv (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    ℬ.grading.map (inducedTotalHomEquiv ℬ σ) =
      totalGrading R (InducedQuiver (AInfinitySingleObj ℬ) σ) := by
  refine InternalGrading.ext fun p ↦ Submodule.ext fun x ↦ ?_
  rw [InternalGrading.mem_map_piece_iff, mem_totalGrading_piece_iff,
    inducedTotalHomEquiv_symm_apply]
  refine ⟨fun h X Y ↦ ?_, fun h ↦ h ⟨star 𝒜⟩ ⟨star 𝒜⟩⟩
  obtain rfl := Subsingleton.elim X ⟨star 𝒜⟩
  obtain rfl := Subsingleton.elim Y ⟨star 𝒜⟩
  exact h

/-- Canonical strict `A∞` algebra isomorphism from `ℬ` onto the total `A∞` algebra of
`((aInfinityCategory ℬ).induced σ)` for any `σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ`. -/
noncomputable def toInducedStrictHom (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    AInfinityStrictHom ℬ ((aInfinityCategory ℬ).induced σ).toAInfinityAlgebra where
  toLinearMap := (inducedTotalHomEquiv ℬ σ).toLinearMap
  map_mem' {p b} hb := by
    rw [((aInfinityCategory ℬ).induced σ).grading_eq, LinearEquiv.coe_coe,
      inducedTotalHomEquiv_apply, homInclusion_mem_totalGrading_piece_iff]
    exact hb
  map_m' n := MultilinearMap.ext fun x ↦ by
    have hinc := Function.injective_of_subsingleton σ
    apply totalHomMap_injective hinc
    rw [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      (aInfinityCategory ℬ).totalHomMap_induced_m hinc]
    simp only [LinearEquiv.coe_coe, inducedTotalHomEquiv_apply, totalHomMap_homInclusion]
    have hstar : σ (star 𝒜) = star ℬ := Subsingleton.elim _ _
    rw [hstar, toAInfinityAlgebra_aInfinityCategory, AInfinityAlgebra.map_m_apply]
    simp only [totalHomEquiv_apply, totalHomEquiv_symm_apply, homProjection_homInclusion]

/-- The underlying linear map of `toInducedStrictHom ℬ σ` is `inducedTotalHomEquiv ℬ σ`. -/
@[simp]
theorem toInducedStrictHom_toLinearMap (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    (toInducedStrictHom ℬ σ).toLinearMap = (inducedTotalHomEquiv ℬ σ).toLinearMap := by
  rfl

/-- Applying `toInducedStrictHom ℬ σ` includes `b : B` into the unique Hom summand of the induced
quiver. -/
@[simp]
theorem toInducedStrictHom_apply (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) (b : B) :
    toInducedStrictHom ℬ σ b =
      homInclusion (R := R) (C := InducedQuiver (AInfinitySingleObj ℬ) σ) ⟨star 𝒜⟩ ⟨star 𝒜⟩ b :=
  inducedTotalHomEquiv_apply ℬ σ b

/-- Canonical inverse strict `A∞` algebra isomorphism from the total `A∞` algebra of
`((aInfinityCategory ℬ).induced σ)` onto `ℬ`. -/
noncomputable def fromInducedStrictHom (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    AInfinityStrictHom ((aInfinityCategory ℬ).induced σ).toAInfinityAlgebra ℬ where
  toLinearMap := (inducedTotalHomEquiv ℬ σ).symm.toLinearMap
  map_mem' {p x} hx := by
    rw [((aInfinityCategory ℬ).induced σ).grading_eq] at hx
    rw [LinearEquiv.coe_coe, inducedTotalHomEquiv_symm_apply]
    exact homProjection_mem_piece hx ⟨star 𝒜⟩ ⟨star 𝒜⟩
  map_m' n := MultilinearMap.ext fun x ↦ by
    apply (inducedTotalHomEquiv ℬ σ).injective
    rw [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    have h := (toInducedStrictHom ℬ σ).map_m n fun i ↦ (inducedTotalHomEquiv ℬ σ).symm (x i)
    have h1 : ∀ b, toInducedStrictHom ℬ σ b = inducedTotalHomEquiv ℬ σ b := fun _ ↦ rfl
    simp only [h1, LinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- The underlying linear map of `fromInducedStrictHom ℬ σ` is
`(inducedTotalHomEquiv ℬ σ).symm`. -/
@[simp]
theorem fromInducedStrictHom_toLinearMap (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    (fromInducedStrictHom ℬ σ).toLinearMap = (inducedTotalHomEquiv ℬ σ).symm.toLinearMap := by
  rfl

/-- Applying `fromInducedStrictHom ℬ σ` projects onto the unique Hom summand of the induced
quiver. -/
@[simp]
theorem fromInducedStrictHom_apply (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ)
    (x : TotalHom R (InducedQuiver (AInfinitySingleObj ℬ) σ)) :
    fromInducedStrictHom ℬ σ x =
      homProjection (R := R) (C := InducedQuiver (AInfinitySingleObj ℬ) σ) ⟨star 𝒜⟩ ⟨star 𝒜⟩ x :=
  inducedTotalHomEquiv_symm_apply ℬ σ x

/-- Left-inverse cancellation for `fromInducedStrictHom ℬ σ` and `toInducedStrictHom ℬ σ`. -/
@[simp]
theorem fromInducedStrictHom_comp_toInducedStrictHom
    (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    (fromInducedStrictHom ℬ σ).comp (toInducedStrictHom ℬ σ) = AInfinityStrictHom.id ℬ := by
  ext b
  simp

/-- Right-inverse cancellation for `toInducedStrictHom ℬ σ` and `fromInducedStrictHom ℬ σ`. -/
@[simp]
theorem toInducedStrictHom_comp_fromInducedStrictHom
    (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    (toInducedStrictHom ℬ σ).comp (fromInducedStrictHom ℬ σ) =
      AInfinityStrictHom.id ((aInfinityCategory ℬ).induced σ).toAInfinityAlgebra := by
  refine AInfinityStrictHom.ext fun x ↦ ?_
  rw [AInfinityStrictHom.comp_apply, AInfinityStrictHom.id_apply,
    fromInducedStrictHom_apply, ← inducedTotalHomEquiv_symm_apply, toInducedStrictHom_apply,
    ← inducedTotalHomEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `toInducedStrictHom` is bijective, hence a strict `A∞` algebra isomorphism. -/
theorem toInducedStrictHom_bijective (σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ) :
    Function.Bijective (toInducedStrictHom ℬ σ) :=
  (inducedTotalHomEquiv ℬ σ).bijective

end InducedEquiv

end AInfinitySingleObj

/-! ### Part 2: Full Bijection between `A∞` Morphisms and Single-Object `A∞` Functors -/

section FunctorEquiv

variable {R : Type uR} [CommRing R]
  {A : Type uA} {B : Type uB} {C : Type uC}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B} {𝒞 : AInfinityAlgebra R C}

private theorem isPathCompatible_singleObj {σ : AInfinitySingleObj 𝒜 → AInfinitySingleObj ℬ}
    {n : ℕ}
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R (AInfinitySingleObj 𝒜))
      (TotalHom R (InducedQuiver (AInfinitySingleObj ℬ) σ))) :
    IsPathCompatible (InducedQuiver.mk (F := σ)) g where
  mem_range_homInclusion X x := by
    have h0 : (⟨X 0⟩ : InducedQuiver (AInfinitySingleObj ℬ) σ) = ⟨star 𝒜⟩ :=
      Subsingleton.elim _ _
    have hn : (⟨X (Fin.last n)⟩ : InducedQuiver (AInfinitySingleObj ℬ) σ) = ⟨star 𝒜⟩ :=
      Subsingleton.elim _ _
    rw [h0, hn]
    exact ⟨(inducedTotalHomEquiv ℬ σ).symm (g fun i ↦ homInclusion _ _ (x i)),
      (inducedTotalHomEquiv_apply ℬ σ _).symm.trans
        ((inducedTotalHomEquiv ℬ σ).apply_symm_apply _)⟩
  eq_zero_of_ne s t _ i j _ hne := absurd (Subsingleton.elim (t j) (s i)) hne

namespace AInfinityHom

/-- Canonical `A∞` functor `aInfinityCategory 𝒜 ⟶ aInfinityCategory ℬ` associated to a general
`A∞` algebra morphism `f : AInfinityHom 𝒜 ℬ`. -/
@[expose]
noncomputable def toFunctor (f : AInfinityHom 𝒜 ℬ) :
    AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ) where
  obj := fun _ ↦ star ℬ
  toAInfinityHom :=
    (toInducedStrictHom ℬ (fun _ : AInfinitySingleObj 𝒜 ↦ star ℬ)).toAInfinityHom.comp
      (f.comp (fromTotalStrictHom 𝒜).toAInfinityHom)
  isPathCompatible_component_of_pos _ _ := by exact isPathCompatible_singleObj _

/-- `f.toFunctor` sends every object of `aInfinityCategory 𝒜` to `star ℬ`. -/
@[simp]
theorem toFunctor_obj (f : AInfinityHom 𝒜 ℬ) (X : AInfinitySingleObj 𝒜) :
    f.toFunctor.obj X = star ℬ :=
  rfl

/-- Evaluating a path component of `f.toFunctor` along any composable string recovers `f.component`
on the underlying algebra elements. -/
@[simp]
theorem toFunctor_component (f : AInfinityHom 𝒜 ℬ) {n : ℕ}
    (X : Fin (n + 1) → AInfinitySingleObj 𝒜) (x : Fin n → A) :
    f.toFunctor.component X x = f.component n x := by
  rw [AInfinityFunctor.component_apply]
  obtain rfl : X = fun _ ↦ star 𝒜 := funext fun _ ↦ Subsingleton.elim _ _
  change homProjection (R := R)
      (C := InducedQuiver (AInfinitySingleObj ℬ) (fun _ : AInfinitySingleObj 𝒜 ↦ star ℬ))
      ⟨star 𝒜⟩ ⟨star 𝒜⟩
      (((toInducedStrictHom ℬ (fun _ : AInfinitySingleObj 𝒜 ↦ star ℬ)).toAInfinityHom.comp
        (f.comp (fromTotalStrictHom 𝒜).toAInfinityHom)).component n
          fun i ↦ homInclusion (star 𝒜) (star 𝒜) (x i)) = f.component n x
  rw [component_comp_of_isStrict_outer (isStrict_toAInfinityHom _),
    LinearMap.compMultilinearMap_apply,
    component_comp_of_isStrict_inner (isStrict_toAInfinityHom _),
    MultilinearMap.compLinearMap_apply, AInfinityStrictHom.linearPart_toAInfinityHom,
    AInfinityStrictHom.linearPart_toAInfinityHom]
  simp only [AInfinityStrictHom.coe_toLinearMap, fromTotalStrictHom_apply,
    homProjection_homInclusion, toInducedStrictHom_apply]

/-- Evaluating a total component of `f.toFunctor` recovers `f.component` conjugated by the total
morphism equivalences. -/
theorem toFunctor_toAInfinityHom_component (f : AInfinityHom 𝒜 ℬ) (n : ℕ)
    (x : Fin n → TotalHom R (AInfinitySingleObj 𝒜)) :
    f.toFunctor.toAInfinityHom.component n x =
      inducedTotalHomEquiv ℬ (fun _ : AInfinitySingleObj 𝒜 ↦ star ℬ)
        (f.component n fun i ↦ (totalHomEquiv 𝒜).symm (x i)) := by
  change (((toInducedStrictHom ℬ (fun _ : AInfinitySingleObj 𝒜 ↦ star ℬ)).toAInfinityHom.comp
    (f.comp (fromTotalStrictHom 𝒜).toAInfinityHom)).component n) x = _
  rw [component_comp_of_isStrict_outer (isStrict_toAInfinityHom _),
    LinearMap.compMultilinearMap_apply,
    component_comp_of_isStrict_inner (isStrict_toAInfinityHom _),
    MultilinearMap.compLinearMap_apply, AInfinityStrictHom.linearPart_toAInfinityHom,
    AInfinityStrictHom.linearPart_toAInfinityHom]
  rfl

/-- The unary Hom map of `f.toFunctor` is `f.linearPart`. -/
@[simp]
theorem toFunctor_map (f : AInfinityHom 𝒜 ℬ) (X Y : AInfinitySingleObj 𝒜) :
    f.toFunctor.map X Y = f.linearPart := by
  ext a
  obtain rfl := Subsingleton.elim X (star 𝒜)
  obtain rfl := Subsingleton.elim Y (star 𝒜)
  rw [← f.toFunctor.component_one_apply (star 𝒜) (star 𝒜) a, toFunctor_component,
    component_one, MultilinearMap.ofSubsingleton_apply_apply]
  rfl

end AInfinityHom

namespace AInfinityFunctor

/-- Two `A∞` functors between single-object `A∞` categories are equal whenever all their
positive-arity path components on `(star 𝒜, …, star 𝒜)` agree. -/
@[ext]
theorem ext_singleObj {ℱ 𝒢 : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)}
    (h : ∀ n : ℕ, 0 < n → ℱ.component (fun _ : Fin (n + 1) ↦ star 𝒜) =
      𝒢.component (fun _ : Fin (n + 1) ↦ star 𝒜)) :
    ℱ = 𝒢 := by
  refine ext_component (funext fun _ ↦ Subsingleton.elim _ _) fun n hn X ↦ ?_
  obtain rfl : X = fun _ ↦ star 𝒜 := funext fun _ ↦ Subsingleton.elim _ _
  exact heq_of_eq (h n hn)

/-- Extract the underlying `A∞` algebra morphism `𝒜 ⟶ ℬ` from an `A∞` functor between their
single-object `A∞` categories. -/
noncomputable def toAInfinityHomSingleObj
    (ℱ : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)) :
    AInfinityHom 𝒜 ℬ :=
  (fromInducedStrictHom ℬ ℱ.obj).toAInfinityHom.comp
    (ℱ.toAInfinityHom.comp (toTotalStrictHom 𝒜).toAInfinityHom)

/-- Evaluating a component of `ℱ.toAInfinityHomSingleObj` recovers the corresponding path component
of `ℱ`. -/
@[simp]
theorem toAInfinityHomSingleObj_component
    (ℱ : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)) (n : ℕ) (x : Fin n → A) :
    ℱ.toAInfinityHomSingleObj.component n x =
      ℱ.component (fun _ : Fin (n + 1) ↦ star 𝒜) x := by
  rw [toAInfinityHomSingleObj,
    AInfinityHom.component_comp_of_isStrict_outer (AInfinityHom.isStrict_toAInfinityHom _),
    LinearMap.compMultilinearMap_apply,
    AInfinityHom.component_comp_of_isStrict_inner (AInfinityHom.isStrict_toAInfinityHom _),
    MultilinearMap.compLinearMap_apply, AInfinityStrictHom.linearPart_toAInfinityHom,
    AInfinityStrictHom.linearPart_toAInfinityHom, AInfinityFunctor.component_apply]
  simp only [AInfinityStrictHom.coe_toLinearMap, fromInducedStrictHom_apply,
    toTotalStrictHom_apply]

/-- The linear part of `ℱ.toAInfinityHomSingleObj` is `ℱ.map (star 𝒜) (star 𝒜)`. -/
@[simp]
theorem toAInfinityHomSingleObj_linearPart
    (ℱ : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)) :
    ℱ.toAInfinityHomSingleObj.linearPart = ℱ.map (star 𝒜) (star 𝒜) := by
  ext a
  rw [toAInfinityHomSingleObj, AInfinityHom.linearPart_comp, AInfinityHom.linearPart_comp]
  simp only [LinearMap.comp_apply, AInfinityStrictHom.linearPart_toAInfinityHom,
    AInfinityStrictHom.coe_toLinearMap, toTotalStrictHom_apply, fromInducedStrictHom_apply]
  exact (ℱ.map_apply (star 𝒜) (star 𝒜) a).symm

/-- Converting a single-object `A∞` functor to an `A∞` algebra morphism and back recovers the
original functor. -/
@[simp]
theorem toFunctor_toAInfinityHomSingleObj
    (ℱ : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)) :
    ℱ.toAInfinityHomSingleObj.toFunctor = ℱ := by
  refine ext_singleObj fun n _ ↦ MultilinearMap.ext fun x ↦ ?_
  rw [AInfinityHom.toFunctor_component, toAInfinityHomSingleObj_component]

end AInfinityFunctor

namespace AInfinityHom

/-- Converting an `A∞` algebra morphism to a single-object `A∞` functor and back recovers the
original morphism. -/
@[simp]
theorem toAInfinityHomSingleObj_toFunctor (f : AInfinityHom 𝒜 ℬ) :
    f.toFunctor.toAInfinityHomSingleObj = f := by
  refine ext_component fun n ↦ MultilinearMap.ext fun x ↦ ?_
  rw [AInfinityFunctor.toAInfinityHomSingleObj_component, toFunctor_component]

/-- Canonical bijection between general `A∞` algebra morphisms `𝒜 ⟶ ℬ` and `A∞` functors between
their single-object `A∞` categories `aInfinityCategory 𝒜 ⟶ aInfinityCategory ℬ`. -/
noncomputable def functorEquiv :
    AInfinityHom 𝒜 ℬ ≃ AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ) where
  toFun := toFunctor
  invFun := AInfinityFunctor.toAInfinityHomSingleObj
  left_inv := toAInfinityHomSingleObj_toFunctor
  right_inv := AInfinityFunctor.toFunctor_toAInfinityHomSingleObj

/-- Evaluating `functorEquiv` sends an `A∞` morphism `f` to `f.toFunctor`. -/
@[simp]
theorem functorEquiv_apply (f : AInfinityHom 𝒜 ℬ) :
    functorEquiv f = f.toFunctor := by
  rfl

/-- Evaluating `functorEquiv.symm` sends a single-object `A∞` functor `ℱ` to
`ℱ.toAInfinityHomSingleObj`. -/
@[simp]
theorem functorEquiv_symm_apply
    (ℱ : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)) :
    functorEquiv.symm ℱ = ℱ.toAInfinityHomSingleObj := by
  rfl

end AInfinityHom

end FunctorEquiv

/-! ### Part 3: Functoriality, Strictness, Units, Quasi-Equivalences, and Non-Strict Witness -/

section Compatibility

variable {R : Type uR} [CommRing R]
  {A : Type uA} {B : Type uB} {C : Type uC}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B} {𝒞 : AInfinityAlgebra R C}

namespace AInfinityStrictHom

/-- `AInfinityHom.toFunctor` extends the strict single-object equivalence
`AInfinityStrictHom.toStrictFunctor`. -/
@[simp]
theorem toStrictFunctor_toAInfinityFunctor (f : AInfinityStrictHom 𝒜 ℬ) :
    f.toStrictFunctor.toAInfinityFunctor = f.toAInfinityHom.toFunctor := by
  refine AInfinityFunctor.ext rfl (heq_of_eq ?_)
  change f.toStrictFunctor.totalHom.toAInfinityHom =
    (toInducedStrictHom ℬ _).toAInfinityHom.comp
      (f.toAInfinityHom.comp (fromTotalStrictHom 𝒜).toAInfinityHom)
  rw [← toAInfinityHom_comp, ← toAInfinityHom_comp]
  refine congrArg toAInfinityHom (ext fun x ↦ ?_)
  induction x using totalHom_induction with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | homInclusion X Y a =>
    obtain rfl := Subsingleton.elim X (star 𝒜)
    obtain rfl := Subsingleton.elim Y (star 𝒜)
    simp [AInfinityStrictFunctor.totalHom_homInclusion]

end AInfinityStrictHom

namespace AInfinityHom

/-- `toFunctor` sends the identity `A∞` algebra morphism to the identity `A∞` functor. -/
@[simp]
theorem toFunctor_id (𝒜 : AInfinityAlgebra R A) :
    (AInfinityHom.id 𝒜).toFunctor = AInfinityFunctor.id (aInfinityCategory 𝒜) := by
  rw [← AInfinityStrictHom.toAInfinityHom_id,
    ← AInfinityStrictHom.toStrictFunctor_toAInfinityFunctor,
    AInfinityStrictHom.toStrictFunctor_id]
  rfl

/-- `toFunctor` commutes with composition of general `A∞` morphisms. -/
@[simp]
theorem toFunctor_comp (g : AInfinityHom ℬ 𝒞) (f : AInfinityHom 𝒜 ℬ) :
    (g.comp f).toFunctor = g.toFunctor.comp f.toFunctor := by
  have hind : g.toFunctor.inducedHom f.toFunctor.obj =
      (toInducedStrictHom 𝒞 (g.toFunctor.obj ∘ f.toFunctor.obj)).toAInfinityHom.comp
        (g.comp (fromInducedStrictHom ℬ f.toFunctor.obj).toAInfinityHom) := by
    refine AInfinityHom.ext_component fun n ↦ MultilinearMap.ext fun x ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hx : x = fun i ↦
        homInclusion (R := R) (C := InducedQuiver (AInfinitySingleObj ℬ) f.toFunctor.obj)
          ⟨star 𝒜⟩ ⟨star 𝒜⟩ ((inducedTotalHomEquiv ℬ f.toFunctor.obj).symm (x i)) :=
      funext fun i ↦ by rw [← inducedTotalHomEquiv_apply, LinearEquiv.apply_symm_apply]
    rw [hx, g.toFunctor.component_inducedHom_homInclusion f.toFunctor.obj
      (fun _ : Fin (n + 1) ↦ ⟨star 𝒜⟩), toFunctor_component,
      component_comp_of_isStrict_outer (isStrict_toAInfinityHom _),
      LinearMap.compMultilinearMap_apply,
      component_comp_of_isStrict_inner (isStrict_toAInfinityHom _),
      MultilinearMap.compLinearMap_apply, AInfinityStrictHom.linearPart_toAInfinityHom,
      AInfinityStrictHom.linearPart_toAInfinityHom]
    simp only [AInfinityStrictHom.coe_toLinearMap, fromInducedStrictHom_apply,
      homProjection_homInclusion, toInducedStrictHom_apply]
  have hhom : (g.comp f).toFunctor.toAInfinityHom =
      (g.toFunctor.comp f.toFunctor).toAInfinityHom := by
    change (toInducedStrictHom 𝒞 _).toAInfinityHom.comp
        ((g.comp f).comp (fromTotalStrictHom 𝒜).toAInfinityHom) =
      (g.toFunctor.inducedHom f.toFunctor.obj).comp
        ((toInducedStrictHom ℬ _).toAInfinityHom.comp
          (f.comp (fromTotalStrictHom 𝒜).toAInfinityHom))
    rw [hind]
    simp only [comp_assoc]
    congr 2
    rw [← comp_assoc (fromInducedStrictHom ℬ f.toFunctor.obj).toAInfinityHom,
      ← AInfinityStrictHom.toAInfinityHom_comp,
      fromInducedStrictHom_comp_toInducedStrictHom,
      AInfinityStrictHom.toAInfinityHom_id, id_comp]
  exact AInfinityFunctor.ext rfl (heq_of_eq hhom)

end AInfinityHom

namespace AInfinityFunctor

/-- `toAInfinityHomSingleObj` sends the identity functor on `aInfinityCategory 𝒜` to the identity
`A∞` algebra morphism on `𝒜`. -/
@[simp]
theorem toAInfinityHomSingleObj_id (𝒜 : AInfinityAlgebra R A) :
    (AInfinityFunctor.id (aInfinityCategory 𝒜)).toAInfinityHomSingleObj = AInfinityHom.id 𝒜 := by
  rw [← AInfinityHom.toFunctor_id, AInfinityHom.toAInfinityHomSingleObj_toFunctor]

/-- `toAInfinityHomSingleObj` preserves composition of single-object `A∞` functors. -/
@[simp]
theorem toAInfinityHomSingleObj_comp
    (𝒢 : AInfinityFunctor (aInfinityCategory ℬ) (aInfinityCategory 𝒞))
    (ℱ : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)) :
    (𝒢.comp ℱ).toAInfinityHomSingleObj =
      𝒢.toAInfinityHomSingleObj.comp ℱ.toAInfinityHomSingleObj := by
  apply (AInfinityHom.functorEquiv (𝒜 := 𝒜) (ℬ := 𝒞)).injective
  simp only [AInfinityHom.functorEquiv_apply, AInfinityHom.toFunctor_comp,
    toFunctor_toAInfinityHomSingleObj]

end AInfinityFunctor

namespace AInfinitySingleObj

/-- A cohomological unit of `𝒜` determines a constant family of cohomological units of its
single-object `A∞` category `aInfinityCategory 𝒜`. -/
theorem cohomologicalUnits (𝒜 : AInfinityAlgebra R A) {e : A} (he : 𝒜.CohomologicalUnit e) :
    (aInfinityCategory 𝒜).CohomologicalUnits (fun _ ↦ e) where
  cycle X := by
    obtain rfl := Subsingleton.elim X (star 𝒜)
    rw [AInfinityCategory.mem_homCyclesZero, homDifferential_aInfinityCategory]
    exact ⟨he.degree_zero, 𝒜.mem_cycles.mp he.cycle⟩
  left_unit X Y f hf := by
    obtain rfl := Subsingleton.elim X (star 𝒜)
    obtain rfl := Subsingleton.elim Y (star 𝒜)
    rw [comp_aInfinityCategory]
    rw [homDifferential_aInfinityCategory] at hf
    obtain ⟨y, hy⟩ := he.exists_differential_eq_left_sub (𝒜.mem_cycles.mpr hf)
    refine ⟨y, ?_⟩
    rwa [homDifferential_aInfinityCategory]
  right_unit X Y f hf := by
    obtain rfl := Subsingleton.elim X (star 𝒜)
    obtain rfl := Subsingleton.elim Y (star 𝒜)
    rw [comp_aInfinityCategory]
    rw [homDifferential_aInfinityCategory] at hf
    obtain ⟨y, hy⟩ := he.exists_differential_eq_right_sub (𝒜.mem_cycles.mpr hf)
    refine ⟨y, ?_⟩
    rwa [homDifferential_aInfinityCategory]

/-- Evaluating a family of cohomological units of `aInfinityCategory 𝒜` at `star 𝒜` yields a
cohomological unit of `𝒜`. -/
theorem algebraCohomologicalUnit (𝒜 : AInfinityAlgebra R A)
    {e : ∀ X : AInfinitySingleObj 𝒜, homModule (R := R) X X}
    (he : (aInfinityCategory 𝒜).CohomologicalUnits e) :
    𝒜.CohomologicalUnit (e (star 𝒜)) where
  degree_zero := ((aInfinityCategory 𝒜).mem_homCyclesZero.mp (he.cycle (star 𝒜))).1
  cycle := by
    have hc := ((aInfinityCategory 𝒜).mem_homCyclesZero.mp (he.cycle (star 𝒜))).2
    rw [homDifferential_aInfinityCategory] at hc
    exact 𝒜.mem_cycles.mpr hc
  left_unit x hx := by
    have hx' : (aInfinityCategory 𝒜).homDifferential (star 𝒜) (star 𝒜) x = 0 := by
      rw [homDifferential_aInfinityCategory]
      exact 𝒜.mem_cycles.mp hx
    obtain ⟨y, hy⟩ := he.left_unit (star 𝒜) (star 𝒜) x hx'
    rw [homDifferential_aInfinityCategory, comp_aInfinityCategory] at hy
    exact 𝒜.mem_boundaries.mpr ⟨y, hy⟩
  right_unit x hx := by
    have hx' : (aInfinityCategory 𝒜).homDifferential (star 𝒜) (star 𝒜) x = 0 := by
      rw [homDifferential_aInfinityCategory]
      exact 𝒜.mem_cycles.mp hx
    obtain ⟨y, hy⟩ := he.right_unit (star 𝒜) (star 𝒜) x hx'
    rw [homDifferential_aInfinityCategory, comp_aInfinityCategory] at hy
    exact 𝒜.mem_boundaries.mpr ⟨y, hy⟩

/-- The single-object `A∞` category `aInfinityCategory 𝒜` is cohomologically unital if and only if
`𝒜` admits a cohomological unit. -/
@[grind =]
theorem cohomologicallyUnital_aInfinityCategory_iff (𝒜 : AInfinityAlgebra R A) :
    (aInfinityCategory 𝒜).CohomologicallyUnital ↔ ∃ e : A, 𝒜.CohomologicalUnit e := by
  rw [(aInfinityCategory 𝒜).cohomologicallyUnital_iff]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e (star 𝒜), algebraCohomologicalUnit 𝒜 he⟩,
    fun ⟨e, he⟩ ↦ ⟨fun _ ↦ e, cohomologicalUnits 𝒜 he⟩⟩

end AInfinitySingleObj

namespace AInfinityHom

/-- `f.toFunctor` is quasi-fully faithful if and only if `f` is a quasi-isomorphism of `A∞`
algebras. -/
@[simp]
theorem isQuasiFullyFaithful_toFunctor_iff (f : AInfinityHom 𝒜 ℬ) :
    f.toFunctor.IsQuasiFullyFaithful ↔ f.IsQuasiIso := by
  rw [AInfinityFunctor.isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom]
  have h1 :
      (toInducedStrictHom ℬ (fun _ : AInfinitySingleObj 𝒜 ↦ star ℬ)).toAInfinityHom.IsQuasiIso :=
    (isIso_of_linearPart_bijective _ (by
      rw [AInfinityStrictHom.linearPart_toAInfinityHom, AInfinityStrictHom.coe_toLinearMap]
      exact toInducedStrictHom_bijective ℬ _)).isQuasiIso
  have h2 : (fromTotalStrictHom 𝒜).toAInfinityHom.IsQuasiIso :=
    (isIso_of_linearPart_bijective _ (by
      rw [AInfinityStrictHom.linearPart_toAInfinityHom, fromTotalStrictHom_toLinearMap]
      exact (totalHomEquiv 𝒜).symm.bijective)).isQuasiIso
  change ((toInducedStrictHom ℬ _).toAInfinityHom.comp
    (f.comp (fromTotalStrictHom 𝒜).toAInfinityHom)).IsQuasiIso ↔ f.IsQuasiIso
  exact ⟨fun h ↦ h2.of_precomp (h1.of_postcomp h), fun h ↦ h1.comp (h.comp h2)⟩

/-- Into a cohomologically unital single-object `A∞` category, `f.toFunctor` is a quasi-equivalence
if and only if `f` is a quasi-isomorphism of `A∞` algebras. -/
@[simp]
theorem isQuasiEquivalence_toFunctor_iff (f : AInfinityHom 𝒜 ℬ)
    (hℬ : (aInfinityCategory ℬ).CohomologicallyUnital) :
    f.toFunctor.IsQuasiEquivalence hℬ ↔ f.IsQuasiIso := by
  refine ⟨fun h ↦ (isQuasiFullyFaithful_toFunctor_iff f).mp h.isQuasiFullyFaithful, fun h ↦ ?_⟩
  exact ((isQuasiFullyFaithful_toFunctor_iff f).mpr h).isQuasiEquivalence_of_surjective
    fun Y ↦ ⟨star 𝒜, Subsingleton.elim _ Y⟩

/-- `f.toFunctor` is strictly unital with respect to the single-object strict units of `hA` and
`hB` if and only if `f` is a strictly unital `A∞` algebra morphism. -/
@[simp]
theorem isStrictlyUnital_toFunctor_iff (f : AInfinityHom 𝒜 ℬ) {eA : A} {eB : B}
    (hA : 𝒜.StrictUnit eA) (hB : ℬ.StrictUnit eB) :
    f.toFunctor.IsStrictlyUnital (AInfinitySingleObj.strictUnit 𝒜 hA)
      (AInfinitySingleObj.strictUnit ℬ hB) ↔ f.IsStrictlyUnital hA hB := by
  rw [AInfinityFunctor.isStrictlyUnital_iff_component]
  refine ⟨fun ⟨hmap, hcomp⟩ ↦ ⟨?_, fun {n} hn x ⟨i, hi⟩ ↦ ?_⟩,
    fun hf ↦ ⟨fun X ↦ ?_, fun n hn X x i U hi ↦ ?_⟩⟩
  · simpa only [toFunctor_map] using hmap (star 𝒜)
  · rw [← f.toFunctor_component (fun _ : Fin (n + 1) ↦ star 𝒜) x]
    exact hcomp hn (fun _ ↦ star 𝒜) x i (star 𝒜) (by simp [hi])
  · rw [toFunctor_map]
    exact hf.map_unit
  · rw [toFunctor_component]
    obtain rfl : X = fun _ ↦ star 𝒜 := funext fun _ ↦ Subsingleton.elim _ _
    obtain rfl := Subsingleton.elim U (star 𝒜)
    exact hf.component_eq_zero_of_eq_unit hn x (homInclusion_injective (star 𝒜) (star 𝒜) hi)

/-- `f.toFunctor` is cohomologically unital if and only if `f.linearPart` carries every
cohomological unit of `𝒜` to every cohomological unit of `ℬ` modulo boundaries. -/
theorem isUnital_toFunctor_iff (f : AInfinityHom 𝒜 ℬ) :
    f.toFunctor.IsUnital ↔
      ∀ ⦃eA : A⦄ ⦃eB : B⦄, 𝒜.CohomologicalUnit eA → ℬ.CohomologicalUnit eB →
        f.linearPart eA - eB ∈ ℬ.boundaries := by
  rw [AInfinityFunctor.isUnital_def]
  refine ⟨fun h eA eB heA heB ↦ ?_, fun h eA eB heA heB X ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (cohomologicalUnits 𝒜 heA) (cohomologicalUnits ℬ heB) (star 𝒜)
    rw [toFunctor_map, toFunctor_obj, homDifferential_aInfinityCategory] at hy
    exact ℬ.mem_boundaries.mpr ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := ℬ.mem_boundaries.mp
      (h (algebraCohomologicalUnit 𝒜 heA) (algebraCohomologicalUnit ℬ heB))
    obtain rfl := Subsingleton.elim X (star 𝒜)
    refine ⟨y, ?_⟩
    rwa [toFunctor_map, toFunctor_obj, homDifferential_aInfinityCategory]

end AInfinityHom

end Compatibility

namespace AInfinitySingleObj

/-- Over any nontrivial commutative ring `R`, there exist `A∞` algebras `𝒜` and `ℬ` over `R` and a
genuine `A∞` functor `ℱ : aInfinityCategory 𝒜 ⟶ aInfinityCategory ℬ` that does not arise from any
strict functor `AInfinityStrictFunctor`. -/
theorem exists_functor_not_strict_nontrivial (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A B : Type uR) (_ : AddCommGroup A) (_ : Module R A) (_ : AddCommGroup B) (_ : Module R B)
      (𝒜 : AInfinityAlgebra R A) (ℬ : AInfinityAlgebra R B)
      (ℱ : AInfinityFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ)),
        ℱ.IsQuasiFullyFaithful ∧
          ∀ F : AInfinityStrictFunctor (aInfinityCategory 𝒜) (aInfinityCategory ℬ),
            F.toAInfinityFunctor ≠ ℱ := by
  let 𝒜 := HeisenbergDGA.minimalModel R
  let ℬ := HeisenbergDGA.aInfinityAlgebra R
  let f := HeisenbergDGA.minimalModelInclusion R
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, 𝒜, ℬ, f.toFunctor,
    ?_, fun F hF ↦ ?_⟩
  · rw [AInfinityHom.isQuasiFullyFaithful_toFunctor_iff]
    exact HeisenbergDGA.isQuasiIso_minimalModelInclusion R
  · have hstrict := congrArg AInfinityFunctor.toAInfinityHomSingleObj hF
    have hF_eq : F = F.toStrictHom.toStrictFunctor := F.toStrictFunctor_toStrictHom.symm
    rw [hF_eq, AInfinityStrictHom.toStrictFunctor_toAInfinityFunctor,
      AInfinityHom.toAInfinityHomSingleObj_toFunctor,
      AInfinityHom.toAInfinityHomSingleObj_toFunctor] at hstrict
    have hc2 := congrArg (fun g : AInfinityHom 𝒜 ℬ ↦ g.component 2
      ![(HeisenbergDGA.aInfinityAlgebra R).cohomologyClass
          (HeisenbergDGA.gen_mem_cycles R (i := 0) (by decide)),
        (HeisenbergDGA.aInfinityAlgebra R).cohomologyClass
          (HeisenbergDGA.gen_mem_cycles R (i := 1) (by decide))]) hstrict
    rw [AInfinityStrictHom.component_toAInfinityHom_eq_zero _ (by decide), zero_apply,
      HeisenbergDGA.component_two_minimalModelInclusion] at hc2
    have hgen : HeisenbergDGA.gen R 2 = 0 := neg_eq_zero.mp hc2.symm
    rw [← HeisenbergDGA.monomial_singleton R 2] at hgen
    exact (Pi.basisFun R (Fin 3)).ExteriorAlgebra.ne_zero {2} hgen

end AInfinitySingleObj

end TauCeti
