module

public import TauCeti.RingTheory.Henselization.Local
public import TauCeti.RingTheory.Henselization.Map

import TauCeti.RingTheory.Henselization.Radical

/-!
# Transitivity, Étale-Neighbourhood Absorption, and Closed-Fibre Localization of Henselizations

This module establishes transitivity, neighbourhood absorption, and localization invariance for the
henselization `TauCeti.Henselization.algebra I` of a commutative ring `R` along an ideal `I`:

1. **Nested-ideal transitivity** (`nestedRingEquiv`, `nestedAlgEquiv`): for ideals `J ≤ I` of `R`,
   henselizing `R` first along `J` and then along `I.map (algebraMap R (algebra J))` is canonically
   isomorphic to `algebra I` and carries the iterated extended ideal onto `extended I`.
2. **Étale-neighbourhood absorption** (`bijective_map_of_isNeighbourhood`,
   `neighbourhoodRingEquiv`): for any étale neighbourhood `B` of `(R, I)`, the functorial map
   `algebra I →+* algebra (I.map (algebraMap R B))` is bijective with inverse sending
   `algebraMap B _ b` to `stage I ⟨CommAlgCat.of R B, hB⟩ b`.
3. **Localization at closed-fibre units and maximal-ideal stalks**
   (`isUnit_algebraMap_of_isUnit_quotient`, `localizationLift`, `localizationRingEquiv`,
   `maximalIdealStalkEquiv`): inverting a submonoid `M ≤ R` whose elements become units in `R ⧸ I`
   leaves the henselization unchanged, identifying `algebra m` for a maximal ideal `m` with the
   local-ring henselization of `Localization.AtPrime m`.
4. **Non-vacuity witness** (`nested_span_six_le_span_two_witness`): a nontrivial nested-pair
   witness on `ℤ`.

## Main declarations

* `Henselization.nestedRingEquiv`, `Henselization.nestedAlgEquiv`,
  `Henselization.map_extended_nestedRingEquiv`
* `Henselization.bijective_map_of_isNeighbourhood`,
  `Henselization.neighbourhoodRingEquiv`,
  `Henselization.map_extended_neighbourhoodRingEquiv`
* `Henselization.isUnit_algebraMap_of_isUnit_quotient`,
  `Henselization.localizationLift`, `Henselization.localizationRingEquiv`,
  `Henselization.maximalIdealStalkEquiv`
* `Henselization.nested_span_six_le_span_two_witness`
-/

public section

open CategoryTheory IsLocalRing TauCeti.Henselization

universe u

namespace Henselization

/-! ### 1. Nested-ideal transitivity -/

section Nested

variable {R : Type u} [CommRing R] {J I : Ideal R}

private noncomputable def nestedForward (hJI : J ≤ I) :
    algebra (I.map (algebraMap R (algebra J))) →+* algebra I :=
  let : Algebra (algebra J) (algebra I) :=
    (map (RingHom.id R) (by simpa using hJI)).toAlgebra
  (lift (I := I.map (algebraMap R (algebra J))) (J := extended I) (by
    rw [RingHom.algebraMap_toAlgebra, Ideal.map_map, map_comp_algebraMap,
      RingHom.comp_id])).toRingHom

private noncomputable def nestedBackward (J I : Ideal R) :
    algebra I →+* algebra (I.map (algebraMap R (algebra J))) :=
  let : Algebra R (algebra (I.map (algebraMap R (algebra J)))) :=
    ((algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J))))).comp
      (algebraMap R (algebra J))).toAlgebra
  (lift (I := I) (J := extended (I.map (algebraMap R (algebra J)))) (by
    rw [RingHom.algebraMap_toAlgebra, ← Ideal.map_map])).toRingHom

private theorem nestedForward_algebraMap (hJI : J ≤ I) (x : algebra J) :
    nestedForward hJI (algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J)))) x) =
      map (RingHom.id R) (by simpa using hJI) x := by
  let : Algebra (algebra J) (algebra I) := (map (RingHom.id R) (by simpa using hJI)).toAlgebra
  exact AlgHom.commutes _ x

private theorem nestedBackward_algebraMap (J I : Ideal R) (r : R) :
    nestedBackward J I (algebraMap R (algebra I) r) =
      algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J))))
        (algebraMap R (algebra J) r) := by
  let : Algebra R (algebra (I.map (algebraMap R (algebra J)))) :=
    ((algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J))))).comp
      (algebraMap R (algebra J))).toAlgebra
  exact AlgHom.commutes _ r

private theorem nestedForward_comp_nestedBackward (hJI : J ≤ I) :
    (nestedForward hJI).comp (nestedBackward J I) = RingHom.id (algebra I) := by
  have he : ((nestedForward hJI).comp (nestedBackward J I)).comp (algebraMap R (algebra I)) =
      algebraMap R (algebra I) := RingHom.ext fun r ↦ by
    simp only [RingHom.comp_apply, nestedBackward_algebraMap, nestedForward_algebraMap,
      map_algebraMap, RingHom.id_apply]
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson I)

private theorem nestedBackward_comp_map (hJI : J ≤ I) :
    (nestedBackward J I).comp (map (RingHom.id R) (by simpa using hJI)) =
      algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J)))) := by
  have he : ((nestedBackward J I).comp (map (RingHom.id R) (by simpa using hJI))).comp
      (algebraMap R (algebra J)) =
      (algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J))))).comp
        (algebraMap R (algebra J)) := RingHom.ext fun r ↦ by
    simp only [RingHom.comp_apply, map_algebraMap, RingHom.id_apply, nestedBackward_algebraMap]
  refine ringHom_ext_of_map_le_jacobson he ?_
  rw [he, ← Ideal.map_map]
  exact (Ideal.map_mono (Ideal.map_mono hJI)).trans
    (extended_le_jacobson (I.map (algebraMap R (algebra J))))

private theorem nestedBackward_comp_nestedForward (hJI : J ≤ I) :
    (nestedBackward J I).comp (nestedForward hJI) =
      RingHom.id (algebra (I.map (algebraMap R (algebra J)))) := by
  have he : ((nestedBackward J I).comp (nestedForward hJI)).comp
      (algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J))))) =
      algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J)))) := RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, nestedForward_algebraMap]
    exact DFunLike.congr_fun (nestedBackward_comp_map hJI) x
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson (I.map (algebraMap R (algebra J))))

/-- **Nested-ideal transitivity of henselizations** (Stacks Tag 0F0M): for ideals `J ≤ I` of a
commutative ring `R`, henselizing `algebra J` along the extended ideal
`I.map (algebraMap R (algebra J))` is canonically ring-isomorphic to `algebra I`. -/
noncomputable def nestedRingEquiv (hJI : J ≤ I) :
    algebra (I.map (algebraMap R (algebra J))) ≃+* algebra I :=
  RingEquiv.ofRingHom (nestedForward hJI) (nestedBackward J I)
    (nestedForward_comp_nestedBackward hJI) (nestedBackward_comp_nestedForward hJI)

/-- Composing `nestedRingEquiv hJI` with the structure map from `algebra J` recovers the
functorial map `algebra J →+* algebra I` induced by `J ≤ I`. -/
theorem nestedRingEquiv_def (hJI : J ≤ I) :
    ((nestedRingEquiv hJI : algebra (I.map (algebraMap R (algebra J))) →+* algebra I).comp
        (algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J)))))) =
      map (RingHom.id R) (by simpa using hJI) :=
  RingHom.ext (nestedForward_algebraMap hJI)

/-- On the image of `x : algebra J`, `nestedRingEquiv hJI` evaluates to the functorial map
`algebra J →+* algebra I` induced by `J ≤ I`. -/
@[simp, grind =]
theorem nestedRingEquiv_algebraMap (hJI : J ≤ I) (x : algebra J) :
    nestedRingEquiv hJI (algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J)))) x) =
      map (RingHom.id R) (by simpa using hJI) x :=
  nestedForward_algebraMap hJI x

/-- `nestedRingEquiv` commutes with the structural `R`-algebra homomorphisms. -/
@[grind =]
theorem nestedRingEquiv_algebraMap_base (hJI : J ≤ I) (r : R) :
    nestedRingEquiv hJI
        (algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J))))
          (algebraMap R (algebra J) r)) =
      algebraMap R (algebra I) r := by
  rw [nestedRingEquiv_algebraMap, map_algebraMap, RingHom.id_apply]

/-- The inverse of `nestedRingEquiv hJI` sends `algebraMap R (algebra I) r` to the iterated
structure-map image of `r` in `algebra (I.map (algebraMap R (algebra J)))`. -/
@[simp, grind =]
theorem nestedRingEquiv_symm_algebraMap (hJI : J ≤ I) (r : R) :
    (nestedRingEquiv hJI).symm (algebraMap R (algebra I) r) =
      algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J))))
        (algebraMap R (algebra J) r) :=
  nestedBackward_algebraMap J I r

/-- The inverse of `nestedRingEquiv hJI` carries the functorial image of `x : algebra J` to
`algebraMap (algebra J) _ x`. -/
@[simp, grind =]
theorem nestedRingEquiv_symm_map (hJI : J ≤ I) (x : algebra J) :
    (nestedRingEquiv hJI).symm (map (RingHom.id R) (by simpa using hJI) x) =
      algebraMap (algebra J) (algebra (I.map (algebraMap R (algebra J)))) x := by
  rw [← nestedRingEquiv_algebraMap hJI x, RingEquiv.symm_apply_apply]

/-- The nested-ideal transitivity isomorphism carries the iterated extended ideal onto
`extended I`. -/
@[simp, grind =]
theorem map_extended_nestedRingEquiv (hJI : J ≤ I) :
    (extended (I.map (algebraMap R (algebra J)))).map
        (nestedRingEquiv hJI : algebra (I.map (algebraMap R (algebra J))) →+* algebra I) =
      extended I := by
  rw [extended, Ideal.map_map, Ideal.map_map]
  exact congrArg (I.map ·) (RingHom.ext (nestedRingEquiv_algebraMap_base hJI))

/-- `R`-algebra form of `nestedRingEquiv` when the iterated henselization is equipped with a
scalar-tower `R`-algebra structure through `algebra J`. -/
noncomputable def nestedAlgEquiv (hJI : J ≤ I)
    [Algebra R (algebra (I.map (algebraMap R (algebra J))))]
    [IsScalarTower R (algebra J) (algebra (I.map (algebraMap R (algebra J))))] :
    algebra (I.map (algebraMap R (algebra J))) ≃ₐ[R] algebra I :=
  AlgEquiv.ofRingEquiv (f := nestedRingEquiv hJI) fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R (algebra J)
      (algebra (I.map (algebraMap R (algebra J))))]
    exact nestedRingEquiv_algebraMap_base hJI r

/-- The underlying ring equivalence of `nestedAlgEquiv hJI` is `nestedRingEquiv hJI`. -/
theorem nestedAlgEquiv_def (hJI : J ≤ I)
    [Algebra R (algebra (I.map (algebraMap R (algebra J))))]
    [IsScalarTower R (algebra J) (algebra (I.map (algebraMap R (algebra J))))] :
    (nestedAlgEquiv hJI).toRingEquiv = nestedRingEquiv hJI := by rfl

/-- On elements, `nestedAlgEquiv hJI` agrees with `nestedRingEquiv hJI`. -/
@[simp, grind =]
theorem nestedAlgEquiv_apply (hJI : J ≤ I)
    [Algebra R (algebra (I.map (algebraMap R (algebra J))))]
    [IsScalarTower R (algebra J) (algebra (I.map (algebraMap R (algebra J))))]
    (x : algebra (I.map (algebraMap R (algebra J)))) :
    nestedAlgEquiv hJI x = nestedRingEquiv hJI x := by rfl

/-- On elements, `(nestedAlgEquiv hJI).symm` agrees with `(nestedRingEquiv hJI).symm`. -/
@[simp, grind =]
theorem nestedAlgEquiv_symm_apply (hJI : J ≤ I)
    [Algebra R (algebra (I.map (algebraMap R (algebra J))))]
    [IsScalarTower R (algebra J) (algebra (I.map (algebraMap R (algebra J))))] (y : algebra I) :
    (nestedAlgEquiv hJI).symm y = (nestedRingEquiv hJI).symm y := by rfl

end Nested

/-! ### 2. Étale-neighbourhood absorption -/

section NeighbourhoodAbsorption

variable {R : Type u} [CommRing R] (I : Ideal R) {B : Type u} [CommRing B] [Algebra R B]

private noncomputable def neighbourhoodBackward (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    algebra (I.map (algebraMap R B)) →+* algebra I :=
  let N : Neighbourhood.{u, u} I := ⟨CommAlgCat.of R B, hB⟩
  let : Algebra B (algebra I) := (stage I N).toRingHom.toAlgebra
  (lift (I := I.map (algebraMap R B)) (J := extended I) (by
    rw [RingHom.algebraMap_toAlgebra]; exact (map_stage_map_algebraMap I N).le)).toRingHom

private theorem neighbourhoodBackward_algebraMap (hB : IsNeighbourhood I (CommAlgCat.of R B))
    (b : B) :
    neighbourhoodBackward I hB (algebraMap B (algebra (I.map (algebraMap R B))) b) =
      stage I ⟨CommAlgCat.of R B, hB⟩ b := by
  let N : Neighbourhood.{u, u} I := ⟨CommAlgCat.of R B, hB⟩
  let : Algebra B (algebra I) := (stage I N).toRingHom.toAlgebra
  exact AlgHom.commutes _ b

private theorem neighbourhoodBackward_comp_map (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    (neighbourhoodBackward I hB).comp (map (algebraMap R B) (I := I) le_rfl) =
      RingHom.id (algebra I) := by
  have he : ((neighbourhoodBackward I hB).comp (map (algebraMap R B) (I := I) le_rfl)).comp
      (algebraMap R (algebra I)) = algebraMap R (algebra I) := RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, map_algebraMap, neighbourhoodBackward_algebraMap]
    exact (stage I ⟨CommAlgCat.of R B, hB⟩).commutes r
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson I)

private theorem map_comp_neighbourhoodBackward (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    (map (algebraMap R B) (I := I) le_rfl).comp (neighbourhoodBackward I hB) =
      RingHom.id (algebra (I.map (algebraMap R B))) := by
  let N : Neighbourhood.{u, u} I := ⟨CommAlgCat.of R B, hB⟩
  let : Algebra R (algebra (I.map (algebraMap R B))) :=
    ((algebraMap B (algebra (I.map (algebraMap R B)))).comp (algebraMap R B)).toAlgebra
  have hIT : I.map (algebraMap R (algebra (I.map (algebraMap R B)))) ≤
      Ideal.jacobson (⊥ : Ideal (algebra (I.map (algebraMap R B)))) := by
    rw [RingHom.algebraMap_toAlgebra, ← Ideal.map_map]
    exact extended_le_jacobson (I.map (algebraMap R B))
  let g₁ : B →ₐ[R] algebra (I.map (algebraMap R B)) :=
    { toRingHom := (map (algebraMap R B) (I := I) le_rfl).comp (stage I N).toRingHom
      commutes' r := by
        change map (algebraMap R B) le_rfl (stage I N (algebraMap R B r)) = _
        rw [(stage I N).commutes r, map_algebraMap]; rfl }
  let g₂ : B →ₐ[R] algebra (I.map (algebraMap R B)) :=
    { toRingHom := algebraMap B (algebra (I.map (algebraMap R B))), commutes' _ := rfl }
  have hg : g₁ = g₂ := hB.algHom_ext hIT
  have he : ((map (algebraMap R B) (I := I) le_rfl).comp (neighbourhoodBackward I hB)).comp
      (algebraMap B (algebra (I.map (algebraMap R B)))) =
      algebraMap B (algebra (I.map (algebraMap R B))) := RingHom.ext fun b ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, neighbourhoodBackward_algebraMap]
    exact DFunLike.congr_fun hg b
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson (I.map (algebraMap R B)))

/-- **Étale-neighbourhood absorption**: for any étale neighbourhood `B` of `(R, I)`, the functorial
map `algebra I →+* algebra (I.map (algebraMap R B))` is bijective. -/
theorem bijective_map_of_isNeighbourhood (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    Function.Bijective (map (algebraMap R B) (I := I) (J := I.map (algebraMap R B)) le_rfl) :=
  ⟨fun _ _ h ↦ by
    simpa only [← RingHom.comp_apply, neighbourhoodBackward_comp_map I hB, RingHom.id_apply] using
      congrArg (neighbourhoodBackward I hB) h,
   fun z ↦ ⟨neighbourhoodBackward I hB z,
     DFunLike.congr_fun (map_comp_neighbourhoodBackward I hB) z⟩⟩

/-- **Étale-neighbourhood absorption isomorphism**: henselizing `(R, I)` agrees canonically with
henselizing any étale neighbourhood `B` of `(R, I)` along `I.map (algebraMap R B)`. -/
noncomputable def neighbourhoodRingEquiv (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    algebra I ≃+* algebra (I.map (algebraMap R B)) :=
  RingEquiv.ofRingHom (map (algebraMap R B) (I := I) le_rfl) (neighbourhoodBackward I hB)
    (map_comp_neighbourhoodBackward I hB) (neighbourhoodBackward_comp_map I hB)

/-- The underlying ring homomorphism of `neighbourhoodRingEquiv I hB` is the functorial map
induced by `algebraMap R B`. -/
theorem neighbourhoodRingEquiv_def (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    (neighbourhoodRingEquiv I hB : algebra I →+* algebra (I.map (algebraMap R B))) =
      map (algebraMap R B) (I := I) le_rfl := by rfl

/-- On elements, `neighbourhoodRingEquiv I hB` acts as the functorial map induced by
`algebraMap R B`. -/
@[simp, grind =]
theorem neighbourhoodRingEquiv_apply (hB : IsNeighbourhood I (CommAlgCat.of R B))
    (x : algebra I) :
    neighbourhoodRingEquiv I hB x = map (algebraMap R B) (I := I) le_rfl x := by rfl

/-- The inverse of `neighbourhoodRingEquiv I hB` restricts along `algebraMap B _` to the
canonical stage map `stage I ⟨CommAlgCat.of R B, hB⟩`. -/
@[simp, grind =]
theorem neighbourhoodRingEquiv_symm_algebraMap (hB : IsNeighbourhood I (CommAlgCat.of R B))
    (b : B) :
    (neighbourhoodRingEquiv I hB).symm (algebraMap B (algebra (I.map (algebraMap R B))) b) =
      stage I ⟨CommAlgCat.of R B, hB⟩ b :=
  neighbourhoodBackward_algebraMap I hB b

/-- Left-inverse cancellation of `(neighbourhoodRingEquiv I hB).symm` with the functorial map
induced by `algebraMap R B`. -/
@[simp, grind =]
theorem neighbourhoodRingEquiv_symm_map (hB : IsNeighbourhood I (CommAlgCat.of R B))
    (x : algebra I) :
    (neighbourhoodRingEquiv I hB).symm (map (algebraMap R B) (I := I) le_rfl x) = x :=
  (neighbourhoodRingEquiv I hB).symm_apply_apply x

/-- Homomorphism-level left-inverse identity for `(neighbourhoodRingEquiv I hB).symm` composed
with the functorial map induced by `algebraMap R B`. -/
@[simp, grind =]
theorem neighbourhoodRingEquiv_symm_comp_map (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    ((neighbourhoodRingEquiv I hB).symm : algebra (I.map (algebraMap R B)) →+* algebra I).comp
        (map (algebraMap R B) (I := I) le_rfl) =
      RingHom.id (algebra I) :=
  neighbourhoodBackward_comp_map I hB

/-- The étale-neighbourhood absorption isomorphism carries `extended I` onto
`extended (I.map (algebraMap R B))`. -/
@[simp, grind =]
theorem map_extended_neighbourhoodRingEquiv (hB : IsNeighbourhood I (CommAlgCat.of R B)) :
    (extended I).map
        (neighbourhoodRingEquiv I hB : algebra I →+* algebra (I.map (algebraMap R B))) =
      extended (I.map (algebraMap R B)) := by
  rw [neighbourhoodRingEquiv_def, extended, Ideal.map_map, map_comp_algebraMap, ← Ideal.map_map,
    extended]

end NeighbourhoodAbsorption

/-! ### 3. Localization at closed-fibre units and maximal-ideal stalks -/

section LocalizationUnits

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- An element of `R` whose residue class in `R ⧸ I` is a unit maps to a unit in the henselization
`algebra I`. -/
theorem isUnit_algebraMap_of_isUnit_quotient {r : R} (hr : IsUnit (Ideal.Quotient.mk I r)) :
    IsUnit (algebraMap R (algebra I) r) := by
  let N : Neighbourhood.{u, u} I := ⟨CommAlgCat.of R R, isNeighbourhood_self I⟩
  have hr' : IsUnit (Ideal.Quotient.mk (I.map (algebraMap R N.obj)) r) := by
    change IsUnit (Ideal.Quotient.mk (I.map (RingHom.id R)) r); rwa [Ideal.map_id]
  have hu : IsUnit (stage I N (algebraMap R N.obj r)) := isUnit_stage_of_isUnit_quotient I N hr'
  rwa [(stage I N).commutes r] at hu

variable (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- Universal `R`-algebra lift from a localization `S` at closed-fibre units `M` into
`algebra I`. -/
noncomputable def localizationLift (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    S →ₐ[R] algebra I :=
  IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId R (algebra I))
    fun m ↦ isUnit_algebraMap_of_isUnit_quotient I (hM m.1 m.2)

/-- Explicit definition of `localizationLift` via `IsLocalization.liftAlgHom`. -/
theorem localizationLift_def (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    localizationLift I M S hM =
      IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId R (algebra I))
        (fun m ↦ isUnit_algebraMap_of_isUnit_quotient I (hM m.1 m.2)) := by rfl

/-- `localizationLift` restricts along `algebraMap R S` to `algebraMap R (algebra I)`. -/
@[grind =]
theorem localizationLift_algebraMap (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) (r : R) :
    localizationLift I M S hM (algebraMap R S r) = algebraMap R (algebra I) r :=
  IsLocalization.lift_eq _ r

private noncomputable def localizationBackward (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    algebra (I.map (algebraMap R S)) →+* algebra I :=
  let : Algebra S (algebra I) := (localizationLift I M S hM).toRingHom.toAlgebra
  (lift (I := I.map (algebraMap R S)) (J := extended I) (by
    rw [RingHom.algebraMap_toAlgebra, Ideal.map_map,
      show (localizationLift I M S hM).toRingHom.comp (algebraMap R S) = algebraMap R (algebra I)
        from RingHom.ext (localizationLift_algebraMap I M S hM)])).toRingHom

private theorem localizationBackward_algebraMap (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (s : S) :
    localizationBackward I M S hM (algebraMap S (algebra (I.map (algebraMap R S))) s) =
      localizationLift I M S hM s := by
  let : Algebra S (algebra I) := (localizationLift I M S hM).toRingHom.toAlgebra
  exact AlgHom.commutes _ s

private theorem localizationBackward_comp_map (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    (localizationBackward I M S hM).comp (map (algebraMap R S) (I := I) le_rfl) =
      RingHom.id (algebra I) := by
  have he : ((localizationBackward I M S hM).comp (map (algebraMap R S) (I := I) le_rfl)).comp
      (algebraMap R (algebra I)) = algebraMap R (algebra I) := RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, map_algebraMap, localizationBackward_algebraMap,
      localizationLift_algebraMap]
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson I)

private theorem map_comp_localizationBackward (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    (map (algebraMap R S) (I := I) le_rfl).comp (localizationBackward I M S hM) =
      RingHom.id (algebra (I.map (algebraMap R S))) := by
  have hS : (map (algebraMap R S) (I := I) le_rfl).comp (localizationLift I M S hM).toRingHom =
      algebraMap S (algebra (I.map (algebraMap R S))) := by
    refine IsLocalization.ringHom_ext M (RingHom.ext fun r ↦ ?_)
    change map (algebraMap R S) le_rfl (localizationLift I M S hM (algebraMap R S r)) =
      algebraMap S (algebra (I.map (algebraMap R S))) (algebraMap R S r)
    rw [localizationLift_algebraMap, map_algebraMap]
  have he : ((map (algebraMap R S) (I := I) le_rfl).comp (localizationBackward I M S hM)).comp
      (algebraMap S (algebra (I.map (algebraMap R S)))) =
      algebraMap S (algebra (I.map (algebraMap R S))) := RingHom.ext fun s ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, localizationBackward_algebraMap]
    exact DFunLike.congr_fun hS s
  exact ringHom_ext_of_map_le_jacobson (he.trans (RingHom.id_comp _).symm)
    (by rw [he]; exact extended_le_jacobson (I.map (algebraMap R S)))

/-- Inverting a multiplicative submonoid `M ≤ R` whose elements map to units in `R ⧸ I` induces a
bijective map on henselizations. -/
theorem bijective_map_of_isLocalization_units (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    Function.Bijective (map (algebraMap R S) (I := I) (J := I.map (algebraMap R S)) le_rfl) :=
  ⟨fun _ _ h ↦ by
    simpa only [← RingHom.comp_apply, localizationBackward_comp_map I M S hM, RingHom.id_apply]
      using congrArg (localizationBackward I M S hM) h,
   fun z ↦ ⟨localizationBackward I M S hM z,
     DFunLike.congr_fun (map_comp_localizationBackward I M S hM) z⟩⟩

/-- **Henselization invariance under localization at closed-fibre units**: if every `m ∈ M` maps to
a unit in `R ⧸ I`, then `algebra I ≃+* algebra (I.map (algebraMap R S))`. -/
noncomputable def localizationRingEquiv (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    algebra I ≃+* algebra (I.map (algebraMap R S)) :=
  RingEquiv.ofRingHom (map (algebraMap R S) (I := I) le_rfl) (localizationBackward I M S hM)
    (map_comp_localizationBackward I M S hM) (localizationBackward_comp_map I M S hM)

/-- The underlying ring homomorphism of `localizationRingEquiv I M S hM` is the functorial map
induced by `algebraMap R S`. -/
theorem localizationRingEquiv_def (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    (localizationRingEquiv I M S hM : algebra I →+* algebra (I.map (algebraMap R S))) =
      map (algebraMap R S) (I := I) le_rfl := by rfl

/-- On elements, `localizationRingEquiv I M S hM` acts as the functorial map induced by
`algebraMap R S`. -/
@[simp, grind =]
theorem localizationRingEquiv_apply (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (x : algebra I) :
    localizationRingEquiv I M S hM x = map (algebraMap R S) (I := I) le_rfl x := by rfl

/-- The inverse of `localizationRingEquiv I M S hM` restricts along `algebraMap S _` to
`localizationLift I M S hM`. -/
@[simp, grind =]
theorem localizationRingEquiv_symm_algebraMap (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (s : S) :
    (localizationRingEquiv I M S hM).symm
        (algebraMap S (algebra (I.map (algebraMap R S))) s) =
      localizationLift I M S hM s :=
  localizationBackward_algebraMap I M S hM s

/-- Left-inverse cancellation of `(localizationRingEquiv I M S hM).symm` with the functorial map
induced by `algebraMap R S`. -/
@[simp, grind =]
theorem localizationRingEquiv_symm_map (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m))
    (x : algebra I) :
    (localizationRingEquiv I M S hM).symm (map (algebraMap R S) (I := I) le_rfl x) = x :=
  (localizationRingEquiv I M S hM).symm_apply_apply x

/-- `localizationRingEquiv` carries `extended I` onto `extended (I.map (algebraMap R S))`. -/
@[simp, grind =]
theorem map_extended_localizationRingEquiv (hM : ∀ m ∈ M, IsUnit (Ideal.Quotient.mk I m)) :
    (extended I).map
        (localizationRingEquiv I M S hM : algebra I →+* algebra (I.map (algebraMap R S))) =
      extended (I.map (algebraMap R S)) := by
  rw [localizationRingEquiv_def, extended, Ideal.map_map, map_comp_algebraMap, ← Ideal.map_map,
    extended]

end LocalizationUnits

section MaximalIdealStalk

variable {R : Type u} [CommRing R] (m : Ideal R) [m.IsMaximal]

/-- Every element outside a maximal ideal `m` maps to a unit in the residue field `R ⧸ m`. -/
theorem isUnit_quotient_of_mem_primeCompl {r : R} (hr : r ∈ m.primeCompl) :
    IsUnit (Ideal.Quotient.mk m r) := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  exact isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hr)

/-- **Maximal-ideal stalk identification**: for any maximal ideal `m` of `R`, the pair
henselization `algebra m` is canonically isomorphic to the local-ring henselization
`algebra (maximalIdeal (Localization.AtPrime m))` of the stalk `Localization.AtPrime m`. -/
noncomputable def maximalIdealStalkEquiv :
    algebra m ≃+* algebra (maximalIdeal (Localization.AtPrime m)) :=
  (localizationRingEquiv m m.primeCompl (Localization.AtPrime m)
    fun _ hr ↦ isUnit_quotient_of_mem_primeCompl m hr).trans
    (algEquivOfRadicalEq
      (congrArg Ideal.radical (Localization.AtPrime.map_eq_maximalIdeal (I := m)))).toRingEquiv

/-- The underlying ring homomorphism of `maximalIdealStalkEquiv m` is the functorial map induced
by `algebraMap R (Localization.AtPrime m)`. -/
theorem maximalIdealStalkEquiv_def :
    (maximalIdealStalkEquiv m : algebra m →+* algebra (maximalIdeal (Localization.AtPrime m))) =
      map (algebraMap R (Localization.AtPrime m))
        (Localization.AtPrime.map_eq_maximalIdeal (I := m)).le := by
  refine map_unique _ _ _ (RingHom.ext fun r ↦ ?_)
  change (algEquivOfRadicalEq
      (congrArg Ideal.radical (Localization.AtPrime.map_eq_maximalIdeal (I := m)))).toRingHom
    (localizationRingEquiv m m.primeCompl (Localization.AtPrime m)
      (fun _ hr ↦ isUnit_quotient_of_mem_primeCompl m hr) (algebraMap R (algebra m) r)) =
    algebraMap (Localization.AtPrime m) (algebra (maximalIdeal (Localization.AtPrime m)))
      (algebraMap R (Localization.AtPrime m) r)
  rw [localizationRingEquiv_apply, map_algebraMap,
    algEquivOfRadicalEq_toRingHom
      (congrArg Ideal.radical (Localization.AtPrime.map_eq_maximalIdeal (I := m)))
      (Localization.AtPrime.map_eq_maximalIdeal (I := m)).le,
    map_algebraMap, RingHom.id_apply]

/-- On elements, `maximalIdealStalkEquiv m` acts as the functorial map induced by
`algebraMap R (Localization.AtPrime m)`. -/
@[simp, grind =]
theorem maximalIdealStalkEquiv_apply (x : algebra m) :
    maximalIdealStalkEquiv m x =
      map (algebraMap R (Localization.AtPrime m))
        (Localization.AtPrime.map_eq_maximalIdeal (I := m)).le x :=
  DFunLike.congr_fun (maximalIdealStalkEquiv_def m) x

/-- The inverse of `maximalIdealStalkEquiv m` restricts along the localization structure map to
`localizationLift` at `m.primeCompl`. -/
@[simp, grind =]
theorem maximalIdealStalkEquiv_symm_algebraMap (s : Localization.AtPrime m) :
    (maximalIdealStalkEquiv m).symm
        (algebraMap (Localization.AtPrime m)
          (algebra (maximalIdeal (Localization.AtPrime m))) s) =
      localizationLift m m.primeCompl (Localization.AtPrime m)
        (fun _ hr ↦ isUnit_quotient_of_mem_primeCompl m hr) s := by
  have heq : (algEquivOfRadicalEq
      (congrArg Ideal.radical (Localization.AtPrime.map_eq_maximalIdeal (I := m)))).symm
        (algebraMap (Localization.AtPrime m)
          (algebra (maximalIdeal (Localization.AtPrime m))) s) =
      algebraMap (Localization.AtPrime m)
        (algebra (m.map (algebraMap R (Localization.AtPrime m)))) s :=
    ((algEquivOfRadicalEq
      (congrArg Ideal.radical (Localization.AtPrime.map_eq_maximalIdeal (I := m)))).symm).commutes s
  change (localizationRingEquiv m m.primeCompl (Localization.AtPrime m) _).symm
    ((algEquivOfRadicalEq _).symm
      (algebraMap (Localization.AtPrime m)
        (algebra (maximalIdeal (Localization.AtPrime m))) s)) = _
  rw [heq, localizationRingEquiv_symm_algebraMap]

/-- `maximalIdealStalkEquiv` carries `extended m` onto the maximal ideal of the stalk
henselization. -/
@[simp, grind =]
theorem map_extended_maximalIdealStalkEquiv :
    (extended m).map
        (maximalIdealStalkEquiv m :
          algebra m →+* algebra (maximalIdeal (Localization.AtPrime m))) =
      maximalIdeal (algebra (maximalIdeal (Localization.AtPrime m))) := by
  rw [maximalIdealStalkEquiv_def, extended, Ideal.map_map, map_comp_algebraMap, ← Ideal.map_map,
    Localization.AtPrime.map_eq_maximalIdeal, maximalIdeal_eq_extended]

end MaximalIdealStalk

/-! ### 4. Nested-ideal non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness on `ℤ` for nested-ideal transitivity (`(6) ≤ (2)`), exhibiting nontrivial
base and iterated henselizations together with their canonical ring isomorphism. -/
theorem nested_span_six_le_span_two_witness :
    Ideal.span {(6 : ℤ)} ≤ Ideal.span {(2 : ℤ)} ∧
      Nontrivial (algebra (Ideal.span {(6 : ℤ)})) ∧
      Nontrivial (algebra (Ideal.span {(2 : ℤ)})) ∧
      Nonempty (algebra ((Ideal.span {(2 : ℤ)}).map
        (algebraMap ℤ (algebra (Ideal.span {(6 : ℤ)})))) ≃+*
        algebra (Ideal.span {(2 : ℤ)})) := by
  have hJI : Ideal.span {(6 : ℤ)} ≤ Ideal.span {(2 : ℤ)} :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨3, by norm_num⟩
  have h6 : Ideal.span {(6 : ℤ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact fun hu ↦ by have h1 := Int.isUnit_iff.mp hu; omega
  have h2 : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact fun hu ↦ by have h1 := Int.isUnit_iff.mp hu; omega
  exact ⟨hJI, (nontrivial_iff _).mpr h6, (nontrivial_iff _).mpr h2, ⟨nestedRingEquiv hJI⟩⟩

end Witnesses

end Henselization
