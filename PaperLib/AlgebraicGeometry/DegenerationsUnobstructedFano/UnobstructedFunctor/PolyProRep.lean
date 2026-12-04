module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.UnobstructedFunctor.Basic

/-!
# Polynomial Pro-Representable Deformation Functors

Constructs the unobstructed polynomial pro-represented deformation functor
`polyProRepFunctor W k ι : ArtinLocalAlg W k ⥤ Type (max u v z)` sending an Artinian local
augmented `W`-algebra `A` to augmented `W`-algebra homomorphisms `W[T_i]_{i ∈ ι} →ₐ[W] A`:

1. **Universal evaluation equivalence and unobstructedness**:
   Identifies `(polyProRepFunctor W k ι).obj A` with `ι → maximalIdeal A.obj.left`
   (`polyProRepObjEquiv`) and proves `IsUnobstructedFunctor (polyProRepFunctor W k ι)` for every
   index type `ι`.
2. **Schlessinger conditions and tangent space**:
   Establishes Schlessinger's conditions `(H0)`, `(H1)`, `(H2)`, `(H4)` for arbitrary `ι` (and
   `(H3)` for `[Finite ι]`) together with the canonical `k`-linear tangent isomorphism
   `polyProRepTangentLinearEquiv : TangentSpace (polyProRepFunctor W k ι) ≃ₗ[k] (ι → k)`.
3. **Formal rigidity dichotomy**:
   Proves `IsFormallyRigidFunctor (polyProRepFunctor W k ι)` when `ι` is empty and refutes formal
   rigidity whenever `ι` is nonempty (`not_isFormallyRigidFunctor_polyProRepFunctor`).

## Main declarations

- `Deformation.polyAugmentation`, `Deformation.polyProRepFunctor`,
  `Deformation.polyProRepObjEquiv`,
  `Deformation.instIsUnobstructedFunctorPolyProRepFunctor`,
  `Deformation.polyProRepTangentLinearEquiv`,
  `Deformation.instHasSchlessingerH0PolyProRepFunctor`,
  `Deformation.instHasSchlessingerH1PolyProRepFunctor`,
  `Deformation.instHasSchlessingerH2PolyProRepFunctor`,
  `Deformation.instHasSchlessingerH3PolyProRepFunctor`,
  `Deformation.instHasSchlessingerH4PolyProRepFunctor`,
  `Deformation.instIsFormallyRigidFunctorPolyProRepOfIsEmpty`,
  `Deformation.not_isFormallyRigidFunctor_polyProRepFunctor`.
-/

@[expose] public section
open CategoryTheory IsLocalRing
open scoped DualNumber
universe u v z

namespace Deformation
open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

section PolyProRep

/-- Canonical zero augmentation `MvPolynomial ι W →ₐ[W] k` sending every variable `X i` to `0`. -/
noncomputable def polyAugmentation (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]
    (ι : Type z) : MvPolynomial ι W →ₐ[W] k := MvPolynomial.aeval 0

/-- Unfolding formula for `polyAugmentation`. -/
theorem polyAugmentation_def (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]
    (ι : Type z) : polyAugmentation W k ι = MvPolynomial.aeval 0 := rfl

/-- `polyAugmentation W k ι` sends every generator `MvPolynomial.X i` to `0`. -/
@[simp, grind =] theorem polyAugmentation_apply_X (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] {ι : Type z} (i : ι) : polyAugmentation W k ι (MvPolynomial.X i) = 0 :=
  MvPolynomial.aeval_X 0 i

/-- Polynomial pro-represented functor `A ↦ {φ : W[T_i] →ₐ[W] A // π_A ∘ φ = polyAugmentation}` on
`ArtinLocalAlg W k`. -/
noncomputable def polyProRepFunctor (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]
    (ι : Type z) : ArtinLocalAlg W k ⥤ Type (max u v z) where
  obj A := {φ : MvPolynomial ι W →ₐ[W] A.obj.left //
    A.augmentation.comp φ = polyAugmentation W k ι}
  map ψ := TypeCat.ofHom fun φ ↦ ⟨ψ.hom.left.hom.comp φ.1, by
    rw [← AlgHom.comp_assoc, augmentation_comp, φ.2]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)

/-- Unfolding formula for the object values of `polyProRepFunctor`. -/
theorem polyProRepFunctor_def (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]
    (ι : Type z) (A : ArtinLocalAlg W k) : (polyProRepFunctor W k ι).obj A =
      {φ : MvPolynomial ι W →ₐ[W] A.obj.left //
        A.augmentation.comp φ = polyAugmentation W k ι} := rfl

/-- Action of `polyProRepFunctor` on morphisms by post-composition. -/
@[simp, grind =] theorem polyProRepFunctor_map_coe {W : Type u} [CommRing W] {k : Type v} [Field k]
    [Algebra W k] {ι : Type z} {A B : ArtinLocalAlg W k} (ψ : A ⟶ B)
    (φ : (polyProRepFunctor W k ι).obj A) :
    ((polyProRepFunctor W k ι).map ψ φ).1 = ψ.hom.left.hom.comp φ.1 := rfl

/-- Universal evaluation bijection `(polyProRepFunctor W k ι).obj A ≃ (ι → maximalIdeal A)`. -/
noncomputable def polyProRepObjEquiv (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]
    (ι : Type z) (A : ArtinLocalAlg W k) :
    (polyProRepFunctor W k ι).obj A ≃ (ι → maximalIdeal A.obj.left) where
  toFun φ i := ⟨φ.1 (MvPolynomial.X i), augmentation_eq_zero_iff.mp <|
    (DFunLike.congr_fun φ.2 (MvPolynomial.X i)).trans (polyAugmentation_apply_X W k i)⟩
  invFun m := ⟨MvPolynomial.aeval (fun i ↦ (m i).1), by
    apply MvPolynomial.algHom_ext; intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, polyAugmentation_apply_X]
    exact augmentation_eq_zero_iff.mpr (m i).2⟩
  left_inv φ := Subtype.ext <| by
    apply MvPolynomial.algHom_ext; intro i; exact MvPolynomial.aeval_X _ i
  right_inv m := funext fun i ↦ Subtype.ext (MvPolynomial.aeval_X _ i)

/-- Unfolding formula for `polyProRepObjEquiv` on coordinate `i`. -/
theorem polyProRepObjEquiv_def (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]
    (ι : Type z) (A : ArtinLocalAlg W k) (φ : (polyProRepFunctor W k ι).obj A) (i : ι) :
    ((polyProRepObjEquiv W k ι A φ i) : A.obj.left) = φ.1 (MvPolynomial.X i) := rfl

/-- Evaluation of `polyProRepObjEquiv` on coordinate `i` in `A.obj.left`. -/
@[simp, grind =] theorem polyProRepObjEquiv_apply_coe {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {ι : Type z} {A : ArtinLocalAlg W k}
    (φ : (polyProRepFunctor W k ι).obj A) (i : ι) :
    ((polyProRepObjEquiv W k ι A φ i) : A.obj.left) = φ.1 (MvPolynomial.X i) := rfl

/-- Evaluation of `(polyProRepObjEquiv W k ι A).symm m` on generator `MvPolynomial.X i`. -/
@[simp, grind =] theorem polyProRepObjEquiv_symm_apply_X {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {ι : Type z} {A : ArtinLocalAlg W k}
    (m : ι → maximalIdeal A.obj.left) (i : ι) :
    ((polyProRepObjEquiv W k ι A).symm m).1 (MvPolynomial.X i) = (m i : A.obj.left) :=
  MvPolynomial.aeval_X _ i

/-- Naturality of `polyProRepObjEquiv` under morphisms `ψ : A ⟶ B` in `ArtinLocalAlg W k`. -/
@[simp, grind =] theorem polyProRepObjEquiv_map {W : Type u} [CommRing W] {k : Type v} [Field k]
    [Algebra W k] {ι : Type z} {A B : ArtinLocalAlg W k} (ψ : A ⟶ B)
    (φ : (polyProRepFunctor W k ι).obj A) (i : ι) :
    ((polyProRepObjEquiv W k ι B ((polyProRepFunctor W k ι).map ψ φ) i) : B.obj.left) =
      ψ.hom.left.hom (polyProRepObjEquiv W k ι A φ i : A.obj.left) := rfl

/-- `polyProRepFunctor W k ι` is unobstructed for every index type `ι`. -/
instance instIsUnobstructedFunctorPolyProRepFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] (ι : Type z) : IsUnobstructedFunctor (polyProRepFunctor W k ι) where
  surjective_map_of_isSmallExtension {A' A} p hp y := by
    let m := polyProRepObjEquiv W k ι A y
    let m' : ι → maximalIdeal A'.obj.left := fun i ↦
      ⟨(hp.surjective (m i).1).choose, augmentation_eq_zero_iff.mp <| by
        rw [← augmentation_hom_apply p, (hp.surjective (m i).1).choose_spec]
        exact augmentation_eq_zero_iff.mpr (m i).2⟩
    refine ⟨(polyProRepObjEquiv W k ι A').symm m', (polyProRepObjEquiv W k ι A).injective ?_⟩
    funext i; apply Subtype.ext
    rw [polyProRepObjEquiv_map, polyProRepObjEquiv_apply_coe, polyProRepObjEquiv_symm_apply_X]
    exact (hp.surjective (m i).1).choose_spec

private theorem bijective_pullback_polyProRepFunctor {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {ι : Type z} {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (polyProRepFunctor W k ι) f g hg) := by
  let P := ArtinLocalAlg.pullback f g hg
  refine ⟨fun x y h ↦ (polyProRepObjEquiv W k ι P).injective (funext fun i ↦ ?_),
    fun ⟨⟨φ₁, φ₂⟩, hq⟩ ↦ ?_⟩
  · have h₁ : ((polyProRepObjEquiv W k ι P x i) : P.obj.left).1.1 =
        ((polyProRepObjEquiv W k ι P y i) : P.obj.left).1.1 := by
      have hf := congrArg (fun r ↦ (polyProRepObjEquiv W k ι A' r.1.1 i : A'.obj.left)) h
      rwa [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
        polyProRepObjEquiv_map, polyProRepObjEquiv_map, pullbackFst_hom_left_hom_apply,
        pullbackFst_hom_left_hom_apply] at hf
    have h₂ : ((polyProRepObjEquiv W k ι P x i) : P.obj.left).1.2 =
        ((polyProRepObjEquiv W k ι P y i) : P.obj.left).1.2 := by
      have hs := congrArg (fun r ↦ (polyProRepObjEquiv W k ι A'' r.1.2 i : A''.obj.left)) h
      rwa [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
        polyProRepObjEquiv_map, polyProRepObjEquiv_map, pullbackSnd_hom_left_hom_apply,
        pullbackSnd_hom_left_hom_apply] at hs
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))
  · let mP : ι → maximalIdeal P.obj.left := fun i ↦
      let zP : P.obj.left := ⟨(polyProRepObjEquiv W k ι A' φ₁ i,
        polyProRepObjEquiv W k ι A'' φ₂ i), by
        have hi := congrArg (fun r ↦ (polyProRepObjEquiv W k ι A r i : A.obj.left)) hq
        rwa [polyProRepObjEquiv_map, polyProRepObjEquiv_map] at hi⟩
      ⟨zP, augmentation_eq_zero_iff.mp <|
        ((DFunLike.congr_fun (augmentation_pullback f g hg) zP).trans
          (pullbackAugmentation_apply f g zP)).trans
          (augmentation_eq_zero_iff.mpr (polyProRepObjEquiv W k ι A' φ₁ i).2)⟩
    refine ⟨(polyProRepObjEquiv W k ι P).symm mP, Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply (polyProRepObjEquiv W k ι A').injective; funext i; apply Subtype.ext
      change (polyProRepObjEquiv W k ι A' ((polyProRepFunctor W k ι).map (pullbackFst f g hg)
        ((polyProRepObjEquiv W k ι P).symm mP)) i : A'.obj.left) = _
      rw [polyProRepObjEquiv_map, polyProRepObjEquiv_apply_coe, polyProRepObjEquiv_symm_apply_X,
        pullbackFst_hom_left_hom_apply]
    · apply (polyProRepObjEquiv W k ι A'').injective; funext i; apply Subtype.ext
      change (polyProRepObjEquiv W k ι A'' ((polyProRepFunctor W k ι).map (pullbackSnd f g hg)
        ((polyProRepObjEquiv W k ι P).symm mP)) i : A''.obj.left) = _
      rw [polyProRepObjEquiv_map, polyProRepObjEquiv_apply_coe, polyProRepObjEquiv_symm_apply_X,
        pullbackSnd_hom_left_hom_apply]

/-- `polyProRepFunctor W k ι` satisfies Schlessinger's condition `(H0)`. -/
instance instHasSchlessingerH0PolyProRepFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (ι : Type z) : HasSchlessingerH0 (polyProRepFunctor W k ι) :=
  have : Unique (maximalIdeal (residue W k).obj.left) :=
    ⟨⟨0⟩, fun x ↦ Subtype.ext <|
      (DFunLike.congr_fun augmentation_residue x.1).symm.trans (augmentation_eq_zero_iff.mpr x.2)⟩
  ⟨⟨(polyProRepObjEquiv W k ι (residue W k)).unique⟩⟩

/-- `polyProRepFunctor W k ι` satisfies Schlessinger's condition `(H1)`. -/
instance instHasSchlessingerH1PolyProRepFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (ι : Type z) : HasSchlessingerH1 (polyProRepFunctor W k ι) :=
  ⟨fun f g hg ↦ (bijective_pullback_polyProRepFunctor f g hg.surjective).2⟩

/-- `polyProRepFunctor W k ι` satisfies Schlessinger's condition `(H2)`. -/
instance instHasSchlessingerH2PolyProRepFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (ι : Type z) : HasSchlessingerH2 (polyProRepFunctor W k ι) :=
  ⟨fun A' ↦ bijective_pullback_polyProRepFunctor (toResidue A') (toResidue (dualNumbers W k)) _⟩

/-- `polyProRepFunctor W k ι` satisfies Schlessinger's condition `(H4)`. -/
instance instHasSchlessingerH4PolyProRepFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (ι : Type z) : HasSchlessingerH4 (polyProRepFunctor W k ι) :=
  ⟨fun f hf ↦ bijective_pullback_polyProRepFunctor f f hf.surjective⟩

/-- Canonical `k`-linear isomorphism `TangentSpace (polyProRepFunctor W k ι) ≃ₗ[k] (ι → k)`. -/
noncomputable def polyProRepTangentLinearEquiv (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (ι : Type z) : TangentSpace (polyProRepFunctor W k ι) ≃ₗ[k] (ι → k) :=
  let eD := maximalIdealDualNumbersEquiv W k
  let eObj := polyProRepObjEquiv W k ι (dualNumbers W k)
  LinearEquiv.ofBijective
    { toFun := fun v i ↦ eD (eObj v.val i)
      map_add' := fun u v ↦ funext fun i ↦ by
        let z := (TangentSpace.pullbackEquiv (polyProRepFunctor W k ι)).symm (u, v)
        have hspec := (TangentSpace.pullbackEquiv (polyProRepFunctor W k ι)).apply_symm_apply (u, v)
        have hu : (polyProRepFunctor W k ι).map (pullbackFst _ _ _) z = u.val :=
          congrArg (fun p ↦ p.1.val) hspec
        have hv : (polyProRepFunctor W k ι).map (pullbackSnd _ _ _) z = v.val :=
          congrArg (fun p ↦ p.2.val) hspec
        let zm := polyProRepObjEquiv W k ι _ z i
        have hu1 : (zm.1.1.1 : k[ε]) = ((eObj u.val i).1 : k[ε]) := by
          have h := congrArg (fun φ ↦ ((eObj φ i).1 : k[ε])) hu
          rwa [polyProRepObjEquiv_map, pullbackFst_hom_left_hom_apply] at h
        have hv1 : (zm.1.1.2 : k[ε]) = ((eObj v.val i).1 : k[ε]) := by
          have h := congrArg (fun φ ↦ ((eObj φ i).1 : k[ε])) hv
          rwa [polyProRepObjEquiv_map, pullbackSnd_hom_left_hom_apply] at h
        change TrivSqZeroExt.snd (R := k) (M := k) ((eObj (u + v).val i).1 : k[ε]) =
          TrivSqZeroExt.snd ((eObj u.val i).1 : k[ε]) + TrivSqZeroExt.snd ((eObj v.val i).1 : k[ε])
        rw [TangentSpace.add_val_of_map (polyProRepFunctor W k ι) hu hv, polyProRepObjEquiv_map,
          addDualNumbers_hom_left_hom_apply W k zm.1, hu1, hv1]; exact zero_add _
      map_smul' := fun c v ↦ funext fun i ↦ by
        have hsc := scaleDualNumbers_hom_left_hom_apply W c (eObj v.val i).1
        change TrivSqZeroExt.snd (R := k) (M := k)
          ((eObj ((polyProRepFunctor W k ι).map (scaleDualNumbers W c) v.val) i).1 : k[ε]) =
          c • TrivSqZeroExt.snd ((eObj v.val i).1 : k[ε])
        rw [polyProRepObjEquiv_map]
        exact (congrArg (TrivSqZeroExt.snd (R := k) (M := k)) hsc).trans
          (TrivSqZeroExt.snd_map _ _) }
    ⟨fun x y h ↦ TangentSpace.ext <| eObj.injective <| funext fun i ↦ eD.injective (congrFun h i),
     fun f ↦ ⟨⟨eObj.symm fun i ↦ eD.symm (f i)⟩, funext fun i ↦ by
       change eD (eObj (eObj.symm fun j ↦ eD.symm (f j)) i) = f i
       rw [eObj.apply_symm_apply, eD.apply_symm_apply]⟩⟩

/-- Unfolding formula for `polyProRepTangentLinearEquiv` on coordinate `i`. -/
theorem polyProRepTangentLinearEquiv_def (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (ι : Type z) (v : TangentSpace (polyProRepFunctor W k ι)) (i : ι) :
    polyProRepTangentLinearEquiv W k ι v i =
      maximalIdealDualNumbersEquiv W k (polyProRepObjEquiv W k ι (dualNumbers W k) v.val i) := rfl

/-- Evaluation of `polyProRepTangentLinearEquiv` as the `ε`-coefficient at `MvPolynomial.X i`. -/
@[simp, grind =] theorem polyProRepTangentLinearEquiv_apply {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {ι : Type z} (v : TangentSpace (polyProRepFunctor W k ι)) (i : ι) :
    polyProRepTangentLinearEquiv W k ι v i =
      TrivSqZeroExt.snd (R := k) (M := k) (v.val.1 (MvPolynomial.X i)) := rfl

/-- When `ι` is finite, `polyProRepFunctor W k ι` satisfies Schlessinger's condition `(H3)`. -/
instance instHasSchlessingerH3PolyProRepFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (ι : Type z) [Finite ι] : HasSchlessingerH3 (polyProRepFunctor W k ι) :=
  { finite_tangentSpace := Module.Finite.equiv (polyProRepTangentLinearEquiv W k ι).symm }

/-- When `ι` is empty, `polyProRepFunctor W k ι` is formally rigid. -/
instance instIsFormallyRigidFunctorPolyProRepOfIsEmpty (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] (ι : Type z) [IsEmpty ι] :
    IsFormallyRigidFunctor (polyProRepFunctor W k ι) :=
  ⟨fun A ↦ (polyProRepObjEquiv W k ι A).subsingleton⟩

/-- For any nonempty index type `ι`, `polyProRepFunctor W k ι` is not formally rigid. -/
theorem not_isFormallyRigidFunctor_polyProRepFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] (ι : Type z) [Nonempty ι] :
    ¬ IsFormallyRigidFunctor (polyProRepFunctor W k ι) := by
  rw [isFormallyRigidFunctor_iff_subsingleton_tangentSpace]; intro hsub
  have hfun : Subsingleton (ι → k) := (polyProRepTangentLinearEquiv W k ι).symm.toEquiv.subsingleton
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact one_ne_zero (congrFun (hfun.elim (fun _ ↦ (1 : k)) (fun _ ↦ 0)) i₀)

end PolyProRep
end Deformation
