module

public import PaperLib.AlgebraicGeometry.DeformationTheory.ObstructionTheory

import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.UnobstructedFunctor.Basic

/-!
# Obstructed Truncated and Coordinate-Axes Cross-Germ Functors

Constructs two pro-representable sharpness witnesses over a field `k` satisfying Schlessinger's
conditions `(H0)`–`(H4)` yet failing unobstructedness along `cubeAlgToDualNumbers k k`:

1. **Augmented dual-number functor `dualNumbersAugHomFunctor k`**:
   Sends `A : ArtinLocalAlg k k` to augmented `k`-algebra homomorphisms `k[ε] →ₐ[k] A`, naturally
   isomorphic (`dualNumbersAugHomNatIso`) to `sqZeroMaxIdealDefFunctor k k`, with one-dimensional
   tangent space (`dualNumbersAugHomTangentLinearEquiv`) and non-surjective transition map along
   `cubeAlgToDualNumbers k k` (`not_isUnobstructedFunctor_dualNumbersAugHomFunctor`).
2. **Coordinate-axes cross-germ functor `crossGermFunctor k`**:
   Sends `A : ArtinLocalAlg k k` to augmented `k`-algebra homomorphisms
   `k[S₁, S₂] ⧸ (S₁ S₂) →ₐ[k] A`, naturally isomorphic (`crossGermNatIso`) to
   `crossMaxIdealDefFunctor k` (`A ↦ {(a₁, a₂) ∈ 𝔪_A × 𝔪_A // a₁ * a₂ = 0}`), satisfying
   `(H0)`–`(H4)` with two-dimensional tangent space (`crossGermTangentLinearEquiv`,
   `finrank_tangentSpace_crossGermFunctor`) while the diagonal first-order deformation
   `crossGermDiagDualNumbers k` has no lift to `k[X]/(X³)`
   (`not_exists_lift_cubeAlgToDualNumbers_crossGermDiag`,
   `not_isUnobstructedFunctor_crossGermFunctor`).

## Main declarations

- `Deformation.dualNumbersAugHomFunctor`, `Deformation.dualNumbersAugHomObjEquiv`,
  `Deformation.dualNumbersAugHomNatIso`,
  `Deformation.dualNumbersAugHomTangentLinearEquiv`,
  `Deformation.not_surjective_map_cubeAlgToDualNumbers_dualNumbersAugHom`,
  `Deformation.not_isUnobstructedFunctor_dualNumbersAugHomFunctor`.
- `Deformation.crossGermIdeal`, `Deformation.CrossGermAlg`,
  `Deformation.crossGermAugmentation`, `Deformation.crossGermFunctor`,
  `Deformation.crossMaxIdealDefFunctor`, `Deformation.crossGermObjEquiv`,
  `Deformation.crossGermNatIso`, `Deformation.crossGermTangentLinearEquiv`,
  `Deformation.finrank_tangentSpace_crossGermFunctor`,
  `Deformation.crossGermDiagDualNumbers`,
  `Deformation.not_exists_lift_cubeAlgToDualNumbers_crossGermDiag`,
  `Deformation.not_surjective_map_cubeAlgToDualNumbers_crossGermFunctor`,
  `Deformation.not_isUnobstructedFunctor_crossGermFunctor`.
-/

@[expose] public section
open CategoryTheory IsLocalRing
open scoped Polynomial DualNumber
universe u v

namespace Deformation
open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

section ObstructedGerms

/-- Functor `h_sq : ArtinLocalAlg k k ⥤ Type u` represented by augmented `k`-algebra homomorphisms
out of the dual numbers `k[ε]`. -/
def dualNumbersAugHomFunctor (k : Type u) [Field k] : ArtinLocalAlg k k ⥤ Type u where
  obj A := {φ : k[ε] →ₐ[k] A.obj.left // A.augmentation.comp φ = (dualNumbers k k).augmentation}
  map ψ := TypeCat.ofHom fun φ ↦ ⟨ψ.hom.left.hom.comp φ.1, by
    rw [← AlgHom.comp_assoc, augmentation_comp, φ.2]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)

/-- Unfolding formula for the object values of `dualNumbersAugHomFunctor`. -/
theorem dualNumbersAugHomFunctor_def (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (dualNumbersAugHomFunctor k).obj A =
      {φ : k[ε] →ₐ[k] A.obj.left // A.augmentation.comp φ = (dualNumbers k k).augmentation} := rfl

/-- Action of `dualNumbersAugHomFunctor` on morphisms by post-composition. -/
@[simp, grind =] theorem dualNumbersAugHomFunctor_map_coe {k : Type u} [Field k]
    {A B : ArtinLocalAlg k k} (ψ : A ⟶ B) (φ : (dualNumbersAugHomFunctor k).obj A) :
    ((dualNumbersAugHomFunctor k).map ψ φ).1 = ψ.hom.left.hom.comp φ.1 := rfl

/-- Universal evaluation bijection `(dualNumbersAugHomFunctor k).obj A ≃ {a ∈ 𝔪_A // a * a = 0}`. -/
noncomputable def dualNumbersAugHomObjEquiv (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (dualNumbersAugHomFunctor k).obj A ≃ (sqZeroMaxIdealDefFunctor k k).obj A where
  toFun φ := ⟨φ.1 DualNumber.eps,
    augmentation_eq_zero_iff.mp <| (DFunLike.congr_fun φ.2 DualNumber.eps).trans <|
      (DFunLike.congr_fun augmentation_dualNumbers (DualNumber.eps : k[ε])).trans
        (TrivSqZeroExt.fst_inr k 1),
    by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]⟩
  invFun a := ⟨DualNumber.lift ⟨(Algebra.ofId k A.obj.left, a.1), a.2.2, fun _ ↦ mul_comm _ _⟩, by
    apply DualNumber.algHom_ext
    rw [AlgHom.comp_apply, DualNumber.lift_apply_eps, augmentation_eq_zero_iff.mpr a.2.1]
    exact ((DFunLike.congr_fun augmentation_dualNumbers (DualNumber.eps : k[ε])).trans
      (TrivSqZeroExt.fst_inr k 1)).symm⟩
  left_inv φ := Subtype.ext <| by apply DualNumber.algHom_ext; exact DualNumber.lift_apply_eps _
  right_inv a := Subtype.ext (DualNumber.lift_apply_eps _)

/-- Unfolding formula for `dualNumbersAugHomObjEquiv`. -/
theorem dualNumbersAugHomObjEquiv_def (k : Type u) [Field k] (A : ArtinLocalAlg k k)
    (φ : (dualNumbersAugHomFunctor k).obj A) :
    (dualNumbersAugHomObjEquiv k A φ).1 = φ.1 DualNumber.eps := rfl

/-- Evaluation of `dualNumbersAugHomObjEquiv` in `A.obj.left`. -/
@[simp, grind =] theorem dualNumbersAugHomObjEquiv_apply_coe {k : Type u} [Field k]
    {A : ArtinLocalAlg k k} (φ : (dualNumbersAugHomFunctor k).obj A) :
    (dualNumbersAugHomObjEquiv k A φ).1 = φ.1 DualNumber.eps := rfl

/-- Evaluation of `(dualNumbersAugHomObjEquiv k A).symm a` on `DualNumber.eps`. -/
@[simp, grind =] theorem dualNumbersAugHomObjEquiv_symm_apply_eps {k : Type u} [Field k]
    {A : ArtinLocalAlg k k} (a : (sqZeroMaxIdealDefFunctor k k).obj A) :
    ((dualNumbersAugHomObjEquiv k A).symm a).1 DualNumber.eps = a.1 := DualNumber.lift_apply_eps _

/-- Natural isomorphism `dualNumbersAugHomFunctor k ≅ sqZeroMaxIdealDefFunctor k k`. -/
noncomputable def dualNumbersAugHomNatIso (k : Type u) [Field k] :
    dualNumbersAugHomFunctor k ≅ sqZeroMaxIdealDefFunctor k k :=
  NatIso.ofComponents (fun A ↦ (dualNumbersAugHomObjEquiv k A).toIso) fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- Unfolding formula for the component isomorphism of `dualNumbersAugHomNatIso`. -/
theorem dualNumbersAugHomNatIso_def (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (dualNumbersAugHomNatIso k).app A = (dualNumbersAugHomObjEquiv k A).toIso := rfl

/-- Forward component of `dualNumbersAugHomNatIso` at `A`. -/
@[simp, grind =] theorem dualNumbersAugHomNatIso_hom_app {k : Type u} [Field k]
    (A : ArtinLocalAlg k k) (φ : (dualNumbersAugHomFunctor k).obj A) :
    (dualNumbersAugHomNatIso k).hom.app A φ = dualNumbersAugHomObjEquiv k A φ := rfl

/-- Inverse component of `dualNumbersAugHomNatIso` at `A`. -/
@[simp, grind =] theorem dualNumbersAugHomNatIso_inv_app {k : Type u} [Field k]
    (A : ArtinLocalAlg k k) (a : (sqZeroMaxIdealDefFunctor k k).obj A) :
    (dualNumbersAugHomNatIso k).inv.app A a = (dualNumbersAugHomObjEquiv k A).symm a := rfl

/-- `dualNumbersAugHomFunctor k` satisfies `(H0)`. -/
instance instHasSchlessingerH0DualNumbersAugHomFunctor (k : Type u) [Field k] :
    HasSchlessingerH0 (dualNumbersAugHomFunctor k) :=
  have := (HasSchlessingerH0.nonempty_unique_residue (F := sqZeroMaxIdealDefFunctor k k)).some
  ⟨⟨(dualNumbersAugHomObjEquiv k (residue k k)).unique⟩⟩

/-- `dualNumbersAugHomFunctor k` satisfies `(H1)`. -/
instance instHasSchlessingerH1DualNumbersAugHomFunctor (k : Type u) [Field k] :
    HasSchlessingerH1 (dualNumbersAugHomFunctor k) :=
  ⟨fun f g hg ↦ (bijective_schlessingerPullbackMap_of_iso (dualNumbersAugHomNatIso k).symm f g
    hg.surjective ⟨fun x y h ↦ by
      have h₁ : x.1.1.1 = y.1.1.1 := by
        have hf := congrArg (fun r ↦ r.1.1.1) h
        rwa [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
          sqZeroMaxIdealDefFunctor_map_coe, sqZeroMaxIdealDefFunctor_map_coe,
          pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf
      have h₂ : x.1.1.2 = y.1.1.2 := by
        have hs := congrArg (fun r ↦ r.1.2.1) h
        rwa [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
          sqZeroMaxIdealDefFunctor_map_coe, sqZeroMaxIdealDefFunctor_map_coe,
          pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs
      exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂)),
      HasSchlessingerH1.surjective_pullback_of_isSmallExtension f g hg⟩).2⟩

/-- `dualNumbersAugHomFunctor k` satisfies `(H2)`. -/
instance instHasSchlessingerH2DualNumbersAugHomFunctor (k : Type u) [Field k] :
    HasSchlessingerH2 (dualNumbersAugHomFunctor k) :=
  ⟨fun A' ↦ bijective_schlessingerPullbackMap_of_iso (dualNumbersAugHomNatIso k).symm
    (toResidue A') (toResidue (dualNumbers k k)) _
    (HasSchlessingerH2.bijective_pullback_dualNumbers A')⟩

/-- `dualNumbersAugHomFunctor k` satisfies `(H4)`. -/
instance instHasSchlessingerH4DualNumbersAugHomFunctor (k : Type u) [Field k] :
    HasSchlessingerH4 (dualNumbersAugHomFunctor k) :=
  ⟨fun f hf ↦ bijective_schlessingerPullbackMap_of_iso (dualNumbersAugHomNatIso k).symm f f
    hf.surjective (HasSchlessingerH4.bijective_pullback_self_of_isSmallExtension f hf)⟩

/-- Canonical `k`-linear isomorphism `TangentSpace (dualNumbersAugHomFunctor k) ≃ₗ[k] k`. -/
noncomputable def dualNumbersAugHomTangentLinearEquiv (k : Type u) [Field k] :
    TangentSpace (dualNumbersAugHomFunctor k) ≃ₗ[k] k :=
  (TangentSpace.mapLinearEquiv (dualNumbersAugHomNatIso k)).trans
    (sqZeroMaxIdealTangentLinearEquiv k k)

/-- Unfolding formula for `dualNumbersAugHomTangentLinearEquiv`. -/
theorem dualNumbersAugHomTangentLinearEquiv_def (k : Type u) [Field k]
    (v : TangentSpace (dualNumbersAugHomFunctor k)) : dualNumbersAugHomTangentLinearEquiv k v =
      sqZeroMaxIdealTangentLinearEquiv k k
        (TangentSpace.mapLinearEquiv (dualNumbersAugHomNatIso k) v) := rfl

/-- Evaluation of `dualNumbersAugHomTangentLinearEquiv` as the `ε`-coefficient at
`DualNumber.eps`. -/
@[simp, grind =] theorem dualNumbersAugHomTangentLinearEquiv_apply {k : Type u} [Field k]
    (v : TangentSpace (dualNumbersAugHomFunctor k)) :
    dualNumbersAugHomTangentLinearEquiv k v =
      TrivSqZeroExt.snd (R := k) (M := k) (v.val.1 DualNumber.eps) := rfl

/-- `dualNumbersAugHomFunctor k` satisfies `(H3)`. -/
instance instHasSchlessingerH3DualNumbersAugHomFunctor (k : Type u) [Field k] :
    HasSchlessingerH3 (dualNumbersAugHomFunctor k) :=
  { finite_tangentSpace := Module.Finite.equiv (dualNumbersAugHomTangentLinearEquiv k).symm }

/-- `dualNumbersAugHomFunctor k` fails surjectivity along `cubeAlgToDualNumbers k k`. -/
theorem not_surjective_map_cubeAlgToDualNumbers_dualNumbersAugHom (k : Type u) [Field k] :
    ¬ Function.Surjective ((dualNumbersAugHomFunctor k).map (cubeAlgToDualNumbers k k)) := by
  intro hsurj
  obtain ⟨φ', hφ'⟩ := hsurj
    ((dualNumbersAugHomObjEquiv k (dualNumbers k k)).symm (sqZeroMaxIdealDualNumbersEps k k))
  apply not_exists_map_cubeAlgToDualNumbers_eq_eps k k
  refine ⟨dualNumbersAugHomObjEquiv k (cubeAlg k k) φ', ?_⟩
  have hnat := NatTrans.naturality_apply (dualNumbersAugHomNatIso k).hom (cubeAlgToDualNumbers k k)
    φ'
  rw [dualNumbersAugHomNatIso_hom_app, dualNumbersAugHomNatIso_hom_app, hφ'] at hnat
  exact hnat.symm.trans ((dualNumbersAugHomObjEquiv k (dualNumbers k k)).apply_symm_apply _)

/-- `dualNumbersAugHomFunctor k` is obstructed (fails `IsUnobstructedFunctor`). -/
theorem not_isUnobstructedFunctor_dualNumbersAugHomFunctor (k : Type u) [Field k] :
    ¬ IsUnobstructedFunctor (dualNumbersAugHomFunctor k) :=
  fun h ↦ not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor k k
    ((isUnobstructedFunctor_congr (dualNumbersAugHomNatIso k)).mp h)

/-- Cross-germ ideal `(S₁ S₂) ⊆ k[S₁, S₂]` cutting out the coordinate axes. -/
noncomputable def crossGermIdeal (k : Type u) [CommRing k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}

/-- Unfolding formula for `crossGermIdeal`. -/
theorem crossGermIdeal_def (k : Type u) [CommRing k] :
    crossGermIdeal k = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := rfl

/-- Coordinate-axes cross-germ `k`-algebra `k[S₁, S₂] ⧸ (S₁ S₂)`. -/
abbrev CrossGermAlg (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ crossGermIdeal k

/-- Zero augmentation `CrossGermAlg k →ₐ[k] k` sending both generators `S₁, S₂` to `0`. -/
noncomputable def crossGermAugmentation (k : Type u) [CommRing k] : CrossGermAlg k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (crossGermIdeal k) (MvPolynomial.aeval 0) fun p hp ↦ by
    rw [crossGermIdeal_def, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; simp

/-- Unfolding formula for `crossGermAugmentation` on a quotient class. -/
theorem crossGermAugmentation_def (k : Type u) [CommRing k] (f : MvPolynomial (Fin 2) k) :
    crossGermAugmentation k (Ideal.Quotient.mk (crossGermIdeal k) f) = MvPolynomial.aeval 0 f :=
  rfl

/-- `crossGermAugmentation k` sends the quotient class of each generator `MvPolynomial.X i` to
`0`. -/
@[simp, grind =] theorem crossGermAugmentation_mk_X {k : Type u} [CommRing k] (i : Fin 2) :
    crossGermAugmentation k (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X i)) = 0 :=
  MvPolynomial.aeval_X 0 i

/-- Coordinate-axes cross-germ functor `h_cross : ArtinLocalAlg k k ⥤ Type u` sending `A` to
augmented `k`-algebra homomorphisms `CrossGermAlg k →ₐ[k] A`. -/
noncomputable def crossGermFunctor (k : Type u) [Field k] : ArtinLocalAlg k k ⥤ Type u where
  obj A := {φ : CrossGermAlg k →ₐ[k] A.obj.left //
    A.augmentation.comp φ = crossGermAugmentation k}
  map ψ := TypeCat.ofHom fun φ ↦ ⟨ψ.hom.left.hom.comp φ.1, by
    rw [← AlgHom.comp_assoc, augmentation_comp, φ.2]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)

/-- Unfolding formula for the object values of `crossGermFunctor`. -/
theorem crossGermFunctor_def (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (crossGermFunctor k).obj A =
      {φ : CrossGermAlg k →ₐ[k] A.obj.left //
        A.augmentation.comp φ = crossGermAugmentation k} := rfl

/-- Action of `crossGermFunctor` on morphisms by post-composition. -/
@[simp, grind =] theorem crossGermFunctor_map_coe {k : Type u} [Field k] {A B : ArtinLocalAlg k k}
    (ψ : A ⟶ B) (φ : (crossGermFunctor k).obj A) :
    ((crossGermFunctor k).map ψ φ).1 = ψ.hom.left.hom.comp φ.1 := rfl

/-- Maximal-ideal cross-germ functor `A ↦ {(a₁, a₂) ∈ 𝔪_A × 𝔪_A // a₁ * a₂ = 0}` on
`ArtinLocalAlg k k`. -/
def crossMaxIdealDefFunctor (k : Type u) [Field k] : ArtinLocalAlg k k ⥤ Type u where
  obj A := {p : maximalIdeal A.obj.left × maximalIdeal A.obj.left // p.1.1 * p.2.1 = 0}
  map ψ := TypeCat.ofHom fun p ↦ ⟨(⟨ψ.hom.left.hom p.1.1.1, augmentation_eq_zero_iff.mp <|
      (augmentation_hom_apply ψ p.1.1.1).trans (augmentation_eq_zero_iff.mpr p.1.1.2)⟩,
    ⟨ψ.hom.left.hom p.1.2.1, augmentation_eq_zero_iff.mp <|
      (augmentation_hom_apply ψ p.1.2.1).trans (augmentation_eq_zero_iff.mpr p.1.2.2)⟩),
    by change ψ.hom.left.hom p.1.1.1 * ψ.hom.left.hom p.1.2.1 = 0; rw [← map_mul, p.2, map_zero]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl rfl)

/-- Unfolding formula for the object values of `crossMaxIdealDefFunctor`. -/
theorem crossMaxIdealDefFunctor_def (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (crossMaxIdealDefFunctor k).obj A =
      {p : maximalIdeal A.obj.left × maximalIdeal A.obj.left // p.1.1 * p.2.1 = 0} := rfl

/-- Action of `crossMaxIdealDefFunctor` on morphisms in the first coordinate. -/
@[simp, grind =] theorem crossMaxIdealDefFunctor_map_fst_coe {k : Type u} [Field k]
    {A B : ArtinLocalAlg k k} (ψ : A ⟶ B) (p : (crossMaxIdealDefFunctor k).obj A) :
    (((crossMaxIdealDefFunctor k).map ψ p).1.1 : B.obj.left) = ψ.hom.left.hom p.1.1.1 := rfl

/-- Action of `crossMaxIdealDefFunctor` on morphisms in the second coordinate. -/
@[simp, grind =] theorem crossMaxIdealDefFunctor_map_snd_coe {k : Type u} [Field k]
    {A B : ArtinLocalAlg k k} (ψ : A ⟶ B) (p : (crossMaxIdealDefFunctor k).obj A) :
    (((crossMaxIdealDefFunctor k).map ψ p).1.2 : B.obj.left) = ψ.hom.left.hom p.1.2.1 := rfl

/-- Universal evaluation bijection
`(crossGermFunctor k).obj A ≃ (crossMaxIdealDefFunctor k).obj A`. -/
noncomputable def crossGermObjEquiv (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (crossGermFunctor k).obj A ≃ (crossMaxIdealDefFunctor k).obj A where
  toFun φ :=
    let φSub : {ψ : CrossGermAlg k →ₐ[k] A.obj.left //
      A.augmentation.comp ψ = crossGermAugmentation k} := φ
    let q := Ideal.Quotient.mkₐ k (crossGermIdeal k)
    ⟨(⟨φSub.1 (q (MvPolynomial.X 0)), augmentation_eq_zero_iff.mp <|
        (DFunLike.congr_fun φSub.2 (q (MvPolynomial.X 0))).trans (crossGermAugmentation_mk_X 0)⟩,
      ⟨φSub.1 (q (MvPolynomial.X 1)), augmentation_eq_zero_iff.mp <|
        (DFunLike.congr_fun φSub.2 (q (MvPolynomial.X 1))).trans (crossGermAugmentation_mk_X 1)⟩),
      by
        change φSub.1 (q (MvPolynomial.X 0)) * φSub.1 (q (MvPolynomial.X 1)) = 0
        rw [← map_mul, ← map_mul]
        have h0 : q (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
        rw [h0, map_zero]⟩
  invFun p :=
    let pPair : {q : maximalIdeal A.obj.left × maximalIdeal A.obj.left // q.1.1 * q.2.1 = 0} := p
    let ev : MvPolynomial (Fin 2) k →ₐ[k] A.obj.left :=
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then pPair.1.1.1 else pPair.1.2.1)
    have hker : ∀ f ∈ crossGermIdeal k, ev f = 0 := fun f hf ↦ by
      rw [crossGermIdeal_def, Ideal.mem_span_singleton] at hf; obtain ⟨g, rfl⟩ := hf
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      change (pPair.1.1.1 * pPair.1.2.1) * ev g = 0; rw [pPair.2, zero_mul]
    ⟨Ideal.Quotient.liftₐ (crossGermIdeal k) ev hker, by
      apply AlgHom.ext; refine Quot.ind fun f ↦ ?_
      change (A.augmentation.comp ev) f = MvPolynomial.aeval 0 f
      refine DFunLike.congr_fun ?_ f
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply]
      split_ifs
      · exact augmentation_eq_zero_iff.mpr pPair.1.1.2
      · exact augmentation_eq_zero_iff.mpr pPair.1.2.2⟩
  left_inv φ := Subtype.ext <| by
    let φSub : {ψ : CrossGermAlg k →ₐ[k] A.obj.left //
      A.augmentation.comp ψ = crossGermAugmentation k} := φ
    apply AlgHom.ext; refine Quot.ind fun f ↦ ?_
    let q := Ideal.Quotient.mkₐ k (crossGermIdeal k)
    change MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then φSub.1 (q (MvPolynomial.X 0))
      else φSub.1 (q (MvPolynomial.X 1))) f = (φSub.1.comp q) f
    refine DFunLike.congr_fun ?_ f; apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
  right_inv p := by
    let pPair : {q : maximalIdeal A.obj.left × maximalIdeal A.obj.left // q.1.1 * q.2.1 = 0} := p
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · exact MvPolynomial.aeval_X (fun i : Fin 2 ↦ if i = 0 then pPair.1.1.1 else pPair.1.2.1) 0
    · exact MvPolynomial.aeval_X (fun i : Fin 2 ↦ if i = 0 then pPair.1.1.1 else pPair.1.2.1) 1

/-- Unfolding formula for the pair of underlying values of `crossGermObjEquiv`. -/
theorem crossGermObjEquiv_def (k : Type u) [Field k] (A : ArtinLocalAlg k k)
    (φ : (crossGermFunctor k).obj A) :
    ((crossGermObjEquiv k A φ).1.1.1, (crossGermObjEquiv k A φ).1.2.1) =
      (φ.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 0)),
       φ.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 1))) := rfl

/-- First coordinate of `crossGermObjEquiv k A φ` in `A.obj.left`. -/
@[simp, grind =] theorem crossGermObjEquiv_apply_fst_coe {k : Type u} [Field k]
    {A : ArtinLocalAlg k k} (φ : (crossGermFunctor k).obj A) :
    ((crossGermObjEquiv k A φ).1.1 : A.obj.left) =
      φ.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 0)) := rfl

/-- Second coordinate of `crossGermObjEquiv k A φ` in `A.obj.left`. -/
@[simp, grind =] theorem crossGermObjEquiv_apply_snd_coe {k : Type u} [Field k]
    {A : ArtinLocalAlg k k} (φ : (crossGermFunctor k).obj A) :
    ((crossGermObjEquiv k A φ).1.2 : A.obj.left) =
      φ.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 1)) := rfl

/-- Natural isomorphism `crossGermFunctor k ≅ crossMaxIdealDefFunctor k`. -/
noncomputable def crossGermNatIso (k : Type u) [Field k] :
    crossGermFunctor k ≅ crossMaxIdealDefFunctor k :=
  NatIso.ofComponents (fun A ↦ (crossGermObjEquiv k A).toIso) fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl rfl)

/-- Unfolding formula for the component isomorphism of `crossGermNatIso`. -/
theorem crossGermNatIso_def (k : Type u) [Field k] (A : ArtinLocalAlg k k) :
    (crossGermNatIso k).app A = (crossGermObjEquiv k A).toIso := rfl

/-- Forward component of `crossGermNatIso` at `A`. -/
@[simp, grind =] theorem crossGermNatIso_hom_app {k : Type u} [Field k] (A : ArtinLocalAlg k k)
    (φ : (crossGermFunctor k).obj A) :
    (crossGermNatIso k).hom.app A φ = crossGermObjEquiv k A φ := rfl

/-- Inverse component of `crossGermNatIso` at `A`. -/
@[simp, grind =] theorem crossGermNatIso_inv_app {k : Type u} [Field k] (A : ArtinLocalAlg k k)
    (p : (crossMaxIdealDefFunctor k).obj A) :
    (crossGermNatIso k).inv.app A p = (crossGermObjEquiv k A).symm p := rfl

private theorem bijective_pullback_crossMaxIdealDefFunctor {k : Type u} [Field k]
    {A' A'' A : ArtinLocalAlg k k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (crossMaxIdealDefFunctor k) f g hg) := by
  let P := ArtinLocalAlg.pullback f g hg
  refine ⟨fun x y h ↦ ?_, fun ⟨⟨p₁, p₂⟩, hq⟩ ↦ ?_⟩
  · have h11 : x.1.1.1.1.1 = y.1.1.1.1.1 := by
      have hf := congrArg (fun r ↦ (r.1.1.1.1 : A'.obj.left)) h
      rwa [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
        crossMaxIdealDefFunctor_map_fst_coe, crossMaxIdealDefFunctor_map_fst_coe,
        pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf
    have h12 : x.1.1.1.1.2 = y.1.1.1.1.2 := by
      have hs := congrArg (fun r ↦ (r.1.2.1.1 : A''.obj.left)) h
      rwa [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
        crossMaxIdealDefFunctor_map_fst_coe, crossMaxIdealDefFunctor_map_fst_coe,
        pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs
    have h21 : x.1.2.1.1.1 = y.1.2.1.1.1 := by
      have hf := congrArg (fun r ↦ (r.1.1.1.2 : A'.obj.left)) h
      rwa [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
        crossMaxIdealDefFunctor_map_snd_coe, crossMaxIdealDefFunctor_map_snd_coe,
        pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at hf
    have h22 : x.1.2.1.1.2 = y.1.2.1.1.2 := by
      have hs := congrArg (fun r ↦ (r.1.2.1.2 : A''.obj.left)) h
      rwa [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
        crossMaxIdealDefFunctor_map_snd_coe, crossMaxIdealDefFunctor_map_snd_coe,
        pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at hs
    exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (Prod.ext h11 h12)))
      (Subtype.ext (Subtype.ext (Prod.ext h21 h22))))
  · have hq₁ : f.hom.left.hom p₁.1.1.1 = g.hom.left.hom p₂.1.1.1 := by
      have h₁ := congrArg (fun r : (crossMaxIdealDefFunctor k).obj A ↦ (r.1.1 : A.obj.left)) hq
      rwa [crossMaxIdealDefFunctor_map_fst_coe, crossMaxIdealDefFunctor_map_fst_coe] at h₁
    have hq₂ : f.hom.left.hom p₁.1.2.1 = g.hom.left.hom p₂.1.2.1 := by
      have h₂ := congrArg (fun r : (crossMaxIdealDefFunctor k).obj A ↦ (r.1.2 : A.obj.left)) hq
      rwa [crossMaxIdealDefFunctor_map_snd_coe, crossMaxIdealDefFunctor_map_snd_coe] at h₂
    let z₁ : P.obj.left := ⟨(p₁.1.1.1, p₂.1.1.1), hq₁⟩
    let z₂ : P.obj.left := ⟨(p₁.1.2.1, p₂.1.2.1), hq₂⟩
    have hz₁ : z₁ ∈ maximalIdeal P.obj.left := augmentation_eq_zero_iff.mp <|
      ((DFunLike.congr_fun (augmentation_pullback f g hg) z₁).trans
        (pullbackAugmentation_apply f g z₁)).trans (augmentation_eq_zero_iff.mpr p₁.1.1.2)
    have hz₂ : z₂ ∈ maximalIdeal P.obj.left := augmentation_eq_zero_iff.mp <|
      ((DFunLike.congr_fun (augmentation_pullback f g hg) z₂).trans
        (pullbackAugmentation_apply f g z₂)).trans (augmentation_eq_zero_iff.mpr p₁.1.2.2)
    refine ⟨⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), Subtype.ext (Prod.ext p₁.2 p₂.2)⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Subtype.ext (Prod.ext (Subtype.ext (pullbackFst_hom_left_hom_apply f g hg z₁))
        (Subtype.ext (pullbackFst_hom_left_hom_apply f g hg z₂)))
    · exact Subtype.ext (Prod.ext (Subtype.ext (pullbackSnd_hom_left_hom_apply f g hg z₁))
        (Subtype.ext (pullbackSnd_hom_left_hom_apply f g hg z₂)))

/-- `crossMaxIdealDefFunctor k` satisfies `(H0)`. -/
instance instHasSchlessingerH0CrossMaxIdealDefFunctor (k : Type u) [Field k] :
    HasSchlessingerH0 (crossMaxIdealDefFunctor k) :=
  have h0 : ∀ x : maximalIdeal (residue k k).obj.left, x = 0 := fun x ↦ Subtype.ext <|
    (DFunLike.congr_fun augmentation_residue x.1).symm.trans (augmentation_eq_zero_iff.mpr x.2)
  ⟨⟨⟨⟨(0, 0), mul_zero 0⟩, fun p ↦ Subtype.ext (Prod.ext (h0 p.1.1) (h0 p.1.2))⟩⟩⟩

/-- `crossMaxIdealDefFunctor k` satisfies `(H2)`. -/
instance instHasSchlessingerH2CrossMaxIdealDefFunctor (k : Type u) [Field k] :
    HasSchlessingerH2 (crossMaxIdealDefFunctor k) :=
  ⟨fun A' ↦ bijective_pullback_crossMaxIdealDefFunctor (toResidue A')
    (toResidue (dualNumbers k k)) _⟩

/-- `crossGermFunctor k` satisfies `(H0)`. -/
instance instHasSchlessingerH0CrossGermFunctor (k : Type u) [Field k] :
    HasSchlessingerH0 (crossGermFunctor k) :=
  have := (HasSchlessingerH0.nonempty_unique_residue (F := crossMaxIdealDefFunctor k)).some
  ⟨⟨(crossGermObjEquiv k (residue k k)).unique⟩⟩

/-- `crossGermFunctor k` satisfies `(H1)`. -/
instance instHasSchlessingerH1CrossGermFunctor (k : Type u) [Field k] :
    HasSchlessingerH1 (crossGermFunctor k) :=
  ⟨fun f g hg ↦ (bijective_schlessingerPullbackMap_of_iso (crossGermNatIso k).symm f g
    hg.surjective (bijective_pullback_crossMaxIdealDefFunctor f g hg.surjective)).2⟩

/-- `crossGermFunctor k` satisfies `(H2)`. -/
instance instHasSchlessingerH2CrossGermFunctor (k : Type u) [Field k] :
    HasSchlessingerH2 (crossGermFunctor k) :=
  ⟨fun A' ↦ bijective_schlessingerPullbackMap_of_iso (crossGermNatIso k).symm
    (toResidue A') (toResidue (dualNumbers k k)) _
    (bijective_pullback_crossMaxIdealDefFunctor _ _ _)⟩

/-- `crossGermFunctor k` satisfies `(H4)`. -/
instance instHasSchlessingerH4CrossGermFunctor (k : Type u) [Field k] :
    HasSchlessingerH4 (crossGermFunctor k) :=
  ⟨fun f hf ↦ bijective_schlessingerPullbackMap_of_iso (crossGermNatIso k).symm f f
    hf.surjective (bijective_pullback_crossMaxIdealDefFunctor f f hf.surjective)⟩

/-- Any two elements of `maximalIdeal (dualNumbers W k).obj.left` have product zero. -/
theorem mul_eq_zero_of_mem_maximalIdeal_dualNumbers {W : Type u} [CommRing W] {k : Type v}
    [Field k] [Algebra W k] {m₁ m₂ : (dualNumbers W k).obj.left}
    (h₁ : m₁ ∈ maximalIdeal (dualNumbers W k).obj.left)
    (h₂ : m₂ ∈ maximalIdeal (dualNumbers W k).obj.left) : m₁ * m₂ = 0 := by
  let x₁ : k[ε] := m₁; let x₂ : k[ε] := m₂
  have heq₁ : x₁ = TrivSqZeroExt.inr (maximalIdealDualNumbersEquiv W k ⟨m₁, h₁⟩) :=
    congrArg (fun u : maximalIdeal (dualNumbers W k).obj.left ↦ (u.1 : k[ε]))
      ((maximalIdealDualNumbersEquiv W k).symm_apply_apply ⟨m₁, h₁⟩).symm
  have heq₂ : x₂ = TrivSqZeroExt.inr (maximalIdealDualNumbersEquiv W k ⟨m₂, h₂⟩) :=
    congrArg (fun u : maximalIdeal (dualNumbers W k).obj.left ↦ (u.1 : k[ε]))
      ((maximalIdealDualNumbersEquiv W k).symm_apply_apply ⟨m₂, h₂⟩).symm
  change x₁ * x₂ = 0; rw [heq₁, heq₂, TrivSqZeroExt.inr_mul_inr]

/-- Canonical `k`-linear isomorphism `TangentSpace (crossGermFunctor k) ≃ₗ[k] k × k` showing that
every pair in `k × k` occurs as a first-order deformation of the coordinate-axes germ. -/
noncomputable def crossGermTangentLinearEquiv (k : Type u) [Field k] :
    TangentSpace (crossGermFunctor k) ≃ₗ[k] k × k :=
  let eD := maximalIdealDualNumbersEquiv k k
  (TangentSpace.mapLinearEquiv (crossGermNatIso k)).trans <|
    LinearEquiv.ofBijective
      { toFun := fun v ↦
          let p : {q : maximalIdeal (dualNumbers k k).obj.left ×
            maximalIdeal (dualNumbers k k).obj.left // q.1.1 * q.2.1 = 0} := v.val
          (eD p.1.1, eD p.1.2)
        map_add' := fun u v ↦ by
          let z := (TangentSpace.pullbackEquiv (crossMaxIdealDefFunctor k)).symm (u, v)
          have hspec := (TangentSpace.pullbackEquiv (crossMaxIdealDefFunctor k)).apply_symm_apply
            (u, v)
          have hu : (crossMaxIdealDefFunctor k).map (pullbackFst _ _ _) z = u.val :=
            congrArg (fun p ↦ p.1.val) hspec
          have hv : (crossMaxIdealDefFunctor k).map (pullbackSnd _ _ _) z = v.val :=
            congrArg (fun p ↦ p.2.val) hspec
          have hu1 : (z.1.1.1.1.1 : k[ε]) = (u.val.1.1.1 : k[ε]) := by
            have h := congrArg (fun r ↦ (r.1.1.1 : k[ε])) hu
            rwa [crossMaxIdealDefFunctor_map_fst_coe, pullbackFst_hom_left_hom_apply] at h
          have hv1 : (z.1.1.1.1.2 : k[ε]) = (v.val.1.1.1 : k[ε]) := by
            have h := congrArg (fun r ↦ (r.1.1.1 : k[ε])) hv
            rwa [crossMaxIdealDefFunctor_map_fst_coe, pullbackSnd_hom_left_hom_apply] at h
          have hu2 : (z.1.2.1.1.1 : k[ε]) = (u.val.1.2.1 : k[ε]) := by
            have h := congrArg (fun r ↦ (r.1.2.1 : k[ε])) hu
            rwa [crossMaxIdealDefFunctor_map_snd_coe, pullbackFst_hom_left_hom_apply] at h
          have hv2 : (z.1.2.1.1.2 : k[ε]) = (v.val.1.2.1 : k[ε]) := by
            have h := congrArg (fun r ↦ (r.1.2.1 : k[ε])) hv
            rwa [crossMaxIdealDefFunctor_map_snd_coe, pullbackSnd_hom_left_hom_apply] at h
          refine Prod.ext ?_ ?_
          · change TrivSqZeroExt.snd (R := k) (M := k) ((u + v).val.1.1.1 : k[ε]) =
              TrivSqZeroExt.snd (u.val.1.1.1 : k[ε]) + TrivSqZeroExt.snd (v.val.1.1.1 : k[ε])
            rw [TangentSpace.add_val_of_map (crossMaxIdealDefFunctor k) hu hv,
              crossMaxIdealDefFunctor_map_fst_coe, addDualNumbers_hom_left_hom_apply k k z.1.1.1,
              hu1, hv1]; exact zero_add _
          · change TrivSqZeroExt.snd (R := k) (M := k) ((u + v).val.1.2.1 : k[ε]) =
              TrivSqZeroExt.snd (u.val.1.2.1 : k[ε]) + TrivSqZeroExt.snd (v.val.1.2.1 : k[ε])
            rw [TangentSpace.add_val_of_map (crossMaxIdealDefFunctor k) hu hv,
              crossMaxIdealDefFunctor_map_snd_coe, addDualNumbers_hom_left_hom_apply k k z.1.2.1,
              hu2, hv2]; exact zero_add _
        map_smul' := fun c v ↦ Prod.ext
          (by
            have hsc := scaleDualNumbers_hom_left_hom_apply k c v.val.1.1.1
            change TrivSqZeroExt.snd (R := k) (M := k)
              (((crossMaxIdealDefFunctor k).map (scaleDualNumbers k c) v.val).1.1.1 : k[ε]) =
              c • TrivSqZeroExt.snd (v.val.1.1.1 : k[ε])
            rw [crossMaxIdealDefFunctor_map_fst_coe]
            exact (congrArg (TrivSqZeroExt.snd (R := k) (M := k)) hsc).trans
              (TrivSqZeroExt.snd_map _ _))
          (by
            have hsc := scaleDualNumbers_hom_left_hom_apply k c v.val.1.2.1
            change TrivSqZeroExt.snd (R := k) (M := k)
              (((crossMaxIdealDefFunctor k).map (scaleDualNumbers k c) v.val).1.2.1 : k[ε]) =
              c • TrivSqZeroExt.snd (v.val.1.2.1 : k[ε])
            rw [crossMaxIdealDefFunctor_map_snd_coe]
            exact (congrArg (TrivSqZeroExt.snd (R := k) (M := k)) hsc).trans
              (TrivSqZeroExt.snd_map _ _)) }
      ⟨fun u v h ↦ by
        let pu : {q : maximalIdeal (dualNumbers k k).obj.left ×
          maximalIdeal (dualNumbers k k).obj.left // q.1.1 * q.2.1 = 0} := u.val
        let pv : {q : maximalIdeal (dualNumbers k k).obj.left ×
          maximalIdeal (dualNumbers k k).obj.left // q.1.1 * q.2.1 = 0} := v.val
        have h' : (eD pu.1.1, eD pu.1.2) = (eD pv.1.1, eD pv.1.2) := h
        obtain ⟨he₁, he₂⟩ := Prod.mk.inj h'
        exact TangentSpace.ext (Subtype.ext (Prod.ext (eD.injective he₁) (eD.injective he₂))),
       fun ⟨c₁, c₂⟩ ↦ ⟨⟨⟨(eD.symm c₁, eD.symm c₂),
         mul_eq_zero_of_mem_maximalIdeal_dualNumbers (eD.symm c₁).2 (eD.symm c₂).2⟩⟩,
         Prod.ext (eD.apply_symm_apply c₁) (eD.apply_symm_apply c₂)⟩⟩

/-- Unfolding formula for `crossGermTangentLinearEquiv`. -/
theorem crossGermTangentLinearEquiv_def (k : Type u) [Field k]
    (v : TangentSpace (crossGermFunctor k)) : crossGermTangentLinearEquiv k v =
      (TrivSqZeroExt.snd (R := k) (M := k)
        (v.val.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 0))),
       TrivSqZeroExt.snd (R := k) (M := k)
        (v.val.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 1)))) := rfl

/-- Evaluation of `crossGermTangentLinearEquiv` as the pair of `ε`-coefficients on the two
coordinate generators. -/
@[simp, grind =] theorem crossGermTangentLinearEquiv_apply {k : Type u} [Field k]
    (v : TangentSpace (crossGermFunctor k)) : crossGermTangentLinearEquiv k v =
      (TrivSqZeroExt.snd (R := k) (M := k)
        (v.val.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 0))),
       TrivSqZeroExt.snd (R := k) (M := k)
        (v.val.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 1)))) := rfl

/-- `crossGermFunctor k` satisfies `(H3)`. -/
instance instHasSchlessingerH3CrossGermFunctor (k : Type u) [Field k] :
    HasSchlessingerH3 (crossGermFunctor k) :=
  { finite_tangentSpace := Module.Finite.equiv (crossGermTangentLinearEquiv k).symm }

/-- `TangentSpace (crossGermFunctor k)` is finite-dimensional over `k`. -/
instance instModuleFiniteTangentSpaceCrossGermFunctor (k : Type u) [Field k] :
    Module.Finite k (TangentSpace (crossGermFunctor k)) := HasSchlessingerH3.finite_tangentSpace

/-- The tangent space of `crossGermFunctor k` has `k`-dimension `2`. -/
theorem finrank_tangentSpace_crossGermFunctor (k : Type u) [Field k] :
    Module.finrank k (TangentSpace (crossGermFunctor k)) = 2 :=
  (crossGermTangentLinearEquiv k).finrank_eq.trans <| by
    rw [Module.finrank_prod, Module.finrank_self]

/-- Diagonal first-order deformation `(ε, ε)` of the coordinate-axes cross germ over `k[ε]`. -/
noncomputable def crossGermDiagDualNumbers (k : Type u) [Field k] :
    (crossGermFunctor k).obj (dualNumbers k k) :=
  (crossGermObjEquiv k (dualNumbers k k)).symm
    ⟨(⟨DualNumber.eps, inr_mem_maximalIdeal_dualNumbers k k 1⟩,
      ⟨DualNumber.eps, inr_mem_maximalIdeal_dualNumbers k k 1⟩), DualNumber.eps_mul_eps⟩

/-- Characterization of `crossGermDiagDualNumbers k` via `crossGermObjEquiv`. -/
theorem crossGermDiagDualNumbers_def (k : Type u) [Field k] :
    crossGermObjEquiv k (dualNumbers k k) (crossGermDiagDualNumbers k) =
      ⟨(⟨DualNumber.eps, inr_mem_maximalIdeal_dualNumbers k k 1⟩,
        ⟨DualNumber.eps, inr_mem_maximalIdeal_dualNumbers k k 1⟩), DualNumber.eps_mul_eps⟩ :=
  (crossGermObjEquiv k (dualNumbers k k)).apply_symm_apply _

/-- `crossGermDiagDualNumbers k` sends the quotient class of each generator `MvPolynomial.X i` to
`DualNumber.eps`. -/
@[simp, grind =] theorem crossGermDiagDualNumbers_apply_mk_X {k : Type u} [Field k] (i : Fin 2) :
    ((crossGermDiagDualNumbers k).1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X i)) :
      k[ε]) = DualNumber.eps := by
  have h := crossGermDiagDualNumbers_def k
  fin_cases i
  · exact (crossGermObjEquiv_apply_fst_coe (crossGermDiagDualNumbers k)).symm.trans
      (congrArg (fun p ↦ (p.1.1.1 : k[ε])) h)
  · exact (crossGermObjEquiv_apply_snd_coe (crossGermDiagDualNumbers k)).symm.trans
      (congrArg (fun p ↦ (p.1.2.1 : k[ε])) h)

private theorem mul_ne_zero_of_map_cubeAlgToDualNumbers_eq_eps {W : Type u} [CommRing W]
    {k : Type v} [Field k] [Algebra W k] {x₁ x₂ : (cubeAlg W k).obj.left}
    (hx₁ : ((cubeAlgToDualNumbers W k).hom.left.hom x₁ : k[ε]) = DualNumber.eps)
    (hx₂ : ((cubeAlgToDualNumbers W k).hom.left.hom x₂ : k[ε]) = DualNumber.eps) :
    x₁ * x₂ ≠ 0 := by
  let q := cubeAlgToDualNumbers W k
  have hsmall : IsSmallExtension q := isSmallExtension_cubeAlgToDualNumbers
  let r : (cubeAlg W k).obj.left := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  have hr : (q.hom.left.hom r : k[ε]) = DualNumber.eps := cubeAlgToDualNumbers_hom_left_hom_root W k
  have hrmax : r ∈ maximalIdeal (cubeAlg W k).obj.left :=
    augmentation_eq_zero_iff.mp (augmentation_cubeAlg_root W k)
  have hker₁ : x₁ - r ∈ RingHom.ker q.hom.left.hom := by
    rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr (hx₁.trans hr.symm)
  have hker₂ : x₂ - r ∈ RingHom.ker q.hom.left.hom := by
    rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr (hx₂.trans hr.symm)
  have hmul₁ : r * (x₂ - r) = 0 := by
    rw [← Ideal.mem_bot, ← hsmall.maximalIdeal_mul_ker]; exact Ideal.mul_mem_mul hrmax hker₂
  have hmul₂ : (x₁ - r) * r = 0 := by
    rw [mul_comm, ← Ideal.mem_bot, ← hsmall.maximalIdeal_mul_ker]
    exact Ideal.mul_mem_mul hrmax hker₁
  have hmul₃ : (x₁ - r) * (x₂ - r) = 0 := by
    rw [← Ideal.mem_bot, ← hsmall.maximalIdeal_mul_ker]
    exact Ideal.mul_mem_mul (ker_hom_le_maximalIdeal q hker₁) hker₂
  have hprod : x₁ * x₂ = r * r := by
    calc x₁ * x₂ = (r + (x₁ - r)) * (r + (x₂ - r)) := by rw [add_sub_cancel, add_sub_cancel]
      _ = r * r + r * (x₂ - r) + (x₁ - r) * r + (x₁ - r) * (x₂ - r) := by ring
      _ = r * r := by rw [hmul₁, hmul₂, hmul₃, add_zero, add_zero, add_zero]
  rw [hprod]; exact cubeAlg_root_mul_self_ne_zero k

/-- The diagonal first-order deformation `crossGermDiagDualNumbers k` (`(ε, ε)`) has no lift along
`cubeAlgToDualNumbers k k : k[X]/(X³) ⟶ k[ε]`. -/
theorem not_exists_lift_cubeAlgToDualNumbers_crossGermDiag (k : Type u) [Field k] :
    ¬ ∃ φ' : (crossGermFunctor k).obj (cubeAlg k k),
      (crossGermFunctor k).map (cubeAlgToDualNumbers k k) φ' = crossGermDiagDualNumbers k := by
  rintro ⟨φ', hφ'⟩; let p' := crossGermObjEquiv k (cubeAlg k k) φ'
  have hx₁ : ((cubeAlgToDualNumbers k k).hom.left.hom p'.1.1.1 : k[ε]) = DualNumber.eps := by
    have h0 := congrArg (fun ψ : (crossGermFunctor k).obj (dualNumbers k k) ↦
      (ψ.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 0)) : k[ε])) hφ'
    rw [crossGermDiagDualNumbers_apply_mk_X, crossGermFunctor_map_coe, AlgHom.comp_apply] at h0
    rwa [crossGermObjEquiv_apply_fst_coe]
  have hx₂ : ((cubeAlgToDualNumbers k k).hom.left.hom p'.1.2.1 : k[ε]) = DualNumber.eps := by
    have h1 := congrArg (fun ψ : (crossGermFunctor k).obj (dualNumbers k k) ↦
      (ψ.1 (Ideal.Quotient.mk (crossGermIdeal k) (MvPolynomial.X 1)) : k[ε])) hφ'
    rw [crossGermDiagDualNumbers_apply_mk_X, crossGermFunctor_map_coe, AlgHom.comp_apply] at h1
    rwa [crossGermObjEquiv_apply_snd_coe]
  exact mul_ne_zero_of_map_cubeAlgToDualNumbers_eq_eps hx₁ hx₂ p'.2

/-- `crossGermFunctor k` fails surjectivity along `cubeAlgToDualNumbers k k`. -/
theorem not_surjective_map_cubeAlgToDualNumbers_crossGermFunctor (k : Type u) [Field k] :
    ¬ Function.Surjective ((crossGermFunctor k).map (cubeAlgToDualNumbers k k)) :=
  fun hsurj ↦ not_exists_lift_cubeAlgToDualNumbers_crossGermDiag k
    (hsurj (crossGermDiagDualNumbers k))

/-- `crossGermFunctor k` is obstructed (fails `IsUnobstructedFunctor`). -/
theorem not_isUnobstructedFunctor_crossGermFunctor (k : Type u) [Field k] :
    ¬ IsUnobstructedFunctor (crossGermFunctor k) :=
  fun h ↦ not_surjective_map_cubeAlgToDualNumbers_crossGermFunctor k <|
    h.surjective_map_of_isSmallExtension (cubeAlgToDualNumbers k k)
      isSmallExtension_cubeAlgToDualNumbers

end ObstructedGerms
end Deformation
