module

public import PaperLib.AlgebraicGeometry.WeilRestriction.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.RingTheory.WeilRestriction.Basic

import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Extension.Generators
import TauCeti.RingTheory.Extension.Presentation.Basic

/-!
# General Affine Weil Restriction and Global Scheme Representability

Let `A → B` be a finite projective homomorphism of commutative rings (`[Module.Finite A B]
[Module.Projective A B]`) and let `C` be an arbitrary `B`-algebra, with no finite-presentation
restriction on `C`. This module constructs the affine Weil restriction algebra
`GeneralWeilRestriction A B C` representing `T ↦ (C →ₐ[B] B ⊗[A] T)`, establishes its
surjectivity and finite-type permanence properties, identifies it with
`TauCeti.Algebra.WeilRestriction A B C` when `[Algebra.FinitePresentation B C]`, proves that
`Spec (GeneralWeilRestriction A B C)` globally represents `weilRestrictionPresheaf` over all
`Spec A`-schemes, and provides concrete `[Nontrivial]` witnesses over `DualNumber ℤ`.

## Main declarations

* `AlgebraicGeometry.GeneralWeilRestriction`,
  `AlgebraicGeometry.GeneralWeilRestriction.universalPoint`,
  `AlgebraicGeometry.GeneralWeilRestriction.homEquiv`,
  `AlgebraicGeometry.GeneralWeilRestriction.range_le_iff_range_homEquiv_le`
* `AlgebraicGeometry.GeneralWeilRestriction.map`,
  `AlgebraicGeometry.GeneralWeilRestriction.map_surjective`,
  `AlgebraicGeometry.GeneralWeilRestriction.algebraMap_surjective_of_surjective`,
  `AlgebraicGeometry.GeneralWeilRestriction.instFiniteType`,
  `AlgebraicGeometry.GeneralWeilRestriction.equivWeilRestriction`,
  `AlgebraicGeometry.GeneralWeilRestriction.terminalAlgEquiv`,
  `AlgebraicGeometry.GeneralWeilRestriction.exists_finset_subset_lTensor_range`
* `AlgebraicGeometry.specGeneralWeilRestrictionIso`,
  `AlgebraicGeometry.isWeilRestriction_spec_generalWeilRestriction`,
  `AlgebraicGeometry.hasWeilRestriction_spec`,
  `AlgebraicGeometry.weilRestrictionSpecIso`,
  `AlgebraicGeometry.isWeilRestriction_spec_weilRestriction`
* `AlgebraicGeometry.instModuleFiniteDualNumber`,
  `AlgebraicGeometry.instModuleProjectiveDualNumber`,
  `AlgebraicGeometry.GeneralWeilRestriction.instNontrivialDualNumberInt`,
  `AlgebraicGeometry.instNontrivialWeilRestrictionDualNumberIntPoints`,
  `AlgebraicGeometry.instNontrivialWeilRestrictionDualNumberInt`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct MvPolynomial

universe u

namespace AlgebraicGeometry

/-! ### 1. General Affine Weil Restriction without Finite Presentation -/

section GeneralAffine

namespace GeneralWeilRestriction

private structure Coords (A B : Type*) [CommSemiring A] [AddCommMonoid B] [Module A B] where
  n : ℕ
  b : Fin n → B
  φ : Fin n → Module.Dual A B
  sum_smul (x : B) : ∑ j, φ j x • b j = x

private theorem nonempty_coords (A B : Type*) [CommSemiring A] [AddCommMonoid B] [Module A B]
    [Module.Finite A B] [Module.Projective A B] : Nonempty (Coords A B) := by
  obtain ⟨n, p, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective A B
  refine ⟨⟨n, fun j ↦ p (Pi.single j 1), fun j ↦ LinearMap.proj j ∘ₗ s, fun x ↦ ?_⟩⟩
  simpa only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.id_apply, ← map_smul,
    ← map_sum, ← pi_eq_sum_univ'] using LinearMap.congr_fun hs x

private def coords (A B : Type*) [CommSemiring A] [AddCommMonoid B] [Module A B]
    [Module.Finite A B] [Module.Projective A B] : Coords A B :=
  (nonempty_coords A B).some

private def Coords.coord {A B : Type*} [CommSemiring A] [AddCommMonoid B] [Module A B]
    (T : Type*) [AddCommMonoid T] [Module A T] (K : Coords A B) (j : Fin K.n) :
    B ⊗[A] T →ₗ[A] T :=
  TensorProduct.lift (LinearMap.lsmul A T ∘ₗ K.φ j)

private lemma Coords.coord_tmul {A B T : Type*} [CommSemiring A] [AddCommMonoid B] [Module A B]
    [AddCommMonoid T] [Module A T] (K : Coords A B) (j : Fin K.n) (x : B) (t : T) :
    K.coord T j (x ⊗ₜ t) = K.φ j x • t := rfl

private lemma Coords.coord_eq_tensorComponent {A B T : Type*} [CommSemiring A] [AddCommMonoid B]
    [Module A B] [AddCommMonoid T] [Module A T] (K : Coords A B) (j : Fin K.n) (z : B ⊗[A] T) :
    K.coord T j z = LinearMap.tensorComponent (K.φ j) (TensorProduct.comm A B T z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x t => simp [coord_tmul]
  | add z w hz hw => simp only [map_add, hz, hw]

private lemma Coords.sum_tmul_coord {A B T : Type*} [CommSemiring A] [AddCommMonoid B]
    [Module A B] [AddCommMonoid T] [Module A T] (K : Coords A B) (z : B ⊗[A] T) :
    ∑ j, K.b j ⊗ₜ K.coord T j z = z := by
  simp_rw [K.coord_eq_tensorComponent]
  apply (TensorProduct.comm A B T).injective
  simpa using LinearMap.sum_tensorComponent_tmul K.b K.φ K.sum_smul
    (TensorProduct.comm A B T z)

private lemma Coords.coord_lTensor {A B T T' : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] [Semiring T] [Algebra A T] [Semiring T'] [Algebra A T']
    (K : Coords A B) (g : T →ₐ[A] T') (j : Fin K.n) (z : B ⊗[A] T) :
    K.coord T' j (Algebra.TensorProduct.lTensor (S := B) B g z) = g (K.coord T j z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x t => simp [coord_tmul]
  | add z w hz hw => simp [hz, hw]

private def pt {A B ι : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    (K : Coords A B) (i : ι) : B ⊗[A] MvPolynomial (ι × Fin K.n) A :=
  ∑ j, K.b j ⊗ₜ X (i, j)

private def coordsOf {A B T ι : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    [CommSemiring T] [Algebra A T] (K : Coords A B) (z : ι → B ⊗[A] T) : ι × Fin K.n → T :=
  fun ij ↦ K.coord T ij.2 (z ij.1)

private lemma lTensor_aeval_coordsOf_pt {A B T ι : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] [CommSemiring T] [Algebra A T] (K : Coords A B) (z : ι → B ⊗[A] T) (i : ι) :
    Algebra.TensorProduct.lTensor (S := B) B (aeval (coordsOf K z)) (pt K i) = z i := by
  simp [pt, coordsOf, K.sum_tmul_coord]

private def canonicalPresentation (B C : Type*) [CommRing B] [CommRing C] [Algebra B C] :
    Algebra.Presentation B C C
      (RingHom.ker (aeval (R := B) (id : C → C) : MvPolynomial C B →ₐ[B] C)) where
  toGenerators := Algebra.Generators.ofSurjective id fun ⦃c⦄ ↦ ⟨X c, aeval_X id c⟩
  relation := Subtype.val
  span_range_relation_eq_ker := by
    rw [Subtype.range_coe, Ideal.span_eq, Algebra.Generators.ker_eq_ker_aeval_val]; rfl

private def relation {A B C ι σ : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] (P : Algebra.Presentation B C ι σ) (K : Coords A B) :
    (ι × Fin K.n) ⊕ (σ × Fin K.n) → MvPolynomial (ι × Fin K.n) A
  | .inl (i, k) => X (i, k) - K.coord _ k (pt K i)
  | .inr (r, k) => K.coord _ k (aeval (pt K) (P.relation r))

private abbrev RepresentingAlgebra {A B C ι σ : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] (P : Algebra.Presentation B C ι σ) (K : Coords A B) :=
  MvPolynomial (ι × Fin K.n) A ⧸ Ideal.span (Set.range (relation P K))

private lemma aeval_coordsOf_relation {A B C T ι σ : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing T] [Algebra A B] [Algebra B C] [Algebra A T]
    (P : Algebra.Presentation B C ι σ) (K : Coords A B)
    (h : C →ₐ[B] B ⊗[A] T) (q : (ι × Fin K.n) ⊕ (σ × Fin K.n)) :
    aeval (coordsOf K (h ∘ P.val)) (relation P K q) = 0 := by
  rcases q with ⟨i, k⟩ | ⟨r, k⟩
  · simp [relation, ← Coords.coord_lTensor, lTensor_aeval_coordsOf_pt, coordsOf]
  · rw [relation, ← Coords.coord_lTensor, comp_aeval_apply]
    simp [lTensor_aeval_coordsOf_pt, ← comp_aeval_apply]

private def universalPointOfPresentation {A B C ι σ : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] (P : Algebra.Presentation B C ι σ) (K : Coords A B) :
    C →ₐ[B] B ⊗[A] RepresentingAlgebra P K :=
  P.lift
    (fun i ↦ Algebra.TensorProduct.lTensor (S := B) B (Ideal.Quotient.mkₐ A _) (pt K i)) fun r ↦ by
      rw [← comp_aeval_apply, ← K.sum_tmul_coord (Algebra.TensorProduct.lTensor _ _ _)]
      have hr (k : Fin K.n) :
          Ideal.Quotient.mkₐ A (Ideal.span (Set.range (relation P K)))
            (K.coord _ k (aeval (pt K) (P.relation r))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨.inr (r, k), rfl⟩)
      simp [Coords.coord_lTensor, hr]

private def homEquivOfPresentation {A B C ι σ : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] (T : Type*) [CommRing T] [Algebra A T]
    (P : Algebra.Presentation B C ι σ) (K : Coords A B) :
    (RepresentingAlgebra P K →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T) where
  toFun g := (Algebra.TensorProduct.lTensor B g).comp (universalPointOfPresentation P K)
  invFun h := Ideal.Quotient.liftₐ _ (aeval (coordsOf K (h ∘ P.val))) fun _ ha ↦
    RingHom.mem_ker.1 (Ideal.span_le.2 (Set.range_subset_iff.2 (aeval_coordsOf_relation P K h)) ha)
  left_inv g := Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by
    have hrel : Ideal.Quotient.mkₐ A (Ideal.span (Set.range (relation P K))) (X (i, j)) =
        Ideal.Quotient.mkₐ A _ (K.coord _ j (pt K i)) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨.inl (i, j), rfl⟩)
    rw [Ideal.Quotient.liftₐ_comp, aeval_X, AlgHom.comp_apply, hrel, ← Coords.coord_lTensor]
    simp [coordsOf, universalPointOfPresentation, Algebra.Presentation.lift_val,
      Coords.coord_lTensor]
  right_inv h := P.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, universalPointOfPresentation, Algebra.Presentation.lift_val,
      ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp, Ideal.Quotient.liftₐ_comp]
    exact lTensor_aeval_coordsOf_pt K _ i

end GeneralWeilRestriction

/-- **General affine Weil restriction.** For a finite projective `A`-algebra `B` and an arbitrary
`B`-algebra `C`, `GeneralWeilRestriction A B C` represents `T ↦ (C →ₐ[B] B ⊗[A] T)`. -/
def GeneralWeilRestriction (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B] : Type _ :=
  GeneralWeilRestriction.RepresentingAlgebra
    (GeneralWeilRestriction.canonicalPresentation B C)
    (GeneralWeilRestriction.coords A B)
deriving CommRing, Algebra A

namespace GeneralWeilRestriction

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- The universal point `C →ₐ[B] B ⊗[A] GeneralWeilRestriction A B C`. -/
def universalPoint : C →ₐ[B] B ⊗[A] GeneralWeilRestriction A B C :=
  universalPointOfPresentation (canonicalPresentation B C) (coords A B)

/-- **Universal property of `GeneralWeilRestriction`.** -/
def homEquiv (T : Type*) [CommRing T] [Algebra A T] :
    (GeneralWeilRestriction A B C →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T) :=
  homEquivOfPresentation T (canonicalPresentation B C) (coords A B)

variable {A B C}

@[simp, grind =]
theorem homEquiv_apply {T : Type*} [CommRing T] [Algebra A T]
    (g : GeneralWeilRestriction A B C →ₐ[A] T) :
    homEquiv A B C T g = (Algebra.TensorProduct.lTensor B g).comp (universalPoint A B C) := by rfl

/-- Naturality of `homEquiv` in the target `A`-algebra `T`. -/
theorem homEquiv_comp {T T' : Type*} [CommRing T] [CommRing T'] [Algebra A T] [Algebra A T']
    (g : GeneralWeilRestriction A B C →ₐ[A] T) (h : T →ₐ[A] T') :
    homEquiv A B C T' (h.comp g) =
      (Algebra.TensorProduct.lTensor B h).comp (homEquiv A B C T g) := by
  simp [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc]

/-- Extensionality of `A`-algebra homomorphisms out of `GeneralWeilRestriction A B C`. -/
@[ext]
theorem hom_ext {T : Type*} [CommRing T] [Algebra A T]
    {g₁ g₂ : GeneralWeilRestriction A B C →ₐ[A] T}
    (h : (Algebra.TensorProduct.lTensor B g₁).comp (universalPoint A B C) =
      (Algebra.TensorProduct.lTensor B g₂).comp (universalPoint A B C)) :
    g₁ = g₂ :=
  (homEquiv A B C T).injective (by simpa using h)

/-- Subalgebra range criterion for `GeneralWeilRestriction`: the image of
`g : GeneralWeilRestriction A B C →ₐ[A] T` lies in an `A`-subalgebra `S ≤ T` iff the image of
`homEquiv A B C T g` lies in `(B ⊗[A] S.val).range`. -/
theorem range_le_iff_range_homEquiv_le {T : Type*} [CommRing T] [Algebra A T]
    {g : GeneralWeilRestriction A B C →ₐ[A] T} {S : Subalgebra A T} :
    g.range ≤ S ↔
      (homEquiv A B C T g).range ≤ (Algebra.TensorProduct.lTensor (S := B) B S.val).range := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← AlgHom.val_comp_codRestrict g S fun x ↦ h ⟨x, rfl⟩, homEquiv_comp]
    exact AlgHom.range_comp_le_range _ _
  · have hinj : Function.Injective (Algebra.TensorProduct.lTensor (S := B) B S.val) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    let v : C →ₐ[B] B ⊗[A] S := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp
      ((homEquiv A B C T g).codRestrict _ fun c ↦ h ⟨c, rfl⟩)
    have hv : (Algebra.TensorProduct.lTensor (S := B) B S.val).comp v = homEquiv A B C T g := by
      ext c; exact congrArg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply _)
    have hg : S.val.comp ((homEquiv A B C S).symm v) = g :=
      (homEquiv A B C T).injective (by rw [homEquiv_comp, Equiv.apply_symm_apply, hv])
    rw [← hg, AlgHom.range_comp]
    exact Subalgebra.map_le.2 fun x _ ↦ x.2

variable (A B) in
/-- **Finite coordinate extraction in `B ⊗[A] T`.** For finite projective `A → B` and any finite
subset `F : Finset (B ⊗[A] T)`, there exists a finite subset `G : Finset T` such that every
`A`-subalgebra `S ≤ T` containing `G` satisfies
`(F : Set (B ⊗[A] T)) ⊆ (Algebra.TensorProduct.lTensor B S.val).range`. -/
theorem exists_finset_subset_lTensor_range (T : Type*) [CommRing T] [Algebra A T]
    (F : Finset (B ⊗[A] T)) :
    ∃ G : Finset T, ∀ (S : Subalgebra A T), (G : Set T) ⊆ S →
      (F : Set (B ⊗[A] T)) ⊆ (Algebra.TensorProduct.lTensor (S := B) B S.val).range := by
  classical
  let K := coords A B
  refine ⟨(F ×ˢ Finset.univ).image fun p : (B ⊗[A] T) × Fin K.n ↦ K.coord T p.2 p.1,
    fun S hG z hz ↦ ?_⟩
  have hmem (j : Fin K.n) : K.coord T j z ∈ S :=
    hG <| Finset.mem_coe.2 <| Finset.mem_image.2 ⟨(z, j), Finset.mem_product.2 ⟨hz, by simp⟩, rfl⟩
  refine ⟨∑ j, K.b j ⊗ₜ[A] (⟨K.coord T j z, hmem j⟩ : S), ?_⟩
  simpa using K.sum_tmul_coord z

variable (A B) in
/-- **Functoriality of `GeneralWeilRestriction`.** -/
def map {D : Type*} [CommRing D] [Algebra B D] (φ : C →ₐ[B] D) :
    GeneralWeilRestriction A B C →ₐ[A] GeneralWeilRestriction A B D :=
  (homEquiv A B C _).symm ((universalPoint A B D).comp φ)

/-- `map A B φ` classifies `(universalPoint A B D).comp φ`. -/
theorem homEquiv_map {D : Type*} [CommRing D] [Algebra B D] (φ : C →ₐ[B] D) :
    homEquiv A B C _ (map A B φ) = (universalPoint A B D).comp φ :=
  Equiv.apply_symm_apply _ _

@[simp, grind =]
theorem lTensor_map_universalPoint {D : Type*} [CommRing D] [Algebra B D]
    (φ : C →ₐ[B] D) (c : C) :
    Algebra.TensorProduct.lTensor (S := B) B (map A B φ) (universalPoint A B C c) =
      universalPoint A B D (φ c) :=
  congr($(homEquiv_map φ) c)

/-- Naturality of `homEquiv` with respect to `map A B φ`. -/
theorem homEquiv_comp_map {D T : Type*} [CommRing D] [CommRing T] [Algebra B D] [Algebra A T]
    (φ : C →ₐ[B] D) (g : GeneralWeilRestriction A B D →ₐ[A] T) :
    homEquiv A B C T (g.comp (map A B φ)) = (homEquiv A B D T g).comp φ := by
  rw [homEquiv_comp, homEquiv_map, homEquiv_apply, AlgHom.comp_assoc]

@[simp, grind =]
theorem map_id : map A B (AlgHom.id B C) = AlgHom.id A (GeneralWeilRestriction A B C) := by
  ext c; simp

@[simp, grind =]
theorem map_comp {D E : Type*} [CommRing D] [CommRing E] [Algebra B D] [Algebra B E]
    (ψ : D →ₐ[B] E) (φ : C →ₐ[B] D) :
    map A B (ψ.comp φ) = (map A B ψ).comp (map A B φ) := by
  ext c; simp [Algebra.TensorProduct.map_id_comp]

/-- **Surjectivity preservation.** If `φ : C →ₐ[B] D` is surjective, then
`GeneralWeilRestriction.map A B φ` is surjective. -/
theorem map_surjective {D : Type*} [CommRing D] [Algebra B D] {φ : C →ₐ[B] D}
    (hφ : Function.Surjective φ) : Function.Surjective (map A B φ) := by
  have h := (range_le_iff_range_homEquiv_le (g := map A B φ)).1 le_rfl
  rw [homEquiv_map] at h
  rw [← AlgHom.range_eq_top, _root_.eq_top_iff, ← Algebra.range_id,
    range_le_iff_range_homEquiv_le]
  rintro _ ⟨d, rfl⟩
  obtain ⟨c, rfl⟩ := hφ d
  simpa using h ⟨c, rfl⟩

/-- Universal coefficient of `c : C` extracted by `φ : Module.Dual A B`. -/
def universalCoefficient (φ : Module.Dual A B) (c : C) : GeneralWeilRestriction A B C :=
  LinearMap.tensorComponent φ
    (TensorProduct.comm A B (GeneralWeilRestriction A B C) (universalPoint A B C c))

/-- Definitional unfolding of `universalCoefficient`. -/
theorem universalCoefficient_def (φ : Module.Dual A B) (c : C) :
    universalCoefficient φ c = LinearMap.tensorComponent φ
      (TensorProduct.comm A B (GeneralWeilRestriction A B C) (universalPoint A B C c)) := by rfl

/-- **Finite-type inheritance.** If `C` is of finite type over `B`, then
`GeneralWeilRestriction A B C` is of finite type over `A`. -/
instance instFiniteType [Algebra.FiniteType B C] :
    Algebra.FiniteType A (GeneralWeilRestriction A B C) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := B) (A := C)
  let K := coords A B
  let gen : Finset (GeneralWeilRestriction A B C) :=
    (Finset.univ ×ˢ s).image fun p : Fin K.n × C ↦ universalCoefficient (K.φ p.1) p.2
  refine ⟨⟨gen, eq_top_iff.2 ?_⟩⟩
  let S := Algebra.adjoin A (gen : Set (GeneralWeilRestriction A B C))
  suffices (AlgHom.id A (GeneralWeilRestriction A B C)).range ≤ S by intro x _; exact this ⟨x, rfl⟩
  rw [range_le_iff_range_homEquiv_le]
  let S' : Subalgebra B C :=
    ((Algebra.TensorProduct.lTensor (S := B) B S.val).range).comap (universalPoint A B C)
  have hsub : (s : Set C) ⊆ (S' : Set C) := fun c hc ↦ by
    have hmem (i : Fin K.n) : universalCoefficient (K.φ i) c ∈ S :=
      Algebra.subset_adjoin <|
        Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, c), Finset.mem_product.2 ⟨by simp, hc⟩, rfl⟩)
    refine ⟨∑ i, K.b i ⊗ₜ[A] (⟨universalCoefficient (K.φ i) c, hmem i⟩ : S), ?_⟩
    simpa [universalCoefficient_def, ← K.coord_eq_tensorComponent] using
      K.sum_tmul_coord (universalPoint A B C c)
  have hadj := Algebra.adjoin_le hsub
  rw [hs] at hadj
  rintro _ ⟨c, rfl⟩
  have hc : c ∈ S' := hadj (Algebra.mem_top : c ∈ (⊤ : Subalgebra B C))
  simpa [S', homEquiv_apply] using hc

variable (A B C) in
/-- **Comparison with `TauCeti.Algebra.WeilRestriction`.** -/
def equivWeilRestriction [Algebra.FinitePresentation B C] :
    GeneralWeilRestriction A B C ≃ₐ[A] TauCeti.Algebra.WeilRestriction A B C :=
  AlgEquiv.ofAlgHom
    ((homEquiv A B C _).symm (TauCeti.Algebra.WeilRestriction.universalPoint A B C))
    ((TauCeti.Algebra.WeilRestriction.homEquiv A B C _).symm (universalPoint A B C))
    (TauCeti.Algebra.WeilRestriction.hom_ext <| by
      simp [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc, ← homEquiv_apply,
        ← TauCeti.Algebra.WeilRestriction.homEquiv_apply])
    (hom_ext <| by
      simp [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc, ← homEquiv_apply,
        ← TauCeti.Algebra.WeilRestriction.homEquiv_apply])

theorem homEquiv_comp_equivWeilRestriction [Algebra.FinitePresentation B C]
    {T : Type*} [CommRing T] [Algebra A T]
    (g : TauCeti.Algebra.WeilRestriction A B C →ₐ[A] T) :
    homEquiv A B C T (g.comp (equivWeilRestriction A B C).toAlgHom) =
      TauCeti.Algebra.WeilRestriction.homEquiv A B C T g := by
  rw [homEquiv_comp, equivWeilRestriction, AlgEquiv.toAlgHom_ofAlgHom, Equiv.apply_symm_apply,
    TauCeti.Algebra.WeilRestriction.homEquiv_apply]

variable (A B) in
/-- **Terminal-source isomorphism.** `GeneralWeilRestriction A B B ≃ₐ[A] A`. -/
def terminalAlgEquiv : GeneralWeilRestriction A B B ≃ₐ[A] A :=
  (equivWeilRestriction A B B).trans
    (AlgEquiv.ofAlgHom
      ((TauCeti.Algebra.WeilRestriction.homEquiv A B B A).symm
        (Algebra.TensorProduct.rid A B B).symm.toAlgHom)
      (Algebra.ofId A _)
      (AlgHom.ext fun a ↦ by simp)
      (TauCeti.Algebra.WeilRestriction.hom_ext <| by
        rw [← TauCeti.Algebra.WeilRestriction.homEquiv_apply,
          TauCeti.Algebra.WeilRestriction.homEquiv_comp, Equiv.apply_symm_apply]
        ext))

variable (A B) in
/-- If `algebraMap B D` is surjective, then `algebraMap A (GeneralWeilRestriction A B D)` is
surjective. -/
theorem algebraMap_surjective_of_surjective (D : Type*) [CommRing D] [Algebra B D]
    (hsurj : Function.Surjective (algebraMap B D)) :
    Function.Surjective (algebraMap A (GeneralWeilRestriction A B D)) := by
  have hmap : Function.Surjective (map A B (Algebra.ofId B D)) := map_surjective hsurj
  intro x
  obtain ⟨y, rfl⟩ := hmap x
  refine ⟨terminalAlgEquiv A B y, ?_⟩
  have h1 : (terminalAlgEquiv A B).symm (terminalAlgEquiv A B y) = y :=
    (terminalAlgEquiv A B).symm_apply_apply y
  have h2 : (map A B (Algebra.ofId B D))
      ((terminalAlgEquiv A B).symm (terminalAlgEquiv A B y)) =
      algebraMap A (GeneralWeilRestriction A B D) (terminalAlgEquiv A B y) := by
    have hcomm := ((map A B (Algebra.ofId B D)).comp
      (terminalAlgEquiv A B).symm.toAlgHom).commutes (terminalAlgEquiv A B y)
    simpa using hcomm
  exact h2.symm.trans (congrArg (map A B (Algebra.ofId B D)) h1)

end GeneralWeilRestriction

/-! ### 2. Global Scheme Representability of `Spec (GeneralWeilRestriction A B C)` -/

section PullbackSpecSymm

variable (A B R : Type u) [CommRing A] [CommRing B] [CommRing R] [Algebra A B] [Algebra A R]

private def pullbackSpecSymmIso :
    pullback (Spec (.of R) ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≅ Spec (.of (B ⊗[A] R)) :=
  pullbackSymmetry _ _ ≪≫ pullback.congrHom rfl specOverSpec_over ≪≫ pullbackSpecIso A B R

@[simp, reassoc]
private theorem pullbackSpecSymmIso_hom_left :
    (pullbackSpecSymmIso A B R).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] R))) =
      pullback.snd (Spec (.of R) ↘ Spec (.of A))
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  simp [pullbackSpecSymmIso]

@[simp, reassoc]
private theorem pullbackSpecSymmIso_inv_snd :
    (pullbackSpecSymmIso A B R).inv ≫
      pullback.snd (Spec (.of R) ↘ Spec (.of A))
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) =
      Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] R))) := by
  rw [Iso.inv_comp_eq, pullbackSpecSymmIso_hom_left]

@[simp, reassoc]
private theorem pullbackSpecSymmIso_inv_fst :
    (pullbackSpecSymmIso A B R).inv ≫
      pullback.fst (Spec (.of R) ↘ Spec (.of A))
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
  simp [pullbackSpecSymmIso]

end PullbackSpecSymm

section AffineSchemeRepresentability

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

omit [Module.Finite A B] [Module.Projective A B] in
private def specWeilRestrictionCounitAux (W : Type u) [CommRing W] [Algebra A W]
    (π : C →ₐ[B] B ⊗[A] W) :
    (weilRestrictionPresheaf (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec (.of C))).obj (op (Over.mk (Spec (.of W) ↘ Spec (.of A)))) := by
  let f : pullback (Spec (.of W) ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) ⟶ Spec (.of C) :=
    (pullbackSpecSymmIso A B W).hom ≫ Spec.map (CommRingCat.ofHom π.toRingHom)
  have hCB : Spec (.of C) ↘ Spec (.of B) = Spec.map (CommRingCat.ofHom (algebraMap B C)) :=
    specOverSpec_over
  have halg : π.toRingHom.comp (algebraMap B C) = algebraMap B (B ⊗[A] W) :=
    RingHom.ext π.commutes
  have hf : f ≫ (Spec (.of C) ↘ Spec (.of B)) =
      pullback.snd (Spec (.of W) ↘ Spec (.of A))
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    rw [hCB, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, halg,
      pullbackSpecSymmIso_hom_left]
  exact Over.homMk f hf

omit [CommRing C] [Algebra B C] [Module.Finite A B] [Module.Projective A B] in
private theorem hlTensor_pullbackSpecSymmIso {W R : Type u} [CommRing W] [CommRing R]
    [Algebra A W] [Algebra A R] (f : W →ₐ[A] R)
    (hcomm : Spec (.of R) ↘ Spec (.of A) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Spec (.of W) ↘ Spec (.of A))) :
    pullback.map (Spec (.of R) ↘ Spec (.of A)) (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec (.of W) ↘ Spec (.of A)) (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom f.toRingHom)) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, ← hcomm])
        (by rw [Category.id_comp, Category.comp_id]) ≫
      (pullbackSpecSymmIso A B W).hom =
    (pullbackSpecSymmIso A B R).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lTensor (S := B) B f).toRingHom) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullbackSpecSymmIso_inv_fst_assoc, ← Spec.map_comp,
      Category.assoc, pullbackSpecSymmIso_inv_fst, ← Spec.map_comp]
    congr 1
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecSymmIso_inv_snd,
      Category.assoc, pullbackSpecSymmIso_inv_snd, ← Spec.map_comp]
    congr 1; ext b; simp

omit [Module.Finite A B] [Module.Projective A B] in
private theorem specWeilRestrictionCounitAux_bijective (W : Type u) [CommRing W] [Algebra A W]
    (π : C →ₐ[B] B ⊗[A] W)
    (hequiv : ∀ (R : Type u) [CommRing R] [Algebra A R],
      Function.Bijective (fun f : W →ₐ[A] R ↦
        (Algebra.TensorProduct.lTensor (S := B) B f).comp π))
    (R : Type u) [CommRing R] [Algebra A R] :
    Function.Bijective
      ((yonedaEquiv.symm (specWeilRestrictionCounitAux A B C W π)).app
        (op (Over.mk (Spec (.of R) ↘ Spec (.of A))))) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let TW : Over (Spec (.of A)) := Over.mk (Spec (.of W) ↘ Spec (.of A))
  let TR : Over (Spec (.of A)) := Over.mk (Spec (.of R) ↘ Spec (.of A))
  let η : yoneda.obj TW ⟶ weilRestrictionPresheaf g (Spec (.of C)) :=
    yonedaEquiv.symm (specWeilRestrictionCounitAux A B C W π)
  let eLeft : (TR ⟶ TW) ≃ (W →ₐ[A] R) :=
    (Equiv.mk
      (fun u ↦ (⟨u.left, ⟨Over.w u⟩⟩ :
        {f : Spec (.of R) ⟶ Spec (.of W) // f.IsOver (Spec (.of A))}))
      (fun f ↦ Over.homMk f.1 f.2.1)
      (fun _ ↦ Over.OverMorphism.ext rfl) (fun _ ↦ rfl)).trans
      TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom
  have hBR : Spec (.of (B ⊗[A] R)) ↘ Spec (.of B) =
      Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] R))) := specOverSpec_over
  have hePull : (pullbackSpecSymmIso A B R).hom ≫ (Spec (.of (B ⊗[A] R)) ↘ Spec (.of B)) =
      pullback.snd (Spec (.of R) ↘ Spec (.of A)) g := by
    rw [hBR, pullbackSpecSymmIso_hom_left]
  let ePullOver : Over.mk (pullback.snd (Spec (.of R) ↘ Spec (.of A)) g) ≅
      Over.mk (Spec (.of (B ⊗[A] R)) ↘ Spec (.of B)) :=
    Over.isoMk (pullbackSpecSymmIso A B R) hePull
  let eRight :
      (Over.mk (pullback.snd (Spec (.of R) ↘ Spec (.of A)) g) ⟶
        (Spec (.of C)).asOver (Spec (.of B))) ≃ (C →ₐ[B] B ⊗[A] R) :=
    ePullOver.homFromEquiv.trans <|
      (Equiv.mk
        (fun u ↦ (⟨u.left, ⟨Over.w u⟩⟩ :
          {f : Spec (.of (B ⊗[A] R)) ⟶ Spec (.of C) // f.IsOver (Spec (.of B))}))
        (fun f ↦ Over.homMk f.1 f.2.1)
        (fun _ ↦ Over.OverMorphism.ext rfl) (fun _ ↦ rfl)).trans
        TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom
  let eHom : (W →ₐ[A] R) → (C →ₐ[B] B ⊗[A] R) :=
    fun f ↦ (Algebra.TensorProduct.lTensor (S := B) B f).comp π
  have hEq (u : TR ⟶ TW) :
      (η.app (op TR) u :
        Over.mk (pullback.snd (Spec (.of R) ↘ Spec (.of A)) g) ⟶
          (Spec (.of C)).asOver (Spec (.of B))) =
        eRight.symm (eHom (eLeft u)) := by
    have h1 : η.app (op TR) u =
        (weilRestrictionPresheaf g (Spec (.of C))).map u.op
          (specWeilRestrictionCounitAux A B C W π) :=
      yonedaEquiv_symm_app_apply (specWeilRestrictionCounitAux A B C W π) (op TR) u
    have h1' : (η.app (op TR) u :
        Over.mk (pullback.snd (Spec (.of R) ↘ Spec (.of A)) g) ⟶
          (Spec (.of C)).asOver (Spec (.of B))) =
        (Over.pullback g).map u ≫ specWeilRestrictionCounitAux A B C W π := h1
    rw [h1']
    apply Over.OverMorphism.ext
    have hu : Spec.map (CommRingCat.ofHom (eLeft u : W →+* R)) = u.left :=
      TauCeti.AlgebraicGeometry.spec_map_specOverHomEquivAlgHom ⟨u.left, ⟨Over.w u⟩⟩
    have hcomm : Spec (.of R) ↘ Spec (.of A) =
        Spec.map (CommRingCat.ofHom (eLeft u).toRingHom) ≫ (Spec (.of W) ↘ Spec (.of A)) := by
      have hw : u.left ≫ (Spec (.of W) ↘ Spec (.of A)) = (Spec (.of R) ↘ Spec (.of A)) :=
        Over.w u
      exact hw.symm.trans (congrArg (· ≫ (Spec (.of W) ↘ Spec (.of A))) hu.symm)
    have hpb : ((Over.pullback g).map u).left =
        pullback.map (Spec (.of R) ↘ Spec (.of A)) g (Spec (.of W) ↘ Spec (.of A)) g
          (Spec.map (CommRingCat.ofHom (eLeft u).toRingHom)) (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, ← hcomm])
          (by rw [Category.id_comp, Category.comp_id]) := by
      apply pullback.hom_ext
      · have hfst : ((Over.pullback g).map u).left ≫ pullback.fst TW.hom g =
            pullback.fst TR.hom g ≫ u.left := pullback.lift_fst _ _ _
        rw [hfst]
        dsimp only [TW, TR, Over.mk_hom]
        rw [pullback.lift_fst, ← hu]
        rfl
      · have hsnd : ((Over.pullback g).map u).left ≫ pullback.snd TW.hom g =
            pullback.snd TR.hom g := pullback.lift_snd _ _ _
        rw [hsnd]
        dsimp only [TW, TR, Over.mk_hom]
        rw [pullback.lift_snd, Category.comp_id]
    have hRHS : (eRight.symm (eHom (eLeft u))).left =
        (pullbackSpecSymmIso A B R).hom ≫
          Spec.map (CommRingCat.ofHom (eHom (eLeft u)).toRingHom) := by
      have h2 : (eRight.symm (eHom (eLeft u))).left =
          (pullbackSpecSymmIso A B R).hom ≫
            (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm (eHom (eLeft u))).1 := rfl
      exact h2.trans (congrArg ((pullbackSpecSymmIso A B R).hom ≫ ·)
        (TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply _))
    have hLHS : ((Over.pullback g).map u ≫ specWeilRestrictionCounitAux A B C W π).left =
        ((Over.pullback g).map u).left ≫ (pullbackSpecSymmIso A B W).hom ≫
          Spec.map (CommRingCat.ofHom π.toRingHom) :=
      rfl
    have hMid : ((Over.pullback g).map u).left ≫ (pullbackSpecSymmIso A B W).hom ≫
          Spec.map (CommRingCat.ofHom π.toRingHom) =
        (pullbackSpecSymmIso A B R).hom ≫
          Spec.map (CommRingCat.ofHom (eHom (eLeft u)).toRingHom) := by
      rw [hpb, ← Category.assoc, hlTensor_pullbackSpecSymmIso A B (eLeft u) hcomm,
        Category.assoc, ← Spec.map_comp]
      rfl
    exact hLHS.trans (hMid.trans hRHS.symm)
  have hEq_fun : (fun u : TR ⟶ TW ↦
      (η.app (op TR) u :
        Over.mk (pullback.snd (Spec (.of R) ↘ Spec (.of A)) g) ⟶
          (Spec (.of C)).asOver (Spec (.of B)))) =
      eRight.symm ∘ eHom ∘ eLeft := funext hEq
  change Function.Bijective (fun u : TR ⟶ TW ↦
    (η.app (op TR) u :
      Over.mk (pullback.snd (Spec (.of R) ↘ Spec (.of A)) g) ⟶
        (Spec (.of C)).asOver (Spec (.of B))))
  rw [hEq_fun]
  exact eRight.symm.bijective.comp ((hequiv R).comp eLeft.bijective)

omit [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Module.Finite A B] [Module.Projective A B] in
private theorem exists_iso_spec_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (X ≅ Spec (.of R)) :=
  ⟨Γ(X, ⊤), inferInstance,
    ⟨X.isoSpec ≪≫ Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, ⊤))).op⟩⟩

omit [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Module.Finite A B] [Module.Projective A B] in
private theorem bijective_app_of_iso.{v, w} {𝒞 : Type w} [Category.{v} 𝒞] {X Y Z : 𝒞}
    {F : 𝒞ᵒᵖ ⥤ Type v} (η : yoneda.obj X ⟶ F) (e : Y ≅ Z)
    (hZ : Function.Bijective (η.app (op Z))) :
    Function.Bijective (η.app (op Y)) := by
  have hnat (x : Y ⟶ X) : η.app (op Z) (e.inv ≫ x) = F.map e.inv.op (η.app (op Y) x) :=
    NatTrans.naturality_apply η e.inv.op x
  have hinj : Function.Injective (F.map e.inv.op) := fun a b hab ↦ by
    simpa only [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
      Functor.map_id_apply] using congrArg (F.map e.hom.op) hab
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have h1 : e.inv ≫ x = e.inv ≫ y :=
      hZ.1 ((hnat x).trans ((congrArg _ hxy).trans (hnat y).symm))
    simpa only [Iso.hom_inv_id_assoc] using congrArg (e.hom ≫ ·) h1
  · obtain ⟨u, hu⟩ := hZ.2 (F.map e.inv.op z)
    exact ⟨e.hom ≫ u, hinj (by rw [← hnat (e.hom ≫ u), Iso.inv_hom_id_assoc, hu])⟩

omit [Module.Finite A B] [Module.Projective A B] in
private theorem specWeilRestrictionCounitAux_bijective_of_isAffine (W : Type u) [CommRing W]
    [Algebra A W] (π : C →ₐ[B] B ⊗[A] W)
    (hequiv : ∀ (R : Type u) [CommRing R] [Algebra A R],
      Function.Bijective (fun f : W →ₐ[A] R ↦
        (Algebra.TensorProduct.lTensor (S := B) B f).comp π))
    (T : Over (Spec (.of A))) (hAff : IsAffine T.left) :
    Function.Bijective
      ((yonedaEquiv.symm (specWeilRestrictionCounitAux A B C W π)).app (op T)) := by
  obtain ⟨R, _, ⟨eSpec⟩⟩ := @exists_iso_spec_of_isAffine T.left hAff
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (eSpec.inv ≫ T.hom)
  let _ : Algebra A R := ψ.hom.toAlgebra
  have hψeq : CommRingCat.ofHom (algebraMap A R) = ψ := CommRingCat.hom_ext rfl
  have halg : (Spec (.of R) ↘ Spec (.of A)) = eSpec.inv ≫ T.hom := by
    rw [specOverSpec_over, hψeq, hψ]
  exact bijective_app_of_iso (yonedaEquiv.symm (specWeilRestrictionCounitAux A B C W π))
    (Over.isoMk eSpec (by dsimp only [Over.mk_hom]; rw [halg, Iso.hom_inv_id_assoc]))
    (specWeilRestrictionCounitAux_bijective A B C W π hequiv R)

omit [Module.Finite A B] [Module.Projective A B] in
private def specWeilRestrictionIsoAux (W : Type u) [CommRing W] [Algebra A W]
    (π : C →ₐ[B] B ⊗[A] W)
    (hequiv : ∀ (R : Type u) [CommRing R] [Algebra A R],
      Function.Bijective (fun f : W →ₐ[A] R ↦
        (Algebra.TensorProduct.lTensor (S := B) B f).comp π)) :
    yoneda.obj ((Spec (.of W)).asOver (Spec (.of A))) ≅
      weilRestrictionPresheaf (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C)) :=
  have _ : IsIso (yonedaEquiv.symm (specWeilRestrictionCounitAux A B C W π)) :=
    isIso_to_weilRestrictionPresheaf_of_isAffine _ _
      (specWeilRestrictionCounitAux_bijective_of_isAffine A B C W π hequiv)
  have hTW : (Spec (.of W)).asOver (Spec (.of A)) = Over.mk (Spec (.of W) ↘ Spec (.of A)) := rfl
  eqToIso (congrArg yoneda.obj hTW) ≪≫
    asIso (yonedaEquiv.symm (specWeilRestrictionCounitAux A B C W π))

/-- Natural isomorphism `yoneda.obj ((Spec (GeneralWeilRestriction A B C)).asOver (Spec A)) ≅
weilRestrictionPresheaf (Spec.map (algebraMap A B)) (Spec C)` over all `Spec A`-schemes. -/
def specGeneralWeilRestrictionIso :
    yoneda.obj ((Spec (.of (GeneralWeilRestriction A B C))).asOver (Spec (.of A))) ≅
      weilRestrictionPresheaf (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C)) :=
  specWeilRestrictionIsoAux A B C (GeneralWeilRestriction A B C)
    (GeneralWeilRestriction.universalPoint A B C)
    fun R _ _ ↦ (GeneralWeilRestriction.homEquiv A B C R).bijective

/-- **`Spec (GeneralWeilRestriction A B C)` is the scheme Weil restriction of `Spec C`.** -/
theorem isWeilRestriction_spec_generalWeilRestriction :
    IsWeilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C))
      (Spec (.of (GeneralWeilRestriction A B C))) :=
  (isWeilRestriction_def _ _ _).2 ⟨specGeneralWeilRestrictionIso A B C⟩

/-- **Existence of affine Weil restrictions along finite projective `Spec B ⟶ Spec A`.** -/
instance hasWeilRestriction_spec :
    HasWeilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C)) :=
  (isWeilRestriction_spec_generalWeilRestriction A B C).hasWeilRestriction

/-- `weilRestriction (Spec B ⟶ Spec A) (Spec C)` is canonically isomorphic to
`Spec (GeneralWeilRestriction A B C)`. -/
def weilRestrictionSpecIso :
    weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C)) ≅
      Spec (.of (GeneralWeilRestriction A B C)) :=
  ((Over.forget (Spec (.of A))).mapIso
    ((Functor.representableByEquiv.symm (specGeneralWeilRestrictionIso A B C)).uniqueUpToIso
      (weilRestrictionRepresentableBy
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C))))).symm

@[simp, reassoc]
theorem weilRestrictionSpecIso_hom_over :
    (weilRestrictionSpecIso A B C).hom ≫
        (Spec (.of (GeneralWeilRestriction A B C)) ↘ Spec (.of A)) =
      (weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C)) ↘
        Spec (.of A)) :=
  Over.w ((Functor.representableByEquiv.symm (specGeneralWeilRestrictionIso A B C)).uniqueUpToIso
    (weilRestrictionRepresentableBy
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C)))).inv

@[simp, reassoc]
theorem weilRestrictionSpecIso_inv_over :
    (weilRestrictionSpecIso A B C).inv ≫
        (weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C)) ↘
          Spec (.of A)) =
      (Spec (.of (GeneralWeilRestriction A B C)) ↘ Spec (.of A)) := by
  rw [← weilRestrictionSpecIso_hom_over, Iso.inv_hom_id_assoc]

/-- When `C` is finitely presented over `B`, `Spec (TauCeti.Algebra.WeilRestriction A B C)` is a
Weil restriction of `Spec C` along `Spec B ⟶ Spec A`. -/
theorem isWeilRestriction_spec_weilRestriction [Algebra.FinitePresentation B C] :
    IsWeilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of C))
      (Spec (.of (TauCeti.Algebra.WeilRestriction A B C))) := by
  let eAlg := GeneralWeilRestriction.equivWeilRestriction A B C
  let eSpec : Spec (.of (TauCeti.Algebra.WeilRestriction A B C)) ≅
      Spec (.of (GeneralWeilRestriction A B C)) :=
    { hom := Spec.map (CommRingCat.ofHom eAlg.toAlgHom.toRingHom)
      inv := Spec.map (CommRingCat.ofHom eAlg.symm.toAlgHom.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
        congr 2; ext x; exact eAlg.apply_symm_apply x
      inv_hom_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
        congr 2; ext x; exact eAlg.symm_apply_apply x }
  have hGA : Spec (.of (GeneralWeilRestriction A B C)) ↘ Spec (.of A) =
      Spec.map (CommRingCat.ofHom (algebraMap A (GeneralWeilRestriction A B C))) :=
    specOverSpec_over
  have hTA : Spec (.of (TauCeti.Algebra.WeilRestriction A B C)) ↘ Spec (.of A) =
      Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.Algebra.WeilRestriction A B C))) :=
    specOverSpec_over
  have heOver : eSpec.hom ≫ (Spec (.of (GeneralWeilRestriction A B C)) ↘ Spec (.of A)) =
      Spec (.of (TauCeti.Algebra.WeilRestriction A B C)) ↘ Spec (.of A) := by
    rw [hGA, hTA]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext a; exact eAlg.commutes a
  let eOver :
      (Spec (.of (TauCeti.Algebra.WeilRestriction A B C))).asOver (Spec (.of A)) ≅
        (Spec (.of (GeneralWeilRestriction A B C))).asOver (Spec (.of A)) :=
    Over.isoMk eSpec heOver
  exact (isWeilRestriction_def _ _ _).2
    ⟨yoneda.mapIso eOver ≪≫ specGeneralWeilRestrictionIso A B C⟩

end AffineSchemeRepresentability

end GeneralAffine

/-! ### 3. Concrete Non-Vacuity Witnesses (`DualNumber ℤ` and `Polynomial (DualNumber ℤ)`) -/

section NonVacuity

private def dualNumberLinearEquivFin2 (R : Type*) [CommRing R] :
    DualNumber R ≃ₗ[R] (Fin 2 → R) where
  toFun x i := if i = 0 then x.fst else x.snd
  map_add' x y := funext fun i ↦ by simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' r x := funext fun i ↦ by simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
  invFun f := TrivSqZeroExt.inl (f 0) + TrivSqZeroExt.inr (f 1)
  left_inv x := by ext <;> simp
  right_inv f := funext fun i ↦ by fin_cases i <;> simp

/-- `DualNumber R` is finite as an `R`-module for every commutative ring `R`. -/
instance instModuleFiniteDualNumber (R : Type*) [CommRing R] : Module.Finite R (DualNumber R) :=
  Module.Finite.equiv (dualNumberLinearEquivFin2 R).symm

/-- `DualNumber R` is projective as an `R`-module for every commutative ring `R`. -/
instance instModuleProjectiveDualNumber (R : Type*) [CommRing R] :
    Module.Projective R (DualNumber R) :=
  Module.Projective.of_equiv (dualNumberLinearEquivFin2 R).symm

/-- Non-vacuity witness for the affine Weil restriction algebra of `Polynomial (DualNumber ℤ)`
over `DualNumber ℤ` down to `ℤ`. -/
instance GeneralWeilRestriction.instNontrivialDualNumberInt :
    Nontrivial (GeneralWeilRestriction ℤ (DualNumber ℤ) (Polynomial (DualNumber ℤ))) := by
  let B := DualNumber ℤ
  let C := Polynomial B
  let eB : B ⊗[ℤ] ℤ ≃ₐ[B] B := Algebra.TensorProduct.rid ℤ B B
  let φ : C →ₐ[B] B ⊗[ℤ] ℤ := eB.symm.toAlgHom.comp (Polynomial.aeval (0 : B))
  let g : GeneralWeilRestriction ℤ B C →ₐ[ℤ] ℤ :=
    (GeneralWeilRestriction.homEquiv ℤ B C ℤ).symm φ
  exact ⟨0, 1, fun h ↦ zero_ne_one ((map_zero g).symm.trans ((congrArg g h).trans (map_one g)))⟩

/-- **Non-vacuity witness for `Spec ℤ`-points of the tangent bundle of `𝔸¹_ℤ`.** -/
instance instNontrivialWeilRestrictionDualNumberIntPoints :
    Nontrivial
      {f : Spec (.of ℤ) ⟶
          weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ))))
            (Spec (.of (Polynomial (DualNumber ℤ)))) //
        f.IsOver (Spec (.of ℤ))} := by
  let B := DualNumber ℤ
  let C := Polynomial B
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
  let ePull := pullbackSpecSymmIso ℤ B ℤ
  let eB : B ⊗[ℤ] ℤ ≃ₐ[B] B := Algebra.TensorProduct.rid ℤ B B
  let φ₀ : C →ₐ[B] B ⊗[ℤ] ℤ := eB.symm.toAlgHom.comp (Polynomial.aeval (0 : B))
  let φε : C →ₐ[B] B ⊗[ℤ] ℤ := eB.symm.toAlgHom.comp (Polynomial.aeval (DualNumber.eps : B))
  have hne_alg : φ₀ ≠ φε := by
    intro h
    have hX : eB (φ₀ Polynomial.X) = eB (φε Polynomial.X) :=
      congrArg (fun f ↦ eB (f Polynomial.X)) h
    have h0 : eB (φ₀ Polynomial.X) = 0 := by
      change eB (eB.symm ((Polynomial.aeval (0 : B)) Polynomial.X)) = 0
      rw [eB.apply_symm_apply, Polynomial.aeval_X]
    have hε : eB (φε Polynomial.X) = DualNumber.eps := by
      change eB (eB.symm ((Polynomial.aeval (DualNumber.eps : B)) Polynomial.X)) = DualNumber.eps
      rw [eB.apply_symm_apply, Polynomial.aeval_X]
    rw [h0, hε] at hX
    have h1 : (0 : ℤ) = 1 := congrArg TrivSqZeroExt.snd hX
    omega
  let s₀ := TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm φ₀
  let sε := TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm φε
  have hs_ne : s₀.1 ≠ sε.1 := fun h ↦ hne_alg (by
    apply TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm.injective
    exact Subtype.ext h)
  let p₀ : pullback (Spec (.of ℤ) ↘ Spec (.of ℤ)) g ⟶ Spec (.of C) := ePull.hom ≫ s₀.1
  let pε : pullback (Spec (.of ℤ) ↘ Spec (.of ℤ)) g ⟶ Spec (.of C) := ePull.hom ≫ sε.1
  have hBB : Spec (.of (B ⊗[ℤ] ℤ)) ↘ Spec (.of B) =
      Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[ℤ] ℤ))) := specOverSpec_over
  have hp₀ : p₀.IsOver (Spec (.of B)) := ⟨by
    change (ePull.hom ≫ s₀.1) ≫ (Spec (.of C) ↘ Spec (.of B)) = _
    rw [Category.assoc, s₀.2.1, hBB, pullbackSpecSymmIso_hom_left]; rfl⟩
  have hpε : pε.IsOver (Spec (.of B)) := ⟨by
    change (ePull.hom ≫ sε.1) ≫ (Spec (.of C) ↘ Spec (.of B)) = _
    rw [Category.assoc, sε.2.1, hBB, pullbackSpecSymmIso_hom_left]; rfl⟩
  refine ⟨(weilRestrictionHomEquiv g (Spec (.of C)) (Spec (.of ℤ))).symm ⟨p₀, hp₀⟩,
    (weilRestrictionHomEquiv g (Spec (.of C)) (Spec (.of ℤ))).symm ⟨pε, hpε⟩, ?_⟩
  intro h
  have hp : p₀ = pε := congrArg Subtype.val
    ((weilRestrictionHomEquiv g (Spec (.of C)) (Spec (.of ℤ))).symm.injective h)
  exact hs_ne ((cancel_epi ePull.hom).1 hp)

/-- **Underlying carrier non-vacuity witness.** -/
instance instNontrivialWeilRestrictionDualNumberInt :
    Nontrivial
      (weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ))))
        (Spec (.of (Polynomial (DualNumber ℤ))))) := by
  let B := DualNumber ℤ
  let C := Polynomial B
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
  let WScheme := weilRestriction g (Spec (.of C))
  obtain ⟨f, _⟩ := exists_pair_ne
    {f : Spec (.of ℤ) ⟶ WScheme // f.IsOver (Spec (.of ℤ))}
  have hbot_prime : (⊥ : Ideal ℤ).IsPrime :=
    ⟨fun h ↦ one_ne_zero ((Submodule.mem_bot ℤ).1 (h ▸ Submodule.mem_top)),
      fun {a b} hab ↦ (mul_eq_zero.1 ((Submodule.mem_bot ℤ).1 hab)).imp
        (Submodule.mem_bot ℤ).2 (Submodule.mem_bot ℤ).2⟩
  let p₀ : PrimeSpectrum ℤ := ⟨⊥, hbot_prime⟩
  have hne_top : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
    intro htop
    have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem; omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : ℤ)}) hne_top
  let pm : PrimeSpectrum ℤ := ⟨m, hm_max.isPrime⟩
  refine ⟨f.1 p₀, f.1 pm, fun h ↦ ?_⟩
  have hcomp : (f.1 ≫ (WScheme ↘ Spec (.of ℤ))) p₀ = (f.1 ≫ (WScheme ↘ Spec (.of ℤ))) pm :=
    congrArg (WScheme ↘ Spec (.of ℤ)) h
  rw [f.2.1] at hcomp
  have hid : Spec (.of ℤ) ↘ Spec (.of ℤ) = 𝟙 (Spec (.of ℤ)) := by
    rw [specOverSpec_over]; change Spec.map (CommRingCat.ofHom (RingHom.id ℤ)) = _; simp
  rw [hid] at hcomp
  change p₀ = pm at hcomp
  have h2m : (2 : ℤ) ∈ pm.asIdeal := hm_le (Ideal.subset_span rfl)
  rw [← congrArg PrimeSpectrum.asIdeal hcomp] at h2m
  exact absurd ((Submodule.mem_bot ℤ).1 h2m) (by decide)

/-- Non-vacuity witness exercising `weilRestrictionSpecIso` and `GeneralWeilRestriction.homEquiv`
over a nontrivial ring. -/
example :
    ∃ (f₁ f₂ :
      Spec (.of ℤ) ⟶
        weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ))))
          (Spec (.of (Polynomial (DualNumber ℤ))))),
      f₁.IsOver (Spec (.of ℤ)) ∧ f₂.IsOver (Spec (.of ℤ)) ∧ f₁ ≠ f₂ := by
  obtain ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩, hne⟩ :=
    exists_pair_ne
      {f : Spec (.of ℤ) ⟶
          weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ))))
            (Spec (.of (Polynomial (DualNumber ℤ)))) //
        f.IsOver (Spec (.of ℤ))}
  exact ⟨f₁, f₂, hf₁, hf₂, fun h ↦ hne (Subtype.ext h)⟩

end NonVacuity

end AlgebraicGeometry
