/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Ferrand Pushouts and Coequalizers of Affine Schemes

This module establishes the affine Ferrand pushout theorem (along closed immersions), the affine
scheme coequalizer theorem along two closed immersions, and flat base change compatibility for
ring pullbacks and ring equalizers.

## Main declarations

* `RingHom.isIntegral_eqLocus_pullback`: for surjective ring homomorphisms `f : A →+* C` and
  `g : B →+* C`, `A × B` is integral over the fiber product subring `A ×_C B`.
* `RingHom.pullbackSubalgebra`, `RingHom.equalizerBaseChangeAlgEquiv`, and
  `RingHom.pullbackBaseChangeAlgEquiv`: compatibility of algebra equalizers and pullbacks with flat
  base change `S ⊗[R] -`.
* `AlgebraicGeometry.Scheme.isIntegralHom_spec_pullbackSubring`,
  `AlgebraicGeometry.Scheme.isClosedImmersion_spec_pullbackFst`,
  `AlgebraicGeometry.Scheme.isClosedImmersion_spec_pullbackSnd`, and
  `AlgebraicGeometry.Scheme.ferrandConditions_of_surjective`: closed immersion, integrality, and
  Ferrand fiber conditions for affine pushout data.
* `AlgebraicGeometry.Scheme.isPushout_spec_ringPullback`: `Spec (A ×_C B)` is the pushout of
  `Spec A` and `Spec B` along `Spec C` in `Scheme` when `f : A ⟶ C` and `g : B ⟶ C` are
  surjective.
* `AlgebraicGeometry.Scheme.isColimit_spec_ringEqualizer`: `Spec E` is the coequalizer of
  `Spec C ⇉ Spec A` in `Scheme` when `E` is the ring equalizer of surjective homomorphisms
  `p₁, p₂ : A ⟶ C` with `A` integral over `E` and `E → C` surjective.
* `AlgebraicGeometry.Scheme.pullbackSpecPullbackIso` and
  `AlgebraicGeometry.Scheme.pullbackSpecEqualizerIso`: flat base change scheme isomorphisms via
  `pullbackSpecIso`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open scoped TensorProduct

namespace RingHom

section PullbackIntegrality

/-- For surjective ring homomorphisms `f : A →+* C` and `g : B →+* C`, the product `A × B` is
integral over the fiber product subring `eqLocus (f.comp fst) (g.comp snd)`. -/
theorem isIntegral_eqLocus_pullback {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (g : B →+* C) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Algebra.IsIntegral
      (RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B))) (A × B) := by
  let P := RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B))
  refine ⟨fun ⟨a, b⟩ ↦ ?_⟩
  obtain ⟨b', hb'⟩ := hg (f a)
  obtain ⟨a', ha'⟩ := hf (g b)
  let p₁ : P := ⟨(a, b'), by dsimp [P]; rw [RingHom.mem_eqLocus]; simp [hb']⟩
  let p₂ : P := ⟨(a', b), by dsimp [P]; rw [RingHom.mem_eqLocus]; simp [ha']⟩
  refine ⟨(Polynomial.X - Polynomial.C p₁) * (Polynomial.X - Polynomial.C p₂),
    (Polynomial.monic_X_sub_C p₁).mul (Polynomial.monic_X_sub_C p₂), ?_⟩
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  change ((a, b) - (a, b')) * ((a, b) - (a', b)) = (0, 0)
  ext <;> simp

end PullbackIntegrality

section FlatBaseChange

/-- The fiber product of two `R`-algebra homomorphisms `f : A →ₐ[R] C` and `g : B →ₐ[R] C` as an
`R`-subalgebra of `A × B`. -/
@[expose] def pullbackSubalgebra {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    Subalgebra R (A × B) :=
  AlgHom.equalizer (f.comp (AlgHom.fst R A B)) (g.comp (AlgHom.snd R A B))

/-- Definitional characterization of `RingHom.pullbackSubalgebra`. -/
theorem pullbackSubalgebra_def {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    pullbackSubalgebra f g =
      AlgHom.equalizer (f.comp (AlgHom.fst R A B)) (g.comp (AlgHom.snd R A B)) :=
  rfl

/-- Membership criterion for `RingHom.pullbackSubalgebra`. -/
@[simp]
theorem mem_pullbackSubalgebra {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (x : A × B) :
    x ∈ pullbackSubalgebra f g ↔ f x.1 = g x.2 :=
  Iff.rfl

private theorem mem_range_lTensor_subalgebra_iff {R S A C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) (P : Subalgebra R A) (hP : ∀ a, a ∈ P ↔ p₁ a = p₂ a)
    (x : S ⊗[R] A) :
    x ∈ LinearMap.range (P.toSubmodule.subtype.lTensor S) ↔
      Algebra.TensorProduct.map (AlgHom.id S S) p₁ x =
        Algebra.TensorProduct.map (AlgHom.id S S) p₂ x := by
  let d : A →ₗ[R] C := p₁.toLinearMap - p₂.toLinearMap
  have hex : Function.Exact P.toSubmodule.subtype d := by
    rw [LinearMap.exact_iff]
    ext a
    simp only [LinearMap.mem_range, Submodule.coe_subtype, Subtype.exists,
      Subalgebra.mem_toSubmodule, exists_prop, exists_eq_right, LinearMap.mem_ker, d,
      LinearMap.sub_apply, AlgHom.toLinearMap_apply, sub_eq_zero]
    exact (hP a).symm
  have hlt := Module.Flat.lTensor_exact S hex
  rw [← hlt.linearMap_ker_eq, LinearMap.mem_ker]
  have hd : d.lTensor S x =
      (Algebra.TensorProduct.map (AlgHom.id S S) p₁) x -
        (Algebra.TensorProduct.map (AlgHom.id S S) p₂) x := by
    induction x with
    | tmul s a => simp [d]
    | add y z hy hz => simp [map_add, hy, hz, sub_add_sub_comm]
  rw [hd, sub_eq_zero]

private theorem lTensor_subalgebra_eq_map {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring A] [Algebra R A] (P : Subalgebra R A) (z : S ⊗[R] P) :
    P.toSubmodule.subtype.lTensor S z = Algebra.TensorProduct.map (AlgHom.id S S) P.val z := by
  induction z with
  | tmul s x => rfl
  | add y z hy hz =>
      simp only [map_add]
      exact congrArg₂ (· + ·) hy hz

private noncomputable def equalizerBaseChangeHom {R S A C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) :
    S ⊗[R] (AlgHom.equalizer p₁ p₂) →ₐ[S]
      AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
        (Algebra.TensorProduct.map (AlgHom.id S S) p₂) :=
  (Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.equalizer p₁ p₂).val).codRestrict _
    fun z ↦ (AlgHom.mem_equalizer _ _ _).mpr <|
      (mem_range_lTensor_subalgebra_iff p₁ p₂ _ (fun _ ↦ AlgHom.mem_equalizer _ _ _) _).mp
        ⟨z, lTensor_subalgebra_eq_map _ z⟩

private theorem equalizerBaseChangeHom_bijective {R S A C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) : Function.Bijective (equalizerBaseChangeHom (S := S) p₁ p₂) :=
  ⟨fun _ _ hxy ↦
    Module.Flat.lTensor_preserves_injective_linearMap (R := R) (M := S)
      (AlgHom.equalizer p₁ p₂).toSubmodule.subtype Subtype.val_injective
      (congrArg Subtype.val hxy),
    fun ⟨w, hw⟩ ↦ by
      obtain ⟨z, hz⟩ :=
        (mem_range_lTensor_subalgebra_iff p₁ p₂ (AlgHom.equalizer p₁ p₂)
          (fun _ ↦ AlgHom.mem_equalizer _ _ _) w).mpr hw
      refine ⟨z, Subtype.ext ?_⟩
      change Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.equalizer p₁ p₂).val z = w
      rw [← lTensor_subalgebra_eq_map, hz]⟩

/-- Flat base change commutes with equalizers of `R`-algebra homomorphisms. -/
noncomputable def equalizerBaseChangeAlgEquiv {R S A C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) :
    S ⊗[R] (AlgHom.equalizer p₁ p₂) ≃ₐ[S]
      AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
        (Algebra.TensorProduct.map (AlgHom.id S S) p₂) :=
  AlgEquiv.ofBijective (equalizerBaseChangeHom p₁ p₂) (equalizerBaseChangeHom_bijective p₁ p₂)

/-- The underlying element of `S ⊗[R] A` for `RingHom.equalizerBaseChangeAlgEquiv`. -/
@[simp]
theorem coe_equalizerBaseChangeAlgEquiv_apply {R S A C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) (z : S ⊗[R] (AlgHom.equalizer p₁ p₂)) :
    ((equalizerBaseChangeAlgEquiv p₁ p₂ z :
        AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
          (Algebra.TensorProduct.map (AlgHom.id S S) p₂)) : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.equalizer p₁ p₂).val z := by
  dsimp only [equalizerBaseChangeAlgEquiv]
  rw [AlgEquiv.ofBijective_apply]
  rfl

/-- Evaluation of `RingHom.equalizerBaseChangeAlgEquiv` on pure tensors. -/
theorem equalizerBaseChangeAlgEquiv_tmul {R S A C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) (s : S) (x : AlgHom.equalizer p₁ p₂) :
    ((equalizerBaseChangeAlgEquiv p₁ p₂ (s ⊗ₜ[R] x) :
        AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
          (Algebra.TensorProduct.map (AlgHom.id S S) p₂)) : S ⊗[R] A) =
      s ⊗ₜ[R] (x : A) := by
  simp

private theorem mem_pullback_prodRight_iff {R S A B C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C] [Algebra R C]
    (f : A →ₐ[R] C) (g : B →ₐ[R] C) (x : S ⊗[R] (A × B)) :
    x ∈ AlgHom.equalizer
        (Algebra.TensorProduct.map (AlgHom.id S S) (f.comp (AlgHom.fst R A B)))
        (Algebra.TensorProduct.map (AlgHom.id S S) (g.comp (AlgHom.snd R A B))) ↔
      Algebra.TensorProduct.prodRight R S S A B x ∈
        pullbackSubalgebra (Algebra.TensorProduct.map (AlgHom.id S S) f)
          (Algebra.TensorProduct.map (AlgHom.id S S) g) := by
  let p := Algebra.TensorProduct.prodRight R S S A B
  have h1 : ((Algebra.TensorProduct.map (AlgHom.id S S) f).comp
      (AlgHom.fst S (S ⊗[R] A) (S ⊗[R] B))).comp p.toAlgHom =
      Algebra.TensorProduct.map (AlgHom.id S S) (f.comp (AlgHom.fst R A B)) := by
    apply Algebra.TensorProduct.ext'
    intro s ⟨a, b⟩
    simp [p, Algebra.TensorProduct.prodRight_tmul]
  have h2 : ((Algebra.TensorProduct.map (AlgHom.id S S) g).comp
      (AlgHom.snd S (S ⊗[R] A) (S ⊗[R] B))).comp p.toAlgHom =
      Algebra.TensorProduct.map (AlgHom.id S S) (g.comp (AlgHom.snd R A B)) := by
    apply Algebra.TensorProduct.ext'
    intro s ⟨a, b⟩
    simp [p, Algebra.TensorProduct.prodRight_tmul]
  simp only [AlgHom.mem_equalizer, mem_pullbackSubalgebra]
  have h1x := AlgHom.congr_fun h1 x
  have h2x := AlgHom.congr_fun h2 x
  dsimp at h1x h2x
  rw [← h1x, ← h2x]

private noncomputable def pullbackBaseChangeHom {R S A B C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    S ⊗[R] pullbackSubalgebra f g →ₐ[S]
      pullbackSubalgebra (Algebra.TensorProduct.map (AlgHom.id S S) f)
        (Algebra.TensorProduct.map (AlgHom.id S S) g) :=
  ((Algebra.TensorProduct.prodRight R S S A B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) (pullbackSubalgebra f g).val)).codRestrict _
    fun z ↦ by
      have hz : Algebra.TensorProduct.map (AlgHom.id S S) (pullbackSubalgebra f g).val z ∈
          AlgHom.equalizer
            (Algebra.TensorProduct.map (AlgHom.id S S) (f.comp (AlgHom.fst R A B)))
            (Algebra.TensorProduct.map (AlgHom.id S S) (g.comp (AlgHom.snd R A B))) :=
        (mem_range_lTensor_subalgebra_iff
          (f.comp (AlgHom.fst R A B)) (g.comp (AlgHom.snd R A B)) (pullbackSubalgebra f g)
          (fun x ↦ mem_pullbackSubalgebra f g x) _).mp
            ⟨z, lTensor_subalgebra_eq_map _ z⟩
      exact (mem_pullback_prodRight_iff f g _).mp hz

private theorem pullbackBaseChangeHom_bijective {R S A B C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    Function.Bijective (pullbackBaseChangeHom (S := S) f g) := by
  let p := Algebra.TensorProduct.prodRight R S S A B
  refine ⟨fun z₁ z₂ h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hp : p (Algebra.TensorProduct.map (AlgHom.id S S) (pullbackSubalgebra f g).val z₁) =
        p (Algebra.TensorProduct.map (AlgHom.id S S) (pullbackSubalgebra f g).val z₂) :=
      congrArg Subtype.val h
    exact Module.Flat.lTensor_preserves_injective_linearMap (R := R) (M := S)
      (pullbackSubalgebra f g).toSubmodule.subtype Subtype.val_injective (p.injective hp)
  · have hmem : p.symm w ∈ AlgHom.equalizer
        (Algebra.TensorProduct.map (AlgHom.id S S) (f.comp (AlgHom.fst R A B)))
        (Algebra.TensorProduct.map (AlgHom.id S S) (g.comp (AlgHom.snd R A B))) :=
      (mem_pullback_prodRight_iff f g (p.symm w)).mpr (by simpa [p] using hw)
    obtain ⟨z, hz⟩ := (mem_range_lTensor_subalgebra_iff
      (f.comp (AlgHom.fst R A B)) (g.comp (AlgHom.snd R A B)) (pullbackSubalgebra f g)
      (fun x ↦ mem_pullbackSubalgebra f g x) (p.symm w)).mpr
      ((AlgHom.mem_equalizer _ _ _).mp hmem)
    refine ⟨z, Subtype.ext ?_⟩
    change p (Algebra.TensorProduct.map (AlgHom.id S S) (pullbackSubalgebra f g).val z) = w
    rw [← lTensor_subalgebra_eq_map, hz]
    simp [p]

/-- Flat base change commutes with fiber products of `R`-algebras. -/
noncomputable def pullbackBaseChangeAlgEquiv {R S A B C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    S ⊗[R] pullbackSubalgebra f g ≃ₐ[S]
      pullbackSubalgebra (Algebra.TensorProduct.map (AlgHom.id S S) f)
        (Algebra.TensorProduct.map (AlgHom.id S S) g) :=
  AlgEquiv.ofBijective (pullbackBaseChangeHom f g) (pullbackBaseChangeHom_bijective f g)

/-- The underlying element of `(S ⊗[R] A) × (S ⊗[R] B)` for
`RingHom.pullbackBaseChangeAlgEquiv`. -/
@[simp]
theorem coe_pullbackBaseChangeAlgEquiv_apply {R S A B C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (z : S ⊗[R] pullbackSubalgebra f g) :
    ((pullbackBaseChangeAlgEquiv f g z :
        pullbackSubalgebra (Algebra.TensorProduct.map (AlgHom.id S S) f)
          (Algebra.TensorProduct.map (AlgHom.id S S) g)) : (S ⊗[R] A) × (S ⊗[R] B)) =
      Algebra.TensorProduct.prodRight R S S A B
        (Algebra.TensorProduct.map (AlgHom.id S S) (pullbackSubalgebra f g).val z) := by
  dsimp only [pullbackBaseChangeAlgEquiv]
  rw [AlgEquiv.ofBijective_apply]
  rfl

/-- Evaluation of `RingHom.pullbackBaseChangeAlgEquiv` on pure tensors. -/
theorem pullbackBaseChangeAlgEquiv_tmul {R S A B C : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring C] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) (s : S)
    (x : pullbackSubalgebra f g) :
    ((pullbackBaseChangeAlgEquiv f g (s ⊗ₜ[R] x) :
        pullbackSubalgebra (Algebra.TensorProduct.map (AlgHom.id S S) f)
          (Algebra.TensorProduct.map (AlgHom.id S S) g)) : (S ⊗[R] A) × (S ⊗[R] B)) =
      (s ⊗ₜ[R] x.1.1, s ⊗ₜ[R] x.1.2) := by
  simp [Algebra.TensorProduct.prodRight_tmul]

end FlatBaseChange

end RingHom

universe u

namespace AlgebraicGeometry.Scheme

section AffineConditions

private theorem pullbackCone_fst_surjective {A B C : CommRingCat} (f : A ⟶ C) (g : B ⟶ C)
    (hg : Function.Surjective g.hom) :
    Function.Surjective (CommRingCat.pullbackCone f g).fst.hom := by
  intro a
  obtain ⟨b, hb⟩ := hg (f.hom a)
  exact ⟨⟨(a, b), by simp [RingHom.mem_eqLocus, hb]⟩, rfl⟩

private theorem pullbackCone_snd_surjective {A B C : CommRingCat} (f : A ⟶ C) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) :
    Function.Surjective (CommRingCat.pullbackCone f g).snd.hom := by
  intro b
  obtain ⟨a, ha⟩ := hf (g.hom b)
  exact ⟨⟨(a, b), by simp [RingHom.mem_eqLocus, ha]⟩, rfl⟩

/-- For surjective ring homomorphisms `f : A ⟶ C` and `g : B ⟶ C`, the morphism
`Spec (A × B) ⟶ Spec (A ×_C B)` is integral. -/
theorem isIntegralHom_spec_pullbackSubring {A B C : CommRingCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) (hg : Function.Surjective g.hom) :
    IsIntegralHom (Spec.map (CommRingCat.ofHom
      (RingHom.eqLocus (f.hom.comp (RingHom.fst A B))
        (g.hom.comp (RingHom.snd A B))).subtype)) := by
  rw [IsIntegralHom.SpecMap_iff]
  have hint := RingHom.isIntegral_eqLocus_pullback f.hom g.hom hf hg
  exact algebraMap_isIntegral_iff.mpr hint

/-- For surjective ring homomorphisms `f : A ⟶ C` and `g : B ⟶ C`, the morphism
`Spec (A × B) ⟶ Spec (A ×_C B)` is universally closed. -/
theorem universallyClosed_spec_pullbackSubring {A B C : CommRingCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) (hg : Function.Surjective g.hom) :
    UniversallyClosed (Spec.map (CommRingCat.ofHom
      (RingHom.eqLocus (f.hom.comp (RingHom.fst A B))
        (g.hom.comp (RingHom.snd A B))).subtype)) :=
  have := isIntegralHom_spec_pullbackSubring f g hf hg
  inferInstance

/-- For surjective `g : B ⟶ C`, the projection `Spec A ⟶ Spec (A ×_C B)` is a closed
immersion. -/
theorem isClosedImmersion_spec_pullbackFst {A B C : CommRingCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hg : Function.Surjective g.hom) :
    IsClosedImmersion (Spec.map (CommRingCat.pullbackCone f g).fst) :=
  IsClosedImmersion.spec_of_surjective _ (pullbackCone_fst_surjective f g hg)

/-- For surjective `f : A ⟶ C`, the projection `Spec B ⟶ Spec (A ×_C B)` is a closed
immersion. -/
theorem isClosedImmersion_spec_pullbackSnd {A B C : CommRingCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) :
    IsClosedImmersion (Spec.map (CommRingCat.pullbackCone f g).snd) :=
  IsClosedImmersion.spec_of_surjective _ (pullbackCone_snd_surjective f g hf)

/-- Surjective ring homomorphisms `f : A ⟶ C` and `g : B ⟶ C` satisfy the Ferrand pushout
conditions on `Spec`. -/
theorem ferrandConditions_of_surjective {A B C : CommRingCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) (hg : Function.Surjective g.hom) :
    IsClosedImmersion (Spec.map f) ∧ IsIntegralHom (Spec.map g) ∧
      ∀ y : Spec B, ∃ U : (Spec A).Opens,
        (Spec.map g) ⁻¹' {y} ⊆ (Spec.map f) ⁻¹' (U : Set (Spec A)) := by
  have : IsClosedImmersion (Spec.map f) := IsClosedImmersion.spec_of_surjective f hf
  have : IsClosedImmersion (Spec.map g) := IsClosedImmersion.spec_of_surjective g hg
  exact ⟨inferInstance, inferInstance, fun _ ↦ ⟨⊤, by simp⟩⟩

end AffineConditions

section FerrandGlueHelpers

private theorem awayMap_pair_jointly_inj {R A B : CommRingCat.{u}}
    (j₁ : R ⟶ A) (j₂ : R ⟶ B)
    (hj_inj : ∀ x y : R, j₁ x = j₁ y → j₂ x = j₂ y → x = y) (r : R) :
    ∀ x y : Localization.Away r,
      Localization.awayMap j₁.hom r x = Localization.awayMap j₁.hom r y →
      Localization.awayMap j₂.hom r x = Localization.awayMap j₂.hom r y → x = y := by
  intro x y eq₁ eq₂
  let j₁r := Localization.awayMap j₁.hom r
  let j₂r := Localization.awayMap j₂.hom r
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r (x - y)
  have h0₁ : j₁r (x - y) = 0 := by rw [map_sub, eq₁, sub_self]
  have h0₂ : j₂r (x - y) = 0 := by rw [map_sub, eq₂, sub_self]
  have ha₁ : algebraMap A (Localization.Away (j₁.hom r)) (j₁.hom a) = 0 := by
    calc algebraMap A _ (j₁.hom a) = j₁r (algebraMap R _ a) := by
          simp [j₁r, IsLocalization.Away.map]
      _ = j₁r ((x - y) * algebraMap R _ (r ^ n)) := by rw [← ha, map_pow]
      _ = j₁r (x - y) * j₁r (algebraMap R _ (r ^ n)) := map_mul _ _ _
      _ = 0 := by rw [h0₁, zero_mul]
  have ha₂ : algebraMap B (Localization.Away (j₂.hom r)) (j₂.hom a) = 0 := by
    calc algebraMap B _ (j₂.hom a) = j₂r (algebraMap R _ a) := by
          simp [j₂r, IsLocalization.Away.map]
      _ = j₂r ((x - y) * algebraMap R _ (r ^ n)) := by rw [← ha, map_pow]
      _ = j₂r (x - y) * j₂r (algebraMap R _ (r ^ n)) := map_mul _ _ _
      _ = 0 := by rw [h0₂, zero_mul]
  rw [← map_zero (algebraMap A (Localization.Away (j₁.hom r)))] at ha₁
  rw [← map_zero (algebraMap B (Localization.Away (j₂.hom r)))] at ha₂
  obtain ⟨k₁, hk₁⟩ := IsLocalization.Away.exists_of_eq (j₁.hom r) ha₁
  obtain ⟨k₂, hk₂⟩ := IsLocalization.Away.exists_of_eq (j₂.hom r) ha₂
  have hk : r ^ (k₁ + k₂) * a = 0 := by
    apply hj_inj _ 0
    · calc j₁.hom (r ^ (k₁ + k₂) * a)
          = j₁.hom r ^ k₂ * (j₁.hom r ^ k₁ * j₁.hom a) := by
              rw [map_mul, map_pow, pow_add]; ring
        _ = j₁.hom r ^ k₂ * (j₁.hom r ^ k₁ * 0) := by rw [hk₁]
        _ = j₁.hom 0 := by simp
    · calc j₂.hom (r ^ (k₁ + k₂) * a)
          = j₂.hom r ^ k₁ * (j₂.hom r ^ k₂ * j₂.hom a) := by
              rw [map_mul, map_pow, pow_add]; ring
        _ = j₂.hom r ^ k₁ * (j₂.hom r ^ k₂ * 0) := by rw [hk₂]
        _ = j₂.hom 0 := by simp
  have hdiff : (x - y) * algebraMap R (Localization.Away r) (r ^ (n + (k₁ + k₂))) = 0 := by
    calc (x - y) * algebraMap R _ (r ^ (n + (k₁ + k₂)))
        = ((x - y) * algebraMap R _ (r ^ n)) * algebraMap R _ (r ^ (k₁ + k₂)) := by
            rw [pow_add, map_mul, mul_assoc]
      _ = algebraMap R _ a * algebraMap R _ (r ^ (k₁ + k₂)) := by rw [map_pow, ha]
      _ = algebraMap R _ (r ^ (k₁ + k₂) * a) := by rw [← map_mul, mul_comm]
      _ = 0 := by rw [hk, map_zero]
  have hu : IsUnit (algebraMap R (Localization.Away r) (r ^ (n + (k₁ + k₂)))) := by
    rw [map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit r _
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp hdiff)

private theorem mem_range_SpecMap_localizationAway {R : CommRingCat.{u}} (r : R) (p : Spec R)
    (hp : p ∈ PrimeSpectrum.basicOpen r) :
    ∃ y, Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) y = p := by
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r)))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
  exact hp

private theorem awayMap_pair_SpecMap_surj {R A B : CommRingCat.{u}}
    (j₁ : R ⟶ A) (j₂ : R ⟶ B)
    (hj_surj : Set.range (Spec.map j₁) ∪ Set.range (Spec.map j₂) = Set.univ) (r : R) :
    Set.range (Spec.map (CommRingCat.ofHom (Localization.awayMap j₁.hom r))) ∪
      Set.range (Spec.map (CommRingCat.ofHom (Localization.awayMap j₂.hom r))) = Set.univ := by
  ext q
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  let locR : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away r) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away r))
  let q₀ : Spec R := Spec.map locR q
  have hq₀ : r ∉ q₀.asIdeal := by
    intro hr
    have hmem : algebraMap R (Localization.Away r) r ∈ q.asIdeal := hr
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.Away.algebraMap_isUnit r))
  have hmem : q₀ ∈ Set.range (Spec.map j₁) ∪ Set.range (Spec.map j₂) := by
    rw [hj_surj]
    exact Set.mem_univ q₀
  have hinj : Function.Injective (Spec.map locR) := (Spec.map locR).isOpenEmbedding.injective
  rcases hmem with ⟨a₀, ha₀⟩ | ⟨b₀, hb₀⟩
  · obtain ⟨a₁, ha₁⟩ := mem_range_SpecMap_localizationAway (j₁.hom r) a₀ (by
      change j₁.hom r ∉ a₀.asIdeal
      intro hr
      apply hq₀
      rw [← ha₀]
      exact hr)
    refine Or.inl ⟨a₁, hinj ?_⟩
    have hcomm : locR ≫ CommRingCat.ofHom (Localization.awayMap j₁.hom r) =
        j₁ ≫ CommRingCat.ofHom (algebraMap A (Localization.Away (j₁.hom r))) := by
      ext x
      simp [locR, IsLocalization.Away.map]
    change (Spec.map (CommRingCat.ofHom (Localization.awayMap j₁.hom r)) ≫ Spec.map locR) a₁ = q₀
    rw [← Spec.map_comp, hcomm, Spec.map_comp]
    exact (congrArg (Spec.map j₁) ha₁).trans ha₀
  · obtain ⟨b₁, hb₁⟩ := mem_range_SpecMap_localizationAway (j₂.hom r) b₀ (by
      change j₂.hom r ∉ b₀.asIdeal
      intro hr
      apply hq₀
      rw [← hb₀]
      exact hr)
    refine Or.inr ⟨b₁, hinj ?_⟩
    have hcomm : locR ≫ CommRingCat.ofHom (Localization.awayMap j₂.hom r) =
        j₂ ≫ CommRingCat.ofHom (algebraMap B (Localization.Away (j₂.hom r))) := by
      ext x
      simp [locR, IsLocalization.Away.map]
    change (Spec.map (CommRingCat.ofHom (Localization.awayMap j₂.hom r)) ≫ Spec.map locR) b₁ = q₀
    rw [← Spec.map_comp, hcomm, Spec.map_comp]
    exact (congrArg (Spec.map j₂) hb₁).trans hb₀

private noncomputable def restrictToBasicOpenHom {A : CommRingCat.{u}} {T : Scheme.{u}}
    (m : Spec A ⟶ T) {W : T.Opens} (hW : IsAffineOpen W) (s : A)
    (hs : PrimeSpectrum.basicOpen s ≤ m ⁻¹ᵁ W) :
    Γ(T, W) ⟶ CommRingCat.of (Localization.Away s) :=
  have : IsAffine W.toScheme := hW
  Spec.preimage ((basicOpenIsoSpecAway s).inv ≫
    IsOpenImmersion.lift W.ι (Scheme.Opens.ι (X := Spec A) (PrimeSpectrum.basicOpen s) ≫ m) (by
      rw [Set.range_subset_iff]
      intro y
      simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply,
        Scheme.Opens.range_ι, SetLike.mem_coe]
      exact hs y.2) ≫ hW.isoSpec.hom)

private theorem SpecMap_restrictToBasicOpenHom {A : CommRingCat.{u}} {T : Scheme.{u}}
    (m : Spec A ⟶ T) {W : T.Opens} (hW : IsAffineOpen W) (s : A)
    (hs : PrimeSpectrum.basicOpen s ≤ m ⁻¹ᵁ W) :
    have : IsAffine W.toScheme := hW
    Spec.map (restrictToBasicOpenHom m hW s hs) ≫ hW.isoSpec.inv ≫ W.ι =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫ m := by
  have : IsAffine W.toScheme := hW
  rw [restrictToBasicOpenHom, Spec.map_preimage, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq]
  exact (basicOpenIsoSpecAway_hom_SpecMap (R := A) s).symm

private theorem eq_of_SpecMap_pair_comp_eq {R A B : CommRingCat.{u}} {T : Scheme.{u}}
    (j₁ : R ⟶ A) (j₂ : R ⟶ B)
    (hj_inj : ∀ x y : R, j₁ x = j₁ y → j₂ x = j₂ y → x = y)
    (hj_surj : Set.range (Spec.map j₁) ∪ Set.range (Spec.map j₂) = Set.univ)
    {m₁ m₂ : Spec R ⟶ T}
    (hm₁ : Spec.map j₁ ≫ m₁ = Spec.map j₁ ≫ m₂)
    (hm₂ : Spec.map j₂ ≫ m₁ = Spec.map j₂ ≫ m₂) : m₁ = m₂ := by
  have hpt : ∀ p : Spec R, m₁ p = m₂ p := by
    intro p
    have hp : p ∈ Set.range (Spec.map j₁) ∪ Set.range (Spec.map j₂) := by
      rw [hj_surj]
      exact Set.mem_univ p
    rcases hp with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congrFun (congrArg (fun f : Spec A ⟶ T ↦ (f : Spec A → T)) hm₁) a
    · exact congrFun (congrArg (fun f : Spec B ⟶ T ↦ (f : Spec B → T)) hm₂) b
  refine hom_ext_of_forall m₁ m₂ fun p ↦ ?_
  obtain ⟨W, hW, hpW, -⟩ := exists_isAffineOpen_mem_and_subset (X := T) (x := m₁ p)
    (U := ⊤) trivial
  have hpV : p ∈ m₁ ⁻¹ᵁ W ⊓ m₂ ⁻¹ᵁ W := ⟨hpW, by simpa [← hpt p] using hpW⟩
  obtain ⟨_, ⟨r, rfl⟩, hpr, hrV⟩ :=
    Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpV
  refine ⟨PrimeSpectrum.basicOpen r, hpr, ?_⟩
  let α₁ := restrictToBasicOpenHom m₁ hW r (hrV.trans inf_le_left)
  let α₂ := restrictToBasicOpenHom m₂ hW r (hrV.trans inf_le_right)
  let j₁r := Localization.awayMap j₁.hom r
  let j₂r := Localization.awayMap j₂.hom r
  have hj₁_comm : CommRingCat.ofHom (algebraMap R (Localization.Away r)) ≫
      CommRingCat.ofHom j₁r =
      j₁ ≫ CommRingCat.ofHom (algebraMap A (Localization.Away (j₁.hom r))) := by
    ext x
    simp [j₁r, IsLocalization.Away.map]
  have hj₂_comm : CommRingCat.ofHom (algebraMap R (Localization.Away r)) ≫
      CommRingCat.ofHom j₂r =
      j₂ ≫ CommRingCat.ofHom (algebraMap B (Localization.Away (j₂.hom r))) := by
    ext x
    simp [j₂r, IsLocalization.Away.map]
  have : IsAffine W.toScheme := hW
  have hcomp₁ : α₁ ≫ CommRingCat.ofHom j₁r = α₂ ≫ CommRingCat.ofHom j₁r := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, ← cancel_mono hW.isoSpec.inv,
      ← cancel_mono W.ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      SpecMap_restrictToBasicOpenHom, SpecMap_restrictToBasicOpenHom,
      ← Category.assoc (Spec.map _), ← Category.assoc (Spec.map _),
      ← Spec.map_comp, hj₁_comm, Spec.map_comp, Category.assoc, Category.assoc, hm₁]
  have hcomp₂ : α₁ ≫ CommRingCat.ofHom j₂r = α₂ ≫ CommRingCat.ofHom j₂r := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, ← cancel_mono hW.isoSpec.inv,
      ← cancel_mono W.ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      SpecMap_restrictToBasicOpenHom, SpecMap_restrictToBasicOpenHom,
      ← Category.assoc (Spec.map _), ← Category.assoc (Spec.map _),
      ← Spec.map_comp, hj₂_comm, Spec.map_comp, Category.assoc, Category.assoc, hm₂]
  have hα : α₁ = α₂ := by
    ext x
    exact awayMap_pair_jointly_inj j₁ j₂ hj_inj r (α₁ x) (α₂ x)
      (ConcreteCategory.congr_hom hcomp₁ x) (ConcreteCategory.congr_hom hcomp₂ x)
  have hloc : Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ m₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ m₂ := by
    dsimp only [α₁, α₂] at hα
    rw [← SpecMap_restrictToBasicOpenHom m₁ hW r (hrV.trans inf_le_left),
      ← SpecMap_restrictToBasicOpenHom m₂ hW r (hrV.trans inf_le_right), hα]
  rw [← cancel_epi (basicOpenIsoSpecAway r).inv]
  have hι : (basicOpenIsoSpecAway r).inv ≫
      Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen r) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) := by
    rw [Iso.inv_comp_eq]
    exact (basicOpenIsoSpecAway_hom_SpecMap (R := R) r).symm
  rw [← Category.assoc, ← Category.assoc, hι]
  exact hloc

private theorem eq_of_SpecMap_comp_eq {R A : CommRingCat.{u}} {T : Scheme.{u}}
    (φ : R ⟶ A) (hφ_inj : Function.Injective φ.hom)
    (hφ_surj : Function.Surjective (Spec.map φ))
    {m₁ m₂ : Spec R ⟶ T} (hm : Spec.map φ ≫ m₁ = Spec.map φ ≫ m₂) : m₁ = m₂ :=
  eq_of_SpecMap_pair_comp_eq φ φ (fun _ _ h _ ↦ hφ_inj h)
    (by simp [Set.range_eq_univ.mpr hφ_surj]) hm hm

private theorem awayMap_lift_comm {R A' : CommRingCat.{u}} (j : R ⟶ A') (x y : R)
    (hx : IsUnit (algebraMap R (Localization.Away y) x))
    (hxA : IsUnit (algebraMap A' (Localization.Away (j.hom y)) (j.hom x))) :
    CommRingCat.ofHom (Localization.awayMap j.hom x) ≫
      CommRingCat.ofHom (IsLocalization.Away.lift (j.hom x)
        (g := algebraMap A' (Localization.Away (j.hom y))) hxA) =
    CommRingCat.ofHom (IsLocalization.Away.lift x
      (g := algebraMap R (Localization.Away y)) hx) ≫
      CommRingCat.ofHom (Localization.awayMap j.hom y) := by
  ext z
  have h' : (IsLocalization.Away.lift (j.hom x)
      (g := algebraMap A' (Localization.Away (j.hom y))) hxA).comp
        (Localization.awayMap j.hom x) =
      (Localization.awayMap j.hom y).comp
        (IsLocalization.Away.lift x (g := algebraMap R (Localization.Away y)) hx) := by
    apply IsLocalization.ringHom_ext (.powers x)
    ext w
    simp [IsLocalization.Away.map]
  exact RingHom.congr_fun h' z

private theorem glue_of_SpecMap_pair_local_lifts {R A B : CommRingCat.{u}} {T : Scheme.{u}}
    (j₁ : R ⟶ A) (j₂ : R ⟶ B)
    (hj_inj : ∀ x y : R, j₁ x = j₁ y → j₂ x = j₂ y → x = y)
    (hj_surj : Set.range (Spec.map j₁) ∪ Set.range (Spec.map j₂) = Set.univ)
    (a : Spec A ⟶ T) (b : Spec B ⟶ T)
    (r : Spec R → R) (hr : ∀ p, p ∈ PrimeSpectrum.basicOpen (r p))
    (l : ∀ p, Spec (.of (Localization.Away (r p))) ⟶ T)
    (hl₁ : ∀ p, Spec.map (CommRingCat.ofHom (Localization.awayMap j₁.hom (r p))) ≫ l p =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (j₁.hom (r p))))) ≫ a)
    (hl₂ : ∀ p, Spec.map (CommRingCat.ofHom (Localization.awayMap j₂.hom (r p))) ≫ l p =
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (j₂.hom (r p))))) ≫ b) :
    ∃ m : Spec R ⟶ T, Spec.map j₁ ≫ m = a ∧ Spec.map j₂ ≫ m = b := by
  let loc : ∀ p : Spec R, Spec (.of (Localization.Away (r p))) ⟶ Spec R :=
    fun p ↦ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r p))))
  have hcompat : ∀ p q : Spec R,
      pullback.fst (loc p) (loc q) ≫ l p = pullback.snd (loc p) (loc q) ≫ l q := by
    intro p q
    let rij := r p * r q
    let loc_ij : Spec (.of (Localization.Away rij)) ⟶ Spec R :=
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away rij)))
    have hrange_eq : Set.range (pullback.fst (loc p) (loc q) ≫ loc p) = Set.range loc_ij := by
      rw [Scheme.Pullback.range_fst_comp]
      change Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (r p)))) ∩
          Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (r q)))) =
        Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away rij)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (r p)) (r p),
        PrimeSpectrum.localization_away_comap_range (Localization.Away (r q)) (r q),
        PrimeSpectrum.localization_away_comap_range (Localization.Away rij) rij]
      ext x
      simp [rij, PrimeSpectrum.basicOpen_mul]
    have : IsOpenImmersion (pullback.fst (loc p) (loc q)) := inferInstance
    let eij := IsOpenImmersion.isoOfRangeEq (pullback.fst (loc p) (loc q) ≫ loc p) loc_ij
      hrange_eq
    have heij_fst : eij.inv ≫ pullback.fst (loc p) (loc q) ≫ loc p = loc_ij := by
      rw [← Category.assoc]
      exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange_eq
    have heij_snd : eij.inv ≫ pullback.snd (loc p) (loc q) ≫ loc q = loc_ij := by
      rw [← pullback.condition]
      exact heij_fst
    have hu_p : IsUnit (algebraMap R (Localization.Away rij) (r p)) :=
      (IsUnit.mul_iff.mp (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit rij)).1
    have hu_q : IsUnit (algebraMap R (Localization.Away rij) (r q)) :=
      (IsUnit.mul_iff.mp (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit rij)).2
    let ρp : Localization.Away (r p) →+* Localization.Away rij :=
      IsLocalization.Away.lift (r p) (g := algebraMap R (Localization.Away rij)) hu_p
    let ρq : Localization.Away (r q) →+* Localization.Away rij :=
      IsLocalization.Away.lift (r q) (g := algebraMap R (Localization.Away rij)) hu_q
    have hρp_ι : eij.inv ≫ pullback.fst (loc p) (loc q) = Spec.map (CommRingCat.ofHom ρp) := by
      rw [← cancel_mono (loc p), Category.assoc, heij_fst]
      change loc_ij = Spec.map (CommRingCat.ofHom ρp) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r p))))
      rw [← Spec.map_comp]
      apply congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away rij) ↦
        Spec.map φ)
      ext x; simp [ρp]
    have hρq_ι : eij.inv ≫ pullback.snd (loc p) (loc q) = Spec.map (CommRingCat.ofHom ρq) := by
      rw [← cancel_mono (loc q), Category.assoc, heij_snd]
      change loc_ij = Spec.map (CommRingCat.ofHom ρq) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r q))))
      rw [← Spec.map_comp]
      apply congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away rij) ↦
        Spec.map φ)
      ext x; simp [ρq]
    have hside : ∀ {A' : CommRingCat.{u}} (j : R ⟶ A') (a' : Spec A' ⟶ T),
        (∀ p, Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom (r p))) ≫ l p =
          Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p))))) ≫ a') →
        Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom rij)) ≫
          eij.inv ≫ pullback.fst (loc p) (loc q) ≫ l p =
        Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom rij)) ≫
          eij.inv ≫ pullback.snd (loc p) (loc q) ≫ l q := by
      intro A' j a' hl'
      have hu_pA : IsUnit (algebraMap A' (Localization.Away (j.hom rij)) (j.hom (r p))) :=
        (IsUnit.mul_iff.mp (by
          rw [← map_mul, ← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (j.hom rij))).1
      have hu_qA : IsUnit (algebraMap A' (Localization.Away (j.hom rij)) (j.hom (r q))) :=
        (IsUnit.mul_iff.mp (by
          rw [← map_mul, ← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (j.hom rij))).2
      let ρpA : Localization.Away (j.hom (r p)) →+* Localization.Away (j.hom rij) :=
        IsLocalization.Away.lift (j.hom (r p))
          (g := algebraMap A' (Localization.Away (j.hom rij))) hu_pA
      let ρqA : Localization.Away (j.hom (r q)) →+* Localization.Away (j.hom rij) :=
        IsLocalization.Away.lift (j.hom (r q))
          (g := algebraMap A' (Localization.Away (j.hom rij))) hu_qA
      have hsq_p := awayMap_lift_comm j (r p) rij hu_p hu_pA
      have hsq_q := awayMap_lift_comm j (r q) rij hu_q hu_qA
      have hA_eq : CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p)))) ≫
          CommRingCat.ofHom ρpA =
          CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r q)))) ≫
            CommRingCat.ofHom ρqA := by
        ext x; simp [ρpA, ρqA]
      calc Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom rij)) ≫
            eij.inv ≫ pullback.fst (loc p) (loc q) ≫ l p
          = Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom rij)) ≫
              (eij.inv ≫ pullback.fst (loc p) (loc q)) ≫ l p := by rw [Category.assoc eij.inv]
        _ = (Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom rij)) ≫
              Spec.map (CommRingCat.ofHom ρp)) ≫ l p := by rw [hρp_ι, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom ρpA) ≫
              Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom (r p))) ≫ l p := by
            rw [← Spec.map_comp, ← hsq_p, Spec.map_comp, Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom ρpA) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p)))))) ≫
                a' := by rw [hl' p, Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom ρqA) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r q)))))) ≫
                a' := by rw [← Spec.map_comp, ← Spec.map_comp, hA_eq]
        _ = Spec.map (CommRingCat.ofHom ρqA) ≫
              Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom (r q))) ≫ l q := by
            rw [Category.assoc, ← hl' q]
        _ = (Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom rij)) ≫
              Spec.map (CommRingCat.ofHom ρq)) ≫ l q := by
            rw [← Category.assoc, ← Spec.map_comp, hsq_q, Spec.map_comp]
        _ = Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom rij)) ≫
              eij.inv ≫ pullback.snd (loc p) (loc q) ≫ l q := by
            rw [← hρq_ι, Category.assoc, Category.assoc]
    rw [← cancel_epi eij.inv]
    exact eq_of_SpecMap_pair_comp_eq
      (CommRingCat.ofHom (Localization.awayMap j₁.hom rij))
      (CommRingCat.ofHom (Localization.awayMap j₂.hom rij))
      (awayMap_pair_jointly_inj j₁ j₂ hj_inj rij)
      (awayMap_pair_SpecMap_surj j₁ j₂ hj_surj rij)
      (hside j₁ a hl₁) (hside j₂ b hl₂)
  let 𝒰 : (Spec R).OpenCover :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Spec R)
      (fun p ↦ Spec (.of (Localization.Away (r p)))) loc
      fun p ↦ by
        obtain ⟨y, hy⟩ := mem_range_SpecMap_localizationAway (r p) p (hr p)
        exact ⟨p, y, hy⟩
  let m : Spec R ⟶ T := 𝒰.glueMorphisms l hcompat
  have hglue : ∀ p : Spec R, loc p ≫ m = l p := fun p ↦ 𝒰.ι_glueMorphisms l hcompat p
  have hm_eq : ∀ {A' : CommRingCat.{u}} (j : R ⟶ A') (a' : Spec A' ⟶ T)
      (hl : ∀ p, Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom (r p))) ≫ l p =
        Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p))))) ≫ a'),
      Spec.map j ≫ m = a' := by
    intro A' j a' hl
    let 𝒱 : (Spec A').OpenCover :=
      Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Spec A')
        (fun p₀ ↦ Spec (.of (Localization.Away (j.hom (r (Spec.map j p₀))))))
        (fun p₀ ↦ Spec.map (CommRingCat.ofHom (algebraMap A'
          (Localization.Away (j.hom (r (Spec.map j p₀)))))))
        (fun p₀ ↦ by
          obtain ⟨y, hy⟩ := mem_range_SpecMap_localizationAway (j.hom (r (Spec.map j p₀))) p₀
            (hr (Spec.map j p₀))
          exact ⟨p₀, y, hy⟩)
        (fun _ ↦ inferInstance)
    refine 𝒱.hom_ext (Spec.map j ≫ m) a' fun p₀ ↦ ?_
    let p := Spec.map j p₀
    have hcomm : CommRingCat.ofHom (algebraMap R (Localization.Away (r p))) ≫
        CommRingCat.ofHom (Localization.awayMap j.hom (r p)) =
        j ≫ CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p)))) := by
      ext x
      simp [IsLocalization.Away.map]
    change (Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p))))) ≫
        Spec.map j) ≫ m =
      Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p))))) ≫ a'
    calc (Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p))))) ≫
            Spec.map j) ≫ m
        = Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom (r p))) ≫ loc p ≫ m := by
          rw [← Spec.map_comp, ← hcomm, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Localization.awayMap j.hom (r p))) ≫ l p := by
          rw [hglue p]
      _ = Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (j.hom (r p))))) ≫
            a' := hl p
  exact ⟨m, hm_eq j₁ a hl₁, hm_eq j₂ b hl₂⟩

private theorem awayMap_eq_of_mul_pow {R A : Type u} [CommRing R] [CommRing A]
    (π : R →+* A) (r e : R) (a : A) (αs : Localization.Away (π r)) (N k : ℕ)
    (ha : αs * algebraMap A (Localization.Away (π r)) (π r ^ N) =
      algebraMap A (Localization.Away (π r)) a)
    (he : π e = π r ^ k * a) :
    Localization.awayMap π r
      (algebraMap R (Localization.Away r) e * IsLocalization.Away.invSelf r ^ (N + k)) = αs := by
  have hunit : IsUnit (algebraMap A (Localization.Away (π r)) (π r ^ (N + k))) := by
    rw [map_pow]; exact IsLocalization.Away.algebraMap_pow_isUnit (π r) _
  apply hunit.mul_right_cancel
  have hinv : Localization.awayMap π r (IsLocalization.Away.invSelf r) *
      algebraMap A (Localization.Away (π r)) (π r) = 1 := by
    calc Localization.awayMap π r (IsLocalization.Away.invSelf r) *
          algebraMap A (Localization.Away (π r)) (π r)
        = Localization.awayMap π r (IsLocalization.Away.invSelf r) *
            Localization.awayMap π r (algebraMap R (Localization.Away r) r) := by
            simp [IsLocalization.Away.map]
      _ = Localization.awayMap π r (IsLocalization.Away.invSelf r * algebraMap R _ r) :=
            (map_mul _ _ _).symm
      _ = Localization.awayMap π r 1 := by rw [mul_comm, IsLocalization.Away.mul_invSelf]
      _ = 1 := map_one _
  calc Localization.awayMap π r
        (algebraMap R (Localization.Away r) e * IsLocalization.Away.invSelf r ^ (N + k)) *
        algebraMap A (Localization.Away (π r)) (π r ^ (N + k))
      = Localization.awayMap π r (algebraMap R (Localization.Away r) e) *
          (Localization.awayMap π r (IsLocalization.Away.invSelf r) *
            algebraMap A (Localization.Away (π r)) (π r)) ^ (N + k) := by
          simp only [map_mul, map_pow, mul_pow, mul_assoc]
    _ = algebraMap A (Localization.Away (π r)) (π r ^ k * a) := by
          rw [hinv, one_pow, mul_one, ← he]
          simp [IsLocalization.Away.map]
    _ = (αs * algebraMap A (Localization.Away (π r)) (π r ^ N)) *
          algebraMap A (Localization.Away (π r)) (π r ^ k) := by
          rw [mul_comm (π r ^ k) a, map_mul, ← ha]
    _ = αs * algebraMap A (Localization.Away (π r)) (π r ^ (N + k)) := by
          rw [mul_assoc, ← map_mul, ← pow_add]

end FerrandGlueHelpers

section AffinePushout

private noncomputable def localizationAwayPullbackLift {A B C S : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing S]
    (f : A →+* C) (g : B →+* C)
    (π₁ : RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B)) →+* A)
    (π₂ : RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B)) →+* B)
    (hπ₁ : ∀ x, π₁ x = x.1.1) (hπ₂ : ∀ x, π₂ x = x.1.2)
    (r : RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B)))
    (α : S →+* Localization.Away (π₁ r)) (β : S →+* Localization.Away (π₂ r))
    (hu : IsUnit (algebraMap C (Localization.Away (f (π₁ r))) (g (π₂ r))))
    (hcomp : (Localization.awayMap f (π₁ r)).comp α =
      (IsLocalization.Away.lift (π₂ r)
        (g := (algebraMap C (Localization.Away (f (π₁ r)))).comp g) hu).comp β) :
    { γ : S →+* Localization.Away r //
      (Localization.awayMap π₁ r).comp γ = α ∧ (Localization.awayMap π₂ r).comp γ = β } := by
  classical
  let φ₁ : Localization.Away (π₁ r) →+* Localization.Away (f (π₁ r)) :=
    Localization.awayMap f (π₁ r)
  let φ₂ : Localization.Away (π₂ r) →+* Localization.Away (f (π₁ r)) :=
    IsLocalization.Away.lift (π₂ r)
      (g := (algebraMap C (Localization.Away (f (π₁ r)))).comp g) hu
  have hfr : f (π₁ r) = g (π₂ r) := by rw [hπ₁, hπ₂]; exact r.2
  have hexists : ∀ s : S, ∃ y : Localization.Away r,
      Localization.awayMap π₁ r y = α s ∧ Localization.awayMap π₂ r y = β s := by
    intro s
    obtain ⟨n₁, a₁, ha₁⟩ := IsLocalization.Away.surj (π₁ r) (α s)
    obtain ⟨n₂, b₂, hb₂⟩ := IsLocalization.Away.surj (π₂ r) (β s)
    let N := n₁ + n₂
    let a := a₁ * π₁ r ^ n₂
    let b := b₂ * π₂ r ^ n₁
    have ha' : α s * algebraMap A (Localization.Away (π₁ r)) (π₁ r ^ N) =
        algebraMap A (Localization.Away (π₁ r)) a := by
      calc α s * algebraMap A _ (π₁ r ^ (n₁ + n₂))
          = (α s * algebraMap A _ (π₁ r) ^ n₁) * algebraMap A _ (π₁ r) ^ n₂ := by
              simp [pow_add, mul_assoc]
        _ = algebraMap A _ a₁ * algebraMap A _ (π₁ r) ^ n₂ := by rw [ha₁]
        _ = algebraMap A _ (a₁ * π₁ r ^ n₂) := by simp
    have hb' : β s * algebraMap B (Localization.Away (π₂ r)) (π₂ r ^ N) =
        algebraMap B (Localization.Away (π₂ r)) b := by
      calc β s * algebraMap B _ (π₂ r ^ (n₁ + n₂))
          = (β s * algebraMap B _ (π₂ r) ^ n₂) * algebraMap B _ (π₂ r) ^ n₁ := by
              rw [add_comm n₁ n₂, pow_add, map_mul, map_pow, map_pow, mul_assoc]
        _ = algebraMap B _ b₂ * algebraMap B _ (π₂ r) ^ n₁ := by rw [hb₂]
        _ = algebraMap B _ (b₂ * π₂ r ^ n₁) := by simp
    have hC_eq : algebraMap C (Localization.Away (f (π₁ r))) (f a) =
        algebraMap C (Localization.Away (f (π₁ r))) (g b) := by
      have h1 : φ₁ (α s) = φ₂ (β s) := RingHom.congr_fun hcomp s
      calc algebraMap C _ (f a)
          = φ₁ (algebraMap A _ a) := by simp [φ₁, IsLocalization.Away.map]
        _ = φ₁ (α s * algebraMap A _ (π₁ r ^ N)) := by rw [ha']
        _ = φ₁ (α s) * φ₁ (algebraMap A _ (π₁ r ^ N)) := map_mul _ _ _
        _ = φ₂ (β s) * algebraMap C _ (f (π₁ r) ^ N) := by
            rw [h1]; simp [φ₁, IsLocalization.Away.map]
        _ = φ₂ (β s) * φ₂ (algebraMap B _ (π₂ r ^ N)) := by
            simp [φ₂, IsLocalization.Away.lift_eq, hfr]
        _ = φ₂ (β s * algebraMap B _ (π₂ r ^ N)) := (map_mul _ _ _).symm
        _ = φ₂ (algebraMap B _ b) := by rw [hb']
        _ = algebraMap C _ (g b) := by simp [φ₂, IsLocalization.Away.lift_eq]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (f (π₁ r)) hC_eq
    have hmem : (π₁ r ^ k * a, π₂ r ^ k * b) ∈
        RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B)) := by
      rw [RingHom.mem_eqLocus]
      simp only [RingHom.comp_apply, RingHom.coe_fst, RingHom.coe_snd, map_mul, map_pow]
      rw [← hfr]
      exact hk
    let p : RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B)) :=
      ⟨(π₁ r ^ k * a, π₂ r ^ k * b), hmem⟩
    exact ⟨algebraMap _ (Localization.Away r) p * IsLocalization.Away.invSelf r ^ (N + k),
      awayMap_eq_of_mul_pow π₁ r p a (α s) N k ha' (by simp [p, hπ₁]),
      awayMap_eq_of_mul_pow π₂ r p b (β s) N k hb' (by simp [p, hπ₂])⟩
  have huniq : ∀ y₁ y₂ : Localization.Away r,
      Localization.awayMap π₁ r y₁ = Localization.awayMap π₁ r y₂ →
      Localization.awayMap π₂ r y₁ = Localization.awayMap π₂ r y₂ → y₁ = y₂ :=
    awayMap_pair_jointly_inj
      (R := CommRingCat.of (RingHom.eqLocus (f.comp (RingHom.fst A B)) (g.comp (RingHom.snd A B))))
      (A := CommRingCat.of A) (B := CommRingCat.of B)
      (CommRingCat.ofHom π₁) (CommRingCat.ofHom π₂)
      (fun _ _ h₁ h₂ ↦ Subtype.ext (Prod.ext (by simpa [hπ₁] using h₁) (by simpa [hπ₂] using h₂)))
      r
  let γfun : S → Localization.Away r := fun s ↦ Classical.choose (hexists s)
  have hγ₁ : ∀ s, Localization.awayMap π₁ r (γfun s) = α s := fun s ↦
    (Classical.choose_spec (hexists s)).1
  have hγ₂ : ∀ s, Localization.awayMap π₂ r (γfun s) = β s := fun s ↦
    (Classical.choose_spec (hexists s)).2
  let γ : S →+* Localization.Away r :=
    { toFun := γfun
      map_one' := huniq _ _ (by simp [hγ₁]) (by simp [hγ₂])
      map_mul' := fun x y ↦ huniq _ _ (by simp [hγ₁]) (by simp [hγ₂])
      map_zero' := huniq _ _ (by simp [hγ₁]) (by simp [hγ₂])
      map_add' := fun x y ↦ huniq _ _ (by simp [hγ₁]) (by simp [hγ₂]) }
  exact ⟨γ, by ext s; exact hγ₁ s, by ext s; exact hγ₂ s⟩

/-- For surjective ring homomorphisms `f : A ⟶ C` and `g : B ⟶ C`, `Spec (A ×_C B)` is the
pushout of `Spec A` and `Spec B` along `Spec C` in `Scheme`. -/
theorem isPushout_spec_ringPullback {A B C : CommRingCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hf : Function.Surjective f.hom) (hg : Function.Surjective g.hom) :
    IsPushout (Spec.map f) (Spec.map g)
      (Spec.map (CommRingCat.pullbackCone f g).fst)
      (Spec.map (CommRingCat.pullbackCone f g).snd) := by
  classical
  let P := RingHom.eqLocus (f.hom.comp (RingHom.fst A B)) (g.hom.comp (RingHom.snd A B))
  let j₁ : CommRingCat.of P ⟶ A := CommRingCat.ofHom ((RingHom.fst A B).comp P.subtype)
  let j₂ : CommRingCat.of P ⟶ B := CommRingCat.ofHom ((RingHom.snd A B).comp P.subtype)
  have hj₁_surj : Function.Surjective j₁.hom := pullbackCone_fst_surjective f g hg
  have hj₂_surj : Function.Surjective j₂.hom := pullbackCone_snd_surjective f g hf
  have hcond : j₁ ≫ f = j₂ ≫ g := (CommRingCat.pullbackCone f g).condition
  have hj_inj : ∀ x y : P, j₁ x = j₁ y → j₂ x = j₂ y → x = y := fun _ _ h₁ h₂ ↦
    Subtype.ext (Prod.ext h₁ h₂)
  have hj_surj : Set.range (Spec.map j₁) ∪ Set.range (Spec.map j₂) = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    let ιP : CommRingCat.of P ⟶ CommRingCat.of (A × B) := CommRingCat.ofHom P.subtype
    have hsurjP : Function.Surjective (Spec.map ιP) :=
      RingHom.IsIntegral.comap_surjective
        (algebraMap_isIntegral_iff.mpr (RingHom.isIntegral_eqLocus_pullback f.hom g.hom hf hg))
        Subtype.val_injective
    obtain ⟨q, hq⟩ := hsurjP p
    have hprod : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) ∈ q.asIdeal := by
      have h0 : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) = 0 := by ext <;> simp
      rw [h0]; exact q.asIdeal.zero_mem
    have : q.asIdeal.IsPrime := q.isPrime
    rcases q.isPrime.mem_or_mem hprod with h10 | h01
    · have hker : RingHom.ker (RingHom.snd A B) ≤ q.asIdeal := by
        rintro ⟨a, b⟩ hab
        have hzero : b = 0 := hab
        have : (a, b) = (a, 0) * (1, 0) := by ext <;> simp [hzero]
        rw [this]; exact q.asIdeal.mul_mem_left _ h10
      let b₀ : Spec B := ⟨Ideal.map (RingHom.snd A B) q.asIdeal,
        Ideal.map_isPrime_of_surjective Prod.snd_surjective hker⟩
      refine Or.inr ⟨b₀, ?_⟩
      have hqb : Spec.map (CommRingCat.ofHom (RingHom.snd A B)) b₀ = q := PrimeSpectrum.ext <| by
        change Ideal.comap (RingHom.snd A B) (Ideal.map (RingHom.snd A B) q.asIdeal) = q.asIdeal
        rw [Ideal.comap_map_of_surjective _ Prod.snd_surjective]; exact sup_of_le_left hker
      have hj₂_eq : j₂ = ιP ≫ CommRingCat.ofHom (RingHom.snd A B) := rfl
      rw [hj₂_eq, Spec.map_comp]
      exact (congrArg (Spec.map ιP) hqb).trans hq
    · have hker : RingHom.ker (RingHom.fst A B) ≤ q.asIdeal := by
        rintro ⟨a, b⟩ hab
        have hzero : a = 0 := hab
        have : (a, b) = (0, b) * (0, 1) := by ext <;> simp [hzero]
        rw [this]; exact q.asIdeal.mul_mem_left _ h01
      let a₀ : Spec A := ⟨Ideal.map (RingHom.fst A B) q.asIdeal,
        Ideal.map_isPrime_of_surjective Prod.fst_surjective hker⟩
      refine Or.inl ⟨a₀, ?_⟩
      have hqa : Spec.map (CommRingCat.ofHom (RingHom.fst A B)) a₀ = q := PrimeSpectrum.ext <| by
        change Ideal.comap (RingHom.fst A B) (Ideal.map (RingHom.fst A B) q.asIdeal) = q.asIdeal
        rw [Ideal.comap_map_of_surjective _ Prod.fst_surjective]; exact sup_of_le_left hker
      have hj₁_eq : j₁ = ιP ≫ CommRingCat.ofHom (RingHom.fst A B) := rfl
      rw [hj₁_eq, Spec.map_comp]
      exact (congrArg (Spec.map ιP) hqa).trans hq
  refine IsPushout.mk'
    (by rw [← Spec.map_comp, ← Spec.map_comp, (CommRingCat.pullbackCone f g).condition])
    (fun T φ φ' ↦ eq_of_SpecMap_pair_comp_eq j₁ j₂ hj_inj hj_surj) fun T a b hab ↦ ?_
  have h₁_inj : Function.Injective (Spec.map j₁) :=
    PrimeSpectrum.comap_injective_of_surjective j₁.hom hj₁_surj
  have h₂_inj : Function.Injective (Spec.map j₂) :=
    PrimeSpectrum.comap_injective_of_surjective j₂.hom hj₂_surj
  have hfiber : ∀ (x : Spec A) (y : Spec B), Spec.map j₁ x = Spec.map j₂ y → a x = b y := by
    intro x y hxy
    by_cases hf_case : RingHom.ker f.hom ≤ x.asIdeal
    · have : x.asIdeal.IsPrime := x.isPrime
      let z : Spec C := ⟨Ideal.map f.hom x.asIdeal, Ideal.map_isPrime_of_surjective hf hf_case⟩
      have hzx : Spec.map f z = x := PrimeSpectrum.ext <| by
        change Ideal.comap f.hom (Ideal.map f.hom x.asIdeal) = x.asIdeal
        rw [Ideal.comap_map_of_surjective f.hom hf]; exact sup_of_le_left hf_case
      have hzy : Spec.map g z = y := h₂_inj <| by
        change (Spec.map g ≫ Spec.map j₂) z = Spec.map j₂ y
        rw [← Spec.map_comp, ← hcond, Spec.map_comp]
        exact (congrArg (Spec.map j₁) hzx).trans hxy
      calc a x = (Spec.map f ≫ a) z := by rw [← hzx]; rfl
        _ = (Spec.map g ≫ b) z := by rw [hab]
        _ = b y := by rw [← hzy]; rfl
    · obtain ⟨a₀, ha₀_ker, ha₀_not⟩ := IsConcreteLE.not_le_iff_exists.mp hf_case
      have ha₀_P : (a₀, (0 : B)) ∈ P := by
        rw [RingHom.mem_eqLocus]; simp [RingHom.mem_ker.mp ha₀_ker]
      have hg_case : RingHom.ker g.hom ≤ y.asIdeal := by
        intro b₀ hb₀_ker
        have hb₀_P : ((0 : A), b₀) ∈ P := by
          rw [RingHom.mem_eqLocus]; simp [RingHom.mem_ker.mp hb₀_ker]
        have hprod : (⟨(a₀, 0), ha₀_P⟩ : P) * ⟨(0, b₀), hb₀_P⟩ ∈ (Spec.map j₁ x).asIdeal := by
          have h0 : (⟨(a₀, 0), ha₀_P⟩ : P) * ⟨(0, b₀), hb₀_P⟩ = 0 := by ext <;> simp
          rw [h0]; exact (Spec.map j₁ x).asIdeal.zero_mem
        rcases (Spec.map j₁ x).isPrime.mem_or_mem hprod with ha_mem | hb_mem
        · exact absurd ha_mem ha₀_not
        · rw [hxy] at hb_mem; exact hb_mem
      have : y.asIdeal.IsPrime := y.isPrime
      let z : Spec C := ⟨Ideal.map g.hom y.asIdeal, Ideal.map_isPrime_of_surjective hg hg_case⟩
      have hzy : Spec.map g z = y := PrimeSpectrum.ext <| by
        change Ideal.comap g.hom (Ideal.map g.hom y.asIdeal) = y.asIdeal
        rw [Ideal.comap_map_of_surjective g.hom hg]; exact sup_of_le_left hg_case
      have hzx : Spec.map f z = x := h₁_inj <| by
        change (Spec.map f ≫ Spec.map j₁) z = Spec.map j₁ x
        rw [← Spec.map_comp, hcond, Spec.map_comp]
        exact (congrArg (Spec.map j₂) hzy).trans hxy.symm
      calc a x = (Spec.map f ≫ a) z := by rw [← hzx]; rfl
        _ = (Spec.map g ≫ b) z := by rw [hab]
        _ = b y := by rw [← hzy]; rfl
  have hnbhd : ∀ p : Spec (.of P), ∃ (r : P) (W : T.Opens), IsAffineOpen W ∧
      p ∈ PrimeSpectrum.basicOpen r ∧
      PrimeSpectrum.basicOpen (j₁.hom r) ≤ a ⁻¹ᵁ W ∧
      PrimeSpectrum.basicOpen (j₂.hom r) ≤ b ⁻¹ᵁ W := by
    intro p
    have hpt : ∃ t : T, (∀ x, Spec.map j₁ x = p → a x = t) ∧
        (∀ y, Spec.map j₂ y = p → b y = t) := by
      have hp : p ∈ Set.range (Spec.map j₁) ∪ Set.range (Spec.map j₂) := by
        rw [hj_surj]; exact Set.mem_univ p
      rcases hp with ⟨x₀, rfl⟩ | ⟨y₀, rfl⟩
      · exact ⟨a x₀, fun x hx ↦ by rw [h₁_inj hx], fun y hy ↦ (hfiber x₀ y hy.symm).symm⟩
      · exact ⟨b y₀, fun x hx ↦ hfiber x y₀ hx, fun y hy ↦ by rw [h₂_inj hy]⟩
    obtain ⟨t, hta, htb⟩ := hpt
    obtain ⟨W, hW, htW, -⟩ := exists_isAffineOpen_mem_and_subset (X := T) (x := t)
      (U := ⊤) trivial
    have : IsClosedImmersion (Spec.map j₁) := isClosedImmersion_spec_pullbackFst f g hg
    have : IsClosedImmersion (Spec.map j₂) := isClosedImmersion_spec_pullbackSnd f g hf
    let K₁ : Set (Spec (.of P)) := Spec.map j₁ '' (a ⁻¹' (W : Set T))ᶜ
    let K₂ : Set (Spec (.of P)) := Spec.map j₂ '' (b ⁻¹' (W : Set T))ᶜ
    have hK₁ : IsClosed K₁ := (Spec.map j₁).isClosedMap _
      (isClosed_compl_iff.mpr (W.isOpen.preimage a.continuous))
    have hK₂ : IsClosed K₂ := (Spec.map j₂).isClosedMap _
      (isClosed_compl_iff.mpr (W.isOpen.preimage b.continuous))
    have hpU : p ∈ (⟨(K₁ ∪ K₂)ᶜ, (hK₁.union hK₂).isOpen_compl⟩ : (Spec (.of P)).Opens) := by
      rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hx (by simpa [hta x rfl] using htW)
      · exact hy (by simpa [htb y rfl] using htW)
    obtain ⟨_, ⟨r, rfl⟩, hpr, hrU⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpU
    refine ⟨r, W, hW, hpr, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · by_contra hxa; exact hrU hx (Or.inl ⟨x, hxa, rfl⟩)
    · by_contra hyb; exact hrU hy (Or.inr ⟨y, hyb, rfl⟩)
  let r : Spec (.of P) → P := fun p ↦ Classical.choose (hnbhd p)
  let W : Spec (.of P) → T.Opens := fun p ↦ Classical.choose (Classical.choose_spec (hnbhd p))
  have hW : ∀ p, IsAffineOpen (W p) := fun p ↦
    (Classical.choose_spec (Classical.choose_spec (hnbhd p))).1
  have hrp : ∀ p, p ∈ PrimeSpectrum.basicOpen (r p) := fun p ↦
    (Classical.choose_spec (Classical.choose_spec (hnbhd p))).2.1
  have hrA : ∀ p, PrimeSpectrum.basicOpen (j₁.hom (r p)) ≤ a ⁻¹ᵁ (W p) := fun p ↦
    (Classical.choose_spec (Classical.choose_spec (hnbhd p))).2.2.1
  have hrB : ∀ p, PrimeSpectrum.basicOpen (j₂.hom (r p)) ≤ b ⁻¹ᵁ (W p) := fun p ↦
    (Classical.choose_spec (Classical.choose_spec (hnbhd p))).2.2.2
  have hloc : ∀ p : Spec (.of P), ∃ lp : Spec (.of (Localization.Away (r p))) ⟶ T,
      Spec.map (CommRingCat.ofHom (Localization.awayMap j₁.hom (r p))) ≫ lp =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (j₁.hom (r p))))) ≫ a ∧
      Spec.map (CommRingCat.ofHom (Localization.awayMap j₂.hom (r p))) ≫ lp =
        Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (j₂.hom (r p))))) ≫ b := by
    intro p
    let αp := restrictToBasicOpenHom a (hW p) (j₁.hom (r p)) (hrA p)
    let βp := restrictToBasicOpenHom b (hW p) (j₂.hom (r p)) (hrB p)
    have hfr : f.hom (j₁.hom (r p)) = g.hom (j₂.hom (r p)) := (r p).2
    have hu : IsUnit (algebraMap C (Localization.Away (f.hom (j₁.hom (r p))))
        (g.hom (j₂.hom (r p)))) := by
      rw [← hfr]; exact IsLocalization.Away.algebraMap_isUnit _
    have : IsAffine (W p).toScheme := hW p
    have hcomp_cat : αp ≫ CommRingCat.ofHom (Localization.awayMap f.hom (j₁.hom (r p))) =
        βp ≫ CommRingCat.ofHom (IsLocalization.Away.lift (j₂.hom (r p))
          (g := (algebraMap C (Localization.Away (f.hom (j₁.hom (r p))))).comp g.hom) hu) := by
      rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, ← cancel_mono (hW p).isoSpec.inv,
        ← cancel_mono (W p).ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        SpecMap_restrictToBasicOpenHom, SpecMap_restrictToBasicOpenHom,
        ← Category.assoc (Spec.map _), ← Category.assoc (Spec.map _),
        ← Spec.map_comp, ← Spec.map_comp]
      have hf_comm : CommRingCat.ofHom (algebraMap A (Localization.Away (j₁.hom (r p)))) ≫
          CommRingCat.ofHom (Localization.awayMap f.hom (j₁.hom (r p))) =
          f ≫ CommRingCat.ofHom (algebraMap C (Localization.Away (f.hom (j₁.hom (r p))))) := by
        ext x; simp [IsLocalization.Away.map]
      have hg_comm : CommRingCat.ofHom (algebraMap B (Localization.Away (j₂.hom (r p)))) ≫
          CommRingCat.ofHom (IsLocalization.Away.lift (j₂.hom (r p))
            (g := (algebraMap C (Localization.Away (f.hom (j₁.hom (r p))))).comp g.hom) hu) =
          g ≫ CommRingCat.ofHom (algebraMap C (Localization.Away (f.hom (j₁.hom (r p))))) := by
        ext x; simp
      rw [hf_comm, hg_comm, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hab]
    have hcomp : (Localization.awayMap f.hom (j₁.hom (r p))).comp αp.hom =
        (IsLocalization.Away.lift (j₂.hom (r p))
          (g := (algebraMap C (Localization.Away (f.hom (j₁.hom (r p))))).comp g.hom)
          hu).comp βp.hom := by
      ext x; exact ConcreteCategory.congr_hom hcomp_cat x
    obtain ⟨γp, hγ₁, hγ₂⟩ := localizationAwayPullbackLift f.hom g.hom j₁.hom j₂.hom
      (fun _ ↦ rfl) (fun _ ↦ rfl) (r p) αp.hom βp.hom hu hcomp
    refine ⟨Spec.map (CommRingCat.ofHom γp) ≫ (hW p).isoSpec.inv ≫ (W p).ι, ?_, ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      have h1 : CommRingCat.ofHom γp ≫ CommRingCat.ofHom (Localization.awayMap j₁.hom (r p)) =
          αp := by ext x; exact RingHom.congr_fun hγ₁ x
      rw [h1]; exact SpecMap_restrictToBasicOpenHom a (hW p) (j₁.hom (r p)) (hrA p)
    · rw [← Category.assoc, ← Spec.map_comp]
      have h2 : CommRingCat.ofHom γp ≫ CommRingCat.ofHom (Localization.awayMap j₂.hom (r p)) =
          βp := by ext x; exact RingHom.congr_fun hγ₂ x
      rw [h2]; exact SpecMap_restrictToBasicOpenHom b (hW p) (j₂.hom (r p)) (hrB p)
  exact glue_of_SpecMap_pair_local_lifts j₁ j₂ hj_inj hj_surj a b r hrp
    (fun p ↦ Classical.choose (hloc p))
    (fun p ↦ (Classical.choose_spec (hloc p)).1)
    (fun p ↦ (Classical.choose_spec (hloc p)).2)

end AffinePushout

section AffineCoequalizer

private noncomputable def localizationAwayEqualizerLift {A C S : Type u}
    [CommRing A] [CommRing C] [CommRing S]
    (p₁ p₂ : A →+* C) (π : RingHom.eqLocus p₁ p₂ →+* A) (hπ : ∀ x, π x = x.1)
    (r : RingHom.eqLocus p₁ p₂) (α : S →+* Localization.Away (π r))
    (hu : IsUnit (algebraMap C (Localization.Away (p₁ (π r))) (p₂ (π r))))
    (hcomp : (Localization.awayMap p₁ (π r)).comp α =
      (IsLocalization.Away.lift (π r)
        (g := (algebraMap C (Localization.Away (p₁ (π r)))).comp p₂) hu).comp α) :
    { γ : S →+* Localization.Away r // (Localization.awayMap π r).comp γ = α } := by
  classical
  let φ₁ : Localization.Away (π r) →+* Localization.Away (p₁ (π r)) :=
    Localization.awayMap p₁ (π r)
  let φ₂ : Localization.Away (π r) →+* Localization.Away (p₁ (π r)) :=
    IsLocalization.Away.lift (π r)
      (g := (algebraMap C (Localization.Away (p₁ (π r)))).comp p₂) hu
  have hpr : p₁ (π r) = p₂ (π r) := by rw [hπ]; exact r.2
  have hexists : ∀ s : S, ∃ y : Localization.Away r, Localization.awayMap π r y = α s := by
    intro s
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (π r) (α s)
    have hC_eq : algebraMap C (Localization.Away (p₁ (π r))) (p₁ a) =
        algebraMap C (Localization.Away (p₁ (π r))) (p₂ a) := by
      have h1 : φ₁ (α s) = φ₂ (α s) := RingHom.congr_fun hcomp s
      calc algebraMap C _ (p₁ a)
          = φ₁ (algebraMap A _ a) := by simp [φ₁, IsLocalization.Away.map]
        _ = φ₁ (α s * algebraMap A _ (π r) ^ n) := by rw [ha]
        _ = φ₁ (α s) * φ₁ (algebraMap A _ (π r)) ^ n := by rw [map_mul, map_pow]
        _ = φ₂ (α s) * algebraMap C _ (p₁ (π r)) ^ n := by
            rw [h1]; simp [φ₁, IsLocalization.Away.map]
        _ = φ₂ (α s) * φ₂ (algebraMap A _ (π r)) ^ n := by simp [φ₂, hpr]
        _ = φ₂ (α s * algebraMap A _ (π r) ^ n) := by rw [← map_pow, ← map_mul]
        _ = φ₂ (algebraMap A _ a) := by rw [ha]
        _ = algebraMap C _ (p₂ a) := by simp [φ₂]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (p₁ (π r)) hC_eq
    have hmem : π r ^ k * a ∈ RingHom.eqLocus p₁ p₂ := by
      rw [RingHom.mem_eqLocus]
      simp only [map_mul, map_pow]
      rw [← hpr]
      exact hk
    let e : RingHom.eqLocus p₁ p₂ := ⟨π r ^ k * a, hmem⟩
    exact ⟨algebraMap _ (Localization.Away r) e * IsLocalization.Away.invSelf r ^ (n + k),
      awayMap_eq_of_mul_pow π r e a (α s) n k (by simpa [map_pow] using ha) (by simp [e, hπ])⟩
  have huniq : ∀ y₁ y₂ : Localization.Away r,
      Localization.awayMap π r y₁ = Localization.awayMap π r y₂ → y₁ = y₂ :=
    fun y₁ y₂ h ↦ awayMap_pair_jointly_inj
      (R := CommRingCat.of (RingHom.eqLocus p₁ p₂)) (A := CommRingCat.of A)
      (B := CommRingCat.of A) (CommRingCat.ofHom π) (CommRingCat.ofHom π)
      (fun _ _ h₁ _ ↦ Subtype.ext (by simpa [hπ] using h₁)) r y₁ y₂ h h
  let γfun : S → Localization.Away r := fun s ↦ Classical.choose (hexists s)
  have hγ : ∀ s, Localization.awayMap π r (γfun s) = α s := fun s ↦
    Classical.choose_spec (hexists s)
  let γ : S →+* Localization.Away r :=
    { toFun := γfun
      map_one' := huniq _ _ (by simp [hγ])
      map_mul' := fun x y ↦ huniq _ _ (by simp [hγ])
      map_zero' := huniq _ _ (by simp [hγ])
      map_add' := fun x y ↦ huniq _ _ (by simp [hγ]) }
  exact ⟨γ, by ext s; exact hγ s⟩

/-- For surjective ring homomorphisms `p₁, p₂ : A ⟶ C` with `A` integral over their equalizer
subring `E` and `E → C` surjective, `Spec E` is the coequalizer of `Spec C ⇉ Spec A` in
`Scheme`. -/
@[nolint defsWithUnderscore]
noncomputable def isColimit_spec_ringEqualizer {A C : CommRingCat.{u}} (p₁ p₂ : A ⟶ C)
    (hp₁ : Function.Surjective p₁.hom) (hp₂ : Function.Surjective p₂.hom)
    (hint : Algebra.IsIntegral (RingHom.eqLocus p₁.hom p₂.hom) A)
    (hsurj : Function.Surjective (p₁.hom.comp (RingHom.eqLocus p₁.hom p₂.hom).subtype)) :
    IsColimit (Cofork.ofπ (f := Spec.map p₁) (g := Spec.map p₂)
      (Spec.map (CommRingCat.ofHom (RingHom.eqLocus p₁.hom p₂.hom).subtype))
      (by
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext ⟨_, hx⟩
        exact hx)) := by
  classical
  let E := RingHom.eqLocus p₁.hom p₂.hom
  let ι : CommRingCat.of E ⟶ A := CommRingCat.ofHom E.subtype
  have hι_inj : Function.Injective ι.hom := Subtype.val_injective
  have hι_surj : Function.Surjective (Spec.map ι) :=
    RingHom.IsIntegral.comap_surjective (algebraMap_isIntegral_iff.mpr hint) hι_inj
  have hι_range : Set.range (Spec.map ι) ∪ Set.range (Spec.map ι) = Set.univ := by
    simp [Set.range_eq_univ.mpr hι_surj]
  have hcond_ring : ι ≫ p₁ = ι ≫ p₂ := by ext ⟨x, hx⟩; exact hx
  have hpι_inj : Function.Injective (Spec.map (ι ≫ p₁)) :=
    PrimeSpectrum.comap_injective_of_surjective (ι ≫ p₁).hom hsurj
  have hex : ∀ s : Cofork (Spec.map p₁) (Spec.map p₂),
      ∃ m : Spec (.of E) ⟶ s.pt, Spec.map ι ≫ m = s.π := by
    intro s
    let T := s.pt
    let a : Spec A ⟶ T := s.π
    have hab : Spec.map p₁ ≫ a = Spec.map p₂ ≫ a := s.condition
    have hmem_range : ∀ w : Spec A,
        (RingHom.ker p₁.hom ≤ w.asIdeal ∨ RingHom.ker p₂.hom ≤ w.asIdeal) →
        ∃ z : Spec C, Spec.map (ι ≫ p₁) z = Spec.map ι w ∧ a w = (Spec.map p₁ ≫ a) z := by
      intro w hw
      have : w.asIdeal.IsPrime := w.isPrime
      rcases hw with hw₁ | hw₂
      · let z : Spec C := ⟨Ideal.map p₁.hom w.asIdeal, Ideal.map_isPrime_of_surjective hp₁ hw₁⟩
        have hzw : Spec.map p₁ z = w := PrimeSpectrum.ext <| by
          change Ideal.comap p₁.hom (Ideal.map p₁.hom w.asIdeal) = w.asIdeal
          rw [Ideal.comap_map_of_surjective p₁.hom hp₁]; exact sup_of_le_left hw₁
        refine ⟨z, ?_, by rw [← hzw]; rfl⟩
        rw [Spec.map_comp]
        exact congrArg (Spec.map ι) hzw
      · let z : Spec C := ⟨Ideal.map p₂.hom w.asIdeal, Ideal.map_isPrime_of_surjective hp₂ hw₂⟩
        have hzw : Spec.map p₂ z = w := PrimeSpectrum.ext <| by
          change Ideal.comap p₂.hom (Ideal.map p₂.hom w.asIdeal) = w.asIdeal
          rw [Ideal.comap_map_of_surjective p₂.hom hp₂]; exact sup_of_le_left hw₂
        refine ⟨z, ?_, by rw [← hzw]; change (Spec.map p₂ ≫ a) z = (Spec.map p₁ ≫ a) z; rw [hab]⟩
        rw [hcond_ring, Spec.map_comp]
        exact congrArg (Spec.map ι) hzw
    have houtside : ∀ w₁ w₂ : Spec A, Spec.map ι w₁ = Spec.map ι w₂ →
        ¬ RingHom.ker p₁.hom ≤ w₁.asIdeal → ¬ RingHom.ker p₂.hom ≤ w₁.asIdeal → w₁ = w₂ := by
      intro w₁ w₂ hw h1 h2
      obtain ⟨u, hu_ker, hu_not⟩ := IsConcreteLE.not_le_iff_exists.mp h1
      obtain ⟨v, hv_ker, hv_not⟩ := IsConcreteLE.not_le_iff_exists.mp h2
      have huv_E : u * v ∈ E := by
        rw [RingHom.mem_eqLocus]
        simp [RingHom.mem_ker.mp hu_ker, RingHom.mem_ker.mp hv_ker]
      have huv_not₁ : u * v ∉ w₁.asIdeal := fun hmem ↦
        (w₁.isPrime.mem_or_mem hmem).elim hu_not hv_not
      have huv_not₂ : u * v ∉ w₂.asIdeal := by
        intro hmem
        apply huv_not₁
        have : (⟨u * v, huv_E⟩ : E) ∈ (Spec.map ι w₂).asIdeal := hmem
        rw [← hw] at this
        exact this
      apply PrimeSpectrum.ext
      ext z
      have huvz_E : u * v * z ∈ E := by
        rw [RingHom.mem_eqLocus]
        simp [RingHom.mem_ker.mp hu_ker, RingHom.mem_ker.mp hv_ker]
      constructor <;> intro hz
      · have hzE : (⟨u * v * z, huvz_E⟩ : E) ∈ (Spec.map ι w₁).asIdeal :=
          w₁.asIdeal.mul_mem_left _ hz
        rw [hw] at hzE
        exact (w₂.isPrime.mem_or_mem hzE).resolve_left huv_not₂
      · have hzE : (⟨u * v * z, huvz_E⟩ : E) ∈ (Spec.map ι w₂).asIdeal :=
          w₂.asIdeal.mul_mem_left _ hz
        rw [← hw] at hzE
        exact (w₁.isPrime.mem_or_mem hzE).resolve_left huv_not₁
    have hfiber : ∀ x y : Spec A, Spec.map ι x = Spec.map ι y → a x = a y := by
      intro x y hxy
      by_cases hx : RingHom.ker p₁.hom ≤ x.asIdeal ∨ RingHom.ker p₂.hom ≤ x.asIdeal
      · by_cases hy : RingHom.ker p₁.hom ≤ y.asIdeal ∨ RingHom.ker p₂.hom ≤ y.asIdeal
        · obtain ⟨z₁, hz₁, hax⟩ := hmem_range x hx
          obtain ⟨z₂, hz₂, hay⟩ := hmem_range y hy
          have hz : z₁ = z₂ := hpι_inj (hz₁.trans (hxy.trans hz₂.symm))
          rw [hax, hay, hz]
        · rw [not_or] at hy
          rw [houtside y x hxy.symm hy.1 hy.2]
      · rw [not_or] at hx
        rw [houtside x y hxy hx.1 hx.2]
    have hnbhd : ∀ p : Spec (.of E), ∃ (r : E) (W : T.Opens), IsAffineOpen W ∧
        p ∈ PrimeSpectrum.basicOpen r ∧ PrimeSpectrum.basicOpen (ι.hom r) ≤ a ⁻¹ᵁ W := by
      intro p
      obtain ⟨x₀, rfl⟩ := hι_surj p
      obtain ⟨W, hW, htW, -⟩ := exists_isAffineOpen_mem_and_subset (X := T) (x := a x₀)
        (U := ⊤) trivial
      have : IsIntegralHom (Spec.map ι) :=
        IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr hint)
      let K : Set (Spec (.of E)) := Spec.map ι '' (a ⁻¹' (W : Set T))ᶜ
      have hK : IsClosed K := (Spec.map ι).isClosedMap _
        (isClosed_compl_iff.mpr (W.isOpen.preimage a.continuous))
      have hpU : Spec.map ι x₀ ∈ (⟨Kᶜ, hK.isOpen_compl⟩ : (Spec (.of E)).Opens) := by
        rintro ⟨x, hx, hxx⟩
        exact hx (by simpa [hfiber x x₀ hxx] using htW)
      obtain ⟨_, ⟨r, rfl⟩, hpr, hrU⟩ :=
        Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpU
      refine ⟨r, W, hW, hpr, fun x hx ↦ ?_⟩
      by_contra hxa
      exact hrU hx ⟨x, hxa, rfl⟩
    let r : Spec (.of E) → E := fun p ↦ Classical.choose (hnbhd p)
    let W : Spec (.of E) → T.Opens := fun p ↦ Classical.choose (Classical.choose_spec (hnbhd p))
    have hW : ∀ p, IsAffineOpen (W p) := fun p ↦
      (Classical.choose_spec (Classical.choose_spec (hnbhd p))).1
    have hrp : ∀ p, p ∈ PrimeSpectrum.basicOpen (r p) := fun p ↦
      (Classical.choose_spec (Classical.choose_spec (hnbhd p))).2.1
    have hrA : ∀ p, PrimeSpectrum.basicOpen (ι.hom (r p)) ≤ a ⁻¹ᵁ (W p) := fun p ↦
      (Classical.choose_spec (Classical.choose_spec (hnbhd p))).2.2
    have hloc : ∀ p : Spec (.of E), ∃ lp : Spec (.of (Localization.Away (r p))) ⟶ T,
        Spec.map (CommRingCat.ofHom (Localization.awayMap ι.hom (r p))) ≫ lp =
          Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (ι.hom (r p))))) ≫ a := by
      intro p
      let αp := restrictToBasicOpenHom a (hW p) (ι.hom (r p)) (hrA p)
      have hpr : p₁.hom (ι.hom (r p)) = p₂.hom (ι.hom (r p)) := (r p).2
      have hu : IsUnit (algebraMap C (Localization.Away (p₁.hom (ι.hom (r p))))
          (p₂.hom (ι.hom (r p)))) := by
        rw [← hpr]; exact IsLocalization.Away.algebraMap_isUnit _
      have : IsAffine (W p).toScheme := hW p
      have hcomp_cat : αp ≫ CommRingCat.ofHom (Localization.awayMap p₁.hom (ι.hom (r p))) =
          αp ≫ CommRingCat.ofHom (IsLocalization.Away.lift (ι.hom (r p))
            (g := (algebraMap C (Localization.Away (p₁.hom (ι.hom (r p))))).comp p₂.hom)
            hu) := by
        rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, ← cancel_mono (hW p).isoSpec.inv,
          ← cancel_mono (W p).ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          SpecMap_restrictToBasicOpenHom, ← Category.assoc (Spec.map _),
          ← Category.assoc (Spec.map _), ← Spec.map_comp, ← Spec.map_comp]
        have hp₁_comm : CommRingCat.ofHom (algebraMap A (Localization.Away (ι.hom (r p)))) ≫
            CommRingCat.ofHom (Localization.awayMap p₁.hom (ι.hom (r p))) =
            p₁ ≫ CommRingCat.ofHom (algebraMap C
              (Localization.Away (p₁.hom (ι.hom (r p))))) := by
          ext x; simp [IsLocalization.Away.map]
        have hp₂_comm : CommRingCat.ofHom (algebraMap A (Localization.Away (ι.hom (r p)))) ≫
            CommRingCat.ofHom (IsLocalization.Away.lift (ι.hom (r p))
              (g := (algebraMap C (Localization.Away (p₁.hom (ι.hom (r p))))).comp p₂.hom) hu) =
            p₂ ≫ CommRingCat.ofHom (algebraMap C
              (Localization.Away (p₁.hom (ι.hom (r p))))) := by
          ext x; simp
        rw [hp₁_comm, hp₂_comm, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hab]
      have hcomp : (Localization.awayMap p₁.hom (ι.hom (r p))).comp αp.hom =
          (IsLocalization.Away.lift (ι.hom (r p))
            (g := (algebraMap C (Localization.Away (p₁.hom (ι.hom (r p))))).comp p₂.hom)
            hu).comp αp.hom := by
        ext x; exact ConcreteCategory.congr_hom hcomp_cat x
      obtain ⟨γp, hγ⟩ := localizationAwayEqualizerLift p₁.hom p₂.hom ι.hom (fun _ ↦ rfl) (r p)
        αp.hom hu hcomp
      refine ⟨Spec.map (CommRingCat.ofHom γp) ≫ (hW p).isoSpec.inv ≫ (W p).ι, ?_⟩
      rw [← Category.assoc, ← Spec.map_comp]
      have h1 : CommRingCat.ofHom γp ≫ CommRingCat.ofHom (Localization.awayMap ι.hom (r p)) =
          αp := by ext x; exact RingHom.congr_fun hγ x
      rw [h1]; exact SpecMap_restrictToBasicOpenHom a (hW p) (ι.hom (r p)) (hrA p)
    have hm := glue_of_SpecMap_pair_local_lifts ι ι (fun _ _ h _ ↦ hι_inj h) hι_range a a r hrp
      (fun p ↦ Classical.choose (hloc p))
      (fun p ↦ Classical.choose_spec (hloc p))
      (fun p ↦ Classical.choose_spec (hloc p))
    exact ⟨hm.choose, hm.choose_spec.1⟩
  refine Cofork.IsColimit.mk _ (fun s ↦ Classical.choose (hex s))
    (fun s ↦ Classical.choose_spec (hex s)) fun s m hm ↦ ?_
  exact eq_of_SpecMap_comp_eq ι hι_inj hι_surj (hm.trans (Classical.choose_spec (hex s)).symm)

end AffineCoequalizer

section FlatBaseChangeSchemes

private lemma schemeSpec_map_op {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Scheme.Spec.map f.op = Spec.map f :=
  rfl

/-- Flat base change isomorphism for the spectrum of a fiber product of `R`-algebras. -/
noncomputable def pullbackSpecPullbackIso {R S A B C : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (RingHom.pullbackSubalgebra f g)))) ≅
    Spec (.of <| RingHom.pullbackSubalgebra
      (Algebra.TensorProduct.map (AlgHom.id S S) f)
      (Algebra.TensorProduct.map (AlgHom.id S S) g)) :=
  pullbackSpecIso R S (RingHom.pullbackSubalgebra f g) ≪≫
    Scheme.Spec.mapIso
      (RingHom.pullbackBaseChangeAlgEquiv f g).symm.toRingEquiv.toCommRingCatIso.op

/-- Compatibility of `pullbackSpecPullbackIso` with the first pullback projection. -/
@[reassoc (attr := simp)]
theorem pullbackSpecPullbackIso_hom_fst {R S A B C : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    (pullbackSpecPullbackIso (S := S) f g).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap S _)) = pullback.fst _ _ := by
  dsimp only [pullbackSpecPullbackIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, Iso.op_hom, RingEquiv.toCommRingCatIso_hom, schemeSpec_map_op,
    ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap S (RingHom.pullbackSubalgebra
        (Algebra.TensorProduct.map (AlgHom.id S S) f)
        (Algebra.TensorProduct.map (AlgHom.id S S) g))) ≫
      CommRingCat.ofHom (RingHom.pullbackBaseChangeAlgEquiv (S := S) f g).symm.toRingEquiv =
      CommRingCat.ofHom (algebraMap S (S ⊗[R] RingHom.pullbackSubalgebra f g)) := by
    ext s
    exact (RingHom.pullbackBaseChangeAlgEquiv (S := S) f g).symm.commutes s
  rw [h]
  exact pullbackSpecIso_hom_fst' R S (RingHom.pullbackSubalgebra f g)

/-- Compatibility of `pullbackSpecPullbackIso` with the second pullback projection. -/
@[reassoc (attr := simp)]
theorem pullbackSpecPullbackIso_hom_snd {R S A B C : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    (pullbackSpecPullbackIso (S := S) f g).hom ≫
      Spec.map (CommRingCat.ofHom
        (↑(RingHom.pullbackBaseChangeAlgEquiv (S := S) f g) :
          S ⊗[R] RingHom.pullbackSubalgebra f g →+*
            RingHom.pullbackSubalgebra
              (Algebra.TensorProduct.map (AlgHom.id S S) f)
              (Algebra.TensorProduct.map (AlgHom.id S S) g))) ≫
      Spec.map (CommRingCat.ofHom
        (↑(Algebra.TensorProduct.includeRight :
          RingHom.pullbackSubalgebra f g →ₐ[R] S ⊗[R] RingHom.pullbackSubalgebra f g) :
          RingHom.pullbackSubalgebra f g →+* S ⊗[R] RingHom.pullbackSubalgebra f g)) =
      pullback.snd _ _ := by
  dsimp only [pullbackSpecPullbackIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, Iso.op_hom, RingEquiv.toCommRingCatIso_hom, schemeSpec_map_op,
    ← Category.assoc (Spec.map _), ← Spec.map_comp]
  have h : CommRingCat.ofHom
        (↑(RingHom.pullbackBaseChangeAlgEquiv (S := S) f g) :
          S ⊗[R] RingHom.pullbackSubalgebra f g →+*
            RingHom.pullbackSubalgebra
              (Algebra.TensorProduct.map (AlgHom.id S S) f)
              (Algebra.TensorProduct.map (AlgHom.id S S) g)) ≫
      CommRingCat.ofHom (RingHom.pullbackBaseChangeAlgEquiv (S := S) f g).symm.toRingEquiv =
      𝟙 _ :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦
      (RingHom.pullbackBaseChangeAlgEquiv (S := S) f g).symm_apply_apply x
  rw [h, Spec.map_id, Category.id_comp, ← AlgHom.toRingHom_eq_coe]
  exact pullbackSpecIso_hom_snd R S (RingHom.pullbackSubalgebra f g)

/-- Flat base change isomorphism for the spectrum of an equalizer of `R`-algebras. -/
noncomputable def pullbackSpecEqualizerIso {R S A C : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AlgHom.equalizer p₁ p₂)))) ≅
    Spec (.of <| AlgHom.equalizer
      (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
      (Algebra.TensorProduct.map (AlgHom.id S S) p₂)) :=
  pullbackSpecIso R S (AlgHom.equalizer p₁ p₂) ≪≫
    Scheme.Spec.mapIso
      (RingHom.equalizerBaseChangeAlgEquiv p₁ p₂).symm.toRingEquiv.toCommRingCatIso.op

/-- Compatibility of `pullbackSpecEqualizerIso` with the first pullback projection. -/
@[reassoc (attr := simp)]
theorem pullbackSpecEqualizerIso_hom_fst {R S A C : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) :
    (pullbackSpecEqualizerIso (S := S) p₁ p₂).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap S _)) = pullback.fst _ _ := by
  dsimp only [pullbackSpecEqualizerIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, Iso.op_hom, RingEquiv.toCommRingCatIso_hom, schemeSpec_map_op,
    ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap S (AlgHom.equalizer
        (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
        (Algebra.TensorProduct.map (AlgHom.id S S) p₂))) ≫
      CommRingCat.ofHom (RingHom.equalizerBaseChangeAlgEquiv (S := S) p₁ p₂).symm.toRingEquiv =
      CommRingCat.ofHom (algebraMap S (S ⊗[R] AlgHom.equalizer p₁ p₂)) := by
    ext s
    exact (RingHom.equalizerBaseChangeAlgEquiv (S := S) p₁ p₂).symm.commutes s
  rw [h]
  exact pullbackSpecIso_hom_fst' R S (AlgHom.equalizer p₁ p₂)

/-- Compatibility of `pullbackSpecEqualizerIso` with the second pullback projection. -/
@[reassoc (attr := simp)]
theorem pullbackSpecEqualizerIso_hom_snd {R S A C : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
    (p₁ p₂ : A →ₐ[R] C) :
    (pullbackSpecEqualizerIso (S := S) p₁ p₂).hom ≫
      Spec.map (CommRingCat.ofHom
        (↑(RingHom.equalizerBaseChangeAlgEquiv (S := S) p₁ p₂) :
          S ⊗[R] AlgHom.equalizer p₁ p₂ →+*
            AlgHom.equalizer
              (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
              (Algebra.TensorProduct.map (AlgHom.id S S) p₂))) ≫
      Spec.map (CommRingCat.ofHom
        (↑(Algebra.TensorProduct.includeRight :
          AlgHom.equalizer p₁ p₂ →ₐ[R] S ⊗[R] AlgHom.equalizer p₁ p₂) :
          AlgHom.equalizer p₁ p₂ →+* S ⊗[R] AlgHom.equalizer p₁ p₂)) =
      pullback.snd _ _ := by
  dsimp only [pullbackSpecEqualizerIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, Iso.op_hom, RingEquiv.toCommRingCatIso_hom, schemeSpec_map_op,
    ← Category.assoc (Spec.map _), ← Spec.map_comp]
  have h : CommRingCat.ofHom
        (↑(RingHom.equalizerBaseChangeAlgEquiv (S := S) p₁ p₂) :
          S ⊗[R] AlgHom.equalizer p₁ p₂ →+*
            AlgHom.equalizer
              (Algebra.TensorProduct.map (AlgHom.id S S) p₁)
              (Algebra.TensorProduct.map (AlgHom.id S S) p₂)) ≫
      CommRingCat.ofHom (RingHom.equalizerBaseChangeAlgEquiv (S := S) p₁ p₂).symm.toRingEquiv =
      𝟙 _ :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦
      (RingHom.equalizerBaseChangeAlgEquiv (S := S) p₁ p₂).symm_apply_apply x
  rw [h, Spec.map_id, Category.id_comp, ← AlgHom.toRingHom_eq_coe]
  exact pullbackSpecIso_hom_snd R S (AlgHom.equalizer p₁ p₂)

end FlatBaseChangeSchemes

end AlgebraicGeometry.Scheme
