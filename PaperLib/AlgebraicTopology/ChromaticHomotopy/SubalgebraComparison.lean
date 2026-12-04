module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ComparisonMap
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousSpectrum.Localization
public import Mathlib.RingTheory.FiniteType
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Subsemiring
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Homogeneous Subalgebra Comparison Maps, Graded Nakayama, and Cohomological Stratification

Layer 3 foundations for Balmer's comparison map on homogeneous subalgebras of graded cohomology
rings of tensor-triangulated categories: induced internal gradings and Noetherianity of homogeneous
spectra, prime localization reduction, the graded-local maximal ideal hit criterion via iterated
mapping-cone tensor products, graded Nakayama and coherent mapping-cone nonvanishing,
local-coherence surjectivity, bijection lifting, and cohomologically stratified homeomorphisms.

## Main declarations

- `GradedRing.subalgebraGrading`, `GradedRing.gradedRingSubalgebraGrading`,
  `GradedRing.isHomogeneous_adjoin`, `GradedRing.isHomogeneous_adjoin_union`,
  `Algebra.FiniteType.adjoin_union_of_finite`, `HomogeneousSpectrum.instNoetherianSpace`.
- `HomogeneousSpectrum.maximalPointAtPrime`,
  `HomogeneousSpectrum.mem_range_of_maximalPointAtPrime_mem_range`,
  `CategoryTheory.BalmerSpectrum.mem_range_comparisonMapOfHom_of_local`.
- `CategoryTheory.tensorFin`, `CategoryTheory.tensorFinAppendIso`,
  `CategoryTheory.BalmerSpectrum.exists_comparisonMapOfHom_eq_maximal_iff`.
- `GradedRing.smul_top_ne_top_of_le_maximalHomogeneousIdeal`,
  `GradedRing.coherent_and_nontrivial_of_exact_cone`, `CategoryTheory.ShiftHomPiece`,
  `CategoryTheory.ShiftHomModule`, `CategoryTheory.shiftHomGrading`,
  `CategoryTheory.shiftHomEndAction`, `CategoryTheory.shiftHomModuleOfHom`,
  `CategoryTheory.shiftHomModule_tensor_cone_coherent_and_nontrivial`,
  `CategoryTheory.BalmerSpectrum.exists_comparisonMapOfHom_eq_maximal_of_coherent`,
  `CategoryTheory.BalmerSpectrum.surjective_comparisonMapOfHom_of_local_coherent`.
- `HomogeneousSpectrum.bijective_of_fg_subalgebra_injective`,
  `CategoryTheory.BalmerSpectrum.IsCohomologicallyStratified`,
  `CategoryTheory.BalmerSpectrum.isClosedMap_of_cohomologicallyStratified`,
  `CategoryTheory.BalmerSpectrum.homeomorphOfCohomologicallyStratified`,
  `CategoryTheory.BalmerSpectrum.homeomorphOfFgSubalgebraStratified`.
-/

@[expose] public section

open scoped DirectSum BigOperators
open DirectSum SetLike Topology TopologicalSpace

/-! ### 1. Homogeneous Subalgebras, Induced Internal Gradings, and Noetherian Spectra -/

namespace GradedRing
section SubalgebraGrading

variable {ι σ k A : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing k] [CommRing A]
  [Algebra k A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- Induced `ℤ`-submodule internal grading on a `k`-subalgebra `R : Subalgebra k A`. -/
def subalgebraGrading (R : Subalgebra k A) (i : ι) : Submodule ℤ R where
  carrier := {x : R | (x : A) ∈ 𝒜 i}
  zero_mem' := ZeroMemClass.zero_mem _
  add_mem' hx hy := AddMemClass.add_mem hx hy
  smul_mem' n x hx := by
    let G : AddSubgroup A :=
      { carrier := 𝒜 i
        add_mem' := AddMemClass.add_mem
        zero_mem' := ZeroMemClass.zero_mem _
        neg_mem' := fun h ↦ DirectSum.Decomposition.neg_mem_grade 𝒜 h }
    change R.val.toAddMonoidHom (n • x) ∈ G
    rw [map_zsmul]
    exact G.zsmul_mem hx n

/-- Definitional carrier characterization of `GradedRing.subalgebraGrading`. -/
lemma subalgebraGrading_def (R : Subalgebra k A) (i : ι) :
    (subalgebraGrading 𝒜 R i : Set R) = {x : R | (x : A) ∈ 𝒜 i} := rfl

@[simp, grind =] lemma mem_subalgebraGrading_iff (R : Subalgebra k A) (i : ι) (x : R) :
    x ∈ subalgebraGrading 𝒜 R i ↔ (x : A) ∈ 𝒜 i := Iff.rfl

/-- Multiplicative grading structure on `GradedRing.subalgebraGrading 𝒜 R`. -/
instance instGradedMonoidSubalgebraGrading (R : Subalgebra k A) :
    SetLike.GradedMonoid (subalgebraGrading 𝒜 R) where
  one_mem := SetLike.one_mem_graded 𝒜
  mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := 𝒜) hx hy

/-- Internal direct-sum decomposition of an `𝒜`-homogeneous subalgebra `R : Subalgebra k A`. -/
@[instance_reducible]
noncomputable def decompositionSubalgebraGrading (R : Subalgebra k A)
    (hR : DirectSum.SetLike.IsHomogeneous 𝒜 R) :
    DirectSum.Decomposition (subalgebraGrading 𝒜 R) :=
  let ℳ : ι → Submodule ℤ A := fun i ↦
    { carrier := 𝒜 i
      add_mem' := AddMemClass.add_mem
      zero_mem' := ZeroMemClass.zero_mem _
      smul_mem' := fun n _ hx ↦
        ({ carrier := 𝒜 i
           add_mem' := AddMemClass.add_mem
           zero_mem' := ZeroMemClass.zero_mem _
           neg_mem' := fun h ↦ DirectSum.Decomposition.neg_mem_grade 𝒜 h } :
          AddSubgroup A).zsmul_mem hx n }
  let _ : DirectSum.Decomposition ℳ :=
    { decompose' := DirectSum.decompose 𝒜
      left_inv := DirectSum.Decomposition.left_inv
      right_inv := DirectSum.Decomposition.right_inv }
  TauCeti.DirectSum.Decomposition.restrict ℳ (subalgebraGrading 𝒜 R)
    R.val.toAddMonoidHom.toIntLinearMap Subtype.val_injective (fun _ _ ↦ Iff.rfl)
    (fun i x ↦ ⟨⟨(DirectSum.decompose 𝒜 (x : A) i : A), hR i x.2⟩, rfl⟩)

/-- Induced `GradedRing` structure on any `𝒜`-homogeneous subalgebra `R : Subalgebra k A`. -/
@[instance_reducible]
noncomputable def gradedRingSubalgebraGrading (R : Subalgebra k A)
    (hR : DirectSum.SetLike.IsHomogeneous 𝒜 R) : GradedRing (subalgebraGrading 𝒜 R) :=
  { toDecomposition := decompositionSubalgebraGrading 𝒜 R hR }

/-- Homogeneous components of `x : R` under `subalgebraGrading 𝒜 R` agree with those in `A`. -/
lemma coe_decompose_subalgebraGrading (R : Subalgebra k A)
    (hR : DirectSum.SetLike.IsHomogeneous 𝒜 R) (x : R) (i : ι) :
    let _ := gradedRingSubalgebraGrading 𝒜 R hR
    ((DirectSum.decompose (subalgebraGrading 𝒜 R) x i : R) : A) =
      (DirectSum.decompose 𝒜 (x : A) i : A) := by
  let _ := gradedRingSubalgebraGrading 𝒜 R hR
  exact DirectSum.map_decompose_shift (subalgebraGrading 𝒜 R) 𝒜 R.val.toAddMonoidHom id
    Function.injective_id (fun j y hy ↦ (mem_subalgebraGrading_iff 𝒜 R j y).mp hy) i x

/-- Adjoining `𝒜`-homogeneous elements over `k` (with scalars in `𝒜 0`) yields an `𝒜`-homogeneous
`k`-subalgebra. -/
theorem isHomogeneous_adjoin (hk : ∀ c : k, algebraMap k A c ∈ 𝒜 0) {s : Set A}
    (hs : ∀ x ∈ s, SetLike.IsHomogeneousElem 𝒜 x) :
    DirectSum.SetLike.IsHomogeneous 𝒜 (Algebra.adjoin k s) := by
  change DirectSum.SetLike.IsHomogeneous 𝒜 (Algebra.adjoin k s).toSubsemiring
  rw [Algebra.adjoin_toSubsemiring]
  exact _root_.IsHomogeneous.subsemiringClosure_of_isHomogeneousElem fun x hx ↦
    hx.elim (fun ⟨c, hc⟩ ↦ hc ▸ ⟨0, hk c⟩) (hs x)

/-- Adjoining `𝒜`-homogeneous elements to an `𝒜`-homogeneous `k`-subalgebra `R` preserves
homogeneity. -/
theorem isHomogeneous_adjoin_union (hk : ∀ c : k, algebraMap k A c ∈ 𝒜 0) {R : Subalgebra k A}
    (hR : DirectSum.SetLike.IsHomogeneous 𝒜 R) {s : Set A}
    (hs : ∀ x ∈ s, SetLike.IsHomogeneousElem 𝒜 x) :
    DirectSum.SetLike.IsHomogeneous 𝒜 (Algebra.adjoin k ((R : Set A) ∪ s)) := by
  change DirectSum.SetLike.IsHomogeneous 𝒜 (Algebra.adjoin k ((R : Set A) ∪ s)).toSubsemiring
  rw [Algebra.adjoin_toSubsemiring]
  refine _root_.IsHomogeneous.subsemiringClosure fun i x hx ↦ ?_
  rcases hx with ⟨c, rfl⟩ | hxR | hxs
  · by_cases hi : i = 0
    · subst hi; rw [DirectSum.decompose_of_mem_same 𝒜 (hk c)]; exact Or.inl ⟨c, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (hk c) (Ne.symm hi)]; exact Or.inr (Or.inl R.zero_mem)
  · exact Or.inr (Or.inl (hR i hxR))
  · obtain ⟨d, hd⟩ := hs x hxs
    by_cases hid : i = d
    · subst hid; rw [DirectSum.decompose_of_mem_same 𝒜 hd]; exact Or.inr (Or.inr hxs)
    · rw [DirectSum.decompose_of_mem_ne 𝒜 hd (Ne.symm hid)]; exact Or.inr (Or.inl R.zero_mem)

end SubalgebraGrading
end GradedRing

/-- Adjoining a finite set `s` to a finitely generated `k`-subalgebra `R` preserves finite type. -/
theorem Algebra.FiniteType.adjoin_union_of_finite {k A : Type*} [CommSemiring k] [CommSemiring A]
    [Algebra k A] (R : Subalgebra k A) [Algebra.FiniteType k R] {s : Set A} (hs : s.Finite) :
    Algebra.FiniteType k (Algebra.adjoin k ((R : Set A) ∪ s)) := by
  classical
  obtain ⟨F, hF⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let F' : Finset A := F.image R.val
  have heq : Algebra.adjoin k ((R : Set A) ∪ s) = Algebra.adjoin k ((F' : Set A) ∪ s) := by
    refine le_antisymm (Algebra.adjoin_le ?_)
      (Algebra.adjoin_mono (Set.union_subset_union_left s fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact y.2))
    rintro x (hxR | hxs)
    · have hmap : ∀ y : R, y ∈ Algebra.adjoin k (F : Set R) →
          (y : A) ∈ Algebra.adjoin k ((F' : Set A) ∪ s) := fun y hy ↦ by
        induction hy using Algebra.adjoin_induction with
        | mem z hz =>
          exact Algebra.subset_adjoin (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)))
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add _ _ _ _ ha hb => exact add_mem ha hb
        | mul _ _ _ _ ha hb => exact mul_mem ha hb
      exact hmap ⟨x, hxR⟩ (hF.symm ▸ trivial)
    · exact Algebra.subset_adjoin (Or.inr hxs)
  rw [heq]; exact Algebra.FiniteType.adjoin_of_finite (F'.finite_toSet.union hs)

private theorem Algebra.FiniteType.adjoin_union_singleton {k A : Type*} [CommSemiring k]
    [CommSemiring A] [Algebra k A] (R : Subalgebra k A) [Algebra.FiniteType k R] (f : A) :
    Algebra.FiniteType k (Algebra.adjoin k ((R : Set A) ∪ {f})) :=
  adjoin_union_of_finite R (Set.finite_singleton f)

/-- Every Noetherian graded commutative ring has a Noetherian homogeneous prime spectrum. -/
instance HomogeneousSpectrum.instNoetherianSpace {ι σ A : Type*} [CommRing A] [IsNoetherianRing A]
    [DecidableEq ι] [AddMonoid ι] [SetLike σ A] [AddSubmonoidClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] : NoetherianSpace (HomogeneousSpectrum 𝒜) :=
  (HomogeneousSpectrum.isInducing_toPrimeSpectrum (𝒜 := 𝒜)).noetherianSpace

/-! ### 2. Prime Localization Reduction -/

namespace HomogeneousSpectrum
section PrimeLocalizationReduction

variable {ι σ A : Type*} [CommRing A] [AddCommGroup ι] [DecidableEq ι]
  [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

/-- The unique maximal homogeneous prime point of `Localization p.homogeneousPrimeCompl`. -/
noncomputable def maximalPointAtPrime (p : HomogeneousSpectrum 𝒜) :
    HomogeneousSpectrum (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
  ⟨p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl),
    IsLocalization.isPrime_of_isPrime_disjoint p.homogeneousPrimeCompl
      (Localization p.homogeneousPrimeCompl) p.asHomogeneousIdeal.toIdeal p.isPrime
      (Set.disjoint_left.mpr fun _ hs hp ↦ hs.2 hp)⟩

/-- Definitional unfolding of `HomogeneousSpectrum.maximalPointAtPrime`. -/
lemma maximalPointAtPrime_asHomogeneousIdeal (p : HomogeneousSpectrum 𝒜) :
    (maximalPointAtPrime p).asHomogeneousIdeal =
      p.asHomogeneousIdeal.map (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl) := rfl

/-- `maximalPointAtPrime p` equals `PaperLib.GradedRing.maximalHomogeneousIdeal` of the
localization. -/
theorem asHomogeneousIdeal_maximalPointAtPrime_eq_maximal (p : HomogeneousSpectrum 𝒜) :
    let _ : PaperLib.GradedRing.IsLocal (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
      isLocal_localization_homogeneousPrimeCompl p
    (maximalPointAtPrime p).asHomogeneousIdeal =
      PaperLib.GradedRing.maximalHomogeneousIdeal
        (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl) :=
  (maximalHomogeneousIdeal_localization_homogeneousPrimeCompl p).symm

/-- Pulling back `maximalPointAtPrime p` along `Localization.gradedAlgebraMap` recovers `p`. -/
@[simp, grind =] theorem comap_gradedAlgebraMap_maximalPointAtPrime (p : HomogeneousSpectrum 𝒜) :
    comap (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl) (maximalPointAtPrime p) = p :=
  ext_toIdeal <| IsLocalization.under_map_of_isPrime_disjoint p.homogeneousPrimeCompl
    (Localization p.homogeneousPrimeCompl) p.isPrime
    (Set.disjoint_left.mpr fun _ hs hp ↦ hs.2 hp)

/-- Prime localization reduction: if `maximalPointAtPrime p` lies in the range of a localized
comparison map fitting into a commutative square with `Localization.gradedAlgebraMap`, then `p`
lies in the range of the global map. -/
theorem mem_range_of_maximalPointAtPrime_mem_range {XK XL : Type*}
    (p : HomogeneousSpectrum 𝒜) (comapCat : XL → XK) (compK : XK → HomogeneousSpectrum 𝒜)
    (compL : XL → HomogeneousSpectrum (Localization.gradedSubmodule 𝒜 p.homogeneousPrimeCompl))
    (hcomm : ∀ Q : XL, comap (Localization.gradedAlgebraMap 𝒜 p.homogeneousPrimeCompl) (compL Q) =
      compK (comapCat Q))
    (hmem : maximalPointAtPrime p ∈ Set.range compL) : p ∈ Set.range compK := by
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨comapCat Q, by rw [← hcomm Q, hQ, comap_gradedAlgebraMap_maximalPointAtPrime]⟩

end PrimeLocalizationReduction
end HomogeneousSpectrum

namespace CategoryTheory
open Category Limits MonoidalCategory BraidedCategory Pretriangulated Triangulated ZeroObject
universe v v₂ u u₂ w

section CategoricalLocalizationReduction

variable {M : Type w} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorTriangulated C] [IsBifunctorialTensorShift C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [MonoidalCategory D] [SymmetricCategory D] [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorRight X).CommShift ℤ] [IsTensorTriangulated D] [IsBifunctorialTensorShift D]

/-- Categorical prime localization reduction: if the maximal homogeneous prime of the localization
at `p` lies in the range of the localized comparison map induced by a braided triangulated functor
`F : C ⥤ D`, then `p` lies in the range of the global comparison map. -/
theorem BalmerSpectrum.mem_range_comparisonMapOfHom_of_local
    {ι σ R : Type*} [CommRing R] [AddCommGroup ι] [DecidableEq ι]
    [SetLike σ R] [AddSubgroupClass σ R] (ℛ : ι → σ) [GradedRing ℛ]
    (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    (φ : R →+* TwistedSectionRing τ) {α : ι → M} (hα : Function.Injective α)
    (hφ : ∀ i, ∀ r ∈ ℛ i, φ r ∈ twistedSectionGrading τ (α i)) (p : HomogeneousSpectrum ℛ)
    (F : C ⥤ D) [F.Additive] [F.Braided] [F.CommShift ℤ] [F.IsTriangulated]
    (φL : Localization p.homogeneousPrimeCompl →+* TwistedSectionRing (τ ⋙ F))
    (hφL : ∀ i, ∀ z ∈ Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl i,
      φL z ∈ twistedSectionGrading (τ ⋙ F) (α i))
    (hfac : ∀ r : R, φL (algebraMap R (Localization p.homogeneousPrimeCompl) r) =
      TwistedSectionRing.map τ F (φ r))
    (hmem : HomogeneousSpectrum.maximalPointAtPrime p ∈
      Set.range (BalmerSpectrum.comparisonMapOfHom (τ ⋙ F)
        (fun m ↦ exists_tensor_inv_map F (hτ m))
        (Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl) φL hα hφL)) :
    p ∈ Set.range (BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ) := by
  let hτF := fun m ↦ exists_tensor_inv_map F (hτ m)
  refine HomogeneousSpectrum.mem_range_of_maximalPointAtPrime_mem_range p (BalmerSpectrum.comap F)
    (BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ)
    (BalmerSpectrum.comparisonMapOfHom (τ ⋙ F) hτF
      (Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl) φL hα hφL)
    (fun Q ↦ HomogeneousSpectrum.ext_toIdeal <| by
      ext r
      change φL (algebraMap R (Localization p.homogeneousPrimeCompl) r) ∈
          (BalmerSpectrum.comparisonMap (τ ⋙ F) hτF Q).asHomogeneousIdeal ↔
        φ r ∈ (BalmerSpectrum.comparisonMap τ hτ (BalmerSpectrum.comap F Q)).asHomogeneousIdeal
      rw [hfac r]
      have hsq := DFunLike.congr_fun
        (BalmerSpectrum.comap_twistedSectionRingMap_comp_comparisonMap τ hτ F) Q
      exact SetLike.ext_iff.mp (congrArg HomogeneousSpectrum.asHomogeneousIdeal hsq) (φ r))
    hmem

end CategoricalLocalizationReduction

/-! ### 3. Graded-Local Maximal Ideal Hit Criterion -/

section TensorFinAndLocalHit

/-- Finite iterated monoidal tensor product `X 0 ⊗ X 1 ⊗ ⋯ ⊗ X (n - 1) ⊗ 𝟙_ C`. -/
noncomputable def tensorFin {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    ∀ {n : ℕ}, (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | _ + 1, X => X 0 ⊗ tensorFin (fun i ↦ X i.succ)

@[simp] lemma tensorFin_zero {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : Fin 0 → C) :
    tensorFin X = 𝟙_ C := rfl

@[simp] lemma tensorFin_succ {C : Type u} [Category.{v} C] [MonoidalCategory C] {n : ℕ}
    (X : Fin (n + 1) → C) : tensorFin X = X 0 ⊗ tensorFin (fun i ↦ X i.succ) := rfl

lemma tensorFin_congr {C : Type u} [Category.{v} C] [MonoidalCategory C] {m n : ℕ}
    (h : m = n) (X : Fin m → C) (Y : Fin n → C) (hXY : ∀ i, X i = Y (i.cast h)) :
    tensorFin X = tensorFin Y := by subst h; congr 1; funext i; exact hXY i

/-- Canonical associativity isomorphism `tensorFin X ⊗ tensorFin Y ≅ tensorFin (Fin.append X Y)`. -/
noncomputable def tensorFinAppendIso {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    ∀ {m n : ℕ} (X : Fin m → C) (Y : Fin n → C),
      tensorFin X ⊗ tensorFin Y ≅ tensorFin (Fin.append X Y)
  | 0, n, X, Y =>
    λ_ (tensorFin Y) ≪≫ eqToIso (tensorFin_congr (zero_add n).symm Y (Fin.append X Y) fun i ↦ by
      rw [show i.cast (zero_add n).symm = Fin.natAdd 0 i from Fin.ext (by simp), Fin.append_right])
  | m + 1, n, X, Y =>
    α_ (X 0) (tensorFin (fun i ↦ X i.succ)) (tensorFin Y) ≪≫
      whiskerLeftIso (X 0) (tensorFinAppendIso (fun i ↦ X i.succ) Y) ≪≫
      eqToIso (by
        change tensorFin (Fin.cons (X 0) (Fin.append (fun i ↦ X i.succ) Y)) = _
        refine tensorFin_congr (Nat.succ_add m n).symm _ (Fin.append X Y) fun i ↦
          Fin.cases ?_ (Fin.addCases ?_ ?_) i
        · rw [Fin.cons_zero,
            show (0 : Fin (m + n + 1)).cast (Nat.succ_add m n).symm = Fin.castAdd n 0 from
              Fin.ext rfl,
            Fin.append_left]
        · intro a
          rw [Fin.cons_succ, Fin.append_left,
            show (Fin.castAdd n a).succ.cast (Nat.succ_add m n).symm = Fin.castAdd n a.succ from
              Fin.ext rfl,
            Fin.append_left]
        · intro b
          rw [Fin.cons_succ, Fin.append_right,
            show (Fin.natAdd m b).succ.cast (Nat.succ_add m n).symm = Fin.natAdd (m + 1) b from
              Fin.ext (by dsimp; omega),
            Fin.append_right])

private lemma not_mem_tensorFin_of_forall_not_mem {C : Type u} [Category.{v} C] [HasZeroObject C]
    [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] (P : BalmerSpectrum C) :
    ∀ {n : ℕ} (X : Fin n → C), (∀ i, ¬ P.carrier (X i)) → ¬ P.carrier (tensorFin X)
  | 0, _, _ => fun h1 ↦ ObjectProperty.IsPrimeThickIdeal.not_mem_unit P.carrier h1
  | _ + 1, X, hX => fun hmem ↦
    (P.isPrimeThickIdeal.mem_or_mem_of_tensor hmem).elim (hX 0)
      (not_mem_tensorFin_of_forall_not_mem P (fun i ↦ X i.succ) (fun i ↦ hX i.succ))

/-- Graded-local maximal ideal hit criterion: over a graded-local ring `(R, ℛ)` with unique maximal
homogeneous ideal `mPt`, `mPt` lies in the image of `BalmerSpectrum.comparisonMapOfHom` if and only
if every nonempty finite tensor product of mapping cones of homogeneous elements in `mPt` is
nonzero. -/
theorem BalmerSpectrum.exists_comparisonMapOfHom_eq_maximal_iff
    {M : Type w} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
    {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    [MonoidalCategory C] [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
    [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorTriangulated C] [IsBifunctorialTensorShift C]
    (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    {ι σ R : Type*} [CommRing R] [DecidableEq ι] [AddMonoid ι]
    [SetLike σ R] [AddSubmonoidClass σ R] (ℛ : ι → σ) [GradedRing ℛ]
    [PaperLib.GradedRing.IsLocal ℛ]
    (φ : R →+* TwistedSectionRing τ) {α : ι → M} (hα : Function.Injective α)
    (hφ : ∀ i, ∀ r ∈ ℛ i, φ r ∈ twistedSectionGrading τ (α i))
    (mPt : HomogeneousSpectrum ℛ)
    (hm : mPt.asHomogeneousIdeal = PaperLib.GradedRing.maximalHomogeneousIdeal ℛ) :
    (∃ P : BalmerSpectrum C, BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ P = mPt) ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (d : Fin n → ι) (r : Fin n → R),
        (∀ i, r i ∈ ℛ (d i) ∧ r i ∈ mPt.asHomogeneousIdeal) →
        ¬ IsZero (tensorFin (fun i ↦ coneObj ((φ (r i)) (α (d i))))) := by
  have hcomp_eq : ∀ (P : BalmerSpectrum C) (i : ι) (r : R), r ∈ ℛ i →
      (r ∈ (BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ P).asHomogeneousIdeal ↔
        ¬ P.carrier (coneObj ((φ r) (α i)))) := fun P i r hr ↦ by
    obtain ⟨f, hf⟩ := (mem_twistedSectionGrading_iff τ (α i) (φ r)).mp (hφ i r hr)
    have hfeq : (φ r) (α i) = f := by rw [← hf, DirectSum.of_eq_same]
    change φ r ∈ (BalmerSpectrum.comparisonMap τ hτ P).asHomogeneousIdeal ↔ _
    rw [hfeq, ← hf, BalmerSpectrum.of_mem_comparisonMap_iff]
  constructor
  · rintro ⟨P, rfl⟩ n _ d r hr hz
    exact not_mem_tensorFin_of_forall_not_mem P _ (fun i ↦ (hcomp_eq P _ _ (hr i).1).mp (hr i).2)
      (P.carrier.prop_of_isZero hz)
  · intro hne
    let S : ObjectProperty C := fun X ↦ ∃ (n : ℕ), 1 ≤ n ∧ ∃ (d : Fin n → ι) (r : Fin n → R),
      (∀ i, r i ∈ ℛ (d i) ∧ r i ∈ mPt.asHomogeneousIdeal) ∧
      Nonempty (X ≅ tensorFin (fun i ↦ coneObj ((φ (r i)) (α (d i)))))
    have hS_ne : ∃ W : C, S W :=
      ⟨tensorFin (fun _ : Fin 1 ↦ coneObj ((φ (0 : R)) (α (0 : ι)))), 1, le_rfl, fun _ ↦ 0,
        fun _ ↦ 0, fun _ ↦ ⟨ZeroMemClass.zero_mem _, mPt.asHomogeneousIdeal.toIdeal.zero_mem⟩,
        ⟨Iso.refl _⟩⟩
    have hS_mul : ∀ X Y : C, S X → S Y → S (X ⊗ Y) := by
      rintro X Y ⟨n₁, hn₁, d₁, r₁, hr₁, ⟨e₁⟩⟩ ⟨n₂, _, d₂, r₂, hr₂, ⟨e₂⟩⟩
      let c : (ι × R) → C := fun p ↦ coneObj ((φ p.2) (α p.1))
      have happ : Fin.append (fun a ↦ c (d₁ a, r₁ a)) (fun b ↦ c (d₂ b, r₂ b)) =
          fun i ↦ c (Fin.append d₁ d₂ i, Fin.append r₁ r₂ i) := funext <|
        Fin.addCases (fun a ↦ by simp [Fin.append_left]) (fun b ↦ by simp [Fin.append_right])
      exact ⟨n₁ + n₂, Nat.le_add_right_of_le hn₁, Fin.append d₁ d₂, Fin.append r₁ r₂,
        fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using hr₁ a)
          (fun b ↦ by simpa [Fin.append_right] using hr₂ b) i,
        ⟨tensorIso e₁ e₂ ≪≫ tensorFinAppendIso _ _ ≪≫ eqToIso (congrArg tensorFin happ)⟩⟩
    obtain ⟨P, _, hP_disj⟩ := BalmerSpectrum.exists_le_disjoint_of_tensorClosed (IsZero (C := C)) S
      hS_ne hS_mul (fun _ ⟨n, hn, d, r, hr, ⟨e⟩⟩ hX ↦ hne n hn d r hr (hX.of_iso e.symm))
    refine ⟨P, HomogeneousSpectrum.ext (le_antisymm ?_ ?_)⟩
    · rw [hm]
      exact PaperLib.GradedRing.le_maximalHomogeneousIdeal
        ((HomogeneousIdeal.eq_top_iff _).not.mpr
          (BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ P).isPrime.ne_top)
    · intro x hx
      classical
      rw [← DirectSum.sum_support_decompose ℛ x]
      refine (BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ P).asHomogeneousIdeal.toIdeal.sum_mem
        fun i _ ↦ ?_
      rw [HomogeneousIdeal.mem_iff, hcomp_eq P i _ (SetLike.coe_mem _)]
      exact hP_disj _ ⟨1, le_rfl, fun _ ↦ i, fun _ ↦ (DirectSum.decompose ℛ x i : R),
        fun _ ↦ ⟨SetLike.coe_mem _, mPt.asHomogeneousIdeal.isHomogeneous i hx⟩, ⟨(ρ_ _).symm⟩⟩

end TensorFinAndLocalHit
end CategoryTheory

/-! ### 4. Graded Nakayama, Coherent Mapping-Cone Nonvanishing, and Local-Coherence Surjectivity -/

namespace GradedRing
section GradedNakayamaAndExactCone

variable {ι ι' σ τ R M : Type*} [CommRing R] [AddCommMonoid ι] [DecidableEq ι]
  [AddCommMonoid ι'] [IsCancelAdd ι'] [DecidableEq ι']
  [SetLike σ R] [AddSubmonoidClass σ R] (ℛ : ι → σ) [GradedRing ℛ]
  [PaperLib.GradedRing.IsLocal ℛ]
  [AddCommGroup M] [Module R M] [SetLike τ M] [AddSubmonoidClass τ M]
  (ℳ : ι' → τ) [DirectSum.Decomposition ℳ]

/-- Graded Nakayama lemma for graded-local rings: if `(R, ℛ)` is graded-local, `M` is a finitely
generated nontrivial compatibly graded `R`-module, and `I ≤ maximalHomogeneousIdeal ℛ`, then
`I • ⊤ ≠ ⊤`. -/
theorem smul_top_ne_top_of_le_maximalHomogeneousIdeal
    {α : ι →+ ι'} (hα : Function.Injective α)
    (hsmul : ∀ (d : ι) (i : ι'), ∀ r ∈ ℛ d, ∀ m ∈ ℳ i, r • m ∈ ℳ (i + α d))
    [Module.Finite R M] [Nontrivial M]
    {I : HomogeneousIdeal ℛ} (hI : I ≤ PaperLib.GradedRing.maximalHomogeneousIdeal ℛ) :
    I.toIdeal • (⊤ : Submodule R M) ≠ ⊤ := by
  classical
  intro htop
  obtain ⟨r, hr1, hrM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I.toIdeal (⊤ : Submodule R M) Module.Finite.fg_top (le_of_eq htop.symm)
  let u : R := GradedRing.proj ℛ 0 r
  have hu_unit : IsUnit u := by
    by_contra hnu
    have huM : u ∈ PaperLib.GradedRing.maximalHomogeneousIdeal ℛ :=
      (PaperLib.GradedRing.mem_maximalHomogeneousIdeal_iff_not_isUnit_of_mem
        (SetLike.coe_mem (DirectSum.decompose ℛ r 0))).mpr hnu
    have hsub : u - 1 ∈ PaperLib.GradedRing.maximalHomogeneousIdeal ℛ := by
      have h1 : GradedRing.proj ℛ 0 (r - 1) ∈ PaperLib.GradedRing.maximalHomogeneousIdeal ℛ :=
        (PaperLib.GradedRing.maximalHomogeneousIdeal ℛ).isHomogeneous 0 (hI hr1)
      have hp1 : GradedRing.proj ℛ 0 (1 : R) = 1 := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℛ (SetLike.one_mem_graded ℛ)]
      rwa [map_sub, hp1] at h1
    exact PaperLib.GradedRing.toIdeal_maximalHomogeneousIdeal_ne_top ℛ
      ((PaperLib.GradedRing.maximalHomogeneousIdeal ℛ).toIdeal.eq_top_iff_one.mpr
        (by simpa [sub_sub_cancel] using
          (PaperLib.GradedRing.maximalHomogeneousIdeal ℛ).toIdeal.sub_mem huM hsub))
  have hne_deg : ∀ {d : ι} (i : ι'), d ≠ 0 → i + α d ≠ i := fun {d} i hd0 h ↦
    hd0 (hα ((add_left_cancel (h.trans (add_zero i).symm)).trans (map_zero α).symm))
  have hzero_hom : ∀ (i : ι') (m : M), m ∈ ℳ i → m = 0 := fun i m hm ↦ by
    have hdeg : (DirectSum.decompose ℳ (r • m) i : M) = u • m := by
      have hsum : (DirectSum.decompose ℳ (r • m) i : M) =
          ∑ d ∈ (DirectSum.decompose ℛ r).support,
            (DirectSum.decompose ℳ ((DirectSum.decompose ℛ r d : R) • m) i : M) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose ℛ r, Finset.sum_smul]
        change (DirectSum.decomposeAddEquiv ℳ _ i : M) = _
        rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
      rw [hsum]
      by_cases h0 : (0 : ι) ∈ (DirectSum.decompose ℛ r).support
      · exact (Finset.sum_eq_single 0 (fun d _ hd0 ↦ DirectSum.decompose_of_mem_ne ℳ
            (hsmul d i _ (SetLike.coe_mem _) m hm) (hne_deg i hd0)) (fun h ↦ absurd h0 h)).trans <|
          DirectSum.decompose_of_mem_same ℳ
            (by simpa [u, map_zero, add_zero] using hsmul 0 i _ (SetLike.coe_mem _) m hm)
      · have hu0 : u = 0 := by
          change (DirectSum.decompose ℛ r 0 : R) = 0
          rw [DFinsupp.notMem_support_iff.mp h0, ZeroMemClass.coe_zero]
        rw [hu0, zero_smul]
        exact Finset.sum_eq_zero fun d hd ↦ DirectSum.decompose_of_mem_ne ℳ
          (hsmul d i _ (SetLike.coe_mem _) m hm) (hne_deg i fun h ↦ h0 (h ▸ hd))
    have hum0 : u • m = 0 := by
      rw [← hdeg, hrM m Submodule.mem_top, DirectSum.decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero]
    obtain ⟨v, hv⟩ := hu_unit
    calc m = ((v⁻¹ : Rˣ) * u) • m := by rw [← hv]; simp
      _ = (v⁻¹ : Rˣ) • (u • m) := mul_smul _ _ _
      _ = 0 := by rw [hum0, smul_zero]
  obtain ⟨x, hx⟩ := exists_ne (0 : M); apply hx
  rw [← DirectSum.sum_support_decompose ℳ x]
  exact Finset.sum_eq_zero fun i _ ↦ hzero_hom i _ (SetLike.coe_mem _)

/-- Coherent mapping-cone nonvanishing over a graded-local ring: if `N` sits in an exact 5-term
sequence `M --(f • ·)--> M --u--> N --v--> M --(f • ·)--> M` where `M` is coherent, nontrivial,
and compatibly graded, and `f ∈ maximalHomogeneousIdeal ℛ`, then `N` is both coherent and
nontrivial. -/
theorem coherent_and_nontrivial_of_exact_cone
    {α : ι →+ ι'} (hα : Function.Injective α)
    (hsmul : ∀ (d : ι) (i : ι'), ∀ r ∈ ℛ d, ∀ m ∈ ℳ i, r • m ∈ ℳ (i + α d))
    [Module.IsCoherent R M] [Nontrivial M]
    {f : R} (hf_max : f ∈ PaperLib.GradedRing.maximalHomogeneousIdeal ℛ)
    {N : Type*} [AddCommGroup N] [Module R N] (u : M →ₗ[R] N) (v : N →ₗ[R] M)
    (hex₁ : Function.Exact (LinearMap.lsmul R M f) u) (hex₂ : Function.Exact u v)
    (hex₃ : Function.Exact v (LinearMap.lsmul R M f)) :
    Module.IsCoherent R N ∧ Nontrivial N := by
  let Lf : M →ₗ[R] M := LinearMap.lsmul R M f
  let uBar : M ⧸ LinearMap.range Lf →ₗ[R] N :=
    Submodule.liftQ (LinearMap.range Lf) u (le_of_eq (LinearMap.exact_iff.mp hex₁).symm)
  have huBar_inj : Function.Injective uBar := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, LinearMap.exact_iff.mp hex₁,
      Submodule.mkQ_map_self]
  let vBar : N →ₗ[R] LinearMap.ker Lf :=
    v.codRestrict (LinearMap.ker Lf) fun y ↦ (LinearMap.exact_iff.mp hex₃).symm ▸ ⟨y, rfl⟩
  have hvBar_surj : Function.Surjective vBar := fun ⟨m, hm⟩ ↦ by
    obtain ⟨y, hy⟩ := (hex₃ m).mp hm; exact ⟨y, Subtype.ext hy⟩
  have hexBar : Function.Exact uBar vBar := fun y ↦
    ⟨fun hy ↦ by
      obtain ⟨m, rfl⟩ := (hex₂ y).mp (congrArg Subtype.val hy)
      exact ⟨Submodule.Quotient.mk m, rfl⟩,
     fun ⟨q, hq⟩ ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact Subtype.ext ((hex₂ y).mpr ⟨m, hq⟩)⟩
  have _ : Module.IsCoherent R (M ⧸ LinearMap.range Lf) := Module.IsCoherent.coker Lf
  have _ : Module.IsCoherent R (LinearMap.ker Lf) := Module.IsCoherent.ker Lf
  have hne_top : LinearMap.range Lf ≠ ⊤ := fun htop ↦
    smul_top_ne_top_of_le_maximalHomogeneousIdeal ℛ ℳ hα hsmul le_rfl <| top_unique fun m _ ↦ by
      obtain ⟨y, rfl⟩ : m ∈ LinearMap.range Lf := htop.symm ▸ Submodule.mem_top
      exact Submodule.smul_mem_smul hf_max Submodule.mem_top
  obtain ⟨m, hm⟩ : ∃ m : M, m ∉ LinearMap.range Lf := by
    by_contra! hall; exact hne_top (top_unique fun x _ ↦ hall x)
  exact ⟨Module.IsCoherent.of_exact_middle uBar vBar huBar_inj hvBar_surj hexBar,
    nontrivial_of_ne (uBar (Submodule.Quotient.mk m)) 0 fun h0 ↦
      hm ((Submodule.Quotient.mk_eq_zero _).mp (huBar_inj (h0.trans (map_zero uBar).symm)))⟩

end GradedNakayamaAndExactCone
end GradedRing

namespace CategoryTheory
open Category Limits MonoidalCategory BraidedCategory Pretriangulated Triangulated ZeroObject
universe v v₂ u u₂ w

section ShiftHomModuleSection

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]

/-- Degree-`i` piece `𝟙_ C ⟶ a⟦i⟧` of the `ℤ`-graded cohomology module of `a : C`. -/
abbrev ShiftHomPiece (a : C) (i : ℤ) : Type v := 𝟙_ C ⟶ a⟦i⟧

/-- The `ℤ`-graded cohomology module `⨁ i : ℤ, (𝟙_ C ⟶ a⟦i⟧)` of `a : C`. -/
abbrev ShiftHomModule [Preadditive C] (a : C) : Type v := ⨁ i : ℤ, ShiftHomPiece C a i

/-- Internal `ℤ`-grading on `ShiftHomModule C a` via `DirectSum.summand ℤ`. -/
def shiftHomGrading [Preadditive C] (a : C) (i : ℤ) : Submodule ℤ (ShiftHomModule C a) :=
  DirectSum.summand ℤ (ShiftHomPiece C a) i

/-- Internal direct-sum decomposition of `ShiftHomModule C a`. -/
noncomputable instance instDecompositionShiftHomGrading [Preadditive C] (a : C) :
    DirectSum.Decomposition (shiftHomGrading C a) := DirectSum.instDecompositionSummand

variable {C}

omit [MonoidalCategory C] in
private lemma shiftAdd'_inv_eqToHom {a b c c' : ℤ} (h : a + b = c) (hcc' : c = c') (X : C) :
    (shiftFunctorAdd' C a b c h).inv.app X ≫ eqToHom (by rw [hcc']) =
      (shiftFunctorAdd' C a b c' (h.trans hcc')).inv.app X := by subst hcc'; simp

section ShiftHomLeftAction
variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Left action of `f : EndGradedPiece C d` on `x : ShiftHomPiece C a i` by precomposition. -/
noncomputable def shiftHomActPiece (a : C) {d i : ℤ} (f : EndGradedPiece C d)
    (x : ShiftHomPiece C a i) : ShiftHomPiece C a (d + i) :=
  f ≫ x⟦d⟧' ≫ (shiftFunctorAdd' C i d (d + i) (add_comm i d)).inv.app a

/-- Degree-`d` left multiplication endomorphism of `ShiftHomModule C a` induced by
`f : EndGradedPiece C d`. -/
noncomputable def shiftHomActLinear (a : C) {d : ℤ} (f : EndGradedPiece C d) :
    Module.End ℤ (ShiftHomModule C a) :=
  AddMonoidHom.toIntLinearMap <| DirectSum.toAddMonoid fun i ↦
    { toFun := fun x ↦ DirectSum.of (ShiftHomPiece C a) (d + i) (shiftHomActPiece a f x)
      map_zero' := by simp [shiftHomActPiece]
      map_add' := fun _ _ ↦ by
        simp only [shiftHomActPiece, Functor.map_add, Preadditive.comp_add,
          Preadditive.add_comp, map_add] }

@[simp] lemma shiftHomActLinear_of (a : C) {d i : ℤ} (f : EndGradedPiece C d)
    (x : ShiftHomPiece C a i) :
    shiftHomActLinear a f (DirectSum.of (ShiftHomPiece C a) i x) =
      DirectSum.of (ShiftHomPiece C a) (d + i) (shiftHomActPiece a f x) := by
  simp [shiftHomActLinear]

/-- Canonical left action `EndGradedRing C →+* Module.End ℤ (ShiftHomModule C a)`. -/
noncomputable def shiftHomEndAction (a : C) :
    EndGradedRing C →+* Module.End ℤ (ShiftHomModule C a) :=
  DirectSum.toSemiring
    (fun d ↦
      { toFun := fun f ↦ shiftHomActLinear a f
        map_zero' := LinearMap.ext fun m ↦ by
          induction m using DirectSum.induction_on with
          | zero => simp
          | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
          | of i x => simp [shiftHomActPiece]
        map_add' := fun f g ↦ LinearMap.ext fun m ↦ by
          induction m using DirectSum.induction_on with
          | zero => simp
          | add x y h₁ h₂ =>
            simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢
            rw [h₁, h₂]
          | of i x =>
            simp [shiftHomActPiece, Preadditive.add_comp] })
    (LinearMap.ext fun m ↦ by
      induction m using DirectSum.induction_on with
      | zero => simp
      | add x y h₁ h₂ =>
        simp only [map_add, one_apply_eq_self] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | of i x =>
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, shiftHomActLinear_of, one_apply_eq_self]
        refine DirectSum.of_eq_of_gradedMonoid_eq
          (gradedMonoid_hom_ext (𝟙_ C) (fun k : ℤ ↦ a⟦k⟧) (zero_add i) ?_)
        simp only [shiftHomActPiece, endGradedPiece_one, Category.assoc,
          shiftAdd'_inv_eqToHom (add_comm i 0) (zero_add i), shiftFunctorAdd'_add_zero_inv_app,
          ← NatTrans.naturality_assoc (shiftFunctorZero C ℤ).inv x, Iso.inv_hom_id_app,
          Category.comp_id]; rfl)
    (fun {d₁ d₂} f g ↦ LinearMap.ext fun m ↦ by
      induction m using DirectSum.induction_on with
      | zero => simp
      | add x y h₁ h₂ =>
        simp only [map_add, mul_apply_eq_comp] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | of i x =>
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, shiftHomActLinear_of, mul_apply_eq_comp]
        refine DirectSum.of_eq_of_gradedMonoid_eq
          (gradedMonoid_hom_ext (𝟙_ C) (fun k : ℤ ↦ a⟦k⟧) (add_assoc d₁ d₂ i) ?_)
        simp only [shiftHomActPiece, endGradedPiece_mul, Functor.map_comp, Category.assoc,
          shiftAdd'_inv_eqToHom (add_comm i _) (add_assoc d₁ d₂ i)]
        have hnat := (shiftFunctorAdd' C d₂ d₁ (d₁ + d₂) (add_comm d₂ d₁)).inv.naturality x
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        rw [← Category.assoc _ (x⟦d₁ + d₂⟧'), ← hnat, Category.assoc]; congr 3
        exact (shiftFunctorAdd'_assoc_inv_app (C := C) i d₂ d₁ (d₂ + i) (d₁ + d₂) (d₁ + (d₂ + i))
          (add_comm i d₂) (add_comm d₂ d₁) (by ring) a).symm)

/-- Left `EndGradedRing C`-module structure on `ShiftHomModule C a`. -/
noncomputable instance instModuleEndGradedRingShiftHomModule (a : C) :
    Module (EndGradedRing C) (ShiftHomModule C a) :=
  Module.compHom (ShiftHomModule C a) (shiftHomEndAction a)

/-- Left `R`-module structure on `ShiftHomModule C a` along `φ : R →+* EndGradedRing C`. -/
@[instance_reducible]
noncomputable def shiftHomModuleOfHom {R : Type*} [Ring R] (φ : R →+* EndGradedRing C) (a : C) :
    Module R (ShiftHomModule C a) :=
  Module.compHom (ShiftHomModule C a) ((shiftHomEndAction a).comp φ)

@[simp] lemma shiftHomEndAction_of_of (a : C) (d i : ℤ) (f : EndGradedPiece C d)
    (x : ShiftHomPiece C a i) :
    shiftHomEndAction a (DirectSum.of (EndGradedPiece C) d f)
        (DirectSum.of (ShiftHomPiece C a) i x) =
      DirectSum.of (ShiftHomPiece C a) (d + i) (shiftHomActPiece a f x) := by
  simp [shiftHomEndAction]

/-- An additive homomorphism `g : ShiftHomModule C X →+ ShiftHomModule C Y` commutes with the left
`EndGradedRing C`-action once it does so on homogeneous generators. -/
lemma shiftHom_map_smul_end {X Y : C} (g : ShiftHomModule C X →+ ShiftHomModule C Y)
    (hstep : ∀ (d i : ℤ) (f : EndGradedPiece C d) (x : ShiftHomPiece C X i),
      g (DirectSum.of (ShiftHomPiece C X) (d + i) (shiftHomActPiece X f x)) =
        shiftHomEndAction Y (DirectSum.of (EndGradedPiece C) d f)
          (g (DirectSum.of (ShiftHomPiece C X) i x)))
    (z : EndGradedRing C) (m : ShiftHomModule C X) :
    g (shiftHomEndAction X z m) = shiftHomEndAction Y z (g m) := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | add _ _ hm₁ hm₂ => simp [hm₁, hm₂]
  | of i x =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]
    | of d f => rw [shiftHomEndAction_of_of]; exact hstep d i f x

/-- Covariant `EndGradedRing C`-linear map on `ShiftHomModule` induced by `u : X ⟶ Y`. -/
noncomputable def shiftHomMapEnd {X Y : C} (u : X ⟶ Y) :
    ShiftHomModule C X →ₗ[EndGradedRing C] ShiftHomModule C Y :=
  let g : ShiftHomModule C X →+ ShiftHomModule C Y := DirectSum.toAddMonoid fun i ↦
    { toFun := fun x ↦ DirectSum.of (ShiftHomPiece C Y) i (x ≫ u⟦i⟧')
      map_zero' := by rw [Limits.zero_comp, map_zero]
      map_add' := fun _ _ ↦ by rw [Preadditive.add_comp, map_add] }
  { toFun := g, map_add' := g.map_add
    map_smul' := fun z m ↦ shiftHom_map_smul_end g (fun d i f x ↦ by
      simp only [g, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        shiftHomEndAction_of_of]
      congr 1; simp only [shiftHomActPiece, Functor.map_comp, Category.assoc]
      have hnat := (shiftFunctorAdd' C i d (d + i) (add_comm i d)).inv.naturality u
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat; rw [hnat]) z m }

/-- Degree-`+1` `EndGradedRing C`-linear boundary map induced by `w : X ⟶ Y⟦(1 : ℤ)⟧`. -/
noncomputable def shiftHomBoundaryEnd {X Y : C} (w : X ⟶ Y⟦(1 : ℤ)⟧) :
    ShiftHomModule C X →ₗ[EndGradedRing C] ShiftHomModule C Y :=
  let g : ShiftHomModule C X →+ ShiftHomModule C Y := DirectSum.toAddMonoid fun i ↦
    { toFun := fun x ↦ DirectSum.of (ShiftHomPiece C Y) (i + 1)
        (x ≫ w⟦i⟧' ≫ (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).inv.app Y)
      map_zero' := by rw [Limits.zero_comp, map_zero]
      map_add' := fun _ _ ↦ by rw [Preadditive.add_comp, map_add] }
  { toFun := g, map_add' := g.map_add
    map_smul' := fun z m ↦ shiftHom_map_smul_end g (fun d i f x ↦ by
      simp only [g, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        shiftHomEndAction_of_of]
      refine DirectSum.of_eq_of_gradedMonoid_eq
        (gradedMonoid_hom_ext (𝟙_ C) (fun k : ℤ ↦ Y⟦k⟧) (add_assoc d i 1) ?_)
      simp only [shiftHomActPiece, Functor.map_comp, Category.assoc,
        shiftAdd'_inv_eqToHom (add_comm 1 _) (add_assoc d i 1)]
      have hnat := (shiftFunctorAdd' C i d (d + i) (add_comm i d)).inv.naturality w
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      rw [← Category.assoc _ (w⟦d + i⟧'), ← hnat, Category.assoc]; congr 3
      exact (shiftFunctorAdd'_assoc_inv_app (C := C) 1 i d (i + 1) (d + i) (d + (i + 1))
        (add_comm 1 i) (add_comm i d) (by ring) Y).symm) z m }

/-- Restrict an `EndGradedRing C`-linear map on `ShiftHomModule` to an `R`-linear map along `φ`. -/
noncomputable def shiftHomRestrictLinear {R : Type*} [Ring R] (φ : R →+* EndGradedRing C)
    {X Y : C} (f : ShiftHomModule C X →ₗ[EndGradedRing C] ShiftHomModule C Y) :
    @LinearMap R R _ _ (RingHom.id R) (ShiftHomModule C X) (ShiftHomModule C Y) _ _
      (shiftHomModuleOfHom φ X) (shiftHomModuleOfHom φ Y) :=
  let _ := shiftHomModuleOfHom φ X
  let _ := shiftHomModuleOfHom φ Y
  { toFun := f, map_add' := f.map_add, map_smul' := fun r m ↦ f.map_smul (φ r) m }

lemma shiftHomMapEnd_apply_deg {X Y : C} (u : X ⟶ Y) (m : ShiftHomModule C X) (i : ℤ) :
    (shiftHomMapEnd u m) i = m i ≫ u⟦i⟧' := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | add _ _ hm₁ hm₂ => simp [Preadditive.add_comp, hm₁, hm₂]
  | of j x =>
    have h1 : shiftHomMapEnd u (DirectSum.of (ShiftHomPiece C X) j x) =
        DirectSum.of (ShiftHomPiece C Y) j (x ≫ u⟦j⟧') := by simp [shiftHomMapEnd]
    rw [h1]
    by_cases hji : j = i
    · subst hji; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)]

lemma shiftHomBoundaryEnd_apply_deg {X Y : C} (w : X ⟶ Y⟦(1 : ℤ)⟧) (m : ShiftHomModule C X)
    (i : ℤ) :
    (shiftHomBoundaryEnd w m) (i + 1) =
      m i ≫ w⟦i⟧' ≫ (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).inv.app Y := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | add _ _ hm₁ hm₂ => simp [Preadditive.add_comp, hm₁, hm₂]
  | of j x =>
    have h1 : shiftHomBoundaryEnd w (DirectSum.of (ShiftHomPiece C X) j x) =
        DirectSum.of (ShiftHomPiece C Y) (j + 1)
          (x ≫ w⟦j⟧' ≫ (shiftFunctorAdd' C 1 j (j + 1) (add_comm 1 j)).inv.app Y) := by
      simp [shiftHomBoundaryEnd]
    rw [h1]
    by_cases hji : j = i
    · subst hji; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji),
        DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hji (add_right_cancel h).symm)]

lemma shiftHomModule_subsingleton_of_isZero {a : C} (ha : IsZero a) :
    Subsingleton (ShiftHomModule C a) :=
  ⟨fun x y ↦ DFinsupp.ext fun i ↦ ((shiftFunctor C i).map_isZero ha).eq_of_tgt (x i) (y i)⟩

private lemma exists_preimage_shiftHomMapEnd {X Y : C} (u : X ⟶ Y) (y : ShiftHomModule C Y)
    (hdeg : ∀ i : ℤ, ∃ x : ShiftHomPiece C X i, y i = x ≫ u⟦i⟧') :
    ∃ x : ShiftHomModule C X, shiftHomMapEnd u x = y := by
  classical
  refine ⟨∑ i ∈ y.support, DirectSum.of (ShiftHomPiece C X) i (hdeg i).choose, ?_⟩
  ext i; rw [shiftHomMapEnd_apply_deg, DFinsupp.finsetSum_apply]
  by_cases hi : i ∈ y.support
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji))
      (fun h ↦ absurd hi h), DirectSum.of_eq_same, ← (hdeg i).choose_spec]
  · rw [DFinsupp.notMem_support_iff.mp hi, Finset.sum_eq_zero fun j hj ↦
      DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hi (by subst h; exact hj)), Limits.zero_comp]

section ExactTriangle
variable [HasZeroObject C] [Pretriangulated C]

/-- Exactness of `ShiftHomModule C` at the middle term of any distinguished triangle `T`. -/
theorem exact_shiftHomMapEnd_shiftHomMapEnd (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (shiftHomMapEnd T.mor₁) (shiftHomMapEnd T.mor₂) := fun y ↦ by
  refine ⟨fun hy ↦ exists_preimage_shiftHomMapEnd T.mor₁ y fun i ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hyi : y i ≫ T.mor₂⟦i⟧' = 0 := by
      have h := congrArg (fun z : ShiftHomModule C T.obj₃ ↦ z i) hy
      rwa [shiftHomMapEnd_apply_deg] at h
    have h0 : y i ≫ ((CategoryTheory.shiftFunctor (Triangle C) i).obj T).mor₂ = 0 := by
      change y i ≫ (i.negOnePow • T.mor₂⟦i⟧') = 0
      rw [Units.smul_def, Preadditive.comp_zsmul, hyi, smul_zero]
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT i) (y i) h0
    let x' : ShiftHomPiece C T.obj₁ i := x
    have hx' : y i = x' ≫ (i.negOnePow • T.mor₁⟦i⟧') := hx
    refine ⟨i.negOnePow • x', ?_⟩
    rw [hx', Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  · subst hx; ext i
    rw [shiftHomMapEnd_apply_deg, shiftHomMapEnd_apply_deg, Category.assoc, ← Functor.map_comp,
      comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero, Limits.comp_zero]; rfl

/-- Exactness of `ShiftHomModule C` at the third term `T.obj₃` of any distinguished triangle `T`. -/
theorem exact_shiftHomMapEnd_shiftHomBoundaryEnd (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (shiftHomMapEnd T.mor₂) (shiftHomBoundaryEnd T.mor₃) := fun z ↦ by
  refine ⟨fun hz ↦ exists_preimage_shiftHomMapEnd T.mor₂ z fun i ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hzi : z i ≫ T.mor₃⟦i⟧' = 0 := by
      have h1 := congrArg (fun m : ShiftHomModule C T.obj₁ ↦ m (i + 1)) hz
      rw [shiftHomBoundaryEnd_apply_deg] at h1
      exact (cancel_mono ((shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).inv.app T.obj₁)).mp
        (by simpa [Category.assoc] using h1)
    have h0 : z i ≫ ((CategoryTheory.shiftFunctor (Triangle C) i).obj T).mor₃ = 0 := by
      change z i ≫ (i.negOnePow • T.mor₃⟦i⟧' ≫ (shiftFunctorComm C 1 i).hom.app T.obj₁) = 0
      rw [Units.smul_def, Preadditive.comp_zsmul, ← Category.assoc, hzi, Limits.zero_comp,
        smul_zero]
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ (Triangle.shift_distinguished T hT i) (z i) h0
    let y' : ShiftHomPiece C T.obj₂ i := y
    have hy' : z i = y' ≫ (i.negOnePow • T.mor₂⟦i⟧') := hy
    refine ⟨i.negOnePow • y', ?_⟩
    rw [hy', Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  · subst hy; ext k
    rw [show k = (k - 1) + 1 by ring, shiftHomBoundaryEnd_apply_deg, shiftHomMapEnd_apply_deg,
      Category.assoc, ← Category.assoc (T.mor₂⟦k - 1⟧'), ← Functor.map_comp,
      comp_distTriang_mor_zero₂₃ T hT, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]; rfl

/-- Exactness of `ShiftHomModule C` at the boundary-to-first transition of `T`. -/
theorem exact_shiftHomBoundaryEnd_shiftHomMapEnd (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (shiftHomBoundaryEnd T.mor₃) (shiftHomMapEnd T.mor₁) := fun x ↦ by
  constructor
  · intro hx
    have hdeg : ∀ i : ℤ, ∃ z : ShiftHomPiece C T.obj₃ i, x (i + 1) =
        z ≫ T.mor₃⟦i⟧' ≫ (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).inv.app T.obj₁ := by
      intro i
      have hmor1 : (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).hom.app T.obj₁ ≫
          (shiftFunctorComm C 1 i).hom.app T.obj₁ ≫ (T.mor₁⟦i⟧')⟦(1 : ℤ)⟧' =
          T.mor₁⟦i + 1⟧' ≫ (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).hom.app T.obj₂ ≫
            (shiftFunctorComm C 1 i).hom.app T.obj₂ := by
        have h1 := (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).hom.naturality T.mor₁
        have h2 := (shiftFunctorComm C 1 i).hom.naturality T.mor₁
        dsimp only [Functor.comp_obj, Functor.comp_map] at h1 h2
        rw [← h2, ← Category.assoc, ← h1, Category.assoc]
      have hx0 : (x (i + 1) ≫ (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).hom.app T.obj₁ ≫
            (shiftFunctorComm C 1 i).hom.app T.obj₁) ≫
          ((CategoryTheory.shiftFunctor (Triangle C) i).obj T).mor₁⟦(1 : ℤ)⟧' = 0 := by
        change _ ≫ (i.negOnePow • T.mor₁⟦i⟧')⟦(1 : ℤ)⟧' = 0
        have hxi : x (i + 1) ≫ T.mor₁⟦i + 1⟧' = 0 := by
          have h := congrArg (fun m : ShiftHomModule C T.obj₂ ↦ m (i + 1)) hx
          rwa [shiftHomMapEnd_apply_deg] at h
        rw [Units.smul_def, Functor.map_zsmul, Preadditive.comp_zsmul, Category.assoc,
          Category.assoc, hmor1, ← Category.assoc, hxi, Limits.zero_comp, smul_zero]
      obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₁ _ (Triangle.shift_distinguished T hT i) _ hx0
      let z' : ShiftHomPiece C T.obj₃ i := z
      have hz' : x (i + 1) ≫ (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).hom.app T.obj₁ ≫
            (shiftFunctorComm C 1 i).hom.app T.obj₁ =
          z' ≫ (i.negOnePow • T.mor₃⟦i⟧' ≫ (shiftFunctorComm C 1 i).hom.app T.obj₁) := hz
      refine ⟨i.negOnePow • z', ?_⟩
      have hstep : x (i + 1) ≫ (shiftFunctorAdd' C 1 i (i + 1) (add_comm 1 i)).hom.app T.obj₁ =
          (i.negOnePow • z') ≫ T.mor₃⟦i⟧' :=
        (cancel_mono ((shiftFunctorComm C 1 i).hom.app T.obj₁)).mp (by
          rw [Category.assoc, hz', Units.smul_def, Units.smul_def, Preadditive.comp_zsmul,
            Preadditive.zsmul_comp, Preadditive.zsmul_comp, Category.assoc])
      rw [← Category.assoc, ← hstep, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    classical
    refine ⟨∑ k ∈ x.support,
      DirectSum.of (ShiftHomPiece C T.obj₃) (k - 1) (hdeg (k - 1)).choose, ?_⟩
    ext k
    rw [show k = (k - 1) + 1 by ring, shiftHomBoundaryEnd_apply_deg, DFinsupp.finsetSum_apply]
    by_cases hmem : (k - 1) + 1 ∈ x.support
    · rw [Finset.sum_eq_single ((k - 1) + 1)
        (fun j _ hj ↦ DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hj (by omega)))
        (fun h ↦ absurd hmem h), show ((k - 1) + 1) - 1 = k - 1 by omega,
        DirectSum.of_eq_same, ← (hdeg (k - 1)).choose_spec]
    · rw [DFinsupp.notMem_support_iff.mp hmem, Finset.sum_eq_zero fun j hj ↦
        DirectSum.of_eq_of_ne _ _ _ (fun h ↦
          hmem (by rw [show (k - 1) + 1 = j by omega]; exact hj)),
        Limits.zero_comp]
  · rintro ⟨z, rfl⟩; ext k
    rw [show k = (k - 1) + 1 by ring, shiftHomMapEnd_apply_deg, shiftHomBoundaryEnd_apply_deg,
      Category.assoc, Category.assoc]
    have hnat := (shiftFunctorAdd' C 1 (k - 1) ((k - 1) + 1) (add_comm 1 (k - 1))).inv.naturality
      T.mor₁
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [← hnat, ← Category.assoc (T.mor₃⟦k - 1⟧'), ← Functor.map_comp,
      comp_distTriang_mor_zero₃₁ T hT, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]; rfl

/-- Over a graded-local ring `(R, ℛ)` acting on `ShiftHomModule C` via `φ : R →+* EndGradedRing C`,
if `ShiftHomModule C a` is coherent and nontrivial over `R`, `r ∈ ℛ d ∩ maximalHomogeneousIdeal ℛ`,
and `a --ψ--> a⟦β d⟧ --u--> a ⊗ coneObj f --v--> a⟦1⟧` is a distinguished triangle whose first map
agrees with `r • ·` up to a degreewise sign unit, then `ShiftHomModule C (a ⊗ coneObj f)` is
coherent and nontrivial. -/
theorem shiftHomModule_tensor_cone_coherent_and_nontrivial
    {ι σ R : Type*} [CommRing R] [AddCommMonoid ι] [DecidableEq ι]
    [SetLike σ R] [AddSubmonoidClass σ R] (ℛ : ι → σ) [GradedRing ℛ]
    [PaperLib.GradedRing.IsLocal ℛ]
    (φ : R →+* EndGradedRing C) {β : ι →+ ℤ} (hβ : Function.Injective β)
    (hφ : ∀ i, ∀ r ∈ ℛ i, φ r ∈ DirectSum.summand ℤ (EndGradedPiece C) (β i))
    (a : C) {d : ι} {r : R} (hr_deg : r ∈ ℛ d)
    (hr_max : r ∈ PaperLib.GradedRing.maximalHomogeneousIdeal ℛ)
    (hcoh : let _ := shiftHomModuleOfHom φ a; Module.IsCoherent R (ShiftHomModule C a))
    (hnt : Nontrivial (ShiftHomModule C a))
    (ψ : a ⟶ a⟦β d⟧) (u : a⟦β d⟧ ⟶ a ⊗ coneObj ((φ r) (β d)))
    (v : a ⊗ coneObj ((φ r) (β d)) ⟶ a⟦(1 : ℤ)⟧) (hT : Triangle.mk ψ u v ∈ distTriang C)
    (hsign : ∀ i : ℤ, ∃ ε : ℤˣ, ∀ x : ShiftHomPiece C a i,
      x ≫ ψ⟦i⟧' ≫ (shiftFunctorAdd' C (β d) i (β d + i) rfl).inv.app a =
        ε • shiftHomActPiece a ((φ r) (β d)) x) :
    let _ := shiftHomModuleOfHom φ (a ⊗ coneObj ((φ r) (β d)))
    Module.IsCoherent R (ShiftHomModule C (a ⊗ coneObj ((φ r) (β d)))) ∧
      Nontrivial (ShiftHomModule C (a ⊗ coneObj ((φ r) (β d)))) := by
  let _ := shiftHomModuleOfHom φ a
  let _ := shiftHomModuleOfHom φ (a⟦β d⟧)
  let _ := shiftHomModuleOfHom φ (a ⊗ coneObj ((φ r) (β d)))
  obtain ⟨f, hf⟩ := DirectSum.mem_summand.mp (hφ d r hr_deg)
  have hfeq : (φ r) (β d) = f := by rw [← hf, DirectSum.of_eq_same]
  have hsmul_of : ∀ (s : R) (k i : ℤ) (g : EndGradedPiece C k) (x : ShiftHomPiece C a i),
      φ s = DirectSum.of (EndGradedPiece C) k g →
      s • DirectSum.of (ShiftHomPiece C a) i x =
        DirectSum.of (ShiftHomPiece C a) (k + i) (shiftHomActPiece a g x) := fun s k i g x hs ↦ by
    change shiftHomEndAction a (φ s) (DirectSum.of _ i x) = _; rw [hs, shiftHomEndAction_of_of]
  let gShift : ShiftHomModule C (a⟦β d⟧) →+ ShiftHomModule C a := DirectSum.toAddMonoid fun i ↦
    { toFun := fun x ↦ DirectSum.of (ShiftHomPiece C a) (β d + i)
        (x ≫ (shiftFunctorAdd' C (β d) i (β d + i) rfl).inv.app a)
      map_zero' := by rw [Limits.zero_comp, map_zero]
      map_add' := fun _ _ ↦ by rw [Preadditive.add_comp, map_add] }
  let eShift : ShiftHomModule C (a⟦β d⟧) ≃ₗ[R] ShiftHomModule C a :=
    { toFun := gShift, map_add' := gShift.map_add
      invFun := DirectSum.toAddMonoid fun j ↦
        { toFun := fun y ↦ DirectSum.of (ShiftHomPiece C (a⟦β d⟧)) (j - β d)
            (y ≫ (shiftFunctorAdd' C (β d) (j - β d) j (by ring)).hom.app a)
          map_zero' := by rw [Limits.zero_comp, map_zero]
          map_add' := fun _ _ ↦ by rw [Preadditive.add_comp, map_add] }
      left_inv := fun m ↦ by
        induction m using DirectSum.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
        | of i x =>
          simp only [gShift, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          refine DirectSum.of_eq_of_gradedMonoid_eq
            (gradedMonoid_hom_ext (𝟙_ C) (fun k : ℤ ↦ (a⟦β d⟧)⟦k⟧) (by ring : β d + i - β d = i) ?_)
          have h0 : ∀ {k : ℤ} (h : β d + k = β d + i) (hk : k = i),
              (shiftFunctorAdd' C (β d) k (β d + i) h).hom.app a ≫ eqToHom (by rw [hk]) =
                (shiftFunctorAdd' C (β d) i (β d + i) rfl).hom.app a := fun _ hk ↦ by
            subst hk; simp
          rw [Category.assoc, Category.assoc, h0 (by ring) (by ring), Iso.inv_hom_id_app]
          exact Category.comp_id x
      right_inv := fun m ↦ by
        induction m using DirectSum.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
        | of j y =>
          simp only [gShift, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          refine DirectSum.of_eq_of_gradedMonoid_eq
            (gradedMonoid_hom_ext (𝟙_ C) (fun k : ℤ ↦ a⟦k⟧) (by ring : β d + (j - β d) = j) ?_)
          rw [Category.assoc, Category.assoc, shiftAdd'_inv_eqToHom rfl (by ring),
            Iso.hom_inv_id_app, Category.comp_id]
      map_smul' := fun s m ↦ shiftHom_map_smul_end gShift (fun e i g x ↦ by
        simp only [gShift, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          shiftHomEndAction_of_of]
        refine DirectSum.of_eq_of_gradedMonoid_eq
          (gradedMonoid_hom_ext (𝟙_ C) (fun k : ℤ ↦ a⟦k⟧) (by ring : β d + (e + i) = e + (β d + i))
            ?_)
        simp only [shiftHomActPiece, Functor.map_comp, Category.assoc]
        rw [shiftAdd'_inv_eqToHom (a := β d) (b := e + i) rfl
          (by ring : β d + (e + i) = e + (β d + i))]
        congr 2
        exact (shiftFunctorAdd'_assoc_inv_app (C := C) (β d) i e (β d + i) (e + i)
          (e + (β d + i)) rfl (add_comm i e) (by ring) a).symm) (φ s) m }
  let sSign : ShiftHomModule C a ≃+ ShiftHomModule C a :=
    { toFun := DirectSum.toAddMonoid fun i ↦
        { toFun := fun x ↦ DirectSum.of (ShiftHomPiece C a) i ((hsign i).choose • x)
          map_zero' := by simp, map_add' := fun _ _ ↦ by simp [smul_add] }
      invFun := DirectSum.toAddMonoid fun i ↦
        { toFun := fun x ↦ DirectSum.of (ShiftHomPiece C a) i ((hsign i).choose⁻¹ • x)
          map_zero' := by simp, map_add' := fun _ _ ↦ by simp [smul_add] }
      left_inv := fun m ↦ by
        induction m using DirectSum.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
        | of i x => simp [← mul_smul]
      right_inv := fun m ↦ by
        induction m using DirectSum.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
        | of i x => simp [← mul_smul]
      map_add' := map_add _ }
  have hsSign_of : ∀ (i : ℤ) (x : ShiftHomPiece C a i),
      sSign (DirectSum.of (ShiftHomPiece C a) i x) =
        DirectSum.of (ShiftHomPiece C a) i ((hsign i).choose • x) := fun i x ↦ by
    simp [sSign]
  have hcomp_eq : ∀ m : ShiftHomModule C a,
      eShift (shiftHomMapEnd ψ m) = LinearMap.lsmul R (ShiftHomModule C a) r (sSign m) := fun m ↦ by
    induction m using DirectSum.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
    | of i x =>
      have hl : eShift (shiftHomMapEnd ψ (DirectSum.of (ShiftHomPiece C a) i x)) =
          DirectSum.of (ShiftHomPiece C a) (β d + i)
            (x ≫ ψ⟦i⟧' ≫ (shiftFunctorAdd' C (β d) i (β d + i) rfl).inv.app a) := by
        simp [eShift, gShift, shiftHomMapEnd]
      have hr' : LinearMap.lsmul R (ShiftHomModule C a) r
          (sSign (DirectSum.of (ShiftHomPiece C a) i x)) =
          DirectSum.of (ShiftHomPiece C a) (β d + i)
            (shiftHomActPiece a f ((hsign i).choose • x)) := by
        rw [hsSign_of]; exact hsmul_of r (β d) i f _ hf.symm
      rw [hl, hr', (hsign i).choose_spec x]; congr 1
      rw [show (hsign i).choose • shiftHomActPiece a ((φ r) (β d)) x =
        (hsign i).choose • shiftHomActPiece a f x from
        congrArg ((hsign i).choose • shiftHomActPiece a · x) hfeq]
      simp only [shiftHomActPiece, Units.smul_def, Functor.map_zsmul, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp]
  let u' := (shiftHomRestrictLinear φ (shiftHomMapEnd u)).comp eShift.symm.toLinearMap
  let v' := shiftHomRestrictLinear φ (shiftHomBoundaryEnd v)
  have hex₁ : Function.Exact (LinearMap.lsmul R (ShiftHomModule C a) r) u' := fun y ↦ by
    change shiftHomMapEnd u (eShift.symm y) = 0 ↔ _
    have hexT := exact_shiftHomMapEnd_shiftHomMapEnd (Triangle.mk ψ u v) hT (eShift.symm y)
    dsimp only [Triangle.mk_mor₁, Triangle.mk_mor₂] at hexT
    rw [hexT]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨sSign m, by rw [← hcomp_eq, hm, eShift.apply_symm_apply]⟩,
      fun ⟨m, hm⟩ ↦ ⟨sSign.symm m, eShift.injective (by rw [eShift.apply_symm_apply, hcomp_eq,
        sSign.apply_symm_apply, hm])⟩⟩
  have hex₂ : Function.Exact u' v' := fun z ↦ by
    change shiftHomBoundaryEnd v z = 0 ↔ ∃ y, shiftHomMapEnd u (eShift.symm y) = z
    have hexT := exact_shiftHomMapEnd_shiftHomBoundaryEnd (Triangle.mk ψ u v) hT z
    dsimp only [Triangle.mk_mor₂, Triangle.mk_mor₃] at hexT
    rw [hexT]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eShift y, by simpa using hy⟩, fun ⟨y, hy⟩ ↦ ⟨eShift.symm y, hy⟩⟩
  have hex₃ : Function.Exact v' (LinearMap.lsmul R (ShiftHomModule C a) r) := fun m ↦ by
    have h0 : LinearMap.lsmul R (ShiftHomModule C a) r (sSign m) = 0 ↔
        LinearMap.lsmul R (ShiftHomModule C a) r m = 0 := by
      have hdeg : ∀ (k : ℤ), (LinearMap.lsmul R (ShiftHomModule C a) r (sSign m)) (β d + k) =
          (hsign k).choose • ((LinearMap.lsmul R (ShiftHomModule C a) r m) (β d + k)) := fun k ↦ by
        induction m using DirectSum.induction_on with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add, DirectSum.add_apply, smul_add]; rw [h₁, h₂]
        | of j x =>
          rw [show LinearMap.lsmul R _ r (sSign (DirectSum.of _ j x)) =
                DirectSum.of (ShiftHomPiece C a) (β d + j)
                  (shiftHomActPiece a f ((hsign j).choose • x))
              from by rw [hsSign_of]; exact hsmul_of r (β d) j f _ hf.symm,
              show LinearMap.lsmul R _ r (DirectSum.of _ j x) =
                DirectSum.of (ShiftHomPiece C a) (β d + j) (shiftHomActPiece a f x)
              from hsmul_of r (β d) j f x hf.symm]
          by_cases hjk : j = k
          · subst hjk
            simp only [DirectSum.of_eq_same, shiftHomActPiece, Units.smul_def, Functor.map_zsmul,
              Preadditive.comp_zsmul, Preadditive.zsmul_comp]
          · simp [DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hjk (add_left_cancel h).symm)]
      refine ⟨fun h ↦ DFinsupp.ext fun l ↦ ?_, fun h ↦ DFinsupp.ext fun l ↦ ?_⟩
      · rw [show l = β d + (l - β d) by ring]
        have h1 := hdeg (l - β d); rw [h, DirectSum.zero_apply] at h1
        simpa [← mul_smul] using congrArg ((hsign (l - β d)).choose⁻¹ • ·) h1.symm
      · rw [show l = β d + (l - β d) by ring, hdeg, h, DirectSum.zero_apply, smul_zero]
    have hker : shiftHomMapEnd ψ m = 0 ↔ LinearMap.lsmul R (ShiftHomModule C a) r m = 0 := by
      rw [← h0, ← hcomp_eq m]
      exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eShift.injective (by rw [h, map_zero])⟩
    rw [← hker]; exact exact_shiftHomBoundaryEnd_shiftHomMapEnd (Triangle.mk ψ u v) hT m
  have hsmul_gr : ∀ (e : ι) (i : ℤ), ∀ s ∈ ℛ e, ∀ m ∈ shiftHomGrading C a i,
      s • m ∈ shiftHomGrading C a (i + β e) := fun e i s hs m hm ↦ by
    obtain ⟨g, hg⟩ := DirectSum.mem_summand.mp (hφ e s hs)
    obtain ⟨x, rfl⟩ := DirectSum.mem_summand.mp hm
    rw [hsmul_of s (β e) i g x hg.symm]
    exact (add_comm (β e) i) ▸ DirectSum.of_mem_summand (β e + i) _
  exact GradedRing.coherent_and_nontrivial_of_exact_cone ℛ (shiftHomGrading C a) hβ hsmul_gr
    hr_max u' v' hex₁ hex₂ hex₃

end ExactTriangle
end ShiftHomLeftAction
end ShiftHomModuleSection

section RepairedSurjectivity

variable {M : Type w} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
  {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [SymmetricCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] [IsTensorTriangulated C] [IsBifunctorialTensorShift C]

/-- Local maximal-ideal hit from coherence: over a graded-local ring `(R, ℛ)` acting coherently on
the nontrivial unit cohomology module `ShiftHomModule C (𝟙_ C)` via a graded homomorphism `φEnd`
with compatible mapping-cone objects and distinguished multiplication triangles (`hcone_iso`,
`hcone_tri`), the unique maximal homogeneous prime ideal lies in the image of
`BalmerSpectrum.comparisonMapOfHom`. -/
theorem BalmerSpectrum.exists_comparisonMapOfHom_eq_maximal_of_coherent
    (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    {ι σ R : Type*} [CommRing R] [AddCommMonoid ι] [DecidableEq ι]
    [SetLike σ R] [AddSubmonoidClass σ R] (ℛ : ι → σ) [GradedRing ℛ]
    [PaperLib.GradedRing.IsLocal ℛ]
    (φ : R →+* TwistedSectionRing τ) {α : ι → M} (hα : Function.Injective α)
    (hφ : ∀ i, ∀ r ∈ ℛ i, φ r ∈ twistedSectionGrading τ (α i))
    (mPt : HomogeneousSpectrum ℛ)
    (hm : mPt.asHomogeneousIdeal = PaperLib.GradedRing.maximalHomogeneousIdeal ℛ)
    (φEnd : R →+* EndGradedRing C) {β : ι →+ ℤ} (hβ : Function.Injective β)
    (hφEnd : ∀ i, ∀ r ∈ ℛ i, φEnd r ∈ DirectSum.summand ℤ (EndGradedPiece C) (β i))
    (hcone_iso : ∀ i, ∀ r ∈ ℛ i, Nonempty (coneObj ((φ r) (α i)) ≅ coneObj ((φEnd r) (β i))))
    (hcone_tri : ∀ (a : C) (i : ι) (r : R), r ∈ ℛ i →
      ∃ (ψ : a ⟶ a⟦β i⟧) (u : a⟦β i⟧ ⟶ a ⊗ coneObj ((φEnd r) (β i)))
        (v : a ⊗ coneObj ((φEnd r) (β i)) ⟶ a⟦(1 : ℤ)⟧),
        Triangle.mk ψ u v ∈ distTriang C ∧
        ∀ k : ℤ, ∃ ε : ℤˣ, ∀ x : ShiftHomPiece C a k,
          x ≫ ψ⟦k⟧' ≫ (shiftFunctorAdd' C (β i) k (β i + k) rfl).inv.app a =
            ε • shiftHomActPiece a ((φEnd r) (β i)) x)
    (hcoh : let _ := shiftHomModuleOfHom φEnd (𝟙_ C); Module.IsCoherent R (ShiftHomModule C (𝟙_ C)))
    (hnt : Nontrivial (ShiftHomModule C (𝟙_ C))) :
    ∃ P : BalmerSpectrum C, BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ P = mPt := by
  rw [BalmerSpectrum.exists_comparisonMapOfHom_eq_maximal_iff τ hτ ℛ φ hα hφ mPt hm]
  intro n _ d r hr
  have hstep : ∀ (k : ℕ) (dk : Fin k → ι) (rk : Fin k → R),
      (∀ j, rk j ∈ ℛ (dk j) ∧ rk j ∈ PaperLib.GradedRing.maximalHomogeneousIdeal ℛ) →
      let _ := shiftHomModuleOfHom φEnd (tensorFin (fun j ↦ coneObj ((φEnd (rk j)) (β (dk j)))))
      Module.IsCoherent R
          (ShiftHomModule C (tensorFin (fun j ↦ coneObj ((φEnd (rk j)) (β (dk j)))))) ∧
        Nontrivial
          (ShiftHomModule C (tensorFin (fun j ↦ coneObj ((φEnd (rk j)) (β (dk j)))))) := by
    intro k; induction k with
    | zero => intro _ _ _; exact ⟨hcoh, hnt⟩
    | succ k ih =>
      intro dk rk hrk
      obtain ⟨hcoh_k, hnt_k⟩ := ih (fun j ↦ dk j.succ) (fun j ↦ rk j.succ) (fun j ↦ hrk j.succ)
      set a := tensorFin (fun j : Fin k ↦ coneObj ((φEnd (rk j.succ)) (β (dk j.succ))))
      obtain ⟨ψ, u, v, hT, hsign⟩ := hcone_tri a (dk 0) (rk 0) (hrk 0).1
      obtain ⟨hcoh_next, hnt_next⟩ := shiftHomModule_tensor_cone_coherent_and_nontrivial
        ℛ φEnd hβ hφEnd a (hrk 0).1 (hrk 0).2 hcoh_k hnt_k ψ u v hT hsign
      let eSwap : a ⊗ coneObj ((φEnd (rk 0)) (β (dk 0))) ≅
          coneObj ((φEnd (rk 0)) (β (dk 0))) ⊗ a := β_ a _
      let _ := shiftHomModuleOfHom φEnd (a ⊗ coneObj ((φEnd (rk 0)) (β (dk 0))))
      let _ := shiftHomModuleOfHom φEnd (coneObj ((φEnd (rk 0)) (β (dk 0))) ⊗ a)
      let eMod : ShiftHomModule C (a ⊗ coneObj ((φEnd (rk 0)) (β (dk 0)))) ≃ₗ[R]
          ShiftHomModule C (coneObj ((φEnd (rk 0)) (β (dk 0))) ⊗ a) :=
        LinearEquiv.ofLinearMap (shiftHomRestrictLinear φEnd (shiftHomMapEnd eSwap.hom))
          (shiftHomRestrictLinear φEnd (shiftHomMapEnd eSwap.inv))
          (LinearMap.ext fun m ↦ DFinsupp.ext fun i ↦ by
            change ((shiftHomMapEnd eSwap.hom) ((shiftHomMapEnd eSwap.inv) m)) i = m i
            rw [shiftHomMapEnd_apply_deg, shiftHomMapEnd_apply_deg, Category.assoc,
              ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id])
          (LinearMap.ext fun m ↦ DFinsupp.ext fun i ↦ by
            change ((shiftHomMapEnd eSwap.inv) ((shiftHomMapEnd eSwap.hom) m)) i = m i
            rw [shiftHomMapEnd_apply_deg, shiftHomMapEnd_apply_deg, Category.assoc,
              ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id])
      exact ⟨@Module.IsCoherent.of_equiv R _ _ _ _
          (shiftHomModuleOfHom φEnd (a ⊗ coneObj ((φEnd (rk 0)) (β (dk 0))))) _
          (shiftHomModuleOfHom φEnd (coneObj ((φEnd (rk 0)) (β (dk 0))) ⊗ a)) hcoh_next eMod,
        @Equiv.nontrivial _ _ eMod.symm.toEquiv hnt_next⟩
  obtain ⟨_, hnt_end⟩ := hstep n d r (fun j ↦ ⟨(hr j).1, hm ▸ (hr j).2⟩)
  have hiso : ∀ {k : ℕ} (X Y : Fin k → C), (∀ j, Nonempty (X j ≅ Y j)) →
      Nonempty (tensorFin X ≅ tensorFin Y) := by
    intro k; induction k with
    | zero => intro _ _ _; exact ⟨Iso.refl _⟩
    | succ k ih =>
      intro X Y hXY
      obtain ⟨e0⟩ := hXY 0
      obtain ⟨es⟩ := ih (fun j ↦ X j.succ) (fun j ↦ Y j.succ) (fun j ↦ hXY j.succ)
      exact ⟨tensorIso e0 es⟩
  obtain ⟨eFin⟩ := hiso (fun j ↦ coneObj ((φ (r j)) (α (d j))))
    (fun j ↦ coneObj ((φEnd (r j)) (β (d j)))) (fun j ↦ hcone_iso (d j) (r j) (hr j).1)
  intro hz
  have _ := shiftHomModule_subsingleton_of_isZero (hz.of_iso eFin.symm)
  exact false_of_nontrivial_of_subsingleton
    (ShiftHomModule C (tensorFin fun j ↦ coneObj ((φEnd (r j)) (β (d j)))))

/-- Local-coherence surjectivity criterion: if for every homogeneous prime `p ∈ Spec^h(R)` there is
a braided triangulated localization functor `F : C ⥤ L` with compatible localized twisted-section
and endomorphism actions, mapping-cone identifications, and distinguished multiplication triangles
making `ShiftHomModule L (𝟙_ L)` nontrivial and coherent over
`Localization p.homogeneousPrimeCompl`, then `BalmerSpectrum.comparisonMapOfHom` is surjective. -/
theorem BalmerSpectrum.surjective_comparisonMapOfHom_of_local_coherent
    (τ : Discrete (Multiplicative M) ⥤ C) [τ.Braided]
    (hτ : ∀ m : M, ∃ L' : C, Nonempty (τ.obj ⟨Multiplicative.ofAdd m⟩ ⊗ L' ≅ 𝟙_ C))
    {ι σ R : Type*} [CommRing R] [AddCommGroup ι] [DecidableEq ι]
    [SetLike σ R] [AddSubgroupClass σ R] (ℛ : ι → σ) [GradedRing ℛ]
    (φ : R →+* TwistedSectionRing τ) {α : ι → M} (hα : Function.Injective α)
    (hφ : ∀ i, ∀ r ∈ ℛ i, φ r ∈ twistedSectionGrading τ (α i))
    {β : ι →+ ℤ} (hβ : Function.Injective β)
    (hloc : ∀ p : HomogeneousSpectrum ℛ,
      ∃ (L : Type u) (_ : Category.{v} L) (_ : HasZeroObject L) (_ : Preadditive L)
        (_ : HasShift L ℤ) (_ : ∀ n : ℤ, (shiftFunctor L n).Additive) (_ : Pretriangulated L)
        (_ : IsTriangulated L) (_ : MonoidalCategory L) (_ : SymmetricCategory L)
        (_ : ∀ X : L, (tensorLeft X).CommShift ℤ) (_ : ∀ X : L, (tensorRight X).CommShift ℤ)
        (_ : IsTensorTriangulated L) (_ : IsBifunctorialTensorShift L)
        (F : C ⥤ L) (_ : F.Additive) (_ : F.Braided) (_ : F.CommShift ℤ) (_ : F.IsTriangulated)
        (φL : Localization p.homogeneousPrimeCompl →+* TwistedSectionRing (τ ⋙ F))
        (φEnd : Localization p.homogeneousPrimeCompl →+* EndGradedRing L),
        (∀ i, ∀ z ∈ Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl i,
          φL z ∈ twistedSectionGrading (τ ⋙ F) (α i)) ∧
        (∀ r : R, φL (algebraMap R (Localization p.homogeneousPrimeCompl) r) =
          TwistedSectionRing.map τ F (φ r)) ∧
        (∀ i, ∀ z ∈ Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl i,
          φEnd z ∈ DirectSum.summand ℤ (EndGradedPiece L) (β i)) ∧
        (∀ i, ∀ z ∈ Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl i,
          Nonempty (coneObj ((φL z) (α i)) ≅ coneObj ((φEnd z) (β i)))) ∧
        (∀ (a : L) (i : ι) (z : Localization p.homogeneousPrimeCompl),
          z ∈ Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl i →
          ∃ (ψ : a ⟶ a⟦β i⟧) (u : a⟦β i⟧ ⟶ a ⊗ coneObj ((φEnd z) (β i)))
            (v : a ⊗ coneObj ((φEnd z) (β i)) ⟶ a⟦(1 : ℤ)⟧),
            Triangle.mk ψ u v ∈ distTriang L ∧
            ∀ k : ℤ, ∃ ε : ℤˣ, ∀ x : ShiftHomPiece L a k,
              x ≫ ψ⟦k⟧' ≫ (shiftFunctorAdd' L (β i) k (β i + k) rfl).inv.app a =
                ε • shiftHomActPiece a ((φEnd z) (β i)) x) ∧
        (let _ := shiftHomModuleOfHom φEnd (𝟙_ L);
          Module.IsCoherent (Localization p.homogeneousPrimeCompl) (ShiftHomModule L (𝟙_ L))) ∧
        Nontrivial (ShiftHomModule L (𝟙_ L))) :
    Function.Surjective (BalmerSpectrum.comparisonMapOfHom τ hτ ℛ φ hα hφ) := fun p ↦ by
  obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, _, F, _, _, _, _, φL, φEnd,
    hφL, hfac, hφEnd, hcone_iso, hcone_tri, hcoh, hnt⟩ := hloc p
  let _ : PaperLib.GradedRing.IsLocal (Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl) :=
    HomogeneousSpectrum.isLocal_localization_homogeneousPrimeCompl p
  refine BalmerSpectrum.mem_range_comparisonMapOfHom_of_local ℛ τ hτ φ hα hφ p F φL hφL hfac ?_
  exact BalmerSpectrum.exists_comparisonMapOfHom_eq_maximal_of_coherent (τ ⋙ F)
    (fun m ↦ exists_tensor_inv_map F (hτ m))
    (Localization.gradedSubmodule ℛ p.homogeneousPrimeCompl) φL hα hφL
    (HomogeneousSpectrum.maximalPointAtPrime p)
    (HomogeneousSpectrum.asHomogeneousIdeal_maximalPointAtPrime_eq_maximal p)
    φEnd hβ hφEnd hcone_iso hcone_tri hcoh hnt

end RepairedSurjectivity
end CategoryTheory

/-! ### 5. Bijection Lifting and Cohomologically Stratified Homeomorphisms -/

namespace HomogeneousSpectrum

/-- Subalgebra bijection lifting theorem: if `compA : X → HomogeneousSpectrum 𝒜` becomes injective
after restriction to a finitely generated homogeneous `k`-subalgebra `R` and becomes surjective
after restriction to every finitely generated homogeneous `k`-subalgebra `S ≥ R`, then `compA`
itself is bijective. -/
theorem bijective_of_fg_subalgebra_injective
    {ι σ k A X : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing k] [CommRing A]
    [Algebra k A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
    (hk : ∀ c : k, algebraMap k A c ∈ 𝒜 0) (compA : X → HomogeneousSpectrum 𝒜)
    (R : Subalgebra k A) (hR : DirectSum.SetLike.IsHomogeneous 𝒜 R) [Algebra.FiniteType k R]
    (hinj : let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 R hR
      Function.Injective (HomogeneousSpectrum.comapOfDegree (GradedRing.subalgebraGrading 𝒜 R) 𝒜
        R.val.toRingHom Function.injective_id
        (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 R i x).mp hx) ∘ compA))
    (hsurj : ∀ (S : Subalgebra k A) (hS : DirectSum.SetLike.IsHomogeneous 𝒜 S),
      R ≤ S → Algebra.FiniteType k S →
      let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 S hS
      Function.Surjective (HomogeneousSpectrum.comapOfDegree (GradedRing.subalgebraGrading 𝒜 S) 𝒜
        S.val.toRingHom Function.injective_id
        (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 S i x).mp hx) ∘ compA)) :
    Function.Bijective compA := by
  let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 R hR
  refine ⟨Function.Injective.of_comp hinj, fun q ↦ ?_⟩
  let iR := HomogeneousSpectrum.comapOfDegree (GradedRing.subalgebraGrading 𝒜 R) 𝒜
    R.val.toRingHom Function.injective_id
    (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 R i x).mp hx)
  obtain ⟨x, hx⟩ := hsurj R hR le_rfl inferInstance (iR q)
  by_cases hxq : compA x = q
  · exact ⟨x, hxq⟩
  · exfalso
    have hdiff : ∃ d : ι, ∃ f ∈ 𝒜 d,
        ¬ (f ∈ (compA x).asHomogeneousIdeal ↔ f ∈ q.asHomogeneousIdeal) := by
      by_contra! hall; exact hxq (HomogeneousSpectrum.ext (HomogeneousIdeal.ext' hall))
    obtain ⟨d, f, hfd, hf_diff⟩ := hdiff
    let S : Subalgebra k A := Algebra.adjoin k ((R : Set A) ∪ {f})
    have hS : DirectSum.SetLike.IsHomogeneous 𝒜 S := GradedRing.isHomogeneous_adjoin_union 𝒜 hk hR
      fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ ⟨d, hfd⟩
    have hRS : R ≤ S := fun r hr ↦ Algebra.subset_adjoin (Or.inl hr)
    let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 S hS
    let iS := HomogeneousSpectrum.comapOfDegree (GradedRing.subalgebraGrading 𝒜 S) 𝒜
      S.val.toRingHom Function.injective_id
      (fun i z hz ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 S i z).mp hz)
    obtain ⟨y, hy⟩ := hsurj S hS hRS (Algebra.FiniteType.adjoin_union_singleton R f) (iS q)
    have hyx : y = x := hinj <| HomogeneousSpectrum.ext_toIdeal <| by
      ext r
      exact (SetLike.ext_iff.mp (congrArg HomogeneousSpectrum.asHomogeneousIdeal hy)
        ⟨(r : A), hRS r.2⟩).trans
        (SetLike.ext_iff.mp (congrArg HomogeneousSpectrum.asHomogeneousIdeal hx) r).symm
    rw [hyx] at hy
    exact hf_diff (SetLike.ext_iff.mp (congrArg HomogeneousSpectrum.asHomogeneousIdeal hy)
      ⟨f, Algebra.subset_adjoin (Or.inr rfl)⟩)

end HomogeneousSpectrum

namespace CategoryTheory.BalmerSpectrum
open Category Limits MonoidalCategory Pretriangulated ZeroObject
universe v u

section StratifiedHomeomorph

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {Y : Type*} [TopologicalSpace Y]

/-- A continuous map `comp : C(BalmerSpectrum C, Y)` is cohomologically stratified if it is
surjective and maps every basic Balmer closed support `balmerSupport X` to a closed subset. -/
class IsCohomologicallyStratified (comp : C(BalmerSpectrum C, Y)) : Prop where
  /-- Surjectivity of `comp`. -/
  surjective : Function.Surjective comp
  /-- Every Balmer closed support `balmerSupport X` has closed image under `comp`. -/
  isClosed_image_balmerSupport : ∀ X : C, IsClosed (comp '' balmerSupport X)

/-- Definitional unfolding of `BalmerSpectrum.IsCohomologicallyStratified`. -/
lemma isCohomologicallyStratified_def (comp : C(BalmerSpectrum C, Y)) :
    IsCohomologicallyStratified comp ↔
      Function.Surjective comp ∧ ∀ X : C, IsClosed (comp '' balmerSupport X) :=
  ⟨fun h ↦ ⟨h.surjective, h.isClosed_image_balmerSupport⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Closed-map criterion: any injective cohomologically stratified map is a closed map. -/
theorem isClosedMap_of_cohomologicallyStratified (comp : C(BalmerSpectrum C, Y))
    [hstrat : IsCohomologicallyStratified comp] (hinj : Function.Injective comp) :
    IsClosedMap comp := fun Z hZ ↦ by
  obtain ⟨ℱ, rfl⟩ := (BalmerSpectrum.isClosed_iff_eq_zeroLocus Z).mp hZ
  have himg : comp '' BalmerSpectrum.zeroLocus ℱ = ⋂ X ∈ ℱ, comp '' balmerSupport X := by
    ext y; simp only [Set.mem_image, BalmerSpectrum.mem_zeroLocus_iff, Set.mem_iInter,
      mem_balmerSupport_iff]
    refine ⟨fun ⟨P, hP, hy⟩ X hX ↦ ⟨P, hP X hX, hy⟩, fun hy ↦ ?_⟩
    obtain ⟨P, rfl⟩ := hstrat.surjective y
    exact ⟨P, fun X hX ↦ by obtain ⟨P', hP', heq⟩ := hy X hX; exact hinj heq ▸ hP', rfl⟩
  rw [himg]; exact isClosed_biInter fun X _ ↦ hstrat.isClosed_image_balmerSupport X

/-- Stratified homeomorphism lemma: any injective cohomologically stratified map is a homeomorphism
`BalmerSpectrum C ≃ₜ Y`. -/
noncomputable def homeomorphOfCohomologicallyStratified (comp : C(BalmerSpectrum C, Y))
    [hstrat : IsCohomologicallyStratified comp] (hinj : Function.Injective comp) :
    BalmerSpectrum C ≃ₜ Y where
  toEquiv := Equiv.ofBijective comp ⟨hinj, hstrat.surjective⟩
  continuous_toFun := comp.continuous
  continuous_invFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
    let e := Equiv.ofBijective comp ⟨hinj, hstrat.surjective⟩
    have hpre : e.symm ⁻¹' Z = comp '' Z := by
      ext y; refine ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, fun ⟨P, hPZ, hPy⟩ ↦ ?_⟩
      change e.symm y ∈ Z; rw [show e.symm y = P from e.symm_apply_eq.mpr hPy.symm]; exact hPZ
    change IsClosed (e.symm ⁻¹' Z)
    rw [hpre]; exact isClosedMap_of_cohomologicallyStratified comp hinj Z hZ

@[simp, grind =] lemma homeomorphOfCohomologicallyStratified_apply (comp : C(BalmerSpectrum C, Y))
    [IsCohomologicallyStratified comp] (hinj : Function.Injective comp) (P : BalmerSpectrum C) :
    homeomorphOfCohomologicallyStratified comp hinj P = comp P := rfl

/-- A homeomorphism `BalmerSpectrum C ≃ₜ Y` induces a bijection on specialization-closed subsets. -/
theorem stableUnderSpecialization_image_iff_of_homeomorph (e : BalmerSpectrum C ≃ₜ Y)
    (S : Set (BalmerSpectrum C)) :
    StableUnderSpecialization (e '' S) ↔ StableUnderSpecialization S := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · have hpre := hS.preimage e.continuous; rwa [Set.preimage_image_eq S e.injective] at hpre
  · have heq : e '' S = e.symm ⁻¹' S := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [heq]; exact hS.preimage e.symm.continuous

section FullCohomologyHomeomorph
variable {ι σ k A : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing k] [CommRing A]
  [Algebra k A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
  (hk : ∀ c : k, algebraMap k A c ∈ 𝒜 0) (compA : C(BalmerSpectrum C, HomogeneousSpectrum 𝒜))
  (R : Subalgebra k A) (hR : DirectSum.SetLike.IsHomogeneous 𝒜 R) [Algebra.FiniteType k R]
  (hstrat : let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 R hR
    IsCohomologicallyStratified ((HomogeneousSpectrum.comapOfDegree
      (GradedRing.subalgebraGrading 𝒜 R) 𝒜 R.val.toRingHom Function.injective_id
      (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 R i x).mp hx)).comp compA))
  (hinj : let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 R hR
    Function.Injective ((HomogeneousSpectrum.comapOfDegree (GradedRing.subalgebraGrading 𝒜 R) 𝒜
      R.val.toRingHom Function.injective_id
      (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 R i x).mp hx)).comp compA))
  (hsurj : ∀ (S : Subalgebra k A) (hS : DirectSum.SetLike.IsHomogeneous 𝒜 S),
    R ≤ S → Algebra.FiniteType k S →
    let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 S hS
    Function.Surjective (HomogeneousSpectrum.comapOfDegree (GradedRing.subalgebraGrading 𝒜 S) 𝒜
      S.val.toRingHom Function.injective_id
      (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 S i x).mp hx) ∘ compA))

/-- Full cohomology ring homeomorphism theorem: if a continuous map `compA` from
`BalmerSpectrum C` to `HomogeneousSpectrum 𝒜` restricts to an injective cohomologically stratified
map on a finitely generated homogeneous `k`-subalgebra `R` and restricts surjectively on every
finitely generated homogeneous `k`-subalgebra `S ≥ R`, then `compA` is a homeomorphism. -/
noncomputable def homeomorphOfFgSubalgebraStratified :
    BalmerSpectrum C ≃ₜ HomogeneousSpectrum 𝒜 :=
  let _ := GradedRing.gradedRingSubalgebraGrading 𝒜 R hR
  let iR := HomogeneousSpectrum.comapOfDegree (GradedRing.subalgebraGrading 𝒜 R) 𝒜
    R.val.toRingHom Function.injective_id
    (fun i x hx ↦ (GradedRing.mem_subalgebraGrading_iff 𝒜 R i x).mp hx)
  Topology.homeomorphOfComp compA.continuous iR.continuous
    (@homeomorphOfCohomologicallyStratified _ _ _ _ _ _ _ _ _ _ (iR.comp compA) hstrat hinj)
    (fun _ ↦ rfl)
    (HomogeneousSpectrum.bijective_of_fg_subalgebra_injective 𝒜 hk compA R hR hinj hsurj)

@[simp, grind =] lemma homeomorphOfFgSubalgebraStratified_apply (P : BalmerSpectrum C) :
    homeomorphOfFgSubalgebraStratified 𝒜 hk compA R hR hstrat hinj hsurj P = compA P := rfl

end FullCohomologyHomeomorph
end StratifiedHomeomorph
end CategoryTheory.BalmerSpectrum
