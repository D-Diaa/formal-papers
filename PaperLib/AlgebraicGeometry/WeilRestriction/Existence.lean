module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.WeilRestriction.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Noetherian

import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Existence Criteria and Closed-Immersion Permanence for Scheme-Theoretic Weil Restrictions

Building on `PaperLib.AlgebraicGeometry.WeilRestriction.Gluing`, this module proves the
Bosch–Lütkebohmert–Raynaud existence theorem along finite, flat, locally finitely presented
morphisms `g : S' ⟶ S` whenever finite subsets of fibers over `S` lie in affine opens of `X'`,
establishes homogeneous prime avoidance on `Proj 𝒜` and deduces unconditional existence for
quasi-projective `S'`-schemes (`IsQuasiProjective (X' ↘ S')`), and proves that closed immersions
are relatively representable and preserved by `weilRestrictionMap`.

## Main declarations

* `AlgebraicGeometry.hasWeilRestriction_of_forall_finite_subset_affineOpen`,
  `AlgebraicGeometry.hasWeilRestriction_of_forall_finite_subset_affineOpen_of_isLocallyNoetherian`
* `AlgebraicGeometry.Proj.exists_isAffineOpen_subset_of_finite`,
  `AlgebraicGeometry.exists_isAffineOpen_subset_of_isImmersion`,
  `AlgebraicGeometry.exists_affineOpen_containing_finite_of_isQuasiProjective`,
  `AlgebraicGeometry.hasWeilRestriction_of_isQuasiProjective`,
  `AlgebraicGeometry.hasWeilRestriction_of_isQuasiProjective_of_isLocallyNoetherian`
* `AlgebraicGeometry.hasWeilRestriction_and_isClosedImmersion_of_codomain_self`,
  `AlgebraicGeometry.presheafClosedImmersion_weilRestrictionPresheafMap`,
  `AlgebraicGeometry.hasWeilRestriction_of_isClosedImmersion`,
  `AlgebraicGeometry.isClosedImmersion_weilRestrictionMap`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### 1. Prime Avoidance and the Bosch–Lütkebohmert–Raynaud Existence Theorem -/

section BLRExistence

/-- Prime avoidance inside an affine open of a scheme: any finite subset of `U ⊓ W` is contained in
a principal affine open `X.basicOpen f ≤ U ⊓ W`. -/
theorem exists_basicOpen_le_inf_of_finite {X : Scheme.{u}} {U W : X.Opens}
    (hU : IsAffineOpen U) {P : Set X} (hP : P.Finite) (hPU : P ⊆ (U : Set X))
    (hPW : P ⊆ (W : Set X)) :
    ∃ f : Γ(X, U), X.basicOpen f ≤ U ⊓ W ∧ P ⊆ (X.basicOpen f : Set X) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, ?_, Set.empty_subset _⟩
    rw [Scheme.basicOpen_zero]; exact bot_le
  · let R : Type u := Γ(X, U)
    let j : Spec (.of R) ⟶ X :=
      (Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, U))).op).inv ≫ hU.fromSpec
    have hj_open : IsOpenImmersion j := IsOpenImmersion.comp _ _
    have hj_range : Set.range j = (U : Set X) := by
      have hj_surj : Function.Surjective
          (Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, U))).op).inv :=
        (TopCat.epi_iff_surjective _).mp inferInstance
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hj_surj,
        Set.image_univ, hU.range_fromSpec]
    let Q : Set (PrimeSpectrum R) := j ⁻¹' P
    have hQ_fin : Q.Finite := hP.preimage hj_open.base_open.injective.injOn
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨q₀, hq₀_eq⟩ := hj_range.ge (hPU hp₀)
    have hq₀ : q₀ ∈ Q := by change j q₀ ∈ P; rwa [hq₀_eq]
    let W' : Opens (PrimeSpectrum R) := j ⁻¹ᵁ W
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 W'.isOpen.isClosed_compl
    have hnot_le : ∀ q ∈ Q, ¬ (I ≤ q.asIdeal) := by
      intro q hq hle
      have hqP : j q ∈ P := hq
      have hqW' : q ∈ W' := hPW hqP
      have hqCompl : q ∈ (W' : Set (PrimeSpectrum R))ᶜ := by
        rw [hI]; exact hle
      exact hqCompl hqW'
    have hnot_sub : ¬ ((I : Set R) ⊆ ⋃ q ∈ Q, (q.asIdeal : Set R)) := by
      rw [I.subset_union_prime_finite hQ_fin q₀ q₀ (fun q _ _ _ ↦ q.isPrime)]
      rintro ⟨q, hq, hle⟩
      exact hnot_le q hq hle
    obtain ⟨f, hfI, hfQ⟩ := Set.not_subset.1 hnot_sub
    refine ⟨f, le_inf (Scheme.basicOpen_le X f) ?_, ?_⟩
    · rw [← hU.fromSpec_image_basicOpen f]
      rintro _ ⟨z, hz, rfl⟩
      let q : PrimeSpectrum R :=
        (Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, U))).op).hom z
      have hqz : j q = hU.fromSpec z := by
        change ((Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, U))).op).inv ≫
          hU.fromSpec) ((Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, U))).op).hom z) =
            hU.fromSpec z
        rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
      change hU.fromSpec z ∈ W
      rw [← hqz]
      have hq_not_compl : q ∉ (W' : Set (PrimeSpectrum R))ᶜ := by
        rw [hI, PrimeSpectrum.mem_zeroLocus]
        intro hsub
        have hfz : f ∉ z.asIdeal := hz
        have hfq : f ∉ q.asIdeal := by
          clear * - hfz
          cases CommRingCat.of_carrier Γ(X, U)
          exact hfz
        exact hfq (hsub hfI)
      exact Set.notMem_compl_iff.1 hq_not_compl
    · intro x hx
      obtain ⟨q, hq_eq⟩ := hj_range.ge (hPU hx)
      have hq_eq' : hU.fromSpec
          ((Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, U))).op).inv q) = x := by
        rwa [← Scheme.Hom.comp_apply]
      rw [← hq_eq', ← hU.fromSpec_image_basicOpen f]
      refine ⟨(Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X, U))).op).inv q, ?_, rfl⟩
      have hqQ : q ∈ Q := by change j q ∈ P; rwa [hq_eq]
      have hfq : f ∉ q.asIdeal := fun hmem ↦ hfQ (Set.mem_biUnion hqQ hmem)
      clear * - hfq
      cases CommRingCat.of_carrier Γ(X, U)
      exact hfq

/-- Every affine open subscheme of `X'` over `Spec B` admits an affine Weil restriction along
`Spec B ⟶ Spec A` when `B` is finite projective over `A`. -/
theorem hasWeilRestriction_affineOpen_spec {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    {X' : Scheme.{u}} [X'.Over (Spec (.of B))]
    (U' : X'.affineOpens) :
    @HasWeilRestriction _ _ (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (U'.1 : Scheme.{u}) ⟨U'.1.ι ≫ (X' ↘ Spec (.of B))⟩ := by
  let _ : (U'.1 : Scheme.{u}).Over (Spec (.of B)) := ⟨U'.1.ι ≫ (X' ↘ Spec (.of B))⟩
  let gB := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let C : Type u := Γ(X', U'.1)
  let eU : (U'.1 : Scheme.{u}) ≅ Spec (.of C) :=
    U'.2.isoSpec ≪≫ Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X', U'.1))).op
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (eU.inv ≫ ((U'.1 : Scheme.{u}) ↘ Spec (.of B)))
  let _ : Algebra B C := θ.hom.toAlgebra
  have hθeq : CommRingCat.ofHom (algebraMap B C) = θ := CommRingCat.hom_ext rfl
  have heU_over : (eU.inv ≫ ((U'.1 : Scheme.{u}) ↘ Spec (.of B))) =
      (Spec (.of C) ↘ Spec (.of B)) := by rw [specOverSpec_over, hθeq, hθ]
  exact hasWeilRestriction_of_arrowIso gB gB (Iso.refl _) (Iso.refl _) (by simp)
    (Spec (.of C)) (U'.1 : Scheme.{u}) eU.symm (by dsimp; rw [heU_over, Category.comp_id])

/-- Over `Spec B ⟶ Spec A`, if the affine opens of `X'` cover `weilRestrictionPresheaf` via
`weilRestrictionOpenLocus`, then `HasWeilRestriction` holds. -/
theorem hasWeilRestriction_of_spec_openLocus_cover {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    (X' : Scheme.{u}) [X'.Over (Spec (.of B))]
    (hcov : ∀ {Y : Scheme.{u}} (t : Y ⟶ Spec (.of A))
      (φ : (weilRestrictionPresheaf (Spec.map (CommRingCat.ofHom (algebraMap A B))) X').obj
        (op (Over.mk t))) (y : Y),
      ∃ U' : X'.affineOpens,
        @Membership.mem _ _ SetLike.instMembership
          (@weilRestrictionOpenLocus _ _ (Spec.map (CommRingCat.ofHom (algebraMap A B)))
            (by
              have _ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
                (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
              infer_instance)
            (U'.1 : Scheme.{u}) X' _ U'.1.ι inferInstance
            (Over.mk t) φ) y) :
    HasWeilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) X' := by
  let gB := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have _ : IsFinite gB := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  exact hasWeilRestriction_of_openLocus_cover gB (fun U' : X'.affineOpens ↦ U'.1)
    (fun U' ↦ hasWeilRestriction_affineOpen_spec U') hcov

/-- **Bosch–Lütkebohmert–Raynaud Existence Criterion (BLR §7.6, Theorem 4).**
Let `g : S' ⟶ S` be finite, flat, and locally of finite presentation, and let `X'` be an
`S'`-scheme such that every finite subset of `X'` mapping to a single point of `S` under
`(X' ↘ S') ≫ g` is contained in an affine open subscheme of `X'`. Then `HasWeilRestriction g X'`
holds. -/
theorem hasWeilRestriction_of_forall_finite_subset_affineOpen {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] (X' : Scheme.{u}) [X'.Over S']
    (hfiber : ∀ (s : S) (P : Set X'), P.Finite → P ⊆ ((X' ↘ S') ≫ g) ⁻¹' {s} →
      ∃ U' : X'.Opens, IsAffineOpen U' ∧ P ⊆ U') :
    HasWeilRestriction g X' := by
  refine hasWeilRestriction_of_affineOpens_baseChange g X' fun V ↦ ?_
  let A : Type u := Γ(S, V.1)
  let eV : (V.1 : Scheme.{u}) ≅ Spec (.of A) :=
    V.2.isoSpec ≪≫ Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(S, V.1))).op
  let gV := pullback.snd g V.1.ι
  let X'V := pullback (X' ↘ S') (pullback.fst g V.1.ι)
  let gSpec := gV ≫ eV.hom
  have _ : IsAffine (pullback g V.1.ι) := isAffine_of_isAffineHom gSpec
  let B : Type u := Γ(pullback g V.1.ι, ⊤)
  let eS' : pullback g V.1.ι ≅ Spec (.of B) :=
    (pullback g V.1.ι).isoSpec ≪≫
      Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(pullback g V.1.ι, ⊤))).op
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (eS'.inv ≫ gSpec)
  let _ : Algebra A B := ψ.hom.toAlgebra
  have hψeq : CommRingCat.ofHom (algebraMap A B) = ψ := CommRingCat.hom_ext rfl
  let gB : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hgB_eq : gB = eS'.inv ≫ gSpec := by dsimp [gB]; rw [hψeq, hψ]
  have _ : IsFinite gB := by rw [hgB_eq]; infer_instance
  have _ : Flat gB := by rw [hgB_eq]; infer_instance
  have _ : LocallyOfFinitePresentation gB := by rw [hgB_eq]; infer_instance
  have _ : Module.Finite A B := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp ‹_›)
  have _ : Algebra.FinitePresentation A B :=
    RingHom.finitePresentation_algebraMap.mp ((LocallyOfFinitePresentation.SpecMap_iff _).mp ‹_›)
  have _ : Module.Flat A B :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp ‹_›)
  have _ : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  have _ : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  let X'B : Scheme.{u} := X'V
  let _ : X'B.Over (Spec (.of B)) := ⟨(X'V ↘ pullback g V.1.ι) ≫ eS'.hom⟩
  have hWR_B : @HasWeilRestriction _ _ gB X'B ⟨(X'V ↘ pullback g V.1.ι) ≫ eS'.hom⟩ := by
    refine hasWeilRestriction_of_spec_openLocus_cover X'B fun {Y} t φ y ↦ ?_
    have hfin : ((pullback.fst t gB) ⁻¹' {y}).Finite :=
      (pullback.fst t gB).finite_preimage_singleton y
    let fstX := pullback.fst (X' ↘ S') (pullback.fst g V.1.ι)
    let φL : pullback t gB ⟶ X'B := φ.left
    let imgP : Set X' := fstX '' (φL '' ((pullback.fst t gB) ⁻¹' {y}))
    have himg_fin : imgP.Finite := (hfin.image φL).image fstX
    have himg_fib : imgP ⊆ ((X' ↘ S') ≫ g) ⁻¹' {V.1.ι (eV.inv (t y))} := by
      rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
      have hw : φL ≫ ((X'V ↘ pullback g V.1.ι) ≫ eS'.hom) = pullback.snd t gB := Over.w φ
      have h1 : (φL ≫ (X'V ↘ pullback g V.1.ι) ≫ gSpec) z = t y := by
        calc (φL ≫ (X'V ↘ pullback g V.1.ι) ≫ gSpec) z
          _ = (φL ≫ ((X'V ↘ pullback g V.1.ι) ≫ eS'.hom) ≫ gB) z := by simp [hgB_eq]
          _ = (pullback.snd t gB ≫ gB) z := by rw [← Category.assoc, hw]
          _ = (pullback.fst t gB ≫ t) z := by rw [pullback.condition]
          _ = t y := by simp [hz]
      have hcomp : fstX ≫ (X' ↘ S') ≫ g =
          (X'V ↘ pullback g V.1.ι) ≫ gV ≫ V.1.ι := by
        calc fstX ≫ (X' ↘ S') ≫ g
          _ = pullback.snd (X' ↘ S') (pullback.fst g V.1.ι) ≫ pullback.fst g V.1.ι ≫ g := by
              dsimp [fstX]; rw [← Category.assoc, pullback.condition, Category.assoc]
          _ = (X'V ↘ pullback g V.1.ι) ≫ gV ≫ V.1.ι := by
              change pullback.snd (X' ↘ S') (pullback.fst g V.1.ι) ≫
                  pullback.fst g V.1.ι ≫ g =
                pullback.snd (X' ↘ S') (pullback.fst g V.1.ι) ≫ pullback.snd g V.1.ι ≫ V.1.ι
              rw [pullback.condition]
      calc ((X' ↘ S') ≫ g) (fstX (φL z))
        _ = (fstX ≫ (X' ↘ S') ≫ g) (φL z) := rfl
        _ = ((X'V ↘ pullback g V.1.ι) ≫ gV ≫ V.1.ι) (φL z) := by rw [hcomp]
        _ = V.1.ι (eV.inv ((φL ≫ (X'V ↘ pullback g V.1.ι) ≫ gSpec) z)) := by simp [gSpec]
        _ = V.1.ι (eV.inv (t y)) := by rw [h1]
    obtain ⟨U₀, hU₀_aff, hU₀_sub⟩ := hfiber _ imgP himg_fin himg_fib
    obtain ⟨f₀, hf₀_le, hf₀_sub⟩ := exists_basicOpen_le_inf_of_finite (W := fstX.opensRange)
      hU₀_aff himg_fin hU₀_sub (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩)
    have hbasic_le : X'.basicOpen f₀ ≤ fstX.opensRange := fun x hx ↦ (hf₀_le hx).2
    let U'V : X'B.affineOpens :=
      ⟨fstX ⁻¹ᵁ X'.basicOpen f₀, (hU₀_aff.basicOpen f₀).preimage_of_isOpenImmersion fstX hbasic_le⟩
    refine ⟨U'V, ?_⟩
    let _ : (U'V.1 : Scheme.{u}).Over (Spec (.of B)) :=
      ⟨U'V.1.ι ≫ ((X'V ↘ pullback g V.1.ι) ≫ eS'.hom)⟩
    have _ : U'V.1.ι.IsOver (Spec (.of B)) := ⟨rfl⟩
    rw [mem_weilRestrictionOpenLocus_iff]
    intro z hz
    change φL z ∈ Set.range (U'V.1).ι
    rw [Scheme.Opens.range_ι]
    exact hf₀_sub ⟨φL z, ⟨z, hz, rfl⟩, rfl⟩
  exact @hasWeilRestriction_of_arrowIso _ _ _ _ gB gV eS'.symm eV.symm
    (by
      dsimp [gSpec] at hgB_eq
      rw [Iso.symm_hom, Iso.symm_hom, hgB_eq]
      simp)
    X'B X'V _ _ (Iso.refl X'V)
    (by
      rw [Iso.refl_hom, Category.id_comp]
      change (X'V ↘ pullback g V.1.ι) = ((X'V ↘ pullback g V.1.ι) ≫ eS'.hom) ≫ eS'.inv
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
    hWR_B

/-- Over a locally Noetherian base `S`, any finite flat morphism `g : S' ⟶ S` is automatically
locally of finite presentation, so `hasWeilRestriction_of_forall_finite_subset_affineOpen` applies
without an explicit `[LocallyOfFinitePresentation g]` assumption. -/
theorem hasWeilRestriction_of_forall_finite_subset_affineOpen_of_isLocallyNoetherian
    {S' S : Scheme.{u}} (g : S' ⟶ S) [IsLocallyNoetherian S] [IsFinite g] [Flat g]
    (X' : Scheme.{u}) [X'.Over S']
    (hfiber : ∀ (s : S) (P : Set X'), P.Finite → P ⊆ ((X' ↘ S') ≫ g) ⁻¹' {s} →
      ∃ U' : X'.Opens, IsAffineOpen U' ∧ P ⊆ U') :
    HasWeilRestriction g X' :=
  hasWeilRestriction_of_forall_finite_subset_affineOpen g X' hfiber

end BLRExistence

/-! ### 2. Homogeneous Prime Avoidance and Quasi-Projective Existence -/

section QuasiProjective

private theorem exists_pos_homogeneous_notMem {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Proj 𝒜) :
    ∃ (e : ℕ) (u : A), 0 < e ∧ u ∈ 𝒜 e ∧ u ∉ x.asHomogeneousIdeal := by
  classical
  by_contra! hall
  refine x.not_irrelevant_le fun z hz ↦ ?_
  rw [← DirectSum.sum_support_decompose 𝒜 z]
  refine Submodule.sum_mem x.asHomogeneousIdeal.toIdeal fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hz0 : DirectSum.decompose 𝒜 z 0 = 0 := by
      simpa using (HomogeneousIdeal.mem_irrelevant_iff 𝒜 z).1 hz
    simp [hz0]
  · exact hall i (DirectSum.decompose 𝒜 z i) hpos (SetLike.coe_mem _)

private theorem exists_homogeneous_mem_notMem_of_not_le {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {x y : Proj 𝒜}
    (hnot : ¬ (y.asHomogeneousIdeal.toIdeal ≤ x.asHomogeneousIdeal.toIdeal)) :
    ∃ (m : ℕ) (a : A), a ∈ 𝒜 m ∧ a ∈ y.asHomogeneousIdeal ∧ a ∉ x.asHomogeneousIdeal := by
  classical
  obtain ⟨z, hzy, hzx⟩ := Set.not_subset.1 hnot
  by_contra! hall
  apply hzx
  rw [← DirectSum.sum_support_decompose 𝒜 z]
  refine Submodule.sum_mem x.asHomogeneousIdeal.toIdeal fun m _ ↦ ?_
  exact hall m (DirectSum.decompose 𝒜 z m) (SetLike.coe_mem _)
    (y.asHomogeneousIdeal.isHomogeneous m hzy)

private theorem exists_pos_homogeneous_avoid_finset {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    ∀ (n : ℕ) (s : Finset (Proj 𝒜)), s.card = n →
      ∃ (d : ℕ) (f : A), 0 < d ∧ f ∈ 𝒜 d ∧ ∀ x ∈ s, f ∉ x.asHomogeneousIdeal
  | 0, s, hcard => by
      rw [Finset.card_eq_zero] at hcard; subst hcard
      exact ⟨1, 0, Nat.one_pos, zero_mem (𝒜 1), fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | n + 1, s, hcard => by
      classical
      have hs_ne : (s : Set (Proj 𝒜)).Nonempty :=
        Finset.coe_nonempty.2 (Finset.card_pos.1 (hcard ▸ Nat.succ_pos n))
      obtain ⟨x₀, hx₀s_min⟩ := s.finite_toSet.exists_minimalFor
        (fun x : Proj 𝒜 ↦ x.asHomogeneousIdeal.toIdeal) (s : Set (Proj 𝒜)) hs_ne
      have hx₀s : x₀ ∈ s := hx₀s_min.prop
      let t : Finset (Proj 𝒜) := s.erase x₀
      have ht_card : t.card = n := by
        rw [Finset.card_erase_of_mem hx₀s, hcard]; rfl
      obtain ⟨d, g, hd, hg_deg, hg_t⟩ := exists_pos_homogeneous_avoid_finset 𝒜 n t ht_card
      by_cases hgx₀ : g ∉ x₀.asHomogeneousIdeal
      · refine ⟨d, g, hd, hg_deg, fun x hx ↦ ?_⟩
        by_cases hxx₀ : x = x₀
        · rwa [hxx₀]
        · exact hg_t x (Finset.mem_erase.2 ⟨hxx₀, hx⟩)
      · push Not at hgx₀
        have ht_not_le : ∀ y ∈ t,
            ¬ (y.asHomogeneousIdeal.toIdeal ≤ x₀.asHomogeneousIdeal.toIdeal) := by
          intro y hyt hle
          have hy_ne : y ≠ x₀ := (Finset.mem_erase.1 hyt).1
          have hy_s : y ∈ (s : Set (Proj 𝒜)) := (Finset.mem_erase.1 hyt).2
          have hge : x₀.asHomogeneousIdeal.toIdeal ≤ y.asHomogeneousIdeal.toIdeal :=
            hx₀s_min.le_of_le hy_s hle
          have h_id : y.asHomogeneousIdeal = x₀.asHomogeneousIdeal :=
            HomogeneousIdeal.toIdeal_injective (le_antisymm hle hge)
          exact hy_ne (by cases y; cases x₀; simp only at h_id; subst h_id; rfl)
        choose m a ha_deg ha_in ha_out using fun y : t ↦
          exists_homogeneous_mem_notMem_of_not_le 𝒜 (ht_not_le y.1 y.2)
        obtain ⟨e₀, u₀, he₀, hu₀_deg, hu₀_out⟩ := exists_pos_homogeneous_notMem 𝒜 x₀
        let P : A := ∏ y : t, a y
        let M : ℕ := ∑ y : t, m y
        have hP_deg : P ∈ 𝒜 M :=
          SetLike.prod_mem_graded 𝒜 m a fun y _ ↦ ha_deg y
        have _ : x₀.asHomogeneousIdeal.toIdeal.IsPrime := x₀.isPrime
        have hP_out : P ∉ x₀.asHomogeneousIdeal.toIdeal := by
          by_contra hP_in
          obtain ⟨y, -, hy_in⟩ := Ideal.IsPrime.prod_mem_iff.1 hP_in
          exact ha_out y hy_in
        let E : ℕ := e₀ + M
        have hE_pos : 0 < E := Nat.add_pos_left he₀ M
        let h : A := u₀ * P
        have hh_deg : h ∈ 𝒜 E := SetLike.mul_mem_graded hu₀_deg hP_deg
        have hh_out : h ∉ x₀.asHomogeneousIdeal.toIdeal :=
          Ideal.IsPrime.mul_notMem x₀.isPrime hu₀_out hP_out
        have hh_in : ∀ y ∈ t, h ∈ y.asHomogeneousIdeal.toIdeal := by
          intro y hyt
          refine Ideal.mul_mem_left _ u₀ ?_
          obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ (⟨y, hyt⟩ : t))
          rw [show P = a ⟨y, hyt⟩ * k from hk]
          exact Ideal.mul_mem_right k _ (ha_in ⟨y, hyt⟩)
        refine ⟨d * E, g ^ E + h ^ d, Nat.mul_pos hd hE_pos, ?_, fun x hx ↦ ?_⟩
        · have hgE : g ^ E ∈ 𝒜 (d * E) := by
            simpa [smul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded E hg_deg
          have hhd : h ^ d ∈ 𝒜 (d * E) := by
            simpa [smul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded d hh_deg
          exact add_mem hgE hhd
        · by_cases hxx₀ : x = x₀
          · subst hxx₀
            intro hsum
            have hgE_in : g ^ E ∈ x.asHomogeneousIdeal.toIdeal :=
              Ideal.pow_mem_of_mem _ hgx₀ E hE_pos
            have hhd_in : h ^ d ∈ x.asHomogeneousIdeal.toIdeal :=
              (Submodule.add_mem_iff_right _ hgE_in).1 hsum
            exact hh_out (x.isPrime.mem_of_pow_mem d hhd_in)
          · have hxt : x ∈ t := Finset.mem_erase.2 ⟨hxx₀, hx⟩
            intro hsum
            have hhd_in : h ^ d ∈ x.asHomogeneousIdeal.toIdeal :=
              Ideal.pow_mem_of_mem _ (hh_in x hxt) d hd
            have hgE_in : g ^ E ∈ x.asHomogeneousIdeal.toIdeal :=
              (Submodule.add_mem_iff_left _ hhd_in).1 hsum
            exact hg_t x hxt (x.isPrime.mem_of_pow_mem E hgE_in)

/-- **Homogeneous prime avoidance on `Proj 𝒜`.** Every finite subset of `Proj 𝒜` is contained in a
standard affine open `Proj.basicOpen 𝒜 f` for a homogeneous element `f` of positive degree. -/
theorem Proj.exists_isAffineOpen_subset_of_finite {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {P : Set (Proj 𝒜)} (hP : P.Finite) :
    ∃ U : (Proj 𝒜).Opens, IsAffineOpen U ∧ P ⊆ U := by
  obtain ⟨d, f, hd, hf_deg, hf_avoid⟩ :=
    exists_pos_homogeneous_avoid_finset 𝒜 hP.toFinset.card hP.toFinset rfl
  refine ⟨Proj.basicOpen 𝒜 f, Proj.isAffineOpen_basicOpen 𝒜 f hf_deg hd, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, Proj.mem_basicOpen]
  exact hf_avoid x (hP.mem_toFinset.2 hx)

/-- **Descent of finite-set affine containment along locally closed immersions.** -/
theorem exists_isAffineOpen_subset_of_isImmersion {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]
    {P : Set X} (hP : P.Finite) {V : Y.Opens} (hV : IsAffineOpen V) (hPV : i '' P ⊆ V) :
    ∃ U : X.Opens, IsAffineOpen U ∧ P ⊆ U := by
  have hP_cob : i '' P ⊆ (i.coborderRange : Set Y) := by
    rintro _ ⟨x, -, rfl⟩
    exact subset_coborder ⟨x, rfl⟩
  obtain ⟨f, hf_le, hf_sub⟩ := exists_basicOpen_le_inf_of_finite hV (hP.image i) hPV hP_cob
  have hf_cob : Y.basicOpen f ≤ i.coborderRange.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact hf_le.trans inf_le_right
  have hU_cob : IsAffineOpen (i.coborderRange.ι ⁻¹ᵁ Y.basicOpen f) :=
    (hV.basicOpen f).preimage_of_isOpenImmersion i.coborderRange.ι hf_cob
  have hU_X : IsAffineOpen (i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ Y.basicOpen f)) :=
    hU_cob.preimage i.liftCoborder
  refine ⟨i ⁻¹ᵁ Y.basicOpen f, ?_, fun x hx ↦ hf_sub ⟨x, hx, rfl⟩⟩
  have heq : i.liftCoborder ⁻¹ᵁ (i.coborderRange.ι ⁻¹ᵁ Y.basicOpen f) = i ⁻¹ᵁ Y.basicOpen f := by
    rw [← Scheme.Hom.comp_preimage, i.liftCoborder_ι]
  rwa [← heq]

/-- **Quasi-projective finite-set affine-open containment.**
Let `g : S' ⟶ S` be an affine morphism (for instance, finite) and let `X'` be a quasi-projective
`S'`-scheme (`IsQuasiProjective (X' ↘ S')`). Then every finite subset `P ⊆ X'` mapping to a single
point `s ∈ S` is contained in an affine open subscheme of `X'`. -/
theorem exists_affineOpen_containing_finite_of_isQuasiProjective {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsAffineHom g] (X' : Scheme.{u}) [X'.Over S'] [IsQuasiProjective (X' ↘ S')]
    (s : S) {P : Set X'} (hP : P.Finite) (hPs : P ⊆ ((X' ↘ S') ≫ g) ⁻¹' {s}) :
    ∃ U' : X'.Opens, IsAffineOpen U' ∧ P ⊆ U' := by
  obtain ⟨U_S, hUS_aff, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  have hUS'_aff : IsAffineOpen (g ⁻¹ᵁ U_S) := hUS_aff.preimage g
  let R : Type u := Γ(S', g ⁻¹ᵁ U_S)
  let jS' : Spec (.of R) ⟶ S' :=
    (Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(S', g ⁻¹ᵁ U_S))).op).inv ≫
      hUS'_aff.fromSpec
  have _ : IsOpenImmersion jS' := IsOpenImmersion.comp _ _
  have hjS'_range : Set.range jS' = (g ⁻¹ᵁ U_S : Set S') := by
    have hj_surj : Function.Surjective
        (Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(S', g ⁻¹ᵁ U_S))).op).inv :=
      (TopCat.epi_iff_surjective _).mp inferInstance
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr hj_surj,
      Set.image_univ, hUS'_aff.range_fromSpec]
  let X'R := pullback (X' ↘ S') jS'
  let fstX : X'R ⟶ X' := pullback.fst (X' ↘ S') jS'
  let pR : X'R ⟶ Spec (.of R) := pullback.snd (X' ↘ S') jS'
  have _ : IsQuasiProjective pR := IsQuasiProjective.pullback_snd_of_isOpenImmersion (X' ↘ S') jS'
  obtain ⟨Y, jY, pY, hjY_open, _, _, _, hpY_proj, hfac⟩ :=
    (isQuasiProjective_iff_exists_isOpenImmersion_isProjective pR).1 inferInstance
  obtain ⟨M, _, _, _, iM, hiM_closed, _⟩ :=
    (isProjective_iff_exists_proj_symmetricAlgebra pY).1 hpY_proj
  have _ : IsOpenImmersion jY := hjY_open
  have _ : IsClosedImmersion iM := hiM_closed
  let ιProj : X'R ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) := jY ≫ iM
  have _ : IsImmersion ιProj := IsImmersion.comp jY iM
  have hP_fstRange : P ⊆ Set.range fstX := by
    intro x hx
    rw [IsOpenImmersion.range_pullbackFst]
    change x ∈ (X' ↘ S') ⁻¹' Set.range jS'
    rw [hjS'_range]
    change g ((X' ↘ S') x) ∈ U_S
    have hxs : ((X' ↘ S') ≫ g) x = s := by simpa using hPs hx
    change ((X' ↘ S') ≫ g) x ∈ U_S
    rwa [hxs]
  let PR : Set X'R := fstX ⁻¹' P
  have hPR_fin : PR.Finite := hP.preimage fstX.isOpenEmbedding.injective.injOn
  obtain ⟨VProj, hVProj_aff, hPR_V⟩ :=
    Proj.exists_isAffineOpen_subset_of_finite
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (hPR_fin.image ιProj)
  obtain ⟨UR, hUR_aff, hPR_UR⟩ :=
    exists_isAffineOpen_subset_of_isImmersion ιProj hPR_fin hVProj_aff hPR_V
  refine ⟨fstX ''ᵁ UR, hUR_aff.image_of_isOpenImmersion fstX, fun x hx ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hP_fstRange hx
  exact ⟨z, hPR_UR hx, rfl⟩

/-- **Existence of Weil restrictions for quasi-projective schemes.**
Let `g : S' ⟶ S` be finite, flat, and locally of finite presentation, and let `X'` be a
quasi-projective `S'`-scheme (`IsQuasiProjective (X' ↘ S')`). Then `HasWeilRestriction g X'`
holds. -/
theorem hasWeilRestriction_of_isQuasiProjective {S' S : Scheme.{u}} (g : S' ⟶ S) [IsFinite g]
    [Flat g] [LocallyOfFinitePresentation g] (X' : Scheme.{u}) [X'.Over S']
    [IsQuasiProjective (X' ↘ S')] :
    HasWeilRestriction g X' :=
  hasWeilRestriction_of_forall_finite_subset_affineOpen g X' fun s _ hP hPs ↦
    exists_affineOpen_containing_finite_of_isQuasiProjective g X' s hP hPs

/-- **Noetherian convenience corollary for quasi-projective Weil restrictions.**
Over a locally Noetherian base `S`, any finite flat morphism `g : S' ⟶ S` admits Weil restrictions
of all quasi-projective `S'`-schemes. -/
theorem hasWeilRestriction_of_isQuasiProjective_of_isLocallyNoetherian {S' S : Scheme.{u}}
    (g : S' ⟶ S) [IsLocallyNoetherian S] [IsFinite g] [Flat g] (X' : Scheme.{u}) [X'.Over S']
    [IsQuasiProjective (X' ↘ S')] :
    HasWeilRestriction g X' :=
  hasWeilRestriction_of_isQuasiProjective g X'

end QuasiProjective

/-! ### 3. Relative Representability and Permanence of Closed Immersions -/

section ClosedImmersions

/-- **Closed subschemes of `S'` have closed-subscheme Weil restrictions in `S`.**
Let `g : S' ⟶ S` be finite, flat, and locally of finite presentation, and let `Z'` be an
`S'`-scheme whose structure morphism `Z' ↘ S'` is a closed immersion. Then `Z'` admits a Weil
restriction along `g`, and the structure morphism `weilRestriction g Z' ↘ S` is a closed
immersion. -/
theorem hasWeilRestriction_and_isClosedImmersion_of_codomain_self {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] (Z' : Scheme.{u}) [Z'.Over S']
    [IsClosedImmersion (Z' ↘ S')] :
    HasWeilRestriction g Z' ∧
      ∀ [HasWeilRestriction g Z'], IsClosedImmersion (weilRestriction g Z' ↘ S) := by
  have hWR : HasWeilRestriction g Z' := by
    have _ : IsProjective (Z' ↘ S') := isProjective_of_isClosedImmersion (Z' ↘ S')
    have _ : IsQuasiProjective (Z' ↘ S') := isQuasiProjective_of_isProjective (Z' ↘ S')
    exact hasWeilRestriction_of_isQuasiProjective g Z'
  refine ⟨hWR, fun {hWR'} ↦ ?_⟩
  let 𝒰 : S.OpenCover :=
    S.openCoverOfIsOpenCover (fun U : S.affineOpens ↦ U.1) (iSup_affineOpens_eq_top S)
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) 𝒰]
  intro U'
  let U : S.affineOpens := U'
  let A : Type u := Γ(S, U.1)
  let eU : (U.1 : Scheme.{u}) ≅ Spec (.of A) :=
    U.2.isoSpec ≪≫ Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(S, U.1))).op
  let gU : pullback g U.1.ι ⟶ (U.1 : Scheme.{u}) := pullback.snd g U.1.ι
  let gSpec := gU ≫ eU.hom
  have _ : IsAffine (pullback g U.1.ι) := isAffine_of_isAffineHom gSpec
  let B : Type u := Γ(pullback g U.1.ι, ⊤)
  let eS' : pullback g U.1.ι ≅ Spec (.of B) :=
    (pullback g U.1.ι).isoSpec ≪≫
      Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(pullback g U.1.ι, ⊤))).op
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (eS'.inv ≫ gSpec)
  let _ : Algebra A B := ψ.hom.toAlgebra
  have hψeq : CommRingCat.ofHom (algebraMap A B) = ψ := CommRingCat.hom_ext rfl
  let gB : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hgB_eq : gB = eS'.inv ≫ gSpec := by dsimp [gB]; rw [hψeq, hψ]
  have _ : IsFinite gB := by rw [hgB_eq]; infer_instance
  have _ : Flat gB := by rw [hgB_eq]; infer_instance
  have _ : LocallyOfFinitePresentation gB := by rw [hgB_eq]; infer_instance
  have _ : Module.Finite A B := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp ‹_›)
  have _ : Algebra.FinitePresentation A B :=
    RingHom.finitePresentation_algebraMap.mp ((LocallyOfFinitePresentation.SpecMap_iff _).mp ‹_›)
  have _ : Module.Flat A B :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp ‹_›)
  have _ : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  have _ : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  let ZU := pullback (Z' ↘ S') (pullback.fst g U.1.ι)
  have _ : IsClosedImmersion (ZU ↘ pullback g U.1.ι) :=
    inferInstanceAs (IsClosedImmersion (pullback.snd (Z' ↘ S') (pullback.fst g U.1.ι)))
  let zToB : ZU ⟶ Spec (.of B) := (ZU ↘ pullback g U.1.ι) ≫ eS'.hom
  have _ : IsClosedImmersion zToB := IsClosedImmersion.comp _ eS'.hom
  obtain ⟨I, eZ, hZ_fac⟩ := IsClosedImmersion.Spec_iff.1 ‹IsClosedImmersion zToB›
  let D : Type u := B ⧸ I
  have hsurj : Function.Surjective (algebraMap B D) := Ideal.Quotient.mk_surjective
  have hWR_surj : Function.Surjective (algebraMap A (GeneralWeilRestriction A B D)) :=
    GeneralWeilRestriction.algebraMap_surjective_of_surjective A B D hsurj
  have hclosed_spec :
      IsClosedImmersion (Spec (.of (GeneralWeilRestriction A B D)) ↘ Spec (.of A)) := by
    rw [specOverSpec_over]
    exact IsClosedImmersion.spec_of_surjective _ hWR_surj
  have heZ_over : eZ.hom ≫ (Spec (.of D) ↘ Spec (.of B)) =
      (ZU ↘ pullback g U.1.ι) ≫ eS'.hom := by
    rw [specOverSpec_over]
    exact hZ_fac.symm
  have _ : HasWeilRestriction gU ZU := hasWeilRestriction_baseChange g U.1.ι Z'
  let eBC : weilRestriction gU ZU ≅ pullback (weilRestriction g Z' ↘ S) U.1.ι :=
    weilRestrictionBaseChangeIso g U.1.ι Z'
  let eArr : weilRestriction gU ZU ≅ weilRestriction gB (Spec (.of D)) :=
    weilRestrictionArrowIso gU gB eS' eU (by rw [hgB_eq, Iso.hom_inv_id_assoc])
      ZU (Spec (.of D)) eZ heZ_over
  let eSpec := weilRestrictionSpecIso A B D
  let eTop : Spec (.of (GeneralWeilRestriction A B D)) ≅
      pullback (weilRestriction g Z' ↘ S) U.1.ι :=
    eSpec.symm ≪≫ eArr.symm ≪≫ eBC
  have heTop :
      eTop.hom ≫ pullback.snd (weilRestriction g Z' ↘ S) U.1.ι =
        (Spec (.of (GeneralWeilRestriction A B D)) ↘ Spec (.of A)) ≫ eU.inv := by
    dsimp [eTop]
    rw [Category.assoc, Category.assoc, weilRestrictionBaseChangeIso_hom_snd]
    have heArr_over :
        eArr.inv ≫ (weilRestriction gU ZU ↘ (U.1 : Scheme.{u})) ≫ eU.hom =
          weilRestriction gB (Spec (.of D)) ↘ Spec (.of A) := by
      have h2 := weilRestrictionArrowIso_hom_over gU gB eS' eU
        (by rw [hgB_eq, Iso.hom_inv_id_assoc]) ZU (Spec (.of D)) eZ heZ_over
      rw [← h2, Iso.inv_hom_id_assoc]
    rw [← Category.assoc _ _ eU.hom, ← Iso.eq_comp_inv eU] at heArr_over
    rw [heArr_over, ← Category.assoc eSpec.inv, weilRestrictionSpecIso_inv_over]
  let arrowIso :
      Arrow.mk (Spec (.of (GeneralWeilRestriction A B D)) ↘ Spec (.of A)) ≅
        Arrow.mk (𝒰.pullbackHom (weilRestriction g Z' ↘ S) U') :=
    Arrow.isoMk eTop eU.symm (by dsimp [𝒰, Scheme.Cover.pullbackHom]; exact heTop)
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion) arrowIso).1 hclosed_spec

private theorem isPullback_of_presheaf_yoneda {C : Type (u + 1)} [LargeCategory C]
    {W Y : C} {P₁ P₂ : Cᵒᵖ ⥤ Type u} {f : yoneda.obj W ⟶ P₁} {g : W ⟶ Y}
    {fst : P₁ ⟶ P₂} {snd : yoneda.obj Y ⟶ P₂}
    (hcomm : f ≫ fst = yoneda.map g ≫ snd)
    (huniq : ∀ {Z : C} (a : yoneda.obj Z ⟶ P₁) (b : Z ⟶ Y),
      a ≫ fst = yoneda.map b ≫ snd →
      ∃! l : Z ⟶ W, yoneda.map l ≫ f = a ∧ l ≫ g = b) :
    IsPullback f (yoneda.map g) fst snd := by
  have hsq (s : PullbackCone fst snd) (Z : C) (q : s.pt.obj (op Z)) :
      ∃! l : Z ⟶ W, yoneda.map l ≫ f = yonedaEquiv.symm q ≫ s.fst ∧
        l ≫ g = s.snd.app (op Z) q := by
    apply huniq
    have hnat {Y' : C} (k : s.pt ⟶ yoneda.obj Y') :
        yoneda.map (k.app (op Z) q) = yonedaEquiv.symm q ≫ k := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
      exact congrArg (k.app (op Z)) (yonedaEquiv.apply_symm_apply q).symm
    rw [Category.assoc, s.condition, ← Category.assoc, ← hnat s.snd]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
    (fun s ↦ {
      app := fun ⟨Z⟩ ↦ TypeCat.ofHom fun q ↦ (hsq s Z q).choose
      naturality := fun {Z Z'} u ↦ by
        cases Z; cases Z'
        ext q
        have hsymm : yonedaEquiv.symm (s.pt.map u q) =
            yoneda.map u.unop ≫ yonedaEquiv.symm q := by
          apply yonedaEquiv.injective
          rw [← yonedaEquiv_naturality', yonedaEquiv.apply_symm_apply,
            yonedaEquiv.apply_symm_apply]
        have hnat₂ : s.snd.app _ (s.pt.map u q) = u.unop ≫ s.snd.app _ q := by
          simp [yoneda_obj_map]
        refine (hsq s _ (s.pt.map u q)).unique (hsq s _ (s.pt.map u q)).choose_spec.1
          ⟨by
            change yoneda.map (u.unop ≫ (hsq s _ q).choose) ≫ f =
              yonedaEquiv.symm (s.pt.map u q) ≫ s.fst
            rw [yoneda.map_comp, Category.assoc, (hsq s _ q).choose_spec.1.1,
              ← Category.assoc, hsymm],
           by
            change (u.unop ≫ (hsq s _ q).choose) ≫ g = s.snd.app _ (s.pt.map u q)
            rw [Category.assoc, (hsq s _ q).choose_spec.1.2, ← hnat₂]⟩ })
    (fun s ↦ by
      ext ⟨Z⟩ q
      have h1 : (yoneda.map ((hsq s Z q).choose) ≫ f).app (op Z) (𝟙 Z) =
          (yonedaEquiv.symm q ≫ s.fst).app (op Z) (𝟙 Z) :=
        congrArg (fun k : yoneda.obj Z ⟶ P₁ ↦ k.app (op Z) (𝟙 Z))
          (hsq s Z q).choose_spec.1.1
      simpa [yonedaEquiv] using h1)
    (fun s ↦ by ext ⟨Z⟩ q; exact (hsq s Z q).choose_spec.1.2)
    (fun s m hm₁ hm₂ ↦ by
      ext ⟨Z⟩ q
      refine (hsq s Z q).unique ⟨?_, ?_⟩ (hsq s Z q).choose_spec.1
      · have hm : yoneda.map (m.app (op Z) q) = yonedaEquiv.symm q ≫ m := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
          exact congrArg (m.app (op Z)) (yonedaEquiv.apply_symm_apply q).symm
        exact (congrArg (· ≫ f) hm).trans (by rw [Category.assoc, hm₁])
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ (op Z)) q))

/-- **Relative representability of closed immersions by `weilRestrictionPresheafMap`.**
For any closed immersion `i' : X₁' ⟶ X₂'` over `S'` along finite, flat, locally finitely presented
`g : S' ⟶ S`, the induced presheaf morphism `weilRestrictionPresheafMap g i'` on `(Over S)ᵒᵖ ⥤
Type u` is relatively representable by closed immersions on `Over S`. -/
theorem presheafClosedImmersion_weilRestrictionPresheafMap {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    (i' : X₁' ⟶ X₂') [Scheme.Hom.IsOver i' S'] [IsClosedImmersion i'] :
    (MorphismProperty.inverseImage (@IsClosedImmersion) (Over.forget S)).presheaf
      (weilRestrictionPresheafMap g i') := by
  have _ : (MorphismProperty.inverseImage (@IsClosedImmersion) (Over.forget S)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage (@IsClosedImmersion) (Over.forget S)
  apply MorphismProperty.relative.of_exists
  intro T φ₀
  let φ : (Over.pullback g).obj T ⟶ X₂'.asOver S' := yonedaEquiv φ₀
  let φL : pullback T.hom g ⟶ X₂' := φ.left
  have hφL : φL ≫ (X₂' ↘ S') = pullback.snd T.hom g := Over.w φ
  let T' : Scheme.{u} := pullback T.hom g
  let gT : T' ⟶ T.left := pullback.fst T.hom g
  let Z' : Scheme.{u} := pullback φL i'
  let _ : Z'.Over T' := ⟨pullback.fst φL i'⟩
  have _ : IsClosedImmersion (Z' ↘ T') :=
    show IsClosedImmersion (pullback.fst φL i') from inferInstance
  obtain ⟨hWR_Z, hClosed_Z⟩ := hasWeilRestriction_and_isClosedImmersion_of_codomain_self gT Z'
  let _ : HasWeilRestriction gT Z' := hWR_Z
  have _ : IsClosedImmersion (weilRestriction gT Z' ↘ T.left) := hClosed_Z
  let C : Over S := Over.mk ((weilRestriction gT Z' ↘ T.left) ≫ T.hom)
  let sndC : C ⟶ T := Over.homMk (weilRestriction gT Z' ↘ T.left) rfl
  let εZ : pullback (weilRestriction gT Z' ↘ T.left) gT ⟶ Z' := weilRestrictionCounit gT Z'
  let ePullC : pullback C.hom g ≅ pullback (weilRestriction gT Z' ↘ T.left) gT :=
    { hom := pullback.lift (pullback.fst C.hom g)
        (pullback.lift (pullback.fst C.hom g ≫ (weilRestriction gT Z' ↘ T.left))
          (pullback.snd C.hom g) (by rw [Category.assoc]; exact pullback.condition))
        (pullback.lift_fst _ _ _).symm
      inv := pullback.lift
        (pullback.fst (weilRestriction gT Z' ↘ T.left) gT)
        (pullback.snd (weilRestriction gT Z' ↘ T.left) gT ≫ pullback.snd T.hom g)
        (by
          dsimp [C]
          rw [← Category.assoc, pullback.condition, Category.assoc]
          dsimp [gT]
          rw [Category.assoc, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext <;> simp [gT, ← pullback.condition] }
  have hfstL_over : (ePullC.hom ≫ εZ ≫ pullback.snd φL i') ≫ (X₁' ↘ S') =
      pullback.snd C.hom g := by
    have hεZ : εZ ≫ pullback.fst φL i' = pullback.snd (weilRestriction gT Z' ↘ T.left) gT :=
      comp_over εZ T'
    rw [Category.assoc, Category.assoc, ← comp_over i' S', ← Category.assoc (pullback.snd φL i'),
      ← pullback.condition, Category.assoc, ← Category.assoc εZ, hεZ, hφL]
    dsimp [ePullC]
    rw [pullback.lift_snd_assoc, pullback.lift_snd]
  let fst₀Val : (weilRestrictionPresheaf g X₁').obj (op C) :=
    Over.homMk (ePullC.hom ≫ εZ ≫ pullback.snd φL i') hfstL_over
  have hfst₀L : fst₀Val.left = ePullC.hom ≫ εZ ≫ pullback.snd φL i' := rfl
  let fst₀ : yoneda.obj C ⟶ weilRestrictionPresheaf g X₁' := yonedaEquiv.symm fst₀Val
  have hcomm : fst₀ ≫ weilRestrictionPresheafMap g i' = yoneda.map sndC ≫ φ₀ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, ← yonedaEquiv_naturality φ₀ sndC]
    have hfst₀ : yonedaEquiv fst₀ = fst₀Val := yonedaEquiv.apply_symm_apply fst₀Val
    rw [hfst₀]
    apply Over.OverMorphism.ext
    have h_eq : (ePullC.hom ≫ εZ ≫ pullback.snd φL i') ≫ i' =
        (((Over.pullback g).map sndC).left : pullback C.hom g ⟶ pullback T.hom g) ≫ φL := by
      have hεZ : εZ ≫ pullback.fst φL i' =
          pullback.snd (weilRestriction gT Z' ↘ T.left) gT := comp_over εZ T'
      have hlhs :
          ePullC.hom ≫ pullback.snd (weilRestriction gT Z' ↘ T.left) gT =
            ((Over.pullback g).map sndC).left := by
        apply pullback.hom_ext <;> simp [ePullC, sndC, C]
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc εZ, hεZ,
        ← Category.assoc, hlhs]
    exact h_eq
  refine ⟨C, fst₀, sndC, ?_, ‹IsClosedImmersion (weilRestriction gT Z' ↘ T.left)›⟩
  refine isPullback_of_presheaf_yoneda hcomm ?_
  intro Q a b hab
  let α : (Over.pullback g).obj Q ⟶ X₁'.asOver S' := yonedaEquiv a
  let αL : pullback Q.hom g ⟶ X₁' := α.left
  have hab_eq : αL ≫ i' = ((Over.pullback g).map b).left ≫ φL := by
    have h1 := congrArg (fun k : yoneda.obj Q ⟶ weilRestrictionPresheaf g X₂' ↦
      (yonedaEquiv k).left) hab
    rw [yonedaEquiv_comp, ← yonedaEquiv_naturality φ₀ b] at h1
    exact h1
  let _ : Q.left.Over T.left := ⟨b.left⟩
  have hQ_over : (Q.left ↘ T.left) = b.left := rfl
  let ePullQ : pullback (Q.left ↘ T.left) gT ≅ pullback Q.hom g :=
    { hom := pullback.lift (pullback.fst (Q.left ↘ T.left) gT)
        (pullback.snd (Q.left ↘ T.left) gT ≫ pullback.snd T.hom g)
        (by
          dsimp [gT]
          rw [← Over.w b, ← hQ_over, ← Category.assoc, pullback.condition, Category.assoc,
            Category.assoc, pullback.condition (f := T.hom)])
      inv := pullback.lift (pullback.fst Q.hom g)
        (pullback.lift (pullback.fst Q.hom g ≫ (Q.left ↘ T.left)) (pullback.snd Q.hom g)
          (by rw [Category.assoc, hQ_over, Over.w b]; exact pullback.condition))
        (by dsimp [gT]; rw [pullback.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext <;> simp [gT, ← pullback.condition]
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hQ_map :
      ePullQ.hom ≫ ((Over.pullback g).map b).left = pullback.snd (Q.left ↘ T.left) gT := by
    apply pullback.hom_ext
    · simp [ePullQ, gT, Over.pullback, ← hQ_over, pullback.condition]
    · simp [ePullQ, Over.pullback]
  let _ : (pullback (Q.left ↘ T.left) gT).Over T' := ⟨pullback.snd (Q.left ↘ T.left) gT⟩
  let zLift : pullback (Q.left ↘ T.left) gT ⟶ Z' :=
    pullback.lift (pullback.snd (Q.left ↘ T.left) gT) (ePullQ.hom ≫ αL)
      (by rw [Category.assoc, hab_eq, ← Category.assoc, hQ_map])
  have _ : zLift.IsOver T' := ⟨pullback.lift_fst _ _ _⟩
  let lL : Q.left ⟶ weilRestriction gT Z' := weilRestrictionLift gT zLift
  have hlL_over_T : lL ≫ (weilRestriction gT Z' ↘ T.left) = b.left := comp_over lL T.left
  let l : Q ⟶ C := Over.homMk lL (by dsimp [C]; rw [← Category.assoc, hlL_over_T, Over.w b])
  have hl_snd : l ≫ sndC = b := Over.OverMorphism.ext hlL_over_T
  have hmap_gen {m : Q ⟶ C} (hm : m ≫ sndC = b) :
      (((Over.pullback g).map m).left : pullback Q.hom g ⟶ pullback C.hom g) ≫ ePullC.hom =
        ePullQ.inv ≫
          pullback.map (Q.left ↘ T.left) gT (weilRestriction gT Z' ↘ T.left) gT m.left
            (𝟙 T') (𝟙 T.left) (by
              have hmT : m.left ≫ (weilRestriction gT Z' ↘ T.left) = b.left :=
                congrArg CommaMorphism.left hm
              rw [hmT, hQ_over, Category.comp_id])
            (by simp) := by
    have hmT : m.left ≫ (weilRestriction gT Z' ↘ T.left) = b.left :=
      congrArg CommaMorphism.left hm
    apply pullback.hom_ext
    · simp [ePullC, ePullQ]
    · apply pullback.hom_ext
      · dsimp [ePullC, ePullQ, gT, Over.pullback, pullback.map]
        simp only [Over.homMk_left, Category.id_comp, pullback.lift_fst_assoc,
          pullback.lift_snd_assoc, pullback.lift_fst, Category.assoc]
        dsimp [gT] at hmT
        rw [hmT, hQ_over]
      · dsimp [ePullC, ePullQ, gT, Over.pullback, pullback.map]
        simp
  have hl_fst : yoneda.map l ≫ fst₀ = a := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality fst₀ l]
    have hfst₀ : yonedaEquiv fst₀ = fst₀Val := yonedaEquiv.apply_symm_apply fst₀Val
    rw [hfst₀]
    apply Over.OverMorphism.ext
    have h1 := congrArg (· ≫ (εZ ≫ pullback.snd φL i')) (hmap_gen hl_snd)
    rw [Category.assoc] at h1
    refine h1.trans ?_
    rw [Category.assoc ePullQ.inv, ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _)]
    have hl_eq : l.left = lL := rfl
    simp_rw [hl_eq]
    rw [pullback_map_weilRestrictionLift_counit gT zLift]
    dsimp [zLift]
    rw [pullback.lift_snd, Iso.inv_hom_id_assoc]
  refine ⟨l, ⟨hl_fst, hl_snd⟩, fun l' ⟨hl'_fst, hl'_snd⟩ ↦ Over.OverMorphism.ext ?_⟩
  let l'L : Q.left ⟶ weilRestriction gT Z' := l'.left
  have hl'L_over_T : l'L.IsOver T.left := ⟨congrArg CommaMorphism.left hl'_snd⟩
  have hlL_isOver_T : lL.IsOver T.left := ⟨hlL_over_T⟩
  change l'L = lL
  apply weilRestriction_hom_ext (g := gT) (X' := Z') (f₁ := l'L) (f₂ := lL)
  have hfst_eq : yonedaEquiv (yoneda.map l' ≫ fst₀) = yonedaEquiv (yoneda.map l ≫ fst₀) :=
    congrArg yonedaEquiv (hl'_fst.trans hl_fst.symm)
  rw [← yonedaEquiv_naturality fst₀ l', ← yonedaEquiv_naturality fst₀ l] at hfst_eq
  have hfst₀ : yonedaEquiv fst₀ = fst₀Val := yonedaEquiv.apply_symm_apply fst₀Val
  rw [hfst₀] at hfst_eq
  have hleft_eq := congrArg CommaMorphism.left hfst_eq
  have hleft_eq' :
      ((((Over.pullback g).map l').left : pullback Q.hom g ⟶ pullback C.hom g) ≫
        ePullC.hom ≫ εZ ≫ pullback.snd φL i') =
      ((((Over.pullback g).map l).left : pullback Q.hom g ⟶ pullback C.hom g) ≫
        ePullC.hom ≫ εZ ≫ pullback.snd φL i') := hleft_eq
  have h1 := congrArg (· ≫ (εZ ≫ pullback.snd φL i')) (hmap_gen hl'_snd)
  have h2 := congrArg (· ≫ (εZ ≫ pullback.snd φL i')) (hmap_gen hl_snd)
  rw [Category.assoc] at h1 h2
  have h3 := (h1.symm.trans hleft_eq').trans h2
  rw [Category.assoc ePullQ.inv, Category.assoc ePullQ.inv] at h3
  have hsnd_eq := congrArg (ePullQ.hom ≫ ·) h3
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at hsnd_eq
  have hεZ : εZ ≫ pullback.fst φL i' = pullback.snd (weilRestriction gT Z' ↘ T.left) gT :=
    comp_over εZ T'
  apply pullback.hom_ext
  · simp only [Category.assoc]
    change _ ≫ εZ ≫ pullback.fst φL i' = _ ≫ εZ ≫ pullback.fst φL i'
    rw [hεZ, pullback.lift_snd, Category.comp_id, pullback.lift_snd, Category.comp_id]
  · change _ ≫ εZ ≫ pullback.snd φL i' = _ ≫ εZ ≫ pullback.snd φL i'
    exact hsnd_eq

/-- **Existence of Weil restrictions of closed subschemes.**
If `X₂'` admits a Weil restriction along finite, flat, locally finitely presented `g : S' ⟶ S` and
`i' : X₁' ⟶ X₂'` is a closed immersion over `S'`, then `X₁'` admits a Weil restriction along `g`. -/
theorem hasWeilRestriction_of_isClosedImmersion {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    (i' : X₁' ⟶ X₂') [Scheme.Hom.IsOver i' S'] [IsClosedImmersion i']
    [HasWeilRestriction g X₂'] :
    HasWeilRestriction g X₁' := by
  have hrel := presheafClosedImmersion_weilRestrictionPresheafMap g i'
  let e₂ : yoneda.obj ((weilRestriction g X₂').asOver S) ≅ weilRestrictionPresheaf g X₂' :=
    weilRestrictionIso g X₂'
  let C : Over S := hrel.rep.pullback e₂.hom
  let fst : yoneda.obj C ⟶ weilRestrictionPresheaf g X₁' := hrel.rep.fst e₂.hom
  let snd : C ⟶ (weilRestriction g X₂').asOver S := hrel.rep.snd e₂.hom
  have hpb : IsPullback fst (yoneda.map snd) (weilRestrictionPresheafMap g i') e₂.hom :=
    hrel.rep.isPullback e₂.hom
  have _ : IsIso fst := hpb.flip.isIso_snd_of_isIso
  exact (hasWeilRestriction_iff_isRepresentable g X₁').2
    ⟨C, ⟨Functor.representableByEquiv.symm (asIso fst)⟩⟩

/-- **Closed immersions are preserved by `weilRestrictionMap` (BLR §7.6, Proposition 2(ii)).** -/
instance isClosedImmersion_weilRestrictionMap {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    (i' : X₁' ⟶ X₂') [Scheme.Hom.IsOver i' S'] [IsClosedImmersion i']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂'] :
    IsClosedImmersion (weilRestrictionMap g i') := by
  have hrel := presheafClosedImmersion_weilRestrictionPresheafMap g i'
  let e₁ : yoneda.obj ((weilRestriction g X₁').asOver S) ≅ weilRestrictionPresheaf g X₁' :=
    weilRestrictionIso g X₁'
  let e₂ : yoneda.obj ((weilRestriction g X₂').asOver S) ≅ weilRestrictionPresheaf g X₂' :=
    weilRestrictionIso g X₂'
  have hcomm :
      e₁.hom ≫ weilRestrictionPresheafMap g i' =
        yoneda.map ((weilRestrictionMap g i').asOver S) ≫ e₂.hom := by
    ext ⟨T⟩ u
    change (weilRestrictionPresheafMap g i').app (op T)
        ((weilRestrictionIso g X₁').hom.app (op T) u) =
      (weilRestrictionIso g X₂').hom.app (op T) (u ≫ (weilRestrictionMap g i').asOver S)
    rw [weilRestrictionIso_hom_app, weilRestrictionIso_hom_app]
    exact (weilRestrictionOverHomEquiv_comp_map g i' u).symm
  have hpb : IsPullback e₁.hom (yoneda.map ((weilRestrictionMap g i').asOver S))
      (weilRestrictionPresheafMap g i') e₂.hom :=
    IsPullback.of_horiz_isIso ⟨hcomm⟩
  exact hrel.property e₂.hom e₁.hom ((weilRestrictionMap g i').asOver S) hpb

end ClosedImmersions

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

open scoped TensorProduct in
/-- Non-vacuity witness exercising `hasWeilRestriction_and_isClosedImmersion_of_codomain_self`
and `isClosedImmersion_weilRestrictionMap` on the closed zero-section of `𝔸¹_{DualNumber ℤ}`. -/
example :
    let B := DualNumber ℤ
    let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
    let i' : Spec (.of B) ⟶ Spec (.of (Polynomial B)) :=
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : B)).toRingHom)
    ∃ (_ : Scheme.Hom.IsOver i' (Spec (.of B))) (_ : IsClosedImmersion i'),
      IsClosedImmersion (@weilRestrictionMap _ _ g _ _ _ _ _ _ i' ‹_›) ∧
        Nontrivial (weilRestriction g (Spec (.of B))) := by
  dsimp only
  have _ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ)))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Algebra.FinitePresentation ℤ (DualNumber ℤ) := by
    have _ : Algebra.FiniteType ℤ (DualNumber ℤ) := inferInstance
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have _ :
      LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ)))) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let i' : Spec (.of (DualNumber ℤ)) ⟶ Spec (.of (Polynomial (DualNumber ℤ))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : DualNumber ℤ)).toRingHom)
  have hi'_over : i'.IsOver (Spec (.of (DualNumber ℤ))) := ⟨by
    rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact RingHom.ext fun b ↦ by simp⟩
  have hi'_closed : IsClosedImmersion i' :=
    IsClosedImmersion.spec_of_surjective _ fun b ↦ ⟨Polynomial.C b, by simp⟩
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ)))
  have _ : IsClosedImmersion (Spec (.of (DualNumber ℤ)) ↘ Spec (.of (DualNumber ℤ))) := by
    rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    infer_instance
  have _ : HasWeilRestriction g (Spec (.of (DualNumber ℤ))) :=
    (hasWeilRestriction_and_isClosedImmersion_of_codomain_self g
      (Spec (.of (DualNumber ℤ)))).1
  refine ⟨hi'_over, hi'_closed, inferInstance, ?_⟩
  let _ : (Spec (.of ℤ)).Over (Spec (.of ℤ)) := ⟨𝟙 _⟩
  let _ : (pullback (Spec (.of ℤ) ↘ Spec (.of ℤ)) g).Over (Spec (.of (DualNumber ℤ))) :=
    ⟨pullback.snd (Spec (.of ℤ) ↘ Spec (.of ℤ)) g⟩
  have _ : (pullback.snd (Spec (.of ℤ) ↘ Spec (.of ℤ)) g).IsOver (Spec (.of (DualNumber ℤ))) := ⟨by
    rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id]; rfl⟩
  let sec : Spec (.of ℤ) ⟶ weilRestriction g (Spec (.of (DualNumber ℤ))) :=
    weilRestrictionLift g (pullback.snd (Spec (.of ℤ) ↘ Spec (.of ℤ)) g)
  have hsec : sec ≫ (weilRestriction g (Spec (.of (DualNumber ℤ))) ↘ Spec (.of ℤ)) = 𝟙 _ :=
    comp_over sec (Spec (.of ℤ))
  have hbot : (⊥ : Ideal ℤ).IsPrime :=
    ⟨fun h ↦ one_ne_zero ((Submodule.mem_bot ℤ).1 (h ▸ Submodule.mem_top)),
      fun {a b} hab ↦ (mul_eq_zero.1 ((Submodule.mem_bot ℤ).1 hab)).imp
        (Submodule.mem_bot ℤ).2 (Submodule.mem_bot ℤ).2⟩
  have h2ne : Ideal.span {(2 : ℤ)} ≠ ⊤ := fun htop ↦ by
    have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem; omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : ℤ)}) h2ne
  let p₀ : PrimeSpectrum ℤ := ⟨⊥, hbot⟩
  let pm : PrimeSpectrum ℤ := ⟨m, hm_max.isPrime⟩
  refine ⟨sec p₀, sec pm, fun h ↦ ?_⟩
  have heq : p₀ = pm := by
    have h1 := congrArg (weilRestriction g (Spec (.of (DualNumber ℤ))) ↘ Spec (.of ℤ)) h
    change (sec ≫ (weilRestriction g (Spec (.of (DualNumber ℤ))) ↘ Spec (.of ℤ))) p₀ =
      (sec ≫ (weilRestriction g (Spec (.of (DualNumber ℤ))) ↘ Spec (.of ℤ))) pm at h1
    rwa [hsec] at h1
  have h2m : (2 : ℤ) ∈ pm.asIdeal := hm_le (Ideal.subset_span rfl)
  rw [← congrArg PrimeSpectrum.asIdeal heq] at h2m
  exact absurd ((Submodule.mem_bot ℤ).1 h2m) (by decide)

end NonVacuity

end AlgebraicGeometry
