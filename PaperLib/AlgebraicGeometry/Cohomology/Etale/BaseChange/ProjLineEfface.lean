/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveAffine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.LineBaseChange
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import TauCeti.RingTheory.StrictHenselization.Noetherian

import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Adjoin.FG
import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.SpreadingOutEtale
import PaperLib.AlgebraicGeometry.EtaleSixFunctors.EtalePi1Brauer
import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.Lift
import TauCeti.RingTheory.StrictHenselization.Map
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# Artin Effaceability and Noetherian Strict-Henselization Filtered Colimits

This module establishes three general pillars for étale proper base change over an arbitrary
strictly Henselian local ring `(A, 𝔪, k)`:

1. **Unconditional Degree-`0` Proper Injectivity (SGA 4, Exposé XII, 5.4)**: for any local ring
   `A`, any proper morphism `f : X ⟶ Spec A` with closed fiber `i : X₀ ⟶ X`, and any small étale
   abelian sheaf `F` on `X`, closed-fiber restriction `H⁰_ét(X, F) →+ H⁰_ét(X₀, i^* F)` is
   injective (`smallEtaleH0_pullback_injective_of_isProper`).
2. **Torsion-Injective Acyclicity and Artin's Inductive Effaceability Theorem (SGA 4, Exposé XII,
   §5.1)**: for any injective abelian sheaf `I` on `X_ét` and any `n ≠ 0`, the `n`-torsion subsheaf
   `I[n] = ker (n • 𝟙 I)` is acyclic (`H^{q+1}_ét(X, I[n]) = 0` for all `q ≥ 0`). Consequently,
   degree-`0` bijectivity, `n`-torsion effaceability (`IsNTorsionEffaceable`) in degrees `1` and
   `2`, and closed-fiber cohomological dimension `cd ≤ 2` imply full proper base change on all
   `n`-torsion sheaves in all degrees `q ≥ 0`
   (`smallEtaleCohomologyPullback_bijective_of_effaceable`).
3. **Unconditional Noetherian Filtered-Colimit Decomposition of Strictly Henselian Local Rings
   (EGA IV₄ §18.8 / Stacks `07RP`)**: every strictly Henselian local ring `A` with `IsUnit (n : A)`
   is a filtered colimit of Noetherian strictly Henselian local rings `B_s` with `IsUnit (n : B_s)`
   and local transition maps via `TauCeti.StrictHenselization`
   (`exists_noetherian_strictlyHenselian_filteredColimit`).
4. **Unconditional Low-Degree / Closed-Fiber `ℙ¹` Cohomology and Characteristic-`p`-Safe
   Kummer–Chern Equivalences**: eliminating `h90` via `SchemeHilbert90` and closed-fiber `hBr` via
   `EtaleCurveAffine`, proves `H¹_ét(ℙ¹_A, μ_n^{⊗ r}) = 0`, degree-`0`/`1` base change, degree-`2`
   Chern injection, full closed-fiber `ℙ¹_k` cohomology, and the sharp characteristic-`p`-safe
   Kummer equivalences (`projLine_chernTwist_bijective_iff_gmH2_nTorsion`,
   `projLine_chernTwist_bijective_iff_pullback_two_injective`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 3 (LNM 305, Exposé XII §5),
  Springer, 1973.
* A. Grothendieck and J. Dieudonné, *EGA IV*, Quatrième partie, Publ. Math. IHÉS 32, 1967, §18.8.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter VI, §2.
* The Stacks Project Authors, *The Stacks Project*, Tags `04GP`, `07RP`, `0A3K`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open PaperLib.AlgebraicGeometry.Cohomology.Etale
open TauCeti.CategoryTheory

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange

section EffaceabilityCore

private local instance (priority := high) instHasSheafifySmallEtaleAbEff (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance

private local instance (priority := high) instHasExtSmallEtaleAbEff (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  inferInstance

private local instance (priority := high) instEnoughInjectivesSmallEtaleAbEff (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  inferInstance

/-! ### Section 1: Unconditional Degree-`0` Proper Injectivity -/

section ProperInjectivity

/-- **Unconditional degree-`0` proper injectivity (SGA 4, Exposé XII, 5.4)**: for every local ring
`A`, every proper morphism `f : X ⟶ Spec A` with closed fiber `i : X₀ ⟶ X`, and every small étale
abelian sheaf `F` on `X`, closed-fiber restriction `F.H 0 →+ (i^* F).H 0` is injective. -/
theorem smallEtaleH0_pullback_injective_of_isProper {A : Type u} [CommRing A] [IsLocalRing A]
    {X X₀ : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (i : X₀ ⟶ X) (f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField A)))
    (hpb : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (i.smallEtaleCohomologyPullback F 0) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  let T : X.Etale := Scheme.Etale.mk (𝟙 X)
  let hT : IsTerminal T := Scheme.Etale.mkIdTerminal X
  let s : F.obj.obj (op T) := Sheaf.H.equiv₀ F hT x
  have hunit₂ : ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F).hom.app (op T) s = 0 := by
    have h1 : i.smallEtaleLerayEdge ((i.smallEtalePullback AddCommGrpCat.{u}).obj F) 0
        (Sheaf.H.map ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F) 0 x) = 0 := by
      rw [i.smallEtaleLerayEdge_unit_apply F 0 x, hx]
    have h2 : Sheaf.H.map ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F) 0 x = 0 :=
      (i.bijective_smallEtaleLerayEdge_zero ((i.smallEtalePullback AddCommGrpCat.{u}).obj F)).1
        (h1.trans (map_zero _).symm)
    have h3 := Sheaf.H.equiv₀_naturality hT
      ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F) x
    rw [h2, map_zero] at h3
    exact h3
  have hunit : ((PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} i).unit.app
      F).hom.app (op T) s = 0 := by
    let adj₁ := PaperLib.EtaleCohomology.smallEtaleAdjunction AddCommGrpCat.{u} i
    let adj₂ := i.smallEtaleAdjunction AddCommGrpCat.{u}
    let e := adj₂.leftAdjointUniq adj₁
    have hu := Adjunction.unit_leftAdjointUniq_hom_app adj₂ adj₁ F
    have hEq : (adj₁.unit.app F).hom.app (op T) s =
        ((i.smallEtalePushforward AddCommGrpCat.{u}).map (e.hom.app F)).hom.app (op T)
          ((adj₂.unit.app F).hom.app (op T) s) := by
      have h' := congrArg (fun α : F ⟶ _ ↦ α.hom.app (op T)) hu.symm
      exact ConcreteCategory.congr_hom h' s
    rw [hEq, hunit₂, map_zero]
    rfl
  have hex (z : (i.smallEtaleBaseChange.obj T).left) :
      ∃ (V : X.Etale) (v : V ⟶ T), F.obj.map v.op s = 0 ∧
        z ∈ Set.range (i.smallEtaleBaseChange.map v).left :=
    PaperLib.EtaleCohomology.exists_etale_vanish_of_unit_eq_zero i F T s hunit z
  choose V v hv0 hvz using hex
  have hcov : Sieve.ofArrows V v ∈ X.smallEtaleTopology T := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    let W : Set X := ⋃ z, Set.range ((v z).left : (V z).left ⟶ X)
    have hWopen : IsOpen W := isOpen_iUnion fun z ↦ by
      have hcomp : (v z).left ≫ T.hom = (V z).hom := MorphismProperty.Over.w (v z)
      have heq : ((v z).left : (V z).left ⟶ X) = (V z).hom :=
        (Category.comp_id _).symm.trans hcomp
      have : Etale ((v z).left : (V z).left ⟶ X) := heq ▸ (V z).prop
      exact ((v z).left : (V z).left ⟶ X).isOpenMap.isOpen_range
    have hrange_i : Set.range i ⊆ W := by
      rintro _ ⟨x₀, rfl⟩
      let σ : X₀ ⟶ (i.smallEtaleBaseChange.obj T).left :=
        pullback.lift (𝟙 X₀) i (by rw [Category.id_comp]; exact (Category.comp_id i).symm) ≫
          (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback i T).inv
      have hσ : σ ≫ PaperLib.EtaleCohomology.smallEtaleBaseChangeProj i T = i :=
        (Category.assoc _ _ _).trans <|
          (congrArg (pullback.lift (𝟙 X₀) i _ ≫ ·) <|
            (congrArg ((PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback i T).inv ≫ ·)
              (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd i T).symm).trans
              (Iso.inv_hom_id_assoc _ _)).trans (pullback.lift_snd _ _ _)
      let z := σ x₀
      have hz := hvz z
      rw [PaperLib.EtaleCohomology.range_smallEtaleBaseChange_map i (v z)] at hz
      have hproj : PaperLib.EtaleCohomology.smallEtaleBaseChangeProj i T z = i x₀ := by
        change (σ ≫ PaperLib.EtaleCohomology.smallEtaleBaseChangeProj i T) x₀ = i x₀
        rw [hσ]; rfl
      exact Set.mem_iUnion.mpr ⟨z, hproj ▸ hz⟩
    intro y
    by_contra hyW
    have hcl : IsClosed (f '' Wᶜ) := f.isClosedMap _ hWopen.isClosed_compl
    let mPt : Spec (.of A) := ⟨IsLocalRing.maximalIdeal A, inferInstance⟩
    have hspec : (f y) ⤳ mPt :=
      (PrimeSpectrum.le_iff_specializes (f y) mPt).mp
        (IsLocalRing.le_maximalIdeal (f y).isPrime.ne_top)
    have hm_mem : mPt ∈ f '' Wᶜ := hspec.mem_closed hcl (Set.mem_image_of_mem f hyW)
    obtain ⟨y', hy'W, hfy'⟩ := hm_mem
    have hm_range : mPt ∈ Set.range (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) := by
      refine ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext ?_⟩
      change Ideal.comap (IsLocalRing.residue A) ⊥ = IsLocalRing.maximalIdeal A
      rw [← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    have hy'_range : y' ∈ Set.range i := by
      have hfst : Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))
          = f ⁻¹' Set.range (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) :=
        Scheme.Pullback.range_fst _ _
      have hmem : y' ∈ Set.range
          (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))) := by
        rw [hfst, Set.mem_preimage, hfy']; exact hm_range
      obtain ⟨p, hp⟩ := hmem
      have hinv : hpb.isoPullback.inv ≫ i =
          pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) := by
        rw [Iso.inv_comp_eq]; exact hpb.isoPullback_hom_fst.symm
      refine ⟨hpb.isoPullback.inv p, ?_⟩
      change (hpb.isoPullback.inv ≫ i) p = y'
      rw [hinv]; exact hp
    exact hy'W (hrange_i hy'_range)
  apply (Sheaf.H.equiv₀ F hT).injective
  rw [map_zero]
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op T))).symm.injective
  refine F.2.hom_ext_ofArrows v hcov fun z ↦ ?_
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op (V z)))).injective
  change F.obj.map (v z).op ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s ⟨1⟩) =
    F.obj.map (v z).op ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm 0 ⟨1⟩)
  change F.obj.map (v z).op (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s)) =
    F.obj.map (v z).op (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm 0))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_zero, hv0 z]

end ProperInjectivity

/-! ### Section 2: `n`-Torsion Subsheaves and Torsion-Injective Acyclicity -/

section TorsionInjectiveAcyclicity

private lemma sheaf_nsmul_app_apply {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) (U : X.Etaleᵒᵖ)
    (s : F.obj.obj U) : ((n • φ).hom.app U) s = n • (φ.hom.app U s) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ m ih => rw [succ_nsmul, succ_nsmul]; exact congrArg (· + φ.hom.app U s) ih

/-- The `n`-torsion subsheaf `F[n] := ker (n • 𝟙 F)` of a small étale abelian sheaf `F`. -/
@[expose] def nTorsionSubsheaf {X : Scheme.{u}} (n : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  kernel (n • 𝟙 F)

/-- `nTorsionSubsheaf n F` is an `n`-torsion sheaf. -/
theorem isNTorsionSheaf_nTorsionSubsheaf {X : Scheme.{u}} (n : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsNTorsionSheaf n (nTorsionSubsheaf n F) := by
  intro U
  change ∀ s : (kernel (n • 𝟙 F)).obj.obj (op U), n • s = 0
  intro s
  have hmono : Mono ((kernel.ι (n • 𝟙 F)).hom.app (op U)) :=
    (NatTrans.mono_iff_mono_app _).mp ((sheafToPresheaf _ _).map_mono _) (op U)
  apply (AddCommGrpCat.mono_iff_injective ((kernel.ι (n • 𝟙 F)).hom.app (op U))).mp hmono
  rw [map_nsmul, map_zero, ← sheaf_nsmul_app_apply]
  have hcond : (kernel.ι (n • 𝟙 F) ≫ (n • 𝟙 F)).hom.app (op U) s = 0 := by
    rw [kernel.condition]; rfl
  simpa only [Preadditive.comp_nsmul, Category.comp_id] using hcond

private lemma mono_nsmul_id_freeYonedaSheaf {X : Scheme.{u}} (n : ℕ) [NeZero n] (U : X.Etale) :
    Mono (n • 𝟙 ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U)) := by
  let P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} := yoneda.obj U ⋙ AddCommGrpCat.free
  have hP : Mono (n • 𝟙 P) := by
    rw [NatTrans.mono_iff_mono_app]
    intro V
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    let c : FreeAbelianGroup ((yoneda.obj U).obj V) := a - b
    have h0 : n • c = 0 := by
      change n • a = n • b at hab; exact (smul_sub n a b).trans (sub_eq_zero.mpr hab)
    apply sub_eq_zero.mp
    have hfin : FreeAbelianGroup.equivFinsupp ((yoneda.obj U).obj V) c = 0 := by
      refine Finsupp.ext fun f ↦ ?_
      have h1 : (FreeAbelianGroup.equivFinsupp ((yoneda.obj U).obj V) (n • c)) f = 0 := by
        rw [h0, map_zero]; rfl
      rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))
    exact (FreeAbelianGroup.equivFinsupp _).injective (hfin.trans (map_zero _).symm)
  have hEq : (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (n • 𝟙 P) =
      n • 𝟙 ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U) := by
    change (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (n • 𝟙 P) =
      n • 𝟙 ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj P)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [← hEq]
  exact (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map_mono (n • 𝟙 P)

private lemma injective_nsmul_sections_surjective {X : Scheme.{u}} (n : ℕ) [NeZero n]
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective I] (U : X.Etale) :
    Function.Surjective (((n • 𝟙 I).hom.app (op U) : I.obj.obj (op U) ⟶ I.obj.obj (op U))) := by
  intro s
  let φ : (freeYonedaSheafFunctor X.smallEtaleTopology).obj U ⟶ I :=
    (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U I).symm s
  have : Mono (n • 𝟙 ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U)) :=
    mono_nsmul_id_freeYonedaSheaf n U
  let ψ : (freeYonedaSheafFunctor X.smallEtaleTopology).obj U ⟶ I :=
    Injective.factorThru φ (n • 𝟙 ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U))
  have hfac : n • ψ = φ := by
    have h := Injective.comp_factorThru φ
      (n • 𝟙 ((freeYonedaSheafFunctor X.smallEtaleTopology).obj U))
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using h
  refine ⟨freeYonedaSheafSectionsEquiv X.smallEtaleTopology U I ψ, ?_⟩
  change n • (freeYonedaSheafSectionsEquiv X.smallEtaleTopology U I ψ) = s
  rw [← map_nsmul, hfac, AddEquiv.apply_symm_apply]

/-- **Unconditional torsion-injective acyclicity**: for any scheme `X`, any `n ≠ 0`, and any
injective small étale abelian sheaf `I`, `H^{q+1}_ét(X, I[n]) = 0` for all `q ≥ 0`. -/
theorem subsingleton_H_succ_nTorsionSubsheaf_of_injective {X : Scheme.{u}} (n : ℕ) [NeZero n]
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective I] (q : ℕ) :
    Subsingleton ((nTorsionSubsheaf n I).H (q + 1)) := by
  have hepi : Epi (n • 𝟙 I) :=
    (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u}) (n • 𝟙 I)).mp
      ⟨fun {U} s ↦ by
        obtain ⟨t, ht⟩ := injective_nsmul_sections_surjective n I U s
        refine X.smallEtaleTopology.superset_covering (S := ⊤) ?_ (X.smallEtaleTopology.top_mem U)
        intro V f _
        exact ⟨I.obj.map f.op t, by
          rw [← ht]
          exact ConcreteCategory.congr_hom ((n • 𝟙 I).hom.naturality f.op) t⟩⟩
  let S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    ShortComplex.mk (kernel.ι (n • 𝟙 I)) (n • 𝟙 I) (kernel.condition (n • 𝟙 I))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel (n • 𝟙 I)) }
  cases q with
  | zero =>
    have h0surj : Function.Surjective (Sheaf.H.map (n • 𝟙 I) 0) := by
      let T := Scheme.Etale.mk (𝟙 X)
      let hT := Scheme.Etale.mkIdTerminal X
      intro y
      obtain ⟨t, ht⟩ := injective_nsmul_sections_surjective n I T (Sheaf.H.equiv₀ I hT y)
      refine ⟨(Sheaf.H.equiv₀ I hT).symm t, (Sheaf.H.equiv₀ I hT).injective ?_⟩
      rw [← Sheaf.H.equiv₀_naturality hT (n • 𝟙 I), AddEquiv.apply_symm_apply]
      exact ht
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hI1 : Subsingleton (I.H 1) := Abelian.Ext.subsingleton_of_injective _ I 0
    obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective hS 0 1 rfl hI1 x
    obtain ⟨z, hz⟩ := h0surj y
    exact (Sheaf.H.exact_map_δ hS 0 1 rfl y).mpr ⟨z, hz⟩
  | succ q' =>
    have hI1 : Subsingleton (I.H (q' + 1)) := Abelian.Ext.subsingleton_of_injective _ I q'
    have hI2 : Subsingleton (I.H (q' + 2)) := Abelian.Ext.subsingleton_of_injective _ I (q' + 1)
    exact Sheaf.H.subsingleton_X₁ hS (q' + 1) (q' + 2) rfl hI1 hI2

end TorsionInjectiveAcyclicity

/-! ### Section 3: Artin's Inductive Effaceability Theorem (SGA 4, Exposé XII, §5.1) -/

section ArtinEffaceability

/-- **Artin effaceability condition (SGA 4, Exposé XII, §5.1)** for `n`-torsion sheaves along
`i : X₀ ⟶ X` in degree `q`: every class in `H^q_ét(X₀, i^* F)` vanishes after some monomorphism
`F ↪ G` into an `n`-torsion sheaf `G` on `X`. -/
@[expose] def IsNTorsionEffaceable {X₀ X : Scheme.{u}} (i : X₀ ⟶ X) (n q : ℕ) : Prop :=
  ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf n F →
    ∀ ξ₀ : ((i.smallEtalePullback AddCommGrpCat.{u}).obj F).H q,
      ∃ (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (u : F ⟶ G),
        IsNTorsionSheaf n G ∧ Mono u ∧
          Sheaf.H.map ((i.smallEtalePullback AddCommGrpCat.{u}).map u) q ξ₀ = 0

private lemma isNTorsionSheaf_cokernel {X : Scheme.{u}} {n : ℕ}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (u : F ⟶ G) (hG : IsNTorsionSheaf n G) :
    IsNTorsionSheaf n (cokernel u) := by
  have h0 : n • 𝟙 G = 0 := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; exact hG U.unop s
  have hQ0 : n • 𝟙 (cokernel u) = 0 := (cancel_epi (cokernel.π u)).mp <| by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp (cokernel.π u),
      ← Preadditive.nsmul_comp, h0, zero_comp, comp_zero]
  intro U s
  exact ConcreteCategory.congr_hom (congrArg (fun α : cokernel u ⟶ cokernel u ↦
    α.hom.app (op U)) hQ0) s

/-- **Artin automatic injectivity step (`q → q + 1`)**: if `i^*` is bijective in degree `q` on all
`n`-torsion sheaves (`n ≠ 0`), then `i^*` is injective in degree `q + 1` on all `n`-torsion
sheaves. -/
theorem smallEtaleCohomologyPullback_injective_succ_of_nTorsion {X₀ X : Scheme.{u}} (i : X₀ ⟶ X)
    (n q : ℕ) [NeZero n]
    (hbij : ∀ (M : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf n M →
      Function.Bijective (i.smallEtaleCohomologyPullback M q))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf n F) :
    Function.Injective (i.smallEtaleCohomologyPullback F (q + 1)) := by
  let P := i.smallEtalePullback AddCommGrpCat.{u}
  obtain ⟨J⟩ := EnoughInjectives.presentation F
  have hcomp0 : J.f ≫ (n • 𝟙 J.J) = 0 := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
    change n • (J.f.hom.app U s) = 0
    rw [← map_nsmul, hF U.unop s, map_zero]
  let u : F ⟶ nTorsionSubsheaf n J.J := kernel.lift (n • 𝟙 J.J) J.f hcomp0
  have hu_mono : Mono u := mono_of_mono_fac (kernel.lift_ι (n • 𝟙 J.J) J.f hcomp0)
  let Q := cokernel u
  have hQ_tor : IsNTorsionSheaf n Q :=
    isNTorsionSheaf_cokernel u (isNTorsionSheaf_nTorsionSubsheaf n J.J)
  let S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact u
  have hPS : (S.map P).ShortExact := i.shortExact_map_smallEtalePullback hS
  have hIn_van : Subsingleton ((nTorsionSubsheaf n J.J).H (q + 1)) :=
    subsingleton_H_succ_nTorsionSubsheaf_of_injective n J.J q
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective hS q (q + 1) rfl hIn_van x
  have hδ0 : Sheaf.H.δ hPS q (q + 1) rfl (i.smallEtaleCohomologyPullback Q q y) = 0 :=
    (i.smallEtaleCohomologyPullback_δ hS q (q + 1) rfl y).symm.trans hx
  obtain ⟨z₀, hz₀⟩ := (Sheaf.H.exact_map_δ hPS q (q + 1) rfl _).mp hδ0
  obtain ⟨z, rfl⟩ := (hbij (nTorsionSubsheaf n J.J) (isNTorsionSheaf_nTorsionSubsheaf n J.J)).2 z₀
  have hz₀' : Sheaf.H.map (P.map (cokernel.π u)) q
      (i.smallEtaleCohomologyPullback (nTorsionSubsheaf n J.J) q z) =
      i.smallEtaleCohomologyPullback Q q y := hz₀
  have hy_eq : Sheaf.H.map (cokernel.π u) q z = y :=
    (hbij Q hQ_tor).1
      ((i.smallEtaleCohomologyPullback_naturality (cokernel.π u) q z).trans hz₀')
  exact (Sheaf.H.exact_map_δ hS q (q + 1) rfl y).mpr ⟨z, hy_eq⟩

/-- **Artin effaceability surjectivity step (`q → q + 1`)**: if `i^*` is surjective in degree `q`
on all `n`-torsion sheaves and `IsNTorsionEffaceable i n (q + 1)` holds, then `i^*` is surjective
in degree `q + 1` on all `n`-torsion sheaves. -/
theorem smallEtaleCohomologyPullback_surjective_succ_of_effaceable {X₀ X : Scheme.{u}}
    (i : X₀ ⟶ X) (n q : ℕ)
    (hsurj : ∀ (M : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf n M →
      Function.Surjective (i.smallEtaleCohomologyPullback M q))
    (heff : IsNTorsionEffaceable i n (q + 1))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf n F) :
    Function.Surjective (i.smallEtaleCohomologyPullback F (q + 1)) := by
  let P := i.smallEtalePullback AddCommGrpCat.{u}
  intro ξ₀
  obtain ⟨G, u, hG, hu_mono, hkill⟩ := heff F hF ξ₀
  let Q := cokernel u
  have hQ_tor : IsNTorsionSheaf n Q := isNTorsionSheaf_cokernel u hG
  let S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact u
  have hPS : (S.map P).ShortExact := i.shortExact_map_smallEtalePullback hS
  obtain ⟨y₀, hy₀⟩ := (Sheaf.H.exact_δ_map hPS q (q + 1) rfl ξ₀).mp hkill
  obtain ⟨y, rfl⟩ := hsurj Q hQ_tor y₀
  exact ⟨Sheaf.H.δ hS q (q + 1) rfl y,
    (i.smallEtaleCohomologyPullback_δ hS q (q + 1) rfl y).trans hy₀⟩

/-- **Artin's Inductive Effaceability Theorem (SGA 4, Exposé XII, §5.1)**: given degree-`0`
bijectivity, effaceability in degrees `1` and `2`, and closed-fiber cohomological dimension
`cd ≤ 2` on `n`-torsion sheaves (`n ≠ 0`), pullback along `i : X₀ ⟶ X` is bijective in ALL degrees
`q ≥ 0` on all `n`-torsion sheaves. -/
theorem smallEtaleCohomologyPullback_bijective_of_effaceable {X₀ X : Scheme.{u}} (i : X₀ ⟶ X)
    (n : ℕ) [NeZero n]
    (h0 : ∀ (M : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf n M →
      Function.Bijective (i.smallEtaleCohomologyPullback M 0))
    (heff1 : IsNTorsionEffaceable i n 1) (heff2 : IsNTorsionEffaceable i n 2)
    (hcd : ∀ (G₀ : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf n G₀ →
      ∀ d : ℕ, Subsingleton (G₀.H (d + 3))) :
    ∀ (q : ℕ) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}), IsNTorsionSheaf n F →
      Function.Bijective (i.smallEtaleCohomologyPullback F q) := by
  have h1 (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf n F) :
      Function.Bijective (i.smallEtaleCohomologyPullback F 1) :=
    ⟨smallEtaleCohomologyPullback_injective_succ_of_nTorsion i n 0 h0 F hF,
      smallEtaleCohomologyPullback_surjective_succ_of_effaceable i n 0
        (fun M hM ↦ (h0 M hM).2) heff1 F hF⟩
  have h2 (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (hF : IsNTorsionSheaf n F) :
      Function.Bijective (i.smallEtaleCohomologyPullback F 2) :=
    ⟨smallEtaleCohomologyPullback_injective_succ_of_nTorsion i n 1 h1 F hF,
      smallEtaleCohomologyPullback_surjective_succ_of_effaceable i n 1
        (fun M hM ↦ (h1 M hM).2) heff2 F hF⟩
  intro q
  induction q with
  | zero => exact h0
  | succ q' ih =>
    match q' with
    | 0 => exact h1
    | 1 => exact h2
    | d + 2 =>
      intro F hF
      have hsub : Subsingleton (((i.smallEtalePullback AddCommGrpCat.{u}).obj F).H (d + 3)) :=
        hcd _ (isNTorsionSheaf_pullback i hF) d
      exact ⟨smallEtaleCohomologyPullback_injective_succ_of_nTorsion i n (d + 2) ih F hF,
        fun y ↦ ⟨0, hsub.elim _ _⟩⟩

end ArtinEffaceability

end EffaceabilityCore

/-! ### Section 4: Unconditional Filtered-Limit Reduction to Noetherian Strictly Henselian Rings -/

section NoetherianFilteredLimit

private lemma isSepClosed_separableClosure {F E : Type u} [Field F] [Field E] [Algebra F E]
    [IsSepClosed E] : IsSepClosed (separableClosure F E) := by
  refine IsSepClosed.of_exists_root (separableClosure F E) fun p hmon hirr hsep ↦ ?_
  have hdeg : (p.map (algebraMap (separableClosure F E) E)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (separableClosure F E) E).injective]
    exact hirr.degree_pos.ne'
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (p.map (algebraMap (separableClosure F E) E))
    hdeg hsep.map
  have hsep_x : IsSeparable (separableClosure F E) x := by
    have haeval : Polynomial.aeval x p = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hx
    exact hsep.of_dvd (minpoly.dvd (separableClosure F E) x haeval)
  have hmem : x ∈ (⊥ : IntermediateField (separableClosure F E) E) :=
    separableClosure.separableClosure_eq_bot F E ▸ (mem_separableClosure_iff.mpr hsep_x)
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hmem
  refine ⟨y, ?_⟩
  apply (algebraMap (separableClosure F E) E).injective
  rw [map_zero, ← Polynomial.eval_map_apply]
  exact hx

section StrictHenselStages

variable {A : Type u} [CommRing A] [IsLocalRing A]

private abbrev shR (uInv : A) (s : Finset A) : Subring A :=
  Subring.closure (insert uInv (s : Set A))

private abbrev shP (uInv : A) (s : Finset A) : Ideal (shR uInv s) :=
  (IsLocalRing.maximalIdeal A).comap (shR uInv s).subtype

private instance shP_isPrime (uInv : A) (s : Finset A) : (shP uInv s).IsPrime :=
  Ideal.IsPrime.comap _

private instance shR_noeth (uInv : A) (s : Finset A) : IsNoetherianRing (shR uInv s) :=
  is_noetherian_subring_closure _ (s.finite_toSet.insert uInv)

private abbrev shL (uInv : A) (s : Finset A) : Type u :=
  Localization.AtPrime (shP uInv s)

private instance shL_noeth (uInv : A) (s : Finset A) : IsNoetherianRing (shL uInv s) :=
  IsLocalization.isNoetherianRing (shP uInv s).primeCompl (shL uInv s) inferInstance

private def shι (uInv : A) (s : Finset A) : shL uInv s →+* A :=
  IsLocalization.lift (M := (shP uInv s).primeCompl) (g := (shR uInv s).subtype) fun d ↦
    IsLocalRing.notMem_maximalIdeal.mp d.2

private lemma shι_mk (uInv : A) (s : Finset A) (r : shR uInv s) :
    shι uInv s (algebraMap (shR uInv s) (shL uInv s) r) = r.1 :=
  IsLocalization.lift_eq _ r

private lemma shι_inj (uInv : A) (s : Finset A) : Function.Injective (shι uInv s) := by
  intro a b hab
  obtain ⟨r₁, d₁, rfl⟩ := IsLocalization.exists_mk'_eq (shP uInv s).primeCompl a
  obtain ⟨r₂, d₂, rfl⟩ := IsLocalization.exists_mk'_eq (shP uInv s).primeCompl b
  have h1 : shι uInv s (IsLocalization.mk' (shL uInv s) r₁ d₁) * d₁.1 = r₁.1 := by
    rw [← shι_mk uInv s d₁, ← map_mul, IsLocalization.mk'_spec, shι_mk]
  have h2 : shι uInv s (IsLocalization.mk' (shL uInv s) r₂ d₂) * d₂.1 = r₂.1 := by
    rw [← shι_mk uInv s d₂, ← map_mul, IsLocalization.mk'_spec, shι_mk]
  have hmul : (r₁.1 : A) * d₂.1 = r₂.1 * d₁.1 := by
    calc (r₁.1 : A) * d₂.1 = shι uInv s (IsLocalization.mk' _ r₁ d₁) * d₁.1 * d₂.1 := by rw [h1]
      _ = shι uInv s (IsLocalization.mk' _ r₂ d₂) * d₂.1 * d₁.1 := by rw [hab]; ring
      _ = r₂.1 * d₁.1 := by rw [h2]
  have hEqR : d₂.1 * r₁ = d₁.1 * r₂ := Subtype.ext (by
    change (d₂.1 : A) * r₁.1 = d₁.1 * r₂.1; rw [mul_comm, hmul, mul_comm])
  exact (IsLocalization.mk'_eq_iff_eq).mpr (congrArg (algebraMap (shR uInv s) (shL uInv s)) hEqR)

private instance shι_isLocalHom (uInv : A) (s : Finset A) : IsLocalHom (shι uInv s) := by
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨r, d, rfl⟩ := IsLocalization.exists_mk'_eq (shP uInv s).primeCompl a
  have hr : IsUnit (r.1 : A) := by
    have h1 : shι uInv s (IsLocalization.mk' (shL uInv s) r d) * d.1 = r.1 := by
      rw [← shι_mk uInv s d, ← map_mul, IsLocalization.mk'_spec, shι_mk]
    rw [← h1]; exact ha.mul (IsLocalRing.notMem_maximalIdeal.mp d.2)
  have hrp : r ∈ (shP uInv s).primeCompl := IsLocalRing.notMem_maximalIdeal.mpr hr
  have : IsUnit (algebraMap (shR uInv s) (shL uInv s) r) :=
    IsLocalization.map_units (shL uInv s) ⟨r, hrp⟩
  exact isUnit_of_mul_isUnit_left
    ((IsLocalization.mk'_spec (shL uInv s) r d).symm ▸ this)

private abbrev shκ (uInv : A) (s : Finset A) : Type u :=
  IsLocalRing.ResidueField (shL uInv s)

private def shResMap (uInv : A) (s : Finset A) :
    shκ uInv s →+* IsLocalRing.ResidueField A :=
  IsLocalRing.ResidueField.map (shι uInv s)

private instance shAlgRes (uInv : A) (s : Finset A) :
    Algebra (shκ uInv s) (IsLocalRing.ResidueField A) :=
  (shResMap uInv s).toAlgebra

private abbrev shΩ (uInv : A) (s : Finset A) : Type u :=
  ↥(separableClosure (shκ uInv s) (IsLocalRing.ResidueField A))

private instance shAlgLΩ (uInv : A) (s : Finset A) :
    Algebra (shL uInv s) (shΩ uInv s) :=
  ((algebraMap (shκ uInv s) (shΩ uInv s)).comp (IsLocalRing.residue (shL uInv s))).toAlgebra

private instance shTower (uInv : A) (s : Finset A) :
    IsScalarTower (shL uInv s) (shκ uInv s) (shΩ uInv s) :=
  IsScalarTower.of_algebraMap_eq' rfl

private instance shAlgLΩ_local (uInv : A) (s : Finset A) :
    IsLocalHom (algebraMap (shL uInv s) (shΩ uInv s)) :=
  ⟨fun a ha ↦ IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
    ha.ne_zero (by
      change algebraMap (shκ uInv s) (shΩ uInv s) (IsLocalRing.residue (shL uInv s) a) = 0
      rw [(IsLocalRing.residue_eq_zero_iff a).mpr hm, map_zero])⟩

private abbrev shB (uInv : A) (s : Finset A) : Type u :=
  ↥(TauCeti.StrictHenselization.algebra (shL uInv s) (shΩ uInv s))

private instance shB_noeth (uInv : A) (s : Finset A) : IsNoetherianRing (shB uInv s) :=
  TauCeti.StrictHenselization.isNoetherianRing (shL uInv s) (shΩ uInv s)

private instance shB_hens (uInv : A) (s : Finset A) : HenselianLocalRing (shB uInv s) :=
  TauCeti.StrictHenselization.henselianLocalRing (shL uInv s) (shΩ uInv s)

private def shMapR (uInv : A) {s t : Finset A} (h : s ≤ t) : shR uInv s →+* shR uInv t :=
  Subring.inclusion (Subring.closure_mono (Set.insert_subset_insert h))

private def shMapL (uInv : A) {s t : Finset A} (h : s ≤ t) : shL uInv s →+* shL uInv t :=
  IsLocalization.map (M := (shP uInv s).primeCompl) (T := (shP uInv t).primeCompl)
    (shL uInv t) (shMapR uInv h) (by rintro x hx; exact hx)

private lemma shMapL_apply (uInv : A) {s t : Finset A} (h : s ≤ t) (r : shR uInv s) :
    shMapL uInv h (algebraMap (shR uInv s) (shL uInv s) r) =
      algebraMap (shR uInv t) (shL uInv t) (shMapR uInv h r) :=
  IsLocalization.map_eq (by rintro x hx; exact hx) r

private lemma shMapL_ι (uInv : A) {s t : Finset A} (h : s ≤ t) :
    (shι uInv t).comp (shMapL uInv h) = shι uInv s := by
  apply IsLocalization.ringHom_ext (shP uInv s).primeCompl
  ext r; simp only [RingHom.comp_apply, shMapL_apply, shι_mk]; rfl

private instance shMapL_local (uInv : A) {s t : Finset A} (h : s ≤ t) :
    IsLocalHom (shMapL uInv h) := by
  have : IsLocalHom ((shι uInv t).comp (shMapL uInv h)) := shMapL_ι uInv h ▸ inferInstance
  exact isLocalHom_of_comp (shMapL uInv h) (shι uInv t)

private lemma shMapκ_res (uInv : A) {s t : Finset A} (h : s ≤ t) :
    (shResMap uInv t).comp (IsLocalRing.ResidueField.map (shMapL uInv h)) = shResMap uInv s :=
  RingHom.ext fun z ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    simp only [RingHom.comp_apply, shResMap, IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue A) (RingHom.congr_fun (shMapL_ι uInv h) a)

private def shMapΩ (uInv : A) {s t : Finset A} (h : s ≤ t) : shΩ uInv s →+* shΩ uInv t :=
  let : Algebra (shκ uInv s) (shκ uInv t) :=
    (IsLocalRing.ResidueField.map (shMapL uInv h)).toAlgebra
  have : IsScalarTower (shκ uInv s) (shκ uInv t) (IsLocalRing.ResidueField A) :=
    IsScalarTower.of_algebraMap_eq' (shMapκ_res uInv h).symm
  { toFun x := ⟨x.1, separableClosure.le_restrictScalars (shκ uInv s) (shκ uInv t)
      (IsLocalRing.ResidueField A) x.2⟩
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl }

private lemma shMapΩ_comm (uInv : A) {s t : Finset A} (h : s ≤ t) :
    (shMapΩ uInv h).comp (algebraMap (shL uInv s) (shΩ uInv s)) =
      (algebraMap (shL uInv t) (shΩ uInv t)).comp (shMapL uInv h) := by
  ext a
  change shResMap uInv s (IsLocalRing.residue (shL uInv s) a) =
    shResMap uInv t (IsLocalRing.residue (shL uInv t) (shMapL uInv h a))
  rw [← IsLocalRing.ResidueField.map_residue (shMapL uInv h) a]
  exact (RingHom.congr_fun (shMapκ_res uInv h) _).symm

private def shMapB (uInv : A) {s t : Finset A} (h : s ≤ t) : shB uInv s →+* shB uInv t :=
  TauCeti.StrictHenselization.map (shMapL uInv h) (shMapΩ uInv h) (shMapΩ_comm uInv h)

private lemma shMapB_id (uInv : A) (s : Finset A) :
    shMapB uInv (le_refl s) = RingHom.id (shB uInv s) := by
  have hL_id : shMapL uInv (le_refl s) = RingHom.id (shL uInv s) := by
    apply IsLocalization.ringHom_ext (shP uInv s).primeCompl; ext r
    simp only [RingHom.comp_apply, RingHom.id_apply, shMapL_apply]; rfl
  have hΩ_id : shMapΩ uInv (le_refl s) = RingHom.id (shΩ uInv s) := by ext x; rfl
  symm; dsimp only [shMapB]
  apply TauCeti.StrictHenselization.map_unique (shMapL uInv (le_refl s))
    (shMapΩ uInv (le_refl s)) (shMapΩ_comm uInv (le_refl s))
  · rw [hL_id]; simp
  · rw [hΩ_id]; simp

private lemma shMapB_comp (uInv : A) {r s t : Finset A} (hrs : r ≤ s) (hst : s ≤ t) :
    shMapB uInv (hrs.trans hst) = (shMapB uInv hst).comp (shMapB uInv hrs) := by
  have hL_c : shMapL uInv (hrs.trans hst) = (shMapL uInv hst).comp (shMapL uInv hrs) := by
    apply IsLocalization.ringHom_ext (shP uInv r).primeCompl; ext x
    simp only [RingHom.comp_apply, shMapL_apply]; rfl
  have hΩ_c : shMapΩ uInv (hrs.trans hst) = (shMapΩ uInv hst).comp (shMapΩ uInv hrs) := by
    ext x; rfl
  symm; dsimp only [shMapB]
  apply TauCeti.StrictHenselization.map_unique (shMapL uInv (hrs.trans hst))
    (shMapΩ uInv (hrs.trans hst)) (shMapΩ_comm uInv (hrs.trans hst))
  · rw [hL_c, RingHom.comp_assoc, TauCeti.StrictHenselization.map_comp_algebraMap,
      ← RingHom.comp_assoc, TauCeti.StrictHenselization.map_comp_algebraMap, RingHom.comp_assoc]
  · refine RingHom.ext fun x ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΩ_c,
      TauCeti.StrictHenselization.toTarget_map]

private instance shAlgLA (uInv : A) (s : Finset A) : Algebra (shL uInv s) A :=
  (shι uInv s).toAlgebra

private def shPointMap (uInv : A) (s : Finset A) :
    shΩ uInv s →ₐ[shL uInv s] IsLocalRing.ResidueField A where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' a := by
    change shResMap uInv s (IsLocalRing.residue (shL uInv s) a) =
      IsLocalRing.residue A (shι uInv s a)
    exact IsLocalRing.ResidueField.map_residue (shι uInv s) a

end StrictHenselStages

private def shToA {A : Type u} [CommRing A] [HenselianLocalRing A] (uInv : A) (s : Finset A) :
    shB uInv s →+* A :=
  (TauCeti.StrictHenselization.lift (shL uInv s) (shΩ uInv s) (shPointMap uInv s)).toRingHom

private instance shToA_local {A : Type u} [CommRing A] [HenselianLocalRing A]
    (uInv : A) (s : Finset A) : IsLocalHom (shToA uInv s) :=
  ⟨(TauCeti.StrictHenselization.isLocalHom_lift (shL uInv s) (shPointMap uInv s)).map_nonunit⟩

private lemma shToA_comp {A : Type u} [CommRing A] [HenselianLocalRing A] (uInv : A)
    {s t : Finset A} (h : s ≤ t) :
    (shToA uInv t).comp (shMapB uInv h) = shToA uInv s := by
  let g : shB uInv s →ₐ[shL uInv s] A :=
    { toRingHom := (shToA uInv t).comp (shMapB uInv h)
      commutes' a := by
        change shToA uInv t (shMapB uInv h (algebraMap (shL uInv s) (shB uInv s) a)) =
          shι uInv s a
        dsimp only [shMapB]
        rw [TauCeti.StrictHenselization.map_algebraMap]
        have hlift : shToA uInv t (algebraMap (shL uInv t) (shB uInv t) (shMapL uInv h a)) =
            shι uInv t (shMapL uInv h a) :=
          AlgHom.commutes (TauCeti.StrictHenselization.lift (shL uInv t) (shΩ uInv t)
            (shPointMap uInv t)) (shMapL uInv h a)
        exact hlift.trans (RingHom.congr_fun (shMapL_ι uInv h) a) }
  have heq : g = TauCeti.StrictHenselization.lift (shL uInv s) (shΩ uInv s)
      (shPointMap uInv s) := by
    apply TauCeti.StrictHenselization.eq_lift (shL uInv s) (shΩ uInv s) (shPointMap uInv s)
    refine AlgHom.ext fun z ↦ ?_
    change IsLocalRing.residue A (shToA uInv t (shMapB uInv h z)) =
      (TauCeti.StrictHenselization.toTarget (shL uInv s) (shΩ uInv s) z).1
    rw [show IsLocalRing.residue A (shToA uInv t (shMapB uInv h z)) =
        shPointMap uInv t (TauCeti.StrictHenselization.toTarget (shL uInv t) (shΩ uInv t)
          (shMapB uInv h z)) from
      TauCeti.StrictHenselization.residue_lift (shL uInv t) (shΩ uInv t) (shPointMap uInv t) _]
    dsimp only [shMapB]; rw [TauCeti.StrictHenselization.toTarget_map]; rfl
  exact congrArg AlgHom.toRingHom heq

private instance shB_sepClosed {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (uInv : A) (s : Finset A) :
    IsSepClosed (IsLocalRing.ResidueField (shB uInv s)) := by
  have : Algebra.IsSeparable (shκ uInv s) (shΩ uInv s) :=
    separableClosure.isSeparable (shκ uInv s) (IsLocalRing.ResidueField A)
  have : IsSepClosed (shΩ uInv s) := isSepClosed_separableClosure
  exact TauCeti.StrictHenselization.isSepClosed_residueField (shL uInv s) (shΩ uInv s)

private lemma shToA_eq_zero_eventually {A : Type u} [CommRing A] [HenselianLocalRing A]
    (uInv : A) (s : Finset A) (z : shB uInv s) (hz : shToA uInv s z = 0) :
    ∃ (t : Finset A) (h : s ≤ t), shMapB uInv h z = 0 := by
  classical
  obtain ⟨E, e, rfl⟩ := TauCeti.StrictHenselization.exists_stage_eq (shL uInv s) (shΩ uInv s) z
  let gE : E.obj.left →ₐ[shL uInv s] A :=
    (TauCeti.StrictHenselization.lift (shL uInv s) (shΩ uInv s) (shPointMap uInv s)).comp
      (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E)
  have hEt : Algebra.Etale (shL uInv s) E.obj.left :=
    (TauCeti.StrictHenselization.isPointedNeighbourhood_iff _ _ _).mp E.property
  have hFT : Algebra.FiniteType (shL uInv s) E.obj.left := inferInstance
  obtain ⟨Sgen, hSgen⟩ := hFT.out
  let t : Finset A := s ∪ Sgen.image gE
  have hst : s ≤ t := Finset.subset_union_left
  have hg_mem (y : E.obj.left) : gE y ∈ Set.range (shι uInv t) := by
    let sub : Subalgebra (shL uInv s) A :=
      { carrier := Set.range (shι uInv t)
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
        zero_mem' := ⟨0, map_zero _⟩
        algebraMap_mem' a := ⟨shMapL uInv hst a, RingHom.congr_fun (shMapL_ι uInv hst) a⟩ }
    have hle : (⊤ : Subalgebra (shL uInv s) E.obj.left) ≤ sub.comap gE := by
      rw [← hSgen, Algebra.adjoin_le_iff]
      intro y hy
      have hyt : gE y ∈ t := Finset.mem_union_right s (Finset.mem_image_of_mem gE hy)
      refine ⟨algebraMap (shR uInv t) (shL uInv t) ⟨gE y, Subring.subset_closure
        (Set.mem_insert_of_mem uInv hyt)⟩, shι_mk uInv t _⟩
    exact hle trivial
  let g'fun (y : E.obj.left) : shL uInv t := (hg_mem y).choose
  have hg'_spec (y : E.obj.left) : shι uInv t (g'fun y) = gE y := (hg_mem y).choose_spec
  let g' : E.obj.left →+* shL uInv t :=
    { toFun := g'fun
      map_one' := shι_inj uInv t (by rw [hg'_spec, map_one, map_one])
      map_mul' a b := shι_inj uInv t (by rw [hg'_spec, map_mul, map_mul, hg'_spec, hg'_spec])
      map_zero' := shι_inj uInv t (by rw [hg'_spec, map_zero, map_zero])
      map_add' a b := shι_inj uInv t (by rw [hg'_spec, map_add, map_add, hg'_spec, hg'_spec]) }
  have hg'_comm (a : shL uInv s) :
      g' (algebraMap (shL uInv s) E.obj.left a) = shMapL uInv hst a :=
    shι_inj uInv t <| (hg'_spec (algebraMap (shL uInv s) E.obj.left a)).trans <|
      (AlgHom.commutes gE a).trans (RingHom.congr_fun (shMapL_ι uInv hst) a).symm
  have hge0 : g' e = 0 := shι_inj uInv t (by rw [map_zero]; exact (hg'_spec e).trans hz)
  let : Algebra (shL uInv s) (shB uInv t) :=
    ((algebraMap (shL uInv t) (shB uInv t)).comp (shMapL uInv hst)).toAlgebra
  let resEq : IsLocalRing.ResidueField (shB uInv t) ≃ₐ[shL uInv t] shΩ uInv t :=
    TauCeti.StrictHenselization.residueFieldEquiv (shL uInv t) (shΩ uInv t)
  let pmT : shΩ uInv s →ₐ[shL uInv s] IsLocalRing.ResidueField (shB uInv t) :=
    { toRingHom := resEq.symm.toRingHom.comp (shMapΩ uInv hst)
      commutes' a := by
        change resEq.symm (shMapΩ uInv hst (algebraMap (shL uInv s) (shΩ uInv s) a)) =
          IsLocalRing.residue (shB uInv t) (algebraMap (shL uInv t) (shB uInv t)
            (shMapL uInv hst a))
        have hΩa : shMapΩ uInv hst (algebraMap (shL uInv s) (shΩ uInv s) a) =
            algebraMap (shL uInv t) (shΩ uInv t) (shMapL uInv hst a) :=
          RingHom.congr_fun (shMapΩ_comm uInv hst) a
        rw [hΩa, ← AlgHom.commutes (TauCeti.StrictHenselization.toTarget (shL uInv t)
          (shΩ uInv t)) (shMapL uInv hst a)]
        exact TauCeti.StrictHenselization.residueFieldEquiv_symm_toTarget _ _ _ }
  let φAlg : shB uInv s →ₐ[shL uInv s] shB uInv t :=
    { toRingHom := shMapB uInv hst
      commutes' a := by
        dsimp only [shMapB]; exact TauCeti.StrictHenselization.map_algebraMap _ _ _ a }
  have hφ_eq_lift :
      φAlg = TauCeti.StrictHenselization.lift (shL uInv s) (shΩ uInv s) pmT := by
    apply TauCeti.StrictHenselization.eq_lift (shL uInv s) (shΩ uInv s) pmT
    refine AlgHom.ext fun w ↦ ?_
    change IsLocalRing.residue (shB uInv t) (shMapB uInv hst w) =
      resEq.symm (shMapΩ uInv hst
        (TauCeti.StrictHenselization.toTarget (shL uInv s) (shΩ uInv s) w))
    dsimp only [shMapB]
    rw [← TauCeti.StrictHenselization.toTarget_map _ _ (shMapΩ_comm uInv hst) w]
    exact (TauCeti.StrictHenselization.residueFieldEquiv_symm_toTarget _ _ _).symm
  let hStage : E.obj.left →ₐ[shL uInv s] shB uInv t :=
    { toRingHom := (algebraMap (shL uInv t) (shB uInv t)).comp g'
      commutes' a := by
        change algebraMap (shL uInv t) (shB uInv t)
          (g' (algebraMap (shL uInv s) E.obj.left a)) =
          algebraMap (shL uInv t) (shB uInv t) (shMapL uInv hst a)
        rw [hg'_comm a] }
  have hhStage :
      (IsScalarTower.toAlgHom (shL uInv s) (shB uInv t)
          (IsLocalRing.ResidueField (shB uInv t))).comp hStage =
        pmT.comp ((TauCeti.StrictHenselization.toTarget (shL uInv s) (shΩ uInv s)).comp
          (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E)) := by
    refine AlgHom.ext fun y ↦ ?_
    have h1 : ((IsScalarTower.toAlgHom (shL uInv s) (shB uInv t)
        (IsLocalRing.ResidueField (shB uInv t))).comp hStage) y =
        IsLocalRing.residue (shB uInv t) (algebraMap (shL uInv t) (shB uInv t) (g' y)) := rfl
    have h2 : (pmT.comp ((TauCeti.StrictHenselization.toTarget (shL uInv s) (shΩ uInv s)).comp
        (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E))) y =
        resEq.symm (shMapΩ uInv hst (TauCeti.StrictHenselization.toTarget (shL uInv s) (shΩ uInv s)
          (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E y))) := rfl
    rw [h1, h2]
    apply resEq.injective
    have h3 : resEq (IsLocalRing.residue (shB uInv t)
        (algebraMap (shL uInv t) (shB uInv t) (g' y))) =
        algebraMap (shL uInv t) (shΩ uInv t) (g' y) :=
      (TauCeti.StrictHenselization.residueFieldEquiv_residue (shL uInv t) (shΩ uInv t)
        (algebraMap (shL uInv t) (shB uInv t) (g' y))).trans
        (AlgHom.commutes (TauCeti.StrictHenselization.toTarget (shL uInv t) (shΩ uInv t)) (g' y))
    rw [h3, resEq.apply_symm_apply]
    apply Subtype.ext
    have h4 : (algebraMap (shL uInv t) (shΩ uInv t) (g' y)).1 =
        shResMap uInv t (IsLocalRing.residue (shL uInv t) (g' y)) := rfl
    have h5 : (shMapΩ uInv hst (TauCeti.StrictHenselization.toTarget (shL uInv s) (shΩ uInv s)
        (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E y))).1 =
        (TauCeti.StrictHenselization.toTarget (shL uInv s) (shΩ uInv s)
          (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E y)).1 := rfl
    rw [h4, h5]
    dsimp only [shResMap]
    rw [IsLocalRing.ResidueField.map_residue (shι uInv t) (g' y)]
    have h6 : shι uInv t (g' y) = gE y := hg'_spec y
    rw [h6]
    exact TauCeti.StrictHenselization.residue_lift (shL uInv s) (shΩ uInv s)
      (shPointMap uInv s) (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E y)
  refine ⟨t, hst, ?_⟩
  change φAlg (TauCeti.StrictHenselization.stage (shL uInv s) (shΩ uInv s) E e) = 0
  rw [hφ_eq_lift, TauCeti.StrictHenselization.lift_stage (shL uInv s) (shΩ uInv s) pmT E hhStage e]
  change algebraMap (shL uInv t) (shB uInv t) (g' e) = 0
  rw [hge0, map_zero]

/-- **Unconditional Noetherian Filtered-Colimit Decomposition of Strictly Henselian Local Rings
(EGA IV₄ §18.8 / Stacks Tag `07RP`)**: every strictly Henselian local ring `A : Type u` with
`IsUnit (n : A)` is a filtered colimit of a diagram `F : Finset A ⥤ CommRingCat.{u}` of
**Noetherian** strictly Henselian local rings `F.obj s` with `IsUnit (n : F.obj s)` and local
cocone homomorphisms `F.obj s →+* A`. -/
theorem exists_noetherian_strictlyHenselian_filteredColimit (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    {n : ℕ} (hn : IsUnit (n : A)) :
    ∃ (F : Finset A ⥤ CommRingCat.{u})
      (ι : F ⟶ (Functor.const (Finset A)).obj (CommRingCat.of A)),
      Nonempty (IsColimit (Cocone.mk (CommRingCat.of A) ι)) ∧
      ∀ s : Finset A,
        ∃ (_ : HenselianLocalRing (F.obj s)),
          IsSepClosed (IsLocalRing.ResidueField (F.obj s)) ∧
          IsNoetherianRing (F.obj s) ∧
          IsLocalHom (ι.app s).hom ∧
          IsUnit (n : F.obj s) := by
  classical
  obtain ⟨uInv, huInv⟩ := hn.exists_left_inv
  have hB_unit (s : Finset A) : IsUnit (n : shB uInv s) := by
    have huR : IsUnit (n : shR uInv s) :=
      isUnit_iff_exists_inv'.mpr ⟨⟨uInv, Subring.subset_closure (Set.mem_insert uInv _)⟩,
        Subtype.ext huInv⟩
    have huL : IsUnit (n : shL uInv s) := by
      simpa only [map_natCast] using huR.map (algebraMap (shR uInv s) (shL uInv s))
    simpa only [map_natCast] using huL.map (algebraMap (shL uInv s) (shB uInv s))
  let Fring : Finset A ⥤ CommRingCat.{u} :=
    { obj s := CommRingCat.of (shB uInv s)
      map {s t} h := CommRingCat.ofHom (shMapB uInv (leOfHom h))
      map_id s := CommRingCat.hom_ext (shMapB_id uInv s)
      map_comp f g := CommRingCat.hom_ext (shMapB_comp uInv (leOfHom f) (leOfHom g)) }
  let ιNat : Fring ⟶ (Functor.const (Finset A)).obj (CommRingCat.of A) :=
    { app s := CommRingCat.ofHom (shToA uInv s)
      naturality s t h := by
        simp only [Functor.const_obj_map]
        exact CommRingCat.hom_ext (shToA_comp uInv (leOfHom h)) }
  let cring : Cocone Fring := Cocone.mk (CommRingCat.of A) ιNat
  have hcring : IsColimit cring := by
    refine isColimitOfReflects (forget CommRingCat.{u})
      (Types.FilteredColimit.isColimitOf' (Fring ⋙ forget CommRingCat.{u})
        ((forget CommRingCat.{u}).mapCocone cring) ?_ ?_)
    · intro a
      let s : Finset A := {a}
      let r : shR uInv s := ⟨a, Subring.subset_closure (Set.mem_insert_of_mem uInv
        (Finset.mem_singleton_self a))⟩
      refine ⟨s, algebraMap (shL uInv s) (shB uInv s) (algebraMap (shR uInv s) (shL uInv s) r), ?_⟩
      change a = shToA uInv s (algebraMap _ _ (algebraMap _ _ r))
      have hlift := AlgHom.commutes (TauCeti.StrictHenselization.lift (shL uInv s) (shΩ uInv s)
        (shPointMap uInv s)) (algebraMap (shR uInv s) (shL uInv s) r)
      exact (hlift.trans (shι_mk uInv s r)).symm
    · intro s x₁ x₂ hx
      obtain ⟨t, hst, ht⟩ := shToA_eq_zero_eventually uInv s (x₁ - x₂)
        (by rw [map_sub, sub_eq_zero]; exact hx)
      refine ⟨t, homOfLE hst, ?_⟩
      change shMapB uInv hst x₁ = shMapB uInv hst x₂
      exact sub_eq_zero.mp ((map_sub (shMapB uInv hst) x₁ x₂).symm.trans ht)
  exact ⟨Fring, ιNat, ⟨hcring⟩, fun s ↦
    ⟨shB_hens uInv s, shB_sepClosed uInv s, shB_noeth uInv s, shToA_local uInv s, hB_unit s⟩⟩

end NoetherianFilteredLimit

/-! ### Section 5: Unconditional Low-Degree `ℙ¹_A` Cohomology and Kummer–Chern Equivalences -/

section LowDegreeAndKummer

open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

private lemma subsingleton_of_inj {α β : Sort*} {f : α → β} (hf : Function.Injective f)
    (h : Subsingleton β) : Subsingleton α :=
  ⟨fun x y ↦ hf (h.elim (f x) (f y))⟩

private lemma isSepClosed_res_of_field (k : Type u) [Field k] [IsSepClosed k] :
    IsSepClosed (IsLocalRing.ResidueField k) :=
  IsSepClosed.of_ringEquiv <| RingEquiv.ofBijective (IsLocalRing.residue k)
    ⟨(IsLocalRing.residue k).injective, IsLocalRing.residue_surjective⟩

private lemma isUnit_nat_map_hom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : S) := by
  simpa only [map_natCast] using hn.map φ

private lemma neZero_of_isUnit_nat {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : IsUnit (n : R)) : NeZero n :=
  ⟨by rintro rfl; simp at hn⟩

private lemma h90_surj (X : Scheme.{u}) :
    Function.Surjective (zariskiToEtaleLerayEdge X X.smallEtaleGm 1) := fun y ↦
  ⟨(zariskiToEtaleLerayEdgeGmOneAddEquiv X).symm y,
    (zariskiToEtaleLerayEdgeGmOneAddEquiv_apply X _).symm.trans
      ((zariskiToEtaleLerayEdgeGmOneAddEquiv X).apply_symm_apply y)⟩

private def sheafHAddEquiv {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    F.H q ≃+ G.H q :=
  ((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv

private def uliftZModTensorEquiv (n : ℕ) :
    TensorProduct ℤ (ULift.{u} (ZMod n)) (ULift.{u} (ZMod n)) ≃+ ULift.{u} (ZMod n) :=
  let f := TensorProduct.lift (LinearMap.mul ℤ (ULift.{u} (ZMod n)))
  let g : ULift.{u} (ZMod n) →+ TensorProduct ℤ (ULift.{u} (ZMod n)) (ULift.{u} (ZMod n)) :=
    { toFun y := ULift.up (1 : ZMod n) ⊗ₜ[ℤ] y
      map_zero' := TensorProduct.tmul_zero _ _
      map_add' _ _ := TensorProduct.tmul_add _ _ _ }
  { toFun := f, invFun := g, map_add' := map_add f
    right_inv y := by change ULift.up ((1 : ZMod n) * y.down) = y; rw [one_mul]
    left_inv t := by
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.down
        have hx : x = m • ULift.up (1 : ZMod n) := ULift.ext (by
          change x.down = m • (1 : ZMod n); rw [zsmul_eq_mul, mul_one, hm])
        have hf : f (x ⊗ₜ[ℤ] y) = m • y := ULift.ext (by
          change x.down * y.down = m • y.down; rw [← hm, zsmul_eq_mul])
        change ULift.up (1 : ZMod n) ⊗ₜ[ℤ] (f (x ⊗ₜ[ℤ] y)) = x ⊗ₜ[ℤ] y
        rw [hf, hx, TensorProduct.smul_tmul]
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂] }

private def zmodAddEquivRootsOfUnity {A : Type u} [CommRing A] [Nontrivial A] {n : ℕ}
    (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    ZMod n ≃+ Additive (rootsOfUnity n A) :=
  have : NeZero n := neZero_of_isUnit_nat hn
  have : IsCyclic (rootsOfUnity n A) :=
    ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
  (isPrimitiveRoot_of_sep hn ζ hsep).zmodEquivRootsOfUnity

private def tensorULiftZModStep {n : ℕ} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (eM : M ≃+ ULift.{u} (ZMod n)) (eN : N ≃+ ULift.{u} (ZMod n)) :
    TensorProduct ℤ M N ≃+ ULift.{u} (ZMod n) :=
  (TensorProduct.congr eM.toIntLinearEquiv eN.toIntLinearEquiv).toAddEquiv.trans
    (uliftZModTensorEquiv.{u} n)

private def muTensorGroupAddEquivULiftZModAux {A : Type u} [CommRing A] {n : ℕ}
    (e1 : muTensorGroup A n 1 ≃+ ULift.{u} (ZMod n)) :
    ∀ r : ℕ, muTensorGroup A n (r + 1) ≃+ ULift.{u} (ZMod n)
  | 0 => e1
  | r + 1 => tensorULiftZModStep (muTensorGroupAddEquivULiftZModAux e1 r) e1

private def muTensorGroupAddEquivULiftZMod (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) :
    ∀ r : ℕ, muTensorGroup A n r ≃+ ULift.{u} (ZMod n)
  | 0 => AddEquiv.refl _
  | r + 1 =>
    let hζ := exists_primitiveRoot_of_strictlyHenselian A hn
    let e1 : muTensorGroup A n 1 ≃+ ULift.{u} (ZMod n) :=
      (ULift.ringEquiv.toAddEquiv.trans
        (zmodAddEquivRootsOfUnity hn hζ.choose hζ.choose_spec.1 hζ.choose_spec.2)).symm
    muTensorGroupAddEquivULiftZModAux e1 r

private def smallEtaleMuTensorIsoConstULiftZMod {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    smallEtaleMuTensor X n r ≅
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod n))) :=
  have := isIso_smallEtaleMuTensorConstHom π hn r
  (asIso (smallEtaleMuTensorConstHom π n r)).symm ≪≫
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso
      (muTensorGroupAddEquivULiftZMod A hn r).toAddCommGrpIso

private def smallEtaleMuTensorIsoMu {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    smallEtaleMuTensor X n r ≅ X.smallEtaleMu n :=
  smallEtaleMuTensorIsoConstULiftZMod π hn r ≪≫
    (smallEtaleMuTensorIsoConstULiftZMod π hn 1).symm ≪≫
    smallEtaleMuTensorOneIso X n

private def twistBasisElem (A : Type u) [CommRing A] (n : ℕ) (ζ : rootsOfUnity n A) :
    ∀ s : ℕ, muTensorGroup A n s
  | 0 => ULift.up (1 : ZMod n)
  | 1 => Additive.ofMul ζ
  | s + 2 => twistBasisElem A n ζ (s + 1) ⊗ₜ[ℤ] Additive.ofMul ζ

private lemma exists_zsmul_twistBasisElem {A : Type u} [CommRing A] {n : ℕ}
    (ζ : rootsOfUnity n A) (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    ∀ (r : ℕ) (v : muTensorGroup A n r), ∃ m : ℤ, v = m • twistBasisElem A n ζ r
  | 0, v => by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective v.down
    exact ⟨m, ULift.ext (by change v.down = m • (1 : ZMod n); rw [zsmul_eq_mul, mul_one, hm])⟩
  | 1, v => by
    obtain ⟨i, hi⟩ := hpow (Additive.toMul v)
    refine ⟨(i.val : ℤ), Additive.toMul.injective ?_⟩
    change Additive.toMul v = Additive.toMul ((i.val : ℤ) • Additive.ofMul ζ)
    rw [toMul_zsmul, toMul_ofMul, zpow_natCast]; exact hi
  | r'' + 2, v => by
    induction v using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      obtain ⟨m₁, rfl⟩ := h₁; obtain ⟨m₂, rfl⟩ := h₂
      exact ⟨m₁ + m₂, (add_zsmul _ _ _).symm⟩
    | tmul w₁ w₂ =>
      obtain ⟨m₁, rfl⟩ := exists_zsmul_twistBasisElem ζ hpow (r'' + 1) w₁
      obtain ⟨i₂, hi₂⟩ := hpow (Additive.toMul w₂)
      have hw₂ : w₂ = (i₂.val : ℤ) • Additive.ofMul ζ := Additive.toMul.injective (by
        rw [toMul_zsmul, toMul_ofMul, zpow_natCast]; exact hi₂)
      refine ⟨m₁ * (i₂.val : ℤ), ?_⟩
      rw [hw₂, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]; rfl

private lemma isIso_twistSheafHom_unit {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) (s : ℕ) :
    IsIso (twistSheafHom π n s (twistBasisElem A n ζ s)) := by
  have : NeZero n := neZero_of_isUnit_nat hn
  have hbij : Function.Bijective (muTensorPair A n s (twistBasisElem A n ζ s)) := by
    have hsurj : Function.Surjective (muTensorPair A n s (twistBasisElem A n ζ s)) := by
      cases s with
      | zero => exact fun u ↦ ⟨u, by change (1 : ZMod n) • u = u; exact one_smul _ u⟩
      | succ s' =>
        intro x
        induction x using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ =>
          obtain ⟨u₁, rfl⟩ := h₁; obtain ⟨u₂, rfl⟩ := h₂; exact ⟨u₁ + u₂, map_add _ _ _⟩
        | tmul a u =>
          obtain ⟨m, hm⟩ := exists_zsmul_twistBasisElem ζ hpow (s' + 1) a
          refine ⟨m • u, ?_⟩
          change twistBasisElem A n ζ (s' + 1) ⊗ₜ[ℤ] (m • u) = a ⊗ₜ[ℤ] u
          rw [hm, TensorProduct.smul_tmul]
    let eDom := (muTensorGroupAddEquivULiftZMod A hn 1).trans ULift.ringEquiv.toAddEquiv
    let eCod := (muTensorGroupAddEquivULiftZMod A hn (s + 1)).trans ULift.ringEquiv.toAddEquiv
    have hbijZ := (Finite.surjective_iff_bijective).mp
      (eCod.surjective.comp (hsurj.comp eDom.symm.surjective))
    exact ⟨fun a b h ↦ eDom.injective (hbijZ.1 (by simp [h])), hsurj⟩
  let eG : muTensorGroup A n 1 ≃+ muTensorGroup A n (s + 1) := AddEquiv.ofBijective _ hbij
  have := isIso_smallEtaleMuTensorConstHom π hn 1
  have := isIso_smallEtaleMuTensorConstHom π hn (s + 1)
  have hsq : smallEtaleMuTensorConstHom π n 1 ≫
      (smallEtaleMuTensorOneIso X n).hom ≫ twistSheafHom π n s (twistBasisElem A n ζ s) =
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map eG.toAddCommGrpIso.hom ≫
        smallEtaleMuTensorConstHom π n (s + 1) := by
    have hcancel : (smallEtaleMuTensorOneIso X n).hom ≫
        twistSheafHom π n s (twistBasisElem A n ζ s) =
        (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _ :=
      Iso.hom_inv_id_assoc (smallEtaleMuTensorOneIso X n) _
    rw [hcancel]
    change (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _ ≫
        (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _ =
      (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _ ≫
        (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1; apply NatTrans.ext; funext U
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro u
    exact (muTensorPair_map ((Scheme.ΓSpecIso (.of A)).inv ≫ (U.unop.hom ≫ π).appTop).hom
      n s (twistBasisElem A n ζ s) u).symm
  have : IsIso (smallEtaleMuTensorConstHom π n 1 ≫ (smallEtaleMuTensorOneIso X n).hom ≫
      twistSheafHom π n s (twistBasisElem A n ζ s)) := hsq ▸ inferInstance
  have : IsIso ((smallEtaleMuTensorOneIso X n).hom ≫
      twistSheafHom π n s (twistBasisElem A n ζ s)) :=
    IsIso.of_isIso_comp_left (smallEtaleMuTensorConstHom π n 1) _
  exact IsIso.of_isIso_comp_left (smallEtaleMuTensorOneIso X n).hom _

private lemma exists_zsmul_twistingEtaleClass (A : Type u) [CommRing A] [IsLocalRing A]
    (p : (projectiveLine A).smallEtaleGm.H 1) : ∃ m : ℤ, m • twistingEtaleClass A = p := by
  let X := projectiveLine A
  let e1 := zariskiToEtaleLerayEdgeGmOneAddEquiv X
  let eI := smallEtaleGmPushforwardIsoAdditiveUnitSheaf X
  let e3 := projectiveLineZariskiH1Equiv A
  let q := e1.symm p
  refine ⟨e3.symm (Sheaf.H.map eI.hom 1 q), ?_⟩
  have hq : Sheaf.H.map eI.inv 1 (e3 (e3.symm (Sheaf.H.map eI.hom 1 q))) = q := by
    rw [e3.apply_symm_apply, ← Sheaf.H.map_comp_apply, eI.hom_inv_id, Sheaf.H.map_id_apply]
  have h1 : twistingEtaleClass A = e1 (Sheaf.H.map eI.inv 1 (e3 1)) := by
    change zariskiToEtaleLerayEdge X X.smallEtaleGm 1
      (Sheaf.H.map eI.inv 1 (twistingZariskiClass A)) = _
    rw [zariskiToEtaleLerayEdgeGmOneAddEquiv_apply, projectiveLineZariskiH1Equiv_one]
  rw [h1, ← map_zsmul, ← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one, hq, e1.apply_symm_apply]

/-- **Unconditional `H¹_ét(ℙ¹_A, μ_n^{⊗ r}) = 0`**: for every strictly Henselian local ring `A`,
every `n` invertible in `A`, and every twist `r ≥ 0`, `H¹_ét(ℙ¹_A, μ_n^{⊗ r})` vanishes. -/
theorem projLine_H1_muTensor_subsingleton (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H 1) :=
  subsingleton_projectiveLine_H1_muTensor A hn r (h90_surj (projectiveLine A))

/-- **Unconditional degree-`0` proper base change for `ℙ¹_A → Spec A`** for all twists `r ≥ 0`. -/
theorem projLine_pbc_zero_bijective (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r 0) :=
  properBaseChangeProjectiveLine_zero_bijective A hn r

/-- **Unconditional degree-`1` proper base change for `ℙ¹_A → Spec A`** for all twists `r ≥ 0`. -/
theorem projLine_pbc_one_bijective (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r 1) :=
  properBaseChangeProjectiveLine_one_bijective A hn r
    (h90_surj (projectiveLine A))
    (h90_surj (projectiveLine (IsLocalRing.ResidueField A)))

/-- **Unconditional degree-`2` Chern-twist injection on `ℙ¹_A`**: for every strictly Henselian
local ring `A`, `chernTwistMap A n _ s : μ_n(A)^{⊗ s} →+ H²_ét(ℙ¹_A, μ_n^{⊗ (s + 1)})` is
injective. -/
theorem projLine_chernTwist_injective (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Injective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) :=
  chernTwistMap_injective A hn s (h90_surj (projectiveLine A))

/-- **Unconditional degree-`2` Chern-twist isomorphism on `ℙ¹_k`** over any separably closed field
`k` (including imperfect positive-characteristic fields) with `IsUnit (n : k)`. -/
theorem projLine_chernTwist_bijective_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    {n : ℕ} (hn : IsUnit (n : k)) (s : ℕ) :
    Function.Bijective (chernTwistMap k n (isUnit_nat_projectiveLine hn) s) := by
  have : IsSepClosed (IsLocalRing.ResidueField k) := isSepClosed_res_of_field k
  have : NeZero n := neZero_of_isUnit_nat hn
  have hinj := projLine_chernTwist_injective k hn s
  let eDom : muTensorGroup k n s ≃+ ZMod n :=
    (muTensorGroupAddEquivULiftZMod k hn s).trans ULift.ringEquiv.toAddEquiv
  let eCod : (smallEtaleMuTensor (projectiveLine k) n (s + 1)).H 2 ≃+ ZMod n :=
    (sheafHAddEquiv (smallEtaleMuTensorIsoMu (projectiveLine k ↘ Spec (.of k)) hn (s + 1)) 2).trans
      (projLineH2MuAddEquiv k n hn)
  have hbijZ : Function.Bijective
      (eCod ∘ chernTwistMap k n (isUnit_nat_projectiveLine hn) s ∘ eDom.symm) :=
    (Finite.injective_iff_bijective).mp (eCod.injective.comp (hinj.comp eDom.symm.injective))
  refine ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := hbijZ.2 (eCod y)
  exact ⟨eDom.symm z, eCod.injective hz⟩

/-- **Unconditional higher-degree vanishing on `ℙ¹_k`**: `H^{q+3}_ét(ℙ¹_k, μ_n^{⊗ r}) = 0` for
every separably closed field `k` with `IsUnit (n : k)`, every `q ≥ 0`, and every twist `r ≥ 0`. -/
theorem projLine_H_add_three_muTensor_subsingleton_of_isSepClosed (k : Type u) [Field k]
    [IsSepClosed k] {n : ℕ} (hn : IsUnit (n : k)) (r q : ℕ) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine k) n r).H (q + 3)) := by
  have : IsSepClosed (IsLocalRing.ResidueField k) := isSepClosed_res_of_field k
  have : NeZero n := neZero_of_isUnit_nat hn
  have hmu : Subsingleton (((projectiveLine k).smallEtaleMu n).H (q + 3)) :=
    subsingleton_projLine_H_mu_of_ne_zero_ne_two k n hn (by omega) (by omega)
  exact subsingleton_of_inj
    (sheafHAddEquiv (smallEtaleMuTensorIsoMu (projectiveLine k ↘ Spec (.of k)) hn r)
      (q + 3)).injective hmu

private lemma kummer_δ1_surj_iff_gmH2_nTorsion (X : Scheme.{u}) (n : ℕ)
    (hnX : IsUnit (n : Γ(X, ⊤))) :
    Function.Surjective (Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex X n hnX)
        1 2 rfl) ↔
      ∀ x : X.smallEtaleGm.H 2, n • x = 0 → x = 0 := by
  have hK := Scheme.shortExact_smallEtaleKummerShortComplex X n hnX
  refine ⟨fun hsurj x hx ↦ ?_, fun htor z ↦ ?_⟩
  · have hx' : Sheaf.H.map (X.smallEtalePowHom n) 2 x = 0 :=
      (Scheme.map_smallEtalePowHom_apply X n 2 x).trans hx
    obtain ⟨z, hz⟩ := (Sheaf.H.exact_map_map hK 2 x).mp hx'
    obtain ⟨p, rfl⟩ := hsurj z
    exact hz.symm.trans ((Sheaf.H.exact_δ_map hK 1 2 rfl (Sheaf.H.δ hK 1 2 rfl p)).mpr ⟨p, rfl⟩)
  · refine (Sheaf.H.exact_δ_map hK 1 2 rfl z).mp (htor _ ?_)
    exact (Scheme.map_smallEtalePowHom_apply X n 2
      (Sheaf.H.map (X.smallEtaleMuToGm n) 2 z)).symm.trans
      ((Sheaf.H.exact_map_map hK 2 _).mpr ⟨z, rfl⟩)

private lemma bijective_iff_injective_of_comp {α β γ : Type*} {f : α → β} {g : β → γ} {h : α → γ}
    (hf : Function.Injective f) (hcomp : g ∘ f = h) (hh : Function.Bijective h) :
    Function.Bijective f ↔ Function.Injective g := by
  constructor
  · intro hfb x y hxy
    obtain ⟨a, rfl⟩ := hfb.2 x; obtain ⟨b, rfl⟩ := hfb.2 y
    exact congrArg f (hh.1 ((congrFun hcomp a).symm.trans (hxy.trans (congrFun hcomp b))))
  · intro hg
    refine ⟨hf, fun y ↦ ?_⟩
    obtain ⟨a, ha⟩ := hh.2 (g y)
    exact ⟨a, hg ((congrFun hcomp a).trans ha)⟩

/-- **Characteristic-`p`-safe degree-`2` Kummer equivalence**: `chernTwistMap A n _ s` is bijective
if and only if `H²_ét(ℙ¹_A, 𝔾_m)` has trivial `n`-torsion (`∀ x, n • x = 0 → x = 0`). -/
theorem projLine_chernTwist_bijective_iff_gmH2_nTorsion (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) ↔
      ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0 := by
  let X := projectiveLine A; have hnX := isUnit_nat_projectiveLine hn
  have hK := Scheme.shortExact_smallEtaleKummerShortComplex X n hnX
  obtain ⟨ζ, _, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
  have := isIso_twistSheafHom_unit (X ↘ Spec (.of A)) hn ζ hpow s
  let eT := sheafHAddEquiv (asIso (twistSheafHom (X ↘ Spec (.of A)) n s
    (twistBasisElem A n ζ s))) 2
  have hsurj_iff : Function.Surjective (chernTwistMap A n hnX s) ↔
      Function.Surjective (Sheaf.H.δ hK 1 2 rfl) := by
    have hch : eT (twistingFirstChernClass A n hnX) =
        chernTwistMap A n hnX s (twistBasisElem A n ζ s) :=
      (chernTwistMap_apply A n hnX s (twistBasisElem A n ζ s)).symm
    constructor
    · intro hsurj z
      let z' : (X.smallEtaleMu n).H 2 := z
      obtain ⟨a, ha⟩ := hsurj (eT z')
      obtain ⟨m, rfl⟩ := exists_zsmul_twistBasisElem ζ hpow s a
      refine ⟨m • twistingEtaleClass A, eT.injective ?_⟩
      have hδm : (Sheaf.H.δ hK 1 2 rfl) (m • twistingEtaleClass A) =
          m • twistingFirstChernClass A n hnX := by
        change (Sheaf.H.δ hK 1 2 rfl) (m • twistingEtaleClass A) =
          m • (Sheaf.H.δ hK 1 2 rfl) (twistingEtaleClass A)
        exact map_zsmul (Sheaf.H.δ hK 1 2 rfl) m (twistingEtaleClass A)
      rw [hδm, map_zsmul, hch, ← map_zsmul]; exact ha
    · intro hsurj y
      obtain ⟨z, rfl⟩ := eT.surjective y
      obtain ⟨p, hp⟩ := hsurj z
      obtain ⟨m, rfl⟩ := exists_zsmul_twistingEtaleClass A p
      refine ⟨m • twistBasisElem A n ζ s, ?_⟩
      rw [map_zsmul, ← hch, ← map_zsmul, ← hp]
      refine congrArg eT ?_
      change m • (Sheaf.H.δ hK 1 2 rfl) (twistingEtaleClass A) =
        (Sheaf.H.δ hK 1 2 rfl) (m • twistingEtaleClass A)
      exact (map_zsmul (Sheaf.H.δ hK 1 2 rfl) m (twistingEtaleClass A)).symm
  exact ⟨fun hbij ↦ (kummer_δ1_surj_iff_gmH2_nTorsion X n hnX).mp (hsurj_iff.mp hbij.2),
    fun htor ↦ ⟨projLine_chernTwist_injective A hn s,
      hsurj_iff.mpr ((kummer_δ1_surj_iff_gmH2_nTorsion X n hnX).mpr htor)⟩⟩

/-- `chernTwistMap A n _ s` is bijective iff closed-fiber restriction is injective on
`H²_ét(ℙ¹_A, μ_n)`. -/
theorem projLine_chernTwist_bijective_iff_pullback_two_injective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) ↔
      Function.Injective
        (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2) := by
  let k := IsLocalRing.ResidueField A
  have hnk : IsUnit (n : k) := isUnit_nat_map_hom (IsLocalRing.residue A) hn
  have h0_iff := bijective_iff_injective_of_comp (projLine_chernTwist_injective A hn 0)
    (funext fun a ↦ chernTwistMap_pullback (IsLocalRing.residue A) n _ _ 0 a)
    ((projLine_chernTwist_bijective_of_isSepClosed k hnk 0).comp
      (muTensorGroupResidueEquiv A hn 0).bijective)
  exact (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn s).trans
    ((projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn 0).symm.trans h0_iff)

/-- Higher-degree vanishing for all twists `r ≥ 0` from `H^{q+3}_ét(ℙ¹_A, μ_n) = 0`. -/
theorem projLine_H_add_three_muTensor_subsingleton_of_mu (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r q : ℕ)
    (hvan : Subsingleton (((projectiveLine A).smallEtaleMu n).H (q + 3))) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H (q + 3)) :=
  subsingleton_of_inj
    (sheafHAddEquiv (smallEtaleMuTensorIsoMu (projectiveLine A ↘ Spec (.of A)) hn r)
      (q + 3)).injective hvan

end LowDegreeAndKummer

end PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange
