/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Polynomial.Laurent
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjHyperplaneFiber
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative

import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.RingTheory.Nakayama
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleTwistLine

/-!
# Strict-Local Chart Pullbacks, Derived Concentration, and Module-Sheaf Relative `Ext`

Unconditional algebraic, derived-categorical, and small-étale cohomology foundations for hyperplane
purity under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Strict-local chart pullbacks and Laurent connectedness**: $\mathbb{A}^1$- and
   $\mathbb{G}_m$-base-change isomorphisms for $\pi_p$ and $\pi_p^\circ$, connectedness of
   $A[X, X^{-1}]$ over any local ring $A$ via Nakayama's lemma, $\mu_n$-bijections over strictly
   Henselian local rings, and $H^0_{\mathrm{ét}}(\mathrm{Spec}(A), \mu_n^{\otimes 0}) \simeq+
   \mathbb{Z}/n\mathbb{Z}$.
2. **Derived concentration for exact left adjoints**: degree-$d$ concentration
   $\mathrm{Ext}^r(A, R^d F) \simeq+ \mathrm{Ext}^{r+d}(L A, F)$ and Thom-class bijectivity.
3. **Module-sheaf $H'$-acyclicity and relative `Ext` comparison**: $H'$-acyclicity of injective
   module sheaves, $U(R^q f_*^{\mathrm{Mod}} F) \cong R^q f_*^{\mathrm{Ab}} U(F)$, and
   $\mathrm{Ext}^q(\Lambda_{V, U}, F) \simeq+ H^q(V, U; U(F))$.

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. III & Ch. VI §5.
-/

public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open HomogeneousLocalization TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped Polynomial LaurentPolynomial TensorProduct PaperLib
universe u v w
namespace PaperLib

/-! ### 1. Strict-Local Chart Pullbacks and Laurent-Ring Connectedness -/
section StrictLocalChartsAndLaurent

private lemma isPushout_commRingCat_poly {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A) :
    IsPushout (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (Polynomial.mapRingHom φ))
      (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    (by ext r; simp)
    (fun s ↦ CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom Polynomial.X)))
    (fun s ↦ by
      apply CommRingCat.hom_ext; refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
      · change Polynomial.eval₂ s.inr.hom (s.inl.hom Polynomial.X)
            (Polynomial.map φ (Polynomial.C r)) = s.inl.hom (Polynomial.C r)
        rw [Polynomial.map_C, Polynomial.eval₂_C]
        exact (congrArg (fun g : CommRingCat.of R ⟶ s.pt ↦ g.hom r) s.condition).symm
      · simp)
    (fun s ↦ by apply CommRingCat.hom_ext; ext a; simp)
    (fun s m hm1 hm2 ↦ by
      apply CommRingCat.hom_ext; refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · have h2 := congrArg (fun g : CommRingCat.of A ⟶ s.pt ↦ g.hom a) hm2
        simpa using h2
      · simpa using congrArg (fun g : CommRingCat.of R[X] ⟶ s.pt ↦ g.hom Polynomial.X) hm1))

/-- Base-change pullback square identifying the pullback of $\pi_p : W \to \mathbb{P}^{d-1}_R$
along any affine map $\mathrm{Spec}(A) \to D_+(Y_k) \hookrightarrow \mathbb{P}^{d-1}_R$ with
$\mathbb{A}^1_A = \mathrm{Spec}(A[X])$. -/
theorem projSpacePuncturedChart_isPullback_specPoly (R A : Type u) [CommRing R] [CommRing A]
    (d : ℕ) (k : Fin d) (φ : Away (projSpaceGrading R d) (projSpaceCoord R d k) →+* A) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
        Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingEquiv R d k).toRingHom) ≫
        projSpacePuncturedChartIncl R d k)
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])))
      (projSpacePuncturedProj R d)
      (Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
          (projSpaceCoord_mem R d k) one_pos) := by
  let 𝒜 := projSpaceGrading R d; let Yk := projSpaceCoord R d k
  let ℬ := projSpaceGrading R (d + 1); let Xk := projSpaceCoord R (d + 1) k.castSucc
  have hkA := projSpaceCoord_mem R d k; have hkB := projSpaceCoord_mem R (d + 1) k.castSucc
  let eC := projSpacePuncturedChartRingEquiv R d k
  have hpre : (projSpacePuncturedProj R d) ⁻¹ᵁ (Proj.awayι 𝒜 Yk hkA one_pos).opensRange =
      (projSpacePuncturedChartIncl R d k).opensRange := by
    apply Opens.ext; ext w; rw [Proj.opensRange_awayι, projSpacePuncturedProj_preimage_basicOpen]
    constructor
    · intro hw
      have hmem : (projSpacePuncturedOpen R d).ι w ∈ (Proj.awayι ℬ Xk hkB one_pos).opensRange := by
        rw [Proj.opensRange_awayι]; exact hw
      obtain ⟨z, hz⟩ := hmem
      refine ⟨z, (projSpacePuncturedOpen R d).ι.isOpenEmbedding.injective ?_⟩
      change (projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι) z = _
      rw [projSpacePuncturedChartIncl_comp_ι]; exact hz
    · rintro ⟨z, rfl⟩
      change (projSpacePuncturedChartIncl R d k ≫ (projSpacePuncturedOpen R d).ι) z ∈
        Proj.basicOpen ℬ Xk
      rw [projSpacePuncturedChartIncl_comp_ι, ← Proj.opensRange_awayι ℬ Xk hkB one_pos]
      exact ⟨z, rfl⟩
  have hSq1 : IsPullback (projSpacePuncturedChartIncl R d k)
      (Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)))
      (projSpacePuncturedProj R d) (Proj.awayι 𝒜 Yk hkA one_pos) :=
    (IsOpenImmersion.isPullback
      (Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)))
      (projSpacePuncturedChartIncl R d k)
      (Proj.awayι 𝒜 Yk hkA one_pos)
      (projSpacePuncturedProj R d)
      (projSpacePuncturedChartIncl_comp_proj R d k) hpre).flip
  have hCeq : CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k) =
      CommRingCat.ofHom (Polynomial.C : Away 𝒜 Yk →+* (Away 𝒜 Yk)[X]) ≫
        CommRingCat.ofHom eC.symm.toRingHom := by
    apply CommRingCat.hom_ext; refine RingHom.ext fun z ↦ ?_
    change projSpacePuncturedChartRingHom R d k z = eC.symm (Polynomial.C z)
    exact (eC.injective <| (RingEquiv.apply_symm_apply _ _).trans
      (projSpacePuncturedChartRingEquiv_chartRingHom R d k z).symm).symm
  have hPo : IsPushout (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k))
      (CommRingCat.ofHom φ)
      (CommRingCat.ofHom eC.toRingHom ≫ CommRingCat.ofHom (Polynomial.mapRingHom φ))
      (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) :=
    IsPushout.of_iso (isPushout_commRingCat_poly φ) (Iso.refl _)
      eC.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans hCeq.symm) (by simp)
      (by
        change CommRingCat.ofHom (Polynomial.mapRingHom φ) ≫ 𝟙 _ =
          CommRingCat.ofHom eC.symm.toRingHom ≫ CommRingCat.ofHom eC.toRingHom ≫
            CommRingCat.ofHom (Polynomial.mapRingHom φ)
        rw [Category.comp_id, ← Category.assoc, ← CommRingCat.ofHom_comp,
          RingEquiv.toRingHom_comp_symm_toRingHom, CommRingCat.ofHom_id, Category.id_comp])
      (by simp)
  have hSq2 : IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
        Spec.map (CommRingCat.ofHom eC.toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])))
      (Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingHom R d k)))
      (Spec.map (CommRingCat.ofHom φ)) := by
    have hpb := IsPullback.map Scheme.Spec hPo.op.flip
    rw [op_comp, Functor.map_comp] at hpb
    exact hpb
  simpa only [Category.assoc] using hSq2.paste_horiz hSq1

/-- Base change of $\pi_p : W \to \mathbb{P}^{d-1}_R$ along any affine map
$\mathrm{Spec}(A) \to D_+(Y_k) \hookrightarrow \mathbb{P}^{d-1}_R$ is isomorphic to
$\mathbb{A}^1_A = \mathrm{Spec}(A[X])$. -/
@[expose] def projSpacePuncturedProjPullbackIsoSpecPoly (R A : Type u) [CommRing R] [CommRing A]
    (d : ℕ) (k : Fin d) (φ : Away (projSpaceGrading R d) (projSpaceCoord R d k) →+* A) :
    pullback (projSpacePuncturedProj R d)
        (Spec.map (CommRingCat.ofHom φ) ≫
          Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
            (projSpaceCoord_mem R d k) one_pos) ≅
      Spec (.of A[X]) :=
  (projSpacePuncturedChart_isPullback_specPoly R A d k φ).isoPullback.symm

/-- Base change of $\pi_p^\circ : W^\circ \to \mathbb{P}^{d-1}_R$ along any affine map
$\mathrm{Spec}(A) \to D_+(Y_k) \hookrightarrow \mathbb{P}^{d-1}_R$ is isomorphic to
$\mathbb{G}_{m,A} = \mathrm{Spec}(A[X]_X)$. -/
@[expose] def projSpacePuncturedOpenComplProjPullbackIsoSpecLaurent (R A : Type u) [CommRing R]
    [CommRing A] (d : ℕ) (k : Fin d)
    (φ : Away (projSpaceGrading R d) (projSpaceCoord R d k) →+* A) :
    pullback ((projSpacePuncturedExcisionSquare R d).openComplPullback.ι ≫
        projSpacePuncturedProj R d)
        (Spec.map (CommRingCat.ofHom φ) ≫
          Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
            (projSpaceCoord_mem R d k) one_pos) ≅
      Spec (.of (Localization.Away (Polynomial.X : A[X]))) := by
  let ℬ := projSpaceGrading R (d + 1); let D := projSpacePuncturedExcisionSquare R d
  have hkB := projSpaceCoord_mem R (d + 1) k.castSucc
  let eC := projSpacePuncturedChartRingEquiv R d k
  let fW : Spec (.of A[X]) ⟶ (projSpacePuncturedOpen R d).toScheme :=
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
      Spec.map (CommRingCat.ofHom eC.toRingHom) ≫ projSpacePuncturedChartIncl R d k
  have hSqA1 := projSpacePuncturedChart_isPullback_specPoly R A d k φ
  let jL : Spec (.of (Localization.Away (Polynomial.X : A[X]))) ⟶ Spec (.of A[X]) :=
    Spec.map (CommRingCat.ofHom (algebraMap A[X] (Localization.Away (Polynomial.X : A[X]))))
  have hpre : fW ⁻¹ᵁ D.openComplPullback.ι.opensRange = jL.opensRange := by
    have hX : eC (Away.isLocalizationElem hkB (projSpaceLastCoord_mem R d)) = Polynomial.X := by
      have h1 : Away.isLocalizationElem hkB (projSpaceLastCoord_mem R d) =
          Away.mk ℬ hkB 1 (projSpaceLastCoord R d)
            (by rw [one_smul]; exact projSpaceLastCoord_mem R d) := by
        apply HomogeneousLocalization.val_injective
        rw [Away.isLocalizationElem, Away.val_mk, Away.val_mk, pow_one]
      rw [h1, projSpacePuncturedChartRingEquiv_lastOver]
    have hrangeL : jL.opensRange = PrimeSpectrum.basicOpen (Polynomial.X : A[X]) :=
      SetLike.ext'_iff.mpr (PrimeSpectrum.localization_away_comap_range
        (Localization.Away (Polynomial.X : A[X])) (Polynomial.X : A[X]))
    have hpre_away : Proj.awayι ℬ (projSpaceCoord R (d + 1) k.castSucc) hkB one_pos ⁻¹ᵁ
        Proj.basicOpen ℬ (projSpaceLastCoord R d) =
        PrimeSpectrum.basicOpen (Away.isLocalizationElem hkB (projSpaceLastCoord_mem R d)) :=
      Proj.awayι_preimage_basicOpen ℬ hkB one_pos (projSpaceLastCoord_mem R d) one_pos
    have hfW_comp : fW ≫ (projSpacePuncturedOpen R d).ι =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
          Spec.map (CommRingCat.ofHom eC.toRingHom) ≫
          Proj.awayι ℬ (projSpaceCoord R (d + 1) k.castSucc) hkB one_pos := by
      dsimp only [fW]
      rw [Category.assoc, Category.assoc, projSpacePuncturedChartIncl_comp_ι]
    rw [hrangeL, Scheme.Opens.opensRange_ι]
    change fW ⁻¹ᵁ ((projSpacePuncturedOpen R d).ι ⁻¹ᵁ D.openCompl) = _
    rw [← Scheme.Hom.comp_preimage, projSpacePuncturedExcisionSquare_openCompl, hfW_comp,
      Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hpre_away,
      SpecMap_preimage_basicOpen, SpecMap_preimage_basicOpen]
    congr 1
    change Polynomial.map φ (eC (Away.isLocalizationElem hkB (projSpaceLastCoord_mem R d))) =
      Polynomial.X
    rw [hX, Polynomial.map_X]
  let fOpen : Spec (.of (Localization.Away (Polynomial.X : A[X]))) ⟶ D.openComplPullback.toScheme :=
    IsOpenImmersion.lift D.openComplPullback.ι (jL ≫ fW) <| by
      rintro _ ⟨q, rfl⟩
      have hmem : jL q ∈ jL.opensRange := ⟨q, rfl⟩
      rw [← hpre] at hmem; exact hmem
  have hSqOpen : IsPullback fOpen jL D.openComplPullback.ι fW :=
    IsOpenImmersion.isPullback fOpen jL D.openComplPullback.ι fW
      (IsOpenImmersion.lift_fac _ _ _).symm hpre
  exact (hSqOpen.paste_vert hSqA1).isoPullback.symm

/-- Canonical ring equivalence $A[T, T^{-1}] \simeq A[X]_X$. -/
@[expose] def laurentEquivLocalizationAway (A : Type u) [CommRing A] :
    A[T;T⁻¹] ≃+* Localization.Away (Polynomial.X : A[X]) :=
  (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : A[X]))
    A[T;T⁻¹] (Localization.Away (Polynomial.X : A[X]))).toRingEquiv

/-- Over any local ring $A$, the Laurent polynomial ring $A[T, T^{-1}]$ is connected (has only
trivial idempotents $0$ and $1$). -/
theorem laurent_isIdempotentElem_eq_zero_or_one {A : Type u} [CommRing A] [IsLocalRing A]
    (e : A[T;T⁻¹]) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let k := IsLocalRing.ResidueField A
  let res : A[T;T⁻¹] →+* k[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (IsLocalRing.residue A)
  have hres : IsIdempotentElem (res e) := he.map res
  have hzero : ∀ f : A[T;T⁻¹], IsIdempotentElem f → res f = 0 → f = 0 := by
    intro f hf hrf; classical
    let I : Ideal A := Ideal.span (f.coeff.support.image f.coeff : Set A)
    have hIfg : I.FG := ⟨f.coeff.support.image f.coeff, by simp [I]⟩
    have hcoeff_mem (m : ℤ) : f.coeff m ∈ I := by
      by_cases hm : m ∈ f.coeff.support
      · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm))
      · rw [Finsupp.notMem_support_iff.mp hm]; exact zero_mem I
    have hIjac : I ≤ Ring.jacobson A := by
      rw [Ideal.span_le]; intro a ha
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      have hres0 : IsLocalRing.residue A (f.coeff m) = 0 := by
        have hc := congrArg (fun p : k[T;T⁻¹] ↦ p.coeff m) hrf
        simpa only [res, AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply] using hc
      have hmem : f.coeff m ∈ IsLocalRing.maximalIdeal A := by
        rw [← IsLocalRing.ker_residue]; exact RingHom.mem_ker.mpr hres0
      have hjac : f.coeff m ∈ Ring.jacobson A := by
        rw [Ring.mem_jacobson_iff]
        intro y
        by_contra hnu1
        have h1 : f.coeff m * y + 1 ∈ IsLocalRing.maximalIdeal A :=
          (IsLocalRing.mem_maximalIdeal _).mpr hnu1
        have hsub : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
          simpa using sub_mem h1 (Ideal.mul_mem_right y _ hmem)
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          (Ideal.eq_top_of_isUnit_mem _ hsub isUnit_one)
      exact hjac
    have hIle : I ≤ I • I := by
      rw [Ideal.span_le]; intro a ha
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      have hfm : f.coeff m = (f * f).coeff m := congrArg (fun p : A[T;T⁻¹] ↦ p.coeff m) hf.symm
      rw [hfm, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Ideal.sum_mem _ fun m₁ _ ↦ ?_
      rw [Finsupp.sum]
      refine Ideal.sum_mem _ fun m₂ _ ↦ ?_
      split_ifs
      · exact Submodule.smul_mem_smul (hcoeff_mem m₁) (hcoeff_mem m₂)
      · exact zero_mem _
    have hIbot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson I I hIfg hIle hIjac
    ext m; have hm : f.coeff m ∈ (⊥ : Ideal A) := hIbot ▸ hcoeff_mem m
    exact Ideal.mem_bot.mp hm
  have hcases : res e = 0 ∨ res e = 1 :=
    (mul_eq_zero.mp hres.mul_one_sub_self).imp_right fun h ↦ (sub_eq_zero.mp h).symm
  rcases hcases with h0 | h1
  · exact Or.inl (hzero e he h0)
  · right
    have h1e : IsIdempotentElem (1 - e) := he.one_sub
    have h1e0 : 1 - e = 0 := hzero (1 - e) h1e (by rw [map_sub, map_one, h1, sub_self])
    exact (sub_eq_zero.mp h1e0).symm

/-- Over any local ring $A$, `Localization.Away (Polynomial.X : A[X])` has no nontrivial
idempotents. -/
theorem localizationAwayX_isIdempotentElem_eq_zero_or_one {A : Type u} [CommRing A] [IsLocalRing A]
    (e : Localization.Away (Polynomial.X : A[X])) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let eqv := laurentEquivLocalizationAway A
  rcases laurent_isIdempotentElem_eq_zero_or_one (eqv.symm e) (he.map eqv.symm.toRingHom) with
    h0 | h1
  · exact Or.inl (eqv.symm.injective (h0.trans (map_zero eqv.symm).symm))
  · exact Or.inr (eqv.symm.injective (h1.trans (map_one eqv.symm).symm))

private lemma rootsOfUnity_bijective_of_connected {A S : Type u} [CommRing A] [CommRing S]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [Nontrivial S]
    (φ : A →+* S) (hconn : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1)
    {n : ℕ} (hn : IsUnit (n : A)) :
    Function.Bijective (restrictRootsOfUnity φ n) := by
  obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hpow u₁; obtain ⟨j, rfl⟩ := hpow u₂
    by_cases hij : i = j
    · rw [hij]
    · exfalso
      have h0 : φ (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val) = 0 := by
        rw [map_sub, map_pow, map_pow]
        exact sub_eq_zero.mpr (by
          simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, restrictRootsOfUnity,
            MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, MonoidHom.coe_ofClass,
            map_pow] using congrArg (fun z : rootsOfUnity n S ↦ (z.1 : S)) hu)
      exact ((hsep i j hij).map φ).ne_zero h0
  · let z : Aˣ := ζ.1; let uinv : A := (hn.unit⁻¹ : Aˣ)
    let e (i : Fin n) : S :=
      φ uinv * ∑ k ∈ Finset.range n, (φ ((↑z⁻¹ : A) ^ i.val) * ((u : Sˣ) : S)) ^ k
    have hzinvpow : (↑z⁻¹ : A) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, inv_pow,
        show z ^ n = 1 from Units.ext ((mem_rootsOfUnity' n z).mp ζ.2), inv_one]; rfl
    have hsum : (∑ i : Fin n, e i) = 1 := by
      have hs : (∑ i : Fin n, e i) = φ uinv * ∑ k ∈ Finset.range n, ((u : Sˣ) : S) ^ k *
            ∑ i ∈ Finset.range n, (φ ((↑z⁻¹ : A) ^ k)) ^ i := by
        simp only [e, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
          (fun i ↦ ((u : Sˣ) : S) ^ k * (φ ((↑z⁻¹ : A) ^ k)) ^ i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i.val k, pow_mul, map_pow, mul_comm]
      rw [hs, Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, map_one, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, uinv, ← map_natCast φ, ← map_mul, hn.val_inv_mul]
      · intro k hk hk0
        have hunit : IsUnit ((↑z⁻¹ : A) ^ k - 1) := by
          have hz1 : (↑z⁻¹ : A) ^ k * (z : A) ^ k = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
          rw [show (↑z⁻¹ : A) ^ k - 1 = -((↑z⁻¹ : A) ^ k) * ((z : A) ^ k - 1) by
            linear_combination hz1]
          exact (IsUnit.neg ((Units.val_pow_eq_pow_val z⁻¹ k).symm ▸ (z⁻¹ ^ k).isUnit)).mul
            (by simpa only [pow_zero] using (hsep ⟨k, Finset.mem_range.mp hk⟩
              ⟨0, Nat.pos_of_ne_zero hn0⟩ (fun h ↦ hk0 (congrArg Fin.val h))))
        have hgeom := geom_sum_mul (φ ((↑z⁻¹ : A) ^ k)) n
        rw [← map_pow, ← pow_mul, mul_comm k n, pow_mul, hzinvpow, one_pow, map_one,
          sub_self, ← map_one φ, ← map_sub] at hgeom
        rw [(hunit.map φ).mul_left_eq_zero.mp hgeom, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)) h0
    have hmul (i : Fin n) : e i * (((u : Sˣ) : S) - φ (((ζ : Aˣ) : A) ^ i.val)) = 0 := by
      let w : S := φ ((↑z⁻¹ : A) ^ i.val) * ((u : Sˣ) : S)
      have hgeom : (∑ k ∈ Finset.range n, w ^ k) * (w - 1) = 0 := by
        rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm i.val n, pow_mul, hzinvpow,
          one_pow, map_one, one_mul, (mem_rootsOfUnity' n (u : Sˣ)).mp u.2, sub_self]
      have hsub : φ ((z : A) ^ i.val) * (w - 1) = ((u : Sˣ) : S) - φ ((z : A) ^ i.val) := by
        have hz1 : φ ((z : A) ^ i.val) * φ ((↑z⁻¹ : A) ^ i.val) = 1 := by
          rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
        linear_combination ((u : Sˣ) : S) * hz1
      dsimp only [e]; rw [← hsub]; linear_combination (φ uinv * φ ((z : A) ^ i.val)) * hgeom
    have horth (i j : Fin n) (hij : i ≠ j) : e i * e j = 0 := by
      have hdiff : e i * e j * (φ ((z : A) ^ i.val) - φ ((z : A) ^ j.val)) = 0 := by
        linear_combination e i * hmul j - e j * hmul i
      rw [← map_sub] at hdiff
      exact ((hsep i j hij).map φ).mul_left_eq_zero.mp hdiff
    have hidem (i : Fin n) : IsIdempotentElem (e i) := by
      change e i * e i = e i
      have h1 : e i * (∑ j : Fin n, e j) = e i := by rw [hsum, mul_one]
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h1
      exact h1
    have hex : ∃ i : Fin n, e i = 1 := by
      by_contra hall; push Not at hall
      have h0 : (∑ i : Fin n, e i) = 0 := Finset.sum_eq_zero fun i _ ↦
        (hconn (e i) (hidem i)).resolve_right (hall i)
      exact zero_ne_one (h0.symm.trans hsum)
    obtain ⟨i, hi⟩ := hex
    refine ⟨ζ ^ i.val, Subtype.ext (Units.ext ?_)⟩
    have hmi := hmul i; rw [hi, one_mul, sub_eq_zero] at hmi
    simpa only [map_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val, restrictRootsOfUnity,
      MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, MonoidHom.coe_ofClass] using hmi.symm

/-- For any strictly Henselian local ring $A$ with $n \in A^\times$, the canonical map
$\mu_n(A) \to \mu_n(A[X]_X)$ is bijective. -/
theorem strictHenselian_rootsOfUnity_awayX_bijective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) :
    Function.Bijective (restrictRootsOfUnity
      ((algebraMap A[X] (Localization.Away (Polynomial.X : A[X]))).comp Polynomial.C) n) := by
  have hnt : Nontrivial (Localization.Away (Polynomial.X : A[X])) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have h01' := congrArg (laurentEquivLocalizationAway A).symm h01
    rw [map_zero, map_one] at h01'
    exact zero_ne_one (α := A) (by simpa using congrArg (fun p : A[T;T⁻¹] ↦ p.coeff 0) h01')
  exact rootsOfUnity_bijective_of_connected _
    (fun e he ↦ localizationAwayX_isIdempotentElem_eq_zero_or_one e he) hn

/-- For any strictly Henselian local ring $A$ with $n \in A^\times$, the canonical map
$\mu_n(A[X]) \to \mu_n(A[X]_X)$ is bijective. -/
theorem strictHenselian_rootsOfUnity_poly_to_awayX_bijective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) :
    Function.Bijective (restrictRootsOfUnity
      (algebraMap A[X] (Localization.Away (Polynomial.X : A[X]))) n) := by
  let φ : A →+* A[X] := Polynomial.C
  let ψ : A[X] →+* Localization.Away (Polynomial.X : A[X]) := algebraMap _ _
  have hcomp : restrictRootsOfUnity (ψ.comp φ) n =
      (restrictRootsOfUnity ψ n).comp (restrictRootsOfUnity φ n) := by
    ext u; rfl
  have hbijC : Function.Bijective (restrictRootsOfUnity (ψ.comp φ) n) :=
    strictHenselian_rootsOfUnity_awayX_bijective A hn
  have hψ_inj : Function.Injective (restrictRootsOfUnity ψ n) := by
    intro u₁ u₂ hu
    apply Subtype.ext; apply Units.ext
    have hloc : ψ (u₁.1 : A[X]) = ψ (u₂.1 : A[X]) := by
      simpa [restrictRootsOfUnity] using
        congrArg (fun w : rootsOfUnity n (Localization.Away (Polynomial.X : A[X])) ↦
          ((w.1 : (Localization.Away (Polynomial.X : A[X]))ˣ) :
            Localization.Away (Polynomial.X : A[X]))) hu
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers
      (Polynomial.X : A[X])) _).mp hloc
    have hX_reg : ∀ k : ℕ, ∀ p q : A[X], Polynomial.X ^ k * p = Polynomial.X ^ k * q → p = q := by
      intro k p q hpq
      ext j
      have hcj := congrArg (fun f : A[X] ↦ f.coeff (j + k)) hpq
      rw [mul_comm (Polynomial.X ^ k) p, mul_comm (Polynomial.X ^ k) q,
        Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_X_pow] at hcj
      exact hcj
    exact hX_reg m _ _ hm
  have hψ_surj : Function.Surjective (restrictRootsOfUnity ψ n) := fun w ↦ by
    obtain ⟨a, ha⟩ := hbijC.2 w
    exact ⟨restrictRootsOfUnity φ n a, ha⟩
  exact ⟨hψ_inj, hψ_surj⟩

/-- For any strictly Henselian local ring $A$ and $n \ne 0$,
$H^0_{\mathrm{ét}}(\mathrm{Spec}(A), \mu_n^{\otimes 0}) \simeq+ \mathbb{Z}/n\mathbb{Z}$. -/
@[expose] def strictHenselianTateTwistZeroH0Equiv (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (n : ℕ) [NeZero n] :
    (smallEtaleTateTwist (Spec (.of A)) n 0).H 0 ≃+ ZMod n := by
  let S := Spec (.of A); let Λ := ZModLift.{u} n
  let k := IsLocalRing.ResidueField A
  let s : Spec (.of k) ⟶ S := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let Φ := Scheme.pointSmallEtale s
  let T := Scheme.Etale.mk (𝟙 S); let hT := Scheme.Etale.mkIdTerminal S
  let F := smallEtaleTateTwist S n 0
  let eSec : F.H 0 ≃+ F.obj.obj (op T) := Sheaf.H.equiv₀ F hT
  have hfib_bij : Function.Bijective
      (Φ.toPresheafFiber T (Over.homMk s (Category.comp_id s)) F.obj) := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro x hx
      obtain ⟨V, g, v, hgv, hgx⟩ := (Φ.toPresheafFiber_eq_iff' T
        (Over.homMk s (Category.comp_id s)) x 0).mp (by simpa using hx)
      obtain ⟨sec, hsec, -⟩ := exists_section_of_strictHenselian A V v.left (Over.w v)
      let f : T ⟶ V := MorphismProperty.Over.homMk sec (hsec.trans (Category.id_comp _).symm)
      have hfg : f ≫ g = 𝟙 T := hT.hom_ext _ _
      have h1 := congrArg (F.obj.map f.op) hgx
      rw [map_zero, map_zero, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, hfg,
        op_id, F.obj.map_id, ConcreteCategory.id_apply] at h1
      exact h1
    · intro y
      obtain ⟨V, v, a, rfl⟩ := Φ.toPresheafFiber_jointly_surjective y
      obtain ⟨sec, hsec, hv⟩ := exists_section_of_strictHenselian A V v.left (Over.w v)
      let f : T ⟶ V := MorphismProperty.Over.homMk sec (hsec.trans (Category.id_comp _).symm)
      refine ⟨F.obj.map f.op a, ?_⟩
      have hmap : Φ.fiber.map f (Over.homMk s (Category.comp_id s)) = v :=
        Over.OverMorphism.ext hv
      have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w f
        (Over.homMk s (Category.comp_id s)) F.obj) a
      rw [hmap] at hw
      simpa [ConcreteCategory.comp_apply] using hw
  let eStalk : Φ.sheafFiber.obj F ≅ AddCommGrpCat.of (ULift.{u} (ZMod n)) :=
    (Φ.sheafFiberCompIso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).app
      (smallEtaleTateTwistMod S n 0) ≪≫
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).mapIso
      ((Functor.Monoidal.εIso (etaleStalk Λ s)).symm)
  exact eSec.trans ((AddEquiv.ofBijective _ hfib_bij).trans
    (eStalk.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift))

end StrictLocalChartsAndLaurent

/-! ### 2. Derived Purity Concentration for Exact Left Adjoints -/
section DerivedPurityAdjunction

/-- Any adjunction $L \dashv R$ between additive functors lifts to an adjunction on homotopy
categories `L.mapHomotopyCategory c ⊣ R.mapHomotopyCategory c`. -/
@[expose] def adjunctionMapHomotopyCategory {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    (adj : L ⊣ R) {ι : Type*} (c : ComplexShape ι) :
    L.mapHomotopyCategory c ⊣ R.mapHomotopyCategory c := by
  let hUnit : 𝟭 (HomotopyCategory C c) ⟶ L.mapHomotopyCategory c ⋙ R.mapHomotopyCategory c :=
    { app X := (HomotopyCategory.quotient C c).map ((adj.unit.mapHomologicalComplex c).app X.as)
      naturality {X Y} f := by
        obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C c).map_surjective f
        change (HomotopyCategory.quotient C c).map g ≫
            (HomotopyCategory.quotient C c).map ((adj.unit.mapHomologicalComplex c).app Y.as) =
          (HomotopyCategory.quotient C c).map ((adj.unit.mapHomologicalComplex c).app X.as) ≫
            (HomotopyCategory.quotient C c).map (((L ⋙ R).mapHomologicalComplex c).map g)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (HomotopyCategory.quotient C c).map
          ((adj.unit.mapHomologicalComplex c).naturality g) }
  let hCounit : R.mapHomotopyCategory c ⋙ L.mapHomotopyCategory c ⟶ 𝟭 (HomotopyCategory D c) :=
    { app Y := (HomotopyCategory.quotient D c).map ((adj.counit.mapHomologicalComplex c).app Y.as)
      naturality {X Y} f := by
        obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient D c).map_surjective f
        change (HomotopyCategory.quotient D c).map (((R ⋙ L).mapHomologicalComplex c).map g) ≫
            (HomotopyCategory.quotient D c).map ((adj.counit.mapHomologicalComplex c).app Y.as) =
          (HomotopyCategory.quotient D c).map ((adj.counit.mapHomologicalComplex c).app X.as) ≫
            (HomotopyCategory.quotient D c).map g
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (HomotopyCategory.quotient D c).map
          ((adj.counit.mapHomologicalComplex c).naturality g) }
  exact Adjunction.mkOfUnitCounit
    { unit := hUnit
      counit := hCounit
      left_triangle := by
        ext X; dsimp [hUnit, hCounit]; rw [Category.id_comp]
        change (HomotopyCategory.quotient D c).map
            ((L.mapHomologicalComplex c).map ((adj.unit.mapHomologicalComplex c).app X.as)) ≫
          (HomotopyCategory.quotient D c).map
            ((adj.counit.mapHomologicalComplex c).app ((L.mapHomologicalComplex c).obj X.as)) = 𝟙 _
        rw [← Functor.map_comp]
        refine (congrArg (HomotopyCategory.quotient D c).map ?_).trans
          ((HomotopyCategory.quotient D c).map_id _)
        exact HomologicalComplex.hom_ext _ _ fun i ↦ adj.left_triangle_components (X.as.X i)
      right_triangle := by
        ext Y; dsimp [hUnit, hCounit]; rw [Category.id_comp]
        change (HomotopyCategory.quotient C c).map
            ((adj.unit.mapHomologicalComplex c).app ((R.mapHomologicalComplex c).obj Y.as)) ≫
          (HomotopyCategory.quotient C c).map
            ((R.mapHomologicalComplex c).map ((adj.counit.mapHomologicalComplex c).app Y.as)) = 𝟙 _
        rw [← Functor.map_comp]
        refine (congrArg (HomotopyCategory.quotient C c).map ?_).trans
          ((HomotopyCategory.quotient C c).map_id _)
        exact HomologicalComplex.hom_ext _ _ fun i ↦ adj.right_triangle_components (Y.as.X i) }

/-- Canonical derived counit morphism $L(Q(R(M))) \to Q(M)$ for an exact left adjoint
$L \dashv R$ and any cochain complex $M$. -/
@[expose] def derivedAdjCounit {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
    (adj : L ⊣ R) (M : CochainComplex D ℤ) :
    L.mapDerivedCategory.obj (DerivedCategory.Q.obj ((R.mapHomologicalComplex (.up ℤ)).obj M)) ⟶
      DerivedCategory.Q.obj M :=
  L.mapDerivedCategoryFactors.hom.app ((R.mapHomologicalComplex (.up ℤ)).obj M) ≫
    DerivedCategory.Q.map ((adj.counit.mapHomologicalComplex (.up ℤ)).app M)

/-- For an exact left adjoint $L \dashv R$ and a $K$-injective complex $M$ whose image $R(M)$ is
also $K$-injective, $g \mapsto \varepsilon_M \circ L(g)$ is a bijection
$\mathrm{Hom}_{D(C)}(X, Q(R(M))) \simeq \mathrm{Hom}_{D(D)}(L(X), Q(M))$ for every
$X \in D(C)$. -/
theorem derivedAdjHom_bijective_of_isKInjective {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] (adj : L ⊣ R) (M : CochainComplex D ℤ) [CochainComplex.IsKInjective M]
    [CochainComplex.IsKInjective ((R.mapHomologicalComplex (.up ℤ)).obj M)]
    (X : DerivedCategory C) :
    Function.Bijective (fun g : X ⟶
        DerivedCategory.Q.obj ((R.mapHomologicalComplex (.up ℤ)).obj M) ↦
      L.mapDerivedCategory.map g ≫ derivedAdjCounit adj M) := by
  let K₀ : CochainComplex C ℤ := (DerivedCategory.Qh.objPreimage X).as
  let qC := HomotopyCategory.quotient C (.up ℤ); let qD := HomotopyCategory.quotient D (.up ℤ)
  let K : HomotopyCategory C (.up ℤ) := qC.obj K₀
  let eX : DerivedCategory.Qh.obj K ≅ X := DerivedCategory.Qh.objObjPreimageIso X
  let RM := (R.mapHomologicalComplex (.up ℤ)).obj M
  let adjK := adjunctionMapHomotopyCategory adj (.up ℤ)
  let eRM : DerivedCategory.Qh.obj (qC.obj RM) ≅ DerivedCategory.Q.obj RM :=
    (DerivedCategory.quotientCompQhIso C).app RM
  let eM : DerivedCategory.Qh.obj (qD.obj M) ≅ DerivedCategory.Q.obj M :=
    (DerivedCategory.quotientCompQhIso D).app M
  let eLK : L.mapDerivedCategory.obj (DerivedCategory.Qh.obj K) ≅
      DerivedCategory.Qh.obj ((L.mapHomotopyCategory (.up ℤ)).obj K) :=
    L.mapDerivedCategoryFactorsh.app K
  have hcomm : ∀ f : K ⟶ qC.obj RM,
      L.mapDerivedCategory.map (eX.inv ≫ DerivedCategory.Qh.map f ≫ eRM.hom) ≫
          derivedAdjCounit adj M =
        L.mapDerivedCategory.map eX.inv ≫ eLK.hom ≫
          DerivedCategory.Qh.map ((adjK.homEquiv K (qD.obj M)).symm f) ≫ eM.hom := by
    intro f; obtain ⟨f₀, rfl⟩ := qC.map_surjective f
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]; congr 1
    dsimp only [eLK, eRM, eM, derivedAdjCounit]
    have hfacRM : L.mapDerivedCategory.map eRM.hom ≫
          L.mapDerivedCategoryFactors.hom.app RM =
        L.mapDerivedCategoryFactorsh.hom.app (qC.obj RM) ≫
          DerivedCategory.Qh.map ((L.mapHomotopyCategoryFactors (.up ℤ)).hom.app RM) ≫
          (DerivedCategory.quotientCompQhIso D).hom.app _ := by
      dsimp only [eRM, qC]
      rw [L.mapDerivedCategoryFactorsh_hom_app RM]
      simp only [Category.assoc, ← DerivedCategory.Qh.map_comp_assoc, Iso.inv_hom_id_app]
      dsimp only [Functor.comp_obj]
      rw [DerivedCategory.Qh.map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
      rfl
    have hfn := L.mapDerivedCategoryFactorsh.hom.naturality (qC.map f₀)
    dsimp only [Functor.comp_map] at hfn
    rw [← Category.assoc (L.mapDerivedCategory.map eRM.hom), hfacRM]
    simp only [Category.assoc]
    rw [reassoc_of% hfn]
    congr 1
    have hqNat : DerivedCategory.Qh.map
          (qD.map ((adj.counit.mapHomologicalComplex (.up ℤ)).app M)) ≫
          (DerivedCategory.quotientCompQhIso D).hom.app M =
        (DerivedCategory.quotientCompQhIso D).hom.app ((L.mapHomologicalComplex (.up ℤ)).obj RM) ≫
          DerivedCategory.Q.map ((adj.counit.mapHomologicalComplex (.up ℤ)).app M) :=
      (DerivedCategory.quotientCompQhIso D).hom.naturality
        ((adj.counit.mapHomologicalComplex (.up ℤ)).app M)
    rw [← hqNat, ← Category.assoc, ← DerivedCategory.Qh.map_comp,
      ← Category.assoc (DerivedCategory.Qh.map _), ← DerivedCategory.Qh.map_comp]
    congr 2
    simp only [Functor.mapHomotopyCategoryFactors_hom_app]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id]
    rfl
  let eqL : (K ⟶ qC.obj RM) ≃ (X ⟶ DerivedCategory.Q.obj RM) :=
    (Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective K RM)).trans
      (Iso.homCongr eX eRM)
  let eqR : ((L.mapHomotopyCategory (.up ℤ)).obj K ⟶ qD.obj M) ≃
      (L.mapDerivedCategory.obj X ⟶ DerivedCategory.Q.obj M) :=
    (Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective _ M)).trans
      (Iso.homCongr (eLK.symm ≪≫ L.mapDerivedCategory.mapIso eX) eM)
  have hfun : (fun g ↦ L.mapDerivedCategory.map g ≫ derivedAdjCounit adj M) ∘ eqL =
      eqR ∘ (adjK.homEquiv K (qD.obj M)).symm := funext fun f ↦ by
    change L.mapDerivedCategory.map (eX.inv ≫ DerivedCategory.Qh.map f ≫ eRM.hom) ≫
        derivedAdjCounit adj M =
      (L.mapDerivedCategory.map eX.inv ≫ eLK.hom) ≫
        DerivedCategory.Qh.map ((adjK.homEquiv K (qD.obj M)).symm f) ≫ eM.hom
    simpa only [Category.assoc] using hcomm f
  exact (Function.Bijective.of_comp_iff _ eqL.bijective).mp
    (hfun ▸ eqR.bijective.comp (adjK.homEquiv K (qD.obj M)).symm.bijective)

/-- Bundled degree-$d$ derived concentration equivalence for an exact left adjoint $L \dashv R$:
when $R^q F = 0$ for all $q \ne d$, $\mathrm{Ext}^r(A, R^d F) \simeq+ \mathrm{Ext}^{r+d}(L A, F)$
compatibly with left Yoneda composition. -/
structure DerivedAdjConcentration {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions D] [HasExt.{w} C] [HasExt.{w} D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] (adj : L ⊣ R) (F : D) (d : ℕ) where
  /-- Vanishing of $\mathrm{Ext}^m(L A, F)$ in all degrees $m < d$. -/
  subsingleton_lt : ∀ (A : C) (m : ℕ), m < d → Subsingleton (Ext.{w} (L.obj A) F m)
  /-- Additive concentration equivalence
  $\mathrm{Ext}^r(A, R^d F) \simeq+ \mathrm{Ext}^{r+d}(L A, F)$. -/
  equiv : ∀ (A : C) (r : ℕ),
    Ext.{w} A ((R.rightDerived d).obj F) r ≃+ Ext.{w} (L.obj A) F (r + d)
  /-- Left Yoneda naturality of `equiv`. -/
  equiv_comp_left : ∀ {A B : C} {p q : ℕ} (α : Ext.{w} A B p)
      (β : Ext.{w} B ((R.rightDerived d).obj F) q),
    equiv A (p + q) (α.comp β rfl) =
      (α.mapExactFunctor L).comp (equiv B q β) (by omega)

/-- **Thom-class factorization**: given a degree-$d$ concentration package `P` for $L \dashv R$ at
$F$ and any class $\tau \in \mathrm{Ext}^d(L G, F)$, let $\theta : G \to R^d F$ correspond to
$\tau$ under `P.equiv G 0`. Then $\alpha \mapsto \tau \circ L(\alpha)$ factors through
postcomposition by $\theta$. -/
theorem DerivedAdjConcentration.thom_comp_eq {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions D] [HasExt.{w} C] [HasExt.{w} D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] {adj : L ⊣ R} {F : D} {d : ℕ} (P : DerivedAdjConcentration.{w} adj F d)
    {G : C} (τ : Ext.{w} (L.obj G) F d) (A : C) (r : ℕ) (α : Ext.{w} A G r) :
    let θ : G ⟶ (R.rightDerived d).obj F :=
      Ext.homEquiv₀ ((P.equiv G 0).symm ((zero_add d).symm ▸ τ))
    (α.mapExactFunctor L).comp τ rfl = P.equiv A r (α.comp (Ext.mk₀ θ) (add_zero r)) := by
  intro θ
  have hθ : P.equiv G 0 (Ext.mk₀ θ) = (zero_add d).symm ▸ τ := by
    dsimp only [θ]; rw [Ext.mk₀_homEquiv₀_apply, AddEquiv.apply_symm_apply]
  have hnat := P.equiv_comp_left α (Ext.mk₀ θ)
  rw [hθ] at hnat
  have hcast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (τ₀ : Ext.{w} (L.obj G) F d₂),
      (α.mapExactFunctor L).comp (hd.symm ▸ τ₀) (by omega) =
        (α.mapExactFunctor L).comp τ₀ rfl := by
    rintro _ _ rfl _; rfl
  exact (hcast (zero_add d) τ).symm.trans hnat.symm

/-- When $\theta : G \to R^d F$ associated to $\tau \in \mathrm{Ext}^d(L G, F)$ is an isomorphism,
$\alpha \mapsto \tau \circ L(\alpha)$ is bijective
$\mathrm{Ext}^r(A, G) \to \mathrm{Ext}^{r+d}(L A, F)$ for every object $A$ and degree $r$. -/
theorem DerivedAdjConcentration.bijective_thom_comp_of_isIso {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] [HasInjectiveResolutions D] [HasExt.{w} C]
    [HasExt.{w} D] {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [R.Additive] {adj : L ⊣ R} {F : D} {d : ℕ}
    (P : DerivedAdjConcentration.{w} adj F d) {G : C} (τ : Ext.{w} (L.obj G) F d)
    (hθ : IsIso (Ext.homEquiv₀ ((P.equiv G 0).symm ((zero_add d).symm ▸ τ)))) (A : C) (r : ℕ) :
    Function.Bijective (fun α : Ext.{w} A G r ↦ (α.mapExactFunctor L).comp τ rfl) := by
  let θ := Ext.homEquiv₀ ((P.equiv G 0).symm ((zero_add d).symm ▸ τ))
  have hfun : (fun α : Ext.{w} A G r ↦ (α.mapExactFunctor L).comp τ rfl) =
      (P.equiv A r) ∘ (fun α : Ext.{w} A G r ↦ α.comp (Ext.mk₀ θ) (add_zero r)) :=
    funext fun α ↦ P.thom_comp_eq τ A r α
  have hpost : Function.Bijective (fun α : Ext.{w} A G r ↦ α.comp (Ext.mk₀ θ) (add_zero r)) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun β ↦ β.comp (Ext.mk₀ (inv θ)) (add_zero r), fun α ↦ ?_, fun β ↦ ?_⟩
    · dsimp only
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
    · dsimp only
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.comp_mk₀_id]
  exact hfun ▸ (P.equiv A r).bijective.comp hpost

/-- **Derived concentration theorem**: if $L \dashv R$ with $L$ exact and $R^q F = 0$ for all
$q \ne d$, then $\mathrm{Ext}^m(L A, F) = 0$ for $m < d$ and
$\mathrm{Ext}^r(A, R^d F) \simeq+ \mathrm{Ext}^{r+d}(L A, F)$ naturally on the left. -/
@[expose] def derivedAdjConcentrationOfVanishing {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions D] [HasExt.{w} C] [HasExt.{w} D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] (adj : L ⊣ R) (F : D) (d : ℕ)
    (hvan : ∀ q : ℕ, q ≠ d → IsZero ((R.rightDerived q).obj F)) :
    DerivedAdjConcentration.{w} adj F d := by
  let _ := HasDerivedCategory.standard C; let _ := HasDerivedCategory.standard D
  let I := injectiveResolution F
  let M : CochainComplex D ℤ := I.cocomplex.extend ComplexShape.embeddingUpNat
  let RM : CochainComplex C ℤ := (R.mapHomologicalComplex (.up ℤ)).obj M
  let RI_nat : CochainComplex C ℕ := (R.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let RI_ext : CochainComplex C ℤ := RI_nat.extend ComplexShape.embeddingUpNat
  have hM_inj : ∀ n : ℤ, Injective (M.X n) := fun _ ↦ inferInstance
  have _ : ∀ n : ℤ, Injective (RM.X n) := fun n ↦ adj.map_injective (M.X n) (hM_inj n)
  have _ : RM.IsStrictlyGE 0 := ⟨fun i hi ↦
    R.map_isZero (M.isZero_of_isStrictlyGE 0 i (by
      by_contra h; exact hi i.toNat (by simp [ComplexShape.embeddingUpIntGE]; omega)))⟩
  have _ : CochainComplex.IsKInjective RM := CochainComplex.isKInjective_of_injective RM 0
  let eExt : RM ≅ RI_ext := HomologicalComplex.Hom.isoOfComponents (fun i ↦
    if hi : 0 ≤ i then
      have hq : ComplexShape.embeddingUpNat.f i.toNat = i := by change (i.toNat : ℤ) = i; omega
      R.mapIso (I.cocomplex.extendXIso ComplexShape.embeddingUpNat hq) ≪≫
        (RI_nat.extendXIso ComplexShape.embeddingUpNat hq).symm
    else
      have hnone : ∀ q : ℕ, ComplexShape.embeddingUpNat.f q ≠ i := fun q h ↦ by
        change (q : ℤ) = i at h; omega
      IsZero.iso (R.map_isZero (I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat i hnone))
        (RI_nat.isZero_extend_X ComplexShape.embeddingUpNat i hnone)) (fun i j hij ↦ by
    change i + 1 = j at hij
    by_cases hi : 0 ≤ i
    · have hj : 0 ≤ j := by omega
      simp only [hi, hj, ↓reduceDIte]
      have hqi : ComplexShape.embeddingUpNat.f i.toNat = i := by change (i.toNat : ℤ) = i; omega
      have hqj : ComplexShape.embeddingUpNat.f j.toNat = j := by change (j.toNat : ℤ) = j; omega
      change (R.map (I.cocomplex.extendXIso _ hqi).hom ≫ (RI_nat.extendXIso _ hqi).inv) ≫
          RI_ext.d i j =
        R.map (M.d i j) ≫ R.map (I.cocomplex.extendXIso _ hqj).hom ≫ (RI_nat.extendXIso _ hqj).inv
      rw [Category.assoc, RI_nat.extend_d_eq ComplexShape.embeddingUpNat hqi hqj,
        Iso.inv_hom_id_assoc, ← Category.assoc (R.map (M.d i j)), ← R.map_comp,
        I.cocomplex.extend_d_eq ComplexShape.embeddingUpNat hqi hqj, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, R.map_comp, Category.assoc]; rfl
    · have hnone : ∀ q : ℕ, ComplexShape.embeddingUpNat.f q ≠ i := fun q h ↦ by
        change (q : ℤ) = i at h; omega
      exact (R.map_isZero (I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat i
        hnone)).eq_of_src _ _)
  have hRM_hom (q : ℕ) : RM.homology (q : ℤ) ≅ (R.rightDerived q).obj F :=
    (HomologicalComplex.homologyFunctor C (.up ℤ) (q : ℤ)).mapIso eExt ≪≫
      RI_nat.extendHomologyIso ComplexShape.embeddingUpNat (j := q) (j' := (q : ℤ)) rfl ≪≫
      (I.isoRightDerivedObj R q).symm
  have hRM_exact (i : ℤ) (hi : i ≠ (d : ℤ)) : RM.ExactAt i := by
    by_cases h0 : 0 ≤ i
    · have hq : ((i.toNat : ℕ) : ℤ) = i := by omega
      rw [← hq, HomologicalComplex.exactAt_iff_isZero_homology]
      exact (hvan i.toNat (by omega)).of_iso (hRM_hom i.toNat)
    · have hnone : ∀ q : ℕ, ComplexShape.embeddingUpNat.f q ≠ i := fun q h ↦ by
        change (q : ℤ) = i at h; omega
      exact ShortComplex.exact_of_isZero_X₂ _
        (R.map_isZero (I.cocomplex.isZero_extend_X ComplexShape.embeddingUpNat i hnone))
  have _ : RM.IsGE (d : ℤ) := CochainComplex.isGE_iff RM (d : ℤ) |>.mpr fun i hi ↦
    hRM_exact i (ne_of_lt hi)
  have _ : RM.IsLE (d : ℤ) := CochainComplex.isLE_iff RM (d : ℤ) |>.mpr fun i hi ↦
    hRM_exact i (ne_of_gt hi)
  have hEx := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj RM) (d : ℤ)
  let G : C := Classical.choose hEx
  let eG : DerivedCategory.Q.obj RM ≅ (DerivedCategory.singleFunctor C (d : ℤ)).obj G :=
    Classical.choice (Classical.choose_spec hEx)
  let eRd : G ≅ (R.rightDerived d).obj F :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso C (d : ℤ)).app G).symm ≪≫
      (DerivedCategory.homologyFunctor C (d : ℤ)).mapIso eG.symm ≪≫
      (DerivedCategory.homologyFunctorFactors C (d : ℤ)).app RM ≪≫ hRM_hom d
  let eMain : (DerivedCategory.singleFunctor C 0).obj ((R.rightDerived d).obj F) ≅
      (DerivedCategory.Q.obj RM)⟦(d : ℤ)⟧ :=
    (DerivedCategory.singleFunctor C 0).mapIso eRd.symm ≪≫
      ((DerivedCategory.singleFunctors C).shiftIso (d : ℤ) 0 (d : ℤ) (by simp)).symm.app G ≪≫
      (shiftFunctor (DerivedCategory C) (d : ℤ)).mapIso eG.symm
  have _ : QuasiIso (HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff I.ι ComplexShape.embeddingUpNat).mpr inferInstance
  let eF : (DerivedCategory.singleFunctor D 0).obj F ≅ DerivedCategory.Q.obj M :=
    (DerivedCategory.singleFunctorIsoCompQ D 0).app F ≪≫
      DerivedCategory.Q.mapIso
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl).symm ≪≫
      asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat))
  have hShiftBij (X : DerivedCategory C) (n : ℤ) :
      Function.Bijective (fun g : X ⟶ (DerivedCategory.Q.obj RM)⟦n⟧ ↦
        L.mapDerivedCategory.map g ≫ (L.mapDerivedCategory.commShiftIso n).hom.app _ ≫
          (derivedAdjCounit adj M)⟦n⟧') := by
    let cC := shiftFunctorCompIsoId (DerivedCategory C) n (-n) (add_neg_cancel n)
    let cD := shiftFunctorCompIsoId (DerivedCategory D) n (-n) (add_neg_cancel n)
    let cD' := shiftFunctorCompIsoId (DerivedCategory D) (-n) n (neg_add_cancel n)
    let φ : (X ⟶ (DerivedCategory.Q.obj RM)⟦n⟧) ≃ (X⟦-n⟧ ⟶ DerivedCategory.Q.obj RM) :=
      ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory C) (-n))).homEquiv
        ).trans (Iso.homCongr (Iso.refl _) (cC.app (DerivedCategory.Q.obj RM)))
    let ψ : (L.mapDerivedCategory.obj (X⟦-n⟧) ⟶ DerivedCategory.Q.obj M) ≃
        (L.mapDerivedCategory.obj X ⟶ (DerivedCategory.Q.obj M)⟦n⟧) :=
      (Iso.homCongr ((L.mapDerivedCategory.commShiftIso (-n)).app X) (Iso.refl _)).trans <|
      ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory D) n)).homEquiv).trans
        (Iso.homCongr (cD'.app (L.mapDerivedCategory.obj X)) (Iso.refl _))
    have hcomm : (fun g : X ⟶ (DerivedCategory.Q.obj RM)⟦n⟧ ↦
          L.mapDerivedCategory.map g ≫ (L.mapDerivedCategory.commShiftIso n).hom.app _ ≫
            (derivedAdjCounit adj M)⟦n⟧') =
        ψ ∘ (fun h ↦ L.mapDerivedCategory.map h ≫ derivedAdjCounit adj M) ∘ φ := funext fun g ↦ by
      simp only [Function.comp_apply, φ, ψ, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
        Iso.refl_hom, Functor.FullyFaithful.homEquiv_apply, Category.id_comp, Category.comp_id]
      have hmapC := L.mapDerivedCategory.map_shiftFunctorCompIsoId_hom_app
        (DerivedCategory.Q.obj RM) n (-n) (add_neg_cancel n)
      have htri : cD'.inv.app ((L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM))⟦n⟧) ≫
            (cD.hom.app (L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM)))⟦n⟧' = 𝟙 _ := by
        have h1 : (cD.inv.app (L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM)))⟦n⟧' ≫
            cD'.hom.app ((L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM))⟦n⟧) = 𝟙 _ :=
          (shiftEquiv' (DerivedCategory D) n (-n) (add_neg_cancel n)).functor_unitIso_comp
            (L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM))
        have heq : cD'.inv.app ((L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM))⟦n⟧) =
            (cD.inv.app (L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM)))⟦n⟧' :=
          (cancel_mono (cD'.hom.app _)).mp ((cD'.inv_hom_id_app _).trans h1.symm)
        rw [heq, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id]; rfl
      have h1 : (L.mapDerivedCategory.commShiftIso (-n)).inv.app X ≫
            L.mapDerivedCategory.map (g⟦-n⟧' ≫ cC.hom.app (DerivedCategory.Q.obj RM)) =
          (L.mapDerivedCategory.map g)⟦-n⟧' ≫
            ((L.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj RM))⟦-n⟧' ≫
            cD.hom.app (L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM)) := by
        rw [L.mapDerivedCategory.map_comp, ← Category.assoc,
          ← L.mapDerivedCategory.commShiftIso_inv_naturality g (-n),
          Category.assoc, hmapC, Iso.inv_hom_id_app_assoc]
      have h2 := congrArg (shiftFunctor (DerivedCategory D) n).map
        (congrArg (· ≫ derivedAdjCounit adj M) h1)
      simp only [CategoryTheory.Functor.map_comp, Category.assoc] at h2
      change _ = cD'.inv.app (L.mapDerivedCategory.obj X) ≫
        ((L.mapDerivedCategory.commShiftIso (-n)).inv.app X ≫
          L.mapDerivedCategory.map (g⟦-n⟧' ≫ cC.hom.app (DerivedCategory.Q.obj RM)) ≫
          derivedAdjCounit adj M)⟦n⟧'
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      have hn1 := cD'.inv.naturality (L.mapDerivedCategory.map g)
      have hn2 := cD'.inv.naturality ((L.mapDerivedCategory.commShiftIso n).hom.app
        (DerivedCategory.Q.obj RM))
      dsimp only [Functor.comp_map, Functor.id_map] at hn1 hn2
      rw [h2, ← reassoc_of% hn1, ← reassoc_of% hn2, reassoc_of% htri]
    exact hcomm ▸ ψ.bijective.comp ((derivedAdjHom_bijective_of_isKInjective adj M (X⟦-n⟧)).comp
      φ.bijective)
  let τ : Ext.{w} (L.obj ((R.rightDerived d).obj F)) F d :=
    Ext.homEquiv.symm <|
      (L.mapDerivedCategorySingleFunctor 0).inv.app ((R.rightDerived d).obj F) ≫
        L.mapDerivedCategory.map eMain.hom ≫
        (L.mapDerivedCategory.commShiftIso (d : ℤ)).hom.app (DerivedCategory.Q.obj RM) ≫
        (derivedAdjCounit adj M ≫ eF.inv)⟦(d : ℤ)⟧'
  have hbij (A : C) (r : ℕ) :
      Function.Bijective (fun α : Ext.{w} A ((R.rightDerived d).obj F) r ↦
        (α.mapExactFunctor L).comp τ rfl) := by
    let eSrc : Ext.{w} A ((R.rightDerived d).obj F) r ≃
        ((DerivedCategory.singleFunctor C 0).obj A ⟶
          (DerivedCategory.Q.obj RM)⟦((r + d : ℕ) : ℤ)⟧) :=
      Ext.homEquiv.trans (Iso.homCongr (Iso.refl _)
        ((shiftFunctor (DerivedCategory C) (r : ℤ)).mapIso eMain ≪≫
          (shiftFunctorAdd' (DerivedCategory C) (d : ℤ) (r : ℤ) ((r + d : ℕ) : ℤ)
            (by omega)).symm.app (DerivedCategory.Q.obj RM)))
    let eTgt : (L.mapDerivedCategory.obj ((DerivedCategory.singleFunctor C 0).obj A) ⟶
          (DerivedCategory.Q.obj M)⟦((r + d : ℕ) : ℤ)⟧) ≃
        Ext.{w} (L.obj A) F (r + d) :=
      (Iso.homCongr ((L.mapDerivedCategorySingleFunctor 0).app A)
        ((shiftFunctor (DerivedCategory D) ((r + d : ℕ) : ℤ)).mapIso eF.symm)).trans
        (Ext.homEquiv (X := L.obj A) (Y := F) (n := r + d)).symm
    have hfac : (fun α : Ext.{w} A ((R.rightDerived d).obj F) r ↦
          (α.mapExactFunctor L).comp τ rfl) =
        eTgt ∘ (fun g ↦ L.mapDerivedCategory.map g ≫
          (L.mapDerivedCategory.commShiftIso ((r + d : ℕ) : ℤ)).hom.app _ ≫
          (derivedAdjCounit adj M)⟦((r + d : ℕ) : ℤ)⟧') ∘ eSrc := funext fun α ↦ by
      apply Ext.homEquiv.injective
      dsimp only [Function.comp_apply, eTgt, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      simp only [eSrc, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      change ((α.mapExactFunctor L).comp τ rfl).hom = _
      rw [Ext.comp_hom, Abelian.Ext.mapExactFunctor_hom,
        show τ.hom = (L.mapDerivedCategorySingleFunctor 0).inv.app ((R.rightDerived d).obj F) ≫
          L.mapDerivedCategory.map eMain.hom ≫
          (L.mapDerivedCategory.commShiftIso (d : ℤ)).hom.app (DerivedCategory.Q.obj RM) ≫
          (derivedAdjCounit adj M ≫ eF.inv)⟦(d : ℤ)⟧' from Equiv.apply_symm_apply _ _]
      let εF : L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM) ⟶
          (DerivedCategory.singleFunctor D 0).obj F := derivedAdjCounit adj M ≫ eF.inv
      let eMC : ShiftedHom ((DerivedCategory.singleFunctor C 0).obj ((R.rightDerived d).obj F))
          (DerivedCategory.Q.obj RM) (d : ℤ) := eMain.hom
      have hmc := ShiftedHom.map_comp α.hom eMC (by omega : (d : ℤ) + (r : ℤ) = ((r + d : ℕ) : ℤ))
        L.mapDerivedCategory
      dsimp only [ShiftedHom.comp, ShiftedHom.map] at hmc ⊢
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app]
      simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
      have hε : derivedAdjCounit adj M⟦(d : ℤ)⟧'⟦(r : ℤ)⟧' ≫ eF.inv⟦(d : ℤ)⟧'⟦(r : ℤ)⟧' ≫
            (shiftFunctorAdd' (DerivedCategory D) (d : ℤ) (r : ℤ) ((r + d : ℕ) : ℤ)
              (by omega)).inv.app ((DerivedCategory.singleFunctor D 0).obj F) =
          (shiftFunctorAdd' (DerivedCategory D) (d : ℤ) (r : ℤ) ((r + d : ℕ) : ℤ)
              (by omega)).inv.app (L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM)) ≫
            εF⟦((r + d : ℕ) : ℤ)⟧' := by
        have hnatAdd := (shiftFunctorAdd' (DerivedCategory D) (d : ℤ) (r : ℤ) ((r + d : ℕ) : ℤ)
          (by omega)).inv.naturality εF
        dsimp only [Functor.comp_map] at hnatAdd
        simpa only [εF, CategoryTheory.Functor.map_comp, Category.assoc] using hnatAdd
      rw [hε]
      have hmc' : L.mapDerivedCategory.map α.hom ≫
            (L.mapDerivedCategory.commShiftIso (r : ℤ)).hom.app _ ≫
            (L.mapDerivedCategory.map eMain.hom)⟦(r : ℤ)⟧' ≫
            ((L.mapDerivedCategory.commShiftIso (d : ℤ)).hom.app
              (DerivedCategory.Q.obj RM))⟦(r : ℤ)⟧' ≫
            (shiftFunctorAdd' (DerivedCategory D) (d : ℤ) (r : ℤ) ((r + d : ℕ) : ℤ)
              (by omega)).inv.app (L.mapDerivedCategory.obj (DerivedCategory.Q.obj RM)) =
          L.mapDerivedCategory.map (α.hom ≫ eMain.hom⟦(r : ℤ)⟧' ≫
              (shiftFunctorAdd' (DerivedCategory C) (d : ℤ) (r : ℤ) ((r + d : ℕ) : ℤ)
                (by omega)).inv.app (DerivedCategory.Q.obj RM)) ≫
            (L.mapDerivedCategory.commShiftIso ((r + d : ℕ) : ℤ)).hom.app
              (DerivedCategory.Q.obj RM) := by
        simpa only [eMC, CategoryTheory.Functor.map_comp, Category.assoc] using hmc.symm
      rw [reassoc_of% hmc']
      simp only [εF, CategoryTheory.Functor.map_comp, Category.assoc]
      rfl
    exact hfac ▸ eTgt.bijective.comp ((hShiftBij _ _).comp eSrc.bijective)
  refine
    { subsingleton_lt := fun A m hm ↦ ?_
      equiv := fun A r ↦ AddEquiv.ofBijective
        ({ toFun := fun α ↦ (α.mapExactFunctor L).comp τ rfl
           map_zero' := by simp
           map_add' := fun α₁ α₂ ↦ by rw [Ext.mapExactFunctor_add, Ext.add_comp] } :
          Ext.{w} A ((R.rightDerived d).obj F) r →+ Ext.{w} (L.obj A) F (r + d))
        (hbij A r)
      equiv_comp_left := fun α β ↦ by
        change ((α.comp β rfl).mapExactFunctor L).comp τ rfl =
          (α.mapExactFunctor L).comp ((β.mapExactFunctor L).comp τ rfl) (by omega)
        rw [Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ rfl rfl (by omega)] }
  · let eSh := Iso.homCongr ((L.mapDerivedCategorySingleFunctor 0).app A)
      ((shiftFunctor (DerivedCategory D) (m : ℤ)).mapIso eF.symm)
    have : Subsingleton ((DerivedCategory.singleFunctor C 0).obj A ⟶
        (DerivedCategory.Q.obj RM)⟦(m : ℤ)⟧) := by
      let isoR : (DerivedCategory.Q.obj RM)⟦(m : ℤ)⟧ ≅
          (DerivedCategory.singleFunctor C ((d : ℤ) - (m : ℤ))).obj G :=
        (shiftFunctor (DerivedCategory C) (m : ℤ)).mapIso eG ≪≫
          ((DerivedCategory.singleFunctors C).shiftIso (m : ℤ) ((d : ℤ) - (m : ℤ)) (d : ℤ)
            (by omega)).app G
      have : ((DerivedCategory.singleFunctor C 0).obj A).IsLE 0 := inferInstance
      have : ((DerivedCategory.singleFunctor C ((d : ℤ) - (m : ℤ))).obj G).IsGE
          ((d : ℤ) - (m : ℤ)) := inferInstance
      have : Subsingleton ((DerivedCategory.singleFunctor C 0).obj A ⟶
          (DerivedCategory.singleFunctor C ((d : ℤ) - (m : ℤ))).obj G) :=
        subsingleton_of_forall_eq 0 fun f ↦
          DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f 0 ((d : ℤ) - (m : ℤ)) (by omega)
            inferInstance inferInstance
      exact (Iso.homCongr (Iso.refl _) isoR).injective.subsingleton
    have : Subsingleton ((DerivedCategory.singleFunctor C 0 ⋙ L.mapDerivedCategory).obj A ⟶
        (DerivedCategory.Q.obj M)⟦(m : ℤ)⟧) :=
      (Equiv.ofBijective _ (hShiftBij ((DerivedCategory.singleFunctor C 0).obj A)
        (m : ℤ))).symm.injective.subsingleton
    have : Subsingleton (ShiftedHom ((DerivedCategory.singleFunctor D 0).obj (L.obj A))
        ((DerivedCategory.singleFunctor D 0).obj F) (m : ℤ)) :=
      eSh.symm.injective.subsingleton
    exact Ext.homEquiv.injective.subsingleton

end DerivedPurityAdjunction

/-! ### 3. Module-Sheaf $H'$-Acyclicity, Higher Direct Images, and Relative Ext -/
section SmallEtalePurityEngine

private lemma injective_cokernel_of_injective_addCommGrp' {A D : AddCommGrpCat.{u}} [Injective D]
    (i : A ⟶ D) : Injective (cokernel i) := by
  have hdiv : ∀ (d : D) (m : ℤ), m ≠ 0 → ∃ y : D, m • y = d := fun d m hm ↦ by
    let mulM : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
      AddCommGrpCat.ofHom
        { toFun := fun z ↦ ULift.up (m * z.down), map_zero' := ULift.ext (mul_zero m),
          map_add' := fun a b ↦ ULift.ext (mul_add m a.down b.down) }
    have : Mono mulM := (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ hab ↦
      ULift.ext (mul_left_cancel₀ hm (congrArg ULift.down hab))
    let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ D := AddCommGrpCat.ofHom
      { toFun := fun z ↦ z.down • d, map_zero' := zero_zsmul d,
        map_add' := fun a b ↦ add_zsmul d a.down b.down }
    refine ⟨Injective.factorThru f mulM (ULift.up 1), ?_⟩
    have hcomp := ConcreteCategory.congr_hom (Injective.comp_factorThru f mulM) (ULift.up 1)
    have hm1 : mulM (ULift.up 1) = m • (ULift.up (1 : ℤ)) :=
      ULift.ext (by change m * 1 = m • (1 : ℤ); simp)
    rw [ConcreteCategory.comp_apply, hm1, map_zsmul] at hcomp; simpa [f] using hcomp
  let _ : DivisibleBy D ℤ :=
    { div := fun d m ↦ if h : m = 0 then 0 else (hdiv d m h).choose, div_zero := fun _ ↦ by simp,
      div_cancel := fun {m} d hm ↦ by simp [hm, (hdiv d m hm).choose_spec] }
  let Q : AddCommGrpCat.{u} := cokernel i; let π : D ⟶ Q := cokernel.π i
  have hsurj : Function.Surjective π := (AddCommGrpCat.epi_iff_surjective π).mp inferInstance
  let _ : DivisibleBy Q ℤ :=
    { div := fun q m ↦ if m = 0 then 0 else π (DivisibleBy.div (hsurj q).choose m),
      div_zero := fun _ ↦ by simp,
      div_cancel := fun {m} q hm ↦ by
        simp [hm, ← map_zsmul, DivisibleBy.div_cancel _ hm, (hsurj q).choose_spec] }
  exact AddCommGrpCat.injective_of_divisible Q

private def addCommGrpPiIso' {ι : Type u} (X : ι → AddCommGrpCat.{u})
    [HasLimit (Discrete.functor X)] : (∏ᶜ X) ≅ AddCommGrpCat.of (∀ i, X i) :=
  (limit.isLimit _).conePointUniqueUpToIso (AddCommGrpCat.HasLimit.productLimitCone X).isLimit

private lemma addCommGrpPiIso'_hom_apply {ι : Type u} (X : ι → AddCommGrpCat.{u})
    [HasLimit (Discrete.functor X)] (z : (∏ᶜ X : AddCommGrpCat.{u})) (i : ι) :
    (addCommGrpPiIso' X).hom z i = Limits.Pi.π X i z :=
  ConcreteCategory.congr_hom ((limit.isLimit (Discrete.functor X)).conePointUniqueUpToIso_hom_comp
    (AddCommGrpCat.HasLimit.productLimitCone X).isLimit ⟨i⟩) z

private lemma subsingleton_H'_succ_piSkyscraper (S : Scheme.{u})
    [HasLimitsOfShape (Discrete S) (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    (A : S → AddCommGrpCat.{u}) (V : S.Etale) (q : ℕ) :
    Subsingleton ((∏ᶜ fun x : S ↦ (Scheme.pointSmallEtale
      (GeometricPoint.ofPoint x).hom).skyscraperSheaf (A x)).H' (q + 1) V) := by
  have : HasLimitsOfShape (Discrete S) AddCommGrpCat.{u} := HasLimitsOfSize.has_limits_of_shape _
  let Φ (x : S) := Scheme.pointSmallEtale (GeometricPoint.ofPoint x).hom
  let D (x : S) : AddCommGrpCat.{u} := Injective.under (A x); let ι (x : S) := Injective.ι (A x)
  let Q (x : S) : AddCommGrpCat.{u} := cokernel (ι x); let π (x : S) := cokernel.π (ι x)
  let FA := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (A x)
  let FD := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (D x)
  let FQ := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (Q x)
  let f : FA ⟶ FD := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (ι x)
  let g : FD ⟶ FQ := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (π x)
  have _ (x : S) : Injective ((Φ x).skyscraperSheaf (D x)) :=
    ((Φ x).skyscraperSheafAdjunction).map_injective (D x) inferInstance
  have _ (x : S) : Injective ((Φ x).skyscraperSheaf (Q x)) :=
    ((Φ x).skyscraperSheafAdjunction).map_injective (Q x)
      (injective_cokernel_of_injective_addCommGrp' (ι x))
  have _ : Injective FD := inferInstance; have _ : Injective FQ := inferInstance
  have hfg : f ≫ g = 0 := by
    apply Limits.Pi.hom_ext; intro x
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, ← Functor.map_comp,
      cokernel.condition, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
  let SC : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) := ShortComplex.mk f g hfg
  have hsec_ex (W : S.Etale) :
      (SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op W))).ShortExact := by
    let evW := sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op W)
    let eA := PreservesProduct.iso evW (fun x ↦ (Φ x).skyscraperSheaf (A x)) ≪≫ addCommGrpPiIso' _
    let eD := PreservesProduct.iso evW (fun x ↦ (Φ x).skyscraperSheaf (D x)) ≪≫ addCommGrpPiIso' _
    let eQ := PreservesProduct.iso evW (fun x ↦ (Φ x).skyscraperSheaf (Q x)) ≪≫ addCommGrpPiIso' _
    let eFib (B : S → AddCommGrpCat.{u}) (x : S) :
        evW.obj ((Φ x).skyscraperSheaf (B x)) ≅ AddCommGrpCat.of ((Φ x).fiber.obj W → B x) :=
      addCommGrpPiIso' (fun _ : (Φ x).fiber.obj W ↦ B x)
    have hmap_eval {B₁ B₂ : S → AddCommGrpCat.{u}} (φ : ∀ x, B₁ x ⟶ B₂ x)
        (a : (∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (B₁ x)).obj.obj (op W))
        (x : S) (u : (Φ x).fiber.obj W) :
        (eFib B₂ x).hom (((PreservesProduct.iso evW (fun y ↦ (Φ y).skyscraperSheaf (B₂ y)) ≪≫
          addCommGrpPiIso' _).hom (((Limits.Pi.map fun y ↦
            (Φ y).skyscraperSheafFunctor.map (φ y)).hom.app (op W)) a)) x) u =
        φ x ((eFib B₁ x).hom (((PreservesProduct.iso evW (fun y ↦ (Φ y).skyscraperSheaf (B₁ y)) ≪≫
          addCommGrpPiIso' _).hom a) x) u) := by
      dsimp only [Iso.trans_hom]
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, addCommGrpPiIso'_hom_apply,
        addCommGrpPiIso'_hom_apply, PreservesProduct.iso_hom, PreservesProduct.iso_hom,
        ← ConcreteCategory.comp_apply (piComparison evW _),
        ← ConcreteCategory.comp_apply (piComparison evW _),
        piComparison_comp_π, piComparison_comp_π]
      change (eFib B₂ x).hom (evW.map (Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (B₂ y)) x)
          (evW.map (Limits.Pi.map fun y ↦ (Φ y).skyscraperSheafFunctor.map (φ y)) a)) u =
        φ x ((eFib B₁ x).hom (evW.map (Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (B₁ y)) x) a) u)
      rw [← ConcreteCategory.comp_apply
          (evW.map (Limits.Pi.map fun y ↦ (Φ y).skyscraperSheafFunctor.map (φ y))),
        ← evW.map_comp, Limits.Pi.map_π, evW.map_comp, ConcreteCategory.comp_apply]
      let z : ↥(∏ᶜ fun _ : (Φ x).fiber.obj W ↦ B₁ x) :=
        evW.map (Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (B₁ y)) x) a
      change (addCommGrpPiIso' (fun _ ↦ B₂ x)).hom (Limits.Pi.map (fun _ ↦ φ x) z) u =
        φ x ((addCommGrpPiIso' (fun _ ↦ B₁ x)).hom z u)
      rw [addCommGrpPiIso'_hom_apply, addCommGrpPiIso'_hom_apply,
        ← ConcreteCategory.comp_apply, Limits.Pi.map_π]; rfl
    have hsec_mono : Mono ((f.hom).app (op W)) := by
      rw [AddCommGrpCat.mono_iff_injective]; intro a b hab
      apply eA.addCommGroupIsoToAddEquiv.injective; funext x
      apply (eFib A x).addCommGroupIsoToAddEquiv.injective; funext u
      have h1 : ι x ((eFib A x).hom (eA.hom a x) u) = ι x ((eFib A x).hom (eA.hom b x) u) := by
        rw [← hmap_eval ι a x u, ← hmap_eval ι b x u, hab]
      exact (AddCommGrpCat.mono_iff_injective (ι x)).mp inferInstance h1
    have hsec_epi : Epi ((g.hom).app (op W)) := by
      rw [AddCommGrpCat.epi_iff_surjective]; intro y
      have hsurj (x : S) := (AddCommGrpCat.epi_iff_surjective (π x)).mp inferInstance
      let d := eD.inv fun x ↦ (eFib D x).inv fun u ↦
        (hsurj x ((eFib Q x).hom (eQ.hom y x) u)).choose
      refine ⟨d, eQ.addCommGroupIsoToAddEquiv.injective ?_⟩
      funext x; apply (eFib Q x).addCommGroupIsoToAddEquiv.injective; funext u
      change (eFib Q x).hom (eQ.hom ((g.hom).app (op W) d) x) u = (eFib Q x).hom (eQ.hom y x) u
      rw [hmap_eval π d x u]
      have hd : (eFib D x).hom (eD.hom d x) u = (hsurj x ((eFib Q x).hom (eQ.hom y x) u)).choose :=
        by dsimp only [d]; rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
      rw [hd]; exact (hsurj x _).choose_spec
    refine ShortComplex.ShortExact.mk' ?_ hsec_mono hsec_epi
    exact (ShortComplex.ab_exact_iff _).mpr fun y hy ↦ by
      have hex (x : S) (u : (Φ x).fiber.obj W) :
          ∃ a : A x, ι x a = (eFib D x).hom (eD.hom y x) u := by
        apply (ShortComplex.ab_exact_iff
          (ShortComplex.mk (ι x) (π x) (cokernel.condition (ι x)))).mp
          (ShortComplex.exact_cokernel (ι x))
        change π x ((eFib D x).hom (eD.hom y x) u) = 0
        rw [← hmap_eval π y x u, show (g.hom.app (op W)) y = 0 from hy, map_zero, Pi.zero_apply,
          map_zero]; rfl
      refine ⟨eA.inv fun x ↦ (eFib A x).inv fun u ↦ (hex x u).choose,
        eD.addCommGroupIsoToAddEquiv.injective ?_⟩
      funext x; apply (eFib D x).addCommGroupIsoToAddEquiv.injective; funext u
      change (eFib D x).hom (eD.hom ((f.hom).app (op W) _) x) u = (eFib D x).hom (eD.hom y x) u
      rw [hmap_eval ι _ x u, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
      exact (hex x u).choose_spec
  have hpre_exact :
      (SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u})).ShortExact := by
    let SCpre := SC.map (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u})
    have : ∀ W, Mono (SCpre.f.app W) := fun W ↦ (hsec_ex W.unop).mono_f
    have : ∀ W, Epi (SCpre.g.app W) := fun W ↦ (hsec_ex W.unop).epi_g
    refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app SCpre.f)
      (NatTrans.epi_of_epi_app SCpre.g)
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    refine NatTrans.ext (funext fun W ↦ ?_)
    have hW : IsZero (SCpre.map ((evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj W)).homology :=
      (ShortComplex.exact_iff_isZero_homology _).mp (hsec_ex W.unop).exact
    exact (hW.of_iso (SCpre.mapHomologyIso
      ((evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj W)).symm).eq_of_src _ _
  have hSC_exact : SC.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (asIso ((sheafificationAdjunction _ _).counit.app FA))
      (asIso ((sheafificationAdjunction _ _).counit.app FD))
      (asIso ((sheafificationAdjunction _ _).counit.app FQ))
      (by simpa using ((sheafificationAdjunction _ _).counit.naturality f).symm)
      (by simpa using ((sheafificationAdjunction _ _).counit.naturality g).symm))
    (hpre_exact.map_of_exact (presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u}))
  let ZV := (freeYonedaSheafFunctor S.smallEtaleTopology).obj V
  have hExtSub : Subsingleton (Ext.{u} ZV FA (q + 1)) := by
    have _ : Subsingleton (Ext.{u} ZV FD (q + 1)) := Abelian.Ext.subsingleton_of_injective _ _ _
    cases q with
    | zero =>
      have hsurj0 : Function.Surjective ((Ext.mk₀ g).postcomp ZV (add_zero 0)) := by
        let eD : Ext.{u} ZV FD 0 ≃+ FD.obj.obj (op V) :=
          Ext.addEquiv₀.trans (freeYonedaSheafSectionsEquiv S.smallEtaleTopology V FD)
        let eQ : Ext.{u} ZV FQ 0 ≃+ FQ.obj.obj (op V) :=
          Ext.addEquiv₀.trans (freeYonedaSheafSectionsEquiv S.smallEtaleTopology V FQ)
        intro b
        obtain ⟨d, hd⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (hsec_ex V).epi_g (eQ b)
        refine ⟨eD.symm d, eQ.injective ?_⟩
        change freeYonedaSheafSectionsEquiv _ V FQ
            (Ext.addEquiv₀ ((eD.symm d).comp (Ext.mk₀ g) (add_zero 0))) = eQ b
        rw [TauCeti.ext_addEquiv₀_comp_mk₀, freeYonedaSheafSectionsEquiv_naturality_right]
        exact (congrArg (g.hom.app (op V)) (eD.apply_symm_apply d)).trans hd
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ ZV hSC_exact x (Subsingleton.elim _ _) rfl
      obtain ⟨d, rfl⟩ := hsurj0 c; rw [← hc]
      exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' ZV hSC_exact 0 1 rfl) _ |>.mpr ⟨d, rfl⟩
    | succ q =>
      have _ : Subsingleton (Ext.{u} ZV FQ (q + 1)) := Abelian.Ext.subsingleton_of_injective _ _ _
      exact subsingleton_of_forall_eq 0 fun x ↦ by
        obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ ZV hSC_exact x (Subsingleton.elim _ _) rfl
        rw [← hc, Subsingleton.elim c 0, Ext.zero_comp]
  exact (FA.H'AddEquivExt (q + 1) V).injective.subsingleton

/-- For any injective étale sheaf $I$ of $\Lambda$-modules on $S$, its underlying abelian sheaf
$U(I)$ is acyclic on every object $V \in S_{\mathrm{ét}}$: $H^{q+1}(V, U(I)) = 0$. -/
theorem subsingleton_H'_succ_forgetMod_of_injective (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (I : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) [Injective I] (V : S.Etale) (q : ℕ) :
    Subsingleton (((forgetModSheaf S Λ).obj I).H' (q + 1) V) := by
  have _ : HasLimitsOfShape (Discrete S) (ModuleCat.{u} Λ) := HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) AddCommGrpCat.{u} := HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    HasLimitsOfSize.has_limits_of_shape _
  have _ : HasLimitsOfShape (Discrete S) (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
    HasLimitsOfSize.has_limits_of_shape _
  let Φ (x : S) := Scheme.pointSmallEtale (GeometricPoint.ofPoint x).hom
  let E (x : S) : ModuleCat.{u} Λ := Injective.under ((Φ x).sheafFiber.obj I)
  let J := ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf (E x)
  let adjModPt (x : S) := (Φ x).skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)
  let i : I ⟶ J := Limits.Pi.lift fun x ↦
    ((adjModPt x).homEquiv I (E x)) (Injective.ι ((Φ x).sheafFiber.obj I))
  have _ : Mono i := by
    have hst (x : S) : Mono ((Φ x).sheafFiber.map i) := by
      have hπ : i ≫ Limits.Pi.π (fun y ↦ (Φ y).skyscraperSheaf (E y)) x =
          ((adjModPt x).homEquiv I (E x)) (Injective.ι ((Φ x).sheafFiber.obj I)) :=
        Limits.Pi.lift_comp_π _ x
      have hcomp : (Φ x).sheafFiber.map i ≫ (Φ x).sheafFiber.map (Limits.Pi.π _ x) ≫
          ((adjModPt x).counit.app (E x)) = Injective.ι ((Φ x).sheafFiber.obj I) := by
        rw [← Functor.map_comp_assoc, hπ]
        exact ((adjModPt x).homEquiv_counit I (E x) _).symm.trans (Equiv.symm_apply_apply _ _)
      exact mono_of_mono_fac hcomp
    exact (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectMonomorphisms
      (ModuleCat.{u} Λ)).mono_iff i).mpr (fun ⟨_, ⟨x⟩⟩ ↦ hst x)
  let r : J ⟶ I := Injective.factorThru (𝟙 I) i
  have hir : i ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) i
  have hLimFib (x : S) (W : S.Etaleᵒᵖ) :
      HasLimitsOfShape (Discrete ((Φ x).fiber.obj W.unop)) (ModuleCat.{u} Λ) :=
    HasLimitsOfSize.has_limits_of_shape _
  let eJ : (forgetModSheaf S Λ).obj J ≅
      ∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf
        ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj (E x)) :=
    (PreservesProduct.iso (forgetModSheaf S Λ) _).trans
      (Limits.Pi.mapIso fun x ↦ ObjectProperty.isoMk _
        (NatIso.ofComponents (fun W ↦
          let _ := hLimFib x W
          PreservesProduct.iso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) _) (fun {U W} g ↦ by
            let _ := hLimFib x U; let _ := hLimFib x W
            let F := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
            apply Limits.Pi.hom_ext; intro v
            change (F.map (Limits.Pi.lift fun w ↦
                Limits.Pi.π (fun _ ↦ E x) ((Φ x).fiber.map g.unop w)) ≫
                (PreservesProduct.iso F _).hom) ≫ Limits.Pi.π _ v =
              ((PreservesProduct.iso F _).hom ≫ Limits.Pi.lift fun w ↦
                Limits.Pi.π (fun _ ↦ F.obj (E x)) ((Φ x).fiber.map g.unop w)) ≫ Limits.Pi.π _ v
            rw [Category.assoc, Category.assoc, PreservesProduct.iso_hom, PreservesProduct.iso_hom,
              piComparison_comp_π, ← F.map_comp, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π,
              piComparison_comp_π])))
  have _ := subsingleton_H'_succ_piSkyscraper S
    (fun x ↦ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj (E x)) V q
  let eJV : ((forgetModSheaf S Λ).obj J).H' (q + 1) V ≃+
      (∏ᶜ fun x : S ↦ (Φ x).skyscraperSheaf
        ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj (E x))).H' (q + 1) V :=
    (((Sheaf.cohomologyPresheafFunctor S.smallEtaleTopology (q + 1) ⋙
      (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op V)).mapIso eJ)).addCommGroupIsoToAddEquiv
  let evV := Sheaf.cohomologyPresheafFunctor S.smallEtaleTopology (q + 1) ⋙
    (evaluation S.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op V)
  have _ : Subsingleton (evV.obj ((forgetModSheaf S Λ).obj J)) :=
    eJV.injective.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  have hsec (z : ((forgetModSheaf S Λ).obj I).H' (q + 1) V) :
      evV.map ((forgetModSheaf S Λ).map r) (evV.map ((forgetModSheaf S Λ).map i) z) = z := by
    rw [← ConcreteCategory.comp_apply, ← evV.map_comp, ← (forgetModSheaf S Λ).map_comp, hir,
      (forgetModSheaf S Λ).map_id, evV.map_id, ConcreteCategory.id_apply]
  rw [← hsec a, ← hsec b, Subsingleton.elim (evV.map ((forgetModSheaf S Λ).map i) a)
    (evV.map ((forgetModSheaf S Λ).map i) b)]

scoped instance instAdditiveSmallEtalePushforwardModCat {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] : (f.smallEtalePushforward (ModuleCat.{u} Λ)).Additive :=
  (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).right_adjoint_additive

/-- Higher direct images of étale sheaves of $\Lambda$-modules agree with abelian higher direct
images after forgetting the $\Lambda$-module structure:
$U(R^q f_*^{\mathrm{Mod}} F) \cong R^q f_*^{\mathrm{Ab}} U(F)$. -/
@[expose] def forgetModSheafHigherDirectImageIso {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ) :
    (forgetModSheaf Y Λ).obj
        (((f.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerived q).obj F) ≅
      (f.smallEtaleHigherDirectImage q).obj ((forgetModSheaf X Λ).obj F) := by
  let I := injectiveResolution F
  let U_X := forgetModSheaf X Λ; let U_Y := forgetModSheaf Y Λ
  let L : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℕ :=
    (U_X.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let ι₀ : U_X.obj F ⟶ L.X 0 := U_X.map (I.ι.f 0)
  have : Mono (I.ι.f 0) := mono_of_isLimit_fork I.isLimitKernelFork
  have : Mono ι₀ := U_X.map_mono (I.ι.f 0)
  have hι : ι₀ ≫ L.d 0 1 = 0 := by
    change U_X.map (I.ι.f 0) ≫ U_X.map (I.cocomplex.d 0 1) = 0
    rw [← U_X.map_comp, I.ι_f_zero_comp_complex_d, U_X.map_zero]
  have hι' : (ShortComplex.mk ι₀ (L.d 0 1) hι).Exact :=
    I.exact₀.map U_X
  have hL : ∀ j, L.ExactAt (j + 1) := fun j ↦
    (I.cocomplex_exactAt_succ j).map U_X
  have hLV : ∀ V j k, Subsingleton ((L.X j).H' (k + 1) V) := fun V j k ↦
    subsingleton_H'_succ_forgetMod_of_injective X Λ (I.cocomplex.X j) V k
  have hPush : ((U_Y.mapHomologicalComplex (.up ℕ)).obj
        (((f.smallEtalePushforward (ModuleCat.{u} Λ)).mapHomologicalComplex (.up ℕ)).obj
          I.cocomplex)).homology q ≅
      (((f.smallEtalePushforward AddCommGrpCat.{u}).mapHomologicalComplex (.up ℕ)).obj
        L).homology q :=
    (HomologicalComplex.homologyFunctor _ _ q).mapIso <|
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app I.cocomplex ≪≫
        (NatIso.mapHomologicalComplex (forgetModSheafPushforwardIso f Λ) _).app I.cocomplex ≪≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app I.cocomplex).symm
  exact U_Y.mapIso (I.isoRightDerivedObj (f.smallEtalePushforward (ModuleCat.{u} Λ)) q) ≪≫
    ((U_Y.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) q).app _).symm ≪≫ hPush ≪≫
    f.smallEtaleBaseChange.sheafPushforwardContinuousHomologyIsoSheafify
      Y.smallEtaleTopology X.smallEtaleTopology ι₀ hι hι' hL hLV q ≪≫
    (f.smallEtaleBaseChange.sheafHigherDirectImageObjIsoSheafify
      Y.smallEtaleTopology X.smallEtaleTopology (U_X.obj F) q).symm

/-- Canonical morphism $\mathbb{Z}_U \to U(\Lambda_U)$ of abelian étale sheaves. -/
@[expose] def freeYonedaToForgetFreeModule (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (U : S.Etale) :
    (freeYonedaSheafFunctor S.smallEtaleTopology).obj U ⟶
      (forgetModSheaf S Λ).obj ((freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).obj U) :=
  (freeYonedaSheafSectionsEquiv S.smallEtaleTopology U _).symm
    (freeModuleYonedaSheafSectionsEquiv S.smallEtaleTopology Λ U _ (𝟙 _))

@[reassoc] theorem freeYonedaToForgetFreeModule_naturality (S : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] {U V : S.Etale} (f : U ⟶ V) :
    (freeYonedaSheafFunctor S.smallEtaleTopology).map f ≫ freeYonedaToForgetFreeModule S Λ V =
      freeYonedaToForgetFreeModule S Λ U ≫
        (forgetModSheaf S Λ).map ((freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).map f) := by
  apply (freeYonedaSheafSectionsEquiv S.smallEtaleTopology U _).injective
  rw [freeYonedaSheafSectionsEquiv_naturality_left, freeYonedaSheafSectionsEquiv_naturality_right]
  dsimp only [freeYonedaToForgetFreeModule]
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  change ((freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).obj V).obj.map f.op
      (freeModuleYonedaSheafSectionsEquiv S.smallEtaleTopology Λ V _ (𝟙 _)) =
    ((freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).map f).hom.app (op U)
      (freeModuleYonedaSheafSectionsEquiv S.smallEtaleTopology Λ U _ (𝟙 _))
  rw [← freeModuleYonedaSheafSectionsEquiv_naturality_left,
    ← freeModuleYonedaSheafSectionsEquiv_naturality_right, Category.comp_id, Category.id_comp]

/-- Canonical morphism $\mathbb{Z}_{V, U} \to U(\Lambda_{V, U})$ of relative free sheaves. -/
@[expose] def relativeFreeYonedaToForgetRelativeFreeModule (S : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] {U V : S.Etale} (i : U ⟶ V) :
    relativeFreeYonedaSheaf S.smallEtaleTopology i ⟶
      (forgetModSheaf S Λ).obj (relativeFreeModuleYonedaSheaf S.smallEtaleTopology Λ i) :=
  cokernel.desc ((freeYonedaSheafFunctor S.smallEtaleTopology).map i)
    (freeYonedaToForgetFreeModule S Λ V ≫
      (forgetModSheaf S Λ).map
        (cokernel.π ((freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).map i))) <| by
    rw [freeYonedaToForgetFreeModule_naturality_assoc, ← (forgetModSheaf S Λ).map_comp,
      cokernel.condition, (forgetModSheaf S Λ).map_zero, Limits.comp_zero]

@[reassoc (attr := simp)]
theorem cokernel_π_relativeFreeYonedaToForgetRelativeFreeModule (S : Scheme.{u}) (Λ : Type u)
    [CommRing Λ] {U V : S.Etale} (i : U ⟶ V) :
    cokernel.π ((freeYonedaSheafFunctor S.smallEtaleTopology).map i) ≫
        relativeFreeYonedaToForgetRelativeFreeModule S Λ i =
      freeYonedaToForgetFreeModule S Λ V ≫
        (forgetModSheaf S Λ).map
          (cokernel.π ((freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).map i)) :=
  cokernel.π_desc _ _ _

/-- Canonical relative `Ext` comparison
$\mathrm{Ext}^q(\Lambda_{V, U}, F) \simeq+ H^q(V, U; U(F))$ for any monomorphism $i : U \to V$
in $S_{\mathrm{ét}}$. -/
@[expose] def forgetRelativeModuleExtAddEquiv (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U V : S.Etale} (i : U ⟶ V) [Mono i] (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    (q : ℕ) :
    Ext.{u} (relativeFreeModuleYonedaSheaf S.smallEtaleTopology Λ i) F q ≃+
      ((forgetModSheaf S Λ).obj F).relativeH' i q := by
  let ψ := relativeFreeYonedaToForgetRelativeFreeModule S Λ i
  let hom (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (k : ℕ) :
      Ext.{u} (relativeFreeModuleYonedaSheaf S.smallEtaleTopology Λ i) G k →+
        ((forgetModSheaf S Λ).obj G).relativeH' i k :=
    ((Ext.mk₀ ψ).precomp ((forgetModSheaf S Λ).obj G) (zero_add k)).comp
      ((forgetModSheaf S Λ).mapExtAddHom _ G k)
  suffices hbij : ∀ (k : ℕ) (G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)),
      Function.Bijective (hom G k) from
    AddEquiv.ofBijective (hom F q) (hbij q F)
  intro k; induction k with
  | zero =>
    intro G
    let eL := relativeFreeModuleYonedaExtZeroEquiv S.smallEtaleTopology Λ i G
    let eR := Sheaf.relativeH'.zeroEquiv ((forgetModSheaf S Λ).obj G) i
    have hcomp : ∀ α, ((eR (hom G 0 α)).1 : G.obj.obj (op V)) = (eL α).1 := fun α ↦ by
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
      dsimp only [eL, eR]
      rw [Sheaf.relativeH'.coe_zeroEquiv_apply, coe_relativeFreeModuleYonedaExtZeroEquiv_apply]
      dsimp only [hom, AddMonoidHom.comp_apply, Ext.precomp, Functor.mapExtAddHom]
      change freeYonedaSheafSectionsEquiv _ V _ (cokernel.π _ ≫ Ext.addEquiv₀ ((Ext.mk₀ ψ).comp
        ((Ext.mk₀ φ).mapExactFunctor (forgetModSheaf S Λ)) (zero_add 0))) = _
      rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        show Ext.addEquiv₀ (Ext.mk₀ (ψ ≫ (forgetModSheaf S Λ).map φ)) =
          ψ ≫ (forgetModSheaf S Λ).map φ from Ext.addEquiv₀.apply_symm_apply _,
        show Ext.addEquiv₀ (Ext.mk₀ φ) = φ from Ext.addEquiv₀.apply_symm_apply _]
      dsimp only [ψ, relativeFreeYonedaToForgetRelativeFreeModule]
      rw [← Category.assoc, cokernel.π_desc, Category.assoc, ← (forgetModSheaf S Λ).map_comp,
        freeYonedaSheafSectionsEquiv_naturality_right]
      dsimp only [freeYonedaToForgetFreeModule]
      rw [AddEquiv.apply_symm_apply]
      change (cokernel.π _ ≫ φ).hom.app (op V)
        (freeModuleYonedaSheafSectionsEquiv _ Λ V _ (𝟙 _)) = _
      rw [← freeModuleYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]
    let eKer : LinearMap.ker (G.obj.map i.op).hom ≃+
        (((forgetModSheaf S Λ).obj G).obj.map i.op).hom.ker :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have hfun : ⇑eR ∘ ⇑(hom G 0) = ⇑eKer ∘ ⇑eL := funext fun α ↦ Subtype.ext (hcomp α)
    exact (Function.Bijective.of_comp_iff' eR.bijective _).mp
      (hfun ▸ eKer.bijective.comp eL.bijective)
  | succ k ih =>
    intro G
    let I := Injective.under G; let ι := Injective.ι G
    let Q := cokernel ι; let p := cokernel.π ι
    let SC := ShortComplex.mk ι p (cokernel.condition ι)
    have hSC : SC.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι)
      inferInstance inferInstance
    have hSC_U : (SC.map (forgetModSheaf S Λ)).ShortExact := hSC.map_of_exact (forgetModSheaf S Λ)
    have hSubI : Subsingleton (((forgetModSheaf S Λ).obj I).relativeH' i (k + 1)) := by
      cases k with
      | zero =>
        have _ := subsingleton_H'_succ_forgetMod_of_injective S Λ I V 0
        have hsec : Function.Surjective (((forgetModSheaf S Λ).obj I).obj.map i.op) := fun s ↦ by
          let fU := (freeModuleYonedaSheafSectionsEquiv S.smallEtaleTopology Λ U I).symm s
          let fV := Injective.factorThru fU ((freeModuleYonedaSheafFunctor _ Λ).map i)
          refine ⟨freeModuleYonedaSheafSectionsEquiv S.smallEtaleTopology Λ V I fV, ?_⟩
          change I.obj.map i.op
            (freeModuleYonedaSheafSectionsEquiv S.smallEtaleTopology Λ V I fV) = s
          rw [← freeModuleYonedaSheafSectionsEquiv_naturality_left,
            Injective.comp_factorThru, LinearEquiv.apply_symm_apply]
        have hsurj : Function.Surjective ((((forgetModSheaf S Λ).obj I).cohomologyPresheaf 0).map
            i.op) := Sheaf.cohomologyPresheaf_zero_map_surjective _ i hsec
        refine subsingleton_of_forall_eq 0 fun x ↦ ?_
        obtain ⟨u, hu⟩ := (Sheaf.relativeH'.exact_δ_toH' ((forgetModSheaf S Λ).obj I) i
          (add_zero 1) x).mp (Subsingleton.elim _ _)
        obtain ⟨v, rfl⟩ := hsurj u
        rw [← hu]
        exact (Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ ((forgetModSheaf S Λ).obj I) i
          (add_zero 1) _).mpr ⟨v, rfl⟩
      | succ m =>
        have _ := subsingleton_H'_succ_forgetMod_of_injective S Λ I V (m + 1)
        have _ := subsingleton_H'_succ_forgetMod_of_injective S Λ I U m
        exact subsingleton_of_forall_eq 0 fun x ↦ by
          obtain ⟨u, hu⟩ := (Sheaf.relativeH'.exact_δ_toH' ((forgetModSheaf S Λ).obj I) i
            (show 1 + (m + 1) = m + 2 by omega) x).mp (Subsingleton.elim _ _)
          rw [← hu, Subsingleton.elim u 0, map_zero]
    let RMod := relativeFreeModuleYonedaSheaf S.smallEtaleTopology Λ i
    let RAb := relativeFreeYonedaSheaf S.smallEtaleTopology i
    let f₁ := (Ext.mk₀ p).postcomp RMod (add_zero k)
    let g₁ := hSC.extClass.postcomp RMod (a := k) (b := k + 1) rfl
    let f₂ := (Ext.mk₀ ((forgetModSheaf S Λ).map p)).postcomp RAb (add_zero k)
    let g₂ := hSC_U.extClass.postcomp RAb (a := k) (b := k + 1) rfl
    have hsq1 : f₂.comp (hom I k) = (hom Q k).comp f₁ := by
      ext α; change ((Ext.mk₀ ψ).comp (α.mapExactFunctor (forgetModSheaf S Λ)) (zero_add k)).comp
          (Ext.mk₀ ((forgetModSheaf S Λ).map p)) (add_zero k) =
        (Ext.mk₀ ψ).comp ((α.comp (Ext.mk₀ p) (add_zero k)).mapExactFunctor (forgetModSheaf S Λ))
          (zero_add k)
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    have hsq2 : g₂.comp (hom Q k) = (hom G (k + 1)).comp g₁ := by
      ext α; change ((Ext.mk₀ ψ).comp (α.mapExactFunctor (forgetModSheaf S Λ)) (zero_add k)).comp
          hSC_U.extClass rfl =
        (Ext.mk₀ ψ).comp ((α.comp hSC.extClass rfl).mapExactFunctor (forgetModSheaf S Λ))
          (zero_add (k + 1))
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
        ← Ext.comp_assoc _ _ _ (zero_add k) rfl (by omega)]
    have _ : Subsingleton (Ext.{u} RMod SC.X₂ (k + 1)) := Ext.subsingleton_of_injective RMod I k
    have _ : Subsingleton (Ext.{u} RAb (SC.map (forgetModSheaf S Λ)).X₂ (k + 1)) := hSubI
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      f₁ g₁ f₂ g₂ (hom I k) (hom Q k) (hom G (k + 1)) hsq1 hsq2
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hSC k (k + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hSC_U k (k + 1) rfl))
      (ih I).surjective (ih Q)
      (fun x ↦ Ext.covariant_sequence_exact₁ _ hSC x (Subsingleton.elim _ _) rfl)
      (fun y ↦ Ext.covariant_sequence_exact₁ _ hSC_U y (Subsingleton.elim _ _) rfl)

@[simp] theorem forgetRelativeModuleExtAddEquiv_apply (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U V : S.Etale} (i : U ⟶ V) [Mono i] (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    (q : ℕ) (x : Ext.{u} (relativeFreeModuleYonedaSheaf S.smallEtaleTopology Λ i) F q) :
    forgetRelativeModuleExtAddEquiv S Λ i F q x =
      (Ext.mk₀ (relativeFreeYonedaToForgetRelativeFreeModule S Λ i)).comp
        (x.mapExactFunctor (forgetModSheaf S Λ)) (zero_add q) := by
  simp [forgetRelativeModuleExtAddEquiv]

end SmallEtalePurityEngine

-- ### Concrete Unconditional Ground Witness
section GroundWitness
private theorem laurent_idempotent_rat_witness :
    (∀ e : ℚ[T;T⁻¹], IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      Nonempty (ℚ[T;T⁻¹] ≃+* Localization.Away (Polynomial.X : ℚ[X])) :=
  ⟨fun e he ↦ laurent_isIdempotentElem_eq_zero_or_one e he, ⟨laurentEquivLocalizationAway ℚ⟩⟩
end GroundWitness

end PaperLib
