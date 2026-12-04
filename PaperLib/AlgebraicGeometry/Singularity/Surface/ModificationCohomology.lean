module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.AlgebraicGeometry.Birational.RationalMap
public import TauCeti.AlgebraicGeometry.Cohomology.Localization
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import PaperLib.AlgebraicGeometry.Singularity.Surface.ExceptionalEuler

import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Scheme.Induction
import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris

/-!
# Modification Centres and Open-Cohomology Pullback Tools

This module provides the auxiliary commutative-algebra, birational-geometry, and Mayer–Vietoris
cohomology infrastructure used to prove Grothendieck finiteness for good surface resolutions:
* Nullstellensatz-based finite-dimensionality of modules annihilated by a power of a maximal ideal;
* finiteness of the centre of any modification `π : Z ⟶ R.resolution` of a good surface
  resolution via the valuative criterion for codimension-1 stalks;
* a pure `ℂ`-linear Mayer–Vietoris finite-dimensionality induction step;
* `ℂ`-linear unit pullback on open cohomology and bijectivity over the isomorphism locus.

## Main declarations

* `PaperLib.AlgebraicGeometry.finiteDimensional_of_moduleFinite_of_pow_smul_eq_zero`
* `PaperLib.AlgebraicGeometry.finite_centre_of_isModification_resolution`
* `PaperLib.AlgebraicGeometry.mayerVietoris_finDim_step`
* `PaperLib.AlgebraicGeometry.unitPullbackLinear`
* `PaperLib.AlgebraicGeometry.bijective_unitPullbackLinear_of_le_isoLocus`
* `PaperLib.AlgebraicGeometry.cohomologyOnOpenEquivUnit`
* `PaperLib.AlgebraicGeometry.algebraFiniteType_globalSections`

## References

* A. Grothendieck, *Éléments de géométrie algébrique III (Première partie)*,
  Publ. Math. IHÉS 11 (1961), §3.2.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter III, §5 and §8.
-/


public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

/-! ### 1. Finite-dimensionality of modules supported at a maximal ideal -/

section MaximalIdealSupport

/-- A finitely generated module `M` over a finite-type `ℂ`-algebra `A` such that every element of
a maximal ideal `m ⊂ A` acts locally nilpotently on `M` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_of_moduleFinite_of_pow_smul_eq_zero
    {A M : Type*} [CommRing A] [IsNoetherianRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (m : Ideal A) [m.IsMaximal]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] [Module.Finite A M]
    (hkill : ∀ a ∈ m, ∀ x : M, ∃ k : ℕ, a ^ k • x = 0) :
    FiniteDimensional ℂ M := by
  have hm_rad : m ≤ (Module.annihilator A M).radical := by
    intro a ha
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := M)
    choose k hk using fun s : S ↦ hkill a ha s.1
    let K : ℕ := Finset.univ.sup k
    refine ⟨K, Module.mem_annihilator.mpr fun x ↦ ?_⟩
    refine Submodule.span_induction (p := fun y _ ↦ a ^ K • y = 0)
      (fun s hs ↦ ?_) (smul_zero _)
      (fun _ _ _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_comm, hu, smul_zero]) (hS.symm ▸ Submodule.mem_top : x ∈ _)
    have hle : k ⟨s, hs⟩ ≤ K := Finset.le_sup (f := k) (Finset.mem_univ (⟨s, hs⟩ : S))
    rw [← Nat.add_sub_of_le hle, pow_add, mul_smul, smul_comm, hk ⟨s, hs⟩, smul_zero]
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hm_rad (IsNoetherian.noetherian m)
  have hstep : ∀ (n : ℕ) (P : Submodule A M),
      (∀ a ∈ m ^ n, ∀ x ∈ P, a • x = 0) → FiniteDimensional ℂ P := by
    intro n; induction n with
    | zero =>
        intro P hP
        have : Subsingleton P := ⟨fun x y ↦ Subtype.ext <| by
          have hx := hP 1 (by simp) x.1 x.2; have hy := hP 1 (by simp) y.1 y.2
          rw [one_smul] at hx hy; exact hx.trans hy.symm⟩
        exact Module.Finite.of_finite
    | succ n ih =>
        intro P hP
        let P' : Submodule A M := m • P
        have hP'_le : P' ≤ P := Submodule.smul_le.mpr fun r _ x hx ↦ P.smul_mem r hx
        have hP'_fin : FiniteDimensional ℂ P' := ih P' fun a ha y hy ↦ by
          refine Submodule.smul_induction_on hy (fun r hr x hx ↦ by
            rw [← mul_smul]
            exact hP (a * r) (pow_succ m n ▸ Ideal.mul_mem_mul ha hr) x hx)
            (fun _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
        let Qsub : Submodule A P := P'.comap P.subtype
        have hQsub_fin : FiniteDimensional ℂ Qsub := by
          let e : Qsub ≃ₗ[ℂ] P' :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, hP'_le y.2⟩, y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          exact Module.Finite.equiv e.symm
        have hquot_fin : FiniteDimensional ℂ (P ⧸ Qsub) := by
          let _ : Field (A ⧸ m) := Ideal.Quotient.field m
          have : Algebra.FiniteType ℂ (A ⧸ m) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ m)
              Ideal.Quotient.mk_surjective
          have : Module.Finite ℂ (A ⧸ m) :=
            finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
          obtain ⟨S_q, hSq⟩ := Module.Finite.fg_top (R := ℂ) (M := A ⧸ m)
          choose b hb using fun q : S_q ↦ Ideal.Quotient.mk_surjective (I := m) q.1
          have : Module.Finite A P := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian P)
          have : Module.Finite A (P ⧸ Qsub) := Module.Finite.quotient A Qsub
          obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := A) (M := P ⧸ Qsub)
          let genFn : S_q × T → P ⧸ Qsub := fun p ↦ b p.1 • p.2.1
          refine Module.Finite.of_fg_top
            ⟨(Set.finite_range genFn).toFinset, eq_top_iff.mpr fun z _ ↦ ?_⟩
          rw [Set.Finite.coe_toFinset]
          obtain ⟨coeff, -, hcoeff⟩ := Submodule.mem_span_finset.mp
            (hT.symm ▸ Submodule.mem_top : z ∈ Submodule.span A (T : Set (P ⧸ Qsub)))
          rw [← hcoeff]
          refine sum_mem fun t ht ↦ ?_
          obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp
            (hSq.symm ▸ Submodule.mem_top :
              Ideal.Quotient.mk m (coeff t) ∈ Submodule.span ℂ (S_q : Set (A ⧸ m)))
          let a0 : A := ∑ q ∈ S_q.attach, algebraMap ℂ A (c q.1) * b q
          have hdiff : coeff t - a0 ∈ m := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hc, map_sum]
            rw [← Finset.sum_attach S_q (fun q ↦ c q • q)]
            exact Finset.sum_congr rfl fun q _ ↦ by
              rw [map_mul, hb q, Algebra.smul_def]; rfl
          have hzero : (coeff t - a0) • t = 0 := by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Qsub t
            exact (Submodule.Quotient.mk_eq_zero Qsub).mpr (Submodule.smul_mem_smul hdiff x.2)
          have hct : coeff t • t = a0 • t := sub_eq_zero.mp (by rwa [sub_smul] at hzero)
          rw [hct, Finset.sum_smul]
          refine sum_mem fun q _ ↦ ?_
          rw [mul_smul, algebraMap_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q, ⟨t, ht⟩), rfl⟩)
        have : FiniteDimensional ℂ (Qsub.restrictScalars ℂ) := hQsub_fin
        have : FiniteDimensional ℂ (P ⧸ Qsub.restrictScalars ℂ) := hquot_fin
        exact Module.Finite.of_submodule_quotient (Qsub.restrictScalars ℂ)
  have : FiniteDimensional ℂ (⊤ : Submodule A M) :=
    hstep N ⊤ fun a ha x _ ↦ Module.mem_annihilator.mp (hN ha) x
  exact Module.Finite.equiv ((Submodule.topEquiv (R := A) (M := M)).restrictScalars ℂ)

end MaximalIdealSupport

/-! ### 2. Valuative iso-locus and finiteness of modification centres on surfaces -/

section ModificationCentre

/-- In a quasi-sober irreducible space, every nonempty open set contains `genericPoint X`. -/
theorem genericPoint_mem_of_nonempty_open {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] [QuasiSober X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    genericPoint X ∈ U := by
  obtain ⟨y, hy⟩ := hne
  exact ((genericPoint_spec X).specializes (Set.mem_univ y)).mem_open hU hy

/-- If `π : Z ⟶ X` is a modification of integral schemes and the local ring `𝒪_{X, x}` is a
valuation ring, then `π` is an isomorphism in an open neighbourhood of `x`. -/
private lemma mem_isoLocus_of_valuationRing_stalk {Z X : Scheme.{u}} [IsIntegral Z] [IsIntegral X]
    (π : Z ⟶ X) [IsModification π] {x : X} [ValuationRing (X.presheaf.stalk x)] :
    x ∈ π.isoLocus := by
  have hU_ne : (π.isoLocus : Set X).Nonempty := (IsModification.dense_isoLocus π).nonempty
  have hηU : genericPoint X ∈ π.isoLocus :=
    genericPoint_mem_of_nonempty_open π.isoLocus.isOpen hU_ne
  have hηx : genericPoint X ⤳ x := (genericPoint_spec X).specializes (Set.mem_univ x)
  have huc : UniversallyClosed π := inferInstance
  let U : X.Opens := π.isoLocus
  let φ : Spec X.functionField ⟶ Z :=
    U.fromSpecStalkOfMem (genericPoint X) hηU ≫ inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
  have hφ : φ ≫ π = X.fromSpecStalk (genericPoint X) := by
    dsimp only [φ]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  have hsq : CommSq φ
      (Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)))
      π (X.fromSpecStalk x) :=
    ⟨by rw [hφ, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hηx]; rfl⟩
  obtain ⟨l, _, hl₂⟩ := (UniversallyClosed.eq_valuativeCriterion.le _ _ π huc).1
    { R := X.presheaf.stalk x, K := X.functionField, i₁ := φ, i₂ := _, commSq := hsq }
    |>.exists_lift
  dsimp only at hl₂
  let g := Scheme.PartialMap.ofFromSpecStalk (𝟙 X) π l (by simpa using hl₂)
  have hxU : x ∈ g.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk (𝟙 X) π l _
  have hgf : g.hom ≫ π = g.domain.ι := by
    simpa using Scheme.PartialMap.ofFromSpecStalk_comp (𝟙 X) π l (by simpa using hl₂)
  have hPB := isPullback_morphismRestrict π g.domain
  let s : g.domain.toScheme ⟶ (π ⁻¹ᵁ g.domain).toScheme :=
    hPB.lift (𝟙 g.domain.toScheme) g.hom (by simpa using hgf.symm)
  have hs_fst : s ≫ (π ∣_ g.domain) = 𝟙 g.domain.toScheme := hPB.lift_fst _ _ _
  have hleft : (π ∣_ g.domain) ≫ s = 𝟙 (π ⁻¹ᵁ g.domain).toScheme := by
    let W : X.Opens := g.domain ⊓ U
    have hW_iso : IsIso (π ∣_ W) := (π.le_isoLocus_iff).mp inf_le_right
    have hW_ne : (W : Set X).Nonempty :=
      ⟨genericPoint X, genericPoint_mem_of_nonempty_open g.domain.isOpen ⟨x, hxU⟩, hηU⟩
    let V : (π ⁻¹ᵁ g.domain).toScheme.Opens :=
      (π ∣_ g.domain) ⁻¹ᵁ (g.domain.ι ⁻¹ᵁ U)
    have hV_ne : (V : Set (π ⁻¹ᵁ g.domain).toScheme).Nonempty := by
      obtain ⟨w, hw⟩ := hW_ne
      let z0 : Z := (π ⁻¹ᵁ W).ι (inv (π ∣_ W) ⟨w, hw⟩)
      have hz0_map : π z0 = w := by
        have h1 := congrArg
          (fun f : (π ⁻¹ᵁ W).toScheme ⟶ X ↦ f (inv (π ∣_ W) ⟨w, hw⟩))
          (morphismRestrict_ι π W).symm
        have h2 := congrArg (fun f : W.toScheme ⟶ W.toScheme ↦ f ⟨w, hw⟩)
          (IsIso.inv_hom_id (π ∣_ W))
        exact h1.trans (congrArg W.ι h2)
      have hz0_g : z0 ∈ π ⁻¹ᵁ g.domain := by
        change π z0 ∈ g.domain; rw [hz0_map]; exact hw.1
      refine ⟨⟨z0, hz0_g⟩, ?_⟩
      change g.domain.ι ((π ∣_ g.domain) ⟨z0, hz0_g⟩) ∈ U
      have h3 : g.domain.ι ((π ∣_ g.domain) ⟨z0, hz0_g⟩) = π z0 :=
        congrArg (fun f : (π ⁻¹ᵁ g.domain).toScheme ⟶ X ↦ f ⟨z0, hz0_g⟩)
          (morphismRestrict_ι π g.domain)
      rw [h3, hz0_map]; exact hw.2
    have : Nonempty (π ⁻¹ᵁ g.domain).toScheme := let ⟨v, _⟩ := hV_ne; ⟨v⟩
    have : IrreducibleSpace (π ⁻¹ᵁ g.domain).toScheme :=
      IsOpenImmersion.irreducibleSpace (π ⁻¹ᵁ g.domain).ι
    have hV_dom : IsDominant V.ι := by
      rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
      exact V.isOpen.dense hV_ne
    refine ext_of_isDominant_of_isSeparated (π ∣_ g.domain) (by simp [hs_fst]) V.ι ?_
    have hPBW := isPullback_morphismRestrict π W
    have hcomp_s : (V.ι ≫ (π ∣_ g.domain) ≫ s) ≫ (π ⁻¹ᵁ g.domain).ι ≫ π =
        (V.ι ≫ (π ∣_ g.domain)) ≫ g.domain.ι := by
      rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc s,
        hs_fst, Category.id_comp, Category.assoc]
    have hcomp_id : (V.ι ≫ 𝟙 _) ≫ (π ⁻¹ᵁ g.domain).ι ≫ π =
        (V.ι ≫ (π ∣_ g.domain)) ≫ g.domain.ι := by
      rw [Category.comp_id, Category.assoc, ← morphismRestrict_ι]
    have h_factor : ∀ (u : V.toScheme ⟶ (π ⁻¹ᵁ g.domain).toScheme),
        u ≫ (π ⁻¹ᵁ g.domain).ι ≫ π = (V.ι ≫ (π ∣_ g.domain)) ≫ g.domain.ι →
        ∃ uW : V.toScheme ⟶ (π ⁻¹ᵁ W).toScheme,
          uW ≫ (π ⁻¹ᵁ W).ι = u ≫ (π ⁻¹ᵁ g.domain).ι ∧
          uW ≫ (π ∣_ W) ≫ W.ι = (V.ι ≫ (π ∣_ g.domain)) ≫ g.domain.ι := by
      intro u hu
      have hrange : Set.range (V.ι ≫ (π ∣_ g.domain) ≫ g.domain.ι) ⊆ (W : Set X) := by
        rintro _ ⟨p, rfl⟩; exact ⟨((π ∣_ g.domain) (V.ι p)).2, p.2⟩
      let qW : V.toScheme ⟶ W.toScheme :=
        IsOpenImmersion.lift W.ι (V.ι ≫ (π ∣_ g.domain) ≫ g.domain.ι)
          (by simpa using hrange)
      have hqW : qW ≫ W.ι = (V.ι ≫ (π ∣_ g.domain)) ≫ g.domain.ι :=
        (IsOpenImmersion.lift_fac W.ι _ _).trans (Category.assoc _ _ _).symm
      let uW : V.toScheme ⟶ (π ⁻¹ᵁ W).toScheme :=
        hPBW.lift qW (u ≫ (π ⁻¹ᵁ g.domain).ι) (by rw [hqW, Category.assoc u, hu])
      exact ⟨uW, hPBW.lift_snd _ _ _, by rw [← Category.assoc, hPBW.lift_fst _ _ _, hqW]⟩
    obtain ⟨u1, hu1_ι, hu1_W⟩ := h_factor (V.ι ≫ (π ∣_ g.domain) ≫ s) hcomp_s
    obtain ⟨u2, hu2_ι, hu2_W⟩ := h_factor (V.ι ≫ 𝟙 _) hcomp_id
    have hu_eq : u1 = u2 := (cancel_mono (π ∣_ W)).mp <|
      (cancel_mono W.ι).mp (by rw [Category.assoc u1, hu1_W, Category.assoc u2, hu2_W])
    exact (cancel_mono (π ⁻¹ᵁ g.domain).ι).mp (by rw [← hu1_ι, hu_eq, hu2_ι])
  have hiso : IsIso (π ∣_ g.domain) := ⟨⟨s, hleft, hs_fst⟩⟩
  exact (π.mem_isoLocus_iff).mpr ⟨g.domain, hxU, hiso⟩

/-- Every point in the centre of a modification `π : Z ⟶ R.resolution` of a good surface
resolution has codimension `2` and is a closed point. -/
theorem coheight_eq_two_of_mem_centre {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : AlgebraicGeometry.GoodSurfaceResolution ι) {Z : Scheme.{0}} [IsIntegral Z]
    (π : Z ⟶ R.resolution) [IsModification π] {x : R.resolution} (hx : x ∈ π.centre) :
    Order.coheight x = 2 ∧ IsClosed ({x} : Set R.resolution) := by
  have hx_not : x ∉ π.isoLocus := by rwa [Scheme.Hom.centre_def] at hx
  have hle : Order.coheight x ≤ 2 := coheight_le_two_resolution R x
  have hne0 : Order.coheight x ≠ 0 := by
    intro h0
    have hη : x = genericPoint R.resolution := by
      have hspec : genericPoint R.resolution ⤳ x :=
        (genericPoint_spec R.resolution).specializes (Set.mem_univ x)
      by_contra hne
      have hlt : Order.coheight (genericPoint R.resolution) < Order.coheight x :=
        Order.coheight_strictAnti
          (lt_of_le_of_ne hspec (fun h ↦ hne (Inseparable.eq h).symm))
          (lt_of_le_of_lt (coheight_le_two_resolution R _) (by decide))
      rw [h0] at hlt
      exact not_lt_bot hlt
    have hη_in : genericPoint R.resolution ∈ π.isoLocus :=
      genericPoint_mem_of_nonempty_open π.isoLocus.isOpen
        (IsModification.dense_isoLocus π).nonempty
    rw [← hη] at hη_in
    exact hx_not hη_in
  have hne1 : Order.coheight x ≠ 1 := by
    intro h1
    have : IsDiscreteValuationRing (R.resolution.presheaf.stalk x) :=
      IsNormalScheme.isDiscreteValuationRing_stalk x h1
    exact hx_not (mem_isoLocus_of_valuationRing_stalk π)
  have h2 : Order.coheight x = 2 := by
    cases h : Order.coheight x with
    | top => rw [h] at hle; exact absurd hle (by decide)
    | coe n =>
        rw [h] at hle hne0 hne1
        have hn : n ≤ 2 := by exact_mod_cast hle
        have h0 : n ≠ 0 := fun e ↦ hne0 (by simp [e])
        have h1 : n ≠ 1 := fun e ↦ hne1 (by simp [e])
        have : n = 2 := by omega
        simp [this]
  refine ⟨h2, ?_⟩
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm ?_ subset_closure
  intro y hy
  have hspec : x ⤳ y := specializes_iff_mem_closure.mpr hy
  by_contra hne
  have hne' : x ≠ y := fun h ↦ hne (Set.mem_singleton_iff.mpr h.symm)
  have hlt : Order.coheight x < Order.coheight y :=
    Order.coheight_strictAnti
      (lt_of_le_of_ne hspec (fun h ↦ hne' (Inseparable.eq h)))
      (lt_of_le_of_lt (coheight_le_two_resolution R _) (by decide))
  rw [h2] at hlt
  exact not_lt_of_ge (coheight_le_two_resolution R y) hlt

/-- The centre of any modification `π : Z ⟶ R.resolution` of a good surface resolution is
finite. -/
theorem finite_centre_of_isModification_resolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : AlgebraicGeometry.GoodSurfaceResolution ι) {Z : Scheme.{0}} [IsIntegral Z]
    (π : Z ⟶ R.resolution) [IsModification π] :
    π.centre.Finite := by
  let S : Set R.resolution := π.centre
  have hS_closed : IsClosed S := π.isClosed_centre
  have hcomp_fin : (irreducibleComponents S).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  have hsub : S ⊆ ⋃ C ∈ irreducibleComponents S, ((↑) : S → R.resolution) '' C := by
    intro x hx
    exact Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents (⟨x, hx⟩ : S))
      ⟨⟨x, hx⟩, mem_irreducibleComponent, rfl⟩
  refine Set.Finite.subset (hcomp_fin.biUnion fun C hC ↦ ?_) hsub
  obtain ⟨⟨x, hx⟩, hxC⟩ := hC.1.nonempty
  have hC_img_irred : IsIrreducible (((↑) : S → R.resolution) '' C) :=
    hC.1.image _ continuous_subtype_val.continuousOn
  have hcl_sub : IsClosed (((↑) : S → R.resolution) '' C) :=
    (Topology.IsClosedEmbedding.subtypeVal hS_closed).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C hC)
  obtain ⟨g, hg⟩ := QuasiSober.sober hC_img_irred hcl_sub
  have hgx : g ∈ S := by rcases hg.mem with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  have hC_eq_g : ((↑) : S → R.resolution) '' C = {g} := by
    rw [← hg, (coheight_eq_two_of_mem_centre R π hgx).2.closure_eq]
  rw [hC_eq_g]
  exact Set.finite_singleton g

end ModificationCentre

/-! ### 3. Pure `ℂ`-linear Mayer–Vietoris finite-dimensionality step -/

section MayerVietorisFinDim

/-- If a morphism of Mayer–Vietoris long exact sequences of `ℂ`-vector spaces is bijective on
the intersection terms `C_k` and has finite-dimensional kernel and cokernel on the product terms
`B_k`, then it has finite-dimensional kernel and cokernel on the union terms `A_k`. -/
theorem mayerVietoris_finDim_step
    {A A' B B' C C' : ℕ → Type*}
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, AddCommGroup (A' k)] [∀ k, Module ℂ (A' k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    [∀ k, AddCommGroup (B' k)] [∀ k, Module ℂ (B' k)]
    [∀ k, AddCommGroup (C k)] [∀ k, Module ℂ (C k)]
    [∀ k, AddCommGroup (C' k)] [∀ k, Module ℂ (C' k)]
    (f : ∀ k, A k →ₗ[ℂ] B k) (g : ∀ k, B k →ₗ[ℂ] C k)
    (h : ∀ k, C k →ₗ[ℂ] A (k + 1))
    (f' : ∀ k, A' k →ₗ[ℂ] B' k) (g' : ∀ k, B' k →ₗ[ℂ] C' k)
    (h' : ∀ k, C' k →ₗ[ℂ] A' (k + 1))
    (α : ∀ k, A k →ₗ[ℂ] A' k) (β : ∀ k, B k →ₗ[ℂ] B' k)
    (γ : ∀ k, C k →ₗ[ℂ] C' k)
    (hf0 : Function.Injective (f 0)) (hf'0 : Function.Injective (f' 0))
    (hfg : ∀ k, Function.Exact (f k) (g k)) (hgh : ∀ k, Function.Exact (g k) (h k))
    (hhf : ∀ k, Function.Exact (h k) (f (k + 1)))
    (hfg' : ∀ k, Function.Exact (f' k) (g' k)) (hgh' : ∀ k, Function.Exact (g' k) (h' k))
    (hhf' : ∀ k, Function.Exact (h' k) (f' (k + 1)))
    (hsq_f : ∀ k x, f' k (α k x) = β k (f k x))
    (hsq_g : ∀ k x, g' k (β k x) = γ k (g k x))
    (hsq_h : ∀ k x, h' k (γ k x) = α (k + 1) (h k x))
    (hγ : ∀ k, Function.Bijective (γ k))
    (hβ_ker : ∀ k, FiniteDimensional ℂ (LinearMap.ker (β k)))
    (hβ_coker : ∀ k, FiniteDimensional ℂ (B' k ⧸ LinearMap.range (β k))) :
    ∀ k, FiniteDimensional ℂ (LinearMap.ker (α k)) ∧
      FiniteDimensional ℂ (A' k ⧸ LinearMap.range (α k)) := by
  intro k
  have hcoker : FiniteDimensional ℂ (A' k ⧸ LinearMap.range (α k)) := by
    let φ : A' k ⧸ LinearMap.range (α k) →ₗ[ℂ] B' k ⧸ LinearMap.range (β k) :=
      Submodule.mapQ (LinearMap.range (α k)) (LinearMap.range (β k)) (f' k) (by
        rintro _ ⟨a, rfl⟩; exact ⟨f k a, (hsq_f k a).symm⟩)
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨b, hb⟩ : f' k a' ∈ LinearMap.range (β k) :=
        (Submodule.Quotient.mk_eq_zero _).mp hq
      have hgb : g k b = 0 := (hγ k).1 <| by
        rw [map_zero, ← hsq_g k b, hb]; exact (hfg' k (f' k a')).mpr ⟨a', rfl⟩
      obtain ⟨a, ha⟩ := (hfg k b).mp hgb
      have hf'_diff : f' k (a' - α k a) = 0 := by rw [map_sub, hsq_f k a, ha, hb, sub_self]
      cases k with
      | zero =>
          have ha' : a' = α 0 a := sub_eq_zero.mp (hf'0 (by simpa using hf'_diff))
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, ha'.symm⟩
      | succ n =>
          obtain ⟨c', hc'⟩ := (hhf' n (a' - α (n + 1) a)).mp hf'_diff
          obtain ⟨c, rfl⟩ := (hγ n).2 c'
          have ha' : a' = α (n + 1) (a + h n c) := by rw [map_add, ← hsq_h n c, hc']; abel
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a + h n c, ha'.symm⟩
    have := hβ_coker k
    exact FiniteDimensional.of_injective φ hφ_inj
  have hker : FiniteDimensional ℂ (LinearMap.ker (α k)) := by
    cases k with
    | zero =>
        let ψ : LinearMap.ker (α 0) →ₗ[ℂ] LinearMap.ker (β 0) :=
          { toFun := fun x ↦
              ⟨f 0 x.1, by rw [LinearMap.mem_ker, ← hsq_f 0 x.1, x.2, map_zero]⟩
            map_add' := fun x y ↦ Subtype.ext (map_add (f 0) x.1 y.1)
            map_smul' := fun c x ↦ Subtype.ext (map_smul (f 0) c x.1) }
        have := hβ_ker 0
        exact FiniteDimensional.of_injective ψ fun x y hxy ↦
          Subtype.ext (hf0 (congrArg Subtype.val hxy))
    | succ n =>
        let ψ : LinearMap.ker (α (n + 1)) →ₗ[ℂ] LinearMap.ker (β (n + 1)) :=
          { toFun := fun x ↦
              ⟨f (n + 1) x.1, by rw [LinearMap.mem_ker, ← hsq_f (n + 1) x.1, x.2, map_zero]⟩
            map_add' := fun x y ↦ Subtype.ext (map_add (f (n + 1)) x.1 y.1)
            map_smul' := fun c x ↦ Subtype.ext (map_smul (f (n + 1)) c x.1) }
        have hrange_fin : FiniteDimensional ℂ (LinearMap.range ψ) := by
          have := hβ_ker (n + 1); infer_instance
        let γEquiv : C n ≃ₗ[ℂ] C' n := LinearEquiv.ofBijective (γ n) (hγ n)
        let δraw : B' n →ₗ[ℂ] A (n + 1) := (h n).comp (γEquiv.symm.toLinearMap.comp (g' n))
        let δbar : B' n ⧸ LinearMap.range (β n) →ₗ[ℂ] A (n + 1) :=
          Submodule.liftQ (LinearMap.range (β n)) δraw (by
            rintro _ ⟨b, rfl⟩
            change h n (γEquiv.symm (g' n (β n b))) = 0
            rw [hsq_g n b]
            have hinv : γEquiv.symm (γ n (g n b)) = g n b := γEquiv.symm_apply_apply (g n b)
            rw [hinv]
            exact (hgh n (g n b)).mpr ⟨b, rfl⟩)
        have hδrange_fin : FiniteDimensional ℂ (LinearMap.range δbar) := by
          have := hβ_coker n; infer_instance
        let ιker : LinearMap.ker ψ →ₗ[ℂ] LinearMap.range δbar :=
          { toFun := fun x ↦ ⟨x.1.1, by
              have hfx : f (n + 1) x.1.1 = 0 := congrArg Subtype.val x.2
              obtain ⟨c, hc⟩ := (hhf n x.1.1).mp hfx
              have hhc : h' n (γ n c) = 0 := by rw [hsq_h n c, hc]; exact x.1.2
              obtain ⟨b', hb'⟩ := (hgh' n (γ n c)).mp hhc
              refine ⟨Submodule.Quotient.mk b', ?_⟩
              change h n (γEquiv.symm (g' n b')) = x.1.1
              rw [hb']
              change h n (γEquiv.symm (γEquiv c)) = x.1.1
              rw [γEquiv.symm_apply_apply c, hc]⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hkerψ_fin : FiniteDimensional ℂ (LinearMap.ker ψ) :=
          FiniteDimensional.of_injective ιker fun x y hxy ↦
            Subtype.ext (Subtype.ext (congrArg (fun a : LinearMap.range δbar ↦ a.1) hxy))
        have hquotψ_fin :
            FiniteDimensional ℂ (LinearMap.ker (α (n + 1)) ⧸ LinearMap.ker ψ) :=
          Module.Finite.equiv ψ.quotKerEquivRange.symm
        exact Module.Finite.of_submodule_quotient (LinearMap.ker ψ)
  exact ⟨hker, hcoker⟩

end MayerVietorisFinDim

/-! ### 4. Unit pullback on open cohomology, iso-locus bijectivity, and local patches -/

section OpenUnitPullback

theorem appTop_baseRingToGlobalSections {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    (c : ℂ) :
    π.appTop (baseRingToGlobalSections ℂ X c) = baseRingToGlobalSections ℂ Z c := by
  have h := Scheme.Modules.app_baseRingToStructurePresheaf ℂ π ⊤ c
  change π.appTop ((X.baseRingToStructurePresheaf ℂ).app (op ⊤) c) =
    (Z.baseRingToStructurePresheaf ℂ).app (op ⊤) c at h
  rw [Scheme.baseRingToStructurePresheaf_app_top,
    Scheme.baseRingToStructurePresheaf_app_top] at h
  simpa using h

private lemma cohomologyOnMap_smul {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N)
    (k : ℕ) (U : X.Opens) (r : Γ(X, ⊤)) (x : cohomologyOn M k U) :
    cohomologyOnMap φ k U (r • x) = r • cohomologyOnMap φ k U x := by
  rw [cohomologyOn_smul_def, cohomologyOn_smul_def, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← cohomologyOnMap_comp, ← cohomologyOnMap_comp,
    globalSectionsSmul_naturality]

/-- Pullback on cohomology of the structure sheaf over an open `U`, as a `ℂ`-linear map
`H^k(U, 𝒪_X) →ₗ[ℂ] H^k(π⁻¹ U, 𝒪_Z)`. -/
def unitPullbackLinear {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    (U : X.Opens) (k : ℕ) :
    cohomologyOn (𝟙_ X.Modules) k U →ₗ[ℂ]
      cohomologyOn (𝟙_ Z.Modules) k (π ⁻¹ᵁ U) where
  toFun x := cohomologyOnMap (pullbackObjUnitIso π).hom k (π ⁻¹ᵁ U)
    (π.cohomologyOnPullback (𝟙_ X.Modules) k U x)
  map_add' x y := by simp
  map_smul' c x := by
    simp only [RingHom.id_apply, base_smul_cohomologyOn]
    rw [π.cohomologyOnPullback_smul, cohomologyOnMap_smul, appTop_baseRingToGlobalSections]

theorem unitPullbackLinear_apply {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    (U : X.Opens) (k : ℕ) (x : cohomologyOn (𝟙_ X.Modules) k U) :
    unitPullbackLinear π U k x =
      cohomologyOnMap (pullbackObjUnitIso π).hom k (π ⁻¹ᵁ U)
        (π.cohomologyOnPullback (𝟙_ X.Modules) k U x) := by
  dsimp only [unitPullbackLinear, LinearMap.coe_mk, AddHom.coe_mk]

theorem unitPullbackLinear_res {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    {U V : X.Opens} (h : U ≤ V) (k : ℕ) (x : cohomologyOn (𝟙_ X.Modules) k V) :
    cohomologyOnRes (𝟙_ Z.Modules) k (π.preimage_mono h) (unitPullbackLinear π V k x) =
      unitPullbackLinear π U k (cohomologyOnRes (𝟙_ X.Modules) k h x) := by
  dsimp only [unitPullbackLinear, LinearMap.coe_mk, AddHom.coe_mk]
  have hnat := ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ k).map
    ((_root_.SheafOfModules.toSheaf Z.ringCatSheaf).map (pullbackObjUnitIso π).hom)).naturality
    (homOfLE (π.preimage_mono h)).op
  have h1 : cohomologyOnRes (𝟙_ Z.Modules) k (π.preimage_mono h)
      (cohomologyOnMap (pullbackObjUnitIso π).hom k (π ⁻¹ᵁ V)
        (π.cohomologyOnPullback (𝟙_ X.Modules) k V x)) =
      cohomologyOnMap (pullbackObjUnitIso π).hom k (π ⁻¹ᵁ U)
        (cohomologyOnRes ((Scheme.Modules.pullback π).obj (𝟙_ X.Modules)) k (π.preimage_mono h)
          (π.cohomologyOnPullback (𝟙_ X.Modules) k V x)) :=
    (ConcreteCategory.congr_hom hnat (π.cohomologyOnPullback (𝟙_ X.Modules) k V x)).symm
  have h2 :
      cohomologyOnRes ((Scheme.Modules.pullback π).obj (𝟙_ X.Modules)) k (π.preimage_mono h)
        (π.cohomologyOnPullback (𝟙_ X.Modules) k V x) =
      π.cohomologyOnPullback (𝟙_ X.Modules) k U (cohomologyOnRes (𝟙_ X.Modules) k h x) :=
    (ConcreteCategory.congr_hom
      (π.cohomologyOnRes_comp_cohomologyOnPullback (𝟙_ X.Modules) k h) x).symm
  exact h1.trans (congrArg (cohomologyOnMap (pullbackObjUnitIso π).hom k (π ⁻¹ᵁ U)) h2)

theorem unitPullbackLinear_mayerVietorisδ {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    (U V : X.Opens) (k : ℕ) (x : cohomologyOn (𝟙_ X.Modules) k (U ⊓ V)) :
    mayerVietorisδ (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ V) k (k + 1) rfl
        (unitPullbackLinear π (U ⊓ V) k x) =
      unitPullbackLinear π (U ⊔ V) (k + 1)
        (mayerVietorisδ (𝟙_ X.Modules) U V k (k + 1) rfl x) := by
  dsimp only [unitPullbackLinear, LinearMap.coe_mk, AddHom.coe_mk]
  have hnat := ConcreteCategory.congr_hom
    ((Opens.mayerVietorisSquare (π ⁻¹ᵁ U) (π ⁻¹ᵁ V)).δ_naturality_right _
      ((_root_.SheafOfModules.toSheaf Z.ringCatSheaf).map (pullbackObjUnitIso π).hom)
      k (k + 1) rfl)
    (π.cohomologyOnPullback (𝟙_ X.Modules) k (U ⊓ V) x)
  have hpb := π.cohomologyOnPullback_mayerVietorisδ (𝟙_ X.Modules) U V k (k + 1) rfl x
  change mayerVietorisδ (𝟙_ Z.Modules) (π ⁻¹ᵁ U) (π ⁻¹ᵁ V) k (k + 1) rfl
      (cohomologyOnMap (pullbackObjUnitIso π).hom k (π ⁻¹ᵁ U ⊓ π ⁻¹ᵁ V)
        (π.cohomologyOnPullback (𝟙_ X.Modules) k (U ⊓ V) x)) =
    cohomologyOnMap (pullbackObjUnitIso π).hom (k + 1) (π ⁻¹ᵁ U ⊔ π ⁻¹ᵁ V)
      (π.cohomologyOnPullback (𝟙_ X.Modules) (k + 1) (U ⊔ V)
        (mayerVietorisδ (𝟙_ X.Modules) U V k (k + 1) rfl x))
  rw [hpb]
  exact hnat.symm

/-- In degree zero, `unitPullbackLinear π U 0` corresponds to
`π.app U : Γ(X, U) ⟶ Γ(Z, π⁻¹ U)`. -/
theorem unitPullbackLinear_zero_equiv {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    (U : X.Opens) (r : Γ(X, U)) :
    cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ U)
        (unitPullbackLinear π U 0 ((cohomologyOnZeroEquiv (𝟙_ X.Modules) U).symm r)) =
      π.app U r := by
  dsimp only [unitPullbackLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [cohomologyOnZeroEquiv_naturality, π.cohomologyOnZeroEquiv_cohomologyOnPullback]
  let r' : Γ(𝟙_ X.Modules, U) := r
  have hsymm : (cohomologyOnZeroEquiv (𝟙_ X.Modules) U)
      ((cohomologyOnZeroEquiv (𝟙_ X.Modules) U).symm r') = r' :=
    (cohomologyOnZeroEquiv (𝟙_ X.Modules) U).apply_symm_apply r'
  rw [hsymm]
  have h := π.pullbackObjUnitIso_hom_app_pullbackSections_ε U r
  simp only [Scheme.Modules.sectionsFunctor_ε] at h
  exact h

theorem topIso_hom_comp_app_comp_topIso_inv {Z X : Scheme.{u}} (π : Z ⟶ X) (U : X.Opens) :
    U.topIso.hom ≫ π.app U ≫ (π ⁻¹ᵁ U).topIso.inv = (π ∣_ U).appTop := by
  rw [morphismRestrict_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv]
  change X.presheaf.map (eqToHom U.ι_image_top.symm).op ≫ π.app U ≫
      Z.presheaf.map (eqToHom (π ⁻¹ᵁ U).ι_image_top).op = _
  rw [π.naturality_assoc, ← Functor.map_comp, ← op_comp]
  rfl

theorem isIso_app_of_isIso_morphismRestrict {Z X : Scheme.{0}} (π : Z ⟶ X) {U : X.Opens}
    (hU : IsIso (π ∣_ U)) : IsIso (π.app U) := by
  have hcomp : IsIso (π.app U ≫ (π ⁻¹ᵁ U).topIso.inv) := by
    have : π.app U ≫ (π ⁻¹ᵁ U).topIso.inv = U.topIso.inv ≫ (π ∣_ U).appTop := by
      rw [← topIso_hom_comp_app_comp_topIso_inv π U, Iso.inv_hom_id_assoc]
    rw [this]; infer_instance
  exact IsIso.of_isIso_comp_right (π.app U) (π ⁻¹ᵁ U).topIso.inv

private lemma bijective_unitPullbackLinear_zero_of_isIso {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    {U : X.Opens} (hU : IsIso (π ∣_ U)) :
    Function.Bijective (unitPullbackLinear π U 0) := by
  have hiso_app : IsIso (π.app U) := isIso_app_of_isIso_morphismRestrict π hU
  let eX := (cohomologyOnZeroEquiv (𝟙_ X.Modules) U).symm.toEquiv
  let eZ := (cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ U)).symm.toEquiv
  have hcomm : (fun r ↦ unitPullbackLinear π U 0 (eX r)) = (fun r ↦ eZ (π.app U r)) := by
    funext r
    apply (cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ U)).injective
    exact (unitPullbackLinear_zero_equiv π U r).trans
      ((cohomologyOnZeroEquiv (𝟙_ Z.Modules) (π ⁻¹ᵁ U)).apply_symm_apply _).symm
  have hcomp : Function.Bijective (fun r ↦ unitPullbackLinear π U 0 (eX r)) := by
    rw [hcomm]; exact eZ.bijective.comp (ConcreteCategory.bijective_of_isIso (π.app U))
  exact (Function.Bijective.of_comp_iff (unitPullbackLinear π U 0) eX.bijective).mp hcomp

/-- Over any quasi-compact quasi-separated open `U ≤ π.isoLocus`, the pullback map
`H^k(U, 𝒪_X) → H^k(π⁻¹ U, 𝒪_Z)` is bijective in every degree `k : ℕ`. -/
theorem bijective_unitPullbackLinear_of_le_isoLocus {Z X : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (π : Z ⟶ X) [π.IsOver (Spec (.of ℂ))]
    {U : X.Opens} (hUc : IsCompact (U : Set X)) (hUqs : IsQuasiSeparated (U : Set X))
    (hU : U ≤ π.isoLocus) (k : ℕ) :
    Function.Bijective (unitPullbackLinear π U k) := by
  refine Scheme.Opens.induction_on_isCompact_isQuasiSeparated
    (P := fun W ↦ W ≤ π.isoLocus → ∀ n, Function.Bijective (unitPullbackLinear π W n))
    U hUc hUqs ?_ ?_ hU k
  · rintro V hV hV_le (_ | n)
    · exact bijective_unitPullbackLinear_zero_of_isIso π ((π.le_isoLocus_iff).mp hV_le)
    · have hisoV : IsIso (π ∣_ V) := (π.le_isoLocus_iff).mp hV_le
      have hpreV : IsAffineOpen (π ⁻¹ᵁ V) := by
        have : IsAffine V.toScheme := hV
        exact IsAffine.of_isIso (π ∣_ V)
      have := subsingleton_cohomologyOn_succ_of_isAffineOpen (𝟙_ X.Modules) hV n
      have := subsingleton_cohomologyOn_succ_of_isAffineOpen (𝟙_ Z.Modules) hpreV n
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · rintro V W _ _ _ hPV hPW hPVW hVW_le (_ | n)
    · exact bijective_unitPullbackLinear_zero_of_isIso π ((π.le_isoLocus_iff).mp hVW_le)
    · have hV_le : V ≤ π.isoLocus := le_sup_left.trans hVW_le
      have hW_le : W ≤ π.isoLocus := le_sup_right.trans hVW_le
      have hVW_inf : V ⊓ W ≤ π.isoLocus := inf_le_left.trans hV_le
      let α := fun m ↦ (unitPullbackLinear π (V ⊔ W) m).toAddMonoidHom
      let β := fun m ↦
        ((unitPullbackLinear π V m).prodMap (unitPullbackLinear π W m)).toAddMonoidHom
      let γ := fun m ↦ (unitPullbackLinear π (V ⊓ W) m).toAddMonoidHom
      have hfrom : ∀ m,
          (mayerVietorisFromProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W)
              m).toAddMonoidHom.comp (β m) =
            (γ m).comp (mayerVietorisFromProdLinear (𝟙_ X.Modules) V W m).toAddMonoidHom :=
        fun m ↦ AddMonoidHom.ext fun p ↦ by
          change mayerVietorisFromProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W) m
              (unitPullbackLinear π V m p.1, unitPullbackLinear π W m p.2) =
            unitPullbackLinear π (V ⊓ W) m
              (mayerVietorisFromProdLinear (𝟙_ X.Modules) V W m p)
          rw [mayerVietorisFromProdLinear_apply, mayerVietorisFromProdLinear_apply, map_sub]
          exact congrArg₂ (· - ·)
            (unitPullbackLinear_res π inf_le_left m p.1)
            (unitPullbackLinear_res π inf_le_right m p.2)
      have hδ :
          (mayerVietorisδLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W) n (n + 1)
              rfl).toAddMonoidHom.comp (γ n) =
            (α (n + 1)).comp
              (mayerVietorisδLinear (𝟙_ X.Modules) V W n (n + 1) rfl).toAddMonoidHom :=
        AddMonoidHom.ext fun x ↦ by
          let z : cohomologyOn (𝟙_ Z.Modules) n (π ⁻¹ᵁ V ⊓ π ⁻¹ᵁ W) :=
            unitPullbackLinear π (V ⊓ W) n x
          change
            mayerVietorisδLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W) n (n + 1) rfl z =
            unitPullbackLinear π (V ⊔ W) (n + 1)
              (mayerVietorisδLinear (𝟙_ X.Modules) V W n (n + 1) rfl x)
          rw [mayerVietorisδLinear_apply, mayerVietorisδLinear_apply]
          exact unitPullbackLinear_mayerVietorisδ π V W n x
      have hto :
          (mayerVietorisToProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W)
              (n + 1)).toAddMonoidHom.comp (α (n + 1)) =
            (β (n + 1)).comp
              (mayerVietorisToProdLinear (𝟙_ X.Modules) V W (n + 1)).toAddMonoidHom :=
        AddMonoidHom.ext fun x ↦ by
          let z : cohomologyOn (𝟙_ Z.Modules) (n + 1) (π ⁻¹ᵁ V ⊔ π ⁻¹ᵁ W) :=
            unitPullbackLinear π (V ⊔ W) (n + 1) x
          change mayerVietorisToProdLinear (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W) (n + 1) z =
            (unitPullbackLinear π V (n + 1)
                (mayerVietorisToProdLinear (𝟙_ X.Modules) V W (n + 1) x).1,
              unitPullbackLinear π W (n + 1)
                (mayerVietorisToProdLinear (𝟙_ X.Modules) V W (n + 1) x).2)
          rw [mayerVietorisToProdLinear_apply, mayerVietorisToProdLinear_apply]
          exact Prod.ext
            (unitPullbackLinear_res π le_sup_left (n + 1) x)
            (unitPullbackLinear_res π le_sup_right (n + 1) x)
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
        _ _ _ _ _ _ _ _ (β n) (γ n) (α (n + 1)) (β (n + 1)) (γ (n + 1))
        (hfrom n) hδ hto (hfrom (n + 1))
        (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear (𝟙_ X.Modules) V W n)
        (exact_mayerVietorisδLinear_mayerVietorisToProdLinear (𝟙_ X.Modules) V W n)
        (exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear (𝟙_ X.Modules) V W (n + 1))
        (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear
          (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W) n)
        (exact_mayerVietorisδLinear_mayerVietorisToProdLinear
          (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W) n)
        (exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear
          (𝟙_ Z.Modules) (π ⁻¹ᵁ V) (π ⁻¹ᵁ W) (n + 1))
        ((hPV hV_le n).2.prodMap (hPW hW_le n).2) (hPVW hVW_inf n)
        ((hPV hV_le (n + 1)).prodMap (hPW hW_le (n + 1))) (hPVW hVW_inf (n + 1)).1

private lemma restrictFunctor_map_globalSectionsSmul {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (r : Γ(X, ⊤)) :
    (Scheme.Modules.restrictFunctor f).map (Scheme.Modules.globalSectionsSmul M r) =
      Scheme.Modules.globalSectionsSmul (M.restrict f) (f.appTop r) := by
  have hnat := (Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality
    (Scheme.Modules.globalSectionsSmul M r)
  rw [Scheme.Modules.pullback_map_globalSectionsSmul,
    ← Scheme.Modules.globalSectionsSmul_naturality] at hnat
  exact (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M)).mp hnat

/-- `ℂ`-linear equivalence `H^k(U, 𝒪_X) ≃ₗ[ℂ] H^k(U.toScheme, 𝒪_U)` for an open `U` of
`X`. -/
def cohomologyOnOpenEquivUnit {X : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    (U : X.Opens) [Scheme.Over U.toScheme (Spec (.of ℂ))] [U.ι.IsOver (Spec (.of ℂ))] (k : ℕ) :
    cohomologyOn (𝟙_ X.Modules) k U ≃ₗ[ℂ] Cohomology (𝟙_ U.toScheme.Modules) k := by
  let e₀ :
      cohomologyOn (𝟙_ X.Modules) k U ≅ cohomologyOn (𝟙_ X.Modules) k U.ι.opensRange :=
    eqToIso (congrArg (cohomologyOn (𝟙_ X.Modules) k) U.opensRange_ι.symm)
  let e₁ : cohomologyOn (𝟙_ X.Modules) k U.ι.opensRange ≅
      AddCommGrpCat.of (Cohomology ((𝟙_ X.Modules).restrict U.ι) k) :=
    (cohomologyOnOpensRangeNatIso U.ι k).app (𝟙_ X.Modules)
  let e₂ : AddCommGrpCat.of (Cohomology ((𝟙_ X.Modules).restrict U.ι) k) ≅
      AddCommGrpCat.of (Cohomology (𝟙_ U.toScheme.Modules) k) :=
    (cohomologyFunctor U.toScheme k).mapIso (restrictUnitIso U.ι)
  let eAdd : cohomologyOn (𝟙_ X.Modules) k U ≃+ Cohomology (𝟙_ U.toScheme.Modules) k :=
    e₀.addCommGroupIsoToAddEquiv.trans
      (e₁.addCommGroupIsoToAddEquiv.trans e₂.addCommGroupIsoToAddEquiv)
  refine
    { __ := eAdd
      map_smul' := fun c x ↦ ?_ }
  simp only [RingHom.id_apply, base_smul_cohomologyOn, base_smul_cohomology]
  have hnat1 :
      cohomologyOnMap (globalSectionsSmul (𝟙_ X.Modules) (baseRingToGlobalSections ℂ X c))
        k U.ι.opensRange ≫ e₁.hom =
      e₁.hom ≫ (cohomologyFunctor U.toScheme k).map
        ((Scheme.Modules.restrictFunctor U.ι).map
          (globalSectionsSmul (𝟙_ X.Modules) (baseRingToGlobalSections ℂ X c))) :=
    (cohomologyOnOpensRangeNatIso U.ι k).hom.naturality
      (globalSectionsSmul (𝟙_ X.Modules) (baseRingToGlobalSections ℂ X c))
  rw [restrictFunctor_map_globalSectionsSmul, appTop_baseRingToGlobalSections U.ι] at hnat1
  have hsmul0 : ∀ (W : X.Opens) (hW : W = U.ι.opensRange)
      (y : cohomologyOn (𝟙_ X.Modules) k W),
      (eqToIso (congrArg (cohomologyOn (𝟙_ X.Modules) k) hW)).hom
        (baseRingToGlobalSections ℂ X c • y) =
      baseRingToGlobalSections ℂ X c •
        (eqToIso (congrArg (cohomologyOn (𝟙_ X.Modules) k) hW)).hom y := by
    rintro _ rfl y; simp
  change e₂.hom (e₁.hom (e₀.hom (baseRingToGlobalSections ℂ X c • x))) =
    baseRingToGlobalSections ℂ U.toScheme c • e₂.hom (e₁.hom (e₀.hom x))
  rw [hsmul0 U U.opensRange_ι.symm x]
  have h1 : e₁.hom (baseRingToGlobalSections ℂ X c • e₀.hom x) =
      baseRingToGlobalSections ℂ U.toScheme c • e₁.hom (e₀.hom x) := by
    rw [cohomologyOn_smul_def, cohomology_smul]
    exact ConcreteCategory.congr_hom hnat1 (e₀.hom x)
  rw [h1]
  let u : (𝟙_ X.Modules).restrict U.ι ⟶ 𝟙_ U.toScheme.Modules := (restrictUnitIso U.ι).hom
  have h2 := (cohomologyMapLinear u k).map_smul
    (baseRingToGlobalSections ℂ U.toScheme c) (e₁.hom (e₀.hom x))
  simp only [cohomologyMapLinear_apply] at h2
  exact h2

/-- An affine scheme locally of finite type over `Spec ℂ` has a finite-type `ℂ`-algebra of
global sections. -/
theorem algebraFiniteType_globalSections {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [IsAffine X] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    let : Algebra ℂ Γ(X, ⊤) := (baseRingToGlobalSections ℂ X).toAlgebra
    Algebra.FiniteType ℂ Γ(X, ⊤) := by
  let _ : Algebra ℂ Γ(X, ⊤) := (baseRingToGlobalSections ℂ X).toAlgebra
  have : LocallyOfFiniteType (X.isoSpec.inv ≫ (X ↘ Spec (.of ℂ))) := inferInstance
  let φ : CommRingCat.of ℂ ⟶ CommRingCat.of Γ(X, ⊤) :=
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (X ↘ Spec (.of ℂ)).appTop
  have hSpec : X.isoSpec.inv ≫ (X ↘ Spec (.of ℂ)) = Spec.map φ := by
    rw [← cancel_epi X.isoSpec.hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (Spec (.of ℂ)).isoSpec.hom, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp, ← Scheme.isoSpec_Spec_hom,
      ← Scheme.isoSpec_hom_naturality]
  have hft_hom : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp
      (hSpec ▸ inferInstance)
  have hφ : φ.hom = algebraMap ℂ Γ(X, ⊤) := by
    ext c; exact (baseRingToGlobalSections_apply ℂ X c).symm
  exact (RingHom.finiteType_algebraMap (A := ℂ) (B := Γ(X, ⊤))).mp (hφ ▸ hft_hom)


end OpenUnitPullback

end

end PaperLib.AlgebraicGeometry
