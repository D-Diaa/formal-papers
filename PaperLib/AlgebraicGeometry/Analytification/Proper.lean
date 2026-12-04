module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Topological Properness of Analytifications of Proper Morphisms

Over an algebraically closed proper nontrivially normed field `K` (in particular `K = ℂ`), this
module proves Grothendieck's properness theorem for analytification (SGA 1, Exposé XII,
Proposition 3.2) unconditionally under standard Lean axioms: every proper morphism `f : X ⟶ Y`
between schemes locally of finite type over `Spec K` induces a topologically proper continuous map
`f.analytificationMap : X.Analytification K → Y.Analytification K`.

The proof proceeds by three standard reductions using the ultrafilter characterization of
topological properness:
1. Reduction to affine target `Y` via an affine open cover of `Y`.
2. Reduction to irreducible source `X` via the finite irreducible component decomposition of the
   Noetherian scheme `X`.
3. Reduction to projective morphisms over affine `Y` via Chow's lemma (graph closure of the
   product of affine projective closures in `Proj (Γ(Y, ⊤)[Z₀, …, Zₙ] ⧸ Jʰ)`), base change of
   projective space, compactness of `ℙⁿ_K(K)`, and surjectivity on `K`-points via the Jacobson
   property.

## Main results

* `PaperLib.AlgebraicGeometry.isProperMap_analytificationMap_projectiveSpace`: properness of the
  analytification of `projectiveSpace R n ↘ Spec R` over a proper nontrivially normed field `K`.
* `PaperLib.AlgebraicGeometry.isProperMap_analytificationMap_projQuotientGrading`: properness of
  the analytification of `Proj I.quotientGrading ↘ Spec R` for every homogeneous ideal `I`.
* `PaperLib.AlgebraicGeometry.surjective_analytificationMap_of_surjective`: surjective morphisms
  between schemes locally of finite type over an algebraically closed field `K` induce surjective
  maps on `K`-point analytifications.
* `PaperLib.AlgebraicGeometry.isProperMap_analytificationMap_of_isProper`: Grothendieck's
  properness theorem for analytification (SGA 1, Exposé XII, Proposition 3.2) under standard Lean
  axioms.
* `PaperLib.AlgebraicGeometry.compactSpace_analytification_of_isProper`: compactness and
  Hausdorffness of `X.Analytification K` for every proper scheme `X` over `Spec K`.

## References

* A. Grothendieck (1971), *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Math. 224, Springer, Exposé XII, Proposition 3.2. DOI: `10.1007/bfb0058656`.
* The Stacks Project, Lemma 30.18.1 (Tag 0200), *Chow's lemma*.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology Filter
open AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Topological Properness Helpers -/

section TopologicalProperHelpers

private theorem exists_ultrafilter_map_eq_of_mem_range {A B : Type*} {i : A → B}
    (𝒰 : Ultrafilter B) (hi : Set.range i ∈ 𝒰) :
    ∃ 𝒱 : Ultrafilter A, Ultrafilter.map i 𝒱 = 𝒰 := by
  have hne : (Filter.comap i (𝒰 : Filter B)).NeBot :=
    Filter.comap_neBot_iff_compl_range.mpr fun h ↦ by
      have hempty : (∅ : Set B) ∈ (𝒰 : Filter B) := by
        have hinter := Filter.inter_mem hi h
        rwa [Set.inter_compl_self] at hinter
      exact Filter.empty_notMem _ hempty
  obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (Filter.comap i (𝒰 : Filter B))
  have hle : (Ultrafilter.map i 𝒱 : Filter B) ≤ (𝒰 : Filter B) := by
    rw [Ultrafilter.coe_map]
    exact (Filter.map_mono h𝒱).trans Filter.map_comap_le
  exact ⟨𝒱, Ultrafilter.coe_injective (Ultrafilter.unique 𝒰 hle)⟩

private theorem isProperMap_of_openCover {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {F : A → B} (hF : Continuous F)
    (hcov : ∀ b : B, ∃ (A₀ B₀ : Type _) (_ : TopologicalSpace A₀) (_ : TopologicalSpace B₀)
      (i : A₀ → A) (j : B₀ → B) (F₀ : A₀ → B₀),
      IsOpenEmbedding i ∧ IsOpenEmbedding j ∧ b ∈ Set.range j ∧
      Set.range i = F ⁻¹' Set.range j ∧ (∀ a₀, j (F₀ a₀) = F (i a₀)) ∧ IsProperMap F₀) :
    IsProperMap F := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hF, fun 𝒰 b hb ↦ ?_⟩
  obtain ⟨A₀, B₀, _, _, i, j, F₀, hi, hj, ⟨b₀, rfl⟩, hpre, hcomm, hF₀⟩ := hcov b
  have hrangeJ : Set.range j ∈ 𝓝 (j b₀) := hj.isOpen_range.mem_nhds ⟨b₀, rfl⟩
  have hrangeI : Set.range i ∈ 𝒰 := by
    rw [hpre]
    exact hb hrangeJ
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_map_eq_of_mem_range 𝒰 hrangeI
  have hi𝒱 : Tendsto i 𝒱 𝒰 := le_of_eq (by rw [← Ultrafilter.coe_map, h𝒱])
  have hcomp : Tendsto (j ∘ F₀) 𝒱 (𝓝 (j b₀)) := by
    have heq : j ∘ F₀ = F ∘ i := funext hcomm
    rw [heq]
    exact hb.comp hi𝒱
  have hF₀tend : Tendsto F₀ 𝒱 (𝓝 b₀) := by
    rw [hj.isInducing.nhds_eq_comap, tendsto_comap_iff]
    exact hcomp
  obtain ⟨a₀, ha₀F, ha₀⟩ := hF₀.ultrafilter_le_nhds_of_tendsto hF₀tend
  refine ⟨i a₀, (hcomm a₀).symm.trans (congrArg j ha₀F), ?_⟩
  rw [← h𝒱, Ultrafilter.coe_map]
  exact (Filter.map_mono ha₀).trans (hi.continuous.tendsto a₀)

private theorem isProperMap_sigma {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] {B : Type*} [TopologicalSpace B]
    (F : ∀ i, A i → B) (hF : ∀ i, IsProperMap (F i)) :
    IsProperMap (fun p : Σ i, A i ↦ F p.1 p.2) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨continuous_sigma fun i ↦ (hF i).continuous, fun 𝒰 b hb ↦ ?_⟩
  have hunion : (⋃ i ∈ (Set.univ : Set ι), Set.range (Sigma.mk i : A i → Σ j, A j)) ∈
      (𝒰 : Filter (Σ j, A j)) := by
    have huniv : (⋃ i ∈ (Set.univ : Set ι), Set.range (Sigma.mk i : A i → Σ j, A j)) =
        Set.univ := by
      ext ⟨i, a⟩
      exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_biUnion (Set.mem_univ i) ⟨a, rfl⟩⟩
    rw [huniv]
    exact Filter.univ_mem
  obtain ⟨i₀, -, hi₀⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hunion
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_map_eq_of_mem_range 𝒰 hi₀
  have hmk : Tendsto (Sigma.mk i₀ : A i₀ → Σ j, A j) 𝒱 𝒰 :=
    le_of_eq (by rw [← Ultrafilter.coe_map, h𝒱])
  have htend : Tendsto (F i₀) 𝒱 (𝓝 b) := hb.comp hmk
  obtain ⟨a₀, ha₀b, ha₀⟩ := (hF i₀).ultrafilter_le_nhds_of_tendsto htend
  refine ⟨⟨i₀, a₀⟩, ha₀b, ?_⟩
  rw [← h𝒱, Ultrafilter.coe_map]
  exact (Filter.map_mono ha₀).trans (continuous_sigmaMk.tendsto a₀)

private theorem isProperMap_fiberProd {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {p₁ : A → C} {p₂ : B → C} (hp₁ : IsProperMap p₁) (hp₂ : IsProperMap p₂) :
    IsProperMap (fun x : {ab : A × B // p₁ ab.1 = p₂ ab.2} ↦ p₁ x.1.1) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hp₁.continuous.comp (continuous_fst.comp continuous_subtype_val), fun 𝒰 c hc ↦ ?_⟩
  have hc₁ : Tendsto p₁ (Ultrafilter.map (fun x : {ab : A × B // p₁ ab.1 = p₂ ab.2} ↦ x.1.1) 𝒰)
      (𝓝 c) := hc
  have hc₂ : Tendsto p₂ (Ultrafilter.map (fun x : {ab : A × B // p₁ ab.1 = p₂ ab.2} ↦ x.1.2) 𝒰)
      (𝓝 c) := by
    have heq : (fun x : {ab : A × B // p₁ ab.1 = p₂ ab.2} ↦ p₂ x.1.2) =
        fun x ↦ p₁ x.1.1 := funext fun x ↦ x.2.symm
    change Tendsto (fun x : {ab : A × B // p₁ ab.1 = p₂ ab.2} ↦ p₂ x.1.2) 𝒰 (𝓝 c)
    rw [heq]
    exact hc
  obtain ⟨a, ha, ha𝒰⟩ := hp₁.ultrafilter_le_nhds_of_tendsto hc₁
  obtain ⟨b, hb, hb𝒰⟩ := hp₂.ultrafilter_le_nhds_of_tendsto hc₂
  refine ⟨⟨(a, b), ha.trans hb.symm⟩, ha, ?_⟩
  rw [nhds_subtype_eq_comap, ← Filter.map_le_iff_le_comap, nhds_prod_eq, Filter.le_prod]
  exact ⟨ha𝒰, hb𝒰⟩

end TopologicalProperHelpers

/-! ### 2. Relative Projective Morphisms over Affine Bases -/

section RelativeProjective

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev botHomIdeal (R : Type u) [CommRing R] (n : ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  ⊥

private noncomputable def quotientBotMapGradedHom {K R : Type u} [CommRing K] [CommRing R]
    [Algebra K R] (n : ℕ) :
    (botHomIdeal K n).quotientGrading →+*ᵍ (botHomIdeal R n).quotientGrading where
  toRingHom := Ideal.quotientMap (botHomIdeal R n).toIdeal
    (MvPolynomial.map (algebraMap K R)) (by simp)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have hmap : MvPolynomial.map (algebraMap K R) p ∈
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d :=
      (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).map (algebraMap K R))
    simpa only [Ideal.quotientMap_mk] using
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal R n).toIdeal hmap

private theorem isBaseChange_quotientBotMapGradedHom {K R : Type u} [CommRing K] [CommRing R]
    [Algebra K R] (n : ℕ) :
    IsBaseChange R
      (AlgHom.mk (quotientBotMapGradedHom (K := K) (R := R) n).toRingHom fun c ↦ by
        change Ideal.quotientMap (botHomIdeal R n).toIdeal (MvPolynomial.map (algebraMap K R))
          (by simp) (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.C c)) =
          Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C (algebraMap K R c))
        rw [Ideal.quotientMap_mk, MvPolynomial.map_C]).toLinearMap := by
  let bK : Module.Basis (Fin (n + 1) →₀ ℕ) K
      (MvPolynomial (Fin (n + 1)) K ⧸ (botHomIdeal K n).toIdeal) :=
    (MvPolynomial.basisMonomials (Fin (n + 1)) K).map
      (AlgEquiv.quotientBot K (MvPolynomial (Fin (n + 1)) K)).symm.toLinearEquiv
  let bR : Module.Basis (Fin (n + 1) →₀ ℕ) R
      (MvPolynomial (Fin (n + 1)) R ⧸ (botHomIdeal R n).toIdeal) :=
    (MvPolynomial.basisMonomials (Fin (n + 1)) R).map
      (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).symm.toLinearEquiv
  refine bK.isBaseChange_of_map_basis bR _ fun s ↦ ?_
  change Ideal.quotientMap (botHomIdeal R n).toIdeal (MvPolynomial.map (algebraMap K R)) (by simp)
    (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.monomial s 1)) =
    Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.monomial s 1)
  rw [Ideal.quotientMap_mk, MvPolynomial.map_monomial, map_one]

/-- Over a proper nontrivially normed field `K` and any `K`-algebra `R`, the analytification of the
relative projective space projection `projectiveSpace R n ↘ Spec R` is a topologically proper map.
-/
theorem isProperMap_analytificationMap_projectiveSpace
    {K R : Type u} [NontriviallyNormedField K] [ProperSpace K] [CommRing R] [Algebra K R]
    (n : ℕ) [Scheme.Over (projectiveSpace R n) (Spec (.of K))]
    [Scheme.Hom.IsOver (projectiveSpace R n ↘ Spec (.of R)) (Spec (.of K))] :
    IsProperMap ((projectiveSpace R n ↘ Spec (.of R)).analytificationMap (K := K)) := by
  have hfK : ∀ c : K,
      quotientBotMapGradedHom (K := K) (R := R) n
        (algebraMap K (MvPolynomial (Fin (n + 1)) K ⧸ (botHomIdeal K n).toIdeal) c) =
      algebraMap K (MvPolynomial (Fin (n + 1)) R ⧸ (botHomIdeal R n).toIdeal) c := fun c ↦ by
    change Ideal.quotientMap (botHomIdeal R n).toIdeal (MvPolynomial.map (algebraMap K R)) (by simp)
      (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.C c)) =
      Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C (algebraMap K R c))
    rw [Ideal.quotientMap_mk, MvPolynomial.map_C]
  have hpb := Proj.isPullback_map_of_isBaseChange
    (𝒜 := (botHomIdeal K n).quotientGrading) (ℬ := (botHomIdeal R n).quotientGrading)
    (quotientBotMapGradedHom (K := K) (R := R) n) hfK
    (isBaseChange_quotientBotMapGradedHom (K := K) (R := R) n)
  let e : projectiveSpace R n ≅
      Limits.pullback (projectiveSpace K n ↘ Spec (.of K)) (Spec (.of R) ↘ Spec (.of K)) :=
    hpb.isoPullback
  have he_snd : e.hom ≫ Limits.pullback.snd _ _ = (projectiveSpace R n ↘ Spec (.of R)) :=
    hpb.isoPullback_hom_snd
  have heOver : Scheme.Hom.IsOver e.hom (Spec (.of K)) :=
    (Scheme.Hom.isOver_iff (Spec (.of K))).mpr <| by
      change e.hom ≫ (Limits.pullback.snd _ _ ≫ (Spec (.of R) ↘ Spec (.of K))) = _
      rw [← Category.assoc, he_snd,
        (Scheme.Hom.isOver_iff (Spec (.of K))).mp ‹Scheme.Hom.IsOver _ (Spec (.of K))›]
  have heInvOver : Scheme.Hom.IsOver e.inv (Spec (.of K)) :=
    (Scheme.Hom.isOver_iff (Spec (.of K))).mpr <| by
      rw [Iso.inv_comp_eq, (Scheme.Hom.isOver_iff (Spec (.of K))).mp heOver]
  let Ψ : (projectiveSpace R n).Analytification K ≃ₜ
      (projectiveSpace K n).Analytification K × (Spec (.of R)).Analytification K :=
    (Scheme.Iso.analytificationHomeomorph (K := K) e).trans
      (Scheme.Analytification.prodOverHomeomorph (K := K))
  have hfactor : (projectiveSpace R n ↘ Spec (.of R)).analytificationMap (K := K) =
      Prod.snd ∘ Ψ := by
    ext p
    simp only [Function.comp_apply, Ψ, Homeomorph.trans_apply,
      Scheme.Analytification.prodOverHomeomorph_apply_snd]
    change ((projectiveSpace R n ↘ Spec (.of R)).analytificationMap p).hom =
      (e.hom.analytificationMap p).hom ≫ Limits.pullback.snd _ _
    simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, he_snd]
  rw [hfactor]
  exact isProperMap_snd_of_compactSpace.comp Ψ.isProperMap

/-- Over a proper nontrivially normed field `K` and any `K`-algebra `R`, the analytification of the
projection `Proj I.quotientGrading ↘ Spec R` is a topologically proper map for every homogeneous
ideal `I` of `MvPolynomial (Fin (n + 1)) R`. -/
theorem isProperMap_analytificationMap_projQuotientGrading
    {K R : Type u} [NontriviallyNormedField K] [ProperSpace K] [CommRing R] [Algebra K R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    [Scheme.Over (Proj I.quotientGrading) (Spec (.of K))]
    [Scheme.Hom.IsOver (Proj I.quotientGrading ↘ Spec (.of R)) (Spec (.of K))] :
    IsProperMap ((Proj I.quotientGrading ↘ Spec (.of R)).analytificationMap (K := K)) := by
  let _ : Scheme.Over (projectiveSpace R n) (Spec (.of K)) :=
    ⟨(projectiveSpace R n ↘ Spec (.of R)) ≫ (Spec (.of R) ↘ Spec (.of K))⟩
  have : Scheme.Hom.IsOver (projectiveSpace R n ↘ Spec (.of R)) (Spec (.of K)) := ⟨rfl⟩
  have hιR : projQuotientGradingι I ≫ (projectiveSpace R n ↘ Spec (.of R)) =
      (Proj I.quotientGrading ↘ Spec (.of R)) :=
    (Scheme.Hom.isOver_iff (Spec (.of R))).mp inferInstance
  have hιOver : Scheme.Hom.IsOver (projQuotientGradingι I) (Spec (.of K)) := ⟨by
    change projQuotientGradingι I ≫ ((projectiveSpace R n ↘ Spec (.of R)) ≫
      (Spec (.of R) ↘ Spec (.of K))) = _
    rw [← Category.assoc, hιR,
      (Scheme.Hom.isOver_iff (Spec (.of K))).mp ‹Scheme.Hom.IsOver _ (Spec (.of K))›]⟩
  have hcomp :
      (Proj I.quotientGrading ↘ Spec (.of R)).analytificationMap (K := K) =
        (projectiveSpace R n ↘ Spec (.of R)).analytificationMap (K := K) ∘
          (projQuotientGradingι I).analytificationMap (K := K) := by
    ext p
    simp only [Function.comp_apply, Scheme.Hom.analytificationMap_hom, Category.assoc, hιR]
  rw [hcomp]
  exact (isProperMap_analytificationMap_projectiveSpace (K := K) (R := R) n).comp
    (projQuotientGradingι I).isClosedEmbedding_analytificationMap.isProperMap

end RelativeProjective

/-! ### 3. Surjectivity on `K`-Points over Algebraically Closed Fields -/

section SurjectivityOnPoints

/-- Over an algebraically closed field `K`, every surjective `K`-morphism between schemes locally
of finite type over `Spec K` induces a surjective map on `K`-point analytifications. -/
theorem surjective_analytificationMap_of_surjective
    {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (g : X ⟶ Y) [Scheme.Hom.IsOver g (Spec (.of K))] (hg : Function.Surjective g) :
    Function.Surjective (g.analytificationMap (K := K)) := by
  have : JacobsonSpace (Spec (.of K)) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp inferInstance
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of K))
  have : LocallyOfFiniteType g := by
    have hcomp : LocallyOfFiniteType (g ≫ (Y ↘ Spec (.of K))) := by
      rw [(Scheme.Hom.isOver_iff (Spec (.of K))).mp inferInstance]
      infer_instance
    exact locallyOfFiniteType_of_comp g (Y ↘ Spec (.of K))
  intro p
  have hpMem : p.toScheme ∈ Set.range g ∩ closedPoints Y :=
    ⟨hg p.toScheme, p.toScheme_mem_closedPoints⟩
  rw [← g.image_closedPoints_eq_range_inter_closedPoints] at hpMem
  obtain ⟨x, hx, hgx⟩ := hpMem
  let q : X.Analytification K :=
    (Scheme.Analytification.toClosedPointsEquiv (K := K) (X := X)).symm ⟨x, hx⟩
  refine ⟨q, Scheme.Analytification.toScheme_injective (K := K) ?_⟩
  rw [Scheme.Analytification.toScheme_analytificationMap,
    Scheme.Analytification.toScheme_toClosedPointsEquiv_symm, hgx]

end SurjectivityOnPoints

/-! ### 4. Affine Projective Closures and Iterated Fiber Products -/

section AffineCompactificationAndProducts

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exists_projective_compactification_of_isAffine
    {K : Type u} [NontriviallyNormedField K] [ProperSpace K]
    {V Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
    [IsAffine V] [IsAffine Y]
    (h : V ⟶ Y) [LocallyOfFiniteType h] :
    ∃ (P : Scheme.{u}) (j : V ⟶ P) (q : P ⟶ Y)
      (_ : IsOpenImmersion j) (_ : IsProper q) (_ : Scheme.Over P (Spec (.of K)))
      (_ : Scheme.Hom.IsOver q (Spec (.of K))),
      j ≫ q = h ∧ IsProperMap (q.analytificationMap (K := K)) := by
  let R := Γ(Y, ⊤)
  let _ : Algebra K R := Scheme.Analytification.globalSectionsAlgebra (K := K) (X := Y)
  have hf : h.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  let _ : Algebra R Γ(V, ⊤) := h.appTop.hom.toAlgebra
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hf
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let C := TauCeti.DenseCompactification.projectiveClosure (RingHom.ker π)
  let P : Scheme.{u} := C.obj.Xbar
  let j : V ⟶ P := V.isoSpec.hom ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j
  let q : P ⟶ Y := C.obj.p ≫ Y.isoSpec.inv
  have hjq : j ≫ q = h := by
    have hC : C.obj.j ≫ C.obj.p =
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸
          RingHom.ker π))) := C.obj.obj.ι_π
    dsimp only [j, q]
    rw [Category.assoc, Category.assoc, reassoc_of% hC, ← Spec.map_comp_assoc]
    have he : CommRingCat.ofHom (algebraMap R _) ≫ e.toRingEquiv.toCommRingCatIso.hom =
        h.appTop := by
      ext1
      exact e.toAlgHom.comp_algebraMap
    rw [he, Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have hYiso : Y.isoSpec.inv ≫ (Y ↘ Spec (.of K)) = Spec R ↘ Spec (.of K) := by
    rw [Iso.inv_comp_eq, specOverSpec_over]
    have h1 : Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
        (Y ↘ Spec (.of K)) := by
      rw [Scheme.Analytification.algebraMap_globalSectionsAlgebra]
      have hspec : CommRingCat.ofHom
          (((Scheme.ΓSpecIso (.of K)).inv ≫ (Y ↘ Spec (.of K)).appTop).hom) =
          (Scheme.ΓSpecIso (.of K)).inv ≫ (Y ↘ Spec (.of K)).appTop := rfl
      rw [hspec, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality]
      have hK : (Spec (.of K)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv =
          𝟙 (Spec (.of K)) := by
        rw [Scheme.isoSpec_Spec_hom]
        exact (Spec.map_comp _ _).symm.trans (by rw [Iso.inv_hom_id, Spec.map_id])
      rw [Category.assoc, hK, Category.comp_id]
    exact h1.symm
  let instPOver : Scheme.Over C.obj.Xbar (Spec (.of K)) := ⟨q ≫ (Y ↘ Spec (.of K))⟩
  have : Scheme.Hom.IsOver q (Spec (.of K)) := ⟨rfl⟩
  have : Scheme.Hom.IsOver Y.isoSpec.symm.hom (Spec (.of K)) := ⟨hYiso⟩
  have : Scheme.Hom.IsOver Y.isoSpec.symm.inv (Spec (.of K)) := ⟨by
    change Y.isoSpec.hom ≫ (Spec R ↘ Spec (.of K)) = Y ↘ Spec (.of K)
    rw [← hYiso, Iso.hom_inv_id_assoc]⟩
  have hPover : Scheme.Hom.IsOver C.obj.p (Spec (.of K)) := ⟨by
    change C.obj.p ≫ (Spec R ↘ Spec (.of K)) = q ≫ (Y ↘ Spec (.of K))
    rw [← hYiso, Category.assoc]⟩
  have hPprop : IsProperMap (C.obj.p.analytificationMap (K := K)) :=
    @isProperMap_analytificationMap_projQuotientGrading K R _ _ _ _ _
      ((RingHom.ker π).homogenization 0) instPOver hPover
  have hqcomp : q.analytificationMap (K := K) =
      Y.isoSpec.symm.hom.analytificationMap (K := K) ∘ C.obj.p.analytificationMap (K := K) := by
    ext p
    simp only [Function.comp_apply, Scheme.Hom.analytificationMap_hom, q, Iso.symm_hom,
      Category.assoc]
  have hYisoProp : IsProperMap (Y.isoSpec.symm.hom.analytificationMap (K := K)) :=
    (Scheme.Iso.analytificationHomeomorph (K := K) Y.isoSpec.symm).isProperMap
  refine ⟨P, j, q, inferInstance, inferInstance, inferInstance, inferInstance, hjq, ?_⟩
  rw [hqcomp]
  exact hYisoProp.comp hPprop

private structure ProperOverFamily {K : Type u} [NontriviallyNormedField K] [ProperSpace K]
    (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of K))] (m : ℕ)
    (P' : Fin m → Scheme.{u}) (q' : ∀ i, P' i ⟶ Y) where
  P : Scheme.{u}
  q : P ⟶ Y
  isProper_q : IsProper q
  over_P : Scheme.Over P (Spec (.of K))
  isOver_q : @Scheme.Hom.IsOver P Y q (Spec (.of K)) over_P _
  isProperMap_q : @IsProperMap (P.Analytification K) (Y.Analytification K) _ _
    (@Scheme.Hom.analytificationMap K _ P Y over_P _ q isOver_q)
  proj : ∀ i : Fin m, P ⟶ P' i
  proj_comp : ∀ i : Fin m, proj i ≫ q' i = q
  lift : ∀ {U : Scheme.{u}} (fU : U ⟶ Y) (g : ∀ i, U ⟶ P' i),
    (∀ i, g i ≫ q' i = fU) →
    { gP : U ⟶ P // gP ≫ q = fU ∧ ∀ i, gP ≫ proj i = g i }

private noncomputable def buildProperOverFamily
    {K : Type u} [NontriviallyNormedField K] [ProperSpace K]
    (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of K))] :
    ∀ (m : ℕ) (P' : Fin m → Scheme.{u}) (q' : ∀ i, P' i ⟶ Y)
      (_ : ∀ i, IsProper (q' i))
      (hOver : ∀ i, Scheme.Over (P' i) (Spec (.of K)))
      (hIsOver : ∀ i, @Scheme.Hom.IsOver (P' i) Y (q' i) (Spec (.of K)) (hOver i) _)
      (_ : ∀ i, @IsProperMap ((P' i).Analytification K) (Y.Analytification K) _ _
        (@Scheme.Hom.analytificationMap K _ (P' i) Y (hOver i) _ (q' i) (hIsOver i))),
      ProperOverFamily (K := K) Y m P' q'
  | 0, _, _, _, _, _, _ =>
    { P := Y
      q := 𝟙 Y
      isProper_q := inferInstance
      over_P := inferInstance
      isOver_q := inferInstance
      isProperMap_q := by
        have hid : (𝟙 Y : Y ⟶ Y).analytificationMap (K := K) = id := by
          ext p
          simp
        rw [hid]
        exact isProperMap_id
      proj := fun i ↦ Fin.elim0 i
      proj_comp := fun i ↦ Fin.elim0 i
      lift := fun fU _ _ ↦ ⟨fU, Category.comp_id _, fun i ↦ Fin.elim0 i⟩ }
  | m + 1, P', q', hProp, hOver, hIsOver, hPropMap => by
    let prev := buildProperOverFamily Y m (fun i ↦ P' i.castSucc) (fun i ↦ q' i.castSucc)
      (fun i ↦ hProp i.castSucc) (fun i ↦ hOver i.castSucc)
      (fun i ↦ hIsOver i.castSucc) (fun i ↦ hPropMap i.castSucc)
    have : IsProper prev.q := prev.isProper_q
    have : IsProper (q' (Fin.last m)) := hProp (Fin.last m)
    let _ : Scheme.Over prev.P (Spec (.of K)) := prev.over_P
    have : Scheme.Hom.IsOver prev.q (Spec (.of K)) := prev.isOver_q
    let _ : Scheme.Over (P' (Fin.last m)) (Spec (.of K)) := hOver (Fin.last m)
    have : Scheme.Hom.IsOver (q' (Fin.last m)) (Spec (.of K)) := hIsOver (Fin.last m)
    let P := Limits.pullback prev.q (q' (Fin.last m))
    let q : P ⟶ Y := Limits.pullback.snd prev.q (q' (Fin.last m)) ≫ q' (Fin.last m)
    let _ : Scheme.Over P (Spec (.of K)) := Scheme.instOverPullback prev.q (q' (Fin.last m))
    have : Scheme.Hom.IsOver q (Spec (.of K)) := ⟨by
      change (Limits.pullback.snd _ _ ≫ q' (Fin.last m)) ≫ (Y ↘ Spec (.of K)) =
        Limits.pullback.snd _ _ ≫ (P' (Fin.last m) ↘ Spec (.of K))
      rw [Category.assoc, (Scheme.Hom.isOver_iff (Spec (.of K))).mp (hIsOver (Fin.last m))]⟩
    let Ψ := Scheme.Analytification.pullbackHomeomorph (K := K) prev.q (q' (Fin.last m))
    have hqMap : q.analytificationMap (K := K) =
        (fun x : {ab : prev.P.Analytification K × (P' (Fin.last m)).Analytification K //
            prev.q.analytificationMap ab.1 = (q' (Fin.last m)).analytificationMap ab.2} ↦
          prev.q.analytificationMap x.1.1) ∘ Ψ := by
      ext p
      dsimp only [Function.comp_apply, Ψ]
      rw [Scheme.Analytification.pullbackHomeomorph_apply_fst]
      simp only [Scheme.Hom.analytificationMap_hom, q, Category.assoc, Limits.pullback.condition]
    have hqPropMap : IsProperMap (q.analytificationMap (K := K)) := by
      rw [hqMap]
      exact (isProperMap_fiberProd prev.isProperMap_q (hPropMap (Fin.last m))).comp Ψ.isProperMap
    refine
      { P := P
        q := q
        isProper_q := inferInstance
        over_P := inferInstance
        isOver_q := inferInstance
        isProperMap_q := hqPropMap
        proj := fun i ↦
          Fin.lastCases (Limits.pullback.snd prev.q (q' (Fin.last m)))
            (fun j ↦ Limits.pullback.fst prev.q (q' (Fin.last m)) ≫ prev.proj j) i
        proj_comp := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.lastCases_last, q]
          · simp only [Fin.lastCases_castSucc, Category.assoc, prev.proj_comp,
              Limits.pullback.condition, q]
        lift := fun fU g hg ↦ by
          obtain ⟨gPrev, hgPrev, hgPrevProj⟩ :=
            prev.lift fU (fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc)
          let gP : _ ⟶ P := Limits.pullback.lift gPrev (g (Fin.last m))
            (hgPrev.trans (hg (Fin.last m)).symm)
          refine ⟨gP, ?_, fun i ↦ ?_⟩
          · dsimp only [gP, q]
            rw [← Category.assoc, Limits.pullback.lift_snd, hg (Fin.last m)]
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.lastCases_last, gP, Limits.pullback.lift_snd]
            · simp only [Fin.lastCases_castSucc, gP, Limits.pullback.lift_fst_assoc, hgPrevProj] }

end AffineCompactificationAndProducts

/-! ### 5. Main Theorem: Properness of Analytification via Chow's Lemma -/

section MainTheorem

private theorem isNoetherian_of_isAffine_locallyOfFiniteType
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))]
    [IsAffine Y] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (f : X ⟶ Y) [IsProper f] :
    IsNoetherian X := by
  have : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := inferInstance
  have hcompX : IsCompact (Set.univ : Set X) := by
    have hpre : f ⁻¹' (Set.univ : Set Y) = Set.univ := Set.preimage_univ
    rw [← hpre]
    exact QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ
  have : CompactSpace X := isCompact_univ_iff.mp hcompX
  exact ⟨⟩

private theorem isProperMap_analytificationMap_of_isProper_irreducible_affine
    {K : Type u} [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsAffine Y] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] [IrreducibleSpace X]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))] [IsProper f] :
    IsProperMap (f.analytificationMap (K := K)) := by
  have hfOver : f ≫ (Y ↘ Spec (.of K)) = (X ↘ Spec (.of K)) :=
    (Scheme.Hom.isOver_iff (Spec (.of K))).mp inferInstance
  have : IsNoetherian X := isNoetherian_of_isAffine_locallyOfFiniteType (K := K) f
  -- Cover `X` by finitely many nonempty affine opens.
  have hcoverAll : (Set.univ : Set X) ⊆
      ⋃ U : {U : X.affineOpens // (U.1 : Set X).Nonempty}, (U.1.1 : Set X) := fun x _ ↦ by
    have hx : x ∈ (⊤ : X.Opens) := trivial
    rw [← iSup_affineOpens_eq_top X, Opens.mem_iSup] at hx
    obtain ⟨U, hxU⟩ := hx
    exact Set.mem_iUnion.mpr ⟨⟨U, ⟨x, hxU⟩⟩, hxU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun U : {U : X.affineOpens // (U.1 : Set X).Nonempty} ↦ (U.1.1 : Set X))
    (fun U ↦ U.1.1.isOpen) hcoverAll
  let m := s.card
  let eFin : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let V : Fin m → X.Opens := fun i ↦ (eFin i).1.1.1
  have hVaff : ∀ i, IsAffine (V i).toScheme := fun i ↦ (eFin i).1.1.2
  have hVne : ∀ i, (V i : Set X).Nonempty := fun i ↦ (eFin i).1.2
  have hVtop : iSup V = ⊤ := by
    apply Opens.ext
    rw [Opens.coe_top, Opens.coe_iSup]
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨U, hUs, hxU⟩ := hx
    exact ⟨eFin.symm ⟨U, hUs⟩, by simpa only [V, Equiv.apply_symm_apply] using hxU⟩
  -- Intersection `U = ⋂ i, V i` is nonempty, dense, and has quasi-compact inclusion.
  let U : X.Opens := ⨅ i : Fin m, V i
  have hUne : (U : Set X).Nonempty := by
    have hfin : ∀ (t : Finset (Fin m)), (⋂ i ∈ t, (V i : Set X)).Nonempty := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t _ ih =>
        rw [Finset.set_biInter_insert]
        exact (PreirreducibleSpace.isPreirreducible_univ (X := X) _ _ (V a).isOpen
          (isOpen_biInter_finset fun i _ ↦ (V i).isOpen)
          (by simpa using hVne a) (by simpa using ih)).imp fun x hx ↦ hx.2
    have hUeq : (U : Set X) = ⋂ i ∈ (Finset.univ : Finset (Fin m)), (V i : Set X) := by
      dsimp only [U]
      rw [Opens.coe_iInf]
      ext x
      simp
    rw [hUeq]
    exact hfin Finset.univ
  have hUdense : Dense (U : Set X) := U.isOpen.dense hUne
  have : QuasiCompact U.ι := inferInstance
  -- Compactify each affine open `V i ⟶ Y` projectively over `Y`.
  have hcomp_i : ∀ i : Fin m,
      ∃ (P : Scheme.{u}) (j : (V i).toScheme ⟶ P) (q : P ⟶ Y)
        (_ : IsOpenImmersion j) (_ : IsProper q) (_ : Scheme.Over P (Spec (.of K)))
        (_ : Scheme.Hom.IsOver q (Spec (.of K))),
        j ≫ q = (V i).ι ≫ f ∧ IsProperMap (q.analytificationMap (K := K)) := fun i ↦ by
    have : IsAffine (V i).toScheme := hVaff i
    exact exists_projective_compactification_of_isAffine (K := K) ((V i).ι ≫ f)
  choose P' j q' hjOpen hqProp hPOver hqOver hjq hqPropMap using hcomp_i
  -- Take the finite fiber product `P = ∏_Y P' i` over `Y`.
  let fam := buildProperOverFamily (K := K) Y m P' q' hqProp hPOver hqOver hqPropMap
  have : IsProper fam.q := fam.isProper_q
  let _ : Scheme.Over fam.P (Spec (.of K)) := fam.over_P
  have : Scheme.Hom.IsOver fam.q (Spec (.of K)) := fam.isOver_q
  -- Lift `U ⟶ P' i` to `g : U ⟶ P` over `Y`.
  have hUV : ∀ i, U ≤ V i := fun i ↦ iInf_le V i
  obtain ⟨g, hgq, hgproj⟩ := fam.lift (U.ι ≫ f) (fun i ↦ X.homOfLE (hUV i) ≫ j i) (fun i ↦ by
    rw [Category.assoc, hjq i, Scheme.homOfLE_ι_assoc])
  -- Form the graph closure `X*` of `g : U ⟶ P` inside `X ×_Y P`.
  let Xstar := TauCeti.AlgebraicGeometry.graphClosure f fam.q U g hgq
  let π : Xstar ⟶ X := TauCeti.AlgebraicGeometry.graphClosureFst f fam.q U g hgq
  let ι : Xstar ⟶ fam.P := TauCeti.AlgebraicGeometry.graphClosureSnd f fam.q U g hgq
  have hcomm : π ≫ f = ι ≫ fam.q := TauCeti.AlgebraicGeometry.graphClosureFst_comp f fam.q U g hgq
  have : IsProper π := inferInstance
  have : IsProper ι := inferInstance
  have : ∀ i, IsSeparated (q' i) := fun i ↦ by
    have := hqProp i
    infer_instance
  have : IsImmersion ι :=
    TauCeti.AlgebraicGeometry.isImmersion_graphClosureSnd hVtop hUV fam.proj_comp hjq hgproj
  have : IsClosedImmersion ι :=
    IsClosedImmersion.of_isPreimmersion ι ι.isClosedMap.isClosed_range
  -- Equip `X*` with its `Spec K`-structure via `π`.
  let _ : Scheme.Over Xstar (Spec (.of K)) := ⟨π ≫ (X ↘ Spec (.of K))⟩
  have : Scheme.Hom.IsOver π (Spec (.of K)) := ⟨rfl⟩
  have hfamOver : fam.q ≫ (Y ↘ Spec (.of K)) = (fam.P ↘ Spec (.of K)) :=
    (Scheme.Hom.isOver_iff (Spec (.of K))).mp fam.isOver_q
  have : Scheme.Hom.IsOver ι (Spec (.of K)) := ⟨by
    change ι ≫ (fam.P ↘ Spec (.of K)) = π ≫ (X ↘ Spec (.of K))
    rw [← hfamOver, ← Category.assoc, ← hcomm, Category.assoc, hfOver]⟩
  have : LocallyOfFiniteType (Xstar ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (π ≫ (X ↘ Spec (.of K)))
    infer_instance
  -- `π` is surjective because it is closed and contains the dense open `U`.
  have hπSurj : Function.Surjective π := by
    have hUsub : (U : Set X) ⊆ Set.range π := by
      rintro x hx
      obtain ⟨y, rfl⟩ : x ∈ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
      exact ⟨TauCeti.AlgebraicGeometry.toGraphClosure f fam.q U g hgq y, by
        rw [← Scheme.Hom.comp_apply, TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureFst]⟩
    have hrangeUniv : Set.range π = Set.univ := by
      rw [← π.isClosedMap.isClosed_range.closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hUsub) hUdense.closure_eq
    intro x
    exact Set.mem_range.mp (hrangeUniv.symm ▸ Set.mem_univ x)
  have hπAnSurj : Function.Surjective (π.analytificationMap (K := K)) :=
    surjective_analytificationMap_of_surjective π hπSurj
  -- Compare `f^{an} ∘ π^{an} = fam.q^{an} ∘ ι^{an}`, which is proper!
  have hcompAn : f.analytificationMap (K := K) ∘ π.analytificationMap (K := K) =
      fam.q.analytificationMap (K := K) ∘ ι.analytificationMap (K := K) := by
    ext p
    simp only [Function.comp_apply, Scheme.Hom.analytificationMap_hom, Category.assoc, hcomm]
  have hcompProp : IsProperMap
      (f.analytificationMap (K := K) ∘ π.analytificationMap (K := K)) := by
    rw [hcompAn]
    exact fam.isProperMap_q.comp ι.isClosedEmbedding_analytificationMap.isProperMap
  exact isProperMap_of_comp_of_surj π.continuous_analytificationMap
    f.continuous_analytificationMap hcompProp hπAnSurj

private theorem isProperMap_analytificationMap_of_isProper_affine
    {K : Type u} [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsAffine Y] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))] [IsProper f] :
    IsProperMap (f.analytificationMap (K := K)) := by
  have hfOver : f ≫ (Y ↘ Spec (.of K)) = (X ↘ Spec (.of K)) :=
    (Scheme.Hom.isOver_iff (Spec (.of K))).mp inferInstance
  have : IsNoetherian X := isNoetherian_of_isAffine_locallyOfFiniteType (K := K) f
  have : Finite (irreducibleComponents X) :=
    Set.finite_coe_iff.mpr finite_irreducibleComponents_of_isNoetherian
  let Zs : irreducibleComponents X → Scheme.{u} := fun Z ↦ X.irreducibleComponent Z.1 Z.2
  let ιZ : ∀ Z : irreducibleComponents X, Zs Z ⟶ X := fun Z ↦ X.irreducibleComponentι Z.1 Z.2
  let _ : ∀ Z : irreducibleComponents X, Scheme.Over (Zs Z) (Spec (.of K)) :=
    fun Z ↦ ⟨ιZ Z ≫ (X ↘ Spec (.of K))⟩
  have : ∀ Z : irreducibleComponents X, Scheme.Hom.IsOver (ιZ Z) (Spec (.of K)) :=
    fun _ ↦ ⟨rfl⟩
  have : ∀ Z : irreducibleComponents X, Scheme.Hom.IsOver (ιZ Z ≫ f) (Spec (.of K)) :=
    fun Z ↦ ⟨by
      change (ιZ Z ≫ f) ≫ (Y ↘ Spec (.of K)) = ιZ Z ≫ (X ↘ Spec (.of K))
      rw [Category.assoc, hfOver]⟩
  have : ∀ Z : irreducibleComponents X, IsClosedImmersion (ιZ Z) := fun Z ↦
    inferInstanceAs (IsClosedImmersion (X.irreducibleComponentι Z.1 Z.2))
  have : ∀ Z : irreducibleComponents X, LocallyOfFiniteType (Zs Z ↘ Spec (.of K)) := fun Z ↦ by
    change LocallyOfFiniteType (ιZ Z ≫ (X ↘ Spec (.of K)))
    infer_instance
  have : ∀ Z : irreducibleComponents X, IrreducibleSpace (Zs Z) := fun Z ↦
    inferInstanceAs (IrreducibleSpace (X.irreducibleComponent Z.1 Z.2))
  let Φ : (Σ Z : irreducibleComponents X, (Zs Z).Analytification K) → X.Analytification K :=
    fun p ↦ (ιZ p.1).analytificationMap (K := K) p.2
  have hΦcont : Continuous Φ :=
    continuous_sigma fun Z ↦ (ιZ Z).continuous_analytificationMap
  have hΦsurj : Function.Surjective Φ := fun p ↦ by
    let Z : irreducibleComponents X :=
      ⟨irreducibleComponent p.toScheme, irreducibleComponent_mem_irreducibleComponents p.toScheme⟩
    have hpZ : p.toScheme ∈ Set.range (ιZ Z) := by
      have hrange : Set.range (ιZ Z) = Z.1 := by
        change Set.range (X.irreducibleComponentIdeal Z.1 Z.2).subschemeι = Z.1
        rw [(X.irreducibleComponentIdeal Z.1 Z.2).range_subschemeι]
        rfl
      rw [hrange]
      exact mem_irreducibleComponent
    have hpRange : p ∈ Set.range ((ιZ Z).analytificationMap (K := K)) := by
      rw [(ιZ Z).range_analytificationMap_of_isClosedImmersion]
      exact hpZ
    obtain ⟨q, hq⟩ := hpRange
    exact ⟨⟨Z, q⟩, hq⟩
  have hcompProp : IsProperMap (f.analytificationMap (K := K) ∘ Φ) := by
    have heq : f.analytificationMap (K := K) ∘ Φ =
        fun p : Σ Z : irreducibleComponents X, (Zs Z).Analytification K ↦
          (ιZ p.1 ≫ f).analytificationMap (K := K) p.2 := by
      ext ⟨Z, q⟩
      simp only [Function.comp_apply, Φ, Scheme.Hom.analytificationMap_hom, Category.assoc]
    rw [heq]
    exact isProperMap_sigma
      (fun Z ↦ (ιZ Z ≫ f).analytificationMap (K := K))
      (fun Z ↦ isProperMap_analytificationMap_of_isProper_irreducible_affine (K := K) (ιZ Z ≫ f))
  exact isProperMap_of_comp_of_surj hΦcont f.continuous_analytificationMap hcompProp hΦsurj

/-- **Properness of Analytification (SGA 1, Exposé XII, Proposition 3.2)**: over any algebraically
closed proper nontrivially normed field `K` (in particular `K = ℂ`), every proper morphism
`f : X ⟶ Y` between schemes locally of finite type over `Spec K` induces a topologically proper
continuous map `f.analytificationMap : X.Analytification K → Y.Analytification K`. -/
theorem isProperMap_analytificationMap_of_isProper
    {K : Type u} [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))] [IsProper f] :
    IsProperMap (f.analytificationMap (K := K)) := by
  have hfOver : f ≫ (Y ↘ Spec (.of K)) = (X ↘ Spec (.of K)) :=
    (Scheme.Hom.isOver_iff (Spec (.of K))).mp inferInstance
  refine isProperMap_of_openCover f.continuous_analytificationMap fun y ↦ ?_
  have hy : y.toScheme ∈ (⊤ : Y.Opens) := trivial
  rw [← iSup_affineOpens_eq_top Y, Opens.mem_iSup] at hy
  obtain ⟨V, hyV⟩ := hy
  have : IsAffine V.1.toScheme := V.2
  let _ : Scheme.Over V.1.toScheme (Spec (.of K)) := ⟨V.1.ι ≫ (Y ↘ Spec (.of K))⟩
  let _ : Scheme.Over (f ⁻¹ᵁ V.1).toScheme (Spec (.of K)) :=
    ⟨(f ⁻¹ᵁ V.1).ι ≫ (X ↘ Spec (.of K))⟩
  have : Scheme.Hom.IsOver V.1.ι (Spec (.of K)) := ⟨rfl⟩
  have : Scheme.Hom.IsOver (f ⁻¹ᵁ V.1).ι (Spec (.of K)) := ⟨rfl⟩
  have : Scheme.Hom.IsOver (f ∣_ V.1) (Spec (.of K)) := ⟨by
    change (f ∣_ V.1) ≫ (V.1.ι ≫ (Y ↘ Spec (.of K))) = (f ⁻¹ᵁ V.1).ι ≫ (X ↘ Spec (.of K))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hfOver]⟩
  have : LocallyOfFiniteType (V.1.toScheme ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (V.1.ι ≫ (Y ↘ Spec (.of K)))
    infer_instance
  have : LocallyOfFiniteType ((f ⁻¹ᵁ V.1).toScheme ↘ Spec (.of K)) := by
    change LocallyOfFiniteType ((f ⁻¹ᵁ V.1).ι ≫ (X ↘ Spec (.of K)))
    infer_instance
  refine ⟨(f ⁻¹ᵁ V.1).toScheme.Analytification K, V.1.toScheme.Analytification K,
    inferInstance, inferInstance,
    (f ⁻¹ᵁ V.1).ι.analytificationMap (K := K), V.1.ι.analytificationMap (K := K),
    (f ∣_ V.1).analytificationMap (K := K),
    (f ⁻¹ᵁ V.1).ι.isOpenEmbedding_analytificationMap,
    V.1.ι.isOpenEmbedding_analytificationMap, ?_, ?_, ?_, ?_⟩
  · rw [V.1.ι.range_analytificationMap_of_isOpenImmersion]
    simpa only [Set.mem_ofPred_eq, Scheme.Opens.opensRange_ι] using hyV
  · ext p
    rw [Set.mem_preimage, (f ⁻¹ᵁ V.1).ι.range_analytificationMap_of_isOpenImmersion,
      V.1.ι.range_analytificationMap_of_isOpenImmersion]
    simp only [Set.mem_ofPred_eq, Scheme.Opens.opensRange_ι,
      Scheme.Analytification.toScheme_analytificationMap, Scheme.Hom.mem_preimage]
  · intro p₀
    ext1
    simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, morphismRestrict_ι]
  · exact isProperMap_analytificationMap_of_isProper_affine (K := K) (f ∣_ V.1)

/-- Over an algebraically closed proper nontrivially normed field `K`, the analytification
`X.Analytification K` of every proper `K`-scheme `X` is compact and Hausdorff. -/
theorem compactSpace_analytification_of_isProper
    {K : Type u} [NontriviallyNormedField K] [ProperSpace K] [IsAlgClosed K]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] :
    CompactSpace (X.Analytification K) ∧ T2Space (X.Analytification K) := by
  have : LocallyOfFiniteType (Spec (.of K) ↘ Spec (.of K)) := by
    rw [specOverSpec_over]
    infer_instance
  have hprop := isProperMap_analytificationMap_of_isProper (K := K) (X ↘ Spec (.of K))
  have hcpt : IsCompact (Set.univ : Set (X.Analytification K)) := by
    have hpre : (X ↘ Spec (.of K)).analytificationMap (K := K) ⁻¹'
        (Set.univ : Set ((Spec (.of K)).Analytification K)) = Set.univ := Set.preimage_univ
    rw [← hpre]
    exact hprop.isCompact_preimage isCompact_univ
  exact ⟨isCompact_univ_iff.mp hcpt, inferInstance⟩

end MainTheorem

end PaperLib.AlgebraicGeometry
