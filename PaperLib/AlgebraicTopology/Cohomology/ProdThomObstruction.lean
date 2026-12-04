module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
import Mathlib.Algebra.Field.ULift
import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Isomorphism
import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Line
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Homotopy.StarConvexComplement

/-!
# Product Thom Cohomological Homotopy Obstructions

This module develops cohomological homotopy obstructions for retractions of product pairs
`(B × Δ, B × (Δ \ Δ_in))` into topological pairs `(M, V₁)` and covers `V₁ ∪ U'` where the
inclusion `U' ↪ M` is nullhomotopic, under standard Lean axioms.

## Main results

* `PaperLib.AlgebraicTopology.singularCohomologyMap_union_right_singularRelativeCup`: compatibility
  of the relative cup product `Hᵖ(X, U) × H^q(X, V) ⟶ Hⁿ(X, U ∪ V)` with restriction along
  `(X, V) ⟶ (X, U ∪ V)`, yielding the absolute-relative cup product `Hᵖ(X) × H^q(X, V) ⟶ Hⁿ(X, V)`.
* `PaperLib.AlgebraicTopology.bijective_pullbackCup_prodThomPair_of_pos`: existence of a nonzero
  local cohomology class `ω ∈ Hʳ(F, F \ {0}; K)` for every finite-dimensional real normed space `F`
  of positive dimension `r ≥ 1` whose pullback along the fibre projection gives a Thom isomorphism
  `Hᵖ(B; M) ≃ Hᵖ⁺ʳ(B × F, B × (F \ {0}); M)` in every degree and for every coefficient module `M`.
* `PaperLib.AlgebraicTopology.prodConvexBodyInclusion` and
  `PaperLib.AlgebraicTopology.isIso_singularCohomologyMap_prodConvexBody_inclusion`: for a bounded
  closed star-convex neighbourhood `Δ_in ⊆ interior Δ` of `0` in `F`, the pair inclusion
  `(B × Δ, B × (Δ \ Δ_in)) ⟶ (B × F, B × (F \ {0}))` induces isomorphisms on relative singular
  cohomology in every degree.
* `PaperLib.AlgebraicTopology.exists_ne_zero_singularCohomology_unitSphere`: existence of a nonzero
  top cohomology class on the unit sphere of any finite-dimensional real normed space of dimension
  at least `2`.
* `PaperLib.AlgebraicTopology.not_exists_homotopy_into_open_of_convexBody_retract`: no deformation
  of `M` preserving `V₁` can carry a retracted pair `(Δ, Δ \ Δ_in)` completely into `V₁`.
* `not_exists_homotopy_into_open_union_nullhomotopic_of_sphereProd_retract`:
  no deformation of `M` preserving an open set `V₁` can carry a retracted product pair
  `(B × Δ, B × (Δ \ Δ_in))` into `V₁ ∪ U'`, where `U'` is open with nullhomotopic inclusion and
  `B` carries a nonzero cohomology class in positive degree.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002).
* A. Marino and C. Saccon, *Some variational theorems of mixed type and elliptic problems with
  jumping nonlinearities*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 25 (1997), no. 3–4, 631–665.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module

universe w v u

namespace PaperLib.AlgebraicTopology

/-! ### Restriction of the relative cup product to one factor -/

section RelativeCupRight

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C}

/-- Inclusion of the singular pair of `(X, V)` into `X` relative to simplices small for `{U, V}`. -/
private def toSmallSingularSubcomplexPairRight {X : TopCat.{w}} (U V : Set X) :
    TopPair.toSSetPair.obj (TopPair.ofSubset V) ⟶ (X.smallSingularSubcomplex ![U, V]).pair :=
  SSetPair.homMk
    (TopCat.toSmallSingularSubcomplex ![U, V] (i := 1)
      ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset)
    (𝟙 _)
    ((TopCat.toSmallSingularSubcomplex_ι _ _).trans (Category.comp_id _).symm)

/-- Composing `toSmallSingularSubcomplexPairRight` with `smallSingularSubcomplexPairToUnion`
recovers the pair inclusion `(X, V) ⟶ (X, U ∪ V)`. -/
private lemma toSmallSingularSubcomplexPairRight_comp_toUnion {X : TopCat.{w}} (U V : Set X)
    (hV : Set.MapsTo (𝟙 X) V (U ∪ V)) :
    toSmallSingularSubcomplexPairRight U V ≫ TopCat.smallSingularSubcomplexPairToUnion U V =
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hV) := by
  ext : 1
  · have hmono : Mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V)))) :=
      Functor.map_mono _ _
    apply (cancel_mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))))).1
    change TopCat.toSmallSingularSubcomplex ![U, V] _ ≫
        (TopCat.smallSingularSubcomplexPairToUnion U V).left ≫
          TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) =
      (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hV)).left ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V)))
    rw [TopCat.smallSingularSubcomplexPairToUnion_left]
    refine (congrArg (TopCat.toSmallSingularSubcomplex ![U, V] _ ≫ ·)
      (TopCat.smallSingularSubcomplexToUnion_comp U V)).trans ?_
    rw [TopCat.toSmallSingularSubcomplex_ι, TopPair.toSSetPair_map_left]
    refine (congrArg TopCat.toSSet.map ?_).trans (CategoryTheory.Functor.map_comp TopCat.toSSet _ _)
    apply ConcreteCategory.hom_ext
    intro x
    exact (TopPair.ofSubsetMap_snd_apply (𝟙 X) hV x).symm
  · change 𝟙 (TopCat.toSSet.obj X) ≫ (TopCat.smallSingularSubcomplexPairToUnion U V).right =
      (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hV)).right
    rw [TopCat.smallSingularSubcomplexPairToUnion_right]
    refine (Category.comp_id (𝟙 (TopCat.toSSet.obj X))).trans ?_
    rw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst]
    exact (CategoryTheory.Functor.map_id TopCat.toSSet X).symm

/-- Chain-level compatibility of `relativeAlexanderWhitneyDiagonal` with
`TopPair.rightAlexanderWhitneyDiagonal` under restriction to `(X, V)`. -/
private lemma chainComplexMap_toSmallPairRight_comp_relativeAW {X : TopCat.{w}} (U V : Set X)
    (u : T ⟶ R ⊗ S) :
    SSetPair.chainComplexMap (toSmallSingularSubcomplexPairRight U V) T ≫
        X.relativeAlexanderWhitneyDiagonal U V u =
      (TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u ≫
        ((TopPair.ofSubset U).singularChainComplexπ R ⊗ₘ 𝟙 _) := by
  rw [← cancel_epi ((TopPair.ofSubset V).singularChainComplexπ T)]
  have hπ : (TopPair.ofSubset V).singularChainComplexπ T ≫
      SSetPair.chainComplexMap (toSmallSingularSubcomplexPairRight U V) T =
      (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T := by
    rw [← SSetPair.chainComplexπ_naturality]
    change ((SSet.chainComplexFunctor C).obj T).map (𝟙 (TopCat.toSSet.obj X)) ≫
        (X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  rw [← Category.assoc, hπ]
  refine (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u).trans ?_
  rw [TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal_assoc]
  have h := HomologicalComplex.mapBifunctorMap_comp (MonoidalCategory.curriedTensor C)
    (ComplexShape.down ℕ)
    (𝟙 ((TopPair.toSSetPair.obj (TopPair.ofSubset U)).right.chainComplex R))
    ((TopPair.ofSubset U).singularChainComplexπ R)
    ((TopPair.ofSubset V).singularChainComplexπ S)
    (𝟙 ((TopPair.ofSubset V).singularChainComplex S))
  rw [Category.id_comp, Category.comp_id] at h
  exact (congrArg (X.alexanderWhitneyDiagonal u ≫ ·) h).trans (Category.assoc _ _ _).symm

/-- **Compatibility of the relative cup product with restriction to the right pair**: restricting
the relative cup product `a ⌣ b ∈ Hⁿ(X, U ∪ V)` along `(X, V) ⟶ (X, U ∪ V)` yields the
absolute–relative cup product of the image of `a` in `Hᵖ(X)` with `b ∈ H^q(X, V)`. -/
theorem singularCohomologyMap_union_right_singularRelativeCup
    (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
    {X : TopCat.{w}} (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (U V : Set X)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 X) (Set.subset_union_right : Set.MapsTo (𝟙 X) V (U ∪ V))) n
        (X.singularRelativeCup k u μ U V hU hV p q n h a b) =
      (TopPair.ofSubset V).singularCup k u μ p q n h
        ((TopPair.ofSubset U).singularCohomologyπ R k M p a) b := by
  rw [TopPair.singularCohomologyMap_eq,
    ← toSmallSingularSubcomplexPairRight_comp_toUnion U V Set.subset_union_right,
    SSetPair.cochainComplexMap_comp, HomologicalComplex.homologyMap_comp,
    ConcreteCategory.comp_apply, TopCat.homologyMap_cochainComplexMap_singularRelativeCup,
    TopPair.singularCup_def]
  have hnat := TauCeti.ChainComplex.cup_naturality (k := k)
    (X.relativeAlexanderWhitneyDiagonal U V u) μ
    ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u)
    (SSetPair.chainComplexMap (toSmallSingularSubcomplexPairRight U V) T)
    ((TopPair.ofSubset U).singularChainComplexπ R)
    (𝟙 ((TopPair.ofSubset V).singularChainComplex S))
    (chainComplexMap_toSmallPairRight_comp_relativeAW U V u) p q n h a b
  have hid : HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
        (𝟙 ((TopPair.ofSubset V).singularChainComplex S)).op) q b = b := by
    rw [op_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
    exact ConcreteCategory.id_apply b
  exact hnat.symm.trans (congrArg _ hid)

end RelativeCupRight

/-! ### Product Thom isomorphism for positive rank -/

section ProdThomPos

variable {K : Type w} [CommRing K] [Nontrivial K]
  {B : Type w} [TopologicalSpace B]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma neg_one_pow_zsmul_involutive {A : Type*} [AddCommGroup A] (p : ℕ) (x : A) :
    ((-1 : ℤ) ^ p) • (((-1 : ℤ) ^ p) • x) = x := by
  rw [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul p), one_zsmul]

omit [Nontrivial K] [FiniteDimensional ℝ F] in
/-- In rank `1`, the Thom map of `δ σ` is, up to the sign `(-1)^p`, the line-bundle equivalence
`TauCeti.prodThomPairSingularCohomologyLineEquiv`. -/
private theorem pullbackCup_prodThomPair_line_singularCohomologyδ
    (M : ModuleCat.{w} K) (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
    {p m : ℕ} (h : p + 1 = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 1 p m h
        (((TauCeti.prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
          (𝟙_ (ModuleCat.{w} K)) 0 1 rfl) (TauCeti.prodThomPairPuncturedLineClass K B e)) a =
      ((-1 : ℤ) ^ p) •
        TauCeti.prodThomPairSingularCohomologyLineEquiv M B e p m h a := by
  have hδ := TopPair.singularCohomologyδ_singularCup K (TauCeti.prodThomPair B F)
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom (p := p) (q := 0) (n := p)
    (q' := 1) (m := m) (add_zero p) rfl h h
    (TopCat.singularCohomologyMap (TauCeti.prodThomPairProj B F) p a)
    (TauCeti.prodThomPairPuncturedLineClass K B e)
  have hcomm := TopCat.singularCup_gradedComm (TauCeti.prodThomPair B F).snd K
    (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (u' := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    (μ := (ρ_ M).hom) (μ' := (λ_ M).hom) (braiding_leftUnitor M) (p := p) (q := 0)
    (n := p) (add_zero p)
    (TopCat.singularCohomologyMap (TauCeti.prodThomPairPuncturedProj B F) p a)
    (TauCeti.prodThomPairPuncturedLineClass K B e)
  rw [← TauCeti.map_comp_prodThomPairProj, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply] at hcomm
  rw [TauCeti.prodThomPairSingularCohomologyLineEquiv_apply, ← TauCeti.map_comp_prodThomPairProj,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hcomm]
  simp only [mul_zero, pow_zero, one_zsmul, hδ, TopPair.pullbackCup_apply,
    neg_one_pow_zsmul_involutive]

/-- **Product Thom isomorphism in every positive rank**: for any finite-dimensional real normed
space `F` of dimension `r ≥ 1` and any nontrivial commutative ring `K`, there exists a nonzero
class `ω ∈ Hʳ(F, F \ {0}; K)` whose pullback `u = pr₂* ω` along the fibre projection
`TauCeti.prodThomPairSnd B F` induces a bijective Thom map
`Hᵖ(B; M) ⟶ Hᵖ⁺ʳ(B × F, B × (F \ {0}); M)` for every `K`-module `M` and every degree `p`. -/
theorem bijective_pullbackCup_prodThomPair_of_pos (hF : 1 ≤ Module.finrank ℝ F) :
    ∃ ω : (TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F))).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F),
      ω ≠ 0 ∧
      ∀ (M : ModuleCat.{w} K) (p m : ℕ) (h : p + Module.finrank ℝ F = m),
        Function.Bijective
          ((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F)
            (Module.finrank ℝ F) p m h
            (TopPair.singularCohomologyMap (TauCeti.prodThomPairSnd B F)
              (Module.finrank ℝ F) ω)) := by
  by_cases hF2 : 2 ≤ Module.finrank ℝ F
  · obtain ⟨ω, hω⟩ := TauCeti.exists_span_singularCohomology_complSingleton_eq_top (k := K)
      (OpenPartialHomeomorph.refl F) (Set.mem_univ (0 : F))
    refine ⟨ω, ?_, fun M p m h ↦ ?_⟩
    · intro h0
      rw [h0, Submodule.span_zero_singleton] at hω
      let eqv := TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of K K)
        (OpenPartialHomeomorph.refl F) (Set.mem_univ (0 : F))
      have h1 : eqv.symm (1 : K) = 0 := by
        have hmem : eqv.symm (1 : K) ∈ (⊥ : Submodule K _) := by
          rw [hω]
          trivial
        exact (Submodule.mem_bot K).mp hmem
      have h10 : (1 : K) = 0 := by
        simpa using congrArg eqv h1
      exact one_ne_zero h10
    · refine TauCeti.bijective_pullbackCup_prodThomPair M hF2 _ (fun b ↦ ?_) h
      rw [← TopPair.singularCohomologyMap_comp_apply,
        TauCeti.prodThomPairFiberMap_comp_prodThomPairSnd, TopPair.singularCohomologyMap_id,
        ConcreteCategory.id_apply]
      exact hω
  · have hF1 : Module.finrank ℝ F = 1 := by omega
    obtain ⟨e⟩ : Nonempty (F ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hF1])⟩
    generalize hr : Module.finrank ℝ F = r at hF1 ⊢
    subst hF1
    let σ₀ := TauCeti.prodThomPairPuncturedLineClass K PUnit.{w + 1} e
    let u₀ : (TauCeti.prodThomPair PUnit.{w + 1} F).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) 1 :=
      ((TauCeti.prodThomPair PUnit.{w + 1} F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) 0 1 rfl) σ₀
    let ω := TopPair.singularCohomologyMap (TauCeti.prodThomPairFiberMap F PUnit.unit) 1 u₀
    have hω_ne : ω ≠ 0 := by
      have hu₀_ne : u₀ ≠ 0 := by
        dsimp only [u₀, σ₀]
        rw [← TauCeti.prodThomPairSingularCohomologyLineEquiv_singularCohomologyZeroOne e]
        intro hzero
        have h10 := (TauCeti.prodThomPairSingularCohomologyLineEquiv (𝟙_ (ModuleCat.{w} K))
          PUnit.{w + 1} e 0 1).map_eq_zero_iff.mp hzero
        have hev := congrArg (TauCeti.singularCohomologyZeroEval PUnit.unit) h10
        rw [TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne, map_zero] at hev
        exact one_ne_zero hev
      intro h0
      have hback := congrArg (TopPair.singularCohomologyMap
        (TauCeti.prodThomPairSnd PUnit.{w + 1} F) 1) h0
      rw [map_zero, ← TopPair.singularCohomologyMap_comp_apply,
        TauCeti.prodThomPairSnd_comp_prodThomPairFiberMap, TopPair.singularCohomologyMap_id,
        ConcreteCategory.id_apply] at hback
      exact hu₀_ne hback
    have hpull : TopPair.singularCohomologyMap (TauCeti.prodThomPairSnd B F) 1 ω =
        ((TauCeti.prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
          (𝟙_ (ModuleCat.{w} K)) 0 1 rfl) (TauCeti.prodThomPairPuncturedLineClass K B e) := by
      have hfac : TauCeti.prodThomPairSnd B F ≫ TauCeti.prodThomPairFiberMap F PUnit.unit =
          TauCeti.prodThomPairMap F (ContinuousMap.const B PUnit.unit) := by
        apply TopPair.hom_ext_of_fst
        rw [TopPair.Hom.fst_comp]
        apply ConcreteCategory.hom_ext
        intro p
        rw [ConcreteCategory.comp_apply]
        let q : B × F := p
        change (TopPair.Hom.fst (TauCeti.prodThomPairFiberMap F PUnit.unit))
            ((TopPair.Hom.fst (TauCeti.prodThomPairSnd B F)) q) =
          (TopPair.Hom.fst (TauCeti.prodThomPairMap F (ContinuousMap.const B PUnit.unit))) q
        rw [TauCeti.prodThomPairSnd_fst_apply, TauCeti.prodThomPairFiberMap_fst_apply,
          TauCeti.prodThomPairMap_fst_apply]
      rw [← TopPair.singularCohomologyMap_comp_apply, hfac]
      change TopPair.singularCohomologyMap
          (TauCeti.prodThomPairMap F (ContinuousMap.const B PUnit.unit)) 1
          (((TauCeti.prodThomPair PUnit.{w + 1} F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
            (𝟙_ (ModuleCat.{w} K)) 0 1 rfl) σ₀) = _
      rw [← ConcreteCategory.comp_apply,
        TopPair.singularCohomologyδ_naturality
          (TauCeti.prodThomPairMap F (ContinuousMap.const B PUnit.unit)) 0 1 rfl,
        ConcreteCategory.comp_apply,
        TauCeti.singularCohomologyMap_snd_prodThomPairMap_prodThomPairPuncturedLineClass]
    refine ⟨ω, hω_ne, fun M p m h ↦ ?_⟩
    rw [hpull]
    have hcomp : ⇑((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 1 p m h
        (((TauCeti.prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
          (𝟙_ (ModuleCat.{w} K)) 0 1 rfl) (TauCeti.prodThomPairPuncturedLineClass K B e))) =
        (((-1 : ℤ) ^ p) • ·) ∘
          TauCeti.prodThomPairSingularCohomologyLineEquiv M B e p m h :=
      funext (pullbackCup_prodThomPair_line_singularCohomologyδ M e h)
    rw [hcomp]
    exact (Function.Involutive.bijective (neg_one_pow_zsmul_involutive p)).comp
      (LinearEquiv.bijective _)

end ProdThomPos

/-! ### Excision and radial deformation for product convex-body pairs -/

section ProdConvexBody

variable (B : Type w) [TopologicalSpace B]
  {F : Type w} [TopologicalSpace F] [Zero F]

/-- The pair inclusion `(B × Δ, B × (Δ \ Δ_in)) ⟶ (B × F, B × (F \ {0}))` sending `(b, v)` to
`(b, v.1)`, for `0 ∈ Δ_in`. -/
def prodConvexBodyInclusion {Δ Δ_in : Set F} (h0 : (0 : F) ∈ Δ_in) :
    TopPair.ofSubset (X := TopCat.of (B × ↥Δ)) {p | p.2.1 ∉ Δ_in} ⟶
      TauCeti.prodThomPair B F :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun p ↦ (p.1, p.2.1), by fun_prop⟩)
    fun p hp h0eq ↦ hp (by change p.2.1 = 0 at h0eq; exact h0eq ▸ h0)

lemma prodConvexBodyInclusion_def {Δ Δ_in : Set F} (h0 : (0 : F) ∈ Δ_in) :
    prodConvexBodyInclusion B (Δ := Δ) h0 =
      (TopPair.ofSubsetMap (TopCat.ofHom ⟨fun p ↦ (p.1, p.2.1), by fun_prop⟩)
        (fun p hp h0eq ↦ hp (by change p.2.1 = 0 at h0eq; exact h0eq ▸ h0)) :
          TopPair.ofSubset (X := TopCat.of (B × ↥Δ)) {p | p.2.1 ∉ Δ_in} ⟶
            TauCeti.prodThomPair B F) := by
  rfl

@[simp]
lemma prodConvexBodyInclusion_fst_apply {Δ Δ_in : Set F} (h0 : (0 : F) ∈ Δ_in) (p : B × ↥Δ) :
    TopPair.Hom.fst (prodConvexBodyInclusion B h0) p = (p.1, p.2.1) :=
  TopPair.ofSubsetMap_fst_apply _ _ _

@[simp]
lemma prodConvexBodyInclusion_snd_apply {Δ Δ_in : Set F} (h0 : (0 : F) ∈ Δ_in)
    (p : (TopPair.ofSubset (X := TopCat.of (B × ↥Δ)) {p | p.2.1 ∉ Δ_in}).snd) :
    (TopPair.Hom.snd (prodConvexBodyInclusion B h0) p).1 = (p.1.1, p.1.2.1) :=
  TopPair.ofSubsetMap_snd_apply _ _ _

end ProdConvexBody

/-- Homeomorphism identifying `B × ↥S` with the subtype `↥(Set.univ ×ˢ S)` in `B × F`. -/
private def prodSubtypeHomeomorph (B : Type w) [TopologicalSpace B]
    {F : Type w} [TopologicalSpace F] (S : Set F) :
    B × ↥S ≃ₜ ↥(Set.univ ×ˢ S : Set (B × F)) where
  toFun p := ⟨(p.1, p.2.1), ⟨Set.mem_univ _, p.2.2⟩⟩
  invFun q := (q.1.1, ⟨q.1.2, q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Homeomorphism identifying `B × ↥({(0 : F)}ᶜ)` with the punctured product
`(TauCeti.prodThomPair B F).snd`. -/
private def prodPuncturedHomeomorph (B : Type w) [TopologicalSpace B]
    (F : Type w) [TopologicalSpace F] [Zero F] :
    B × ↥({(0 : F)}ᶜ : Set F) ≃ₜ (TauCeti.prodThomPair B F).snd where
  toFun p := ⟨(p.1, p.2.1), p.2.2⟩
  invFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section ProdConvexBodyIso

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  {B : Type w} [TopologicalSpace B]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Cohomology isomorphism for product convex-body pairs**: if `Δ_in ⊆ interior Δ` is closed,
bounded, and star-convex about `0 ∈ Δ_in`, then the pair inclusion
`(B × Δ, B × (Δ \ Δ_in)) ⟶ (B × F, B × (F \ {0}))` induces isomorphisms on relative singular
cohomology in every degree. -/
theorem isIso_singularCohomologyMap_prodConvexBody_inclusion
    {Δ Δ_in : Set F} (hΔ_in_sub : Δ_in ⊆ interior Δ)
    (hΔ_in_star : StarConvex ℝ 0 Δ_in) (h0 : (0 : F) ∈ Δ_in)
    (hΔ_in_bdd : Bornology.IsBounded Δ_in) (hΔ_in_closed : IsClosed Δ_in) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (prodConvexBodyInclusion B (Δ := Δ) h0) n) := by
  let eIso : TopPair.ofSubset (X := TopCat.of (B × ↥Δ)) {p | p.2.1 ∉ Δ_in} ≅
      TopPair.interPair (X := TopCat.of (B × F)) (Set.univ ×ˢ Δ) (Set.univ ×ˢ Δ_inᶜ) :=
    TopPair.ofSubsetIso (prodSubtypeHomeomorph B Δ) fun _ ↦ by
      simp [prodSubtypeHomeomorph]
  let exc : TopPair.interPair (X := TopCat.of (B × F)) (Set.univ ×ˢ Δ) (Set.univ ×ˢ Δ_inᶜ) ⟶
      TopPair.ofSubset (X := TopCat.of (B × F)) (Set.univ ×ˢ Δ_inᶜ) :=
    TopPair.excisionMap (X := TopCat.of (B × F)) (Set.univ ×ˢ Δ) (Set.univ ×ˢ Δ_inᶜ)
  let rad : TopPair.ofSubset (X := TopCat.of (B × F)) (Set.univ ×ˢ Δ_inᶜ) ⟶
      TauCeti.prodThomPair B F :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of (B × F)))
      fun _ hp h0eq ↦ hp.2 (by change _ = (0 : F) at h0eq; exact h0eq ▸ h0)
  have hfac : prodConvexBodyInclusion B (Δ := Δ) h0 = eIso.hom ≫ exc ≫ rad := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    apply ConcreteCategory.hom_ext
    intro p
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    have hrad : TopPair.Hom.fst rad = 𝟙 (TopCat.of (B × F)) := TopPair.ofSubsetMap_fst _ _
    have heIso_fst : TopPair.Hom.fst eIso.hom = TopCat.ofHom (prodSubtypeHomeomorph B Δ) :=
      (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom _ _)).trans (TopPair.ofSubsetMap_fst _ _)
    rw [hrad, heIso_fst]
    let q : B × ↥Δ := p
    change TopPair.Hom.fst (prodConvexBodyInclusion B h0) q =
      (TopPair.Hom.fst exc) (prodSubtypeHomeomorph B Δ q)
    exact (prodConvexBodyInclusion_fst_apply B h0 q).trans
      (TopPair.excisionMap_fst_apply (X := TopCat.of (B × F)) (Set.univ ×ˢ Δ) (Set.univ ×ˢ Δ_inᶜ)
        (prodSubtypeHomeomorph B Δ q)).symm
  have hIso1 : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) eIso.hom n) :=
    (TopPair.singularCohomologyFunctor R k M n).map_isIso eIso.hom.op
  have hIso2 : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) exc n) := by
    refine TopPair.isIso_singularCohomologyMap_excisionMap (X := TopCat.of (B × F)) R k M
      (Set.univ ×ˢ Δ) (Set.univ ×ˢ Δ_inᶜ) ?_ n
    ext ⟨b, v⟩
    simp only [interior_prod_eq, interior_univ, hΔ_in_closed.isOpen_compl.interior_eq,
      Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, Set.mem_compl_iff, iff_true]
    by_cases hv : v ∈ Δ_in
    · exact Or.inl (hΔ_in_sub hv)
    · exact Or.inr hv
  have hIso3 : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) rad n) := by
    refine TopPair.isIso_singularCohomologyMap_of_forall_isIso rad (fun m ↦ ?_) (fun m ↦ ?_) n
    · have hfst : TopPair.Hom.fst rad = 𝟙 (TopCat.of (B × F)) := TopPair.ofSubsetMap_fst _ _
      rw [hfst]
      change IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (𝟙 (TopCat.of (B × F))) m)
      rw [TopCat.singularCohomologyMap_id]
      infer_instance
    · obtain ⟨r, hKr⟩ := (Metric.isBounded_iff_subset_ball (0 : F)).1 hΔ_in_bdd
      let he₁ := (ContinuousMap.HomotopyEquiv.refl B).prodCongr
        (hΔ_in_star.complSphereHomotopyEquiv h0 hKr)
      let he₂ := (ContinuousMap.HomotopyEquiv.refl B).prodCongr
        ((starConvex_singleton (0 : F)).complSphereHomotopyEquiv rfl
          (Set.singleton_subset_iff.2 (hKr h0)))
      let e₁ := he₁.trans (prodSubtypeHomeomorph B Δ_inᶜ).toHomotopyEquiv
      let e₂ := he₂.trans (prodPuncturedHomeomorph B F).toHomotopyEquiv
      let g₁ : TopCat.of (B × Metric.sphere (0 : F) r) ⟶
          (TopPair.ofSubset (X := TopCat.of (B × F)) (Set.univ ×ˢ Δ_inᶜ)).snd :=
        TopCat.ofHom e₁.toFun
      let g₂ : TopCat.of (B × Metric.sphere (0 : F) r) ⟶ (TauCeti.prodThomPair B F).snd :=
        TopCat.ofHom e₂.toFun
      have hgfac : g₁ ≫ TopPair.Hom.snd rad = g₂ := by
        apply ConcreteCategory.hom_ext
        intro p
        rw [ConcreteCategory.comp_apply]
        apply Subtype.ext
        refine (TopPair.ofSubsetMap_snd_apply (𝟙 (TopCat.of (B × F))) _ (g₁ p)).trans ?_
        exact Prod.ext rfl ((StarConvex.coe_complSphereHomotopyEquiv_apply _ _ _ p.2).trans
          (StarConvex.coe_complSphereHomotopyEquiv_apply _ _ _ p.2).symm)
      have h₁ : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) g₁ m) :=
        e₁.isIso_singularCohomologyMap R k M m
      have h₂ : IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
          (TopPair.Hom.snd rad) m ≫ TopCat.singularCohomologyMap g₁ m) := by
        rw [← TopCat.singularCohomologyMap_comp, hgfac]
        exact e₂.isIso_singularCohomologyMap R k M m
      exact IsIso.of_isIso_comp_right _ (TopCat.singularCohomologyMap g₁ m)
  rw [hfac, TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp]
  infer_instance

end ProdConvexBodyIso

/-! ### Nonzero top cohomology class on unit spheres -/

section UnitSphere

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Type w) [CommRing K] [Nontrivial K]

/-- **Nonzero top cohomology class on a unit sphere**: for any finite-dimensional real normed space
`E` of dimension at least `2` and any nontrivial commutative ring `K`, the unit sphere of `E`
carries a nonzero singular cohomology class in degree `dim E - 1`. -/
theorem exists_ne_zero_singularCohomology_unitSphere (hE : 2 ≤ Module.finrank ℝ E) :
    ∃ σ : (TopCat.of (Metric.sphere (0 : E) 1)).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) (Module.finrank ℝ E - 1),
      σ ≠ 0 := by
  set d : ℕ := Module.finrank ℝ E - 2
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdeg : Module.finrank ℝ E - 1 = d + 1 := by omega
  generalize hr : Module.finrank ℝ E - 1 = r at hdeg ⊢
  subst hdeg
  let e : Metric.sphere (0 : E) 1 ≃ₜ TopCat.sphere.{w} (d + 1) :=
    (TauCeti.sphereHomeomorphOfFinrankEq hdim).trans Homeomorph.ulift.symm
  let f : TopCat.of (Metric.sphere (0 : E) 1) ≅ TopCat.sphere.{w} (d + 1) := TopCat.isoOfHomeo e
  let gen : (TopCat.sphere.{w} (d + 1)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (d + 1) :=
    TauCeti.singularCohomologyTopCatSphereGenerator K d
  refine ⟨TopCat.singularCohomologyMap f.hom (d + 1) gen, fun h0 ↦ ?_⟩
  have hgen0 : gen = 0 := by
    have hback := congrArg (TopCat.singularCohomologyMap f.inv (d + 1)) h0
    rw [map_zero, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      Iso.inv_hom_id, TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply] at hback
    exact hback
  have hpair := TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator K d
  change ((TopCat.sphere.{w} (d + 1)).singularKronecker K (d + 1) gen)
    (TauCeti.singularHomologyTopCatSphereGenerator K d) = (1 : K) at hpair
  rw [hgen0, map_zero] at hpair
  exact one_ne_zero hpair.symm

end UnitSphere

/-! ### Cohomological homotopy obstructions -/

section HomotopyObstructions

/-- **Homotopy obstruction for a retracted convex-body pair**: if `Δ_in ⊆ interior Δ` is closed,
bounded, and star-convex about `0 ∈ Δ_in` in a finite-dimensional real normed space `F`, and
`ι : Δ → M`, `f : M → F` satisfy `f ∘ ι = id`, `f(V₁) ⊆ F \ {0}`, and `ι(Δ \ Δ_in) ⊆ V₁`, then
no homotopy `Φ : I × M → M` starting at `id_M` and preserving `V₁` can carry `ι(Δ)` into `V₁`. -/
theorem not_exists_homotopy_into_open_of_convexBody_retract
    {M : Type w} [TopologicalSpace M] {V₁ : Set M}
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Δ Δ_in : Set F} (hΔ_in_sub : Δ_in ⊆ interior Δ)
    (hΔ_in_star : StarConvex ℝ 0 Δ_in) (h0 : (0 : F) ∈ Δ_in)
    (hΔ_in_bdd : Bornology.IsBounded Δ_in) (hΔ_in_closed : IsClosed Δ_in)
    (ι : C(↥Δ, M)) (f : C(M, F))
    (hfV₁ : ∀ m ∈ V₁, f m ≠ 0)
    (hretract : ∀ v : ↥Δ, f (ι v) = v.1)
    (hbdy : ∀ v : ↥Δ, v.1 ∉ Δ_in → ι v ∈ V₁) :
    ¬ ∃ Φ : C(unitInterval × M, M),
        (∀ m : M, Φ (0, m) = m) ∧
        (∀ t : unitInterval, ∀ m ∈ V₁, Φ (t, m) ∈ V₁) ∧
        (∀ v : ↥Δ, Φ (1, ι v) ∈ V₁) := by
  rintro ⟨Φ, hΦ0, hΦV₁, hΦ1⟩
  let K := ULift.{w} ℚ
  let r := Module.finrank ℝ F
  obtain ⟨ω, hω⟩ := TauCeti.exists_span_singularCohomology_complSingleton_eq_top (k := K)
    (OpenPartialHomeomorph.refl F) (Set.mem_univ (0 : F))
  have hω_ne : ω ≠ 0 := by
    intro hzero
    rw [hzero, Submodule.span_zero_singleton] at hω
    let eqv := TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of K K)
      (OpenPartialHomeomorph.refl F) (Set.mem_univ (0 : F))
    have h1 : eqv.symm (1 : K) = 0 := (Submodule.mem_bot K).mp (hω ▸ trivial)
    exact one_ne_zero (α := K) (by simpa using congrArg eqv h1)
  let PΔ := TopPair.ofSubset (X := TopCat.of ↥Δ) {v : ↥Δ | v.1 ∉ Δ_in}
  let PM := TopPair.ofSubset (X := TopCat.of M) V₁
  let PF := TopPair.ofSubset (X := TopCat.of F) ({(0 : F)}ᶜ : Set (TopCat.of F))
  let jΔ : PΔ ⟶ PF :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      fun v hv h0eq ↦ hv (by change v.1 = 0 at h0eq; exact h0eq ▸ h0)
  have hIsoJ : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) jΔ r) := by
    let eΔ : PΔ ≅ TopPair.ofSubset (X := TopCat.of (PUnit.{w + 1} × ↥Δ)) {p | p.2.1 ∉ Δ_in} :=
      TopPair.ofSubsetIso (Homeomorph.punitProd ↥Δ).symm (fun _ ↦ Iff.rfl)
    let eF : TauCeti.prodThomPair PUnit.{w + 1} F ≅ PF :=
      TopPair.ofSubsetIso (Homeomorph.punitProd F) (fun _ ↦ Iff.rfl)
    have hfac : jΔ = eΔ.hom ≫ prodConvexBodyInclusion PUnit.{w + 1} h0 ≫ eF.hom := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
      have hjΔ_fst : TopPair.Hom.fst jΔ = TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :=
        TopPair.ofSubsetMap_fst _ _
      have heΔ_fst : TopPair.Hom.fst eΔ.hom =
          TopCat.ofHom (Homeomorph.punitProd ↥Δ).symm :=
        (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom _ _)).trans (TopPair.ofSubsetMap_fst _ _)
      have heF_fst : TopPair.Hom.fst eF.hom =
          TopCat.ofHom (Homeomorph.punitProd F) :=
        (congrArg TopPair.Hom.fst (TopPair.ofSubsetIso_hom _ _)).trans (TopPair.ofSubsetMap_fst _ _)
      apply ConcreteCategory.hom_ext
      intro v
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hjΔ_fst, heΔ_fst, heF_fst]
      change v.1 = (TopPair.Hom.fst (prodConvexBodyInclusion PUnit.{w + 1} h0) (PUnit.unit, v)).2
      rw [prodConvexBodyInclusion_fst_apply]
    have h1 : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) eΔ.hom r) :=
      (TopPair.singularCohomologyFunctor _ K _ r).map_isIso eΔ.hom.op
    have h2 : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) (prodConvexBodyInclusion PUnit.{w + 1} (Δ := Δ) h0) r) :=
      isIso_singularCohomologyMap_prodConvexBody_inclusion (ModuleCat.of K K) K (ModuleCat.of K K)
        hΔ_in_sub hΔ_in_star h0 hΔ_in_bdd hΔ_in_closed r
    have h3 : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) eF.hom r) :=
      (TopPair.singularCohomologyFunctor _ K _ r).map_isIso eF.hom.op
    rw [hfac, TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp]
    infer_instance
  let ιPair : PΔ ⟶ PM := TopPair.ofSubsetMap (TopCat.ofHom ι) hbdy
  let fPair : PM ⟶ PF := TopPair.ofSubsetMap (TopCat.ofHom f) hfV₁
  let hMap : C(↥Δ, M) := ⟨fun v ↦ Φ (1, ι v), by fun_prop⟩
  let hPair : PΔ ⟶ PM := TopPair.ofSubsetMap (TopCat.ofHom hMap) fun v _ ↦ hΦ1 v
  have hcomp : ιPair ≫ fPair = jΔ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp,
      show TopPair.Hom.fst ιPair = TopCat.ofHom ι from TopPair.ofSubsetMap_fst _ _,
      show TopPair.Hom.fst fPair = TopCat.ofHom f from TopPair.ofSubsetMap_fst _ _,
      show TopPair.Hom.fst jΔ = TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ from
        TopPair.ofSubsetMap_fst _ _]
    ext v
    exact hretract v
  let H : ContinuousMap.Homotopy ι hMap :=
    { toFun p := Φ (p.1, ι p.2)
      continuous_toFun := by fun_prop
      map_zero_left v := hΦ0 (ι v)
      map_one_left _ := rfl }
  have hPairH : TopPair.Homotopy ιPair hPair :=
    TopPair.ofSubsetHomotopy H fun t v hv ↦ hΦV₁ t (ι v) (hbdy v hv)
  have hZero : TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) hPair r = 0 := by
    let inclUniv : PΔ ⟶ TopPair.ofSubset (Set.univ : Set (TopCat.of ↥Δ)) :=
      TopPair.ofSubsetMap (𝟙 (TopCat.of ↥Δ)) fun _ _ ↦ Set.mem_univ _
    let hUniv : TopPair.ofSubset (Set.univ : Set (TopCat.of ↥Δ)) ⟶ PM :=
      TopPair.ofSubsetMap (TopCat.ofHom hMap) fun v _ ↦ hΦ1 v
    have hfacU : hPair = inclUniv ≫ hUniv := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp,
        show TopPair.Hom.fst hPair = TopCat.ofHom hMap from TopPair.ofSubsetMap_fst _ _,
        show TopPair.Hom.fst inclUniv = 𝟙 (TopCat.of ↥Δ) from TopPair.ofSubsetMap_fst _ _,
        show TopPair.Hom.fst hUniv = TopCat.ofHom hMap from TopPair.ofSubsetMap_fst _ _]
      exact (Category.id_comp _).symm
    rw [hfacU, TopPair.singularCohomologyMap_comp]
    have hZ := TopPair.isZero_singularCohomology_ofSubset_univ (TopCat.of ↥Δ)
      (ModuleCat.of K K) K (ModuleCat.of K K) r
    rw [hZ.eq_of_tgt (TopPair.singularCohomologyMap hUniv r) 0, zero_comp]
  have hj0 : TopPair.singularCohomologyMap jΔ r ω = 0 := by
    rw [← hcomp, TopPair.singularCohomologyMap_comp_apply,
      hPairH.congr_singularCohomologyMap (ModuleCat.of K K) K (ModuleCat.of K K) r, hZero]
    rfl
  have hinj : Function.Injective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) jΔ r) :=
    (ConcreteCategory.bijective_of_isIso _).1
  exact hω_ne (hinj (by rw [hj0, map_zero]))

/-- **Cohomological obstruction for a retracted product into `V₁ ∪ U'`**: if `B` carries a nonzero
cohomology class `σ ∈ Hᵈ(B; K)` in positive degree `d ≥ 1`, `F` has finite dimension `r ≥ 1`,
`Δ_in ⊆ interior Δ` is closed, bounded, and star-convex about `0 ∈ Δ_in`, `V₁` and `U'` are open
subsets of `M` with `U' ↪ M` nullhomotopic, and `ι : B × Δ → M`, `f : M → F`, `g : M → B` satisfy
`g ∘ ι = pr₁`, `f ∘ ι = pr₂`, `f(V₁) ⊆ F \ {0}`, and `ι(B × (Δ \ Δ_in)) ⊆ V₁`, then no homotopy
`Φ : I × M → M` starting at `id_M` and preserving `V₁` can carry `ι(B × Δ)` into `V₁ ∪ U'`. -/
theorem not_exists_homotopy_into_open_union_nullhomotopic_of_sphereProd_retract
    {M : Type w} [TopologicalSpace M] {V₁ U' : Set M}
    (hV₁ : IsOpen V₁) (hU' : IsOpen U') (hU'_null : (ContinuousMap.subtypeVal U').Nullhomotopic)
    {B : Type w} [TopologicalSpace B]
    {K : Type w} [CommRing K] [Nontrivial K]
    {d : ℕ} (hd : 1 ≤ d)
    {σ : (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d}
    (hσ : σ ≠ 0)
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : 1 ≤ Module.finrank ℝ F)
    {Δ Δ_in : Set F} (hΔ_in_sub : Δ_in ⊆ interior Δ)
    (hΔ_in_star : StarConvex ℝ 0 Δ_in) (h0 : (0 : F) ∈ Δ_in)
    (hΔ_in_bdd : Bornology.IsBounded Δ_in) (hΔ_in_closed : IsClosed Δ_in)
    (ι : C(B × ↥Δ, M)) (f : C(M, F)) (g : C(M, B))
    (hfV₁ : ∀ m ∈ V₁, f m ≠ 0)
    (hretract_g : ∀ p : B × ↥Δ, g (ι p) = p.1)
    (hretract_f : ∀ p : B × ↥Δ, f (ι p) = p.2.1)
    (hbdy : ∀ p : B × ↥Δ, p.2.1 ∉ Δ_in → ι p ∈ V₁) :
    ¬ ∃ Φ : C(unitInterval × M, M),
        (∀ m : M, Φ (0, m) = m) ∧
        (∀ t : unitInterval, ∀ m ∈ V₁, Φ (t, m) ∈ V₁) ∧
        (∀ p : B × ↥Δ, Φ (1, ι p) ∈ V₁ ∪ U') := by
  rintro ⟨Φ, hΦ0, hΦV₁, hΦ1⟩
  let r := Module.finrank ℝ F
  obtain ⟨ω, -, hbij⟩ := bijective_pullbackCup_prodThomPair_of_pos (K := K) (B := B) hF
  let u := TopPair.singularCohomologyMap (TauCeti.prodThomPairSnd B F) r ω
  let uσ := (TauCeti.prodThomPair B F).pullbackCup (ModuleCat.of K K) (TauCeti.prodThomPairProj B F)
    r d (d + r) rfl u σ
  have huσ_ne : uσ ≠ 0 := by
    intro hzero
    have hinj := (hbij (ModuleCat.of K K) d (d + r) rfl).1
    exact hσ (hinj (hzero.trans (map_zero _).symm))
  let X := TopCat.of (B × ↥Δ)
  let YM := TopCat.of M
  let BΔ : Set X := {p : B × ↥Δ | p.2.1 ∉ Δ_in}
  let P : TopPair.{w} := TopPair.ofSubset (X := X) BΔ
  let j : P ⟶ TauCeti.prodThomPair B F := prodConvexBodyInclusion B h0
  have hIsoJ : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) j (d + r)) :=
    isIso_singularCohomologyMap_prodConvexBody_inclusion (ModuleCat.of K K) K (ModuleCat.of K K)
      hΔ_in_sub hΔ_in_star h0 hΔ_in_bdd hΔ_in_closed (d + r)
  have hjuσ_ne : TopPair.singularCohomologyMap j (d + r) uσ ≠ 0 := by
    intro hzero
    have hinj : Function.Injective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) j (d + r)) :=
      (ConcreteCategory.bijective_of_isIso _).1
    exact huσ_ne (hinj (by rw [hzero, map_zero]))
  -- Lift `g* σ` to `H^d(M, U')` using nullhomotopy of `U' ↪ M`.
  have hEpiU' : Epi ((TopPair.ofSubset (X := YM) U').singularCohomologyπ
      (ModuleCat.of K K) K (ModuleCat.of K K) d) :=
    TopPair.epi_singularCohomologyπ_of_nullhomotopic (TopPair.ofSubset (X := YM) U')
      (by rw [TopPair.ofSubset_map]; exact hU'_null) (by omega)
  obtain ⟨vM, hvM⟩ := (ModuleCat.epi_iff_surjective _).1 hEpiU'
    (TopCat.singularCohomologyMap (TopCat.ofHom g) d σ)
  -- Pull back `ω` to `H^r(M, V₁)`.
  let fPair : TopPair.ofSubset (X := YM) V₁ ⟶
      TopPair.ofSubset ({(0 : F)}ᶜ : Set (TopCat.of F)) :=
    TopPair.ofSubsetMap (TopCat.ofHom f) hfV₁
  let uM := TopPair.singularCohomologyMap fPair r ω
  -- Pull back both relative classes along `hMap = Φ(1, ·) ∘ ι`.
  let hCont : C(B × ↥Δ, M) := ⟨fun p ↦ Φ (1, ι p), by fun_prop⟩
  let hMap : X ⟶ YM := TopCat.ofHom hCont
  let ιMap : X ⟶ YM := TopCat.ofHom ι
  let O₁ : Set X := hMap ⁻¹' V₁
  let O₂ : Set X := hMap ⁻¹' U'
  have hO₁_open : IsOpen O₁ := hV₁.preimage hCont.continuous
  have hO₂_open : IsOpen O₂ := hU'.preimage hCont.continuous
  have hO₂_sub : IsOpen ((↑) ⁻¹' O₂ : Set ↥(O₂ ∪ O₁)) :=
    hO₂_open.preimage continuous_subtype_val
  have hO₁_sub : IsOpen ((↑) ⁻¹' O₁ : Set ↥(O₂ ∪ O₁)) :=
    hO₁_open.preimage continuous_subtype_val
  have hcov : O₂ ∪ O₁ = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases hΦ1 p with hp | hp
    · exact Or.inr hp
    · exact Or.inl hp
  have hBΔ_O₁ : Set.MapsTo (𝟙 X) BΔ O₁ := fun p hp ↦ hΦV₁ 1 (ι p) (hbdy p hp)
  let hToU' : TopPair.ofSubset (X := X) O₂ ⟶ TopPair.ofSubset (X := YM) U' :=
    TopPair.ofSubsetMap hMap (Set.mapsTo_preimage hMap U')
  let hToV₁ : TopPair.ofSubset (X := X) O₁ ⟶ TopPair.ofSubset (X := YM) V₁ :=
    TopPair.ofSubsetMap hMap (Set.mapsTo_preimage hMap V₁)
  let a : (TopPair.ofSubset O₂).singularCohomology (𝟙_ (ModuleCat.{w} K)) K
      (ModuleCat.of K K) d :=
    TopPair.singularCohomologyMap hToU' d vM
  let b : (TopPair.ofSubset O₁).singularCohomology (𝟙_ (ModuleCat.{w} K)) K
      (𝟙_ (ModuleCat.{w} K)) r :=
    TopPair.singularCohomologyMap hToV₁ r uM
  -- The relative cup product lands in `H^{d+r}(X, O₂ ∪ O₁) = H^{d+r}(X, univ) = 0`.
  let c := X.singularRelativeCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
    (ρ_ (ModuleCat.of K K)).hom O₂ O₁ hO₂_sub hO₁_sub d r (d + r) rfl a b
  have hc0 : c = 0 := by
    have hZ : IsZero ((TopPair.ofSubset (O₂ ∪ O₁)).singularCohomology
        (𝟙_ (ModuleCat.{w} K)) K (ModuleCat.of K K) (d + r)) := by
      rw [hcov]
      exact TopPair.isZero_singularCohomology_ofSubset_univ X
        (𝟙_ (ModuleCat.{w} K)) K (ModuleCat.of K K) (d + r)
    exact (ModuleCat.subsingleton_of_isZero hZ).elim c 0
  -- Restrict `c` from `(X, O₂ ∪ O₁)` to `(X, O₁)` and then to `P = (X, BΔ)`.
  have hcO₁ : (TopPair.ofSubset O₁).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (ρ_ (ModuleCat.of K K)).hom d r (d + r) rfl
      ((TopPair.ofSubset O₂).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (ModuleCat.of K K) d a)
      b = 0 := by
    rw [← singularCohomologyMap_union_right_singularRelativeCup K _ _ O₂ O₁ hO₂_sub hO₁_sub d r
      (d + r) rfl a b]
    exact (congrArg _ hc0).trans (map_zero _)
  let incl : P ⟶ TopPair.ofSubset (X := X) O₁ := TopPair.ofSubsetMap (𝟙 X) hBΔ_O₁
  have hcP : P.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ (ModuleCat.of K K)).hom d r
      (d + r) rfl
      (TopCat.singularCohomologyMap (TopPair.Hom.fst incl) d
        ((TopPair.ofSubset O₂).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (ModuleCat.of K K) d a))
      (TopPair.singularCohomologyMap incl r b) = 0 :=
    (TopPair.singularCup_naturality K incl (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (ρ_ (ModuleCat.of K K)).hom d r (d + r) rfl
      ((TopPair.ofSubset O₂).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (ModuleCat.of K K) d a)
      b).trans ((congrArg _ hcO₁).trans (map_zero _))
  -- Identify both factors in `hcP` via homotopy invariance along `Φ`.
  let H : ContinuousMap.Homotopy ι hCont :=
    { toFun q := Φ (q.1, ι q.2)
      continuous_toFun := by fun_prop
      map_zero_left p := hΦ0 (ι p)
      map_one_left _ := rfl }
  have hfactor1 : TopCat.singularCohomologyMap (TopPair.Hom.fst incl) d
      ((TopPair.ofSubset O₂).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (ModuleCat.of K K) d a) =
      TopCat.singularCohomologyMap (TopPair.Hom.fst j) d
        (TopCat.singularCohomologyMap (TauCeti.prodThomPairProj B F) d σ) := by
    have hfst : TopPair.Hom.fst incl = 𝟙 X := TopPair.ofSubsetMap_fst _ _
    rw [hfst]
    change TopCat.singularCohomologyMap (𝟙 X) d
      (((TopPair.ofSubset O₂).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) d)
        (TopPair.singularCohomologyMap hToU' d vM)) = _
    rw [TopCat.singularCohomologyMap_id]
    refine (ConcreteCategory.id_apply _).trans ?_
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyπ_naturality,
      ConcreteCategory.comp_apply, hvM, TopPair.ofSubsetMap_fst]
    change TopCat.singularCohomologyMap hMap d (TopCat.singularCohomologyMap (TopCat.ofHom g) d σ) =
      TopCat.singularCohomologyMap (TopPair.Hom.fst j) d
        (TopCat.singularCohomologyMap (TauCeti.prodThomPairProj B F) d σ)
    rw [← TopCat.Homotopy.congr_singularCohomologyMap (f := ιMap) (g := hMap) H
        (ModuleCat.of K K) K (ModuleCat.of K K) d,
      ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    refine congrArg (fun φ ↦ TopCat.singularCohomologyMap φ d σ) ?_
    apply ConcreteCategory.hom_ext
    intro p
    let q : B × ↥Δ := p
    change g (ι q) =
      TauCeti.prodThomPairProj B F (TopPair.Hom.fst (prodConvexBodyInclusion B h0) q)
    rw [prodConvexBodyInclusion_fst_apply, TauCeti.prodThomPairProj_apply]
    exact hretract_g q
  have hfactor2 : TopPair.singularCohomologyMap incl r b =
      TopPair.singularCohomologyMap j r
        (u : (TauCeti.prodThomPair B F).singularCohomology (𝟙_ (ModuleCat.{w} K)) K
          (𝟙_ (ModuleCat.{w} K)) r) := by
    let ιPair : P ⟶ TopPair.ofSubset (X := YM) V₁ := TopPair.ofSubsetMap ιMap hbdy
    let hPair : P ⟶ TopPair.ofSubset (X := YM) V₁ :=
      TopPair.ofSubsetMap hMap fun p hp ↦ hΦV₁ 1 (ι p) (hbdy p hp)
    have hincl_comp : incl ≫ hToV₁ = hPair := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp,
        show TopPair.Hom.fst incl = 𝟙 X from TopPair.ofSubsetMap_fst _ _,
        show TopPair.Hom.fst hToV₁ = hMap from TopPair.ofSubsetMap_fst _ _,
        show TopPair.Hom.fst hPair = hMap from TopPair.ofSubsetMap_fst _ _]
      exact Category.id_comp _
    have hPairH : TopPair.Homotopy ιPair hPair :=
      TopPair.ofSubsetHomotopy H fun t p hp ↦ hΦV₁ t (ι p) (hbdy p hp)
    have hf_comp : ιPair ≫ fPair = j ≫ TauCeti.prodThomPairSnd B F := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
        show TopPair.Hom.fst ιPair = ιMap from TopPair.ofSubsetMap_fst _ _,
        show TopPair.Hom.fst fPair = TopCat.ofHom f from TopPair.ofSubsetMap_fst _ _]
      apply ConcreteCategory.hom_ext
      intro p
      let q : B × ↥Δ := p
      change f (ι q) =
        TopPair.Hom.fst (TauCeti.prodThomPairSnd B F)
          (TopPair.Hom.fst (prodConvexBodyInclusion B h0) q)
      rw [prodConvexBodyInclusion_fst_apply, TauCeti.prodThomPairSnd_fst_apply]
      exact hretract_f q
    change TopPair.singularCohomologyMap incl r (TopPair.singularCohomologyMap hToV₁ r uM) = _
    rw [← TopPair.singularCohomologyMap_comp_apply, hincl_comp,
      ← hPairH.congr_singularCohomologyMap (ModuleCat.of K K) K (ModuleCat.of K K) r]
    change TopPair.singularCohomologyMap ιPair r (TopPair.singularCohomologyMap fPair r ω) = _
    rw [← TopPair.singularCohomologyMap_comp_apply, hf_comp,
      TopPair.singularCohomologyMap_comp_apply]
  rw [hfactor1, hfactor2] at hcP
  have hcP' : TopPair.singularCohomologyMap j (d + r) uσ = 0 := by
    change TopPair.singularCohomologyMap j (d + r)
      ((TauCeti.prodThomPair B F).pullbackCup (ModuleCat.of K K) (TauCeti.prodThomPairProj B F)
        r d (d + r) rfl u σ) = 0
    rw [TopPair.pullbackCup_apply]
    exact (TopPair.singularCup_naturality K j (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (ρ_ (ModuleCat.of K K)).hom d r (d + r) rfl
      (TopCat.singularCohomologyMap (TauCeti.prodThomPairProj B F) d σ) u).symm.trans hcP
  exact hjuσ_ne hcP'

end HomotopyObstructions

end PaperLib.AlgebraicTopology
