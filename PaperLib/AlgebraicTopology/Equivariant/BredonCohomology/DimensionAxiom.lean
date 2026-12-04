module

public import PaperLib.AlgebraicTopology.Equivariant.BredonCohomology.Basic
public import PaperLib.AlgebraicTopology.Equivariant.BredonCohomology.Coefficients

/-!
# Discrete G-Space Contraction, the Bredon Dimension Axiom, and Skyscraper Separation

This module proves cochain contraction of Bredon singular cochains on discrete $G$-spaces, derives
the Bredon dimension axiom $H^0_G(G / H; M) \simeq_R M(H)$ and $H^{n+1}_G(G / H; M) = 0$ for every
discrete orbit `MulAction.DiscreteOrbit G H`, and constructs the top-skyscraper coefficient system
$M_\top$ separating underlying-homeomorphic discrete $G$-spaces by their degree-zero Bredon
cohomology. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`.

## Main declarations

- `MulAction.DiscreteOrbit`, `MulAction.DiscreteOrbit.fixedPointsEquiv`,
  `MulAction.isEmpty_fixedPoints_top_quotient_of_ne_top`,
  `MulAction.OrbitCat.isEmpty_hom_of_top_of_ne_top`: discrete left-coset $G$-space $G / H$ and
  emptiness of fixed points / orbit morphisms from the improper orbit $\langle \top \rangle$.
- `AlgebraicTopology.discreteFixedPointPresheaf`,
  `AlgebraicTopology.bredonChainPresheafIsoAlternatingConst`,
  `AlgebraicTopology.bredonDiscreteChainHomotopyEquiv`,
  `AlgebraicTopology.bredonDiscreteCochainHomotopyEquiv`,
  `AlgebraicTopology.bredonCohomologyZeroDiscreteIso`,
  `AlgebraicTopology.bredonCohomologyZeroDiscreteEquiv`,
  `AlgebraicTopology.isZero_bredonCohomology_succ_discrete`: contraction of Bredon singular chains
  and cochains on discrete $G$-spaces.
- `AlgebraicTopology.freeOrbitPresheafIsoDiscreteOrbit`,
  `AlgebraicTopology.bredonCohomologyZeroOrbitIso`,
  `AlgebraicTopology.bredonCohomologyZeroOrbitEquiv`,
  `AlgebraicTopology.isZero_bredonCohomology_succ_orbit`: the Bredon dimension axiom on discrete
  orbits $G / H$.
- `AlgebraicTopology.topSkyscraperBredonCoeff`,
  `AlgebraicTopology.topSkyscraperBredonCoeff_obj_top`,
  `AlgebraicTopology.isZero_topSkyscraperBredonCoeff_obj_of_ne_top`,
  `AlgebraicTopology.nontrivial_bredonCohomology_zero_orbit_top`,
  `AlgebraicTopology.isZero_bredonCohomology_zero_orbit_bot`,
  `AlgebraicTopology.exists_homeomorph_nontrivial_and_isZero_bredonCohomology`: top-skyscraper
  coefficient system and concrete separation of homeomorphic discrete $G$-spaces.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite Topology
open scoped Simplicial

universe u

/-! ### 1. Discrete Orbits and Top-Orbit Emptiness -/

namespace MulAction

/-- The left-coset space `G ⧸ H` equipped with the discrete topology (`⊥`). -/
structure DiscreteOrbit (G : Type u) [Group G] (H : Subgroup G) where
  /-- Underlying left coset in `G ⧸ H`. -/
  coset : G ⧸ H

namespace DiscreteOrbit
section Basic
variable {G : Type u} [Group G] {H : Subgroup G}

/-- Extensionality of `MulAction.DiscreteOrbit G H` by underlying cosets. -/
@[ext] theorem ext {q₁ q₂ : DiscreteOrbit G H} (h : q₁.coset = q₂.coset) : q₁ = q₂ := by
  cases q₁; cases q₂; cases h; rfl

/-- Discrete topology (`⊥`) on `MulAction.DiscreteOrbit G H`. -/
instance instTopologicalSpace : TopologicalSpace (DiscreteOrbit G H) := ⊥

/-- `MulAction.DiscreteOrbit G H` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (DiscreteOrbit G H) := ⟨rfl⟩

/-- Left `G`-action on `MulAction.DiscreteOrbit G H` transported from `G ⧸ H`. -/
instance instMulAction : MulAction G (DiscreteOrbit G H) where
  smul g q := ⟨g • q.coset⟩
  one_smul q := ext (one_smul G q.coset)
  mul_smul g₁ g₂ q := ext (mul_smul g₁ g₂ q.coset)

/-- Left `G`-action on `DiscreteOrbit G H` acts on the underlying coset in `G ⧸ H`. -/
@[simp, grind =] theorem smul_coset (g : G) (q : DiscreteOrbit G H) :
    (g • q).coset = g • q.coset := rfl

/-- Continuous translations by `G` on `MulAction.DiscreteOrbit G H`. -/
instance instContinuousConstSMul : ContinuousConstSMul G (DiscreteOrbit G H) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Canonical bijection between `K`-fixed points of `DiscreteOrbit G H` and `K`-fixed cosets. -/
@[expose] def fixedPointsEquiv (K : Subgroup G) :
    MulAction.fixedPoints K (DiscreteOrbit G H) ≃ MulAction.fixedPoints K (G ⧸ H) where
  toFun q := ⟨q.1.coset, fun k ↦ congrArg DiscreteOrbit.coset (q.2 k)⟩
  invFun q := ⟨⟨q.1⟩, fun k ↦ ext (q.2 k)⟩
  left_inv _ := Subtype.ext (ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Underlying coset of `fixedPointsEquiv K q` in `G ⧸ H`. -/
@[simp, grind =] theorem coe_fixedPointsEquiv_apply (K : Subgroup G)
    (q : MulAction.fixedPoints K (DiscreteOrbit G H)) :
    ((fixedPointsEquiv K q : MulAction.fixedPoints K (G ⧸ H)) : G ⧸ H) = q.1.coset := rfl

/-- Underlying coset of `(fixedPointsEquiv K).symm q` in `G ⧸ H`. -/
@[simp, grind =] theorem coe_fixedPointsEquiv_symm_apply (K : Subgroup G)
    (q : MulAction.fixedPoints K (G ⧸ H)) :
    ((fixedPointsEquiv K).symm q : DiscreteOrbit G H).coset = q.1 := rfl
end Basic
end DiscreteOrbit

section TopSkyscraper
variable {G : Type u} [Group G]

/-- For any proper subgroup `K ≠ ⊤`, the `G`-fixed-point set `(G ⧸ K)^⊤` is empty. -/
theorem isEmpty_fixedPoints_top_quotient_of_ne_top {K : Subgroup G} (hK : K ≠ ⊤) :
    IsEmpty (MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ K)) := by
  refine ⟨fun ⟨q, hq⟩ ↦ hK ?_⟩; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have hconj := (MulAction.mem_fixedPoints_quotient_iff ⊤ K a).mp hq
  rw [eq_top_iff]
  refine fun x _ ↦ hconj (Subgroup.mem_map.mpr ⟨a * x * a⁻¹, Subgroup.mem_top _, ?_⟩)
  simp [mul_assoc]

/-- No morphism `(⟨⊤⟩ : OrbitCat G) ⟶ K` exists in `MulAction.OrbitCat G` when `K.subgroup ≠ ⊤`. -/
theorem OrbitCat.isEmpty_hom_of_top_of_ne_top {K : OrbitCat G} (hK : K.subgroup ≠ ⊤) :
    IsEmpty ((⟨⊤⟩ : OrbitCat G) ⟶ K) :=
  (MulAction.cosetFixedPointEval ⟨⊤⟩ K).isEmpty_congr.mpr
    (isEmpty_fixedPoints_top_quotient_of_ne_top hK)
end TopSkyscraper
end MulAction

/-! ### 2. Discrete G-Space Contraction and the Bredon Dimension Axiom -/

namespace AlgebraicTopology
section DiscretePresheaf
variable (R : Type u) [CommRing R] (G : Type u) [Group G]
  (D : Type u) [TopologicalSpace D] [MulAction G D] [ContinuousConstSMul G D]

/-- The fixed-point linearization presheaf `R[D^{(-)}] : (OrbitCat G)ᵒᵖ ⥤ ModuleCat R`, sending
`op K` to `∐_{x ∈ D^K} R`. -/
@[expose] def discreteFixedPointPresheaf : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R :=
  MulAction.fixedPointFunctor G D ⋙ forget TopCat.{u} ⋙ sigmaConst.obj (ModuleCat.of R R)

/-- Object formula for `discreteFixedPointPresheaf R G D` at `K : (MulAction.OrbitCat G)ᵒᵖ`. -/
theorem discreteFixedPointPresheaf_obj (K : (MulAction.OrbitCat G)ᵒᵖ) :
    (discreteFixedPointPresheaf R G D).obj K =
      ∐ fun _ : MulAction.fixedPoints K.unop.subgroup D ↦ ModuleCat.of R R := rfl
end DiscretePresheaf

section DiscreteSpaces
variable (R : Type u) [CommRing R] (G : Type u) [Group G]
  (D : Type u) [TopologicalSpace D] [DiscreteTopology D] [MulAction G D] [ContinuousConstSMul G D]

/-- Natural isomorphism identifying `bredonChainPresheafComplex R G D` on a discrete `G`-space `D`
with `ChainComplex.alternatingConst.obj (discreteFixedPointPresheaf R G D)`. -/
def bredonChainPresheafIsoAlternatingConst :
    bredonChainPresheafComplex R G D ≅
      ChainComplex.alternatingConst.obj (discreteFixedPointPresheaf R G D) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ NatIso.ofComponents
      (fun K ↦ by
        let _ : DiscreteTopology ((MulAction.fixedPointFunctor G D).obj K) :=
          inferInstanceAs (DiscreteTopology (MulAction.fixedPoints K.unop.subgroup D))
        let isoK := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
          (ModuleCat.{u} R) (ModuleCat.of R R) ((MulAction.fixedPointFunctor G D).obj K)
        exact { hom := isoK.hom.f n, inv := isoK.inv.f n
                hom_inv_id := HomologicalComplex.congr_hom isoK.hom_inv_id n
                inv_hom_id := HomologicalComplex.congr_hom isoK.inv_hom_id n })
      (fun {K₁ K₂} u ↦ by
        let X₁ := (MulAction.fixedPointFunctor G D).obj K₁
        let X₂ := (MulAction.fixedPointFunctor G D).obj K₂
        let _ : DiscreteTopology X₁ :=
          inferInstanceAs (DiscreteTopology (MulAction.fixedPoints K₁.unop.subgroup D))
        let _ : DiscreteTopology X₂ :=
          inferInstanceAs (DiscreteTopology (MulAction.fixedPoints K₂.unop.subgroup D))
        let f : X₁ ⟶ X₂ := (MulAction.fixedPointFunctor G D).map u
        refine SSet.chainComplex_hom_ext fun σ ↦ ?_
        have hlhs : (TopCat.toSSet.obj X₁).ιChainComplex σ ≫
            (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f ≫
              (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
                (ModuleCat.{u} R) (ModuleCat.of R R) X₂).hom).f n =
            Sigma.ι (fun _ : X₂ ↦ ModuleCat.of R R) ((TopCat.toSSetIsoConst X₂).hom.app (op ⦋n⦌)
              ((TopCat.toSSet.map f).app (op ⦋n⦌) σ)) := by
          change (TopCat.toSSet.obj X₁).ιChainComplex σ ≫
              (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f n ≫
              ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
                (Functor.whiskerRight (TopCat.toSSetIsoConst X₂).hom
                  (sigmaConst.obj (ModuleCat.of R R)) ≫
                  (Functor.constComp _ _ _).hom)).f n ≫ 𝟙 _ = _
          simp only [sigmaConst_obj_obj, alternatingFaceMapComplex_obj_X, Functor.const_obj_obj,
            Functor.comp_obj, Functor.map_comp, HomologicalComplex.comp_f,
            alternatingFaceMapComplex_map_f, Functor.whiskerRight_app, sigmaConst_obj_map,
            Functor.constComp_hom_app, Category.comp_id]
          rw [SSet.ι_chainComplexMap_f_assoc]
          simp only [SSet.ιChainComplex, Sigma.ι_comp_map', Category.id_comp]
        have hrhs : (TopCat.toSSet.obj X₁).ιChainComplex σ ≫
            ((singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
              (ModuleCat.{u} R) (ModuleCat.of R R) X₁).hom ≫
              ChainComplex.alternatingConst.map ((sigmaConst.obj (ModuleCat.of R R)).map
                ((forget TopCat.{u}).map f))).f n =
            Sigma.ι (fun _ : X₂ ↦ ModuleCat.of R R)
              (f ((TopCat.toSSetIsoConst X₁).hom.app (op ⦋n⦌) σ)) := by
          change (TopCat.toSSet.obj X₁).ιChainComplex σ ≫
              (((alternatingFaceMapComplex (ModuleCat.{u} R)).map
                (Functor.whiskerRight (TopCat.toSSetIsoConst X₁).hom
                  (sigmaConst.obj (ModuleCat.of R R)) ≫
                  (Functor.constComp _ _ _).hom)).f n ≫ 𝟙 _) ≫
              (sigmaConst.obj (ModuleCat.of R R)).map ((forget TopCat.{u}).map f) = _
          simp only [sigmaConst_obj_obj, alternatingFaceMapComplex_obj_X, Functor.const_obj_obj,
            Functor.comp_obj, SSet.ιChainComplex, Functor.map_comp, HomologicalComplex.comp_f,
            alternatingFaceMapComplex_map_f, Functor.whiskerRight_app, sigmaConst_obj_map,
            Functor.constComp_hom_app, Category.comp_id, Sigma.ι_comp_map'_assoc, Category.id_comp,
            Sigma.ι_comp_map']; rfl
        exact (hlhs.trans rfl).trans hrhs.symm))
    (fun i j hij ↦ NatTrans.ext <| funext fun K ↦ by
      let _ : DiscreteTopology ((MulAction.fixedPointFunctor G D).obj K) :=
        inferInstanceAs (DiscreteTopology (MulAction.fixedPoints K.unop.subgroup D))
      have hcomm := (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
        (ModuleCat.{u} R) (ModuleCat.of R R) ((MulAction.fixedPointFunctor G D).obj K)).hom.comm i j
      refine Eq.trans ?_ hcomm
      dsimp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, ChainComplex.alternatingConst,
        HomologicalComplex.alternatingConst]
      by_cases hi : Even i <;> simp only [hij, hi, ↓reduceDIte] <;> rfl)

/-- Chain homotopy equivalence contracting `bredonChainPresheafComplex R G D` onto
`discreteFixedPointPresheaf R G D` placed in degree `0`. -/
def bredonDiscreteChainHomotopyEquiv :
    HomotopyEquiv (bredonChainPresheafComplex R G D)
      ((ChainComplex.single₀ _).obj (discreteFixedPointPresheaf R G D)) :=
  (HomotopyEquiv.ofIso (bredonChainPresheafIsoAlternatingConst R G D)).trans
    (ChainComplex.alternatingConstHomotopyEquiv (discreteFixedPointPresheaf R G D))

/-- Cochain homotopy equivalence contracting `bredonCochainComplex R G D M` onto
`Hom(R[D^{(-)}], M)` placed in degree `0`. -/
def bredonDiscreteCochainHomotopyEquiv (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    HomotopyEquiv (bredonCochainComplex R G D M)
      ((CochainComplex.single₀ (ModuleCat.{u} R)).obj
        (ModuleCat.of R (discreteFixedPointPresheaf R G D ⟶ M))) :=
  ((bredonDiscreteChainHomotopyEquiv R G D).linearYonedaFunctorMap R M).symm.trans
    (HomotopyEquiv.ofIso (TauCeti.ChainComplex.linearYonedaObjSingle₀Iso R
      (discreteFixedPointPresheaf R G D) M))

/-- Degree-zero Bredon cohomology isomorphism `H^0_G(D; M) ≅ Hom(R[D^{(-)}], M)` in `ModuleCat R`
for a discrete `G`-space `D`. -/
def bredonCohomologyZeroDiscreteIso (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    bredonCohomology R G D M 0 ≅ ModuleCat.of R (discreteFixedPointPresheaf R G D ⟶ M) :=
  (bredonDiscreteCochainHomotopyEquiv R G D M).toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _

/-- Degree-zero `R`-linear isomorphism `H^0_G(D; M) ≃ₗ[R] (discreteFixedPointPresheaf R G D ⟶ M)`
for a discrete `G`-space `D`. -/
def bredonCohomologyZeroDiscreteEquiv (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    bredonCohomology R G D M 0 ≃ₗ[R] (discreteFixedPointPresheaf R G D ⟶ M) :=
  (bredonCohomologyZeroDiscreteIso R G D M).toLinearEquiv

/-- Vanishing `H^{n+1}_G(D; M) = 0` in all positive degrees on a discrete `G`-space `D`. -/
theorem isZero_bredonCohomology_succ_discrete
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    IsZero (bredonCohomology R G D M (n + 1)) :=
  (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℕ) 0 _ (n + 1)
    (Nat.succ_ne_zero n)).of_iso
    ((bredonDiscreteCochainHomotopyEquiv R G D M).toHomologyIso (n + 1))
end DiscreteSpaces

section DimensionAxiom
variable (R : Type u) [CommRing R] (G : Type u) [Group G] (H : Subgroup G)

/-- Natural isomorphism between `freeOrbitPresheaf R ⟨H⟩` and
`discreteFixedPointPresheaf R G (DiscreteOrbit G H)` induced by `MulAction.cosetFixedPointEval`. -/
def freeOrbitPresheafIsoDiscreteOrbit :
    freeOrbitPresheaf R (⟨H⟩ : MulAction.OrbitCat G) ≅
      discreteFixedPointPresheaf R G (MulAction.DiscreteOrbit G H) :=
  NatIso.ofComponents
    (fun K ↦
      let eK : (K.unop ⟶ ⟨H⟩) ≃ (forget TopCat.{u}).obj
          ((MulAction.fixedPointFunctor G (MulAction.DiscreteOrbit G H)).obj K) :=
        (MulAction.cosetFixedPointEval K.unop ⟨H⟩).trans
          (MulAction.DiscreteOrbit.fixedPointsEquiv K.unop.subgroup).symm
      { hom := Sigma.map' eK fun _ ↦ 𝟙 (ModuleCat.of R R)
        inv := Sigma.map' eK.symm fun _ ↦ 𝟙 (ModuleCat.of R R)
        hom_inv_id := Limits.Sigma.hom_ext _ _ fun f ↦ by
          change Sigma.ι (fun _ : K.unop ⟶ ⟨H⟩ ↦ ModuleCat.of R R) f ≫ Sigma.map' eK _ ≫
              Sigma.map' eK.symm _ = Sigma.ι (fun _ : K.unop ⟶ ⟨H⟩ ↦ ModuleCat.of R R) f ≫ 𝟙 _
          rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_map', Category.id_comp,
            Category.comp_id, eK.symm_apply_apply]
        inv_hom_id := Limits.Sigma.hom_ext _ _ fun q ↦ by
          let gK := fun _ : (forget TopCat.{u}).obj
            ((MulAction.fixedPointFunctor G (MulAction.DiscreteOrbit G H)).obj K) ↦
            ModuleCat.of R R
          change Sigma.ι gK q ≫ Sigma.map' eK.symm _ ≫ Sigma.map' eK _ = Sigma.ι gK q ≫ 𝟙 _
          rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_map', Category.id_comp,
            Category.comp_id, eK.apply_symm_apply] })
    fun {K₁ K₂} u ↦ Limits.Sigma.hom_ext _ _ fun f ↦ by
      have hnat : (MulAction.DiscreteOrbit.fixedPointsEquiv (G := G) (H := H) K₂.unop.subgroup).symm
          (MulAction.cosetFixedPointEval K₂.unop ⟨H⟩ (u.unop ≫ f)) =
        MulAction.OrbitCat.fixedPointsMap (MulAction.DiscreteOrbit G H) u.unop
          ((MulAction.DiscreteOrbit.fixedPointsEquiv (G := G) (H := H) K₁.unop.subgroup).symm
            (MulAction.cosetFixedPointEval K₁.unop ⟨H⟩ f)) := by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (u.unop ((1 : G) : G ⧸ K₂.unop.subgroup))
        refine Subtype.ext (MulAction.DiscreteOrbit.ext ?_)
        let x₁ := (MulAction.DiscreteOrbit.fixedPointsEquiv (G := G) (H := H)
          K₁.unop.subgroup).symm (MulAction.cosetFixedPointEval K₁.unop ⟨H⟩ f)
        have hl : ((MulAction.DiscreteOrbit.fixedPointsEquiv (G := G) (H := H)
            K₂.unop.subgroup).symm (MulAction.cosetFixedPointEval K₂.unop ⟨H⟩ (u.unop ≫ f)) :
            MulAction.DiscreteOrbit G H).coset = f (u.unop ((1 : G) : G ⧸ K₂.unop.subgroup)) := rfl
        have hr : (MulAction.OrbitCat.fixedPointsMap (MulAction.DiscreteOrbit G H) u.unop x₁ :
            MulAction.DiscreteOrbit G H).coset = (MulAction.OrbitCat.cosetSmulVal
              (u.unop ((1 : G) : G ⧸ K₂.unop.subgroup)) x₁).coset := rfl
        rw [hl, hr, ← hg, MulAction.OrbitCat.cosetSmulVal_mk, MulAction.DiscreteOrbit.smul_coset,
          MulAction.DiscreteOrbit.coe_fixedPointsEquiv_symm_apply,
          MulAction.coe_cosetFixedPointEval_apply]
        have hc : (g : G ⧸ K₁.unop.subgroup) = g • ((1 : G) : G ⧸ K₁.unop.subgroup) := by
          change (g : G ⧸ K₁.unop.subgroup) = ((g * 1 : G) : G ⧸ K₁.unop.subgroup); rw [mul_one]
        rw [hc, map_smul]
      dsimp only [discreteFixedPointPresheaf, NatIso.ofComponents_hom_app, Functor.comp_map,
        sigmaConst_obj_map]
      refine (freeOrbitPresheafι_map_assoc R u f _).trans ?_
      change Sigma.ι (fun _ : K₂.unop ⟶ ⟨H⟩ ↦ ModuleCat.of R R) (u.unop ≫ f) ≫ _ =
        Sigma.ι (fun _ : K₁.unop ⟶ ⟨H⟩ ↦ ModuleCat.of R R) f ≫ _ ≫ _
      simp only [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_map']
      exact congrArg (Sigma.ι (fun _ : (forget TopCat.{u}).obj
        ((MulAction.fixedPointFunctor G (MulAction.DiscreteOrbit G H)).obj K₂) ↦
        ModuleCat.of R R)) hnat

/-- **Bredon Dimension Axiom** (degree zero, `ModuleCat R` isomorphism): for every subgroup
`H ≤ G` and contravariant Bredon coefficient system `M`, `H^0_G(G ⧸ H; M) ≅ M(H)`. -/
def bredonCohomologyZeroOrbitIso (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    bredonCohomology R G (MulAction.DiscreteOrbit G H) M 0 ≅ M.obj (op ⟨H⟩) :=
  LinearEquiv.toModuleIso
    ((bredonCohomologyZeroDiscreteEquiv R G (MulAction.DiscreteOrbit G H) M).trans
      (({ toFun := fun η ↦ (freeOrbitPresheafIsoDiscreteOrbit R G H).hom ≫ η
          map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun r η ↦ by rw [Linear.comp_smul, RingHom.id_apply]
          invFun := fun η ↦ (freeOrbitPresheafIsoDiscreteOrbit R G H).inv ≫ η
          left_inv := fun η ↦ Iso.inv_hom_id_assoc (freeOrbitPresheafIsoDiscreteOrbit R G H) η
          right_inv := fun η ↦ Iso.hom_inv_id_assoc (freeOrbitPresheafIsoDiscreteOrbit R G H) η } :
          (discreteFixedPointPresheaf R G (MulAction.DiscreteOrbit G H) ⟶ M) ≃ₗ[R]
            (freeOrbitPresheaf R ⟨H⟩ ⟶ M)).trans (orbitLinearYonedaEquiv R ⟨H⟩ M)))

/-- **Bredon Dimension Axiom** (degree zero, `R`-linear equivalence):
`H^0_G(G ⧸ H; M) ≃ₗ[R] M.obj (op ⟨H⟩)` for every subgroup `H ≤ G`. -/
def bredonCohomologyZeroOrbitEquiv (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    bredonCohomology R G (MulAction.DiscreteOrbit G H) M 0 ≃ₗ[R] M.obj (op ⟨H⟩) :=
  (bredonCohomologyZeroOrbitIso R G H M).toLinearEquiv

/-- **Bredon Dimension Axiom** (higher degrees): `H^{n+1}_G(G ⧸ H; M) = 0` for every `n : ℕ`. -/
theorem isZero_bredonCohomology_succ_orbit
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    IsZero (bredonCohomology R G (MulAction.DiscreteOrbit G H) M (n + 1)) :=
  isZero_bredonCohomology_succ_discrete R G (MulAction.DiscreteOrbit G H) M n
end DimensionAxiom

/-! ### 3. Top-Skyscraper Coefficient System Separating Homeomorphic G-Spaces -/

section SkyscraperWitnesses
variable (R : Type u) [CommRing R] (G : Type u) [Group G]

/-- The top-fixed skyscraper Bredon coefficient system `M_⊤ : (OrbitCat G)ᵒᵖ ⥤ ModuleCat R`, equal
to `R` on `⟨⊤⟩` and `PUnit` (`0`) on every proper subgroup `K.subgroup ≠ ⊤`. -/
def topSkyscraperBredonCoeff : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R :=
  let objF (K : (MulAction.OrbitCat G)ᵒᵖ) : ModuleCat.{u} R := by
    classical exact if K.unop.subgroup = ⊤ then ModuleCat.of R R else ModuleCat.of R PUnit.{u + 1}
  have hTop : ∀ {K : (MulAction.OrbitCat G)ᵒᵖ}, K.unop.subgroup = ⊤ → objF K = ModuleCat.of R R :=
    fun hK ↦ by dsimp only [objF]; simp only [hK, ↓reduceIte]
  let mapF {K₁ K₂ : (MulAction.OrbitCat G)ᵒᵖ} (_u : K₁ ⟶ K₂) : objF K₁ ⟶ objF K₂ := by
    classical
    exact if h : K₁.unop.subgroup = ⊤ ∧ K₂.unop.subgroup = ⊤ then
      eqToHom (hTop h.1) ≫ eqToHom (hTop h.2).symm
    else 0
  { obj := objF, map := mapF
    map_id := fun K ↦ by
      dsimp only [mapF]
      by_cases h : K.unop.subgroup = ⊤
      · simp only [h, and_self, ↓reduceDIte, eqToHom_trans, eqToHom_refl]
      · have hne : ¬ (K.unop.subgroup = ⊤ ∧ K.unop.subgroup = ⊤) := fun ha ↦ h ha.1
        simp only [hne, ↓reduceDIte]
        have hz : IsZero (objF K) := by
          have heq : objF K = ModuleCat.of R PUnit.{u + 1} := by
            dsimp only [objF]; simp only [h, ↓reduceIte]
          rw [heq, IsZero.iff_id_eq_zero]
          exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        exact hz.eq_of_src _ _
    map_comp := fun {K₁ K₂ K₃} u v ↦ by
      dsimp only [mapF]
      by_cases h₁ : K₁.unop.subgroup = ⊤
      · by_cases h₂ : K₂.unop.subgroup = ⊤
        · by_cases h₃ : K₃.unop.subgroup = ⊤
          · simp only [h₁, h₂, h₃, and_self, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp]
          · simp only [h₁, h₂, h₃, and_self, and_false, ↓reduceDIte]; rw [Limits.comp_zero]
        · by_cases h₃ : K₃.unop.subgroup = ⊤
          · exact ((MulAction.OrbitCat.isEmpty_hom_of_top_of_ne_top h₂).false
              (MulAction.OrbitCat.ext h₃ ▸ v.unop)).elim
          · simp only [h₁, h₂, h₃, and_false, ↓reduceDIte]; rw [Limits.zero_comp]
      · simp only [h₁, false_and, ↓reduceDIte]; rw [Limits.zero_comp] }

/-- On the improper subgroup `⟨⊤⟩`, `topSkyscraperBredonCoeff R G` evaluates to `R`. -/
theorem topSkyscraperBredonCoeff_obj_top :
    (topSkyscraperBredonCoeff R G).obj (op ⟨⊤⟩) = ModuleCat.of R R := by
  dsimp only [topSkyscraperBredonCoeff]; simp only [↓reduceIte]

private lemma topSkyscraperBredonCoeff_obj_of_eq_top {K : (MulAction.OrbitCat G)ᵒᵖ}
    (hK : K.unop.subgroup = ⊤) : (topSkyscraperBredonCoeff R G).obj K = ModuleCat.of R R := by
  dsimp only [topSkyscraperBredonCoeff]; simp only [hK, ↓reduceIte]

private lemma topSkyscraperBredonCoeff_map_of_top {K₁ K₂ : (MulAction.OrbitCat G)ᵒᵖ} (u : K₁ ⟶ K₂)
    (h₁ : K₁.unop.subgroup = ⊤) (h₂ : K₂.unop.subgroup = ⊤) :
    (topSkyscraperBredonCoeff R G).map u =
      eqToHom (topSkyscraperBredonCoeff_obj_of_eq_top R G h₁) ≫
        eqToHom (topSkyscraperBredonCoeff_obj_of_eq_top R G h₂).symm := by
  dsimp only [topSkyscraperBredonCoeff]; simp only [h₁, h₂, and_self, ↓reduceDIte]

/-- On every proper subgroup `K.subgroup ≠ ⊤`, `topSkyscraperBredonCoeff R G` evaluates to a zero
object in `ModuleCat R`. -/
theorem isZero_topSkyscraperBredonCoeff_obj_of_ne_top {K : MulAction.OrbitCat G}
    (hK : K.subgroup ≠ ⊤) : IsZero ((topSkyscraperBredonCoeff R G).obj (op K)) := by
  have heq : (topSkyscraperBredonCoeff R G).obj (op K) = ModuleCat.of R PUnit.{u + 1} := by
    dsimp only [topSkyscraperBredonCoeff]; simp only [hK, ↓reduceIte]
  rw [heq, IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- For `[Nontrivial R]`, `H^0_G(G ⧸ ⊤; M_⊤)` is nontrivial. -/
theorem nontrivial_bredonCohomology_zero_orbit_top [Nontrivial R] :
    Nontrivial (bredonCohomology R G (MulAction.DiscreteOrbit G ⊤)
      (topSkyscraperBredonCoeff R G) 0) := by
  have heq := topSkyscraperBredonCoeff_obj_top R G
  let e := bredonCohomologyZeroOrbitEquiv R G ⊤ (topSkyscraperBredonCoeff R G)
  have _ : Nontrivial ((topSkyscraperBredonCoeff R G).obj (op ⟨⊤⟩)) := by rw [heq]; infer_instance
  exact e.symm.injective.nontrivial

/-- For `[Nontrivial G]`, `H^0_G(G ⧸ ⊥; M_⊤)` is a zero object in `ModuleCat R`. -/
theorem isZero_bredonCohomology_zero_orbit_bot [Nontrivial G] :
    IsZero (bredonCohomology R G (MulAction.DiscreteOrbit G ⊥)
      (topSkyscraperBredonCoeff R G) 0) :=
  (isZero_topSkyscraperBredonCoeff_obj_of_ne_top R G (K := ⟨⊥⟩) bot_ne_top).of_iso
    (bredonCohomologyZeroOrbitIso R G ⊥ (topSkyscraperBredonCoeff R G))
end SkyscraperWitnesses

section ConcreteSeparation

/-- Separating witness: on `G = Multiplicative (ZMod 2)` and `R = ℤ`, there exist two discrete
two-point `G`-spaces whose underlying topological spaces are homeomorphic (`D₁ ≃ₜ D₂`) while
`H^0_G(D₁; M_⊤)` is nontrivial and `H^0_G(D₂; M_⊤)` is zero. -/
theorem exists_homeomorph_nontrivial_and_isZero_bredonCohomology :
    ∃ (D₁ D₂ : Type) (_ : TopologicalSpace D₁) (_ : TopologicalSpace D₂)
      (_ : DiscreteTopology D₁) (_ : DiscreteTopology D₂)
      (_ : MulAction (Multiplicative (ZMod 2)) D₁)
      (_ : MulAction (Multiplicative (ZMod 2)) D₂)
      (_ : ContinuousConstSMul (Multiplicative (ZMod 2)) D₁)
      (_ : ContinuousConstSMul (Multiplicative (ZMod 2)) D₂),
      Nonempty (D₁ ≃ₜ D₂) ∧
      Nontrivial (bredonCohomology ℤ (Multiplicative (ZMod 2)) D₁
        (topSkyscraperBredonCoeff ℤ (Multiplicative (ZMod 2))) 0) ∧
      IsZero (bredonCohomology ℤ (Multiplicative (ZMod 2)) D₂
        (topSkyscraperBredonCoeff ℤ (Multiplicative (ZMod 2))) 0) := by
  let G₂ := Multiplicative (ZMod 2)
  let actBool : MulAction G₂ Bool :=
    { smul := fun _ b ↦ b, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : MulAction G₂ Bool := actBool
  let csmulBool : ContinuousConstSMul G₂ Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let _ : ContinuousConstSMul G₂ Bool := csmulBool
  let D₂ := MulAction.DiscreteOrbit G₂ (⊥ : Subgroup G₂)
  let _ : Fintype (G₂ ⧸ (⊥ : Subgroup G₂)) := Fintype.ofFinite _
  let eCoset : D₂ ≃ (G₂ ⧸ (⊥ : Subgroup G₂)) :=
    ⟨MulAction.DiscreteOrbit.coset, MulAction.DiscreteOrbit.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype D₂ := Fintype.ofEquiv _ eCoset.symm
  have hcardEq : Fintype.card Bool = Fintype.card D₂ := by
    have hbot := Subgroup.card_eq_card_quotient_mul_card_subgroup (⊥ : Subgroup G₂)
    have hG₂ : Nat.card G₂ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
    rw [hG₂, Subgroup.card_bot, mul_one, Nat.card_eq_fintype_card] at hbot
    rw [Fintype.card_congr eCoset, ← hbot]; rfl
  let eHomeo : Bool ≃ₜ D₂ := { Fintype.equivOfCardEq hcardEq with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  have hnt₁ : Nontrivial (bredonCohomology ℤ G₂ Bool (topSkyscraperBredonCoeff ℤ G₂) 0) := by
    let P := discreteFixedPointPresheaf ℤ G₂ Bool
    let M := topSkyscraperBredonCoeff ℤ G₂
    let augApp (K : (MulAction.OrbitCat G₂)ᵒᵖ) : P.obj K ⟶ M.obj K := by
      classical
      exact if hK : K.unop.subgroup = ⊤ then
        Sigma.desc fun _ : (forget TopCat.{0}).obj ((MulAction.fixedPointFunctor G₂ Bool).obj K) ↦
          eqToHom (topSkyscraperBredonCoeff_obj_of_eq_top ℤ G₂ hK).symm
      else 0
    let aug : P ⟶ M :=
      { app := augApp
        naturality := fun {K₁ K₂} u ↦ by
          dsimp only [augApp]
          by_cases h₁ : K₁.unop.subgroup = ⊤
          · by_cases h₂ : K₂.unop.subgroup = ⊤
            · simp only [h₁, h₂, ↓reduceDIte]; rw [topSkyscraperBredonCoeff_map_of_top ℤ G₂ u h₁ h₂]
              refine Limits.Sigma.hom_ext _ _ fun _ ↦ ?_
              dsimp only [P, discreteFixedPointPresheaf, Functor.comp_map, sigmaConst_obj_map]
              rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_desc,
                Sigma.ι_comp_desc_assoc]
              simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            · simp only [h₁, h₂, ↓reduceDIte]; rw [Limits.comp_zero]
              exact (isZero_topSkyscraperBredonCoeff_obj_of_ne_top ℤ G₂ h₂).eq_of_tgt _ _
          · by_cases h₂ : K₂.unop.subgroup = ⊤
            · exact ((MulAction.OrbitCat.isEmpty_hom_of_top_of_ne_top h₁).false
                (MulAction.OrbitCat.ext h₂ ▸ u.unop)).elim
            · simp only [h₁, h₂, ↓reduceDIte]; rw [Limits.comp_zero, Limits.zero_comp] }
    have _ : Nontrivial (P ⟶ M) := by
      refine ⟨⟨0, aug, fun h0η ↦ ?_⟩⟩
      let b₀ : (forget TopCat.{0}).obj ((MulAction.fixedPointFunctor G₂ Bool).obj (op ⟨⊤⟩)) :=
        ⟨false, fun _ ↦ rfl⟩
      have htop := topSkyscraperBredonCoeff_obj_top ℤ G₂
      let ι₀ : ModuleCat.of ℤ ℤ ⟶ P.obj (op ⟨⊤⟩) :=
        Sigma.ι (fun _ : (forget TopCat.{0}).obj
          ((MulAction.fixedPointFunctor G₂ Bool).obj (op ⟨⊤⟩)) ↦ ModuleCat.of ℤ ℤ) b₀
      have hcomp := congrArg (fun ν : P ⟶ M ↦ ι₀ ≫ ν.app (op ⟨⊤⟩) ≫ eqToHom htop) h0η
      have hlhs : ι₀ ≫ (0 : P ⟶ M).app (op ⟨⊤⟩) ≫ eqToHom htop = 0 := by
        rw [NatTrans.app_zero, Limits.zero_comp, Limits.comp_zero]
      have hrhs : ι₀ ≫ aug.app (op ⟨⊤⟩) ≫ eqToHom htop = 𝟙 (ModuleCat.of ℤ ℤ) := by
        change Sigma.ι (fun _ : (forget TopCat.{0}).obj
            ((MulAction.fixedPointFunctor G₂ Bool).obj (op ⟨⊤⟩)) ↦ ModuleCat.of ℤ ℤ) b₀ ≫
          augApp (op ⟨⊤⟩) ≫ eqToHom htop = 𝟙 (ModuleCat.of ℤ ℤ)
        dsimp only [augApp]; simp only [↓reduceDIte]
        rw [Sigma.ι_comp_desc_assoc, eqToHom_trans, eqToHom_refl]
      rw [hlhs, hrhs] at hcomp
      exact zero_ne_one (ConcreteCategory.congr_hom hcomp (1 : ℤ))
    exact (bredonCohomologyZeroDiscreteEquiv ℤ G₂ Bool M).symm.injective.nontrivial
  exact ⟨Bool, D₂, inferInstance, inferInstance, inferInstance, inferInstance,
    actBool, inferInstance, csmulBool, inferInstance,
    ⟨eHomeo⟩, hnt₁, isZero_bredonCohomology_zero_orbit_bot ℤ G₂⟩
end ConcreteSeparation
end AlgebraicTopology
