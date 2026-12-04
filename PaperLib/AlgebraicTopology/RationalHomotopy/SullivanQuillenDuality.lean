module

public import PaperLib.AlgebraicTopology.RationalHomotopy.EllipticSpace
public import PaperLib.AlgebraicTopology.RationalHomotopy.PolynomialDeRham
public import PaperLib.AlgebraicTopology.RationalHomotopy.PolynomialPoincare
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereHomotopy
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereProjectiveModels
public import PaperLib.AlgebraicTopology.RationalHomotopy.CochainCdga
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import PaperLib.AlgebraicTopology.RationalHomotopy.WhiteheadSerre
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology

/-!
# Topological Polynomial de Rham Forms, Intrinsic Formality, and Sharpness Witnesses

This module develops Sullivan's contravariant polynomial de Rham CDGA $A_{\mathrm{PL}}(X)$ on
topological spaces together with singular cohomology cup-product comparisons, intrinsic formality of
even spheres, and hypothesis-sharpness witnesses under standard Lean axioms, following D. Sullivan
(*Publ. Math. Inst. Hautes Études Sci.* 47 (1977), 269–331) and Y. Félix, S. Halperin, and
J.-C. Thomas (*Rational Homotopy Theory*, Graduate Texts in Mathematics, vol. 205, Springer, 2001,
Chapters 10 and 12):

1. **Topological $A_{\mathrm{PL}}(X)$ and singular cohomology cup-product interface**:
   `RationalHomotopy.spaceAplForms`, `RationalHomotopy.spaceAplFormsMap`,
   `RationalHomotopy.singularCohomologyMod`, `RationalHomotopy.singularCupProduct`,
   `RationalHomotopy.singularCupUnit`, and `RationalHomotopy.IsSingularCohomologyRingIso`.
2. **Theorems proved under standard Lean axioms**:
   * *One-point base case*: `RationalHomotopy.spaceAplForms_point_quasiIso` and
     `RationalHomotopy.point_aplForms_singularCohomologyRingIso` prove unconditionally over any
     commutative ring `K` that on a one-point space `[Unique X]`, `groundToCdga (spaceAplForms K X)`
     is an isomorphism of CDGAs and $H^*(A_{\mathrm{PL}}(X); K) \cong H^*(X; K)$ as unital graded
     algebras.
   * *Intrinsic formality of even-sphere cohomology CDGAs*:
     `RationalHomotopy.evenSphere_intrinsicFormality` proves unconditionally over any field `K` of
     characteristic zero that every cochain CDGA `B` whose cohomology has dimension `1` in degrees
     `0` and `2k` ($k \ge 1$) and `0` elsewhere admits a direct quasi-isomorphism from
     `evenSphereMinimalAlgebra K k hk`.
   * *Sharpness of simple connectedness on $\mathbb{RP}^2$*:
     `RationalHomotopy.realProjectiveTwo_not_simplyConnected_sharpness` proves under standard Lean
     axioms that $\mathbb{RP}^2$ is path-connected with finite rational homology and vanishing
     positive rational singular cohomology, yet has $\beta^\pi_2(\mathbb{RP}^2) = 1$ and
     $\beta^\pi_3(\mathbb{RP}^2) = 1$, refuting Sullivan/Quillen homotopy-rank recovery when
     `SimplyConnectedSpace` is omitted.

## Main declarations

* `RationalHomotopy.spaceAplForms`, `RationalHomotopy.spaceAplFormsMap`,
  `RationalHomotopy.singularCohomologyMod`, `RationalHomotopy.singularCupProduct`,
  `RationalHomotopy.singularCupUnit`, `RationalHomotopy.IsSingularCohomologyRingIso`.
* `RationalHomotopy.spaceAplForms_point_quasiIso`,
  `RationalHomotopy.point_aplForms_singularCohomologyRingIso`,
  `RationalHomotopy.evenSphere_intrinsicFormality`,
  `RationalHomotopy.realProjectiveTwo_not_simplyConnected_sharpness`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicTopology
open scoped Simplicial DirectSum TensorProduct Topology Topology.Homotopy

namespace RationalHomotopy

universe u

/-! ### 1. Topological $A_{\mathrm{PL}}(X)$ and Singular Cup-Product Algebra Interface -/

/-- Sullivan's cochain CDGA $A_{\mathrm{PL}}(X) = A_{\mathrm{PL}}(\mathrm{Sing}(X))$ of polynomial
piecewise-linear differential forms on a topological space `X`. -/
def spaceAplForms (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X] : CochainCDGA K :=
  aplForms K (TopCat.toSSet.obj (TopCat.of X))

@[simp, grind =]
theorem spaceAplForms_def (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X] :
    spaceAplForms K X = aplForms K (TopCat.toSSet.obj (TopCat.of X)) := rfl

/-- Contravariant CDGA pullback $f^* : A_{\mathrm{PL}}(Y) \to A_{\mathrm{PL}}(X)$ induced by a
continuous map `f : C(X, Y)`. -/
def spaceAplFormsMap (K : Type u) [CommRing K] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (spaceAplForms K Y).Hom (spaceAplForms K X) :=
  aplFormsMap K (TopCat.toSSet.map (TopCat.ofHom f))

@[simp]
theorem spaceAplFormsMap_id (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X] :
    spaceAplFormsMap K (ContinuousMap.id X) = TauCeti.DGAlgHom.id (spaceAplForms K X).isDG := by
  rw [spaceAplFormsMap, TopCat.ofHom_id, CategoryTheory.Functor.map_id, aplFormsMap_id]
  rfl

theorem spaceAplFormsMap_comp (K : Type u) [CommRing K] {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    spaceAplFormsMap K (g.comp f) = (spaceAplFormsMap K f).comp (spaceAplFormsMap K g) := by
  rw [spaceAplFormsMap, TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, aplFormsMap_comp]
  rfl

/-- Singular cohomology `K`-module $H^n(X; K)$ of a topological space `X` with coefficients in
`𝟙_ (ModuleCat.{u} K)`. -/
abbrev singularCohomologyMod (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X]
    (n : ℕ) : ModuleCat.{u} K :=
  (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} K)) K (𝟙_ (ModuleCat.{u} K)) n

/-- Alexander–Whitney singular cup product $H^p(X; K) \to_K H^q(X; K) \to_K H^{p+q}(X; K)$. -/
def singularCupProduct (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X]
    (p q n : ℕ) (h : p + q = n) :
    singularCohomologyMod K X p →ₗ[K] singularCohomologyMod K X q →ₗ[K]
      singularCohomologyMod K X n :=
  (TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
    (λ_ (𝟙_ (ModuleCat.{u} K))).hom p q n h

/-- Unit cohomology class $1 \in H^0(X; K)$ represented by the constant $0$-cocycle. -/
def singularCupUnit (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X] :
    singularCohomologyMod K X 0 :=
  ((TopCat.of X).singularCochainComplex (𝟙_ (ModuleCat.{u} K)) K
    (𝟙_ (ModuleCat.{u} K))).homologyπ 0
    ((TopCat.of X).constSingularCocycle K (𝟙 (𝟙_ (ModuleCat.{u} K))))

@[simp]
theorem singularCupProduct_unit_left (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X]
    {q : ℕ} (h : 0 + q = q) (b : singularCohomologyMod K X q) :
    singularCupProduct K X 0 q q h (singularCupUnit K X) b = b :=
  TopCat.singularCup_constSingularCocycle_left (TopCat.of X) K
    (η := 𝟙 (𝟙_ (ModuleCat.{u} K))) rfl (by simp) h b

@[simp]
theorem singularCupProduct_unit_right (K : Type u) [CommRing K] (X : Type u) [TopologicalSpace X]
    {p : ℕ} (h : p + 0 = p) (a : singularCohomologyMod K X p) :
    singularCupProduct K X p 0 p h a (singularCupUnit K X) = a := by
  have hinv : (λ_ (𝟙_ (ModuleCat.{u} K))).inv = (ρ_ (𝟙_ (ModuleCat.{u} K))).inv := by
    apply (Iso.cancel_iso_hom_left (λ_ (𝟙_ (ModuleCat.{u} K))) _ _).mp
    rw [Iso.hom_inv_id, CategoryTheory.MonoidalCategory.unitors_equal, Iso.hom_inv_id]
  have hu : (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫ (𝟙_ (ModuleCat.{u} K)) ◁ 𝟙 (𝟙_ (ModuleCat.{u} K)) =
      (ρ_ (𝟙_ (ModuleCat.{u} K))).inv ≫ (𝟙_ (ModuleCat.{u} K)) ◁ 𝟙 (𝟙_ (ModuleCat.{u} K)) := by
    rw [hinv]
  have hμ : (𝟙_ (ModuleCat.{u} K)) ◁ 𝟙 (𝟙_ (ModuleCat.{u} K)) ≫ (λ_ (𝟙_ (ModuleCat.{u} K))).hom =
      (ρ_ (𝟙_ (ModuleCat.{u} K))).hom := by
    simp [CategoryTheory.MonoidalCategory.unitors_equal]
  exact TopCat.singularCup_constSingularCocycle_right (TopCat.of X) K hu hμ h a

/-- Unit cohomology class $1 \in H^0(A)$ of a cochain CDGA `A`. -/
def cohomologyOne {K : Type u} [CommRing K] (A : CochainCDGA K) : cohomology A 0 :=
  unitCohomologyZero A 1

/-- Bilinear graded multiplication $H^p(A) \to_K H^q(A) \to_K H^{p+q}(A)$ on `cohomology A`. -/
def cohomologyMul {K : Type u} [CommRing K] (A : CochainCDGA K) (p q n : ℕ) (h : p + q = n) :
    cohomology A p →ₗ[K] cohomology A q →ₗ[K] cohomology A n where
  toFun a :=
    { toFun := fun b ↦
        ⟨a.1 * b.1, by
          have hdeg : (p : ℤ) + (q : ℤ) = (n : ℤ) := by exact_mod_cast h
          exact hdeg ▸ SetLike.mul_mem_graded a.2 b.2⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (mul_add a.1 b₁.1 b₂.1)
      map_smul' := fun r b ↦ Subtype.ext (mul_smul_comm r a.1 b.1) }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ Subtype.ext (add_mul a₁.1 a₂.1 b.1)
  map_smul' r a := LinearMap.ext fun b ↦ Subtype.ext (smul_mul_assoc r a.1 b.1)

@[simp]
theorem cohomologyMul_one_left {K : Type u} [CommRing K] (A : CochainCDGA K)
    {q : ℕ} (h : 0 + q = q) (b : cohomology A q) :
    cohomologyMul A 0 q q h (cohomologyOne A) b = b := by
  apply Subtype.ext
  have h1 : (cohomologyOne A).1 = 1 := by
    change Ideal.Quotient.mk A.isDG.boundaries.asIdeal
      ⟨algebraMap K A.Carrier 1, _⟩ = 1
    have hmap1 : (⟨algebraMap K A.Carrier 1, A.isDG.mem_cycles.mpr (A.isDG.map_algebraMap 1)⟩ :
        A.isDG.cycles) = 1 := Subtype.ext (map_one (algebraMap K A.Carrier))
    rw [hmap1, map_one]
  change (cohomologyOne A).1 * b.1 = b.1
  rw [h1, one_mul]

/-- Predicate asserting that a degreewise `K`-linear equivalence
`e : ∀ n : ℕ, cohomology A n ≃ₗ[K] singularCohomologyMod K X n` preserves the multiplicative unit
and graded multiplication (`cohomologyMul` vs `singularCupProduct`). -/
def IsSingularCohomologyRingIso {K : Type u} [CommRing K] (A : CochainCDGA K)
    (X : Type u) [TopologicalSpace X]
    (e : ∀ n : ℕ, cohomology A n ≃ₗ[K] singularCohomologyMod K X n) : Prop :=
  e 0 (cohomologyOne A) = singularCupUnit K X ∧
    ∀ (p q n : ℕ) (h : p + q = n) (a : cohomology A p) (b : cohomology A q),
      e n (cohomologyMul A p q n h a b) = singularCupProduct K X p q n h (e p a) (e q b)

@[simp, grind =]
theorem isSingularCohomologyRingIso_iff {K : Type u} [CommRing K] (A : CochainCDGA K)
    (X : Type u) [TopologicalSpace X]
    (e : ∀ n : ℕ, cohomology A n ≃ₗ[K] singularCohomologyMod K X n) :
    IsSingularCohomologyRingIso A X e ↔
      e 0 (cohomologyOne A) = singularCupUnit K X ∧
        ∀ (p q n : ℕ) (h : p + q = n) (a : cohomology A p) (b : cohomology A q),
          e n (cohomologyMul A p q n h a b) = singularCupProduct K X p q n h (e p a) (e q b) :=
  Iff.rfl

/-! ### 2. Unmarked Base-Case, Intrinsic Formality, and Sharpness Theorems -/

private theorem aplSimplexZero_eq_algebraMap {K : Type u} [CommRing K]
    (a : (aplSimplex K 0).Carrier) :
    a = algebraMap K (aplSimplex K 0).Carrier (aplOriginAug K 0 a) := by
  let S₀ := TauCeti.SignedSym (aplCoordGrading K 0)
  let aug₀ : S₀ →ₐ[K] K := (aplOriginAug K 0).toGradedAlgHom.toAlgHom
  change (a : S₀) = algebraMap K S₀ (aug₀ a)
  have hid : (Algebra.ofId K S₀).comp aug₀ = AlgHom.id K S₀ :=
    TauCeti.SignedSym.hom_ext (aplCoordGrading K 0) fun z ↦ by
      have hz0 : z = 0 := Subsingleton.elim z 0
      rw [hz0, map_zero, map_zero, map_zero]
  exact (AlgHom.congr_fun hid a).symm

/-- **One-point base case for $A_{\mathrm{PL}}(X)$** (proved under standard Lean axioms over any
commutative ring `K`): on a one-point topological space `[Unique X]`, the unit morphism
`groundToCdga (spaceAplForms K X) : groundCdga K → spaceAplForms K X` is an isomorphism on cochains
and hence a CDGA quasi-isomorphism. -/
theorem spaceAplForms_point_quasiIso (K : Type u) [CommRing K] (X : Type u)
    [TopologicalSpace X] [Unique X] :
    IsQuasiIso (groundToCdga (spaceAplForms K X)) := by
  let Y : SSet.{u} := TopCat.toSSet.obj (TopCat.of X)
  have huniq : ∀ n : ℕ, Subsingleton (Y _⦋n⦌) := fun n ↦
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).subsingleton_congr.mpr
      ⟨fun f g ↦ ContinuousMap.ext fun y ↦ Subsingleton.elim (f y) (g y)⟩
  let σ₀ : Y _⦋0⦌ := (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)).symm
    (ContinuousMap.const _ default)
  let aug₀Alg : (aplSimplex K 0).Carrier →ₐ[K] K := (aplOriginAug K 0).toGradedAlgHom.toAlgHom
  have hval_const : ∀ (ω : (spaceAplForms K X).Carrier) (n : ℕ) (σ : Y _⦋n⦌),
      ω.1 n σ = algebraMap K (aplSimplex K n).Carrier (aug₀Alg (ω.1 0 σ₀)) := by
    intro ⟨ω, hω⟩ n σ
    let evLM : AplRawCarrier K Y →ₗ[K] (aplSimplex K n).Carrier :=
      { toFun := fun ψ ↦
          ψ n σ - algebraMap K (aplSimplex K n).Carrier (aug₀Alg (ψ 0 σ₀))
        map_add' := fun ψ₁ ψ₂ ↦ by
          have hadd : (ψ₁ + ψ₂) 0 σ₀ = ψ₁ 0 σ₀ + ψ₂ 0 σ₀ := rfl
          change (ψ₁ n σ + ψ₂ n σ) -
            algebraMap K (aplSimplex K n).Carrier (aug₀Alg ((ψ₁ + ψ₂) 0 σ₀)) = _
          rw [hadd, map_add aug₀Alg, map_add (algebraMap K (aplSimplex K n).Carrier)]
          abel
        map_smul' := fun r ψ ↦ by
          dsimp only [RingHom.id_apply]
          have hsmul : (r • ψ) 0 σ₀ = r • ψ 0 σ₀ := rfl
          change r • ψ n σ -
            algebraMap K (aplSimplex K n).Carrier (aug₀Alg ((r • ψ) 0 σ₀)) = _
          rw [hsmul, map_smul aug₀Alg, smul_eq_mul,
            map_mul (algebraMap K (aplSimplex K n).Carrier),
            Algebra.smul_def, Algebra.smul_def, mul_sub] }
    have hker : (⨆ p : ℤ, aplCompatPiece K Y p) ≤ LinearMap.ker evLM :=
      iSup_le fun p ψ hψ ↦ by
        rw [LinearMap.mem_ker]
        dsimp only [evLM, LinearMap.coe_mk, AddHom.coe_mk]
        let cₙ : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
        have hσ_eq : Y.map cₙ.op σ₀ = σ := @Subsingleton.elim _ (huniq n) _ _
        have hcompat := hψ.2 cₙ σ₀
        rw [hσ_eq] at hcompat
        let r₀ : K := aug₀Alg (ψ 0 σ₀)
        have h0' : ψ 0 σ₀ = algebraMap K (aplSimplex K 0).Carrier r₀ :=
          aplSimplexZero_eq_algebraMap (ψ 0 σ₀)
        rw [← hcompat, h0']
        have hcomm : aplPullback K cₙ.toOrderHom (algebraMap K (aplSimplex K 0).Carrier r₀) =
            algebraMap K (aplSimplex K n).Carrier r₀ :=
          (aplPullback K cₙ.toOrderHom).toGradedAlgHom.toAlgHom.commutes r₀
        have haug_r : aug₀Alg (algebraMap K (aplSimplex K 0).Carrier r₀) = r₀ := by
          rw [aug₀Alg.commutes r₀, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hcomm, haug_r, sub_self]
    exact sub_eq_zero.mp (hker hω)
  let evHom : (spaceAplForms K X).Hom (groundCdga K) :=
    { toGradedAlgHom :=
        { toAlgHom :=
            { toFun := fun ω ↦ aplOriginAug K 0 (ω.1 0 σ₀)
              map_one' := (aplOriginAug K 0).toGradedAlgHom.toAlgHom.map_one
              map_mul' := fun _ _ ↦ (aplOriginAug K 0).toGradedAlgHom.toAlgHom.map_mul _ _
              map_zero' := (aplOriginAug K 0).toGradedAlgHom.toAlgHom.map_zero
              map_add' := fun _ _ ↦ (aplOriginAug K 0).toGradedAlgHom.toAlgHom.map_add _ _
              commutes' := fun r ↦ (aplOriginAug K 0).toGradedAlgHom.toAlgHom.commutes r }
          map_mem := fun {_ ω} hω ↦ (aplOriginAug K 0).toGradedAlgHom.map_mem (hω.1 0 σ₀) }
      map_d' := fun ω ↦ (aplOriginAug K 0).map_d (ω.1 0 σ₀) }
  have hleft : evHom.comp (groundToCdga (spaceAplForms K X)) =
      TauCeti.DGAlgHom.id (groundCdga K).isDG :=
    TauCeti.DGAlgHom.ext fun r ↦ by
      rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply]
      exact (aplOriginAug K 0).toGradedAlgHom.toAlgHom.commutes r
  have hright : (groundToCdga (spaceAplForms K X)).comp evHom =
      TauCeti.DGAlgHom.id (spaceAplForms K X).isDG :=
    TauCeti.DGAlgHom.ext fun ω ↦ by
      rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply]
      exact Subtype.ext <| funext fun n ↦ funext fun σ ↦ (hval_const ω n σ).symm
  intro k
  exact ⟨Function.LeftInverse.injective (g := cohomologyLinearMap evHom k) fun c ↦ by
      rw [← LinearMap.comp_apply, ← cohomologyLinearMap_comp, hleft, cohomologyLinearMap_id]
      rfl,
    Function.RightInverse.surjective (g := cohomologyLinearMap evHom k) fun c ↦ by
      rw [← LinearMap.comp_apply, ← cohomologyLinearMap_comp, hright, cohomologyLinearMap_id]
      rfl⟩

private theorem unitCohomologyZero_comp {K : Type u} [CommRing K] {A B : CochainCDGA K}
    (f : A.Hom B) :
    (cohomologyLinearMap f 0).comp (unitCohomologyZero A) = unitCohomologyZero B :=
  LinearMap.ext fun r ↦ by
    rw [LinearMap.comp_apply]
    change cohomologyLinearMap f 0
      (mkCohomologyClass A (algebraMap K A.Carrier r)
        (SetLike.algebraMap_mem_graded A.piece r) (A.isDG.map_algebraMap r)) =
      mkCohomologyClass B (algebraMap K B.Carrier r)
        (SetLike.algebraMap_mem_graded B.piece r) (B.isDG.map_algebraMap r)
    rw [cohomologyLinearMap_mk]
    congr 1
    exact f.toGradedAlgHom.toAlgHom.commutes r

/-- **One-point de Rham ring isomorphism** (proved under standard Lean axioms over any commutative
ring `K`): on a one-point topological space `[Unique X]`, $H^*(A_{\mathrm{PL}}(X); K)$ and
$H^*(X; K)$ are isomorphic as unital graded `K`-algebras. -/
theorem point_aplForms_singularCohomologyRingIso (K : Type u) [CommRing K] (X : Type u)
    [TopologicalSpace X] [Unique X] :
    ∃ e : ∀ n : ℕ, cohomology (spaceAplForms K X) n ≃ₗ[K] singularCohomologyMod K X n,
      IsSingularCohomologyRingIso (spaceAplForms K X) X e := by
  let A := spaceAplForms K X
  have hq := spaceAplForms_point_quasiIso K X
  have hunitA : Function.Bijective (unitCohomologyZero A) := by
    have hcomp := (unitCohomologyZero_comp (groundToCdga A)).symm
    have hfun : ⇑(unitCohomologyZero A) =
        ⇑(cohomologyLinearMap (groundToCdga A) 0) ∘ ⇑(unitCohomologyZero (groundCdga K)) :=
      funext fun r ↦ LinearMap.congr_fun hcomp r
    rw [hfun]
    exact (hq 0).comp (groundCdga_cohomology (K := K)).1
  have hsubA : ∀ n : ℕ, 1 ≤ n → Subsingleton (cohomology A n) := fun n hn ↦ by
    have : Subsingleton (cohomology (groundCdga K) n) :=
      (groundCdga_cohomology (K := K)).2 n hn
    exact (LinearEquiv.ofBijective _ (hq n)).symm.subsingleton
  have hsubSing : ∀ n : ℕ, 1 ≤ n → Subsingleton (singularCohomologyMod K X n) := fun n hn ↦
    ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularCohomology_point (𝟙_ (ModuleCat.{u} K)) K
        (𝟙_ (ModuleCat.{u} K)) (TopCat.of X) (by omega))
  let iso0 := TauCeti.singularCohomologyPointZeroIso (𝟙_ (ModuleCat.{u} K)) K
    (𝟙_ (ModuleCat.{u} K)) (TopCat.of X)
  let endEquivK : (𝟙_ (ModuleCat.{u} K) ⟶ 𝟙_ (ModuleCat.{u} K)) ≃ₗ[K] K :=
    ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf K K K
  let singZeroEquivK : singularCohomologyMod K X 0 ≃ₗ[K] K :=
    iso0.toLinearEquiv ≪≫ₗ endEquivK
  have hsing_unit : singZeroEquivK (singularCupUnit K X) = 1 := by
    change endEquivK (iso0.hom (singularCupUnit K X)) = 1
    rw [singularCupUnit, TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle]
    rfl
  let unitEquivA : K ≃ₗ[K] cohomology A 0 := LinearEquiv.ofBijective (unitCohomologyZero A) hunitA
  let e : ∀ n : ℕ, cohomology A n ≃ₗ[K] singularCohomologyMod K X n := fun n ↦
    if hn : n = 0 then
      hn ▸ (unitEquivA.symm ≪≫ₗ singZeroEquivK.symm)
    else
      have : Subsingleton (cohomology A n) := hsubA n (by omega)
      have : Subsingleton (singularCohomologyMod K X n) := hsubSing n (by omega)
      { toFun := 0
        invFun := 0
        left_inv := fun x ↦ Subsingleton.elim _ x
        right_inv := fun y ↦ Subsingleton.elim _ y
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
  have he0_one : e 0 (cohomologyOne A) = singularCupUnit K X := by
    change (unitEquivA.symm ≪≫ₗ singZeroEquivK.symm) (cohomologyOne A) = singularCupUnit K X
    rw [LinearEquiv.trans_apply]
    have hu1 : unitEquivA.symm (cohomologyOne A) = 1 := unitEquivA.symm_apply_apply 1
    rw [hu1, ← hsing_unit, singZeroEquivK.symm_apply_apply]
  refine ⟨e, he0_one, fun p q n h a b ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0 hq0
    obtain ⟨ra, rfl⟩ := hunitA.2 a
    obtain ⟨rb, rfl⟩ := hunitA.2 b
    have hra : unitCohomologyZero A ra = ra • cohomologyOne A := by
      rw [cohomologyOne, ← (unitCohomologyZero A).map_smul, smul_eq_mul, mul_one]
    have hrb : unitCohomologyZero A rb = rb • cohomologyOne A := by
      rw [cohomologyOne, ← (unitCohomologyZero A).map_smul, smul_eq_mul, mul_one]
    have hmul_A : cohomologyMul A 0 0 0 h (ra • cohomologyOne A) (rb • cohomologyOne A) =
        (ra * rb) • cohomologyOne A := by
      have h1 : cohomologyMul A 0 0 0 h (ra • cohomologyOne A) (rb • cohomologyOne A) =
          ra • cohomologyMul A 0 0 0 h (cohomologyOne A) (rb • cohomologyOne A) :=
        congrArg (fun g : cohomology A 0 →ₗ[K] cohomology A 0 ↦ g (rb • cohomologyOne A))
          ((cohomologyMul A 0 0 0 h).map_smul ra (cohomologyOne A))
      rw [h1, (cohomologyMul A 0 0 0 h (cohomologyOne A)).map_smul,
        cohomologyMul_one_left, mul_smul]
    have hmul_X : singularCupProduct K X 0 0 0 h
        (ra • singularCupUnit K X) (rb • singularCupUnit K X) =
        (ra * rb) • singularCupUnit K X := by
      have h1 : singularCupProduct K X 0 0 0 h
          (ra • singularCupUnit K X) (rb • singularCupUnit K X) =
          ra • singularCupProduct K X 0 0 0 h
            (singularCupUnit K X) (rb • singularCupUnit K X) :=
        congrArg (fun g ↦ g (rb • singularCupUnit K X))
          ((singularCupProduct K X 0 0 0 h).map_smul ra (singularCupUnit K X))
      rw [h1, (singularCupProduct K X 0 0 0 h (singularCupUnit K X)).map_smul,
        singularCupProduct_unit_left, mul_smul]
    rw [hra, hrb, hmul_A, (e 0).map_smul, (e 0).map_smul, (e 0).map_smul, he0_one, hmul_X]
  · have : Subsingleton (singularCohomologyMod K X n) := hsubSing n (by omega)
    exact Subsingleton.elim _ _

private theorem evenUnit_piece_structure {K : Type u} [CommRing K] {d : ℤ} (hd : 2 ≤ d) {q : ℤ}
    {y : TauCeti.SignedSym (evenUnitGrading K d)}
    (hy : y ∈ TauCeti.signedSymPiece (evenUnitGrading K d) q) :
    y = 0 ∨ ∃ (m : ℕ) (c : K), q = (m : ℤ) * d ∧ y = c • evenUnitGen K d ^ m := by
  refine TauCeti.SignedSym.homogeneous_induction (evenUnitGrading K d)
    (P := fun r z ↦ z = 0 ∨ ∃ (m : ℕ) (c : K), r = (m : ℤ) * d ∧ z = c • evenUnitGen K d ^ m)
    (Or.inr ⟨0, 1, by simp, by simp⟩)
    (fun r v hv ↦ by
      by_cases hv0 : v () = 0
      · have hzero : v = 0 := Finsupp.ext fun u ↦ by cases u; exact hv0
        exact Or.inl (by rw [hzero, map_zero])
      · have hr : d = r := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hv) () hv0
        have hv_eq : v = v () • Finsupp.single () 1 :=
          Finsupp.ext fun u ↦ by cases u; simp
        refine Or.inr ⟨1, v (), by omega, ?_⟩
        rw [pow_one]
        conv_lhs => rw [hv_eq]
        exact map_smul _ _ _)
    (fun r₁ r₂ y₁ y₂ hy₁ hy₂ ↦ by
      rcases hy₁ with rfl | ⟨m₁, c₁, hr₁, rfl⟩
      · exact Or.inl (zero_mul y₂)
      · rcases hy₂ with rfl | ⟨m₂, c₂, hr₂, rfl⟩
        · exact Or.inl (mul_zero _)
        · refine Or.inr ⟨m₁ + m₂, c₁ * c₂, by subst hr₁ hr₂; push_cast; ring, ?_⟩
          rw [smul_mul_smul_comm, ← pow_add])
    (fun _ ↦ Or.inl rfl)
    (fun r y₁ y₂ hy₁ hy₂ ↦ by
      rcases hy₁ with rfl | ⟨m₁, c₁, hr₁, rfl⟩
      · rwa [zero_add]
      · rcases hy₂ with rfl | ⟨m₂, c₂, hr₂, rfl⟩
        · rw [add_zero]; exact Or.inr ⟨m₁, c₁, hr₁, rfl⟩
        · have hm : m₁ = m₂ := by nlinarith
          subst hm
          exact Or.inr ⟨m₁, c₁ + c₂, hr₁, (add_smul c₁ c₂ _).symm⟩)
    (fun r c₀ y₁ hy₁ ↦ by
      rcases hy₁ with rfl | ⟨m₁, c₁, hr₁, rfl⟩
      · exact Or.inl (smul_zero c₀)
      · exact Or.inr ⟨m₁, c₀ * c₁, hr₁, (mul_smul c₀ c₁ _).symm⟩)
    hy

private theorem evenSphereCohomologyCdga_profile {K : Type u} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    IsUnitCohomologyZero (evenSphereCohomologyCdga K k hk) ∧
      (∃ uT : cohomology (evenSphereCohomologyCdga K k hk) (2 * k),
        ∀ c : cohomology (evenSphereCohomologyCdga K k hk) (2 * k), ∃ r : K, c = r • uT) ∧
      (∀ m : ℕ, m ≠ 0 → m ≠ 2 * k →
        Subsingleton (cohomology (evenSphereCohomologyCdga K k hk) m)) :=
  by
    have : Fact (1 ≤ k) := ⟨hk⟩
    let T := evenSphereCohomologyCdga K k hk
    let E := evenUnitGrading K (2 * (k : ℤ))
    have hd_pos : (2 : ℤ) ≤ 2 * (k : ℤ) := by omega
    have hT_zero_d : T.d = 0 := rfl
    refine ⟨⟨fun r s hrs ↦ ?_, fun c ↦ ?_⟩, ?_, fun m hm0 hm2k ↦ ⟨fun c₁ c₂ ↦ ?_⟩⟩
    · have hsub : mkCohomologyClass T (n := 0) (algebraMap K T.Carrier (r - s))
          (SetLike.algebraMap_mem_graded T.piece (r - s))
          (T.isDG.map_algebraMap (r - s)) = 0 := by
        have hdiff : unitCohomologyZero T (r - s) = 0 := by
          rw [(unitCohomologyZero T).map_sub, sub_eq_zero.mpr hrs]
        exact hdiff
      obtain ⟨_, _, hdu⟩ := (mkCohomologyClass_eq_zero_iff T _ _).mp hsub
      rw [hT_zero_d, LinearMap.zero_apply] at hdu
      let augE : TauCeti.SignedSym E →ₐ[K] K :=
        TauCeti.SignedSym.lift E 0 fun _ _ _ _ _ _ ↦ by simp
      let I := evenTruncIdeal K (2 * (k : ℤ)) 1
      have hI_le : I ≤ RingHom.ker augE.toRingHom := by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
        change augE (evenUnitGen K (2 * (k : ℤ)) ^ 2) = 0
        rw [map_pow, sq, TauCeti.SignedSym.lift_generator, LinearMap.zero_apply, zero_mul]
      let liftAug := Ideal.Quotient.liftₐ I augE fun _ hx ↦ hI_le hx
      have hdu' : algebraMap K (TauCeti.SignedSym E ⧸ I) (r - s) = 0 := hdu.symm
      have hlift : liftAug (algebraMap K (TauCeti.SignedSym E ⧸ I) (r - s)) = r - s := by
        rw [liftAug.commutes (r - s), Algebra.algebraMap_self, RingHom.id_apply]
      rw [hdu', map_zero] at hlift
      exact sub_eq_zero.mp hlift.symm
    · obtain ⟨w₀, hw₀, _, rfl⟩ := exists_rep_cohomology T c
      obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hw₀
      rcases evenUnit_piece_structure hd_pos ha with rfl | ⟨m₀, c₀, hm₀, rfl⟩
      · refine ⟨0, ?_⟩
        rw [(unitCohomologyZero T).map_zero]
        symm
        exact (mkCohomologyClass_eq_zero_iff T _ _).mpr
          ⟨0, zero_mem _, by rw [hT_zero_d, LinearMap.zero_apply, RingHom.map_zero]; rfl⟩
      · have hm₀0 : m₀ = 0 := by
          have hm₀_eq : (m₀ : ℤ) * (2 * (k : ℤ)) = 0 := by
            have h0 : ((0 : ℕ) : ℤ) = 0 := rfl
            exact hm₀.symm.trans h0
          rcases mul_eq_zero.mp hm₀_eq with h0 | h2k0
          · exact_mod_cast h0
          · omega
        subst hm₀0
        refine ⟨c₀, ?_⟩
        change mkCohomologyClass T (algebraMap K T.Carrier c₀)
          (SetLike.algebraMap_mem_graded T.piece c₀) (T.isDG.map_algebraMap c₀) = _
        congr 1
        rw [pow_zero]
        have hmk_smul := map_smul (Ideal.Quotient.mkₐ K (evenTruncIdeal K (2 * (k : ℤ)) 1)) c₀ 1
        change Ideal.Quotient.mk _ (c₀ • 1) = c₀ • Ideal.Quotient.mk _ 1 at hmk_smul
        change algebraMap K (TauCeti.SignedSym E ⧸ evenTruncIdeal K (2 * (k : ℤ)) 1) c₀ =
          Ideal.Quotient.mk (evenTruncIdeal K (2 * (k : ℤ)) 1) (c₀ • 1)
        rw [Algebra.algebraMap_eq_smul_one, ← RingHom.map_one (Ideal.Quotient.mk _), ← hmk_smul]
    · let uE_quot : T.Carrier :=
        Ideal.Quotient.mk (evenTruncIdeal K (2 * (k : ℤ)) 1) (evenUnitGen K (2 * (k : ℤ)))
      have huE_mem : uE_quot ∈ T.piece ((2 * k : ℕ) : ℤ) := by
        refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
          ⟨evenUnitGen K (2 * (k : ℤ)), ?_, rfl⟩
        have hdeg : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
        rw [hdeg]
        exact TauCeti.generator_mem_signedSymPiece _
          (TauCeti.InternalGrading.single_mem_finsupp_piece () 1)
      refine ⟨mkCohomologyClass T uE_quot huE_mem rfl, fun c ↦ ?_⟩
      obtain ⟨w₀, hw₀, _, rfl⟩ := exists_rep_cohomology T c
      obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hw₀
      rcases evenUnit_piece_structure hd_pos ha with rfl | ⟨m₀, c₀, hm₀, rfl⟩
      · refine ⟨0, ?_⟩
        rw [zero_smul]
        exact (mkCohomologyClass_eq_zero_iff T _ _).mpr
          ⟨0, zero_mem _, by rw [hT_zero_d, LinearMap.zero_apply, RingHom.map_zero]; rfl⟩
      · have hm₀1 : m₀ = 1 := by
          have hm_eq : (m₀ : ℤ) * (2 * (k : ℤ)) = (1 : ℤ) * (2 * (k : ℤ)) := by
            have hcast : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
            rw [one_mul, ← hcast]
            exact hm₀.symm
          exact_mod_cast mul_right_cancel₀ (by omega : 2 * (k : ℤ) ≠ 0) hm_eq
        subst hm₀1
        refine ⟨c₀, ?_⟩
        refine Eq.trans ?_ (mkCohomologyClass_smul T c₀ huE_mem rfl)
        congr 1
        rw [pow_one]
        exact map_smul (Ideal.Quotient.mkₐ K (evenTruncIdeal K (2 * (k : ℤ)) 1)) c₀ _
    · have hzero : ∀ c : cohomology T m, c = 0 := fun c ↦ by
        obtain ⟨w₀, hw₀, _, rfl⟩ := exists_rep_cohomology T c
        obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hw₀
        rcases evenUnit_piece_structure hd_pos ha with rfl | ⟨m₀, c₀, hm₀, rfl⟩
        · exact (mkCohomologyClass_eq_zero_iff T _ _).mpr
            ⟨0, zero_mem _, by rw [hT_zero_d, LinearMap.zero_apply, RingHom.map_zero]; rfl⟩
        · have hm₀_ge2 : 2 ≤ m₀ := by
            by_contra hlt
            interval_cases m₀ <;> omega
          have hmem_ideal : c₀ • evenUnitGen K (2 * (k : ℤ)) ^ m₀ ∈
              evenTruncIdeal K (2 * (k : ℤ)) 1 := by
            have hpow_split : m₀ = (m₀ - 2) + (1 + 1) := by omega
            rw [hpow_split, pow_add]
            exact Submodule.smul_mem ((evenTruncIdeal K (2 * (k : ℤ)) 1).restrictScalars K) c₀
              (Ideal.mul_mem_left (evenTruncIdeal K (2 * (k : ℤ)) 1)
                (evenUnitGen K (2 * (k : ℤ)) ^ (m₀ - 2))
                (Ideal.subset_span (Set.mem_singleton _)))
          have hq0 : Ideal.Quotient.mk (evenTruncIdeal K (2 * (k : ℤ)) 1)
              (c₀ • evenUnitGen K (2 * (k : ℤ)) ^ m₀) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem_ideal
          exact (mkCohomologyClass_eq_zero_iff T _ _).mpr
            ⟨0, zero_mem _, by rw [hT_zero_d, LinearMap.zero_apply, hq0]; rfl⟩
      exact (hzero c₁).trans (hzero c₂).symm

private theorem evenSphereMinimal_cohomology_profile {K : Type u} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) :
    IsUnitCohomologyZero (evenSphereMinimalAlgebra K k hk).toCDGA ∧
      (∃ vM : cohomology (evenSphereMinimalAlgebra K k hk).toCDGA (2 * k),
        ∀ x : cohomology (evenSphereMinimalAlgebra K k hk).toCDGA (2 * k), ∃ r : K, x = r • vM) ∧
      (∀ m : ℕ, m ≠ 0 → m ≠ 2 * k →
        Subsingleton (cohomology (evenSphereMinimalAlgebra K k hk).toCDGA m)) := by
  let M := evenSphereMinimalAlgebra K k hk
  obtain ⟨⟨qM⟩, _, _, _⟩ := minimalModel_evenSphere (K := K) hk
  obtain ⟨hunitT, ⟨uT, hspanT⟩, hsubT⟩ := evenSphereCohomologyCdga_profile (K := K) hk
  have hcomp := unitCohomologyZero_comp qM.hom
  have hbij_comp : Function.Bijective
      (⇑(cohomologyLinearMap qM.hom 0) ∘ ⇑(unitCohomologyZero M.toCDGA)) := by
    have hfun : ⇑(cohomologyLinearMap qM.hom 0) ∘ ⇑(unitCohomologyZero M.toCDGA) =
        ⇑(unitCohomologyZero (evenSphereCohomologyCdga K k hk)) :=
      funext fun r ↦ LinearMap.congr_fun hcomp r
    rwa [hfun]
  refine ⟨⟨fun r s hrs ↦ hbij_comp.1 (congrArg (cohomologyLinearMap qM.hom 0) hrs),
      fun c ↦ by
        obtain ⟨r, hr⟩ := hunitT.2 (cohomologyLinearMap qM.hom 0 c)
        exact ⟨r, (qM.isQuasiIso 0).1 ((LinearMap.congr_fun hcomp r).trans hr)⟩⟩,
    ?_, fun m hm0 hm2k ↦ ?_⟩
  · let eqvM := LinearEquiv.ofBijective (cohomologyLinearMap qM.hom (2 * k))
      (qM.isQuasiIso (2 * k))
    refine ⟨eqvM.symm uT, fun x ↦ ?_⟩
    obtain ⟨r, hr⟩ := hspanT (eqvM x)
    exact ⟨r, eqvM.injective (by rw [eqvM.map_smul, eqvM.apply_symm_apply, hr])⟩
  · have : Subsingleton (cohomology (evenSphereCohomologyCdga K k hk) m) := hsubT m hm0 hm2k
    exact (LinearEquiv.ofBijective _ (qM.isQuasiIso m)).subsingleton

/-- **Intrinsic Formality of Even-Sphere Cohomology CDGAs** (Félix–Halperin–Thomas, *Rational
Homotopy Theory*, GTM 205, Example 12.3, proved unconditionally under standard Lean axioms): over
any field `K` of characteristic zero and $k \ge 1$, every cochain CDGA `B` with unit $H^0(B) \cong
K$, $\dim_K H^{2k}(B) = 1$, and $H^m(B) = 0$ for all $m \notin \{0, 2k\}$ admits a direct CDGA
quasi-isomorphism from `(evenSphereMinimalAlgebra K k hk).toCDGA` (and is therefore formal). -/
theorem evenSphere_intrinsicFormality {K : Type u} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (B : CochainCDGA K) (h0 : IsUnitCohomologyZero B)
    (h2k : Module.finrank K (cohomology B (2 * k)) = 1)
    (hother : ∀ m : ℕ, m ≠ 0 → m ≠ 2 * k → Subsingleton (cohomology B m)) :
    Nonempty (QuasiIso (evenSphereMinimalAlgebra K k hk).toCDGA B) := by
  let M := evenSphereMinimalAlgebra K k hk
  obtain ⟨hunitM, ⟨vM, hspanM⟩, hsubM⟩ := evenSphereMinimal_cohomology_profile (K := K) hk
  have : Module.Free K (cohomology B (2 * k)) := Module.Free.of_divisionRing K _
  obtain ⟨u₀, hu₀_ne, hu₀_span⟩ := finrank_eq_one_iff'.mp h2k
  obtain ⟨z, hz_mem, hdz, hmk_z⟩ := exists_rep_cohomology B u₀
  have hzz_mem : z * z ∈ B.piece ((4 * k : ℕ) : ℤ) := by
    have hdeg : ((2 * k : ℕ) : ℤ) + ((2 * k : ℕ) : ℤ) = ((4 * k : ℕ) : ℤ) := by omega
    exact hdeg ▸ SetLike.mul_mem_graded hz_mem hz_mem
  have hd_zz : B.d (z * z) = 0 := by
    rw [B.isDG.leibniz hz_mem, hdz, zero_mul, mul_zero, smul_zero, add_zero]
  have : Subsingleton (cohomology B (4 * k)) := hother (4 * k) (by omega) (by omega)
  have hzz_zero : mkCohomologyClass B (z * z) hzz_mem hd_zz = 0 := Subsingleton.elim _ _
  obtain ⟨w, hw_mem, hdw⟩ := (mkCohomologyClass_eq_zero_iff B hzz_mem hd_zz).mp hzz_zero
  have hw_deg : ((4 * k : ℕ) : ℤ) - 1 = 4 * (k : ℤ) - 1 := by omega
  have hw_mem' : w ∈ B.piece (4 * (k : ℤ) - 1) := hw_deg ▸ hw_mem
  let G := (TauCeti.SignedSym.evenSphereEvenGrading K k).prod
    (TauCeti.SignedSym.evenSphereOddGrading K k)
  let φ₀ : ((Unit →₀ K) × (Unit →₀ K)) →ₗ[K] B.Carrier :=
    LinearMap.coprod
      (Finsupp.linearCombination K fun _ : Unit ↦ z)
      (Finsupp.linearCombination K fun _ : Unit ↦ w)
  have hφ₀_hom : TauCeti.LinearMap.IsHomogeneous φ₀ G.piece B.piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨v₁, v₂⟩ hv ↦ by
      rw [add_zero]
      rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hv
      dsimp only [φ₀]
      rw [LinearMap.coprod_apply]
      refine add_mem ?_ ?_
      · rw [Finsupp.linearCombination_apply]
        refine Submodule.sum_mem _ fun u hu ↦ ?_
        have hdeg_p : 2 * (k : ℤ) = p :=
          (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hv.1) u (Finsupp.mem_support_iff.mp hu)
        have hz_mem' : z ∈ B.piece (2 * (k : ℤ)) := by exact_mod_cast hz_mem
        exact Submodule.smul_mem _ _ (hdeg_p ▸ hz_mem')
      · rw [Finsupp.linearCombination_apply]
        refine Submodule.sum_mem _ fun u hu ↦ ?_
        have hdeg_p : 4 * (k : ℤ) - 1 = p :=
          (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hv.2) u (Finsupp.mem_support_iff.mp hu)
        exact Submodule.smul_mem _ _ (hdeg_p ▸ hw_mem')
  have hcompat : ∀ p : (Unit →₀ K) × (Unit →₀ K),
      B.d (φ₀ p) = cdgaGradedLift G B φ₀ hφ₀_hom
        (TauCeti.SignedSym.evenSphereDifferential K k p) := fun ⟨v₁, v₂⟩ ↦ by
    have hv₁ : v₁ = Finsupp.single () (v₁ ()) := Finsupp.ext fun u ↦ by cases u; simp
    have hv₂ : v₂ = Finsupp.single () (v₂ ()) := Finsupp.ext fun u ↦ by cases u; simp
    rw [hv₁, hv₂]
    have hlhs : φ₀ (Finsupp.single () (v₁ ()), Finsupp.single () (v₂ ())) =
        v₁ () • z + v₂ () • w := by simp [φ₀]
    have hrhs : TauCeti.SignedSym.evenSphereDifferential K k
        (Finsupp.single () (v₁ ()), Finsupp.single () (v₂ ())) =
        v₂ () • (TauCeti.SignedSym.generator G (Finsupp.single () 1, 0)) ^ 2 := by
      rw [TauCeti.SignedSym.evenSphereDifferential_apply,
        TauCeti.SignedSym.evenSphereOddMap_single,
        map_smul (TauCeti.SignedSym.inl _ _),
        map_pow (TauCeti.SignedSym.inl _ _),
        TauCeti.SignedSym.inl_generator]
    rw [hlhs, B.d.map_add, B.d.map_smul, B.d.map_smul, hdz, hdw, smul_zero, zero_add, hrhs,
      map_smul (cdgaGradedLift G B φ₀ hφ₀_hom),
      map_pow (cdgaGradedLift G B φ₀ hφ₀_hom), cdgaGradedLift_generator]
    have h1 : φ₀ (Finsupp.single () 1, 0) = z := by simp [φ₀]
    rw [h1, sq]
  let φ : M.toCDGA.Hom B := cdgaDGLift M.isDG B φ₀ hφ₀_hom fun g ↦ hcompat g
  refine ⟨⟨φ, fun m ↦ ?_⟩⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · have hcompφ := unitCohomologyZero_comp φ
    have hbij_B : Function.Bijective
        (⇑(cohomologyLinearMap φ 0) ∘ ⇑(unitCohomologyZero M.toCDGA)) := by
      have hfun : ⇑(cohomologyLinearMap φ 0) ∘ ⇑(unitCohomologyZero M.toCDGA) =
          ⇑(unitCohomologyZero B) := funext fun r ↦ LinearMap.congr_fun hcompφ r
      rwa [hfun]
    exact ⟨fun c₁ c₂ hc ↦ by
        obtain ⟨r₁, rfl⟩ := hunitM.2 c₁
        obtain ⟨r₂, rfl⟩ := hunitM.2 c₂
        exact congrArg (unitCohomologyZero M.toCDGA) (hbij_B.1 hc),
      fun b ↦ by
        obtain ⟨r, hr⟩ := h0.2 b
        exact ⟨unitCohomologyZero M.toCDGA r, (LinearMap.congr_fun hcompφ r).trans hr⟩⟩
  · rcases eq_or_ne m (2 * k) with rfl | hm2k
    · let xGen : M.toCDGA.Carrier :=
        TauCeti.SignedSym.generator G (Finsupp.single () 1, 0)
      have hx_mem : xGen ∈ M.toCDGA.piece ((2 * k : ℕ) : ℤ) := by
        refine TauCeti.generator_mem_signedSymPiece G ?_
        rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        refine ⟨?_, zero_mem _⟩
        have hdeg : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
        rw [hdeg]
        exact TauCeti.InternalGrading.single_mem_finsupp_piece () 1
      have hdx : M.toCDGA.d xGen = 0 := by
        have hdx0 : TauCeti.SignedSym.liftDerivation
            (TauCeti.SignedSym.evenSphereDifferential K k)
            (TauCeti.SignedSym.isHomogeneous_evenSphereDifferential k)
            (uzpow_one (-1))
            (TauCeti.SignedSym.generator G (Finsupp.single () 1, 0)) = 0 := by
          rw [TauCeti.SignedSym.liftDerivation_generator,
            TauCeti.SignedSym.evenSphereDifferential_apply, map_zero, map_zero]
        exact hdx0
      have hφx : φ xGen = z :=
        (cdgaGradedLift_generator G B φ₀ hφ₀_hom (Finsupp.single () 1, 0)).trans (by simp [φ₀])
      have hsurj : Function.Surjective (cohomologyLinearMap φ (2 * k)) := fun c ↦ by
        obtain ⟨r, rfl⟩ := hu₀_span c
        refine ⟨r • mkCohomologyClass M.toCDGA xGen hx_mem hdx, ?_⟩
        rw [(cohomologyLinearMap φ (2 * k)).map_smul, cohomologyLinearMap_mk]
        congr 1
        rw [← hmk_z]
        congr 1
      have hfvM_ne : cohomologyLinearMap φ (2 * k) vM ≠ 0 := by
        intro hzero
        obtain ⟨x₀, hx₀⟩ := hsurj u₀
        obtain ⟨r₀, rfl⟩ := hspanM x₀
        rw [(cohomologyLinearMap φ (2 * k)).map_smul, hzero, smul_zero] at hx₀
        exact hu₀_ne hx₀.symm
      refine ⟨fun x₁ x₂ hx ↦ ?_, hsurj⟩
      obtain ⟨r, hr⟩ := hspanM (x₁ - x₂)
      have hsub0 : cohomologyLinearMap φ (2 * k) (x₁ - x₂) = 0 := by
        rw [(cohomologyLinearMap φ (2 * k)).map_sub, sub_eq_zero.mpr hx]
      rw [hr, (cohomologyLinearMap φ (2 * k)).map_smul, smul_eq_zero] at hsub0
      rcases hsub0 with rfl | hfalse
      · rw [zero_smul] at hr; exact sub_eq_zero.mp hr
      · exact absurd hfalse hfvM_ne
    · have : Subsingleton (cohomology M.toCDGA m) := hsubM m hm0 hm2k
      have : Subsingleton (cohomology B m) := hother m hm0 hm2k
      exact ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

open PaperLib.AlgebraicTopology.RationalHomotopy

/-- **Hypothesis-Sharpness Counterexample on $\mathbb{RP}^2$** (proved under standard Lean axioms):
$\mathbb{RP}^2$ is path-connected with finite rational homology and vanishing positive-degree
rational singular cohomology ($H^n(\mathbb{RP}^2; \mathbb{Q}) = 0$ for all $n \ge 1$), yet has
$\beta^\pi_2(\mathbb{RP}^2) = 1$ and $\beta^\pi_3(\mathbb{RP}^2) = 1$ (and is not simply
connected), demonstrating that `SimplyConnectedSpace X` cannot be omitted in Sullivan's or
Quillen's rational homotopy theorems. -/
theorem realProjectiveTwo_not_simplyConnected_sharpness :
    PathConnectedSpace (TauCeti.RealProjectiveSpace 2) ∧
      HasFiniteRationalHomology (TauCeti.RealProjectiveSpace 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        Subsingleton (singularCohomologyMod ℚ (TauCeti.RealProjectiveSpace 2) n)) ∧
      homotopicalBettiNumber (TauCeti.RealProjectiveSpace 2) 2 = 1 ∧
      homotopicalBettiNumber (TauCeti.RealProjectiveSpace 2) 3 = 1 ∧
      ¬ SimplyConnectedSpace (TauCeti.RealProjectiveSpace 2) := by
  refine ⟨inferInstance, hasFiniteRationalHomology_realProjectiveSpace_two,
    fun n hn ↦ ?_, TauCeti.homotopicalBettiNumber_two_realProjectiveSpace_two,
    homotopicalBettiNumber_three_realProjectiveSpace_two, fun hsc ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hzero_hom := TauCeti.isZero_singularHomology_rat_realProjectiveSpace_two k
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TauCeti.RealProjectiveSpace 2))) :=
      ModuleCat.isZero_iff_subsingleton.mp hzero_hom
    exact ((TopCat.of (TauCeti.RealProjectiveSpace 2)).singularCohomologyDualEquiv
      (k + 1)).subsingleton
  · obtain ⟨x⟩ := (inferInstance : Nonempty (TauCeti.RealProjectiveSpace 2))
    have : Subsingleton (ℚ ⊗[ℤ] Additive (π_ 2 (TauCeti.RealProjectiveSpace 2) x)) :=
      (@TauCeti.simplyConnected_ratHomology_zero_iff_ratHomotopy_zero
        (TauCeti.RealProjectiveSpace 2) _ hsc x).mp
        TauCeti.isZero_singularHomology_rat_realProjectiveSpace_two 0
    have := TauCeti.nontrivial_ratTensor_pi_two_realProjectiveSpace_two x
    exact false_of_nontrivial_of_subsingleton
      (ℚ ⊗[ℤ] Additive (π_ 2 (TauCeti.RealProjectiveSpace 2) x))

end RationalHomotopy
