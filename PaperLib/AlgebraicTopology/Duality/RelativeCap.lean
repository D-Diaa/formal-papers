module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

import TauCeti.Algebra.Homology.Monoidal.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Cap.Unit

/-!
# Torsion-Free Quotient Functoriality and Dual Relative Cap Products

This module establishes functoriality and linear-dual identifications on quotients of modules modulo
their torsion submodules (`Submodule.torsion`), and constructs the right relative Alexander–Whitney
singular cap product `H^p(X; R) × H_d(X, A; R) → H_q(X, A; R)` (`TopPair.rightSingularCap`)
alongside the left relative cap product (`TopPair.singularCap`) on topological pairs `(X, A)`.

## Main declarations

* `LinearMap.quotientTorsion`, `LinearEquiv.quotientTorsion`: functorial descent of `R`-linear maps
  and `R`-linear equivalences to quotients modulo `Submodule.torsion`.
* `Submodule.quotientTorsionLinearMapEquiv`, `LinearMap.quotientTorsionPairing`: identification of
  `R`-linear maps into a torsion-free module over an integral domain with linear maps on the
  torsion-free quotient, and canonical descent of bilinear pairings modulo torsion.
* `TopPair.rightSingularCap`: right relative singular cap product along
  `TopPair.rightAlexanderWhitneyDiagonal`, together with compatibility with `TopCat.singularCap`,
  naturality along maps of pairs, the degree-zero unit law (`TopPair.rightSingularCap_unit`), and
  Kronecker adjointness (`TopPair.rightSingularCap_comp_singularKronecker`) against
  `TopPair.singularCup`.
* `TopPair.leftSingularCapWith`, `TopPair.rightSingularCapWith`: evaluation of the left and right
  relative cap products on a fixed relative homology class `μ ∈ H_d(X, A; R)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

/-! ### Torsion-free quotients, linear duals, and bilinear descent -/

section TorsionQuotients

namespace LinearMap

variable {R M N K : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]

/-- Canonical `R`-linear map induced on quotients modulo torsion `M ⧸ tors_R(M) → N ⧸ tors_R(N)` by
an `R`-linear map `f : M →ₗ[R] N`. -/
def quotientTorsion (f : M →ₗ[R] N) :
    (M ⧸ Submodule.torsion R M) →ₗ[R] (N ⧸ Submodule.torsion R N) :=
  Submodule.mapQ (Submodule.torsion R M) (Submodule.torsion R N) f f.le_comap_torsion

/-- Definitional expansion of `LinearMap.quotientTorsion` as `Submodule.mapQ` on torsion
submodules. -/
lemma quotientTorsion_def (f : M →ₗ[R] N) :
    f.quotientTorsion =
      Submodule.mapQ (Submodule.torsion R M) (Submodule.torsion R N) f f.le_comap_torsion :=
  rfl

/-- Evaluation of `LinearMap.quotientTorsion` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
lemma quotientTorsion_mk (f : M →ₗ[R] N) (x : M) :
    f.quotientTorsion (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  rfl

/-- The identity linear map induces the identity on the quotient modulo torsion. -/
@[simp]
lemma quotientTorsion_id :
    (LinearMap.id : M →ₗ[R] M).quotientTorsion = LinearMap.id :=
  Submodule.mapQ_id _

/-- Functoriality of `LinearMap.quotientTorsion` under composition of `R`-linear maps. -/
lemma quotientTorsion_comp (g : N →ₗ[R] K) (f : M →ₗ[R] N) :
    (g.comp f).quotientTorsion = g.quotientTorsion.comp f.quotientTorsion := by
  apply Submodule.linearMap_qext
  ext x
  rfl

end LinearMap

namespace LinearEquiv

variable {R M N K : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]

/-- Canonical `R`-linear equivalence induced on quotients modulo torsion by an `R`-linear
equivalence `e : M ≃ₗ[R] N`. -/
def quotientTorsion (e : M ≃ₗ[R] N) :
    (M ⧸ Submodule.torsion R M) ≃ₗ[R] (N ⧸ Submodule.torsion R N) :=
  LinearEquiv.ofLinearMap e.toLinearMap.quotientTorsion e.symm.toLinearMap.quotientTorsion
    (by
      rw [← LinearMap.quotientTorsion_comp, e.comp_symm, LinearMap.quotientTorsion_id])
    (by
      rw [← LinearMap.quotientTorsion_comp, e.symm_comp, LinearMap.quotientTorsion_id])

/-- The underlying linear map of `LinearEquiv.quotientTorsion` is
`e.toLinearMap.quotientTorsion`. -/
lemma quotientTorsion_def (e : M ≃ₗ[R] N) :
    e.quotientTorsion.toLinearMap = e.toLinearMap.quotientTorsion :=
  rfl

/-- Evaluation of `LinearEquiv.quotientTorsion` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
lemma quotientTorsion_mk (e : M ≃ₗ[R] N) (x : M) :
    e.quotientTorsion (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) :=
  rfl

/-- Evaluation of the inverse of `LinearEquiv.quotientTorsion` on a quotient class
`Submodule.Quotient.mk y`. -/
@[simp, grind =]
lemma quotientTorsion_symm_mk (e : M ≃ₗ[R] N) (y : N) :
    e.quotientTorsion.symm (Submodule.Quotient.mk y) = Submodule.Quotient.mk (e.symm y) :=
  rfl

/-- The identity linear equivalence induces the identity equivalence on the quotient modulo
torsion. -/
@[simp]
lemma quotientTorsion_refl :
    (LinearEquiv.refl R M).quotientTorsion = LinearEquiv.refl R (M ⧸ Submodule.torsion R M) := by
  ext z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- Functoriality of `LinearEquiv.quotientTorsion` under composition of `R`-linear equivalences. -/
lemma quotientTorsion_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] K) :
    (e₁.trans e₂).quotientTorsion = e₁.quotientTorsion.trans e₂.quotientTorsion := by
  ext z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

end LinearEquiv

namespace Submodule

variable {R M P : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]

/-- Every `R`-linear map from `M` into a torsion-free module `P` over an integral domain `R`
vanishes on the torsion submodule `Submodule.torsion R M`. -/
lemma torsion_le_ker_of_isTorsionFree (φ : M →ₗ[R] P) :
    Submodule.torsion R M ≤ LinearMap.ker φ := by
  intro x hx
  have hmem := φ.le_comap_torsion hx
  rw [Submodule.mem_comap, (Submodule.isTorsionFree_iff_torsion_eq_bot (R := R) (M := P)).mp
    inferInstance, Submodule.mem_bot] at hmem
  exact LinearMap.mem_ker.mpr hmem

variable (R M P) in
/-- Precomposition with the quotient projection `M → M ⧸ Submodule.torsion R M` identifies
`R`-linear maps on the torsion-free quotient with all `R`-linear maps `M →ₗ[R] P` whenever `R` is
an integral domain and `P` is torsion-free over `R`. -/
def quotientTorsionLinearMapEquiv :
    ((M ⧸ Submodule.torsion R M) →ₗ[R] P) ≃ₗ[R] (M →ₗ[R] P) where
  toFun ψ := ψ.comp (Submodule.torsion R M).mkQ
  invFun φ := (Submodule.torsion R M).liftQ φ (torsion_le_ker_of_isTorsionFree φ)
  left_inv ψ := by
    apply Submodule.linearMap_qext
    ext x
    rfl
  right_inv φ := by
    ext x
    rfl
  map_add' ψ₁ ψ₂ := by
    ext x
    rfl
  map_smul' r ψ := by
    ext x
    rfl

/-- Evaluating `Submodule.quotientTorsionLinearMapEquiv` precomposes with
`Submodule.Quotient.mk`. -/
@[simp, grind =]
lemma quotientTorsionLinearMapEquiv_apply_mk
    (ψ : (M ⧸ Submodule.torsion R M) →ₗ[R] P) (x : M) :
    quotientTorsionLinearMapEquiv R M P ψ x = ψ (Submodule.Quotient.mk x) :=
  rfl

/-- Evaluating the inverse of `Submodule.quotientTorsionLinearMapEquiv` on a quotient class
`Submodule.Quotient.mk x` recovers `φ x`. -/
@[simp, grind =]
lemma quotientTorsionLinearMapEquiv_symm_apply_mk (φ : M →ₗ[R] P) (x : M) :
    (quotientTorsionLinearMapEquiv R M P).symm φ (Submodule.Quotient.mk x) = φ x :=
  rfl

end Submodule

namespace LinearMap

variable {R M N P : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]

/-- Canonical descent of an `R`-bilinear pairing `B : M →ₗ[R] N →ₗ[R] P` into a torsion-free module
`P` over an integral domain `R` to the torsion-free quotients `M ⧸ tors_R(M)` and
`N ⧸ tors_R(N)`. -/
def quotientTorsionPairing (B : M →ₗ[R] N →ₗ[R] P) :
    (M ⧸ Submodule.torsion R M) →ₗ[R] (N ⧸ Submodule.torsion R N) →ₗ[R] P :=
  (Submodule.quotientTorsionLinearMapEquiv R N P).symm.toLinearMap.comp
    ((Submodule.quotientTorsionLinearMapEquiv R M (N →ₗ[R] P)).symm B)

/-- Definitional expansion of `LinearMap.quotientTorsionPairing` via
`Submodule.quotientTorsionLinearMapEquiv`. -/
lemma quotientTorsionPairing_def (B : M →ₗ[R] N →ₗ[R] P) :
    B.quotientTorsionPairing =
      (Submodule.quotientTorsionLinearMapEquiv R N P).symm.toLinearMap.comp
        ((Submodule.quotientTorsionLinearMapEquiv R M (N →ₗ[R] P)).symm B) :=
  rfl

/-- Evaluation of `LinearMap.quotientTorsionPairing` on quotient classes recovers `B x y`. -/
@[simp, grind =]
lemma quotientTorsionPairing_mk (B : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) :
    B.quotientTorsionPairing (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  rfl

end LinearMap

end TorsionQuotients

/-! ### Right relative cap product and Poincaré–Lefschetz duality pairs -/

universe w v u

namespace TopPair

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section RightCapGeneral

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {R S T N : C}

/-- **The right relative singular cap product** `H^p(X; R, 𝟙_ C) ⟶ (H_d(X, A; T) ⟶ H_q(X, A; S))`
for `p + q = d`, induced along the right relative Alexander–Whitney diagonal
`P.rightAlexanderWhitneyDiagonal u` and the left-unitor action on relative singular chains. -/
def rightSingularCap (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] [MonoidalLinear k C]
    (u : T ⟶ R ⊗ S) (p q d : ℕ) (h : p + q = d) :
    P.fst.singularCohomology R k (𝟙_ C) p →ₗ[k]
      (P.singularHomology T d ⟶ P.singularHomology S q) :=
  TauCeti.ChainComplex.cap k (P.rightAlexanderWhitneyDiagonal u)
    { f := fun m ↦ (λ_ ((P.singularChainComplex S).X m)).hom
      comm' := fun _ _ _ ↦ (leftUnitor_naturality _).symm } p q d h

/-- Explicit chain-complex cap presentation of `TopPair.rightSingularCap`. -/
lemma rightSingularCap_def (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (p q d : ℕ) (h : p + q = d) :
    P.rightSingularCap k u p q d h =
      TauCeti.ChainComplex.cap k (P.rightAlexanderWhitneyDiagonal u)
        { f := fun m ↦ (λ_ ((P.singularChainComplex S).X m)).hom
          comm' := fun _ _ _ ↦ (leftUnitor_naturality _).symm } p q d h :=
  rfl

/-- On homology and cohomology classes of cycles and cocycles, `TopPair.rightSingularCap` is induced
by `TauCeti.ChainComplex.capCycles` along `P.rightAlexanderWhitneyDiagonal u`. -/
@[reassoc (attr := simp)]
lemma rightSingularCap_homologyπ (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (p q d : ℕ) (h : p + q = d)
    (φ : (P.fst.singularCochainComplex R k (𝟙_ C)).cycles p) :
    (P.singularChainComplex T).homologyπ d ≫
        P.rightSingularCap k u p q d h
          ((P.fst.singularCochainComplex R k (𝟙_ C)).homologyπ p φ) =
      TauCeti.ChainComplex.capCycles k (P.rightAlexanderWhitneyDiagonal u)
          { f := fun m ↦ (λ_ ((P.singularChainComplex S).X m)).hom
            comm' := fun _ _ _ ↦ (leftUnitor_naturality _).symm } p q d h φ ≫
        (P.singularChainComplex S).homologyπ q :=
  TauCeti.ChainComplex.cap_homologyπ _ _ _ _ _ _ _

/-- **Compatibility of `TopPair.rightSingularCap` with `TopCat.singularCap`**: projecting the
absolute cap product `α ⌢ x ∈ H_q(X; S)` to `H_q(X, A; S)` agrees with capping `α` on the right
with the image of `x` in `H_d(X, A; T)`. -/
lemma singularCap_comp_singularHomologyπ (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (p q d : ℕ) (h : p + q = d)
    (α : P.fst.singularCohomology R k (𝟙_ C) p) :
    P.fst.singularCap k u (λ_ S).hom p q d h α ≫ P.singularHomologyπ S q =
      P.singularHomologyπ T d ≫ P.rightSingularCap k u p q d h α := by
  let a : ((tensorLeft (𝟙_ C)).mapHomologicalComplex _).obj (P.singularChainComplex S) ⟶
      P.singularChainComplex S :=
    { f := fun m ↦ (λ_ ((P.singularChainComplex S).X m)).hom
      comm' := fun _ _ _ ↦ (leftUnitor_naturality _).symm }
  have ha : ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ S).hom) ≫
        P.singularChainComplexπ S =
      ((tensorLeft (𝟙_ C)).mapHomologicalComplex _).map (P.singularChainComplexπ S) ≫ a := by
    ext m
    exact (congrArg (· ≫ (P.singularChainComplexπ S).f m)
      (SSet.chainComplexPairing_leftUnitor_hom_f _ _ _)).trans
      (leftUnitor_naturality ((P.singularChainComplexπ S).f m)).symm
  have hnat := TauCeti.ChainComplex.cap_naturality (k := k)
    (P.rightAlexanderWhitneyDiagonal u) a
    (P.fst.alexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ S).hom)
    (P.singularChainComplexπ T) (𝟙 _) (P.singularChainComplexπ S) (P.singularChainComplexπ S)
    (P.singularChainComplexπ_rightAlexanderWhitneyDiagonal u) ha p q d h α
  have hid : homologyMap (K := ((TopCat.toSSet.obj P.fst).chainComplex R).linearYonedaObj k (𝟙_ C))
      (L := ((TopCat.toSSet.obj P.fst).chainComplex R).linearYonedaObj k (𝟙_ C))
      ((TauCeti.ChainComplex.linearYonedaFunctor k (𝟙_ C)).map
        (𝟙 ((TopCat.toSSet.obj P.fst).chainComplex R)).op) p α = α := by
    rw [op_id, CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_id _ p) α
  rw [hid] at hnat
  rw [TopCat.singularCap_def, rightSingularCap]
  exact hnat

/-- **Naturality (projection formula) for `TopPair.rightSingularCap`** along a morphism of pairs
`f : P ⟶ P'`: `f_*(f^*α ⌢_R x) = α ⌢_R f_*x`. -/
lemma rightSingularCap_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (k : Type*) [Ring k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (p q d : ℕ) (h : p + q = d)
    (α : P'.fst.singularCohomology R k (𝟙_ C) p) :
    P.rightSingularCap k u p q d h (TopCat.singularCohomologyMap (TopPair.Hom.fst f) p α) ≫
        TopPair.singularHomologyMap f S q =
      TopPair.singularHomologyMap f T d ≫ P'.rightSingularCap k u p q d h α := by
  refine TauCeti.ChainComplex.cap_naturality _ _ _ _ _ _ _ _
    (TopPair.rightAlexanderWhitneyDiagonal_naturality f u) ?_ p q d h α
  ext m
  exact (leftUnitor_naturality ((TopPair.singularChainComplexMap f S).f m)).symm

/-- **Degree-zero unit law for `TopPair.rightSingularCap`**: capping on the right with the constant
unit cocycle `1_X ∈ H^0(X; k)` acts as the identity on `H_d(X, A; S)`. -/
@[simp]
lemma rightSingularCap_unit (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (S : C) (d : ℕ) :
    P.rightSingularCap k (λ_ S).inv 0 d d (Nat.zero_add d)
        ((P.fst.singularCochainComplex (𝟙_ C) k (𝟙_ C)).homologyπ 0
          (P.fst.constSingularCocycle k (𝟙 (𝟙_ C)))) =
      𝟙 (P.singularHomology S d) := by
  let a : ((tensorLeft (𝟙_ C)).mapHomologicalComplex _).obj (P.singularChainComplex S) ⟶
      P.singularChainComplex S :=
    { f := fun m ↦ (λ_ ((P.singularChainComplex S).X m)).hom
      comm' := fun _ _ _ ↦ (leftUnitor_naturality _).symm }
  have ha : ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ S).hom) ≫
        P.singularChainComplexπ S =
      ((tensorLeft (𝟙_ C)).mapHomologicalComplex _).map (P.singularChainComplexπ S) ≫ a := by
    ext m
    exact (congrArg (· ≫ (P.singularChainComplexπ S).f m)
      (SSet.chainComplexPairing_leftUnitor_hom_f _ _ _)).trans
      (leftUnitor_naturality ((P.singularChainComplexπ S).f m)).symm
  have hch : TauCeti.ChainComplex.capChain k (P.rightAlexanderWhitneyDiagonal (λ_ S).inv) a
      0 d d (Nat.zero_add d) ((TopCat.toSSet.obj P.fst).constCochain (𝟙 (𝟙_ C))) =
      𝟙 ((P.singularChainComplex S).X d) := by
    rw [← cancel_epi ((P.singularChainComplexπ S).f d)]
    have hcn := TauCeti.ChainComplex.capChain_naturality (k := k)
      (P.rightAlexanderWhitneyDiagonal (λ_ S).inv) a
      (P.fst.alexanderWhitneyDiagonal (λ_ S).inv)
      ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ S).hom)
      (P.singularChainComplexπ S) (𝟙 _) (P.singularChainComplexπ S) (P.singularChainComplexπ S)
      (P.singularChainComplexπ_rightAlexanderWhitneyDiagonal (λ_ S).inv) ha 0 d d
      (Nat.zero_add d) ((TopCat.toSSet.obj P.fst).constCochain (𝟙 (𝟙_ C)))
    rw [HomologicalComplex.id_f, Category.id_comp, TauCeti.capChain_unit] at hcn
    simpa using hcn.symm
  have hcyc : TauCeti.ChainComplex.capCycles k (P.rightAlexanderWhitneyDiagonal (λ_ S).inv) a
      0 d d (Nat.zero_add d) (P.fst.constSingularCocycle k (𝟙 (𝟙_ C))) =
      𝟙 ((P.singularChainComplex S).cycles d) := by
    rw [← cancel_mono ((P.singularChainComplex S).iCycles d),
      TauCeti.ChainComplex.capCycles_i, TopCat.iCycles_constSingularCocycle, hch,
      Category.comp_id, Category.id_comp]
  rw [rightSingularCap, ← cancel_epi ((P.singularChainComplex S).homologyπ d),
    TauCeti.ChainComplex.cap_homologyπ, hcyc, Category.id_comp, Category.comp_id]

/-- **Kronecker adjointness for `TopPair.rightSingularCap`**: for an absolute class
`α ∈ H^p(X; R, 𝟙_ C)` and a relative class `β ∈ H^q(X, A; S, N)` with `p + q = d`, evaluating `β`
on `α ⌢_R μ` agrees with evaluating the absolute–relative cup product `α ⌣_rel β` on `μ`. -/
theorem rightSingularCap_comp_singularKronecker (P : TopPair.{w}) (k : Type*) [CommRing k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (p q d : ℕ) (h : p + q = d)
    (α : P.fst.singularCohomology R k (𝟙_ C) p) (β : P.singularCohomology S k N q) :
    P.rightSingularCap k u p q d h α ≫ P.singularKronecker k q β =
      P.singularKronecker k d (P.singularCup k u (λ_ N).hom p q d h α β) := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  rw [rightSingularCap, TopPair.singularKronecker_def, TopPair.singularKronecker_def,
    TopPair.singularCup_def]
  exact TauCeti.ChainComplex.cap_comp_kronecker _ _ (λ_ N).hom p q d h φ ψ ψ
    (leftUnitor_naturality _).symm

/-- Capping a relative cohomology class `β ∈ H^d(X, A; 𝟙_ C)` on the left in degree `(d, 0)` and
evaluating the constant unit cocycle on `X` recovers the relative Kronecker map of `β`. -/
theorem singularCap_comp_constSingularCocycle_kronecker (P : TopPair.{w}) (k : Type*)
    [CommRing k] [Linear k C] [MonoidalLinear k C] (d : ℕ) (h : d + 0 = d)
    (β : P.singularCohomology (𝟙_ C) k (𝟙_ C) d) :
    P.singularCap k (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom d 0 d h β ≫
        P.fst.singularKronecker k 0
          ((P.fst.singularCochainComplex (𝟙_ C) k (𝟙_ C)).homologyπ 0
            (P.fst.constSingularCocycle k (𝟙 (𝟙_ C)))) =
      P.singularKronecker k d β := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ d β
  rw [TopPair.singularCap_def, TopCat.singularKronecker_def, TopPair.singularKronecker_def]
  refine (TauCeti.ChainComplex.cap_comp_kronecker _ _ (λ_ (𝟙_ C)).hom d 0 d h φ
    (P.fst.constSingularCocycle k (𝟙 (𝟙_ C)))
    (P.fst.constSingularCocycle k (𝟙 (𝟙_ C))) ?_).trans ?_
  · rw [SSet.chainComplexPairing_leftUnitor_hom_f]
    exact (leftUnitor_naturality _).symm
  · congr 1
    rw [TauCeti.ChainComplex.cup_homologyπ]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [TauCeti.ChainComplex.iCycles_cupCycles, TopCat.iCycles_constSingularCocycle]
    let φ' : (P.singularChainComplex (𝟙_ C)).X d ⟶ 𝟙_ C :=
      (P.singularCochainComplex (𝟙_ C) k (𝟙_ C)).iCycles d φ
    change TauCeti.ChainComplex.cupCochain k (P.alexanderWhitneyDiagonal (λ_ (𝟙_ C)).inv)
      (λ_ (𝟙_ C)).hom d 0 d h φ' ((TopCat.toSSet.obj P.fst).constCochain (𝟙 (𝟙_ C))) = φ'
    rw [← cancel_epi ((P.singularChainComplexπ (𝟙_ C)).f d)]
    have hnat := (TauCeti.ChainComplex.cupCochain_naturality (k := k)
      (P.alexanderWhitneyDiagonal (λ_ (𝟙_ C)).inv) (λ_ (𝟙_ C)).hom
      (P.fst.alexanderWhitneyDiagonal (λ_ (𝟙_ C)).inv)
      (P.singularChainComplexπ (𝟙_ C)) (P.singularChainComplexπ (𝟙_ C)) (𝟙 _)
      (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal P (λ_ (𝟙_ C)).inv)
      d 0 d h φ' ((TopCat.toSSet.obj P.fst).constCochain (𝟙 (𝟙_ C)))).symm
    rw [HomologicalComplex.id_f, Category.id_comp] at hnat
    exact hnat.trans (TopCat.cupCochain_constCochain_right P.fst (η := 𝟙 (𝟙_ C))
      (by monoidal) (by monoidal) h _)

end RightCapGeneral

section LefschetzPair

attribute [local instance high] ModuleCat.hasColimitsOfShape

variable (R : Type w) [CommRing R]

/-- **Left relative cap product with a fixed relative class** `μ ∈ H_d(X, A; R)` for `p + q = d`,
sending a relative cohomology class `α ∈ H^p(X, A; R)` to `α ⌢_L μ ∈ H_q(X; R)`. -/
def leftSingularCapWith {p q d : ℕ} (h : p + q = d) (P : TopPair.{w})
    (μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d) :
    P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p →ₗ[R]
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) where
  toFun α :=
    P.singularCap R (λ_ (𝟙_ (ModuleCat.{w} R))).inv (λ_ (𝟙_ (ModuleCat.{w} R))).hom p q d h α μ
  map_add' α β := by simp
  map_smul' r α := by simp

/-- Definitional expansion of `TopPair.leftSingularCapWith` as evaluation of
`TopPair.singularCap` at `μ`. -/
lemma leftSingularCapWith_def {p q d : ℕ} (h : p + q = d) (P : TopPair.{w})
    (μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d) :
    leftSingularCapWith R h P μ =
      { toFun := fun α ↦ P.singularCap R (λ_ (𝟙_ (ModuleCat.{w} R))).inv
          (λ_ (𝟙_ (ModuleCat.{w} R))).hom p q d h α μ
        map_add' := fun α β ↦ by simp
        map_smul' := fun r α ↦ by simp } :=
  rfl

/-- Evaluation formula for `TopPair.leftSingularCapWith` on a relative cohomology class `α`. -/
@[simp, grind =]
lemma leftSingularCapWith_apply {p q d : ℕ} (h : p + q = d) (P : TopPair.{w})
    (μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d)
    (α : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p) :
    leftSingularCapWith R h P μ α =
      P.singularCap R (λ_ (𝟙_ (ModuleCat.{w} R))).inv
        (λ_ (𝟙_ (ModuleCat.{w} R))).hom p q d h α μ :=
  rfl

/-- **Right relative cap product with a fixed relative class** `μ ∈ H_d(X, A; R)` for `p + q = d`,
sending an absolute cohomology class `α ∈ H^p(X; R)` to `α ⌢_R μ ∈ H_q(X, A; R)`. -/
def rightSingularCapWith {p q d : ℕ} (h : p + q = d) (P : TopPair.{w})
    (μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d) :
    P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p →ₗ[R]
      P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q where
  toFun α := P.rightSingularCap R (λ_ (𝟙_ (ModuleCat.{w} R))).inv p q d h α μ
  map_add' α β := by simp
  map_smul' r α := by simp

/-- Definitional expansion of `TopPair.rightSingularCapWith` as evaluation of
`TopPair.rightSingularCap` at `μ`. -/
lemma rightSingularCapWith_def {p q d : ℕ} (h : p + q = d) (P : TopPair.{w})
    (μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d) :
    rightSingularCapWith R h P μ =
      { toFun := fun α ↦ P.rightSingularCap R (λ_ (𝟙_ (ModuleCat.{w} R))).inv p q d h α μ
        map_add' := fun α β ↦ by simp
        map_smul' := fun r α ↦ by simp } :=
  rfl

/-- Evaluation formula for `TopPair.rightSingularCapWith` on an absolute cohomology class `α`. -/
@[simp, grind =]
lemma rightSingularCapWith_apply {p q d : ℕ} (h : p + q = d) (P : TopPair.{w})
    (μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d)
    (α : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p) :
    rightSingularCapWith R h P μ α =
      P.rightSingularCap R (λ_ (𝟙_ (ModuleCat.{w} R))).inv p q d h α μ :=
  rfl

/-- Module-level Kronecker adjointness for `TopPair.rightSingularCapWith`: evaluating a relative
class `β ∈ H^q(X, A; R)` on `α ⌢_R μ` equals evaluating `α ⌣_rel β` on `μ`. -/
lemma singularKronecker_rightSingularCapWith {p q d : ℕ} (h : p + q = d) (P : TopPair.{w})
    (μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d)
    (α : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p)
    (β : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q) :
    P.singularKronecker R q β (rightSingularCapWith R h P μ α) =
      P.singularKronecker R d
        (P.singularCup R (λ_ (𝟙_ (ModuleCat.{w} R))).inv
          (λ_ (𝟙_ (ModuleCat.{w} R))).hom p q d h α β) μ :=
  ConcreteCategory.congr_hom
    (P.rightSingularCap_comp_singularKronecker R (λ_ (𝟙_ (ModuleCat.{w} R))).inv p q d h α β) μ

end LefschetzPair

end TopPair

end

end
