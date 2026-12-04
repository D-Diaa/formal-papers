module

public import PaperLib.AlgebraicTopology.Singular.WangSequence.Betti
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Topology.Circle.MatrixAction

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.MappingTorus.FirstCohomology
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Naturality
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Refl
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Torsion
import TauCeti.AlgebraicTopology.Singular.Point

/-!
# Wang Sequence, Monodromy Fixed-Coinvariant Exact Bridge, and JSJ Torus Bundles

This module develops an algebraic-topological bridge between the Wang sequence of a mapping torus
`TauCeti.MappingTorus φ`, semiconjugacy naturality of the Wang connecting morphism `wangδ` and
fiber inclusion `wangInclusion`, the monodromy-fixed submodule paired with `Betti`'s
coinvariant-to-invariant short exact sequence over arbitrary rings, and explicit homology
calculations for torus-fibered mapping tori `Circle × Circle ≃ₜ Circle × Circle` induced by
`GL (Fin 2) ℤ` and `TauCeti.torusGluing`, including Sol/Anosov and Nil/Dehn-twist JSJ
torus-bundle witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `wangInclusion_eq_homologyMap_fibreInclusionChainMap`:
  equality between `wangInclusion` and `homologyMap (fibreInclusionChainMap φ R)`, together with
  `monodromy_comp_wangInclusion`, `wangInclusion_comp_wangδ`, `wang_exact_shortComplex`,
  `coverChainMap_eq_cylinder_comp_wangInclusion`, and `singularChainHomotopy_homologyMap_eq`.
* `PaperLib.AlgebraicTopology.MappingTorusWang.wangδ_naturality_semiconj`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.wangInclusion_naturality_semiconj`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.wangEndomorphism_naturality_semiconj`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.monodromy_naturality_semiconj`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.wangMappingConeMap_homologyMap_naturality`:
  naturality of the Wang sequence under continuous maps `g : C(F, G)` satisfying
  `Function.Semiconj g φ ψ`.
* `PaperLib.AlgebraicTopology.MappingTorusWang.monodromyFixed`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.wangCokernelInclusion_mk_eq_wangInclusion`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.monodromyFixed_wangCokernel_exact`:
  characterization of monodromy-fixed fiber homology and exactness of `Betti`'s
  coinvariant-to-invariant short exact sequence over any ring `k`, together with
  `wangCokernelEquiv` compatibility over a commutative ring and `Mono`/`Epi`/`IsIso` criteria for
  `wangInclusion`.
* `PaperLib.AlgebraicTopology.MappingTorusWang.torusHomeomorphMonodromyFixedEquiv`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.torusHomeomorphWangCokernelEquiv`,
  `PaperLib.AlgebraicTopology.MappingTorusWang.torusGluingMonodromyFixedEquiv`:
  explicit identification of monodromy invariants and Wang coinvariants for `GL (Fin 2) ℤ` and
  `TauCeti.torusGluing` actions on `Circle × Circle`.
* Concrete Sol/Anosov (`!![2, 1; 1, 1]`) and Nil/Dehn-twist (`!![1, 2; 0, 1]`) JSJ torus-bundle
  witnesses.

## References

* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  no. 1, 33–38, doi:10.1215/s0012-7094-49-01603-8.
* P. Scott, *The Geometries of 3-Manifolds*, Bull. London Math. Soc. 15 (1983), no. 5, 401–487,
  doi:10.1112/blms/15.5.401.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Limits
open TauCeti TauCeti.MappingTorus

namespace PaperLib.AlgebraicTopology.MappingTorusWang

universe w v u

section WangBridgeAndNaturality

variable {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)
variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The Wang inclusion agrees with the homology map of `fibreInclusionChainMap`. -/
theorem wangInclusion_eq_homologyMap_fibreInclusionChainMap (n : ℕ) :
    wangInclusion φ R n = homologyMap (fibreInclusionChainMap φ R) n := by
  rw [wangInclusion_def, singularHomologyMap_incl_eq]

/-- Precomposing the Wang inclusion with monodromy leaves the Wang inclusion unchanged on
homology. -/
@[reassoc]
theorem monodromy_comp_wangInclusion (n : ℕ) :
    homologyMap (monodromyChainMap φ R) n ≫ wangInclusion φ R n = wangInclusion φ R n := by
  rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  exact homologyMap_monodromy_comp_incl φ R n

/-- On homology, the covering map from `F × ℝ` factors through the projection to `F` followed by
the Wang inclusion. -/
theorem coverChainMap_eq_cylinder_comp_wangInclusion (n : ℕ) :
    homologyMap (coverChainMap φ R) n =
      (cylinderHomologyIso F R n).hom ≫ wangInclusion φ R n := by
  rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  exact homologyMap_coverChainMap φ R n

/-- The singular chain homotopy yields equality on homology between monodromy followed by fiber
inclusion and the fiber inclusion itself. -/
theorem singularChainHomotopy_homologyMap_eq (n : ℕ) :
    homologyMap (monodromyChainMap φ R ≫ fibreInclusionChainMap φ R) n =
      homologyMap (fibreInclusionChainMap φ R) n :=
  (singularChainHomotopy φ R).homologyMap_eq n

/-- The Wang inclusion followed by the cyclic-cover connecting morphism `wangδ` vanishes. -/
@[reassoc]
theorem wangInclusion_comp_wangδ (n : ℕ) :
    wangInclusion φ R (n + 1) ≫ wangδ φ R n = 0 := by
  rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  exact homologyMap_fibreInclusionChainMap_comp_wangδ φ R n

/-- Exactness of the Wang short complex `H_{n+1}(F) ⟶ H_{n+1}(T_φ) ⟶ H_n(F)` built from
`wangInclusion` and `wangδ`. -/
theorem wang_exact_shortComplex (n : ℕ) :
    (ShortComplex.mk (wangInclusion φ R (n + 1)) (wangδ φ R n)
      (wangInclusion_comp_wangδ φ R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (wang_exact₃ φ R n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp (wangInclusion φ R (n + 1))).trans
      ((wangInclusion_eq_homologyMap_fibreInclusionChainMap φ R (n + 1)).trans
        (Category.comp_id _).symm))
    ((Category.id_comp (wangδ φ R n)).trans (Category.comp_id _).symm)

section SemiconjNaturality

variable {G : Type w} [TopologicalSpace G] (ψ : G ≃ₜ G)
variable (g : C(F, G))

/-- The singular chain map on the infinite cyclic cylinder `F × ℝ ⟶ G × ℝ` induced by `g × id`. -/
def cylinderChainMap :
    ((singularChainComplexFunctor A).obj R).obj (TopCat.of (F × ℝ)) ⟶
      ((singularChainComplexFunctor A).obj R).obj (TopCat.of (G × ℝ)) :=
  ((singularChainComplexFunctor A).obj R).map
    (TopCat.ofHom (g.prodMap (ContinuousMap.id ℝ)))

/-- Definitional characterization of `cylinderChainMap`. -/
theorem cylinderChainMap_def :
    cylinderChainMap R g =
      ((singularChainComplexFunctor A).obj R).map
        (TopCat.ofHom (g.prodMap (ContinuousMap.id ℝ))) := by
  rfl

/-- The cylinder chain map intertwines the deck transformations of the cyclic covers. -/
@[reassoc]
theorem deckChainMap_comp_cylinderChainMap (h : Function.Semiconj g φ ψ) :
    deckChainMap φ R ≫ cylinderChainMap R g =
      cylinderChainMap R g ≫ deckChainMap ψ R := by
  rw [deckChainMap_def, deckChainMap_def, cylinderChainMap_def,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext ⟨x, t⟩
  · simp [(h x).symm]
  · simp

/-- The cylinder chain map intertwines the covering maps to the mapping tori. -/
@[reassoc]
theorem coverChainMap_comp_mappingTorusChainMap (h : Function.Semiconj g φ ψ) :
    coverChainMap φ R ≫ mappingTorusChainMap φ R ψ g h =
      cylinderChainMap R g ≫ coverChainMap ψ R := by
  rw [coverChainMap_def, coverChainMap_def, mappingTorusChainMap_def, cylinderChainMap_def,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext ⟨x, t⟩
  simp

/-- The morphism of infinite-cyclic-cover short complexes induced by a semiconjugating map. -/
def cyclicCoverShortComplexHom (h : Function.Semiconj g φ ψ) :
    cyclicCoverShortComplex φ R ⟶ cyclicCoverShortComplex ψ R :=
  ShortComplex.homMk (cylinderChainMap R g) (cylinderChainMap R g)
    (mappingTorusChainMap φ R ψ g h)
    (by
      change cylinderChainMap R g ≫ (𝟙 _ - deckChainMap ψ R) =
        (𝟙 _ - deckChainMap φ R) ≫ cylinderChainMap R g
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
        deckChainMap_comp_cylinderChainMap φ R ψ g h])
    (coverChainMap_comp_mappingTorusChainMap φ R ψ g h).symm

/-- Definitional characterization of `cyclicCoverShortComplexHom`. -/
theorem cyclicCoverShortComplexHom_def (h : Function.Semiconj g φ ψ) :
    cyclicCoverShortComplexHom φ R ψ g h =
      ShortComplex.homMk (cylinderChainMap R g) (cylinderChainMap R g)
        (mappingTorusChainMap φ R ψ g h)
        (by
          change cylinderChainMap R g ≫ (𝟙 _ - deckChainMap ψ R) =
            (𝟙 _ - deckChainMap φ R) ≫ cylinderChainMap R g
          rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
            deckChainMap_comp_cylinderChainMap φ R ψ g h])
        (coverChainMap_comp_mappingTorusChainMap φ R ψ g h).symm := by
  rfl

/-- Left component of `cyclicCoverShortComplexHom`. -/
@[simp]
theorem cyclicCoverShortComplexHom_τ₁ (h : Function.Semiconj g φ ψ) :
    (cyclicCoverShortComplexHom φ R ψ g h).τ₁ = cylinderChainMap R g := by
  rfl

/-- Middle component of `cyclicCoverShortComplexHom`. -/
@[simp]
theorem cyclicCoverShortComplexHom_τ₂ (h : Function.Semiconj g φ ψ) :
    (cyclicCoverShortComplexHom φ R ψ g h).τ₂ = cylinderChainMap R g := by
  rfl

/-- Right component of `cyclicCoverShortComplexHom`. -/
@[simp]
theorem cyclicCoverShortComplexHom_τ₃ (h : Function.Semiconj g φ ψ) :
    (cyclicCoverShortComplexHom φ R ψ g h).τ₃ = mappingTorusChainMap φ R ψ g h := by
  rfl

/-- Naturality of `cylinderHomologyIso` under a continuous map `g : C(F, G)`. -/
@[reassoc]
theorem cylinderHomologyIso_hom_naturality (n : ℕ) :
    homologyMap (cylinderChainMap R g) n ≫ (cylinderHomologyIso G R n).hom =
      (cylinderHomologyIso F R n).hom ≫ homologyMap (fibreChainMap R g) n := by
  rw [cylinderHomologyIso_hom, cylinderHomologyIso_hom, cylinderChainMap_def, fibreChainMap_def,
    ← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  ext ⟨x, t⟩
  simp

/-- **Naturality of the Wang connecting morphism.** A continuous map `g : C(F, G)` satisfying
`Function.Semiconj g φ ψ` intertwines `wangδ φ R n` and `wangδ ψ R n`. -/
@[reassoc]
theorem wangδ_naturality_semiconj (h : Function.Semiconj g φ ψ) (n : ℕ) :
    wangδ φ R n ≫ homologyMap (fibreChainMap R g) n =
      homologyMap (mappingTorusChainMap φ R ψ g h) (n + 1) ≫ wangδ ψ R n := by
  have hw {X : Type w} [TopologicalSpace X] (χ : X ≃ₜ X) :
      wangδ χ R n =
        (cyclicCoverShortComplex_shortExact χ R).δ (n + 1) n (by simp) ≫
          (cylinderHomologyIso X R n).hom := by
    rw [wangδ_def, cylinderHomologyIso_hom]
  have hδ := HomologicalComplex.HomologySequence.δ_naturality
    (hS₁ := cyclicCoverShortComplex_shortExact φ R)
    (hS₂ := cyclicCoverShortComplex_shortExact ψ R)
    (cyclicCoverShortComplexHom φ R ψ g h) (n + 1) n (by simp)
  simp only [cyclicCoverShortComplexHom_τ₁, cyclicCoverShortComplexHom_τ₃] at hδ
  rw [hw φ, hw ψ, Category.assoc, ← cylinderHomologyIso_hom_naturality, ← Category.assoc,
    hδ, Category.assoc]

/-- **Naturality of the Wang inclusion.** A continuous map `g : C(F, G)` satisfying
`Function.Semiconj g φ ψ` intertwines `wangInclusion φ R n` and `wangInclusion ψ R n`. -/
@[reassoc]
theorem wangInclusion_naturality_semiconj (h : Function.Semiconj g φ ψ) (n : ℕ) :
    wangInclusion φ R n ≫ homologyMap (mappingTorusChainMap φ R ψ g h) n =
      homologyMap (fibreChainMap R g) n ≫ wangInclusion ψ R n := by
  rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap,
    wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  change homologyMap (fibreInclusionChainMap φ R) n ≫
      homologyMap (mappingTorusChainMap φ R ψ g h) n =
    homologyMap (fibreChainMap R g) n ≫ homologyMap (fibreInclusionChainMap ψ R) n
  rw [← homologyMap_comp, ← homologyMap_comp,
    fibreInclusionChainMap_comp_mappingTorusChainMap]

/-- **Naturality of the Wang endomorphism.** On fiber homology, `g_*` commutes with `id - φ_*`. -/
@[reassoc]
theorem wangEndomorphism_naturality_semiconj (h : Function.Semiconj g φ ψ) (n : ℕ) :
    homologyMap (wangEndomorphism φ R) n ≫ homologyMap (fibreChainMap R g) n =
      homologyMap (fibreChainMap R g) n ≫ homologyMap (wangEndomorphism ψ R) n := by
  rw [← homologyMap_comp, ← homologyMap_comp, wangEndomorphism_comp_fibreChainMap φ R ψ g h]

/-- On fiber homology, `g_*` intertwines the monodromies `φ_*` and `ψ_*`. -/
@[reassoc]
theorem monodromy_naturality_semiconj (h : Function.Semiconj g φ ψ) (n : ℕ) :
    homologyMap (monodromyChainMap φ R) n ≫ homologyMap (fibreChainMap R g) n =
      homologyMap (fibreChainMap R g) n ≫ homologyMap (monodromyChainMap ψ R) n := by
  rw [← homologyMap_comp, ← homologyMap_comp, monodromyChainMap_comp_fibreChainMap φ R ψ g h]

/-- On homology, the Wang mapping-cone map is natural under semiconjugating maps. -/
@[reassoc]
theorem wangMappingConeMap_homologyMap_naturality (h : Function.Semiconj g φ ψ) (n : ℕ) :
    homologyMap (wangMappingConeMapOfSemiconj φ R ψ g h) n ≫
        homologyMap (wangMappingConeMap ψ R) n =
      homologyMap (wangMappingConeMap φ R) n ≫
        homologyMap (mappingTorusChainMap φ R ψ g h) n := by
  rw [← homologyMap_comp, ← homologyMap_comp, wangMappingConeMap_naturality]

/-- A homeomorphism `θ : F ≃ₜ G` semiconjugating `φ` to `ψ` induces an isomorphism on mapping-torus
singular homology in every degree. -/
theorem isIso_mappingTorusChainMap_of_semiconj_homeomorph (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (n : ℕ) :
    IsIso (homologyMap (mappingTorusChainMap φ R ψ ⟨θ, θ.continuous⟩ hθ) n) := by
  let hinv : Function.Semiconj (⟨θ.symm, θ.symm.continuous⟩ : C(G, F)) ψ φ :=
    hθ.inverse_left θ.left_inv θ.right_inv
  refine ⟨⟨homologyMap (mappingTorusChainMap ψ R φ ⟨θ.symm, θ.symm.continuous⟩ hinv) n, ?_, ?_⟩⟩
  · rw [← homologyMap_comp, mappingTorusChainMap_def, mappingTorusChainMap_def, ← Functor.map_comp]
    have hcomp : TopCat.ofHom (map φ ψ ⟨θ, θ.continuous⟩ hθ) ≫
        TopCat.ofHom (map ψ φ ⟨θ.symm, θ.symm.continuous⟩ hinv) =
        𝟙 (TopCat.of (MappingTorus φ)) := by
      ext z
      obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
      simp
    rw [hcomp, CategoryTheory.Functor.map_id, homologyMap_id]
  · rw [← homologyMap_comp, mappingTorusChainMap_def, mappingTorusChainMap_def, ← Functor.map_comp]
    have hcomp : TopCat.ofHom (map ψ φ ⟨θ.symm, θ.symm.continuous⟩ hinv) ≫
        TopCat.ofHom (map φ ψ ⟨θ, θ.continuous⟩ hθ) =
        𝟙 (TopCat.of (MappingTorus ψ)) := by
      ext z
      obtain ⟨⟨y, t⟩, rfl⟩ := mk_surjective ψ z
      simp
    rw [hcomp, CategoryTheory.Functor.map_id, homologyMap_id]

end SemiconjNaturality

end WangBridgeAndNaturality

section MonodromyFixedAndWangCokernel

variable {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- The monodromy-fixed submodule `ker (id - φ_{*,n})` in `H_n(F; k)`. -/
def monodromyFixed (k : Type w) [Ring k] (n : ℕ) :
    Submodule k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n) :=
  LinearMap.ker (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom)

/-- Definitional characterization of `monodromyFixed`. -/
theorem monodromyFixed_def (k : Type w) [Ring k] (n : ℕ) :
    monodromyFixed φ k n =
      LinearMap.ker (LinearMap.id -
        (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom) := by
  rfl

/-- An element of `H_n(F; k)` lies in `monodromyFixed φ k n` iff it is fixed by `φ_{*,n}`. -/
@[simp]
theorem mem_monodromyFixed_iff {k : Type w} [Ring k] {n : ℕ}
    (x : (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n) :
    x ∈ monodromyFixed φ k n ↔
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom x = x := by
  rw [monodromyFixed_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, eq_comm]

/-- On a coinvariant quotient class, `Betti`'s `wangCokernelInclusion` agrees with
`wangInclusion`. -/
theorem wangCokernelInclusion_mk_eq_wangInclusion (k : Type w) [Ring k] (n : ℕ)
    (x : (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n) :
    wangCokernelInclusion φ n (Submodule.Quotient.mk x) =
      (wangInclusion φ (ModuleCat.of k k) n).hom x := by
  rw [wangCokernelInclusion_mk, wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  rfl

/-- **Exactness of the monodromy fixed-point / Wang coinvariant sequence over any ring `k`.** -/
theorem monodromyFixed_wangCokernel_exact (k : Type w) [Ring k] (n : ℕ) :
    LinearMap.range (wangδ φ (ModuleCat.of k k) n).hom = monodromyFixed φ k n ∧
    LinearMap.ker (wangInclusion φ (ModuleCat.of k k) (n + 1)).hom =
      LinearMap.range
        (LinearMap.id -
          (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom) ∧
    (wangShortComplex φ (k := k) n).ShortExact ∧
    (IsSplitMono (wangShortComplex φ (k := k) n).f ↔
      IsSplitEpi (wangShortComplex φ (k := k) n).g) := by
  refine ⟨range_wangδ_eq_ker φ n, ?_, wangShortComplex_shortExact φ n,
    (wangShortComplex_shortExact φ n).isSplitMono_f_iff_isSplitEpi_g⟩
  rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  exact ker_homologyMap_fibreInclusionChainMap_ring φ (n + 1)

/-- Over a commutative ring `k`, `wangCokernelInclusion` agrees with `wangCokernelEquiv` into
`H_n(T_φ; k)`. -/
theorem wangCokernelInclusion_eq_wangCokernelEquiv {k : Type w} [CommRing k] (n : ℕ)
    (q : ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n) ⧸
        LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom)) :
    wangCokernelInclusion φ n q = (wangCokernelEquiv φ n q : _) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [wangCokernelInclusion_mk, coe_wangCokernelEquiv_mk]

/-- Over a commutative ring `k`, `monodromyFixed_wangCokernel_exact` together with compatibility
with `TauCeti.MappingTorus.wangCokernelEquiv`. -/
theorem monodromyFixed_wangCokernel_commRing_exact {k : Type w} [CommRing k] (n : ℕ) :
    LinearMap.range (wangδ φ (ModuleCat.of k k) n).hom = monodromyFixed φ k n ∧
    LinearMap.ker (wangInclusion φ (ModuleCat.of k k) (n + 1)).hom =
      LinearMap.range
        (LinearMap.id -
          (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom) ∧
    (wangShortComplex φ (k := k) n).ShortExact ∧
    (IsSplitMono (wangShortComplex φ (k := k) n).f ↔
      IsSplitEpi (wangShortComplex φ (k := k) n).g) ∧
    ∀ q, (wangCokernelEquiv φ (k := k) (n + 1) q : _) =
      wangCokernelInclusion φ (k := k) (n + 1) q :=
  ⟨(monodromyFixed_wangCokernel_exact φ k n).1,
    (monodromyFixed_wangCokernel_exact φ k n).2.1,
    (monodromyFixed_wangCokernel_exact φ k n).2.2.1,
    (monodromyFixed_wangCokernel_exact φ k n).2.2.2,
    fun q ↦ (wangCokernelInclusion_eq_wangCokernelEquiv φ (n + 1) q).symm⟩

section MonoEpiIsIsoCriteria

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The Wang inclusion in degree `n` is a monomorphism iff `φ_{*,n} = 𝟙`. -/
theorem wangInclusion_mono_iff (n : ℕ) :
    Mono (wangInclusion φ R n) ↔ homologyMap (monodromyChainMap φ R) n = 𝟙 _ := by
  rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  have hmono := (wang_exact₂ φ R n).mono_g_iff
  simp only [homologyMap_wangEndomorphism, sub_eq_zero, eq_comm] at hmono
  exact hmono

/-- If monodromy acts as the identity on `H_n(F; R)`, then `wangInclusion φ R n` is a
monomorphism. -/
theorem wangInclusion_mono_of_monodromy_eq_id (n : ℕ)
    (hφ : homologyMap (monodromyChainMap φ R) n = 𝟙 _) :
    Mono (wangInclusion φ R n) :=
  (wangInclusion_mono_iff φ R n).2 hφ

/-- The Wang inclusion in degree `n + 1` is an epimorphism iff `wangδ φ R n = 0`. -/
theorem wangInclusion_epi_succ_iff_wangδ_eq_zero (n : ℕ) :
    Epi (wangInclusion φ R (n + 1)) ↔ wangδ φ R n = 0 := by
  rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
  exact (wang_exact₃ φ R n).epi_f_iff

/-- **Epimorphism criterion.** The Wang inclusion in degree `n + 1` is an epimorphism iff
`id - φ_{*,n}` is a monomorphism on `H_n(F; R)`. -/
theorem wangInclusion_epi_succ_iff (n : ℕ) :
    Epi (wangInclusion φ R (n + 1)) ↔ Mono (homologyMap (wangEndomorphism φ R) n) := by
  rw [wangInclusion_epi_succ_iff_wangδ_eq_zero]
  exact (wang_exact₁ φ R n).mono_g_iff.symm

/-- In degree zero, the Wang inclusion is an isomorphism iff `φ_{*,0} = 𝟙`. -/
theorem wangInclusion_isIso_zero_iff :
    IsIso (wangInclusion φ R 0) ↔ homologyMap (monodromyChainMap φ R) 0 = 𝟙 _ := by
  have hepi : Epi (wangInclusion φ R 0) := by
    rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
    exact epi_homologyMap_fibreInclusionChainMap_zero φ R
  constructor
  · intro _
    exact (wangInclusion_mono_iff φ R 0).1 inferInstance
  · intro h0
    have := wangInclusion_mono_of_monodromy_eq_id φ R 0 h0
    exact isIso_of_mono_of_epi _

/-- **Isomorphism criterion.** The Wang inclusion in degree `n + 1` is an isomorphism iff
`φ_{*,n+1} = 𝟙` and `id - φ_{*,n}` is a monomorphism. -/
theorem wangInclusion_isIso_iff (n : ℕ) :
    IsIso (wangInclusion φ R (n + 1)) ↔
      homologyMap (monodromyChainMap φ R) (n + 1) = 𝟙 _ ∧
        Mono (homologyMap (wangEndomorphism φ R) n) := by
  constructor
  · intro _
    exact ⟨(wangInclusion_mono_iff φ R (n + 1)).1 inferInstance,
      (wangInclusion_epi_succ_iff φ R n).1 inferInstance⟩
  · rintro ⟨h1, h0⟩
    have := (wangInclusion_mono_iff φ R (n + 1)).2 h1
    have := (wangInclusion_epi_succ_iff φ R n).2 h0
    exact isIso_of_mono_of_epi _

/-- If the fiber is path-connected, the degree-zero Wang inclusion is an isomorphism. -/
theorem wangInclusion_isIso_zero_of_pathConnectedSpace [PathConnectedSpace F] :
    IsIso (wangInclusion φ R 0) :=
  (wangInclusion_isIso_zero_iff φ R).2 (homologyMap_monodromyChainMap_zero φ R)

/-- If the fiber is contractible, `wangδ φ R 0` is an isomorphism `H₁(T_φ; R) ≅ H₀(F; R)`. -/
theorem isIso_wangδ_zero_of_contractibleSpace [ContractibleSpace F] :
    IsIso (wangδ φ R 0) := by
  have hzero : IsZero (((singularHomologyFunctor A 1).obj R).obj (TopCat.of F)) :=
    isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of F) one_ne_zero
  have hinc : wangInclusion φ R 1 = 0 := hzero.eq_of_src _ _
  have hmono : Mono (wangδ φ R 0) := (wang_exact_shortComplex φ R 0).mono_g hinc
  exact isIso_of_mono_of_epi _

/-- For the identity monodromy `Homeomorph.refl F`, the Wang sequence splits into short exact
sequences `0 ⟶ H_{n+1}(F) ⟶ H_{n+1}(T_id) ⟶ H_n(F) ⟶ 0`. -/
theorem shortExact_wangInclusion_refl (n : ℕ) :
    (ShortComplex.mk (wangInclusion (Homeomorph.refl F) R (n + 1))
      (wangδ (Homeomorph.refl F) R n)
      (wangInclusion_comp_wangδ (Homeomorph.refl F) R n)).ShortExact := by
  refine ShortComplex.ShortExact.mk' (wang_exact_shortComplex (Homeomorph.refl F) R n) ?_ ?_
  · change Mono (wangInclusion (Homeomorph.refl F) R (n + 1))
    rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
    exact mono_homologyMap_fibreInclusionChainMap_refl F R (n + 1)
  · exact epi_wangδ_refl F R n

/-- On singular homology, the mapping torus of the identity is isomorphic to the product
`Circle × F`. -/
theorem nonempty_homologyIso_refl_circleProd (n : ℕ) :
    Nonempty (((singularHomologyFunctor A n).obj R).obj
        (TopCat.of (MappingTorus (Homeomorph.refl F))) ≅
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of (Circle × F))) :=
  ⟨((singularHomologyFunctor A n).obj R).mapIso
    (TopCat.isoOfHomeo (reflCircleHomeomorph (F := F)))⟩

private lemma pointSingularChainHomotopyEquiv_homologyMap_isIso [Unique F] (n : ℕ) :
    IsIso (homologyMap (pointSingularChainHomotopyEquiv R (TopCat.of F)).hom n) := by
  let e := pointSingularChainHomotopyEquiv R (TopCat.of F)
  refine ⟨⟨homologyMap e.inv n, ?_, ?_⟩⟩
  · rw [← homologyMap_comp]
    simpa [homologyMap_id] using e.homotopyHomInvId.homologyMap_eq n
  · rw [← homologyMap_comp]
    simpa [homologyMap_id] using e.homotopyInvHomId.homologyMap_eq n

/-- For a unique (one-point) fiber `F`, the singular homology of `MappingTorus φ` vanishes in every
degree `n ≥ 2`. -/
theorem isZero_uniqueFiber_mappingTorus_homology_ge_two [Unique F] {n : ℕ} (hn : 2 ≤ n) :
    IsZero (((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingTorus φ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hzero_fiber (q : ℕ) (hq : 1 ≤ q) :
      IsZero (((singularHomologyFunctor A q).obj R).obj (TopCat.of F)) := by
    have _ := pointSingularChainHomotopyEquiv_homologyMap_isIso (F := F) R q
    have hX : IsZero (((ChainComplex.single₀ A).obj R).X q) :=
      HomologicalComplex.isZero_single_obj_X (c := ComplexShape.down ℕ) 0 R q (by omega)
    have hiso := asIso (homologyMap (pointSingularChainHomotopyEquiv R (TopCat.of F)).hom q)
    exact (ShortComplex.isZero_homology_of_isZero_X₂
      (S := ((ChainComplex.single₀ A).obj R).sc q) hX).of_iso hiso
  have h1 : IsZero (((singularHomologyFunctor A (m + 2)).obj R).obj (TopCat.of F)) :=
    hzero_fiber (m + 2) (by omega)
  have h2 : IsZero (((singularHomologyFunctor A (m + 1)).obj R).obj (TopCat.of F)) :=
    hzero_fiber (m + 1) (by omega)
  exact (wang_exact_shortComplex φ R (m + 1)).isZero_X₂ (h1.eq_of_src _ _) (h2.eq_of_tgt _ _)

/-- For a unique (one-point) fiber `F`, `H₁(MappingTorus φ; R) ≅ R`. -/
def uniqueFiberMappingTorusHomologyOneIso [Unique F] :
    ((singularHomologyFunctor A 1).obj R).obj (TopCat.of (MappingTorus φ)) ≅ R :=
  let hpt : ((singularHomologyFunctor A 0).obj R).obj (TopCat.of F) ≅ R :=
    { hom := TopCat.singularHomology₀ε (TopCat.of F) R
      inv := singularHomology₀Section R (default : F)
      hom_inv_id := singularHomology₀ε_singularHomology₀Section _ _
      inv_hom_id := singularHomology₀Section_singularHomology₀ε _ _ }
  (@asIso _ _ _ _ (wangδ φ R 0) (isIso_wangδ_zero_of_contractibleSpace φ R)) ≪≫ hpt

end MonoEpiIsIsoCriteria

section ModuleCatCriteria

variable {k : Type w} [Ring k]

/-- Module-category form of `wangInclusion_epi_succ_iff`: `wangInclusion φ (ModuleCat.of k k) (n+1)`
is an epimorphism iff `id - φ_{*,n}` is injective. -/
theorem wangInclusion_epi_succ_moduleCat_iff (n : ℕ) :
    Epi (wangInclusion φ (ModuleCat.of k k) (n + 1)) ↔
      Function.Injective
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom :
          _ →ₗ[k] _) := by
  rw [wangInclusion_epi_succ_iff, ModuleCat.mono_iff_injective]
  simp only [homologyMap_wangEndomorphism, ModuleCat.hom_sub, ModuleCat.hom_id]

/-- Module-category form of `wangInclusion_isIso_iff`. -/
theorem wangInclusion_isIso_moduleCat_iff (n : ℕ) :
    IsIso (wangInclusion φ (ModuleCat.of k k) (n + 1)) ↔
      homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1) = 𝟙 _ ∧
        Function.Injective
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom :
            _ →ₗ[k] _) := by
  rw [wangInclusion_isIso_iff, ModuleCat.mono_iff_injective]
  simp only [homologyMap_wangEndomorphism, ModuleCat.hom_sub, ModuleCat.hom_id]

end ModuleCatCriteria

end MonodromyFixedAndWangCokernel

section TorusBundleAndJSJWitnesses

open Matrix Matrix.GeneralLinearGroup TauCeti.HurewiczOne

private lemma circle_pathConnectedSpace : PathConnectedSpace Circle := by
  have hreal : PathConnectedSpace ℝ := IsTopologicalAddGroup.pathConnectedSpace
  have h1 : PathConnectedSpace (AddCircle (1 : ℝ)) :=
    Function.Surjective.pathConnectedSpace QuotientAddGroup.mk_surjective continuous_quot_mk
  exact (AddCircle.homeomorphCircle one_ne_zero).pathConnectedSpace

private lemma torus_pathConnectedSpace : PathConnectedSpace (Circle × Circle) :=
  have := circle_pathConnectedSpace
  inferInstance

/-- **Action of `GL (Fin 2) ℤ` on torus curve classes.** The monodromy `A.torusHomeomorph` acts
on `TauCeti.torusClass p q` by multiplying `(p, q)` on the left by `A`. -/
theorem torusHomeomorph_homologyMap_monodromy_torusClass (A : GL (Fin 2) ℤ) (p q : ℤ) :
    (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom
        (torusClass p q) =
      torusClass (A 0 0 * p + A 0 1 * q) (A 1 0 * p + A 1 1 * q) := by
  have hmap :
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom =
        ContinuousMap.singularHomologyMap ℤ 1
          (A.torusHomeomorph : C(Circle × Circle, Circle × Circle)) := by
    rw [monodromyChainMap_def]
  rw [hmap, ContinuousMap.singularHomologyMap_torusClass, torusClass_def]
  congr 1
  refine loopClass_eq_of_apply_eq _ _ fun t ↦ ?_
  exact torusHomeomorph_torusCurve A p q t

/-- Under `circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))`, the homology
monodromy of `A.torusHomeomorph` conjugates to `(A : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin`. -/
theorem torusHomeomorph_circleProdFirstHomologyEquiv_monodromy (A : GL (Fin 2) ℤ)
    (x : ((singularChains ℤ).obj (TopCat.of (Circle × Circle))).homology 1) :
    circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))
        ((homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom x) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).mulVecLin
        (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle)) x) := by
  obtain ⟨p, q, rfl⟩ := exists_eq_torusClass x
  rw [torusHomeomorph_homologyMap_monodromy_torusClass,
    circleProdFirstHomologyEquiv_torusClass, circleProdFirstHomologyEquiv_torusClass]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Under `circleProdFirstHomologyEquiv`, `id - (A.torusHomeomorph)_*` conjugates to
`(1 - A).mulVecLin`. -/
theorem torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism (A : GL (Fin 2) ℤ)
    (x : ((singularChains ℤ).obj (TopCat.of (Circle × Circle))).homology 1) :
    circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))
        ((LinearMap.id -
          (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom :
            _ →ₗ[ℤ] _) x) =
      (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin
        (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle)) x) := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    torusHomeomorph_circleProdFirstHomologyEquiv_monodromy,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- **Monodromy-fixed homology of a torus homeomorphism.** For `A : GL (Fin 2) ℤ`,
`ker (id - (A.torusHomeomorph)_{*,1})` is `ℤ`-linearly equivalent to `ker ((1 - A).mulVecLin)`. -/
def torusHomeomorphMonodromyFixedEquiv (A : GL (Fin 2) ℤ) :
    LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom) ≃ₗ[ℤ]
      LinearMap.ker ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin) :=
  ({ toFun := fun x ↦
      ⟨circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle)) x.1, by
        rw [LinearMap.mem_ker, ← torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism]
        rw [LinearMap.mem_ker.1 x.2, map_zero]⟩
     invFun := fun v ↦
      ⟨(circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).symm v.1, by
        rw [LinearMap.mem_ker]
        apply (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).injective
        rw [torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism,
          LinearEquiv.apply_symm_apply, map_zero]
        exact LinearMap.mem_ker.1 v.2⟩
     left_inv := fun _ ↦ Subtype.ext
       ((circleProdFirstHomologyEquiv (Homeomorph.refl _)).symm_apply_apply _)
     right_inv := fun _ ↦ Subtype.ext
       ((circleProdFirstHomologyEquiv (Homeomorph.refl _)).apply_symm_apply _)
     map_add' := fun x y ↦ Subtype.ext
       ((circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).map_add x.1 y.1) } :
    LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom) ≃+
      LinearMap.ker ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)).toIntLinearEquiv

/-- Evaluation of `torusHomeomorphMonodromyFixedEquiv`. -/
@[simp]
theorem coe_torusHomeomorphMonodromyFixedEquiv (A : GL (Fin 2) ℤ)
    (x : LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) :
    (torusHomeomorphMonodromyFixedEquiv A x : Fin 2 → ℤ) =
      circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle)) x.1 := by
  rfl

/-- Under `circleProdFirstHomologyEquiv`, the image of `id - (A.torusHomeomorph)_{*,1}` maps to
the image of `(1 - A).mulVecLin`. -/
theorem map_range_wangEndomorphism_torusHomeomorph (A : GL (Fin 2) ℤ) :
    Submodule.map (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).toLinearMap
        (LinearMap.range (LinearMap.id -
          (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) =
      LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin) := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨circleProdFirstHomologyEquiv (Homeomorph.refl _) x,
      (torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism A x).symm⟩
  · rintro ⟨v, rfl⟩
    let x := (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).symm v
    refine ⟨(LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom :
        _ →ₗ[ℤ] _) x, ⟨x, rfl⟩, ?_⟩
    rw [torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism,
      LinearEquiv.apply_symm_apply]

private def torusHomeomorphWangCokernelAddEquiv (A : GL (Fin 2) ℤ) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Circle × Circle))).homology 1 ⧸
        LinearMap.range (LinearMap.id -
          (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) ≃+
      ((Fin 2 → ℤ) ⧸ LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)) :=
  let e := circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))
  let P := LinearMap.range (LinearMap.id -
    (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)
  let Q := LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)
  { toFun := QuotientAddGroup.lift P.toAddSubgroup
      ((Submodule.mkQ Q).toAddMonoidHom.comp e.toAddEquiv.toAddMonoidHom) fun x hx ↦ by
        change Submodule.Quotient.mk (e x) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨y, rfl⟩ := hx
        exact ⟨e y, (torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism A y).symm⟩
    invFun := QuotientAddGroup.lift Q.toAddSubgroup
      ((Submodule.mkQ P).toAddMonoidHom.comp e.symm.toAddEquiv.toAddMonoidHom) fun v hv ↦ by
        change Submodule.Quotient.mk (e.symm v) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨w, rfl⟩ := hv
        refine ⟨e.symm w, ?_⟩
        apply e.injective
        rw [torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e.symm (e x)) = Submodule.Quotient.mk x
      rw [e.symm_apply_apply]
    right_inv := fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e (e.symm v)) = Submodule.Quotient.mk v
      rw [e.apply_symm_apply]
    map_add' := fun q₁ q₂ ↦ map_add _ q₁ q₂ }

/-- **Wang coinvariants of a torus homeomorphism.** For `A : GL (Fin 2) ℤ`, the coinvariant quotient
`H₁(T²; ℤ) ⧸ im(id - (A.torusHomeomorph)_{*,1})` is `ℤ`-linearly equivalent to
`(Fin 2 → ℤ) ⧸ range ((1 - A).mulVecLin)`. -/
def torusHomeomorphWangCokernelEquiv (A : GL (Fin 2) ℤ) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Circle × Circle))).homology 1 ⧸
        LinearMap.range (LinearMap.id -
          (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) ≃ₗ[ℤ]
      ((Fin 2 → ℤ) ⧸ LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)) :=
  (torusHomeomorphWangCokernelAddEquiv A).toIntLinearEquiv

/-- Evaluation of `torusHomeomorphWangCokernelEquiv` on a quotient class. -/
@[simp]
theorem torusHomeomorphWangCokernelEquiv_mk (A : GL (Fin 2) ℤ)
    (x : ((singularChains ℤ).obj (TopCat.of (Circle × Circle))).homology 1) :
    torusHomeomorphWangCokernelEquiv A (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle)) x) := by
  rfl

private def rangeWangInclusionToWangCokernelAddEquiv (A : GL (Fin 2) ℤ) :
    LinearMap.range (wangInclusion A.torusHomeomorph (ModuleCat.of ℤ ℤ) 1).hom ≃+
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Circle × Circle))).homology 1 ⧸
          LinearMap.range (LinearMap.id -
            (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) :=
  { toFun := fun z ↦ (wangCokernelEquiv A.torusHomeomorph 1).symm
      ⟨z.1, by rw [← wangInclusion_eq_homologyMap_fibreInclusionChainMap]; exact z.2⟩
    invFun := fun q ↦ ⟨(wangCokernelEquiv A.torusHomeomorph 1 q).1, by
      rw [wangInclusion_eq_homologyMap_fibreInclusionChainMap]
      exact (wangCokernelEquiv A.torusHomeomorph 1 q).2⟩
    left_inv := fun z ↦ Subtype.ext (by simp)
    right_inv := fun q ↦ (wangCokernelEquiv A.torusHomeomorph 1).symm_apply_apply q
    map_add' := fun z₁ z₂ ↦
      (wangCokernelEquiv A.torusHomeomorph 1).symm.map_add
        ⟨z₁.1, by rw [← wangInclusion_eq_homologyMap_fibreInclusionChainMap]; exact z₁.2⟩
        ⟨z₂.1, by rw [← wangInclusion_eq_homologyMap_fibreInclusionChainMap]; exact z₂.2⟩ }

/-- Compatibility identifying the image of `wangInclusion` in `H₁(M_A; ℤ)` with
`(Fin 2 → ℤ) ⧸ range ((1 - A).mulVecLin)`. -/
def torusHomeomorphRangeWangInclusionEquiv (A : GL (Fin 2) ℤ) :
    LinearMap.range (wangInclusion A.torusHomeomorph (ModuleCat.of ℤ ℤ) 1).hom ≃ₗ[ℤ]
      ((Fin 2 → ℤ) ⧸ LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)) :=
  ((rangeWangInclusionToWangCokernelAddEquiv A).trans
    (torusHomeomorphWangCokernelEquiv A).toAddEquiv).toIntLinearEquiv

/-- **Monodromy-fixed homology of `TauCeti.torusGluing`.** For integers `p q s t` with
`s * p + t * q = 1`, `ker (id - (torusGluing p q s t h)_{*,1})` is `ℤ`-linearly equivalent to
`ker ((1 - !![p, -t; q, s]).mulVecLin)`. -/
def torusGluingMonodromyFixedEquiv (p q s t : ℤ) (h : s * p + t * q = 1) :
    LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap (torusGluing p q s t h) (ModuleCat.of ℤ ℤ)) 1).hom) ≃ₗ[ℤ]
      LinearMap.ker ((1 - !![p, -t; q, s]).mulVecLin) :=
  let A := (exists_torusHomeomorph_eq_torusGluing p q s t h).choose
  have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![p, -t; q, s] ∧
      A.torusHomeomorph = torusGluing p q s t h :=
    (exists_torusHomeomorph_eq_torusGluing p q s t h).choose_spec
  let e1 :
      LinearMap.ker (LinearMap.id -
        (homologyMap (monodromyChainMap (torusGluing p q s t h) (ModuleCat.of ℤ ℤ)) 1).hom) ≃+
        LinearMap.ker (LinearMap.id -
          (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom) :=
    { toFun := fun x ↦ ⟨x.1, by rw [hA.2]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by rw [← hA.2]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e3 :
      LinearMap.ker ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin) ≃+
        LinearMap.ker ((1 - !![p, -t; q, s]).mulVecLin) :=
    { toFun := fun v ↦ ⟨v.1, by rw [← hA.1]; exact v.2⟩
      invFun := fun v ↦ ⟨v.1, by rw [hA.1]; exact v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  (e1.trans ((torusHomeomorphMonodromyFixedEquiv A).toAddEquiv.trans e3)).toIntLinearEquiv

/-- **Wang coinvariants of `TauCeti.torusGluing`.** -/
def torusGluingWangCokernelEquiv (p q s t : ℤ) (h : s * p + t * q = 1) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Circle × Circle))).homology 1 ⧸
        LinearMap.range (LinearMap.id -
          (homologyMap (monodromyChainMap (torusGluing p q s t h)
            (ModuleCat.of ℤ ℤ)) 1).hom)) ≃ₗ[ℤ]
      ((Fin 2 → ℤ) ⧸ LinearMap.range ((1 - !![p, -t; q, s]).mulVecLin)) :=
  let A := (exists_torusHomeomorph_eq_torusGluing p q s t h).choose
  have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![p, -t; q, s] ∧
      A.torusHomeomorph = torusGluing p q s t h :=
    (exists_torusHomeomorph_eq_torusGluing p q s t h).choose_spec
  let P1 := LinearMap.range (LinearMap.id -
    (homologyMap (monodromyChainMap (torusGluing p q s t h) (ModuleCat.of ℤ ℤ)) 1).hom)
  let P2 := LinearMap.range (LinearMap.id -
    (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)
  let Q1 := LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)
  let Q2 := LinearMap.range ((1 - !![p, -t; q, s]).mulVecLin)
  let e1 : (_ ⧸ P1) ≃+ (_ ⧸ P2) :=
    { toFun := QuotientAddGroup.lift P1.toAddSubgroup (Submodule.mkQ P2).toAddMonoidHom
        fun x hx ↦ by
          change (Submodule.Quotient.mk x : _ ⧸ P2) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          dsimp [P1, P2] at hx ⊢
          rwa [hA.2]
      invFun := QuotientAddGroup.lift P2.toAddSubgroup (Submodule.mkQ P1).toAddMonoidHom
        fun x hx ↦ by
          change (Submodule.Quotient.mk x : _ ⧸ P1) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          dsimp [P1, P2] at hx ⊢
          rwa [← hA.2]
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl
      map_add' := fun q₁ q₂ ↦ map_add _ q₁ q₂ }
  let e3 : ((Fin 2 → ℤ) ⧸ Q1) ≃+ ((Fin 2 → ℤ) ⧸ Q2) :=
    (Submodule.quotEquivOfEq Q1 Q2 (by dsimp [Q1, Q2]; rw [hA.1])).toAddEquiv
  (e1.trans ((torusHomeomorphWangCokernelEquiv A).toAddEquiv.trans e3)).toIntLinearEquiv

section TorusDeterminantAndTorsion

private lemma torus_firstHomology_free :
    Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Circle × Circle))).homology 1) :=
  Module.Free.of_equiv' (inferInstance : Module.Free ℤ (Fin 2 → ℤ))
    (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).symm

private lemma torus_firstHomology_finite :
    Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Circle × Circle))).homology 1) :=
  Module.Finite.equiv
    (circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))).symm

/-- **Determinant formula.** On `H₁(T²; ℤ)`,
`det (id - (A.torusHomeomorph)_{*,1}) = det (1 - A)`. -/
theorem torusHomeomorph_wangEndomorphism_det (A : GL (Fin 2) ℤ) :
    LinearMap.det (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom) =
      (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det := by
  let e := circleProdFirstHomologyEquiv (Homeomorph.refl (Circle × Circle))
  have hconj : e.toLinearMap.comp ((LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom).comp
        e.symm.toLinearMap) = (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin := by
    apply LinearMap.ext
    intro v
    exact (torusHomeomorph_circleProdFirstHomologyEquiv_wangEndomorphism A (e.symm v)).trans
      (by simp [e])
  have hdet := LinearMap.det_conj (LinearMap.id -
    (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom) e
  have htolin : (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin =
      Matrix.toLin' (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)) :=
    rfl
  rw [← hdet, hconj, htolin, LinearMap.det_toLin']

private lemma torusHomeomorph_torsion_eq_range_wangInclusion (A : GL (Fin 2) ℤ)
    (hdet : (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0) :
    (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0 ∧
    Submodule.torsion ℤ (((singularChains ℤ).obj
      (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1) =
      LinearMap.range (wangInclusion A.torusHomeomorph (ModuleCat.of ℤ ℤ) 1).hom := by
  have _ := torus_firstHomology_free
  have _ := torus_firstHomology_finite
  have hdet' : (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0 := by
    rwa [torusHomeomorph_wangEndomorphism_det]
  have htors := torsion_homology_one_eq_range_homologyMap_fibreInclusionChainMap
    A.torusHomeomorph (k := ℤ) hdet'
  rw [← wangInclusion_eq_homologyMap_fibreInclusionChainMap] at htors
  exact ⟨hdet', htors⟩

/-- **Torsion characterization for torus bundles.** Whenever `det (1 - A) ≠ 0`, an integral
homology class in `H₁(M_A; ℤ)` is torsion iff it lies in the image of `wangInclusion`. -/
theorem mem_range_wangInclusion_torusHomeomorph_iff_torsion (A : GL (Fin 2) ℤ)
    (hdet : (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0)
    (z : ((singularChains ℤ).obj (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1) :
    (∃ c : ℤ, c ≠ 0 ∧ c • z = 0) ↔
      z ∈ LinearMap.range (wangInclusion A.torusHomeomorph (ModuleCat.of ℤ ℤ) 1).hom := by
  have hsmul (c : ℤ) :
      LinearMap.toSpanSingleton ℤ (((singularChains ℤ).obj
        (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1) z c = c • z := by
    have h1 := (LinearMap.toSpanSingleton ℤ (((singularChains ℤ).obj
      (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1) z).toAddMonoidHom.map_zsmul c 1
    change LinearMap.toSpanSingleton ℤ _ z (c • (1 : ℤ)) =
      c • LinearMap.toSpanSingleton ℤ _ z 1 at h1
    rw [zsmul_eq_mul, mul_one, Int.cast_id] at h1
    have h2 : LinearMap.toSpanSingleton ℤ (((singularChains ℤ).obj
        (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1) z 1 = z := by
      rw [LinearMap.toSpanSingleton_apply]
      exact @one_smul ℤ _ _
        ((((singularChains ℤ).obj
          (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1).isModule.toMulAction) z
    rwa [h2] at h1
  have hmem : z ∈ Submodule.torsion ℤ (((singularChains ℤ).obj
      (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1) ↔
      ∃ c : ℤ, c ≠ 0 ∧ c • z = 0 := by
    constructor
    · rintro ⟨⟨c, hc⟩, hcz⟩
      change LinearMap.toSpanSingleton ℤ _ z c = 0 at hcz
      exact ⟨c, mem_nonZeroDivisors_iff_ne_zero.1 hc, (hsmul c).symm.trans hcz⟩
    · rintro ⟨c, hc, hcz⟩
      refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, ?_⟩
      change LinearMap.toSpanSingleton ℤ _ z c = 0
      exact (hsmul c).trans hcz
  rw [← hmem, (torusHomeomorph_torsion_eq_range_wangInclusion A hdet).2]
  rfl

/-- **Kernel of `wangδ` equals image of `wangInclusion`.** When `det (1 - A) ≠ 0`, the kernel of
`wangδ ... 0` coincides with the torsion image of the fiber inclusion. -/
theorem ker_wangδ_zero_torusHomeomorph_eq_range_wangInclusion (A : GL (Fin 2) ℤ)
    (hdet : (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0) :
    LinearMap.ker (wangδ A.torusHomeomorph (ModuleCat.of ℤ ℤ) 0).hom =
      LinearMap.range (wangInclusion A.torusHomeomorph (ModuleCat.of ℤ ℤ) 1).hom := by
  have _ := torus_firstHomology_free
  have _ := torus_firstHomology_finite
  obtain ⟨hdet', htors⟩ := torusHomeomorph_torsion_eq_range_wangInclusion A hdet
  have hker := ker_wangδ_zero_eq_torsion A.torusHomeomorph (k := ℤ) hdet'
  rw [hker, htors]

/-- **Integral Wang torsion cardinality.** When `det (1 - A) ≠ 0`, the cardinality of the
torsion subgroup of `H₁(M_A; ℤ)` equals `|det (1 - A)|`. -/
theorem card_torsion_torusHomeomorph_eq_natAbs_det (A : GL (Fin 2) ℤ)
    (hdet : (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0) :
    Nat.card (LinearMap.range (wangInclusion A.torusHomeomorph (ModuleCat.of ℤ ℤ) 1).hom) =
      (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs := by
  have _ := torus_firstHomology_free
  have _ := torus_firstHomology_finite
  obtain ⟨hdet', htors⟩ := torusHomeomorph_torsion_eq_range_wangInclusion A hdet
  have hcard := card_torsion_homology_one_eq_natAbs_det A.torusHomeomorph hdet'
  rw [htors] at hcard
  rwa [torusHomeomorph_wangEndomorphism_det] at hcard

end TorusDeterminantAndTorsion

section SolAnosovWitness

/-- The standard Anosov (Arnold cat) monodromy `!![2, 1; 1, 1]` in `GL (Fin 2) ℤ`. -/
def solAnosovMatrix : GL (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.mk !![(2 : ℤ), 1; 1, 1] (by rw [Matrix.det_fin_two_of]; norm_num))

/-- The underlying integer matrix of `solAnosovMatrix` is `!![2, 1; 1, 1]`. -/
@[simp]
theorem solAnosovMatrix_coe :
    (solAnosovMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1] := by
  rfl

private lemma ker_one_sub_solAnosov_subsingleton (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1]) :
    Subsingleton (LinearMap.ker ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)) := by
  refine ⟨fun ⟨v, hv⟩ ⟨w, hw⟩ ↦ ?_⟩
  have hzero : ∀ u : Fin 2 → ℤ, (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin u = 0 → u = 0 := by
    intro u hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [hA, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h0 h1
    ext i
    fin_cases i
    · change u 0 = 0
      linear_combination -h1
    · change u 1 = 0
      linear_combination -h0 + h1
  exact Subtype.ext ((hzero v (LinearMap.mem_ker.1 hv)).trans
    (hzero w (LinearMap.mem_ker.1 hw)).symm)

private lemma range_one_sub_solAnosov_eq_top (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1]) :
    LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  refine ⟨![-w 1, w 1 - w 0], ?_⟩
  ext i
  fin_cases i
  · simp [hA]; ring
  · simp [hA]

/-- **Sol / Anosov witness (invariants).** For `A = !![2, 1; 1, 1]`, the monodromy-fixed fiber
homology `ker (id - φ_{*,1})` is trivial (`Subsingleton`). -/
theorem subsingleton_monodromyFixed_solAnosov (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1]) :
    Subsingleton (LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) :=
  have := ker_one_sub_solAnosov_subsingleton A hA
  (torusHomeomorphMonodromyFixedEquiv A).toEquiv.subsingleton

/-- **Sol / Anosov witness (coinvariants).** For `A = !![2, 1; 1, 1]`, the Wang coinvariant
quotient `coker (id - φ_{*,1})` is trivial (`Subsingleton`). -/
theorem subsingleton_wangCokernel_solAnosov (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1]) :
    Subsingleton ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Circle × Circle))).homology 1 ⧸
        LinearMap.range (LinearMap.id -
          (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) := by
  have htop := range_one_sub_solAnosov_eq_top A hA
  have hsub : Subsingleton
      ((Fin 2 → ℤ) ⧸ LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin)) := by
    rw [htop]
    infer_instance
  exact (torusHomeomorphWangCokernelEquiv A).toEquiv.subsingleton

/-- **Sol / Anosov witness (connecting isomorphism).** For `A = !![2, 1; 1, 1]`, the Wang
connecting map `wangδ ... 0 : H₁(M_A; ℤ) ⟶ H₀(T²; ℤ)` is an isomorphism. -/
theorem isIso_wangδ_solAnosov (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1]) :
    IsIso (wangδ A.torusHomeomorph (ModuleCat.of ℤ ℤ) 0) := by
  have := torus_pathConnectedSpace
  have := subsingleton_wangCokernel_solAnosov A hA
  have hr : LinearMap.range (wangInclusion A.torusHomeomorph (ModuleCat.of ℤ ℤ) 1).hom = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨(x : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Circle × Circle))).homology 1), rfl⟩
    rw [Submodule.mem_bot,
      ← wangCokernelInclusion_mk_eq_wangInclusion A.torusHomeomorph ℤ 1 x,
      Subsingleton.eq_zero (Submodule.Quotient.mk x), map_zero]
    rfl
  have hker : LinearMap.ker (wangδ A.torusHomeomorph (ModuleCat.of ℤ ℤ) 0).hom = ⊥ := by
    rw [← range_homologyMap_fibreInclusionChainMap,
      ← wangInclusion_eq_homologyMap_fibreInclusionChainMap]
    exact hr
  have : Mono (wangδ A.torusHomeomorph (ModuleCat.of ℤ ℤ) 0) :=
    (ModuleCat.mono_iff_injective _).2 ((LinearMap.ker_eq_bot).1 hker)
  exact isIso_of_mono_of_epi _

/-- **Sol / Anosov witness (`H₁(M_A; ℤ) ≃ₗ[ℤ] ℤ`).** For `A = !![2, 1; 1, 1]`, the first integral
homology of the Sol torus bundle `M_A` is `ℤ`-linearly isomorphic to `ℤ` (and hence nontrivial). -/
def solAnosovHomologyOneEquiv (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1]) :
    ((singularChains ℤ).obj (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1 ≃ₗ[ℤ] ℤ :=
  let _ := torus_pathConnectedSpace
  let _ := isIso_wangδ_solAnosov A hA
  let h0Iso : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Circle × Circle)) ≅ ModuleCat.of ℤ ℤ :=
    { hom := TopCat.singularHomology₀ε (TopCat.of (Circle × Circle)) (ModuleCat.of ℤ ℤ)
      inv := singularHomology₀Section (ModuleCat.of ℤ ℤ) ((1 : Circle), (1 : Circle))
      hom_inv_id := singularHomology₀ε_singularHomology₀Section _ _
      inv_hom_id := singularHomology₀Section_singularHomology₀ε _ _ }
  ((asIso (wangδ A.torusHomeomorph (ModuleCat.of ℤ ℤ) 0)) ≪≫ h0Iso).toLinearEquiv

/-- The Sol / Anosov torus bundle `M_A` for `A = !![2, 1; 1, 1]` has nontrivial `H₁(M_A; ℤ)`. -/
theorem nontrivial_solAnosov_homologyOne (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(2 : ℤ), 1; 1, 1]) :
    Nontrivial (((singularChains ℤ).obj (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1) :=
  (solAnosovHomologyOneEquiv A hA).symm.injective.nontrivial

-- Concrete Sol / Anosov instance on `solAnosovMatrix`.
example :
    Subsingleton (LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap solAnosovMatrix.torusHomeomorph
        (ModuleCat.of ℤ ℤ)) 1).hom)) ∧
    Subsingleton ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Circle × Circle))).homology 1 ⧸
        LinearMap.range (LinearMap.id -
          (homologyMap (monodromyChainMap solAnosovMatrix.torusHomeomorph
            (ModuleCat.of ℤ ℤ)) 1).hom)) ∧
    IsIso (wangδ solAnosovMatrix.torusHomeomorph (ModuleCat.of ℤ ℤ) 0) ∧
    Nontrivial (((singularChains ℤ).obj
      (TopCat.of (MappingTorus solAnosovMatrix.torusHomeomorph))).homology 1) :=
  ⟨subsingleton_monodromyFixed_solAnosov solAnosovMatrix solAnosovMatrix_coe,
    subsingleton_wangCokernel_solAnosov solAnosovMatrix solAnosovMatrix_coe,
    isIso_wangδ_solAnosov solAnosovMatrix solAnosovMatrix_coe,
    nontrivial_solAnosov_homologyOne solAnosovMatrix solAnosovMatrix_coe⟩

end SolAnosovWitness

section NilDehnTwistWitness

/-- The double Dehn-twist Nil monodromy `!![1, 2; 0, 1]` in `GL (Fin 2) ℤ`. -/
def nilDehnTwistMatrix : GL (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.mk !![(1 : ℤ), 2; 0, 1] (by rw [Matrix.det_fin_two_of]; norm_num))

/-- The underlying integer matrix of `nilDehnTwistMatrix` is `!![1, 2; 0, 1]`. -/
@[simp]
theorem nilDehnTwistMatrix_coe :
    (nilDehnTwistMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![(1 : ℤ), 2; 0, 1] := by
  rfl

/-- **Nil / Dehn-twist witness (fixed meridian).** For `A = !![1, 2; 0, 1]`, the meridian
`TauCeti.torusClass 1 0` is nonzero and fixed by monodromy, so `ker (id - φ_{*,1})` is
`Nontrivial`. -/
theorem nontrivial_monodromyFixed_nilDehnTwist (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(1 : ℤ), 2; 0, 1]) :
    Nontrivial (LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) := by
  have hfix : (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom :
        _ →ₗ[ℤ] _) (torusClass 1 0) = 0 := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, torusHomeomorph_homologyMap_monodromy_torusClass,
      hA]
    simp [sub_self]
  have hne : (⟨torusClass 1 0, LinearMap.mem_ker.2 hfix⟩ : LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)) ≠ 0 := by
    intro h0
    have h0' : torusClass 1 0 = 0 := congrArg Subtype.val h0
    rw [torusClass_eq_zero_iff] at h0'
    exact one_ne_zero h0'.1
  exact ⟨⟨⟨torusClass 1 0, LinearMap.mem_ker.2 hfix⟩, 0, hne⟩⟩

/-- **Nil / Dehn-twist witness (2-torsion in Wang coinvariants).** For `A = !![1, 2; 0, 1]`, the
Wang coinvariant quotient `coker (id - φ_{*,1})` contains a nontrivial 2-torsion element. -/
theorem exists_two_torsion_wangCokernel_nilDehnTwist (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(1 : ℤ), 2; 0, 1]) :
    ∃ y : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Circle × Circle))).homology 1 ⧸
        LinearMap.range (LinearMap.id -
          (homologyMap (monodromyChainMap A.torusHomeomorph (ModuleCat.of ℤ ℤ)) 1).hom)),
      (2 : ℤ) • y = 0 ∧ y ≠ 0 := by
  let y0 : (Fin 2 → ℤ) ⧸ LinearMap.range ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin) :=
    Submodule.Quotient.mk ![1, 0]
  have htwo0 : (2 : ℤ) • y0 = 0 := by
    change Submodule.Quotient.mk ((2 : ℤ) • ![1, 0]) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨![0, -1], ?_⟩
    ext i
    fin_cases i <;> simp [hA]
  have hne0 : y0 ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    have h0val := congrFun hv 0
    have hmod : (((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin v 0 : ℤ) : ZMod 2) =
        ((![1, 0] (0 : Fin 2) : ℤ) : ZMod 2) := congrArg Int.cast h0val
    simp only [hA, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmod
    push_cast at hmod
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp only [htwo, zero_mul, zero_add, neg_zero] at hmod
    exact zero_ne_one hmod
  refine ⟨(torusHomeomorphWangCokernelEquiv A).symm y0, ?_, ?_⟩
  · rw [← map_zsmul, htwo0, map_zero]
  · intro h0
    exact hne0 ((torusHomeomorphWangCokernelEquiv A).symm.injective (h0.trans (map_zero _).symm))

/-- **Nil / Dehn-twist witness (2-torsion in `H₁(M_A; ℤ)`).** Transported via `wangCokernelEquiv`,
`H₁(M_A; ℤ)` contains a nontrivial 2-torsion element. -/
theorem exists_two_torsion_homologyOne_nilDehnTwist (A : GL (Fin 2) ℤ)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![(1 : ℤ), 2; 0, 1]) :
    ∃ z : ((singularChains ℤ).obj (TopCat.of (MappingTorus A.torusHomeomorph))).homology 1,
      (2 : ℤ) • z = 0 ∧ z ≠ 0 := by
  obtain ⟨y, hy2, hyne⟩ := exists_two_torsion_wangCokernel_nilDehnTwist A hA
  refine ⟨(wangCokernelEquiv A.torusHomeomorph 1 y : _), ?_, ?_⟩
  · have h0 : (2 : ℤ) • wangCokernelEquiv A.torusHomeomorph 1 y = 0 := by
      rw [← map_zsmul, hy2, map_zero]
    exact congrArg Subtype.val h0
  · intro hz
    apply hyne
    apply (wangCokernelEquiv A.torusHomeomorph 1).injective
    apply Subtype.ext
    simpa only [ZeroMemClass.coe_zero, map_zero] using hz

-- Concrete Nil / Dehn-twist instance on `nilDehnTwistMatrix`.
example :
    Nontrivial (LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap nilDehnTwistMatrix.torusHomeomorph
        (ModuleCat.of ℤ ℤ)) 1).hom)) ∧
    (∃ z : ((singularChains ℤ).obj
        (TopCat.of (MappingTorus nilDehnTwistMatrix.torusHomeomorph))).homology 1,
      (2 : ℤ) • z = 0 ∧ z ≠ 0) :=
  ⟨nontrivial_monodromyFixed_nilDehnTwist nilDehnTwistMatrix nilDehnTwistMatrix_coe,
    exists_two_torsion_homologyOne_nilDehnTwist nilDehnTwistMatrix nilDehnTwistMatrix_coe⟩

end NilDehnTwistWitness

end TorusBundleAndJSJWitnesses

end PaperLib.AlgebraicTopology.MappingTorusWang

end
