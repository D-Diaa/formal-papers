module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
public import PaperLib.Topology.Paracompact.ZModTwoAugSubdivInterop.AugNormSubdivision
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Covering.Quotient
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.AlgebraicTopology.Singular.Coinvariants
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.ModuleChains.EquivariantMap
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution
import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy
import TauCeti.AlgebraicTopology.Singular.Transfer.Basic
import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Quotient Covering Maps, Group Homology, and `ℤ/2ℤ` Norm Factorization Bridge

This module bridges quotient covering spaces (`IsQuotientCoveringMap`), singular coinvariant
chains (`IsQuotientCoveringMap.singularChainsRepCoinvariantsTensorIso`), covering group homology
(`IsQuotientCoveringMap.singularHomologyIsoGroupHomology`), finite-sheeted singular transfer
(`IsCoveringMap.singularTransfer`), iterated barycentric subdivision
(`iteratedSingularSubdivisionChainMap`, `singularChainsRepIteratedSubdivision`), and the
`ZMod 2` norm/quotient complex (`zmodTwoAugComplexNormQuotientComplex`, `repNormOp`).

All declarations and proofs are completely proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Definitions

- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCover_finite_fiber`: finiteness of fibers of
  any `2`-element quotient covering.
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCoverBaseComplex`: the singular
  `ZMod 2`-chain complex of the base space as an augmented complex with trivial involution.
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCoverPushforwardAugHom`: the covering
  projection push-forward as a `ZModTwoAugComplexHom`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCoverTransferToNormKernel`: lift of the
  covering transfer into `zmodTwoAugComplexNormKernelSubcomplex`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCoverNormQuotientEquivBase`: the canonical
  `ZMod 2`-linear isomorphism `C_n(E; 𝔽₂) / im(normOp) ≃ₗ[ZMod 2] C_n(B; 𝔽₂)`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCoverCoinvariantsEquivNormQuotient`: the
  `ZMod 2`-linear isomorphism between tensor coinvariants and `C_n(E; 𝔽₂) / im(normOp)`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCoverNormQuotientHom`: the bijective
  `ZModTwoAugComplexHom` factoring `p_*` through `zmodTwoAugComplexNormQuotientComplex`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.antipodalCircleGroup`,
  `AlgebraicTopology.SubdivAugGroupHomInterop.antipodalCircleInvolution`: the `2`-element kernel
  subgroup `{1, -1}` of the squaring cover on `Circle`.

## Main Theorems

- `singularChainsRepCoinvariantsTensorIso_intertwines_subdivision`:
  `singularChainsRepCoinvariantsTensorIso` intertwines `singularChainsRepIteratedSubdivision` on
  `E` with `iteratedSingularSubdivisionChainMap` on `B`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.coveringHomology_groupHomology_natural_simp`:
  simp-normal-form naturality of `singularHomologyIsoGroupHomology` for equivariant maps of
  contractible quotient covers.
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCover_chainComplexMap_comp_singularTransfer`:
  for a double quotient covering, `p_* ≫ transfer = repNormChainMap` (`1 + τ_*`).
- `AlgebraicTopology.SubdivAugGroupHomInterop.doubleCover_singularTransfer_comm_iteratedSubdiv`:
  double-cover transfer commutes with `m`-fold iterated barycentric subdivision.
- `AlgebraicTopology.SubdivAugGroupHomInterop.zmodTwoNormOp_coinvariants_factorization`: full
  factorization of `p_*` and `singularChainsRepCoinvariantsTensorIso` through
  `zmodTwoAugComplexNormQuotientComplex` over `ZMod 2`.
- `AlgebraicTopology.SubdivAugGroupHomInterop.zmodTwoAntipodal_subdivAug_witness`: concrete
  non-vacuity witness on the antipodal double covering `(· ^ 2) : Circle → Circle`.

## References

- K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapters II–III.
- A. Hatcher, *Algebraic Topology*, Section 2.1 and Section 3.G (transfer for finite coverings).
- P. A. Smith, *Transformations of finite period*, Ann. of Math. (1938–1941).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial
open TauCeti

universe u

namespace AlgebraicTopology.SubdivAugGroupHomInterop

open PaperLib.AlgebraicTopology.SubdivAugGroupHomInterop

/-! ### 1. Covering Homology, Iterated Subdivision, and Group Homology Naturality -/

section CoveringGroupHomologyNaturality

/-- Passing `m`-fold iterated barycentric subdivision through tensor coinvariants acts as the
identity on homology for any representation `A : Rep k G`. -/
@[simp]
theorem singularChainsRepIteratedSubdivision_coinvariants_homologyMap
    {k : Type u} [CommRing k] {E : TopCat.{u}} {G : Type u} [Group G] [MulAction G E]
    [ContinuousConstSMul G E] (A : Rep.{u} k G) (m n : ℕ) :
    HomologicalComplex.homologyMap
      ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map
        (singularChainsRepIteratedSubdivision k E G m)) n = 𝟙 _ := by
  have hhtpy :
      Homotopy
        ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map
          (𝟙 (TauCeti.singularChainsRep k E G)))
        ((((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map
          (singularChainsRepIteratedSubdivision k E G m)) :=
    ((Rep.coinvariantsTensor k G).obj A).mapHomotopy
      (singularChainsRepIteratedSubdivisionHomotopy k E G m)
  rw [← hhtpy.homologyMap_eq n, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k]

/-- `singularChainsRepCoinvariantsTensorIso` intertwines `m`-fold iterated equivariant
barycentric subdivision on `E` with `m`-fold iterated singular barycentric subdivision on `B`. -/
theorem singularChainsRepCoinvariantsTensorIso_intertwines_subdivision (m : ℕ) :
    (((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex _).map
        (@singularChainsRepIteratedSubdivision k _ E G _ _ hG.toContinuousConstSMul m) ≫
      (hG.singularChainsRepCoinvariantsTensorIso k).hom =
    (hG.singularChainsRepCoinvariantsTensorIso k).hom ≫
      iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m := by
  have := hG.toContinuousConstSMul
  apply HomologicalComplex.hom_ext
  intro n
  refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun (a : k)
    (c : ((TauCeti.singularChains k).obj E).X n) ↦ ?_)
  have hl :
      ((((((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).mapHomologicalComplex _).map
            (singularChainsRepIteratedSubdivision k E G m)).f n ≫
          (hG.singularChainsRepCoinvariantsTensorIso k).hom.f n).hom)
        (Rep.coinvariantsTensorMk (Rep.trivial k G k)
          (Rep.of (TauCeti.singularChainsRepresentation k E G n)) a c) =
      a • ((TauCeti.singularChains k).map p).f n
        ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c) := by
    have hmap :
        ((((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).map
            ((singularChainsRepIteratedSubdivision k E G m).f n)).hom)
          (Rep.coinvariantsTensorMk (Rep.trivial k G k)
            (Rep.of (TauCeti.singularChainsRepresentation k E G n)) a c) =
          Rep.coinvariantsTensorMk (Rep.trivial k G k)
            (Rep.of (TauCeti.singularChainsRepresentation k E G n)) a
            (((singularChainsRepIteratedSubdivision k E G m).f n).hom c) :=
      rfl
    change ((hG.singularChainsRepCoinvariantsTensorIso k).hom.f n).hom
        ((((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)).map
            ((singularChainsRepIteratedSubdivision k E G m).f n)).hom
          (Rep.coinvariantsTensorMk (Rep.trivial k G k)
            (Rep.of (TauCeti.singularChainsRepresentation k E G n)) a c)) = _
    rw [hmap, singularChainsRepIteratedSubdivision_f_hom_apply]
    exact hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk k n a _
  have hr :
      (((hG.singularChainsRepCoinvariantsTensorIso k).hom.f n ≫
          (iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m).f n).hom)
        (Rep.coinvariantsTensorMk (Rep.trivial k G k)
          (Rep.of (TauCeti.singularChainsRepresentation k E G n)) a c) =
      a • (iteratedSingularSubdivisionX (ModuleCat.of k k) B n m).hom
        (((TauCeti.singularChains k).map p).f n c) := by
    change ((iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m).f n).hom
        (((hG.singularChainsRepCoinvariantsTensorIso k).hom.f n).hom
          (Rep.coinvariantsTensorMk (Rep.trivial k G k)
            (Rep.of (TauCeti.singularChainsRepresentation k E G n)) a c)) = _
    rw [hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk,
      iteratedSingularSubdivisionChainMap_f]
    exact map_smul (iteratedSingularSubdivisionX (ModuleCat.of k k) B n m).hom a _
  have hnat := congrArg (fun φ ↦ φ.hom c)
    (iteratedSingularSubdivisionX_naturality (ModuleCat.of k k) E p n m)
  simp only [ModuleCat.hom_comp] at hnat
  have hnat' :
      ((TauCeti.singularChains k).map p).f n
          ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c) =
        (iteratedSingularSubdivisionX (ModuleCat.of k k) B n m).hom
          (((TauCeti.singularChains k).map p).f n c) := by
    change ((SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of k k)).f n).hom
        ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c) =
      (iteratedSingularSubdivisionX (ModuleCat.of k k) B n m).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of k k)).f n).hom c)
    exact hnat.symm
  exact hl.trans ((congrArg (a • ·) hnat').trans hr.symm)

/-- Composing `m`-fold iterated singular barycentric subdivision on the base `B` with the covering
to group-homology isomorphism leaves `singularHomologyIsoGroupHomology` unchanged. -/
theorem singularHomologyIsoGroupHomology_comp_iteratedSubdiv [ContractibleSpace E] (m n : ℕ) :
    HomologicalComplex.homologyMap
        (iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m) n ≫
      (hG.singularHomologyIsoGroupHomology k n).hom =
      (hG.singularHomologyIsoGroupHomology k n).hom := by
  have hsub :
      HomologicalComplex.homologyMap
        (iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m) n = 𝟙 _ :=
    homologyMap_iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B n m
  rw [hsub]
  exact Category.id_comp _

/-- Inverse version of `singularHomologyIsoGroupHomology_comp_iteratedSubdiv`. -/
theorem singularHomologyIsoGroupHomology_inv_comp_iteratedSubdiv [ContractibleSpace E] (m n : ℕ) :
    (hG.singularHomologyIsoGroupHomology k n).inv ≫
        HomologicalComplex.homologyMap
          (iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m) n =
      (hG.singularHomologyIsoGroupHomology k n).inv := by
  have hsub :
      HomologicalComplex.homologyMap
        (iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m) n = 𝟙 _ :=
    homologyMap_iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B n m
  rw [hsub]
  exact Category.comp_id _

/-- **Simp-normal-form naturality of covering-to-group-homology under equivariant maps of
contractible quotient coverings.** -/
theorem coveringHomology_groupHomology_natural_simp [ContractibleSpace E]
    {F C : TopCat.{u}} {q : F ⟶ C} {H : Type u} [Group H] [MulAction H F]
    (hH : IsQuotientCoveringMap q H) [ContractibleSpace F] {φ : G →* H}
    (f : E ⟶ F) (hf : ∀ g x, f (g • x) = φ g • f x)
    (b : B ⟶ C) (hb : p ≫ b = f ≫ q) (n : ℕ) :
    HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map b)
        (ModuleCat.of k k)) n ≫ (hH.singularHomologyIsoGroupHomology k n).hom =
      (hG.singularHomologyIsoGroupHomology k n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n := by
  have h := hG.singularHomologyIsoGroupHomology_hom_naturality k hH f hf b hb n
  rw [TauCeti.singularChainComplexFunctor_obj_map] at h
  exact h

/-- Inverse simp-normal-form naturality of covering-to-group-homology under equivariant maps of
contractible quotient coverings. -/
theorem coveringHomology_groupHomology_natural_inv_simp [ContractibleSpace E]
    {F C : TopCat.{u}} {q : F ⟶ C} {H : Type u} [Group H] [MulAction H F]
    (hH : IsQuotientCoveringMap q H) [ContractibleSpace F] {φ : G →* H}
    (f : E ⟶ F) (hf : ∀ g x, f (g • x) = φ g • f x)
    (b : B ⟶ C) (hb : p ≫ b = f ≫ q) (n : ℕ) :
    groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n ≫ (hH.singularHomologyIsoGroupHomology k n).inv =
      (hG.singularHomologyIsoGroupHomology k n).inv ≫
        HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map b)
          (ModuleCat.of k k)) n := by
  have h := hG.singularHomologyIsoGroupHomology_inv_naturality k hH f hf b hb n
  rw [TauCeti.singularChainComplexFunctor_obj_map] at h
  exact h

/-- Naturality of covering-to-group-homology precomposed with `m`-fold iterated barycentric
subdivision on the source base `B`. -/
theorem coveringHomology_iteratedSubdiv_groupHomology_natural [ContractibleSpace E]
    {F C : TopCat.{u}} {q : F ⟶ C} {H : Type u} [Group H] [MulAction H F]
    (hH : IsQuotientCoveringMap q H) [ContractibleSpace F] {φ : G →* H}
    (f : E ⟶ F) (hf : ∀ g x, f (g • x) = φ g • f x)
    (b : B ⟶ C) (hb : p ≫ b = f ≫ q) (m n : ℕ) :
    HomologicalComplex.homologyMap (iteratedSingularSubdivisionChainMap (ModuleCat.of k k) B m) n ≫
        HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map b)
          (ModuleCat.of k k)) n ≫ (hH.singularHomologyIsoGroupHomology k n).hom =
      (hG.singularHomologyIsoGroupHomology k n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n := by
  rw [homologyMap_iteratedSingularSubdivisionChainMap]
  exact (Category.id_comp _).trans
    (coveringHomology_groupHomology_natural_simp hG k hH f hf b hb n)

end CoveringGroupHomologyNaturality

/-! ### 2. Double Coverings, Transfer = Norm Operator, and Coinvariant Factorization -/

section DoubleCoverTransferAndNorm

/-- Any quotient covering map with a `2`-element deck group `{1, τ}` has finite fibers. -/
theorem doubleCover_finite_fiber {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G]
    [MulAction G E] (hG : IsQuotientCoveringMap p G) {τ : G} (hG2 : ∀ g : G, g = 1 ∨ g = τ)
    (b : B) : Finite ↥(p ⁻¹' {b}) := by
  classical
  have : Fintype G :=
    { elems := {1, τ}
      complete := fun g ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using hG2 g }
  exact hG.finite_fiber b

/-- Surjectivity of singular chain push-forward `p_*` for any quotient covering map. -/
private theorem singularChains_map_surjective {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G]
    [MulAction G E] (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k] (n : ℕ) :
    Function.Surjective (((TauCeti.singularChains k).map p).f n).hom := by
  intro c
  let lift : ((TauCeti.singularChains k).obj B).X n →ₗ[k] ((TauCeti.singularChains k).obj E).X n :=
    TauCeti.chainsDesc fun σ ↦
      TauCeti.simplexChain
        (IsQuotientCoveringMap.toSSet_map_app_surjective hG (Opposite.op ⦋n⦌) σ).choose 1
  refine ⟨lift c, ?_⟩
  have hcomp : (((TauCeti.singularChains k).map p).f n).hom ∘ₗ lift = LinearMap.id := by
    refine TauCeti.singularChains_linearMap_ext fun σ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.chainsDesc_simplexChain_one,
      TauCeti.singularChains_map_f_simplexChain,
      (IsQuotientCoveringMap.toSSet_map_app_surjective hG (Opposite.op ⦋n⦌) σ).choose_spec]
  exact LinearMap.congr_fun hcomp c

section GeneralRingDoubleCover

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k] {τ : G}

/-- On a double quotient covering `p : E ⟶ B` with deck group `{1, τ}`, composing push-forward
`p_*` with the singular transfer `p^!` yields the Smith norm operator `repNormChainMap` (`1 + τ_*`)
over any commutative ring `k`. -/
theorem doubleCover_chainComplexMap_comp_singularTransfer
    (hne : τ ≠ 1) (hG2 : ∀ g : G, g = 1 ∨ g = τ) :
    (TauCeti.singularChains k).map p ≫
        hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2) (ModuleCat.of k k) =
      @repNormChainMap k _ E G _ _ hG.toContinuousConstSMul τ := by
  classical
  have := hG.toContinuousConstSMul
  have : Fintype G :=
    { elems := {1, τ}
      complete := fun g ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using hG2 g }
  have huniv : (Finset.univ : Finset G) = {1, τ} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hG2 g
  have htr := hG.chainComplexMap_comp_singularTransfer (ModuleCat.of k k)
  rw [huniv, Finset.sum_pair hne.symm] at htr
  rw [TauCeti.singularChainComplexFunctor_obj_map]
  apply HomologicalComplex.hom_ext
  intro n
  have hcomp := congrArg (fun φ ↦ φ.f n) htr
  have h1 :
      TopCat.ofHom ⟨((1 : G) • · : E → E), continuous_const_smul 1⟩ = 𝟙 E :=
    ConcreteCategory.hom_ext _ _ fun x ↦ one_smul G x
  have hact1 :
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨((1 : G) • · : E → E),
          continuous_const_smul 1⟩)) (ModuleCat.of k k)).f n =
        𝟙 (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n) := by
    rw [h1]
    simp
  rw [HomologicalComplex.add_f_apply, hact1] at hcomp
  have hc0 := congrArg ModuleCat.Hom.hom hcomp
  rw [ModuleCat.hom_add, ModuleCat.hom_id] at hc0
  ext c
  have hc := LinearMap.congr_fun hc0 c
  have heq :
      ((SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of k k) ≫
          hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
            (ModuleCat.of k k)).f n).hom c =
        ((SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of k k) ≫
          hG.isCoveringMap.singularTransfer hG.finite_fiber
            (ModuleCat.of k k)).f n).hom c :=
    rfl
  have h1' :
      ((@repNormChainMap k _ E G _ _ hG.toContinuousConstSMul τ).f n).hom c =
        c + (((TauCeti.singularChains k).map
          (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩)).f n).hom c := by
    have ha :
        ((@repNormChainMap k _ E G _ _ hG.toContinuousConstSMul τ).f n).hom c =
          (@repNormOp k _ E G _ _ hG.toContinuousConstSMul τ n) c :=
      repNormChainMap_f_apply k E G τ n c
    rw [ha, repNormOp_apply, TauCeti.singularChainsRepresentation_apply]
  have hrhs2 :
      LinearMap.id (R := k) (M := ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n)
          (c : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n) +
        ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩)) (ModuleCat.of k k)).f n).hom
          (c : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n) =
        c + (((TauCeti.singularChains k).map
          (TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩)).f n).hom c :=
    rfl
  exact (heq.trans (hc.trans ((LinearMap.add_apply _ _ _).trans hrhs2))).trans h1'.symm

/-- On a double quotient covering `p : E ⟶ B`, `p_* ∘ p^! = 2 • id` on singular chains of `B`. -/
theorem doubleCover_singularTransfer_comp_chainComplexMap
    (hne : τ ≠ 1) (hG2 : ∀ g : G, g = 1 ∨ g = τ) :
    hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2) (ModuleCat.of k k) ≫
        (TauCeti.singularChains k).map p =
      (2 : ℕ) • 𝟙 ((TauCeti.singularChains k).obj B) := by
  classical
  have : Fintype G :=
    { elems := {1, τ}
      complete := fun g ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using hG2 g }
  have hcard : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = 2 := by
    intro b
    obtain ⟨e, he⟩ := hG.surjective b
    rw [Nat.card_congr (hG.fiberEquivGroup ⟨e, he⟩), Nat.card_eq_fintype_card]
    have huniv : (Finset.univ : Finset G) = {1, τ} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hG2 g
    change Finset.univ.card = 2
    rw [huniv, Finset.card_pair hne.symm]
  have h := hG.isCoveringMap.singularTransfer_comp_chainComplexMap
    (doubleCover_finite_fiber hG hG2) (ModuleCat.of k k) hcard
  rw [← TauCeti.singularChainComplexFunctor_obj_map] at h
  exact h

/-- The double-cover transfer `p^!` lands in the `τ`-fixed chains of `E`. -/
theorem doubleCover_singularTransfer_invariant
    (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ)
    (c : ((TauCeti.singularChains k).obj B).X n) :
    @TauCeti.singularChainsRepresentation k _ E G _ _ hG.toContinuousConstSMul n τ
        (((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
          (ModuleCat.of k k)).f n).hom c) =
      ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
        (ModuleCat.of k k)).f n).hom c := by
  have := hG.toContinuousConstSMul
  let actτ : E ⟶ E := TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩
  have hbij : Function.Bijective actτ := by
    have hinv : τ * τ = 1 := by
      rcases hG2 (τ * τ) with h1 | hτ2
      · exact h1
      · have hτ1 : τ = 1 := mul_left_cancel (hτ2.trans (mul_one τ).symm)
        rw [hτ1, mul_one]
    refine Function.bijective_iff_has_inverse.mpr ⟨actτ, fun x ↦ ?_, fun x ↦ ?_⟩
    · change τ • (τ • x) = x
      rw [← mul_smul, hinv, one_smul]
    · change τ • (τ • x) = x
      rw [← mul_smul, hinv, one_smul]
  have hfp : actτ ≫ p = p := ConcreteCategory.hom_ext _ _ fun x ↦ hG.map_smul τ
  have hinv := congrArg (fun φ ↦ (φ.f n).hom c)
    (hG.isCoveringMap.singularTransfer_comp_chainComplexMap_of_comp_eq
      (doubleCover_finite_fiber hG hG2) (ModuleCat.of k k) hbij hfp)
  rw [TauCeti.singularChainsRepresentation_apply, TauCeti.singularChainComplexFunctor_obj_map]
  exact hinv

/-- Over any commutative ring `k`, `p_* ∘ R_τ = 0` (`p_* (c - τ • c) = 0`). -/
theorem doubleCover_chainComplexMap_comp_repResidualOp (n : ℕ) :
    (((TauCeti.singularChains k).map p).f n).hom ∘ₗ
        @repResidualOp k _ E G _ _ hG.toContinuousConstSMul τ n = 0 := by
  have := hG.toContinuousConstSMul
  ext c
  have hcomm : TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩ ≫ p = p :=
    ConcreteCategory.hom_ext _ _ fun x ↦ hG.map_smul τ
  have hpush := congrArg (fun φ ↦ (φ.f n).hom c) (congrArg (TauCeti.singularChains k).map hcomm)
  simp only [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hpush
  rw [LinearMap.comp_apply, repResidualOp_apply, map_sub,
    TauCeti.singularChainsRepresentation_apply, hpush, sub_self, LinearMap.zero_apply]

/-- Double-cover singular transfer commutes with `m`-fold iterated barycentric subdivision:
`S_E^m ∘ p^! = p^! ∘ S_B^m`. -/
theorem doubleCover_singularTransfer_comm_iteratedSubdiv
    (hG2 : ∀ g : G, g = 1 ∨ g = τ) (m n : ℕ) :
    (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom ∘ₗ
        ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
          (ModuleCat.of k k)).f n).hom =
      ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
          (ModuleCat.of k k)).f n).hom ∘ₗ
        (iteratedSingularSubdivisionX (ModuleCat.of k k) B n m).hom := by
  have := hG.toContinuousConstSMul
  ext y
  obtain ⟨c, rfl⟩ := singularChains_map_surjective hG k n y
  have hnat :
      ∀ (x : ((TauCeti.singularChains k).obj E).X n),
        (iteratedSingularSubdivisionX (ModuleCat.of k k) B n m).hom
            ((((TauCeti.singularChains k).map p).f n).hom x) =
          (((TauCeti.singularChains k).map p).f n).hom
            ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom x) := by
    intro x
    have hc0 :
        ∀ z : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n,
          (iteratedSingularSubdivisionX (ModuleCat.of k k) B n m).hom
              (((SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of k k)).f n).hom z) =
            ((SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of k k)).f n).hom
              ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom z) := fun z ↦ by
      have hc := congrArg (fun φ ↦ φ.hom z)
        (iteratedSingularSubdivisionX_naturality (ModuleCat.of k k) E p n m)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
      exact hc
    rw [TauCeti.singularChainComplexFunctor_obj_map]
    exact hc0 x
  by_cases hne : τ = 1
  · classical
    have : Fintype G :=
      { elems := {1}
        complete := fun g ↦ by
          rcases hG2 g with rfl | rfl
          · exact Finset.mem_singleton_self 1
          · rw [hne]
            exact Finset.mem_singleton_self 1 }
    have huniv : (Finset.univ : Finset G) = {1} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      rcases hG2 g with rfl | rfl
      · rfl
      · exact hne
    have htr := hG.chainComplexMap_comp_singularTransfer (ModuleCat.of k k)
    rw [huniv, Finset.sum_singleton] at htr
    have h1 :
        TopCat.ofHom ⟨((1 : G) • · : E → E), continuous_const_smul 1⟩ = 𝟙 E :=
      ConcreteCategory.hom_ext _ _ fun x ↦ one_smul G x
    have hact1 :
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨((1 : G) • · : E → E),
            continuous_const_smul 1⟩)) (ModuleCat.of k k)).f n =
          𝟙 (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n) := by
      rw [h1]
      simp
    have hid0 :
        ∀ (z : ((TopCat.toSSet.obj E).chainComplex (ModuleCat.of k k)).X n),
          ((hG.isCoveringMap.singularTransfer hG.finite_fiber (ModuleCat.of k k)).f n).hom
              (((SSet.chainComplexMap (TopCat.toSSet.map p) (ModuleCat.of k k)).f n).hom z) =
            z := fun z ↦ by
      have hcomp := congrArg (fun φ ↦ (φ.f n).hom z) htr
      rw [HomologicalComplex.comp_f, hact1, ModuleCat.hom_id, LinearMap.id_apply] at hcomp
      exact hcomp
    have hid :
        ∀ (x : ((TauCeti.singularChains k).obj E).X n),
          ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
            (ModuleCat.of k k)).f n).hom ((((TauCeti.singularChains k).map p).f n).hom x) =
            x := fun x ↦ by
      rw [TauCeti.singularChainComplexFunctor_obj_map]
      exact hid0 x
    have s1 := congrArg (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom (hid c)
    have s2 := (hid ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c)).symm
    have s3 := congrArg
      ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
        (ModuleCat.of k k)).f n).hom (hnat c).symm
    exact s1.trans (s2.trans s3)
  · have htr :
        ∀ (x : ((TauCeti.singularChains k).obj E).X n),
          ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
            (ModuleCat.of k k)).f n).hom ((((TauCeti.singularChains k).map p).f n).hom x) =
          repNormOp k E G τ n x := fun x ↦ by
      have hcomp := congrArg (fun φ ↦ (φ.f n).hom x)
        (doubleCover_chainComplexMap_comp_singularTransfer hG k hne hG2)
      exact hcomp.trans (repNormChainMap_f_apply k E G τ n x)
    have s1 := congrArg (iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom (htr c)
    have s2 := repNormOp_comm_iteratedSubdiv k E G τ n m c
    have s3 := (htr ((iteratedSingularSubdivisionX (ModuleCat.of k k) E n m).hom c)).symm
    have s4 := congrArg
      ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
        (ModuleCat.of k k)).f n).hom (hnat c).symm
    exact s1.trans (s2.trans (s3.trans s4))

end GeneralRingDoubleCover

section ZModTwoDoubleCover

variable {E B : TopCat.{0}} {p : E ⟶ B} {G : Type 0} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) {τ : G} (hτ : τ * τ = 1)

/-- The singular `ZMod 2`-chain complex of `B` viewed as a `ZModTwoAugComplex` with trivial
involution. -/
def doubleCoverBaseComplex (B : TopCat.{0}) :
    ZModTwoAugComplex (fun n ↦ (((TauCeti.singularChains (ZMod 2)).obj B).X n)) where
  d i := (((TauCeti.singularChains (ZMod 2)).obj B).d (i + 1) i).hom
  aug := TauCeti.singularAugment (ZMod 2) B
  inv _ := LinearMap.id
  d_comp_d i := by
    ext c
    have h := congrArg (fun φ ↦ φ.hom c)
      (((TauCeti.singularChains (ZMod 2)).obj B).d_comp_d (i + 2) (i + 1) i)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using h
  aug_comp_d := by
    ext c
    exact TauCeti.singularAugment_d B c
  d_comp_inv _ := rfl
  inv_comp_inv _ := rfl
  aug_comp_inv := rfl

/-- Differential evaluation on `doubleCoverBaseComplex`. -/
@[simp]
theorem doubleCoverBaseComplex_d (B : TopCat.{0}) (i : ℕ)
    (c : ((TauCeti.singularChains (ZMod 2)).obj B).X (i + 1)) :
    (doubleCoverBaseComplex B).d i c =
      ((TauCeti.singularChains (ZMod 2)).obj B).d (i + 1) i c := by
  rfl

/-- Augmentation evaluation on `doubleCoverBaseComplex`. -/
@[simp]
theorem doubleCoverBaseComplex_aug (B : TopCat.{0})
    (c : ((TauCeti.singularChains (ZMod 2)).obj B).X 0) :
    (doubleCoverBaseComplex B).aug c = TauCeti.singularAugment (ZMod 2) B c := by
  rfl

/-- Involution on `doubleCoverBaseComplex` is the identity. -/
@[simp]
theorem doubleCoverBaseComplex_inv (B : TopCat.{0}) (i : ℕ) :
    (doubleCoverBaseComplex B).inv i = LinearMap.id := by
  rfl

/-- Norm operator on `doubleCoverBaseComplex` vanishes identically (`2 = 0` in `ZMod 2`). -/
@[simp]
theorem doubleCoverBaseComplex_normOp (B : TopCat.{0}) (i : ℕ) :
    (doubleCoverBaseComplex B).normOp i = 0 := by
  ext c
  rw [ZModTwoAugComplex.normOp_apply, doubleCoverBaseComplex_inv, LinearMap.id_apply]
  have h2 : ((1 : ZMod 2) + 1) • c = 0 := by
    have h0 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h0, zero_smul]
  rw [add_smul, one_smul] at h2
  exact h2

/-- Covering push-forward `p_*` as an equivariant, augmentation-preserving `ZModTwoAugComplexHom`
from `singularChainsRep_zmodTwoInvolution_toAugComplex` to `doubleCoverBaseComplex`. -/
def doubleCoverPushforwardAugHom :
    ZModTwoAugComplexHom
      (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _ hG.toContinuousConstSMul τ hτ)
      (doubleCoverBaseComplex B) where
  f i := (((TauCeti.singularChains (ZMod 2)).map p).f i).hom
  comm_d i := by
    ext c
    have hc := congrArg (fun φ ↦ φ.hom c)
      (((TauCeti.singularChains (ZMod 2)).map p).comm (i + 1) i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [LinearMap.comp_apply, LinearMap.comp_apply, doubleCoverBaseComplex_d,
      singularChainsRep_zmodTwoInvolution_toAugComplex_d]
    exact hc
  comm_aug := by
    ext c
    rw [LinearMap.comp_apply, doubleCoverBaseComplex_aug,
      singularChainsRep_zmodTwoInvolution_toAugComplex_aug]
    exact TauCeti.singularAugment_map p c
  comm_inv i := by
    have := hG.toContinuousConstSMul
    ext c
    have hcomm : TopCat.ofHom ⟨(τ • · : E → E), continuous_const_smul τ⟩ ≫ p = p :=
      ConcreteCategory.hom_ext _ _ fun x ↦ hG.map_smul τ
    have hpush := congrArg (fun φ ↦ (φ.f i).hom c)
      (congrArg (TauCeti.singularChains (ZMod 2)).map hcomm)
    simp only [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply] at hpush
    rw [LinearMap.comp_apply, LinearMap.comp_apply, doubleCoverBaseComplex_inv,
      LinearMap.id_apply, singularChainsRep_zmodTwoInvolution_toAugComplex_inv,
      TauCeti.singularChainsRepresentation_apply]
    exact hpush.symm

/-- Component evaluation of `doubleCoverPushforwardAugHom`. -/
@[simp]
theorem doubleCoverPushforwardAugHom_f (i : ℕ) :
    (doubleCoverPushforwardAugHom hG hτ).f i =
      (((TauCeti.singularChains (ZMod 2)).map p).f i).hom := by
  rfl

/-- Every element in a `ZMod 2`-module satisfies `x + x = 0`. -/
private theorem zmod2_add_self_local {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : ((1 : ZMod 2) + 1) • x = 0 := by
    have h0 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h0, zero_smul]
  simpa only [add_smul, one_smul] using h2

/-- In any `ZMod 2`-module, negation coincides with the identity. -/
private theorem zmod2_neg_eq_self_local {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_add_self_local x)

/-- Over `ZMod 2`, composing `p_*` with `p^!` gives `normOp`, while `p_* ∘ p^! = 0`. -/
theorem doubleCover_transfer_comp_pushforward (hne : τ ≠ 1) (hG2 : ∀ g : G, g = 1 ∨ g = τ)
    (n : ℕ) :
    ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
          (ModuleCat.of (ZMod 2) (ZMod 2))).f n).hom ∘ₗ
        (((TauCeti.singularChains (ZMod 2)).map p).f n).hom =
      (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
        hG.toContinuousConstSMul τ hτ).normOp n ∧
    (((TauCeti.singularChains (ZMod 2)).map p).f n).hom ∘ₗ
        ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
          (ModuleCat.of (ZMod 2) (ZMod 2))).f n).hom = 0 := by
  have := hG.toContinuousConstSMul
  refine ⟨?_, ?_⟩
  · ext c
    have hcomp := congrArg (fun φ ↦ (φ.f n).hom c)
      (doubleCover_chainComplexMap_comp_singularTransfer hG (ZMod 2) hne hG2)
    exact hcomp.trans ((repNormChainMap_f_apply (ZMod 2) E G τ n c).trans
      (LinearMap.congr_fun
        (singularChainsRep_zmodTwoInvolution_toAugComplex_normOp E G τ hτ n).1 c).symm)
  · ext c
    have hrhs0 :
        ∀ x : ((TauCeti.singularChains (ZMod 2)).obj B).X n,
          (((2 : ℕ) • 𝟙 ((TauCeti.singularChains (ZMod 2)).obj B)).f n).hom x = x + x :=
      fun x ↦ by
        rw [two_smul, HomologicalComplex.add_f_apply, HomologicalComplex.id_f,
          ModuleCat.hom_add, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.id_apply]
    exact (congrArg (fun φ ↦ (φ.f n).hom c)
      (doubleCover_singularTransfer_comp_chainComplexMap hG (ZMod 2) hne hG2)).trans
      ((hrhs0 c).trans (zmod2_add_self_local c))

/-- Lift of the double-cover transfer `p^!` into `zmodTwoAugComplexNormKernelSubcomplex`. -/
def doubleCoverTransferToNormKernel (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ) :
    ((TauCeti.singularChains (ZMod 2)).obj B).X n →ₗ[ZMod 2]
      ↥(LinearMap.ker ((@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
        hG.toContinuousConstSMul τ hτ).normOp n)) where
  toFun c :=
    ⟨((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
        (ModuleCat.of (ZMod 2) (ZMod 2))).f n).hom c,
      LinearMap.mem_ker.mpr ((normOp_eq_zero_iff_inv_eq
          (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
            hG.toContinuousConstSMul τ hτ) n _).mpr (by
        have := hG.toContinuousConstSMul
        exact (singularChainsRep_zmodTwoInvolution_toAugComplex_inv E G τ hτ n _).trans
          (doubleCover_singularTransfer_invariant hG (ZMod 2) hG2 n c)))⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' a x := Subtype.ext (map_smul _ a x)

/-- Underlying value of `doubleCoverTransferToNormKernel` in `C_n(E; 𝔽₂)`. -/
@[simp]
theorem doubleCoverTransferToNormKernel_val (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ)
    (c : ((TauCeti.singularChains (ZMod 2)).obj B).X n) :
    (doubleCoverTransferToNormKernel hG hτ hG2 n c).1 =
      ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
        (ModuleCat.of (ZMod 2) (ZMod 2))).f n).hom c := by
  rfl

/-- `doubleCoverTransferToNormKernel` intertwines the base differential with the norm-kernel
subcomplex differential. -/
theorem doubleCoverTransferToNormKernel_comm_d (hG2 : ∀ g : G, g = 1 ∨ g = τ)
    (n : ℕ) (c : ((TauCeti.singularChains (ZMod 2)).obj B).X (n + 1)) :
    (zmodTwoAugComplexNormKernelSubcomplex
        (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
          hG.toContinuousConstSMul τ hτ)).d n
        (doubleCoverTransferToNormKernel hG hτ hG2 (n + 1) c) =
      doubleCoverTransferToNormKernel hG hτ hG2 n
        (((TauCeti.singularChains (ZMod 2)).obj B).d (n + 1) n c) := by
  have := hG.toContinuousConstSMul
  apply Subtype.ext
  have hdE : (ConcreteCategory.hom (((TauCeti.singularChains (ZMod 2)).obj E).d (n + 1) n)) =
      (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n).hom :=
    rfl
  have hdB : (ConcreteCategory.hom (((TauCeti.singularChains (ZMod 2)).obj B).d (n + 1) n)) =
      (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n).hom :=
    rfl
  have hcomm0 :
      ∀ x : ((TopCat.toSSet.obj B).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).X (n + 1),
        (((TopCat.toSSet.obj E).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n).hom
            (((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
              (ModuleCat.of (ZMod 2) (ZMod 2))).f (n + 1)).hom x) =
          ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
            (ModuleCat.of (ZMod 2) (ZMod 2))).f n).hom
            ((((TopCat.toSSet.obj B).chainComplex
              (ModuleCat.of (ZMod 2) (ZMod 2))).d (n + 1) n).hom x) := fun x ↦ by
    have hcomm := congrArg (fun φ ↦ φ.hom x)
      ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
        (ModuleCat.of (ZMod 2) (ZMod 2))).comm (n + 1) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    exact hcomm
  rw [zmodTwoAugComplexNormKernelSubcomplex_d_val,
    singularChainsRep_zmodTwoInvolution_toAugComplex_d, doubleCoverTransferToNormKernel_val,
    doubleCoverTransferToNormKernel_val, hdE, hdB]
  exact hcomm0 c

/-- When `τ ≠ 1` (so the covering has `2` sheets), `doubleCoverTransferToNormKernel` annihilates
the kernel-subcomplex augmentation over `ZMod 2` (since `2 = 0` in `ZMod 2`, whereas for `τ = 1`
transfer is the identity and preserves augmentation). -/
theorem doubleCoverTransferToNormKernel_aug (hne : τ ≠ 1) (hG2 : ∀ g : G, g = 1 ∨ g = τ)
    (c : ((TauCeti.singularChains (ZMod 2)).obj B).X 0) :
    (zmodTwoAugComplexNormKernelSubcomplex
        (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
          hG.toContinuousConstSMul τ hτ)).aug
        (doubleCoverTransferToNormKernel hG hτ hG2 0 c) = 0 := by
  have := hG.toContinuousConstSMul
  rw [zmodTwoAugComplexNormKernelSubcomplex_aug_apply,
    singularChainsRep_zmodTwoInvolution_toAugComplex_aug,
    doubleCoverTransferToNormKernel_val]
  have hpush :
      (((TauCeti.singularChains (ZMod 2)).map p).f 0).hom
        (((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
          (ModuleCat.of (ZMod 2) (ZMod 2))).f 0).hom c) = 0 :=
    LinearMap.congr_fun (doubleCover_transfer_comp_pushforward hG hτ hne hG2 0).2 c
  have haug :
      TauCeti.singularAugment (ZMod 2) B
          ((((TauCeti.singularChains (ZMod 2)).map p).f 0).hom
            (((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
              (ModuleCat.of (ZMod 2) (ZMod 2))).f 0).hom c)) =
        TauCeti.singularAugment (ZMod 2) E
          (((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
            (ModuleCat.of (ZMod 2) (ZMod 2))).f 0).hom c) :=
    TauCeti.singularAugment_map p _
  rw [← haug, hpush, map_zero]

/-- Over `ZMod 2`, `p_* ∘ K.normOp n = 0` on singular `n`-chains. -/
theorem doubleCover_pushforward_comp_normOp (n : ℕ) :
    (((TauCeti.singularChains (ZMod 2)).map p).f n).hom ∘ₗ
        (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
          hG.toContinuousConstSMul τ hτ).normOp n = 0 := by
  have := hG.toContinuousConstSMul
  have hres :
      (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
          hG.toContinuousConstSMul τ hτ).normOp n =
        @repResidualOp (ZMod 2) _ E G _ _ hG.toContinuousConstSMul τ n :=
    (singularChainsRep_zmodTwoInvolution_toAugComplex_normOp E G τ hτ n).2
  rw [hres]
  exact doubleCover_chainComplexMap_comp_repResidualOp hG (ZMod 2) n

/-- Linear map from tensor coinvariants `(𝔽₂ ⊗ C_n(E; 𝔽₂))_G` to the norm-quotient
`C_n(E; 𝔽₂) ⧸ LinearMap.range (K.normOp n)`. -/
private def coinvariantsToNormQuotientLM (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ) :
    ↥(((Rep.coinvariantsTensor (ZMod 2) G).obj (Rep.trivial (ZMod 2) G (ZMod 2))).obj
        (Rep.of (@TauCeti.singularChainsRepresentation (ZMod 2) _ E G _ _
          hG.toContinuousConstSMul n))) →ₗ[ZMod 2]
      (((TauCeti.singularChains (ZMod 2)).obj E).X n ⧸
        LinearMap.range ((@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
          hG.toContinuousConstSMul τ hτ).normOp n)) :=
  let K := @singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
    hG.toContinuousConstSMul τ hτ
  let bil :
      ZMod 2 →ₗ[ZMod 2] ((TauCeti.singularChains (ZMod 2)).obj E).X n →ₗ[ZMod 2]
        (((TauCeti.singularChains (ZMod 2)).obj E).X n ⧸ LinearMap.range (K.normOp n)) :=
    LinearMap.mk₂ (ZMod 2) (fun a c ↦ Submodule.Quotient.mk (a • c))
      (fun a₁ a₂ c ↦ by rw [add_smul, Submodule.Quotient.mk_add])
      (fun r a c ↦ by rw [smul_assoc, Submodule.Quotient.mk_smul])
      (fun a c₁ c₂ ↦ by rw [smul_add, Submodule.Quotient.mk_add])
      (fun r a c ↦ by rw [smul_comm, Submodule.Quotient.mk_smul])
  Representation.Coinvariants.lift _ (TensorProduct.lift bil) fun g ↦ by
    have := hG.toContinuousConstSMul
    refine TensorProduct.ext (LinearMap.ext₂ fun (a : ZMod 2)
      (c : ((TauCeti.singularChains (ZMod 2)).obj E).X n) ↦ ?_)
    change Submodule.Quotient.mk (a • TauCeti.singularChainsRepresentation (ZMod 2) E G n g c) =
      Submodule.Quotient.mk (a • c)
    rcases hG2 g with hg | hg
    · rw [hg, map_one, one_apply_eq_self]
    · rw [hg, Submodule.Quotient.eq]
      refine ⟨a • c, ?_⟩
      rw [ZModTwoAugComplex.normOp_apply, singularChainsRep_zmodTwoInvolution_toAugComplex_inv,
        map_smul, sub_eq_add_neg, zmod2_neg_eq_self_local, add_comm]

private lemma coinvariantsToNormQuotientLM_mk (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ)
    (a : ZMod 2) (c : ((TauCeti.singularChains (ZMod 2)).obj E).X n) :
    coinvariantsToNormQuotientLM hG hτ hG2 n
      (Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
        (Rep.of (@TauCeti.singularChainsRepresentation (ZMod 2) _ E G _ _
          hG.toContinuousConstSMul n)) a c) =
      Submodule.Quotient.mk (a • c) := by
  rw [Rep.coinvariantsTensorMk_apply, coinvariantsToNormQuotientLM]
  dsimp only
  rw [Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Linear map from `C_n(E; 𝔽₂) ⧸ LinearMap.range (K.normOp n)` to tensor coinvariants
`(𝔽₂ ⊗ C_n(E; 𝔽₂))_G`. -/
private def normQuotientToCoinvariantsLM (n : ℕ) :
    (((TauCeti.singularChains (ZMod 2)).obj E).X n ⧸
        LinearMap.range
          ((@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
            hG.toContinuousConstSMul τ hτ).normOp n)) →ₗ[ZMod 2]
      ↥(((Rep.coinvariantsTensor (ZMod 2) G).obj (Rep.trivial (ZMod 2) G (ZMod 2))).obj
        (Rep.of (@TauCeti.singularChainsRepresentation (ZMod 2) _ E G _ _
          hG.toContinuousConstSMul n))) :=
  let K := @singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
    hG.toContinuousConstSMul τ hτ
  Submodule.liftQ (LinearMap.range (K.normOp n))
    { toFun := fun c ↦
        Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
          (Rep.of (@TauCeti.singularChainsRepresentation (ZMod 2) _ E G _ _
            hG.toContinuousConstSMul n)) 1 c
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun r x ↦ map_smul _ r x }
    (by
      have := hG.toContinuousConstSMul
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm : K.normOp n y =
          y + TauCeti.singularChainsRepresentation (ZMod 2) E G n τ y := by
        rw [ZModTwoAugComplex.normOp_apply, singularChainsRep_zmodTwoInvolution_toAugComplex_inv]
      rw [hnorm, map_add]
      have hτmk :
          Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
              (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) 1
              (TauCeti.singularChainsRepresentation (ZMod 2) E G n τ y) =
            Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
              (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) 1 y := by
        rw [Rep.coinvariantsTensorMk_apply, Rep.coinvariantsTensorMk_apply]
        exact Representation.Coinvariants.mk_self_apply _ τ (1 ⊗ₜ y)
      rw [hτmk]
      exact zmod2_add_self_local _)

/-- **The canonical `ZMod 2`-linear equivalence between tensor coinvariants
`(𝔽₂ ⊗ C_n(E; 𝔽₂))_G` and the Smith norm-quotient `C_n(E; 𝔽₂) ⧸ range (normOp n)`.** -/
def doubleCoverCoinvariantsEquivNormQuotient (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ) :
    ↥(((Rep.coinvariantsTensor (ZMod 2) G).obj (Rep.trivial (ZMod 2) G (ZMod 2))).obj
        (Rep.of (@TauCeti.singularChainsRepresentation (ZMod 2) _ E G _ _
          hG.toContinuousConstSMul n))) ≃ₗ[ZMod 2]
      (((TauCeti.singularChains (ZMod 2)).obj E).X n ⧸
        LinearMap.range ((@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
          hG.toContinuousConstSMul τ hτ).normOp n)) :=
  LinearEquiv.ofLinearMap
    (coinvariantsToNormQuotientLM hG hτ hG2 n)
    (normQuotientToCoinvariantsLM hG hτ n)
    (by
      have := hG.toContinuousConstSMul
      refine Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
      dsimp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
      have hmk :
          normQuotientToCoinvariantsLM hG hτ n (Submodule.Quotient.mk c) =
            Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
              (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) 1 c :=
        rfl
      rw [hmk, coinvariantsToNormQuotientLM_mk hG hτ hG2 n 1 c, one_smul])
    (by
      have := hG.toContinuousConstSMul
      have hid :
          ModuleCat.ofHom
              ((normQuotientToCoinvariantsLM hG hτ n).comp
                (coinvariantsToNormQuotientLM hG hτ hG2 n)) =
            𝟙 (((Rep.coinvariantsTensor (ZMod 2) G).obj (Rep.trivial (ZMod 2) G (ZMod 2))).obj
              (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n))) := by
        refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun (a : ZMod 2)
          (c : ((TauCeti.singularChains (ZMod 2)).obj E).X n) ↦ ?_)
        change normQuotientToCoinvariantsLM hG hτ n (Submodule.Quotient.mk (a • c)) =
          Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
            (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) a c
        have hmk :
            normQuotientToCoinvariantsLM hG hτ n (Submodule.Quotient.mk (a • c)) =
              Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
                (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) 1 (a • c) :=
          rfl
        rw [hmk, map_smul]
        have ha : Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
            (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) a c =
            a • Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
              (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) 1 c := by
          rw [← LinearMap.smul_apply, ← LinearMap.map_smul, smul_eq_mul, mul_one]
        exact ha.symm
      exact congrArg ModuleCat.Hom.hom hid)

private def repCoinvEquiv (n : ℕ) :
    ↥(((Rep.coinvariantsTensor (ZMod 2) G).obj (Rep.trivial (ZMod 2) G (ZMod 2))).obj
        (Rep.of (@TauCeti.singularChainsRepresentation (ZMod 2) _ E G _ _
          hG.toContinuousConstSMul n))) ≃ₗ[ZMod 2]
      ↥((HomologicalComplex.coinvariantsTensorObj (Rep.trivial (ZMod 2) G (ZMod 2))
        (@TauCeti.singularChainsRep (ZMod 2) _ E G _ _ hG.toContinuousConstSMul)).X n) where
  toFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The canonical `ZMod 2`-linear isomorphism
`C_n(E; 𝔽₂) ⧸ range (normOp n) ≃ₗ[ZMod 2] C_n(B; 𝔽₂)`**
induced by `p_*` on a double quotient covering. -/
def doubleCoverNormQuotientEquivBase (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ) :
    (((TauCeti.singularChains (ZMod 2)).obj E).X n ⧸
        LinearMap.range
          ((@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
            hG.toContinuousConstSMul τ hτ).normOp n)) ≃ₗ[ZMod 2]
      ((TauCeti.singularChains (ZMod 2)).obj B).X n where
  toFun q :=
    ((hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).hom.f n).hom
      (repCoinvEquiv hG n ((doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n).symm q))
  map_add' q₁ q₂ := by rw [map_add, map_add, map_add]
  map_smul' r q := by rw [map_smul, map_smul, map_smul, RingHom.id_apply]
  invFun y :=
    doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n
      ((repCoinvEquiv hG n).symm
        (((hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).inv.f n).hom y))
  left_inv q := by
    have h : ((hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).hom.f n ≫
        (hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).inv.f n) = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
    have hx := congrArg
      (fun φ ↦ φ.hom (repCoinvEquiv hG n
        ((doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n).symm q))) h
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] at hx
    have hx' := congrArg (repCoinvEquiv hG n).symm hx
    rw [LinearEquiv.symm_apply_apply] at hx'
    exact (congrArg (doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n) hx').trans
      ((doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n).apply_symm_apply q)
  right_inv y := by
    have h : ((hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).inv.f n ≫
        (hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).hom.f n) = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
    have hy := congrArg (fun φ ↦ φ.hom y) h
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] at hy
    dsimp only
    rw [(doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n).symm_apply_apply,
      LinearEquiv.apply_symm_apply]
    exact hy

/-- Evaluation of `doubleCoverNormQuotientEquivBase` on cosets recovers `p_*`. -/
@[simp]
theorem doubleCoverNormQuotientEquivBase_mk (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ)
    (c : ((TauCeti.singularChains (ZMod 2)).obj E).X n) :
    doubleCoverNormQuotientEquivBase hG hτ hG2 n (Submodule.Quotient.mk c) =
      (((TauCeti.singularChains (ZMod 2)).map p).f n).hom c := by
  have := hG.toContinuousConstSMul
  have hsymm :
      (doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n).symm (Submodule.Quotient.mk c) =
        Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
          (Rep.of (TauCeti.singularChainsRepresentation (ZMod 2) E G n)) 1 c :=
    rfl
  change ((hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).hom.f n).hom
      (repCoinvEquiv hG n ((doubleCoverCoinvariantsEquivNormQuotient hG hτ hG2 n).symm
        (Submodule.Quotient.mk c))) = _
  rw [hsymm]
  exact (hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk
    (ZMod 2) n 1 c).trans (by rw [one_smul])

/-- **Exactness of the double-cover norm-pushforward pair**: `ker (p_*) = range (K.normOp n)`. -/
theorem doubleCover_ker_pushforward_eq_range_normOp (hG2 : ∀ g : G, g = 1 ∨ g = τ) (n : ℕ) :
    LinearMap.ker (((TauCeti.singularChains (ZMod 2)).map p).f n).hom =
      LinearMap.range ((@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
        hG.toContinuousConstSMul τ hτ).normOp n) := by
  have := hG.toContinuousConstSMul
  let K := @singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
    hG.toContinuousConstSMul τ hτ
  apply le_antisymm
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    have hq : doubleCoverNormQuotientEquivBase hG hτ hG2 n (Submodule.Quotient.mk c) = 0 := by
      rw [doubleCoverNormQuotientEquivBase_mk, hc]
    have hmk : (Submodule.Quotient.mk c :
        ((TauCeti.singularChains (ZMod 2)).obj E).X n ⧸ LinearMap.range (K.normOp n)) = 0 :=
      (doubleCoverNormQuotientEquivBase hG hτ hG2 n).injective (hq.trans (map_zero _).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (doubleCover_pushforward_comp_normOp hG hτ n) y

/-- The descended `ZModTwoAugComplexHom` from `zmodTwoAugComplexNormQuotientComplex K` onto
`doubleCoverBaseComplex B`. -/
def doubleCoverNormQuotientHom (hG2 : ∀ g : G, g = 1 ∨ g = τ) :
    ZModTwoAugComplexHom
      (zmodTwoAugComplexNormQuotientComplex
        (@singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
          hG.toContinuousConstSMul τ hτ))
      (doubleCoverBaseComplex B) :=
  let K := @singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
    hG.toContinuousConstSMul τ hτ
  { f := fun n ↦ (doubleCoverNormQuotientEquivBase hG hτ hG2 n).toLinearMap
    comm_d := fun i ↦ by
      have := hG.toContinuousConstSMul
      refine Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
      dsimp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      have hl :
          (doubleCoverBaseComplex B).d i
              ((doubleCoverNormQuotientEquivBase hG hτ hG2 (i + 1)) (Submodule.Quotient.mk c)) =
            (((TauCeti.singularChains (ZMod 2)).obj B).d (i + 1) i).hom
              ((((TauCeti.singularChains (ZMod 2)).map p).f (i + 1)).hom c) := by
        rw [doubleCoverNormQuotientEquivBase_mk, doubleCoverBaseComplex_d]
      have hr :
          (doubleCoverNormQuotientEquivBase hG hτ hG2 i)
              ((zmodTwoAugComplexNormQuotientComplex K).d i (Submodule.Quotient.mk c)) =
            (((TauCeti.singularChains (ZMod 2)).map p).f i).hom
              ((((TauCeti.singularChains (ZMod 2)).obj E).d (i + 1) i).hom c) := by
        rw [zmodTwoAugComplexNormQuotientComplex_d_mk, doubleCoverNormQuotientEquivBase_mk,
          singularChainsRep_zmodTwoInvolution_toAugComplex_d]
      have hc := ConcreteCategory.congr_hom
        (((TauCeti.singularChains (ZMod 2)).map p).comm (i + 1) i) c
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
      exact hl.trans (hc.trans hr.symm)
    comm_aug := by
      have := hG.toContinuousConstSMul
      refine Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
      dsimp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      change (doubleCoverBaseComplex B).aug
          (doubleCoverNormQuotientEquivBase hG hτ hG2 0 (Submodule.Quotient.mk c)) =
        (zmodTwoAugComplexNormQuotientComplex K).aug (Submodule.Quotient.mk c)
      rw [doubleCoverNormQuotientEquivBase_mk, doubleCoverBaseComplex_aug,
        zmodTwoAugComplexNormQuotientComplex_aug_mk,
        singularChainsRep_zmodTwoInvolution_toAugComplex_aug]
      exact TauCeti.singularAugment_map p c
    comm_inv := fun i ↦ by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
      dsimp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      change (doubleCoverBaseComplex B).inv i
          (doubleCoverNormQuotientEquivBase hG hτ hG2 i (Submodule.Quotient.mk c)) =
        doubleCoverNormQuotientEquivBase hG hτ hG2 i
          ((zmodTwoAugComplexNormQuotientComplex K).inv i (Submodule.Quotient.mk c))
      rw [doubleCoverBaseComplex_inv, zmodTwoAugComplexNormQuotientComplex_inv,
        LinearMap.id_apply, LinearMap.id_apply] }

/-- **Factorization of `p_*` and `singularChainsRepCoinvariantsTensorIso` through
`zmodTwoAugComplexNormQuotientComplex` over `ZMod 2`.**
On any double quotient covering `p : E ⟶ B` with deck group `{1, τ}`:
1. `doubleCoverNormQuotientHom ∘ normQuotientProjHom` recovers `p_*` on `C_*(E; 𝔽₂)`;
2. `singularChainsRepCoinvariantsTensorIso` sends `1 ⊗ c` to the same base chain via
   `doubleCoverNormQuotientHom`;
3. `doubleCoverNormQuotientHom` is bijective in every degree `n`;
4. `ker (p_*) = range (K.normOp n)` and `p^! ∘ p_* = K.normOp n`. -/
theorem zmodTwoNormOp_coinvariants_factorization (hne : τ ≠ 1) (hG2 : ∀ g : G, g = 1 ∨ g = τ)
    (n : ℕ) (c : ((TauCeti.singularChains (ZMod 2)).obj E).X n) :
    let K := @singularChainsRep_zmodTwoInvolution_toAugComplex E G _ _
      hG.toContinuousConstSMul τ hτ
    (doubleCoverNormQuotientHom hG hτ hG2).f n ((normQuotientProjHom K).f n c) =
        (((TauCeti.singularChains (ZMod 2)).map p).f n).hom c ∧
      ((hG.singularChainsRepCoinvariantsTensorIso (ZMod 2)).hom.f n).hom
          (Rep.coinvariantsTensorMk (Rep.trivial (ZMod 2) G (ZMod 2))
            (Rep.of (@TauCeti.singularChainsRepresentation (ZMod 2) _ E G _ _
              hG.toContinuousConstSMul n)) 1 c) =
        (doubleCoverNormQuotientHom hG hτ hG2).f n ((normQuotientProjHom K).f n c) ∧
      Function.Bijective ((doubleCoverNormQuotientHom hG hτ hG2).f n) ∧
      LinearMap.ker (((TauCeti.singularChains (ZMod 2)).map p).f n).hom =
        LinearMap.range (K.normOp n) ∧
      ((hG.isCoveringMap.singularTransfer (doubleCover_finite_fiber hG hG2)
          (ModuleCat.of (ZMod 2) (ZMod 2))).f n).hom
          ((((TauCeti.singularChains (ZMod 2)).map p).f n).hom c) = K.normOp n c := by
  have := hG.toContinuousConstSMul
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [normQuotientProjHom_f_apply]
    exact doubleCoverNormQuotientEquivBase_mk hG hτ hG2 n c
  · rw [hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk, one_smul,
      normQuotientProjHom_f_apply]
    exact (doubleCoverNormQuotientEquivBase_mk hG hτ hG2 n c).symm
  · exact (doubleCoverNormQuotientEquivBase hG hτ hG2 n).bijective
  · exact doubleCover_ker_pushforward_eq_range_normOp hG hτ hG2 n
  · exact LinearMap.congr_fun (doubleCover_transfer_comp_pushforward hG hτ hne hG2 n).1 c

end ZModTwoDoubleCover

end DoubleCoverTransferAndNorm

/-! ### 3. Concrete `ℤ/2ℤ` Antipodal Double-Cover Witness on the Circle -/

section CircleDoubleCoverWitness

/-- The `2`-element kernel subgroup `{1, -1} ≤ Circle` of the squaring map `z ↦ z^2`. -/
abbrev antipodalCircleGroup : Type 0 := ↥(powMonoidHom (α := Circle) 2).ker

/-- The nontrivial antipodal involution `-1 ∈ antipodalCircleGroup`. -/
def antipodalCircleInvolution : antipodalCircleGroup :=
  ⟨(-1 : Circle), by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    simp⟩

/-- `antipodalCircleInvolution` squares to `1`. -/
@[simp]
theorem antipodalCircleInvolution_mul_self :
    antipodalCircleInvolution * antipodalCircleInvolution = 1 := by
  apply Subtype.ext
  simp [antipodalCircleInvolution]

/-- `antipodalCircleInvolution` is nontrivial (`-1 ≠ 1`). -/
theorem antipodalCircleInvolution_ne_one : antipodalCircleInvolution ≠ 1 := by
  intro h
  have hc : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
    congrArg (fun x : antipodalCircleGroup ↦ ((x : Circle) : ℂ)) h
  norm_num at hc

/-- Every element of `antipodalCircleGroup` is either `1` or `antipodalCircleInvolution`. -/
theorem antipodalCircleGroup_eq_one_or (g : antipodalCircleGroup) :
    g = 1 ∨ g = antipodalCircleInvolution := by
  have hg : ((g : Circle) : ℂ) ^ 2 = 1 := by
    have hmem := g.2
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hmem
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (Subtype.val : Circle → ℂ) hmem
  rcases sq_eq_one_iff.mp hg with h1 | hm1
  · left
    exact Subtype.ext (Subtype.ext h1)
  · right
    exact Subtype.ext (Subtype.ext hm1)

/-- `antipodalCircleInvolution` acts on `Circle` by negation (the antipodal map `z ↦ -z`). -/
@[simp]
theorem antipodalCircleInvolution_smul (z : Circle) :
    antipodalCircleInvolution • z = -z := by
  change (-1 : Circle) * z = -z
  simp

/-- The squaring map `z ↦ z^2` on `Circle` is a quotient covering map for `antipodalCircleGroup`. -/
theorem antipodalCircle_isQuotientCoveringMap :
    IsQuotientCoveringMap
      (TopCat.ofHom ⟨(· ^ 2 : Circle → Circle), continuous_pow 2⟩ :
        TopCat.of Circle ⟶ TopCat.of Circle)
      antipodalCircleGroup :=
  Circle.isQuotientCoveringMap_npow 2

/-- **Concrete `ℤ/2ℤ` antipodal double-cover witness on `Circle`.**
For the squaring double cover `p : S¹ → S¹` (`z ↦ z²`) with antipodal deck involution `τ = -1`:
1. The singular `0`-chain `σ₀` at `1 ∈ S¹` has nonzero norm `K.normOp 0 σ₀ ≠ 0` and
   augmentation `1`;
2. `K.aug (K.normOp 0 σ₀) = 0` and `p_* (K.normOp 0 σ₀) = 0`;
3. `p^! (p_* σ₀) = K.normOp 0 σ₀`;
4. the coinvariant class `(normQuotientProjHom K).f 0 σ₀` is nonzero; and
5. `m`-fold iterated equivariant barycentric subdivision commutes with `K.normOp` on `σ₀`. -/
theorem zmodTwoAntipodal_subdivAug_witness (m : ℕ) :
    let E : TopCat.{0} := TopCat.of Circle
    let p : E ⟶ E := TopCat.ofHom ⟨(· ^ 2 : Circle → Circle), continuous_pow 2⟩
    let K := singularChainsRep_zmodTwoInvolution_toAugComplex E antipodalCircleGroup
      antipodalCircleInvolution antipodalCircleInvolution_mul_self
    let σ₀ : ((TauCeti.singularChains (ZMod 2)).obj E).X 0 :=
      TauCeti.pointChain (ZMod 2) (1 : Circle)
    K.normOp 0 σ₀ ≠ 0 ∧
      K.aug σ₀ = 1 ∧
      K.aug (K.normOp 0 σ₀) = 0 ∧
      (((TauCeti.singularChains (ZMod 2)).map p).f 0).hom (K.normOp 0 σ₀) = 0 ∧
      ((antipodalCircle_isQuotientCoveringMap.isCoveringMap.singularTransfer
          (doubleCover_finite_fiber antipodalCircle_isQuotientCoveringMap
            antipodalCircleGroup_eq_one_or)
          (ModuleCat.of (ZMod 2) (ZMod 2))).f 0).hom
          ((((TauCeti.singularChains (ZMod 2)).map p).f 0).hom σ₀) = K.normOp 0 σ₀ ∧
      (normQuotientProjHom K).f 0 σ₀ ≠ 0 ∧
      K.normOp 0 ((singularChainsRepIteratedSubdivisionAugHom E antipodalCircleGroup
          antipodalCircleInvolution antipodalCircleInvolution_mul_self m).f 0 σ₀) =
        K.normOp 0 σ₀ := by
  classical
  let E : TopCat.{0} := TopCat.of Circle
  let p : E ⟶ E := TopCat.ofHom ⟨(· ^ 2 : Circle → Circle), continuous_pow 2⟩
  let K := singularChainsRep_zmodTwoInvolution_toAugComplex E antipodalCircleGroup
    antipodalCircleInvolution antipodalCircleInvolution_mul_self
  let σ₀ : ((TauCeti.singularChains (ZMod 2)).obj E).X 0 :=
    TauCeti.pointChain (ZMod 2) (1 : Circle)
  have hfact := zmodTwoNormOp_coinvariants_factorization antipodalCircle_isQuotientCoveringMap
    antipodalCircleInvolution_mul_self antipodalCircleInvolution_ne_one
    antipodalCircleGroup_eq_one_or 0 σ₀
  refine ⟨?_, ?_, ?_, ?_, hfact.2.2.2.2, ?_, ?_⟩
  · intro hzero
    let eval1 : ((TauCeti.singularChains (ZMod 2)).obj E).X 0 →ₗ[ZMod 2] ZMod 2 :=
      TauCeti.chainsDesc fun s ↦ if TopCat.toSSetObj₀Equiv s = (1 : Circle) then 1 else 0
    have hev : eval1 (K.normOp 0 σ₀) = 0 := by rw [hzero, map_zero]
    rw [ZModTwoAugComplex.normOp_apply, map_add,
      singularChainsRep_zmodTwoInvolution_toAugComplex_inv,
      TauCeti.singularChainsRepresentation_apply] at hev
    have hσ₀ : σ₀ = TauCeti.simplexChain
        ((TopCat.toSSetObj₀Equiv (X := E)).symm (1 : Circle)) (1 : ZMod 2) := rfl
    rw [hσ₀, TauCeti.singularChains_map_f_simplexChain] at hev
    have hne1 : (-1 : Circle) ≠ (1 : Circle) := by
      intro hc
      have hval : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val hc
      norm_num at hval
    have hev1 :
        eval1 (TauCeti.simplexChain
            ((TopCat.toSSetObj₀Equiv (X := E)).symm (1 : Circle)) (1 : ZMod 2)) = 1 := by
      dsimp only [eval1]
      rw [TauCeti.chainsDesc_simplexChain, Equiv.apply_symm_apply]
      split_ifs with h
      · exact one_smul _ _
      · exact False.elim (h rfl)
    have hmap1 :
        TopCat.toSSetObj₀Equiv
            ((TopCat.toSSet.map
              (TopCat.ofHom ⟨(antipodalCircleInvolution • · : E → E),
                continuous_const_smul antipodalCircleInvolution⟩)).app (Opposite.op ⦋0⦌)
              ((TopCat.toSSetObj₀Equiv (X := E)).symm (1 : Circle))) =
          (-1 : Circle) := by
      change antipodalCircleInvolution •
          TopCat.toSSetObj₀Equiv ((TopCat.toSSetObj₀Equiv (X := E)).symm (1 : Circle)) =
        (-1 : Circle)
      rw [Equiv.apply_symm_apply]
      exact antipodalCircleInvolution_smul (1 : Circle)
    have hev2 :
        eval1 (TauCeti.simplexChain
            ((TopCat.toSSet.map
              (TopCat.ofHom ⟨(antipodalCircleInvolution • · : E → E),
                continuous_const_smul antipodalCircleInvolution⟩)).app (Opposite.op ⦋0⦌)
              ((TopCat.toSSetObj₀Equiv (X := E)).symm (1 : Circle))) (1 : ZMod 2)) = 0 := by
      dsimp only [eval1]
      rw [TauCeti.chainsDesc_simplexChain, hmap1]
      split_ifs with h
      · exact False.elim (hne1 h)
      · exact smul_zero _
    rw [hev1, hev2, add_zero] at hev
    exact one_ne_zero hev
  · rw [singularChainsRep_zmodTwoInvolution_toAugComplex_aug]
    exact TauCeti.singularAugment_simplexChain (k := ZMod 2) E _ 1
  · exact K.aug_normOp_apply σ₀
  · exact LinearMap.congr_fun
      (doubleCover_pushforward_comp_normOp antipodalCircle_isQuotientCoveringMap
        antipodalCircleInvolution_mul_self 0) σ₀
  · intro hq
    have haug1 : (zmodTwoAugComplexNormQuotientComplex K).aug
        ((normQuotientProjHom K).f 0 σ₀) = 1 := by
      rw [normQuotientProjHom_f_apply, zmodTwoAugComplexNormQuotientComplex_aug_mk,
        singularChainsRep_zmodTwoInvolution_toAugComplex_aug]
      exact TauCeti.singularAugment_simplexChain (k := ZMod 2) E _ 1
    rw [hq, map_zero] at haug1
    exact zero_ne_one haug1
  · have hsub0 :
        ((singularChainsRepIteratedSubdivisionAugHom E antipodalCircleGroup
            antipodalCircleInvolution antipodalCircleInvolution_mul_self m).f 0) σ₀ = σ₀ := by
      rw [singularChainsRepIteratedSubdivisionAugHom_f]
      exact congrArg (fun φ ↦ φ.hom σ₀)
        (iteratedSingularSubdivisionX_degree_zero (ModuleCat.of (ZMod 2) (ZMod 2)) E m)
    rw [hsub0]

end CircleDoubleCoverWitness

end AlgebraicTopology.SubdivAugGroupHomInterop
