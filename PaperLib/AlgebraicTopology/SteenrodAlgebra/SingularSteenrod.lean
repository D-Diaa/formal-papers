/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.DyerLashof.KroneckerSteenrod
import PaperLib.AlgebraicTopology.SteenrodAlgebra.SSetSteenrod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Data.Finsupp.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.Algebra.Homology.Kronecker

/-!
# Natural Mod-$2$ Steenrod Operations on Singular Cohomology and Homology

This module specializes the simplicial mod-$2$ Steenrod squares of
`PaperLib.AlgebraicTopology.SteenrodAlgebra.SSetSteenrod` along the singular simplicial set
functor `TopCat.toSSet` to construct a complete, natural system of cohomological Steenrod squares
and Kronecker-dual homological downward Steenrod operations on `TopCat.{0}` entirely under standard
Lean axioms.

## Main Definitions and Results

* `PaperLib.AlgebraicTopology.SteenrodAlgebra.singularSteenrodSquares`: the canonical
  `AlgebraicTopology.SteenrodSquares X.modTwoCohomology` structure on every `X : TopCat.{0}`.
* `PaperLib.AlgebraicTopology.SteenrodAlgebra.isSteenrodAlgebra_singularSteenrodSquares`:
  verification of all four Steenrod algebra axioms (`Sq^0 = id`, `Sq^p_p(x) = x ⌣ x`, unstability
  `Sq^i_p = 0` for `i > p`, and the Cartan formula for the Alexander–Whitney cup product).
* `PaperLib.AlgebraicTopology.SteenrodAlgebra.satisfiesGradedAdem_singularSteenrodSquares`:
  all graded mod-$2$ Adem relations on `X.modTwoCohomology`.
* `PaperLib.AlgebraicTopology.SteenrodAlgebra.singularSteenrodSquares_naturality`: contravariant
  pullback naturality `f^*(Sq^r_n α) = Sq^r_n (f^* α)`.
* `PaperLib.AlgebraicTopology.SteenrodAlgebra.singularDualSteenrodOps`: Kronecker-dual downward
  Steenrod operations `P_r` on `X.ModTwoHomology`, constructed via finite-support simplicial
  subsets, finite-dimensional double-dual reflexivity over `ZMod 2`, and universal-coefficient
  Kronecker duality.
* `PaperLib.AlgebraicTopology.SteenrodAlgebra.isKroneckerDualSteenrod_singular` and
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.singularDualSteenrodOps_naturality`: Kronecker
  adjointness and covariant pushforward naturality `f_*(P_r z) = P_r (f_* z)`.

## References

* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), no. 2, 290–320, DOI `10.2307/1969172`.
* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. **38** (1952), no. 8, 720–726, DOI `10.1073/pnas.38.8.720`.
* J.-P. Serre, *Cohomologie modulo 2 des complexes d'Eilenberg–MacLane*, Comment. Math. Helv.
  **27** (1953), 198–232, DOI `10.1007/bf02564562`.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapters I, VII, and VIII,
  DOI `10.1515/9781400881673`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial MonoidalCategory

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-! ### Part 1: Cohomological Steenrod Squares on `TopCat.{0}` -/

/-- Canonical mod-$2$ Steenrod squares on `X.modTwoCohomology` obtained from the simplicial
Steenrod squares `sqSSet` on the singular simplicial set `TopCat.toSSet.obj X`. -/
@[instance_reducible]
def singularSteenrodSquares (X : TopCat.{0}) :
    _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology where
  sq r n := (sqSSet (TopCat.toSSet.obj X) r n).toAddMonoidHom

/-- Evaluation of `singularSteenrodSquares` agrees with `sqSSet (TopCat.toSSet.obj X)`. -/
private lemma singularSteenrodSquares_sq_apply (X : TopCat.{0}) (r n : ℕ)
    (α : X.modTwoCohomology n) :
    (singularSteenrodSquares X).sq r n α = sqSSet (TopCat.toSSet.obj X) r n α := rfl

/-- On cocycle classes, the Alexander–Whitney graded cup product `GradedMonoid.GMul.mul` on
`X.modTwoCohomology` coincides with `cupCochain`. -/
private lemma cochainClass_gmul (X : TopCat.{0}) {p q : ℕ}
    {u : (TopCat.toSSet.obj X) _⦋p⦌ → ZMod 2}
    {v : (TopCat.toSSet.obj X) _⦋q⦌ → ZMod 2}
    (hu : dCochain u = 0) (hv : dCochain v = 0) :
    GradedMonoid.GMul.mul (A := X.modTwoCohomology)
        (cochainClass (TopCat.toSSet.obj X) u hu)
        (cochainClass (TopCat.toSSet.obj X) v hv) =
      cochainClass (TopCat.toSSet.obj X) (cupCochain (TopCat.toSSet.obj X) u v)
        (dCochain_cupCochain (TopCat.toSSet.obj X) hu hv) := by
  rw [cochainClass_def, cochainClass_def, cochainClass_def]
  change X.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
      ((ssetModTwoCochainComplex (TopCat.toSSet.obj X)).homologyπ p
        (cochainMkCycle (TopCat.toSSet.obj X) u hu))
      ((ssetModTwoCochainComplex (TopCat.toSSet.obj X)).homologyπ q
        (cochainMkCycle (TopCat.toSSet.obj X) v hv)) =
    (ssetModTwoCochainComplex (TopCat.toSSet.obj X)).homologyπ (p + q)
      (cochainMkCycle (TopCat.toSSet.obj X) (cupCochain (TopCat.toSSet.obj X) u v)
        (dCochain_cupCochain (TopCat.toSSet.obj X) hu hv))
  erw [TopCat.singularCup_homologyπ]
  congr 1
  have hinj : Function.Injective
      ((ssetModTwoCochainComplex (TopCat.toSSet.obj X)).iCycles (p + q)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hinj
  apply (cochainVal (TopCat.toSSet.obj X) (p + q)).injective
  ext σ
  rw [cochainVal_iCycles_cochainMkCycle, cupCochain_apply]
  have hcyc : (ssetModTwoCochainComplex (TopCat.toSSet.obj X)).iCycles (p + q)
      (TauCeti.ChainComplex.cupCycles (ZMod 2)
        (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
        (cochainMkCycle (TopCat.toSSet.obj X) u hu)
        (cochainMkCycle (TopCat.toSSet.obj X) v hv)) =
      TauCeti.ChainComplex.cupCochain (ZMod 2)
        (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl
        ((ssetModTwoCochainComplex (TopCat.toSSet.obj X)).iCycles p
          (cochainMkCycle (TopCat.toSSet.obj X) u hu))
        ((ssetModTwoCochainComplex (TopCat.toSSet.obj X)).iCycles q
          (cochainMkCycle (TopCat.toSSet.obj X) v hv)) :=
    TauCeti.ChainComplex.iCycles_cupCycles _ _ p q (p + q) rfl _ _
  rw [hcyc]
  have hval := TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal X (ZMod 2)
    p q (p + q) rfl
    ((ssetModTwoCochainComplex (TopCat.toSSet.obj X)).iCycles p
      (cochainMkCycle (TopCat.toSSet.obj X) u hu))
    ((ssetModTwoCochainComplex (TopCat.toSSet.obj X)).iCycles q
      (cochainMkCycle (TopCat.toSSet.obj X) v hv)) σ
  have hu' := congrFun (cochainVal_iCycles_cochainMkCycle (TopCat.toSSet.obj X) u hu)
    ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ)
  have hv' := congrFun (cochainVal_iCycles_cochainMkCycle (TopCat.toSSet.obj X) v hv)
    ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ)
  rw [cochainVal_apply_eq] at hu' hv'
  exact (cochainVal_apply_eq (TopCat.toSSet.obj X) (p + q) _ σ).trans
    (hval.trans (congrArg₂ (· * ·) hu' hv'))

/-- `singularSteenrodSquares X` satisfies all four Steenrod algebra axioms
(`AlgebraicTopology.IsSteenrodAlgebra X.modTwoCohomology`). -/
theorem isSteenrodAlgebra_singularSteenrodSquares (X : TopCat.{0}) :
    @_root_.AlgebraicTopology.IsSteenrodAlgebra X.modTwoCohomology _ _
      (singularSteenrodSquares X) := by
  let _ : _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology :=
    singularSteenrodSquares X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x
    exact sqSSet_zero (TopCat.toSSet.obj X) n x
  · intro p x
    obtain ⟨u, hu, rfl⟩ := exists_cochainClass_eq (TopCat.toSSet.obj X) p x
    rw [singularSteenrodSquares_sq_apply, sqSSet_cochainClass, cochainClass_gmul]
    exact cochainClass_eq_of_eq (TopCat.toSSet.obj X) _ _ (sqCochain_self _ p u)
  · intro p i x hpi
    exact sqSSet_of_gt (TopCat.toSSet.obj X) hpi x
  · intro p q k x y
    obtain ⟨u, hu, rfl⟩ := exists_cochainClass_eq (TopCat.toSSet.obj X) p x
    obtain ⟨v, hv, rfl⟩ := exists_cochainClass_eq (TopCat.toSSet.obj X) q y
    rw [cochainClass_gmul, singularSteenrodSquares_sq_apply, sqSSet_cochainClass,
      cochainClass_sqCochain_cupCochain (TopCat.toSSet.obj X) p q k hu hv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.AlgebraicTopology.SteenrodSquares.cartanTerm_def]
    split_ifs with h
    · congr 1
      rw [singularSteenrodSquares_sq_apply, singularSteenrodSquares_sq_apply,
        sqSSet_cochainClass, sqSSet_cochainClass, cochainClass_gmul]
    · rfl

/-- `TopCat.modTwoGradedSqModule X` equipped with `singularSteenrodSquares X` satisfies all
graded mod-$2$ Adem relations. -/
theorem satisfiesGradedAdem_singularSteenrodSquares (X : TopCat.{0}) :
    (@TopCat.modTwoGradedSqModule X (singularSteenrodSquares X)).SatisfiesGradedAdem := by
  have heq : @TopCat.modTwoGradedSqModule X (singularSteenrodSquares X) =
      ssetGradedSqModule (TopCat.toSSet.obj X) := by
    cases h : @TopCat.modTwoGradedSqModule X (singularSteenrodSquares X) with
    | mk sq₁ =>
      cases h' : ssetGradedSqModule (TopCat.toSSet.obj X) with
      | mk sq₂ =>
        congr 1
        funext a n
        ext α
        have h1 : sq₁ a n α =
            (@TopCat.modTwoGradedSqModule X (singularSteenrodSquares X)).sq a n α := by
          rw [h]
        have h2 : sq₂ a n α = (ssetGradedSqModule (TopCat.toSSet.obj X)).sq a n α := by
          rw [h']
        rw [h1, h2, TopCat.modTwoGradedSqModule_sq_apply, ssetGradedSqModule_sq]
        rfl
  rw [heq]
  exact ssetGradedSqModule_satisfiesGradedAdem (TopCat.toSSet.obj X)

/-- Contravariant pullback naturality of `singularSteenrodSquares` along continuous maps
`f : X ⟶ Y`. -/
theorem singularSteenrodSquares_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (r n : ℕ)
    (α : Y.modTwoCohomology n) :
    (TopCat.singularCohomologyMap f (n + r)).hom ((singularSteenrodSquares Y).sq r n α) =
      (singularSteenrodSquares X).sq r n ((TopCat.singularCohomologyMap f n).hom α) :=
  sqSSet_naturality (TopCat.toSSet.map f) r n α

/-! ### Part 2: Finite Simplicial Subsets and Kronecker Double-Dual Existence -/

private abbrev zmod2Obj : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

/-- Linear equivalence identifying the `k`-th mod-$2$ chain group `(K.chainComplex zmod2Obj).X k`
with finitely supported mod-$2$ formal linear combinations of `k`-simplices `K _⦋k⦌ →₀ ZMod 2`. -/
private def chainEquivFinsupp (K : SSet.{0}) (k : ℕ) :
    (K.chainComplex zmod2Obj).X k ≃ₗ[ZMod 2] (K _⦋k⦌ →₀ ZMod 2) := by
  let f : K _⦋k⦌ → (zmod2Obj ⟶ ModuleCat.of (ZMod 2) (K _⦋k⦌ →₀ ZMod 2)) := fun σ ↦
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (K _⦋k⦌ →₀ ZMod 2)
      (Finsupp.single σ (1 : ZMod 2)))
  let toHom : (K.chainComplex zmod2Obj).X k ⟶ ModuleCat.of (ZMod 2) (K _⦋k⦌ →₀ ZMod 2) :=
    Cofan.IsColimit.desc (K.isColimitChainComplexXCofan zmod2Obj k) f
  let invLin : (K _⦋k⦌ →₀ ZMod 2) →ₗ[ZMod 2] (K.chainComplex zmod2Obj).X k :=
    Finsupp.linearCombination (ZMod 2)
      (fun σ : K _⦋k⦌ ↦ K.ιChainComplex (R := zmod2Obj) σ (1 : ZMod 2))
  refine LinearEquiv.ofLinearMap toHom.hom invLin ?_ ?_
  · ext σ τ
    have hfac : K.ιChainComplex (R := zmod2Obj) σ ≫ toHom = f σ :=
      Cofan.IsColimit.fac (K.isColimitChainComplexXCofan zmod2Obj k) f σ
    have h1 := congrFun (congrArg DFunLike.coe
      (ConcreteCategory.congr_hom hfac (1 : ZMod 2))) τ
    simpa [invLin, f, Finsupp.linearCombination_single] using h1
  · have heq : toHom ≫ ModuleCat.ofHom invLin = 𝟙 ((K.chainComplex zmod2Obj).X k) := by
      refine SSet.chainComplex_hom_ext fun σ ↦ ?_
      have hfac : K.ιChainComplex (R := zmod2Obj) σ ≫ toHom = f σ :=
        Cofan.IsColimit.fac (K.isColimitChainComplexXCofan zmod2Obj k) f σ
      rw [← Category.assoc, hfac, Category.comp_id]
      ext
      simp [invLin, f, Finsupp.linearCombination_single]
    exact congrArg ModuleCat.Hom.hom heq

private lemma chainEquivFinsupp_ι (K : SSet.{0}) {k : ℕ} (σ : K _⦋k⦌) (c : ZMod 2) :
    chainEquivFinsupp K k (K.ιChainComplex (R := zmod2Obj) σ c) = Finsupp.single σ c := by
  have h1 : K.ιChainComplex (R := zmod2Obj) σ c =
      c • K.ιChainComplex (R := zmod2Obj) σ (1 : ZMod 2) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  have h0 : chainEquivFinsupp K k (K.ιChainComplex (R := zmod2Obj) σ (1 : ZMod 2)) =
      Finsupp.single σ (1 : ZMod 2) := by
    have hinv : (chainEquivFinsupp K k).symm (Finsupp.single σ (1 : ZMod 2)) =
        K.ιChainComplex (R := zmod2Obj) σ (1 : ZMod 2) := by
      change Finsupp.linearCombination (ZMod 2)
          (fun τ : K _⦋k⦌ ↦ K.ιChainComplex (R := zmod2Obj) τ (1 : ZMod 2))
          (Finsupp.single σ 1) = _
      simp [Finsupp.linearCombination_single]
    rw [← hinv, LinearEquiv.apply_symm_apply]
  rw [h0, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma chainEquivFinsupp_naturality {K L : SSet.{0}} (f : K ⟶ L) (k : ℕ)
    (c : (K.chainComplex zmod2Obj).X k) :
    chainEquivFinsupp L k ((SSet.chainComplexMap f zmod2Obj).f k c) =
      Finsupp.mapDomain (f.app (op ⦋k⦌)) (chainEquivFinsupp K k c) := by
  have hmor : (SSet.chainComplexMap f zmod2Obj).f k ≫
        ModuleCat.ofHom (chainEquivFinsupp L k).toLinearMap =
      ModuleCat.ofHom (chainEquivFinsupp K k).toLinearMap ≫
        ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (f.app (op ⦋k⦌))) := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
    have hι := ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f (f := f) (R := zmod2Obj) (x := σ)) (1 : ZMod 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hι
    rw [hι, chainEquivFinsupp_ι, chainEquivFinsupp_ι, Finsupp.mapDomain_single]
  exact ConcreteCategory.congr_hom hmor c

/-- The simplicial subset of `K : SSet.{0}` generated by a finite set `S` of `N`-simplices. -/
private def finSubSSet (K : SSet.{0}) (N : ℕ) (S : Finset (K _⦋N⦌)) : SSet.{0} where
  obj m := { τ : K.obj m // ∃ σ ∈ S, ∃ f : m.unop ⟶ ⦋N⦌, K.map f.op σ = τ }
  map g := TypeCat.ofHom fun τ ↦ ⟨K.map g τ.1, by
    obtain ⟨σ, hσ, f, hf⟩ := τ.2
    refine ⟨σ, hσ, g.unop ≫ f, ?_⟩
    simp [op_comp, hf]⟩
  map_id m := by
    ext τ
    exact ConcreteCategory.congr_hom (K.map_id m) τ.1
  map_comp g h := by
    ext τ
    exact ConcreteCategory.congr_hom (K.map_comp g h) τ.1

/-- Canonical monic inclusion `finSubSSet K N S ⟶ K`. -/
private def finSubSSetIncl (K : SSet.{0}) (N : ℕ) (S : Finset (K _⦋N⦌)) :
    finSubSSet K N S ⟶ K where
  app _ := TypeCat.ofHom fun τ ↦ τ.1
  naturality _ _ _ := rfl

private lemma finite_simplexHom (k N : ℕ) : Finite (⦋k⦌ ⟶ ⦋N⦌) :=
  Finite.of_injective
    (fun f : ⦋k⦌ ⟶ ⦋N⦌ ↦ (f.toOrderHom : Fin (k + 1) → Fin (N + 1)))
    fun _ _ h ↦ by ext i; exact congrArg Fin.val (congrFun h i)

private lemma finite_finSubSSet (K : SSet.{0}) (N : ℕ) (S : Finset (K _⦋N⦌)) (k : ℕ) :
    Finite ((finSubSSet K N S) _⦋k⦌) := by
  let _ : Finite (⦋k⦌ ⟶ ⦋N⦌) := finite_simplexHom k N
  refine Finite.of_surjective
    (fun p : ↥S × (⦋k⦌ ⟶ ⦋N⦌) ↦
      (⟨K.map p.2.op p.1.1, ⟨p.1.1, p.1.2, p.2, rfl⟩⟩ : (finSubSSet K N S) _⦋k⦌)) ?_
  rintro ⟨τ, σ, hσ, f, rfl⟩
  exact ⟨(⟨σ, hσ⟩, f), rfl⟩

/-- If `A _⦋k⦌` is finite, then `(A.chainComplex zmod2Obj).homology k` is finite-dimensional over
`ZMod 2`. -/
private lemma moduleFinite_homology_of_finite (A : SSet.{0}) (k : ℕ) (hfin : Finite (A _⦋k⦌)) :
    Module.Finite (ZMod 2) ((A.chainComplex zmod2Obj).homology k) := by
  let _ : Fintype (A _⦋k⦌) := Fintype.ofFinite (A _⦋k⦌)
  have hfinX : Module.Finite (ZMod 2) ((A.chainComplex zmod2Obj).X k) := by
    let e := (chainEquivFinsupp A k).trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _)
    exact Module.Finite.equiv e.symm
  have hfinCyc : Module.Finite (ZMod 2) ((A.chainComplex zmod2Obj).cycles k) := by
    have hinj : Function.Injective ((A.chainComplex zmod2Obj).iCycles k) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    let e : (A.chainComplex zmod2Obj).cycles k ≃ₗ[ZMod 2]
        LinearMap.range ((A.chainComplex zmod2Obj).iCycles k).hom :=
      LinearEquiv.ofInjective ((A.chainComplex zmod2Obj).iCycles k).hom hinj
    exact Module.Finite.equiv e.symm
  have hsurj : Function.Surjective ((A.chainComplex zmod2Obj).homologyπ k).hom :=
    HomologicalComplex.moduleCat_homologyπ_surjective (A.chainComplex zmod2Obj) k
  exact Module.Finite.of_surjective ((A.chainComplex zmod2Obj).homologyπ k).hom hsurj

/-- Every mod-$2$ homology class `z ∈ H_m(K; ℤ/2)` lies in the image of `H_m(A; ℤ/2)` for a
simplicial subset `A = finSubSSet K m S` with `A _⦋k⦌` finite in every degree `k`. -/
private lemma exists_lift_homology_finSubSSet (K : SSet.{0}) (m : ℕ)
    (z : (K.chainComplex zmod2Obj).homology m) :
    ∃ (A : SSet.{0}) (ι : A ⟶ K) (zA : (A.chainComplex zmod2Obj).homology m),
      (∀ k, Finite (A _⦋k⦌)) ∧
      HomologicalComplex.homologyMap (SSet.chainComplexMap ι zmod2Obj) m zA = z := by
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (K.chainComplex zmod2Obj) m z
  let x : (K.chainComplex zmod2Obj).X m := (K.chainComplex zmod2Obj).iCycles m c
  let f : K _⦋m⦌ →₀ ZMod 2 := chainEquivFinsupp K m x
  let S : Finset (K _⦋m⦌) := f.support
  let A : SSet.{0} := finSubSSet K m S
  let ι : A ⟶ K := finSubSSetIncl K m S
  have hι_inj : ∀ k, Function.Injective (ι.app (op ⦋k⦌)) := fun _ _ _ h ↦ Subtype.ext h
  have hmap_inj : ∀ k, Function.Injective ((SSet.chainComplexMap ι zmod2Obj).f k) := by
    intro k a b hab
    apply (chainEquivFinsupp A k).injective
    have h1 := congrArg (chainEquivFinsupp K k) hab
    rw [chainEquivFinsupp_naturality, chainEquivFinsupp_naturality] at h1
    exact Finsupp.mapDomain_injective (hι_inj k) h1
  let fA : A _⦋m⦌ →₀ ZMod 2 :=
    Finsupp.comapDomain (ι.app (op ⦋m⦌)) f fun a _ b _ h ↦ hι_inj m h
  have hfA_map : Finsupp.mapDomain (ι.app (op ⦋m⦌)) fA = f := by
    ext σ
    by_cases hσ : σ ∈ S
    · let τ : A _⦋m⦌ := ⟨σ, ⟨σ, hσ, 𝟙 ⦋m⦌, by simp⟩⟩
      change Finsupp.mapDomain (ι.app (op ⦋m⦌)) fA (ι.app (op ⦋m⦌) τ) = f σ
      rw [Finsupp.mapDomain_apply_of_injective (hι_inj m)]
      exact Finsupp.comapDomain_apply _ _ _ τ
    · have hf0 : f σ = 0 := Finsupp.notMem_support_iff.mp hσ
      rw [hf0]
      by_cases hmem : σ ∈ Set.range (ι.app (op ⦋m⦌))
      · obtain ⟨τ, rfl⟩ := hmem
        rw [Finsupp.mapDomain_apply_of_injective (hι_inj m)]
        exact (Finsupp.comapDomain_apply _ _ _ τ).trans hf0
      · exact Finsupp.mapDomain_of_notMem_range fA σ hmem
  let xA : (A.chainComplex zmod2Obj).X m := (chainEquivFinsupp A m).symm fA
  have hxA : (SSet.chainComplexMap ι zmod2Obj).f m xA = x := by
    apply (chainEquivFinsupp K m).injective
    rw [chainEquivFinsupp_naturality, LinearEquiv.apply_symm_apply, hfA_map]
  have hd_zero : ∀ j : ℕ, (A.chainComplex zmod2Obj).d m j xA = 0 := by
    intro j
    apply hmap_inj j
    have hcomm := ConcreteCategory.congr_hom ((SSet.chainComplexMap ι zmod2Obj).comm m j) xA
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    rw [map_zero, ← hcomm, hxA]
    have hc0 := ConcreteCategory.congr_hom ((K.chainComplex zmod2Obj).iCycles_d m j) c
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hc0
    exact hc0
  let φ : zmod2Obj ⟶ (A.chainComplex zmod2Obj).X m :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ xA)
  have hφd : φ ≫ (A.chainComplex zmod2Obj).d m ((ComplexShape.down ℕ).next m) = 0 := by
    ext
    simp [φ, hd_zero]
  let cA : (A.chainComplex zmod2Obj).cycles m :=
    (A.chainComplex zmod2Obj).liftCycles φ ((ComplexShape.down ℕ).next m) rfl hφd (1 : ZMod 2)
  have hcA_i : (A.chainComplex zmod2Obj).iCycles m cA = xA := by
    have hi := ConcreteCategory.congr_hom
      ((A.chainComplex zmod2Obj).liftCycles_i φ ((ComplexShape.down ℕ).next m) rfl hφd)
      (1 : ZMod 2)
    simpa only [cA, φ, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul] using hi
  have hcyc_eq : HomologicalComplex.cyclesMap (SSet.chainComplexMap ι zmod2Obj) m cA = c := by
    have hinjK : Function.Injective ((K.chainComplex zmod2Obj).iCycles m) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hinjK
    have hnat := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (SSet.chainComplexMap ι zmod2Obj) m) cA
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [hnat, hcA_i, hxA]
  refine ⟨A, ι, (A.chainComplex zmod2Obj).homologyπ m cA, finite_finSubSSet K m S, ?_⟩
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap ι zmod2Obj) m) cA
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
  exact hπ.trans (congrArg ((K.chainComplex zmod2Obj).homologyπ m) hcyc_eq)

/-- Simplicial Kronecker pairing `H^n(K; ℤ/2) →ₗ[ZMod 2] (H_n(K; ℤ/2) →ₗ[ZMod 2] ZMod 2)`. -/
private def ssetKronecker (K : SSet.{0}) (n : ℕ) :
    ssetModTwoCohomology K n →ₗ[ZMod 2]
      ((K.chainComplex zmod2Obj).homology n →ₗ[ZMod 2] ZMod 2) :=
  ModuleCat.homLinearEquiv.toLinearMap.comp
    (TauCeti.ChainComplex.kronecker (ZMod 2) (K.chainComplex zmod2Obj) zmod2Obj n)

/-- Universal-coefficient linear equivalence for any simplicial set `K`. -/
private def ssetKroneckerEquiv (K : SSet.{0}) (n : ℕ) :
    ssetModTwoCohomology K n ≃ₗ[ZMod 2]
      ((K.chainComplex zmod2Obj).homology n →ₗ[ZMod 2] ZMod 2) := by
  let _ := TopCat.injective_moduleCat_zmod2
  exact (TauCeti.ChainComplex.kroneckerEquiv (ZMod 2) (K.chainComplex zmod2Obj) zmod2Obj n).trans
    ModuleCat.homLinearEquiv

private lemma ssetKroneckerEquiv_apply (K : SSet.{0}) (n : ℕ) (α : ssetModTwoCohomology K n) :
    ssetKroneckerEquiv K n α = ssetKronecker K n α := by
  let _ := TopCat.injective_moduleCat_zmod2
  simp [ssetKroneckerEquiv, ssetKronecker]

private lemma ssetKronecker_naturality {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ)
    (α : ssetModTwoCohomology L n) (z : (K.chainComplex zmod2Obj).homology n) :
    ssetKronecker K n (ssetModTwoCohomologyMap f n α) z =
      ssetKronecker L n α
        (HomologicalComplex.homologyMap (SSet.chainComplexMap f zmod2Obj) n z) := by
  have hnat := TauCeti.ChainComplex.kronecker_naturality
    (k := ZMod 2) (Y := zmod2Obj) (SSet.chainComplexMap f zmod2Obj) n α
  exact ConcreteCategory.congr_hom hnat z

private lemma modTwoKronecker_eq_ssetKronecker (X : TopCat.{0}) (n : ℕ)
    (α : X.modTwoCohomology n) (z : X.modTwoHomology n) :
    X.modTwoKronecker n α z = ssetKronecker (TopCat.toSSet.obj X) n α z := by
  let _ := TopCat.injective_moduleCat_zmod2
  rw [← TopCat.modTwoKroneckerEquiv_apply]
  change (X.singularKroneckerEquiv (ZMod 2) n α).hom z =
    (TauCeti.ChainComplex.kronecker (ZMod 2) ((TopCat.toSSet.obj X).chainComplex zmod2Obj)
      zmod2Obj n α).hom z
  rw [TopCat.singularKroneckerEquiv_apply, TopCat.singularKronecker_def]
  rfl

/-- For every `X : TopCat.{0}`, `r m : ℕ`, and `z ∈ H_{m+r}(X; ℤ/2)`, there exists a unique
`w ∈ H_m(X; ℤ/2)` satisfying `⟨Sq^r_m α, z⟩ = ⟨α, w⟩` for all `α ∈ H^m(X; ℤ/2)`. -/
private lemma exists_unique_kroneckerDual (X : TopCat.{0}) (r m : ℕ)
    (z : X.modTwoHomology (m + r)) :
    ∃! w : X.modTwoHomology m, ∀ α : X.modTwoCohomology m,
      X.modTwoKronecker (m + r) ((singularSteenrodSquares X).sq r m α) z =
        X.modTwoKronecker m α w := by
  obtain ⟨A, ι, zA, hfinA, hzA⟩ :=
    exists_lift_homology_finSubSSet (TopCat.toSSet.obj X) (m + r) z
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module.Finite (ZMod 2) ((A.chainComplex zmod2Obj).homology m) :=
    moduleFinite_homology_of_finite A m (hfinA m)
  let _ : Module.Free (ZMod 2) ((A.chainComplex zmod2Obj).homology m) :=
    Module.Free.of_divisionRing (ZMod 2) _
  let _ : Module.IsReflexive (ZMod 2) ((A.chainComplex zmod2Obj).homology m) :=
    Module.IsReflexive.of_finite_of_free (ZMod 2) _
  let Ψ : Module.Dual (ZMod 2) ((A.chainComplex zmod2Obj).homology m) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun φ ↦
        ssetKronecker A (m + r) (sqSSet A r m ((ssetKroneckerEquiv A m).symm φ)) zA
      map_add' := fun φ₁ φ₂ ↦ by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c φ ↦ by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let wA : (A.chainComplex zmod2Obj).homology m :=
    (Module.evalEquiv (ZMod 2) ((A.chainComplex zmod2Obj).homology m)).symm Ψ
  have hwA : ∀ β : ssetModTwoCohomology A m,
      ssetKronecker A m β wA = ssetKronecker A (m + r) (sqSSet A r m β) zA := by
    intro β
    have hsym : (ssetKroneckerEquiv A m).symm (ssetKronecker A m β) = β := by
      rw [← ssetKroneckerEquiv_apply]
      exact (ssetKroneckerEquiv A m).symm_apply_apply β
    simp [wA, Ψ, hsym]
  let w : X.modTwoHomology m :=
    HomologicalComplex.homologyMap (SSet.chainComplexMap ι zmod2Obj) m wA
  refine ⟨w, ?_, ?_⟩
  · intro α
    rw [modTwoKronecker_eq_ssetKronecker, modTwoKronecker_eq_ssetKronecker,
      singularSteenrodSquares_sq_apply]
    have h1 : ssetKronecker (TopCat.toSSet.obj X) m α w =
        ssetKronecker A m (ssetModTwoCohomologyMap ι m α) wA :=
      (ssetKronecker_naturality ι m α wA).symm
    have h2 : ssetKronecker (TopCat.toSSet.obj X) (m + r)
          (sqSSet (TopCat.toSSet.obj X) r m α) z =
        ssetKronecker A (m + r)
          (ssetModTwoCohomologyMap ι (m + r) (sqSSet (TopCat.toSSet.obj X) r m α)) zA := by
      rw [← hzA, ssetKronecker_naturality]
    rw [h1, h2, sqSSet_naturality, hwA]
  · intro w' hw'
    refine TopCat.eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
    rw [← hw' α, modTwoKronecker_eq_ssetKronecker, modTwoKronecker_eq_ssetKronecker,
      singularSteenrodSquares_sq_apply]
    have h1 : ssetKronecker (TopCat.toSSet.obj X) m α w =
        ssetKronecker A m (ssetModTwoCohomologyMap ι m α) wA :=
      (ssetKronecker_naturality ι m α wA).symm
    have h2 : ssetKronecker (TopCat.toSSet.obj X) (m + r)
          (sqSSet (TopCat.toSSet.obj X) r m α) z =
        ssetKronecker A (m + r)
          (ssetModTwoCohomologyMap ι (m + r) (sqSSet (TopCat.toSSet.obj X) r m α)) zA := by
      rw [← hzA, ssetKronecker_naturality]
    rw [h1, h2, sqSSet_naturality, hwA]

/-! ### Part 3: Homological Downward Steenrod Operations on `TopCat.{0}` -/

/-- Degree-wise Kronecker-dual downward Steenrod map
`H_{m+r}(X; ℤ/2) →ₗ[ZMod 2] H_m(X; ℤ/2)`. -/
private def dualSteenrodHom (X : TopCat.{0}) (r m : ℕ) :
    X.modTwoHomology (m + r) →ₗ[ZMod 2] X.modTwoHomology m where
  toFun z := (exists_unique_kroneckerDual X r m z).choose
  map_add' z₁ z₂ := by
    refine TopCat.eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
    rw [map_add, ← (exists_unique_kroneckerDual X r m (z₁ + z₂)).choose_spec.1 α,
      ← (exists_unique_kroneckerDual X r m z₁).choose_spec.1 α,
      ← (exists_unique_kroneckerDual X r m z₂).choose_spec.1 α, map_add]
  map_smul' c z := by
    refine TopCat.eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
    rw [RingHom.id_apply, map_smul,
      ← (exists_unique_kroneckerDual X r m (c • z)).choose_spec.1 α,
      ← (exists_unique_kroneckerDual X r m z).choose_spec.1 α, map_smul]

private lemma modTwoKronecker_dualSteenrodHom (X : TopCat.{0}) (r m : ℕ)
    (α : X.modTwoCohomology m) (z : X.modTwoHomology (m + r)) :
    X.modTwoKronecker m α (dualSteenrodHom X r m z) =
      X.modTwoKronecker (m + r) ((singularSteenrodSquares X).sq r m α) z :=
  ((exists_unique_kroneckerDual X r m z).choose_spec.1 α).symm

private lemma cast_modTwoHomology_add (X : TopCat.{0}) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (z₁ z₂ : X.modTwoHomology m₁) :
    (h ▸ (z₁ + z₂) : X.modTwoHomology m₂) = (h ▸ z₁) + (h ▸ z₂) := by
  cases h; rfl

private lemma cast_modTwoHomology_smul (X : TopCat.{0}) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c : ZMod 2) (z : X.modTwoHomology m₁) :
    (h ▸ (c • z) : X.modTwoHomology m₂) = c • (h ▸ z) := by
  cases h; rfl

private lemma cast_singularHomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (z : X.modTwoHomology m₁) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m₂).obj
        zmod2Obj).map f) (h ▸ z) =
      h ▸ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m₁).obj
        zmod2Obj).map f) z) := by
  cases h; rfl

/-- Degree-`n` component map for `singularDualSteenrodOps X`: zero for `n < r` and
`DirectSum.of _ (n - r) (dualSteenrodHom X r (n - r) _)` for `r ≤ n`. -/
private def dualSteenrodDegHom (X : TopCat.{0}) (r n : ℕ) :
    X.modTwoHomology n →ₗ[ZMod 2] X.ModTwoHomology :=
  if h : r ≤ n then
    { toFun := fun z ↦
        DirectSum.lof (ZMod 2) ℕ X.modTwoHomology (n - r)
          (dualSteenrodHom X r (n - r) ((by omega : n = (n - r) + r) ▸ z))
      map_add' := fun z₁ z₂ ↦ by
        rw [cast_modTwoHomology_add, map_add, map_add]
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, cast_modTwoHomology_smul, map_smul, map_smul] }
  else 0

/-- Canonical Kronecker-dual `AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology`
structure on the graded mod-$2$ singular homology of every `X : TopCat.{0}`. -/
@[instance_reducible]
def singularDualSteenrodOps (X : TopCat.{0}) :
    _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology where
  steenrodP r := DirectSum.toModule (ZMod 2) ℕ X.ModTwoHomology (dualSteenrodDegHom X r)

private lemma singularDualSteenrodOps_of (X : TopCat.{0}) (r n : ℕ) (z : X.modTwoHomology n) :
    (singularDualSteenrodOps X).steenrodP r (DirectSum.of X.modTwoHomology n z) =
      dualSteenrodDegHom X r n z :=
  DirectSum.toModule_lof (ZMod 2) n z

/-- `singularDualSteenrodOps X` and `singularSteenrodSquares X` satisfy Kronecker Steenrod
duality (`TopCat.IsKroneckerDualSteenrod X`). -/
theorem isKroneckerDualSteenrod_singular (X : TopCat.{0}) :
    @TopCat.IsKroneckerDualSteenrod X (singularSteenrodSquares X) (singularDualSteenrodOps X) := by
  let _ : _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology :=
    singularSteenrodSquares X
  let _ : _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology :=
    singularDualSteenrodOps X
  rw [TopCat.isKroneckerDualSteenrod_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro r n hlt z
    rw [singularDualSteenrodOps_of, dualSteenrodDegHom, dite_eq_right (by omega)]
    rfl
  · intro r n hle z
    rw [singularDualSteenrodOps_of, dualSteenrodDegHom, dite_eq_left hle]
    exact TopCat.of_mem_modTwoHomologyPiece X (n - r) _
  · intro r m α z
    rw [singularDualSteenrodOps_of, dualSteenrodDegHom, dite_eq_left (by omega : r ≤ m + r)]
    change X.modTwoKronecker (m + r) ((singularSteenrodSquares X).sq r m α) z =
      X.modTwoKronecker m α
        ((DirectSum.of X.modTwoHomology (m + r - r)
          (dualSteenrodHom X r (m + r - r) ((by omega : m + r = (m + r - r) + r) ▸ z))) m)
    have hsub : m + r - r = m := Nat.add_sub_cancel m r
    have hcomp :
        (DirectSum.of X.modTwoHomology (m + r - r)
          (dualSteenrodHom X r (m + r - r) ((by omega : m + r = (m + r - r) + r) ▸ z))) m =
        dualSteenrodHom X r m z := by
      generalize_proofs heq
      revert heq
      rw [hsub]
      intro heq
      simp
    rw [hcomp, modTwoKronecker_dualSteenrodHom]

/-- Covariant pushforward naturality of `singularDualSteenrodOps` along continuous maps
`f : X ⟶ Y`. -/
theorem singularDualSteenrodOps_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℕ)
    (z : X.ModTwoHomology) :
    TopCat.modTwoHomologyMap f ((singularDualSteenrodOps X).steenrodP r z) =
      (singularDualSteenrodOps Y).steenrodP r (TopCat.modTwoHomologyMap f z) := by
  have hlin : (TopCat.modTwoHomologyMap f).comp ((singularDualSteenrodOps X).steenrodP r) =
      ((singularDualSteenrodOps Y).steenrodP r).comp (TopCat.modTwoHomologyMap f) := by
    refine DirectSum.linearMap_ext (ZMod 2) fun n ↦ LinearMap.ext fun z₀ ↦ ?_
    change TopCat.modTwoHomologyMap f
        ((singularDualSteenrodOps X).steenrodP r (DirectSum.of X.modTwoHomology n z₀)) =
      (singularDualSteenrodOps Y).steenrodP r
        (TopCat.modTwoHomologyMap f (DirectSum.of X.modTwoHomology n z₀))
    rw [TopCat.modTwoHomologyMap_of, singularDualSteenrodOps_of, singularDualSteenrodOps_of]
    by_cases hle : r ≤ n
    · rw [dualSteenrodDegHom, dite_eq_left hle, dualSteenrodDegHom, dite_eq_left hle]
      dsimp only
      change TopCat.modTwoHomologyMap f (DirectSum.of X.modTwoHomology (n - r) _) =
        DirectSum.of Y.modTwoHomology (n - r) _
      rw [TopCat.modTwoHomologyMap_of]
      congr 1
      refine TopCat.eq_of_forall_modTwoKronecker_eq fun α ↦ ?_
      rw [← TopCat.modTwoKronecker_naturality f (n - r),
        modTwoKronecker_dualSteenrodHom, modTwoKronecker_dualSteenrodHom]
      have hsq := singularSteenrodSquares_naturality f r (n - r) α
      have hnat := TopCat.modTwoKronecker_naturality f ((n - r) + r)
        ((singularSteenrodSquares Y).sq r (n - r) α) ((by omega : n = (n - r) + r) ▸ z₀)
      rw [← hsq, hnat, cast_singularHomologyMap f (by omega : n = (n - r) + r) z₀]
    · rw [dualSteenrodDegHom, dite_eq_right hle, dualSteenrodDegHom, dite_eq_right hle]
      simp
  exact LinearMap.congr_fun hlin z

end PaperLib.AlgebraicTopology.SteenrodAlgebra
