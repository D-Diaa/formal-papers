module

public import PaperLib.AlgebraicTopology.LoopSpace.ModTwoReduction
public import PaperLib.AlgebraicTopology.LoopSpace.PathSpaceTriv
public import PaperLib.AlgebraicTopology.LoopSpace.SphereFrame
public import PaperLib.AlgebraicTopology.SpectralSequence.LoopSphereRing
public import PaperLib.AlgebraicTopology.SpectralSequence.WangSequence

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic
import PaperLib.AlgebraicTopology.Cohomology.Slant
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Integral and Mod-2 Cohomology Ring of the Based Loop Space $\Omega S^2$

This module computes the divided-power cup-product relations in the integral and mod-$2$ singular
cohomology rings of the based loop space $\Omega_N S^2 = \mathrm{Path}(\mathrm{northPt},
\mathrm{northPt})$ of `TopCat.sphere.{0} 2`:

1. **Mayer–Vietoris transgression derivation**: for any commutative ring $K$, covering the
   contractible path space $P_N S^2$ by $W_+$ and $W_-$ (`PathSpaceTriv`) yields a graded
   transgression derivation $\tau$ of step $1$ on $H^*(\Omega_N S^2; K)$ that is bijective in
   every positive degree.
2. **Integral divided-power law**: specializing to $K = \mathbb{Z}$ and applying
   `DividedPowerAlgebra.oddTransgression_even_mul_even_eq_choose_nsmul` produces basis elements
   $e_r \in H^r(\Omega_N S^2; \mathbb{Z})$ satisfying
   $e_{2k} \smile e_{2l} = \binom{k+l}{k} e_{2(k+l)}$.
3. **Mod-2 dyadic cup products**: reducing modulo $2$ via `singularCohomologyModTwoRingHom` and
   applying Lucas parity $\binom{2^n - 1}{m} \equiv 1 \pmod 2$ shows that the $k$-fold dyadic cup
   product $\prod_{i=0}^{k-1} \bar e_{2\cdot 2^i} = \bar e_{2(2^k - 1)}$ is nonzero in
   $H^*(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$ for every $k \in \mathbb{N}$.

## Main declarations

- `TauCeti.FreeLoopSphere.basedLoopModTwoClass`: canonical mod-$2$ cohomology generators
  $\bar e_r \in H^r(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$.
- `TauCeti.FreeLoopSphere.basedLoopModTwoClass_ne_zero`: nonvanishing $\bar e_r \neq 0$.
- `TauCeti.FreeLoopSphere.basedLoopModTwoClass_even_cup`: divided-power cup law modulo $2$,
  $\bar e_{2a} \smile \bar e_{2b} = \binom{a+b}{a} \bar e_{2(a+b)}$.
- `TauCeti.FreeLoopSphere.basedLoop_modTwo_powTwo_prod_ne_zero`: nonvanishing of the $k$-fold
  dyadic cup product in $H^*(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology TopologicalSpace
open PaperLib.AlgebraicTopology.LoopSpace
open scoped BigOperators

namespace TauCeti

namespace FreeLoopSphere

/-- Local `ℤ`-linear structure on `ModuleCat.{0} ℤ` for transgression calculations. -/
local instance (priority := high) instLinearIntModuleCatPaperLib :
    Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

/-- The based loop space $\Omega_N S^2$ of `TopCat.sphere.{0} 2` at `northPt`. -/
abbrev ΩS2Type : Type := Path northPt northPt

/-- The based loop space $\Omega_N S^2$ as an object of `TopCat.{0}`. -/
abbrev ΩS2 : _root_.TopCat.{0} := _root_.TopCat.of ΩS2Type

private abbrev PathSpaceS2 : Type := spherePathSpace northPt

private def baseSphereOnePt : _root_.TopCat.sphere.{0} 1 := sphereOneHomeomorphCircle.symm ⟨1⟩

private def WPlus : Set PathSpaceS2 := sphereWPlus northPt

private def WMinus : Set PathSpaceS2 := sphereWMinus northPt

private lemma isOpen_WPlus : IsOpen WPlus := isOpen_sphereWPlus northPt

private lemma isOpen_WMinus : IsOpen WMinus := isOpen_sphereWMinus northPt

private lemma WPlus_union_WMinus : WPlus ∪ WMinus = Set.univ :=
  sphereWPlus_union_sphereWMinus northPt

private def equatorHE :
    ContinuousMap.HomotopyEquiv ↥(sphereUPlus northPt ∩ sphereUMinus northPt)
      (_root_.TopCat.sphere.{0} 1) :=
  (Homeomorph.setCongr (Set.ext fun x ↦ by
    change x ≠ sphereAntipode northPt ∧ x ≠ northPt ↔ x ≠ southPt ∧ x ≠ northPt
    have hns : sphereAntipode northPt = southPt :=
      ULift.ext (Subtype.ext ((sphereAntipode_down_val northPt).trans southPt_down_val.symm))
    simp only [hns])
    : ↥(sphereUPlus northPt ∩ sphereUMinus northPt) ≃ₜ ↥(UPlus ∩ UMinus)).toHomotopyEquiv.trans
    equatorHomotopyEquivSphereOne

private def pathEquivPlus : ContinuousMap.HomotopyEquiv ↥WPlus ΩS2Type :=
  spherePathEquivPlus northPt

private def pathEquivMinus : ContinuousMap.HomotopyEquiv ↥WMinus ΩS2Type :=
  spherePathEquivMinus northPt (equatorHE.invFun baseSphereOnePt)

private def pathEquivInter :
    ContinuousMap.HomotopyEquiv (_root_.TopCat.sphere.{0} 1 × ΩS2Type) ↥(WPlus ∩ WMinus) :=
  spherePathEquivInter northPt equatorHE

private def inclWPlus : C(↥(WPlus ∩ WMinus), ↥WPlus) :=
  ContinuousMap.inclusion Set.inter_subset_left

private def inclWMinus : C(↥(WPlus ∩ WMinus), ↥WMinus) :=
  ContinuousMap.inclusion Set.inter_subset_right

private lemma inclWPlus_eq : inclWPlus = ContinuousMap.inclusion Set.inter_subset_left := rfl

private lemma inclWMinus_eq : inclWMinus = ContinuousMap.inclusion Set.inter_subset_right := rfl

private def pathClutchMap : C(_root_.TopCat.sphere.{0} 1 × ΩS2Type, ΩS2Type) :=
  spherePathClutchMap northPt equatorHE baseSphereOnePt

private lemma pathClutchMap_eq :
    pathClutchMap = pathEquivMinus.toFun.comp (inclWMinus.comp pathEquivInter.toFun) :=
  spherePathClutchMap_eq northPt equatorHE baseSphereOnePt

private lemma pathEquivPlus_comp_inter_homotopic_snd :
    (pathEquivPlus.toFun.comp (inclWPlus.comp pathEquivInter.toFun)).Homotopic
      ContinuousMap.snd :=
  spherePathEquivPlus_comp_inter_homotopic_snd northPt equatorHE

private lemma pathClutchMap_basepoint_homotopic_id :
    (pathClutchMap.comp (ContinuousMap.prodMk (ContinuousMap.const ΩS2Type baseSphereOnePt)
      (ContinuousMap.id ΩS2Type))).Homotopic (ContinuousMap.id ΩS2Type) :=
  spherePathClutchMap_basepoint_homotopic_id northPt equatorHE baseSphereOnePt

/-! ### 1. Transgression Derivation on $H^*(\Omega_N S^2; K)$ -/

section Transgression

variable (K : Type) [CommRing K]

private abbrev Coh (X : _root_.TopCat.{0}) (n : ℕ) : Type :=
  X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n

private def clutchHom : _root_.TopCat.sphere.{0} 1 ⊗ ΩS2 ⟶ ΩS2 :=
  _root_.TopCat.ofHom pathClutchMap

private def τDeg (n : ℕ) : Coh K ΩS2 (n + 1) →ₗ[K] Coh K ΩS2 n :=
  (_root_.TopCat.singularSlant K (ModuleCat.of K K) (_root_.TopCat.sphere.{0} 1) ΩS2
      (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 n (n + 1) (add_comm 1 n)
      (singularHomologyTopCatSphereGenerator K 0)).comp
    (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) clutchHom (n + 1)).hom

private lemma clutchHom_pullback_succ (n : ℕ) (a : Coh K ΩS2 (n + 1)) :
    _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        clutchHom (n + 1) a =
      _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
          (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) (n + 1) a +
        (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
          (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 n (n + 1) (add_comm 1 n)
          (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
            (M := ModuleCat.of K K)
            (CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2) 1
            (singularCohomologyTopCatSphereGenerator K 0))
          (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
            (M := ModuleCat.of K K)
            (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) n (τDeg K n a)) := by
  have hdec := _root_.TopCat.singularCohomologyMap_snd_add_singularCup_sphere (k := K)
    (ModuleCat.of K K) ΩS2 (d := 0) baseSphereOnePt (n := n)
    (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      clutchHom (n + 1) a)
  have hpt :
      _root_.TopCat.singularSlant K (ModuleCat.of K K) (_root_.TopCat.sphere.{0} 1) ΩS2
        (λ_ (𝟙_ (ModuleCat.{0} K))).hom 0 (n + 1) (n + 1) (zero_add _)
        (singularHomology₀Section (𝟙_ (ModuleCat.{0} K)) baseSphereOnePt (1 : K))
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K) clutchHom (n + 1) a) = a := by
    rw [PaperLib.AlgebraicTopology.Cohomology.singularSlant_singularHomology₀Section_eq_pullback,
      ← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp]
    obtain ⟨H⟩ := pathClutchMap_basepoint_homotopic_id
    have heq : CartesianMonoidalCategory.lift
        (_root_.TopCat.ofHom (ContinuousMap.const ΩS2 baseSphereOnePt)) (𝟙 ΩS2) ≫ clutchHom =
        _root_.TopCat.ofHom (pathClutchMap.comp (ContinuousMap.prodMk
          (ContinuousMap.const ΩS2Type baseSphereOnePt) (ContinuousMap.id ΩS2Type))) := rfl
    rw [heq, _root_.TopCat.Homotopy.congr_singularCohomologyMap
      (f := _root_.TopCat.ofHom _) (g := 𝟙 ΩS2) H (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1),
      _root_.TopCat.singularCohomologyMap_id]
    rfl
  rw [hpt] at hdec
  exact hdec.symm

private lemma h0_eq_smul_one (a : Coh K ΩS2 0) :
    ∃ r : K, a = r • ΩS2.singularCohomologyOne K := by
  let e := TauCeti.TopCat.loopSphereSingularCohomologyEquivOfDvd (n := 1) le_rfl northPt K
    (one_dvd 0)
  let pt : _root_.TopCat.{0} := _root_.TopCat.of PUnit.{1}
  let ι : pt ⟶ ΩS2 := _root_.TopCat.ofHom (ContinuousMap.const pt (Path.refl northPt))
  let z₀ := singularHomology₀Section (ModuleCat.of K K) (X := ΩS2) (Path.refl northPt) (1 : K)
  let φ : Coh K ΩS2 0 →ₗ[K] K :=
    (LinearMap.applyₗ' K z₀).comp
      (ModuleCat.homLinearEquiv.toLinearMap.comp
        (ΩS2.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K 0))
  have hφ1 : φ (ΩS2.singularCohomologyOne K) = 1 := by
    change ΩS2.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K 0
      (ΩS2.singularCohomologyOne K) z₀ = 1
    have hnat :
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} K) 0).obj
          (ModuleCat.of K K)).map ι
          (singularHomology₀Section (ModuleCat.of K K) PUnit.unit (1 : K)) = z₀ :=
      ConcreteCategory.congr_hom
        (singularHomology₀Section_naturality (ModuleCat.of K K) ι PUnit.unit) (1 : K)
    rw [← hnat]
    have hknat := ConcreteCategory.congr_hom
      (_root_.TopCat.singularKronecker_naturality (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) ι 0 (ΩS2.singularCohomologyOne K))
      (singularHomology₀Section (ModuleCat.of K K) PUnit.unit (1 : K))
    dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hknat
    rw [← hknat, _root_.TopCat.singularCohomologyMap_singularCohomologyOne,
      _root_.TopCat.singularCohomologyOne_def, singularHomology₀Section_def, SSet.ιHomology₀_def]
    have hcomp := Category.assoc
      (((_root_.TopCat.toSSet.obj pt).chainComplex (ModuleCat.of K K)).liftCycles
        ((_root_.TopCat.toSSet.obj pt).ιChainComplex
          (_root_.TopCat.toSSetObj₀Equiv.symm PUnit.unit)) 0 (by simp) (by simp))
      (((_root_.TopCat.toSSet.obj pt).chainComplex (ModuleCat.of K K)).homologyπ 0)
      (pt.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K 0
        ((pt.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
          (pt.constSingularCocycle K (𝟙 (𝟙_ (ModuleCat.{0} K))))))
    have hcomp2 :
        (((_root_.TopCat.toSSet.obj pt).chainComplex (ModuleCat.of K K)).liftCycles
          ((_root_.TopCat.toSSet.obj pt).ιChainComplex
            (_root_.TopCat.toSSetObj₀Equiv.symm PUnit.unit)) 0 (by simp) (by simp) ≫
          (((_root_.TopCat.toSSet.obj pt).chainComplex (ModuleCat.of K K)).homologyπ 0 ≫
            pt.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K 0
              ((pt.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
                (pt.constSingularCocycle K (𝟙 (𝟙_ (ModuleCat.{0} K))))))) (1 : K) = 1 := by
      rw [_root_.TopCat.singularKronecker_homologyπ,
        _root_.TopCat.iCycles_constSingularCocycle, ← Category.assoc,
        HomologicalComplex.liftCycles_i, SSet.ιChainComplex_constCochain]
      rfl
    have hcomp3 :
        (((_root_.TopCat.toSSet.obj pt).chainComplex (ModuleCat.of K K)).liftCycles
          ((_root_.TopCat.toSSet.obj pt).ιChainComplex
            (_root_.TopCat.toSSetObj₀Equiv.symm PUnit.unit)) 0 (by simp) (by simp) ≫
          ((_root_.TopCat.toSSet.obj pt).chainComplex (ModuleCat.of K K)).homologyπ 0) ≫
          pt.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K 0
            ((pt.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
              (pt.constSingularCocycle K (𝟙 (𝟙_ (ModuleCat.{0} K))))) =
          𝟙 (ModuleCat.of K K) :=
      hcomp.trans (by
        rw [_root_.TopCat.singularKronecker_homologyπ,
          _root_.TopCat.iCycles_constSingularCocycle, ← Category.assoc,
          HomologicalComplex.liftCycles_i, SSet.ιChainComplex_constCochain]; rfl)
    erw [← ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom hcomp3 (1 : K)
  let u : K := e (ΩS2.singularCohomologyOne K)
  let v : K := φ (e.symm 1)
  have huv : u * v = 1 := by
    have h1 : ΩS2.singularCohomologyOne K = u • e.symm 1 := by
      apply e.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have h2 := congrArg φ h1
    rw [hφ1, map_smul, smul_eq_mul] at h2
    exact h2.symm
  refine ⟨e a * v, e.injective ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, mul_comm v u, huv, mul_one]

private lemma clutchHom_pullback_zero (a : Coh K ΩS2 0) :
    _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        clutchHom 0 a =
      _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) 0 a := by
  obtain ⟨r, rfl⟩ := h0_eq_smul_one K a
  rw [map_smul, map_smul, _root_.TopCat.singularCohomologyMap_singularCohomologyOne,
    _root_.TopCat.singularCohomologyMap_singularCohomologyOne]

private def τRing : ΩS2.SingularCohomologyRing K →ₗ[K] ΩS2.SingularCohomologyRing K :=
  DirectSum.toModule K ℕ _ fun n ↦
    match n with
    | 0 => 0
    | m + 1 => (DirectSum.lof K ℕ _ m).comp (τDeg K m)

private lemma τRing_of_zero (a : Coh K ΩS2 0) :
    τRing K (DirectSum.of (Coh K ΩS2) 0 a) = 0 := by
  change DirectSum.toModule K ℕ _ _ (DirectSum.lof K ℕ _ 0 a) = 0
  rw [DirectSum.toModule_lof]
  rfl

private lemma τRing_of_succ (m : ℕ) (a : Coh K ΩS2 (m + 1)) :
    τRing K (DirectSum.of (Coh K ΩS2) (m + 1) a) = DirectSum.of (Coh K ΩS2) m (τDeg K m a) := by
  change DirectSum.toModule K ℕ _ _ (DirectSum.lof K ℕ _ (m + 1) a) = _
  rw [DirectSum.toModule_lof]
  rfl

private def θProd : (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2).SingularCohomologyRing K :=
  DirectSum.of (Coh K (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2)) 1
    (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      (CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2) 1
      (singularCohomologyTopCatSphereGenerator K 0))

private lemma θProd_mul_θProd : θProd K * θProd K = 0 := by
  rw [θProd, _root_.TopCat.singularCohomologyRing_of_mul_of]
  have h0 :
      (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
        (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 1 2 rfl
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K)
          (CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2) 1
          (singularCohomologyTopCatSphereGenerator K 0))
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K)
          (CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2) 1
          (singularCohomologyTopCatSphereGenerator K 0)) = 0 := by
    let p1 := CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2
    have hnat := _root_.TopCat.singularCup_naturality (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) p1 (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom
      1 1 2 rfl (singularCohomologyTopCatSphereGenerator K 0)
      (singularCohomologyTopCatSphereGenerator K 0)
    have hz := isZero_singularCohomology_topCatSphere_of_ne (k := K)
      (M := ModuleCat.of K K) 1 1 (by omega)
    have hzero :
        (_root_.TopCat.sphere.{0} 1).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
          (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 1 2 rfl
          (singularCohomologyTopCatSphereGenerator K 0)
          (singularCohomologyTopCatSphereGenerator K 0) = 0 :=
      @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) _ _
    exact hnat.trans (by rw [hzero, map_zero])
  rw [h0, map_zero]

private lemma directSum_of_singularCup_eq (X : _root_.TopCat.{0}) {p q d₁ d₂ : ℕ}
    (h₁ : p + q = d₁) (h₂ : p + q = d₂) (a : Coh K X p) (b : Coh K X q) :
    DirectSum.of (Coh K X) d₁
        (X.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom
          p q d₁ h₁ a b) =
      DirectSum.of (Coh K X) d₂
        (X.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom
          p q d₂ h₂ a b) := by
  subst h₁; subst h₂; rfl

private lemma clutchRingMap_eq (x : ΩS2.SingularCohomologyRing K) :
    _root_.TopCat.singularCohomologyRingMap K clutchHom x =
      _root_.TopCat.singularCohomologyRingMap K
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) x +
      θProd K * _root_.TopCat.singularCohomologyRingMap K
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) (τRing K x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add u v ihu ihv => simp only [map_add, mul_add, ihu, ihv]; abel
  | of n a =>
    cases n with
    | zero =>
      rw [τRing_of_zero, map_zero, mul_zero, add_zero,
        _root_.TopCat.singularCohomologyRingMap_of, _root_.TopCat.singularCohomologyRingMap_of,
        clutchHom_pullback_zero]
    | succ m =>
      rw [τRing_of_succ, _root_.TopCat.singularCohomologyRingMap_of,
        _root_.TopCat.singularCohomologyRingMap_of, _root_.TopCat.singularCohomologyRingMap_of,
        θProd, _root_.TopCat.singularCohomologyRing_of_mul_of,
        directSum_of_singularCup_eq K (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2) rfl (add_comm 1 m),
        ← map_add, clutchHom_pullback_succ]

private lemma θProd_mul_snd_apply (z : ΩS2.SingularCohomologyRing K) (n : ℕ) :
    (θProd K * _root_.TopCat.singularCohomologyRingMap K
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) z) (n + 1) =
      (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
        (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 n (n + 1) (add_comm 1 n)
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K)
          (CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2) 1
          (singularCohomologyTopCatSphereGenerator K 0))
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K)
          (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) n (z n)) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add u v ihu ihv => simp only [map_add, mul_add, DirectSum.add_apply, ihu, ihv]
  | of m a =>
    rw [_root_.TopCat.singularCohomologyRingMap_of, θProd,
      _root_.TopCat.singularCohomologyRing_of_mul_of,
      directSum_of_singularCup_eq K (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2) rfl (add_comm 1 m)]
    by_cases hmn : m = n
    · subst hmn
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · have hne : n + 1 ≠ m + 1 := by omega
      rw [DirectSum.of_eq_of_ne (m + 1) (n + 1) _ hne]
      have h0 : (DirectSum.of (Coh K ΩS2) m a) n = 0 := by
        rw [DirectSum.of_eq_of_ne (β := Coh K ΩS2) m n a (Ne.symm hmn)]
      rw [h0, map_zero, map_zero]

private lemma θProd_mul_snd_injective (x y : ΩS2.SingularCohomologyRing K)
    (h : θProd K * _root_.TopCat.singularCohomologyRingMap K
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) x =
      θProd K * _root_.TopCat.singularCohomologyRingMap K
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) y) : x = y := by
  suffices h0 : ∀ z : ΩS2.SingularCohomologyRing K,
      θProd K * _root_.TopCat.singularCohomologyRingMap K
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) z = 0 → z = 0 by
    exact sub_eq_zero.mp (h0 (x - y) (by rw [map_sub, mul_sub, h, sub_self]))
  intro z hz
  ext n
  have hcomp :
      (θProd K * _root_.TopCat.singularCohomologyRingMap K
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) z) (n + 1) = 0 := by
    rw [hz]; rfl
  rw [θProd_mul_snd_apply] at hcomp
  have hsl := congrArg
    (_root_.TopCat.singularSlant K (ModuleCat.of K K) (_root_.TopCat.sphere.{0} 1) ΩS2
      (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 n (n + 1) (add_comm 1 n)
      (singularHomologyTopCatSphereGenerator K 0)) hcomp
  have hzero_cup := _root_.TopCat.singularSlant_singularCohomologyMap_snd_add_singularCup
    (k := K) (𝟙_ (ModuleCat.{0} K)) (_root_.TopCat.sphere.{0} 1) ΩS2
    (add_comm 1 n) (by omega : 1 ≠ 0) (singularHomologyTopCatSphereGenerator K 0)
    (singularCohomologyTopCatSphereGenerator K 0) 0 (z n)
  rw [map_zero, zero_add] at hzero_cup
  have hsl' :
      _root_.TopCat.singularSlant K (𝟙_ (ModuleCat.{0} K)) (_root_.TopCat.sphere.{0} 1) ΩS2
        (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 n (n + 1) (add_comm 1 n)
        (singularHomologyTopCatSphereGenerator K 0)
        ((_root_.TopCat.sphere.{0} 1 ⊗ ΩS2).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
          (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 n (n + 1) (add_comm 1 n)
          (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
            (M := 𝟙_ (ModuleCat.{0} K))
            (CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2) 1
            (singularCohomologyTopCatSphereGenerator K 0))
          (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
            (M := 𝟙_ (ModuleCat.{0} K))
            (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) n (z n))) = 0 :=
    hsl.trans (map_zero _)
  exact (hzero_cup.symm.trans hsl').symm.trans
    (by rw [singularKronecker_singularCohomologyTopCatSphereGenerator, one_smul]) |>.symm

private lemma instIsTransgressionDerivation_τRing :
    DividedPowerAlgebra.IsTransgressionDerivation
      (DirectSum.summand K (Coh K ΩS2)) 1 (τRing K) where
  map_eq_zero_of_lt {n} hn {a} ha := by
    obtain rfl : n = 0 := by omega
    obtain ⟨c, rfl⟩ := DirectSum.mem_summand.mp ha
    exact τRing_of_zero K c
  map_mem_sub {n} hn {a} ha := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨c, rfl⟩ := DirectSum.mem_summand.mp ha
    rw [τRing_of_succ, Nat.add_sub_cancel]
    exact DirectSum.of_mem_summand m (τDeg K m c)
  map_mul_of_mem {p} {a} ha b := by
    obtain ⟨c, rfl⟩ := DirectSum.mem_summand.mp ha
    let sndR := _root_.TopCat.singularCohomologyRingMap K
      (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2)
    let clR := _root_.TopCat.singularCohomologyRingMap K clutchHom
    apply θProd_mul_snd_injective K
    have hmul : clR (DirectSum.of (Coh K ΩS2) p c * b) =
        clR (DirectSum.of (Coh K ΩS2) p c) * clR b := map_mul clR _ _
    rw [clutchRingMap_eq K, clutchRingMap_eq K, clutchRingMap_eq K] at hmul
    have hcomm1 : sndR (DirectSum.of (Coh K ΩS2) p c) * θProd K =
        ((-1 : ℤ) ^ p) • (θProd K * sndR (DirectSum.of (Coh K ΩS2) p c)) := by
      dsimp only [sndR]
      rw [_root_.TopCat.singularCohomologyRingMap_of, θProd,
        _root_.TopCat.singularCohomologyRing_of_mul_of_gradedComm]
      simp
    have hkill : θProd K * sndR (τRing K (DirectSum.of (Coh K ΩS2) p c)) * θProd K = 0 := by
      cases p with
      | zero => simp [τRing_of_zero]
      | succ m =>
        rw [τRing_of_succ]
        dsimp only [sndR]
        rw [_root_.TopCat.singularCohomologyRingMap_of, mul_assoc, θProd,
          _root_.TopCat.singularCohomologyRing_of_mul_of_gradedComm, mul_smul_comm, ← mul_assoc,
          ← θProd, θProd_mul_θProd, zero_mul, smul_zero]
    have hexp :
        (sndR (DirectSum.of (Coh K ΩS2) p c) + θProd K * sndR (τRing K (DirectSum.of _ p c))) *
          (sndR b + θProd K * sndR (τRing K b)) =
        sndR (DirectSum.of (Coh K ΩS2) p c * b) +
          θProd K * sndR (τRing K (DirectSum.of (Coh K ΩS2) p c) * b +
            ((-1 : ℤ) ^ p) • (DirectSum.of (Coh K ΩS2) p c * τRing K b)) := by
      rw [add_mul, mul_add, mul_add, map_mul, map_add, map_zsmul, map_mul, map_mul,
        mul_add, mul_smul_comm]
      have hmid : sndR (DirectSum.of (Coh K ΩS2) p c) * (θProd K * sndR (τRing K b)) =
          ((-1 : ℤ) ^ p) •
            (θProd K * (sndR (DirectSum.of (Coh K ΩS2) p c) * sndR (τRing K b))) := by
        rw [← mul_assoc, hcomm1, smul_mul_assoc, mul_assoc]
      have htail :
          θProd K * sndR (τRing K (DirectSum.of (Coh K ΩS2) p c)) *
            (θProd K * sndR (τRing K b)) = 0 := by
        rw [← mul_assoc, hkill, zero_mul]
      rw [hmid, htail, add_zero, mul_assoc, add_assoc]
      congr 1
      exact add_comm _ (θProd K * (sndR (τRing K (DirectSum.of (Coh K ΩS2) p c)) * sndR b))
    rw [hexp] at hmul
    exact add_left_cancel hmul

private lemma bijective_τDeg (n : ℕ) : Function.Bijective (τDeg K n) := by
  let P : _root_.TopCat.{0} := _root_.TopCat.of PathSpaceS2
  have hP1 : IsZero (P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)) :=
    isZero_singularCohomology_of_contractibleSpace (ModuleCat.of K K) K (ModuleCat.of K K) P
      (by omega : n + 1 ≠ 0)
  have hP2 : IsZero (P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (n + 2)) :=
    isZero_singularCohomology_of_contractibleSpace (ModuleCat.of K K) K (ModuleCat.of K K) P
      (by omega : n + 2 ≠ 0)
  let mvFrom := _root_.TopCat.singularCohomologyMayerVietorisFromBiprod (X := P)
    (ModuleCat.of K K) K (ModuleCat.of K K) WPlus WMinus (n + 1)
  have hmono : Mono mvFrom :=
    (_root_.TopCat.singularCohomologyMayerVietoris_exact₂ (X := P)
      (ModuleCat.of K K) K (ModuleCat.of K K) isOpen_WPlus isOpen_WMinus WPlus_union_WMinus
      (n + 1)).mono_g (hP1.eq_of_src _ 0)
  have hepi : Epi mvFrom :=
    (_root_.TopCat.singularCohomologyMayerVietoris_exact₃ (X := P)
      (ModuleCat.of K K) K (ModuleCat.of K K) isOpen_WPlus isOpen_WMinus WPlus_union_WMinus
      (n + 1) (n + 2) rfl).epi_f (hP2.eq_of_tgt _ 0)
  have hisoMV : IsIso mvFrom := isIso_of_mono_of_epi mvFrom
  have hbiMV : Function.Bijective mvFrom :=
    ⟨(ModuleCat.mono_iff_injective mvFrom).mp hmono, (ModuleCat.epi_iff_surjective mvFrom).mp hepi⟩
  let fP := _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (_root_.TopCat.ofHom pathEquivPlus.toFun) (n + 1)
  let fM := _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (_root_.TopCat.ofHom pathEquivMinus.toFun) (n + 1)
  let fI := _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (_root_.TopCat.ofHom pathEquivInter.toFun) (n + 1)
  have : IsIso fP := _root_.TopCat.isIso_singularCohomologyMap
    (_root_.TopCat.ofHom pathEquivPlus.toFun) (_root_.TopCat.ofHom pathEquivPlus.invFun)
    pathEquivPlus.left_inv.some pathEquivPlus.right_inv.some
    (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)
  have : IsIso fM := _root_.TopCat.isIso_singularCohomologyMap
    (_root_.TopCat.ofHom pathEquivMinus.toFun) (_root_.TopCat.ofHom pathEquivMinus.invFun)
    pathEquivMinus.left_inv.some pathEquivMinus.right_inv.some
    (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)
  have : IsIso fI := _root_.TopCat.isIso_singularCohomologyMap
    (_root_.TopCat.ofHom pathEquivInter.toFun) (_root_.TopCat.ofHom pathEquivInter.invFun)
    pathEquivInter.left_inv.some pathEquivInter.right_inv.some
    (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)
  have hbiP : Function.Bijective fP :=
    ⟨(ModuleCat.mono_iff_injective fP).mp inferInstance,
      (ModuleCat.epi_iff_surjective fP).mp inferInstance⟩
  have hbiM : Function.Bijective fM :=
    ⟨(ModuleCat.mono_iff_injective fM).mp inferInstance,
      (ModuleCat.epi_iff_surjective fM).mp inferInstance⟩
  have hbiI : Function.Bijective fI :=
    ⟨(ModuleCat.mono_iff_injective fI).mp inferInstance,
      (ModuleCat.epi_iff_surjective fI).mp inferInstance⟩
  let CWP := (_root_.TopCat.of ↥WPlus).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
    (n + 1)
  let CWM := (_root_.TopCat.of ↥WMinus).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
    (n + 1)
  let eBiprod : Coh K ΩS2 (n + 1) × Coh K ΩS2 (n + 1) → ↥(CWP ⊞ CWM) :=
    fun p ↦ (biprod.inl (X := CWP) (Y := CWM)) (fP p.1) +
      (biprod.inr (X := CWP) (Y := CWM)) (fM p.2)
  have hbiBiprod : Function.Bijective eBiprod := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun x ↦ ?_⟩
    · have h1 := congrArg (biprod.fst (X := CWP) (Y := CWM)) h
      have h2 := congrArg (biprod.snd (X := CWP) (Y := CWM)) h
      have hf1 : biprod.fst (X := CWP) (Y := CWM) (eBiprod (a₁, b₁)) = fP a₁ := by
        change biprod.fst (X := CWP) (Y := CWM)
          ((biprod.inl (X := CWP) (Y := CWM)) (fP a₁) +
            (biprod.inr (X := CWP) (Y := CWM)) (fM b₁)) = fP a₁
        rw [map_add, ← ConcreteCategory.comp_apply, biprod.inl_fst, ConcreteCategory.id_apply,
          ← ConcreteCategory.comp_apply, biprod.inr_fst]
        exact add_zero _
      have hf2 : biprod.fst (X := CWP) (Y := CWM) (eBiprod (a₂, b₂)) = fP a₂ := by
        change biprod.fst (X := CWP) (Y := CWM)
          ((biprod.inl (X := CWP) (Y := CWM)) (fP a₂) +
            (biprod.inr (X := CWP) (Y := CWM)) (fM b₂)) = fP a₂
        rw [map_add, ← ConcreteCategory.comp_apply, biprod.inl_fst, ConcreteCategory.id_apply,
          ← ConcreteCategory.comp_apply, biprod.inr_fst]
        exact add_zero _
      have hs1 : biprod.snd (X := CWP) (Y := CWM) (eBiprod (a₁, b₁)) = fM b₁ := by
        change biprod.snd (X := CWP) (Y := CWM)
          ((biprod.inl (X := CWP) (Y := CWM)) (fP a₁) +
            (biprod.inr (X := CWP) (Y := CWM)) (fM b₁)) = fM b₁
        rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
        change (biprod.inl (X := CWP) (Y := CWM) ≫ biprod.snd (X := CWP) (Y := CWM)) (fP a₁) +
          (biprod.inr (X := CWP) (Y := CWM) ≫ biprod.snd (X := CWP) (Y := CWM)) (fM b₁) = fM b₁
        rw [biprod.inl_snd, biprod.inr_snd, ConcreteCategory.id_apply]
        exact zero_add _
      have hs2 : biprod.snd (X := CWP) (Y := CWM) (eBiprod (a₂, b₂)) = fM b₂ := by
        change biprod.snd (X := CWP) (Y := CWM)
          ((biprod.inl (X := CWP) (Y := CWM)) (fP a₂) +
            (biprod.inr (X := CWP) (Y := CWM)) (fM b₂)) = fM b₂
        rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
        change (biprod.inl (X := CWP) (Y := CWM) ≫ biprod.snd (X := CWP) (Y := CWM)) (fP a₂) +
          (biprod.inr (X := CWP) (Y := CWM) ≫ biprod.snd (X := CWP) (Y := CWM)) (fM b₂) = fM b₂
        rw [biprod.inl_snd, biprod.inr_snd, ConcreteCategory.id_apply]
        exact zero_add _
      rw [hf1, hf2] at h1
      rw [hs1, hs2] at h2
      exact Prod.ext (hbiP.1 h1) (hbiM.1 h2)
    · obtain ⟨a, ha⟩ := hbiP.2 ((biprod.fst (X := CWP) (Y := CWM)) x)
      obtain ⟨b, hb⟩ := hbiM.2 ((biprod.snd (X := CWP) (Y := CWM)) x)
      refine ⟨(a, b), ?_⟩
      have htot := ConcreteCategory.congr_hom (biprod.total (X := CWP) (Y := CWM)) x
      change (biprod.inl (X := CWP) (Y := CWM)) ((biprod.fst (X := CWP) (Y := CWM)) x) +
        (biprod.inr (X := CWP) (Y := CWM)) ((biprod.snd (X := CWP) (Y := CWM)) x) = x at htot
      change (biprod.inl (X := CWP) (Y := CWM)) (fP a) +
        (biprod.inr (X := CWP) (Y := CWM)) (fM b) = x
      rw [ha, hb]
      exact htot
  let slantEq := _root_.TopCat.singularCohomologySphereProdSlantEquiv (k := K)
    (ModuleCat.of K K) ΩS2 (d := 0) baseSphereOnePt n
  let Φ : Coh K ΩS2 (n + 1) × Coh K ΩS2 (n + 1) → Coh K ΩS2 (n + 1) × Coh K ΩS2 n :=
    fun p ↦ slantEq (fI (mvFrom (eBiprod p)))
  have hbiΦ : Function.Bijective Φ :=
    slantEq.bijective.comp (hbiI.comp (hbiMV.comp hbiBiprod))
  have hΦ : ∀ p : Coh K ΩS2 (n + 1) × Coh K ΩS2 (n + 1), Φ p = (p.1 - p.2, -τDeg K n p.2) := by
    rintro ⟨a, b⟩
    have hmv : mvFrom (eBiprod (a, b)) =
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K) (_root_.TopCat.ofHom inclWPlus) (n + 1) (fP a) -
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K) (_root_.TopCat.ofHom inclWMinus) (n + 1) (fM b) := by
      have hinl := ConcreteCategory.congr_hom
        (_root_.TopCat.inl_singularCohomologyMayerVietorisFromBiprod (X := P)
          (ModuleCat.of K K) K (ModuleCat.of K K) WPlus WMinus (n + 1)) (fP a)
      have hinr := ConcreteCategory.congr_hom
        (_root_.TopCat.inr_singularCohomologyMayerVietorisFromBiprod (X := P)
          (ModuleCat.of K K) K (ModuleCat.of K K) WPlus WMinus (n + 1)) (fM b)
      change mvFrom ((biprod.inl (X := CWP) (Y := CWM)) (fP a) +
        (biprod.inr (X := CWP) (Y := CWM)) (fM b)) = _
      rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      change (biprod.inl (X := CWP) (Y := CWM) ≫ mvFrom) (fP a) +
        (biprod.inr (X := CWP) (Y := CWM) ≫ mvFrom) (fM b) = _
      rw [hinl, hinr, inclWPlus_eq, inclWMinus_eq, sub_eq_add_neg]
      rfl
    have hcompP : fI (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) (_root_.TopCat.ofHom inclWPlus) (n + 1) (fP a)) =
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K)
          (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) (n + 1) a := by
      rw [← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp]
      obtain ⟨H⟩ := pathEquivPlus_comp_inter_homotopic_snd
      have := _root_.TopCat.Homotopy.congr_singularCohomologyMap
        (f := _root_.TopCat.ofHom (pathEquivPlus.toFun.comp (inclWPlus.comp pathEquivInter.toFun)))
        (g := CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2)
        H (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)
      exact ConcreteCategory.congr_hom this a
    have hcompM : fI (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) (_root_.TopCat.ofHom inclWMinus) (n + 1) (fM b)) =
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K) clutchHom (n + 1) b := by
      have hhom : ((_root_.TopCat.ofHom pathEquivInter.toFun ≫
          _root_.TopCat.ofHom inclWMinus) ≫ _root_.TopCat.ofHom pathEquivMinus.toFun :
          _root_.TopCat.sphere.{0} 1 ⊗ ΩS2 ⟶ ΩS2) = clutchHom := by
        ext x t
        exact congrArg (fun p : ΩS2Type ↦ p t)
          (congrFun (congrArg DFunLike.coe pathClutchMap_eq.symm) x)
      rw [← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp]
      exact congrArg (fun φ : _root_.TopCat.sphere.{0} 1 ⊗ ΩS2 ⟶ ΩS2 ↦
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K) φ (n + 1)) b) hhom
    have hfI : fI (mvFrom (eBiprod (a, b))) =
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K)
          (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) (n + 1) (a - b) +
        (_root_.TopCat.sphere.{0} 1 ⊗ ΩS2).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
          (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 n (n + 1) (add_comm 1 n)
          (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
            (M := ModuleCat.of K K)
            (CartesianMonoidalCategory.fst (_root_.TopCat.sphere.{0} 1) ΩS2) 1
            (singularCohomologyTopCatSphereGenerator K 0))
          (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
            (M := ModuleCat.of K K)
            (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΩS2) n
            (-τDeg K n b)) := by
      rw [hmv, map_sub, hcompP, hcompM, clutchHom_pullback_succ, map_sub, map_neg, map_neg]
      abel
    have hinv : slantEq.symm (a - b, -τDeg K n b) = fI (mvFrom (eBiprod (a, b))) := by
      rw [hfI]
      exact _root_.TopCat.singularCohomologySphereProdSlantEquiv_symm_apply
        (ModuleCat.of K K) ΩS2 baseSphereOnePt n (a - b, -τDeg K n b)
    change slantEq (fI (mvFrom (eBiprod (a, b)))) = (a - b, -τDeg K n b)
    rw [← hinv, LinearEquiv.apply_symm_apply]
  refine ⟨fun b₁ b₂ hb ↦ ?_, fun c ↦ ?_⟩
  · have hpair := hbiΦ.1 (show Φ (b₁, b₁) = Φ (b₂, b₂) by simp [hΦ, hb])
    exact (Prod.ext_iff.mp hpair).2
  · obtain ⟨⟨a, b⟩, hab⟩ := hbiΦ.2 (0, -c)
    rw [hΦ] at hab
    have h2 : -τDeg K n b = -c := (Prod.ext_iff.mp hab).2
    exact ⟨b, neg_injective h2⟩

private def τDegEquiv (n : ℕ) : Coh K ΩS2 (n + 1) ≃ₗ[K] Coh K ΩS2 n :=
  LinearEquiv.ofBijective (τDeg K n) (bijective_τDeg K n)

private def eDeg : (r : ℕ) → Coh K ΩS2 r
  | 0 => ΩS2.singularCohomologyOne K
  | r + 1 => (τDegEquiv K r).symm (eDeg r)

private def eRing (r : ℕ) : ΩS2.SingularCohomologyRing K :=
  DirectSum.of (Coh K ΩS2) r (eDeg K r)

private lemma eDeg_span_all (r : ℕ) (a : Coh K ΩS2 r) : ∃ c : K, a = c • eDeg K r := by
  induction r with
  | zero => exact h0_eq_smul_one K a
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih (τDegEquiv K r a)
    refine ⟨c, (τDegEquiv K r).injective ?_⟩
    rw [map_smul, eDeg, LinearEquiv.apply_symm_apply, hc]

end Transgression

/-! ### 2. Integral Divided-Power Law and Mod-2 Dyadic Cup Products -/

private lemma eRing_int_even_mul_even (k l : ℕ) :
    eRing ℤ (2 * k) * eRing ℤ (2 * l) = (Nat.choose (k + l) k) • eRing ℤ (2 * (k + l)) := by
  let _ : DividedPowerAlgebra.IsTransgressionDerivation
      (DirectSum.summand ℤ (Coh ℤ ΩS2)) 1 (τRing ℤ) :=
    instIsTransgressionDerivation_τRing ℤ
  have hinj : ∀ r : ℕ, 1 ≤ r →
      Set.InjOn (τRing ℤ) (DirectSum.summand ℤ (Coh ℤ ΩS2) ((2 * 1 - 1) * r)) := by
    intro r hr x hx y hy hxy
    rw [show (2 * 1 - 1) * r = (r - 1) + 1 by omega] at hx hy
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    obtain ⟨b, rfl⟩ := DirectSum.mem_summand.mp hy
    rw [τRing_of_succ, τRing_of_succ] at hxy
    have hab : τDeg ℤ (r - 1) a = τDeg ℤ (r - 1) b := DirectSum.of_injective (r - 1) hxy
    rw [(bijective_τDeg ℤ (r - 1)).1 hab]
  have hkoszul : ∀ {p q : ℕ} {x y : ΩS2.SingularCohomologyRing ℤ},
      x ∈ DirectSum.summand ℤ (Coh ℤ ΩS2) p → y ∈ DirectSum.summand ℤ (Coh ℤ ΩS2) q →
      x * y = ((-1 : ℤ) ^ (p * q)) • (y * x) := by
    intro p q x y hx hy
    obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
    obtain ⟨b, rfl⟩ := DirectSum.mem_summand.mp hy
    rw [_root_.TopCat.singularCohomologyRing_of_mul_of_gradedComm, mul_comm q p]
  have htors : ∀ z : ΩS2.SingularCohomologyRing ℤ, (2 : ℕ) • z = 0 → z = 0 := by
    intro z hz
    ext n
    have hn : (2 : ℕ) • (z n) = 0 := by
      have hzn := congrArg (fun w : ΩS2.SingularCohomologyRing ℤ ↦ w n) hz
      exact hzn
    let e := TauCeti.TopCat.loopSphereSingularHomologyIsoOfDvd (n := 1) le_rfl northPt ℤ
      (one_dvd n)
    let e' := TauCeti.TopCat.loopSphereSingularCohomologyEquivOfDvd (n := 1) le_rfl northPt ℤ
      (one_dvd n)
    apply e'.injective
    have he := congrArg e' hn
    rw [map_nsmul, map_zero, nsmul_eq_mul, Nat.cast_ofNat] at he
    have he0 : e' (z n) = 0 := by omega
    have h0n : (0 : ΩS2.SingularCohomologyRing ℤ) n = 0 := rfl
    rw [h0n, map_zero]
    exact he0
  have he_mem : ∀ r : ℕ, eRing ℤ r ∈ DirectSum.summand ℤ (Coh ℤ ΩS2) ((2 * 1 - 1) * r) := fun r ↦ by
    rw [show (2 * 1 - 1) * r = r by omega]
    exact DirectSum.of_mem_summand r (eDeg ℤ r)
  have he_sq : eRing ℤ 1 * eRing ℤ 1 = 0 :=
    DividedPowerAlgebra.oddTransgression_sq_eq_zero_of_koszul
      (DirectSum.summand ℤ (Coh ℤ ΩS2)) hkoszul htors odd_one (by simpa using he_mem 1)
  have hcomm : ∀ j : ℕ, Commute (eRing ℤ (2 * j)) (eRing ℤ 1) := fun j ↦
    (Subalgebra.mem_center_iff.mp
      (DividedPowerAlgebra.mem_center_of_koszul_even (DirectSum.summand ℤ (Coh ℤ ΩS2)) hkoszul
        (even_two_mul j) (by simpa using he_mem (2 * j)))
      (eRing ℤ 1)).symm
  exact DividedPowerAlgebra.oddTransgression_even_mul_even_eq_choose_nsmul
    (𝒜 := DirectSum.summand ℤ (Coh ℤ ΩS2)) (m := 1) (τ := τRing ℤ) le_rfl hinj
    (eRing ℤ) he_mem rfl (fun r ↦ by
      rw [eRing, eDeg, τRing_of_succ]
      change DirectSum.of (Coh ℤ ΩS2) r (τDegEquiv ℤ r ((τDegEquiv ℤ r).symm (eDeg ℤ r))) = _
      rw [LinearEquiv.apply_symm_apply]; rfl)
    he_sq hcomm k l

private lemma eDeg_int_kronecker_one (r : ℕ) :
    ∃ z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).obj ΩS2,
      ΩS2.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ r
        (eDeg ℤ r) z = 1 := by
  have hproj : ∀ j : ℕ, Projective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj ΩS2) := fun j ↦ by
    have : Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj ΩS2) :=
      Module.Free.of_equiv
        (TauCeti.TopCat.loopSphereSingularHomologyIsoOfDvd (n := 1) le_rfl northPt ℤ
          (one_dvd j)).symm.toLinearEquiv
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  let iso := TauCeti.TopCat.loopSphereSingularHomologyIsoOfDvd (n := 1) le_rfl northPt ℤ
    (one_dvd r)
  let kronEquiv := ΩS2.singularKroneckerEquivOfProjectiveHomology
    (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ) r
  let a₀ : Coh ℤ ΩS2 r := kronEquiv.symm iso.hom
  have ha₀ : ΩS2.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ r a₀ =
      iso.hom := by
    rw [← _root_.TopCat.singularKroneckerEquivOfProjectiveHomology_apply,
      LinearEquiv.apply_symm_apply]
  obtain ⟨m, hm⟩ := eDeg_span_all ℤ r a₀
  let z₀ := iso.inv (1 : ℤ)
  have hz₀ : iso.hom z₀ = 1 := by
    change (iso.inv ≫ iso.hom) (1 : ℤ) = 1
    rw [Iso.inv_hom_id]
    rfl
  refine ⟨m • z₀, ?_⟩
  have hm' :
      ΩS2.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ r a₀ z₀ = 1 := by
    rw [ha₀, hz₀]
  have hzsmul :
      (ΩS2.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ r a₀) z₀ =
        m • (ΩS2.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ r
          (eDeg ℤ r)) z₀ := by
    rw [hm, LinearMap.map_smul]
    rfl
  rw [map_zsmul]
  exact hzsmul.symm.trans hm'

/-- Lucas parity for binomial coefficients
$\binom{2^n - 1}{m} \equiv 1 \pmod 2$ ($m \le 2^n - 1$). -/
lemma zmod2_choose_pow_two_sub_one (n m : ℕ) (hm : m ≤ 2 ^ n - 1) :
    ((Nat.choose (2 ^ n - 1) m : ℕ) : ZMod 2) = 1 := by
  let p : Polynomial (ZMod 2) := 1 + Polynomial.X
  have hp_ne : p ≠ 0 := by
    intro h0
    have := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff 0) h0
    simp [p] at this
  have hpow : ∀ k : ℕ, p ^ (2 ^ k) = 1 + Polynomial.X ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp [p]
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, sq, add_mul, mul_add, mul_add, mul_one, one_mul, ← sq, ← pow_mul]
      have h2 : Polynomial.X ^ (2 ^ j) + Polynomial.X ^ (2 ^ j) = (0 : Polynomial (ZMod 2)) :=
        CharTwo.add_self_eq_zero _
      calc 1 + Polynomial.X ^ (2 ^ j) + (Polynomial.X ^ (2 ^ j) * 1 + Polynomial.X ^ (2 ^ j * 2))
          = 1 + (Polynomial.X ^ (2 ^ j) + Polynomial.X ^ (2 ^ j)) + Polynomial.X ^ (2 ^ j * 2) :=
            by rw [mul_one]; ring
        _ = 1 + Polynomial.X ^ (2 ^ j * 2) := by rw [h2, add_zero]
  have hgeom : p * ∑ i ∈ Finset.range (2 ^ n), Polynomial.X ^ i = 1 + Polynomial.X ^ (2 ^ n) := by
    have hsub := geom_sum_mul (Polynomial.X : Polynomial (ZMod 2)) (2 ^ n)
    have hneg : (Polynomial.X - 1 : Polynomial (ZMod 2)) = p := by
      rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    have hneg2 : (Polynomial.X ^ (2 ^ n) - 1 : Polynomial (ZMod 2)) =
        1 + Polynomial.X ^ (2 ^ n) := by
      rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    rw [mul_comm, ← hneg, hsub, hneg2]
  have hsplit : p * p ^ (2 ^ n - 1) = p ^ (2 ^ n) := by
    rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
  have hpoly : p ^ (2 ^ n - 1) = ∑ i ∈ Finset.range (2 ^ n), Polynomial.X ^ i := by
    have hmul0 : p * (p ^ (2 ^ n - 1) - ∑ i ∈ Finset.range (2 ^ n), Polynomial.X ^ i) = 0 := by
      rw [mul_sub, hsplit, hpow n, hgeom, sub_self]
    have hp_ne_deg : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    by_contra hne
    have hsub_ne : p ^ (2 ^ n - 1) - ∑ i ∈ Finset.range (2 ^ n), Polynomial.X ^ i ≠ 0 :=
      sub_ne_zero.mpr hne
    have hzd : NoZeroDivisors (ZMod 2) :=
      ⟨fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b
        · left; rfl
        · left; rfl
        · right; rfl
        · exfalso; revert hab; decide⟩
    have hlead :
        (p * (p ^ (2 ^ n - 1) -
          ∑ i ∈ Finset.range (2 ^ n), Polynomial.X ^ i)).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_mul]
      exact mul_ne_zero hp_ne_deg (Polynomial.leadingCoeff_ne_zero.mpr hsub_ne)
    exact hlead (by rw [hmul0, Polynomial.leadingCoeff_zero])
  have hcoeff := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff m) hpoly
  have hlt : m < 2 ^ n := Nat.lt_of_le_pred (Nat.two_pow_pos n) hm
  have hrhs :
      (∑ i ∈ Finset.range (2 ^ n), (Polynomial.X : Polynomial (ZMod 2)) ^ i).coeff m = 1 := by
    change Polynomial.lcoeff (ZMod 2) m (∑ i ∈ Finset.range (2 ^ n), Polynomial.X ^ i) = 1
    rw [map_sum]
    simp [Polynomial.coeff_X_pow, hlt]
  have hlhs : (p ^ (2 ^ n - 1)).coeff m = ((Nat.choose (2 ^ n - 1) m : ℕ) : ZMod 2) := by
    rw [show p = Polynomial.X + 1 from add_comm _ _, add_pow]
    change Polynomial.lcoeff (ZMod 2) m _ = _
    rw [map_sum]
    simp [Polynomial.coeff_X_pow, hm]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- Canonical mod-$2$ singular cohomology generator
$\bar e_r \in H^r(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$, obtained by reducing the integral
divided-power generator $e_r$ modulo $2$. -/
def basedLoopModTwoClass (r : ℕ) : ΩS2.modTwoCohomology r :=
  singularCohomologyModTwo ΩS2 r (eDeg ℤ r)

/-- Every canonical mod-$2$ cohomology class
$\bar e_r \in H^r(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$ is nonzero. -/
theorem basedLoopModTwoClass_ne_zero (r : ℕ) : basedLoopModTwoClass r ≠ 0 := by
  obtain ⟨z, hz⟩ := eDeg_int_kronecker_one r
  exact singularKronecker_modTwoReduction_ne_zero ΩS2 r (eDeg ℤ r) z hz

/-- Divided-power cup-product law modulo $2$ in $H^*(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$:
$\bar e_{2a} \smile \bar e_{2b} = \binom{a+b}{a} \bar e_{2(a+b)}$. -/
theorem basedLoopModTwoClass_even_cup (a b : ℕ) :
    ΩS2.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom (2 * a) (2 * b) (2 * (a + b)) (by ring)
        (basedLoopModTwoClass (2 * a)) (basedLoopModTwoClass (2 * b)) =
      ((Nat.choose (a + b) a : ℕ) : ZMod 2) • basedLoopModTwoClass (2 * (a + b)) := by
  have hring := congrArg (singularCohomologyModTwoRingHom ΩS2) (eRing_int_even_mul_even a b)
  rw [map_mul, map_nsmul, eRing, eRing, eRing,
    singularCohomologyModTwoRingHom_of, singularCohomologyModTwoRingHom_of,
    singularCohomologyModTwoRingHom_of, _root_.TopCat.singularCohomologyRing_of_mul_of,
    ← map_nsmul] at hring
  rw [show singularCohomologyModTwo ΩS2 (2 * a) (eDeg ℤ (2 * a)) = basedLoopModTwoClass (2 * a)
      from rfl,
    show singularCohomologyModTwo ΩS2 (2 * b) (eDeg ℤ (2 * b)) = basedLoopModTwoClass (2 * b)
      from rfl,
    show singularCohomologyModTwo ΩS2 (2 * (a + b)) (eDeg ℤ (2 * (a + b))) =
      basedLoopModTwoClass (2 * (a + b)) from rfl,
    directSum_of_singularCup_eq (ZMod 2) ΩS2 rfl (by ring : 2 * a + 2 * b = 2 * (a + b))] at hring
  have heq := DirectSum.of_injective (2 * (a + b)) hring
  simpa [Nat.cast_smul_eq_nsmul] using heq

/-- In $H^*(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$, the $k$-fold dyadic cup product
$\prod_{i=0}^{k-1} \bar e_{2\cdot 2^i}$ equals $\bar e_{2(2^k - 1)}$ and is nonzero for every
$k \in \mathbb{N}$. -/
theorem basedLoop_modTwo_powTwo_prod_eq (k : ℕ) :
    (∏ i : Fin k, DirectSum.of ΩS2.modTwoCohomology (2 * 2 ^ i.val)
        (basedLoopModTwoClass (2 * 2 ^ i.val))) =
      DirectSum.of ΩS2.modTwoCohomology (2 * (2 ^ k - 1))
        (basedLoopModTwoClass (2 * (2 ^ k - 1))) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [_root_.TopCat.singularCohomologyRing_one]
    change DirectSum.of ΩS2.modTwoCohomology 0 (ΩS2.singularCohomologyOne (ZMod 2)) =
      DirectSum.of ΩS2.modTwoCohomology 0
        (singularCohomologyModTwo ΩS2 0 (ΩS2.singularCohomologyOne ℤ))
    rw [singularCohomologyModTwo_one]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, _root_.TopCat.singularCohomologyRing_of_mul_of]
    have harg : (2 ^ k - 1) + 2 ^ k = 2 ^ (k + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hchoose : ((Nat.choose ((2 ^ k - 1) + 2 ^ k) (2 ^ k - 1) : ℕ) : ZMod 2) = 1 := by
      rw [harg]
      exact zmod2_choose_pow_two_sub_one (k + 1) (2 ^ k - 1) (by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]; omega)
    have hcup := basedLoopModTwoClass_even_cup (2 ^ k - 1) (2 ^ k)
    rw [hchoose, one_smul] at hcup
    rw [directSum_of_singularCup_eq (ZMod 2) ΩS2 rfl
        (by ring : 2 * (2 ^ k - 1) + 2 * 2 ^ k = 2 * ((2 ^ k - 1) + 2 ^ k)),
      hcup, harg]

/-- The $k$-fold dyadic cup product $\prod_{i=0}^{k-1} \bar e_{2\cdot 2^i}$ is nonzero in
$H^*(\Omega_N S^2; \mathbb{Z}/2\mathbb{Z})$ for every $k \in \mathbb{N}$. -/
theorem basedLoop_modTwo_powTwo_prod_ne_zero (k : ℕ) :
    (∏ i : Fin k, DirectSum.of ΩS2.modTwoCohomology (2 * 2 ^ i.val)
        (basedLoopModTwoClass (2 * 2 ^ i.val))) ≠ 0 := by
  rw [basedLoop_modTwo_powTwo_prod_eq]
  intro h0
  exact basedLoopModTwoClass_ne_zero (2 * (2 ^ k - 1))
    (DirectSum.of_injective _ (h0.trans (map_zero _).symm))

end FreeLoopSphere

end TauCeti
