/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottBlockRotation
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottBlockRotation
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

/-!
# Hurewicz–Newton Evaluation on True `BU` and the Bott External Product

Proves that the universal integral Newton power sums `buNewtonPowerSum (m + 1) ∈ H^{2m+2}(BU; ℤ)`
detect the homotopy groups `π_{2m+2}(complexBU) ≃ ℤ` faithfully via the Hurewicz–Kronecker
evaluation homomorphism `buNewtonEvalHom m : Additive (π_{2m+2}(complexBU)) →+ ℤ`:

1. **Hurewicz–Newton Evaluation**: defines `buNewtonEvalHom m`, proves its exact naturality under
   pointed endomorphisms `φ : complexBU ⟶ complexBU` scaling `buNewtonPowerSum (m + 1)`, and
   reduces injectivity to exhibiting a sphere bundle `S^{2m+2} → buStage N` with nonzero
   `newtonPowerSum`.
2. **Inductive `4 × 2` Orthogonal-Rotation Bott External Product**: using the block-rotation
   machinery from `BottBlockRotation`, constructs the globally continuous deformation on
   `I^{2m+2} × I²` collapsing the boundary to a constant `8N`-plane in `ℂ^{16N}` and proves
   nonvanishing of `s_{m+2}` via `evenHomog_newtonPowerSum_tensorGrassmann` and
   `TopCat.singularCohomologySphereProdEquiv`.
3. **Endomorphism Identification on `π_{2m+2}(complexBU)`**: deduces `injective_buNewtonEvalHom`,
   `complexBUPiEquiv_map_of_newtonPowerSum`, and `complexBU_adams_fiber_of_newtonPowerSum`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module MonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottBlockRotation
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open scoped BigOperators DirectSum InnerProductSpace Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottNewtonEval

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Hurewicz–Newton Evaluation Homomorphism on True `BU` -/

section HurewiczNewtonEval

/-- **Hurewicz–Newton Evaluation Homomorphism**
`Additive (π_{2m+2}(complexBU, complexBUBase)) →+ ℤ`, pairing the Hurewicz image of a homotopy
class with the universal integral Newton power sum `buNewtonPowerSum (m + 1)`
(`\label{def:sct-bne-eval}`). -/
def buNewtonEvalHom (m : ℕ) :
    Additive (π_ (2 * m + 2) complexBU complexBUBase) →+ ℤ :=
  let kr := (complexBU.singularKronecker (R := mZ) (M := mZ) ℤ (2 * (m + 1))
    (buNewtonPowerSum (m + 1))).hom.toAddMonoidHom
  kr.comp (HomotopyGroup.hurewiczIntHom complexBU complexBUBase (2 * m + 1))

/-- **Naturality of `buNewtonEvalHom`**: if a pointed map `φ : complexBU ⟶ complexBU` scales
`buNewtonPowerSum (m + 1)` by `c : ℤ`, then `buNewtonEvalHom m` intertwines `φ_*` with
multiplication by `c` (`\label{thm:sct-bne-nat}`). -/
theorem buNewtonEvalHom_map (φ : complexBU ⟶ complexBU) (hφ : φ complexBUBase = complexBUBase)
    (m : ℕ) (c : ℤ)
    (hscale : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) φ (2 * (m + 1))
      (buNewtonPowerSum (m + 1)) = c • buNewtonPowerSum (m + 1))
    (a : π_ (2 * m + 2) complexBU complexBUBase) :
    buNewtonEvalHom m (Additive.ofMul (HomotopyGroup.map φ.hom hφ a)) =
      c * buNewtonEvalHom m (Additive.ofMul a) := by
  simp only [buNewtonEvalHom, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [HomotopyGroup.hurewiczIntHom_map]
  change ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (m + 1))).obj mZ).map φ ≫
      complexBU.singularKronecker (R := mZ) (M := mZ) ℤ (2 * (m + 1))
        (buNewtonPowerSum (m + 1))).hom)
      (HomotopyGroup.hurewiczIntHom complexBU complexBUBase (2 * m + 1) (Additive.ofMul a)) = _
  rw [← TopCat.singularKronecker_naturality, hscale, map_zsmul]
  change (c • (complexBU.singularKronecker (R := mZ) (M := mZ) ℤ (2 * (m + 1))
      (buNewtonPowerSum (m + 1)))).hom _ = _
  simp

/-- Any nonzero integral cohomology class on `S^{d+1}` pairs nonzeroly with the Hurewicz class of
`sphereGenLoop (d + 1)`. -/
private lemma singularKronecker_hurewicz_sphereGenLoop_ne_zero (d : ℕ)
    (α : (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).singularCohomology
      mZ ℤ mZ (d + 1)) (hα : α ≠ 0) :
    ((TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).singularKronecker
        (R := mZ) (M := mZ) ℤ (d + 1) α).hom
      ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (d + 1))).hom 1) ≠ 0 := by
  let S := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
  let e : S ≅ TopCat.sphere.{0} (d + 1) := TopCat.isoOfHomeo Homeomorph.ulift.symm
  let β : (TopCat.sphere.{0} (d + 1)).singularCohomology mZ ℤ mZ (d + 1) :=
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e.inv (d + 1) α
  have hβ : β ≠ 0 := by
    intro h0; apply hα
    have h1 := congrArg (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e.hom (d + 1)) h0
    rw [map_zero, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      e.hom_inv_id, TopCat.singularCohomologyMap_id] at h1
    exact h1
  let eqv := TauCeti.singularCohomologyTopCatSphereEquiv ℤ mZ d
  have hev : eqv β ≠ 0 := fun h0 ↦ hβ (eqv.injective (h0.trans (map_zero eqv).symm))
  have hval : eqv β = ((TopCat.sphere.{0} (d + 1)).singularKronecker (R := mZ) (M := mZ) ℤ (d + 1)
      β).hom (TauCeti.singularHomologyTopCatSphereGenerator ℤ d) :=
    TauCeti.singularCohomologyTopCatSphereEquiv_apply ℤ mZ d β
  have hkr : ((S.singularKronecker (R := mZ) (M := mZ) ℤ (d + 1) α).hom)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj mZ).map e.inv).hom
        (TauCeti.singularHomologyTopCatSphereGenerator ℤ d)) ≠ 0 := by
    intro h0; apply hev; rw [hval]
    have hnat := TopCat.singularKronecker_naturality (R := mZ) (M := mZ) e.inv ℤ (d + 1) α
    have hnat' := congrArg (fun f ↦ f.hom (TauCeti.singularHomologyTopCatSphereGenerator ℤ d)) hnat
    exact hnat'.trans h0
  obtain ⟨k, hk⟩ := TauCeti.exists_zsmul_hurewicz_sphereGenLoop d
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj mZ).map e.inv).hom
      (TauCeti.singularHomologyTopCatSphereGenerator ℤ d))
  intro hzero; apply hkr
  rw [← hk, map_zsmul, hzero, smul_zero]

/-- If there is a sphere bundle `S^{2m+2} → buStage N` with nonzero `(m + 1)`-th Newton power sum,
then `buNewtonEvalHom m` is nonzero on some homotopy class. -/
private lemma exists_buNewtonEvalHom_ne_zero_of_sphere (m N : ℕ) (x₀ : buStage N)
    (p : Ω^ (Fin (2 * m + 2)) (buStage N) x₀)
    (hp : newtonPowerSum (GenLoop.toSphere p) (m + 1) ≠ 0) :
    ∃ a : Additive (π_ (2 * m + 2) complexBU complexBUBase), buNewtonEvalHom m a ≠ 0 := by
  have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  let f : TopCat.of (buStage N) ⟶ complexBU := buStageToComplexBU N
  let q : Ω^ (Fin (2 * m + 2)) complexBU (f x₀) := GenLoop.map f.hom rfl p
  let aq : π_ (2 * m + 2) complexBU (f x₀) := Quotient.mk'' q
  let γ : Path (f x₀) complexBUBase := PathConnectedSpace.somePath (f x₀) complexBUBase
  refine ⟨Additive.ofMul (homotopyGroupTransport γ aq), ?_⟩
  simp only [buNewtonEvalHom, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [HomotopyGroup.hurewiczIntHom_homotopyGroupTransport,
    HomotopyGroup.hurewiczIntHom_apply, toMul_ofMul, show aq = Quotient.mk'' q from rfl,
    HomotopyGroup.hurewicz_mk,
    GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp (p := q)]
  change ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (m + 1))).obj mZ).map
        (TopCat.ofHom (GenLoop.toSphere q)) ≫
      complexBU.singularKronecker (R := mZ) (M := mZ) ℤ (2 * (m + 1))
        (buNewtonPowerSum (m + 1))).hom)
      ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (2 * m + 2))).hom 1) ≠ 0
  rw [← TopCat.singularKronecker_naturality]
  have hPull : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (GenLoop.toSphere q)) (2 * (m + 1)) (buNewtonPowerSum (m + 1)) =
      newtonPowerSum (GenLoop.toSphere p) (m + 1) := by
    have hComp : TopCat.ofHom (GenLoop.toSphere q) =
        TopCat.ofHom (GenLoop.toSphere p) ≫ f := by
      ext s; exact ContinuousMap.congr_fun (GenLoop.toSphere_map f.hom rfl p) s
    rw [hComp, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
      singularCohomologyMap_buStageToComplexBU_buNewtonPowerSum, ← newtonPowerSum_comp]
    rfl
  rw [hPull]
  exact singularKronecker_hurewicz_sphereGenLoop_ne_zero (2 * m + 1) _ hp

end HurewiczNewtonEval

/-! ### 2. Inductive `4 × 2` Orthogonal-Rotation Bott External Product -/

section BottExternalProduct

private lemma continuous_clm_comp {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : X → E →L[ℂ] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ (f x).comp (g x)) :=
  (ContinuousLinearMap.compL ℂ E E E).continuous₂.comp (hf.prodMk hg)

private lemma continuous_conj_adjoint_mul {a b : ℕ}
    (e : EuclideanSpace ℂ (Fin a) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin b)) :
    Continuous (fun T : EuclideanSpace ℂ (Fin a) →L[ℂ] EuclideanSpace ℂ (Fin a) ↦
      (e.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((T.comp (ContinuousLinearMap.adjoint T)).comp
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  let Ea := EuclideanSpace ℂ (Fin a)
  let Eb := EuclideanSpace ℂ (Fin b)
  have hAdj : Continuous (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Ea) (F := Ea)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Ea) (F := Ea)).continuous
  have hTT : Continuous (fun T : Ea →L[ℂ] Ea ↦ T.comp (ContinuousLinearMap.adjoint T)) :=
    continuous_clm_comp continuous_id hAdj
  have hR : Continuous (fun S : Ea →L[ℂ] Ea ↦
      S.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
    ((ContinuousLinearMap.compL ℂ Eb Ea Ea).flip
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous
  have hL : Continuous (fun S : Eb →L[ℂ] Ea ↦
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp S) :=
    (ContinuousLinearMap.compL ℂ Eb Ea Eb
      e.toContinuousLinearEquiv.toContinuousLinearMap).continuous
  exact hL.comp (hR.comp hTT)

private lemma continuous_fourBlockProj_comp {X : Type*} [TopologicalSpace X] (M : ℕ)
    {fA fB fC fD : X → EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)}
    (hA : Continuous fA) (hB : Continuous fB) (hC : Continuous fC) (hD : Continuous fD) :
    Continuous (fun x : X ↦ fourBlockProj (fA x) (fB x) (fC x) (fD x)) :=
  (continuous_fourBlockProj M).comp (hA.prodMk (hB.prodMk (hC.prodMk hD)))

private lemma continuous_comp_triple {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : ℝ → ℝ → ℝ → Y} (hF : Continuous (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    {fx fy fc : X → ℝ} (hfx : Continuous fx) (hfy : Continuous fy) (hfc : Continuous fc) :
    Continuous (fun x : X ↦ F (fx x) (fy x) (fc x)) :=
  hF.comp (hfx.prodMk (hfy.prodMk hfc))

private lemma bottExt_Bsum_newtonPowerSum_ne_zero (m N : ℕ) (V₀ : buStage N)
    (p' : Ω^ (Fin (2 * m + 2)) (buStage N) V₀)
    (hp' : newtonPowerSum (GenLoop.toSphere p') (m + 1) ≠ 0)
    (L₀ : buStage 1) (q' : Ω^ (Fin 2) (buStage 1) L₀)
    (hq' : newtonPowerSum (GenLoop.toSphere q') 1 ≠ 0) :
    let S1 := sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 3))) 1
    let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let M := 2 * N * 2
    let pS : C(S1 × S2, buStage N) := (GenLoop.toSphere p').comp ContinuousMap.fst
    let qS : C(S1 × S2, buStage 1) := (GenLoop.toSphere q').comp ContinuousMap.snd
    let cV : C(S1 × S2, buStage N) := ContinuousMap.const (S1 × S2) V₀
    let cL : C(S1 × S2, buStage 1) := ContinuousMap.const (S1 × S2) L₀
    let bA : C(S1 × S2, finiteGrassmannian ℂ (N * 1) M) :=
      ⟨fun x ↦ tensorGrassmann (pS x) (qS x),
        (continuous_tensorGrassmann _ _ _ _).comp (pS.continuous.prodMk qS.continuous)⟩
    let bB : C(S1 × S2, finiteGrassmannian ℂ (N * 1) M) :=
      ContinuousMap.const (S1 × S2) (tensorGrassmann V₀ L₀)
    let bC : C(S1 × S2, finiteGrassmannian ℂ (M - N * 1) M) :=
      ⟨fun x ↦ orthoComplement (tensorGrassmann (pS x) (cL x)),
        (continuous_orthoComplement _ _).comp
          ((continuous_tensorGrassmann _ _ _ _).comp (pS.continuous.prodMk cL.continuous))⟩
    let bD : C(S1 × S2, finiteGrassmannian ℂ (M - N * 1) M) :=
      ⟨fun x ↦ orthoComplement (tensorGrassmann (cV x) (qS x)),
        (continuous_orthoComplement _ _).comp
          ((continuous_tensorGrassmann _ _ _ _).comp (cV.continuous.prodMk qS.continuous))⟩
    let bAB : C(S1 × S2, finiteGrassmannian ℂ (N * 1 + N * 1) (M + M)) :=
      ⟨fun x ↦ blockSum (bA x) (bB x),
        (continuous_blockSum (𝕜 := ℂ)).comp (bA.continuous.prodMk bB.continuous)⟩
    let bCD : C(S1 × S2, finiteGrassmannian ℂ ((M - N * 1) + (M - N * 1)) (M + M)) :=
      ⟨fun x ↦ blockSum (bC x) (bD x),
        (continuous_blockSum (𝕜 := ℂ)).comp (bC.continuous.prodMk bD.continuous)⟩
    let Bsum : C(S1 × S2, finiteGrassmannian ℂ
        ((N * 1 + N * 1) + ((M - N * 1) + (M - N * 1))) ((M + M) + (M + M))) :=
      ⟨fun x ↦ blockSum (bAB x) (bCD x),
        (continuous_blockSum (𝕜 := ℂ)).comp (bAB.continuous.prodMk bCD.continuous)⟩
    newtonPowerSum Bsum (m + 2) ≠ 0 := by
  intro S1 S2 M pS qS cV cL bA bB bC bD bAB bCD Bsum
  let gB : finiteGrassmannian ℂ (N * 1) M := tensorGrassmann V₀ L₀
  have hBsum_eq : evenHomog (m + 2) (newtonPowerSum Bsum (m + 2)) =
      ((m + 2 : ℕ) : ℤ) •
        (evenHomog (m + 1) (newtonPowerSum pS (m + 1)) * evenHomog 1 (newtonPowerSum qS 1)) := by
    have hAdd : newtonPowerSum Bsum (m + 2) =
        newtonPowerSum bA (m + 2) + newtonPowerSum bB (m + 2) +
          (newtonPowerSum bC (m + 2) + newtonPowerSum bD (m + 2)) := by
      rw [newtonPowerSum_blockSum bAB bCD (by omega), newtonPowerSum_blockSum bA bB (by omega),
        newtonPowerSum_blockSum bC bD (by omega)]
    have hAddEv : evenHomog (m + 2) (newtonPowerSum Bsum (m + 2)) =
        evenHomog (m + 2) (newtonPowerSum bA (m + 2)) +
          evenHomog (m + 2) (newtonPowerSum bB (m + 2)) +
          (evenHomog (m + 2) (newtonPowerSum bC (m + 2)) +
            evenHomog (m + 2) (newtonPowerSum bD (m + 2))) := by
      simp only [hAdd, evenHomog_add]
    have hB0 : evenHomog (m + 2) (newtonPowerSum bB (m + 2)) = 0 := by
      rw [newtonPowerSum_const gB (by omega), evenHomog_zero]
    rw [hAddEv, hB0, add_zero]
    have hC_neg : evenHomog (m + 2) (newtonPowerSum bC (m + 2)) =
        -evenHomog (m + 2) (newtonPowerSum ⟨fun x ↦ tensorGrassmann (pS x) (cL x),
          (continuous_tensorGrassmann _ _ _ _).comp
            (pS.continuous.prodMk cL.continuous)⟩ (m + 2)) := by
      have h1 : newtonPowerSum bC (m + 2) =
          -newtonPowerSum ⟨fun x ↦ tensorGrassmann (pS x) (cL x),
            (continuous_tensorGrassmann _ _ _ _).comp
              (pS.continuous.prodMk cL.continuous)⟩ (m + 2) :=
        newtonPowerSum_orthoComplement ⟨fun x ↦ tensorGrassmann (pS x) (cL x),
          (continuous_tensorGrassmann _ _ _ _).comp
            (pS.continuous.prodMk cL.continuous)⟩ (by omega : 1 ≤ m + 2)
      rw [h1, evenHomog_neg]
    have hD_neg : evenHomog (m + 2) (newtonPowerSum bD (m + 2)) =
        -evenHomog (m + 2) (newtonPowerSum ⟨fun x ↦ tensorGrassmann (cV x) (qS x),
          (continuous_tensorGrassmann _ _ _ _).comp
            (cV.continuous.prodMk qS.continuous)⟩ (m + 2)) := by
      have h1 : newtonPowerSum bD (m + 2) =
          -newtonPowerSum ⟨fun x ↦ tensorGrassmann (cV x) (qS x),
            (continuous_tensorGrassmann _ _ _ _).comp
              (cV.continuous.prodMk qS.continuous)⟩ (m + 2) :=
        newtonPowerSum_orthoComplement ⟨fun x ↦ tensorGrassmann (cV x) (qS x),
          (continuous_tensorGrassmann _ _ _ _).comp
            (cV.continuous.prodMk qS.continuous)⟩ (by omega : 1 ≤ m + 2)
      rw [h1, evenHomog_neg]
    rw [hC_neg, hD_neg]
    rw [evenHomog_newtonPowerSum_tensorGrassmann pS qS (by omega),
      evenHomog_newtonPowerSum_tensorGrassmann pS cL (by omega),
      evenHomog_newtonPowerSum_tensorGrassmann cV qS (by omega)]
    have hCL0 (j : ℕ) (hj : 1 ≤ j) : evenHomog j (newtonPowerSum cL j) = 0 := by
      rw [newtonPowerSum_const L₀ hj, evenHomog_zero]
    have hCV0 (j : ℕ) (hj : 1 ≤ j) : evenHomog j (newtonPowerSum cV j) = 0 := by
      rw [newtonPowerSum_const V₀ hj, evenHomog_zero]
    have hSumCL : ∑ j ∈ Finset.Ioo 0 (m + 2), ((m + 2).choose j : ℤ) •
        (evenHomog j (newtonPowerSum pS j) *
          evenHomog (m + 2 - j) (newtonPowerSum cL (m + 2 - j))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have ⟨_, hlt⟩ := Finset.mem_Ioo.mp hj
        rw [hCL0 (m + 2 - j) (by omega), mul_zero, smul_zero]
    have hSumCV : ∑ j ∈ Finset.Ioo 0 (m + 2), ((m + 2).choose j : ℤ) •
        (evenHomog j (newtonPowerSum cV j) *
          evenHomog (m + 2 - j) (newtonPowerSum qS (m + 2 - j))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have ⟨hpos, _⟩ := Finset.mem_Ioo.mp hj
        rw [hCV0 j (by omega), zero_mul, smul_zero]
    rw [hCL0 (m + 2) (by omega), hCV0 (m + 2) (by omega), hSumCL, hSumCV]
    simp only [smul_zero, add_zero, zero_add, Nat.cast_one]
    have hCancel :
        ((1 : ℤ) • evenHomog (m + 2) (newtonPowerSum pS (m + 2)) +
          (N : ℤ) • evenHomog (m + 2) (newtonPowerSum qS (m + 2)) +
          ∑ j ∈ Finset.Ioo 0 (m + 2), ((m + 2).choose j : ℤ) •
            (evenHomog j (newtonPowerSum pS j) *
              evenHomog (m + 2 - j) (newtonPowerSum qS (m + 2 - j)))) +
        (-((1 : ℤ) • evenHomog (m + 2) (newtonPowerSum pS (m + 2))) +
          -((N : ℤ) • evenHomog (m + 2) (newtonPowerSum qS (m + 2)))) =
        ∑ j ∈ Finset.Ioo 0 (m + 2), ((m + 2).choose j : ℤ) •
          (evenHomog j (newtonPowerSum pS j) *
            evenHomog (m + 2 - j) (newtonPowerSum qS (m + 2 - j))) := by abel
    rw [hCancel]
    rw [Finset.sum_eq_single (m + 1)]
    · rw [show m + 2 - (m + 1) = 1 by omega, Nat.choose_succ_self_right]
    · intro j hj hne
      have ⟨_, hlt⟩ := Finset.mem_Ioo.mp hj
      have hZeroS2 : IsZero ((TopCat.of S2).singularCohomology mZ ℤ mZ (2 * (m + 2 - j))) := by
        let e2 : TopCat.of S2 ≅ TopCat.sphere.{0} 2 := TopCat.isoOfHomeo Homeomorph.ulift.symm
        have _ : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e2.hom
            (2 * (m + 2 - j))) :=
          TopCat.isIso_singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            e2.hom e2.inv (by rw [e2.hom_inv_id]; exact ContinuousMap.Homotopy.refl _)
            (by rw [e2.inv_hom_id]; exact ContinuousMap.Homotopy.refl _) _
        exact (TauCeti.isZero_singularCohomology_topCatSphere_of_ne ℤ mZ 2
          (2 * (m + 2 - j) - 1) (by omega)).of_iso (by
            convert (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e2.hom
              (2 * (m + 2 - j)))).symm using 2; omega)
      have hq0 : newtonPowerSum (GenLoop.toSphere q') (m + 2 - j) = 0 :=
        (ModuleCat.subsingleton_of_isZero hZeroS2).elim _ _
      have hqS0 : newtonPowerSum qS (m + 2 - j) = 0 := by
        rw [show qS = (GenLoop.toSphere q').comp ContinuousMap.snd from rfl,
          newtonPowerSum_comp, hq0, map_zero]
      have hqEv : evenHomog (m + 2 - j) (newtonPowerSum qS (m + 2 - j)) = 0 := by
        rw [hqS0, evenHomog_zero]
      rw [hqEv, mul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) h
  intro h0
  have hE0' : evenHomog (m + 2) (newtonPowerSum Bsum (m + 2)) = 0 := by
    rw [h0, evenHomog_zero]
  rw [hBsum_eq] at hE0'
  let TS1 := TopCat.sphere.{0} (2 * m + 2)
  let TS2 := TopCat.sphere.{0} 2
  let e1 : TS1 ≅ TopCat.of S1 := TopCat.isoOfHomeo Homeomorph.ulift
  let e2 : TS2 ≅ TopCat.of S2 := TopCat.isoOfHomeo Homeomorph.ulift
  let eProd : TS1 ⊗ TS2 ⟶ TopCat.of (S1 × S2) :=
    TopCat.ofHom ⟨fun p ↦ (e1.hom p.1, e2.hom p.2),
      (e1.hom.hom.continuous.comp continuous_fst).prodMk
        (e2.hom.hom.continuous.comp continuous_snd)⟩
  have hMap0 := congrArg (fun w : (TopCat.of (S1 × S2)).EvenSingularCohomologyRing ℤ ↦
    (TopCat.evenSingularCohomologyRingMap ℤ eProd w) (m + 2)) hE0'
  rw [map_zero, DirectSum.zero_apply, map_zsmul, map_mul] at hMap0
  let α1 : TS1.singularCohomology mZ ℤ mZ (2 * m + 2) :=
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e1.hom (2 * m + 2)
      (newtonPowerSum (GenLoop.toSphere p') (m + 1))
  let α2 : TS2.singularCohomology mZ ℤ mZ 2 :=
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e2.hom 2
      (newtonPowerSum (GenLoop.toSphere q') 1)
  have hα1_ne : α1 ≠ 0 := by
    intro h; apply hp'
    have h' := congrArg (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e1.inv
      (2 * m + 2)) h
    rw [map_zero, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      e1.inv_hom_id, TopCat.singularCohomologyMap_id] at h'
    exact h'
  have hα2_ne : α2 ≠ 0 := by
    intro h; apply hq'
    have h' := congrArg (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) e2.inv 2) h
    rw [map_zero, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      e2.inv_hom_id, TopCat.singularCohomologyMap_id] at h'
    exact h'
  let eqv1 := TauCeti.singularCohomologyTopCatSphereEquiv ℤ mZ (2 * m + 1)
  let k1 : ℤ := eqv1 α1
  have hk1_ne : k1 ≠ 0 := fun h ↦ hα1_ne (eqv1.injective (h.trans (map_zero eqv1).symm))
  have hα1_eq : α1 = k1 • (eqv1.symm (1 : ℤ)) := by
    apply eqv1.injective; simp [k1]
  let spEqv := TopCat.singularCohomologySphereProdEquiv (k := ℤ) TS2 (2 * m + 1) 2 (2 * m + 4)
    (by omega)
  have hCup : ((TopCat.evenSingularCohomologyRingMap ℤ eProd
        (evenHomog (m + 1) (newtonPowerSum pS (m + 1)))) *
      (TopCat.evenSingularCohomologyRingMap ℤ eProd
        (evenHomog 1 (newtonPowerSum qS 1)))) (m + 2) =
      k1 • spEqv (0, α2) := by
    rw [evenSingularCohomologyRingMap_evenHomog,
      TopCat.evenSingularCohomologyRingMap_of, TopCat.evenSingularCohomologyRing_of_mul_of,
      DirectSum.of_eq_same]
    have hp1 : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) eProd (2 * (m + 1)) (newtonPowerSum pS (m + 1)) =
        TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
          (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.fst TS1 TS2) (2 * m + 2) α1 := by
      have hfEq : eProd ≫ TopCat.ofHom (ContinuousMap.fst : C(S1 × S2, S1)) =
          CartesianMonoidalCategory.fst TS1 TS2 ≫ e1.hom := rfl
      rw [show pS = (GenLoop.toSphere p').comp ContinuousMap.fst from rfl,
        newtonPowerSum_comp, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
      exact congrArg (fun f ↦ TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f
        (2 * m + 2) (newtonPowerSum (GenLoop.toSphere p') (m + 1))) hfEq
    have hq1 : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) eProd (2 * 1) (newtonPowerSum qS 1) =
        TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
          (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd TS1 TS2) 2 α2 := by
      have hgEq : eProd ≫ TopCat.ofHom (ContinuousMap.snd : C(S1 × S2, S2)) =
          CartesianMonoidalCategory.snd TS1 TS2 ≫ e2.hom := rfl
      rw [show qS = (GenLoop.toSphere q').comp ContinuousMap.snd from rfl,
        newtonPowerSum_comp, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
      exact congrArg (fun f ↦ TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f 2
        (newtonPowerSum (GenLoop.toSphere q') 1)) hgEq
    change ((TS1 ⊗ TS2).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom (2 * (m + 1)) (2 * 1) (2 * (m + 1 + 1))
        (by omega))
        (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
          (M := 𝟙_ (ModuleCat.{0} ℤ)) eProd (2 * (m + 1)) (newtonPowerSum pS (m + 1)))
        (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
          (M := 𝟙_ (ModuleCat.{0} ℤ)) eProd (2 * 1) (newtonPowerSum qS 1)) =
      k1 • spEqv (0, α2)
    rw [hp1, hq1, hα1_eq, map_zsmul, map_zsmul]
    change k1 • _ = k1 • spEqv (0, α2)
    congr 1
    simp only [spEqv, TopCat.singularCohomologySphereProdEquiv_apply, map_zero, zero_add]
    rfl
  have hZ0 : (((m + 2 : ℕ) : ℤ) * k1) • spEqv (0, α2) = 0 := by
    have h1 : (((m + 2 : ℕ) : ℤ) • (k1 • spEqv (0, α2))) = 0 := by
      rw [← hCup]; exact hMap0
    rwa [smul_smul] at h1
  have hα2_mul0 : (((m + 2 : ℕ) : ℤ) * k1) • α2 = 0 := by
    have h0' : spEqv ((((m + 2 : ℕ) : ℤ) * k1) • (0, α2)) = 0 := by
      rw [map_zsmul]; exact hZ0
    exact congrArg Prod.snd (spEqv.injective (h0'.trans (map_zero spEqv).symm))
  let eqv2 := TauCeti.singularCohomologyTopCatSphereEquiv ℤ mZ 1
  have hInt0 : (((m + 2 : ℕ) : ℤ) * k1) * eqv2 α2 = 0 := by
    have h0' := congrArg eqv2 hα2_mul0
    rw [map_zsmul, map_zero, zsmul_eq_mul] at h0'
    exact h0'
  have hc_ne : ((m + 2 : ℕ) : ℤ) * k1 ≠ 0 := mul_ne_zero (by positivity) hk1_ne
  have hEq2 : eqv2 α2 = 0 := (mul_eq_zero.mp hInt0).resolve_left hc_ne
  exact hα2_ne (eqv2.injective (hEq2.trans (map_zero eqv2).symm))

/-- **Inductive Step (`m → m + 1`)**: given sphere bundles on `S^{2m+2}` and `S²` with nonzero
`s_{m+1}` and `s_1`, the `4 × 2` orthogonal-rotation external product produces a sphere bundle on
`S^{2m+4}` with nonzero `s_{m+2}`. -/
private lemma exists_sphere_bundle_succ (m N : ℕ) (V₀ : buStage N)
    (p : Ω^ (Fin (2 * m + 2)) (buStage N) V₀)
    (hp : newtonPowerSum (GenLoop.toSphere p) (m + 1) ≠ 0)
    (L₀ : buStage 1) (q : Ω^ (Fin 2) (buStage 1) L₀)
    (hq : newtonPowerSum (GenLoop.toSphere q) 1 ≠ 0) :
    ∃ (N' : ℕ) (W₀ : buStage N') (r : Ω^ (Fin (2 * m + 4)) (buStage N') W₀),
      newtonPowerSum (GenLoop.toSphere r) (m + 2) ≠ 0 := by
  let p' := collarRescale p
  let q' := collarRescale q
  have hp' : newtonPowerSum (GenLoop.toSphere p') (m + 1) ≠ 0 := by
    obtain ⟨H⟩ := collarRescale_homotopic p
    have hEq : newtonPowerSum (GenLoop.toSphere p') (m + 1) =
        newtonPowerSum (GenLoop.toSphere p) (m + 1) := by
      have h1 : GenLoop.toSphere p' = (ContinuousMap.id (buStage N)).comp (GenLoop.toSphere p') :=
        rfl
      have h2 : GenLoop.toSphere p = (ContinuousMap.id (buStage N)).comp (GenLoop.toSphere p) :=
        rfl
      rw [h1, h2, newtonPowerSum_comp, newtonPowerSum_comp]
      exact ConcreteCategory.congr_hom
        (TopCat.Homotopy.congr_singularCohomologyMap (H := H.symm) mZ ℤ mZ (2 * (m + 1))) _
    rwa [hEq]
  have hq' : newtonPowerSum (GenLoop.toSphere q') 1 ≠ 0 := by
    obtain ⟨H⟩ := collarRescale_homotopic q
    have hEq : newtonPowerSum (GenLoop.toSphere q') 1 =
        newtonPowerSum (GenLoop.toSphere q) 1 := by
      have h1 : GenLoop.toSphere q' = (ContinuousMap.id (buStage 1)).comp (GenLoop.toSphere q') :=
        rfl
      have h2 : GenLoop.toSphere q = (ContinuousMap.id (buStage 1)).comp (GenLoop.toSphere q) :=
        rfl
      rw [h1, h2, newtonPowerSum_comp, newtonPowerSum_comp]
      exact ConcreteCategory.congr_hom
        (TopCat.Homotopy.congr_singularCohomologyMap (H := H.symm) mZ ℤ mZ (2 * 1)) _
    rwa [hEq]
  -- Collar parameters on `I^{2m+2} × I²`.
  let C1 := I^(Fin (2 * m + 2))
  let C2 := I^(Fin 2)
  let t1 : C1 → ℝ := fun u ↦ max 0 (2 * cubeRadius u - 1)
  let t2 : C2 → ℝ := fun v ↦ max 0 (2 * cubeRadius v - 1)
  have ht1_cont : Continuous t1 :=
    continuous_const.max ((continuous_const.mul continuous_cubeRadius).sub continuous_const)
  have ht2_cont : Continuous t2 :=
    continuous_const.max ((continuous_const.mul continuous_cubeRadius).sub continuous_const)
  have hp'_collar : ∀ u : C1, 0 < t1 u → p' u = V₀ := fun u hu ↦ by
    have hrad : (1 / 2 : ℝ) ≤ cubeRadius u := by
      have : 0 < 2 * cubeRadius u - 1 := by
        by_contra hle; push Not at hle
        rw [show t1 u = 0 from max_eq_left hle] at hu; exact lt_irrefl 0 hu
      linarith
    exact p.2 _ (cubeScale_two_mem_boundary hrad)
  have hq'_collar : ∀ v : C2, 0 < t2 v → q' v = L₀ := fun v hv ↦ by
    have hrad : (1 / 2 : ℝ) ≤ cubeRadius v := by
      have : 0 < 2 * cubeRadius v - 1 := by
        by_contra hle; push Not at hle
        rw [show t2 v = 0 from max_eq_left hle] at hv; exact lt_irrefl 0 hv
      linarith
    exact q.2 _ (cubeScale_two_mem_boundary hrad)
  -- Four subspaces inside `ℂ^{4N}` (`M = 2 * N * 2`).
  let M := 2 * N * 2
  have hM : 4 * M = 2 * (8 * N) := by omega
  let eAmb : EuclideanSpace ℂ (Fin (4 * M)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 * (8 * N))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr hM)
  let gA (u : C1) (v : C2) : finiteGrassmannian ℂ (N * 1) M :=
    tensorGrassmann (p' u) (q' v)
  let gB : finiteGrassmannian ℂ (N * 1) M := tensorGrassmann V₀ L₀
  let gC (u : C1) : finiteGrassmannian ℂ (M - N * 1) M :=
    orthoComplement (tensorGrassmann (p' u) L₀)
  let gD (v : C2) : finiteGrassmannian ℂ (M - N * 1) M :=
    orthoComplement (tensorGrassmann V₀ (q' v))
  let S4 (u : C1) (v : C2) :
      Submodule ℂ (EuclideanSpace ℂ (Fin (4 * M))) :=
    fourBlockSubspace (gA u v).toEuclidean gB.toEuclidean (gC u).toEuclidean (gD v).toEuclidean
  let rotAt (s : I) (u : C1) (v : C2) :
      EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
    blockRotCLM M (rotX ((s : ℝ) * t1 u) ((s : ℝ) * t2 v))
      (rotY ((s : ℝ) * t1 u) ((s : ℝ) * t2 v))
      (rotCos ((s : ℝ) * t1 u) ((s : ℝ) * t2 v))
  have hIso (s : I) (u : C1) (v : C2) :
      ∀ a ∈ S4 u v, ∀ b ∈ S4 u v, ⟪rotAt s u v a, rotAt s u v b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro a ha b hb
    refine blockRotCLM_inner_eq (rotX_sq_add_rotY_sq_add_rotCos_sq _ _) ?_ ?_ ha hb
    · intro hx
      have ht2_pos : 0 < t2 v := by
        by_contra hle; push Not at hle
        have h0 : t2 v = 0 := le_antisymm hle (le_max_left _ _)
        exact hx (by rw [h0, mul_zero]; exact rotX_eq_zero_of_snd_zero _)
      have hqv : q' v = L₀ := hq'_collar v ht2_pos
      refine ⟨fun a ha c hc ↦ ?_, fun b hb d hd ↦ ?_⟩
      · have hc' : c ∈ (tensorGrassmann (p' u) L₀).toEuclideanᗮ := by
          simpa [gC, toEuclidean_orthoComplement] using hc
        have ha' : a ∈ (tensorGrassmann (p' u) L₀).toEuclidean := by simpa [gA, hqv] using ha
        exact (Submodule.mem_orthogonal _ _).mp hc' a ha'
      · have hd' : d ∈ (tensorGrassmann V₀ L₀).toEuclideanᗮ := by
          simpa [gD, hqv, toEuclidean_orthoComplement] using hd
        exact (Submodule.mem_orthogonal _ _).mp hd' b hb
    · intro hy
      have ht1_pos : 0 < t1 u := by
        by_contra hle; push Not at hle
        have h0 : t1 u = 0 := le_antisymm hle (le_max_left _ _)
        exact hy (by rw [h0, mul_zero]; exact rotY_eq_zero_of_fst_zero _)
      have hpu : p' u = V₀ := hp'_collar u ht1_pos
      refine ⟨fun a ha d hd ↦ ?_, fun b hb c hc ↦ ?_⟩
      · have hd' : d ∈ (tensorGrassmann V₀ (q' v)).toEuclideanᗮ := by
          simpa [gD, toEuclidean_orthoComplement] using hd
        have ha' : a ∈ (tensorGrassmann V₀ (q' v)).toEuclidean := by simpa [gA, hpu] using ha
        exact (Submodule.mem_orthogonal _ _).mp hd' a ha'
      · have hc' : c ∈ (tensorGrassmann V₀ L₀).toEuclideanᗮ := by
          simpa [gC, hpu, toEuclidean_orthoComplement] using hc
        exact (Submodule.mem_orthogonal _ _).mp hc' b hb
  have hDim (s : I) (u : C1) (v : C2) :
      finrank ℂ (((S4 u v).map (rotAt s u v).toLinearMap).map
        (eAmb.toLinearEquiv.toLinearMap)) = 8 * N := by
    rw [LinearEquiv.finrank_map_eq]
    have hInj : Function.Injective ((rotAt s u v).toLinearMap.domRestrict (S4 u v)) := by
      intro a b hab
      have h0 : rotAt s u v (a.1 - b.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hab
      have hn : ⟪a.1 - b.1, a.1 - b.1⟫_ℂ = 0 := by
        rw [← hIso s u v (a.1 - b.1) (Submodule.sub_mem _ a.2 b.2)
          (a.1 - b.1) (Submodule.sub_mem _ a.2 b.2), h0, inner_zero_left]
      exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hn))
    have hRange : (S4 u v).map (rotAt s u v).toLinearMap =
        LinearMap.range ((rotAt s u v).toLinearMap.domRestrict (S4 u v)) := by
      ext w; simp [Submodule.mem_map]
    rw [hRange, LinearMap.finrank_range_of_inj hInj, finrank_fourBlockSubspace,
      finrank_toEuclidean (gA u v), finrank_toEuclidean gB,
      finrank_toEuclidean (gC u), finrank_toEuclidean (gD v)]
    omega
  -- Define the `buStage (8 * N)`-valued homotopy `Hraw (s, u, v)`.
  let Hraw (qpt : I × C1 × C2) : buStage (8 * N) :=
    ⟨(((S4 qpt.2.1 qpt.2.2).map (rotAt qpt.1 qpt.2.1 qpt.2.2).toLinearMap).map
        eAmb.toLinearEquiv.toLinearMap).map (WithLp.linearEquiv 2 ℂ _).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq]; exact hDim qpt.1 qpt.2.1 qpt.2.2⟩
  have hHraw_toEuc (qpt : I × C1 × C2) :
      (Hraw qpt).toEuclidean =
        ((S4 qpt.2.1 qpt.2.2).map (rotAt qpt.1 qpt.2.1 qpt.2.2).toLinearMap).map
          eAmb.toLinearEquiv.toLinearMap := by
    ext x; simp only [finiteGrassmannian.mem_toEuclidean, Hraw, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ (WithLp.ofLp_injective (p := 2) hxy) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hHraw_cont : Continuous Hraw := by
    refine (isClosedEmbedding_starProjection_toEuclidean (8 * N) (2 * (8 * N)))
        |>.continuous_iff.mpr ?_
    let Tfun (qpt : I × C1 × C2) :
        EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ] EuclideanSpace ℂ (Fin (4 * M)) :=
      (rotAt qpt.1 qpt.2.1 qpt.2.2).comp (S4 qpt.2.1 qpt.2.2).starProjection
    have hT_cont : Continuous Tfun := by
      have hst1 : Continuous (fun qpt : I × C1 × C2 ↦ (qpt.1 : ℝ) * t1 qpt.2.1) :=
        (continuous_subtype_val.comp continuous_fst).mul
          (ht1_cont.comp (continuous_fst.comp continuous_snd))
      have hst2 : Continuous (fun qpt : I × C1 × C2 ↦ (qpt.1 : ℝ) * t2 qpt.2.2) :=
        (continuous_subtype_val.comp continuous_fst).mul
          (ht2_cont.comp (continuous_snd.comp continuous_snd))
      have hP : Continuous (fun qpt : I × C1 × C2 ↦ (S4 qpt.2.1 qpt.2.2).starProjection) := by
        have hEq : (fun qpt : I × C1 × C2 ↦ (S4 qpt.2.1 qpt.2.2).starProjection) =
            fun qpt ↦ fourBlockProj (gA qpt.2.1 qpt.2.2).toEuclidean.starProjection
              gB.toEuclidean.starProjection (gC qpt.2.1).toEuclidean.starProjection
              (gD qpt.2.2).toEuclidean.starProjection :=
          funext fun qpt ↦ fourBlockSubspace_starProjection _ _ _ _
        rw [hEq]
        have hA : Continuous (fun qpt : I × C1 × C2 ↦
            (gA qpt.2.1 qpt.2.2).toEuclidean.starProjection) :=
          continuous_starProjection_toEuclidean.comp
            ((continuous_tensorGrassmann N 1 (2 * N) 2).comp
              ((p'.1.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
                (q'.1.continuous.comp (continuous_snd.comp continuous_snd))))
        have hC : Continuous (fun qpt : I × C1 × C2 ↦
            (gC qpt.2.1).toEuclidean.starProjection) :=
          continuous_starProjection_toEuclidean.comp
            ((continuous_orthoComplement _ _).comp
              ((continuous_tensorGrassmann N 1 (2 * N) 2).comp
                ((p'.1.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
                  continuous_const)))
        have hD : Continuous (fun qpt : I × C1 × C2 ↦
            (gD qpt.2.2).toEuclidean.starProjection) :=
          continuous_starProjection_toEuclidean.comp
            ((continuous_orthoComplement _ _).comp
              ((continuous_tensorGrassmann N 1 (2 * N) 2).comp
                (continuous_const.prodMk
                  (q'.1.continuous.comp (continuous_snd.comp continuous_snd)))))
        exact continuous_fourBlockProj_comp M hA continuous_const hC hD
      have hRot : Continuous (fun qpt : I × C1 × C2 ↦ rotAt qpt.1 qpt.2.1 qpt.2.2) :=
        continuous_comp_triple (continuous_blockRotCLM M)
          (continuous_rotX.comp (hst1.prodMk hst2))
          (continuous_rotY.comp (hst1.prodMk hst2))
          (continuous_rotCos.comp (hst1.prodMk hst2))
      exact continuous_clm_comp hRot hP
    refine ((continuous_conj_adjoint_mul eAmb).comp hT_cont).congr fun qpt ↦ ?_
    change eAmb.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Tfun qpt).comp (ContinuousLinearMap.adjoint (Tfun qpt)) |>.comp
          eAmb.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      (Hraw qpt).toEuclidean.starProjection
    rw [hHraw_toEuc, ← starProjection_map_of_inner_eq _ _ (hIso qpt.1 qpt.2.1 qpt.2.2)]
    let U := (S4 qpt.2.1 qpt.2.2).map (rotAt qpt.1 qpt.2.1 qpt.2.2).toLinearMap
    apply ContinuousLinearMap.ext; intro w
    have hMem : eAmb (U.starProjection (eAmb.symm w)) ∈ U.map eAmb.toLinearEquiv.toLinearMap :=
      ⟨U.starProjection (eAmb.symm w), Submodule.starProjection_apply_mem U _, rfl⟩
    have hOrth : w - eAmb (U.starProjection (eAmb.symm w)) ∈
        (U.map eAmb.toLinearEquiv.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro x hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [show eAmb.toLinearEquiv.toLinearMap y = eAmb y from rfl,
        ← eAmb.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, map_sub]
      change ⟪y, eAmb.symm w - U.starProjection (eAmb.symm w)⟫_ℂ = 0
      exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) y hy
    exact (Submodule.eq_starProjection_of_mem_orthogonal' hMem hOrth (by
      change w = eAmb (U.starProjection (eAmb.symm w)) +
        (w - eAmb (U.starProjection (eAmb.symm w)))
      abel)).symm
  -- Constant boundary value at `s = 1` on `∂(I^{2m+2} × I²)`.
  let Sconst : Submodule ℂ (EuclideanSpace ℂ (Fin (4 * M))) :=
    fourBlockSubspace ⊤ ⊤ ⊥ ⊥
  let W₀ : buStage (8 * N) :=
    ⟨(Sconst.map eAmb.toLinearEquiv.toLinearMap).map (WithLp.linearEquiv 2 ℂ _).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, finrank_fourBlockSubspace]
      simp [M]; omega⟩
  have hHraw_bdry (u : C1) (v : C2)
      (hbd : u ∈ Cube.boundary (Fin (2 * m + 2)) ∨ v ∈ Cube.boundary (Fin 2)) :
      Hraw (1, u, v) = W₀ := by
    apply Subtype.ext
    have hcos : rotCos (t1 u) (t2 v) = 0 := by
      refine rotCos_eq_zero_of_one ?_
      rcases hbd with hu | hv
      · left; norm_num [t1, (cubeRadius_eq_one_iff u).mpr hu]
      · right; norm_num [t2, (cubeRadius_eq_one_iff v).mpr hv]
    have hSub : (S4 u v).map (rotAt 1 u v).toLinearMap ≤ Sconst := by
      rintro w ⟨z, _, rfl⟩
      refine ⟨(fourBlockIso M).symm (rotAt 1 u v z), ?_, LinearIsometryEquiv.apply_symm_apply _ _⟩
      have hR : (fourBlockIso M).symm (rotAt 1 u v z) =
          WithLp.toLp 2 ![(fourBlockIso M).symm z 0 +
            (rotX (t1 u) (t2 v) : ℂ) • (fourBlockIso M).symm z 2 +
            (rotY (t1 u) (t2 v) : ℂ) • (fourBlockIso M).symm z 3,
            (fourBlockIso M).symm z 1 -
            (rotY (t1 u) (t2 v) : ℂ) • (fourBlockIso M).symm z 2 +
            (rotX (t1 u) (t2 v) : ℂ) • (fourBlockIso M).symm z 3,
            (rotCos (t1 u) (t2 v) : ℂ) • (fourBlockIso M).symm z 2,
            (rotCos (t1 u) (t2 v) : ℂ) • (fourBlockIso M).symm z 3] := by
        change (fourBlockIso M).symm (fourBlockIso M _) = _
        rw [LinearIsometryEquiv.symm_apply_apply]
        simp [Icc.coe_one]
      rw [hR, hcos]; simp
    have hEqS : (S4 u v).map (rotAt 1 u v).toLinearMap = Sconst := by
      refine Submodule.eq_of_le_of_finrank_eq hSub ?_
      have h1 := hDim 1 u v
      rw [LinearEquiv.finrank_map_eq] at h1
      rw [h1, finrank_fourBlockSubspace]; simp [M]; omega
    change (((S4 u v).map (rotAt 1 u v).toLinearMap).map eAmb.toLinearEquiv.toLinearMap).map
        (WithLp.linearEquiv 2 ℂ _).toLinearMap =
      (Sconst.map eAmb.toLinearEquiv.toLinearMap).map (WithLp.linearEquiv 2 ℂ _).toLinearMap
    rw [hEqS]
  -- Assemble the `Ω^(Fin (2*m+4))` loop `r` from `Hraw (1, ·, ·)` via `I^{2m+4} ≃ₜ I^{2m+2} × I²`.
  let eIdx : Fin (2 * m + 2) ⊕ Fin 2 ≃ Fin (2 * m + 4) := finSumFinEquiv
  let splitCube : (I^(Fin (2 * m + 4))) ≃ₜ C1 × C2 :=
    { toFun := fun z ↦ (fun i ↦ z (eIdx (Sum.inl i)), fun j ↦ z (eIdx (Sum.inr j)))
      invFun := fun p k ↦ match eIdx.symm k with
        | Sum.inl i => p.1 i
        | Sum.inr j => p.2 j
      left_inv := fun z ↦ funext fun k ↦ by
        dsimp only
        have h1 : eIdx (eIdx.symm k) = k := eIdx.apply_symm_apply k
        cases h : eIdx.symm k with
        | inl i => rw [h] at h1; exact congrArg z h1
        | inr j => rw [h] at h1; exact congrArg z h1
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun i ↦ by simp) (funext fun j ↦ by simp)
      continuous_toFun := (continuous_pi fun i ↦ continuous_apply _).prodMk
        (continuous_pi fun j ↦ continuous_apply _)
      continuous_invFun := continuous_pi fun k ↦ by
        cases eIdx.symm k with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr j => exact (continuous_apply j).comp continuous_snd }
  have hBdry_split (z : I^(Fin (2 * m + 4))) (hz : z ∈ Cube.boundary (Fin (2 * m + 4))) :
      (splitCube z).1 ∈ Cube.boundary (Fin (2 * m + 2)) ∨
        (splitCube z).2 ∈ Cube.boundary (Fin 2) := by
    obtain ⟨k, hk⟩ := hz
    rcases h : eIdx.symm k with i | j
    · left; refine ⟨i, ?_⟩
      have hk' : eIdx (Sum.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
      simpa [splitCube, hk'] using hk
    · right; refine ⟨j, ?_⟩
      have hk' : eIdx (Sum.inr j) = k := by rw [← h, Equiv.apply_symm_apply]
      simpa [splitCube, hk'] using hk
  let r : Ω^ (Fin (2 * m + 4)) (buStage (8 * N)) W₀ :=
    ⟨⟨fun z ↦ Hraw (1, splitCube z),
        hHraw_cont.comp (continuous_const.prodMk splitCube.continuous)⟩,
      fun z hz ↦ hHraw_bdry (splitCube z).1 (splitCube z).2 (hBdry_split z hz)⟩
  refine ⟨8 * N, W₀, r, ?_⟩
  -- Factor `Hraw` through `S^{2m+2} × S²` to get a homotopy between `E_0` and `toSphere r ∘ smash`.
  let S1 := sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 3))) 1
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let Qmap : C(I × C1 × C2, I × S1 × S2) :=
    (ContinuousMap.id I).prodMap ((cubeToSphere (2 * m + 2)).prodMap (cubeToSphere 2))
  have hQquot : IsQuotientMap Qmap :=
    Qmap.continuous.isClosedMap.isQuotientMap Qmap.continuous
      (Function.surjective_id.prodMap
        ((cubeToSphere_surjective (2 * m + 2)).prodMap (cubeToSphere_surjective 2)))
  have hHraw_factors : ∀ a b, Qmap a = Qmap b → Hraw a = Hraw b := by
    rintro ⟨s, u, v⟩ ⟨s', u', v'⟩ hab
    have hs : s = s' := congrArg Prod.fst hab
    subst hs
    have hu : cubeToSphere (2 * m + 2) u = cubeToSphere (2 * m + 2) u' :=
      congrArg (fun p ↦ p.2.1) hab
    have hv : cubeToSphere 2 v = cubeToSphere 2 v' := congrArg (fun p ↦ p.2.2) hab
    rw [cubeToSphere_eq_cubeToSphere_iff] at hu hv
    have hp_eq : p' u = p' u' := by
      rcases hu with rfl | ⟨hu1, hu2⟩
      · rfl
      · exact (p'.2 u hu1).trans (p'.2 u' hu2).symm
    have hq_eq : q' v = q' v' := by
      rcases hv with rfl | ⟨hv1, hv2⟩
      · rfl
      · exact (q'.2 v hv1).trans (q'.2 v' hv2).symm
    have ht1_eq : t1 u = t1 u' := by
      rcases hu with rfl | ⟨hu1, hu2⟩
      · rfl
      · simp [t1, (cubeRadius_eq_one_iff u).mpr hu1, (cubeRadius_eq_one_iff u').mpr hu2]
    have ht2_eq : t2 v = t2 v' := by
      rcases hv with rfl | ⟨hv1, hv2⟩
      · rfl
      · simp [t2, (cubeRadius_eq_one_iff v).mpr hv1, (cubeRadius_eq_one_iff v').mpr hv2]
    have hS : S4 u v = S4 u' v' := by simp only [S4, gA, gC, gD, hp_eq, hq_eq]
    have hR : rotAt s u v = rotAt s u' v' := by simp only [rotAt, ht1_eq, ht2_eq]
    apply Subtype.ext; dsimp only [Hraw]
    rw [hS, hR]
  let HrawC : C(I × C1 × C2, buStage (8 * N)) := ⟨Hraw, hHraw_cont⟩
  let Hsph : C(I × S1 × S2, buStage (8 * N)) :=
    hQquot.lift HrawC fun _ _ h ↦ hHraw_factors _ _ h
  have hHsph_apply (s : I) (u : C1) (v : C2) :
      Hsph (s, cubeToSphere (2 * m + 2) u, cubeToSphere 2 v) = Hraw (s, u, v) :=
    ContinuousMap.congr_fun (hQquot.lift_comp HrawC fun _ _ h ↦ hHraw_factors _ _ h) (s, u, v)
  -- Define `smashMap : C(S1 × S2, S^{2m+4})` via quotient `cubeToSphere (2m+2) × cubeToSphere 2`.
  let Qprod : C(C1 × C2, S1 × S2) :=
    (cubeToSphere (2 * m + 2)).prodMap (cubeToSphere 2)
  have hQpQuot : IsQuotientMap Qprod :=
    Qprod.continuous.isClosedMap.isQuotientMap Qprod.continuous
      ((cubeToSphere_surjective (2 * m + 2)).prodMap (cubeToSphere_surjective 2))
  let smashRaw : C(C1 × C2,
      sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 5))) 1) :=
    (cubeToSphere (2 * m + 4)).comp ⟨splitCube.symm, splitCube.symm.continuous⟩
  have hSmash_factors : ∀ a b, Qprod a = Qprod b → smashRaw a = smashRaw b := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ hab
    have hu := cubeToSphere_eq_cubeToSphere_iff.mp (congrArg Prod.fst hab)
    have hv := cubeToSphere_eq_cubeToSphere_iff.mp (congrArg Prod.snd hab)
    rcases hu with rfl | ⟨hu1, hu2⟩
    · rcases hv with rfl | ⟨hv1, hv2⟩
      · rfl
      · have hb1 : splitCube.symm (u, v) ∈ Cube.boundary (Fin (2 * m + 4)) := by
          obtain ⟨j, hj⟩ := hv1
          refine ⟨eIdx (Sum.inr j), ?_⟩
          simpa [splitCube, eIdx] using hj
        have hb2 : splitCube.symm (u, v') ∈ Cube.boundary (Fin (2 * m + 4)) := by
          obtain ⟨j, hj⟩ := hv2
          refine ⟨eIdx (Sum.inr j), ?_⟩
          simpa [splitCube, eIdx] using hj
        exact (cubeToSphere_eq_sphereNorthPole_iff.mpr hb1).trans
          (cubeToSphere_eq_sphereNorthPole_iff.mpr hb2).symm
    · have hb1 : splitCube.symm (u, v) ∈ Cube.boundary (Fin (2 * m + 4)) := by
        obtain ⟨i, hi⟩ := hu1
        refine ⟨eIdx (Sum.inl i), ?_⟩
        simpa [splitCube, eIdx] using hi
      have hb2 : splitCube.symm (u', v') ∈ Cube.boundary (Fin (2 * m + 4)) := by
        obtain ⟨i, hi⟩ := hu2
        refine ⟨eIdx (Sum.inl i), ?_⟩
        simpa [splitCube, eIdx] using hi
      exact (cubeToSphere_eq_sphereNorthPole_iff.mpr hb1).trans
        (cubeToSphere_eq_sphereNorthPole_iff.mpr hb2).symm
  let smashMap : C(S1 × S2, sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 5))) 1) :=
    hQpQuot.lift smashRaw fun _ _ h ↦ hSmash_factors _ _ h
  -- Endpoints of `Hsph`: at `s = 1`, `Hsph (1, ·) = toSphere r ∘ smashMap`.
  let E0 : C(S1 × S2, buStage (8 * N)) :=
    ⟨fun x ↦ Hsph (0, x), Hsph.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let E1 : C(S1 × S2, buStage (8 * N)) := (GenLoop.toSphere r).comp smashMap
  have hE1 : ∀ x : S1 × S2, Hsph (1, x) = E1 x := fun x ↦ by
    obtain ⟨⟨u, v⟩, rfl⟩ :=
      ((cubeToSphere_surjective (2 * m + 2)).prodMap (cubeToSphere_surjective 2)) x
    dsimp only [Prod.map_apply]
    rw [hHsph_apply]
    change Hraw (1, u, v) = GenLoop.toSphere r (smashMap (Qprod (u, v)))
    rw [show smashMap (Qprod (u, v)) = smashRaw (u, v) from
      ContinuousMap.congr_fun (hQpQuot.lift_comp smashRaw fun _ _ h ↦ hSmash_factors _ _ h) (u, v)]
    change Hraw (1, u, v) = GenLoop.toSphere r (cubeToSphere (2 * m + 4) (splitCube.symm (u, v)))
    rw [GenLoop.toSphere_cubeToSphere]
    change Hraw (1, u, v) = Hraw (1, splitCube (splitCube.symm (u, v)))
    rw [Homeomorph.apply_symm_apply]
  have hHomot : E0.Homotopic E1 :=
    ⟨{ toContinuousMap := Hsph
       map_zero_left := fun _ ↦ rfl
       map_one_left := hE1 }⟩
  -- Compare `E0` with the explicit 4-fold `blockSum` bundle `Bsum` on `S1 × S2`.
  let pS : C(S1 × S2, buStage N) := (GenLoop.toSphere p').comp ContinuousMap.fst
  let qS : C(S1 × S2, buStage 1) := (GenLoop.toSphere q').comp ContinuousMap.snd
  let cV : C(S1 × S2, buStage N) := ContinuousMap.const (S1 × S2) V₀
  let cL : C(S1 × S2, buStage 1) := ContinuousMap.const (S1 × S2) L₀
  let bA : C(S1 × S2, finiteGrassmannian ℂ (N * 1) M) :=
    ⟨fun x ↦ tensorGrassmann (pS x) (qS x),
      (continuous_tensorGrassmann _ _ _ _).comp (pS.continuous.prodMk qS.continuous)⟩
  let bB : C(S1 × S2, finiteGrassmannian ℂ (N * 1) M) := ContinuousMap.const (S1 × S2) gB
  let bC : C(S1 × S2, finiteGrassmannian ℂ (M - N * 1) M) :=
    ⟨fun x ↦ orthoComplement (tensorGrassmann (pS x) (cL x)),
      (continuous_orthoComplement _ _).comp
        ((continuous_tensorGrassmann _ _ _ _).comp (pS.continuous.prodMk cL.continuous))⟩
  let bD : C(S1 × S2, finiteGrassmannian ℂ (M - N * 1) M) :=
    ⟨fun x ↦ orthoComplement (tensorGrassmann (cV x) (qS x)),
      (continuous_orthoComplement _ _).comp
        ((continuous_tensorGrassmann _ _ _ _).comp (cV.continuous.prodMk qS.continuous))⟩
  let bAB : C(S1 × S2, finiteGrassmannian ℂ (N * 1 + N * 1) (M + M)) :=
    ⟨fun x ↦ blockSum (bA x) (bB x),
      (continuous_blockSum (𝕜 := ℂ)).comp (bA.continuous.prodMk bB.continuous)⟩
  let bCD : C(S1 × S2, finiteGrassmannian ℂ ((M - N * 1) + (M - N * 1)) (M + M)) :=
    ⟨fun x ↦ blockSum (bC x) (bD x),
      (continuous_blockSum (𝕜 := ℂ)).comp (bC.continuous.prodMk bD.continuous)⟩
  let Bsum : C(S1 × S2, finiteGrassmannian ℂ
      ((N * 1 + N * 1) + ((M - N * 1) + (M - N * 1))) ((M + M) + (M + M))) :=
    ⟨fun x ↦ blockSum (bAB x) (bCD x),
      (continuous_blockSum (𝕜 := ℂ)).comp (bAB.continuous.prodMk bCD.continuous)⟩
  -- `E0` and `Bsum` have isomorphic fibers via a constant ambient coordinate permutation.
  have hE0_Bsum : newtonPowerSum E0 (m + 2) = newtonPowerSum Bsum (m + 2) := by
    let eFour : (Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M) ≃ Fin 4 × Fin M :=
      { toFun := fun
          | Sum.inl (Sum.inl i) => (0, i)
          | Sum.inl (Sum.inr i) => (1, i)
          | Sum.inr (Sum.inl i) => (2, i)
          | Sum.inr (Sum.inr i) => (3, i)
        invFun := fun p ↦ match p.1 with
          | ⟨0, _⟩ => Sum.inl (Sum.inl p.2)
          | ⟨1, _⟩ => Sum.inl (Sum.inr p.2)
          | ⟨2, _⟩ => Sum.inr (Sum.inl p.2)
          | ⟨3, _⟩ => Sum.inr (Sum.inr p.2)
        left_inv := fun s ↦ by rcases s with (i | i) | (i | i) <;> rfl
        right_inv := fun ⟨j, i⟩ ↦ by fin_cases j <;> rfl }
    let eCoord : Fin ((M + M) + (M + M)) ≃ Fin (2 * (8 * N)) :=
      finSumFinEquiv.symm.trans
        ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
          (eFour.trans ((fourCopyEquiv M).trans (finCongr hM))))
    have hChern (k : ℕ) : chernClass E0 k = chernClass Bsum k := by
      refine (chernClass_eq_of_coordEquiv (by omega :
          (N * 1 + N * 1) + ((M - N * 1) + (M - N * 1)) = 8 * N) Bsum E0 eCoord
          (fun x v ↦ ?_) k).symm
      obtain ⟨⟨u, w⟩, rfl⟩ :=
        ((cubeToSphere_surjective (2 * m + 2)).prodMap (cubeToSphere_surjective 2)) x
      have hRot0 : rotAt 0 u w = 1 := by
        simp [rotAt, rotX_eq_zero_of_snd_zero, rotY_eq_zero_of_fst_zero, rotCos_zero_zero]
      have hE0_mem : (fun j ↦ v (eCoord.symm j)) ∈ (E0 (cubeToSphere (2 * m + 2) u,
            cubeToSphere 2 w)).1 ↔
          (WithLp.toLp 2 fun j ↦ v (eCoord.symm j)) ∈ (Hraw (0, u, w)).toEuclidean := by
        have hEq : E0 (cubeToSphere (2 * m + 2) u, cubeToSphere 2 w) = Hraw (0, u, w) :=
          hHsph_apply 0 u w
        rw [hEq, finiteGrassmannian.mem_toEuclidean, WithLp.ofLp_toLp]
      dsimp only [Prod.map_apply]
      rw [hE0_mem, hHraw_toEuc, hRot0, show (1 : EuclideanSpace ℂ (Fin (4 * M)) →L[ℂ]
          EuclideanSpace ℂ (Fin (4 * M))).toLinearMap = LinearMap.id from rfl, Submodule.map_id]
      have hMapMem : ∀ (z : EuclideanSpace ℂ (Fin (2 * (8 * N)))),
          z ∈ (S4 u w).map eAmb.toLinearEquiv.toLinearMap ↔ eAmb.symm z ∈ S4 u w := fun z ↦ by
        simp only [Submodule.mem_map]
        exact ⟨fun ⟨y, hy, hyz⟩ ↦ by
            rw [← hyz]; change eAmb.symm (eAmb y) ∈ S4 u w
            rwa [LinearIsometryEquiv.symm_apply_apply],
          fun hz ↦ ⟨eAmb.symm z, hz, LinearIsometryEquiv.apply_symm_apply _ _⟩⟩
      rw [hMapMem]
      have hS4Mem : ∀ (z : EuclideanSpace ℂ (Fin (4 * M))),
          z ∈ S4 u w ↔
            (fun i : Fin M ↦ (fourBlockIso M).symm z 0 i) ∈ (gA u w).1 ∧
            (fun i : Fin M ↦ (fourBlockIso M).symm z 1 i) ∈ gB.1 ∧
            (fun i : Fin M ↦ (fourBlockIso M).symm z 2 i) ∈ (gC u).1 ∧
            (fun i : Fin M ↦ (fourBlockIso M).symm z 3 i) ∈ (gD w).1 := fun z ↦ by
        simp only [S4, mem_fourBlockSubspace, finiteGrassmannian.mem_toEuclidean]
      rw [hS4Mem]
      change v ∈ (blockSum (bAB (cubeToSphere (2 * m + 2) u, cubeToSphere 2 w))
          (bCD (cubeToSphere (2 * m + 2) u, cubeToSphere 2 w))).1 ↔ _
      rw [mem_blockSum]
      simp only [bAB, bCD, ContinuousMap.coe_mk]
      rw [mem_blockSum, mem_blockSum]
      have hpS : pS (cubeToSphere (2 * m + 2) u, cubeToSphere 2 w) = p' u := by
        simp [pS]
      have hqS : qS (cubeToSphere (2 * m + 2) u, cubeToSphere 2 w) = q' w := by
        simp [qS]
      simp only [bA, bB, bC, bD, cV, cL, ContinuousMap.coe_mk, ContinuousMap.const_apply,
        hpS, hqS]
      have hcoord (j : Fin 4) (i : Fin M) :
          (fourBlockIso M).symm (eAmb.symm (WithLp.toLp 2 fun l ↦ v (eCoord.symm l))) j i =
            v (eCoord.symm (finCongr hM (fourCopyEquiv M (j, i)))) := by
        rw [fourBlockIso_symm_apply]
        rfl
      have h0eq : (fun i : Fin M ↦ (fourBlockIso M).symm
            (eAmb.symm (WithLp.toLp 2 fun j ↦ v (eCoord.symm j))) 0 i) =
          fun i ↦ v (Fin.castAdd (M + M) (Fin.castAdd M i)) := by
        funext i; rw [hcoord]
        congr 1; simp [eCoord, eFour]
      have h1eq : (fun i : Fin M ↦ (fourBlockIso M).symm
            (eAmb.symm (WithLp.toLp 2 fun j ↦ v (eCoord.symm j))) 1 i) =
          fun i ↦ v (Fin.castAdd (M + M) (Fin.natAdd M i)) := by
        funext i; rw [hcoord]
        congr 1; simp [eCoord, eFour]
      have h2eq : (fun i : Fin M ↦ (fourBlockIso M).symm
            (eAmb.symm (WithLp.toLp 2 fun j ↦ v (eCoord.symm j))) 2 i) =
          fun i ↦ v (Fin.natAdd (M + M) (Fin.castAdd M i)) := by
        funext i; rw [hcoord]
        congr 1; simp [eCoord, eFour]
      have h3eq : (fun i : Fin M ↦ (fourBlockIso M).symm
            (eAmb.symm (WithLp.toLp 2 fun j ↦ v (eCoord.symm j))) 3 i) =
          fun i ↦ v (Fin.natAdd (M + M) (Fin.natAdd M i)) := by
        funext i; rw [hcoord]
        congr 1; simp [eCoord, eFour]
      rw [h0eq, h1eq, h2eq, h3eq]
      exact ⟨fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨h0, h1, h2, h3⟩,
        fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩⟩
    have hEv : evenHomog (m + 2) (newtonPowerSum E0 (m + 2)) =
        evenHomog (m + 2) (newtonPowerSum Bsum (m + 2)) := by
      rw [evenHomog_newtonPowerSum, evenHomog_newtonPowerSum]
      congr 2; funext k; rw [hChern k]
    simpa only [evenHomog_apply_same] using
      congrArg (fun w : (TopCat.of (S1 × S2)).EvenSingularCohomologyRing ℤ ↦ w (m + 2)) hEv
  have hBsum_ne : newtonPowerSum Bsum (m + 2) ≠ 0 :=
    bottExt_Bsum_newtonPowerSum_ne_zero m N V₀ p' hp' L₀ q' hq'
  -- Finally, `smashMap^* (s_{m+2}(toSphere r)) = s_{m+2}(E1) = s_{m+2}(E0) = s_{m+2}(Bsum) ≠ 0`.
  intro hzero
  apply hBsum_ne
  rw [← hE0_Bsum]
  have hHomEq : newtonPowerSum E0 (m + 2) = newtonPowerSum E1 (m + 2) := by
    obtain ⟨H⟩ := hHomot
    have h1 : E0 = (ContinuousMap.id (buStage (8 * N))).comp E0 := rfl
    have h2 : E1 = (ContinuousMap.id (buStage (8 * N))).comp E1 := rfl
    rw [h1, h2, newtonPowerSum_comp, newtonPowerSum_comp]
    exact ConcreteCategory.congr_hom
      (TopCat.Homotopy.congr_singularCohomologyMap (H := H) mZ ℤ mZ (2 * (m + 2))) _
  rw [hHomEq, show E1 = (GenLoop.toSphere r).comp smashMap from rfl, newtonPowerSum_comp, hzero,
    map_zero]

end BottExternalProduct

/-! ### 3. Main Theorems: Injectivity of `buNewtonEvalHom` and Endomorphism Identification -/

section MainTheorems

/-- **Existence of Sphere Bundles with Nonzero Newton Power Sum**: for EVERY `m : ℕ`, there exist
`N : ℕ`, `x₀ : buStage N`, and `p : Ω^(Fin (2*m+2)) (buStage N) x₀` with
`newtonPowerSum (GenLoop.toSphere p) (m + 1) ≠ 0` (`\label{thm:sct-bne-sphere}`). -/
theorem exists_sphere_bundle_newtonPowerSum_ne_zero (m : ℕ) :
    ∃ (N : ℕ) (x₀ : buStage N) (p : Ω^ (Fin (2 * m + 2)) (buStage N) x₀),
      newtonPowerSum (GenLoop.toSphere p) (m + 1) ≠ 0 := by
  induction m with
  | zero =>
    obtain ⟨L₀, q, hq⟩ := exists_sphere_bundle_base
    exact ⟨1, L₀, q, hq⟩
  | succ m ih =>
    obtain ⟨N, V₀, p, hp⟩ := ih
    obtain ⟨L₀, q, hq⟩ := exists_sphere_bundle_base
    exact exists_sphere_bundle_succ m N V₀ p hp L₀ q hq

/-- **Injectivity of `buNewtonEvalHom`**: for EVERY `m : ℕ`, the Hurewicz–Newton homomorphism
`buNewtonEvalHom m : Additive (π_{2m+2}(complexBU)) →+ ℤ` is injective
(`\label{thm:sct-bne-inj}`). -/
theorem injective_buNewtonEvalHom (m : ℕ) : Function.Injective (buNewtonEvalHom m) := by
  obtain ⟨N, x₀, p, hp⟩ := exists_sphere_bundle_newtonPowerSum_ne_zero m
  obtain ⟨a₀, ha₀⟩ := exists_buNewtonEvalHom_ne_zero_of_sphere m N x₀ p hp
  let e := homotopyGroupEvenComplexBUEquivInt m
  let h : ℤ →+ ℤ := (buNewtonEvalHom m).comp e.symm.toAddMonoidHom
  have hval (n : ℤ) : h n = n * h 1 := by
    have := map_zsmul h n (1 : ℤ)
    simpa [zsmul_eq_mul] using this
  have h1_ne : h 1 ≠ 0 := by
    intro h0; apply ha₀
    have h1 := hval (e a₀)
    rw [h0, mul_zero] at h1
    simpa [h] using h1
  have hInj : Function.Injective h := fun x y hxy ↦ by
    rw [hval x, hval y] at hxy; exact mul_right_cancel₀ h1_ne hxy
  intro x y hxy
  apply e.injective; apply hInj
  simpa [h] using hxy

/-- **Exact Endomorphism Identification on `π_{2m+2}(complexBU) ≃ ℤ`**: if a pointed continuous map
`φ : complexBU ⟶ complexBU` scales `buNewtonPowerSum (m + 1)` by `c m : ℤ` for every `m`, then
`φ_*` acts on `complexBUPiEquiv m` as exact multiplication by `c m`
(`\label{thm:sct-bne-end}`). -/
theorem complexBUPiEquiv_map_of_newtonPowerSum (φ : complexBU ⟶ complexBU)
    (hφ : φ complexBUBase = complexBUBase) (c : ℕ → ℤ)
    (hscale : ∀ m : ℕ, TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) φ (2 * (m + 1))
      (buNewtonPowerSum (m + 1)) = c m • buNewtonPowerSum (m + 1))
    (m : ℕ) (a : π_ (2 * m + 2) complexBU complexBUBase) :
    complexBUPiEquiv m (HomotopyGroup.map φ.hom hφ a) =
      Multiplicative.ofAdd (c m * Multiplicative.toAdd (complexBUPiEquiv m a)) := by
  have hEq : Additive.ofMul (HomotopyGroup.map φ.hom hφ a) = c m • Additive.ofMul a := by
    apply injective_buNewtonEvalHom m
    rw [buNewtonEvalHom_map φ hφ m (c m) (hscale m) a, map_zsmul]
    simp
  let e := homotopyGroupEvenComplexBUEquivInt m
  have hE := congrArg e hEq
  rw [map_zsmul, zsmul_eq_mul] at hE
  change Multiplicative.ofAdd (e (Additive.ofMul (HomotopyGroup.map φ.hom hφ a))) =
    Multiplicative.ofAdd (c m * e (Additive.ofMul a))
  exact congrArg Multiplicative.ofAdd hE

/-- **Adams Homotopy Fiber Corollary on True `BU`**: any pointed continuous map
`φ : complexBU ⟶ complexBU` scaling `buNewtonPowerSum (m + 1)` by `q^{m+1} - 1` (`q ≥ 2`) has
true mapping-path fiber `MappingPathFiber φ` with `π_{2i-2} = 0` and
`π_{2i-3} ≃* Multiplicative (ZMod (q^{i-1} - 1))` for all `i ≥ 2`
(`\label{cor:sct-bne-adams-fiber}`). -/
theorem complexBU_adams_fiber_of_newtonPowerSum (φ : complexBU ⟶ complexBU)
    (hφ : φ complexBUBase = complexBUBase) {q : ℕ} (hq : 2 ≤ q)
    (hscale : ∀ m : ℕ, TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) φ (2 * (m + 1))
      (buNewtonPowerSum (m + 1)) = ((q : ℤ) ^ (m + 1) - 1) • buNewtonPowerSum (m + 1))
    {i : ℕ} (hi : 2 ≤ i) :
    let F := TopCat.of (MappingPathFiber φ.hom (φ complexBUBase))
    let f₀ : F := (TopCat.Hom.homotopyFiberBasepoint φ complexBUBase).1
    Subsingleton (π_ (2 * i - 2) F f₀) ∧
      Nonempty (π_ (2 * (i - 2) + 1) F f₀ ≃* Multiplicative (ZMod (adamsOrder q (i - 1)))) ∧
      Finite (π_ (2 * i - 3) F f₀) ∧
      Nat.card (π_ (2 * i - 3) F f₀) = q ^ (i - 1) - 1 ∧
      ∀ g : π_ (2 * (i - 2) + 1) F f₀,
        g ^ (q ^ (i - 1) - 1) = (1 : π_ (2 * (i - 2) + 1) F f₀) := by
  refine complexBU_adams_fiber_structure φ hφ hq (fun m a ↦ ?_) hi
  have h := complexBUPiEquiv_map_of_newtonPowerSum φ hφ (fun k ↦ (q : ℤ) ^ (k + 1) - 1) hscale m a
  rw [h]
  congr 1
  rw [(adamsPsiSubOneHom_eq_adamsOrder_mul hq (by omega : 1 ≤ m + 1) _).1]
  have hadd : (adamsOrder q (m + 1) : ℤ) + 1 = (q : ℤ) ^ (m + 1) :=
    mod_cast (one_le_adamsOrder hq (by omega : 1 ≤ m + 1)).2.2
  rw [← hadd]
  ring

end MainTheorems

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `BottNewtonEval`:
1. `buNewtonEvalHom 0` and `buNewtonEvalHom 1` are injective;
2. `exists_sphere_bundle_newtonPowerSum_ne_zero 2` holds;
3. Sharpness: a constant map `complexBU → complexBU` induces the zero map on
   `π_2(complexBU) ≃ ℤ` (hence not injective) (`\label{prop:sct-bne-ground}`). -/
theorem ground_and_sharpness_bottNewtonEval :
    Function.Injective (buNewtonEvalHom 0) ∧
      Function.Injective (buNewtonEvalHom 1) ∧
      (∃ (N : ℕ) (x₀ : buStage N) (p : Ω^ (Fin 6) (buStage N) x₀),
        newtonPowerSum (GenLoop.toSphere p) 3 ≠ 0) ∧
      ¬ Function.Injective (HomotopyGroup.map (N := Fin 2) (x := complexBUBase)
        (ContinuousMap.const complexBU complexBUBase) rfl) := by
  refine ⟨injective_buNewtonEvalHom 0, injective_buNewtonEvalHom 1,
    exists_sphere_bundle_newtonPowerSum_ne_zero 2, fun hInj ↦ ?_⟩
  let e := homotopyGroupEvenComplexBUEquivInt 0
  let a : π_ 2 complexBU complexBUBase := Additive.toMul (e.symm 1)
  have ha_ne : a ≠ 1 := fun h1 ↦ by
    have := congrArg e (congrArg Additive.ofMul h1)
    simp [a, e] at this
  have hconst : HomotopyGroup.map (N := Fin 2) (x := complexBUBase)
      (ContinuousMap.const complexBU complexBUBase) rfl a =
      HomotopyGroup.map (N := Fin 2) (x := complexBUBase)
        (ContinuousMap.const complexBU complexBUBase) rfl 1 := by
    have hzero (x : π_ 2 complexBU complexBUBase) :
        HomotopyGroup.map (N := Fin 2) (x := complexBUBase)
          (ContinuousMap.const complexBU complexBUBase) rfl x = ⟦GenLoop.const⟧ := by
      induction x using Quotient.inductionOn with | h p =>
      exact congrArg Quotient.mk'' (GenLoop.map_continuousMap_const complexBUBase rfl p)
    rw [hzero a, hzero 1]
  exact ha_ne (hInj hconst)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BottNewtonEval
