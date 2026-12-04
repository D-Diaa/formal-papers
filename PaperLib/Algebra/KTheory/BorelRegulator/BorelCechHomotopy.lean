/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.BottTuL2

import all PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms

/-!
# Congruence Borel Homomorphism and Equivariant Čech–Singular Homotopy

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`BorelStableCohomology`, `VoronoiCechComplex`, `VoronoiPartitionUnity`, and `BottTuL2`, the
congruence-subgroup Borel homomorphism `borelStableMapCong` and the explicit recursive
`congElem F₀ N`-equivariant Čech–singular cochain homotopy `cech_homotopy_cohom_eq`:

1. **Congruence Borel Homomorphism (`borelStableMapCong`)**: defines
   `borelStableMapCong F₀ N q : InvCartanForm F₀ N q →ₗ[ℝ] H^q(congElem F₀ N; ℝ)` by integrating
   `invSmoothForm φ` over affine cone simplices.
2. **Equivariant Čech–Singular Homotopy (`cech_homotopy_cohom_eq`)**: constructs an explicit
   recursive `congElem F₀ N`-equivariant cochain homotopy `cechHomotopy` satisfying
   `δ (H c) + H (δ c) = L c - c`, proving `[cochainOfRoughFormCong (cechForm (cechPullback
   (toHomog z)))] = [z]` for every inhomogeneous cocycle `z`.
-/

public noncomputable section

open CategoryTheory Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuL2
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.BorelCechHomotopy

/-! ### 1. Congruence Borel Homomorphism & Cohomology Helpers -/

section CechSingularHomotopy

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Inhomogeneous cocycle property of `cochainOfRoughFormCong (invSmoothForm φ).1`
(`\label{lem:br-bch-bmap}`). -/
theorem cochainOfRoughForm_cong_invSmoothForm_isCocycle {q : ℕ} (φ : InvCartanForm F₀ N q) :
    inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) q
      (cochainOfRoughFormCong (invSmoothForm φ).1) = 0 := by
  have h1 := cochainOfRoughForm_cong_mextDeriv ((invSmoothForm φ).isSmoothForm.of_le (by simp))
    (fun γ ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans
      (congrArg Subtype.val (mpullback_archConeAct_invSmoothForm (archEmbed F₀ N γ.1.1) φ)))
  have h0 : mextDeriv (invSmoothForm φ).1 = 0 :=
    (TauCeti.mextDerivₗ_apply 𝓘(ℝ, ArchHermSpace F₀ N) q (invSmoothForm φ)).symm.trans
      (congrArg Subtype.val (mextDerivₗ_invSmoothForm_eq_zero (F₀ := F₀) (N := N) (q := q) φ))
  rw [h0] at h1; rw [← h1]; funext g; exact SmoothSimplex.integral_zero _

private theorem cochainOfRoughForm_cong_add {q : ℕ}
    {η₁ η₂ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h₁ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₁)
    (h₂ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₂) :
    cochainOfRoughFormCong (η₁ + η₂) = cochainOfRoughFormCong η₁ + cochainOfRoughFormCong η₂ :=
  funext fun _ ↦ SmoothSimplex.integral_add _ h₁ h₂

private theorem cochainOfRoughForm_cong_smul {q : ℕ} (c : ℝ)
    (η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q) :
    cochainOfRoughFormCong (c • η) = c • cochainOfRoughFormCong η :=
  funext fun _ ↦ SmoothSimplex.integral_smul _ c η

private theorem smoothSimplex_integral_sub {q : ℕ}
    (σ : SmoothSimplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) q)
    {η₁ η₂ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h₁ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₁)
    (h₂ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₂) :
    σ.integral (η₁ - η₂) = σ.integral η₁ - σ.integral η₂ := by
  have heq : η₁ - η₂ = η₁ + (-1 : ℝ) • η₂ := by funext P; ext v; simp [sub_eq_add_neg]
  rw [heq, SmoothSimplex.integral_add _ h₁ (h₂.smul (-1 : ℝ)), SmoothSimplex.integral_smul]; ring

private theorem smoothSimplex_integral_sub3 {q : ℕ}
    (σ : SmoothSimplex 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) q)
    {η₁ η₂ η₃ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h₁ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₁)
    (h₂ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₂)
    (h₃ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 η₃) :
    σ.integral (η₁ - η₂ - η₃) = σ.integral η₁ - σ.integral η₂ - σ.integral η₃ := by
  have heq : η₁ - η₂ - η₃ = η₁ + ((-1 : ℝ) • η₂ + (-1 : ℝ) • η₃) := by
    funext P; ext v; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  rw [heq, SmoothSimplex.integral_add _ h₁ ((h₂.smul (-1 : ℝ)).add (h₃.smul (-1 : ℝ))),
    SmoothSimplex.integral_add _ (h₂.smul (-1 : ℝ)) (h₃.smul (-1 : ℝ)),
    SmoothSimplex.integral_smul, SmoothSimplex.integral_smul]; ring

private theorem extDeriv_eq_zero_of_mextDeriv_eq_zero {q : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    {η₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ P : ArchPosCone F₀ N, η P = η₀ P.1) (hm : mextDeriv η = 0)
    {y : ArchHermSpace F₀ N}
    (hy : y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    extDeriv η₀ y = 0 := by
  let P : ArchPosCone F₀ N := ⟨y, hy⟩
  have h1 := mextDeriv_opens_eq_extDeriv hη P
  have h2 := congrFun hm P
  ext v
  let vT : Fin (q + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v
  exact congrArg (fun α : TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P [⋀^Fin (q + 1)]→L[ℝ] ℝ ↦
    α vT) (h1.symm.trans h2)

private theorem mextDeriv_eq_zero_of_extDeriv_eq_zero {q : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    {η₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ P : ArchPosCone F₀ N, η P = η₀ P.1)
    (h0 : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv η₀ y = 0) :
    mextDeriv η = 0 := by
  funext P; ext v
  let vA : Fin (q + 1) → ArchHermSpace F₀ N := v
  have h1 := mextDeriv_opens_eq_extDeriv hη P
  exact (congrArg (fun α : TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P [⋀^Fin (q + 1)]→L[ℝ] ℝ ↦
    α v) h1).trans (congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (q + 1)]→L[ℝ] ℝ ↦
      α vA) (h0 P.1 P.2))

variable (F₀ N) in
private def cochainOfFormCongₗ (q : ℕ) :
    SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q →ₗ[ℝ]
      ((Fin q → congElem F₀ N) → ℝ) where
  toFun η := cochainOfRoughFormCong η.1
  map_add' η₁ η₂ := funext fun _ ↦
    SmoothSimplex.integral_add _ (η₁.isSmoothForm.of_le bot_le) (η₂.isSmoothForm.of_le bot_le)
  map_smul' c η := funext fun _ ↦ SmoothSimplex.integral_smul _ c η.1

private theorem compCLM_eq_of_mpullback_archConeAct {q : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    {η₀ : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ P : ArchPosCone F₀ N, η P = η₀ P.1) {g : ArchProd F₀ N}
    (hinv : TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) η = η) (P : ArchPosCone F₀ N) :
    (η₀ (archConeAct g P).1).compContinuousLinearMap (archHermAct g) = η₀ P.1 := by
  ext v; let vT : Fin q → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v
  have h1 := congrArg
    (fun ξ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q ↦ ξ P vT) hinv
  rw [TauCeti.mpullback_apply, hη, hη] at h1
  have hmf : (fun i : Fin q ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) P (vT i)) = fun i ↦ archHermAct g (v i) := funext fun i ↦
    mfderiv_openSubmanifold_apply (f := archConeAct g) (fun _ ↦ rfl)
      (archHermAct g).hasFDerivAt (vT i)
  rw [hmf] at h1; exact h1

private theorem pi_cocyclesMk_add {G : Type} [Group G] {q : ℕ} {z z₁ z₂ : (Fin q → G) → ℝ}
    (h : z = z₁ + z₂) (hz : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z = 0)
    (hz₁ : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z₁ = 0)
    (hz₂ : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z₂ = 0) :
    (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z hz) =
      (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z₁ hz₁) +
      (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z₂ hz₂) := by
  rw [← map_add]; congr 1
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (groupCohomology.iCocycles _ q)
  exact ((groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z hz).trans h).trans
    (((groupCohomology.iCocycles _ q).hom.map_add _ _).trans
      (congrArg₂ (· + ·) (groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z₁ hz₁)
        (groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z₂ hz₂))).symm

private theorem pi_cocyclesMk_smul {G : Type} [Group G] {q : ℕ} (c : ℝ) {z z₁ : (Fin q → G) → ℝ}
    (h : z = c • z₁) (hz : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z = 0)
    (hz₁ : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z₁ = 0) :
    (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z hz) =
      c • (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z₁ hz₁) := by
  rw [← map_smul]; congr 1
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (groupCohomology.iCocycles _ q)
  exact ((groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z hz).trans h).trans
    (((groupCohomology.iCocycles _ q).hom.map_smul c _).trans
      (congrArg (c • ·) (groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z₁ hz₁))).symm

private theorem pi_cocyclesMk_sub {G : Type} [Group G] {q : ℕ} {z z₁ z₂ : (Fin q → G) → ℝ}
    (h : z = z₁ - z₂) (hz : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z = 0)
    (hz₁ : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z₁ = 0)
    (hz₂ : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q z₂ = 0) :
    (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z hz) =
      (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z₁ hz₁) -
      (groupCohomology.π (Rep.trivial ℝ G ℝ) q).hom (groupCohomology.cocyclesMk z₂ hz₂) := by
  rw [← map_sub]; congr 1
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (groupCohomology.iCocycles _ q)
  exact ((groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z hz).trans h).trans
    (((groupCohomology.iCocycles _ q).hom.map_sub _ _).trans
      (congrArg₂ (· - ·) (groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z₁ hz₁)
        (groupCohomology.iCocycles_mk (A := Rep.trivial ℝ G ℝ) z₂ hz₂))).symm

variable (F₀ N) in
/-- Congruence-subgroup Borel homomorphism `InvCartanForm F₀ N q →ₗ[ℝ] H^q(congElem F₀ N; ℝ)`
(`\label{def:br-bch-bmap}`). -/
def borelStableMapCong (q : ℕ) :
    InvCartanForm F₀ N q →ₗ[ℝ] groupCohomology (Rep.trivial ℝ (congElem F₀ N) ℝ) q where
  toFun φ :=
    (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) q).hom
      (groupCohomology.cocyclesMk (cochainOfRoughFormCong (invSmoothForm φ).1)
        (cochainOfRoughForm_cong_invSmoothForm_isCocycle φ))
  map_add' φ₁ φ₂ := pi_cocyclesMk_add
    ((congrArg (cochainOfFormCongₗ F₀ N q) (invSmoothForm.map_add φ₁ φ₂)).trans
      ((cochainOfFormCongₗ F₀ N q).map_add (invSmoothForm φ₁) (invSmoothForm φ₂))) _ _ _
  map_smul' c φ := pi_cocyclesMk_smul c
    ((congrArg (cochainOfFormCongₗ F₀ N q) (invSmoothForm.map_smul c φ)).trans
      ((cochainOfFormCongₗ F₀ N q).map_smul c (invSmoothForm φ))) _ _

/-! ### 2. Equivariant Čech–Singular Homotopy -/

/-- Homogeneous simplex integral of `cechForm (cechPullback c)` (`\label{def:br-bch-homotopy}`). -/
private def cechSimplexOp (hN : 1 ≤ N) (k : ℕ)
    (c : (Fin (k + 1) → congElem F₀ N) → ℝ) (h : Fin (k + 1) → congElem F₀ N) : ℝ :=
  (coneSimplex fun i ↦ archConeAct (archEmbed F₀ N (h i).1.1)
    (archConeBasepoint F₀ N)).integral (cechForm hN (cechPullback c))

private theorem cechForm_zero (hN : 1 ≤ N) {k : ℕ} :
    cechForm hN (0 : (Fin (k + 1) → VoronoiFace F₀ N) → ℝ) = 0 := by
  funext P; ext v
  change (∑' S : Fin (k + 1) → VoronoiFace F₀ N,
    ((0 : (Fin (k + 1) → VoronoiFace F₀ N) → ℝ) S * voronoiPoUCone F₀ hN (S 0) P.1) •
      wedgeOneAlt k (fun i : Fin k ↦ poUDerivAmb hN (S i.succ) P.1)) v = 0
  simp only [Pi.zero_apply, zero_mul, zero_smul, tsum_zero]; rfl

private theorem cechForm_add (hN : 1 ≤ N) {k : ℕ}
    (a b : (Fin (k + 1) → VoronoiFace F₀ N) → ℝ) :
    cechForm hN (a + b) = cechForm hN a + cechForm hN b := by
  funext P
  obtain ⟨_, F, _, hPV, _, hvan, _, _⟩ := voronoiCover_locallyFinite_cone hN P
  have hv : ∀ S ∉ F, voronoiPoUCone F₀ hN S P.1 = 0 ∧ poUDerivAmb hN S P.1 = 0 :=
    fun S hS ↦ ⟨(hvan P.1 hPV S hS).1, (hvan P.1 hPV S hS).2.1⟩
  change cechFormAmb hN (a + b) P.1 = cechFormAmb hN a P.1 + cechFormAmb hN b P.1
  rw [cechFormAmb_eq_finset_sum hN (a + b) hv, cechFormAmb_eq_finset_sum hN a hv,
    cechFormAmb_eq_finset_sum hN b hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ by simp only [Pi.add_apply, add_mul, add_smul]

private theorem cechForm_smul (hN : 1 ≤ N) {k : ℕ} (r : ℝ)
    (a : (Fin (k + 1) → VoronoiFace F₀ N) → ℝ) :
    cechForm hN (r • a) = r • cechForm hN a := by
  funext P
  obtain ⟨_, F, _, hPV, _, hvan, _, _⟩ := voronoiCover_locallyFinite_cone hN P
  have hv : ∀ S ∉ F, voronoiPoUCone F₀ hN S P.1 = 0 ∧ poUDerivAmb hN S P.1 = 0 :=
    fun S hS ↦ ⟨(hvan P.1 hPV S hS).1, (hvan P.1 hPV S hS).2.1⟩
  change cechFormAmb hN (r • a) P.1 = r • cechFormAmb hN a P.1
  rw [cechFormAmb_eq_finset_sum hN (r • a) hv, cechFormAmb_eq_finset_sum hN a hv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, mul_assoc]

private theorem cechSimplexOp_sub (hN : 1 ≤ N) {k : ℕ}
    (c₁ c₂ : (Fin (k + 1) → congElem F₀ N) → ℝ) :
    cechSimplexOp hN k (c₁ - c₂) = cechSimplexOp hN k c₁ - cechSimplexOp hN k c₂ := by
  funext h
  have hcp : cechPullback (c₁ - c₂) = cechPullback c₁ + (-1 : ℝ) • cechPullback c₂ := by
    funext S
    change (c₁ - c₂) (fun i ↦ faceOrbitProj (S i)) =
      c₁ (fun i ↦ faceOrbitProj (S i)) + (-1 : ℝ) * c₂ (fun i ↦ faceOrbitProj (S i))
    simp [sub_eq_add_neg]
  change (coneSimplex _).integral (cechForm hN (cechPullback (c₁ - c₂))) =
    (coneSimplex _).integral (cechForm hN (cechPullback c₁)) -
      (coneSimplex _).integral (cechForm hN (cechPullback c₂))
  rw [hcp, cechForm_add, cechForm_smul,
    SmoothSimplex.integral_add _ ((isSmoothForm_cechForm hN _).of_le bot_le)
      (((isSmoothForm_cechForm hN _).of_le bot_le).smul (-1 : ℝ)),
    SmoothSimplex.integral_smul]; ring

private theorem cechSimplexOp_cechDiff (hN : 1 ≤ N) {k : ℕ}
    (c : (Fin (k + 1) → congElem F₀ N) → ℝ) :
    cechSimplexOp hN (k + 1) (cechDiff c) = cechDiff (cechSimplexOp hN k c) := by
  funext h
  let P : Fin (k + 2) → ArchPosCone F₀ N :=
    fun i ↦ archConeAct (archEmbed F₀ N (h i).1.1) (archConeBasepoint F₀ N)
  change (coneSimplex P).integral (cechForm hN (cechPullback (cechDiff c))) =
    ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) *
      (coneSimplex (P ∘ j.succAbove)).integral (cechForm hN (cechPullback c))
  rw [← cechDiff_cechPullback, ← mextDeriv_cechForm hN (cechPullback c),
    SmoothSimplex.integral_mextDeriv _ (isSmoothForm_cechForm hN (cechPullback c))]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [delta_coneSimplex, smul_eq_mul]

private theorem cechSimplexOp_zero_const (hN : 1 ≤ N) (a : ℝ) (h : Fin 1 → congElem F₀ N) :
    cechSimplexOp hN 0 (fun _ ↦ a) h = a := by
  classical
  let P₀ : ArchPosCone F₀ N := archConeAct (archEmbed F₀ N (h 0).1.1) (archConeBasepoint F₀ N)
  have hsim : coneSimplex (fun i : Fin 1 ↦ archConeAct (archEmbed F₀ N (h i).1.1)
        (archConeBasepoint F₀ N)) =
      (SmoothSimplex.equiv₀ 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N)).symm P₀ := by
    ext x : 1; apply Subtype.ext
    rw [coe_coneSimplex_apply, SmoothSimplex.toContinuousMap_equiv₀_symm_apply]
    simp [P₀]
  unfold cechSimplexOp
  rw [hsim, RoughForm.eq_ofFunction (cechForm hN (cechPullback fun _ : Fin 1 → congElem F₀ N ↦ a)),
    SmoothSimplex.integral_equiv₀_symm_ofFunction]
  obtain ⟨V, F, _, hPV, _, hvan, hsum1, _⟩ := voronoiCover_locallyFinite_cone hN P₀
  have heq := cechFormAmb_eq_finset_sum hN (cechPullback fun _ : Fin 1 → congElem F₀ N ↦ a) (F := F)
    (fun S hS ↦ ⟨(hvan P₀.1 hPV S hS).1, (hvan P₀.1 hPV S hS).2.1⟩)
  change cechFormAmb hN (cechPullback fun _ : Fin 1 → congElem F₀ N ↦ a) P₀.1 0 = a
  rw [heq, ContinuousAlternatingMap.sum_apply]
  have hpi : (Fintype.piFinset fun _ : Fin 1 ↦ F) =
      F.image (fun S : VoronoiFace F₀ N ↦ (fun _ : Fin 1 ↦ S)) := by
    ext T; simp only [Fintype.mem_piFinset, Finset.mem_image]
    refine ⟨fun hT ↦ ⟨T 0, hT 0, funext fun i ↦ by fin_cases i; rfl⟩, ?_⟩
    rintro ⟨S, hS, rfl⟩ i; exact hS
  rw [hpi, Finset.sum_image (fun S₁ _ S₂ _ he ↦ congrFun he 0)]
  have hterm : ∀ S ∈ F,
      ((cechPullback (fun _ : Fin 1 → congElem F₀ N ↦ a) (fun _ ↦ S) *
        voronoiPoUCone F₀ hN S P₀.1) •
        wedgeOneAlt 0 (fun i : Fin 0 ↦ poUDerivAmb hN S P₀.1)) 0 =
      a * voronoiPoUCone F₀ hN S P₀.1 := fun S _ ↦ by
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeOneAlt_apply_eq_perm_sum]
    change (a * voronoiPoUCone F₀ hN S P₀.1) * _ = _
    simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum1 P₀.1 hPV, mul_one]

private theorem cechSimplexOp_equiv (hN : 1 ≤ N) {k : ℕ} (γ : congElem F₀ N)
    (c : (Fin (k + 1) → congElem F₀ N) → ℝ) (h : Fin (k + 1) → congElem F₀ N) :
    cechSimplexOp hN k (fun u ↦ c fun i ↦ γ⁻¹ * u i) (fun i ↦ γ * h i) =
      cechSimplexOp hN k c h := by
  classical
  let P : Fin (k + 1) → ArchPosCone F₀ N :=
    fun i ↦ archConeAct (archEmbed F₀ N (h i).1.1) (archConeBasepoint F₀ N)
  have hPγ : (fun i ↦ archConeAct (archEmbed F₀ N (γ * h i).1.1) (archConeBasepoint F₀ N)) =
      fun i ↦ archConeAct (archEmbed F₀ N γ.1.1) (P i) := funext fun i ↦ by
    change archConeAct (archEmbed F₀ N (γ.1.1 * (h i).1.1)) _ = _
    rw [map_mul, archConeAct_mul]
  have hmp : TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct (archEmbed F₀ N γ.1.1))
      (cechForm hN (cechPullback fun u ↦ c fun i ↦ γ⁻¹ * u i)) =
      cechForm hN (cechPullback c) := by
    let g := archEmbed F₀ N γ.1.1
    funext Q; ext v
    let vA : Fin k → ArchHermSpace F₀ N := v
    rw [TauCeti.mpullback_apply]
    have hmf : (fun i : Fin k ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct g) Q (v i)) = fun i ↦ archHermAct g (vA i) := funext fun i ↦
      mfderiv_openSubmanifold_apply (f := archConeAct g) (fun _ ↦ rfl)
        (archHermAct g).hasFDerivAt (v i)
    rw [hmf]
    obtain ⟨_, F₁, _, hQ₁, _, hvan₁, _, _⟩ := voronoiCover_locallyFinite_cone hN (archConeAct g Q)
    obtain ⟨_, F₂, _, hQ₂, _, hvan₂, _, _⟩ := voronoiCover_locallyFinite_cone hN Q
    let pγ : CongProdGroup F₀ N := (γ, 1)
    let Ftot : Finset (VoronoiFace F₀ N) := F₂ ∪ F₁.image (fun S ↦ pγ⁻¹ • S)
    have hvanQ : ∀ S, S ∉ Ftot → voronoiPoUCone F₀ hN S Q.1 = 0 ∧ poUDerivAmb hN S Q.1 = 0 :=
      fun S hS ↦ ⟨(hvan₂ Q.1 hQ₂ S fun hm ↦ hS (Finset.mem_union_left _ hm)).1,
        (hvan₂ Q.1 hQ₂ S fun hm ↦ hS (Finset.mem_union_left _ hm)).2.1⟩
    have hvanG : ∀ S, S ∉ Ftot.image (fun T ↦ pγ • T) →
        voronoiPoUCone F₀ hN S (archConeAct g Q).1 = 0 ∧
        poUDerivAmb hN S (archConeAct g Q).1 = 0 := fun S hS ↦ by
      refine ⟨(hvan₁ _ hQ₁ S fun hm ↦ hS ?_).1, (hvan₁ _ hQ₁ S fun hm ↦ hS ?_).2.1⟩ <;>
        exact Finset.mem_image.mpr ⟨pγ⁻¹ • S, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hm), smul_inv_smul _ _⟩
    have hL := cechFormAmb_eq_finset_sum hN (cechPullback fun u ↦ c fun i ↦ γ⁻¹ * u i)
      (P := (archConeAct g Q).1) (F := Ftot.image (fun T ↦ pγ • T)) hvanG
    have hR := cechFormAmb_eq_finset_sum hN (cechPullback c) (P := Q.1) (F := Ftot) hvanQ
    change cechFormAmb hN (cechPullback fun u ↦ c fun i ↦ γ⁻¹ * u i) (archConeAct g Q).1
        (fun i ↦ archHermAct g (vA i)) = cechFormAmb hN (cechPullback c) Q.1 vA
    rw [hL, hR, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_bij (fun S _ ↦ fun i ↦ pγ⁻¹ • S i) (fun S hS ↦ ?_)
      (fun S₁ _ S₂ _ he ↦ funext fun i ↦ inv_smul_eq_iff.mp (congrFun he i) |>.symm ▸
        by rw [smul_inv_smul])
      (fun T hT ↦ ⟨fun i ↦ pγ • T i, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp hT i),
        funext fun i ↦ inv_smul_smul _ _⟩)
      (fun S _ ↦ ?_)
    · rw [Fintype.mem_piFinset] at hS ⊢
      intro i; obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp (hS i)
      rw [← hTS, inv_smul_smul]; exact hT
    · have hpou : voronoiPoUCone F₀ hN (S 0) (archConeAct g Q).1 =
          voronoiPoUCone F₀ hN (pγ⁻¹ • S 0) Q.1 := by
        have h1 := voronoiPoUCone_congProd hN pγ (pγ⁻¹ • S 0) Q.1
        rw [smul_inv_smul] at h1
        have hact : congProdHermAct pγ Q.1 = (archConeAct g Q).1 := by
          rw [← coe_congProdConeAct]; congr 1
          apply Subtype.ext; change archHermScaleCLM _ _ (archHermAct g Q.1) = archHermAct g Q.1
          exact Prod.ext
            (funext fun w ↦ by rw [archHermScaleCLM_fst, unitScaleReal_one, one_smul])
            (funext fun w ↦ by rw [archHermScaleCLM_snd, unitScaleCpx_one, one_smul])
        rw [← hact, h1]
      have hd : ∀ (i : Fin k) (w : ArchHermSpace F₀ N),
          poUDerivAmb hN (S i.succ) (archConeAct g Q).1 (fun _ ↦ archHermAct g w) =
          poUDerivAmb hN (pγ⁻¹ • S i.succ) Q.1 (fun _ ↦ w) := fun i w ↦ by
        have h1 := voronoiPoUCone_archEmbed hN γ (pγ⁻¹ • S i.succ)
        rw [show congProdIncl F₀ N γ • (pγ⁻¹ • S i.succ) = S i.succ from
          smul_inv_smul pγ (S i.succ)] at h1
        have hfd : fderiv ℝ (voronoiPoUCone F₀ hN (pγ⁻¹ • S i.succ)) Q.1 =
            (fderiv ℝ (voronoiPoUCone F₀ hN (S i.succ)) (archConeAct g Q).1).comp
              (archHermAct g) := by
          have hf_d : HasFDerivAt (voronoiPoUCone F₀ hN (S i.succ))
              (fderiv ℝ (voronoiPoUCone F₀ hN (S i.succ)) (archHermAct g Q.1))
              (archHermAct g Q.1) :=
            (((voronoiPoUCone_contDiffOn hN (S i.succ)).contDiffAt
              ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeAct g Q).2)).differentiableAt
              (by norm_num)).hasFDerivAt
          have hd1 := hf_d.comp Q.1 (archHermAct g).hasFDerivAt
          exact (hd1.congr_of_eventuallyEq (.of_forall fun x ↦ (h1 x).symm)).fderiv
        change fderiv ℝ (voronoiPoUCone F₀ hN (S i.succ)) (archConeAct g Q).1 (archHermAct g w) =
          fderiv ℝ (voronoiPoUCone F₀ hN (pγ⁻¹ • S i.succ)) Q.1 w
        rw [hfd]; rfl
      have hcp : cechPullback (fun u ↦ c fun i ↦ γ⁻¹ * u i) S =
          cechPullback c (fun i ↦ pγ⁻¹ • S i) := by
        change c (fun i ↦ γ⁻¹ * faceOrbitProj (S i)) =
          c (fun i ↦ faceOrbitProj (pγ⁻¹ • S i))
        congr 1; funext i
        have hp_inv : pγ⁻¹ = congProdIncl F₀ N γ⁻¹ := Prod.ext rfl inv_one
        rw [hp_inv]; exact (faceOrbitProj_smul hN γ⁻¹ (S i)).symm
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hcp, hpou]
      congr 1
      rw [wedgeOneAlt_apply_eq_perm_sum, wedgeOneAlt_apply_eq_perm_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
      exact hd i (vA (σ i))
  unfold cechSimplexOp
  rw [hPγ, ← map_archConeAct_coneSimplex, SmoothSimplex.integral_smoothSingularSubcomplexMap_app,
    hmp]

/-- Cone-contraction operator `s_x c (g₀, ..., g_k) = c (x, g₀, ..., g_k)` on homogeneous
cochains (`\label{def:br-bch-homotopy}`). -/
private def coneContr {G : Type*} {k : ℕ} (x : G) (c : (Fin (k + 2) → G) → ℝ) :
    (Fin (k + 1) → G) → ℝ :=
  fun u ↦ c (Fin.cons x u)

private theorem fin_cons_comp_succ_succAbove {α : Type*} {n : ℕ} (x : α) (u : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    Fin.cons x u ∘ j.succ.succAbove = Fin.cons x (u ∘ j.succAbove) := by
  funext m
  refine Fin.cases ?_ (fun r ↦ ?_) m
  · have h0 : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ 0 (Fin.succ_pos j)
    simp [Function.comp_apply, h0]
  · have hr : j.succ.succAbove r.succ = (j.succAbove r).succ := by
      by_cases hlt : r.castSucc < j
      · have h1 : r.succ.castSucc < j.succ := Fin.lt_def.mpr (by simpa [Fin.lt_def] using hlt)
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      · have h1 : j.succ ≤ r.succ.castSucc :=
          Fin.le_def.mpr (by simpa [Fin.le_def] using not_lt.mp hlt)
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
    rw [Function.comp_apply, hr]; rfl

private theorem cechDiff_coneContr {G : Type*} {k : ℕ} (x : G)
    (c : (Fin (k + 2) → G) → ℝ) :
    cechDiff (coneContr x c) = c - coneContr x (cechDiff c) := by
  funext u
  change ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (Fin.cons x (u ∘ j.succAbove)) =
    c u - ∑ j : Fin (k + 3), (-1 : ℝ) ^ (j : ℕ) * c (Fin.cons x u ∘ j.succAbove)
  rw [Fin.sum_univ_succ (n := k + 2)]
  have h0 : Fin.cons x u ∘ (0 : Fin (k + 3)).succAbove = u :=
    funext fun i ↦ by simp [Fin.succAbove_zero]
  rw [h0]
  simp_rw [fin_cons_comp_succ_succAbove]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', neg_mul]
  rw [Finset.sum_neg_distrib]; ring

/-- Explicit recursive `congElem`-equivariant Čech–singular homotopy `H_{k+1} : C^{k+1} → C^k`
(`\label{def:br-bch-homotopy}`). -/
private def cechHomotopy (hN : 1 ≤ N) :
    ∀ k : ℕ, ((Fin (k + 2) → congElem F₀ N) → ℝ) → (Fin (k + 1) → congElem F₀ N) → ℝ
  | 0, c, h => cechSimplexOp hN 0 (coneContr (h 0) c) h
  | k + 1, c, h =>
      cechSimplexOp hN (k + 1) (coneContr (h 0) c) h -
        cechHomotopy hN k (coneContr (h 0) c) (h ∘ Fin.succ)

private theorem coneContr_equiv {G : Type*} [Group G] {k : ℕ} (γ x : G)
    (c : (Fin (k + 2) → G) → ℝ) :
    coneContr (γ * x) (fun u ↦ c fun i ↦ γ⁻¹ * u i) =
      fun u ↦ coneContr x c (fun i ↦ γ⁻¹ * u i) := funext fun u ↦ by
  dsimp only [coneContr]; congr 1; funext i; exact Fin.cases (by simp) (fun _ ↦ rfl) i

private theorem cechHomotopy_equiv (hN : 1 ≤ N) :
    ∀ (k : ℕ) (γ : congElem F₀ N) (c : (Fin (k + 2) → congElem F₀ N) → ℝ)
      (h : Fin (k + 1) → congElem F₀ N),
      cechHomotopy hN k (fun u ↦ c fun i ↦ γ⁻¹ * u i) (fun i ↦ γ * h i) =
        cechHomotopy hN k c h
  | 0, γ, c, h => by
      dsimp only [cechHomotopy]; rw [coneContr_equiv]
      exact cechSimplexOp_equiv hN γ (coneContr (h 0) c) h
  | k + 1, γ, c, h => by
      dsimp only [cechHomotopy]
      rw [coneContr_equiv, cechSimplexOp_equiv hN γ (coneContr (h 0) c) h]
      exact congrArg _ (cechHomotopy_equiv hN k γ (coneContr (h 0) c) (h ∘ Fin.succ))

private theorem cechHomotopy_sub (hN : 1 ≤ N) :
    ∀ (k : ℕ) (c₁ c₂ : (Fin (k + 2) → congElem F₀ N) → ℝ),
      cechHomotopy hN k (c₁ - c₂) = cechHomotopy hN k c₁ - cechHomotopy hN k c₂
  | 0, c₁, c₂ => funext fun h ↦ by
      dsimp only [cechHomotopy, Pi.sub_apply]
      rw [show coneContr (h 0) (c₁ - c₂) = coneContr (h 0) c₁ - coneContr (h 0) c₂ from rfl,
        cechSimplexOp_sub]; rfl
  | k + 1, c₁, c₂ => funext fun h ↦ by
      dsimp only [cechHomotopy, Pi.sub_apply]
      rw [show coneContr (h 0) (c₁ - c₂) = coneContr (h 0) c₁ - coneContr (h 0) c₂ from rfl,
        cechSimplexOp_sub, cechHomotopy_sub hN k]; dsimp only [Pi.sub_apply]; ring

private theorem cechHomotopy_law (hN : 1 ≤ N) :
    ∀ (k : ℕ) (c : (Fin (k + 2) → congElem F₀ N) → ℝ) (g : Fin (k + 2) → congElem F₀ N),
      cechDiff (cechHomotopy hN k c) g + cechHomotopy hN (k + 1) (cechDiff c) g =
        cechSimplexOp hN (k + 1) c g - c g
  | 0, c, g => by
      have hdiff : coneContr (g 1) c - coneContr (g 0) c =
          coneContr (g 1) (coneContr (g 0) (cechDiff c)) - (fun _ ↦ c g) := funext fun u ↦ by
        change c (Fin.cons (g 1) u) - c (Fin.cons (g 0) u) =
          (∑ j : Fin 3, (-1 : ℝ) ^ (j : ℕ) *
            c (Fin.cons (g 0) (Fin.cons (g 1) u) ∘ j.succAbove)) - c g
        rw [Fin.sum_univ_three,
          show Fin.cons (g 0) (Fin.cons (g 1) u) ∘ (0 : Fin 3).succAbove = Fin.cons (g 1) u from
            funext fun i ↦ by fin_cases i <;> rfl,
          show Fin.cons (g 0) (Fin.cons (g 1) u) ∘ (1 : Fin 3).succAbove = Fin.cons (g 0) u from
            funext fun i ↦ by fin_cases i <;> rfl,
          show Fin.cons (g 0) (Fin.cons (g 1) u) ∘ (2 : Fin 3).succAbove = g from
            funext fun i ↦ by fin_cases i <;> rfl]; norm_num; ring
      have hL0 : cechSimplexOp hN 0 (coneContr (g 1) c) (g ∘ Fin.succ) -
            cechSimplexOp hN 0 (coneContr (g 0) c) (g ∘ Fin.succ) =
          cechSimplexOp hN 0 (coneContr (g 1) (coneContr (g 0) (cechDiff c))) (g ∘ Fin.succ) -
            c g := by
        have h1 := congrFun (cechSimplexOp_sub hN (coneContr (g 1) c) (coneContr (g 0) c))
          (g ∘ Fin.succ)
        have h2 := congrFun (cechSimplexOp_sub hN (coneContr (g 1) (coneContr (g 0) (cechDiff c)))
          (fun _ ↦ c g)) (g ∘ Fin.succ)
        rw [hdiff] at h1; simp only [Pi.sub_apply] at h1 h2; rw [← h1, h2, cechSimplexOp_zero_const]
      have hL1 : cechSimplexOp hN 0 (coneContr (g 0) c) (g ∘ Fin.succ) -
            cechSimplexOp hN 0 (coneContr (g 0) c) (g ∘ (1 : Fin 2).succAbove) =
          cechSimplexOp hN 1 c g - cechSimplexOp hN 1 (coneContr (g 0) (cechDiff c)) g := by
        have hc := (congrFun (cechSimplexOp_cechDiff hN (coneContr (g 0) c)) g).symm
        rw [cechDiff_coneContr, cechSimplexOp_sub] at hc
        change (∑ j : Fin 2, (-1 : ℝ) ^ (j : ℕ) *
            cechSimplexOp hN 0 (coneContr (g 0) c) (g ∘ j.succAbove)) =
          cechSimplexOp hN 1 c g - cechSimplexOp hN 1 (coneContr (g 0) (cechDiff c)) g at hc
        simpa [Fin.sum_univ_two, Fin.succAbove_zero, sub_eq_add_neg] using hc
      change (∑ j : Fin 2, (-1 : ℝ) ^ (j : ℕ) * cechHomotopy hN 0 c (g ∘ j.succAbove)) +
          (cechSimplexOp hN 1 (coneContr (g 0) (cechDiff c)) g -
            cechHomotopy hN 0 (coneContr (g 0) (cechDiff c)) (g ∘ Fin.succ)) =
        cechSimplexOp hN 1 c g - c g
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
        cechHomotopy, Function.comp_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one]
      rw [show (1 : Fin 2).succAbove 0 = 0 from rfl]
      change cechSimplexOp hN 0 (coneContr (g 1) c) (g ∘ Fin.succ) +
          -cechSimplexOp hN 0 (coneContr (g 0) c) (g ∘ (1 : Fin 2).succAbove) +
          (cechSimplexOp hN 1 (coneContr (g 0) (cechDiff c)) g -
            cechSimplexOp hN 0 (coneContr (g 1) (coneContr (g 0) (cechDiff c))) (g ∘ Fin.succ)) =
        cechSimplexOp hN 1 c g - c g
      linarith
  | k + 1, c, g => by
      let g' : Fin (k + 2) → congElem F₀ N := g ∘ Fin.succ
      have hg0 : g ∘ (0 : Fin (k + 3)).succAbove = g' :=
        funext fun i ↦ by simp [g', Fin.succAbove_zero]
      have hg_cons : g = Fin.cons (g 0) g' := funext fun m ↦ Fin.cases rfl (fun _ ↦ rfl) m
      have hgj : ∀ i : Fin (k + 2),
          g ∘ i.succ.succAbove = Fin.cons (g 0) (g' ∘ i.succAbove) := fun i ↦ by
        rw [hg_cons]; exact fin_cons_comp_succ_succAbove (g 0) g' i
      have hcd : cechDiff (cechHomotopy hN (k + 1) c) g =
          cechHomotopy hN (k + 1) c g' +
          (cechDiff (cechSimplexOp hN (k + 1) (coneContr (g 0) c)) g -
            cechSimplexOp hN (k + 1) (coneContr (g 0) c) g') +
          cechDiff (cechHomotopy hN k (coneContr (g 0) c)) g' := by
        change (∑ j : Fin (k + 3), (-1 : ℝ) ^ (j : ℕ) *
            cechHomotopy hN (k + 1) c (g ∘ j.succAbove)) =
          cechHomotopy hN (k + 1) c g' +
          ((∑ j : Fin (k + 3), (-1 : ℝ) ^ (j : ℕ) *
              cechSimplexOp hN (k + 1) (coneContr (g 0) c) (g ∘ j.succAbove)) -
            cechSimplexOp hN (k + 1) (coneContr (g 0) c) g') +
          ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) *
            cechHomotopy hN k (coneContr (g 0) c) (g' ∘ i.succAbove)
        rw [Fin.sum_univ_succ, hg0]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', neg_one_mul]
        have hterm : ∀ i : Fin (k + 2),
            -(-1 : ℝ) ^ (i : ℕ) * cechHomotopy hN (k + 1) c (g ∘ i.succ.succAbove) =
              -(-1 : ℝ) ^ (i : ℕ) * cechSimplexOp hN (k + 1) (coneContr (g 0) c)
                (g ∘ i.succ.succAbove) +
              (-1 : ℝ) ^ (i : ℕ) * cechHomotopy hN k (coneContr (g 0) c) (g' ∘ i.succAbove) :=
          fun i ↦ by
            have h0 : (g ∘ i.succ.succAbove) 0 = g 0 := by rw [hgj i]; rfl
            have hs : (g ∘ i.succ.succAbove) ∘ Fin.succ = g' ∘ i.succAbove := by
              funext r; rw [Function.comp_apply, hgj i]; rfl
            dsimp only [cechHomotopy]; rw [h0, hs]; ring
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
        have hLsplit : ∑ i : Fin (k + 2),
              -(-1 : ℝ) ^ (i : ℕ) *
                cechSimplexOp hN (k + 1) (coneContr (g 0) c) (g ∘ i.succ.succAbove) =
            (∑ j : Fin (k + 3), (-1 : ℝ) ^ (j : ℕ) *
                cechSimplexOp hN (k + 1) (coneContr (g 0) c) (g ∘ j.succAbove)) -
              cechSimplexOp hN (k + 1) (coneContr (g 0) c) g' := by
          rw [Fin.sum_univ_succ (n := k + 2), hg0]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', neg_one_mul]
          ring
        rw [hLsplit]; ring
      have hih := cechHomotopy_law hN k (coneContr (g 0) c) g'
      rw [cechDiff_coneContr, cechHomotopy_sub] at hih
      have hcg : coneContr (g 0) c g' = c g := by
        unfold coneContr; congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcg] at hih
      have hL2 : cechDiff (cechSimplexOp hN (k + 1) (coneContr (g 0) c)) g =
          cechSimplexOp hN (k + 2) c g -
            cechSimplexOp hN (k + 2) (coneContr (g 0) (cechDiff c)) g := by
        rw [← cechSimplexOp_cechDiff, cechDiff_coneContr, cechSimplexOp_sub]; rfl
      have hH2 : cechHomotopy hN (k + 2) (cechDiff c) g =
          cechSimplexOp hN (k + 2) (coneContr (g 0) (cechDiff c)) g -
            cechHomotopy hN (k + 1) (coneContr (g 0) (cechDiff c)) g' := rfl
      dsimp only [Pi.sub_apply] at hih
      linarith

/-- **Equivariant Čech–Singular Cohomology Equivalence**: for every inhomogeneous `congElem F₀ N`
`(r + 1)`-cocycle `z`, integrating the Čech–de Rham form `cechForm (cechPullback (toHomog z))`
over affine cone simplices recovers the exact cohomology class `[z]` (`\label{thm:br-bch-cech}`). -/
theorem cech_homotopy_cohom_eq (hN : 1 ≤ N) {r : ℕ}
    {z : (Fin (r + 1) → congElem F₀ N) → ℝ}
    (hz : inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1) z = 0) :
    ∃ b : (Fin r → congElem F₀ N) → ℝ,
      cochainOfRoughFormCong (cechForm hN (cechPullback (toHomog z))) - z =
        inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) r b := by
  let c := toHomog z
  have hc_inv : ∀ (γ : congElem F₀ N) (h : Fin (r + 2) → congElem F₀ N),
      c (fun i ↦ γ * h i) = c h := toHomog_inv z
  have hc_cl : cechDiff c = 0 := by
    dsimp only [c]; rw [← toHomog_d, hz]; funext _; rfl
  let Hc : (Fin (r + 1) → congElem F₀ N) → ℝ := cechHomotopy hN r c
  have hHc_inv : ∀ (γ : congElem F₀ N) (h : Fin (r + 1) → congElem F₀ N),
      Hc (fun i ↦ γ * h i) = Hc h := fun γ h ↦ by
    have heq : (fun u ↦ c fun i ↦ γ⁻¹ * u i) = c := funext fun u ↦ hc_inv γ⁻¹ u
    simpa [Hc, heq] using cechHomotopy_equiv hN r γ c h
  refine ⟨ofHomog Hc, ?_⟩
  rw [← ofHomog_cechDiff hHc_inv]
  funext g
  have hlaw := cechHomotopy_law hN r c (barPrefix g)
  have hH0 : cechHomotopy hN (r + 1) (cechDiff c) (barPrefix g) = 0 := by
    rw [hc_cl]
    have h0 : ∀ m : ℕ, cechHomotopy hN m (0 : (Fin (m + 2) → congElem F₀ N) → ℝ) = 0 := fun m ↦ by
      have hs := cechHomotopy_sub (F₀ := F₀) hN m 0 0
      rw [sub_self, sub_self] at hs; exact hs
    exact congrFun (h0 (r + 1)) (barPrefix g)
  rw [hH0, add_zero] at hlaw
  change cochainOfRoughFormCong (cechForm hN (cechPullback c)) g - z g =
    cechDiff Hc (barPrefix g)
  have hzg : c (barPrefix g) = z g := congrFun (ofHomog_toHomog z) g
  rw [hlaw, hzg]; rfl

end CechSingularHomotopy

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `borelStableMapCong` and
`cech_homotopy_cohom_eq` in degree `1` (`\label{prop:br-bch-ground}`). -/
theorem ground_borel_cech_homotopy :
    borelStableMapCong ℚ 12 1 0 = 0 ∧
      ∃ b : (Fin 0 → congElem ℚ 12) → ℝ,
        cochainOfRoughFormCong
            (cechForm (F₀ := ℚ) (N := 12) (by omega)
              (cechPullback (toHomog (0 : (Fin 1 → congElem ℚ 12) → ℝ)))) - 0 =
          inhomogeneousCochains.d (Rep.trivial ℝ (congElem ℚ 12) ℝ) 0 b :=
  ⟨map_zero _, cech_homotopy_cohom_eq (F₀ := ℚ) (N := 12) (by omega) (map_zero _)⟩

end PaperLib.Algebra.KTheory.BorelRegulator.BorelCechHomotopy

end
