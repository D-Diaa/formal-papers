/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.EnvelopingSmoothJet

import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothAutomorphicConv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
/-!
# Smooth Archimedean Orbit Submodules and Compact Parameter Jet Integration

Smooth archimedean orbit submodules `archSmoothSubmodule`, infinitesimal enveloping operators
`archUEAEndReal` and `archUEAEndHol`, Gårding orbit smoothing of factorized convolutions, and
commutation with group translations, Bochner convolutions, and Hilbert-space adjoints for
$\mathrm{Ad}$-invariant enveloping elements.

## Main declarations

- `archPlaceIsoGLEmb`, `glProjIso`, `archOrbitMap`, `archOrbitMap_unit`, `archSmoothSubmodule`,
  `mem_archSmoothSubmodule_iff`, `archUEAEndReal`, `archUEAEndReal_ι_apply`,
  `archUEAEndHol`, `archUEAEndHol_ι_apply`.
- `map_mem_archSmoothSubmodule`, `archUEAEndReal_map_of_adInvariant`,
  `archUEAEndHol_map_of_adInvariant`,
  `adelicConvOp_mem_archSmoothSubmodule`, `adelicConvOp_adjoint_mem_archSmoothSubmodule`,
  `placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule`,
  `archUEAEndReal_adelicConvOp_of_adInvariant`,
  `archUEAEndReal_adelicConvOp_adjoint_of_adInvariant`,
  `archUEAEndHol_adelicConvOp_of_adInvariant`,
  `archUEAEndHol_adelicConvOp_adjoint_of_adInvariant`.

## Source clarifications

None.
-/
public noncomputable section

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal
open BoundedContinuousFunction Filter Function IsDedekindDomain Matrix
open MeasureTheory hiding RightCosetQuotient
open _root_.NumberField Set TopologicalSpace Topology TauCeti
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open scoped MatrixGroups NNReal _root_.NumberField Pointwise Topology

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet

/-! ### 1. Archimedean Smooth Vector Submodules and Compact Parameter Jet Integration -/
section ArchimedeanSmoothAction

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma continuous_finset_sum_jet {ι X A : Type*} [TopologicalSpace X]
    [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι)
    {f : ι → X → A} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_strongLM_apply {Y F : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Y → F →ₗ[ℝ] F} {B : ℝ}
    (hB : ∀ y v, ‖S y v‖ ≤ B * ‖v‖) (hpt : ∀ v : F, Continuous fun y ↦ S y v) :
    Continuous (fun p : Y × F ↦ S p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, v₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let B' : ℝ := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  have ht : Tendsto (fun y : Y ↦ ‖S y v₀ - S y₀ v₀‖) (𝓝 y₀) (𝓝 0) := by
    have h0 := (continuous_norm.comp
      ((hpt v₀).sub (continuous_const : Continuous fun _ : Y ↦ S y₀ v₀))).tendsto y₀
    simpa only [Function.comp_def, Pi.sub_apply, sub_self, norm_zero] using h0
  have hev : { y : Y | ‖S y v₀ - S y₀ v₀‖ < ε / 2 } ∈ 𝓝 y₀ :=
    ht.eventually (gt_mem_nhds (half_pos hε))
  have hprod :
      { y : Y | ‖S y v₀ - S y₀ v₀‖ < ε / 2 } ×ˢ Metric.ball v₀ (ε / 2 / B') ∈ 𝓝 (y₀, v₀) :=
    prod_mem_nhds hev (Metric.ball_mem_nhds v₀ (div_pos (half_pos hε) hB'_pos))
  filter_upwards [hprod] with p hp
  rcases p with ⟨y, v⟩
  rcases hp with ⟨hy, hv⟩
  change ‖S y v₀ - S y₀ v₀‖ < ε / 2 at hy
  rw [Metric.mem_ball, dist_eq_norm] at hv
  rw [dist_eq_norm]
  have hsplit : S y v - S y₀ v₀ = S y (v - v₀) + (S y v₀ - S y₀ v₀) := by
    rw [map_sub, sub_add_sub_cancel]
  calc ‖S y v - S y₀ v₀‖
      ≤ ‖S y (v - v₀)‖ + ‖S y v₀ - S y₀ v₀‖ := hsplit ▸ norm_add_le _ _
    _ ≤ B' * ‖v - v₀‖ + ‖S y v₀ - S y₀ v₀‖ := by
        gcongr
        exact (hB y (v - v₀)).trans
          (mul_le_mul_of_nonneg_right ((le_max_left B 0).trans (lt_add_one _).le) (norm_nonneg _))
    _ < B' * (ε / 2 / B') + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hv hB'_pos) hy
    _ = ε := by rw [mul_div_cancel₀ _ hB'_pos.ne', add_halves]

private theorem continuous_strongCLM_comp_finDim {Y E F : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Y → F →L[ℝ] F}
    (hpt : ∀ v : F, Continuous fun y ↦ S y v) (L : E →L[ℝ] F) :
    Continuous (fun y : Y ↦ (S y).comp L) := by
  let d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let coordCLM (i : Fin d) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  have hL_eq (y : Y) : (S y).comp L =
      ∑ i : Fin d, ContinuousLinearMap.smulRight (coordCLM i) (S y (L (b i))) := by
    ext x
    have hx : ∑ i : Fin d, (coordCLM i x) • b i = x := b.sum_repr x
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ← map_smul, ← map_sum, hx]
  rw [funext hL_eq]
  exact continuous_finset_sum_jet Finset.univ fun i _ ↦
    (ContinuousLinearMap.smulRightL ℝ E F (coordCLM i)).continuous.comp (hpt (L (b i)))

private theorem continuous_strongCLM_compMultilinear_fin {Y : Type*} [TopologicalSpace Y]
    (d : ℕ) :
    ∀ (k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Y → F →L[ℝ] F} {B : ℝ},
      (∀ y v, ‖S y v‖ ≤ B * ‖v‖) → (∀ v : F, Continuous fun y ↦ S y v) →
      Continuous (fun p : Y × ((Fin d → ℝ) [×k]→L[ℝ] F) ↦
        (S p.1).compContinuousMultilinearMap p.2)
  | 0, F, _, _, S, B, hB, hpt => by
    let e0 := (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) F).toContinuousLinearEquiv
    have heq (p : Y × ((Fin d → ℝ) [×0]→L[ℝ] F)) :
        (S p.1).compContinuousMultilinearMap p.2 = e0.symm (S p.1 (e0 p.2)) := by
      ext v
      simp [e0, Subsingleton.elim v 0]
    rw [funext heq]
    exact e0.symm.continuous.comp
      ((continuous_strongLM_apply (S := fun y ↦ (S y).toLinearMap) hB hpt).comp
        (continuous_fst.prodMk (e0.continuous.comp continuous_snd)))
  | k + 1, F, _, _, S, B, hB, hpt => by
    let E0 := Fin d → ℝ
    let ek := (continuousMultilinearCurryRightEquiv' ℝ k E0 F).toContinuousLinearEquiv
    let S' : Y → (E0 →L[ℝ] F) →L[ℝ] (E0 →L[ℝ] F) := fun y ↦ (S y).postcomp E0
    have hS'_B (y : Y) (L : E0 →L[ℝ] F) : ‖S' y L‖ ≤ max B 0 * ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
        calc ‖S y (L x)‖ ≤ B * ‖L x‖ := hB y (L x)
          _ ≤ max B 0 * (‖L‖ * ‖x‖) :=
              mul_le_mul (le_max_left B 0) (L.le_opNorm x) (norm_nonneg _) (le_max_right B 0)
          _ = max B 0 * ‖L‖ * ‖x‖ := by ring
    have hS'_pt (L : E0 →L[ℝ] F) : Continuous (fun y : Y ↦ S' y L) :=
      continuous_strongCLM_comp_finDim hpt L
    have heq (p : Y × (E0 [×k + 1]→L[ℝ] F)) :
        (S p.1).compContinuousMultilinearMap p.2 =
          ek.symm ((S' p.1).compContinuousMultilinearMap (ek p.2)) := by
      ext v
      change S p.1 (p.2 v) = S p.1 (p.2 (Fin.snoc (Fin.init v) (v (Fin.last k))))
      rw [Fin.snoc_init_self]
    rw [funext heq]
    have h1 : Continuous (fun p : Y × (E0 [×k + 1]→L[ℝ] F) ↦ (p.1, ek p.2)) :=
      continuous_fst.prodMk (ek.continuous.comp continuous_snd)
    have h2 : Continuous (fun q : Y × (E0 [×k]→L[ℝ] (E0 →L[ℝ] F)) ↦
        (S' q.1).compContinuousMultilinearMap q.2) :=
      continuous_strongCLM_compMultilinear_fin d k hS'_B hS'_pt
    exact ek.symm.continuous.comp (h2.comp h1)

private theorem continuous_strongCLM_compMultilinear {Y E F : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) {S : Y → F →L[ℝ] F} {B : ℝ}
    (hB : ∀ y v, ‖S y v‖ ≤ B * ‖v‖) (hpt : ∀ v : F, Continuous fun y ↦ S y v) :
    Continuous (fun p : Y × (E [×k]→L[ℝ] F) ↦ (S p.1).compContinuousMultilinearMap p.2) := by
  let d := Module.finrank ℝ E
  let eE : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let pre := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin k ↦ eE.symm.toContinuousLinearMap)
  let post := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin k ↦ eE.toContinuousLinearMap)
  have heq (p : Y × (E [×k]→L[ℝ] F)) :
      (S p.1).compContinuousMultilinearMap p.2 =
        post ((S p.1).compContinuousMultilinearMap (pre p.2)) := by
    ext v
    simp [pre, post, ContinuousLinearEquiv.symm_apply_apply]
  rw [funext heq]
  exact post.continuous.comp
    ((continuous_strongCLM_compMultilinear_fin d k hB hpt).comp
      (continuous_fst.prodMk (pre.continuous.comp continuous_snd)))

private theorem continuous_compCLM_diag {Y E F : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {C : Y → E →L[ℝ] E} (hC : Continuous C) :
    Continuous (fun p : Y × (E [×k]→L[ℝ] F) ↦
      p.2.compContinuousLinearMap (fun _ : Fin k ↦ C p.1)) := by
  let M_comp := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin k ↦ E) (fun _ : Fin k ↦ E) F
  have heq (p : Y × (E [×k]→L[ℝ] F)) :
      p.2.compContinuousLinearMap (fun _ : Fin k ↦ C p.1) =
        M_comp (fun _ : Fin k ↦ C p.1) p.2 := rfl
  rw [funext heq]
  exact isBoundedBilinearMap_apply.continuous.comp
    ((M_comp.cont.comp (continuous_pi fun _ ↦ hC.comp continuous_fst)).prodMk continuous_snd)

private lemma continuous_matLCLM (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) :
    Continuous (matLCLM : Matrix (Fin n) (Fin n) 𝕂 →
      Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂) := by
  let L_hom : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ]
      Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
    LinearMap.mkContinuous
      { toFun := matLCLM
        map_add' A B := ContinuousLinearMap.ext fun M ↦ Matrix.add_mul A B M
        map_smul' r A := ContinuousLinearMap.ext fun M ↦ Matrix.smul_mul r A M }
      1 fun A ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun M ↦ norm_mul_le A M
  exact L_hom.continuous

private lemma continuous_matRCLM (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) :
    Continuous (matRCLM : Matrix (Fin n) (Fin n) 𝕂 →
      Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂) := by
  let R_hom : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ]
      Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
    LinearMap.mkContinuous
      { toFun := matRCLM
        map_add' A B := ContinuousLinearMap.ext fun M ↦ Matrix.mul_add M A B
        map_smul' r A := ContinuousLinearMap.ext fun M ↦ Matrix.mul_smul M r A }
      1 fun A ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun M ↦
          (norm_mul_le M A).trans_eq (mul_comm ‖M‖ ‖A‖)
  exact R_hom.continuous

private lemma continuous_conjMatCLM (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) :
    Continuous (conjMatCLM : GL (Fin n) 𝕂 →
      Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂) := by
  let compBilin := ContinuousLinearMap.compL ℝ
    (Matrix (Fin n) (Fin n) 𝕂) (Matrix (Fin n) (Fin n) 𝕂) (Matrix (Fin n) (Fin n) 𝕂)
  exact isBoundedBilinearMap_apply.continuous.comp
    ((compBilin.continuous.comp ((continuous_matRCLM 𝕂 n).comp Units.continuous_val)).prodMk
      ((continuous_matLCLM 𝕂 n).comp (Units.continuous_val.comp continuous_inv)))

private lemma continuousOn_conjJet_iteratedFDeriv {Y G 𝕂 : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [Group G] [TopologicalSpace G] [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    {ξ : Y → G} (hξ : Continuous ξ) {β : Y → GL (Fin n) 𝕂} (hβ : Continuous β)
    {κ : Y → ℂ} (hκ : Continuous κ) (f : SmoothUGLVec 𝕂 n H) (k : ℕ) :
    ContinuousOn
      (fun p : Y × Matrix (Fin n) (Fin n) 𝕂 ↦
        iteratedFDeriv ℝ k (conjJet (β p.1) (κ p.1 • π (ξ p.1)) f).1 p.2)
      (Set.univ ×ˢ matUGL 𝕂 n) := by
  let E := Matrix (Fin n) (Fin n) 𝕂
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  obtain ⟨Mκ, hMκ⟩ := isCompact_univ.exists_bound_of_continuousOn hκ.continuousOn
  let S : Y → H →L[ℝ] H := fun y ↦ (κ y • π (ξ y)).restrictScalars ℝ
  have hS_B (y : Y) (v : H) : ‖S y v‖ ≤ max Mκ 0 * ‖v‖ := by
    change ‖κ y • π (ξ y) v‖ ≤ _
    rw [norm_smul, hu.norm_map]
    exact mul_le_mul_of_nonneg_right
      ((hMκ y (Set.mem_univ y)).trans (le_max_left Mκ 0)) (norm_nonneg v)
  have hS_pt (v : H) : Continuous (fun y : Y ↦ S y v) := hκ.smul ((hcont v).comp hξ)
  have hC_cont : Continuous (fun y : Y ↦ conjMatCLM (β y)) :=
    (continuous_conjMatCLM 𝕂 n).comp hβ
  have hjet_eq (p : Y × E) (hp : p ∈ Set.univ ×ˢ matUGL 𝕂 n) :
      iteratedFDeriv ℝ k (conjJet (β p.1) (κ p.1 • π (ξ p.1)) f).1 p.2 =
        (S p.1).compContinuousMultilinearMap
          ((iteratedFDeriv ℝ k f.1 (conjMatCLM (β p.1) p.2)).compContinuousLinearMap
            (fun _ : Fin k ↦ conjMatCLM (β p.1))) := by
    have hCM : conjMatCLM (β p.1) p.2 ∈ matUGL 𝕂 n :=
      (isUnit_conjMatCLM_iff (β p.1) p.2).mpr hp.2
    have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f.1 (conjMatCLM (β p.1) p.2) :=
      f.2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hCM)
    have hcomp_at : ContDiffAt ℝ (⊤ : ℕ∞) (f.1 ∘ conjMatCLM (β p.1)) p.2 :=
      hf_at.comp p.2 (conjMatCLM (β p.1)).contDiff.contDiffAt
    have hcle_clm : (conjMatCLE (β p.1) : E →L[ℝ] E) = conjMatCLM (β p.1) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have hcle_fn : (conjMatCLE (β p.1) : E → E) = conjMatCLM (β p.1) := funext fun _ ↦ rfl
    have hr_cle := (conjMatCLE (β p.1)).iteratedFDerivWithin_comp_right f.1 uniqueDiffOn_univ
      (x := p.2) (Set.mem_univ _) k
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ, hcle_clm, hcle_fn] at hr_cle
    exact ((S p.1).iteratedFDeriv_comp_left hcomp_at (by simp)).trans (congrArg _ hr_cle)
  have hdf_on : ContinuousOn (iteratedFDeriv ℝ k f.1) (matUGL 𝕂 n) :=
    (f.2.1.continuousOn_iteratedFDerivWithin (m := k) (by simp)
      (isOpen_matUGL 𝕂 n).uniqueDiffOn).congr
      fun M hM ↦ (iteratedFDerivWithin_of_isOpen k (isOpen_matUGL 𝕂 n) hM).symm
  have harg_cont : Continuous (fun p : Y × E ↦ conjMatCLM (β p.1) p.2) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((hC_cont.comp continuous_fst).prodMk continuous_snd)
  have hmaps : Set.MapsTo (fun p : Y × E ↦ conjMatCLM (β p.1) p.2)
      (Set.univ ×ˢ matUGL 𝕂 n) (matUGL 𝕂 n) :=
    fun p hp ↦ (isUnit_conjMatCLM_iff (β p.1) p.2).mpr hp.2
  have hmid : ContinuousOn
      (fun p : Y × E ↦
        (iteratedFDeriv ℝ k f.1 (conjMatCLM (β p.1) p.2)).compContinuousLinearMap
          (fun _ : Fin k ↦ conjMatCLM (β p.1)))
      (Set.univ ×ˢ matUGL 𝕂 n) :=
    (continuous_compCLM_diag k hC_cont).comp_continuousOn
      (continuousOn_fst.prodMk (hdf_on.comp harg_cont.continuousOn hmaps))
  exact ((continuous_strongCLM_compMultilinear k hS_B hS_pt).comp_continuousOn
    (continuousOn_fst.prodMk hmid)).congr fun p hp ↦ hjet_eq p hp

private def GoodJetFam {Y G 𝕂 : Type*} [TopologicalSpace Y]
    [Group G] [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (ξ : Y → G) (β : Y → GL (Fin n) 𝕂) :
    Submodule ℂ (Y → SmoothUGLVec 𝕂 n H) :=
  Submodule.span ℂ
    { F | ∃ (κ : Y → ℂ) (_ : Continuous κ) (f : SmoothUGLVec 𝕂 n H),
      F = fun y ↦ conjJet (β y) (κ y • π (ξ y)) f }

private lemma continuousOn_goodJetFam_iteratedFDeriv {Y G 𝕂 : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [Group G] [TopologicalSpace G] [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    {ξ : Y → G} (hξ : Continuous ξ) {β : Y → GL (Fin n) 𝕂} (hβ : Continuous β)
    {F : Y → SmoothUGLVec 𝕂 n H} (hF : F ∈ GoodJetFam π ξ β) (k : ℕ) :
    ContinuousOn
      (fun p : Y × Matrix (Fin n) (Fin n) 𝕂 ↦ iteratedFDeriv ℝ k (F p.1).1 p.2)
      (Set.univ ×ˢ matUGL 𝕂 n) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨κ, hκ, f, rfl⟩
    exact continuousOn_conjJet_iteratedFDeriv π hunit hcont hξ hβ hκ f k
  · refine (continuousOn_const
      (c := (0 : Matrix (Fin n) (Fin n) 𝕂 [×k]→L[ℝ] H))).congr fun p _ ↦ ?_
    simp
  · intro F₁ F₂ _ _ h₁ h₂
    refine (h₁.add h₂).congr fun p ⟨_, hp₂⟩ ↦ ?_
    have hd₁ := (F₁ p.1).2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hp₂)
    have hd₂ := (F₂ p.1).2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hp₂)
    exact iteratedFDeriv_add_apply (hd₁.of_le (by simp)) (hd₂.of_le (by simp))
  · intro c F₀ _ h₀
    let Lc : H →L[ℝ] H := (c • ContinuousLinearMap.id ℂ H).restrictScalars ℝ
    have hLc_cont : Continuous (fun m : Matrix (Fin n) (Fin n) 𝕂 [×k]→L[ℝ] H ↦
        Lc.compContinuousMultilinearMap m) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin k ↦ Matrix (Fin n) (Fin n) 𝕂) H H Lc).continuous
    refine (hLc_cont.comp_continuousOn h₀).congr fun p ⟨_, hp₂⟩ ↦ ?_
    have hd₀ := (F₀ p.1).2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hp₂)
    exact Lc.iteratedFDeriv_comp_left hd₀ (by simp)

private def goodJetIntegral {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {G : Type*} [Group G] [TopologicalSpace G]
    {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    {ξ : Y → G} (hξ : Continuous ξ) {β : Y → GL (Fin n) 𝕂} (hβ : Continuous β)
    {F : Y → SmoothUGLVec 𝕂 n H} (hF : F ∈ GoodJetFam π ξ β) :
    SmoothUGLVec 𝕂 n H :=
  ⟨fun M ↦ ∫ y : Y, (F y).1 M ∂ν,
    TauCeti.contDiffOn_integral_of_continuous_jets (μ := ν) (isOpen_matUGL 𝕂 n)
      (fun y ↦ (F y).2.1)
      (continuousOn_goodJetFam_iteratedFDeriv π hunit hcont hξ hβ hF),
    fun M hM ↦ by simp_rw [(F _).2.2 M hM, integral_zero]⟩

private lemma integrable_goodJetFam_eval {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {G : Type*} [Group G] [TopologicalSpace G]
    {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    {ξ : Y → G} (hξ : Continuous ξ) {β : Y → GL (Fin n) 𝕂} (hβ : Continuous β)
    {F : Y → SmoothUGLVec 𝕂 n H} (hF : F ∈ GoodJetFam π ξ β)
    (M : Matrix (Fin n) (Fin n) 𝕂) :
    Integrable (fun y : Y ↦ (F y).1 M) ν := by
  by_cases hM : IsUnit M
  · have hc0 := (continuousOn_goodJetFam_iteratedFDeriv π hunit hcont hξ hβ hF 0)
      |>.comp_continuous (continuous_id.prodMk continuous_const) fun y ↦ ⟨Set.mem_univ y, hM⟩
    exact (((continuousMultilinearCurryFin0 ℝ _ H).continuous.comp hc0).congr
      fun _ ↦ by simp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · simp_rw [(F _).2.2 M hM]
    exact integrable_zero _ _ _

private lemma rightJetEnd_goodJetFam_mem_and_integral {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν]
    {G : Type*} [Group G] [TopologicalSpace G]
    {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    {ξ : Y → G} (hξ : Continuous ξ) {β : Y → GL (Fin n) 𝕂} (hβ : Continuous β)
    (X : Matrix (Fin n) (Fin n) 𝕂) {F : Y → SmoothUGLVec 𝕂 n H} (hF : F ∈ GoodJetFam π ξ β) :
    (fun y ↦ rightJetEnd X (F y)) ∈ GoodJetFam π ξ β ∧
      ∀ M, (rightJetEnd X (goodJetIntegral ν π hunit hcont hξ hβ hF)).1 M =
        ∫ y : Y, (rightJetEnd X (F y)).1 M ∂ν := by
  refine ⟨?_, fun M ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨κ, hκ, f, rfl⟩
      let E := Matrix (Fin n) (Fin n) 𝕂
      let d := Module.finrank ℝ E
      let b := Module.finBasis ℝ E
      let coordCLM (i : Fin d) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
      let A_mat : Y → E := fun y ↦ ((β y)⁻¹ : GL (Fin n) 𝕂).val * X * (β y).val
      have hA_cont : Continuous A_mat :=
        (((Units.continuous_val.comp (continuous_inv.comp hβ)).mul continuous_const).mul
          (Units.continuous_val.comp hβ))
      let κs (i : Fin d) (y : Y) : ℂ := (coordCLM i (A_mat y) : ℂ) * κ y
      have hκs (i : Fin d) : Continuous (κs i) :=
        (Complex.continuous_ofReal.comp ((coordCLM i).continuous.comp hA_cont)).mul hκ
      have hsum_end : ∀ (s : Finset (Fin d)) (y : Y),
          rightJetEnd (∑ i ∈ s, coordCLM i (A_mat y) • b i) f =
            ∑ i ∈ s, (coordCLM i (A_mat y) : ℂ) • rightJetEnd (b i) f := fun s y ↦ by
        induction s using Finset.induction_on with
        | empty =>
          have h0 : (rightJetEnd (0 : E) : Module.End ℂ (SmoothUGLVec 𝕂 n H)) = 0 := by
            simpa using rightJetEnd_map_real_smul (0 : ℝ) (0 : E) (H := H)
          simp [h0]
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, rightJetEnd_map_add, rightJetEnd_map_real_smul,
            LinearMap.add_apply, LinearMap.smul_apply, ih, Finset.sum_insert hat]
      have heq_fn : (fun y : Y ↦ rightJetEnd X (conjJet (β y) (κ y • π (ξ y)) f)) =
          ∑ i : Fin d, fun y : Y ↦ conjJet (β y) (κs i y • π (ξ y)) (rightJetEnd (b i) f) := by
        ext y M
        have h1 : rightJetEnd X (conjJet (β y) (κ y • π (ξ y)) f) =
            ∑ i : Fin d, conjJet (β y) (κs i y • π (ξ y)) (rightJetEnd (b i) f) := by
          rw [rightJetEnd_conjJet]
          change conjJet (β y) (κ y • π (ξ y)) (rightJetEnd (A_mat y) f) = _
          rw [← b.sum_repr (A_mat y)]
          change conjJet (β y) (κ y • π (ξ y))
              (rightJetEnd (∑ i : Fin d, coordCLM i (A_mat y) • b i) f) = _
          rw [hsum_end Finset.univ y, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Subtype.ext <| funext fun N ↦ ?_
          change (κ y • π (ξ y)) (((coordCLM i (A_mat y) : ℂ) • rightJetEnd (b i) f).1 _) =
            (κs i y • π (ξ y)) ((rightJetEnd (b i) f).1 _)
          simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, ContinuousLinearMap.map_smul,
            smul_apply, smul_smul, κs, mul_comm (κ y)]
        rw [congrArg (fun g : SmoothUGLVec 𝕂 n H ↦ g.1 M) h1]
        have hcoe (s : Finset (Fin d)) :
            (∑ i ∈ s, conjJet (β y) (κs i y • π (ξ y)) (rightJetEnd (b i) f)).1 M =
            ((∑ i ∈ s, fun y' : Y ↦
              conjJet (β y') (κs i y' • π (ξ y')) (rightJetEnd (b i) f)) y).1 M := by
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            rfl
          | insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.sum_insert hat, Pi.add_apply, Submodule.coe_add,
              Submodule.coe_add, Pi.add_apply, Pi.add_apply, ih]
        exact hcoe Finset.univ
      rw [heq_fn]
      exact sum_mem fun i _ ↦ Submodule.subset_span ⟨κs i, hκs i, rightJetEnd (b i) f, rfl⟩
    · have hz : (fun y : Y ↦ rightJetEnd X ((0 : Y → SmoothUGLVec 𝕂 n H) y)) = 0 :=
        funext fun _ ↦ map_zero _
      rw [hz]
      exact zero_mem _
    · intro F₁ F₂ _ _ h₁ h₂
      have ha : (fun y ↦ rightJetEnd X ((F₁ + F₂) y)) =
          (fun y ↦ rightJetEnd X (F₁ y)) + (fun y ↦ rightJetEnd X (F₂ y)) :=
        funext fun _ ↦ map_add _ _ _
      rw [ha]
      exact add_mem h₁ h₂
    · intro c F₀ _ h₀
      have hs : (fun y ↦ rightJetEnd X ((c • F₀) y)) = c • fun y ↦ rightJetEnd X (F₀ y) :=
        funext fun _ ↦ LinearMap.map_smul _ _ _
      rw [hs]
      exact Submodule.smul_mem _ c h₀
  · by_cases hM : IsUnit M
    · let E := Matrix (Fin n) (Fin n) 𝕂
      have hjets := continuousOn_goodJetFam_iteratedFDeriv π hunit hcont hξ hβ hF
      have hit := TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := ν)
        (isOpen_matUGL 𝕂 n) (fun y ↦ (F y).2.1) hjets 1 hM
      let ev1 : (E [×1]→L[ℝ] H) →L[ℝ] H :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) H (fun _ ↦ M * X)
      have hcont_jet : Continuous (fun y : Y ↦ iteratedFDeriv ℝ 1 (F y).1 M) :=
        (hjets 1).comp_continuous (continuous_id.prodMk continuous_const)
          fun y ↦ ⟨Set.mem_univ y, hM⟩
      have hcomm := ev1.integral_comp_comm
        (hcont_jet.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := ν))
      change rightJetDeriv X (fun N ↦ ∫ y : Y, (F y).1 N ∂ν) M =
        ∫ y : Y, rightJetDeriv X (F y).1 M ∂ν
      simp only [rightJetDeriv_of_isUnit _ _ hM]
      have hlhs : fderiv ℝ (fun N ↦ ∫ y : Y, (F y).1 N ∂ν) M (M * X) =
          ev1 (iteratedFDeriv ℝ 1 (fun N ↦ ∫ y : Y, (F y).1 N ∂ν) M) := by
        dsimp only [ev1]
        rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply]
      rw [hlhs, hit, ← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [ev1]
      rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply]
    · change rightJetDeriv X _ M = ∫ y : Y, rightJetDeriv X _ M ∂ν
      simp only [rightJetDeriv_of_not_isUnit _ _ hM, integral_zero]

private lemma ueaJet_goodJetIntegral {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {G : Type*} [Group G] [TopologicalSpace G]
    {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : G ↦ π g x))
    {ξ : Y → G} (hξ : Continuous ξ) {β : Y → GL (Fin n) 𝕂} (hβ : Continuous β)
    (D : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (SmoothUGLVec 𝕂 n H))
    {c₁ c₂ : ℂ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) 𝕂}
    (hD_ι : ∀ X, D (UniversalEnvelopingAlgebra.ι ℂ X) =
      c₁ • rightJetEnd (A₁ X) + c₂ • rightJetEnd (A₂ X))
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ∀ {F : Y → SmoothUGLVec 𝕂 n H} (hF : F ∈ GoodJetFam π ξ β),
      (fun y ↦ D Z (F y)) ∈ GoodJetFam π ξ β ∧
        ∀ M, (D Z (goodJetIntegral ν π hunit hcont hξ hβ hF)).1 M =
          ∫ y : Y, (D Z (F y)).1 M ∂ν := by
  refine uea_induction
    (P := fun Z ↦ ∀ {F : Y → SmoothUGLVec 𝕂 n H} (hF : F ∈ GoodJetFam π ξ β),
      (fun y ↦ D Z (F y)) ∈ GoodJetFam π ξ β ∧
        ∀ M, (D Z (goodJetIntegral ν π hunit hcont hξ hβ hF)).1 M =
          ∫ y : Y, (D Z (F y)).1 M ∂ν)
    (fun r {F} hF ↦ ⟨by
        have hs : (fun y ↦ D (algebraMap ℂ _ r) (F y)) = r • F :=
          funext fun _ ↦ by simp [AlgHom.commutes]
        exact hs ▸ Submodule.smul_mem _ r hF,
      fun M ↦ by
        simp only [AlgHom.commutes, Module.algebraMap_end_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply]
        exact (integral_smul r _).symm⟩)
    (fun X {F} hF ↦ ?_)
    (fun a b ha hb {F} hF ↦ ?_)
    (fun a b ha hb {F} hF ↦ ?_) Z
  · obtain ⟨hm₁, hi₁⟩ := rightJetEnd_goodJetFam_mem_and_integral ν π hunit hcont hξ hβ (A₁ X) hF
    obtain ⟨hm₂, hi₂⟩ := rightJetEnd_goodJetFam_mem_and_integral ν π hunit hcont hξ hβ (A₂ X) hF
    have hfn : (fun y ↦ D (UniversalEnvelopingAlgebra.ι ℂ X) (F y)) =
        c₁ • (fun y ↦ rightJetEnd (A₁ X) (F y)) + c₂ • (fun y ↦ rightJetEnd (A₂ X) (F y)) :=
      funext fun y ↦ by rw [hD_ι]; rfl
    refine ⟨by rw [hfn]; exact add_mem (Submodule.smul_mem _ c₁ hm₁) (Submodule.smul_mem _ c₂ hm₂),
      fun M ↦ ?_⟩
    have hint₁ : Integrable (fun y : Y ↦ c₁ • (rightJetEnd (A₁ X) (F y)).1 M) ν :=
      (integrable_goodJetFam_eval ν π hunit hcont hξ hβ hm₁ M).smul c₁
    have hint₂ : Integrable (fun y : Y ↦ c₂ • (rightJetEnd (A₂ X) (F y)).1 M) ν :=
      (integrable_goodJetFam_eval ν π hunit hcont hξ hβ hm₂ M).smul c₂
    rw [hD_ι]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, hi₁ M, hi₂ M]
    rw [← integral_smul, ← integral_smul, ← integral_add hint₁ hint₂]
  · obtain ⟨hFb, hib⟩ := hb hF
    obtain ⟨hFab, hiab⟩ := ha hFb
    have hint_eq : D b (goodJetIntegral ν π hunit hcont hξ hβ hF) =
        goodJetIntegral ν π hunit hcont hξ hβ hFb :=
      Subtype.ext (funext hib)
    refine ⟨by simpa only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply] using hFab,
      fun M ↦ ?_⟩
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hint_eq, hiab M]
    rfl
  · obtain ⟨hFa, hia⟩ := ha hF
    obtain ⟨hFb, hib⟩ := hb hF
    have hint_a := integrable_goodJetFam_eval ν π hunit hcont hξ hβ hFa
    have hint_b := integrable_goodJetFam_eval ν π hunit hcont hξ hβ hFb
    have hfn : (fun y ↦ D (a + b) (F y)) = (fun y ↦ D a (F y)) + (fun y ↦ D b (F y)) :=
      funext fun _ ↦ by simp [map_add]
    refine ⟨hfn ▸ add_mem hFa hFb, fun M ↦ ?_⟩
    rw [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hia M, hib M,
      ← integral_add (hint_a M) (hint_b M)]
    rfl

/-- Single-place archimedean group embedding $\mathrm{GL}_n(\mathbb{K}) \to
\mathrm{GL}_n(\mathbb{A}_F)$ along $e : F_w \simeq_{+*} \mathbb{K}$. -/
def archPlaceIsoGLEmb {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂) :
    GL (Fin n) 𝕂 →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  (archPlaceGLEmb F n w).comp (Matrix.GeneralLinearGroup.map e.symm.toRingHom)

/-- Pointwise group-homomorphism formula for `archPlaceIsoGLEmb`. -/
theorem archPlaceIsoGLEmb_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂) (u : GL (Fin n) 𝕂) :
    archPlaceIsoGLEmb (F := F) e u =
      archPlaceGLEmb F n w (Matrix.GeneralLinearGroup.map e.symm.toRingHom u) := by rfl

/-- Place projection $\mathrm{GL}_n(\mathbb{A}_F) \to \mathrm{GL}_n(\mathbb{K})$ along
$e : F_w \simeq_{+*} \mathbb{K}$. -/
def glProjIso {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) 𝕂 :=
  (Matrix.GeneralLinearGroup.map e.toRingHom).comp (glProjCompletion F n w)

private lemma continuous_glProjIso {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) :
    Continuous (glProjIso (n := n) e) := by
  have hc_w : Continuous (glProjCompletion F n w) := continuous_glProjCompletion F n w
  have h1 : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
      ((glProjCompletion F n w g).val).map e) :=
    Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) 𝕂 ▸
      (Units.continuous_val.comp hc_w).matrix_map he
  have h2 : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
      (((glProjCompletion F n w g)⁻¹).val).map e) :=
    Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) 𝕂 ▸
      (Units.continuous_val.comp (continuous_inv.comp hc_w)).matrix_map he
  exact Units.continuous_iff.mpr ⟨h1, h2⟩

private lemma archPlaceIsoGLEmb_conj_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (u : GL (Fin n) 𝕂) :
    archPlaceIsoGLEmb e u * g =
      g * archPlaceIsoGLEmb e ((glProjIso e g)⁻¹ * u * glProjIso e g) := by
  dsimp only [archPlaceIsoGLEmb, glProjIso, MonoidHom.comp_apply]
  rw [archPlaceGLEmb_conj_mul]
  congr 2
  rw [map_mul, map_mul, map_inv]
  have hid : Matrix.GeneralLinearGroup.map e.symm.toRingHom
      (Matrix.GeneralLinearGroup.map e.toRingHom (glProjCompletion F n w g)) =
      glProjCompletion F n w g :=
    Units.ext <| Matrix.ext fun i j ↦ e.symm_apply_apply _
  rw [hid]

/-- Extended archimedean orbit map $M \mapsto \pi(\iota_{w, e}(M)) v$ on $M_n(\mathbb{K})$
(extended by $0$ outside $\mathrm{GL}_n(\mathbb{K})$). -/
def archOrbitMap {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    H →ₗ[ℂ] (Matrix (Fin n) (Fin n) 𝕂 → H) where
  toFun v M :=
    have := Classical.propDecidable (IsUnit M)
    if hM : IsUnit M then π (archPlaceIsoGLEmb e hM.unit) v else 0
  map_add' v₁ v₂ := funext fun M ↦ by
    classical
    change (if hM : IsUnit M then π (archPlaceIsoGLEmb e hM.unit) (v₁ + v₂) else 0) =
      (if hM : IsUnit M then π (archPlaceIsoGLEmb e hM.unit) v₁ else 0) +
        (if hM : IsUnit M then π (archPlaceIsoGLEmb e hM.unit) v₂ else 0)
    by_cases hM : IsUnit M <;> simp [hM, map_add]
  map_smul' c v := funext fun M ↦ by
    classical
    change (if hM : IsUnit M then π (archPlaceIsoGLEmb e hM.unit) (c • v) else 0) =
      c • (if hM : IsUnit M then π (archPlaceIsoGLEmb e hM.unit) v else 0)
    by_cases hM : IsUnit M <;> simp [hM]

/-- Evaluation of `archOrbitMap` at an invertible matrix $u \in \mathrm{GL}_n(\mathbb{K})$. -/
@[simp, grind =]
theorem archOrbitMap_unit {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (v : H) (u : GL (Fin n) 𝕂) :
    archOrbitMap e π v u.val = π (archPlaceIsoGLEmb e u) v := by
  classical
  have hM : IsUnit u.val := u.isUnit
  change (if h : IsUnit u.val then π (archPlaceIsoGLEmb e h.unit) v else 0) = _
  simp [hM]

private lemma archOrbitMap_one {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v : H) :
    archOrbitMap e π v 1 = v := by
  simpa using archOrbitMap_unit e π v 1

private lemma archOrbitMap_not_isUnit {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v : H)
    {M : Matrix (Fin n) (Fin n) 𝕂} (hM : ¬ IsUnit M) :
    archOrbitMap e π v M = 0 := by
  classical
  change (if h : IsUnit M then π (archPlaceIsoGLEmb e h.unit) v else 0) = 0
  simp [hM]

private lemma archOrbitMap_map_adelic {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (v : H) (M : Matrix (Fin n) (Fin n) 𝕂) :
    archOrbitMap e π (π g v) M = π g (archOrbitMap e π v (conjMatCLM (glProjIso e g) M)) := by
  by_cases hM : IsUnit M
  · obtain ⟨u, rfl⟩ := hM
    have hcu : conjMatCLM (glProjIso e g) u.val =
        ((glProjIso e g)⁻¹ * u * glProjIso e g).val := rfl
    rw [archOrbitMap_unit, hcu, archOrbitMap_unit]
    calc π (archPlaceIsoGLEmb e u) (π g v)
        = π (archPlaceIsoGLEmb e u * g) v := by
            rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      _ = π (g * archPlaceIsoGLEmb e ((glProjIso e g)⁻¹ * u * glProjIso e g)) v := by
            rw [archPlaceIsoGLEmb_conj_mul]
      _ = π g (π (archPlaceIsoGLEmb e ((glProjIso e g)⁻¹ * u * glProjIso e g)) v) := by
            rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  · have hCM : ¬ IsUnit (conjMatCLM (glProjIso e g) M) :=
      mt (isUnit_conjMatCLM_iff (glProjIso e g) M).mp hM
    rw [archOrbitMap_not_isUnit e π _ hM, archOrbitMap_not_isUnit e π _ hCM, map_zero]

/-- Submodule of vectors in $H$ with smooth archimedean orbit along $e : F_w \simeq_{+*}
\mathbb{K}$. -/
def archSmoothSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    Submodule ℂ H :=
  (SmoothUGLVec 𝕂 n H).comap (archOrbitMap e π)

/-- Characterization of membership in `archSmoothSubmodule e π` by smoothness on `matUGL 𝕂 n`. -/
theorem mem_archSmoothSubmodule_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (v : H) :
    v ∈ archSmoothSubmodule e π ↔ ContDiffOn ℝ (⊤ : ℕ∞) (archOrbitMap e π v) (matUGL 𝕂 n) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hM ↦ archOrbitMap_not_isUnit e π v hM⟩⟩

private def toSmoothJet {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    archSmoothSubmodule e π →ₗ[ℂ] SmoothUGLVec 𝕂 n H where
  toFun v := ⟨archOrbitMap e π v.1, v.2⟩
  map_add' v₁ v₂ := Subtype.ext (map_add (archOrbitMap e π) v₁.1 v₂.1)
  map_smul' c v := Subtype.ext ((archOrbitMap e π).map_smul c v.1)

private lemma leftMulJet_toSmoothJet {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (u₀ : GL (Fin n) 𝕂) (v : archSmoothSubmodule e π) :
    leftMulJet u₀ (toSmoothJet e π v) =
      mapCLMJet (π (archPlaceIsoGLEmb e u₀)) (toSmoothJet e π v) := by
  ext M
  by_cases hM : IsUnit M
  · obtain ⟨u, rfl⟩ := hM
    change archOrbitMap e π v.1 ((u₀ * u).val) =
      π (archPlaceIsoGLEmb e u₀) (archOrbitMap e π v.1 u.val)
    rw [archOrbitMap_unit, archOrbitMap_unit, map_mul, map_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  · have huM : ¬ IsUnit (matLCLM u₀.val M) := fun ⟨u, hu⟩ ↦ hM ⟨u₀⁻¹ * u, by
      calc (u₀⁻¹ * u).val = (u₀⁻¹ : GL (Fin n) 𝕂).val * u.val := rfl
        _ = (u₀⁻¹ : GL (Fin n) 𝕂).val * (u₀.val * M) := by rw [hu, matLCLM_apply]
        _ = M := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
    change archOrbitMap e π v.1 (matLCLM u₀.val M) =
      π (archPlaceIsoGLEmb e u₀) (archOrbitMap e π v.1 M)
    rw [archOrbitMap_not_isUnit e π _ huM, archOrbitMap_not_isUnit e π _ hM, map_zero]

private lemma archOrbitMap_ueaJet_one {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (D : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (SmoothUGLVec 𝕂 n H))
    (hD_lm : ∀ Z,
      (∀ (u₀ : GL (Fin n) 𝕂) (f : SmoothUGLVec 𝕂 n H),
        D Z (leftMulJet u₀ f) = leftMulJet u₀ (D Z f)) ∧
      (∀ (L : H →L[ℂ] H) (f : SmoothUGLVec 𝕂 n H),
        D Z (mapCLMJet L f) = mapCLMJet L (D Z f)))
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) (v : archSmoothSubmodule e π) :
    archOrbitMap e π ((D Z (toSmoothJet e π v)).1 1) = (D Z (toSmoothJet e π v)).1 := by
  ext M
  by_cases hM : IsUnit M
  · obtain ⟨u₀, rfl⟩ := hM
    rw [archOrbitMap_unit]
    change (mapCLMJet (π (archPlaceIsoGLEmb e u₀)) (D Z (toSmoothJet e π v))).1 1 = _
    rw [← (hD_lm Z).2, ← leftMulJet_toSmoothJet, (hD_lm Z).1]
    change (D Z (toSmoothJet e π v)).1 (u₀.val * 1) = _
    rw [Matrix.mul_one]
  · rw [archOrbitMap_not_isUnit e π _ hM, (D Z (toSmoothJet e π v)).2.2 M hM]

private def archUEAEndOfJetLift {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (D : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (SmoothUGLVec 𝕂 n H))
    (hD_one : ∀ (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
      (v : archSmoothSubmodule e π),
      archOrbitMap e π ((D Z (toSmoothJet e π v)).1 1) = (D Z (toSmoothJet e π v)).1) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (archSmoothSubmodule e π) := by
  let evalEnd (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
      Module.End ℂ (archSmoothSubmodule e π) :=
    { toFun v :=
        ⟨(D Z (toSmoothJet e π v)).1 1, by
          change archOrbitMap e π _ ∈ SmoothUGLVec 𝕂 n H
          rw [hD_one Z v]
          exact (D Z (toSmoothJet e π v)).2⟩
      map_add' v₁ v₂ := Subtype.ext (by simp [map_add])
      map_smul' c v := Subtype.ext (by simp) }
  exact
    { toFun := evalEnd
      map_one' := LinearMap.ext fun v ↦ Subtype.ext <| by
        change (D 1 (toSmoothJet e π v)).1 1 = v.1
        rw [map_one]
        exact archOrbitMap_one e π v.1
      map_mul' Z₁ Z₂ := LinearMap.ext fun v ↦ Subtype.ext <| by
        have h₂ : toSmoothJet e π (evalEnd Z₂ v) = D Z₂ (toSmoothJet e π v) :=
          Subtype.ext (hD_one Z₂ v)
        change (D (Z₁ * Z₂) (toSmoothJet e π v)).1 1 =
          (D Z₁ (toSmoothJet e π (evalEnd Z₂ v))).1 1
        rw [h₂, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
      map_zero' := LinearMap.ext fun _ ↦ Subtype.ext (by simp [evalEnd])
      map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp [evalEnd])
      commutes' r := LinearMap.ext fun v ↦ Subtype.ext <| by
        change (D (algebraMap ℂ _ r) (toSmoothJet e π v)).1 1 = r • v.1
        simp [AlgHom.commutes, toSmoothJet, archOrbitMap_one] }

/-- Infinitesimal universal enveloping representation $d\pi_w : U(\mathfrak{gl}_n(\mathbb{C})) \to
\mathrm{End}_{\mathbb{C}}(\mathrm{archSmoothSubmodule}\ e\ \pi)$ at a real place
$e : F_w \simeq_{+*} \mathbb{R}$. -/
def archUEAEndReal {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    (e : w.Completion ≃+* ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (archSmoothSubmodule e π) :=
  archUEAEndOfJetLift e π (ueaJetReal H)
    (archOrbitMap_ueaJet_one e π (ueaJetReal H) ueaJetReal_leftMul_mapCLM)

/-- Evaluation of `archUEAEndReal` on Lie algebra generators $\iota(X)$ at $I_n$. -/
theorem archUEAEndReal_ι_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (e : w.Completion ≃+* ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (X : Matrix (Fin n) (Fin n) ℂ) (v : archSmoothSubmodule e π) :
    (archUEAEndReal e π (UniversalEnvelopingAlgebra.ι ℂ X) v).1 =
      fderiv ℝ (archOrbitMap e π v.1) 1 (X.map Complex.re) +
        Complex.I • fderiv ℝ (archOrbitMap e π v.1) 1 (X.map Complex.im) := by
  change (ueaJetReal H (UniversalEnvelopingAlgebra.ι ℂ X) (toSmoothJet e π v)).1 1 = _
  rw [ueaJetReal_ι]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply]
  change rightJetDeriv (X.map Complex.re) (archOrbitMap e π v.1) 1 +
      Complex.I • rightJetDeriv (X.map Complex.im) (archOrbitMap e π v.1) 1 = _
  simp only [rightJetDeriv_of_isUnit _ _ isUnit_one, Matrix.one_mul]

/-- Holomorphic Wirtinger universal enveloping representation $d\pi_w :
U(\mathfrak{gl}_n(\mathbb{C})) \to \mathrm{End}_{\mathbb{C}}(\mathrm{archSmoothSubmodule}\ e\ \pi)$
at a complex place $e : F_w \simeq_{+*} \mathbb{C}$. -/
def archUEAEndHol {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    (e : w.Completion ≃+* ℂ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (archSmoothSubmodule e π) :=
  archUEAEndOfJetLift e π (ueaJetHol H)
    (archOrbitMap_ueaJet_one e π (ueaJetHol H) ueaJetHol_leftMul_mapCLM)

/-- Evaluation of `archUEAEndHol` on Lie algebra generators $\iota(X)$ at $I_n$. -/
theorem archUEAEndHol_ι_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (e : w.Completion ≃+* ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (X : Matrix (Fin n) (Fin n) ℂ) (v : archSmoothSubmodule e π) :
    (archUEAEndHol e π (UniversalEnvelopingAlgebra.ι ℂ X) v).1 =
      (2⁻¹ : ℂ) • (fderiv ℝ (archOrbitMap e π v.1) 1 X -
        Complex.I • fderiv ℝ (archOrbitMap e π v.1) 1 (Complex.I • X)) := by
  change (ueaJetHol H (UniversalEnvelopingAlgebra.ι ℂ X) (toSmoothJet e π v)).1 1 = _
  rw [ueaJetHol_ι]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply]
  change (2⁻¹ : ℂ) • (rightJetDeriv X (archOrbitMap e π v.1) 1 -
      Complex.I • rightJetDeriv (Complex.I • X) (archOrbitMap e π v.1) 1) = _
  simp only [rightJetDeriv_of_isUnit _ _ isUnit_one, Matrix.one_mul]

/-- Adelic group translations $\pi(g_0)$ preserve `archSmoothSubmodule e π`. -/
theorem map_mem_archSmoothSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] (e : w.Completion ≃+* 𝕂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) {v : H} (hv : v ∈ archSmoothSubmodule e π) :
    π g₀ v ∈ archSmoothSubmodule e π := by
  change archOrbitMap e π (π g₀ v) ∈ SmoothUGLVec 𝕂 n H
  have heq : archOrbitMap e π (π g₀ v) =
      (conjJet (glProjIso e g₀) (π g₀) (toSmoothJet e π ⟨v, hv⟩)).1 :=
    funext (archOrbitMap_map_adelic e π g₀ v)
  rw [heq]
  exact (conjJet (glProjIso e g₀) (π g₀) (toSmoothJet e π ⟨v, hv⟩)).2

/-- $\mathrm{Ad}(\mathrm{GL}_n(\mathbb{R}))$-invariant elements of $U(\mathfrak{gl}_n(\mathbb{C}))$
commute with $\pi(g_0)$ for all $g_0 \in \mathrm{GL}_n(\mathbb{A}_F)$ on `archSmoothSubmodule`. -/
theorem archUEAEndReal_map_of_adInvariant {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (e : w.Completion ≃+* ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℝ, ueaAdjointReal u Z = Z)
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) (v : archSmoothSubmodule e π) :
    (archUEAEndReal e π Z ⟨π g₀ v.1, map_mem_archSmoothSubmodule e π g₀ v.2⟩).1 =
      π g₀ (archUEAEndReal e π Z v).1 := by
  have hjet : toSmoothJet e π ⟨π g₀ v.1, map_mem_archSmoothSubmodule e π g₀ v.2⟩ =
      conjJet (glProjIso e g₀) (π g₀) (toSmoothJet e π v) :=
    Subtype.ext (funext (archOrbitMap_map_adelic e π g₀ v.1))
  change (ueaJetReal H Z (toSmoothJet e π ⟨π g₀ v.1, _⟩)).1 1 = _
  rw [hjet, ueaJetReal_conjJet, hZ]
  have hc1 : conjMatCLM (glProjIso e g₀) 1 = 1 := by
    rw [conjMatCLM_apply, Matrix.mul_one, Units.inv_mul]
  change π g₀ ((ueaJetReal H Z (toSmoothJet e π v)).1 (conjMatCLM (glProjIso e g₀) 1)) = _
  rw [hc1]
  rfl

/-- $\mathrm{Ad}(\mathrm{GL}_n(\mathbb{C}))$-invariant elements of $U(\mathfrak{gl}_n(\mathbb{C}))$
commute with $\pi(g_0)$ for all $g_0 \in \mathrm{GL}_n(\mathbb{A}_F)$ on `archSmoothSubmodule`. -/
theorem archUEAEndHol_map_of_adInvariant {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (e : w.Completion ≃+* ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℂ, ueaAdjoint u Z = Z)
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) (v : archSmoothSubmodule e π) :
    (archUEAEndHol e π Z ⟨π g₀ v.1, map_mem_archSmoothSubmodule e π g₀ v.2⟩).1 =
      π g₀ (archUEAEndHol e π Z v).1 := by
  have hjet : toSmoothJet e π ⟨π g₀ v.1, map_mem_archSmoothSubmodule e π g₀ v.2⟩ =
      conjJet (glProjIso e g₀) (π g₀) (toSmoothJet e π v) :=
    Subtype.ext (funext (archOrbitMap_map_adelic e π g₀ v.1))
  change (ueaJetHol H Z (toSmoothJet e π ⟨π g₀ v.1, _⟩)).1 1 = _
  rw [hjet, ueaJetHol_conjJet, hZ]
  have hc1 : conjMatCLM (glProjIso e g₀) 1 = 1 := by
    rw [conjMatCLM_apply, Matrix.mul_one, Units.inv_mul]
  change π g₀ ((ueaJetHol H Z (toSmoothJet e π v)).1 (conjMatCLM (glProjIso e g₀) 1)) = _
  rw [hc1]
  rfl

private def compactSetMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Set X) : Measure ↥K :=
  (μ.restrict K).comap Subtype.val

private lemma isFiniteMeasure_compactSetMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) :
    IsFiniteMeasure (compactSetMeasure μ K) := by
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hmeas_emb := MeasurableEmbedding.subtype_coe hK_meas
  refine ⟨by
    rw [compactSetMeasure, hmeas_emb.comap_apply,
      Measure.restrict_apply (hmeas_emb.measurableSet_image' .univ),
      Set.image_univ, Subtype.range_coe, Set.inter_self]
    exact hK.measure_lt_top⟩

private lemma integral_eq_compactSetMeasure {X E : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) (f : X → E) (h0 : ∀ x ∉ K, f x = 0) :
    (∫ x : X, f x ∂μ) = ∫ y : ↥K, f y.1 ∂(compactSetMeasure μ K) := by
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hmeas_emb := MeasurableEmbedding.subtype_coe hK_meas
  have hmap : Measure.map Subtype.val (compactSetMeasure μ K) = μ.restrict K := by
    rw [compactSetMeasure, hmeas_emb.map_comap, Subtype.range_coe,
      Measure.restrict_restrict hK_meas, Set.inter_self]
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm, ← hmap, hmeas_emb.integral_map]

private lemma archOrbitMap_compactIntegral_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂} (he : Continuous e)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    {ξ : Y → GL (Fin n) (AdeleRing (𝓞 F) F)} (hξ : Continuous ξ)
    {κ : Y → ℂ} (hκ : Continuous κ) (v : archSmoothSubmodule e π) :
    archOrbitMap e π (∫ y : Y, κ y • π (ξ y) v.1 ∂ν) =
      (goodJetIntegral ν π hunit hcont hξ ((continuous_glProjIso he).comp hξ)
        (F := fun y ↦ conjJet (glProjIso e (ξ y)) (κ y • π (ξ y)) (toSmoothJet e π v))
        (Submodule.subset_span ⟨κ, hκ, toSmoothJet e π v, rfl⟩)).1 := by
  let gInt := goodJetIntegral ν π hunit hcont hξ ((continuous_glProjIso he).comp hξ)
    (F := fun y ↦ conjJet (glProjIso e (ξ y)) (κ y • π (ξ y)) (toSmoothJet e π v))
    (Submodule.subset_span ⟨κ, hκ, toSmoothJet e π v, rfl⟩)
  change archOrbitMap e π (∫ y : Y, κ y • π (ξ y) v.1 ∂ν) = gInt.1
  ext M
  by_cases hM : IsUnit M
  · obtain ⟨u, rfl⟩ := hM
    have hint : Integrable (fun y : Y ↦ κ y • π (ξ y) v.1) ν :=
      (hκ.smul ((hcont v.1).comp hξ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [archOrbitMap_unit, ← (π (archPlaceIsoGLEmb e u)).integral_comp_comm hint]
    change ∫ y : Y, π (archPlaceIsoGLEmb e u) (κ y • π (ξ y) v.1) ∂ν =
      ∫ y : Y, (κ y • π (ξ y)) (archOrbitMap e π v.1 (conjMatCLM (glProjIso e (ξ y)) u.val)) ∂ν
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.map_smul, ← archOrbitMap_unit, archOrbitMap_map_adelic, smul_apply]
  · rw [archOrbitMap_not_isUnit e π _ hM, gInt.2.2 M hM]

private lemma compactIntegral_mem_archSmoothSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂} (he : Continuous e)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    {ξ : Y → GL (Fin n) (AdeleRing (𝓞 F) F)} (hξ : Continuous ξ)
    {κ : Y → ℂ} (hκ : Continuous κ) {v : H} (hv : v ∈ archSmoothSubmodule e π) :
    (∫ y : Y, κ y • π (ξ y) v ∂ν) ∈ archSmoothSubmodule e π := by
  change archOrbitMap e π (∫ y : Y, κ y • π (ξ y) (⟨v, hv⟩ : archSmoothSubmodule e π).1 ∂ν) ∈
    SmoothUGLVec 𝕂 n H
  rw [archOrbitMap_compactIntegral_eq he ν π hunit hcont hξ hκ ⟨v, hv⟩]
  exact (goodJetIntegral ν π hunit hcont hξ ((continuous_glProjIso he).comp hξ)
    (Submodule.subset_span ⟨κ, hκ, toSmoothJet e π ⟨v, hv⟩, rfl⟩)).2

/-- Bochner convolution operators `adelicConvOp` preserve `archSmoothSubmodule e π`. -/
theorem adelicConvOp_mem_archSmoothSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂} (he : Continuous e)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ) {v : H} (hv : v ∈ archSmoothSubmodule e π) :
    adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp v ∈ archSmoothSubmodule e π := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  let ν := compactSetMeasure μG (tsupport Φ)
  have : IsFiniteMeasure ν := isFiniteMeasure_compactSetMeasure μG hΦ_supp
  have hint_eq : adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp v =
      ∫ y : ↥(tsupport Φ), Φ y.1 • π y.1 v ∂ν :=
    (adelicConvOp_apply _ _ _ _ _ _ _ _).trans
      (integral_eq_compactSetMeasure μG hΦ_supp _ fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport hh, zero_smul])
  rw [hint_eq]
  exact compactIntegral_mem_archSmoothSubmodule he ν π hunit hcont continuous_subtype_val
    (hΦ_cont.comp continuous_subtype_val) hv

/-- Hilbert-space adjoints `(adelicConvOp ...).adjoint` preserve `archSmoothSubmodule e π`. -/
theorem adelicConvOp_adjoint_mem_archSmoothSubmodule {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂} (he : Continuous e)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ) {v : H} (hv : v ∈ archSmoothSubmodule e π) :
    (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint v ∈ archSmoothSubmodule e π := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  let ν := compactSetMeasure μG (tsupport Φ)
  have : IsFiniteMeasure ν := isFiniteMeasure_compactSetMeasure μG hΦ_supp
  have hint_eq : (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint v =
      ∫ y : ↥(tsupport Φ), starRingEnd ℂ (Φ y.1) • π (y.1)⁻¹ v ∂ν :=
    (adelicConvOp_adjoint_apply _ _ _ _ _ _ _ _).trans
      (integral_eq_compactSetMeasure μG hΦ_supp _ fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport hh, map_zero, zero_smul])
  rw [hint_eq]
  exact compactIntegral_mem_archSmoothSubmodule he ν π hunit hcont
    (continuous_inv.comp continuous_subtype_val)
    (Complex.continuous_conj.comp (hΦ_cont.comp continuous_subtype_val)) hv

private lemma compactIntegral_uea_comm_aux {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂} (he : Continuous e)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    {ξ : Y → GL (Fin n) (AdeleRing (𝓞 F) F)} (hξ : Continuous ξ)
    {κ : Y → ℂ} (hκ : Continuous κ)
    (D : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (SmoothUGLVec 𝕂 n H))
    (hD_one : ∀ (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
      (v : archSmoothSubmodule e π),
      archOrbitMap e π ((D Z (toSmoothJet e π v)).1 1) = (D Z (toSmoothJet e π v)).1)
    {c₁ c₂ : ℂ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) 𝕂}
    (hD_ι : ∀ X, D (UniversalEnvelopingAlgebra.ι ℂ X) =
      c₁ • rightJetEnd (A₁ X) + c₂ • rightJetEnd (A₂ X))
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hD_conj : ∀ (u₀ : GL (Fin n) 𝕂) (L : H →L[ℂ] H) (f : SmoothUGLVec 𝕂 n H),
      D Z (conjJet u₀ L f) = conjJet u₀ L (D Z f))
    (v : archSmoothSubmodule e π) {u_int : H} (hu_sm : u_int ∈ archSmoothSubmodule e π)
    (hu_eq : u_int = ∫ y : Y, κ y • π (ξ y) v.1 ∂ν) :
    (archUEAEndOfJetLift e π D hD_one Z ⟨u_int, hu_sm⟩).1 =
      ∫ y : Y, κ y • π (ξ y) (archUEAEndOfJetLift e π D hD_one Z v).1 ∂ν := by
  have hF : (fun y : Y ↦ conjJet (glProjIso e (ξ y)) (κ y • π (ξ y)) (toSmoothJet e π v)) ∈
      GoodJetFam π ξ (fun y ↦ glProjIso e (ξ y)) :=
    Submodule.subset_span ⟨κ, hκ, toSmoothJet e π v, rfl⟩
  have hjet : toSmoothJet e π ⟨u_int, hu_sm⟩ =
      goodJetIntegral ν π hunit hcont hξ ((continuous_glProjIso he).comp hξ) hF :=
    Subtype.ext ((congrArg (archOrbitMap e π) hu_eq).trans
      (archOrbitMap_compactIntegral_eq he ν π hunit hcont hξ hκ v))
  change (D Z (toSmoothJet e π ⟨u_int, hu_sm⟩)).1 1 = _
  rw [hjet, (ueaJet_goodJetIntegral ν π hunit hcont hξ ((continuous_glProjIso he).comp hξ)
    D hD_ι Z hF).2 1]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hD_conj]
  change (κ y • π (ξ y)) ((D Z (toSmoothJet e π v)).1 (conjMatCLM _ 1)) = _
  rw [conjMatCLM_apply, Matrix.mul_one, Units.inv_mul]
  rfl

/-- $\mathrm{Ad}(\mathrm{GL}_n(\mathbb{R}))$-invariant elements commute with `adelicConvOp` on
`archSmoothSubmodule`. -/
theorem archUEAEndReal_adelicConvOp_of_adInvariant {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℝ} (he : Continuous e)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℝ, ueaAdjointReal u Z = Z) (v : archSmoothSubmodule e π) :
    (archUEAEndReal e π Z ⟨adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp v.1,
      adelicConvOp_mem_archSmoothSubmodule he μG π hunit hcont Φ hΦ_cont hΦ_supp v.2⟩).1 =
      adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp (archUEAEndReal e π Z v).1 := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  let ν := compactSetMeasure μG (tsupport Φ)
  have : IsFiniteMeasure ν := isFiniteMeasure_compactSetMeasure μG hΦ_supp
  have hint_eq (u : H) : adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp u =
      ∫ y : ↥(tsupport Φ), Φ y.1 • π y.1 u ∂ν :=
    (adelicConvOp_apply _ _ _ _ _ _ _ _).trans
      (integral_eq_compactSetMeasure μG hΦ_supp _ fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport hh, zero_smul])
  exact (compactIntegral_uea_comm_aux he ν π hunit hcont continuous_subtype_val
    (hΦ_cont.comp continuous_subtype_val) (ueaJetReal H)
    (archOrbitMap_ueaJet_one e π (ueaJetReal H) ueaJetReal_leftMul_mapCLM)
    (c₁ := 1) (c₂ := Complex.I) (A₁ := fun X ↦ X.map Complex.re) (A₂ := fun X ↦ X.map Complex.im)
    (fun X ↦ by rw [ueaJetReal_ι, one_smul])
    (fun u₀ L f ↦ by rw [ueaJetReal_conjJet, hZ]) v _ (hint_eq v.1)).trans (hint_eq _).symm

/-- $\mathrm{Ad}(\mathrm{GL}_n(\mathbb{R}))$-invariant elements commute with
`(adelicConvOp ...).adjoint` on `archSmoothSubmodule`. -/
theorem archUEAEndReal_adelicConvOp_adjoint_of_adInvariant {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {w : InfinitePlace F} {e : w.Completion ≃+* ℝ} (he : Continuous e)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℝ, ueaAdjointReal u Z = Z) (v : archSmoothSubmodule e π) :
    (archUEAEndReal e π Z ⟨(adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint v.1,
      adelicConvOp_adjoint_mem_archSmoothSubmodule he μG π hunit hcont Φ hΦ_cont hΦ_supp v.2⟩).1 =
      (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint (archUEAEndReal e π Z v).1 := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  let ν := compactSetMeasure μG (tsupport Φ)
  have : IsFiniteMeasure ν := isFiniteMeasure_compactSetMeasure μG hΦ_supp
  have hint_eq (u : H) : (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint u =
      ∫ y : ↥(tsupport Φ), starRingEnd ℂ (Φ y.1) • π (y.1)⁻¹ u ∂ν :=
    (adelicConvOp_adjoint_apply _ _ _ _ _ _ _ _).trans
      (integral_eq_compactSetMeasure μG hΦ_supp _ fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport hh, map_zero, zero_smul])
  exact (compactIntegral_uea_comm_aux he ν π hunit hcont
    (continuous_inv.comp continuous_subtype_val)
    (Complex.continuous_conj.comp (hΦ_cont.comp continuous_subtype_val))
    (ueaJetReal H) (archOrbitMap_ueaJet_one e π (ueaJetReal H) ueaJetReal_leftMul_mapCLM)
    (c₁ := 1) (c₂ := Complex.I) (A₁ := fun X ↦ X.map Complex.re) (A₂ := fun X ↦ X.map Complex.im)
    (fun X ↦ by rw [ueaJetReal_ι, one_smul])
    (fun u₀ L f ↦ by rw [ueaJetReal_conjJet, hZ]) v _ (hint_eq v.1)).trans (hint_eq _).symm

/-- $\mathrm{Ad}(\mathrm{GL}_n(\mathbb{C}))$-invariant elements commute with `adelicConvOp` on
`archSmoothSubmodule`. -/
theorem archUEAEndHol_adelicConvOp_of_adInvariant {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℂ} (he : Continuous e)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℂ, ueaAdjoint u Z = Z) (v : archSmoothSubmodule e π) :
    (archUEAEndHol e π Z ⟨adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp v.1,
      adelicConvOp_mem_archSmoothSubmodule he μG π hunit hcont Φ hΦ_cont hΦ_supp v.2⟩).1 =
      adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp (archUEAEndHol e π Z v).1 := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  let ν := compactSetMeasure μG (tsupport Φ)
  have : IsFiniteMeasure ν := isFiniteMeasure_compactSetMeasure μG hΦ_supp
  have hint_eq (u : H) : adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp u =
      ∫ y : ↥(tsupport Φ), Φ y.1 • π y.1 u ∂ν :=
    (adelicConvOp_apply _ _ _ _ _ _ _ _).trans
      (integral_eq_compactSetMeasure μG hΦ_supp _ fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport hh, zero_smul])
  exact (compactIntegral_uea_comm_aux he ν π hunit hcont continuous_subtype_val
    (hΦ_cont.comp continuous_subtype_val) (ueaJetHol H)
    (archOrbitMap_ueaJet_one e π (ueaJetHol H) ueaJetHol_leftMul_mapCLM)
    (c₁ := 2⁻¹) (c₂ := -(2⁻¹ * Complex.I)) (A₁ := id) (A₂ := fun X ↦ Complex.I • X)
    (fun X ↦ by
      rw [ueaJetHol_ι]
      ext f
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, id_eq]
      rw [smul_sub, sub_eq_add_neg, smul_smul, neg_smul])
    (fun u₀ L f ↦ by rw [ueaJetHol_conjJet, hZ]) v _ (hint_eq v.1)).trans (hint_eq _).symm

/-- $\mathrm{Ad}(\mathrm{GL}_n(\mathbb{C}))$-invariant elements commute with
`(adelicConvOp ...).adjoint` on `archSmoothSubmodule`. -/
theorem archUEAEndHol_adelicConvOp_adjoint_of_adInvariant {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {w : InfinitePlace F} {e : w.Completion ≃+* ℂ} (he : Continuous e)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℂ, ueaAdjoint u Z = Z) (v : archSmoothSubmodule e π) :
    (archUEAEndHol e π Z ⟨(adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint v.1,
      adelicConvOp_adjoint_mem_archSmoothSubmodule he μG π hunit hcont Φ hΦ_cont hΦ_supp v.2⟩).1 =
      (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint (archUEAEndHol e π Z v).1 := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have : CompactSpace ↥(tsupport Φ) := isCompact_iff_compactSpace.mp hΦ_supp
  let ν := compactSetMeasure μG (tsupport Φ)
  have : IsFiniteMeasure ν := isFiniteMeasure_compactSetMeasure μG hΦ_supp
  have hint_eq (u : H) : (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint u =
      ∫ y : ↥(tsupport Φ), starRingEnd ℂ (Φ y.1) • π (y.1)⁻¹ u ∂ν :=
    (adelicConvOp_adjoint_apply _ _ _ _ _ _ _ _).trans
      (integral_eq_compactSetMeasure μG hΦ_supp _ fun h hh ↦ by
        rw [image_eq_zero_of_notMem_tsupport hh, map_zero, zero_smul])
  exact (compactIntegral_uea_comm_aux he ν π hunit hcont
    (continuous_inv.comp continuous_subtype_val)
    (Complex.continuous_conj.comp (hΦ_cont.comp continuous_subtype_val))
    (ueaJetHol H) (archOrbitMap_ueaJet_one e π (ueaJetHol H) ueaJetHol_leftMul_mapCLM)
    (c₁ := 2⁻¹) (c₂ := -(2⁻¹ * Complex.I)) (A₁ := id) (A₂ := fun X ↦ Complex.I • X)
    (fun X ↦ by
      rw [ueaJetHol_ι]
      ext f
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, id_eq]
      rw [smul_sub, sub_eq_add_neg, smul_smul, neg_smul])
    (fun u₀ L f ↦ by rw [ueaJetHol_conjJet, hZ]) v _ (hint_eq v.1)).trans (hint_eq _).symm
section FactorizedOrbitSmoothing

private lemma isCompact_preimage_unitsVal {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    {K : Set (Matrix (Fin n) (Fin n) 𝕂)} (hK : IsCompact K) (hsub : K ⊆ matUGL 𝕂 n) :
    IsCompact ((Units.val : GL (Fin n) 𝕂 → Matrix (Fin n) (Fin n) 𝕂) ⁻¹' K) := by
  let K_GL : Set (GL (Fin n) 𝕂) := (Units.val : GL (Fin n) 𝕂 → Matrix (Fin n) (Fin n) 𝕂) ⁻¹' K
  have hpair_cont : ContinuousOn
      (fun M : Matrix (Fin n) (Fin n) 𝕂 ↦ (M, MulOpposite.op (Ring.inverse M))) K := by
    refine continuousOn_id.prodMk (MulOpposite.continuous_op.comp_continuousOn fun M hM ↦ ?_)
    obtain ⟨u, rfl⟩ := hsub hM
    exact (contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞)) u).continuousAt.continuousWithinAt
  have himg_eq : (Units.embedProduct (Matrix (Fin n) (Fin n) 𝕂)) '' K_GL =
      (fun M : Matrix (Fin n) (Fin n) 𝕂 ↦ (M, MulOpposite.op (Ring.inverse M))) '' K := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.val, hu, by simp [Units.embedProduct]⟩
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨u, rfl⟩ := hsub hM
      exact ⟨u, hM, by simp [Units.embedProduct]⟩
  exact Units.isInducing_embedProduct.isCompact_iff.mpr
    (himg_eq ▸ hK.image_of_continuousOn hpair_cont)

lemma placeFactorKernel_inv_archPlaceIsoGLEmb_mul {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {w : InfinitePlace F} {𝕂 : Type*} [CommRing 𝕂] (e : w.Completion ≃+* 𝕂)
    (φ : Matrix (Fin n) (Fin n) 𝕂 → ℂ) (ψ : AwayArchFinGL F n w → ℂ)
    (u : GL (Fin n) 𝕂) (h : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    placeFactorKernel e φ ψ ((archPlaceIsoGLEmb e u)⁻¹ * h) =
      φ ((u⁻¹ : GL (Fin n) 𝕂).val * (glProjCompletion F n w h).val.map e) *
        ψ (awayPlaceGLProj F n w h) := by
  have hproj_w : ((glProjCompletion F n w ((archPlaceIsoGLEmb e u)⁻¹ * h)).val).map e =
      (u⁻¹ : GL (Fin n) 𝕂).val * (glProjCompletion F n w h).val.map e := by
    have hm : glProjCompletion F n w ((archPlaceIsoGLEmb e u)⁻¹ * h) =
        Matrix.GeneralLinearGroup.map e.symm.toRingHom u⁻¹ * glProjCompletion F n w h := by
      simp [archPlaceIsoGLEmb, map_mul, map_inv]
    rw [hm, Units.val_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change e (e.symm ((u⁻¹ : GL (Fin n) 𝕂).val i k)) * _ = _
    rw [e.apply_symm_apply]
  have hproj_aw : awayPlaceGLProj F n w ((archPlaceIsoGLEmb e u)⁻¹ * h) =
      awayPlaceGLProj F n w h := by
    simp [archPlaceIsoGLEmb, map_mul, map_inv, awayPlaceGLProj_archPlaceGLEmb]
  rw [placeFactorKernel_apply, hproj_w, hproj_aw]

lemma archOrbitMap_placeFactorKernel_unit_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (φ : smoothUGLSubmodule 𝕂 n) {ψ : AwayArchFinGL F n w → ℂ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H) (u : GL (Fin n) 𝕂) :
    archOrbitMap e π
        (adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
          (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
          (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x) u.val =
      ∫ h : GL (Fin n) (AdeleRing (𝓞 F) F),
        placeFactorKernel e φ.1 ψ ((archPlaceIsoGLEmb e u)⁻¹ * h) • π h x ∂μG := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let Φ := placeFactorKernel e φ.1 ψ
  have hΦ_cont := continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont
  have hΦ_supp := hasCompactSupport_placeFactorKernel he_symm φ hψ_supp
  have hvec_int : Integrable (fun g : G ↦ Φ g • π g x) μG :=
    (hΦ_cont.smul (hcont x)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hΦ_supp (isClosed_tsupport _)
        (closure_mono fun g hg ↦ Function.mem_support.mpr fun h0 : Φ g = 0 ↦
          Function.mem_support.mp hg (by change Φ g • π g x = 0; rw [h0, zero_smul])))
  let γ := archPlaceIsoGLEmb e u
  rw [archOrbitMap_unit, adelicConvOp_apply, ← (π γ).integral_comp_comm hvec_int]
  have hpush (g : G) : π γ (Φ g • π g x) = Φ g • π (γ * g) x := by
    rw [ContinuousLinearMap.map_smul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  simp_rw [hpush]
  have hleft := MeasureTheory.integral_mul_left_eq_self
    (μ := μG) (fun h : G ↦ Φ (γ⁻¹ * h) • π h x) γ
  simpa only [inv_mul_cancel_left] using hleft

/-- **Gårding Orbit Smoothing of Factorized Convolutions**: for every $x \in H$, any smooth
factorized convolution $\pi(\varphi \otimes_e \psi) x$ has smooth archimedean orbit at $w$, i.e.
belongs to `archSmoothSubmodule e π`. -/
theorem placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule
    {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (φ : smoothUGLSubmodule 𝕂 n) {ψ : AwayArchFinGL F n w → ℂ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H) :
    adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
      (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
      (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x ∈ archSmoothSubmodule e π := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let E := Matrix (Fin n) (Fin n) 𝕂
  have : T2Space G := QuotientHaar.t2Space_adelicGL F n
  rw [mem_archSmoothSubmodule_iff]
  intro M₀ hM₀
  obtain ⟨u₀, rfl⟩ := hM₀
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_matUGL 𝕂 n) u₀.val u₀.isUnit
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let B_cl : Set E := Metric.closedBall u₀.val r
  have hB_sub : B_cl ⊆ matUGL 𝕂 n :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball_sub
  let K_B : Set (GL (Fin n) 𝕂) := (Units.val : GL (Fin n) 𝕂 → E) ⁻¹' B_cl
  have hK_B : IsCompact K_B := isCompact_preimage_unitsVal (isCompact_closedBall u₀.val r) hB_sub
  let K_φ : Set (GL (Fin n) 𝕂) := (Units.val : GL (Fin n) 𝕂 → E) ⁻¹' tsupport φ.1
  have hK_φ : IsCompact K_φ := isCompact_preimage_unitsVal φ.2.2.1 φ.2.2.2
  have hmap_symm : Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) e.symm.toRingHom) :=
    Units.continuous_iff.mpr
      ⟨Units.continuous_val.matrix_map he_symm,
        (Units.continuous_val.comp continuous_inv).matrix_map he_symm⟩
  let K_prod : Set (GL (Fin n) 𝕂) :=
    (fun p : GL (Fin n) 𝕂 × GL (Fin n) 𝕂 ↦ p.1 * p.2) '' (K_B ×ˢ K_φ)
  let K_w : Set (GL (Fin n) w.Completion) :=
    Matrix.GeneralLinearGroup.map e.symm.toRingHom '' K_prod
  let K_tot : Set G := (adelicGLPlaceSplitHomeomorph F n w).symm '' (K_w ×ˢ tsupport ψ)
  have hK_tot : IsCompact K_tot :=
    ((((hK_B.prod hK_φ).image (continuous_fst.mul continuous_snd)).image hmap_symm).prod
      hψ_supp).image (adelicGLPlaceSplitHomeomorph F n w).symm.continuous
  have : CompactSpace ↥K_tot := isCompact_iff_compactSpace.mp hK_tot
  let ν := compactSetMeasure μG K_tot
  have : IsFiniteMeasure ν := isFiniteMeasure_compactSetMeasure μG hK_tot
  let P := E × H
  let W_set : Set (E × P) := matUGL 𝕂 n ×ˢ Set.univ
  have hW_open : IsOpen W_set := (isOpen_matUGL 𝕂 n).prod isOpen_univ
  let F_ker : E × P → H := fun q ↦ φ.1 (Ring.inverse q.1 * q.2.1) • q.2.2
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : E × P ↦ Ring.inverse q.1) W_set := fun q hq ↦ by
    obtain ⟨u, hu⟩ := hq.1
    have hcd1 : ContDiffAt ℝ (⊤ : ℕ∞) Ring.inverse q.1 :=
      hu ▸ contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞)) u
    exact (hcd1.comp q contDiff_fst.contDiffAt).contDiffWithinAt
  have hmul_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : E × P ↦ Ring.inverse q.1 * q.2.1) W_set := by
    have hbil : IsBoundedBilinearMap ℝ (fun p : E × E ↦ p.1 * p.2) := isBoundedBilinearMap_mul
    exact hbil.contDiff.comp_contDiffOn
      (hinv_cd.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn)
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_ker W_set :=
    contDiff_smul.comp_contDiffOn
      (((contDiff_smoothUGL φ).comp_contDiffOn hmul_cd).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn)
  let ι_tot : ↥K_tot → P := fun y ↦
    ((glProjCompletion F n w y.1).val.map e, ψ (awayPlaceGLProj F n w y.1) • π y.1 x)
  have hι_cont : Continuous ι_tot :=
    (((Units.continuous_val.comp (continuous_glProjCompletion F n w)).matrix_map he).comp
      continuous_subtype_val).prodMk
      ((hψ_cont.comp ((continuous_awayPlaceGLProj F n w).comp continuous_subtype_val)).smul
        ((hcont x).comp continuous_subtype_val))
  have hint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun M : E ↦ ∫ y : ↥K_tot, (1 : ℝ) • F_ker (M, ι_tot y) ∂ν) (Metric.ball u₀.val r) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ)) hι_cont hW_open hF_cd
      fun M hM _ ↦ ⟨hB_sub (Metric.ball_subset_closedBall hM), Set.mem_univ _⟩
  have heq_on : Set.EqOn (archOrbitMap e π
      (adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x))
      (fun M : E ↦ ∫ y : ↥K_tot, (1 : ℝ) • F_ker (M, ι_tot y) ∂ν) (Metric.ball u₀.val r) := by
    intro M hM
    have hMB : M ∈ B_cl := Metric.ball_subset_closedBall hM
    obtain ⟨u, rfl⟩ := hB_sub hMB
    rw [archOrbitMap_placeFactorKernel_unit_eq he he_symm μG π hunit hcont φ hψ_cont hψ_supp x u]
    have hzero (h : G) (hh : h ∉ K_tot) :
        placeFactorKernel e φ.1 ψ ((archPlaceIsoGLEmb e u)⁻¹ * h) • π h x = 0 := by
      suffices h0 : placeFactorKernel e φ.1 ψ ((archPlaceIsoGLEmb e u)⁻¹ * h) = 0 by
        rw [h0, zero_smul]
      by_contra hne
      rw [placeFactorKernel_inv_archPlaceIsoGLEmb_mul] at hne
      let u_h : GL (Fin n) 𝕂 :=
        Matrix.GeneralLinearGroup.map e.toRingHom (glProjCompletion F n w h)
      have hv_mem : u⁻¹ * u_h ∈ K_φ :=
        subset_tsupport φ.1 (Function.mem_support.mpr (left_ne_zero_of_mul hne))
      have hu_prod : u_h ∈ K_prod := ⟨(u, u⁻¹ * u_h), ⟨hMB, hv_mem⟩, mul_inv_cancel_left u u_h⟩
      have hhw : glProjCompletion F n w h ∈ K_w :=
        ⟨u_h, hu_prod, Units.ext <| Matrix.ext fun _ _ ↦ e.symm_apply_apply _⟩
      exact hh ⟨(glProjCompletion F n w h, awayPlaceGLProj F n w h),
        ⟨hhw, subset_tsupport ψ (Function.mem_support.mpr (right_ne_zero_of_mul hne))⟩,
        by rw [← adelicGLPlaceSplitHomeomorph_apply]
           exact (adelicGLPlaceSplitHomeomorph F n w).symm_apply_apply h⟩
    rw [integral_eq_compactSetMeasure μG hK_tot _ hzero]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F_ker, ι_tot]
    rw [one_smul, Ring.inverse_unit u, placeFactorKernel_inv_archPlaceIsoGLEmb_mul, mul_smul]
  exact ((hint_cd.congr heq_on).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt
end FactorizedOrbitSmoothing

end ArchimedeanSmoothAction

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet
end PaperLib
