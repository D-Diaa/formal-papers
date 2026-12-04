/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.HarmonicConeBump

import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equivariant $C^2$ Voronoï Partition of Unity and Polynomial Frame Bounds

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`VoronoiConvexCover` and `HarmonicConeBump`:

1. **Equivariant $C^2$ Voronoï Partition of Unity (`voronoiPoU`, `voronoiPoUCone`)**:
   constructs the `CongProdGroup F₀ N`-equivariant locally finite $C^2$ partition of unity
   subordinate to `voronoiConvCover`, with exact `congElem F₀ N`-equivariance on `ArchHermSpace`.
2. **Polynomial `C¹` and `C²` Frame Bounds on `C.fundDom` (`voronoiPoUCone_frame_bounds`)**:
   proves `N`-independent polynomial derivative bounds `O((1 + archEnv q)^2)` and
   `O((1 + archEnv q)^4)` uniformly over all `S : VoronoiFace F₀ N` on `C.fundDom`.
-/

public noncomputable section

open Filter Function Matrix MeasureTheory Metric Module NumberField Set Submodule Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.HarmonicConeBump
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open scoped BigOperators ComplexOrder ContDiff Matrix MatrixGroups Matrix.Norms.L2Operator
  NumberField Pointwise
open scoped RealInnerProductSpace
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Equivariant $C^2$ Voronoï Partition of Unity and Frame Bounds -/

/-- Unnormalized Voronoï face bump `φ_S(q) = harmBump (voronoiOutVecs F₀ hN S) q`
(`\label{def:br-vpu-pou}`). -/
@[expose]
def voronoiBump (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) (q : ↥(hermSubspace F₀ N)) : ℝ :=
  harmBump (voronoiOutVecs F₀ hN S) q

/-- Locally finite normalization denominator `Σ(q) = ∑'_S φ_S(q)` on `archCone F₀ N`
(`\label{def:br-vpu-pou}`). -/
@[expose]
def voronoiSum (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (q : ↥(hermSubspace F₀ N)) : ℝ :=
  ∑' S : VoronoiFace F₀ N, voronoiBump F₀ hN S q

/-- Equivariant $C^2$ Voronoï partition of unity `ψ_S(q)` on `archCone F₀ N`
(`\label{def:br-vpu-pou}`). -/
@[expose]
def voronoiPoU (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) (q : ↥(hermSubspace F₀ N)) : ℝ := by
  classical
  exact if q ∈ archCone F₀ N then voronoiBump F₀ hN S q / voronoiSum F₀ hN q else 0

/-- Pullback of `voronoiPoU` to `ArchHermSpace F₀ N` via `archHermToRyshkov F₀ N`
(`\label{def:br-vpu-pou}`). -/
@[expose]
def voronoiPoUCone (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) (P : ArchHermSpace F₀ N) : ℝ :=
  voronoiPoU F₀ hN S (archHermToRyshkov F₀ N P)

/-- Exact `CongProdGroup F₀ N`-invariance of `voronoiBump` (`\label{prop:br-vpu-equiv}`). -/
theorem voronoiBump_smul {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (p : CongProdGroup F₀ N) (S : VoronoiFace F₀ N) (q : ↥(hermSubspace F₀ N)) :
    voronoiBump F₀ hN (p • S) (hermDualAct F₀ (congProdToGL F₀ N p).1 q) =
      voronoiBump F₀ hN S q := by
  let g := (congProdToGL F₀ N p).1
  have hcone_iff : hermDualAct F₀ g q ∈ openCone (voronoiOutVecs F₀ hN (p • S)) ↔
      q ∈ openCone (voronoiOutVecs F₀ hN S) := by
    constructor
    · intro h w hw
      have hw' : hermPrimalAct F₀ g⁻¹ w ∈ voronoiOutVecs F₀ hN (p • S) := by
        rw [mem_voronoiOutVecs_smul_iff hN p S]
        change hermPrimalAct F₀ g (hermPrimalAct F₀ g⁻¹ w) ∈ voronoiOutVecs F₀ hN S
        rwa [← hermPrimalAct_mul, inv_mul_cancel, hermPrimalAct_one]
      have hp := h _ hw'
      rwa [inner_hermDual_primal] at hp
    · intro h w hw
      have hw' := (mem_voronoiOutVecs_smul_iff hN p S w).mp hw
      have heq : w = hermPrimalAct F₀ g⁻¹ (hermPrimalAct F₀ g w) := by
        rw [← hermPrimalAct_mul, mul_inv_cancel, hermPrimalAct_one]
      rw [heq, inner_hermDual_primal]
      exact h _ hw'
  unfold voronoiBump
  by_cases hq : q ∈ openCone (voronoiOutVecs F₀ hN S)
  · rw [harmBump_of_mem (hcone_iff.mpr hq), harmBump_of_mem hq,
      harmMean_eq_inv, harmMean_eq_inv]
    congr 2
    rw [harmRecip_eq_sum, harmRecip_eq_sum]
    refine Finset.sum_bij (fun w _ ↦ hermPrimalAct F₀ g w)
      (fun w hw ↦ (mem_voronoiOutVecs_smul_iff hN p S w).mp hw)
      (fun w₁ _ w₂ _ heq ↦ by
        have := congrArg (hermPrimalAct F₀ g⁻¹) heq
        simpa [← hermPrimalAct_mul, hermPrimalAct_one] using this)
      (fun w₀ hw₀ ↦ ⟨hermPrimalAct F₀ g⁻¹ w₀, by
        rw [mem_voronoiOutVecs_smul_iff hN p S]
        change hermPrimalAct F₀ g (hermPrimalAct F₀ g⁻¹ w₀) ∈ _
        rwa [← hermPrimalAct_mul, inv_mul_cancel, hermPrimalAct_one],
        by rw [← hermPrimalAct_mul, inv_mul_cancel, hermPrimalAct_one]⟩)
      fun w _ ↦ ?_
    have heq : w = hermPrimalAct F₀ g⁻¹ (hermPrimalAct F₀ g w) := by
      rw [← hermPrimalAct_mul, mul_inv_cancel, hermPrimalAct_one]
    conv_lhs => rw [heq, inner_hermDual_primal]
  · rw [harmBump_of_notMem (mt hcone_iff.mp hq), harmBump_of_notMem hq]

/-- `CongProdGroup F₀ N`-invariance of `voronoiSum` (`\label{prop:br-vpu-equiv}`). -/
theorem voronoiSum_smul {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (p : CongProdGroup F₀ N) (q : ↥(hermSubspace F₀ N)) :
    voronoiSum F₀ hN (hermDualAct F₀ (congProdToGL F₀ N p).1 q) = voronoiSum F₀ hN q := by
  unfold voronoiSum
  rw [← (MulAction.toPerm p).tsum_eq]
  refine tsum_congr fun S ↦ ?_
  exact voronoiBump_smul hN p S q

/-- `CongProdGroup F₀ N`-equivariance of `voronoiPoU` (`\label{prop:br-vpu-equiv}`). -/
theorem voronoiPoU_smul {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (p : CongProdGroup F₀ N) (S : VoronoiFace F₀ N) (q : ↥(hermSubspace F₀ N)) :
    voronoiPoU F₀ hN (p • S) (hermDualAct F₀ (congProdToGL F₀ N p).1 q) =
      voronoiPoU F₀ hN S q := by
  unfold voronoiPoU
  have hcone : hermDualAct F₀ (congProdToGL F₀ N p).1 q ∈ archCone F₀ N ↔ q ∈ archCone F₀ N :=
    ⟨fun h ↦ by
      have := hermDualAct_mem_cone F₀ (congProdToGL F₀ N p).1⁻¹ h
      rwa [← hermDualAct_mul, inv_mul_cancel, hermDualAct_one] at this,
     fun h ↦ hermDualAct_mem_cone F₀ _ h⟩
  by_cases hq : q ∈ archCone F₀ N
  · rw [ite_eq_left (hcone.mpr hq), ite_eq_left hq, voronoiBump_smul, voronoiSum_smul]
  · rw [ite_eq_right (mt hcone.mp hq), ite_eq_right hq]

/-- Exact `congElem F₀ N`-equivariance of `voronoiPoUCone` on `ArchHermSpace F₀ N`
(`\label{prop:br-vpu-equiv}`). -/
theorem voronoiPoUCone_archEmbed {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (γ : congElem F₀ N) (S : VoronoiFace F₀ N) (P : ArchHermSpace F₀ N) :
    voronoiPoUCone F₀ hN (congProdIncl F₀ N γ • S) (archHermAct (archEmbed F₀ N γ.1.1) P) =
      voronoiPoUCone F₀ hN S P := by
  unfold voronoiPoUCone
  rw [archHermToRyshkov_archEmbed, ← congProdToGL_incl_coe F₀ γ]
  exact voronoiPoU_smul hN (congProdIncl F₀ N γ) S _

/-- Local finite-sum formula for `voronoiSum` on `archCone F₀ N` (`\label{prop:br-vpu-pou}`). -/
theorem voronoiSum_eq_finset_sum {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    {q : ↥(hermSubspace F₀ N)} (hq : q ∈ archCone F₀ N) {F : Finset (VoronoiFace F₀ N)}
    (hF : ∀ S : VoronoiFace F₀ N, q ∈ voronoiConvCover F₀ hN S → S ∈ F) :
    voronoiSum F₀ hN q = ∑ S ∈ F, voronoiBump F₀ hN S q := by
  refine tsum_eq_sum fun S hS ↦ ?_
  unfold voronoiBump
  have hnot : q ∉ openCone (voronoiOutVecs F₀ hN S) := fun ho ↦ hS (hF S ⟨hq, ho⟩)
  exact harmBump_of_notMem hnot

/-- Strict positivity of `voronoiSum` on `archCone F₀ N` (`\label{prop:br-vpu-pou}`). -/
theorem voronoiSum_pos {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    {q : ↥(hermSubspace F₀ N)} (hq : q ∈ archCone F₀ N) :
    0 < voronoiSum F₀ hN q := by
  obtain ⟨U, F, _, hqU, _, hF⟩ := voronoiConvCover_locallyFinite hN q hq
  rw [voronoiSum_eq_finset_sum hN hq fun S hS ↦ hF S ⟨q, hqU, hS⟩]
  let S₀ : VoronoiFace F₀ N := ⟨faceFinset F₀ hN hq, q, hq, Set.Finite.coe_toFinset _⟩
  have hqS₀ : q ∈ voronoiConvCover F₀ hN S₀ := mem_voronoiConvCover_of_faceEq hN S₀ hq rfl
  exact lt_of_lt_of_le
    ((harmBump_pos_iff (voronoiOutVecs_nonempty hN S₀) q).mpr hqS₀.2)
    (Finset.single_le_sum (f := fun S ↦ voronoiBump F₀ hN S q)
      (fun S _ ↦ harmBump_nonneg _ q) (hF S₀ ⟨q, hqU, hqS₀⟩))

/-- Basic partition-of-unity properties of `voronoiPoU` (`\label{thm:br-vpu-pou}`). -/
theorem voronoiPoU_nonneg {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) (q : ↥(hermSubspace F₀ N)) :
    0 ≤ voronoiPoU F₀ hN S q := by
  unfold voronoiPoU; split_ifs with hq
  · exact div_nonneg (harmBump_nonneg _ q) (voronoiSum_pos hN hq).le
  · exact le_rfl

theorem voronoiPoU_le_one {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) (q : ↥(hermSubspace F₀ N)) :
    voronoiPoU F₀ hN S q ≤ 1 := by
  unfold voronoiPoU; split_ifs with hq
  · obtain ⟨U, F, _, hqU, _, hF⟩ := voronoiConvCover_locallyFinite hN q hq
    rw [div_le_one (voronoiSum_pos hN hq),
      voronoiSum_eq_finset_sum hN hq fun T hT ↦ hF T ⟨q, hqU, hT⟩]
    by_cases hSF : S ∈ F
    · exact Finset.single_le_sum (f := fun T ↦ voronoiBump F₀ hN T q)
        (fun T _ ↦ harmBump_nonneg _ q) hSF
    · have h0 : voronoiBump F₀ hN S q = 0 := by
        unfold voronoiBump
        exact harmBump_of_notMem fun ho ↦ hSF (hF S ⟨q, hqU, hq, ho⟩)
      rw [h0]
      exact Finset.sum_nonneg fun T _ ↦ harmBump_nonneg _ q
  · exact zero_le_one

@[simp]
theorem voronoiPoU_eq_zero_of_not_mem {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) {q : ↥(hermSubspace F₀ N)} (hq : q ∉ voronoiConvCover F₀ hN S) :
    voronoiPoU F₀ hN S q = 0 := by
  unfold voronoiPoU; split_ifs with hc
  · have hnot : q ∉ openCone (voronoiOutVecs F₀ hN S) := fun ho ↦ hq ⟨hc, ho⟩
    unfold voronoiBump; rw [harmBump_of_notMem hnot, zero_div]
  · rfl

theorem voronoiPoU_finset_sum_eq_one {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    {q : ↥(hermSubspace F₀ N)} (hq : q ∈ archCone F₀ N) {F : Finset (VoronoiFace F₀ N)}
    (hF : ∀ S : VoronoiFace F₀ N, q ∈ voronoiConvCover F₀ hN S → S ∈ F) :
    ∑ S ∈ F, voronoiPoU F₀ hN S q = 1 := by
  have hpos := voronoiSum_pos hN hq
  simp only [voronoiPoU, ite_eq_left hq, ← Finset.sum_div, ← voronoiSum_eq_finset_sum hN hq hF]
  exact div_self hpos.ne'

/-- Global $C^2$ regularity of `voronoiPoU` on `archCone F₀ N` (`\label{thm:br-vpu-pou}`). -/
theorem voronoiPoU_contDiffOn {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) :
    ContDiffOn ℝ 2 (voronoiPoU F₀ hN S) (archCone F₀ N) := by
  intro q₀ hq₀
  obtain ⟨U, F, hU_open, hq₀U, hU_sub, hF⟩ := voronoiConvCover_locallyFinite hN q₀ hq₀
  have hsum_c2 : ContDiff ℝ 2 (fun q ↦ ∑ T ∈ F, voronoiBump F₀ hN T q) :=
    ContDiff.sum fun T _ ↦ contDiff_two_harmBump (voronoiOutVecs_nonempty hN T)
  have hnum_c2 : ContDiff ℝ 2 (voronoiBump F₀ hN S) :=
    contDiff_two_harmBump (voronoiOutVecs_nonempty hN S)
  have hdiv_c2 : ContDiffAt ℝ 2 (fun q ↦ voronoiBump F₀ hN S q / ∑ T ∈ F, voronoiBump F₀ hN T q)
      q₀ := by
    have hne : ∑ T ∈ F, voronoiBump F₀ hN T q₀ ≠ 0 := by
      rw [← voronoiSum_eq_finset_sum hN hq₀ fun T hT ↦ hF T ⟨q₀, hq₀U, hT⟩]
      exact (voronoiSum_pos hN hq₀).ne'
    exact hnum_c2.contDiffAt.div hsum_c2.contDiffAt hne
  have hev : voronoiPoU F₀ hN S =ᶠ[𝓝 q₀]
      fun q ↦ voronoiBump F₀ hN S q / ∑ T ∈ F, voronoiBump F₀ hN T q :=
    Filter.eventually_of_mem (hU_open.mem_nhds hq₀U) fun q hqU ↦ by
      unfold voronoiPoU
      rw [ite_eq_left (hU_sub hqU), voronoiSum_eq_finset_sum hN (hU_sub hqU) fun T hT ↦
        hF T ⟨q, hqU, hT⟩]
  exact (hdiv_c2.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Global $C^2$ regularity of `voronoiPoUCone` on `archPosConeOpens F₀ N`
(`\label{thm:br-vpu-pou}`). -/
theorem voronoiPoUCone_contDiffOn {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) :
    ContDiffOn ℝ 2 (voronoiPoUCone F₀ hN S) (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
  (voronoiPoU_contDiffOn hN S).comp (archHermToRyshkov F₀ N).contDiff.contDiffOn
    fun P hP ↦ (archHermToRyshkov_mem_cone_iff P).mpr hP

/-- Explicit first and second Fréchet derivatives of `voronoiPoU` at any `q ∈ archCone F₀ N`
(`\label{prop:br-vpu-deriv}`). -/
private theorem voronoiPoU_derivs_at {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) {q : ↥(hermSubspace F₀ N)}
    {F : Finset (VoronoiFace F₀ N)} {U : Set ↥(hermSubspace F₀ N)}
    (hU_open : IsOpen U) (hqU : q ∈ U) (hU_sub : U ⊆ archCone F₀ N)
    (hF : ∀ T : VoronoiFace F₀ N, (U ∩ voronoiConvCover F₀ hN T).Nonempty → T ∈ F) :
    let g := fun x ↦ ∑ T ∈ F, voronoiBump F₀ hN T x
    let g' := fun x ↦ ∑ T ∈ F, harmBumpD1 (voronoiOutVecs F₀ hN T) x
    let g'' := fun x ↦ ∑ T ∈ F, harmBumpD2 (voronoiOutVecs F₀ hN T) x
    let f := voronoiBump F₀ hN S
    let f' := harmBumpD1 (voronoiOutVecs F₀ hN S)
    let f'' := harmBumpD2 (voronoiOutVecs F₀ hN S)
    fderiv ℝ (voronoiPoU F₀ hN S) q =
      (g q)⁻¹ • f' q - (f q * ((g q)⁻¹) ^ 2) • g' q ∧
    fderiv ℝ (fderiv ℝ (voronoiPoU F₀ hN S)) q =
      (g q)⁻¹ • f'' q - (((g q)⁻¹) ^ 2 • g' q).smulRight (f' q) -
        (((g q)⁻¹) ^ 2 • f' q).smulRight (g' q) +
        ((2 * f q * ((g q)⁻¹) ^ 3) • g' q).smulRight (g' q) -
        (f q * ((g q)⁻¹) ^ 2) • g'' q := by
  intro g g' g'' f f' f''
  have hg_pos : ∀ x ∈ U, 0 < g x := fun x hx ↦ by
    have heq := voronoiSum_eq_finset_sum hN (hU_sub hx) fun T hT ↦ hF T ⟨x, hx, hT⟩
    dsimp only [g]; rw [← heq]; exact voronoiSum_pos hN (hU_sub hx)
  have hf_d : ∀ x, HasFDerivAt f (f' x) x := fun x ↦
    hasFDerivAt_harmBump (voronoiOutVecs_nonempty hN S) x
  have hf'_d : ∀ x, HasFDerivAt f' (f'' x) x := fun x ↦
    hasFDerivAt_harmBumpD1 (voronoiOutVecs_nonempty hN S) x
  have hg_d : ∀ x, HasFDerivAt g (g' x) x := fun x ↦
    HasFDerivAt.fun_sum fun T _ ↦ hasFDerivAt_harmBump (voronoiOutVecs_nonempty hN T) x
  have hg'_d : ∀ x, HasFDerivAt g' (g'' x) x := fun x ↦
    HasFDerivAt.fun_sum fun T _ ↦ hasFDerivAt_harmBumpD1 (voronoiOutVecs_nonempty hN T) x
  have hD1_at : ∀ x ∈ U, HasFDerivAt (voronoiPoU F₀ hN S)
      ((g x)⁻¹ • f' x - (f x * ((g x)⁻¹) ^ 2) • g' x) x := fun x hx ↦ by
    have hev : voronoiPoU F₀ hN S =ᶠ[𝓝 x] fun y ↦ f y * (g y)⁻¹ :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy ↦ by
        unfold voronoiPoU
        rw [ite_eq_left (hU_sub hy), div_eq_mul_inv,
          voronoiSum_eq_finset_sum hN (hU_sub hy) fun T hT ↦ hF T ⟨y, hy, hT⟩]
    have hginv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-((g x)⁻¹) ^ 2) • g' x) x := by
      refine ((hasDerivAt_inv (hg_pos x hx).ne').comp_hasFDerivAt x (hg_d x)).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul, inv_pow]
    have hmul := (hf_d x).mul hginv
    refine (hmul.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have h1 : fderiv ℝ (voronoiPoU F₀ hN S) q =
      (g q)⁻¹ • f' q - (f q * ((g q)⁻¹) ^ 2) • g' q := (hD1_at q hqU).fderiv
  have hev_d1 : fderiv ℝ (voronoiPoU F₀ hN S) =ᶠ[𝓝 q]
      fun x ↦ (g x)⁻¹ • f' x - (f x * ((g x)⁻¹) ^ 2) • g' x :=
    Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun x hx ↦ (hD1_at x hx).fderiv
  have hginv_q : HasFDerivAt (fun x ↦ (g x)⁻¹) ((-((g q)⁻¹) ^ 2) • g' q) q := by
    refine ((hasDerivAt_inv (hg_pos q hqU).ne').comp_hasFDerivAt q (hg_d q)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, inv_pow]
  have hginv2_q : HasFDerivAt (fun x ↦ ((g x)⁻¹) ^ 2) ((-2 * ((g q)⁻¹) ^ 3) • g' q) q := by
    refine (hginv_q.pow 2).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have ht1 := hginv_q.smul (hf'_d q)
  have ht2 := ((hf_d q).mul hginv2_q).smul (hg'_d q)
  have hD2 : HasFDerivAt (fderiv ℝ (voronoiPoU F₀ hN S))
      ((g q)⁻¹ • f'' q - (((g q)⁻¹) ^ 2 • g' q).smulRight (f' q) -
        (((g q)⁻¹) ^ 2 • f' q).smulRight (g' q) +
        ((2 * f q * ((g q)⁻¹) ^ 3) • g' q).smulRight (g' q) -
        (f q * ((g q)⁻¹) ^ 2) • g'' q) q := by
    refine ((ht1.sub ht2).congr_of_eventuallyEq hev_d1).congr_fderiv ?_
    ext v₁ v₂
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, Pi.mul_apply]
    ring
  exact ⟨h1, hD2.fderiv⟩

/-! #### Matrix Norm Bounds on `C.fundDom` -/

private theorem matNorm_pos_of_sl {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) : 0 < matNorm g := by
  have hne : g.1 ≠ 0 := fun h0 ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hdet := g.2
    rw [h0, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  exact lt_of_lt_of_le (norm_pos_iff.mpr hj) <|
    (Finset.single_le_sum (f := fun j ↦ ‖g.1 i j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun i ↦ ∑ j : Fin N, ‖g.1 i j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

private theorem l2_opNorm_le_sum_entries {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    ‖A‖ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := 𝕜) A x‖ ^ 2 ≤
      ((∑ i : Fin N, ∑ j : Fin N, ‖A i j‖) * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin N, ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := 𝕜) A x).ofLp i‖ ^ 2
        ≤ ∑ i : Fin N, ((∑ j : Fin N, ‖A i j‖) * ‖x‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : ‖(A *ᵥ x.ofLp) i‖ ≤ (∑ j : Fin N, ‖A i j‖) * ‖x‖ := by
              rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) hi 2
      _ ≤ (∑ i : Fin N, (∑ j : Fin N, ‖A i j‖) * ‖x‖) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg x)
      _ = ((∑ i : Fin N, ∑ j : Fin N, ‖A i j‖) * ‖x‖) ^ 2 := by rw [← Finset.sum_mul]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (norm_nonneg x)) hsq

private theorem norm_mul_conjTranspose_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) (X : Matrix (Fin N) (Fin N) 𝕜) :
    ‖g.1 * X * g.1ᴴ‖ ≤ (matNorm g) ^ 2 * ‖X‖ := by
  have hg : ‖g.1‖ ≤ matNorm g := l2_opNorm_le_sum_entries g.1
  calc ‖g.1 * X * g.1ᴴ‖
      ≤ ‖g.1 * X‖ * ‖g.1ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖g.1‖ * ‖X‖) * ‖g.1‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖g.1‖ ^ 2 * ‖X‖ := by ring
    _ ≤ (matNorm g) ^ 2 * ‖X‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hg 2) (norm_nonneg _)

private theorem sl_mul_conj_lower_eig {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (hAB : A * B = 1)
    (u : Fin N → ℂ) (hu : ∑ i : Fin N, ‖u i‖ ^ 2 = 1) :
    1 ≤ (∑ i : Fin N, ∑ j : Fin N, ‖B i j‖) ^ 2 * (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re := by
  let y : Fin N → ℂ := Aᴴ *ᵥ u
  have hy_norm : (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re = ∑ j : Fin N, ‖y j‖ ^ 2 := by
    have h1 : star u ⬝ᵥ ((A * Aᴴ) *ᵥ u) = star y ⬝ᵥ y := by
      dsimp only [y]
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.star_apply, Complex.star_def]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hu_eq : Bᴴ *ᵥ y = u := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul,
      hAB, Matrix.conjTranspose_one, Matrix.one_mulVec]
  have h1 : ∀ i : Fin N, ‖u i‖ ^ 2 ≤ (∑ j : Fin N, ‖B j i‖ ^ 2) * ∑ j : Fin N, ‖y j‖ ^ 2 :=
    fun i ↦ by
      have hi : u i = ∑ j : Fin N, star (B j i) * y j := by
        simpa [mulVec, dotProduct, Matrix.conjTranspose_apply] using (congrFun hu_eq i).symm
      rw [hi]
      have htri : ‖∑ j : Fin N, star (B j i) * y j‖ ≤ ∑ j : Fin N, ‖B j i‖ * ‖y j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, norm_star])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖B j i‖) (fun j ↦ ‖y j‖))
  have h2 : 1 ≤ (∑ i : Fin N, ∑ j : Fin N, ‖B j i‖ ^ 2) * ∑ j : Fin N, ‖y j‖ ^ 2 := by
    rw [← hu, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ h1 i
  have hsq : ∑ i : Fin N, ∑ j : Fin N, ‖B j i‖ ^ 2 ≤ (∑ i : Fin N, ∑ j : Fin N, ‖B i j‖) ^ 2 := by
    rw [Finset.sum_comm]
    have hsub : ∀ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 ≤ (∑ j : Fin N, ‖B i j‖) ^ 2 := fun i ↦
      Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg _
    exact (Finset.sum_le_sum fun i _ ↦ hsub i).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
  rw [hy_norm]
  exact h2.trans (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma msum_pos {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (q : ArchProd F₀ N) :
    0 < (∑ w : RealPlace F₀, matNorm (q.1 w)) +
      (∑ w : ComplexPlace F₀, matNorm (q.2 w)) := by
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F₀ →+* ℂ))
  by_cases hR : (InfinitePlace.mk σ₀).IsReal
  · let w₀ : RealPlace F₀ := ⟨_, hR⟩
    exact add_pos_of_pos_of_nonneg
      (lt_of_lt_of_le (matNorm_pos_of_sl hN (q.1 w₀))
        (Finset.single_le_sum (f := fun w : RealPlace F₀ ↦ matNorm (q.1 w))
          (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w₀)))
      (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _)
  · let w₀ : ComplexPlace F₀ := ⟨_, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _)
      (lt_of_lt_of_le (matNorm_pos_of_sl hN (q.2 w₀))
        (Finset.single_le_sum (f := fun w : ComplexPlace F₀ ↦ matNorm (q.2 w))
          (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w₀)))

private lemma isum_pos {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (q : ArchProd F₀ N) :
    0 < (∑ w : RealPlace F₀, matNorm (q.1 w)⁻¹) +
      (∑ w : ComplexPlace F₀, matNorm (q.2 w)⁻¹) := by
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F₀ →+* ℂ))
  by_cases hR : (InfinitePlace.mk σ₀).IsReal
  · let w₀ : RealPlace F₀ := ⟨_, hR⟩
    exact add_pos_of_pos_of_nonneg
      (lt_of_lt_of_le (matNorm_pos_of_sl hN (q.1 w₀)⁻¹)
        (Finset.single_le_sum (f := fun w : RealPlace F₀ ↦ matNorm (q.1 w)⁻¹)
          (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w₀)))
      (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _)
  · let w₀ : ComplexPlace F₀ := ⟨_, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _)
      (lt_of_lt_of_le (matNorm_pos_of_sl hN (q.2 w₀)⁻¹)
        (Finset.single_le_sum (f := fun w : ComplexPlace F₀ ↦ matNorm (q.2 w)⁻¹)
          (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w₀)))

private lemma sum_mul_sum_le_card {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) (B : ℝ) (h : ∀ a b, f a * g b ≤ B) :
    (∑ a : α, f a) * (∑ b : β, g b) ≤ (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * B := by
  rw [Finset.sum_mul]
  calc ∑ a : α, f a * ∑ b : β, g b
      ≤ ∑ _a : α, (Fintype.card β : ℝ) * B := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Finset.mul_sum]
        calc ∑ b : β, f a * g b ≤ ∑ _b : β, B := Finset.sum_le_sum fun b _ ↦ h a b
          _ = (Fintype.card β : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private lemma toRyshkovFamily_eq {F₀ : Type} [Field F₀] {N : ℕ}
    (H : ArchHermSpace F₀ N) (σ : F₀ →+* ℂ) :
    toRyshkovFamily H σ =
      @dite _ ((InfinitePlace.mk σ).IsReal) (Classical.propDecidable _)
        (fun hR ↦ ((H.1 ⟨InfinitePlace.mk σ, hR⟩).1).map Complex.ofReal)
        (fun hR ↦
          let w : ComplexPlace F₀ :=
            ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
          @ite _ (σ = cpxFieldHom w) (Classical.propDecidable _)
            (H.2 w).1 (((H.2 w).1).map star)) :=
  rfl

private lemma fundDom_ryshkov_lower_eig {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (q : ArchProd F₀ N) (σ : F₀ →+* ℂ) (u : Fin N → ℂ)
    (hu : ∑ i : Fin N, ‖u i‖ ^ 2 = 1) :
    (((∑ w : RealPlace F₀, matNorm (q.1 w)⁻¹) +
        (∑ w : ComplexPlace F₀, matNorm (q.2 w)⁻¹)) ^ 2)⁻¹ ≤
      (star u ⬝ᵥ (fromHerm (archHermToRyshkov F₀ N
        (archConeAct q (archConeBasepoint F₀ N)).1) σ *ᵥ u)).re := by
  set Isum : ℝ := (∑ w : RealPlace F₀, matNorm (q.1 w)⁻¹) +
    (∑ w : ComplexPlace F₀, matNorm (q.2 w)⁻¹)
  have hIsum_pos : 0 < Isum := isum_pos hN q
  let P : ArchHermSpace F₀ N := (archConeAct q (archConeBasepoint F₀ N)).1
  rw [fromHerm_archHermToRyshkov, toRyshkovFamily_eq]
  by_cases hR : (InfinitePlace.mk σ).IsReal
  · rw [dite_eq_left hR]
    let w : RealPlace F₀ := ⟨InfinitePlace.mk σ, hR⟩
    let A : Matrix (Fin N) (Fin N) ℂ := ((q.1 w).1).map Complex.ofReal
    let B : Matrix (Fin N) (Fin N) ℂ := ((q.1 w)⁻¹.1).map Complex.ofReal
    have hAB : A * B = 1 := by
      have hm : (q.1 w).1 * (q.1 w)⁻¹.1 = 1 := by
        change (q.1 w * (q.1 w)⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      change (Complex.ofRealHom.mapMatrix) (q.1 w).1 *
        (Complex.ofRealHom.mapMatrix) (q.1 w)⁻¹.1 = 1
      rw [← map_mul, hm, map_one]
    have hAA : ((P.1 w).1).map Complex.ofReal = A * Aᴴ := by
      have hPw : (P.1 w).1 = (q.1 w).1 * 1 * (q.1 w).1ᴴ := rfl
      rw [hPw, Matrix.mul_one]
      change (Complex.ofRealHom.mapMatrix) ((q.1 w).1 * (q.1 w).1ᴴ) = A * Aᴴ
      rw [map_mul]
      congr 1; ext i j; simp [A, Matrix.conjTranspose_apply]
    have hle := sl_mul_conj_lower_eig A B hAB u hu
    have hBn : ∑ i, ∑ j, ‖B i j‖ ≤ Isum := by
      have heq : ∑ i, ∑ j, ‖B i j‖ = matNorm (q.1 w)⁻¹ := by rw [matNorm_def]; simp [B]
      rw [heq]
      exact (Finset.single_le_sum (f := fun w : RealPlace F₀ ↦ matNorm (q.1 w)⁻¹)
          (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _))
    have hre_nn : 0 ≤ (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re := by
      by_contra hlt; push Not at hlt; nlinarith [sq_nonneg (∑ i, ∑ j, ‖B i j‖)]
    have h1 : 1 ≤ Isum ^ 2 * (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re :=
      hle.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          hBn 2) hre_nn)
    rw [hAA]; exact (inv_le_iff_one_le_mul₀' (sq_pos_of_pos hIsum_pos)).mpr h1
  · rw [dite_eq_right hR]
    let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    dsimp only
    split_ifs
    · let A : Matrix (Fin N) (Fin N) ℂ := (q.2 w).1
      let B : Matrix (Fin N) (Fin N) ℂ := (q.2 w)⁻¹.1
      have hAB : A * B = 1 := by
        change (q.2 w * (q.2 w)⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      have hAA : (P.2 w).1 = A * Aᴴ := by
        have hPw : (P.2 w).1 = (q.2 w).1 * 1 * (q.2 w).1ᴴ := rfl
        rw [hPw, Matrix.mul_one]
      have hle := sl_mul_conj_lower_eig A B hAB u hu
      have hBn : ∑ i, ∑ j, ‖B i j‖ ≤ Isum :=
        (Finset.single_le_sum (f := fun w : ComplexPlace F₀ ↦ matNorm (q.2 w)⁻¹)
            (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _))
      have hre_nn : 0 ≤ (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re := by
        by_contra hlt; push Not at hlt; nlinarith [sq_nonneg (∑ i, ∑ j, ‖B i j‖)]
      have h1 : 1 ≤ Isum ^ 2 * (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re :=
        hle.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            norm_nonneg _) hBn 2) hre_nn)
      rw [hAA]; exact (inv_le_iff_one_le_mul₀' (sq_pos_of_pos hIsum_pos)).mpr h1
    · let A : Matrix (Fin N) (Fin N) ℂ := (q.2 w).1.map star
      let B : Matrix (Fin N) (Fin N) ℂ := (q.2 w)⁻¹.1.map star
      have hAB : A * B = 1 := by
        have hm : (q.2 w).1 * (q.2 w)⁻¹.1 = 1 := by
          change (q.2 w * (q.2 w)⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
        change ((starRingEnd ℂ).mapMatrix) (q.2 w).1 *
          ((starRingEnd ℂ).mapMatrix) (q.2 w)⁻¹.1 = 1
        rw [← map_mul, hm, map_one]
      have hAA : (P.2 w).1.map star = A * Aᴴ := by
        have hPw : (P.2 w).1 = (q.2 w).1 * 1 * (q.2 w).1ᴴ := rfl
        rw [hPw, Matrix.mul_one]
        change ((starRingEnd ℂ).mapMatrix) ((q.2 w).1 * (q.2 w).1ᴴ) = A * Aᴴ
        rw [map_mul]
        congr 1
      have hle := sl_mul_conj_lower_eig A B hAB u hu
      have hBn : ∑ i, ∑ j, ‖B i j‖ ≤ Isum := by
        have heq : ∑ i, ∑ j, ‖B i j‖ = matNorm (q.2 w)⁻¹ := by rw [matNorm_def]; simp [B]
        rw [heq]
        exact (Finset.single_le_sum (f := fun w : ComplexPlace F₀ ↦ matNorm (q.2 w)⁻¹)
            (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _))
      have hre_nn : 0 ≤ (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re := by
        by_contra hlt; push Not at hlt; nlinarith [sq_nonneg (∑ i, ∑ j, ‖B i j‖)]
      have h1 : 1 ≤ Isum ^ 2 * (star u ⬝ᵥ ((A * Aᴴ) *ᵥ u)).re :=
        hle.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            norm_nonneg _) hBn 2) hre_nn)
      rw [hAA]; exact (inv_le_iff_one_le_mul₀' (sq_pos_of_pos hIsum_pos)).mpr h1

private lemma archHermAct_norm_le_msum_sq {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (q : ArchProd F₀ N) (Z : ArchHermSpace F₀ N) :
    ‖archHermAct q Z‖ ≤
      ((∑ w : RealPlace F₀, matNorm (q.1 w)) +
        (∑ w : ComplexPlace F₀, matNorm (q.2 w))) ^ 2 * ‖Z‖ := by
  set Msum : ℝ := (∑ w : RealPlace F₀, matNorm (q.1 w)) +
    (∑ w : ComplexPlace F₀, matNorm (q.2 w))
  have hMnn : 0 ≤ Msum := add_nonneg (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _)
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg Msum) (norm_nonneg Z))]
    intro w
    change ‖(q.1 w).1 * (Z.1 w).1 * (q.1 w).1ᴴ‖ ≤ Msum ^ 2 * ‖Z‖
    have hm : matNorm (q.1 w) ≤ Msum :=
      (Finset.single_le_sum (f := fun w : RealPlace F₀ ↦ matNorm (q.1 w))
          (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _))
    have hZ : ‖(Z.1 w).1‖ ≤ ‖Z‖ := (norm_le_pi_norm Z.1 w).trans (le_max_left _ _)
    exact (norm_mul_conjTranspose_le (q.1 w) (Z.1 w).1).trans
      (mul_le_mul (pow_le_pow_left₀ (matNorm_nonneg _) hm 2) hZ (norm_nonneg _) (sq_nonneg Msum))
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg Msum) (norm_nonneg Z))]
    intro w
    change ‖(q.2 w).1 * (Z.2 w).1 * (q.2 w).1ᴴ‖ ≤ Msum ^ 2 * ‖Z‖
    have hm : matNorm (q.2 w) ≤ Msum :=
      (Finset.single_le_sum (f := fun w : ComplexPlace F₀ ↦ matNorm (q.2 w))
          (fun _ _ ↦ matNorm_nonneg _) (Finset.mem_univ w)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ matNorm_nonneg _))
    have hZ : ‖(Z.2 w).1‖ ≤ ‖Z‖ := (norm_le_pi_norm Z.2 w).trans (le_max_right _ _)
    exact (norm_mul_conjTranspose_le (q.2 w) (Z.2 w).1).trans
      (mul_le_mul (pow_le_pow_left₀ (matNorm_nonneg _) hm 2) hZ (norm_nonneg _) (sq_nonneg Msum))

private lemma voronoiPoUCone_fderiv_comp {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F₀ N) {P : ArchHermSpace F₀ N}
    (hP : archHermToRyshkov F₀ N P ∈ archCone F₀ N) (X Y : ArchHermSpace F₀ N) :
    let Lmap := (archHermToRyshkov F₀ N).toContinuousLinearMap
    fderiv ℝ (voronoiPoUCone F₀ hN S) P =
        (fderiv ℝ (voronoiPoU F₀ hN S) (Lmap P)).comp Lmap ∧
      fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ hN S)) P X Y =
        fderiv ℝ (fderiv ℝ (voronoiPoU F₀ hN S)) (Lmap P) (Lmap X) (Lmap Y) := by
  intro Lmap
  have hcomp1 : fderiv ℝ (voronoiPoUCone F₀ hN S) P =
      (fderiv ℝ (voronoiPoU F₀ hN S) (Lmap P)).comp Lmap := by
    have hdiff : DifferentiableAt ℝ (voronoiPoU F₀ hN S) (Lmap P) :=
      ((voronoiPoU_contDiffOn hN S).contDiffAt
        ((archCone_open F₀ hN).mem_nhds hP)).differentiableAt (by norm_num)
    exact (hdiff.hasFDerivAt.comp P Lmap.hasFDerivAt).fderiv
  refine ⟨hcomp1, ?_⟩
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (voronoiPoU F₀ hN S)) (Lmap P) :=
    (((voronoiPoU_contDiffOn hN S).fderiv_of_isOpen (archCone_open F₀ hN)
      (by norm_num)).differentiableOn one_ne_zero (Lmap P) hP).differentiableAt
      ((archCone_open F₀ hN).mem_nhds hP)
  have hev_d1 : fderiv ℝ (voronoiPoUCone F₀ hN S) =ᶠ[𝓝 P]
      fun P' ↦ (ContinuousLinearMap.compL ℝ (ArchHermSpace F₀ N) ↥(hermSubspace F₀ N) ℝ)
        (fderiv ℝ (voronoiPoU F₀ hN S) (Lmap P')) Lmap := by
    have hopen : IsOpen (Lmap ⁻¹' archCone F₀ N) := (archCone_open F₀ hN).preimage Lmap.continuous
    refine Filter.eventually_of_mem (hopen.mem_nhds hP) fun P' hP' ↦ ?_
    have hd' : DifferentiableAt ℝ (voronoiPoU F₀ hN S) (Lmap P') :=
      ((voronoiPoU_contDiffOn hN S).contDiffAt
        ((archCone_open F₀ hN).mem_nhds hP')).differentiableAt (by norm_num)
    exact (hd'.hasFDerivAt.comp P' Lmap.hasFDerivAt).fderiv
  let postComp : (↥(hermSubspace F₀ N) →L[ℝ] ℝ) →L[ℝ] (ArchHermSpace F₀ N →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ArchHermSpace F₀ N) ↥(hermSubspace F₀ N) ℝ).flip Lmap
  have hd_comp : HasFDerivAt (fderiv ℝ (voronoiPoUCone F₀ hN S))
      ((postComp.comp (fderiv ℝ (fderiv ℝ (voronoiPoU F₀ hN S)) (Lmap P))).comp Lmap) P :=
    ((postComp.hasFDerivAt.comp (Lmap P) hdiff2.hasFDerivAt).comp P
      Lmap.hasFDerivAt).congr_of_eventuallyEq hev_d1
  rw [hd_comp.fderiv]; rfl

private lemma first_deriv_quot_bound {gQ fQ f1 g1 A₁ S card E nx : ℝ}
    (hgQ : 0 < gQ) (hf_nn : 0 ≤ fQ / gQ) (hf_le1 : fQ / gQ ≤ 1)
    (hE : 0 ≤ E) (hnx : 0 ≤ nx) (hS : S = (1 + card) * A₁ + 1)
    (hf1 : |f1| / gQ ≤ A₁ * (1 + E) ^ 2 * nx)
    (hg1 : |g1| / gQ ≤ card * A₁ * (1 + E) ^ 2 * nx) :
    |gQ⁻¹ * f1 - fQ * gQ⁻¹ ^ 2 * g1| ≤ S * (1 + E) ^ 2 * nx := by
  refine (abs_sub _ _).trans ?_
  have ht1 : |gQ⁻¹ * f1| ≤ A₁ * (1 + E) ^ 2 * nx := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hgQ), inv_mul_eq_div]; exact hf1
  have ht2 : |fQ * gQ⁻¹ ^ 2 * g1| ≤ card * A₁ * (1 + E) ^ 2 * nx := by
    have heq : fQ * gQ⁻¹ ^ 2 * g1 = (fQ / gQ) * (g1 / gQ) := by field_simp [hgQ.ne']
    rw [heq, abs_mul, abs_of_nonneg hf_nn, abs_div, abs_of_pos hgQ]
    exact (mul_le_mul hf_le1 hg1 (div_nonneg (abs_nonneg _) hgQ.le) zero_le_one).trans
      (by rw [one_mul])
  have h1E : (1 : ℝ) ≤ (1 + E) ^ 2 := by nlinarith
  rw [hS]; nlinarith

private lemma second_deriv_quot_bound
    {gQ fQ f1X f1Y f2XY g1X g1Y g2XY A₁ A₂ C₂ card E nx ny : ℝ}
    (hgQ : 0 < gQ) (hfQ : 0 ≤ fQ) (hf_le1 : fQ / gQ ≤ 1)
    (hA₁ : 0 ≤ A₁) (hcard : 0 ≤ card) (hE : 0 ≤ E) (hnx : 0 ≤ nx) (hny : 0 ≤ ny)
    (hC₂ : C₂ = (1 + card) * A₂ + (2 * card + 2 * card ^ 2) * A₁ ^ 2 + 1)
    (hf1X : |f1X| / gQ ≤ A₁ * (1 + E) ^ 2 * nx) (hf1Y : |f1Y| / gQ ≤ A₁ * (1 + E) ^ 2 * ny)
    (hf2 : |f2XY| / gQ ≤ A₂ * (1 + E) ^ 4 * nx * ny)
    (hg1X : |g1X| / gQ ≤ card * A₁ * (1 + E) ^ 2 * nx)
    (hg1Y : |g1Y| / gQ ≤ card * A₁ * (1 + E) ^ 2 * ny)
    (hg2 : |g2XY| / gQ ≤ card * A₂ * (1 + E) ^ 4 * nx * ny) :
    |gQ⁻¹ * f2XY - gQ⁻¹ ^ 2 * g1X * f1Y - gQ⁻¹ ^ 2 * f1X * g1Y +
        2 * fQ * gQ⁻¹ ^ 3 * g1X * g1Y - fQ * gQ⁻¹ ^ 2 * g2XY| ≤
      C₂ * (1 + E) ^ 4 * nx * ny := by
  have hg_inv : 0 < gQ⁻¹ := inv_pos.mpr hgQ
  have htri : |gQ⁻¹ * f2XY - gQ⁻¹ ^ 2 * g1X * f1Y - gQ⁻¹ ^ 2 * f1X * g1Y +
        2 * fQ * gQ⁻¹ ^ 3 * g1X * g1Y - fQ * gQ⁻¹ ^ 2 * g2XY| ≤
      |f2XY| / gQ + (|g1X| / gQ) * (|f1Y| / gQ) + (|f1X| / gQ) * (|g1Y| / gQ) +
      2 * (fQ / gQ) * (|g1X| / gQ) * (|g1Y| / gQ) + (fQ / gQ) * (|g2XY| / gQ) := by
    have h1 : |gQ⁻¹ * f2XY| = |f2XY| / gQ := by
      rw [abs_mul, abs_of_pos hg_inv, inv_mul_eq_div]
    have h2 : |gQ⁻¹ ^ 2 * g1X * f1Y| = (|g1X| / gQ) * (|f1Y| / gQ) := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hg_inv)]; field_simp [hgQ.ne']
    have h3 : |gQ⁻¹ ^ 2 * f1X * g1Y| = (|f1X| / gQ) * (|g1Y| / gQ) := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hg_inv)]; field_simp [hgQ.ne']
    have h4 : |2 * fQ * gQ⁻¹ ^ 3 * g1X * g1Y| =
        2 * (fQ / gQ) * (|g1X| / gQ) * (|g1Y| / gQ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hfQ,
        abs_of_pos (pow_pos hg_inv 3)]
      field_simp [hgQ.ne']
    have h5 : |fQ * gQ⁻¹ ^ 2 * g2XY| = (fQ / gQ) * (|g2XY| / gQ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hfQ, abs_of_pos (sq_pos_of_pos hg_inv)]
      field_simp [hgQ.ne']
    have hsub1 := abs_sub (gQ⁻¹ * f2XY - gQ⁻¹ ^ 2 * g1X * f1Y - gQ⁻¹ ^ 2 * f1X * g1Y +
      2 * fQ * gQ⁻¹ ^ 3 * g1X * g1Y) (fQ * gQ⁻¹ ^ 2 * g2XY)
    have hadd1 := abs_add_le (gQ⁻¹ * f2XY - gQ⁻¹ ^ 2 * g1X * f1Y - gQ⁻¹ ^ 2 * f1X * g1Y)
      (2 * fQ * gQ⁻¹ ^ 3 * g1X * g1Y)
    have hsub2 := abs_sub (gQ⁻¹ * f2XY - gQ⁻¹ ^ 2 * g1X * f1Y) (gQ⁻¹ ^ 2 * f1X * g1Y)
    have hsub3 := abs_sub (gQ⁻¹ * f2XY) (gQ⁻¹ ^ 2 * g1X * f1Y)
    linarith
  have hb2 : (|g1X| / gQ) * (|f1Y| / gQ) ≤ card * A₁ ^ 2 * (1 + E) ^ 4 * nx * ny :=
    (mul_le_mul hg1X hf1Y (div_nonneg (abs_nonneg _) hgQ.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hcard hA₁) (sq_nonneg _)) hnx)).trans_eq (by ring)
  have hb3 : (|f1X| / gQ) * (|g1Y| / gQ) ≤ card * A₁ ^ 2 * (1 + E) ^ 4 * nx * ny :=
    (mul_le_mul hf1X hg1Y (div_nonneg (abs_nonneg _) hgQ.le)
      (mul_nonneg (mul_nonneg hA₁ (sq_nonneg _)) hnx)).trans_eq (by ring)
  have hb4 : 2 * (fQ / gQ) * (|g1X| / gQ) * (|g1Y| / gQ) ≤
      2 * card ^ 2 * A₁ ^ 2 * (1 + E) ^ 4 * nx * ny := by
    have hp := mul_le_mul hg1X hg1Y (div_nonneg (abs_nonneg _) hgQ.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hcard hA₁) (sq_nonneg _)) hnx)
    have h2f : 2 * (fQ / gQ) ≤ 2 := by linarith
    calc 2 * (fQ / gQ) * (|g1X| / gQ) * (|g1Y| / gQ)
        = (2 * (fQ / gQ)) * ((|g1X| / gQ) * (|g1Y| / gQ)) := by ring
      _ ≤ 2 * ((card * A₁ * (1 + E) ^ 2 * nx) * (card * A₁ * (1 + E) ^ 2 * ny)) :=
          mul_le_mul h2f hp (mul_nonneg (div_nonneg (abs_nonneg _) hgQ.le)
            (div_nonneg (abs_nonneg _) hgQ.le)) zero_le_two
      _ = 2 * card ^ 2 * A₁ ^ 2 * (1 + E) ^ 4 * nx * ny := by ring
  have hb5 : (fQ / gQ) * (|g2XY| / gQ) ≤ card * A₂ * (1 + E) ^ 4 * nx * ny :=
    (mul_le_mul hf_le1 hg2 (div_nonneg (abs_nonneg _) hgQ.le) zero_le_one).trans (by rw [one_mul])
  have h1E2 : (1 : ℝ) ≤ (1 + E) ^ 2 := by nlinarith
  have h1E4 : (1 : ℝ) ≤ (1 + E) ^ 4 := by nlinarith
  have hxy : 0 ≤ nx * ny := mul_nonneg hnx hny
  refine htri.trans ?_
  rw [hC₂]; nlinarith

private lemma eval_d2_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gQ fQ : ℝ) (f1 g1 : E →L[ℝ] ℝ) (f2 g2 : E →L[ℝ] E →L[ℝ] ℝ) (vX vY : E) :
    (gQ⁻¹ • f2 - (gQ⁻¹ ^ 2 • g1).smulRight f1 - (gQ⁻¹ ^ 2 • f1).smulRight g1 +
      ((2 * fQ * gQ⁻¹ ^ 3) • g1).smulRight g1 - (fQ * gQ⁻¹ ^ 2) • g2) vX vY =
    gQ⁻¹ * f2 vX vY - gQ⁻¹ ^ 2 * g1 vX * f1 vY - gQ⁻¹ ^ 2 * f1 vX * g1 vY +
      2 * fQ * gQ⁻¹ ^ 3 * g1 vX * g1 vY - fQ * gQ⁻¹ ^ 2 * g2 vX vY := by
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private lemma harmBump_d1_d2_div_le {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN1 : 1 ≤ N) {𝒮 F : Finset (VoronoiFace F₀ N)} {q : ArchProd F₀ N}
    {Q : ↥(hermSubspace F₀ N)}
    {gQ Msum Isum Wmax c₁ B₀ A₁ A₂ E : ℝ}
    (hWmax_pos : 0 < Wmax) (hc₁_pos : 0 < c₁) (hIsum_pos : 0 < Isum)
    (hA₁_nn : 0 ≤ A₁) (hA₂_nn : 0 ≤ A₂) (hE_nn : 0 ≤ E) (hgQ_pos : 0 < gQ)
    (hW_bound : ∀ T ∈ 𝒮, ∑ w ∈ voronoiOutVecs F₀ hN1 T, ‖w‖ ≤ Wmax)
    (hT_in_S : ∀ T : VoronoiFace F₀ N, Q ∈ openCone (voronoiOutVecs F₀ hN1 T) → T ∈ 𝒮)
    (hT_in_F : ∀ T : VoronoiFace F₀ N, Q ∈ openCone (voronoiOutVecs F₀ hN1 T) → T ∈ F)
    (hQ_g_eq : gQ = ∑ T ∈ F, voronoiBump F₀ hN1 T Q)
    (hQ_g_ge : (c₁ * (Isum ^ 2)⁻¹) ^ 4 ≤ gQ)
    (hA₁_eq : A₁ = 4 * Wmax * B₀ / c₁) (hA₂_eq : A₂ = 28 * Wmax ^ 2 * B₀ ^ 2 / c₁ ^ 2)
    (hM2I2 : ‖(archHermToRyshkov F₀ N).toContinuousLinearMap‖ * Msum ^ 2 * Isum ^ 2 ≤
      B₀ * (1 + E) ^ 2)
    (hact_le : ∀ Z : ArchHermSpace F₀ N,
      ‖(archHermToRyshkov F₀ N).toContinuousLinearMap (archHermAct q Z)‖ ≤
        ‖(archHermToRyshkov F₀ N).toContinuousLinearMap‖ * Msum ^ 2 * ‖Z‖) :
    let Lmap := (archHermToRyshkov F₀ N).toContinuousLinearMap
    (∀ (T : VoronoiFace F₀ N) (Z : ArchHermSpace F₀ N),
      |harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))| / gQ ≤
        A₁ * (1 + E) ^ 2 * ‖Z‖) ∧
    (∀ (T : VoronoiFace F₀ N) (Z₁ Z₂ : ArchHermSpace F₀ N),
      |harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
          (Lmap (archHermAct q Z₂))| / gQ ≤
        A₂ * (1 + E) ^ 4 * ‖Z₁‖ * ‖Z₂‖) := by
  intro Lmap
  have hI2_pos : 0 < (Isum ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hIsum_pos)
  have hcI_pos : 0 < c₁ * (Isum ^ 2)⁻¹ := mul_pos hc₁_pos hI2_pos
  refine ⟨fun T Z ↦ ?_, fun T Z₁ Z₂ ↦ ?_⟩
  · by_cases hTQ : Q ∈ openCone (voronoiOutVecs F₀ hN1 T)
    · have hH := harmMean_pos (voronoiOutVecs_nonempty hN1 T) hTQ
      have hH4_le : (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 4 ≤ gQ := by
        have h1 : voronoiBump F₀ hN1 T Q ≤ gQ := by
          rw [hQ_g_eq]
          exact Finset.single_le_sum (f := fun T' ↦ voronoiBump F₀ hN1 T' Q)
            (fun T' _ ↦ harmBump_nonneg _ Q) (hT_in_F T hTQ)
        unfold voronoiBump at h1; rwa [harmBump_of_mem hTQ] at h1
      have hH3_div : (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 3 / gQ ≤ (c₁ * (Isum ^ 2)⁻¹)⁻¹ := by
        have h4 : ((harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 3 / gQ) ^ 4 ≤
            ((c₁ * (Isum ^ 2)⁻¹)⁻¹) ^ 4 := by
          have hnum : (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 12 ≤ gQ ^ 3 := by
            have := pow_le_pow_left₀ (pow_nonneg hH.le 4) hH4_le 3; rwa [← pow_mul] at this
          rw [div_pow, ← pow_mul, inv_pow]
          calc (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 12 / gQ ^ 4
              ≤ gQ ^ 3 / gQ ^ 4 := div_le_div_of_nonneg_right hnum (pow_nonneg hgQ_pos.le 4)
            _ = gQ⁻¹ := by field_simp [hgQ_pos.ne']
            _ ≤ ((c₁ * (Isum ^ 2)⁻¹) ^ 4)⁻¹ := inv_anti₀ (pow_pos hcI_pos 4) hQ_g_ge
        exact le_of_pow_le_pow_left₀ (by norm_num) (inv_pos.mpr hcI_pos).le h4
      have hD1_n := harmBumpD1_norm_le (voronoiOutVecs_nonempty hN1 T) hTQ
      have h4H : 0 ≤ 4 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 3 :=
        mul_nonneg (by norm_num) (pow_nonneg hH.le 3)
      have hval : |harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))| ≤
          4 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 3 * Wmax * (‖Lmap‖ * Msum ^ 2 * ‖Z‖) :=
        calc |harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))|
            = ‖harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q‖ * ‖Lmap (archHermAct q Z)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (4 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 3 * Wmax) *
                (‖Lmap‖ * Msum ^ 2 * ‖Z‖) :=
              mul_le_mul (hD1_n.trans (mul_le_mul_of_nonneg_left (hW_bound T (hT_in_S T hTQ)) h4H))
                (hact_le Z) (norm_nonneg _) (mul_nonneg h4H hWmax_pos.le)
      calc |harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))| / gQ
          ≤ (4 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 3 * Wmax *
              (‖Lmap‖ * Msum ^ 2 * ‖Z‖)) / gQ := div_le_div_of_nonneg_right hval hgQ_pos.le
        _ = 4 * Wmax * ((harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 3 / gQ) *
              (‖Lmap‖ * Msum ^ 2 * ‖Z‖) := by ring
        _ ≤ 4 * Wmax * (c₁ * (Isum ^ 2)⁻¹)⁻¹ * (‖Lmap‖ * Msum ^ 2 * ‖Z‖) := by
            have h4W : (0 : ℝ) ≤ 4 * Wmax := mul_nonneg (by norm_num) hWmax_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH3_div h4W)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _))
        _ = 4 * Wmax / c₁ * (‖Lmap‖ * Msum ^ 2 * Isum ^ 2) * ‖Z‖ := by
            field_simp [hc₁_pos.ne', hIsum_pos.ne']
        _ ≤ 4 * Wmax / c₁ * (B₀ * (1 + E) ^ 2) * ‖Z‖ := by
            have h4Wc : (0 : ℝ) ≤ 4 * Wmax / c₁ :=
              div_nonneg (mul_nonneg (by norm_num) hWmax_pos.le) hc₁_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2I2 h4Wc) (norm_nonneg _)
        _ = A₁ * (1 + E) ^ 2 * ‖Z‖ := by rw [hA₁_eq]; ring
    · have h0 : harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q = 0 := harmBumpD1_of_notMem hTQ
      rw [h0, zero_apply, abs_zero, zero_div]
      exact mul_nonneg (mul_nonneg hA₁_nn (sq_nonneg _)) (norm_nonneg _)
  · by_cases hTQ : Q ∈ openCone (voronoiOutVecs F₀ hN1 T)
    · have hH := harmMean_pos (voronoiOutVecs_nonempty hN1 T) hTQ
      have hH4_le : (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 4 ≤ gQ := by
        have h1 : voronoiBump F₀ hN1 T Q ≤ gQ := by
          rw [hQ_g_eq]
          exact Finset.single_le_sum (f := fun T' ↦ voronoiBump F₀ hN1 T' Q)
            (fun T' _ ↦ harmBump_nonneg _ Q) (hT_in_F T hTQ)
        unfold voronoiBump at h1; rwa [harmBump_of_mem hTQ] at h1
      have hH2_div : (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 2 / gQ ≤
          ((c₁ * (Isum ^ 2)⁻¹) ^ 2)⁻¹ := by
        have h2 : ((harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 2 / gQ) ^ 2 ≤
            (((c₁ * (Isum ^ 2)⁻¹) ^ 2)⁻¹) ^ 2 := by
          rw [div_pow, ← pow_mul, inv_pow, ← pow_mul]
          calc (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 4 / gQ ^ 2
              ≤ gQ / gQ ^ 2 := div_le_div_of_nonneg_right hH4_le (sq_nonneg gQ)
            _ = gQ⁻¹ := by field_simp [hgQ_pos.ne']
            _ ≤ ((c₁ * (Isum ^ 2)⁻¹) ^ 4)⁻¹ := inv_anti₀ (pow_pos hcI_pos 4) hQ_g_ge
        exact le_of_pow_le_pow_left₀ two_ne_zero (inv_pos.mpr (sq_pos_of_pos hcI_pos)).le h2
      have hD2_n := harmBumpD2_norm_le (voronoiOutVecs_nonempty hN1 T) hTQ
      have h28H : 0 ≤ 28 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      have hval : |harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
            (Lmap (archHermAct q Z₂))| ≤
          28 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 2 * Wmax ^ 2 *
            (‖Lmap‖ * Msum ^ 2 * ‖Z₁‖) * (‖Lmap‖ * Msum ^ 2 * ‖Z₂‖) := by
        have hLM1 : 0 ≤ ‖Lmap‖ * Msum ^ 2 * ‖Z₁‖ :=
          mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _)
        calc |harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
                (Lmap (archHermAct q Z₂))|
            = ‖harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
                (Lmap (archHermAct q Z₂))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))‖ *
                ‖Lmap (archHermAct q Z₂)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q‖ * ‖Lmap (archHermAct q Z₁)‖ *
                ‖Lmap (archHermAct q Z₂)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (28 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 2 * Wmax ^ 2) *
                (‖Lmap‖ * Msum ^ 2 * ‖Z₁‖) * (‖Lmap‖ * Msum ^ 2 * ‖Z₂‖) :=
              mul_le_mul (mul_le_mul
                (hD2_n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hW_bound T (hT_in_S T hTQ)) 2) h28H))
                (hact_le Z₁) (norm_nonneg _) (mul_nonneg h28H (sq_nonneg Wmax)))
                (hact_le Z₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg h28H (sq_nonneg Wmax)) hLM1)
      have hM4I4 : (‖Lmap‖ * Msum ^ 2 * Isum ^ 2) ^ 2 ≤ B₀ ^ 2 * (1 + E) ^ 4 :=
        (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          hM2I2 2).trans_eq (by ring)
      calc |harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
              (Lmap (archHermAct q Z₂))| / gQ
          ≤ (28 * (harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 2 * Wmax ^ 2 *
              (‖Lmap‖ * Msum ^ 2 * ‖Z₁‖) * (‖Lmap‖ * Msum ^ 2 * ‖Z₂‖)) / gQ :=
            div_le_div_of_nonneg_right hval hgQ_pos.le
        _ = 28 * Wmax ^ 2 * ((harmMean (voronoiOutVecs F₀ hN1 T) Q) ^ 2 / gQ) *
              (‖Lmap‖ * Msum ^ 2) ^ 2 * ‖Z₁‖ * ‖Z₂‖ := by ring
        _ ≤ 28 * Wmax ^ 2 * ((c₁ * (Isum ^ 2)⁻¹) ^ 2)⁻¹ *
              (‖Lmap‖ * Msum ^ 2) ^ 2 * ‖Z₁‖ * ‖Z₂‖ := by
            have h28W : (0 : ℝ) ≤ 28 * Wmax ^ 2 := mul_nonneg (by norm_num) (sq_nonneg Wmax)
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2_div h28W)
              (sq_nonneg (‖Lmap‖ * Msum ^ 2))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
              (norm_nonneg _)
        _ = 28 * Wmax ^ 2 / c₁ ^ 2 * (‖Lmap‖ * Msum ^ 2 * Isum ^ 2) ^ 2 * ‖Z₁‖ * ‖Z₂‖ := by
            field_simp [hc₁_pos.ne', hIsum_pos.ne']
        _ ≤ 28 * Wmax ^ 2 / c₁ ^ 2 * (B₀ ^ 2 * (1 + E) ^ 4) * ‖Z₁‖ * ‖Z₂‖ := by
            have h28Wc : (0 : ℝ) ≤ 28 * Wmax ^ 2 / c₁ ^ 2 :=
              div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Wmax)) (sq_nonneg c₁)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM4I4 h28Wc) (norm_nonneg _)) (norm_nonneg _)
        _ = A₂ * (1 + E) ^ 4 * ‖Z₁‖ * ‖Z₂‖ := by rw [hA₂_eq]; ring
    · have h0 : harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q = 0 := harmBumpD2_of_notMem hTQ
      rw [h0, zero_apply, zero_apply, abs_zero, zero_div]
      exact mul_nonneg (mul_nonneg (mul_nonneg hA₂_nn
        (pow_nonneg (by linarith) 4)) (norm_nonneg _)) (norm_nonneg _)

/-- **`C¹` and `C²` Polynomial Frame Bounds on `C.fundDom`**: for `2 ≤ N`, the first and second
frame derivatives of `voronoiPoUCone F₀ hN S` at `q · I` (`q ∈ C.fundDom`) grow at most like
`(1 + archEnv q) ^ 2` and `(1 + archEnv q) ^ 4` uniformly over all `S : VoronoiFace F₀ N`
(`\label{thm:br-vpu-frame-bounds}`). -/
theorem voronoiPoUCone_frame_bounds {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 2 ≤ N) (C : CongCover F₀ N) :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ q ∈ C.fundDom, ∀ (S : VoronoiFace F₀ N) (X Y : ArchHermSpace F₀ N),
        |fderiv ℝ (voronoiPoUCone F₀ (by omega : 1 ≤ N) S)
            (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q X)| ≤
          C₁ * (1 + archEnv q) ^ 2 * ‖X‖ ∧
        |fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ (by omega : 1 ≤ N) S))
            (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q X) (archHermAct q Y)| ≤
          C₂ * (1 + archEnv q) ^ 4 * ‖X‖ * ‖Y‖ := by
  classical
  have hN1 : 1 ≤ N := by omega
  let 𝒮 : Finset (VoronoiFace F₀ N) := (finite_voronoiFaces_fundDom hN C).toFinset
  have h𝒮_down : ∀ S ∈ 𝒮, ∀ T : VoronoiFace F₀ N, T ≤ S → T ∈ 𝒮 := fun S hS T hTS ↦ by
    rw [Set.Finite.mem_toFinset] at hS ⊢
    obtain ⟨q, hq, hqS⟩ := hS
    exact ⟨q, hq, fun v hv ↦ hqS v (hTS hv)⟩
  obtain ⟨cStar, hcStar_pos, hgap⟩ := gap_cluster_lower_bound hN1 𝒮 h𝒮_down
  obtain ⟨Krat, hKrat_pos, hKrat⟩ := fundDom_ratio_le hN1 C
  let Lmap := (archHermToRyshkov F₀ N).toContinuousLinearMap
  let Wmax : ℝ := 1 + ∑ T ∈ 𝒮, ∑ w ∈ voronoiOutVecs F₀ hN1 T, ‖w‖
  have hWmax_pos : 0 < Wmax := by
    have : 0 ≤ ∑ T ∈ 𝒮, ∑ w ∈ voronoiOutVecs F₀ hN1 T, ‖w‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let Nmax : ℝ := 1 + ∑ T ∈ 𝒮, ((voronoiOutVecs F₀ hN1 T).card : ℝ)
  have hNmax_pos : 0 < Nmax := by
    have : 0 ≤ ∑ T ∈ 𝒮, ((voronoiOutVecs F₀ hN1 T).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  let nPl : ℝ := (Fintype.card (RealPlace F₀) : ℝ) + (Fintype.card (ComplexPlace F₀) : ℝ)
  let c₁ : ℝ := cStar / Nmax
  have hc₁_pos : 0 < c₁ := div_pos hcStar_pos hNmax_pos
  let B₀ : ℝ := ‖Lmap‖ * (nPl ^ 2 * Krat) ^ 2
  have hB₀_nn : 0 ≤ B₀ := by positivity
  let A₁ : ℝ := 4 * Wmax * B₀ / c₁
  have hA₁_nn : 0 ≤ A₁ := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hWmax_pos.le) hB₀_nn)
    hc₁_pos.le
  let A₂ : ℝ := 28 * Wmax ^ 2 * B₀ ^ 2 / c₁ ^ 2
  have hA₂_nn : 0 ≤ A₂ := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)
  let C₁ : ℝ := (1 + (𝒮.card : ℝ)) * A₁ + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ (1 + (𝒮.card : ℝ)) * A₁ := mul_nonneg (by positivity) hA₁_nn
    dsimp only [C₁]; linarith
  let C₂ : ℝ := (1 + (𝒮.card : ℝ)) * A₂ + (2 * (𝒮.card : ℝ) + 2 * (𝒮.card : ℝ) ^ 2) * A₁ ^ 2 + 1
  have hC₂_pos : 0 < C₂ := by
    have h1 : 0 ≤ (1 + (𝒮.card : ℝ)) * A₂ := mul_nonneg (by positivity) hA₂_nn
    have h2 : 0 ≤ (2 * (𝒮.card : ℝ) + 2 * (𝒮.card : ℝ) ^ 2) * A₁ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    dsimp only [C₂]; linarith
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun q hq S X Y ↦ ?_⟩
  let P : ArchHermSpace F₀ N := (archConeAct q (archConeBasepoint F₀ N)).1
  let Q : ↥(hermSubspace F₀ N) := archHermToRyshkov F₀ N P
  have hQ_cone : Q ∈ archCone F₀ N := (archProdToRyshkov q).2
  let Msum : ℝ := (∑ w : RealPlace F₀, matNorm (q.1 w)) +
    (∑ w : ComplexPlace F₀, matNorm (q.2 w))
  let Isum : ℝ := (∑ w : RealPlace F₀, matNorm (q.1 w)⁻¹) +
    (∑ w : ComplexPlace F₀, matNorm (q.2 w)⁻¹)
  have hMsum_pos : 0 < Msum := msum_pos hN1 q
  have hIsum_pos : 0 < Isum := isum_pos hN1 q
  have hMI_le : Msum * Isum ≤ nPl ^ 2 * Krat * (1 + archEnv q) := by
    have hK := hKrat q hq
    have hRR := sum_mul_sum_le_card _ _ (Krat * (1 + archEnv q)) hK.1
    have hRC := sum_mul_sum_le_card _ _ (Krat * (1 + archEnv q)) hK.2.1
    have hCR := sum_mul_sum_le_card _ _ (Krat * (1 + archEnv q)) hK.2.2.1
    have hCC := sum_mul_sum_le_card _ _ (Krat * (1 + archEnv q)) hK.2.2.2
    dsimp only [Msum, Isum, nPl]; linarith
  have hQ_eig : ∀ (σ : F₀ →+* ℂ) (u : Fin N → ℂ), (∑ i : Fin N, ‖u i‖ ^ 2 = 1) →
      (Isum ^ 2)⁻¹ ≤ (star u ⬝ᵥ (fromHerm Q σ *ᵥ u)).re :=
    fundDom_ryshkov_lower_eig hN1 q
  have hSQ : (⟨faceFinset F₀ hN1 hQ_cone, Q, hQ_cone, Set.Finite.coe_toFinset _⟩ :
      VoronoiFace F₀ N) ∈ 𝒮 := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨q, hq, fun v hv ↦ (mem_faceFinset F₀ hN1 hQ_cone v).mp hv⟩
  have hI2_pos : 0 < (Isum ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hIsum_pos)
  have hcI_pos : 0 < c₁ * (Isum ^ 2)⁻¹ := mul_pos hc₁_pos hI2_pos
  have hcsI_pos : 0 < cStar * (Isum ^ 2)⁻¹ := mul_pos hcStar_pos hI2_pos
  obtain ⟨Tstar, hTstar_mem, hQ_Tstar, hTstar_ge⟩ :=
    hgap Q hQ_cone hSQ (Isum ^ 2)⁻¹ hI2_pos hQ_eig
  have hH_Tstar : c₁ * (Isum ^ 2)⁻¹ ≤ harmMean (voronoiOutVecs F₀ hN1 Tstar) Q := by
    have hsum_le : harmRecip (voronoiOutVecs F₀ hN1 Tstar) Q ≤
        ((voronoiOutVecs F₀ hN1 Tstar).card : ℝ) * (cStar * (Isum ^ 2)⁻¹)⁻¹ := by
      rw [harmRecip_eq_sum]
      calc ∑ w ∈ voronoiOutVecs F₀ hN1 Tstar, (inner ℝ Q w)⁻¹
          ≤ ∑ _w ∈ voronoiOutVecs F₀ hN1 Tstar, (cStar * (Isum ^ 2)⁻¹)⁻¹ :=
            Finset.sum_le_sum fun w hw ↦ inv_anti₀ hcsI_pos (hTstar_ge w hw)
        _ = ((voronoiOutVecs F₀ hN1 Tstar).card : ℝ) * (cStar * (Isum ^ 2)⁻¹)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((voronoiOutVecs F₀ hN1 Tstar).card : ℝ) ≤ Nmax := by
      have h1 : ((voronoiOutVecs F₀ hN1 Tstar).card : ℝ) ≤
          ∑ T ∈ 𝒮, ((voronoiOutVecs F₀ hN1 T).card : ℝ) :=
        Finset.single_le_sum (f := fun T ↦ ((voronoiOutVecs F₀ hN1 T).card : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) hTstar_mem
      dsimp only [Nmax]; linarith
    have hrec_le : harmRecip (voronoiOutVecs F₀ hN1 Tstar) Q ≤ (c₁ * (Isum ^ 2)⁻¹)⁻¹ := by
      refine hsum_le.trans ?_
      have heq : Nmax * (cStar * (Isum ^ 2)⁻¹)⁻¹ = (c₁ * (Isum ^ 2)⁻¹)⁻¹ := by
        dsimp only [c₁]; field_simp [hcStar_pos.ne', hNmax_pos.ne', hIsum_pos.ne']
      rw [← heq]
      exact mul_le_mul_of_nonneg_right hcard_le (inv_pos.mpr hcsI_pos).le
    have hinv := inv_anti₀ (harmRecip_pos (voronoiOutVecs_nonempty hN1 Tstar) hQ_Tstar.2) hrec_le
    rwa [inv_inv] at hinv
  obtain ⟨U, F, hU_open, hQU, hU_sub, hF⟩ := voronoiConvCover_locallyFinite hN1 Q hQ_cone
  have hTstar_F : Tstar ∈ F := hF Tstar ⟨Q, hQU, hQ_Tstar⟩
  have hQ_g_ge : (c₁ * (Isum ^ 2)⁻¹) ^ 4 ≤ ∑ T ∈ F, voronoiBump F₀ hN1 T Q := by
    have h1 : (c₁ * (Isum ^ 2)⁻¹) ^ 4 ≤ voronoiBump F₀ hN1 Tstar Q := by
      have hopenT : Q ∈ openCone (voronoiOutVecs F₀ hN1 Tstar) := hQ_Tstar.2
      unfold voronoiBump; rw [harmBump_of_mem hopenT]
      exact pow_le_pow_left₀ hcI_pos.le hH_Tstar 4
    exact h1.trans (Finset.single_le_sum (f := fun T ↦ voronoiBump F₀ hN1 T Q)
      (fun T _ ↦ harmBump_nonneg _ Q) hTstar_F)
  let gQ : ℝ := ∑ T ∈ F, voronoiBump F₀ hN1 T Q
  have hgQ_pos : 0 < gQ := lt_of_lt_of_le (pow_pos hcI_pos 4) hQ_g_ge
  have hact_le : ∀ Z : ArchHermSpace F₀ N, ‖Lmap (archHermAct q Z)‖ ≤ ‖Lmap‖ * Msum ^ 2 * ‖Z‖ :=
    fun Z ↦ (Lmap.le_opNorm _).trans (by
      calc ‖Lmap‖ * ‖archHermAct q Z‖ ≤ ‖Lmap‖ * (Msum ^ 2 * ‖Z‖) :=
            mul_le_mul_of_nonneg_left (archHermAct_norm_le_msum_sq q Z) (norm_nonneg _)
        _ = ‖Lmap‖ * Msum ^ 2 * ‖Z‖ := by ring)
  have hM2I2 : ‖Lmap‖ * Msum ^ 2 * Isum ^ 2 ≤ B₀ * (1 + archEnv q) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hMsum_pos.le hIsum_pos.le) hMI_le 2
    rw [mul_pow, mul_pow] at hsq
    calc ‖Lmap‖ * Msum ^ 2 * Isum ^ 2 = ‖Lmap‖ * (Msum ^ 2 * Isum ^ 2) := by ring
      _ ≤ ‖Lmap‖ * ((nPl ^ 2 * Krat) ^ 2 * (1 + archEnv q) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = B₀ * (1 + archEnv q) ^ 2 := by dsimp only [B₀]; ring
  have hT_in_S : ∀ T : VoronoiFace F₀ N, Q ∈ openCone (voronoiOutVecs F₀ hN1 T) → T ∈ 𝒮 :=
    fun T hT ↦ (Set.Finite.mem_toFinset _).mpr
      ⟨q, hq, voronoiConvCover_subset_star hN1 T ⟨hQ_cone, hT⟩⟩
  have hW_bound : ∀ T ∈ 𝒮, ∑ w ∈ voronoiOutVecs F₀ hN1 T, ‖w‖ ≤ Wmax := fun T hTS ↦ by
    have h1 : ∑ w ∈ voronoiOutVecs F₀ hN1 T, ‖w‖ ≤
        ∑ T' ∈ 𝒮, ∑ w ∈ voronoiOutVecs F₀ hN1 T', ‖w‖ :=
      Finset.single_le_sum (f := fun T' ↦ ∑ w ∈ voronoiOutVecs F₀ hN1 T', ‖w‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hTS
    dsimp only [Wmax]; linarith
  obtain ⟨hD1_T, hD2_T⟩ := harmBump_d1_d2_div_le hN1 hWmax_pos hc₁_pos hIsum_pos hA₁_nn hA₂_nn
    (archEnv_nonneg q) hgQ_pos hW_bound hT_in_S (fun T hTQ ↦ hF T ⟨Q, hQU, hQ_cone, hTQ⟩)
    rfl hQ_g_ge rfl rfl hM2I2 hact_le
  have hD1_sum : ∀ Z : ArchHermSpace F₀ N,
      |(∑ T ∈ F, harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q) (Lmap (archHermAct q Z))| / gQ ≤
        (𝒮.card : ℝ) * A₁ * (1 + archEnv q) ^ 2 * ‖Z‖ := fun Z ↦ by
    rw [sum_apply]
    have hsplit : ∑ T ∈ F, harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z)) =
        ∑ T ∈ F ∩ 𝒮, harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z)) := by
      symm; refine Finset.sum_subset Finset.inter_subset_left fun T hTF hnot ↦ ?_
      have hnotS : T ∉ 𝒮 := fun hTS ↦ hnot (Finset.mem_inter.mpr ⟨hTF, hTS⟩)
      have hnotO : Q ∉ openCone (voronoiOutVecs F₀ hN1 T) := fun ho ↦ hnotS (hT_in_S T ho)
      rw [harmBumpD1_of_notMem hnotO, zero_apply]
    rw [hsplit]
    calc |∑ T ∈ F ∩ 𝒮, harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))| / gQ
        ≤ (∑ T ∈ F ∩ 𝒮, |harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))|) / gQ :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hgQ_pos.le
      _ = ∑ T ∈ F ∩ 𝒮, |harmBumpD1 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z))| / gQ :=
          Finset.sum_div ..
      _ ≤ ∑ _T ∈ F ∩ 𝒮, A₁ * (1 + archEnv q) ^ 2 * ‖Z‖ := Finset.sum_le_sum fun T _ ↦ hD1_T T Z
      _ = ((F ∩ 𝒮).card : ℝ) * (A₁ * (1 + archEnv q) ^ 2 * ‖Z‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (𝒮.card : ℝ) * (A₁ * (1 + archEnv q) ^ 2 * ‖Z‖) := by
          have hc : ((F ∩ 𝒮).card : ℝ) ≤ (𝒮.card : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
          exact mul_le_mul_of_nonneg_right hc
            (mul_nonneg (mul_nonneg hA₁_nn (sq_nonneg _)) (norm_nonneg _))
      _ = (𝒮.card : ℝ) * A₁ * (1 + archEnv q) ^ 2 * ‖Z‖ := by ring
  have hD2_sum : ∀ Z₁ Z₂ : ArchHermSpace F₀ N,
      |(∑ T ∈ F, harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q) (Lmap (archHermAct q Z₁))
          (Lmap (archHermAct q Z₂))| / gQ ≤
        (𝒮.card : ℝ) * A₂ * (1 + archEnv q) ^ 4 * ‖Z₁‖ * ‖Z₂‖ := fun Z₁ Z₂ ↦ by
    rw [sum_apply, sum_apply]
    have hsplit : ∑ T ∈ F, harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
          (Lmap (archHermAct q Z₂)) =
        ∑ T ∈ F ∩ 𝒮, harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
          (Lmap (archHermAct q Z₂)) := by
      symm; refine Finset.sum_subset Finset.inter_subset_left fun T hTF hnot ↦ ?_
      have hnotS : T ∉ 𝒮 := fun hTS ↦ hnot (Finset.mem_inter.mpr ⟨hTF, hTS⟩)
      have hnotO : Q ∉ openCone (voronoiOutVecs F₀ hN1 T) := fun ho ↦ hnotS (hT_in_S T ho)
      rw [harmBumpD2_of_notMem hnotO, zero_apply, zero_apply]
    rw [hsplit]
    calc |∑ T ∈ F ∩ 𝒮, harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
            (Lmap (archHermAct q Z₂))| / gQ
        ≤ (∑ T ∈ F ∩ 𝒮, |harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
            (Lmap (archHermAct q Z₂))|) / gQ :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hgQ_pos.le
      _ = ∑ T ∈ F ∩ 𝒮, |harmBumpD2 (voronoiOutVecs F₀ hN1 T) Q (Lmap (archHermAct q Z₁))
            (Lmap (archHermAct q Z₂))| / gQ := Finset.sum_div ..
      _ ≤ ∑ _T ∈ F ∩ 𝒮, A₂ * (1 + archEnv q) ^ 4 * ‖Z₁‖ * ‖Z₂‖ :=
          Finset.sum_le_sum fun T _ ↦ hD2_T T Z₁ Z₂
      _ = ((F ∩ 𝒮).card : ℝ) * (A₂ * (1 + archEnv q) ^ 4 * ‖Z₁‖ * ‖Z₂‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (𝒮.card : ℝ) * (A₂ * (1 + archEnv q) ^ 4 * ‖Z₁‖ * ‖Z₂‖) := by
          have hc : ((F ∩ 𝒮).card : ℝ) ≤ (𝒮.card : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
          exact mul_le_mul_of_nonneg_right hc
            (mul_nonneg (mul_nonneg (mul_nonneg hA₂_nn
              (pow_nonneg (by linarith [archEnv_nonneg q]) 4)) (norm_nonneg _)) (norm_nonneg _))
      _ = (𝒮.card : ℝ) * A₂ * (1 + archEnv q) ^ 4 * ‖Z₁‖ * ‖Z₂‖ := by ring
  obtain ⟨hD1_eq, hD2_eq⟩ := voronoiPoU_derivs_at hN1 S hU_open hQU hU_sub hF
  obtain ⟨hcomp1, hcomp2⟩ :=
    voronoiPoUCone_fderiv_comp hN1 S hQ_cone (archHermAct q X) (archHermAct q Y)
  change fderiv ℝ (voronoiPoUCone F₀ hN1 S) P =
    (fderiv ℝ (voronoiPoU F₀ hN1 S) Q).comp Lmap at hcomp1
  change fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ hN1 S)) P (archHermAct q X) (archHermAct q Y) =
    fderiv ℝ (fderiv ℝ (voronoiPoU F₀ hN1 S)) Q (Lmap (archHermAct q X))
      (Lmap (archHermAct q Y)) at hcomp2
  have hf_div_le1 : voronoiBump F₀ hN1 S Q / gQ ≤ 1 := by
    have h1 := voronoiPoU_le_one hN1 S Q
    unfold voronoiPoU at h1
    rwa [ite_eq_left hQ_cone,
      voronoiSum_eq_finset_sum hN1 hQ_cone fun T hT ↦ hF T ⟨Q, hQU, hT⟩] at h1
  have hf_div_nn : 0 ≤ voronoiBump F₀ hN1 S Q / gQ := div_nonneg (harmBump_nonneg _ Q) hgQ_pos.le
  refine ⟨?_, ?_⟩
  · rw [hcomp1, ContinuousLinearMap.comp_apply, hD1_eq, sub_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact first_deriv_quot_bound hgQ_pos hf_div_nn hf_div_le1 (archEnv_nonneg q) (norm_nonneg X)
      rfl (hD1_T S X) (hD1_sum X)
  · rw [hcomp2, hD2_eq]
    rw [eval_d2_formula]
    exact second_deriv_quot_bound hgQ_pos (harmBump_nonneg _ Q) hf_div_le1 hA₁_nn
      (Nat.cast_nonneg _) (archEnv_nonneg q) (norm_nonneg X) (norm_nonneg Y) rfl
      (hD1_T S X) (hD1_T S Y) (hD2_T S X Y) (hD1_sum X) (hD1_sum Y) (hD2_sum X Y)

/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `voronoiPoUCone_contDiffOn` and
`voronoiPoUCone_frame_bounds` (`\label{prop:br-vpu-ground}`). -/
theorem ground_voronoi_partition_unity :
    let hN : (1 : ℕ) ≤ 12 := by omega
    let q₀ : ↥(hermSubspace ℚ 12) := stdHerm ℚ 12
    let hq₀ : q₀ ∈ archCone ℚ 12 := std_mem_cone ℚ 12
    let S₀ : VoronoiFace ℚ 12 := ⟨faceFinset ℚ hN hq₀, q₀, hq₀, Set.Finite.coe_toFinset _⟩
    ContDiffOn ℝ 2 (voronoiPoUCone ℚ hN S₀) (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ q ∈ (congCover ℚ (by omega)).fundDom, ∀ (S : VoronoiFace ℚ 12) (X Y : ArchHermSpace ℚ 12),
          |fderiv ℝ (voronoiPoUCone ℚ hN S)
              (archConeAct q (archConeBasepoint ℚ 12)).1 (archHermAct q X)| ≤
            C₁ * (1 + archEnv q) ^ 2 * ‖X‖ ∧
          |fderiv ℝ (fderiv ℝ (voronoiPoUCone ℚ hN S))
              (archConeAct q (archConeBasepoint ℚ 12)).1 (archHermAct q X) (archHermAct q Y)| ≤
            C₂ * (1 + archEnv q) ^ 4 * ‖X‖ * ‖Y‖ := by
  intro hN q₀ hq₀ S₀
  exact ⟨voronoiPoUCone_contDiffOn hN S₀,
    voronoiPoUCone_frame_bounds (by omega) (congCover ℚ (by omega))⟩

end PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity

end
