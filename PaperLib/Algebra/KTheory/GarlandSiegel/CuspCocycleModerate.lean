/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
public import PaperLib.Algebra.KTheory.GarlandSiegel.CuspParabolicLinear
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Cusp-Modified Return Cocycles, Linear Envelope Bounds, and `L^2` Integrability (`12 ≤ N`)

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CongruenceSiegelDomain` and `CuspParabolicLinear`, the Borel Eckmann–Shapiro return cocycle on a
congruence Siegel fundamental domain, its two-step parabolic pigeonhole linear envelope bound, and
its locally bounded `L^2` integrability at rank `12 ≤ N`:

1. **Return Lattice Elements, Right Action on `fundDom`, and Cusp-Modified Return Cocycle
   (`retElem`, `actDom`, `retLift`, `retCochain`, `modRetCocycle`)**:
   proves the `1`-cocycle and right-action laws on `C.fundDom`, joint Borel measurability,
   cohomologous decomposition relative to `α`, and the inhomogeneous `2`-cocycle identity.
2. **Parabolic Congruence Pigeonhole, Linear `archEnv` Bounds, and `L^2` Class
   (`modRetCocycle_linear`, `memLp_modRet`, `shapiroCocycle`, `bound_shapiroCocycle`, `12 ≤ N`)**:
   combines `exists_parabolic_return`, finite integer quotients of `𝓞 F₀`, `gapBlocks_coarse`, and
   `cusp_step_linear` to bound `|modRetCocycle (g₁, g₂) q| ≤ B_Ω * (1 + archEnv q)` uniformly on
   compact sets `Ω` and deduce uniform `L^2` bounds via `moment_cong_fund` at `12 ≤ N`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit
open PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift
open PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelRatioEnvelope
open PaperLib.Algebra.KTheory.GarlandSiegel.ParabolicReturnFinite
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootSplit
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspParabolicLinear
open scoped BigOperators commutatorElement ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate

/-! ### 1. Return Cocycle, Right Fundamental-Domain Action, and Borel Measurability -/

private theorem countable_cong_elem (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    Countable (congElem F₀ N) := by
  have _ : Countable F₀ :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ F₀).equivFun.injective
  have _ : Countable (𝓞 F₀) :=
    Function.Injective.countable (IsFractionRing.injective (𝓞 F₀) F₀)
  have _ : Countable (Matrix (Fin N) (Fin N) (𝓞 F₀)) :=
    Function.Injective.countable
      (f := fun (A : Matrix (Fin N) (Fin N) (𝓞 F₀)) (i j : Fin N) ↦ A i j)
      fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j
  have _ : Countable (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) := Subtype.countable
  have _ : Countable (elemSubgroup N (𝓞 F₀)) := Subtype.countable
  exact Subtype.countable

/-- Unique congruence return element `γ ∈ congElem F₀ N` translating `x * g` into `C.fundDom`
(`\label{def:gs-ccm-ret}`). -/
@[expose]
def retElem {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (x g : ArchProd F₀ N) : congElem F₀ N :=
  (C.orbitUnique (x * g)).choose

/-- Induced right action `congEmbed (retElem C x g) * (x * g)` into `C.fundDom`
(`\label{def:gs-ccm-ret}`). -/
@[expose]
def actDom {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (x g : ArchProd F₀ N) : ArchProd F₀ N :=
  congEmbed F₀ N (retElem C x g) * (x * g)

/-- Membership `actDom C x g ∈ C.fundDom` (`\label{def:gs-ccm-ret}`). -/
theorem actDom_mem {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (x g : ArchProd F₀ N) :
    actDom C x g ∈ C.fundDom :=
  (C.orbitUnique (x * g)).choose_spec.1

/-- Characterization `retElem C x g = γ ↔ congEmbed γ * (x * g) ∈ C.fundDom`
(`\label{prop:gs-ccm-laws}`). -/
theorem retElem_eq_iff {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (x g : ArchProd F₀ N) (γ : congElem F₀ N) :
    retElem C x g = γ ↔ congEmbed F₀ N γ * (x * g) ∈ C.fundDom :=
  ⟨fun h ↦ h ▸ actDom_mem C x g, fun h ↦ ((C.orbitUnique (x * g)).choose_spec.2 γ h).symm⟩

/-- Identity return `retElem C q 1 = 1` for `q ∈ C.fundDom` (`\label{prop:gs-ccm-laws}`). -/
@[scoped simp]
theorem retElem_one {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) {q : ArchProd F₀ N} (hq : q ∈ C.fundDom) :
    retElem C q 1 = 1 :=
  (retElem_eq_iff C q 1 1).mpr (by simpa using hq)

/-- Identity right action `actDom C q 1 = q` for `q ∈ C.fundDom`
(`\label{prop:gs-ccm-laws}`). -/
@[scoped simp]
theorem actDom_one {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) {q : ArchProd F₀ N} (hq : q ∈ C.fundDom) :
    actDom C q 1 = q := by
  dsimp only [actDom]
  rw [retElem_one C hq, map_one, one_mul, mul_one]

/-- Left congruence equivariance `retElem C (congEmbed δ * x) g = retElem C x g * δ⁻¹`
(`\label{prop:gs-ccm-laws}`). -/
theorem retElem_cong {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (δ : congElem F₀ N) (x g : ArchProd F₀ N) :
    retElem C (congEmbed F₀ N δ * x) g = retElem C x g * δ⁻¹ := by
  rw [retElem_eq_iff, map_mul, map_inv]
  have heq : congEmbed F₀ N (retElem C x g) * (congEmbed F₀ N δ)⁻¹ *
      (congEmbed F₀ N δ * x * g) = actDom C x g := by
    dsimp only [actDom]
    group
  rw [heq]
  exact actDom_mem C x g

/-- Left congruence invariance `actDom C (congEmbed δ * x) g = actDom C x g`
(`\label{prop:gs-ccm-laws}`). -/
theorem actDom_cong {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (δ : congElem F₀ N) (x g : ArchProd F₀ N) :
    actDom C (congEmbed F₀ N δ * x) g = actDom C x g := by
  dsimp only [actDom]
  rw [retElem_cong, map_mul, map_inv]
  group

/-- Return `1`-cocycle law `retElem C x (g * h) = retElem C (actDom C x g) h * retElem C x g`
(`\label{prop:gs-ccm-laws}`). -/
theorem retElem_mul {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (x g h : ArchProd F₀ N) :
    retElem C x (g * h) = retElem C (actDom C x g) h * retElem C x g := by
  rw [retElem_eq_iff, map_mul]
  let y := actDom C x g
  have hy : y = congEmbed F₀ N (retElem C x g) * (x * g) := rfl
  have hact : actDom C y h = congEmbed F₀ N (retElem C y h) * (y * h) := rfl
  have heq : congEmbed F₀ N (retElem C y h) * congEmbed F₀ N (retElem C x g) *
      (x * (g * h)) = actDom C y h := by
    rw [hact, hy]
    group
  rw [heq]
  exact actDom_mem C y h

/-- Right group action law `actDom C x (g * h) = actDom C (actDom C x g) h`
(`\label{prop:gs-ccm-laws}`). -/
theorem actDom_mul {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (x g h : ArchProd F₀ N) :
    actDom C x (g * h) = actDom C (actDom C x g) h := by
  let y := actDom C x g
  have hy : y = congEmbed F₀ N (retElem C x g) * (x * g) := rfl
  have h1 : actDom C x (g * h) = congEmbed F₀ N (retElem C x (g * h)) * (x * (g * h)) := rfl
  have h2 : actDom C y h = congEmbed F₀ N (retElem C y h) * (y * h) := rfl
  rw [h1, retElem_mul C x g h, map_mul]
  change congEmbed F₀ N (retElem C y h) * congEmbed F₀ N (retElem C x g) * (x * (g * h)) =
    actDom C y h
  rw [h2, hy]
  group

/-- Explicit return evaluation `retElem C q (q⁻¹ * congEmbed γ⁻¹ * q') = γ` and
`actDom C q (q⁻¹ * congEmbed γ⁻¹ * q') = q'` for `q' ∈ C.fundDom`
(`\label{prop:gs-ccm-laws}`). -/
theorem retElem_shift {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) (q : ArchProd F₀ N) {q' : ArchProd F₀ N} (hq' : q' ∈ C.fundDom)
    (γ : congElem F₀ N) :
    retElem C q (q⁻¹ * congEmbed F₀ N γ⁻¹ * q') = γ ∧
      actDom C q (q⁻¹ * congEmbed F₀ N γ⁻¹ * q') = q' := by
  have hmem : congEmbed F₀ N γ * (q * (q⁻¹ * congEmbed F₀ N γ⁻¹ * q')) ∈ C.fundDom := by
    have heq : congEmbed F₀ N γ * (q * (q⁻¹ * congEmbed F₀ N γ⁻¹ * q')) = q' := by
      rw [map_inv]
      group
    rwa [heq]
  have hr : retElem C q (q⁻¹ * congEmbed F₀ N γ⁻¹ * q') = γ :=
    (retElem_eq_iff C q _ γ).mpr hmem
  refine ⟨hr, ?_⟩
  dsimp only [actDom]
  rw [hr, map_inv]
  group

/-- Joint Borel measurability of every return-element fiber `{ p | retElem C p.1 p.2 = γ }`
(`\label{prop:gs-ccm-meas}`). -/
theorem measurable_slice_ret {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (C : CongCover F₀ N) (γ : congElem F₀ N) :
    MeasurableSet { p : ArchProd F₀ N × ArchProd F₀ N | retElem C p.1 p.2 = γ } := by
  have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
  have hset : { p : ArchProd F₀ N × ArchProd F₀ N | retElem C p.1 p.2 = γ } =
      (fun p : ArchProd F₀ N × ArchProd F₀ N ↦ congEmbed F₀ N γ * (p.1 * p.2)) ⁻¹' C.fundDom := by
    ext p
    exact retElem_eq_iff C p.1 p.2 γ
  rw [hset]
  exact hfund.preimage
    (show Continuous fun p : ArchProd F₀ N × ArchProd F₀ N ↦ congEmbed F₀ N γ * (p.1 * p.2) by
      fun_prop).measurable

/-- Joint Borel measurability of `actDom C` on `ArchProd F₀ N × ArchProd F₀ N`
(`\label{prop:gs-ccm-meas}`). -/
theorem measurable_actDom {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (C : CongCover F₀ N) :
    Measurable fun p : ArchProd F₀ N × ArchProd F₀ N ↦ actDom C p.1 p.2 := by
  have _ : Countable (congElem F₀ N) := countable_cong_elem F₀ N
  intro S hS
  have hset : (fun p : ArchProd F₀ N × ArchProd F₀ N ↦ actDom C p.1 p.2) ⁻¹' S =
      ⋃ γ : congElem F₀ N,
        { p : ArchProd F₀ N × ArchProd F₀ N | retElem C p.1 p.2 = γ } ∩
          (fun p : ArchProd F₀ N × ArchProd F₀ N ↦ congEmbed F₀ N γ * (p.1 * p.2)) ⁻¹' S := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred]
    refine ⟨fun hp ↦ ⟨retElem C p.1 p.2, rfl, hp⟩, ?_⟩
    rintro ⟨γ, hγ, hp⟩
    dsimp only [actDom]
    rwa [hγ]
  rw [hset]
  exact MeasurableSet.iUnion fun γ ↦
    (measurable_slice_ret C γ).inter
      (hS.preimage
        (show Continuous fun p : ArchProd F₀ N × ArchProd F₀ N ↦ congEmbed F₀ N γ * (p.1 * p.2) by
          fun_prop).measurable)

/-- Cusp-adapted central-cover lift of `retElem C q g` using `cuspSec` on `C.fundDom`
(`\label{def:gs-ccm-cocycle}`). -/
@[expose]
def retLift {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    (q g : ArchProd F₀ N) : CentralCover (congElem F₀ N) α := by
  classical
  exact if q ∈ C.fundDom then
    cuspSec (hasBassStab_ringOfIntegers F₀) hN (C.ratMat (C.cuspIdx q)) (C.natPos (C.cuspIdx q))
      (C.natClear (C.cuspIdx q)) (α := α) (retElem C q g)
  else
    ⟨retElem C q g, 0⟩

/-- Base projection `(retLift ... q g).base = retElem C q g` (`\label{def:gs-ccm-cocycle}`). -/
@[scoped simp]
theorem retLift_base {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    (q g : ArchProd F₀ N) :
    (retLift hN C (α := α) q g).base = retElem C q g := by
  classical
  dsimp only [retLift]
  split_ifs
  · exact cuspSec_base (hasBassStab_ringOfIntegers F₀) hN _ _ _ _
  · rfl

/-- Real fiber cochain `(retLift ... q g).fiber` (`\label{def:gs-ccm-cocycle}`). -/
@[expose]
def retCochain {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (g q : ArchProd F₀ N) : ℝ :=
  (retLift hN C (α := α) q g).fiber

/-- Unfolding rule for `retCochain` (`\label{def:gs-ccm-cocycle}`). -/
@[scoped simp]
theorem retCochain_apply {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (g q : ArchProd F₀ N) :
    retCochain hN C α g q = (retLift hN C (α := α) q g).fiber :=
  rfl

/-- Joint Borel measurability of `retCochain` on `ArchProd F₀ N × ArchProd F₀ N`
(`\label{prop:gs-ccm-meas}`). -/
theorem measurable_retCochain {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)] :
    Measurable fun p : ArchProd F₀ N × ArchProd F₀ N ↦ retCochain hN C α p.1 p.2 := by
  classical
  have _ : Countable (congElem F₀ N) := countable_cong_elem F₀ N
  have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
  have hslice : ∀ a : Fin C.numCusps, MeasurableSet { q ∈ C.fundDom | C.cuspIdx q = a } :=
    fun a ↦ b.measurable_eq ▸ C.measSlice a
  have hswap_meas : Measurable fun p : ArchProd F₀ N × ArchProd F₀ N ↦
      (retLift hN C (α := α) p.1 p.2).fiber := by
    intro B _
    let valA (a : Fin C.numCusps) (γ : congElem F₀ N) : ℝ :=
      (cuspSec (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.natPos a) (C.natClear a) (α := α)
        γ).fiber
    have hset : (fun p : ArchProd F₀ N × ArchProd F₀ N ↦
        (retLift hN C (α := α) p.1 p.2).fiber) ⁻¹' B =
        (⋃ (a : Fin C.numCusps) (γ : congElem F₀ N),
          ({ q ∈ C.fundDom | C.cuspIdx q = a } ×ˢ Set.univ) ∩
            { p : ArchProd F₀ N × ArchProd F₀ N | retElem C p.1 p.2 = γ } ∩
            (if valA a γ ∈ B then Set.univ else ∅)) ∪
        ((C.fundDomᶜ ×ˢ Set.univ) ∩ (if (0 : ℝ) ∈ B then Set.univ else ∅)) := by
      ext ⟨q, g⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred, Set.mem_compl_iff]
      by_cases hq : q ∈ C.fundDom
      · have hr : (retLift hN C (α := α) q g).fiber =
            valA (C.cuspIdx q) (retElem C q g) := by
          dsimp only [retLift, valA]
          rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hq)]
        rw [hr]
        refine ⟨fun hB ↦ Or.inl ⟨C.cuspIdx q, retElem C q g, ⟨⟨hq, rfl⟩, rfl⟩, ?_⟩, ?_⟩
        · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hB)]
          trivial
        · rintro (⟨a, γ, ⟨⟨_, ha⟩, hγ⟩, hif⟩ | ⟨hq_not, _⟩)
          · subst ha hγ
            by_contra hnot
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hif
            exact hif
          · exact False.elim (hq_not hq)
      · have hr : (retLift hN C (α := α) q g).fiber = 0 := by
          dsimp only [retLift]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hq h)]
        rw [hr]
        refine ⟨fun hB ↦ Or.inr ⟨hq, ?_⟩, ?_⟩
        · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hB)]
          trivial
        · rintro (⟨a, _, ⟨⟨hq_in, _⟩, _⟩, _⟩ | ⟨_, hif⟩)
          · exact False.elim (hq hq_in)
          · by_contra hnot
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hif
            exact hif
    rw [hset]
    refine MeasurableSet.union (MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun γ ↦ ?_) ?_
    · refine (((hslice a).prod MeasurableSet.univ).inter (measurable_slice_ret C γ)).inter ?_
      split_ifs
      · exact MeasurableSet.univ
      · exact MeasurableSet.empty
    · refine (hfund.compl.prod MeasurableSet.univ).inter ?_
      split_ifs
      · exact MeasurableSet.univ
      · exact MeasurableSet.empty
  exact hswap_meas.comp measurable_swap

/-- Cusp-modified Eckmann–Shapiro return `2`-cocycle on `ArchProd F₀ N`
(`\label{def:gs-ccm-cocycle}`). -/
@[expose]
def modRetCocycle {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (p : ArchProd F₀ N × ArchProd F₀ N) (q : ArchProd F₀ N) : ℝ :=
  (retLift hN C (α := α) (actDom C q p.1) p.2 *
    retLift hN C (α := α) q p.1 *
    (retLift hN C (α := α) q (p.1 * p.2))⁻¹).fiber

/-- Explicit coboundary decomposition of `modRetCocycle` relative to `α` and `retCochain`
(`\label{prop:gs-ccm-cocycle-laws}`). -/
theorem modRetCocycle_cohom {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (g₁ g₂ q : ArchProd F₀ N) :
    modRetCocycle hN C α (g₁, g₂) q =
      α (retElem C (actDom C q g₁) g₂, retElem C q g₁) +
        retCochain hN C α g₂ (actDom C q g₁) -
        retCochain hN C α (g₁ * g₂) q +
        retCochain hN C α g₁ q := by
  let L₂ := retLift hN C (α := α) (actDom C q g₁) g₂
  let L₁ := retLift hN C (α := α) q g₁
  let L₁₂ := retLift hN C (α := α) q (g₁ * g₂)
  let γ₂ := retElem C (actDom C q g₁) g₂
  let γ₁ := retElem C q g₁
  have hmul : L₂ * L₁ = ⟨γ₂ * γ₁, L₂.fiber + L₁.fiber + α (γ₂, γ₁)⟩ := by
    refine CentralCover.ext ?_ ?_
    · change L₂.base * L₁.base = γ₂ * γ₁
      rw [retLift_base, retLift_base]
    · change L₂.fiber + L₁.fiber + α (L₂.base, L₁.base) = _
      rw [retLift_base, retLift_base]
  have hinv : L₁₂⁻¹ = ⟨(γ₂ * γ₁)⁻¹, -L₁₂.fiber - α (γ₂ * γ₁, (γ₂ * γ₁)⁻¹)⟩ := by
    have hb₁₂ : L₁₂.base = γ₂ * γ₁ := by
      dsimp only [L₁₂, γ₂, γ₁]
      rw [retLift_base, retElem_mul]
    refine CentralCover.ext ?_ ?_
    · change L₁₂.base⁻¹ = (γ₂ * γ₁)⁻¹
      rw [hb₁₂]
    · change -L₁₂.fiber - α (L₁₂.base, L₁₂.base⁻¹) = _
      rw [hb₁₂]
  dsimp only [modRetCocycle, retCochain]
  change (L₂ * L₁ * L₁₂⁻¹).fiber = _
  rw [hmul, hinv]
  change (L₂.fiber + L₁.fiber + α (γ₂, γ₁)) + (-L₁₂.fiber - α (γ₂ * γ₁, (γ₂ * γ₁)⁻¹)) +
    α (γ₂ * γ₁, (γ₂ * γ₁)⁻¹) = _
  ring

/-- Joint Borel measurability of `modRetCocycle` on
`(ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N` (`\label{prop:gs-ccm-meas}`). -/
theorem measurable_modRet {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)] :
    Measurable fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
      modRetCocycle hN C α x.1 x.2 := by
  classical
  have _ : Countable (congElem F₀ N) := countable_cong_elem F₀ N
  have hrc := measurable_retCochain hN C α
  have had := measurable_actDom C
  have hα_meas : Measurable fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
      α (retElem C (actDom C x.2 x.1.1) x.1.2, retElem C x.2 x.1.1) := by
    intro B _
    have hset : (fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
        α (retElem C (actDom C x.2 x.1.1) x.1.2, retElem C x.2 x.1.1)) ⁻¹' B =
        ⋃ (γ₂ : congElem F₀ N) (γ₁ : congElem F₀ N),
          ((fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
              (actDom C x.2 x.1.1, x.1.2)) ⁻¹'
            { p | retElem C p.1 p.2 = γ₂ }) ∩
          ((fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦ (x.2, x.1.1)) ⁻¹'
            { p | retElem C p.1 p.2 = γ₁ }) ∩
          (if α (γ₂, γ₁) ∈ B then Set.univ else ∅) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred]
      refine ⟨fun hB ↦ ⟨retElem C (actDom C x.2 x.1.1) x.1.2, retElem C x.2 x.1.1,
        ⟨rfl, rfl⟩, ?_⟩, ?_⟩
      · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hB)]
        trivial
      · rintro ⟨γ₂, γ₁, ⟨h₂, h₁⟩, hif⟩
        rw [h₂, h₁]
        by_contra hnot
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hif
        exact hif
    rw [hset]
    refine MeasurableSet.iUnion fun γ₂ ↦ MeasurableSet.iUnion fun γ₁ ↦ ?_
    have hm₂ : Measurable fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
        (actDom C x.2 x.1.1, x.1.2) :=
      (had.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)
    have hm₁ : Measurable fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
        (x.2, x.1.1) :=
      measurable_snd.prodMk (measurable_fst.comp measurable_fst)
    refine ((measurable_slice_ret C γ₂).preimage hm₂ |>.inter
      ((measurable_slice_ret C γ₁).preimage hm₁)).inter ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  have hm_t1 : Measurable fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
      retCochain hN C α x.1.2 (actDom C x.2 x.1.1) :=
    hrc.comp ((measurable_snd.comp measurable_fst).prodMk
      (had.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  have hm_t2 : Measurable fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
      retCochain hN C α (x.1.1 * x.1.2) x.2 :=
    hrc.comp (((show Continuous fun p : ArchProd F₀ N × ArchProd F₀ N ↦ p.1 * p.2 by
      fun_prop).measurable.comp measurable_fst).prodMk measurable_snd)
  have hm_t3 : Measurable fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
      retCochain hN C α x.1.1 x.2 :=
    hrc.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hfun_eq : (fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
      modRetCocycle hN C α x.1 x.2) =
      fun x ↦ α (retElem C (actDom C x.2 x.1.1) x.1.2, retElem C x.2 x.1.1) +
        retCochain hN C α x.1.2 (actDom C x.2 x.1.1) -
        retCochain hN C α (x.1.1 * x.1.2) x.2 +
        retCochain hN C α x.1.1 x.2 :=
    funext fun x ↦ modRetCocycle_cohom hN C α x.1.1 x.1.2 x.2
  rw [hfun_eq]
  exact ((hα_meas.add hm_t1).sub hm_t2).add hm_t3

/-- Pointwise inhomogeneous `2`-cocycle identity for `modRetCocycle` under the left Koopman action
`f ↦ (q ↦ f (actDom C q g))` (`\label{prop:gs-ccm-cocycle-laws}`). -/
theorem modRetCocycle_cocycle {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [hα : Fact (NormCocycle (congElem F₀ N) α)]
    (g₁ g₂ g₃ q : ArchProd F₀ N) :
    modRetCocycle hN C α (g₂, g₃) (actDom C q g₁) -
      modRetCocycle hN C α (g₁ * g₂, g₃) q +
      modRetCocycle hN C α (g₁, g₂ * g₃) q -
      modRetCocycle hN C α (g₁, g₂) q = 0 := by
  have hc := hα.out.1 (retElem C (actDom C (actDom C q g₁) g₂) g₃)
    (retElem C (actDom C q g₁) g₂) (retElem C q g₁)
  rw [modRetCocycle_cohom, modRetCocycle_cohom, modRetCocycle_cohom, modRetCocycle_cohom,
    actDom_mul C q g₁ g₂, retElem_mul C (actDom C q g₁) g₂ g₃, retElem_mul C q g₁ g₂,
    mul_assoc g₁ g₂ g₃]
  linarith

/-! ### 2. Parabolic Congruence Pigeonhole, Linear `archEnv` Bounds, and `L^2` Class (`12 ≤ N`) -/

private theorem unipRad_inv {F₀ : Type*} [Field F₀] {N : ℕ} {b : Fin N → ℕ} (hb : Monotone b)
    (U : GL (Fin N) F₀) (hU : IsUnipRad b (U : Matrix (Fin N) (Fin N) F₀)) :
    IsUnipRad b (((U⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) := by
  have hBA : (((U⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
      (U : Matrix (Fin N) (Fin N) F₀) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hAtri := unipRad_upper hb hU
  obtain ⟨hBdiag, hBlow⟩ := upper_tri_inv hBA hAtri.1 hAtri.2
  refine ⟨hBdiag, fun i j hji hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hb_eq : b i = b j := le_antisymm (hb (le_of_lt hlt)) hji
    have hstep : ∀ s : ℕ, ∀ p q : Fin N, q.1 = p.1 + s → p < q → b p = b q →
        (((U⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) p q = 0 := by
      intro s
      induction s using Nat.strongRecOn with
      | ind s ih =>
        intro p q hqs hpq hbpq
        have hz : ((((U⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
            (U : Matrix (Fin N) (Fin N) F₀)) p q = 0 := by
          rw [hBA]
          exact Matrix.one_apply_ne hpq.ne
        rw [Matrix.mul_apply, Finset.sum_eq_single q] at hz
        · rwa [hU.1 q, mul_one] at hz
        · intro k _ hkq
          rcases lt_trichotomy k p with hkp | rfl | hpk
          · rw [hBlow p k hkp, zero_mul]
          · rw [hU.2 k q (le_of_eq hbpq.symm) hpq.ne, mul_zero]
          · rcases lt_or_gt_of_ne hkq with hkq_lt | hkq_gt
            · have hbk : b p = b k :=
                le_antisymm (hb (le_of_lt hpk)) (hbpq ▸ hb (le_of_lt hkq_lt))
              rw [ih (k.1 - p.1) (by omega) p k (by omega) hpk hbk, zero_mul]
            · rw [hAtri.2 k q hkq_gt, mul_zero]
        · intro hq
          exact False.elim (hq (Finset.mem_univ q))
    exact hstep (j.1 - i.1) i j (by omega) hlt hb_eq
  · exact hBlow i j hgt

private theorem unipRad_mul {F₀ : Type*} [Field F₀] {N : ℕ} {b : Fin N → ℕ}
    {A B : Matrix (Fin N) (Fin N) F₀} (hA : IsUnipRad b A) (hB : IsUnipRad b B) :
    IsUnipRad b (A * B) := by
  refine ⟨fun i ↦ ?_, fun i j hji hij ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, one_mul]
    · intro k _ hki
      rcases le_total (b k) (b i) with hle | hge
      · rw [hA.2 i k hle hki.symm, zero_mul]
      · rw [hB.2 k i hge hki, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      rw [hA.1 k, one_mul, hB.2 k j hji hij]
    · by_cases hkj : k = j
      · subst hkj
        rw [hB.1 k, mul_one, hA.2 i k hji hij]
      · by_cases hbk : b k ≤ b i
        · rw [hA.2 i k hbk (Ne.symm hki), zero_mul]
        · have hjk : b j ≤ b k := by omega
          rw [hB.2 k j hjk hkj, mul_zero]

private theorem block_upper_prod {F₀ : Type*} [Field F₀] {N : ℕ} {b : Fin N → ℕ} (hb : Monotone b)
    (M U : GL (Fin N) F₀)
    (hM_levi : IsLeviBlock b (M : Matrix (Fin N) (Fin N) F₀))
    (hMi_levi : IsLeviBlock b (((M⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)))
    (hU : IsUnipRad b (U : Matrix (Fin N) (Fin N) F₀)) :
    (∀ i j : Fin N, b j < b i → ((M * U : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j = 0) ∧
      (∀ i j : Fin N, b j < b i →
        ((((M * U)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j = 0) := by
  have hUi := unipRad_inv hb U hU
  refine ⟨fun i j hlt ↦ ?_, fun i j hlt ↦ ?_⟩
  · change ((M : Matrix (Fin N) (Fin N) F₀) * (U : Matrix (Fin N) (Fin N) F₀)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hbik : b i = b k
    · have hbjk : b j < b k := hbik ▸ hlt
      rw [hU.2 k j hbjk.le (ne_map_lt b hbjk).symm, mul_zero]
    · rw [hM_levi i k hbik, zero_mul]
  · have hinv_eq : (M * U)⁻¹ = U⁻¹ * M⁻¹ := mul_inv_rev M U
    rw [hinv_eq]
    change (((U⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) *
      (((M⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀))) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hbkj : b k = b j
    · have hbki : b k < b i := hbkj.symm ▸ hlt
      rw [hUi.2 i k hbki.le (ne_map_lt b hbki).symm, zero_mul]
    · rw [hMi_levi k j hbkj, mul_zero]

private theorem sum_place_val_le {F₀ : Type*} [Field F₀] [NumberField F₀]
    (w : InfinitePlace F₀) {ι : Type*} (S : Finset ι) (f : ι → F₀) :
    w (∑ k ∈ S, f k) ≤ ∑ k ∈ S, w (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have htri : w (f x + ∑ k ∈ S, f k) ≤ w (f x) + w (∑ k ∈ S, f k) := by
      rw [← w.norm_embedding_eq, ← w.norm_embedding_eq, ← w.norm_embedding_eq, map_add]
      exact norm_add_le _ _
    exact htri.trans (add_le_add le_rfl ih)

private theorem exists_cusp_pigeonhole {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (C : CongCover F₀ N) {F_levi : Set (GL (Fin N) F₀)} (hF_fin : F_levi.Finite)
    (a b : Fin C.numCusps) {K : ℕ} (hK : 0 < K) {C_u : ℝ} (hCu : 0 ≤ C_u) :
    ∃ (F_rep : Set (congElem F₀ N)) (C_rad : ℝ),
      F_rep.Finite ∧ 0 ≤ C_rad ∧
        ∀ (γ : congElem F₀ N) {bPar : Fin N → ℕ} (hb : Monotone bPar) {s : ArchProd F₀ N},
          (∀ i : Fin N, bPar i < N + 1) →
          (∃ (mLevi uRad : GL (Fin N) F₀),
            mLevi ∈ F_levi ∧
            C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.1.1.toGL *
                (C.ratMat a)⁻¹ = mLevi * uRad ∧
            IsLeviBlock bPar (mLevi : Matrix (Fin N) (Fin N) F₀) ∧
            IsLeviBlock bPar (((mLevi⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) ∧
            IsUnipRad bPar (uRad : Matrix (Fin N) (Fin N) F₀) ∧
            ∀ (w : InfinitePlace F₀) (i j : Fin N),
              w ((uRad : Matrix (Fin N) (Fin N) F₀) i j) ≤ C_u * (1 + archEnv s)) →
          ∃ (μ : congElem F₀ N) (u : cuspRadSub (C.ratMat a) K hb),
            μ ∈ F_rep ∧ γ = μ * u.1 ∧
            (let X : GL (Fin N) F₀ :=
              C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ.1.1.toGL *
                (C.ratMat a)⁻¹
             (∀ i j : Fin N, bPar j < bPar i → (X : Matrix (Fin N) (Fin N) F₀) i j = 0) ∧
               (∀ i j : Fin N, bPar j < bPar i →
                 (((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j = 0)) ∧
            ∀ (w : InfinitePlace F₀) (i j : Fin N),
              w (cuspMat (C.ratMat a) u.1 i j) ≤ C_rad * (1 + archEnv s) := by
  classical
  let da : ℕ := C.natDenom a
  have hda : 0 < da := C.natPos a
  let M_lev : ℕ := da ^ 2 * K
  have hMlev_pos : 0 < M_lev := Nat.mul_pos (pow_pos hda 2) hK
  have hMlev_ne : (M_lev : 𝓞 F₀) ≠ 0 := Nat.cast_ne_zero.mpr hMlev_pos.ne'
  let I_lev : Ideal (𝓞 F₀) := Ideal.span {(M_lev : 𝓞 F₀)}
  have _ : Finite (𝓞 F₀ ⧸ I_lev) :=
    Ring.HasFiniteQuotients.finiteQuotient (Submodule.span_singleton_eq_bot.not.mpr hMlev_ne)
  have _ : Finite F_levi := hF_fin.to_subtype
  let Sig := (Fin N → Fin (N + 1)) × F_levi × (Fin N → Fin N → (𝓞 F₀ ⧸ I_lev))
  let HasSig (σ : Sig) : Prop :=
    ∃ (μ : congElem F₀ N) (uRad_μ : GL (Fin N) F₀),
      (∀ i j : Fin N, Ideal.Quotient.mk I_lev (μ.1.1.1 i j) = σ.2.2 i j) ∧
      C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ.1.1.toGL *
          (C.ratMat a)⁻¹ = σ.2.1.1 * uRad_μ ∧
      IsLeviBlock (fun i ↦ (σ.1 i).1) (σ.2.1.1 : Matrix (Fin N) (Fin N) F₀) ∧
      IsLeviBlock (fun i ↦ (σ.1 i).1)
        ((((σ.2.1.1)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) ∧
      IsUnipRad (fun i ↦ (σ.1 i).1) (uRad_μ : Matrix (Fin N) (Fin N) F₀)
  let GoodSig := { σ : Sig // HasSig σ }
  let _ : Fintype GoodSig := Fintype.ofFinite GoodSig
  let repCong (gσ : GoodSig) : congElem F₀ N := gσ.2.choose
  let repRad (gσ : GoodSig) : GL (Fin N) F₀ := gσ.2.choose_spec.choose
  have hrep_spec : ∀ gσ : GoodSig,
      (∀ i j : Fin N, Ideal.Quotient.mk I_lev ((repCong gσ).1.1.1 i j) = gσ.1.2.2 i j) ∧
      C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (repCong gσ).1.1.toGL *
          (C.ratMat a)⁻¹ = gσ.1.2.1.1 * repRad gσ ∧
      IsLeviBlock (fun i ↦ (gσ.1.1 i).1) (gσ.1.2.1.1 : Matrix (Fin N) (Fin N) F₀) ∧
      IsLeviBlock (fun i ↦ (gσ.1.1 i).1)
        ((((gσ.1.2.1.1)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) ∧
      IsUnipRad (fun i ↦ (gσ.1.1 i).1) (repRad gσ : Matrix (Fin N) (Fin N) F₀) :=
    fun gσ ↦ gσ.2.choose_spec.choose_spec
  let F_rep : Set (congElem F₀ N) := Set.range repCong
  let C_inv : ℝ := 1 + ∑ gσ : GoodSig, ∑ w : InfinitePlace F₀, ∑ i : Fin N, ∑ j : Fin N,
    w ((((repRad gσ)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j)
  have hCinv_nn : 0 ≤ C_inv :=
    add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun w _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg w _)
  let C_rad : ℝ := (N : ℝ) * C_inv * C_u
  have hCrad_nn : 0 ≤ C_rad :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hCinv_nn) hCu
  refine ⟨F_rep, C_rad, Set.finite_range repCong, hCrad_nn,
    fun γ {bPar} hb {s} hbn ⟨mLevi, uRad, hm_mem, hγ_eq, hm_levi, hmi_levi, hu_rad, hu_ub⟩ ↦ ?_⟩
  let σ : Sig :=
    (fun i ↦ ⟨bPar i, hbn i⟩, ⟨mLevi, hm_mem⟩, fun i j ↦ Ideal.Quotient.mk I_lev (γ.1.1.1 i j))
  have hσ : HasSig σ :=
    ⟨γ, uRad, fun _ _ ↦ rfl, hγ_eq, hm_levi, hmi_levi, hu_rad⟩
  let gσ : GoodSig := ⟨σ, hσ⟩
  let μ : congElem F₀ N := repCong gσ
  let uRad_μ : GL (Fin N) F₀ := repRad gσ
  obtain ⟨hμ_mod, hμ_eq, _, _, huμ_rad⟩ := hrep_spec gσ
  let u₀ : congElem F₀ N := μ⁻¹ * γ
  have hγ_fac : γ = μ * u₀ := (mul_inv_cancel_left μ γ).symm
  have hgl_u₀ : C.ratMat a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) u₀.1.1.toGL *
      (C.ratMat a)⁻¹ = uRad_μ⁻¹ * uRad := by
    have hu₀_sl : u₀.1.1 = (μ.1.1)⁻¹ * γ.1.1 := rfl
    have hcalc : (C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ.1.1.toGL *
          (C.ratMat a)⁻¹)⁻¹ *
        (C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.1.1.toGL *
          (C.ratMat a)⁻¹) =
        C.ratMat a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) u₀.1.1.toGL *
          (C.ratMat a)⁻¹ := by
      rw [hu₀_sl, Matrix.SpecialLinearGroup.toGL.map_mul, Matrix.SpecialLinearGroup.toGL.map_inv,
        map_mul, map_inv]
      group
    rw [← hcalc, hμ_eq, hγ_eq]
    change (mLevi * uRad_μ)⁻¹ * (mLevi * uRad) = uRad_μ⁻¹ * uRad
    group
  have hmat_u₀ : cuspMat (C.ratMat a) u₀ =
      (((uRad_μ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
        (uRad : Matrix (Fin N) (Fin N) F₀) :=
    congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀)) hgl_u₀
  have hu₀_rad : IsUnipRad bPar (cuspMat (C.ratMat a) u₀) := by
    rw [hmat_u₀]
    exact unipRad_mul (unipRad_inv hb uRad_μ huμ_rad) hu_rad
  have hmod_diff : ∀ p q : Fin N, ∃ z : 𝓞 F₀,
      γ.1.1.1 p q - μ.1.1.1 p q = (M_lev : 𝓞 F₀) * z := fun p q ↦ by
    have heq_q : Ideal.Quotient.mk I_lev (γ.1.1.1 p q) =
        Ideal.Quotient.mk I_lev (μ.1.1.1 p q) := (hμ_mod p q).symm
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq_q)
  choose Zdiff hZdiff using hmod_diff
  choose Pa hPa using fun p q : Fin N ↦ (C.natClear a p q).1
  choose Qa hQa using fun p q : Fin N ↦ (C.natClear a p q).2
  have hu₀_int : ∀ p q : Fin N,
      u₀.1.1.1 p q - (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) p q =
        (M_lev : 𝓞 F₀) * ∑ l : Fin N, (μ⁻¹).1.1.1 p l * Zdiff l q := fun p q ↦ by
    have hmul_one : (μ⁻¹).1.1.1 * μ.1.1.1 = 1 := by
      change ((μ⁻¹ * μ).1.1).1 = 1
      rw [inv_mul_cancel]
      rfl
    have hsub : u₀.1.1.1 - 1 = (μ⁻¹).1.1.1 * (γ.1.1.1 - μ.1.1.1) := by
      change (μ⁻¹).1.1.1 * γ.1.1.1 - 1 = _
      rw [mul_sub, hmul_one]
    have hpq := congrFun (congrFun hsub p) q
    rw [Matrix.sub_apply] at hpq
    rw [hpq, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.sub_apply, hZdiff l q]
    ring
  have hu₀_mem : u₀ ∈ cuspRadSub (C.ratMat a) K hb := by
    rw [mem_cuspRad hb]
    refine ⟨hu₀_rad, fun i j hij ↦ ?_⟩
    let rEntry : 𝓞 F₀ :=
      ∑ q : Fin N, ∑ p : Fin N, Pa i p * (∑ l : Fin N, (μ⁻¹).1.1.1 p l * Zdiff l q) * Qa q j
    refine ⟨rEntry, ?_⟩
    have hda_ne : (da : F₀) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hda.ne')
    apply mul_left_cancel₀ hda_ne
    have hlhs : (da : F₀) ^ 2 * ((K : F₀) * algebraMap (𝓞 F₀) F₀ rEntry) =
        ∑ q : Fin N, ∑ p : Fin N,
          ((da : F₀) * (C.ratMat a : Matrix _ _ F₀) i p) *
            algebraMap (𝓞 F₀) F₀ (u₀.1.1.1 p q - (1 : Matrix _ _ (𝓞 F₀)) p q) *
            ((da : F₀) * (((C.ratMat a)⁻¹ : GL _ F₀) : Matrix _ _ F₀) q j) := by
      dsimp only [rEntry]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hu₀_int p q, hPa i p, hQa q j, map_mul, map_mul, map_mul, map_natCast]
      dsimp only [M_lev]
      push_cast
      ring
    have hrhs : (da : F₀) ^ 2 * cuspMat (C.ratMat a) u₀ i j =
        ∑ q : Fin N, ∑ p : Fin N,
          ((da : F₀) * (C.ratMat a : Matrix _ _ F₀) i p) *
            algebraMap (𝓞 F₀) F₀ (u₀.1.1.1 p q - (1 : Matrix _ _ (𝓞 F₀)) p q) *
            ((da : F₀) * (((C.ratMat a)⁻¹ : GL _ F₀) : Matrix _ _ F₀) q j) := by
      have hdiff_mat : cuspMat (C.ratMat a) u₀ - 1 =
          (C.ratMat a : Matrix (Fin N) (Fin N) F₀) *
            (Matrix.of fun p q ↦
              algebraMap (𝓞 F₀) F₀ (u₀.1.1.1 p q - (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) p q)) *
            (((C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) := by
        have h1 : (C.ratMat a : Matrix (Fin N) (Fin N) F₀) *
            (((C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        ext i' j'
        rw [Matrix.sub_apply, Matrix.mul_apply]
        have hc : cuspMat (C.ratMat a) u₀ i' j' =
            ((C.ratMat a : Matrix (Fin N) (Fin N) F₀) *
              (Matrix.of fun p q ↦ algebraMap (𝓞 F₀) F₀ (u₀.1.1.1 p q)) *
              (((C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i' j' := rfl
        have h1_ij : (1 : Matrix (Fin N) (Fin N) F₀) i' j' =
            ((C.ratMat a : Matrix (Fin N) (Fin N) F₀) * (1 : Matrix (Fin N) (Fin N) F₀) *
              (((C.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i' j' := by
          rw [Matrix.mul_one, h1]
        rw [hc, h1_ij, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, ← sub_mul,
          ← Finset.sum_sub_distrib]
        refine congrArg (· * _) (Finset.sum_congr rfl fun p _ ↦ ?_)
        rw [Matrix.of_apply, Matrix.of_apply, map_sub, mul_sub]
        by_cases hpq : p = q
        · subst hpq
          simp
        · simp [Matrix.one_apply_ne hpq]
      have hij_eq := congrFun (congrFun hdiff_mat i) j
      rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne, sub_zero, Matrix.mul_apply] at hij_eq
      rw [hij_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.of_apply]
      ring
    exact hlhs.trans hrhs.symm
  have hX_tri := block_upper_prod hb mLevi uRad_μ hm_levi hmi_levi huμ_rad
  refine ⟨μ, ⟨u₀, hu₀_mem⟩, ⟨gσ, rfl⟩, hγ_fac, ?_, fun w i j ↦ ?_⟩
  · dsimp only
    rw [hμ_eq]
    exact hX_tri
  · change w (cuspMat (C.ratMat a) u₀ i j) ≤ _
    rw [hmat_u₀, Matrix.mul_apply]
    have hinv_le : ∀ k : Fin N,
        w ((((uRad_μ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i k) ≤ C_inv := fun k ↦ by
      have hk := Finset.single_le_sum
        (f := fun j' : Fin N ↦
          w ((((repRad gσ)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j'))
        (fun _ _ ↦ apply_nonneg w _) (Finset.mem_univ k)
      have hi := hk.trans (Finset.single_le_sum
        (f := fun i' : Fin N ↦ ∑ j' : Fin N,
          w ((((repRad gσ)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i' j'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg w _) (Finset.mem_univ i))
      have hw := hi.trans (Finset.single_le_sum
        (f := fun v : InfinitePlace F₀ ↦ ∑ i' : Fin N, ∑ j' : Fin N,
          v ((((repRad gσ)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i' j'))
        (fun v _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg v _)
        (Finset.mem_univ w))
      have hgσ := hw.trans (Finset.single_le_sum
        (f := fun g' : GoodSig ↦ ∑ v : InfinitePlace F₀, ∑ i' : Fin N, ∑ j' : Fin N,
          v ((((repRad g')⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i' j'))
        (fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ apply_nonneg v _)
        (Finset.mem_univ gσ))
      dsimp only [C_inv, uRad_μ]
      linarith
    calc w (∑ k : Fin N,
            (((uRad_μ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i k *
              (uRad : Matrix (Fin N) (Fin N) F₀) k j)
        ≤ ∑ _k : Fin N, (C_inv * (C_u * (1 + archEnv s))) := by
          refine (sum_place_val_le w _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [map_mul]
          exact mul_le_mul (hinv_le k) (hu_ub w k j) (apply_nonneg w _) hCinv_nn
      _ = C_rad * (1 + archEnv s) := by
          dsimp only [C_rad]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **Uniform Linear `archEnv` Bound on `modRetCocycle` over Compact Sets (`5 ≤ N`)**: for every
compact subset `Ω ⊆ ArchProd F₀ N`, there exists `B_Ω ≥ 0` bounding `|modRetCocycle (g₁, g₂) q| ≤
B_Ω * (1 + archEnv q)` for all `g₁, g₂ ∈ Ω` and `q ∈ C.fundDom`
(`\label{thm:gs-ccm-linear}`). -/
theorem modRetCocycle_linear {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [hα : Fact (NormCocycle (congElem F₀ N) α)]
    {Ω : Set (ArchProd F₀ N)} (hΩ : IsCompact Ω) :
    ∃ B_Ω : ℝ, 0 ≤ B_Ω ∧
      ∀ {g₁ g₂ q : ArchProd F₀ N}, g₁ ∈ Ω → g₂ ∈ Ω → q ∈ C.fundDom →
        |modRetCocycle hN C α (g₁, g₂) q| ≤ B_Ω * (1 + archEnv q) := by
  classical
  obtain ⟨Λ, R₀, C_lin, hΛ_ge1, hR₀_ge1, hClin_nn, hprof_env, hret⟩ :=
    exists_parabolic_return (by omega : 1 ≤ N) (asCusp C) hΩ
  let R₂ : ℝ := Λ ^ 2 * R₀
  have hR₂_ge : R₀ ≤ R₂ := by
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ_ge1
    exact le_mul_of_one_le_left (zero_le_one.trans hR₀_ge1) hΛ2
  obtain ⟨F₁, hF₁_fin, hF₁_ret⟩ := hret le_rfl
  obtain ⟨F₂, hF₂_fin, hF₂_ret⟩ := hret hR₂_ge
  let Cu₁ : ℝ := C_lin * (R₀ ^ N)
  have hCu₁_nn : 0 ≤ Cu₁ := mul_nonneg hClin_nn (pow_nonneg (zero_le_one.trans hR₀_ge1) N)
  let Cu₂ : ℝ := C_lin * (R₂ ^ N)
  have hCu₂_nn : 0 ≤ Cu₂ :=
    mul_nonneg hClin_nn (pow_nonneg ((zero_le_one.trans hR₀_ge1).trans hR₂_ge) N)
  let pig₁ (a b : Fin C.numCusps) :=
    exists_cusp_pigeonhole C hF₁_fin a b (cuspStep_pos (C.natPos a)) hCu₁_nn
  let F_rep₁ (a b : Fin C.numCusps) : Set (congElem F₀ N) := (pig₁ a b).choose
  have hFrep₁_fin : ∀ a b : Fin C.numCusps, (F_rep₁ a b).Finite :=
    fun a b ↦ (pig₁ a b).choose_spec.choose_spec.1
  let pig₂ (a b c : Fin C.numCusps) :=
    exists_cusp_pigeonhole C hF₂_fin b c (pairStep_pos (C.natPos a) (C.natPos b)) hCu₂_nn
  let F_rep₂ (a b c : Fin C.numCusps) : Set (congElem F₀ N) := (pig₂ a b c).choose
  let C_rad₂ (a b c : Fin C.numCusps) : ℝ := (pig₂ a b c).choose_spec.choose
  have hFrep₂_fin : ∀ a b c : Fin C.numCusps, (F_rep₂ a b c).Finite :=
    fun a b c ↦ (pig₂ a b c).choose_spec.choose_spec.1
  have hCrad₂_nn : ∀ a b c : Fin C.numCusps, 0 ≤ C_rad₂ a b c :=
    fun a b c ↦ (pig₂ a b c).choose_spec.choose_spec.2.1
  let C_rad_max : ℝ :=
    ∑ a : Fin C.numCusps, ∑ b : Fin C.numCusps, ∑ c : Fin C.numCusps, C_rad₂ a b c
  have hCrm_nn : 0 ≤ C_rad_max :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      Finset.sum_nonneg fun c _ ↦ hCrad₂_nn a b c
  let StepCfg := Σ (a : Fin C.numCusps) (b : Fin C.numCusps) (c : Fin C.numCusps)
    (bFin : Fin N → Fin (N + 1)),
    { p : F_rep₁ a b × F_rep₂ a b c //
      StepBlocks (fun i ↦ (bFin i).1) ∧
      (let X : GL (Fin N) F₀ :=
        C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) p.1.1.1.1.toGL *
          (C.ratMat a)⁻¹
       (∀ i j : Fin N, (bFin j).1 < (bFin i).1 → (X : Matrix (Fin N) (Fin N) F₀) i j = 0) ∧
         (∀ i j : Fin N, (bFin j).1 < (bFin i).1 →
           (((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j = 0)) }
  have _ : ∀ a b : Fin C.numCusps, Finite (F_rep₁ a b) := fun a b ↦ (hFrep₁_fin a b).to_subtype
  have _ : ∀ a b c : Fin C.numCusps, Finite (F_rep₂ a b c) :=
    fun a b c ↦ (hFrep₂_fin a b c).to_subtype
  let _ : Fintype StepCfg := Fintype.ofFinite StepCfg
  let stepBound (cfg : StepCfg) : ℝ :=
    (cusp_step_linear (hasBassStab_ringOfIntegers F₀) hN (C.ratMat cfg.1) (C.ratMat cfg.2.1)
      (C.natPos cfg.1) (C.natPos cfg.2.1) (C.natClear cfg.1) (C.natClear cfg.2.1)
      (hb := cfg.2.2.2.2.2.1.1) cfg.2.2.2.2.2.1.2
      cfg.2.2.2.2.1.1.1 cfg.2.2.2.2.1.2.1 cfg.2.2.2.2.2.2 α).choose
  have hsb_nn : ∀ cfg : StepCfg, 0 ≤ stepBound cfg := fun cfg ↦
    (cusp_step_linear (hasBassStab_ringOfIntegers F₀) hN (C.ratMat cfg.1) (C.ratMat cfg.2.1)
      (C.natPos cfg.1) (C.natPos cfg.2.1) (C.natClear cfg.1) (C.natClear cfg.2.1)
      (hb := cfg.2.2.2.2.2.1.1) cfg.2.2.2.2.2.1.2
      cfg.2.2.2.2.1.1.1 cfg.2.2.2.2.1.2.1 cfg.2.2.2.2.2.2 α).choose_spec.1
  let C_step_tot : ℝ := ∑ cfg : StepCfg, stepBound cfg
  have hCst_nn : 0 ≤ C_step_tot := Finset.sum_nonneg fun cfg _ ↦ hsb_nn cfg
  let C_cusp : ℝ := 1 + ∑ a : Fin C.numCusps, archEnv (C.archMat a)
  have hCcusp_ge1 : 1 ≤ C_cusp :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ archEnv_nonneg (C.archMat a))
  let nPlaces : ℕ := Fintype.card (InfinitePlace F₀)
  let C_s₁ : ℝ := 1 + C_lin * C_cusp
  have hCs₁_ge1 : 1 ≤ C_s₁ :=
    le_add_of_nonneg_right (mul_nonneg hClin_nn (zero_le_one.trans hCcusp_ge1))
  let B_Ω : ℝ := C_step_tot * (1 + (N : ℝ) ^ 2 * (nPlaces : ℝ) * C_rad_max) * C_s₁
  have hBΩ_nn : 0 ≤ B_Ω := by positivity
  refine ⟨B_Ω, hBΩ_nn, fun {g₁ g₂ q} hg₁ hg₂ hq ↦ ?_⟩
  let q₁ := actDom C q g₁
  let q₂ := actDom C q₁ g₂
  have hq₁ : q₁ ∈ C.fundDom := actDom_mem C q g₁
  have hq₂ : q₂ ∈ C.fundDom := actDom_mem C q₁ g₂
  let a := C.cuspIdx q
  let b := C.cuspIdx q₁
  let c := C.cuspIdx q₂
  let γ₁ := retElem C q g₁
  let γ₂ := retElem C q₁ g₂
  let s₀ := C.archMat a * q
  let s₁ := C.archMat b * q₁
  let s₂ := C.archMat c * q₂
  rcases C.fundSiegel q hq with ⟨t₀, ht₀_pos, ht₀_rat, ht₀_prod, ht₀_R, ht₀_C⟩
  rcases C.fundSiegel q₁ hq₁ with ⟨t₁, ht₁_pos, ht₁_rat, ht₁_prod, ht₁_R, ht₁_C⟩
  rcases C.fundSiegel q₂ hq₂ with ⟨t₂, ht₂_pos, ht₂_rat, ht₂_prod, ht₂_R, ht₂_C⟩
  have hp₀ : HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s₀ t₀ :=
    ⟨ht₀_pos, ht₀_rat, ht₀_prod, ht₀_R, ht₀_C⟩
  have hp₁ : HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s₁ t₁ :=
    ⟨ht₁_pos, ht₁_rat, ht₁_prod, ht₁_R, ht₁_C⟩
  have hp₂ : HasBalProfile F₀ N C.ratioParam C.unipParam C.balParam s₂ t₂ :=
    ⟨ht₂_pos, ht₂_rat, ht₂_prod, ht₂_R, ht₂_C⟩
  have hs₁_rel : s₁ = C.archMat b * archEmbed F₀ N γ₁.1.1 * (C.archMat a)⁻¹ * s₀ * g₁ := by
    dsimp only [s₁, q₁, actDom, s₀]
    change C.archMat b * (archEmbed F₀ N γ₁.1.1 * (q * g₁)) = _
    group
  have hs₂_rel : s₂ = C.archMat c * archEmbed F₀ N γ₂.1.1 * (C.archMat b)⁻¹ * s₁ * g₂ := by
    dsimp only [s₂, q₂, actDom, s₁]
    change C.archMat c * (archEmbed F₀ N γ₂.1.1 * (q₁ * g₂)) = _
    group
  obtain ⟨heq_t₀₁, hs₁_env⟩ := hprof_env a b γ₁.1.1 hg₁ hs₁_rel hp₀ hp₁
  have hret₁ := hF₁_ret a b γ₁.1.1 hg₁ hs₁_rel hp₀ hp₁
  have hret₂ := hF₂_ret b c γ₂.1.1 hg₂ hs₂_rel hp₁ hp₂
  let b₁ := gapBlocks t₀ R₀
  let b₂ := gapBlocks t₁ R₂
  have hsb₁ := stepBlocks_gap t₀ R₀
  have hsb₂ := stepBlocks_gap t₁ R₂
  have hb₁_lt : ∀ i : Fin N, b₁ i < N + 1 := fun i ↦
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))
  have hb₂_lt : ∀ i : Fin N, b₂ i < N + 1 := fun i ↦
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))
  obtain ⟨μ₁, u₁_rad, hμ₁_mem, hγ₁_fac, hX₁_b₁, _⟩ :=
    (pig₁ a b).choose_spec.choose_spec.2.2 γ₁ hsb₁.1 hb₁_lt hret₁
  obtain ⟨μ₂, u₂_rad, hμ₂_mem, hγ₂_fac, _, hu₂_val⟩ :=
    (pig₂ a b c).choose_spec.choose_spec.2.2 γ₂ hsb₂.1 hb₂_lt hret₂
  have hu₁_up_mem : u₁_rad.1 ∈ cuspUpperSub (C.ratMat a) (C.natDenom a) := by
    rw [mem_cuspUpper]
    exact ⟨unipRad_upper hsb₁.1 u₁_rad.2.1, u₁_rad.2.2⟩
  let u₁ : cuspUpperSub (C.ratMat a) (C.natDenom a) := ⟨u₁_rad.1, hu₁_up_mem⟩
  have hcoarse : ∀ i j : Fin N, b₂ j < b₂ i → b₁ j < b₁ i := fun i j hlt₂ ↦ by
    have hij_le : j ≤ i := by
      by_contra hnot
      exact not_le_of_gt hlt₂ (hsb₂.1 (le_of_lt (not_le.mp hnot)))
    have hb₁_le : b₁ j ≤ b₁ i := hsb₁.1 hij_le
    rcases eq_or_lt_of_le hb₁_le with heq₁ | hlt₁
    · exfalso
      exact hlt₂.ne (gapBlocks_coarse ht₀_pos hΛ_ge1 heq_t₀₁ le_rfl heq₁)
    · exact hlt₁
  have hX₁_b₂ :
      let X : GL (Fin N) F₀ :=
        C.ratMat b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ₁.1.1.toGL *
          (C.ratMat a)⁻¹
      (∀ i j : Fin N, b₂ j < b₂ i → (X : Matrix (Fin N) (Fin N) F₀) i j = 0) ∧
        (∀ i j : Fin N, b₂ j < b₂ i →
          (((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j = 0) :=
    ⟨fun i j hlt ↦ hX₁_b₁.1 i j (hcoarse i j hlt),
      fun i j hlt ↦ hX₁_b₁.2 i j (hcoarse i j hlt)⟩
  let bFin : Fin N → Fin (N + 1) := fun i ↦ ⟨b₂ i, hb₂_lt i⟩
  let cfg : StepCfg :=
    ⟨a, b, c, bFin, ⟨(⟨μ₁, hμ₁_mem⟩, ⟨μ₂, hμ₂_mem⟩), hsb₂, hX₁_b₂⟩⟩
  have hcfg_le : stepBound cfg ≤ C_step_tot :=
    Finset.single_le_sum (fun cfg' _ ↦ hsb_nn cfg') (Finset.mem_univ cfg)
  have hstep_ineq :=
    (cusp_step_linear (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.ratMat b)
      (C.natPos a) (C.natPos b) (C.natClear a) (C.natClear b)
      (hb := hsb₂.1) hsb₂.2 μ₁ μ₂ hX₁_b₂ α).choose_spec.2 u₁ u₂_rad
  have hmod_eq : modRetCocycle hN C α (g₁, g₂) q =
      (cuspSec (hasBassStab_ringOfIntegers F₀) hN (C.ratMat b) (C.natPos b) (C.natClear b) (α := α)
        (μ₂ * u₂_rad.1) *
        cuspSec (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.natPos a) (C.natClear a) (α :=
          α) (μ₁ * u₁.1) *
        (cuspSec
          (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.natPos a) (C.natClear a) (α := α)
          ((μ₂ * u₂_rad.1) * (μ₁ * u₁.1)))⁻¹).fiber := by
    dsimp only [modRetCocycle, retLift]
    have h1 : actDom C q g₁ ∈ C.fundDom := hq₁
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hq),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hq),
      retElem_mul C q g₁ g₂]
    change (cuspSec
      (hasBassStab_ringOfIntegers F₀) hN (C.ratMat b) (C.natPos b) (C.natClear b) (α := α) γ₂ *
      cuspSec
        (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.natPos a) (C.natClear a) (α := α) γ₁ *
      (cuspSec (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.natPos a) (C.natClear a) (α := α)
        (γ₂ * γ₁))⁻¹).fiber = _
    rw [hγ₂_fac, hγ₁_fac]
  have hCrad_le : C_rad₂ a b c ≤ C_rad_max := by
    have hc_le := Finset.single_le_sum (f := fun c' ↦ C_rad₂ a b c')
      (fun c' _ ↦ hCrad₂_nn a b c') (Finset.mem_univ c)
    have hb_le := hc_le.trans (Finset.single_le_sum
      (f := fun b' ↦ ∑ c' : Fin C.numCusps, C_rad₂ a b' c')
      (fun b' _ ↦ Finset.sum_nonneg fun c' _ ↦ hCrad₂_nn a b' c') (Finset.mem_univ b))
    exact hb_le.trans (Finset.single_le_sum
      (f := fun a' ↦ ∑ b' : Fin C.numCusps, ∑ c' : Fin C.numCusps, C_rad₂ a' b' c')
      (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun c' _ ↦ hCrad₂_nn a' b' c')
      (Finset.mem_univ a))
  have hs₀_le : 1 + archEnv s₀ ≤ C_cusp * (1 + archEnv q) := by
    have ha_le : 1 + archEnv (C.archMat a) ≤ C_cusp := by
      have h1 := Finset.single_le_sum (f := fun a' : Fin C.numCusps ↦ archEnv (C.archMat a'))
        (fun a' _ ↦ archEnv_nonneg (C.archMat a')) (Finset.mem_univ a)
      dsimp only [C_cusp]
      linarith
    exact (archEnv_mul (C.archMat a) q).trans
      (mul_le_mul_of_nonneg_right ha_le (by linarith [archEnv_nonneg q]))
  have hs₁_le_q : 1 + archEnv s₁ ≤ C_s₁ * (1 + archEnv q) := by
    have h1 : 1 + archEnv s₁ ≤ C_lin * (C_cusp * (1 + archEnv q)) :=
      hs₁_env.trans (mul_le_mul_of_nonneg_left hs₀_le hClin_nn)
    have hq_nn : 0 ≤ 1 + archEnv q := by linarith [archEnv_nonneg q]
    dsimp only [C_s₁]
    nlinarith
  have hsum_val : (∑ i : Fin N, ∑ j : Fin N, ∑ w : InfinitePlace F₀,
      w (cuspMat (C.ratMat b) u₂_rad.1 i j)) ≤
      (N : ℝ) ^ 2 * (nPlaces : ℝ) * C_rad_max * (1 + archEnv s₁) := by
    have hs1_nn : 0 ≤ 1 + archEnv s₁ := by linarith [archEnv_nonneg s₁]
    calc ∑ i : Fin N, ∑ j : Fin N, ∑ w : InfinitePlace F₀,
            w (cuspMat (C.ratMat b) u₂_rad.1 i j)
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, ∑ _w : InfinitePlace F₀,
            (C_rad_max * (1 + archEnv s₁)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun w _ ↦ ?_
          exact (hu₂_val w i j).trans (mul_le_mul_of_nonneg_right hCrad_le hs1_nn)
      _ = (N : ℝ) ^ 2 * (nPlaces : ℝ) * C_rad_max * (1 + archEnv s₁) := by
          dsimp only [nPlaces]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hmod_eq]
  have h1_le_s₁ : 1 ≤ 1 + archEnv s₁ := le_add_of_nonneg_right (archEnv_nonneg s₁)
  calc |(cuspSec (hasBassStab_ringOfIntegers F₀) hN (C.ratMat b) (C.natPos b) (C.natClear b) (α :=
    α) (μ₂ * u₂_rad.1) *
          cuspSec (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.natPos a) (C.natClear a) (α :=
            α) (μ₁ * u₁.1) *
          (cuspSec
            (hasBassStab_ringOfIntegers F₀) hN (C.ratMat a) (C.natPos a) (C.natClear a) (α := α)
            ((μ₂ * u₂_rad.1) * (μ₁ * u₁.1)))⁻¹).fiber|
      ≤ stepBound cfg * (1 + ∑ i : Fin N, ∑ j : Fin N, ∑ w : InfinitePlace F₀,
          w (cuspMat (C.ratMat b) u₂_rad.1 i j)) := hstep_ineq
    _ ≤ C_step_tot * ((1 + archEnv s₁) +
          (N : ℝ) ^ 2 * (nPlaces : ℝ) * C_rad_max * (1 + archEnv s₁)) := by
        refine mul_le_mul hcfg_le (add_le_add h1_le_s₁ hsum_val)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun w _ ↦ apply_nonneg w _)) hCst_nn
    _ = C_step_tot * (1 + (N : ℝ) ^ 2 * (nPlaces : ℝ) * C_rad_max) * (1 + archEnv s₁) := by ring
    _ ≤ C_step_tot * (1 + (N : ℝ) ^ 2 * (nPlaces : ℝ) * C_rad_max) *
          (C_s₁ * (1 + archEnv q)) :=
        mul_le_mul_of_nonneg_left hs₁_le_q (by positivity)
    _ = B_Ω * (1 + archEnv q) := by
        dsimp only [B_Ω]
        ring

private theorem lintegral_sq_le_fourthArch {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) (C : CongCover F₀ N)
    {B : ℝ} {f : ArchProd F₀ N → ℝ}
    (hub : ∀ q ∈ C.fundDom, |f q| ≤ B * (1 + archEnv q)) :
    ∫⁻ q, ‖f q‖ₑ ^ (2 : ℝ) ∂(μ.restrict C.fundDom) ≤
      ENNReal.ofReal (B ^ 2) * ∫⁻ q in C.fundDom, fourthArch q ∂μ := by
  have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
  have hae : ∀ᵐ q ∂(μ.restrict C.fundDom),
      ‖f q‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) * fourthArch q := by
    filter_upwards [ae_restrict_mem hfund] with q hq
    have hq1 : 1 ≤ 1 + archEnv q := le_add_of_nonneg_right (archEnv_nonneg q)
    have hsq_le : |f q| ^ 2 ≤ B ^ 2 * (1 + archEnv q) ^ 4 := by
      have h1 : |f q| ^ 2 ≤ (B * (1 + archEnv q)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hub q hq) 2
      have h2 : (1 + archEnv q) ^ 2 ≤ (1 + archEnv q) ^ 4 :=
        pow_le_pow_right₀ hq1 (by omega)
      calc |f q| ^ 2
          ≤ (B * (1 + archEnv q)) ^ 2 := h1
        _ = B ^ 2 * (1 + archEnv q) ^ 2 := by ring
        _ ≤ B ^ 2 * (1 + archEnv q) ^ 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg B)
    have hen : ‖f q‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|f q| ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]
    rw [hen, fourthArch_apply, ← ENNReal.ofReal_mul (sq_nonneg B)]
    exact ENNReal.ofReal_le_ofReal hsq_le
  exact (lintegral_mono_ae hae).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

private theorem eLpNorm_le_of_linear_archEnv {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) (C : CongCover F₀ N)
    {B : ℝ} {f : ArchProd F₀ N → ℝ} (hf : Measurable f)
    (hub : ∀ q ∈ C.fundDom, |f q| ≤ B * (1 + archEnv q)) :
    eLpNorm f 2 (μ.restrict C.fundDom) ≤
      (ENNReal.ofReal (B ^ 2) * ∫⁻ q in C.fundDom, fourthArch q ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable]
  have htoR : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htoR]
  exact ENNReal.rpow_le_rpow (lintegral_sq_le_fourthArch μ C hub) (by positivity)

private theorem memLp_of_linear_archEnv {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {B : ℝ} {f : ArchProd F₀ N → ℝ} (hf : Measurable f)
    (hub : ∀ q ∈ C.fundDom, |f q| ≤ B * (1 + archEnv q)) :
    MemLp f 2 (μ.restrict C.fundDom) := by
  rw [memLp_iff]
  exact (eLpNorm_le_of_linear_archEnv μ C hf hub).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (moment_cong_fund hN μ C)).ne)

private theorem measurable_modRet_pair {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (p : ArchProd F₀ N × ArchProd F₀ N) :
    Measurable (modRetCocycle hN C α p) := by
  intro B hB
  let ins : ArchProd F₀ N → (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N :=
    fun q ↦ (p, q)
  have hins : Measurable ins := measurable_const.prodMk measurable_id
  change MeasurableSet (ins ⁻¹' ((fun x ↦ modRetCocycle hN C α x.1 x.2) ⁻¹' B))
  exact hins (measurable_modRet hN C α hB)

/-- **`L^2` Membership of `modRetCocycle` on `C.fundDom` (`12 ≤ N`)**: for every pair
`p : ArchProd F₀ N × ArchProd F₀ N`, `modRetCocycle ... p` belongs to
`MemLp · 2 (μ.restrict C.fundDom)` (`\label{thm:gs-ccm-lp}`). -/
theorem memLp_modRet {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (p : ArchProd F₀ N × ArchProd F₀ N) :
    MemLp (modRetCocycle (le_trans (by norm_num : 5 ≤ 12) hN) C α p) 2
      (μ.restrict C.fundDom) := by
  have hΩ : IsCompact ({p.1, p.2} : Set (ArchProd F₀ N)) :=
    (isCompact_singleton (x := p.2)).insert p.1
  obtain ⟨B, _, hub⟩ := modRetCocycle_linear (le_trans (by norm_num : 5 ≤ 12) hN) C α hΩ
  have hf_meas := measurable_modRet_pair (le_trans (by norm_num : 5 ≤ 12) hN) C α p
  have hp1 : p.1 ∈ ({p.1, p.2} : Set (ArchProd F₀ N)) := Set.mem_insert p.1 _
  have hp2 : p.2 ∈ ({p.1, p.2} : Set (ArchProd F₀ N)) :=
    Set.mem_insert_of_mem p.1 (Set.mem_singleton p.2)
  exact memLp_of_linear_archEnv hN μ C hf_meas fun q hq ↦ hub hp1 hp2 hq

/-- Induced `L^2(C.fundDom)` Eckmann–Shapiro `2`-cocycle class on `ArchProd F₀ N` (`12 ≤ N`)
(`\label{thm:gs-ccm-lp}`). -/
@[expose]
def shapiroCocycle {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (p : ArchProd F₀ N × ArchProd F₀ N) :
    Lp ℝ 2 (μ.restrict C.fundDom) :=
  (memLp_modRet hN μ C α p).toLp
    (modRetCocycle (le_trans (by norm_num : 5 ≤ 12) hN) C α p)

/-- **Uniform `L^2` Norm Bound on Compact Sets (`12 ≤ N`)**: `‖shapiroCocycle ... (g₁, g₂)‖` is
uniformly bounded across `(g₁, g₂) ∈ Ω ×ˢ Ω` for every compact `Ω ⊆ ArchProd F₀ N`
(`\label{thm:gs-ccm-lp}`). -/
theorem bound_shapiroCocycle {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    {Ω : Set (ArchProd F₀ N)} (hΩ : IsCompact Ω) :
    ∃ M_Ω : ℝ, 0 ≤ M_Ω ∧
      ∀ {g₁ g₂ : ArchProd F₀ N}, g₁ ∈ Ω → g₂ ∈ Ω →
        ‖shapiroCocycle hN μ C α (g₁, g₂)‖ ≤ M_Ω := by
  obtain ⟨B_Ω, _, hub⟩ :=
    modRetCocycle_linear (le_trans (by norm_num : 5 ≤ 12) hN) C α hΩ
  let I_mom : ℝ≥0∞ := ∫⁻ q in C.fundDom, fourthArch q ∂μ
  have hI_lt : I_mom < ⊤ := moment_cong_fund hN μ C
  let E_max : ℝ≥0∞ := (ENNReal.ofReal (B_Ω ^ 2) * I_mom) ^ (1 / (2 : ℝ))
  have hE_lt : E_max < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_lt).ne
  refine ⟨E_max.toReal, ENNReal.toReal_nonneg, fun {g₁ g₂} hg₁ hg₂ ↦ ?_⟩
  have hf_meas :=
    measurable_modRet_pair (le_trans (by norm_num : 5 ≤ 12) hN) C α (g₁, g₂)
  have hnorm_eq : ‖shapiroCocycle hN μ C α (g₁, g₂)‖ =
      (eLpNorm (modRetCocycle (le_trans (by norm_num : 5 ≤ 12) hN) C α (g₁, g₂)) 2
        (μ.restrict C.fundDom)).toReal :=
    Lp.norm_toLp _ _
  rw [hnorm_eq]
  exact ENNReal.toReal_mono hE_lt.ne
    (eLpNorm_le_of_linear_archEnv μ C hf_meas fun q hq ↦ hub hg₁ hg₂ hq)

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `retElem`, `actDom`, `modRetCocycle`, and `shapiroCocycle` on the
zero normalized cocycle (`\label{prop:gs-ccm-ground}`). -/
theorem ground_cusp_moderate :
    let _ : MeasurableSpace (ArchProd ℚ 12) := borel (ArchProd ℚ 12)
    have _ : BorelSpace (ArchProd ℚ 12) := ⟨rfl⟩
    let _ : Fact (NormCocycle (congElem ℚ 12) (fun _ ↦ (0 : ℝ))) :=
      ⟨⟨isCocycle_zero (congElem ℚ 12), rfl⟩⟩
    let C := congCover ℚ (by omega : 5 ≤ 12)
    actDom C 1 1 ∈ C.fundDom ∧
      ∃ M : ℝ, 0 ≤ M ∧
        ‖shapiroCocycle (by omega : 12 ≤ 12) (Measure.haar : Measure (ArchProd ℚ 12)) C
          (fun _ ↦ (0 : ℝ)) (1, 1)‖ ≤ M := by
  let _ : MeasurableSpace (ArchProd ℚ 12) := borel (ArchProd ℚ 12)
  have _ : BorelSpace (ArchProd ℚ 12) := ⟨rfl⟩
  let _ : Fact (NormCocycle (congElem ℚ 12) (fun _ ↦ (0 : ℝ))) :=
    ⟨⟨isCocycle_zero (congElem ℚ 12), rfl⟩⟩
  let C := congCover ℚ (by omega : 5 ≤ 12)
  obtain ⟨M, hM_nn, hM_le⟩ :=
    bound_shapiroCocycle (by omega : 12 ≤ 12) (Measure.haar : Measure (ArchProd ℚ 12)) C
      (fun _ ↦ (0 : ℝ)) (isCompact_singleton (x := (1 : ArchProd ℚ 12)))
  exact ⟨actDom_mem C 1 1, M, hM_nn, hM_le (Set.mem_singleton 1) (Set.mem_singleton 1)⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate

end
