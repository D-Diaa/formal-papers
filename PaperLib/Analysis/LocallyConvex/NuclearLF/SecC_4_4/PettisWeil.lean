/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisIntegral
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.QuasiComplete
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.WeilFormula
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.WeilFormulaL1

/-!
# Weil's Integral Formula for Pettis Integrals in Locally Convex Spaces

This module establishes Weil's integral formula for functions `f : G → E` valued in a Hausdorff
locally convex topological vector space `E` over `𝕜` (`[RCLike 𝕜]`, covering both `ℝ` and `ℂ`),
defined on a locally compact, Hausdorff, second-countable topological group `G` with a closed
subgroup `H ≤ G` and a Weil quotient measure `ν` on `G ⧸ H`.

## Main definitions

* `MeasureTheory.pettisQuotientAvg`: left-coset Pettis averaging operator
  `q ↦ pettisIntegral 𝕜 (fun h : H ↦ f (q.out * h)) μH` on `G ⧸ H`.

## Main results

* `MeasureTheory.pettisQuotientAvg_mk` and `MeasureTheory.existsUnique_descent_pettisIntegral`:
  when every fiber `h ↦ f (x * h)` has a Pettis integral in a `T1` locally convex space `E`,
  left-invariance of `μH` and Hahn–Banach separation imply that
  `x ↦ pettisIntegral 𝕜 (fun h : H ↦ f (x * h)) μH` is constant on left `H`-cosets and descends
  uniquely to `pettisQuotientAvg 𝕜 μH f : G ⧸ H → E`.
* `MeasureTheory.IsWeilQuotientMeasure.isWeaklyIntegrable_pettisQuotientAvg`,
  `MeasureTheory.IsWeilQuotientMeasure.weakIntegral_pettisQuotientAvg_eq`,
  `MeasureTheory.IsWeilQuotientMeasure.weakIntegral_weil_pettis`, and
  `MeasureTheory.IsWeilQuotientMeasure.weakIntegral_weil_pettis_of_locallyConvexSpace`:
  Pettis–Weil's integral formula in `(E')*` for weakly `μG`-integrable functions whose `H`-fibers
  have Pettis integrals in `E`.
* `MeasureTheory.IsWeilQuotientMeasure.isWeaklyIntegrable_of_quotientAvgLIntegral_lt_top`
  and `MeasureTheory.IsWeilQuotientMeasure.weakIntegral_weil_pettis_of_lintegral_lt_top`:
  Pettis–Weil's integral formula deducing weak `μG`-integrability from the Tonelli–Weil `L¹`
  criterion on scalar pairings `φ ∘ f`.
* `MeasureTheory.IsWeilQuotientMeasure.hasPettisIntegral_pettisQuotientAvg` and
  `MeasureTheory.IsWeilQuotientMeasure.pettisIntegral_pettisQuotientAvg_eq`: equality in `E`
  whenever `f` has a Pettis integral in `E`.
* `MeasureTheory.HasCompactSupport.pettisQuotientAvg`,
  `MeasureTheory.Continuous.pettisQuotientAvg_of_hasCompactSupport`, and
  `MeasureTheory.IsWeilQuotientMeasure.pettisIntegral_weil_of_hasCompactSupport`: continuity,
  compact support, and Pettis–Weil's integral formula in `E` for compactly supported continuous
  functions `f : G → E` into a Hausdorff quasi-complete locally convex space `E`.
* `MeasureTheory.weakIntegral_weil_pettis_quotientRadonMeasure`,
  `MeasureTheory.pettisIntegral_weil_quotientRadonMeasure_of_hasCompactSupport`, and
  `MeasureTheory.pettisIntegral_weil_of_commGroup_hasCompactSupport`: specializations to the
  canonical `quotientRadonMeasure` and to commutative locally compact second-countable groups.

## Source correspondence

Corresponds to the Pettis-valued Weil integral formula (Theorem C.4.4.5) and its compact-support
quasi-complete and canonical quotient-Haar specializations in Section C.4.4.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Pointwise ENNReal

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Pettis coset averaging and unique descent to `G ⧸ H` -/

/-- Left-coset Pettis averaging operator `q ↦ pettisIntegral 𝕜 (fun h : H ↦ f (q.out * h)) μH`
on the homogeneous space `G ⧸ H`. -/
noncomputable def pettisQuotientAvg (𝕜 : Type*) [RCLike 𝕜] {G E : Type*} [Group G]
    {H : Subgroup G} [MeasurableSpace H] (μH : Measure H)
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : G → E) (q : G ⧸ H) : E :=
  pettisIntegral 𝕜 (fun h : H ↦ f (q.out * (h : G))) μH

section PettisQuotientAvg

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Definitional formula for `MeasureTheory.pettisQuotientAvg`. -/
lemma pettisQuotientAvg_def {H : Subgroup G} [MeasurableSpace H] (μH : Measure H)
    (f : G → E) (q : G ⧸ H) :
    pettisQuotientAvg 𝕜 μH f q = pettisIntegral 𝕜 (fun h : H ↦ f (q.out * (h : G))) μH := rfl

/-- Scalar evaluation of `pettisQuotientAvg 𝕜 μH f q` against `φ : StrongDual 𝕜 E` recovers the
scalar coset average `quotientAvg μH (fun x ↦ φ (f x)) q`. -/
theorem apply_pettisQuotientAvg {H : Subgroup G} [MeasurableSpace H] {μH : Measure H}
    {f : G → E} {q : G ⧸ H} (hq : HasPettisIntegral 𝕜 (fun h : H ↦ f (q.out * (h : G))) μH)
    (φ : StrongDual 𝕜 E) :
    φ (pettisQuotientAvg 𝕜 μH f q) = quotientAvg μH (fun x ↦ φ (f x)) q :=
  apply_pettisIntegral hq φ

/-- For a left-invariant measure `μH` on `H`, shifting the basepoint `x₀ : G` on the right by
`h' : H` leaves every scalar pairing `φ (pettisIntegral 𝕜 (fun h : H ↦ f (x * h)) μH)`
unchanged. -/
theorem apply_pettisIntegral_mul_subgroup_mul_right {H : Subgroup G} [MeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant] {f : G → E}
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH)
    (x₀ : G) (h' : H) (φ : StrongDual 𝕜 E) :
    φ (pettisIntegral 𝕜 (fun h : H ↦ f ((x₀ * (h' : G)) * (h : G))) μH) =
      φ (pettisIntegral 𝕜 (fun h : H ↦ f (x₀ * (h : G))) μH) := by
  rw [apply_pettisIntegral (hxf (x₀ * (h' : G))) φ, apply_pettisIntegral (hxf x₀) φ]
  have hEq : (fun h : H ↦ φ (f ((x₀ * (h' : G)) * (h : G)))) =
      fun h : H ↦ φ (f (x₀ * ((h' * h : H) : G))) := by
    ext h
    simp [mul_assoc]
  rw [hEq]
  exact integral_mul_left_eq_self (fun h : H ↦ φ (f (x₀ * (h : G)))) h'

/-- Under `[SeparatingDual 𝕜 E]` and left-invariance of `μH`, the fiber Pettis integral
`x ↦ pettisIntegral 𝕜 (fun h : H ↦ f (x * h)) μH` is constant on left `H`-cosets. -/
theorem pettisIntegral_mul_subgroup_mul_right [SeparatingDual 𝕜 E] {H : Subgroup G}
    [MeasurableSpace H] [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant] {f : G → E}
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) (x₀ : G) (h' : H) :
    pettisIntegral 𝕜 (fun h : H ↦ f ((x₀ * (h' : G)) * (h : G))) μH =
      pettisIntegral 𝕜 (fun h : H ↦ f (x₀ * (h : G))) μH :=
  SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦
    apply_pettisIntegral_mul_subgroup_mul_right hxf x₀ h' φ

/-- Coset evaluation of `pettisQuotientAvg`: under `[SeparatingDual 𝕜 E]` and left-invariance of
`μH`, `pettisQuotientAvg 𝕜 μH f (x : G ⧸ H) = pettisIntegral 𝕜 (fun h : H ↦ f (x * h)) μH` for
every `x : G`. -/
theorem pettisQuotientAvg_mk [SeparatingDual 𝕜 E] {H : Subgroup G} [MeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant] {f : G → E}
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) (x : G) :
    pettisQuotientAvg 𝕜 μH f (x : G ⧸ H) =
      pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH := by
  have hrel : (QuotientGroup.mk x : G ⧸ H).out⁻¹ * x ∈ H := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' (QuotientGroup.mk x)
  let h₀ : H := ⟨(QuotientGroup.mk x : G ⧸ H).out⁻¹ * x, hrel⟩
  have hx : (QuotientGroup.mk x : G ⧸ H).out * (h₀ : G) = x := mul_inv_cancel_left _ x
  have hshift := pettisIntegral_mul_subgroup_mul_right hxf (QuotientGroup.mk x : G ⧸ H).out h₀
  rw [hx] at hshift
  exact hshift.symm

/-- Unique descent of fiber Pettis integrals to `G ⧸ H`: under `[SeparatingDual 𝕜 E]` and
left-invariance of `μH`, there is a unique function `fH : G ⧸ H → E` satisfying
`fH (x : G ⧸ H) = pettisIntegral 𝕜 (fun h : H ↦ f (x * h)) μH` for every `x : G`. -/
theorem existsUnique_descent_pettisIntegral [SeparatingDual 𝕜 E] {H : Subgroup G}
    [MeasurableSpace H] [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant] {f : G → E}
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    ∃! fH : G ⧸ H → E, ∀ x : G,
      fH (x : G ⧸ H) = pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH := by
  refine ⟨pettisQuotientAvg 𝕜 μH f, pettisQuotientAvg_mk hxf, fun g hg ↦ ?_⟩
  ext q
  induction q using QuotientGroup.induction_on with
  | H x => rw [hg x, pettisQuotientAvg_mk hxf x]

/-- Unique descent of fiber Pettis integrals to `G ⧸ H` in any `T1` locally convex space over `𝕜`
(via Hahn–Banach point separation). -/
theorem existsUnique_descent_pettisIntegral_of_locallyConvexSpace [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    {μH : Measure H} [μH.IsMulLeftInvariant] {f : G → E}
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    ∃! fH : G ⧸ H → E, ∀ x : G,
      fH (x : G ⧸ H) = pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  exact existsUnique_descent_pettisIntegral hxf

/-- Left-translation equivariance of `pettisQuotientAvg`:
`pettisQuotientAvg 𝕜 μH (fun y ↦ f (g * y)) q = pettisQuotientAvg 𝕜 μH f (g • q)`. -/
theorem pettisQuotientAvg_left_translate [SeparatingDual 𝕜 E] {H : Subgroup G} [MeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant] {f : G → E}
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) (g : G) (q : G ⧸ H) :
    pettisQuotientAvg 𝕜 μH (fun y ↦ f (g * y)) q = pettisQuotientAvg 𝕜 μH f (g • q) := by
  have hgf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (g * (x * (h : G)))) μH := fun x ↦ by
    have hEq : (fun h : H ↦ f (g * (x * (h : G)))) = fun h : H ↦ f ((g * x) * (h : G)) := by
      ext h
      rw [mul_assoc]
    rw [hEq]
    exact hxf (g * x)
  induction q using QuotientGroup.induction_on with
  | H x =>
    change pettisQuotientAvg 𝕜 μH (fun y ↦ f (g * y)) (x : G ⧸ H) =
      pettisQuotientAvg 𝕜 μH f ((g * x : G) : G ⧸ H)
    rw [pettisQuotientAvg_mk hgf x, pettisQuotientAvg_mk hxf (g * x)]
    congr 1 with h
    rw [mul_assoc]

/-- The Pettis coset average of the zero function is `0` under `[SeparatingDual 𝕜 E]`. -/
@[simp]
lemma pettisQuotientAvg_zero [SeparatingDual 𝕜 E] {H : Subgroup G} [MeasurableSpace H]
    (μH : Measure H) : pettisQuotientAvg 𝕜 μH (0 : G → E) = 0 := by
  ext q
  exact pettisIntegral_zero

/-- Pointwise additivity of `pettisQuotientAvg` under `[SeparatingDual 𝕜 E]`. -/
lemma pettisQuotientAvg_add [SeparatingDual 𝕜 E] {H : Subgroup G} [MeasurableSpace H]
    {μH : Measure H} {f g : G → E} (q : G ⧸ H)
    (hf : HasPettisIntegral 𝕜 (fun h : H ↦ f (q.out * (h : G))) μH)
    (hg : HasPettisIntegral 𝕜 (fun h : H ↦ g (q.out * (h : G))) μH) :
    pettisQuotientAvg 𝕜 μH (f + g) q =
      pettisQuotientAvg 𝕜 μH f q + pettisQuotientAvg 𝕜 μH g q :=
  pettisIntegral_add hf hg

/-- Pointwise scalar homogeneity of `pettisQuotientAvg` under `[SeparatingDual 𝕜 E]`. -/
lemma pettisQuotientAvg_const_smul [SeparatingDual 𝕜 E] {H : Subgroup G} [MeasurableSpace H]
    {μH : Measure H} {f : G → E} (q : G ⧸ H)
    (hf : HasPettisIntegral 𝕜 (fun h : H ↦ f (q.out * (h : G))) μH) (c : 𝕜) :
    pettisQuotientAvg 𝕜 μH (fun x ↦ c • f x) q = c • pettisQuotientAvg 𝕜 μH f q :=
  pettisIntegral_const_smul hf c

/-- Continuous linear maps commute with `pettisQuotientAvg` under `[SeparatingDual 𝕜 F]`. -/
theorem _root_.ContinuousLinearMap.map_pettisQuotientAvg [SeparatingDual 𝕜 F] {H : Subgroup G}
    [MeasurableSpace H] {μH : Measure H} (L : E →L[𝕜] F) {f : G → E} (q : G ⧸ H)
    (hf : HasPettisIntegral 𝕜 (fun h : H ↦ f (q.out * (h : G))) μH) :
    L (pettisQuotientAvg 𝕜 μH f q) = pettisQuotientAvg 𝕜 μH (fun x ↦ L (f x)) q :=
  map_pettisIntegral L hf

/-- On a Banach space `B` over `𝕜`, `pettisQuotientAvg` coincides with the Bochner coset average
`quotientAvg` whenever the fiber is Bochner integrable. -/
theorem pettisQuotientAvg_eq_quotientAvg {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedSpace ℝ B] [CompleteSpace B] {H : Subgroup G} [MeasurableSpace H] {μH : Measure H}
    {f : G → B} {q : G ⧸ H} (hf : Integrable (fun h : H ↦ f (q.out * (h : G))) μH) :
    pettisQuotientAvg 𝕜 μH f q = quotientAvg μH f q :=
  pettisIntegral_eq_integral hf

end PettisQuotientAvg

/-! ### Weil's integral formula for Pettis integrals in `(E')*` and `E` -/

section PettisWeil

variable {𝕜 G E : Type*} [RCLike 𝕜]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μG : Measure G} [μG.IsHaarMeasure]
  {H : Subgroup G} [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
  {μH : Measure H} [μH.IsHaarMeasure]
  [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- First part of Pettis–Weil's integral formula: if `f : G → E` is weakly `μG`-integrable and
every fiber `h ↦ f (x * h)` has a Pettis integral in `E`, then the descended function
`pettisQuotientAvg 𝕜 μH f : G ⧸ H → E` is weakly `ν`-integrable. -/
theorem IsWeilQuotientMeasure.isWeaklyIntegrable_pettisQuotientAvg {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E} (hf : IsWeaklyIntegrable 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    IsWeaklyIntegrable 𝕜 (pettisQuotientAvg 𝕜 μH f) ν := fun φ ↦ by
  have hEq : (fun q ↦ φ (pettisQuotientAvg 𝕜 μH f q)) = quotientAvg μH (fun x ↦ φ (f x)) :=
    funext fun q ↦ apply_pettisQuotientAvg (hxf q.out) φ
  rw [hEq]
  exact hν.integrable_quotientAvg (hf φ)

/-- Second part of Pettis–Weil's integral formula: under weak `μG`-integrability of `f` and
fiberwise Pettis integrability in `E`, the weak integrals of `f` over `(G, μG)` and of
`pettisQuotientAvg 𝕜 μH f` over `(G ⧸ H, ν)` agree as elements of `(E')*`. -/
theorem IsWeilQuotientMeasure.weakIntegral_pettisQuotientAvg_eq {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E} (hf : IsWeaklyIntegrable 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    weakIntegral 𝕜 f μG = weakIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν := by
  ext φ
  rw [weakIntegral_apply hf,
    weakIntegral_apply (hν.isWeaklyIntegrable_pettisQuotientAvg hf hxf)]
  have hEq : (fun q ↦ φ (pettisQuotientAvg 𝕜 μH f q)) = quotientAvg μH (fun x ↦ φ (f x)) :=
    funext fun q ↦ apply_pettisQuotientAvg (hxf q.out) φ
  rw [hEq]
  exact (hν.integral_quotientAvg_eq_integral (hf φ)).symm

/-- **Pettis–Weil's integral formula** under `[SeparatingDual 𝕜 E]`: for a weakly `μG`-integrable
function `f : G → E` whose `H`-fibers `h ↦ f (x * h)` have Pettis integrals in `E` for every
`x ∈ G`:
1. `x ↦ pettisIntegral 𝕜 (fun h : H ↦ f (x * h)) μH` descends to `pettisQuotientAvg 𝕜 μH f` on
   `G ⧸ H`, which is weakly `ν`-integrable, and
2. `weakIntegral 𝕜 f μG = weakIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν` in `(E')*`. -/
theorem IsWeilQuotientMeasure.weakIntegral_weil_pettis [SeparatingDual 𝕜 E]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E}
    (hf : IsWeaklyIntegrable 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    (∀ x : G, pettisQuotientAvg 𝕜 μH f (x : G ⧸ H) =
        pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) ∧
      IsWeaklyIntegrable 𝕜 (pettisQuotientAvg 𝕜 μH f) ν ∧
      weakIntegral 𝕜 f μG = weakIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν :=
  ⟨pettisQuotientAvg_mk hxf, hν.isWeaklyIntegrable_pettisQuotientAvg hf hxf,
    hν.weakIntegral_pettisQuotientAvg_eq hf hxf⟩

/-- **Pettis–Weil's integral formula** in any `T1` locally convex space `E` over `𝕜` (`[RCLike 𝕜]`):
combines Hahn–Banach descent to `G ⧸ H`, weak `ν`-integrability of `pettisQuotientAvg 𝕜 μH f`, and
the identity of weak integrals in `(E')*`. -/
theorem IsWeilQuotientMeasure.weakIntegral_weil_pettis_of_locallyConvexSpace [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E} (hf : IsWeaklyIntegrable 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    (∀ x : G, pettisQuotientAvg 𝕜 μH f (x : G ⧸ H) =
        pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) ∧
      IsWeaklyIntegrable 𝕜 (pettisQuotientAvg 𝕜 μH f) ν ∧
      weakIntegral 𝕜 f μG = weakIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  exact hν.weakIntegral_weil_pettis hf hxf

/-- Weak `μG`-integrability criterion via Tonelli–Weil: `f : G → E` is weakly `μG`-integrable
whenever every scalar pairing `φ ∘ f` is `AEStronglyMeasurable` for `μG` and has finite iterated
quotient `L¹`-norm `∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖φ (f x)‖ₑ) q ∂ν < ⊤`. -/
theorem IsWeilQuotientMeasure.isWeaklyIntegrable_of_quotientAvgLIntegral_lt_top
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E}
    (hmeas : ∀ φ : StrongDual 𝕜 E, AEStronglyMeasurable (fun x ↦ φ (f x)) μG)
    (hfin : ∀ φ : StrongDual 𝕜 E,
      ∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖φ (f x)‖ₑ) q ∂ν < ⊤) :
    IsWeaklyIntegrable 𝕜 f μG := fun φ ↦
  (hν.integrable_iff_lintegral_quotientAvgLIntegral_lt_top (hmeas φ)).mpr (hfin φ)

/-- Pettis–Weil's integral formula deducing weak `μG`-integrability from the Tonelli–Weil
iterated-norm finiteness condition on scalar pairings `φ ∘ f`. -/
theorem IsWeilQuotientMeasure.weakIntegral_weil_pettis_of_lintegral_lt_top [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E}
    (hmeas : ∀ φ : StrongDual 𝕜 E, AEStronglyMeasurable (fun x ↦ φ (f x)) μG)
    (hfin : ∀ φ : StrongDual 𝕜 E,
      ∫⁻ q, quotientAvgLIntegral μH (fun x ↦ ‖φ (f x)‖ₑ) q ∂ν < ⊤)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    IsWeaklyIntegrable 𝕜 f μG ∧
      (∀ x : G, pettisQuotientAvg 𝕜 μH f (x : G ⧸ H) =
        pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) ∧
      IsWeaklyIntegrable 𝕜 (pettisQuotientAvg 𝕜 μH f) ν ∧
      weakIntegral 𝕜 f μG = weakIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν := by
  have hf : IsWeaklyIntegrable 𝕜 f μG :=
    hν.isWeaklyIntegrable_of_quotientAvgLIntegral_lt_top hmeas hfin
  exact ⟨hf, hν.weakIntegral_weil_pettis_of_locallyConvexSpace hf hxf⟩

/-- If `f : G → E` has a Pettis integral in `E` with respect to `μG` and every `H`-fiber has a
Pettis integral in `E`, then `pettisQuotientAvg 𝕜 μH f` has a Pettis integral in `E` with respect
to `ν`. -/
theorem IsWeilQuotientMeasure.hasPettisIntegral_pettisQuotientAvg {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E} (hf : HasPettisIntegral 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    HasPettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν := by
  rw [hasPettisIntegral_iff_mem_range_evalDual]
  refine ⟨hν.isWeaklyIntegrable_pettisQuotientAvg hf.1 hxf, pettisIntegral 𝕜 f μG, ?_⟩
  rw [evalDual_pettisIntegral hf, hν.weakIntegral_pettisQuotientAvg_eq hf.1 hxf]

/-- Equality in `E` for Pettis–Weil's integral formula under `[SeparatingDual 𝕜 E]`:
`pettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν = pettisIntegral 𝕜 f μG`. -/
theorem IsWeilQuotientMeasure.pettisIntegral_pettisQuotientAvg_eq [SeparatingDual 𝕜 E]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E}
    (hf : HasPettisIntegral 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    pettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν = pettisIntegral 𝕜 f μG :=
  evalDual_injective 𝕜 E <| by
    rw [evalDual_pettisIntegral (hν.hasPettisIntegral_pettisQuotientAvg hf hxf),
      evalDual_pettisIntegral hf, hν.weakIntegral_pettisQuotientAvg_eq hf.1 hxf]

/-- Equality in `E` for Pettis–Weil's integral formula in any `T1` locally convex space `E`. -/
theorem IsWeilQuotientMeasure.pettisIntegral_pettisQuotientAvg_eq_of_locallyConvexSpace
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] {ν : Measure (G ⧸ H)}
    (hν : IsWeilQuotientMeasure μG μH ν) {f : G → E} (hf : HasPettisIntegral 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    pettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν = pettisIntegral 𝕜 f μG := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  exact hν.pettisIntegral_pettisQuotientAvg_eq hf hxf

end PettisWeil

/-! ### Compactly supported continuous functions into quasi-complete spaces -/

section CompactSupportPettisWeil

/-- Compact support of `pettisQuotientAvg 𝕜 μH f` whenever `f : G → E` has compact support. -/
theorem HasCompactSupport.pettisQuotientAvg {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} [IsClosed (H : Set G)] [MeasurableSpace H] (μH : Measure H)
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E]
    {f : G → E} (hsupp : HasCompactSupport f) :
    HasCompactSupport (pettisQuotientAvg 𝕜 μH f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hsupp.image (continuous_coinduced_rng : Continuous ((↑) : G → G ⧸ H))) ?_
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H x =>
    by_contra hx
    apply hq
    have hzero : ∀ y : G, (y : G ⧸ H) = (x : G ⧸ H) → ∀ h : H, f (y * (h : G)) = 0 := by
      intro y hy h
      by_contra hne
      have hmk : ((y * (h : G) : G) : G ⧸ H) = (x : G ⧸ H) := by
        rw [← hy, QuotientGroup.eq]
        simp [h.2]
      exact hx ⟨y * (h : G), subset_tsupport f hne, hmk⟩
    have hfun : (fun h : H ↦ f ((QuotientGroup.mk x : G ⧸ H).out * (h : G))) = 0 :=
      funext fun h ↦ hzero _ (QuotientGroup.out_eq' (QuotientGroup.mk x)) h
    rw [pettisQuotientAvg_def, hfun, pettisIntegral_zero]

/-- Continuity of `pettisQuotientAvg 𝕜 μH f` for continuous compactly supported `f : G → E` valued
in a Hausdorff quasi-complete locally convex space `E`. -/
theorem Continuous.pettisQuotientAvg_of_hasCompactSupport {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Subgroup G} [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μH]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]
    {f : G → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    Continuous (pettisQuotientAvg 𝕜 μH f) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  have hclosed : IsClosed (H : Set G) := ‹IsClosed (H : Set G)›
  have hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH := fun x ↦ by
    have hcont_fib : Continuous (fun h : H ↦ f (x * (h : G))) :=
      hf.comp (continuous_const.mul continuous_subtype_val)
    have hsupp_fib : HasCompactSupport (fun h : H ↦ f (x * (h : G))) :=
      hsupp.comp_isClosedEmbedding <|
        (Homeomorph.mulLeft x).isClosedEmbedding.comp hclosed.isClosedEmbedding_subtypeVal
    exact hcont_fib.hasPettisIntegral_of_hasCompactSupport hsupp_fib
  rw [(QuotientGroup.isQuotientMap_mk H).continuous_iff]
  have hcomp : (pettisQuotientAvg 𝕜 μH f ∘ ((↑) : G → G ⧸ H)) =
      fun x ↦ pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH :=
    funext fun x ↦ pettisQuotientAvg_mk hxf x
  rw [hcomp, continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  let L : Set H := ((↑) : H → G) ⁻¹' (K⁻¹ * tsupport f)
  have hL_comp : IsCompact L :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (hK_comp.inv.mul hsupp)
  have hcontOn : ContinuousOn (fun x ↦ pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) K := by
    refine continuousOn_pettisIntegral_of_compact_support hL_comp ?_ ?_
    · exact (hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).continuousOn
    · intro x hxK h hhL
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply hhL
      change (h : G) ∈ K⁻¹ * tsupport f
      exact ⟨x⁻¹, Set.inv_mem_inv.mpr hxK, x * (h : G), hmem, inv_mul_cancel_left x (h : G)⟩
  exact hcontOn.continuousAt hK_nhds

/-- Full Pettis–Weil theorem for compactly supported continuous functions `f : G → E` into a
Hausdorff quasi-complete locally convex space `E`: `f`, every `H`-fiber, and the continuous
compactly supported coset average `pettisQuotientAvg 𝕜 μH f` all have Pettis integrals in `E`, and
`pettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν = pettisIntegral 𝕜 f μG` in `E`. -/
theorem IsWeilQuotientMeasure.pettisIntegral_weil_of_hasCompactSupport {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μG : Measure G} [μG.IsHaarMeasure]
    {H : Subgroup G} [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
    {μH : Measure H} [μH.IsHaarMeasure]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]
    {f : G → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    HasPettisIntegral 𝕜 f μG ∧
      (∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) ∧
      Continuous (pettisQuotientAvg 𝕜 μH f) ∧
      HasCompactSupport (pettisQuotientAvg 𝕜 μH f) ∧
      HasPettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν ∧
      pettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν = pettisIntegral 𝕜 f μG := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  have hclosed : IsClosed (H : Set G) := ‹IsClosed (H : Set G)›
  have hf_pettis : HasPettisIntegral 𝕜 f μG := hf.hasPettisIntegral_of_hasCompactSupport hsupp
  have hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH := fun x ↦ by
    have hcont_fib : Continuous (fun h : H ↦ f (x * (h : G))) :=
      hf.comp (continuous_const.mul continuous_subtype_val)
    have hsupp_fib : HasCompactSupport (fun h : H ↦ f (x * (h : G))) :=
      hsupp.comp_isClosedEmbedding <|
        (Homeomorph.mulLeft x).isClosedEmbedding.comp hclosed.isClosedEmbedding_subtypeVal
    exact hcont_fib.hasPettisIntegral_of_hasCompactSupport hsupp_fib
  exact ⟨hf_pettis, hxf, hf.pettisQuotientAvg_of_hasCompactSupport μH hsupp,
    hsupp.pettisQuotientAvg μH,
    hν.hasPettisIntegral_pettisQuotientAvg hf_pettis hxf,
    hν.pettisIntegral_pettisQuotientAvg_eq hf_pettis hxf⟩

end CompactSupportPettisWeil

/-! ### Canonical `quotientRadonMeasure` and commutative-group specializations -/

section CanonicalSpecializations

/-- Pettis–Weil's integral formula specialized to the canonical quotient Radon measure
`quotientRadonMeasure μG μH hmod` in any `T1` locally convex space `E`. -/
theorem weakIntegral_weil_pettis_quotientRadonMeasure {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    {H : Subgroup G} [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h)
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E]
    {f : G → E} (hf : IsWeaklyIntegrable 𝕜 f μG)
    (hxf : ∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) :
    (∀ x : G, pettisQuotientAvg 𝕜 μH f (x : G ⧸ H) =
        pettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) ∧
      IsWeaklyIntegrable 𝕜 (pettisQuotientAvg 𝕜 μH f) (quotientRadonMeasure μG μH hmod) ∧
      weakIntegral 𝕜 f μG =
        weakIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) (quotientRadonMeasure μG μH hmod) :=
  IsWeilQuotientMeasure.weakIntegral_weil_pettis_of_locallyConvexSpace
    (isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod) hf hxf

/-- Pettis–Weil's integral formula in `E` for compactly supported continuous functions against
the canonical quotient Radon measure `quotientRadonMeasure μG μH hmod`. -/
theorem pettisIntegral_weil_quotientRadonMeasure_of_hasCompactSupport {𝕜 G E : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    {H : Subgroup G} [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h)
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]
    {f : G → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    HasPettisIntegral 𝕜 f μG ∧
      (∀ x : G, HasPettisIntegral 𝕜 (fun h : H ↦ f (x * (h : G))) μH) ∧
      Continuous (pettisQuotientAvg 𝕜 μH f) ∧
      HasCompactSupport (pettisQuotientAvg 𝕜 μH f) ∧
      HasPettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) (quotientRadonMeasure μG μH hmod) ∧
      pettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) (quotientRadonMeasure μG μH hmod) =
        pettisIntegral 𝕜 f μG :=
  (isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod).pettisIntegral_weil_of_hasCompactSupport
    hf hsupp

/-- Commutative-group specialization of Pettis–Weil's integral formula: for any locally compact,
Hausdorff, second-countable abelian group `G` and closed subgroup `H ≤ G`, modular compatibility
holds automatically and `quotientRadonMeasure` is a left Haar measure on `G ⧸ H` satisfying
Pettis–Weil's formula in `E` for all continuous compactly supported `f : G → E`. -/
theorem pettisIntegral_weil_of_commGroup_hasCompactSupport {𝕜 G E : Type*} [RCLike 𝕜]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    {H : Subgroup G} [IsClosed (H : Set G)] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℝ E] [T2Space E]
    {f : G → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ ν : Measure (G ⧸ H),
      ν.IsHaarMeasure ∧
      IsWeilQuotientMeasure μG μH ν ∧
      HasPettisIntegral 𝕜 f μG ∧
      HasPettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν ∧
      pettisIntegral 𝕜 (pettisQuotientAvg 𝕜 μH f) ν = pettisIntegral 𝕜 f μG := by
  have hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h :=
    modularCharacter_eq_of_commGroup H
  let ν : Measure (G ⧸ H) := quotientRadonMeasure μG μH hmod
  have hweil := isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod
  have hmain := hweil.pettisIntegral_weil_of_hasCompactSupport (𝕜 := 𝕜) hf hsupp
  exact ⟨ν, isHaarMeasure_quotientRadonMeasure μG μH hmod, hweil, hmain.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2⟩

end CanonicalSpecializations

end MeasureTheory
