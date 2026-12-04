/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_2.AdeleRestrictedProduct
public import PaperLib.Analysis.LocallyConvex.FinestTopology
public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_2.LocallyProfinite
public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_2.NonArchimedeanFields
public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_2.SeqUniformAction

import Mathlib.NumberTheory.NumberField.Basic

/-!
# Local Schwartz--Bruhat Functions on Nonarchimedean Local Fields and Restricted Products

This module assembles the locally convex topological vector space theory and smooth compact-group
representation theory of local Schwartz--Bruhat spaces on nonarchimedean local fields $F_v$ and
away-from-$S$ restricted adelic products $\mathbb{A}_{F, f}^S = \prod'_{v \notin S} (F_v,
\mathcal{O}_{F_v})$ under standard Lean axioms:

1. **Step-space Euclidean topology and Bruhat equivalence**:
   - Identification of `TauCeti.finestLocallyConvexTopology` on each compact-open step space
     `localSchwartzStep K₁ K₂` with the Euclidean product topology on $K_2 / (K_1 \cap K_2) \to
     \mathbb{C}$ (`localSchwartzStep_finest_eq_induced_quotientFun`).
   - Equivalence of Bruhat test functions $\mathcal{D}(G)$ with `TauCeti.localSchwartz G` on
     locally profinite additive groups, nonarchimedean local fields $K$, local unit groups
     $K^\times$, and restricted products `adelesAway F S`
     (`isBruhatSmooth_multiplicative_iff_mem_localSchwartz`,
     `isBruhatSmooth_multiplicative_localField_iff`, `isBruhatSmooth_localField_units_iff`,
     `isBruhatSmooth_multiplicative_adelesAway_iff`), together with strict containment
     $\mathcal{D}(K^\times) = C_c^\infty(K^\times) < \mathcal{S}(K^\times)$
     (`exists_unitsSchwartz_not_isBruhatSmooth`).
2. **Nonarchimedean local fields $S(K)$**:
   - Countable ascending exhaustion `localFieldSchwartzStep K n` of `TauCeti.localSchwartz K` by
     finite-dimensional step submodules (`localFieldSchwartzStep_mono`,
     `finiteDimensional_localFieldSchwartzStep`, `iSup_localFieldSchwartzStep_eq_top`).
   - Equality of both the countable and full compact-open locally convex inductive-limit topologies
     with `TauCeti.finestLocallyConvexTopology`
     (`finalLocallyConvexTopology_localFieldSchwartzStep_eq_finest`,
     `finalLocallyConvexTopology_localField_allSteps_eq_finest`).
   - Hausdorff, locally convex, polynormable, bornological, barrelled, and completeness properties
     of `TauCeti.localSchwartz K` and every quotient `TauCeti.localSchwartz K ⧸ M`
     (`localSchwartz_finest_properties`, `localSchwartz_quotient_finest_properties`,
     `localSchwartz_localField_finest_properties`), plus single-step localization of bounded sets
     and convergent sequences (`localSchwartz_localField_isVonNBounded_imp_exists_step`,
     `localSchwartz_localField_tendsto_imp_exists_step`).
   - Joint, uniform, and sequential uniform continuity of `unitMulRep K` on
     `TauCeti.localSchwartz K` and on every invariant quotient `TauCeti.localSchwartz K ⧸ M`
     (`unitMulRep_finest_isUniformlyContinuous`, `unitMulRep_finest_isSeqUniformlyContinuous`,
     `unitMulRep_finest_continuous_uncurry`,
     `localSchwartz_localField_quotient_unitAction_properties`).
3. **Restricted products away from $S$ over a number field $F$**:
   - Countable finite-dimensional inductive limit inducing `TauCeti.finestLocallyConvexTopology`
     (`finalLocallyConvexTopology_adelesAway_countable_eq_finest`).
   - Hausdorff, locally convex, polynormable, bornological, barrelled, and completeness properties
     of `TauCeti.localSchwartz (adelesAway F S)` and every quotient
     (`localSchwartz_adelesAway_finest_properties`,
     `localSchwartz_adelesAway_quotient_finest_properties`), plus single-box localization of bounded
     sets and convergent sequences (`localSchwartz_adelesAway_isVonNBounded_imp_exists_box`,
     `localSchwartz_adelesAway_tendsto_imp_exists_box`).
   - Joint, uniform, and sequential uniform continuity of `profiniteUnitsAwayRep F S` on
     `TauCeti.localSchwartz (adelesAway F S)` and on every invariant quotient
     (`profiniteUnitsAwayRep_finest_isUniformlyContinuous`,
     `profiniteUnitsAwayRep_finest_isSeqUniformlyContinuous`,
     `profiniteUnitsAwayRep_finest_continuous_uncurry`,
     `localSchwartz_adelesAway_quotient_profiniteUnitAction_properties`).
4. **Concrete intended-domain witnesses**:
   nontrivial witnesses on $\mathbb{Q}_2$ (`localSchwartz_padic_two_unitAction_witness`) and on
   `adelesAway ℚ ∅` (`localSchwartz_adelesAway_rat_witness`), verifying nontriviality of both the
   Schwartz--Bruhat spaces and the unit-group actions together with the full locally convex and
   sequential-uniform-continuity properties.

## Main declarations

* `AdelicTheta.localSchwartzStep_finest_eq_induced_quotientFun`,
  `AdelicTheta.localSchwartz_finest_properties`,
  `AdelicTheta.localSchwartz_quotient_finest_properties`
* `AdelicTheta.isBruhatSmooth_multiplicative_iff_mem_localSchwartz`,
  `AdelicTheta.isBruhatSmooth_multiplicative_localField_iff`,
  `AdelicTheta.isBruhatSmooth_localField_units_iff`,
  `AdelicTheta.exists_unitsSchwartz_not_isBruhatSmooth`
* `AdelicTheta.localFieldSchwartzStep`, `AdelicTheta.localFieldSchwartzStep_mono`,
  `AdelicTheta.finiteDimensional_localFieldSchwartzStep`,
  `AdelicTheta.iSup_localFieldSchwartzStep_eq_top`,
  `AdelicTheta.finalLocallyConvexTopology_localFieldSchwartzStep_eq_finest`,
  `AdelicTheta.finalLocallyConvexTopology_localField_allSteps_eq_finest`,
  `AdelicTheta.localSchwartz_localField_finest_properties`,
  `AdelicTheta.localSchwartz_localField_isVonNBounded_imp_exists_step`,
  `AdelicTheta.localSchwartz_localField_tendsto_imp_exists_step`,
  `AdelicTheta.unitMulRep_finest_isUniformlyContinuous`,
  `AdelicTheta.unitMulRep_finest_isSeqUniformlyContinuous`,
  `AdelicTheta.unitMulRep_finest_continuous_uncurry`,
  `AdelicTheta.localSchwartz_localField_quotient_unitAction_properties`
* `AdelicTheta.isBruhatSmooth_multiplicative_adelesAway_iff`,
  `AdelicTheta.finalLocallyConvexTopology_adelesAway_countable_eq_finest`,
  `AdelicTheta.localSchwartz_adelesAway_finest_properties`,
  `AdelicTheta.localSchwartz_adelesAway_quotient_finest_properties`,
  `AdelicTheta.localSchwartz_adelesAway_isVonNBounded_imp_exists_box`,
  `AdelicTheta.localSchwartz_adelesAway_tendsto_imp_exists_box`,
  `AdelicTheta.profiniteUnitsAwayRep_finest_isUniformlyContinuous`,
  `AdelicTheta.profiniteUnitsAwayRep_finest_isSeqUniformlyContinuous`,
  `AdelicTheta.profiniteUnitsAwayRep_finest_continuous_uncurry`,
  `AdelicTheta.localSchwartz_adelesAway_quotient_profiniteUnitAction_properties`
* `AdelicTheta.localSchwartz_padic_two_unitAction_witness`,
  `AdelicTheta.localSchwartz_adelesAway_rat_witness`
-/

@[expose] public section

open Bornology Filter Set Topology ValuativeRel
open scoped ComplexOrder NumberField Pointwise RestrictedProduct WithZero

namespace AdelicTheta

open PaperLib.LocallyConvex

/-! ### 1. Step-Space Euclidean Topology and Bruhat Smoothness Bridges -/

section StepTopologyAndBruhat

/-- For compact open subgroups $K_1 \le K_2$ of a topological additive group $G$, the finest locally
convex topology on the finite-dimensional step space `localSchwartzStep K₁ K₂` equals the Euclidean
product topology induced via `localSchwartzStepEquivQuotientFun`. -/
theorem localSchwartzStep_finest_eq_induced_quotientFun {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G}
    (hK₁ : IsOpen (K₁ : Set G)) (hK₂ : IsCompact (K₂ : Set G)) (hle : K₁ ≤ K₂) :
    TauCeti.finestLocallyConvexTopology (localSchwartzStep K₁ K₂) =
      TopologicalSpace.induced (localSchwartzStepEquivQuotientFun hle) inferInstance := by
  have _ : FiniteDimensional ℂ (localSchwartzStep K₁ K₂) :=
    finiteDimensional_localSchwartzStep hK₁ hK₂
  let tInd : TopologicalSpace (localSchwartzStep K₁ K₂) :=
    TopologicalSpace.induced (localSchwartzStepEquivQuotientFun hle) inferInstance
  have : @IsTopologicalAddGroup (localSchwartzStep K₁ K₂) tInd _ := by
    let _ : TopologicalSpace (localSchwartzStep K₁ K₂) := tInd
    exact isTopologicalAddGroup_induced (localSchwartzStepEquivQuotientFun hle).toLinearMap
  have : @ContinuousSMul ℂ (localSchwartzStep K₁ K₂) _ _ tInd := by
    let _ : TopologicalSpace (localSchwartzStep K₁ K₂) := tInd
    exact continuousSMul_induced (localSchwartzStepEquivQuotientFun hle).toLinearMap
  have : @T2Space (localSchwartzStep K₁ K₂) tInd := by
    let _ : TopologicalSpace (localSchwartzStep K₁ K₂) := tInd
    exact Topology.IsEmbedding.t2Space
      ⟨Topology.IsInducing.induced _, (localSchwartzStepEquivQuotientFun hle).injective⟩
  exact (finestLocallyConvex_eq_of_finiteDimensional (𝕜 := ℂ) tInd).symm

/-- **Additive Bruhat equivalence**: on any locally compact Hausdorff totally disconnected
topological additive group $G$, a function $f : G \to \mathbb{C}$ is Bruhat smooth on
`Multiplicative G` if and only if $f \in \mathrm{TauCeti.localSchwartz}\,G$. -/
theorem isBruhatSmooth_multiplicative_iff_mem_localSchwartz {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (f : G → ℂ) :
    TopologicalGroup.IsBruhatSmooth (Multiplicative G) (f ∘ Multiplicative.toAdd) ↔
      f ∈ TauCeti.localSchwartz G := by
  have _ : T2Space (Multiplicative G) := ‹T2Space G›
  have _ : LocallyCompactSpace (Multiplicative G) := ‹LocallyCompactSpace G›
  have _ : TotallyDisconnectedSpace (Multiplicative G) := ‹TotallyDisconnectedSpace G›
  rw [isBruhatSmooth_iff_mem_localSchwartz]
  constructor
  · intro hf
    simpa [Function.comp_def] using TauCeti.localSchwartz_comp_homeomorph hf Homeomorph.ofAdd
  · intro hf
    exact TauCeti.localSchwartz_comp_homeomorph hf Homeomorph.ofAdd.symm

section LocalFieldBruhat

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- On any nonarchimedean local field $K$, Bruhat test functions on the additive group
`Multiplicative K` coincide with `TauCeti.localSchwartz K` ($C_c^\infty(K) = \mathcal{S}(K)$). -/
theorem isBruhatSmooth_multiplicative_localField_iff (f : K → ℂ) :
    TopologicalGroup.IsBruhatSmooth (Multiplicative K) (f ∘ Multiplicative.toAdd) ↔
      f ∈ TauCeti.localSchwartz K :=
  isBruhatSmooth_multiplicative_iff_mem_localSchwartz f

/-- On the multiplicative group $K^\times$ of a nonarchimedean local field $K$, Bruhat test
functions coincide with compactly supported locally constant functions
`TauCeti.localSchwartz Kˣ`. -/
theorem isBruhatSmooth_localField_units_iff (f : Kˣ → ℂ) :
    TopologicalGroup.IsBruhatSmooth Kˣ f ↔ f ∈ TauCeti.localSchwartz Kˣ := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have _ : CompactSpace (TauCeti.unitFiltration K 0) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration 0)
  have _ : LocallyCompactSpace Kˣ :=
    (TauCeti.unitsEquivIntProd K ϖ hϖ).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have _ : TotallyDisconnectedSpace Kˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact isBruhatSmooth_iff_mem_localSchwartz f

/-- Strict containment $C_c^\infty(K^\times) < \mathcal{S}(K^\times)$ in terms of Bruhat test
functions: there exists a rapid-decay smooth function in `unitsSchwartzSubmodule K` that is not
Bruhat smooth (compactly supported). -/
theorem exists_unitsSchwartz_not_isBruhatSmooth :
    ∃ f : Kˣ → ℂ, f ∈ unitsSchwartzSubmodule K ∧ ¬ TopologicalGroup.IsBruhatSmooth Kˣ f := by
  obtain ⟨f, hf_mem, hf_not⟩ :=
    Set.exists_of_ssubset (localSchwartz_units_lt_unitsSchwartz (K := K))
  exact ⟨f, hf_mem, fun hb ↦ hf_not ((isBruhatSmooth_localField_units_iff f).mp hb)⟩

end LocalFieldBruhat

/-- Equipped with `TauCeti.finestLocallyConvexTopology` and its canonical additive uniformity,
`TauCeti.localSchwartz G` is Hausdorff, locally convex, polynormable, bornological, barrelled, and
complete for any topological space $G$. -/
theorem localSchwartz_finest_properties (G : Type*) [TopologicalSpace G] :
    let _ : TopologicalSpace (TauCeti.localSchwartz G) :=
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G)
    let _ : UniformSpace (TauCeti.localSchwartz G) :=
      @IsTopologicalAddGroup.rightUniformSpace (TauCeti.localSchwartz G) _
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G))
        finestLocallyConvex_isTopologicalAddGroup
    T2Space (TauCeti.localSchwartz G) ∧
      LocallyConvexSpace ℂ (TauCeti.localSchwartz G) ∧
      PolynormableSpace ℂ (TauCeti.localSchwartz G) ∧
      BornologicalSpace ℂ (TauCeti.localSchwartz G) ∧
      BarrelledSpace ℂ (TauCeti.localSchwartz G) ∧
      CompleteSpace (TauCeti.localSchwartz G) :=
  ⟨finestLocallyConvex_t2Space, finestLocallyConvex_locallyConvexSpace,
    finestLocallyConvex_polynormableSpace, finestLocallyConvex_bornologicalSpace,
    finestLocallyConvex_barrelledSpace, finestLocallyConvex_completeSpace⟩

/-- Every $\mathbb{C}$-submodule $M \le \mathrm{TauCeti.localSchwartz}\,G$ is closed in
`TauCeti.finestLocallyConvexTopology`, and the quotient `TauCeti.localSchwartz G ⧸ M` carries
`TauCeti.finestLocallyConvexTopology`, hence is Hausdorff, locally convex, bornological, barrelled,
and complete. -/
theorem localSchwartz_quotient_finest_properties {G : Type*} [TopologicalSpace G]
    (M : Submodule ℂ (TauCeti.localSchwartz G)) :
    let tQ := @QuotientModule.Quotient.topologicalSpace ℂ (TauCeti.localSchwartz G) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G)) M
    @IsClosed (TauCeti.localSchwartz G)
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G)) (M : Set _) ∧
      tQ = TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G ⧸ M) ∧
      @T2Space (TauCeti.localSchwartz G ⧸ M) tQ ∧
      @LocallyConvexSpace ℂ (TauCeti.localSchwartz G ⧸ M) _ _ _ _ tQ ∧
      @BornologicalSpace ℂ (TauCeti.localSchwartz G ⧸ M) _ _ _ tQ ∧
      @BarrelledSpace ℂ (TauCeti.localSchwartz G ⧸ M) _ _ _ tQ ∧
      @CompleteSpace (TauCeti.localSchwartz G ⧸ M)
        (@IsTopologicalAddGroup.rightUniformSpace (TauCeti.localSchwartz G ⧸ M) _ tQ
          (@Submodule.isTopologicalAddGroup_quotient ℂ (TauCeti.localSchwartz G) _ _ _
            (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G))
            M finestLocallyConvex_isTopologicalAddGroup)) := by
  have htQ : @QuotientModule.Quotient.topologicalSpace ℂ (TauCeti.localSchwartz G) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G)) M =
        TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz G ⧸ M) :=
    finestLocallyConvex_quotient_eq (𝕜 := ℂ) M
  refine ⟨finestLocallyConvex_isClosed_submodule M, htQ, ?_, ?_, ?_, ?_,
    finestLocallyConvex_quotient_completeSpace M⟩
  · rw [htQ]; exact finestLocallyConvex_t2Space
  · rw [htQ]; exact finestLocallyConvex_locallyConvexSpace
  · rw [htQ]; exact finestLocallyConvex_bornologicalSpace
  · rw [htQ]; exact finestLocallyConvex_barrelledSpace

end StepTopologyAndBruhat

/-! ### 2. Countable Inductive Limit, Finest Topology, and Unit Action on `S(K)` -/

section LocalFieldSchwartzSpace

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The $n$-th finite-dimensional step submodule of `TauCeti.localSchwartz K`, consisting of
functions supported in the valuation ball $B_K(-n)$ and invariant under translation by $B_K(n)$. -/
def localFieldSchwartzStep (n : ℕ) : Submodule ℂ (TauCeti.localSchwartz K) :=
  localSchwartzStepSubmodule
    (isOpen_valuationBallAddSubgroup (K := K) (n : ℤ))
    (isCompact_valuationBallAddSubgroup (K := K) (-(n : ℤ)))

/-- Definitional unfolding of `localFieldSchwartzStep`. -/
theorem localFieldSchwartzStep_def (n : ℕ) :
    localFieldSchwartzStep K n =
      localSchwartzStepSubmodule
        (isOpen_valuationBallAddSubgroup (K := K) (n : ℤ))
        (isCompact_valuationBallAddSubgroup (K := K) (-(n : ℤ))) :=
  rfl

/-- Membership characterization for `localFieldSchwartzStep K n`. -/
@[simp, grind =]
theorem mem_localFieldSchwartzStep_iff {n : ℕ} {f : TauCeti.localSchwartz K} :
    f ∈ localFieldSchwartzStep K n ↔
      (∀ x : K, x ∉ TauCeti.valuationBallAddSubgroup K (-(n : ℤ)) → (f : K → ℂ) x = 0) ∧
      (∀ x : K, ∀ k ∈ TauCeti.valuationBallAddSubgroup K (n : ℤ),
        (f : K → ℂ) (x + k) = (f : K → ℂ) x) := by
  rw [localFieldSchwartzStep_def, mem_localSchwartzStepSubmodule_iff, mem_localSchwartzStep_iff]

/-- The step submodules `localFieldSchwartzStep K` form a monotone ascending chain. -/
theorem localFieldSchwartzStep_mono : Monotone (localFieldSchwartzStep K) := fun _ _ hmn ↦
  localSchwartzStepSubmodule_mono _ _ _ _
    (valuationBallAddSubgroup_antitone (Int.ofNat_le.mpr hmn))
    (valuationBallAddSubgroup_antitone (neg_le_neg (Int.ofNat_le.mpr hmn)))

/-- Every step submodule `localFieldSchwartzStep K n` is finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_localFieldSchwartzStep (n : ℕ) :
    FiniteDimensional ℂ (localFieldSchwartzStep K n) :=
  finiteDimensional_localSchwartzStepSubmodule _ _

/-- The countable ascending chain `localFieldSchwartzStep K` exhausts `TauCeti.localSchwartz K`. -/
theorem iSup_localFieldSchwartzStep_eq_top :
    ⨆ n : ℕ, localFieldSchwartzStep K n = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨m, n, -, hsupp, hinv⟩ := exists_valuationBall_support_and_invariance f.2
  let k : ℕ := max (-m).toNat n.toNat
  refine Submodule.mem_iSup_of_mem k ?_
  rw [mem_localFieldSchwartzStep_iff]
  have hm_le : -(k : ℤ) ≤ m := by omega
  have hn_le : n ≤ (k : ℤ) := by omega
  exact ⟨fun x hx ↦ hsupp x fun hxm ↦ hx (valuationBallAddSubgroup_antitone hm_le hxm),
    fun x u hu ↦ hinv x u (valuationBallAddSubgroup_antitone hn_le hu)⟩

variable (K) in
/-- The countable locally convex inductive-limit topology on `TauCeti.localSchwartz K` induced by
the finite-dimensional step submodules `localFieldSchwartzStep K n` ($n \in \mathbb{N}$) coincides
with `TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)`. -/
theorem finalLocallyConvexTopology_localFieldSchwartzStep_eq_finest :
    @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ localFieldSchwartzStep K n)
        (TauCeti.localSchwartz K) _ _
        (fun n ↦ TauCeti.finestLocallyConvexTopology (localFieldSchwartzStep K n)) _ _
        (fun n ↦ (localFieldSchwartzStep K n).subtype.restrictScalars ℝ) =
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K) := by
  have _ (n : ℕ) : FiniteDimensional ℂ (localFieldSchwartzStep K n) :=
    finiteDimensional_localFieldSchwartzStep n
  exact finalLocallyConvexTopology_subtype_eq_finest (𝕜 := ℂ) (localFieldSchwartzStep K)

variable (K) in
/-- The locally convex inductive-limit topology on `TauCeti.localSchwartz K` over all compact open
step pairs $K_1 \le K_2$ also coincides with `TauCeti.finestLocallyConvexTopology` (and hence with
the countable inductive limit over `localFieldSchwartzStep K`). -/
theorem finalLocallyConvexTopology_localField_allSteps_eq_finest :
    let ι := {p : OpenAddSubgroup K × OpenAddSubgroup K //
      IsCompact (p.1 : Set K) ∧ IsCompact (p.2 : Set K) ∧ p.1 ≤ p.2}
    let V : ι → Submodule ℂ (TauCeti.localSchwartz K) :=
      fun p ↦ localSchwartzStepSubmodule p.1.1.isOpen p.2.2.1
    @TauCeti.finalLocallyConvexTopology ι (fun p ↦ V p) (TauCeti.localSchwartz K) _ _
        (fun p ↦ TauCeti.finestLocallyConvexTopology (V p)) _ _
        (fun p ↦ (V p).subtype.restrictScalars ℝ) =
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K) := by
  let ι := {p : OpenAddSubgroup K × OpenAddSubgroup K //
    IsCompact (p.1 : Set K) ∧ IsCompact (p.2 : Set K) ∧ p.1 ≤ p.2}
  let V : ι → Submodule ℂ (TauCeti.localSchwartz K) :=
    fun p ↦ localSchwartzStepSubmodule p.1.1.isOpen p.2.2.1
  have _ (p : ι) : FiniteDimensional ℂ (V p) :=
    finiteDimensional_localSchwartzStepSubmodule p.1.1.isOpen p.2.2.1
  exact finalLocallyConvexTopology_subtype_eq_finest (𝕜 := ℂ) V

variable (K) in
/-- **Inductive-limit structure of $S(K)$**: the countable locally convex inductive-limit topology
from `localFieldSchwartzStep K` coincides with `TauCeti.finestLocallyConvexTopology`, making
`TauCeti.localSchwartz K` Hausdorff, locally convex, polynormable, bornological, barrelled, and
complete. -/
theorem localSchwartz_localField_finest_properties :
    let _ : TopologicalSpace (TauCeti.localSchwartz K) :=
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)
    let _ : UniformSpace (TauCeti.localSchwartz K) :=
      @IsTopologicalAddGroup.rightUniformSpace (TauCeti.localSchwartz K) _
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K))
        finestLocallyConvex_isTopologicalAddGroup
    (@TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ localFieldSchwartzStep K n)
        (TauCeti.localSchwartz K) _ _
        (fun n ↦ TauCeti.finestLocallyConvexTopology (localFieldSchwartzStep K n)) _ _
        (fun n ↦ (localFieldSchwartzStep K n).subtype.restrictScalars ℝ) =
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)) ∧
      T2Space (TauCeti.localSchwartz K) ∧
      LocallyConvexSpace ℂ (TauCeti.localSchwartz K) ∧
      PolynormableSpace ℂ (TauCeti.localSchwartz K) ∧
      BornologicalSpace ℂ (TauCeti.localSchwartz K) ∧
      BarrelledSpace ℂ (TauCeti.localSchwartz K) ∧
      CompleteSpace (TauCeti.localSchwartz K) :=
  ⟨finalLocallyConvexTopology_localFieldSchwartzStep_eq_finest K,
    localSchwartz_finest_properties K⟩

/-- Every von Neumann bounded subset $B \subseteq \mathrm{TauCeti.localSchwartz}\,K$ is contained
in a single finite-dimensional step `localFieldSchwartzStep K N`. -/
theorem localSchwartz_localField_isVonNBounded_imp_exists_step
    {B : Set (TauCeti.localSchwartz K)}
    (hB : @Bornology.IsVonNBounded ℂ (TauCeti.localSchwartz K) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)) B) :
    ∃ N : ℕ, B ⊆ localFieldSchwartzStep K N :=
  finestLocallyConvex_isVonNBounded_imp_exists_step
    localFieldSchwartzStep_mono iSup_localFieldSchwartzStep_eq_top hB

/-- Every convergent sequence in `TauCeti.localSchwartz K` lies (together with its limit) in a
single finite-dimensional step `localFieldSchwartzStep K N` and converges in its Euclidean
topology. -/
theorem localSchwartz_localField_tendsto_imp_exists_step
    {u : ℕ → TauCeti.localSchwartz K} {f : TauCeti.localSchwartz K}
    (hu : Tendsto u atTop
      (@nhds (TauCeti.localSchwartz K)
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)) f)) :
    ∃ (N : ℕ) (huN : ∀ k : ℕ, u k ∈ localFieldSchwartzStep K N)
      (hfN : f ∈ localFieldSchwartzStep K N),
      Tendsto (fun k ↦ (⟨u k, huN k⟩ : localFieldSchwartzStep K N)) atTop
        (@nhds (localFieldSchwartzStep K N)
          (TauCeti.finestLocallyConvexTopology (localFieldSchwartzStep K N)) ⟨f, hfN⟩) :=
  finestLocallyConvex_tendsto_imp_exists_step (𝕜 := ℂ)
    localFieldSchwartzStep_mono iSup_localFieldSchwartzStep_eq_top hu

private lemma open_stabilizer_unitMulRep (f : TauCeti.localSchwartz K) :
    ∃ U : Set (TauCeti.unitFiltration K 0),
      IsOpen U ∧ (1 : TauCeti.unitFiltration K 0) ∈ U ∧
        ∀ u ∈ U, unitMulRep K u f = f :=
  ⟨{u : TauCeti.unitFiltration K 0 | unitMulRep K u f = f},
    isOpen_stabilizer_unitMulRep f, by simp, fun _ hu ↦ hu⟩

variable (K) in
/-- The left-translation action `unitMulRep K` of $\mathcal{O}_K^\times$ on
`TauCeti.localSchwartz K` (with its finest locally convex topology) is uniformly continuous. -/
theorem unitMulRep_finest_isUniformlyContinuous :
    @IsUniformlyContinuousRep (TauCeti.unitFiltration K 0) ℂ (TauCeti.localSchwartz K) _ _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)) (unitMulRep K) := by
  have _ : CompactSpace (TauCeti.unitFiltration K 0) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration 0)
  exact isUniformlyContinuousRep_of_finest_of_open_stabilizer
    (unitMulRep K) open_stabilizer_unitMulRep

variable (K) in
/-- The left-translation action `unitMulRep K` of $\mathcal{O}_K^\times$ on
`TauCeti.localSchwartz K` (with its finest locally convex topology) is sequentially uniformly
continuous. -/
theorem unitMulRep_finest_isSeqUniformlyContinuous :
    @IsSeqUniformlyContinuousRep (TauCeti.unitFiltration K 0) ℂ (TauCeti.localSchwartz K) _ _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)) (unitMulRep K) := by
  have _ : CompactSpace (TauCeti.unitFiltration K 0) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration 0)
  exact isSeqUniformlyContinuousRep_of_finest_of_open_stabilizer
    (unitMulRep K) open_stabilizer_unitMulRep

variable (K) in
/-- The left-translation action `(u, f) ↦ unitMulRep K u f` of $\mathcal{O}_K^\times$ on
`TauCeti.localSchwartz K` is jointly continuous. -/
theorem unitMulRep_finest_continuous_uncurry :
    @Continuous (TauCeti.unitFiltration K 0 × TauCeti.localSchwartz K) (TauCeti.localSchwartz K)
      (@instTopologicalSpaceProd _ _ _
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)))
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K))
      (fun p ↦ unitMulRep K p.1 p.2) := by
  have _ : CompactSpace (TauCeti.unitFiltration K 0) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration 0)
  exact continuous_uncurry_of_finest_of_open_stabilizer
    (unitMulRep K) open_stabilizer_unitMulRep

/-- Complete quotient-action package for a nonarchimedean local field $K$: for any
$\mathcal{O}_K^\times$-invariant submodule $M \le \mathrm{TauCeti.localSchwartz}\,K$, $M$ is
closed, the quotient carries `TauCeti.finestLocallyConvexTopology` (hence is Hausdorff,
bornological, and complete), and the induced action `quotientRep (unitMulRep K) hM` is jointly
continuous, uniformly continuous, and sequentially uniformly continuous. -/
theorem localSchwartz_localField_quotient_unitAction_properties
    (M : Submodule ℂ (TauCeti.localSchwartz K))
    (hM : ∀ u : TauCeti.unitFiltration K 0, ∀ f ∈ M, unitMulRep K u f ∈ M) :
    let tQ := @QuotientModule.Quotient.topologicalSpace ℂ (TauCeti.localSchwartz K) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)) M
    @IsClosed (TauCeti.localSchwartz K)
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K)) (M : Set _) ∧
      tQ = TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K ⧸ M) ∧
      @T2Space (TauCeti.localSchwartz K ⧸ M) tQ ∧
      @BornologicalSpace ℂ (TauCeti.localSchwartz K ⧸ M) _ _ _ tQ ∧
      @CompleteSpace (TauCeti.localSchwartz K ⧸ M)
        (@IsTopologicalAddGroup.rightUniformSpace (TauCeti.localSchwartz K ⧸ M) _ tQ
          (@Submodule.isTopologicalAddGroup_quotient ℂ (TauCeti.localSchwartz K) _ _ _
            (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz K))
            M finestLocallyConvex_isTopologicalAddGroup)) ∧
      @IsUniformlyContinuousRep (TauCeti.unitFiltration K 0) ℂ
        (TauCeti.localSchwartz K ⧸ M) _ _ _ _ tQ (quotientRep (unitMulRep K) hM) ∧
      @IsSeqUniformlyContinuousRep (TauCeti.unitFiltration K 0) ℂ
        (TauCeti.localSchwartz K ⧸ M) _ _ _ _ tQ (quotientRep (unitMulRep K) hM) ∧
      @Continuous (TauCeti.unitFiltration K 0 × (TauCeti.localSchwartz K ⧸ M))
        (TauCeti.localSchwartz K ⧸ M) (@instTopologicalSpaceProd _ _ _ tQ) tQ
        (fun p ↦ quotientRep (unitMulRep K) hM p.1 p.2) := by
  have _ : CompactSpace (TauCeti.unitFiltration K 0) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration 0)
  obtain ⟨hclosed, htQ, ht2, _, hborn, _, hcomp⟩ :=
    localSchwartz_quotient_finest_properties M
  have hstabQ : ∀ q : TauCeti.localSchwartz K ⧸ M,
      ∃ U : Set (TauCeti.unitFiltration K 0),
        IsOpen U ∧ (1 : TauCeti.unitFiltration K 0) ∈ U ∧
          ∀ u ∈ U, quotientRep (unitMulRep K) hM u q = q := fun q ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective M q
    obtain ⟨U, hU_open, h1, hU⟩ := open_stabilizer_unitMulRep f
    exact ⟨U, hU_open, h1, fun u hu ↦ by rw [quotientRep_mk, hU u hu]⟩
  refine ⟨hclosed, htQ, ht2, hborn, hcomp, ?_, ?_, ?_⟩
  · rw [htQ]
    exact isUniformlyContinuousRep_of_finest_of_open_stabilizer
      (quotientRep (unitMulRep K) hM) hstabQ
  · rw [htQ]
    exact isSeqUniformlyContinuousRep_of_finest_of_open_stabilizer
      (quotientRep (unitMulRep K) hM) hstabQ
  · rw [htQ]
    exact continuous_uncurry_of_finest_of_open_stabilizer
      (quotientRep (unitMulRep K) hM) hstabQ

end LocalFieldSchwartzSpace

/-! ### 3. Restricted Products Away from `S`: Inductive Limit and Profinite Unit Action -/

section AdelesAwaySchwartzSpace

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}

/-- On `adelesAway F S`, Bruhat test functions on `Multiplicative (adelesAway F S)` coincide with
`TauCeti.localSchwartz (adelesAway F S)`. -/
theorem isBruhatSmooth_multiplicative_adelesAway_iff (f : adelesAway F S → ℂ) :
    TopologicalGroup.IsBruhatSmooth (Multiplicative (adelesAway F S)) (f ∘ Multiplicative.toAdd) ↔
      f ∈ TauCeti.localSchwartz (adelesAway F S) :=
  isBruhatSmooth_multiplicative_iff_mem_localSchwartz f

variable (F S) in
/-- **Countable locally convex inductive limit for `S(adelesAway F S)`**: there exists a countable
monotone exhausting family of finite-dimensional valuation-box step submodules
`V : ℕ → Submodule ℂ (TauCeti.localSchwartz (adelesAway F S))` (`⨆ k, V k = ⊤`) whose final locally
convex inductive-limit topology equals
`TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))`. -/
theorem finalLocallyConvexTopology_adelesAway_countable_eq_finest :
    ∃ (V : ℕ → Submodule ℂ (TauCeti.localSchwartz (adelesAway F S))),
      Monotone V ∧ (∀ k, FiniteDimensional ℂ (V k)) ∧ (⨆ k : ℕ, V k = ⊤) ∧
      @TauCeti.finalLocallyConvexTopology ℕ (fun k ↦ V k)
          (TauCeti.localSchwartz (adelesAway F S)) _ _
          (fun k ↦ TauCeti.finestLocallyConvexTopology (V k)) _ _
          (fun k ↦ (V k).subtype.restrictScalars ℝ) =
        TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S)) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁_anti, hK₂_mono, _, hsup⟩ :=
    exists_countable_exhaustion_localSchwartz_adelesAway F S
  let V : ℕ → Submodule ℂ (TauCeti.localSchwartz (adelesAway F S)) :=
    fun k ↦ localSchwartzStepSubmodule (hK₁ k) (hK₂ k)
  have hV_fd : ∀ k, FiniteDimensional ℂ (V k) :=
    fun k ↦ finiteDimensional_localSchwartzStepSubmodule (hK₁ k) (hK₂ k)
  refine ⟨V, fun a b hab ↦
      localSchwartzStepSubmodule_mono _ _ _ _ (hK₁_anti hab) (hK₂_mono hab),
    hV_fd, hsup, finalLocallyConvexTopology_subtype_eq_finest (𝕜 := ℂ) V⟩

variable (F S) in
/-- Equipped with its inductive-limit (= finest locally convex) topology and canonical additive
uniformity, `TauCeti.localSchwartz (adelesAway F S)` is Hausdorff, locally convex, polynormable,
bornological, barrelled, and complete. -/
theorem localSchwartz_adelesAway_finest_properties :
    let _ : TopologicalSpace (TauCeti.localSchwartz (adelesAway F S)) :=
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))
    let _ : UniformSpace (TauCeti.localSchwartz (adelesAway F S)) :=
      @IsTopologicalAddGroup.rightUniformSpace (TauCeti.localSchwartz (adelesAway F S)) _
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S)))
        finestLocallyConvex_isTopologicalAddGroup
    T2Space (TauCeti.localSchwartz (adelesAway F S)) ∧
      LocallyConvexSpace ℂ (TauCeti.localSchwartz (adelesAway F S)) ∧
      PolynormableSpace ℂ (TauCeti.localSchwartz (adelesAway F S)) ∧
      BornologicalSpace ℂ (TauCeti.localSchwartz (adelesAway F S)) ∧
      BarrelledSpace ℂ (TauCeti.localSchwartz (adelesAway F S)) ∧
      CompleteSpace (TauCeti.localSchwartz (adelesAway F S)) :=
  ⟨finestLocallyConvex_t2Space, finestLocallyConvex_locallyConvexSpace,
    finestLocallyConvex_polynormableSpace, finestLocallyConvex_bornologicalSpace,
    finestLocallyConvex_barrelledSpace, finestLocallyConvex_completeSpace⟩

/-- Every $\mathbb{C}$-submodule $M \le \mathrm{TauCeti.localSchwartz}\,(\mathrm{adelesAway}\,F\,S)$
is closed, and the quotient carries `TauCeti.finestLocallyConvexTopology`, hence is Hausdorff,
locally convex, bornological, barrelled, and complete. -/
theorem localSchwartz_adelesAway_quotient_finest_properties
    (M : Submodule ℂ (TauCeti.localSchwartz (adelesAway F S))) :
    let tQ := @QuotientModule.Quotient.topologicalSpace ℂ
      (TauCeti.localSchwartz (adelesAway F S)) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))) M
    @IsClosed (TauCeti.localSchwartz (adelesAway F S))
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))) (M : Set _) ∧
      tQ = TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S) ⧸ M) ∧
      @T2Space (TauCeti.localSchwartz (adelesAway F S) ⧸ M) tQ ∧
      @LocallyConvexSpace ℂ (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ _ _ _ tQ ∧
      @BornologicalSpace ℂ (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ _ _ tQ ∧
      @BarrelledSpace ℂ (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ _ _ tQ ∧
      @CompleteSpace (TauCeti.localSchwartz (adelesAway F S) ⧸ M)
        (@IsTopologicalAddGroup.rightUniformSpace
          (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ tQ
          (@Submodule.isTopologicalAddGroup_quotient ℂ
            (TauCeti.localSchwartz (adelesAway F S)) _ _ _
            (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S)))
            M finestLocallyConvex_isTopologicalAddGroup)) := by
  have htQ : @QuotientModule.Quotient.topologicalSpace ℂ
      (TauCeti.localSchwartz (adelesAway F S)) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))) M =
        TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S) ⧸ M) :=
    finestLocallyConvex_quotient_eq (𝕜 := ℂ) M
  refine ⟨finestLocallyConvex_isClosed_submodule M, htQ, ?_, ?_, ?_, ?_,
    finestLocallyConvex_quotient_completeSpace M⟩
  · rw [htQ]; exact finestLocallyConvex_t2Space
  · rw [htQ]; exact finestLocallyConvex_locallyConvexSpace
  · rw [htQ]; exact finestLocallyConvex_bornologicalSpace
  · rw [htQ]; exact finestLocallyConvex_barrelledSpace

/-- Every von Neumann bounded subset of `TauCeti.localSchwartz (adelesAway F S)` is uniformly
supported in a single compact open subgroup and uniformly invariant under a single compact open
subgroup. -/
theorem localSchwartz_adelesAway_isVonNBounded_imp_exists_box
    {B : Set (TauCeti.localSchwartz (adelesAway F S))}
    (hB : @Bornology.IsVonNBounded ℂ (TauCeti.localSchwartz (adelesAway F S)) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))) B) :
    ∃ (K₁ K₂ : AddSubgroup (adelesAway F S))
      (hK₁ : IsOpen (K₁ : Set (adelesAway F S)))
      (hK₂ : IsCompact (K₂ : Set (adelesAway F S))),
      K₁ ≤ K₂ ∧ B ⊆ localSchwartzStepSubmodule hK₁ hK₂ := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁_anti, hK₂_mono, hle, hsup⟩ :=
    exists_countable_exhaustion_localSchwartz_adelesAway F S
  let V : ℕ → Submodule ℂ (TauCeti.localSchwartz (adelesAway F S)) :=
    fun k ↦ localSchwartzStepSubmodule (hK₁ k) (hK₂ k)
  have hV_mono : Monotone V :=
    fun _ _ hab ↦ localSchwartzStepSubmodule_mono _ _ _ _ (hK₁_anti hab) (hK₂_mono hab)
  obtain ⟨N, hBN⟩ := finestLocallyConvex_isVonNBounded_imp_exists_step hV_mono hsup hB
  exact ⟨K₁ N, K₂ N, hK₁ N, hK₂ N, hle N, hBN⟩

/-- Every convergent sequence in `TauCeti.localSchwartz (adelesAway F S)` lies (together with its
limit) in a single finite-dimensional compact-open step submodule and converges in its Euclidean
topology. -/
theorem localSchwartz_adelesAway_tendsto_imp_exists_box
    {u : ℕ → TauCeti.localSchwartz (adelesAway F S)}
    {f : TauCeti.localSchwartz (adelesAway F S)}
    (hu : Tendsto u atTop
      (@nhds (TauCeti.localSchwartz (adelesAway F S))
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))) f)) :
    ∃ (K₁ K₂ : AddSubgroup (adelesAway F S))
      (hK₁ : IsOpen (K₁ : Set (adelesAway F S)))
      (hK₂ : IsCompact (K₂ : Set (adelesAway F S))),
      K₁ ≤ K₂ ∧
      ∃ (huN : ∀ k : ℕ, u k ∈ localSchwartzStepSubmodule hK₁ hK₂)
        (hfN : f ∈ localSchwartzStepSubmodule hK₁ hK₂),
        Tendsto (fun k ↦ (⟨u k, huN k⟩ : localSchwartzStepSubmodule hK₁ hK₂)) atTop
          (@nhds (localSchwartzStepSubmodule hK₁ hK₂)
            (TauCeti.finestLocallyConvexTopology (localSchwartzStepSubmodule hK₁ hK₂))
            ⟨f, hfN⟩) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁_anti, hK₂_mono, hle, hsup⟩ :=
    exists_countable_exhaustion_localSchwartz_adelesAway F S
  let V : ℕ → Submodule ℂ (TauCeti.localSchwartz (adelesAway F S)) :=
    fun k ↦ localSchwartzStepSubmodule (hK₁ k) (hK₂ k)
  have hV_mono : Monotone V :=
    fun _ _ hab ↦ localSchwartzStepSubmodule_mono _ _ _ _ (hK₁_anti hab) (hK₂_mono hab)
  obtain ⟨N, huN, hfN, htend⟩ :=
    finestLocallyConvex_tendsto_imp_exists_step (𝕜 := ℂ) hV_mono hsup hu
  exact ⟨K₁ N, K₂ N, hK₁ N, hK₂ N, hle N, huN, hfN, htend⟩

private lemma open_stabilizer_profiniteUnitsAwayRep
    (f : TauCeti.localSchwartz (adelesAway F S)) :
    ∃ U : Set (profiniteUnitsAway F S),
      IsOpen U ∧ (1 : profiniteUnitsAway F S) ∈ U ∧
        ∀ u ∈ U, profiniteUnitsAwayRep F S u f = f :=
  ⟨{u : profiniteUnitsAway F S | profiniteUnitsAwayRep F S u f = f},
    isOpen_stabilizer_profiniteUnitsAwayRep f, by simp, fun _ hu ↦ hu⟩

variable (F S) in
/-- The left-translation action `profiniteUnitsAwayRep F S` of
$\widehat{\mathcal{O}}_{F, \Sigma_F \setminus S}^\times$ on
`TauCeti.localSchwartz (adelesAway F S)` is uniformly continuous. -/
theorem profiniteUnitsAwayRep_finest_isUniformlyContinuous :
    @IsUniformlyContinuousRep (profiniteUnitsAway F S) ℂ
      (TauCeti.localSchwartz (adelesAway F S)) _ _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S)))
      (profiniteUnitsAwayRep F S) :=
  isUniformlyContinuousRep_of_finest_of_open_stabilizer
    (profiniteUnitsAwayRep F S) open_stabilizer_profiniteUnitsAwayRep

variable (F S) in
/-- The left-translation action `profiniteUnitsAwayRep F S` of
$\widehat{\mathcal{O}}_{F, \Sigma_F \setminus S}^\times$ on
`TauCeti.localSchwartz (adelesAway F S)` is sequentially uniformly continuous. -/
theorem profiniteUnitsAwayRep_finest_isSeqUniformlyContinuous :
    @IsSeqUniformlyContinuousRep (profiniteUnitsAway F S) ℂ
      (TauCeti.localSchwartz (adelesAway F S)) _ _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S)))
      (profiniteUnitsAwayRep F S) :=
  isSeqUniformlyContinuousRep_of_finest_of_open_stabilizer
    (profiniteUnitsAwayRep F S) open_stabilizer_profiniteUnitsAwayRep

variable (F S) in
/-- The left-translation action `(u, f) ↦ profiniteUnitsAwayRep F S u f` on
`TauCeti.localSchwartz (adelesAway F S)` is jointly continuous. -/
theorem profiniteUnitsAwayRep_finest_continuous_uncurry :
    @Continuous (profiniteUnitsAway F S × TauCeti.localSchwartz (adelesAway F S))
      (TauCeti.localSchwartz (adelesAway F S))
      (@instTopologicalSpaceProd _ _ _
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))))
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S)))
      (fun p ↦ profiniteUnitsAwayRep F S p.1 p.2) :=
  continuous_uncurry_of_finest_of_open_stabilizer
    (profiniteUnitsAwayRep F S) open_stabilizer_profiniteUnitsAwayRep

/-- Complete quotient-action package for `adelesAway F S`: for any
`profiniteUnitsAway F S`-invariant submodule `M ≤ TauCeti.localSchwartz (adelesAway F S)`,
`M` is closed, the quotient carries `TauCeti.finestLocallyConvexTopology` (hence is Hausdorff,
bornological, and complete), and the induced action `quotientRep (profiniteUnitsAwayRep F S) hM` is
jointly continuous, uniformly continuous, and sequentially uniformly continuous. -/
theorem localSchwartz_adelesAway_quotient_profiniteUnitAction_properties
    (M : Submodule ℂ (TauCeti.localSchwartz (adelesAway F S)))
    (hM : ∀ u : profiniteUnitsAway F S, ∀ f ∈ M, profiniteUnitsAwayRep F S u f ∈ M) :
    let tQ := @QuotientModule.Quotient.topologicalSpace ℂ
      (TauCeti.localSchwartz (adelesAway F S)) _ _ _
      (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))) M
    @IsClosed (TauCeti.localSchwartz (adelesAway F S))
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S))) (M : Set _) ∧
      tQ = TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S) ⧸ M) ∧
      @T2Space (TauCeti.localSchwartz (adelesAway F S) ⧸ M) tQ ∧
      @BornologicalSpace ℂ (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ _ _ tQ ∧
      @CompleteSpace (TauCeti.localSchwartz (adelesAway F S) ⧸ M)
        (@IsTopologicalAddGroup.rightUniformSpace
          (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ tQ
          (@Submodule.isTopologicalAddGroup_quotient ℂ
            (TauCeti.localSchwartz (adelesAway F S)) _ _ _
            (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway F S)))
            M finestLocallyConvex_isTopologicalAddGroup)) ∧
      @IsUniformlyContinuousRep (profiniteUnitsAway F S) ℂ
        (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ _ _ _ tQ
        (quotientRep (profiniteUnitsAwayRep F S) hM) ∧
      @IsSeqUniformlyContinuousRep (profiniteUnitsAway F S) ℂ
        (TauCeti.localSchwartz (adelesAway F S) ⧸ M) _ _ _ _ tQ
        (quotientRep (profiniteUnitsAwayRep F S) hM) ∧
      @Continuous (profiniteUnitsAway F S × (TauCeti.localSchwartz (adelesAway F S) ⧸ M))
        (TauCeti.localSchwartz (adelesAway F S) ⧸ M) (@instTopologicalSpaceProd _ _ _ tQ) tQ
        (fun p ↦ quotientRep (profiniteUnitsAwayRep F S) hM p.1 p.2) := by
  obtain ⟨hclosed, htQ, ht2, _, hborn, _, hcomp⟩ :=
    localSchwartz_adelesAway_quotient_finest_properties M
  have hstabQ : ∀ q : TauCeti.localSchwartz (adelesAway F S) ⧸ M,
      ∃ U : Set (profiniteUnitsAway F S),
        IsOpen U ∧ (1 : profiniteUnitsAway F S) ∈ U ∧
          ∀ u ∈ U, quotientRep (profiniteUnitsAwayRep F S) hM u q = q := fun q ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective M q
    obtain ⟨U, hU_open, h1, hU⟩ := open_stabilizer_profiniteUnitsAwayRep f
    exact ⟨U, hU_open, h1, fun u hu ↦ by rw [quotientRep_mk, hU u hu]⟩
  refine ⟨hclosed, htQ, ht2, hborn, hcomp, ?_, ?_, ?_⟩
  · rw [htQ]
    exact isUniformlyContinuousRep_of_finest_of_open_stabilizer
      (quotientRep (profiniteUnitsAwayRep F S) hM) hstabQ
  · rw [htQ]
    exact isSeqUniformlyContinuousRep_of_finest_of_open_stabilizer
      (quotientRep (profiniteUnitsAwayRep F S) hM) hstabQ
  · rw [htQ]
    exact continuous_uncurry_of_finest_of_open_stabilizer
      (quotientRep (profiniteUnitsAwayRep F S) hM) hstabQ

end AdelesAwaySchwartzSpace

/-! ### 4. Concrete Intended-Domain Witnesses on `ℚ_[2]` and `adelesAway ℚ ∅` -/

section IntendedDomainWitnesses

/-- Concrete intended-domain witness on $\mathbb{Q}_2$: `TauCeti.localSchwartz ℚ_[2]` is nontrivial,
the unit action `unitMulRep ℚ_[2]` is nontrivial (witnessed by `-1 ∈ ℤ₂ˣ` acting on the indicator
of $1 + 4 \mathbb{Z}_2$), and the space satisfies the full Hausdorff, bornological, complete, and
jointly/uniformly/sequentially uniformly continuous action package. -/
theorem localSchwartz_padic_two_unitAction_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : TopologicalSpace (TauCeti.localSchwartz ℚ_[2]) :=
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz ℚ_[2])
    let _ : UniformSpace (TauCeti.localSchwartz ℚ_[2]) :=
      @IsTopologicalAddGroup.rightUniformSpace (TauCeti.localSchwartz ℚ_[2]) _
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz ℚ_[2]))
        finestLocallyConvex_isTopologicalAddGroup
    Nontrivial (TauCeti.localSchwartz ℚ_[2]) ∧
      (∃ u : TauCeti.unitFiltration ℚ_[2] 0, unitMulRep ℚ_[2] u ≠ 1) ∧
      T2Space (TauCeti.localSchwartz ℚ_[2]) ∧
      BornologicalSpace ℂ (TauCeti.localSchwartz ℚ_[2]) ∧
      CompleteSpace (TauCeti.localSchwartz ℚ_[2]) ∧
      IsUniformlyContinuousRep (unitMulRep ℚ_[2]) ∧
      IsSeqUniformlyContinuousRep (unitMulRep ℚ_[2]) ∧
      Continuous (fun p : TauCeti.unitFiltration ℚ_[2] 0 × TauCeti.localSchwartz ℚ_[2] ↦
        unitMulRep ℚ_[2] p.1 p.2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s : Set ℚ_[2] := (1 : ℚ_[2]) +ᵥ (TauCeti.valuationBallAddSubgroup ℚ_[2] 2 : Set ℚ_[2])
  have hs_comp : IsCompact s := (isCompact_valuationBallAddSubgroup (K := ℚ_[2]) 2).vadd 1
  have hs_open : IsOpen s := (isOpen_valuationBallAddSubgroup (K := ℚ_[2]) 2).vadd 1
  let f : TauCeti.localSchwartz ℚ_[2] :=
    ⟨s.indicator (fun _ ↦ (1 : ℂ)),
      TauCeti.localSchwartz_indicator_isCompact_isOpen hs_comp hs_open 1⟩
  have h1s : (1 : ℚ_[2]) ∈ s := ⟨0, zero_mem _, add_zero 1⟩
  have hf1 : (f : ℚ_[2] → ℂ) 1 = 1 := Set.indicator_of_mem h1s (fun _ ↦ (1 : ℂ))
  have hneg1_notMem : (-1 : ℚ_[2]) ∉ s := by
    rintro ⟨k, hk, hkeq⟩
    have hk_eq : k = (-2 : ℚ_[2]) := by
      have h1 : (1 : ℚ_[2]) + k = -1 := hkeq
      calc k = (1 + k) - 1 := by ring
        _ = -1 - 1 := by rw [h1]
        _ = -2 := by ring
    have h2_mem : (2 : ℚ_[2]) ∈ TauCeti.valuationBallAddSubgroup ℚ_[2] 2 := by
      have hneg := neg_mem (SetLike.mem_coe.mp hk)
      rwa [hk_eq, neg_neg] at hneg
    rw [TauCeti.mem_valuationBallAddSubgroup_iff,
      TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at h2_mem
    have hval2 : TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) =
        (Nat.card 𝓀[ℚ_[2]] : ℚ≥0) ^ (-1 : ℤ) := by
      have h2 := Padic.toAdd_normalizedValuation_mk0_natCast_pow 2 1 (by norm_num)
      have h2' : Multiplicative.toAdd
          (TauCeti.normalizedValuation ℚ_[2] (Units.mk0 (2 : ℚ_[2]) two_ne_zero)) = 1 := by
        convert h2 using 2
        simp
      have hval := TauCeti.normalizedAbsoluteValue_coe (K := ℚ_[2])
        (Units.mk0 (2 : ℚ_[2]) two_ne_zero)
      rw [Units.val_mk0, h2'] at hval
      exact hval
    rw [hval2] at h2_mem
    have hq_gt : (1 : ℚ≥0) < (Nat.card 𝓀[ℚ_[2]] : ℚ≥0) := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[ℚ_[2]])
    have hlt : (Nat.card 𝓀[ℚ_[2]] : ℚ≥0) ^ (-2 : ℤ) < (Nat.card 𝓀[ℚ_[2]] : ℚ≥0) ^ (-1 : ℤ) :=
      zpow_lt_zpow_right₀ hq_gt (by decide)
    exact not_lt_of_ge h2_mem hlt
  have hfneg1 : (f : ℚ_[2] → ℂ) (-1) = 0 := Set.indicator_of_notMem hneg1_notMem (fun _ ↦ (1 : ℂ))
  have hneg1_unit : (-1 : ℚ_[2]ˣ) ∈ TauCeti.unitFiltration ℚ_[2] 0 := by
    rw [TauCeti.mem_unitFiltration_zero]
    change ValuativeRel.valuation ℚ_[2] (-1 : ℚ_[2]) = 1
    simp
  have hne : unitMulRep ℚ_[2] ⟨-1, hneg1_unit⟩ ≠ 1 := by
    intro h
    have h1 := congrArg (fun g : TauCeti.localSchwartz ℚ_[2] ↦ (g : ℚ_[2] → ℂ) 1)
      (LinearMap.congr_fun h f)
    simp only [unitMulRep_apply, Module.End.one_eq_id, LinearMap.id_apply, Units.val_neg,
      Units.val_one, inv_neg, inv_one, neg_mul, one_mul, hfneg1, hf1] at h1
    exact zero_ne_one h1
  have hnt : Nontrivial (TauCeti.localSchwartz ℚ_[2]) :=
    ⟨⟨f, 0, fun h0 ↦ by
      have h1 := congrArg (fun g : TauCeti.localSchwartz ℚ_[2] ↦ (g : ℚ_[2] → ℂ) 1) h0
      simp [hf1] at h1⟩⟩
  obtain ⟨_, ht2, _, _, hborn, _, hcomp⟩ := localSchwartz_localField_finest_properties ℚ_[2]
  exact ⟨hnt, ⟨⟨-1, hneg1_unit⟩, hne⟩, ht2, hborn, hcomp,
    unitMulRep_finest_isUniformlyContinuous ℚ_[2],
    unitMulRep_finest_isSeqUniformlyContinuous ℚ_[2],
    unitMulRep_finest_continuous_uncurry ℚ_[2]⟩

/-- Concrete intended-domain witness on `adelesAway ℚ ∅`: `TauCeti.localSchwartz (adelesAway ℚ ∅)`
is nontrivial, the profinite unit action `profiniteUnitsAwayRep ℚ ∅` is nontrivial (witnessed by
`-1`), and the space satisfies the full Hausdorff, bornological, complete, and
jointly/uniformly/sequentially uniformly continuous action package. -/
theorem localSchwartz_adelesAway_rat_witness :
    let _ : TopologicalSpace (TauCeti.localSchwartz (adelesAway ℚ ∅)) :=
      TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway ℚ ∅))
    let _ : UniformSpace (TauCeti.localSchwartz (adelesAway ℚ ∅)) :=
      @IsTopologicalAddGroup.rightUniformSpace (TauCeti.localSchwartz (adelesAway ℚ ∅)) _
        (TauCeti.finestLocallyConvexTopology (TauCeti.localSchwartz (adelesAway ℚ ∅)))
        finestLocallyConvex_isTopologicalAddGroup
    Nontrivial (TauCeti.localSchwartz (adelesAway ℚ ∅)) ∧
      (∃ u : profiniteUnitsAway ℚ ∅, profiniteUnitsAwayRep ℚ ∅ u ≠ 1) ∧
      T2Space (TauCeti.localSchwartz (adelesAway ℚ ∅)) ∧
      BornologicalSpace ℂ (TauCeti.localSchwartz (adelesAway ℚ ∅)) ∧
      CompleteSpace (TauCeti.localSchwartz (adelesAway ℚ ∅)) ∧
      IsUniformlyContinuousRep (profiniteUnitsAwayRep ℚ ∅) ∧
      IsSeqUniformlyContinuousRep (profiniteUnitsAwayRep ℚ ∅) ∧
      Continuous (fun p : profiniteUnitsAway ℚ ∅ × TauCeti.localSchwartz (adelesAway ℚ ∅) ↦
        profiniteUnitsAwayRep ℚ ∅ p.1 p.2) := by
  classical
  have h2_not_unit : ¬ IsUnit (2 : 𝓞 ℚ) := by
    intro hu
    have h2z : IsUnit (Rat.ringOfIntegersEquiv (2 : 𝓞 ℚ)) := hu.map Rat.ringOfIntegersEquiv
    have h2eq : Rat.ringOfIntegersEquiv (2 : 𝓞 ℚ) = (2 : ℤ) :=
      map_ofNat Rat.ringOfIntegersEquiv 2
    rw [h2eq] at h2z
    exact (by decide : ¬ IsUnit (2 : ℤ)) h2z
  have hspan_ne_top : Ideal.span {(2 : 𝓞 ℚ)} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP_max, h2P⟩ := Ideal.exists_le_maximal _ hspan_ne_top
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ by
    have h2mem : (2 : 𝓞 ℚ) ∈ P := h2P (Ideal.subset_span (Set.mem_singleton _))
    rw [hbot, Ideal.mem_bot] at h2mem
    exact (by norm_num : (2 : 𝓞 ℚ) ≠ 0) h2mem
  let v₀ : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) //
      v ∉ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))} :=
    ⟨⟨P, hP_max.isPrime, hP_ne_bot⟩, Finset.notMem_empty _⟩
  have h2_ne_zero : (-2 : v₀.1.adicCompletion ℚ) ≠ 0 := by norm_num
  have hnhds : ({x : v₀.1.adicCompletion ℚ | x ≠ -2}) ∈ 𝓝 (0 : v₀.1.adicCompletion ℚ) :=
    isOpen_compl_singleton.mem_nhds h2_ne_zero.symm
  obtain ⟨n₀, -, hn₀⟩ := hasBasis_nhds_zero_valuationBallAddSubgroup.mem_iff.mp hnhds
  let r : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) //
      v ∉ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))} → ℤ :=
    fun v ↦ if v = v₀ then max 0 n₀ else 0
  have hr_cof : ∀ᶠ v in Filter.cofinite, r v = 0 := by
    filter_upwards [(Set.finite_singleton v₀).compl_mem_cofinite] with v hv
    have hne : v ≠ v₀ := hv
    simp [r, hne]
  have hbox_open : IsOpen (adelesAwayBox ℚ ∅ r : Set (adelesAway ℚ ∅)) :=
    isOpen_adelesAwayBox (hr_cof.mono fun _ h ↦ h.le)
  have hbox_comp : IsCompact (adelesAwayBox ℚ ∅ r : Set (adelesAway ℚ ∅)) :=
    isCompact_adelesAwayBox (hr_cof.mono fun _ h ↦ h.ge)
  let a : adelesAway ℚ ∅ :=
    ⟨fun v ↦ if v = v₀ then 1 else 0, .of_forall fun v ↦ by
      dsimp only
      split_ifs
      · exact one_mem (v.1.adicCompletionIntegers ℚ)
      · exact zero_mem (v.1.adicCompletionIntegers ℚ)⟩
  let s : Set (adelesAway ℚ ∅) := a +ᵥ (adelesAwayBox ℚ ∅ r : Set (adelesAway ℚ ∅))
  let f : TauCeti.localSchwartz (adelesAway ℚ ∅) :=
    ⟨s.indicator (fun _ ↦ (1 : ℂ)),
      TauCeti.localSchwartz_indicator_isCompact_isOpen (hbox_comp.vadd a) (hbox_open.vadd a) 1⟩
  have has : a ∈ s := ⟨0, zero_mem _, add_zero a⟩
  have hfa : (f : adelesAway ℚ ∅ → ℂ) a = 1 := Set.indicator_of_mem has (fun _ ↦ (1 : ℂ))
  let uNeg : profiniteUnitsAway ℚ ∅ := fun _ ↦ -1
  have huNeg_inv : uNeg⁻¹ = uNeg := funext fun _ ↦ inv_neg_one
  have hneg_notMem : profiniteUnitsAwayMul ℚ ∅ uNeg⁻¹ a ∉ s := by
    rintro ⟨k, hk, hkeq⟩
    have hkv₀ : k v₀ = -2 := by
      have hv := congrArg (fun x : adelesAway ℚ ∅ ↦ x v₀) hkeq
      have h1 : a v₀ + k v₀ = -a v₀ := by
        simpa [huNeg_inv, uNeg, profiniteUnitsAwayMul_apply] using hv
      have ha1 : a v₀ = 1 := by simp [a]
      rw [ha1] at h1
      calc k v₀ = (1 + k v₀) - 1 := by ring
        _ = -1 - 1 := by rw [h1]
        _ = -2 := by ring
    have hk_ball : k v₀ ∈ TauCeti.valuationBallAddSubgroup (v₀.1.adicCompletion ℚ) n₀ := by
      have hkr := mem_adelesAwayBox_iff.mp hk v₀
      simp only [r, ↓reduceIte] at hkr
      exact valuationBallAddSubgroup_antitone (le_max_right 0 n₀) hkr
    rw [hkv₀] at hk_ball
    exact hn₀ hk_ball rfl
  have hfneg : (f : adelesAway ℚ ∅ → ℂ) (profiniteUnitsAwayMul ℚ ∅ uNeg⁻¹ a) = 0 :=
    Set.indicator_of_notMem hneg_notMem (fun _ ↦ (1 : ℂ))
  have hne : profiniteUnitsAwayRep ℚ ∅ uNeg ≠ 1 := by
    intro h
    have h1 := congrArg (fun g : TauCeti.localSchwartz (adelesAway ℚ ∅) ↦
        (g : adelesAway ℚ ∅ → ℂ) a) (LinearMap.congr_fun h f)
    simp only [profiniteUnitsAwayRep_apply, Module.End.one_eq_id, LinearMap.id_apply, hfneg,
      hfa] at h1
    exact zero_ne_one h1
  have hnt : Nontrivial (TauCeti.localSchwartz (adelesAway ℚ ∅)) :=
    ⟨⟨f, 0, fun h0 ↦ by
      have h1 := congrArg (fun g : TauCeti.localSchwartz (adelesAway ℚ ∅) ↦
        (g : adelesAway ℚ ∅ → ℂ) a) h0
      simp [hfa] at h1⟩⟩
  obtain ⟨ht2, _, _, hborn, _, hcomp⟩ := localSchwartz_adelesAway_finest_properties ℚ ∅
  exact ⟨hnt, ⟨uNeg, hne⟩, ht2, hborn, hcomp,
    profiniteUnitsAwayRep_finest_isUniformlyContinuous ℚ ∅,
    profiniteUnitsAwayRep_finest_isSeqUniformlyContinuous ℚ ∅,
    profiniteUnitsAwayRep_finest_continuous_uncurry ℚ ∅⟩

end IntendedDomainWitnesses

end AdelicTheta
