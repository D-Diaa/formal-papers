module

public import PaperLib.Analysis.FunctionalSpaces.Basic
public import PaperLib.Analysis.Sobolev.LocalBesselPotential
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Distribution.Support

/-!
# Open-Domain Besov Spaces by Restriction, Distributional Injection, and Extension Retracts

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure, `F` be a
complex Banach space, and `Ω : Opens E` be an open subset of `E`. Relative to a smooth radial bump
`φ : ContDiffBump (0 : E)` generating the inhomogeneous Besov space `TauCeti.BesovSpace F φ s p q`,
this module constructs open-domain Besov spaces `HarmonicAnalysis.BesovSpaceOn F φ Ω s p q`
(`B^s_{p, q}(Ω; F)`) by distributional restriction and establishes their Banach, functorial, and
retraction properties under standard Lean axioms:

1. **Closed global vanishing subspace (`HarmonicAnalysis.vanishingSubmodule`)**: the `ℂ`-linear
   subspace `𝒩^s_{p, q}(Ω) = {u ∈ B^s_{p, q}(E; F) | toDistributionOnLM Ω u.toDistr = 0}` is closed
   in `B^s_{p, q}(E; F)` and coincides with the subspace of Besov distributions whose classical
   distributional support lies in `Ωᶜ` (and at `Ω = ⊤` equals `⊥`).
2. **Quotient Banach space and distributional injection (`HarmonicAnalysis.BesovSpaceOn`)**: the
   quotient `B^s_{p, q}(Ω; F) = B^s_{p, q}(E; F) ⧸ 𝒩^s_{p, q}(Ω)` is a complex Banach space whose
   quotient projection `quotientCLM` has operator norm at most `1`, satisfies the infimal extension
   norm characterization `‖v‖ = sInf {‖U‖ | quotientCLM U = v}`, and carries an injective descended
   `ℂ`-linear restriction map `toDistrOnLM : B^s_{p, q}(Ω; F) →ₗ[ℂ] 𝓓'(Ω, F)`.
3. **Domain scale inclusions and Banach extension retracts**: global Besov scale inclusions descend
   to continuous linear maps `BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpaceOn F φ Ω s' p q'` whenever
   `s' ≤ s` and `q ≤ q'` (or `s' < s` and arbitrary `1 ≤ q, q' ≤ ∞`), and any continuous linear
   right inverse `ℰ_Ω` of `quotientCLM` exhibits `B^s_{p, q}(Ω; F)` as a complemented Banach retract
   of `B^s_{p, q}(E; F)` with two-sided norm bounds `‖v‖ ≤ ‖ℰ_Ω v‖ ≤ ‖ℰ_Ω‖ * ‖v‖`.
4. **Whole-space isometry and non-vacuity witnesses**: `B^s_{p, q}(⊤; F)` is linearly isometric to
   `B^s_{p, q}(E; F)` (giving an explicit norm-`1` extension operator), and for every nonempty open
   `Ω ⊆ E` and nontrivial `F`, smooth compactly supported bumps in `Ω` give nonzero elements of
   `B^s_{p, q}(Ω; F)`.

## Main declarations

* `HarmonicAnalysis.vanishingSubmodule`, `HarmonicAnalysis.mem_vanishingSubmodule_iff`,
  `HarmonicAnalysis.mem_vanishingSubmodule_iff_dsupport_subset`,
  `HarmonicAnalysis.isClosed_vanishingSubmodule`, `HarmonicAnalysis.vanishingSubmodule_top`.
* `HarmonicAnalysis.BesovSpaceOn`, `HarmonicAnalysis.BesovSpaceOn.quotientCLM`,
  `HarmonicAnalysis.BesovSpaceOn.norm_quotientCLM_le_one`,
  `HarmonicAnalysis.BesovSpaceOn.norm_eq_csInf_extension`,
  `HarmonicAnalysis.BesovSpaceOn.toDistrOnLM`,
  `HarmonicAnalysis.BesovSpaceOn.toDistrOnLM_injective`.
* `HarmonicAnalysis.BesovSpaceOn.inclusionOfLE`, `HarmonicAnalysis.BesovSpaceOn.inclusionOfLT`,
  `HarmonicAnalysis.BesovSpaceOn.norm_le_extension_and_le_opNorm`,
  `HarmonicAnalysis.BesovSpaceOn.retractProjCLM`,
  `HarmonicAnalysis.BesovSpaceOn.retractEquivOfExtension`.
* `HarmonicAnalysis.BesovSpaceOn.equivTop`,
  `HarmonicAnalysis.BesovSpaceOn.exists_ne_zero_of_nonempty`,
  `HarmonicAnalysis.BesovSpaceOn.nontrivial_of_nonempty`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Module Set TemperedDistribution TopologicalSpace
  Topology
open scoped CompactConvergenceCLM ContDiff Distributions ENNReal NNReal SchwartzMap

namespace HarmonicAnalysis

open TauCeti

/-! ### 1. Closed Vanishing Subspace of Global Besov Distributions on `Ω` -/

section VanishingSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (φ : ContDiffBump (0 : E)) (Ω : Opens E) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def evalOnCLM (ψ : 𝓓(Ω, ℝ)) : BesovSpace F φ s p q →L[ℂ] F :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F
    ((TestFunction.toSchwartzOnCLM Ω ψ).postcompCLM Complex.ofRealCLM)) ∘L
    BesovSpace.toDistrCLM F φ s p q

private theorem evalOnCLM_apply (ψ : 𝓓(Ω, ℝ)) (u : BesovSpace F φ s p q) :
    evalOnCLM F φ Ω s p q ψ u = toDistributionOnLM Ω u.toDistr ψ := by
  rw [evalOnCLM, ContinuousLinearMap.comp_apply, BesovSpace.toDistrCLM_apply,
    toDistributionOnLM_apply]
  rfl

/-- The `ℂ`-linear subspace `𝒩^s_{p, q}(Ω) ⊆ B^s_{p, q}(E; F)` of global Besov elements whose
open-domain distributional restriction `toDistributionOnLM Ω u.toDistr ∈ 𝓓'(Ω, F)` vanishes. -/
def vanishingSubmodule : Submodule ℂ (BesovSpace F φ s p q) :=
  LinearMap.ker
    ((toDistributionOnLM (E := E) (F := F) Ω).comp (BesovSpace.toDistrCLM F φ s p q).toLinearMap)

variable {F φ Ω s p q}

/-- Definitional unfolding of `HarmonicAnalysis.vanishingSubmodule`. -/
theorem vanishingSubmodule_def :
    vanishingSubmodule F φ Ω s p q =
      LinearMap.ker
        ((toDistributionOnLM (E := E) (F := F) Ω).comp
          (BesovSpace.toDistrCLM F φ s p q).toLinearMap) := by
  rfl

/-- Membership characterization for `HarmonicAnalysis.vanishingSubmodule`. -/
@[simp, grind =]
theorem mem_vanishingSubmodule_iff {u : BesovSpace F φ s p q} :
    u ∈ vanishingSubmodule F φ Ω s p q ↔ toDistributionOnLM Ω u.toDistr = 0 := by
  rw [vanishingSubmodule_def, LinearMap.mem_ker, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, BesovSpace.toDistrCLM_apply]

/-- Pointwise test-function characterization of `vanishingSubmodule`: `u ∈ 𝒩^s_{p, q}(Ω)` iff
`toDistributionOnLM Ω u.toDistr ψ = 0` for every `ψ ∈ 𝓓(Ω, ℝ)`. -/
theorem mem_vanishingSubmodule_iff_forall {u : BesovSpace F φ s p q} :
    u ∈ vanishingSubmodule F φ Ω s p q ↔ ∀ ψ : 𝓓(Ω, ℝ), toDistributionOnLM Ω u.toDistr ψ = 0 := by
  rw [mem_vanishingSubmodule_iff, DFunLike.ext_iff]
  rfl

/-- Characterization of `vanishingSubmodule` via classical distributional support:
`u ∈ 𝒩^s_{p, q}(Ω)` iff `dsupport (toDistributionLM u.toDistr) ⊆ Ωᶜ`. -/
theorem mem_vanishingSubmodule_iff_dsupport_subset {u : BesovSpace F φ s p q} :
    u ∈ vanishingSubmodule F φ Ω s p q ↔
      Distribution.dsupport (toDistributionLM u.toDistr) ⊆ (Ω : Set E)ᶜ := by
  rw [mem_vanishingSubmodule_iff, Set.subset_compl_iff_disjoint_left,
    ← Distribution.isVanishingOn_iff_disjoint_dsupport (toDistributionLM u.toDistr) Ω.isOpen]
  constructor
  · intro h φ hφ
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have hmono : (TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens E), ℝ)) = φ := by
      ext x; simp [ψ, le_top]
    have hval := congrArg (fun T : 𝓓'(Ω, F) ↦ T ψ) h
    rw [toDistributionOnLM_def, Distribution.restrictCLM_apply, hmono] at hval
    exact hval
  · intro hvan
    ext ψ
    change toDistributionOnLM Ω u.toDistr ψ = 0
    rw [toDistributionOnLM_def, Distribution.restrictCLM_apply]
    refine hvan _ ?_
    have hcoe : ((TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) = (ψ : E → ℝ) := by
      ext x; simp [le_top]
    rw [hcoe]
    exact ψ.tsupport_subset

variable (F φ Ω s p q) in
/-- `vanishingSubmodule F φ Ω s p q` is a closed subspace of `B^s_{p, q}(E; F)`. -/
instance isClosed_vanishingSubmodule :
    IsClosed (vanishingSubmodule F φ Ω s p q : Set (BesovSpace F φ s p q)) := by
  have heq : (vanishingSubmodule F φ Ω s p q : Set (BesovSpace F φ s p q)) =
      ⋂ ψ : 𝓓(Ω, ℝ), (evalOnCLM F φ Ω s p q ψ) ⁻¹' {(0 : F)} := by
    ext u
    simp only [SetLike.mem_coe, mem_vanishingSubmodule_iff_forall, mem_iInter, mem_preimage,
      mem_singleton_iff, evalOnCLM_apply]
  rw [heq]
  exact isClosed_iInter fun ψ ↦ isClosed_singleton.preimage (evalOnCLM F φ Ω s p q ψ).continuous

variable (F φ s p q) in
/-- On the whole space `Ω = ⊤`, the vanishing submodule `𝒩^s_{p, q}(⊤)` is trivial (`⊥`). -/
@[simp]
theorem vanishingSubmodule_top :
    vanishingSubmodule F φ (⊤ : Opens E) s p q = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [mem_vanishingSubmodule_iff, toDistributionOnLM_top, ← map_zero toDistributionLM] at hu
  have hu0 : u = 0 :=
    BesovSpace.toDistrCLM_injective F φ s p q
      ((BesovSpace.toDistrCLM_apply u).trans
        ((toDistributionLM_injective hu).trans (map_zero _).symm))
  exact (Submodule.mem_bot ℂ).2 hu0

end VanishingSubmodule

/-! ### 2. Open-Domain Besov Spaces by Restriction, Scale Inclusions, and Extension Retracts -/

section DomainBesov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Open-domain inhomogeneous Besov space `B^s_{p, q}(Ω; F)`** (`\label{def:bh-domain-besov}`),
defined as the quotient Banach space `B^s_{p, q}(E; F) ⧸ 𝒩^s_{p, q}(Ω)` modulo global Besov
distributions vanishing on `Ω`. -/
abbrev BesovSpaceOn (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (Ω : Opens E) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :=
  BesovSpace F φ s p q ⧸ vanishingSubmodule F φ Ω s p q

namespace BesovSpaceOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {Ω : Opens E} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (F φ Ω s p q) in
/-- Canonical continuous `ℂ`-linear quotient restriction map
`q_Ω : B^s_{p, q}(E; F) →L[ℂ] B^s_{p, q}(Ω; F)`. -/
def quotientCLM : BesovSpace F φ s p q →L[ℂ] BesovSpaceOn F φ Ω s p q :=
  (vanishingSubmodule F φ Ω s p q).mkQL

/-- Definitional formula for `HarmonicAnalysis.BesovSpaceOn.quotientCLM`. -/
theorem quotientCLM_def :
    quotientCLM F φ Ω s p q = (vanishingSubmodule F φ Ω s p q).mkQL := by
  rfl

/-- Evaluation formula relating `quotientCLM` to the underlying quotient projection
`Submodule.Quotient.mk`. -/
theorem quotientCLM_apply (u : BesovSpace F φ s p q) :
    quotientCLM F φ Ω s p q u = Submodule.Quotient.mk u := by
  rw [quotientCLM_def, Submodule.mkQL_apply, Submodule.mkQ_apply]

/-- Surjectivity of `quotientCLM : B^s_{p, q}(E; F) →L[ℂ] B^s_{p, q}(Ω; F)`. -/
theorem quotientCLM_surjective :
    Function.Surjective (quotientCLM F φ Ω s p q) := by
  intro v
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨u, quotientCLM_apply u⟩

/-- Pointwise norm contraction `‖q_Ω u‖ ≤ ‖u‖` for every global `u ∈ B^s_{p, q}(E; F)`. -/
theorem norm_quotientCLM_apply_le (Ω : Opens E) (u : BesovSpace F φ s p q) :
    ‖quotientCLM F φ Ω s p q u‖ ≤ ‖u‖ := by
  rw [quotientCLM_apply]
  exact Submodule.Quotient.norm_mk_le (vanishingSubmodule F φ Ω s p q) u

variable (F φ Ω s p q) in
/-- The quotient restriction map `quotientCLM` has operator norm at most `1`. -/
theorem norm_quotientCLM_le_one :
    ‖quotientCLM F φ Ω s p q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_quotientCLM_apply_le Ω u

/-- Infimal extension norm formula (`\label{def:bh-domain-besov}`):
`‖v‖_{B^s_{p, q}(Ω)} = sInf {‖U‖_{B^s_{p, q}(E)} | q_Ω U = v}`. -/
theorem norm_eq_csInf_extension (v : BesovSpaceOn F φ Ω s p q) :
    ‖v‖ = sInf {r : ℝ | ∃ U : BesovSpace F φ s p q, quotientCLM F φ Ω s p q U = v ∧ r = ‖U‖} := by
  obtain ⟨U₀, rfl⟩ := quotientCLM_surjective v
  have hne : {r : ℝ | ∃ U : BesovSpace F φ s p q,
      quotientCLM F φ Ω s p q U = quotientCLM F φ Ω s p q U₀ ∧ r = ‖U‖}.Nonempty :=
    ⟨‖U₀‖, U₀, rfl, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ U : BesovSpace F φ s p q,
      quotientCLM F φ Ω s p q U = quotientCLM F φ Ω s p q U₀ ∧ r = ‖U‖} :=
    ⟨0, by rintro r ⟨U, -, rfl⟩; exact norm_nonneg U⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨U, hU, rfl⟩
    rw [← hU]
    exact norm_quotientCLM_apply_le Ω U
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨U, hU, hlt⟩ := Submodule.Quotient.norm_mk_lt (quotientCLM F φ Ω s p q U₀) hε
    exact (csInf_le hbdd ⟨U, (quotientCLM_apply U).trans hU, rfl⟩).trans_lt hlt

variable (F φ Ω s p q) in
/-- Descended `ℂ`-linear distributional realization `B^s_{p, q}(Ω; F) →ₗ[ℂ] 𝓓'(Ω, F)`. -/
def toDistrOnLM : BesovSpaceOn F φ Ω s p q →ₗ[ℂ] 𝓓'(Ω, F) :=
  (vanishingSubmodule F φ Ω s p q).liftQ
    ((toDistributionOnLM (E := E) (F := F) Ω).comp (BesovSpace.toDistrCLM F φ s p q).toLinearMap)
    (by rw [← vanishingSubmodule_def])

/-- Definitional lift formula for `HarmonicAnalysis.BesovSpaceOn.toDistrOnLM`. -/
theorem toDistrOnLM_def :
    toDistrOnLM F φ Ω s p q =
      (vanishingSubmodule F φ Ω s p q).liftQ
        ((toDistributionOnLM (E := E) (F := F) Ω).comp
          (BesovSpace.toDistrCLM F φ s p q).toLinearMap)
        (by rw [← vanishingSubmodule_def]) := by
  rfl

@[simp, grind =]
theorem toDistrOnLM_quotientCLM (u : BesovSpace F φ s p q) :
    toDistrOnLM F φ Ω s p q (quotientCLM F φ Ω s p q u) = toDistributionOnLM Ω u.toDistr := by
  rw [toDistrOnLM_def, quotientCLM_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, BesovSpace.toDistrCLM_apply]

variable (F φ Ω s p q) in
/-- **Distributional injectivity (`\label{thm:bh-domain-besov-retract}`(i)):** the descended
restriction map `B^s_{p, q}(Ω; F) →ₗ[ℂ] 𝓓'(Ω, F)` is injective. -/
theorem toDistrOnLM_injective :
    Function.Injective (toDistrOnLM F φ Ω s p q) := by
  rw [toDistrOnLM_def]
  exact LinearMap.ker_eq_bot.1
    (Submodule.ker_liftQ_eq_bot _ _ _ (by rw [vanishingSubmodule_def]))

/-! #### Domain scale inclusions (`\label{thm:bh-domain-besov-retract}`(ii)) -/

section ScaleInclusions

variable (F φ Ω p) {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q')]

/-- Continuous `ℂ`-linear domain Besov scale inclusion
`B^s_{p, q}(Ω; F) →L[ℂ] B^{s'}_{p, q'}(Ω; F)` when `s' ≤ s` and `q ≤ q'`. -/
def inclusionOfLE (hs : s' ≤ s) (hq : q ≤ q') :
    BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpaceOn F φ Ω s' p q' :=
  (vanishingSubmodule F φ Ω s p q).liftQL
    ((quotientCLM F φ Ω s' p q').comp (BesovSpace.inclusion F φ p hs hq))
    fun u hu ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        quotientCLM_apply, Submodule.Quotient.mk_eq_zero, mem_vanishingSubmodule_iff,
        BesovSpace.toDistr_inclusion]
      exact mem_vanishingSubmodule_iff.1 hu

@[simp, grind =]
theorem inclusionOfLE_quotientCLM (hs : s' ≤ s) (hq : q ≤ q') (u : BesovSpace F φ s p q) :
    inclusionOfLE F φ Ω p hs hq (quotientCLM F φ Ω s p q u) =
      quotientCLM F φ Ω s' p q' (BesovSpace.inclusion F φ p hs hq u) := by
  rw [inclusionOfLE, quotientCLM_apply, Submodule.liftQL_apply, Submodule.liftQ_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]

@[simp]
theorem toDistrOnLM_inclusionOfLE (hs : s' ≤ s) (hq : q ≤ q') (v : BesovSpaceOn F φ Ω s p q) :
    toDistrOnLM F φ Ω s' p q' (inclusionOfLE F φ Ω p hs hq v) =
      toDistrOnLM F φ Ω s p q v := by
  obtain ⟨u, rfl⟩ := quotientCLM_surjective v
  rw [inclusionOfLE_quotientCLM, toDistrOnLM_quotientCLM, toDistrOnLM_quotientCLM,
    BesovSpace.toDistr_inclusion]

variable (q q') in
/-- Continuous `ℂ`-linear domain Besov scale inclusion
`B^s_{p, q}(Ω; F) →L[ℂ] B^{s'}_{p, q'}(Ω; F)` when `s' < s` for arbitrary `1 ≤ q, q' ≤ ∞`. -/
def inclusionOfLT (hs : s' < s) :
    BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpaceOn F φ Ω s' p q' :=
  (vanishingSubmodule F φ Ω s p q).liftQL
    ((quotientCLM F φ Ω s' p q').comp (BesovSpace.inclusionOfLT F φ p q q' hs))
    fun u hu ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        quotientCLM_apply, Submodule.Quotient.mk_eq_zero, mem_vanishingSubmodule_iff,
        BesovSpace.toDistr_inclusionOfLT]
      exact mem_vanishingSubmodule_iff.1 hu

@[simp, grind =]
theorem inclusionOfLT_quotientCLM (hs : s' < s) (u : BesovSpace F φ s p q) :
    inclusionOfLT F φ Ω p q q' hs (quotientCLM F φ Ω s p q u) =
      quotientCLM F φ Ω s' p q' (BesovSpace.inclusionOfLT F φ p q q' hs u) := by
  rw [inclusionOfLT, quotientCLM_apply, Submodule.liftQL_apply, Submodule.liftQ_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]

@[simp]
theorem toDistrOnLM_inclusionOfLT (hs : s' < s) (v : BesovSpaceOn F φ Ω s p q) :
    toDistrOnLM F φ Ω s' p q' (inclusionOfLT F φ Ω p q q' hs v) =
      toDistrOnLM F φ Ω s p q v := by
  obtain ⟨u, rfl⟩ := quotientCLM_surjective v
  rw [inclusionOfLT_quotientCLM, toDistrOnLM_quotientCLM, toDistrOnLM_quotientCLM,
    BesovSpace.toDistr_inclusionOfLT]

end ScaleInclusions

/-! #### Extension retracts (`\label{thm:bh-domain-besov-retract}`(iii)) -/

section ExtensionRetract

/-- **Two-sided retract norm equivalence (`\label{thm:bh-domain-besov-retract}`(iii)):** if
`ℰ : B^s_{p, q}(Ω; F) →L[ℂ] B^s_{p, q}(E; F)` is a continuous linear right inverse of `quotientCLM`
(`quotientCLM ∘L ℰ = id`), then `‖v‖ ≤ ‖ℰ v‖ ≤ ‖ℰ‖ * ‖v‖` for every `v ∈ B^s_{p, q}(Ω; F)`. -/
theorem norm_le_extension_and_le_opNorm
    (ℰ : BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpace F φ s p q)
    (hℰ : (quotientCLM F φ Ω s p q).comp ℰ = ContinuousLinearMap.id ℂ _)
    (v : BesovSpaceOn F φ Ω s p q) :
    ‖v‖ ≤ ‖ℰ v‖ ∧ ‖ℰ v‖ ≤ ‖ℰ‖ * ‖v‖ := by
  have hv : quotientCLM F φ Ω s p q (ℰ v) = v := congrArg (fun T ↦ T v) hℰ
  refine ⟨?_, ℰ.le_opNorm v⟩
  calc ‖v‖ = ‖quotientCLM F φ Ω s p q (ℰ v)‖ := congrArg (‖·‖) hv.symm
    _ ≤ ‖ℰ v‖ := norm_quotientCLM_apply_le Ω (ℰ v)

/-- Idempotent continuous linear projection `P_Ω = ℰ ∘L q_Ω` on `B^s_{p, q}(E; F)` induced by an
extension operator `ℰ` satisfying `q_Ω ∘L ℰ = id`. -/
def retractProjCLM (ℰ : BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpace F φ s p q) :
    BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s p q :=
  ℰ.comp (quotientCLM F φ Ω s p q)

@[simp]
theorem retractProjCLM_idem (ℰ : BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpace F φ s p q)
    (hℰ : (quotientCLM F φ Ω s p q).comp ℰ = ContinuousLinearMap.id ℂ _) :
    (retractProjCLM ℰ).comp (retractProjCLM ℰ) = retractProjCLM ℰ := by
  rw [retractProjCLM, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (quotientCLM F φ Ω s p q), hℰ, ContinuousLinearMap.id_comp]

/-- Complemented Banach direct-sum decomposition
`B^s_{p, q}(E; F) ≃L[ℂ] B^s_{p, q}(Ω; F) × 𝒩^s_{p, q}(Ω)` induced by a continuous linear extension
operator `ℰ`. -/
def retractEquivOfExtension (ℰ : BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpace F φ s p q)
    (hℰ : (quotientCLM F φ Ω s p q).comp ℰ = ContinuousLinearMap.id ℂ _) :
    BesovSpace F φ s p q ≃L[ℂ]
      BesovSpaceOn F φ Ω s p q × vanishingSubmodule F φ Ω s p q :=
  have hmem (u : BesovSpace F φ s p q) :
      u - ℰ (quotientCLM F φ Ω s p q u) ∈ vanishingSubmodule F φ Ω s p q := by
    rw [← Submodule.Quotient.mk_eq_zero, ← quotientCLM_apply, map_sub]
    have hv : quotientCLM F φ Ω s p q (ℰ (quotientCLM F φ Ω s p q u)) =
        quotientCLM F φ Ω s p q u :=
      congrArg (fun T ↦ T (quotientCLM F φ Ω s p q u)) hℰ
    rw [hv, sub_self]
  let remCLM : BesovSpace F φ s p q →L[ℂ] vanishingSubmodule F φ Ω s p q :=
    (ContinuousLinearMap.id ℂ _ - retractProjCLM ℰ).codRestrict
      (vanishingSubmodule F φ Ω s p q) hmem
  ContinuousLinearEquiv.equivOfInverse
    ((quotientCLM F φ Ω s p q).prod remCLM)
    (ℰ.comp (ContinuousLinearMap.fst ℂ _ _) +
      (vanishingSubmodule F φ Ω s p q).subtypeL.comp (ContinuousLinearMap.snd ℂ _ _))
    (fun u ↦ by
      change ℰ (quotientCLM F φ Ω s p q u) + (u - retractProjCLM ℰ u) = u
      rw [retractProjCLM, ContinuousLinearMap.comp_apply, add_sub_cancel])
    (fun ⟨v, w⟩ ↦ by
      have hv : quotientCLM F φ Ω s p q (ℰ v) = v := congrArg (fun T ↦ T v) hℰ
      have hw : quotientCLM F φ Ω s p q (w : BesovSpace F φ s p q) = 0 := by
        rw [quotientCLM_apply, Submodule.Quotient.mk_eq_zero]
        exact w.2
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change quotientCLM F φ Ω s p q (ℰ v + (w : BesovSpace F φ s p q)) = v
        rw [map_add, hv, hw, add_zero]
      · change (ℰ v + (w : BesovSpace F φ s p q)) -
          ℰ (quotientCLM F φ Ω s p q (ℰ v + (w : BesovSpace F φ s p q))) =
            (w : BesovSpace F φ s p q)
        rw [map_add, hv, hw, add_zero, add_sub_cancel_left])

@[simp]
theorem retractEquivOfExtension_apply_fst
    (ℰ : BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpace F φ s p q)
    (hℰ : (quotientCLM F φ Ω s p q).comp ℰ = ContinuousLinearMap.id ℂ _)
    (u : BesovSpace F φ s p q) :
    (retractEquivOfExtension ℰ hℰ u).1 = quotientCLM F φ Ω s p q u := by
  rfl

@[simp]
theorem retractEquivOfExtension_symm_apply
    (ℰ : BesovSpaceOn F φ Ω s p q →L[ℂ] BesovSpace F φ s p q)
    (hℰ : (quotientCLM F φ Ω s p q).comp ℰ = ContinuousLinearMap.id ℂ _)
    (vw : BesovSpaceOn F φ Ω s p q × vanishingSubmodule F φ Ω s p q) :
    (retractEquivOfExtension ℰ hℰ).symm vw = ℰ vw.1 + (vw.2 : BesovSpace F φ s p q) := by
  rfl

end ExtensionRetract

/-! #### Whole-space linear isometry and nonempty open domain witnesses -/

section Witnesses

variable (F φ s p q) in
/-- On the whole space `Ω = ⊤`, `B^s_{p, q}(⊤; F)` is linearly isometric to `B^s_{p, q}(E; F)`. -/
def equivTop : BesovSpaceOn F φ (⊤ : Opens E) s p q ≃ₗᵢ[ℂ] BesovSpace F φ s p q :=
  (Submodule.quotLIEOfEq _ _ (vanishingSubmodule_top F φ s p q)).trans
    { toLinearEquiv := Submodule.quotEquivOfEqBot (⊥ : Submodule ℂ (BesovSpace F φ s p q)) rfl
      norm_map' := fun x ↦ by
        obtain ⟨u, rfl⟩ :=
          Submodule.Quotient.mk_surjective (⊥ : Submodule ℂ (BesovSpace F φ s p q)) x
        change ‖u‖ = ‖Submodule.Quotient.mk (p := (⊥ : Submodule ℂ (BesovSpace F φ s p q))) u‖
        refine le_antisymm ?_
          (Submodule.Quotient.norm_mk_le (⊥ : Submodule ℂ (BesovSpace F φ s p q)) u)
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨v, hv, hlt⟩ := Submodule.Quotient.norm_mk_lt
          (Submodule.Quotient.mk (p := (⊥ : Submodule ℂ (BesovSpace F φ s p q))) u) hε
        have hvu : v = u :=
          sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((Submodule.Quotient.eq _).1 hv))
        subst hvu
        exact hlt }

@[simp, grind =]
theorem equivTop_quotientCLM (u : BesovSpace F φ s p q) :
    equivTop F φ s p q (quotientCLM F φ (⊤ : Opens E) s p q u) = u := by
  rfl

@[simp, grind =]
theorem equivTop_symm_apply (u : BesovSpace F φ s p q) :
    (equivTop F φ s p q).symm u = quotientCLM F φ (⊤ : Opens E) s p q u := by
  rfl

/-- **Non-vacuity witness (`\label{prop:bh-domain-besov-top-witness}`):** for every nonempty open
set `Ω : Opens E` and nontrivial Banach space `F`, there is a smooth compactly supported Schwartz
function supported in `Ω` whose domain Besov class in `B^s_{p, q}(Ω; F)` has strictly positive
norm (and in particular is nonzero). -/
theorem exists_ne_zero_of_nonempty [Nontrivial F] (hΩ : (Ω : Set E).Nonempty) :
    ∃ f : 𝓢(E, F), tsupport (f : E → F) ⊆ Ω ∧
      0 < ‖quotientCLM F φ Ω s p q (SchwartzMap.toBesovSpaceCLM F φ s p q f)‖ := by
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ_supp : tsupport (χ : E → ℝ) ⊆ Ω := by
    rw [χ.tsupport_eq]
    have hlt : χ.rOut < r := by change r / 2 < r; linarith
    exact (closedBall_subset_ball hlt).trans hr_ball
  have hχv_cs : HasCompactSupport (fun x : E ↦ (χ x : ℂ) • v₀) := χ.hasCompactSupport.smul_right
  let f : 𝓢(E, F) := hχv_cs.toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := ⊤))).smul contDiff_const)
  have hf_coe : (f : E → F) = fun x ↦ (χ x : ℂ) • v₀ :=
    funext (HasCompactSupport.toSchwartzMap_toFun hχv_cs _)
  have hf_supp : tsupport (f : E → F) ⊆ Ω := by
    rw [hf_coe]
    exact ((tsupport_smul_subset_left _ _).trans
      (tsupport_comp_subset Complex.ofReal_zero _)).trans hχ_supp
  refine ⟨f, hf_supp, norm_pos_iff.2 fun h0 ↦ ?_⟩
  rw [quotientCLM_apply, Submodule.Quotient.mk_eq_zero, mem_vanishingSubmodule_iff] at h0
  let ψ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp⟩
  have hpair := congrArg (fun T : 𝓓'(Ω, F) ↦ T ψ) h0
  rw [SchwartzMap.toDistr_toBesovSpaceCLM, toDistributionOnLM_apply, zero_apply] at hpair
  have hpsi_coe : ((TestFunction.toSchwartzOnCLM Ω ψ).postcompCLM Complex.ofRealCLM : E → ℂ) =
      fun x ↦ (χ x : ℂ) := by
    ext x; simp [ψ]
  rw [SchwartzMap.coe_apply, hpsi_coe, hf_coe] at hpair
  have hsmul_eq :
      (fun x : E ↦ (χ x : ℂ) • ((χ x : ℂ) • v₀)) = fun x ↦ ((χ x ^ 2 : ℝ) : ℂ) • v₀ := by
    ext x
    rw [smul_smul, ← Complex.ofReal_mul, sq]
  rw [hsmul_eq, integral_smul_const] at hpair
  have hcont : Continuous (fun x : E ↦ χ x ^ 2) := χ.continuous.pow 2
  have hcs : HasCompactSupport (fun x : E ↦ χ x ^ 2) :=
    χ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  have hx₀_ne : χ x₀ ^ 2 ≠ 0 := by
    rw [χ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), one_pow]
    exact one_ne_zero
  have hint_pos : 0 < ∫ x : E, χ x ^ 2 :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs (fun x ↦ sq_nonneg (χ x)) hx₀_ne
  have hint_c : ∫ x : E, ((χ x ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hcomp := Complex.ofRealCLM.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport (μ := (volume : Measure E)) hcs)
    change ∫ x : E, Complex.ofRealCLM (χ x ^ 2) ≠ 0
    rw [hcomp, Complex.ofRealCLM_apply]
    exact Complex.ofReal_ne_zero.2 hint_pos.ne'
  exact smul_ne_zero hint_c hv₀ hpair

/-- Whenever `Ω` is nonempty and `F` is nontrivial, `B^s_{p, q}(Ω; F)` is a nontrivial Banach space.
-/
theorem nontrivial_of_nonempty [Nontrivial F] (hΩ : (Ω : Set E).Nonempty) :
    Nontrivial (BesovSpaceOn F φ Ω s p q) := by
  obtain ⟨f, -, hf_pos⟩ :=
    exists_ne_zero_of_nonempty (F := F) (φ := φ) (Ω := Ω) (s := s) (p := p) (q := q) hΩ
  exact ⟨⟨quotientCLM F φ Ω s p q (SchwartzMap.toBesovSpaceCLM F φ s p q f), 0,
    norm_pos_iff.1 hf_pos⟩⟩

end Witnesses

end BesovSpaceOn

end DomainBesov

end HarmonicAnalysis

end
