module

public import PaperLib.Analysis.SchauderFrame.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Representing Systems in Normed Spaces

Foundational theory of countable representing systems and absolutely representing systems in
seminormed and normed modules over normed rings and fields.

## Main definitions

* `PaperLib.NormedSpace.IsRepresentingSystem`: sequential norm representation
  `∀ v : E, ∃ c : ℕ → 𝕜, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • x n) atTop (𝓝 v)`, with
  `PaperLib.NormedSpace.isRepresentingSystem_def` and
  `PaperLib.NormedSpace.isRepresentingSystem_iff`.
* `PaperLib.NormedSpace.IsAbsRepresentingSystem`: unconditional absolutely summable representation
  `∀ v : E, ∃ c : ℕ → 𝕜, Summable (fun n ↦ ‖c n • x n‖) ∧ HasSum (fun n ↦ c n • x n) v`, with
  `PaperLib.NormedSpace.isAbsRepresentingSystem_def` and
  `PaperLib.NormedSpace.isAbsRepresentingSystem_iff`.
* `PaperLib.NormedSpace.redundantLpTwoSeq`: the redundant sequence `(e₀, e₀, e₁, e₂, ...)` in
  `lp (fun _ : ℕ ↦ ℂ) 2`.

## Main results

* Bridges from stronger expansion notions:
  * `PaperLib.NormedSpace.IsAbsRepresentingSystem.isRepresentingSystem`
  * `PaperLib.NormedSpace.IsSchauderFrame.isRepresentingSystem`
  * `PaperLib.NormedSpace.IsUnconditionalSchauderFrame.isRepresentingSystem`
  * `PaperLib.NormedSpace.isRepresentingSystem_of_schauderBasis`
  * `PaperLib.NormedSpace.isRepresentingSystem_of_isHilbertFrame`
* Operator transport and pointwise nonzero rescaling:
  * `PaperLib.NormedSpace.IsRepresentingSystem.map_surjective`,
    `PaperLib.NormedSpace.IsAbsRepresentingSystem.map_surjective`
  * `PaperLib.NormedSpace.IsRepresentingSystem.map_equiv`,
    `PaperLib.NormedSpace.isRepresentingSystem_map_equiv_iff`,
    `PaperLib.NormedSpace.isRepresentingSystem_map_linearIsometryEquiv_iff`
  * `PaperLib.NormedSpace.IsAbsRepresentingSystem.map_equiv`,
    `PaperLib.NormedSpace.isAbsRepresentingSystem_map_equiv_iff`,
    `PaperLib.NormedSpace.isAbsRepresentingSystem_map_linearIsometryEquiv_iff`
  * `PaperLib.NormedSpace.isRepresentingSystem_smul_iff`,
    `PaperLib.NormedSpace.isAbsRepresentingSystem_smul_iff`
* Necessary conditions and proper-closed-subspace obstructions:
  * `PaperLib.NormedSpace.IsRepresentingSystem.topologicalClosure_span_eq_top`
  * `PaperLib.NormedSpace.IsRepresentingSystem.separableSpace`
  * `PaperLib.NormedSpace.not_isRepresentingSystem_of_range_subset_closed_ne_top`
  * `PaperLib.NormedSpace.not_isRepresentingSystem_of_forall_mem_closed_submodule_ne_top`
* Concrete benchmarks on `lp (fun _ : ℕ ↦ ℂ) 1`, `lp (fun _ : ℕ ↦ ℂ) 2`, and
  `EuclideanSpace ℂ (Fin 2)`:
  * `PaperLib.NormedSpace.isAbsRepresentingSystem_lp_one_single`,
    `PaperLib.NormedSpace.isRepresentingSystem_lp_one_single`
  * `PaperLib.NormedSpace.isRepresentingSystem_lp_two_single`,
    `PaperLib.NormedSpace.not_isAbsRepresentingSystem_lp_two_single`,
    `PaperLib.NormedSpace.isAbsRepresentingSystem_euclideanSpace_fin_two`
  * `PaperLib.NormedSpace.isRepresentingSystem_redundantLpTwoSeq`,
    `PaperLib.NormedSpace.exists_ne_coeff_tendsto_zero_redundantLpTwoSeq`
  * `PaperLib.NormedSpace.not_isRepresentingSystem_lp_two_shift`

## References

* Yu. F. Korobeinik, *Representing systems*, Russian Mathematical Surveys 36 (1981), no. 1,
  75–137, DOI: 10.1070/rm1981v036n01abeh002542.
* Yu. F. Korobeĭnik, *Inductive and Projective Topologies. Sufficient Sets and Representing
  Systems*, Mathematics of the USSR-Izvestiya 28 (1987), no. 3, 529–554,
  DOI: 10.1070/im1987v028n03abeh000896.
* I. Singer, *Bases in Banach Spaces I*, Springer, Berlin–Heidelberg, 1970,
  DOI: 10.1007/978-3-642-51633-7.
* I. Singer, *Bases in Banach Spaces II*, Springer, Berlin–Heidelberg, 1981,
  DOI: 10.1007/978-3-642-67844-8.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### Definitions and basic API -/

section Defs

variable (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- A sequence `x : ℕ → E` is a *representing system* for `E` over `𝕜` if every vector `v : E`
admits a scalar sequence `c : ℕ → 𝕜` whose sequential partial sums `∑ n ∈ Finset.range N, c n • x n`
converge to `v`. -/
def IsRepresentingSystem (x : ℕ → E) : Prop :=
  ∀ v : E, ∃ c : ℕ → 𝕜, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • x n) atTop (𝓝 v)

/-- A sequence `x : ℕ → E` is an *absolutely representing system* for `E` over `𝕜` if every vector
`v : E` admits a scalar sequence `c : ℕ → 𝕜` such that `∑' n, ‖c n • x n‖ < ∞` and `c n • x n` has
unconditional sum `v`. -/
def IsAbsRepresentingSystem (x : ℕ → E) : Prop :=
  ∀ v : E, ∃ c : ℕ → 𝕜, Summable (fun n ↦ ‖c n • x n‖) ∧ HasSum (fun n ↦ c n • x n) v

variable {𝕜} {x : ℕ → E}

lemma isRepresentingSystem_def : IsRepresentingSystem 𝕜 x ↔
    ∀ v : E, ∃ c : ℕ → 𝕜, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • x n) atTop (𝓝 v) :=
  Iff.rfl

@[grind =]
lemma isRepresentingSystem_iff : IsRepresentingSystem 𝕜 x ↔
    ∀ v : E, ∃ c : ℕ → 𝕜, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • x n) atTop (𝓝 v) :=
  Iff.rfl

lemma isAbsRepresentingSystem_def : IsAbsRepresentingSystem 𝕜 x ↔
    ∀ v : E, ∃ c : ℕ → 𝕜, Summable (fun n ↦ ‖c n • x n‖) ∧ HasSum (fun n ↦ c n • x n) v :=
  Iff.rfl

@[grind =]
lemma isAbsRepresentingSystem_iff : IsAbsRepresentingSystem 𝕜 x ↔
    ∀ v : E, ∃ c : ℕ → 𝕜, Summable (fun n ↦ ‖c n • x n‖) ∧ HasSum (fun n ↦ c n • x n) v :=
  Iff.rfl

/-- Every absolutely representing system is a representing system. -/
theorem IsAbsRepresentingSystem.isRepresentingSystem (hx : IsAbsRepresentingSystem 𝕜 x) :
    IsRepresentingSystem 𝕜 x :=
  fun v ↦ let ⟨c, _, hc⟩ := hx v; ⟨c, hc.tendsto_sum_nat⟩

end Defs

/-! ### Bridges from Schauder frames, Schauder bases, and Hilbert frames -/

section Bridges

/-- The primal sequence of any Schauder frame is a representing system. -/
theorem IsSchauderFrame.isRepresentingSystem {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hf : IsSchauderFrame 𝕜 a bDual) : IsRepresentingSystem 𝕜 a :=
  fun v ↦ ⟨fun n ↦ bDual n v, isSchauderFrame_iff.mp hf v⟩

/-- The primal sequence of any unconditional Schauder frame is a representing system. -/
theorem IsUnconditionalSchauderFrame.isRepresentingSystem {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) :
    IsRepresentingSystem 𝕜 a :=
  IsSchauderFrame.isRepresentingSystem hf.isSchauderFrame

/-- Every `ℕ`-indexed Schauder basis of a normed space is a representing system. -/
theorem isRepresentingSystem_of_schauderBasis {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X) :
    IsRepresentingSystem 𝕜 b :=
  fun v ↦ ⟨fun n ↦ b.coord n v, by simpa only [SchauderBasis.proj_apply] using b.tendsto_proj v⟩

/-- Every `ℕ`-indexed `(A, B)`-Hilbert frame in a Hilbert space is a representing system, via
canonical dual frame analysis followed by Bessel synthesis. -/
theorem isRepresentingSystem_of_isHilbertFrame {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {v : ℕ → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) : IsRepresentingSystem 𝕜 v := by
  intro x
  let c := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x
  refine ⟨fun n ↦ (c : ℕ → 𝕜) n, ?_⟩
  have hsum : HasSum (fun n ↦ (c : ℕ → 𝕜) n • v n) x := by
    simpa only [c, hf.synthesisCLM_dualFamily_analysisCLM] using
      hf.isBesselFamily.hasSum_synthesisCLM c
  exact hsum.tendsto_sum_nat

end Bridges

/-! ### Transport along surjective operators, equivalences, and rescalings -/

section Transport

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Surjective continuous linear images preserve `IsRepresentingSystem`. -/
theorem IsRepresentingSystem.map_surjective {x : ℕ → E} (hx : IsRepresentingSystem 𝕜 x)
    (T : E →L[𝕜] F) (hT : Function.Surjective T) :
    IsRepresentingSystem 𝕜 (fun n ↦ T (x n)) := by
  intro w
  obtain ⟨v, rfl⟩ := hT w
  obtain ⟨c, hc⟩ := hx v
  refine ⟨c, ?_⟩
  have hfun : (fun N ↦ T (∑ n ∈ Finset.range N, c n • x n)) =
      fun N ↦ ∑ n ∈ Finset.range N, c n • T (x n) := by
    ext N; simp [map_sum, map_smul]
  simpa only [Function.comp_def, hfun] using (T.continuous.tendsto v).comp hc

/-- Surjective continuous linear images preserve `IsAbsRepresentingSystem`. -/
theorem IsAbsRepresentingSystem.map_surjective {x : ℕ → E} (hx : IsAbsRepresentingSystem 𝕜 x)
    (T : E →L[𝕜] F) (hT : Function.Surjective T) :
    IsAbsRepresentingSystem 𝕜 (fun n ↦ T (x n)) := by
  intro w
  obtain ⟨v, rfl⟩ := hT w
  obtain ⟨c, hsum_norm, hhasSum⟩ := hx v
  refine ⟨c, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum_norm.mul_left ‖T‖)
    simpa only [map_smul] using T.le_opNorm (c n • x n)
  · simpa only [Function.comp_def, map_smul, ContinuousLinearMap.coe_coe] using
      hhasSum.map T.toLinearMap T.continuous

/-- Transporting `IsRepresentingSystem` along a continuous linear equivalence `e : E ≃L[𝕜] F`. -/
theorem IsRepresentingSystem.map_equiv {x : ℕ → E} (hx : IsRepresentingSystem 𝕜 x)
    (e : E ≃L[𝕜] F) : IsRepresentingSystem 𝕜 (fun n ↦ e (x n)) :=
  hx.map_surjective e.toContinuousLinearMap e.surjective

/-- Invariance of `IsRepresentingSystem` under a continuous linear equivalence `e : E ≃L[𝕜] F`. -/
theorem isRepresentingSystem_map_equiv_iff {x : ℕ → E} (e : E ≃L[𝕜] F) :
    IsRepresentingSystem 𝕜 (fun n ↦ e (x n)) ↔ IsRepresentingSystem 𝕜 x :=
  ⟨fun h ↦ by simpa using h.map_equiv e.symm, fun h ↦ h.map_equiv e⟩

/-- Invariance of `IsRepresentingSystem` under a surjective linear isometry `e : E ≃ₗᵢ[𝕜] F`. -/
theorem isRepresentingSystem_map_linearIsometryEquiv_iff {x : ℕ → E} (e : E ≃ₗᵢ[𝕜] F) :
    IsRepresentingSystem 𝕜 (fun n ↦ e (x n)) ↔ IsRepresentingSystem 𝕜 x :=
  isRepresentingSystem_map_equiv_iff e.toContinuousLinearEquiv

/-- Transporting `IsAbsRepresentingSystem` along a continuous linear equivalence `e : E ≃L[𝕜] F`. -/
theorem IsAbsRepresentingSystem.map_equiv {x : ℕ → E} (hx : IsAbsRepresentingSystem 𝕜 x)
    (e : E ≃L[𝕜] F) : IsAbsRepresentingSystem 𝕜 (fun n ↦ e (x n)) :=
  hx.map_surjective e.toContinuousLinearMap e.surjective

/-- Invariance of `IsAbsRepresentingSystem` under a continuous linear equivalence
`e : E ≃L[𝕜] F`. -/
theorem isAbsRepresentingSystem_map_equiv_iff {x : ℕ → E} (e : E ≃L[𝕜] F) :
    IsAbsRepresentingSystem 𝕜 (fun n ↦ e (x n)) ↔ IsAbsRepresentingSystem 𝕜 x :=
  ⟨fun h ↦ by simpa using h.map_equiv e.symm, fun h ↦ h.map_equiv e⟩

/-- Invariance of `IsAbsRepresentingSystem` under a surjective linear isometry `e : E ≃ₗᵢ[𝕜] F`. -/
theorem isAbsRepresentingSystem_map_linearIsometryEquiv_iff {x : ℕ → E} (e : E ≃ₗᵢ[𝕜] F) :
    IsAbsRepresentingSystem 𝕜 (fun n ↦ e (x n)) ↔ IsAbsRepresentingSystem 𝕜 x :=
  isAbsRepresentingSystem_map_equiv_iff e.toContinuousLinearEquiv

end Transport

section Rescaling

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Pointwise rescaling by nonzero scalars `a : ℕ → 𝕜` preserves and reflects
`IsRepresentingSystem`. -/
theorem isRepresentingSystem_smul_iff {x : ℕ → E} {a : ℕ → 𝕜} (ha : ∀ n, a n ≠ 0) :
    IsRepresentingSystem 𝕜 (fun n ↦ a n • x n) ↔ IsRepresentingSystem 𝕜 x := by
  refine ⟨fun hx v ↦ ?_, fun hx v ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hx v
    refine ⟨fun n ↦ c n * a n, ?_⟩
    simpa only [mul_smul] using hc
  · obtain ⟨c, hc⟩ := hx v
    refine ⟨fun n ↦ c n * (a n)⁻¹, ?_⟩
    have hterm : ∀ n, (c n * (a n)⁻¹) • (a n • x n) = c n • x n := fun n ↦ by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (ha n), mul_one]
    simpa only [hterm] using hc

/-- Pointwise rescaling by nonzero scalars `a : ℕ → 𝕜` preserves and reflects
`IsAbsRepresentingSystem`. -/
theorem isAbsRepresentingSystem_smul_iff {x : ℕ → E} {a : ℕ → 𝕜} (ha : ∀ n, a n ≠ 0) :
    IsAbsRepresentingSystem 𝕜 (fun n ↦ a n • x n) ↔ IsAbsRepresentingSystem 𝕜 x := by
  refine ⟨fun hx v ↦ ?_, fun hx v ↦ ?_⟩
  · obtain ⟨c, hsum, hhas⟩ := hx v
    refine ⟨fun n ↦ c n * a n, ?_, ?_⟩
    · simpa only [mul_smul] using hsum
    · simpa only [mul_smul] using hhas
  · obtain ⟨c, hsum, hhas⟩ := hx v
    have hterm : ∀ n, (c n * (a n)⁻¹) • (a n • x n) = c n • x n := fun n ↦ by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (ha n), mul_one]
    exact ⟨fun n ↦ c n * (a n)⁻¹, by simpa only [hterm] using hsum,
      by simpa only [hterm] using hhas⟩

end Rescaling

/-! ### Necessary conditions and proper-closed-subspace obstructions -/

section Obstructions

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- The closed `𝕜`-linear span of any representing system is the whole space `⊤`. -/
theorem IsRepresentingSystem.topologicalClosure_span_eq_top [ContinuousConstSMul 𝕜 E] {x : ℕ → E}
    (hx : IsRepresentingSystem 𝕜 x) :
    (Submodule.span 𝕜 (Set.range x)).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨c, hc⟩ := hx v
  exact mem_closure_of_tendsto hc (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n)))

/-- Any seminormed module with continuous scalar multiplication over a separable seminormed ring
that admits a representing system is separable. -/
theorem IsRepresentingSystem.separableSpace [ContinuousSMul 𝕜 E] [SeparableSpace 𝕜]
    {x : ℕ → E} (hx : IsRepresentingSystem 𝕜 x) : SeparableSpace E := by
  rw [← isSeparable_univ_iff]
  have htop : closure (Submodule.span 𝕜 (Set.range x) : Set E) = Set.univ := by
    simpa [Submodule.topologicalClosure_coe] using
      congrArg (fun M : Submodule 𝕜 E ↦ (M : Set E)) hx.topologicalClosure_span_eq_top
  rw [← htop]
  exact (Set.countable_range x).isSeparable.span.closure

/-- Proper-closed-submodule obstruction: if `Set.range x` is contained in a proper closed submodule
`S ≠ ⊤`, then `x` is not a representing system for `E`. -/
theorem not_isRepresentingSystem_of_range_subset_closed_ne_top [ContinuousConstSMul 𝕜 E]
    {x : ℕ → E} (S : Submodule 𝕜 E) (hS_closed : IsClosed (S : Set E)) (hS_ne_top : S ≠ ⊤)
    (hrange : Set.range x ⊆ (S : Set E)) : ¬ IsRepresentingSystem 𝕜 x := by
  intro hx
  have hle : (Submodule.span 𝕜 (Set.range x)).topologicalClosure ≤ S :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hrange) hS_closed
  rw [hx.topologicalClosure_span_eq_top, top_le_iff] at hle
  exact hS_ne_top hle

/-- Pointwise convenience form of `not_isRepresentingSystem_of_range_subset_closed_ne_top`: if every
`x n` belongs to a proper closed submodule `S ≠ ⊤`, then `x` is not a representing system. -/
theorem not_isRepresentingSystem_of_forall_mem_closed_submodule_ne_top [ContinuousConstSMul 𝕜 E]
    {x : ℕ → E} (S : Submodule 𝕜 E) (hS_closed : IsClosed (S : Set E)) (hS_ne_top : S ≠ ⊤)
    (hmem : ∀ n, x n ∈ S) : ¬ IsRepresentingSystem 𝕜 x :=
  not_isRepresentingSystem_of_range_subset_closed_ne_top S hS_closed hS_ne_top
    (Set.range_subset_iff.mpr hmem)

end Obstructions

/-! ### Positive, non-uniqueness, separation, and negative witnesses on `ℓ¹(ℕ, ℂ)` and `ℓ²(ℕ, ℂ)` -/

section Witnesses

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 1`: the standard unit vectors form an absolutely
representing system over `ℂ`. -/
theorem isAbsRepresentingSystem_lp_one_single :
    IsAbsRepresentingSystem ℂ (fun n : ℕ ↦ lp.single (1 : ℝ≥0∞) n (1 : ℂ)) := by
  intro v
  refine ⟨fun n ↦ v n, ?_, ?_⟩
  · have hnorm : (fun n : ℕ ↦ ‖v n • lp.single (E := fun _ : ℕ ↦ ℂ) (1 : ℝ≥0∞) n (1 : ℂ)‖) =
        fun n ↦ ‖v n‖ := by
      ext n; simp [← lp.single_smul, lp.norm_single]
    rw [hnorm]
    exact (lp.hasSum_norm_one v).summable
  · simpa only [← lp.single_smul, smul_eq_mul, mul_one] using
      lp.hasSum_single (p := 1) (by norm_num) v

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 1`: the standard unit vectors form a representing
system over `ℂ`. -/
theorem isRepresentingSystem_lp_one_single :
    IsRepresentingSystem ℂ (fun n : ℕ ↦ lp.single (1 : ℝ≥0∞) n (1 : ℂ)) :=
  isAbsRepresentingSystem_lp_one_single.isRepresentingSystem

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the standard orthonormal basis vectors form a
representing system over `ℂ`. -/
theorem isRepresentingSystem_lp_two_single :
    IsRepresentingSystem ℂ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)) :=
  IsSchauderFrame.isRepresentingSystem (isSchauderFrame_lp_two ℂ)

/-- Separation witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the standard orthonormal basis vectors do *not*
form an absolutely representing system over `ℂ`, witnessed by the harmonic vector
`n ↦ ((n + 1 : ℂ)⁻¹)`. -/
theorem not_isAbsRepresentingSystem_lp_two_single :
    ¬ IsAbsRepresentingSystem ℂ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)) := by
  intro habs
  have hmem : Memℓp (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹)) 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    rw [h2]
    have hfun : (fun n : ℕ ↦ ‖((n + 1 : ℂ)⁻¹)‖ ^ (2 : ℝ)) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      ext n
      have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.rpow_two, inv_pow]
    rw [hfun]
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ ((n + 1 : ℂ)⁻¹), hmem⟩
  obtain ⟨c, hsum, hhas⟩ := habs v
  have hc_eq : ∀ m : ℕ, c m = ((m + 1 : ℂ)⁻¹) := fun m ↦ by
    let ev := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m
    have hev : HasSum (fun n : ℕ ↦ ev (c n • lp.single (2 : ℝ≥0∞) n (1 : ℂ))) (ev v) := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_coe] using
        hhas.map ev.toLinearMap ev.continuous
    have hsingle : HasSum (fun n : ℕ ↦ ev (c n • lp.single (2 : ℝ≥0∞) n (1 : ℂ))) (c m) := by
      convert hasSum_single m (f := fun n : ℕ ↦ ev (c n • lp.single (2 : ℝ≥0∞) n (1 : ℂ)))
        (fun n hnm ↦ by
          rw [map_smul, lp.evalCLM_apply, lp.single_apply_ne _ _ _ hnm.symm, smul_zero]) using 1
      simp [ev, lp.evalCLM_apply]
    exact (hsingle.unique hev).trans rfl
  have hdiv : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) := by
    refine hsum.congr fun n ↦ ?_
    have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    have hp : (0 : ℝ≥0∞) < 2 := by norm_num
    dsimp only
    rw [hc_eq n, ← lp.single_smul, smul_eq_mul, mul_one, lp.norm_single hp, hcast, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hdiv)

/-- Positive finite-dimensional Hilbert witness on `EuclideanSpace ℂ (Fin 2)`: the padded standard
orthonormal basis `(e₀, e₁, 0, 0, ...)` is an absolutely representing system over `ℂ`. -/
theorem isAbsRepresentingSystem_euclideanSpace_fin_two :
    IsAbsRepresentingSystem ℂ
      (fun n : ℕ ↦ if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : ℂ) else
        (0 : EuclideanSpace ℂ (Fin 2))) := by
  let bDual : ℕ → StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) := fun n ↦
    if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℂ) ⟨n, h⟩ else 0
  intro v
  refine ⟨fun n ↦ bDual n v, ?_,
    isUnconditionalSchauderFrame_iff.mp (isUnconditionalSchauderFrame_euclideanSpace_fin_two ℂ) v⟩
  refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ ?_
  have hge : ¬ n < 2 := by simpa [Finset.mem_range] using hn
  simp only [dite_eq_right hge, smul_zero, norm_zero]

/-- The redundant `ℓ²(ℕ, ℂ)` sequence `(e₀, e₀, e₁, e₂, ...)` obtained by prepending `e₀` to the
standard orthonormal basis of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def redundantLpTwoSeq : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => lp.single 2 0 1
  | n + 1 => lp.single 2 n 1

lemma redundantLpTwoSeq_def (n : ℕ) :
    redundantLpTwoSeq n = match n with
      | 0 => lp.single 2 0 1
      | k + 1 => lp.single 2 k 1 := by
  unfold redundantLpTwoSeq; rfl

@[simp, grind =]
lemma redundantLpTwoSeq_zero : redundantLpTwoSeq 0 = lp.single 2 0 1 := by
  unfold redundantLpTwoSeq; rfl

@[simp, grind =]
lemma redundantLpTwoSeq_succ (n : ℕ) : redundantLpTwoSeq (n + 1) = lp.single 2 n 1 := by
  unfold redundantLpTwoSeq; rfl

/-- Positive witness: `redundantLpTwoSeq` is a representing system for `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isRepresentingSystem_redundantLpTwoSeq :
    IsRepresentingSystem ℂ redundantLpTwoSeq := by
  intro v
  let c : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => v k
  refine ⟨c, ?_⟩
  have hshift : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), c n • redundantLpTwoSeq n =
      ∑ k ∈ Finset.range N, v k • lp.single (2 : ℝ≥0∞) k (1 : ℂ) := fun N ↦ by
    rw [Finset.sum_range_succ']
    simp [c]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [hshift, lp.evalCLM_apply] using isSchauderFrame_iff.mp (isSchauderFrame_lp_two ℂ) v

/-- Non-uniqueness witness: `redundantLpTwoSeq` admits two distinct scalar sequences (`0` and
`(1, -1, 0, 0, ...)`) whose partial sums both converge to `0` in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem exists_ne_coeff_tendsto_zero_redundantLpTwoSeq :
    ∃ c₁ c₂ : ℕ → ℂ, c₁ ≠ c₂ ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c₁ n • redundantLpTwoSeq n) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c₂ n • redundantLpTwoSeq n) atTop (𝓝 0) := by
  let c₁ : ℕ → ℂ := 0
  let c₂ : ℕ → ℂ
    | 0 => 1
    | 1 => -1
    | _ + 2 => 0
  refine ⟨c₁, c₂, ?_, ?_, ?_⟩
  · intro h
    have h0 : c₁ 0 = c₂ 0 := congrFun h 0
    simp [c₁, c₂] at h0
  · simp [c₁]
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
    dsimp only
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := Nat.exists_eq_add_of_le' hN
    induction k with
    | zero =>
      simp [Finset.sum_range_succ, c₂]
    | succ k ih =>
      have ih' := ih (by omega)
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_range_succ, ← ih']
      simp [c₂]

/-- Negative witness: the shifted basis `n ↦ lp.single 2 (n + 1) 1` is not a representing system
for `lp (fun _ : ℕ ↦ ℂ) 2`, via the proper closed hyperplane `ker (lp.evalCLM ℂ _ 2 0)`. -/
theorem not_isRepresentingSystem_lp_two_shift :
    ¬ IsRepresentingSystem ℂ
      (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) (n + 1) (1 : ℂ)) := by
  let ev₀ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
  let S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := LinearMap.ker ev₀.toLinearMap
  have hclosed : IsClosed (S : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := ev₀.isClosed_ker
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) 0 (1 : ℂ) ∈ S :=
      htop.symm ▸ Submodule.mem_top
    have h0 : ev₀ (lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) 0 (1 : ℂ)) = 0 :=
      LinearMap.mem_ker.mp hmem
    simp [ev₀, lp.evalCLM_apply] at h0
  exact not_isRepresentingSystem_of_forall_mem_closed_submodule_ne_top S hclosed hne fun n ↦ by
    change ev₀ (lp.single (E := fun _ : ℕ ↦ ℂ) (2 : ℝ≥0∞) (n + 1) (1 : ℂ)) = 0
    simp [ev₀, lp.evalCLM_apply]

end Witnesses

end PaperLib.NormedSpace
