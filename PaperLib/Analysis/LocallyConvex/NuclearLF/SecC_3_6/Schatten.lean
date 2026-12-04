/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Schatten–von Neumann Ideal Structure, Rank-One Formulas, and Projection Families

This module develops the structural API for the finite-exponent Schatten–von Neumann classes
$\mathcal{S}_p(E, F)$ ($1 \le p < \infty$) between complete Hilbert spaces over $\mathbb{R}$ or
$\mathbb{C}$, building directly on `TauCeti.OperatorIdealFamily.schatten`,
`TauCeti.OperatorIdealFamily.traceClass`, `TauCeti.OperatorIdealFamily.hilbertSchmidt`,
`PaperLib.Analysis.OperatorIdeal.SchattenHolder`, and
`PaperLib.Analysis.OperatorIdeal.NuclearTraceClass`:

1. **Compactness and real norm formula:** every operator in $\mathcal{S}_p(E, F)$ is compact,
   and its carrier norm equals $(\sum_n a_n(T)^p)^{1/p}$.
2. **Rank-one and finite-rank operators:** finite-rank operators lie in every $\mathcal{S}_p(E, F)$,
   have exact rank-one gauge $\|v \otimes u^*\|_{\mathcal{S}_p} = \|v\| \|u\|$, and decompose as
   finite sums of rank-one operators (`ContinuousLinearMap.eq_sum_rankOne_of_hasFiniteRange`).
3. **Bimodule continuous linear maps and cross-universe adjoint isometry:** bundled bounded linear
   operators `schattenCompLeftCLM` and `schattenCompRightCLM` on the Schatten Banach carriers,
   together with the conjugate-linear isometric equivalence `schattenAdjointEquiv`.
4. **Endpoints $p = 1, 2$:** bridges to `TauCeti.nuclearOperators`,
   `ContinuousLinearMap.IsHilbertSchmidt`, and the exact identity
   $\|T^\dagger T\|_1 = \|T T^\dagger\|_1 = \|T\|_2^2$ on all bounded Hilbert-space operators.
5. **Orthogonal projection families and Hilbert sums:** finite sums of pairwise orthogonal star
   projections are star projections (hence contractions), and every `IsHilbertSum` yields a
   pairwise orthogonal family of star projections summing strongly to the identity.

## Main declarations

- `TauCeti.OperatorIdealFamily.isCompactOperator_of_gauge_schatten_lt_top`,
  `TauCeti.OperatorIdealFamily.isCompactOperator_of_mem_schatten`,
  `TauCeti.OperatorIdealFamily.toReal_gauge_schatten_eq`,
  `TauCeti.OperatorIdealFamily.norm_schatten_carrier_eq`
- `TauCeti.OperatorIdealFamily.gauge_schatten_eq_of_rank_le`,
  `TauCeti.OperatorIdealFamily.mem_schatten_of_rank_le`,
  `TauCeti.OperatorIdealFamily.mem_schatten_of_hasFiniteRange`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_smulRight`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_rankOne`,
  `TauCeti.OperatorIdealFamily.schattenRankOne`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_adjoint`,
  `TauCeti.OperatorIdealFamily.adjoint_mem_schatten_iff`,
  `TauCeti.OperatorIdealFamily.schattenAdjointEquiv`
- `TauCeti.OperatorIdealFamily.gauge_schatten_comp_left_le`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_comp_right_le`,
  `TauCeti.OperatorIdealFamily.schattenCompLeftCLM`,
  `TauCeti.OperatorIdealFamily.schattenCompRightCLM`
- `TauCeti.OperatorIdealFamily.mem_schatten_one_iff_mem_nuclearOperators`,
  `TauCeti.OperatorIdealFamily.mem_schatten_two_iff_isHilbertSchmidt`,
  `TauCeti.OperatorIdealFamily.gauge_traceClass_adjoint_comp_self`,
  `TauCeti.OperatorIdealFamily.gauge_traceClass_comp_self_adjoint`,
  `TauCeti.OperatorIdealFamily.adjoint_comp_self_mem_traceClass_iff_isHilbertSchmidt`,
  `TauCeti.OperatorIdealFamily.comp_self_adjoint_mem_traceClass_iff_isHilbertSchmidt`
- `ContinuousLinearMap.eq_sum_rankOne_of_hasFiniteRange`,
  `IsStarProjection.finset_sum`, `IsStarProjection.norm_finset_sum_le_one`,
  `LinearIsometry.isStarProjection_comp_adjoint`,
  `IsHilbertSum.pairwise_comp_adjoint_eq_zero`,
  `IsHilbertSum.hasSum_comp_adjoint_apply`
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace TauCeti

namespace OperatorIdealFamily

/-! ### Compactness and real norm formula for Schatten classes -/

section BasicSchatten

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every bounded operator with finite Schatten `p` gauge (`1 ≤ p`) is compact. -/
theorem isCompactOperator_of_gauge_schatten_lt_top {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : (schatten.{u, v, w} 𝕜 p hp).gauge T < ∞) :
    IsCompactOperator T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hTmem : T ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
    rwa [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply]
  have hsum : Summable (fun n ↦ T.singularValue n ^ p) :=
    (mem_finiteSubmodule_schatten_iff p hp T).mp hTmem
  have hsumR : Summable (fun n ↦ (T.singularValue n : ℝ) ^ p) := by
    simpa only [NNReal.coe_rpow] using NNReal.summable_coe.mpr hsum
  have hpow : Tendsto (fun n ↦ (T.singularValue n : ℝ) ^ p) atTop (𝓝 0) :=
    hsumR.tendsto_atTop_zero
  have hcont : Continuous fun x : ℝ ↦ x ^ (1 / p) :=
    Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)
  have hlim : Tendsto (fun n ↦ (T.singularValue n : ℝ)) atTop (𝓝 0) := by
    have hcomp := (hcont.tendsto 0).comp hpow
    rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hcomp
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, ← Real.rpow_mul (NNReal.coe_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue
    (NNReal.tendsto_coe.mp (by simpa only [NNReal.coe_zero] using hlim))

/-- Every operator in the Schatten `p` ideal (`1 ≤ p`) is compact. -/
theorem isCompactOperator_of_mem_schatten {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : T ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule) :
    IsCompactOperator T :=
  isCompactOperator_of_gauge_schatten_lt_top hp
    (by simpa only [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] using hT)

/-- **Real norm formula for the Schatten `p` gauge.** For an operator in the Schatten `p` ideal,
the finite real value of its Schatten gauge is `(∑' n, (aₙ(T) : ℝ) ^ p) ^ (1 / p)`. -/
theorem toReal_gauge_schatten_eq {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : T ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule) :
    ((schatten.{u, v, w} 𝕜 p hp).gauge T).toReal =
      (∑' n, (T.singularValue n : ℝ) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum : Summable (fun n ↦ (T.singularValue n : ℝ) ^ p) := by
    simpa only [NNReal.coe_rpow] using
      NNReal.summable_coe.mpr ((mem_finiteSubmodule_schatten_iff p hp T).mp hT)
  have hterm (n : ℕ) : (T.singularValue n : ℝ≥0∞) ^ p =
      ENNReal.ofReal ((T.singularValue n : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp0.le, ENNReal.ofReal_coe_nnreal]
  rw [gauge_schatten, ← ENNReal.toReal_rpow]
  congr 1
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p)]

/-- **Schatten carrier norm formula.** The norm of `T` in the Schatten `p` Banach space is
`(∑' n, (aₙ(T) : ℝ) ^ p) ^ (1 / p)`. -/
theorem norm_schatten_carrier_eq {p : ℝ} (hp : 1 ≤ p)
    (T : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    ‖T‖ = (∑' n, (T.toContinuousLinearMap.singularValue n : ℝ) ^ p) ^ (1 / p) := by
  rw [OperatorGauge.Carrier.norm_def, operatorGauge_apply]
  exact toReal_gauge_schatten_eq hp T.mem_finiteSubmodule

/-! ### Rank-one and finite-rank Schatten formulas -/

/-- A rank cutoff reduces the Schatten `p` gauge to a finite sum of `p`-th powers of approximation
numbers. -/
theorem gauge_schatten_eq_of_rank_le {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F} {k : ℕ}
    (hT : T.rank ≤ k) :
    (schatten.{u, v, w} 𝕜 p hp).gauge T =
      (∑ n ∈ Finset.range k, (T.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [gauge_schatten]
  congr 1
  refine tsum_eq_sum fun n hn ↦ ?_
  have hkn : k ≤ n := by simpa using hn
  rw [T.singularValue_eq_zero_of_rank_le (hT.trans (Nat.cast_le.mpr hkn))]
  simp [ENNReal.zero_rpow_of_pos hp0]

/-- Bounded operators of rank at most `k` belong to every Schatten class `S_p` (`1 ≤ p`). -/
theorem mem_schatten_of_rank_le {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F} {k : ℕ} (hT : T.rank ≤ k) :
    T ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_schatten_eq_of_rank_le hp hT]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) <|
    (ENNReal.sum_lt_top.mpr fun n _ ↦
      ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.coe_ne_top).ne

/-- Every finite-rank continuous linear map belongs to every Schatten class `S_p` (`1 ≤ p`). -/
theorem mem_schatten_of_hasFiniteRange {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange) :
    T ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
  have hfin : Module.Finite 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) := Module.Finite.iff_fg.mpr hT
  have hrank : T.rank ≤ Module.finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) :=
    (Module.finrank_eq_rank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F))).ge
  exact mem_schatten_of_rank_le hp hrank

/-- **Rank-one Schatten gauge formula (`smulRight`).** For every `1 ≤ p`,
`‖f.smulRight y‖_{S_p} = ‖f‖ * ‖y‖` in `ℝ≥0∞`. -/
theorem gauge_schatten_smulRight {p : ℝ} (hp : 1 ≤ p) (f : StrongDual 𝕜 E) (y : F) :
    (schatten.{u, v, w} 𝕜 p hp).gauge (f.smulRight y) = ‖f‖ₑ * ‖y‖ₑ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr : (f.smulRight y).rank ≤ 1 := by
    calc
      _ ≤ Module.rank 𝕜 (Submodule.span 𝕜 ({y} : Set F)) :=
        Submodule.rank_mono (by
          rintro _ ⟨x, rfl⟩
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y)))
      _ ≤ 1 := by simpa using rank_span_le ({y} : Set F)
  rw [gauge_schatten_eq_of_rank_le hp hr, Finset.sum_range_one,
    ContinuousLinearMap.singularValue_zero, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one, ← eNorm_eq_nnNorm, ← ofReal_norm, ContinuousLinearMap.norm_smulRight_apply,
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- **Rank-one Schatten gauge formula (`rankOne`).** For every `1 ≤ p`,
`‖rankOne 𝕜 v u‖_{S_p} = ‖v‖ * ‖u‖` in `ℝ≥0∞`. -/
theorem gauge_schatten_rankOne {p : ℝ} (hp : 1 ≤ p) (v : F) (u : E) :
    (schatten.{u, v, w} 𝕜 p hp).gauge (rankOne 𝕜 v u) = ‖v‖ₑ * ‖u‖ₑ := by
  rw [rankOne_def, gauge_schatten_smulRight, mul_comm, ← ofReal_norm (innerSL 𝕜 u),
    innerSL_apply_norm, ofReal_norm]

/-- Every operator `f.smulRight y` belongs to the Schatten `p` ideal. -/
theorem smulRight_mem_schatten {p : ℝ} (hp : 1 ≤ p) (f : StrongDual 𝕜 E) (y : F) :
    f.smulRight y ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_schatten_smulRight]
  exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top

/-- Every rank-one operator `rankOne 𝕜 v u` belongs to the Schatten `p` ideal. -/
theorem rankOne_mem_schatten {p : ℝ} (hp : 1 ≤ p) (v : F) (u : E) :
    rankOne 𝕜 v u ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_schatten_rankOne]
  exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top

variable (𝕜) in
/-- The rank-one operator `rankOne 𝕜 v u` packaged as an element of the Schatten `p` Banach
space. -/
noncomputable def schattenRankOne (p : ℝ) (hp : 1 ≤ p) (v : F) (u : E) :
    ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier :=
  ⟨rankOne 𝕜 v u, rankOne_mem_schatten hp v u⟩

/-- Definitional characterization of `schattenRankOne`. -/
theorem schattenRankOne_def (p : ℝ) (hp : 1 ≤ p) (v : F) (u : E) :
    schattenRankOne 𝕜 p hp v u = ⟨rankOne 𝕜 v u, rankOne_mem_schatten hp v u⟩ := (rfl)

/-- The underlying bounded operator of `schattenRankOne 𝕜 p hp v u` is `rankOne 𝕜 v u`. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenRankOne (p : ℝ) (hp : 1 ≤ p) (v : F) (u : E) :
    (schattenRankOne 𝕜 p hp v u).toContinuousLinearMap = rankOne 𝕜 v u := (rfl)

/-- The Schatten `p` norm of `schattenRankOne 𝕜 p hp v u` is `‖v‖ * ‖u‖`. -/
@[simp]
theorem norm_schattenRankOne (p : ℝ) (hp : 1 ≤ p) (v : F) (u : E) :
    ‖schattenRankOne 𝕜 p hp v u‖ = ‖v‖ * ‖u‖ := by
  rw [OperatorGauge.Carrier.norm_def, operatorGauge_apply, toContinuousLinearMap_schattenRankOne,
    gauge_schatten_rankOne, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

/-- **Cross-universe adjoint invariance of the Schatten `p` gauge.** -/
theorem gauge_schatten_adjoint {p : ℝ} (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    (schatten.{u, w, v} 𝕜 p hp).gauge (ContinuousLinearMap.adjoint T) =
      (schatten.{u, v, w} 𝕜 p hp).gauge T := by
  simp only [gauge_schatten, ContinuousLinearMap.singularValue_adjoint]

/-- **Cross-universe adjoint invariance of Schatten membership.** -/
theorem adjoint_mem_schatten_iff {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F} :
    ContinuousLinearMap.adjoint T ∈
        ((schatten.{u, w, v} 𝕜 p hp).operatorGauge F E).finiteSubmodule ↔
      T ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply, operatorGauge_apply, gauge_schatten_adjoint]

/-- **Cross-universe adjoint isometry on Schatten Banach spaces.** Taking adjoints defines a
conjugate-linear isometric equivalence between the Schatten `p` carriers on `(E, F)` and
`(F, E)`. -/
noncomputable def schattenAdjointEquiv (p : ℝ) (hp : 1 ≤ p) :
    ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier ≃ₗᵢ⋆[𝕜]
      ((schatten.{u, w, v} 𝕜 p hp).operatorGauge F E).Carrier where
  toFun T := ⟨ContinuousLinearMap.adjoint T.toContinuousLinearMap,
    (adjoint_mem_schatten_iff hp).mpr T.mem_finiteSubmodule⟩
  map_add' S T := OperatorGauge.Carrier.ext (map_add ContinuousLinearMap.adjoint _ _)
  map_smul' c T := OperatorGauge.Carrier.ext (map_smulₛₗ ContinuousLinearMap.adjoint c _)
  invFun T := ⟨ContinuousLinearMap.adjoint T.toContinuousLinearMap, by
    rw [← adjoint_mem_schatten_iff hp, ContinuousLinearMap.adjoint_adjoint]
    exact T.mem_finiteSubmodule⟩
  left_inv T := OperatorGauge.Carrier.ext (ContinuousLinearMap.adjoint_adjoint _)
  right_inv T := OperatorGauge.Carrier.ext (ContinuousLinearMap.adjoint_adjoint _)
  norm_map' T := by
    rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def, operatorGauge_apply,
      operatorGauge_apply]
    exact congrArg ENNReal.toReal (gauge_schatten_adjoint hp T.toContinuousLinearMap)

/-- Definitional characterization of `schattenAdjointEquiv`. -/
theorem schattenAdjointEquiv_def (p : ℝ) (hp : 1 ≤ p)
    (T : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenAdjointEquiv p hp T = ⟨ContinuousLinearMap.adjoint T.toContinuousLinearMap,
      (adjoint_mem_schatten_iff hp).mpr T.mem_finiteSubmodule⟩ := (rfl)

/-- The underlying bounded operator of `schattenAdjointEquiv p hp T` is the Hilbert-space adjoint
of `T.toContinuousLinearMap`. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenAdjointEquiv (p : ℝ) (hp : 1 ≤ p)
    (T : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    (schattenAdjointEquiv p hp T).toContinuousLinearMap =
      ContinuousLinearMap.adjoint T.toContinuousLinearMap := (rfl)

/-- The inverse of `schattenAdjointEquiv` takes the Hilbert-space adjoint on underlying
operators. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenAdjointEquiv_symm (p : ℝ) (hp : 1 ≤ p)
    (T : ((schatten.{u, w, v} 𝕜 p hp).operatorGauge F E).Carrier) :
    ((schattenAdjointEquiv p hp).symm T).toContinuousLinearMap =
      ContinuousLinearMap.adjoint T.toContinuousLinearMap := (rfl)

/-- `schattenAdjointEquiv` preserves the Schatten `p` norm. -/
theorem norm_schattenAdjointEquiv (p : ℝ) (hp : 1 ≤ p)
    (T : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    ‖schattenAdjointEquiv p hp T‖ = ‖T‖ :=
  (schattenAdjointEquiv p hp).norm_map T

end BasicSchatten

/-! ### Bundled two-sided bimodule composition operators on Schatten carriers -/

section BimoduleCLM

universe u v w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {D : Type z} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [CompleteSpace D]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type z} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

private theorem enorm_id_le_one {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ‖ContinuousLinearMap.id 𝕜 X‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le

/-- Cross-universe left composition gauge bound in `S_p`. -/
theorem gauge_schatten_comp_left_le {p : ℝ} (hp : 1 ≤ p) (L : F →L[𝕜] G) (A : E →L[𝕜] F) :
    (schatten.{u, v, z} 𝕜 p hp).gauge (L ∘L A) ≤
      ‖L‖ₑ * (schatten.{u, v, w} 𝕜 p hp).gauge A := by
  have h1 := (SymmetricGauge.lpGauge p hp).opGauge_comp_comp_le L A (ContinuousLinearMap.id 𝕜 E)
  simpa [schatten_def] using h1.trans (mul_le_of_le_one_right' enorm_id_le_one)

/-- Cross-universe right composition gauge bound in `S_p`. -/
theorem gauge_schatten_comp_right_le {p : ℝ} (hp : 1 ≤ p) (A : E →L[𝕜] F) (R : D →L[𝕜] E) :
    (schatten.{u, z, w} 𝕜 p hp).gauge (A ∘L R) ≤
      (schatten.{u, v, w} 𝕜 p hp).gauge A * ‖R‖ₑ := by
  have h1 := (SymmetricGauge.lpGauge p hp).opGauge_comp_comp_le (ContinuousLinearMap.id 𝕜 F) A R
  simpa [schatten_def] using
    h1.trans (mul_le_mul_left (mul_le_of_le_one_left' enorm_id_le_one) ‖R‖ₑ)

/-- Cross-universe left composition preserves Schatten `p` membership. -/
theorem comp_left_mem_schatten {p : ℝ} (hp : 1 ≤ p) (L : F →L[𝕜] G) {A : E →L[𝕜] F}
    (hA : A ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule) :
    L ∘L A ∈ ((schatten.{u, v, z} 𝕜 p hp).operatorGauge E G).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hA ⊢
  exact (gauge_schatten_comp_left_le hp L A).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hA)

/-- Cross-universe right composition preserves Schatten `p` membership. -/
theorem comp_right_mem_schatten {p : ℝ} (hp : 1 ≤ p) {A : E →L[𝕜] F}
    (hA : A ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule) (R : D →L[𝕜] E) :
    A ∘L R ∈ ((schatten.{u, z, w} 𝕜 p hp).operatorGauge D F).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hA ⊢
  exact (gauge_schatten_comp_right_le hp A R).trans_lt (ENNReal.mul_lt_top hA eNorm_lt_top)

/-- **Left multiplication by a bounded operator on the Schatten `p` Banach space.** -/
noncomputable def schattenCompLeftCLM (p : ℝ) (hp : 1 ≤ p) (L : F →L[𝕜] G) :
    ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier →L[𝕜]
      ((schatten.{u, v, z} 𝕜 p hp).operatorGauge E G).Carrier :=
  LinearMap.mkContinuous
    { toFun A := ⟨L ∘L A.toContinuousLinearMap, comp_left_mem_schatten hp L A.mem_finiteSubmodule⟩
      map_add' A B := OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add L _ _)
      map_smul' c A := OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_smul L c _) }
    ‖L‖ fun A ↦ by
      have hA_ne : (schatten.{u, v, w} 𝕜 p hp).gauge A.toContinuousLinearMap ≠ ∞ := by
        simpa only [operatorGauge_apply] using A.gauge_lt_top.ne
      rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def, operatorGauge_apply,
        operatorGauge_apply, ← toReal_eNorm L, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hA_ne)
        (gauge_schatten_comp_left_le hp L A.toContinuousLinearMap)

/-- The underlying bounded operator of `schattenCompLeftCLM p hp L A` is `L ∘L A`. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenCompLeftCLM (p : ℝ) (hp : 1 ≤ p) (L : F →L[𝕜] G)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    (schattenCompLeftCLM p hp L A).toContinuousLinearMap = L ∘L A.toContinuousLinearMap := (rfl)

/-- Operator-ideal norm bound for left composition in `S_p`. -/
theorem norm_schattenCompLeftCLM_apply_le (p : ℝ) (hp : 1 ≤ p) (L : F →L[𝕜] G)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    ‖schattenCompLeftCLM p hp L A‖ ≤ ‖L‖ * ‖A‖ :=
  ((schattenCompLeftCLM p hp L).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _)
      (norm_nonneg A))

/-- Operator norm bound `‖schattenCompLeftCLM p hp L‖ ≤ ‖L‖`. -/
theorem norm_schattenCompLeftCLM_le (p : ℝ) (hp : 1 ≤ p) (L : F →L[𝕜] G) :
    ‖schattenCompLeftCLM (E := E) p hp L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

/-- Left composition with `0` is `0` on Schatten carriers. -/
@[simp]
theorem schattenCompLeftCLM_zero (p : ℝ) (hp : 1 ≤ p)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompLeftCLM p hp (0 : F →L[𝕜] G) A = 0 :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.zero_comp _)

/-- Left composition with `id` is the identity on Schatten carriers. -/
@[simp]
theorem schattenCompLeftCLM_id (p : ℝ) (hp : 1 ≤ p)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompLeftCLM p hp (ContinuousLinearMap.id 𝕜 F) A = A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.id_comp _)

/-- Additivity of `schattenCompLeftCLM` in the left factor. -/
theorem schattenCompLeftCLM_add (p : ℝ) (hp : 1 ≤ p) (L₁ L₂ : F →L[𝕜] G)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompLeftCLM p hp (L₁ + L₂) A =
      schattenCompLeftCLM p hp L₁ A + schattenCompLeftCLM p hp L₂ A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.add_comp L₁ L₂ _)

/-- Subtractivity of `schattenCompLeftCLM` in the left factor. -/
theorem schattenCompLeftCLM_sub (p : ℝ) (hp : 1 ≤ p) (L₁ L₂ : F →L[𝕜] G)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompLeftCLM p hp (L₁ - L₂) A =
      schattenCompLeftCLM p hp L₁ A - schattenCompLeftCLM p hp L₂ A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.sub_comp L₁ L₂ _)

/-- Scalar linearity of `schattenCompLeftCLM` in the left factor. -/
@[simp]
theorem schattenCompLeftCLM_smul (p : ℝ) (hp : 1 ≤ p) (c : 𝕜) (L : F →L[𝕜] G)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompLeftCLM p hp (c • L) A = c • schattenCompLeftCLM p hp L A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.smul_comp c L _)

/-- Action of `schattenCompLeftCLM` on `schattenRankOne`. -/
@[simp]
theorem schattenCompLeftCLM_rankOne (p : ℝ) (hp : 1 ≤ p) (L : F →L[𝕜] G) (v : F) (u : E) :
    schattenCompLeftCLM p hp L (schattenRankOne 𝕜 p hp v u) = schattenRankOne 𝕜 p hp (L v) u :=
  OperatorGauge.Carrier.ext (InnerProductSpace.comp_rankOne v u L)

/-- **Right multiplication by a bounded operator on the Schatten `p` Banach space.** -/
noncomputable def schattenCompRightCLM (p : ℝ) (hp : 1 ≤ p) (R : D →L[𝕜] E) :
    ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier →L[𝕜]
      ((schatten.{u, z, w} 𝕜 p hp).operatorGauge D F).Carrier :=
  LinearMap.mkContinuous
    { toFun A := ⟨A.toContinuousLinearMap ∘L R, comp_right_mem_schatten hp A.mem_finiteSubmodule R⟩
      map_add' A B := OperatorGauge.Carrier.ext (ContinuousLinearMap.add_comp _ _ R)
      map_smul' c A := OperatorGauge.Carrier.ext (ContinuousLinearMap.smul_comp c _ R) }
    ‖R‖ fun A ↦ by
      have hA_ne : (schatten.{u, v, w} 𝕜 p hp).gauge A.toContinuousLinearMap ≠ ∞ := by
        simpa only [operatorGauge_apply] using A.gauge_lt_top.ne
      rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def, operatorGauge_apply,
        operatorGauge_apply, ← toReal_eNorm R, ← ENNReal.toReal_mul, mul_comm ‖R‖ₑ]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA_ne eNorm_ne_top)
        (gauge_schatten_comp_right_le hp A.toContinuousLinearMap R)

/-- The underlying bounded operator of `schattenCompRightCLM p hp R A` is `A ∘L R`. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenCompRightCLM (p : ℝ) (hp : 1 ≤ p) (R : D →L[𝕜] E)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    (schattenCompRightCLM p hp R A).toContinuousLinearMap = A.toContinuousLinearMap ∘L R := (rfl)

/-- Operator-ideal norm bound for right composition in `S_p`. -/
theorem norm_schattenCompRightCLM_apply_le (p : ℝ) (hp : 1 ≤ p) (R : D →L[𝕜] E)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    ‖schattenCompRightCLM p hp R A‖ ≤ ‖A‖ * ‖R‖ := by
  have h := ((schattenCompRightCLM p hp R).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg R) _)
      (norm_nonneg A))
  simpa [mul_comm] using h

/-- Operator norm bound `‖schattenCompRightCLM p hp R‖ ≤ ‖R‖`. -/
theorem norm_schattenCompRightCLM_le (p : ℝ) (hp : 1 ≤ p) (R : D →L[𝕜] E) :
    ‖schattenCompRightCLM (F := F) p hp R‖ ≤ ‖R‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg R) _

/-- Right composition with `0` is `0` on Schatten carriers. -/
@[simp]
theorem schattenCompRightCLM_zero (p : ℝ) (hp : 1 ≤ p)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompRightCLM p hp (0 : D →L[𝕜] E) A = 0 :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_zero _)

/-- Right composition with `id` is the identity on Schatten carriers. -/
@[simp]
theorem schattenCompRightCLM_id (p : ℝ) (hp : 1 ≤ p)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompRightCLM p hp (ContinuousLinearMap.id 𝕜 E) A = A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_id _)

/-- Additivity of `schattenCompRightCLM` in the right factor. -/
theorem schattenCompRightCLM_add (p : ℝ) (hp : 1 ≤ p) (R₁ R₂ : D →L[𝕜] E)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompRightCLM p hp (R₁ + R₂) A =
      schattenCompRightCLM p hp R₁ A + schattenCompRightCLM p hp R₂ A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add _ R₁ R₂)

/-- Subtractivity of `schattenCompRightCLM` in the right factor. -/
theorem schattenCompRightCLM_sub (p : ℝ) (hp : 1 ≤ p) (R₁ R₂ : D →L[𝕜] E)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompRightCLM p hp (R₁ - R₂) A =
      schattenCompRightCLM p hp R₁ A - schattenCompRightCLM p hp R₂ A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_sub _ R₁ R₂)

/-- Scalar linearity of `schattenCompRightCLM` in the right factor. -/
@[simp]
theorem schattenCompRightCLM_smul (p : ℝ) (hp : 1 ≤ p) (c : 𝕜) (R : D →L[𝕜] E)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    schattenCompRightCLM p hp (c • R) A = c • schattenCompRightCLM p hp R A :=
  OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_smul _ c R)

/-- Action of `schattenCompRightCLM` on `schattenRankOne`. -/
@[simp]
theorem schattenCompRightCLM_rankOne (p : ℝ) (hp : 1 ≤ p) (R : D →L[𝕜] E) (v : F) (u : E) :
    schattenCompRightCLM p hp R (schattenRankOne 𝕜 p hp v u) =
      schattenRankOne 𝕜 p hp v (ContinuousLinearMap.adjoint R u) :=
  OperatorGauge.Carrier.ext (InnerProductSpace.rankOne_comp v u R)

end BimoduleCLM

/-! ### Endpoints `p = 1` (trace-class / nuclear) and `p = 2` (Hilbert–Schmidt) -/

section Endpoints

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Membership in the Schatten `1` ideal coincides with membership in `TauCeti.nuclearOperators`. -/
theorem mem_schatten_one_iff_mem_nuclearOperators {T : E →L[𝕜] F} :
    T ∈ ((schatten.{u, v, w} 𝕜 1 le_rfl).operatorGauge E F).finiteSubmodule ↔
      T ∈ nuclearOperators 𝕜 E F := by
  rw [schatten_one, mem_nuclearOperators_iff_mem_traceClass]

/-- Membership in the Schatten `2` ideal coincides with `ContinuousLinearMap.IsHilbertSchmidt`. -/
theorem mem_schatten_two_iff_isHilbertSchmidt {T : E →L[𝕜] F} :
    T ∈ ((schatten.{u, v, w} 𝕜 2 one_le_two).operatorGauge E F).finiteSubmodule ↔
      T.IsHilbertSchmidt := by
  rw [schatten_two,
    mem_finiteSubmodule_hilbertSchmidt_iff T (exists_hilbertBasis 𝕜 E).choose_spec.choose,
    ContinuousLinearMap.isHilbertSchmidt_iff]

/-- **Exact trace-class/Hilbert–Schmidt square identity (`T† T`).** For every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces,
`(traceClass 𝕜).gauge (T† ∘L T) = (hilbertSchmidt 𝕜).gauge T ^ 2` in `ℝ≥0∞`. -/
theorem gauge_traceClass_adjoint_comp_self (T : E →L[𝕜] F) :
    (traceClass.{u, v, v} 𝕜).gauge (ContinuousLinearMap.adjoint T ∘L T) =
      (hilbertSchmidt.{u, v, w} 𝕜).gauge T ^ 2 := by
  refine le_antisymm ?_ ?_
  · calc
      (traceClass.{u, v, v} 𝕜).gauge (ContinuousLinearMap.adjoint T ∘L T)
          ≤ (hilbertSchmidt.{u, w, v} 𝕜).gauge (ContinuousLinearMap.adjoint T) *
            (hilbertSchmidt.{u, v, w} 𝕜).gauge T :=
        gauge_traceClass_comp_le_hilbertSchmidt (ContinuousLinearMap.adjoint T) T
      _ = (hilbertSchmidt.{u, v, w} 𝕜).gauge T * (hilbertSchmidt.{u, v, w} 𝕜).gauge T := by
        rw [← schatten_two, gauge_schatten_adjoint, schatten_two]
      _ = (hilbertSchmidt.{u, v, w} 𝕜).gauge T ^ 2 := (sq _).symm
  · rcases eq_or_ne ((traceClass.{u, v, v} 𝕜).gauge (ContinuousLinearMap.adjoint T ∘L T)) ∞ with
      htop | hfin
    · rw [htop]; exact le_top
    have hmem : ContinuousLinearMap.adjoint T ∘L T ∈
        ((traceClass.{u, v, v} 𝕜).operatorGauge E E).finiteSubmodule := by
      rwa [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, lt_top_iff_ne_top]
    have hfin' : (ContinuousLinearMap.adjoint T ∘L T).nuclearENorm ≠ ∞ := by
      simpa only [gauge_traceClass] using hfin
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    have hdiag (i) : ‖⟪b i, (ContinuousLinearMap.adjoint T ∘L T) (b i)⟫_𝕜‖ = ‖T (b i)‖ ^ 2 := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    have hsum : Summable fun i ↦ ‖T (b i)‖ ^ 2 :=
      (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem b).congr hdiag
    have hle :
        (∑' i, ‖T (b i)‖ ^ 2) ≤ (ContinuousLinearMap.adjoint T ∘L T).nuclearENorm.toReal := by
      simpa only [hdiag] using
        ContinuousLinearMap.tsum_norm_inner_apply_le_nuclearENorm hmem b
    have hE_eq : T.hilbertSchmidtEnergy b = ENNReal.ofReal (∑' i, ‖T (b i)‖ ^ 2) := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
      exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [gauge_hilbertSchmidt T b, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, hE_eq, gauge_traceClass]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hfin')

/-- **Exact trace-class/Hilbert–Schmidt square identity (`T T†`).** For every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces,
`(traceClass 𝕜).gauge (T ∘L T†) = (hilbertSchmidt 𝕜).gauge T ^ 2` in `ℝ≥0∞`. -/
theorem gauge_traceClass_comp_self_adjoint (T : E →L[𝕜] F) :
    (traceClass.{u, w, w} 𝕜).gauge (T ∘L ContinuousLinearMap.adjoint T) =
      (hilbertSchmidt.{u, v, w} 𝕜).gauge T ^ 2 := by
  have h := gauge_traceClass_adjoint_comp_self (ContinuousLinearMap.adjoint T)
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  rw [h, ← schatten_two, gauge_schatten_adjoint, schatten_two]

/-- `T† ∘L T` is trace class if and only if `T` is Hilbert–Schmidt. -/
theorem adjoint_comp_self_mem_traceClass_iff_isHilbertSchmidt {T : E →L[𝕜] F} :
    ContinuousLinearMap.adjoint T ∘L T ∈
        ((traceClass.{u, v, v} 𝕜).operatorGauge E E).finiteSubmodule ↔
      T.IsHilbertSchmidt := by
  rw [← mem_schatten_two_iff_isHilbertSchmidt, schatten_two,
    OperatorGauge.mem_finiteSubmodule, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply, operatorGauge_apply, gauge_traceClass_adjoint_comp_self,
    lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, ENNReal.pow_eq_top_iff]
  simp

/-- `T ∘L T†` is trace class if and only if `T` is Hilbert–Schmidt. -/
theorem comp_self_adjoint_mem_traceClass_iff_isHilbertSchmidt {T : E →L[𝕜] F} :
    T ∘L ContinuousLinearMap.adjoint T ∈
        ((traceClass.{u, w, w} 𝕜).operatorGauge F F).finiteSubmodule ↔
      T.IsHilbertSchmidt := by
  rw [← mem_schatten_two_iff_isHilbertSchmidt, schatten_two,
    OperatorGauge.mem_finiteSubmodule, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply, operatorGauge_apply, gauge_traceClass_comp_self_adjoint,
    lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, ENNReal.pow_eq_top_iff]
  simp

end Endpoints

end OperatorIdealFamily

end TauCeti

/-! ### Finite-rank decomposition into rank-one operators -/

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Rank-one decomposition of finite-rank operators.** Every bounded operator `T : E →L[𝕜] F`
with finite-dimensional range is a finite sum of rank-one operators `rankOne 𝕜 (v i) (u i)`. -/
theorem eq_sum_rankOne_of_hasFiniteRange {T : E →L[𝕜] F} (hT : T.toLinearMap.HasFiniteRange) :
    ∃ (n : ℕ) (v : Fin n → F) (u : Fin n → E),
      T = ∑ i : Fin n, rankOne 𝕜 (v i) (u i) := by
  set W : Submodule 𝕜 F := LinearMap.range (T : E →ₗ[𝕜] F)
  have hWfin : FiniteDimensional 𝕜 W := Module.Finite.iff_fg.mpr hT
  let b := stdOrthonormalBasis 𝕜 W
  let v : Fin (Module.finrank 𝕜 W) → F := fun i ↦ (b i : F)
  let u : Fin (Module.finrank 𝕜 W) → E :=
    fun i ↦ (InnerProductSpace.toDual 𝕜 E).symm ((innerSL 𝕜 (v i)).comp T)
  refine ⟨Module.finrank 𝕜 W, v, u, ?_⟩
  ext x
  rw [sum_apply]
  have hTx : T x ∈ W := LinearMap.mem_range_self (T : E →ₗ[𝕜] F) x
  have hcoe := congrArg W.subtype (b.sum_repr ⟨T x, hTx⟩)
  rw [map_sum] at hcoe
  simp only [Submodule.coe_subtype, SetLike.val_smul, b.repr_apply_apply] at hcoe
  rw [← hcoe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ⟪u i, x⟫_𝕜 = ⟪b i, ⟨T x, hTx⟩⟫_𝕜 := by
    change ((InnerProductSpace.toDual 𝕜 E) (u i)) x = ⟪(b i : F), T x⟫_𝕜
    simp [u, v]
  simp [rankOne_apply, v, hinner]

end ContinuousLinearMap

/-! ### Orthogonal projection sums and Hilbert-sum decompositions -/

namespace IsStarProjection

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Finite sums of pairwise orthogonal star projections.** If `P : ι → H →L[𝕜] H` consists of
star projections on `s` satisfying `P i ∘L P j = 0` for distinct `i, j ∈ s`, then `∑ i ∈ s, P i`
is a star projection. -/
theorem finset_sum {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (horth : (s : Set ι).Pairwise fun i j ↦ P i ∘L P j = 0) :
    IsStarProjection (∑ i ∈ s, P i) := by
  classical
  have hself : IsSelfAdjoint (∑ i ∈ s, P i) := by
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hP i hi).isSelfAdjoint.star_eq
  have hidem : IsIdempotentElem (∑ i ∈ s, P i) := by
    rw [IsIdempotentElem, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans rfl
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hP i hi).isIdempotentElem.eq
    · intro j hj hji
      exact horth hi hj hji.symm
    · intro hi'
      exact absurd hi hi'
  exact ⟨hidem, hself⟩

/-- The operator norm of any finite sum of pairwise orthogonal star projections is at most `1`. -/
theorem norm_finset_sum_le_one {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (horth : (s : Set ι).Pairwise fun i j ↦ P i ∘L P j = 0) :
    ‖∑ i ∈ s, P i‖ ≤ 1 :=
  (finset_sum hP horth).norm_le

end IsStarProjection

namespace LinearIsometry

variable {𝕜 G E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- For an isometric embedding `V : G →ₗᵢ[𝕜] E` between complete Hilbert spaces,
`V ∘L V†` is a star projection on `E`. -/
theorem isStarProjection_comp_adjoint (V : G →ₗᵢ[𝕜] E) :
    IsStarProjection (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) := by
  have h_id : V.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 G := by
    ext x
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.id_apply]
    exact V.inner_map_map x y
  refine ⟨?_, ?_⟩
  · change (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) ∘L
        (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) =
      V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
      V.toContinuousLinearMap.adjoint, h_id, ContinuousLinearMap.id_comp]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]

end LinearIsometry

namespace IsHilbertSum

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
  [∀ i, CompleteSpace (G i)]
  {V : ∀ i, G i →ₗᵢ[𝕜] E}

/-- Distinct summand projections `V i ∘L (V i)†` of a Hilbert sum are mutually orthogonal. -/
theorem pairwise_comp_adjoint_eq_zero (hV : IsHilbertSum 𝕜 G V) :
    Pairwise fun i j ↦
      ((V i).toContinuousLinearMap ∘L (V i).toContinuousLinearMap.adjoint) ∘L
        ((V j).toContinuousLinearMap ∘L (V j).toContinuousLinearMap.adjoint) = 0 := by
  intro i j hij
  have hij_adj : (V i).toContinuousLinearMap.adjoint ∘L (V j).toContinuousLinearMap = 0 := by
    ext x
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      zero_apply, inner_zero_left]
    exact hV.OrthogonalFamily hij.symm x y
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
    (V i).toContinuousLinearMap.adjoint, hij_adj, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

/-- **Strong resolution of the identity for a Hilbert sum.** The summand projections
`P i = V i ∘L (V i)†` of a Hilbert sum converge unconditionally in the strong operator topology to
the identity: `HasSum (fun i ↦ (V i ∘L (V i)†) x) x` for every `x : E`. -/
theorem hasSum_comp_adjoint_apply (hV : IsHilbertSum 𝕜 G V) (x : E) :
    HasSum (fun i ↦ ((V i).toContinuousLinearMap ∘L (V i).toContinuousLinearMap.adjoint) x) x := by
  classical
  let w : lp G 2 := hV.linearIsometryEquiv x
  have hsum : HasSum (fun i ↦ V i (w i)) x := by
    simpa [w] using hV.hasSum_linearIsometryEquiv_symm w
  refine hsum.congr_fun fun i ↦ ?_
  have hwi : (V i).toContinuousLinearMap.adjoint x = w i := by
    refine ext_inner_right 𝕜 fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, V i z⟫_𝕜 = ⟪w i, z⟫_𝕜
    rw [← hV.linearIsometryEquiv.inner_map_map x (V i z)]
    have hsingle : hV.linearIsometryEquiv (V i z) = lp.single 2 i z := by
      rw [← hV.linearIsometryEquiv_symm_apply_single z, LinearIsometryEquiv.apply_symm_apply]
    rw [hsingle]
    have hinner := lp.hasSum_inner (𝕜 := 𝕜) w (lp.single 2 i z)
    refine hinner.unique ?_
    convert hasSum_ite_eq i ⟪w i, z⟫_𝕜 with j
    by_cases hji : j = i
    · subst hji; simp [lp.single_apply]
    · simp [hji, lp.single_apply]
  rw [ContinuousLinearMap.comp_apply, hwi]
  rfl

end IsHilbertSum
