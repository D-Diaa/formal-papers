/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import PaperLib.Analysis.Semigroups.AccretiveOperator.Defs

import TauCeti.Analysis.Semigroups.Group.ComplexLinear
import TauCeti.Analysis.Semigroups.Group.Resolvent
import TauCeti.Analysis.Semigroups.Group.Stone.Basic
import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
import TauCeti.Analysis.Semigroups.Dissipative.Duality
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Dissipative.Perturbation
import TauCeti.Analysis.Semigroups.Dissipative.SkewSelfAdjoint
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.Analysis.Semigroups.Identity
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Interoperability Between Strongly Continuous Groups, Accretive Operators, and Stone Generators

Bridges `TauCeti.Semigroups.StronglyContinuousGroup` (real, complex, and Stone generators, time
reversal, bounded-generator groups, and bounded perturbations), `TauCeti.Semigroups` dissipativity
and Lumer--Phillips theory (`IsDissipative`, `IsMDissipative`, `ContractionSemigroup`), and
`AccretiveOperator` (`upperSemiInner`, `lowerSemiInner`, `IsAccretive`, `IsMAccretive`).

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `pmapToAccretive`, `dom_pmapToAccretive`, `graph_pmapToAccretive`, `pmapToAccretive_toPMap_top`,
  `toContinuousLinearEquiv_symm_eq_reflect`, `toContinuousLinearEquiv_reflect`,
  `toSemigroup_reflect_eq`, `reflectGroup_generator_eq_neg_simp`,
  `reflectGroup_domain_generator_bridge`.
* `isAccretive_pmapToAccretive_neg_iff_isDissipative`,
  `isMAccretive_pmapToAccretive_neg_iff_isMDissipative`,
  `contractionSemigroup_neg_generator_isMAccretive`, `isometricGroup_semiInner_generator_zero`,
  `isometricGroup_pmGenerator_accretive`, `isometricGroup_pmGenerator_mAccretive`.
* `stoneGenerator_skewAdjoint_semiInner_zero`, `unitaryGroup_pmGenerator_mAccretive`,
  `stoneGenerator_inner_im_eq_zero`, `selfAdjoint_existsUnique_unitaryGroup_mAccretive`.
* `ofBounded_domain_eq_top_accretive_iff`, `ofBounded_mAccretive_iff_accretive`,
  `ofBounded_neg_isContractionSemigroup_iff_accretive`,
  `exists_perturbedGroup_generator_eq_vadd`,
  `isometricGroup_boundedPerturbation_shift_mAccretive`,
  `isAccretive_add_of_lowerSemiInner_nonneg`.
* `skewRotTwoCLM`, `rotationGroupR2_isometric_accretive_witness`,
  `phaseGroupC_stone_semiInner_zero_witness`, `realScalingGroup_not_accretive_witness`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace Analysis.C0GroupAccretiveInterop

open TauCeti.Semigroups

/-! ### 1. Unification of `StronglyContinuousGroup`, `LinearPMap`, and `AccretiveOperator` -/

section PMapEmbedding

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Embeds a real partial linear operator `A : X →ₗ.[ℝ] X` as a multivalued operator
`X → Set X` sending `x ∈ A.domain` to `{A ⟨x, hx⟩}` and `x ∉ A.domain` to `∅`. -/
def pmapToAccretive (A : X →ₗ.[ℝ] X) : X → Set X :=
  fun x ↦ {u | ∃ hx : x ∈ A.domain, u = A ⟨x, hx⟩}

/-- Defining formula for `pmapToAccretive`. -/
theorem pmapToAccretive_def (A : X →ₗ.[ℝ] X) :
    pmapToAccretive A = fun x ↦ {u | ∃ hx : x ∈ A.domain, u = A ⟨x, hx⟩} := by
  unfold pmapToAccretive
  rfl

/-- Membership characterization for `pmapToAccretive A x`. -/
@[simp, grind =]
theorem mem_pmapToAccretive_iff {A : X →ₗ.[ℝ] X} {x u : X} :
    u ∈ pmapToAccretive A x ↔ ∃ hx : x ∈ A.domain, u = A ⟨x, hx⟩ := by
  rw [pmapToAccretive_def]
  exact Iff.rfl

/-- The effective domain of `pmapToAccretive A` coincides with `A.domain`. -/
@[simp, grind =]
theorem dom_pmapToAccretive (A : X →ₗ.[ℝ] X) :
    AccretiveOperator.dom (pmapToAccretive A) = (A.domain : Set X) := by
  ext x
  simp only [AccretiveOperator.mem_dom_iff, Set.Nonempty, mem_pmapToAccretive_iff, SetLike.mem_coe]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨A ⟨x, hx⟩, hx, rfl⟩⟩

/-- The graph of `pmapToAccretive A` coincides with `A.graph` as a subset of `X × X`. -/
@[simp, grind =]
theorem graph_pmapToAccretive (A : X →ₗ.[ℝ] X) :
    AccretiveOperator.graph (pmapToAccretive A) = (A.graph : Set (X × X)) := by
  ext ⟨x, u⟩
  simp only [AccretiveOperator.mem_graph_iff, mem_pmapToAccretive_iff, SetLike.mem_coe,
    LinearPMap.mem_graph_iff]
  refine ⟨fun ⟨hx, hu⟩ ↦ ⟨⟨x, hx⟩, rfl, hu.symm⟩, ?_⟩
  rintro ⟨⟨y, hy⟩, hyx, hyu⟩
  dsimp only at hyx hyu
  subst hyx
  exact ⟨hy, hyu.symm⟩

/-- Negating a `LinearPMap` negates the output values of `pmapToAccretive`. -/
theorem pmapToAccretive_neg_iff {A : X →ₗ.[ℝ] X} {x u : X} :
    u ∈ pmapToAccretive (-A) x ↔ -u ∈ pmapToAccretive A x := by
  simp only [mem_pmapToAccretive_iff, LinearPMap.neg_domain, LinearPMap.neg_apply]
  refine exists_congr fun _ ↦ ?_
  rw [eq_comm, neg_eq_iff_eq_neg, eq_comm]

/-- Embedding `A` via `pmapToAccretive` agrees with `AccretiveOperator.ofPartFun`. -/
theorem pmapToAccretive_eq_ofPartFun (A : X →ₗ.[ℝ] X)
    [DecidablePred (· ∈ (A.domain : Set X))] :
    pmapToAccretive A =
      AccretiveOperator.ofPartFun (A.domain : Set X)
        (fun x ↦ if hx : x ∈ A.domain then A ⟨x, hx⟩ else 0) := by
  ext x u
  simp only [mem_pmapToAccretive_iff, AccretiveOperator.mem_ofPartFun_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hx, hu⟩ ↦ ⟨hx, by simp only [hx, ↓reduceDIte, hu]⟩, fun ⟨hx, hu⟩ ↦ ?_⟩
  simp only [hx, ↓reduceDIte] at hu
  exact ⟨hx, hu⟩

/-- Embedding a total linear map `L.toPMap ⊤` via `pmapToAccretive` equals
`AccretiveOperator.ofFun L`. -/
theorem pmapToAccretive_toPMap_top (L : X →ₗ[ℝ] X) :
    pmapToAccretive (L.toPMap ⊤) = AccretiveOperator.ofFun L := by
  ext x u
  simp only [mem_pmapToAccretive_iff, LinearMap.toPMap_domain, Submodule.mem_top,
    LinearMap.toPMap_apply, exists_true_left, AccretiveOperator.mem_ofFun_iff]

end PMapEmbedding

section GroupBridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Membership in `AccretiveOperator.dom (pmapToAccretive U.generator)` is membership in
`U.domain`. -/
theorem mem_dom_pmapToAccretive_generator_iff (U : StronglyContinuousGroup X) (x : X) :
    x ∈ AccretiveOperator.dom (pmapToAccretive U.generator) ↔ x ∈ U.domain := by
  rw [dom_pmapToAccretive, U.generator_domain, SetLike.mem_coe]

/-- For a bounded operator `B`, `pmapToAccretive (ofBounded B).generator` equals
`AccretiveOperator.ofFun B`. -/
theorem pmapToAccretive_ofBounded_generator [CompleteSpace X] (B : X →L[ℝ] X) :
    pmapToAccretive (StronglyContinuousGroup.ofBounded B).generator =
      AccretiveOperator.ofFun B := by
  rw [StronglyContinuousGroup.ofBounded_generator, pmapToAccretive_toPMap_top]
  rfl

/-- The inverse of `U.toContinuousLinearEquiv t` is `U.toContinuousLinearEquiv (-t)`. -/
theorem toContinuousLinearEquiv_symm_eq_reflect (U : StronglyContinuousGroup X) (t : ℝ) :
    (U.toContinuousLinearEquiv t).symm = U.toContinuousLinearEquiv (-t) := by
  ext x
  simp [StronglyContinuousGroup.toContinuousLinearEquiv_symm_apply,
    StronglyContinuousGroup.toContinuousLinearEquiv_apply]

/-- Time reversal negates the time parameter of `toContinuousLinearEquiv`. -/
theorem toContinuousLinearEquiv_reflect (U : StronglyContinuousGroup X) (t : ℝ) :
    U.reflect.toContinuousLinearEquiv t = U.toContinuousLinearEquiv (-t) := by
  ext x
  simp [StronglyContinuousGroup.toContinuousLinearEquiv_apply,
    StronglyContinuousGroup.reflect_apply]

/-- The forward semigroup of `U.reflect` evaluates `U` at reflected nonnegative times. -/
theorem toSemigroup_reflect_eq (U : StronglyContinuousGroup X) (t : ℝ≥0) :
    U.reflect.toSemigroup t = U (-(t : ℝ)) := by
  rw [U.reflect.toSemigroup_apply, U.reflect_apply]

/-- The real-time operator of `U.reflect.toSemigroup` equals `U (-max t 0)` for all `t : ℝ`. -/
theorem toSemigroup_reflect_realOperator_eq (U : StronglyContinuousGroup X) (t : ℝ) :
    U.reflect.toSemigroup.realOperator t = U (-max t 0) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [max_eq_left ht, U.reflect_toSemigroup_realOperator_of_nonneg ht]
  · rw [max_eq_right ht.le, neg_zero, U.map_zero,
    U.reflect.toSemigroup.realOperator_of_nonpos ht.le]

/-- Identification of the generator of `U.reflect.toSemigroup` as `-U.generator`. -/
theorem reflectGroup_generator_eq_neg_simp [CompleteSpace X] (U : StronglyContinuousGroup X) :
    U.reflect.toSemigroup.generator = -U.generator := by
  rw [← U.reflect.generator_def, U.reflect_generator]

/-- Domain and generator bridge for time-reversed $C_0$-groups. -/
theorem reflectGroup_domain_generator_bridge [CompleteSpace X] (U : StronglyContinuousGroup X) :
    U.reflect.domain = U.domain ∧ U.reflect.generator = -U.generator ∧
      ∀ x : U.domain,
        U.reflect.generator
            ⟨(x : X), by rw [U.reflect.generator_domain, U.reflect_domain]; exact x.2⟩ =
          -U.generator ⟨(x : X), by rw [U.generator_domain]; exact x.2⟩ := by
  refine ⟨U.reflect_domain, U.reflect_generator, fun x ↦ ?_⟩
  have hmem : (x : X) ∈ (-U.generator).domain := by
    rw [LinearPMap.neg_domain, U.generator_domain]; exact x.2
  rw [LinearPMap.congr_fun U.reflect_generator _ hmem, LinearPMap.neg_apply]

end GroupBridges

/-! ### 2. Dissipativity ↔ Accretivity and Isometric Group Generators -/

section DissipativeAccretive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Dissipativity--accretivity equivalence**: a real partial linear operator `A` is dissipative
if and only if `pmapToAccretive (-A)` is accretive. -/
theorem isAccretive_pmapToAccretive_neg_iff_isDissipative (A : X →ₗ.[ℝ] X) :
    AccretiveOperator.IsAccretive (pmapToAccretive (-A)) ↔ IsDissipative A := by
  rw [AccretiveOperator.isAccretive_iff, isDissipative_iff]
  constructor
  · intro hAcc lam hlam x
    have ht : 0 < lam⁻¹ := inv_pos.mpr hlam
    have hmemx : -A x ∈ pmapToAccretive (-A) (x : X) :=
      ⟨by rw [LinearPMap.neg_domain]; exact x.2, rfl⟩
    have hmem0 : (0 : X) ∈ pmapToAccretive (-A) 0 :=
      ⟨(-A).domain.zero_mem, (LinearPMap.map_zero (-A)).symm⟩
    have hineq := hAcc hmemx hmem0 ht
    rw [sub_zero, sub_zero] at hineq
    have heq : (x : X) + lam⁻¹ • (-A x) = lam⁻¹ • (lam • (x : X) - A x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, smul_neg, sub_eq_add_neg]
    rw [heq, norm_smul, Real.norm_of_nonneg ht.le] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hlam.le
    rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at hmul
  · intro hDis x y u v hu hv t ht
    rcases mem_pmapToAccretive_iff.mp hu with ⟨hx, rfl⟩
    rcases mem_pmapToAccretive_iff.mp hv with ⟨hy, rfl⟩
    have hxA : x ∈ A.domain := by simpa only [LinearPMap.neg_domain] using hx
    have hyA : y ∈ A.domain := by simpa only [LinearPMap.neg_domain] using hy
    let z : A.domain := ⟨x, hxA⟩ - ⟨y, hyA⟩
    have hz : (z : X) = x - y := rfl
    have hAz : A z = A ⟨x, hxA⟩ - A ⟨y, hyA⟩ := A.map_sub ⟨x, hxA⟩ ⟨y, hyA⟩
    have huv : (-A) ⟨x, hx⟩ - (-A) ⟨y, hy⟩ = -A z := by
      simp only [LinearPMap.neg_apply, hAz]
      abel
    have hd := hDis t⁻¹ (inv_pos.mpr ht) z
    have hnorm :
        ‖t⁻¹ • (z : X) - A z‖ = t⁻¹ * ‖x - y + t • ((-A) ⟨x, hx⟩ - (-A) ⟨y, hy⟩)‖ := by
      have heq :
          t⁻¹ • (z : X) - A z = t⁻¹ • (x - y + t • ((-A) ⟨x, hx⟩ - (-A) ⟨y, hy⟩)) := by
        rw [huv, hz, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_eq_add_neg]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    rw [hnorm, hz] at hd
    have hmul := mul_le_mul_of_nonneg_left hd ht.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul

/-- Variant of `isAccretive_pmapToAccretive_neg_iff_isDissipative` for `pmapToAccretive A`. -/
theorem isAccretive_pmapToAccretive_iff_isDissipative_neg (A : X →ₗ.[ℝ] X) :
    AccretiveOperator.IsAccretive (pmapToAccretive A) ↔ IsDissipative (-A) := by
  simpa only [neg_neg] using isAccretive_pmapToAccretive_neg_iff_isDissipative (-A)

/-- Duality-functional sufficient criterion for accretivity of `pmapToAccretive (-A)`. -/
theorem isAccretive_pmapToAccretive_neg_of_forall_dual (A : X →ₗ.[ℝ] X)
    (hdual : ∀ x : A.domain, ∃ f : StrongDual ℝ X,
      f (x : X) = ‖(x : X)‖ ^ 2 ∧ ‖f‖ = ‖(x : X)‖ ∧ f (A x) ≤ 0) :
    AccretiveOperator.IsAccretive (pmapToAccretive (-A)) := by
  rw [isAccretive_pmapToAccretive_neg_iff_isDissipative,
    isDissipative_iff_exists_mem_dualitySet_apply_nonpos]
  intro x
  obtain ⟨f, hfx, hfnorm, hfA⟩ := hdual x
  refine ⟨f, TauCeti.mem_dualitySet_iff.mpr ⟨?_, hfnorm⟩, hfA⟩
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hfx

/-- On a real inner-product space, `pmapToAccretive (-A)` is accretive iff `⟪A x, x⟫_ℝ ≤ 0` on
`A.domain`. -/
theorem isAccretive_pmapToAccretive_neg_iff_real_inner_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H) :
    AccretiveOperator.IsAccretive (pmapToAccretive (-A)) ↔
      ∀ x : A.domain, ⟪A x, (x : H)⟫_ℝ ≤ 0 := by
  rw [isAccretive_pmapToAccretive_neg_iff_isDissipative, isDissipative_iff_real_inner_nonpos]

/-- **$m$-dissipativity--$m$-accretivity equivalence** on a real Banach space. -/
theorem isMAccretive_pmapToAccretive_neg_iff_isMDissipative [CompleteSpace X] (A : X →ₗ.[ℝ] X) :
    AccretiveOperator.IsMAccretive (pmapToAccretive (-A)) ↔ IsMDissipative A := by
  rw [AccretiveOperator.isMAccretive_iff, isMDissipative_iff,
    isAccretive_pmapToAccretive_neg_iff_isDissipative]
  constructor
  · rintro ⟨hdis, hR⟩
    refine ⟨hdis, 1, one_pos, fun z ↦ ?_⟩
    have hz : z ∈ AccretiveOperator.resolventRange (pmapToAccretive (-A)) 1 := by
      rw [hR one_pos]; trivial
    obtain ⟨x, u, hu, hxu⟩ := hz
    rcases mem_pmapToAccretive_iff.mp hu with ⟨hx, rfl⟩
    refine ⟨⟨x, by simpa only [LinearPMap.neg_domain] using hx⟩, ?_⟩
    simpa only [one_smul, LinearPMap.neg_apply, sub_eq_add_neg] using hxu
  · rintro ⟨hdis, lam₀, hlam₀, hsurj⟩
    refine ⟨hdis, fun t ht ↦ ?_⟩
    ext z
    simp only [AccretiveOperator.mem_resolventRange_iff, Set.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := (hdis.isMDissipative hlam₀ hsurj).smul_sub_surjective
      (inv_pos.mpr ht) (t⁻¹ • z)
    have hmem : (x : X) ∈ (-A).domain := by rw [LinearPMap.neg_domain]; exact x.2
    refine ⟨(x : X), (-A) ⟨(x : X), hmem⟩, ⟨hmem, rfl⟩, ?_⟩
    have hmul := congrArg (t • ·) hx
    dsimp only at hmul
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hmul
    have hAx : A ⟨(x : X), hmem⟩ = A x := congrArg A (Subtype.ext rfl)
    rw [LinearPMap.neg_apply, hAx, smul_neg, ← sub_eq_add_neg]
    exact hmul

/-- The negative generator of a contraction semigroup is $m$-accretive. -/
theorem contractionSemigroup_neg_generator_isMAccretive [CompleteSpace X]
    (S : ContractionSemigroup X) :
    AccretiveOperator.IsMAccretive
      (pmapToAccretive (-S.toStronglyContinuousSemigroup.generator)) :=
  (isMAccretive_pmapToAccretive_neg_iff_isMDissipative _).mpr S.isMDissipative_generator

/-- Lumer--Phillips generation from $m$-accretivity: every densely defined operator `A` whose
negation embeds into an $m$-accretive operator generates a contraction semigroup. -/
theorem mAccretive_dense_exists_contractionSemigroup [CompleteSpace X] (A : X →ₗ.[ℝ] X)
    (hdense : Dense (A.domain : Set X))
    (hm : AccretiveOperator.IsMAccretive (pmapToAccretive (-A))) :
    ∃ S : ContractionSemigroup X, S.toStronglyContinuousSemigroup.generator = A :=
  ((isMAccretive_pmapToAccretive_neg_iff_isMDissipative A).mp
    hm).exists_contractionSemigroup_generator_eq hdense

/-- **Isometric group semi-inner vanishing theorem** (valid on any real normed space without
completeness): for every `x` in the generator domain of an isometric $C_0$-group `U`, both the
upper and lower directional semi-inner brackets of `U.generator x` against `x` vanish. -/
theorem isometricGroup_semiInner_generator_zero (U : StronglyContinuousGroup X)
    (hiso : ∀ t : ℝ, Isometry (U t)) (x : U.domain) :
    AccretiveOperator.upperSemiInner
        (U.generator ⟨(x : X), by rw [U.generator_domain]; exact x.2⟩) (x : X) = 0 ∧
      AccretiveOperator.lowerSemiInner
        (U.generator ⟨(x : X), by rw [U.generator_domain]; exact x.2⟩) (x : X) = 0 := by
  set k : X := (x : X)
  set z : X := U.generator ⟨k, by rw [U.generator_domain]; exact x.2⟩
  have hnorm_iso : ∀ (t : ℝ) (w : X), ‖U t w‖ = ‖w‖ := fun t w ↦ by
    simpa only [dist_zero_right, map_zero] using (hiso t).dist_eq w 0
  let q : ℝ → X := fun s ↦ (1 / s) • (U s k - k)
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 z) := U.generator_tendsto x
  have h_upper : AccretiveOperator.upperSemiInner z k ≤ 0 := by
    have hcont := ((AccretiveOperator.continuous_upperSemiInner_left k).tendsto z).comp hq
    refine le_of_tendsto hcont ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hstep : k + s • q s = U s k := by
      dsimp [q]; rw [one_div, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
    calc
      AccretiveOperator.upperSemiInner (q s) k ≤ (‖k + s • q s‖ - ‖k‖) / s :=
        AccretiveOperator.upperSemiInner_le_div hs
      _ = 0 := by rw [hstep, hnorm_iso s k, sub_self, zero_div]
  let q_neg : ℝ → X := fun s ↦ (1 / s) • (U (-s) k - k)
  have hq_neg : Tendsto q_neg (𝓝[>] (0 : ℝ)) (𝓝 (-z)) := by
    have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have h0 : Tendsto (fun s : ℝ ↦ U (-s) z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have hc : Tendsto (fun s : ℝ ↦ U (-s) z) (𝓝[>] (0 : ℝ)) (𝓝 (U 0 z)) :=
        ((U.continuous_orbit z).tendsto 0).comp hneg
      simpa only [U.map_zero_apply] using hc
    have hneg_zero : Tendsto (fun s : ℝ ↦ U (-s) z - z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using h0.sub_const z
    have hdiff : Tendsto (fun s : ℝ ↦ U (-s) (q s) - z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [(Metric.tendsto_nhds.mp hq) (ε / 2) (half_pos hε),
        (Metric.tendsto_nhds.mp hneg_zero) (ε / 2) (half_pos hε)] with s hs1 hs2
      rw [dist_eq_norm] at hs1; rw [dist_zero_right] at hs2 ⊢
      calc
        ‖U (-s) (q s) - z‖ = ‖U (-s) (q s - z) + (U (-s) z - z)‖ := by rw [map_sub]; abel_nf
        _ ≤ ‖U (-s) (q s - z)‖ + ‖U (-s) z - z‖ := norm_add_le _ _
        _ = ‖q s - z‖ + ‖U (-s) z - z‖ := by rw [hnorm_iso (-s) (q s - z)]
        _ < ε / 2 + ε / 2 := add_lt_add hs1 hs2
        _ = ε := add_halves ε
    have hUqs : Tendsto (fun s : ℝ ↦ U (-s) (q s)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa only [sub_add_cancel, zero_add] using hdiff.add_const z
    refine hUqs.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    dsimp [q, q_neg]
    rw [map_smul, map_sub, U.map_neg_apply_map_apply, ← smul_neg, neg_sub]
  have h_lower_nonneg : 0 ≤ AccretiveOperator.lowerSemiInner z k := by
    have hneg_le : AccretiveOperator.upperSemiInner (-z) k ≤ 0 := by
      refine le_of_tendsto
        (((AccretiveOperator.continuous_upperSemiInner_left k).tendsto (-z)).comp hq_neg) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hstep : k + s • q_neg s = U (-s) k := by
        dsimp [q_neg]; rw [one_div, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
      calc
        AccretiveOperator.upperSemiInner (q_neg s) k ≤ (‖k + s • q_neg s‖ - ‖k‖) / s :=
          AccretiveOperator.upperSemiInner_le_div hs
        _ = 0 := by rw [hstep, hnorm_iso (-s) k, sub_self, zero_div]
    rw [AccretiveOperator.lowerSemiInner_def]
    linarith
  have hle := AccretiveOperator.lowerSemiInner_le_upperSemiInner z k
  exact ⟨by linarith, by linarith⟩

/-- For any isometric $C_0$-group `U` on a real normed space (without completeness), both
`pmapToAccretive U.generator` and `pmapToAccretive (-U.generator)` are accretive. -/
theorem isometricGroup_pmGenerator_accretive (U : StronglyContinuousGroup X)
    (hiso : ∀ t : ℝ, Isometry (U t)) :
    AccretiveOperator.IsAccretive (pmapToAccretive U.generator) ∧
      AccretiveOperator.IsAccretive (pmapToAccretive (-U.generator)) := by
  constructor
  · rw [AccretiveOperator.isAccretive_iff_upperSemiInner_nonneg]
    intro x y u v hu hv
    rcases mem_pmapToAccretive_iff.mp hu with ⟨hx, rfl⟩
    rcases mem_pmapToAccretive_iff.mp hv with ⟨hy, rfl⟩
    have hxy : x - y ∈ U.domain :=
      U.domain.sub_mem (U.generator_domain ▸ hx) (U.generator_domain ▸ hy)
    have hsub : U.generator ⟨x, hx⟩ - U.generator ⟨y, hy⟩ =
        U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩ :=
      (U.generator.map_sub ⟨x, hx⟩ ⟨y, hy⟩).symm.trans (congrArg U.generator (Subtype.ext rfl))
    rw [hsub, (isometricGroup_semiInner_generator_zero U hiso ⟨x - y, hxy⟩).1]
  · rw [AccretiveOperator.isAccretive_iff_upperSemiInner_nonneg]
    intro x y u v hu hv
    rcases mem_pmapToAccretive_iff.mp hu with ⟨hx, rfl⟩
    rcases mem_pmapToAccretive_iff.mp hv with ⟨hy, rfl⟩
    have hxG : x ∈ U.generator.domain := (LinearPMap.neg_domain U.generator) ▸ hx
    have hyG : y ∈ U.generator.domain := (LinearPMap.neg_domain U.generator) ▸ hy
    have hxy : x - y ∈ U.domain :=
      U.domain.sub_mem (U.generator_domain ▸ hxG) (U.generator_domain ▸ hyG)
    have hsub : (-U.generator) ⟨x, hx⟩ - (-U.generator) ⟨y, hy⟩ =
        -U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩ := by
      simp only [LinearPMap.neg_apply]
      have h := U.generator.map_sub ⟨x, hxG⟩ ⟨y, hyG⟩
      calc
        -U.generator ⟨x, _⟩ - -U.generator ⟨y, _⟩ =
            -(U.generator ⟨x, hxG⟩ - U.generator ⟨y, hyG⟩) := by abel
        _ = -U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩ := by
          rw [← h]; exact congrArg (fun w ↦ -U.generator w) (Subtype.ext rfl)
    rw [hsub]
    have hlow := (isometricGroup_semiInner_generator_zero U hiso ⟨x - y, hxy⟩).2
    rw [AccretiveOperator.lowerSemiInner_def] at hlow
    linarith

private def isometricGroupContractionSemigroup (U : StronglyContinuousGroup X)
    (hiso : ∀ t : ℝ, Isometry (U t)) : ContractionSemigroup X where
  toStronglyContinuousSemigroup := U.toSemigroup
  contracting t := by
    change ‖U.toSemigroup t‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, U.toSemigroup_apply]
    simpa only [dist_zero_right, map_zero] using ((hiso (t : ℝ)).dist_eq x 0).le

/-- Over a real Banach space, both `pmapToAccretive U.generator` and
`pmapToAccretive (-U.generator)` are $m$-accretive for every isometric $C_0$-group `U`. -/
theorem isometricGroup_pmGenerator_mAccretive [CompleteSpace X] (U : StronglyContinuousGroup X)
    (hiso : ∀ t : ℝ, Isometry (U t)) :
    AccretiveOperator.IsMAccretive (pmapToAccretive U.generator) ∧
      AccretiveOperator.IsMAccretive (pmapToAccretive (-U.generator)) := by
  have hiso_ref : ∀ t : ℝ, Isometry (U.reflect t) := fun t ↦ by
    rw [U.reflect_apply]; exact hiso (-t)
  have hm_fwd :=
    contractionSemigroup_neg_generator_isMAccretive (isometricGroupContractionSemigroup U hiso)
  have hm_ref := contractionSemigroup_neg_generator_isMAccretive
    (isometricGroupContractionSemigroup U.reflect hiso_ref)
  have hgen_fwd :
      (isometricGroupContractionSemigroup U hiso).toStronglyContinuousSemigroup.generator =
        U.generator := U.generator_def.symm
  have hgen_ref :
      (isometricGroupContractionSemigroup
        U.reflect hiso_ref).toStronglyContinuousSemigroup.generator = -U.generator :=
    reflectGroup_generator_eq_neg_simp U
  rw [hgen_fwd] at hm_fwd
  rw [hgen_ref, neg_neg] at hm_ref
  exact ⟨hm_ref, hm_fwd⟩

end DissipativeAccretive

/-! ### 3. Stone Generators, Skew-Adjointness, and Unitary Semi-Inner Vanishing -/

section StoneBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Stone generator skew-adjointness and semi-inner vanishing theorem**: for a unitary
$C_0$-group `U` on a complex Hilbert space `H`, `U.complexGenerator hU` is skew-adjoint,
`U.stoneGenerator hU` is self-adjoint, and both directional semi-inner brackets of
`Complex.I • U.stoneGenerator hU x` against `x` vanish on `(U.stoneGenerator hU).domain`. -/
theorem stoneGenerator_skewAdjoint_semiInner_zero [CompleteSpace H]
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary) :
    (U.complexGenerator hU).adjoint = -U.complexGenerator hU ∧
      IsSelfAdjoint (U.stoneGenerator hU) ∧
      ∀ x : (U.stoneGenerator hU).domain,
        AccretiveOperator.upperSemiInner (Complex.I • U.stoneGenerator hU x) (x : H) = 0 ∧
          AccretiveOperator.lowerSemiInner (Complex.I • U.stoneGenerator hU x) (x : H) = 0 := by
  refine ⟨hU.complexGenerator_adjoint_eq_neg, U.isSelfAdjoint_stoneGenerator hU, fun x ↦ ?_⟩
  have hxU : (x : H) ∈ U.domain :=
    (U.mem_complexDomain_iff hU (x : H)).mp (U.stoneGenerator_domain hU ▸ x.2)
  have hxC : (x : H) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain, ← U.stoneGenerator_domain hU]; exact x.2
  have hxsmul : (x : H) ∈ (Complex.I • U.stoneGenerator hU).domain := by
    rw [LinearPMap.smul_domain]; exact x.2
  have hval : Complex.I • U.stoneGenerator hU x =
      U.generator ⟨(x : H), by rw [U.generator_domain]; exact hxU⟩ := by
    have hsmul := LinearPMap.congr_fun (U.complexGenerator_eq_I_smul_stoneGenerator hU) hxC hxsmul
    rw [LinearPMap.smul_apply] at hsmul
    have hsub : (⟨(x : H), hxsmul⟩ : (U.stoneGenerator hU).domain) = x := Subtype.ext rfl
    rw [hsub] at hsmul
    rw [← hsmul, U.complexGenerator_apply hU]
  rw [hval]
  exact isometricGroup_semiInner_generator_zero U hU.isometry ⟨(x : H), hxU⟩

/-- Both `pmapToAccretive U.generator` and `pmapToAccretive (-U.generator)` are $m$-accretive
for every unitary $C_0$-group `U` on a complex Hilbert space. -/
theorem unitaryGroup_pmGenerator_mAccretive [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) :
    AccretiveOperator.IsMAccretive (pmapToAccretive U.generator) ∧
      AccretiveOperator.IsMAccretive (pmapToAccretive (-U.generator)) :=
  isometricGroup_pmGenerator_mAccretive U hU.isometry

/-- The quadratic form `⟪x, U.stoneGenerator hU x⟫_ℂ` of the Stone generator of a unitary
$C_0$-group is purely real. -/
theorem stoneGenerator_inner_im_eq_zero [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (x : (U.stoneGenerator hU).domain) :
    (⟪(x : H), U.stoneGenerator hU x⟫_ℂ).im = 0 := by
  simpa only [RCLike.im_to_complex] using
    (U.isSelfAdjoint_stoneGenerator hU).isFormalAdjoint.im_inner_self_apply x

/-- Time reversal of a unitary group preserves complex linearity and negates the complex
generator. -/
theorem unitaryReflect_complexGenerator_eq_neg [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) :
    U.reflect.complexGenerator hU.reflect = -U.complexGenerator hU := by
  simpa only [StronglyContinuousGroup.complexGenerator_def] using
    U.reflect_complexGenerator hU.isComplexLinear

/-- Outside the imaginary axis, every `z : ℂ` with `z.re ≠ 0` lies in the resolvent set of
`U.complexGenerator hU` with bound `‖R(z, U.complexGenerator hU)‖ ≤ |z.re|⁻¹`. -/
theorem unitaryGroup_resolvent_norm_le [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) {z : ℂ} (hz : z.re ≠ 0) :
    z ∈ LinearPMap.resolventSet (U.complexGenerator hU) ∧
      ‖LinearPMap.resolvent (U.complexGenerator hU) z‖ ≤ |z.re|⁻¹ := by
  have hpos : (0 : ℝ) < |z.re| := abs_pos.mpr hz
  have hmem := U.mem_resolventSet_complexGenerator hU.isComplexLinear
    hU.hasGrowthBound_zero_one hpos
  have hnorm := U.norm_resolvent_complexGenerator_le hU.isComplexLinear
    hU.hasGrowthBound_zero_one hpos
  rw [sub_zero, one_div] at hnorm
  rw [← U.complexGenerator_def hU] at hmem hnorm
  exact ⟨hmem, hnorm⟩

/-- For any self-adjoint operator `A : H →ₗ.[ℂ] H`, both `±(Complex.I • A).restrictScalars ℝ`
yield $m$-accretive operators via `pmapToAccretive`. -/
theorem selfAdjoint_smul_I_pmapToAccretive_mAccretive [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    AccretiveOperator.IsMAccretive (pmapToAccretive ((Complex.I • A).restrictScalars ℝ)) ∧
      AccretiveOperator.IsMAccretive (pmapToAccretive (-(Complex.I • A).restrictScalars ℝ)) := by
  have hplus := hA.isMDissipative_smul_restrictScalars Complex.I_re Complex.I_ne_zero
  have hminus := hA.isMDissipative_smul_restrictScalars (c := -Complex.I) (by simp)
    (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [← LinearPMap.restrictScalars_smul] at hplus hminus
  rw [LinearPMap.neg_smul, LinearPMap.restrictScalars_neg] at hminus
  refine ⟨?_, (isMAccretive_pmapToAccretive_neg_iff_isMDissipative _).mpr hplus⟩
  simpa only [neg_neg] using (isMAccretive_pmapToAccretive_neg_iff_isMDissipative _).mpr hminus

/-- Stone's theorem combined with $m$-accretivity: every self-adjoint `A : H →ₗ.[ℂ] H` is the
Stone generator of a unique unitary $C_0$-group `U`, with `±U.generator` $m$-accretive. -/
theorem selfAdjoint_existsUnique_unitaryGroup_mAccretive [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    ∃! U : StronglyContinuousGroup H,
      ∃ hU : U.IsUnitary,
        U.stoneGenerator hU = A ∧
          AccretiveOperator.IsMAccretive (pmapToAccretive U.generator) ∧
          AccretiveOperator.IsMAccretive (pmapToAccretive (-U.generator)) := by
  obtain ⟨U, ⟨hU, hUA⟩, huniq⟩ := hA.existsUnique_isUnitary_complexGenerator_eq_I_smul
  have hstone : U.stoneGenerator hU = A := by
    rw [StronglyContinuousGroup.stoneGenerator_def, hUA, smul_smul]; simp
  have hm := unitaryGroup_pmGenerator_mAccretive U hU
  refine ⟨U, ⟨hU, hstone, hm.1, hm.2⟩, fun V ⟨hV, hVstone, _, _⟩ ↦ huniq V ⟨hV, ?_⟩⟩
  rw [V.complexGenerator_eq_I_smul_stoneGenerator hV, hVstone]

end StoneBridge

/-! ### 4. Bounded Generators and Bounded-Perturbation Stability -/

section BoundedPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Characterization of the bounded-generator group `(ofBounded B).generator` as an accretive
operator on `Set.univ`. -/
theorem ofBounded_domain_eq_top_accretive_iff [CompleteSpace X] (B : X →L[ℝ] X) :
    (StronglyContinuousGroup.ofBounded B).domain = ⊤ ∧
      AccretiveOperator.dom (pmapToAccretive (StronglyContinuousGroup.ofBounded B).generator) =
        Set.univ ∧
      (AccretiveOperator.IsAccretive
          (pmapToAccretive (StronglyContinuousGroup.ofBounded B).generator) ↔
        ∀ x : X, 0 ≤ AccretiveOperator.upperSemiInner (B x) x) := by
  refine ⟨StronglyContinuousGroup.ofBounded_domain_eq_top B, ?_, ?_⟩
  · rw [pmapToAccretive_ofBounded_generator, AccretiveOperator.dom_ofFun]
  · rw [pmapToAccretive_ofBounded_generator,
      AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
    exact ⟨fun h x ↦ by simpa only [sub_zero, map_zero] using h x 0,
      fun h x y ↦ by simpa only [map_sub] using h (x - y)⟩

/-- A bounded linear operator `B` generates an $m$-accretive operator `(ofBounded B).generator`
if and only if it is accretive. -/
theorem ofBounded_mAccretive_iff_accretive [CompleteSpace X] (B : X →L[ℝ] X) :
    AccretiveOperator.IsMAccretive
        (pmapToAccretive (StronglyContinuousGroup.ofBounded B).generator) ↔
      AccretiveOperator.IsAccretive
        (pmapToAccretive (StronglyContinuousGroup.ofBounded B).generator) := by
  refine ⟨AccretiveOperator.IsMAccretive.isAccretive, fun hAcc ↦ ?_⟩
  have hgen_neg : -(StronglyContinuousGroup.ofBounded B).generator =
      (StronglyContinuousGroup.ofBounded (-B)).generator := by
    rw [← StronglyContinuousGroup.reflect_generator, StronglyContinuousGroup.ofBounded_reflect]
  have hdis : IsDissipative (StronglyContinuousGroup.ofBounded (-B)).generator := by
    rw [← hgen_neg]; exact (isAccretive_pmapToAccretive_iff_isDissipative_neg _).mp hAcc
  have hsurj := (StronglyContinuousGroup.ofBounded (-B)).toSemigroup.smul_sub_generator_surjective
    (StronglyContinuousGroup.ofBounded_hasGrowthBound (-B)).toSemigroup
    (by linarith [norm_nonneg (-B)] : ‖-B‖ < ‖-B‖ + 1)
  rw [← StronglyContinuousGroup.generator_def] at hsurj
  have hm_acc := (isMAccretive_pmapToAccretive_neg_iff_isMDissipative _).mpr
    (hdis.isMDissipative (by positivity) hsurj)
  rwa [← hgen_neg, neg_neg] at hm_acc

/-- `(ofBounded (-B)).toSemigroup` is a contraction semigroup if and only if
`pmapToAccretive (ofBounded B).generator` is accretive. -/
theorem ofBounded_neg_norm_le_one_iff_accretive [CompleteSpace X] (B : X →L[ℝ] X) :
    (∀ t : ℝ≥0, ‖(StronglyContinuousGroup.ofBounded (-B)).toSemigroup t‖ ≤ 1) ↔
      AccretiveOperator.IsAccretive
        (pmapToAccretive (StronglyContinuousGroup.ofBounded B).generator) := by
  have hgen_neg : -(StronglyContinuousGroup.ofBounded B).generator =
      (StronglyContinuousGroup.ofBounded (-B)).generator := by
    rw [← StronglyContinuousGroup.reflect_generator, StronglyContinuousGroup.ofBounded_reflect]
  constructor
  · intro hle
    let S : ContractionSemigroup X :=
      { toStronglyContinuousSemigroup := (StronglyContinuousGroup.ofBounded (-B)).toSemigroup
        contracting := hle }
    have hm := contractionSemigroup_neg_generator_isMAccretive S
    have h1 : S.toStronglyContinuousSemigroup.generator =
        (StronglyContinuousGroup.ofBounded (-B)).generator :=
      (StronglyContinuousGroup.ofBounded (-B)).generator_def.symm
    rw [h1, ← hgen_neg, neg_neg] at hm
    exact hm.isAccretive
  · intro hAcc
    have hmAcc := (ofBounded_mAccretive_iff_accretive B).mpr hAcc
    rw [← neg_neg (StronglyContinuousGroup.ofBounded B).generator, hgen_neg] at hmAcc
    have hmDis := (isMAccretive_pmapToAccretive_neg_iff_isMDissipative _).mp hmAcc
    have hdense : Dense ((StronglyContinuousGroup.ofBounded (-B)).generator.domain : Set X) := by
      rw [StronglyContinuousGroup.generator_domain, StronglyContinuousGroup.ofBounded_domain_eq_top]
      exact dense_univ
    obtain ⟨S, hSgen⟩ := hmDis.exists_contractionSemigroup_generator_eq hdense
    rw [StronglyContinuousGroup.generator_def] at hSgen
    have hSeq := StronglyContinuousSemigroup.eq_of_generator_eq hSgen
    intro t; rw [← hSeq]; exact S.contracting t

/-- Bundled `ContractionSemigroup` version of `ofBounded_neg_norm_le_one_iff_accretive`. -/
theorem ofBounded_neg_isContractionSemigroup_iff_accretive [CompleteSpace X] (B : X →L[ℝ] X) :
    (∃ S : ContractionSemigroup X,
        S.toStronglyContinuousSemigroup = (StronglyContinuousGroup.ofBounded (-B)).toSemigroup) ↔
      AccretiveOperator.IsAccretive
        (pmapToAccretive (StronglyContinuousGroup.ofBounded B).generator) := by
  rw [← ofBounded_neg_norm_le_one_iff_accretive B]
  exact ⟨fun ⟨S, hS⟩ t ↦ hS ▸ S.contracting t, fun hle ↦
    ⟨{ toStronglyContinuousSemigroup := (StronglyContinuousGroup.ofBounded (-B)).toSemigroup
       contracting := hle }, rfl⟩⟩

private theorem neg_vadd_eq_neg_vadd_neg (f : X →ₗ[ℝ] X) (A : X →ₗ.[ℝ] X) :
    -(f +ᵥ A) = (-f) +ᵥ (-A) := by
  refine LinearPMap.ext rfl fun x hx hy ↦ ?_
  rw [LinearPMap.neg_apply, LinearPMap.vadd_apply, LinearPMap.vadd_apply,
    LinearMap.neg_apply, LinearPMap.neg_apply]
  abel

private theorem productOrbit_hasDerivWithinAt_zero [CompleteSpace X]
    (S T : StronglyContinuousSemigroup X) (hgen : T.generator = -S.generator)
    {x : X} (hx : x ∈ T.domain) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u : ℝ ↦ S.realOperator u (T.realOperator u x)) 0 (Set.Ici s) s := by
  have hdom : T.domain = S.domain := by
    rw [← T.generator_domain, hgen, LinearPMap.neg_domain, S.generator_domain]
  set y : X := T.realOperator s x
  have hyT : y ∈ T.domain := T.realOperator_mem_domain hx
  have hyS : y ∈ S.domain := hdom ▸ hyT
  have hyT' : y ∈ T.generator.domain := by rw [T.generator_domain]; exact hyT
  have hyS' : y ∈ S.generator.domain := by rw [S.generator_domain]; exact hyS
  set a : X := S.generator ⟨y, hyS'⟩
  have hTa : T.generator ⟨y, hyT'⟩ = -a := by
    have h := LinearPMap.congr_fun hgen hyT' ((LinearPMap.neg_domain S.generator).symm ▸ hyS')
    simpa only [LinearPMap.neg_apply, a] using h
  have hquot : Tendsto (fun u : ℝ ↦ (u - s)⁻¹ • (T.realOperator (u - s) y - y))
      (𝓝[>] s) (𝓝 (-a)) := by
    simpa only [hTa] using T.generator_tendsto_comp_sub_const ⟨y, hyT⟩ s
  have hslope : HasDerivWithinAt (fun u : ℝ ↦ S.realOperator u y) (S.realOperator s a)
      (Set.Ici s) s := by
    simpa only [a] using S.realOperator_hasDerivWithinAt_map_generator ⟨y, hyS⟩ hs
  simpa only [map_neg, neg_add_cancel] using
    S.hasDerivWithinAt_realOperator_apply_realOperator T (f := fun u ↦ u) hs
      (tendsto_id.mono_left nhdsWithin_le_nhds) hquot hslope

private theorem comp_eq_id_of_neg_generator_via_meanValue [CompleteSpace X]
    (S T : StronglyContinuousSemigroup X) (hgen : T.generator = -S.generator) (t : ℝ≥0) :
    (S t).comp (T t) = ContinuousLinearMap.id ℝ X := by
  refine T.continuousLinearMap_ext_of_eqOn_domain fun x hx ↦ ?_
  have hcont : ContinuousOn (fun u : ℝ ↦ S.realOperator u (T.realOperator u x))
      (Set.Icc 0 (t : ℝ)) :=
    S.continuousOn_realOperator_apply continuousOn_id
      ((T.realOperator_continuousOn_Ici x).mono fun _ hu ↦ hu.1)
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun _ hu ↦ productOrbit_hasDerivWithinAt_zero S T hgen hx hu.1)
    (t : ℝ) (Set.right_mem_Icc.mpr t.coe_nonneg)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, S.realOperator_coe,
    T.realOperator_coe, S.realOperator_zero_apply, T.realOperator_zero_apply] using hconst

/-- **Bounded perturbation theorem for strongly continuous groups**: given a $C_0$-group `U`
on a real Banach space with two-sided growth bound `(ω, M)` and `B : X →L[ℝ] X`, there exists a
unique $C_0$-group `U_B` with generator `(B : X →ₗ[ℝ] X) +ᵥ U.generator`, time-reversed generator
`(-B : X →ₗ[ℝ] X) +ᵥ (-U.generator)`, and two-sided growth bound `(ω + M * ‖B‖, M)`. -/
theorem exists_perturbedGroup_generator_eq_vadd [CompleteSpace X]
    (U : StronglyContinuousGroup X) {ω M : ℝ} (hb : U.HasGrowthBound ω M) (B : X →L[ℝ] X) :
    ∃! U_B : StronglyContinuousGroup X,
      U_B.generator = (B : X →ₗ[ℝ] X) +ᵥ U.generator ∧
        U_B.reflect.generator = (-B : X →ₗ[ℝ] X) +ᵥ (-U.generator) ∧
        U_B.HasGrowthBound (ω + M * ‖B‖) M := by
  obtain ⟨S_fwd, hS_fwd_gen, hS_fwd_bd⟩ := U.toSemigroup.exists_generator_eq_vadd hb.toSemigroup B
  obtain ⟨S_bwd, hS_bwd_gen, hS_bwd_bd⟩ :=
    U.reflect.toSemigroup.exists_generator_eq_vadd hb.reflect.toSemigroup (-B)
  rw [← U.generator_def] at hS_fwd_gen
  rw [← U.reflect.generator_def, U.reflect_generator] at hS_bwd_gen
  have hBneg : ((-B : X →L[ℝ] X) : X →ₗ[ℝ] X) = -(B : X →ₗ[ℝ] X) := rfl
  have hgen_opp : S_bwd.generator = -S_fwd.generator := by
    rw [hS_bwd_gen, hS_fwd_gen, hBneg, neg_vadd_eq_neg_vadd_neg]
  have hST := comp_eq_id_of_neg_generator_via_meanValue S_fwd S_bwd hgen_opp
  have hTS := comp_eq_id_of_neg_generator_via_meanValue S_bwd S_fwd (by rw [hgen_opp, neg_neg])
  let U_B : StronglyContinuousGroup X := S_fwd.toGroupOfInverse S_bwd hST hTS
  have hUB_gen : U_B.generator = (B : X →ₗ[ℝ] X) +ᵥ U.generator := by
    rw [U_B.generator_def, StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup, hS_fwd_gen]
  have hUB_ref_gen : U_B.reflect.generator = (-B : X →ₗ[ℝ] X) +ᵥ (-U.generator) := by
    rw [U_B.reflect.generator_def,
      StronglyContinuousSemigroup.toGroupOfInverse_reflect_toSemigroup, hS_bwd_gen]
    rfl
  have hUB_bd : U_B.HasGrowthBound (ω + M * ‖B‖) M := by
    refine StronglyContinuousGroup.hasGrowthBound_of_bound hb.one_le fun t ↦ ?_
    rcases le_or_gt 0 t with ht | ht
    · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonneg _ _ _ _ ht,
        abs_of_nonneg ht]
      exact hS_fwd_bd.bound t ht
    · rw [StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonpos _ _ _ _ ht.le,
        abs_of_neg ht]
      simpa only [norm_neg] using hS_bwd_bd.bound (-t) (neg_nonneg.mpr ht.le)
  refine ⟨U_B, ⟨hUB_gen, hUB_ref_gen, hUB_bd⟩, fun V ⟨hVgen, _, _⟩ ↦ ?_⟩
  exact StronglyContinuousGroup.eq_of_generator_eq (hVgen.trans hUB_gen.symm)

/-- Mutually inverse semigroup law for bounded perturbations of a $C_0$-group's forward and
reflected halves. -/
theorem perturbedGroup_inverse_law [CompleteSpace X] (U : StronglyContinuousGroup X)
    {ω M : ℝ} (hb : U.HasGrowthBound ω M) (B : X →L[ℝ] X) :
    ∃ (S_fwd S_bwd : StronglyContinuousSemigroup X),
      S_fwd.generator = (B : X →ₗ[ℝ] X) +ᵥ U.generator ∧
        S_bwd.generator = -S_fwd.generator ∧
        ∀ t : ℝ≥0, (S_fwd t).comp (S_bwd t) = ContinuousLinearMap.id ℝ X ∧
          (S_bwd t).comp (S_fwd t) = ContinuousLinearMap.id ℝ X := by
  obtain ⟨S_fwd, hS_fwd_gen, _⟩ := U.toSemigroup.exists_generator_eq_vadd hb.toSemigroup B
  obtain ⟨S_bwd, hS_bwd_gen, _⟩ :=
    U.reflect.toSemigroup.exists_generator_eq_vadd hb.reflect.toSemigroup (-B)
  rw [← U.generator_def] at hS_fwd_gen
  rw [← U.reflect.generator_def, U.reflect_generator] at hS_bwd_gen
  have hopp : S_bwd.generator = -S_fwd.generator := by
    rw [hS_bwd_gen, hS_fwd_gen]; exact neg_vadd_eq_neg_vadd_neg (B : X →ₗ[ℝ] X) U.generator |>.symm
  exact ⟨S_fwd, S_bwd, hS_fwd_gen, hopp, fun t ↦
    ⟨StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg hopp t,
      StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg' hopp t⟩⟩

/-- **Shifted bounded-perturbation $m$-accretivity for isometric $C_0$-groups**: for an isometric
group `U` on a Banach space and `B : X →L[ℝ] X`, both `-((B - ‖B‖ I) +ᵥ U.generator)` and
`-((-B - ‖B‖ I) +ᵥ (-U.generator))` are $m$-accretive. -/
theorem isometricGroup_boundedPerturbation_shift_mAccretive [CompleteSpace X]
    (U : StronglyContinuousGroup X) (hiso : ∀ t : ℝ, Isometry (U t)) (B : X →L[ℝ] X) :
    AccretiveOperator.IsMAccretive
        (pmapToAccretive (-(((B : X →ₗ[ℝ] X) - ‖B‖ • LinearMap.id) +ᵥ U.generator))) ∧
      AccretiveOperator.IsMAccretive
        (pmapToAccretive (-(((-B : X →ₗ[ℝ] X) - ‖B‖ • LinearMap.id) +ᵥ (-U.generator)))) := by
  have hm := isometricGroup_pmGenerator_mAccretive U hiso
  have hdis_fwd := (isMAccretive_pmapToAccretive_neg_iff_isMDissipative U.generator).mp hm.2
  have hdis_bwd : IsMDissipative (-U.generator) := by
    have hm1 := hm.1; rw [← neg_neg U.generator] at hm1
    exact (isMAccretive_pmapToAccretive_neg_iff_isMDissipative (-U.generator)).mp hm1
  have hp_fwd := hdis_fwd.subScalar_vadd B
  have hp_bwd := hdis_bwd.subScalar_vadd (-B)
  rw [LinearPMap.subScalar_vadd] at hp_fwd hp_bwd
  have hBneg : ((-B : X →L[ℝ] X) : X →ₗ[ℝ] X) = (-B : X →ₗ[ℝ] X) := rfl
  rw [norm_neg, hBneg] at hp_bwd
  exact ⟨(isMAccretive_pmapToAccretive_neg_iff_isMDissipative _).mpr hp_fwd,
    (isMAccretive_pmapToAccretive_neg_iff_isMDissipative _).mpr hp_bwd⟩

/-- `LinearPMap.subScalar` formulation of
`isometricGroup_boundedPerturbation_shift_mAccretive`. -/
theorem isometricGroup_boundedPerturbation_subScalar_mAccretive [CompleteSpace X]
    (U : StronglyContinuousGroup X) (hiso : ∀ t : ℝ, Isometry (U t)) (B : X →L[ℝ] X) :
    AccretiveOperator.IsMAccretive
        (pmapToAccretive (-(LinearPMap.subScalar ((B : X →ₗ[ℝ] X) +ᵥ U.generator) ‖B‖))) ∧
      AccretiveOperator.IsMAccretive
        (pmapToAccretive (-(LinearPMap.subScalar ((-B : X →ₗ[ℝ] X) +ᵥ (-U.generator)) ‖B‖))) := by
  simpa only [LinearPMap.subScalar_vadd] using
    isometricGroup_boundedPerturbation_shift_mAccretive U hiso B

/-- **Additive accretivity via the lower semi-inner bracket**: if `A : X → Set X` is accretive
and `B : X → Set X` has nonnegative lower semi-inner bracket `0 ≤ lowerSemiInner (u - v) (x - y)`
for all `u ∈ B x`, `v ∈ B y`, then the pointwise sum `A + B` is accretive. -/
theorem isAccretive_add_of_lowerSemiInner_nonneg {A B : X → Set X}
    (hA : AccretiveOperator.IsAccretive A)
    (hB : ∀ ⦃x y u v : X⦄, u ∈ B x → v ∈ B y →
      0 ≤ AccretiveOperator.lowerSemiInner (u - v) (x - y)) :
    AccretiveOperator.IsAccretive (A + B) := by
  rw [AccretiveOperator.isAccretive_iff_upperSemiInner_nonneg]
  intro x y w₁ w₂ hw₁ hw₂
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Set.mem_add.mp hw₁
  obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Set.mem_add.mp hw₂
  have hu := hA.upperSemiInner_nonneg hu₁ hu₂
  have hv := hB hv₁ hv₂
  have hsub := AccretiveOperator.upperSemiInner_add_le
    ((u₁ + v₁) - (u₂ + v₂)) (-(v₁ - v₂)) (x - y)
  have hid : ((u₁ + v₁) - (u₂ + v₂)) + -(v₁ - v₂) = u₁ - u₂ := by abel
  rw [hid] at hsub
  rw [AccretiveOperator.lowerSemiInner_def] at hv
  linarith

/-- Linear `vadd` specialization of `isAccretive_add_of_lowerSemiInner_nonneg`: adding a linear
map `B` with `0 ≤ lowerSemiInner (B z) z` preserves accretivity of `pmapToAccretive A`. -/
theorem isAccretive_vadd_of_lowerSemiInner_nonneg (A : X →ₗ.[ℝ] X) (B : X →ₗ[ℝ] X)
    (hA : AccretiveOperator.IsAccretive (pmapToAccretive A))
    (hB : ∀ z : X, 0 ≤ AccretiveOperator.lowerSemiInner (B z) z) :
    AccretiveOperator.IsAccretive (pmapToAccretive (B +ᵥ A)) := by
  rw [AccretiveOperator.isAccretive_iff_upperSemiInner_nonneg]
  intro x y w₁ w₂ hw₁ hw₂
  rcases mem_pmapToAccretive_iff.mp hw₁ with ⟨hx, rfl⟩
  rcases mem_pmapToAccretive_iff.mp hw₂ with ⟨hy, rfl⟩
  have hxA : x ∈ A.domain := by simpa only [LinearPMap.vadd_domain] using hx
  have hyA : y ∈ A.domain := by simpa only [LinearPMap.vadd_domain] using hy
  have hu := hA.upperSemiInner_nonneg ⟨hxA, rfl⟩ ⟨hyA, rfl⟩
  have hv : 0 ≤ AccretiveOperator.lowerSemiInner (B x - B y) (x - y) := by
    rw [← B.map_sub]; exact hB (x - y)
  have hsub := AccretiveOperator.upperSemiInner_add_le
    ((B +ᵥ A) ⟨x, hx⟩ - (B +ᵥ A) ⟨y, hy⟩) (-(B x - B y)) (x - y)
  have hid : ((B +ᵥ A) ⟨x, hx⟩ - (B +ᵥ A) ⟨y, hy⟩) + -(B x - B y) =
      A ⟨x, hxA⟩ - A ⟨y, hyA⟩ := by
    rw [LinearPMap.vadd_apply, LinearPMap.vadd_apply]; abel
  rw [hid] at hsub
  rw [AccretiveOperator.lowerSemiInner_def] at hv
  linarith

/-- For an isometric $C_0$-group `U` and an accretive bounded operator `B`,
`pmapToAccretive ((B : X →ₗ[ℝ] X) +ᵥ U.generator)` is accretive without shifting by `‖B‖`. -/
theorem isometricGroup_vadd_isAccretive_of_accretive (U : StronglyContinuousGroup X)
    (hiso : ∀ t : ℝ, Isometry (U t)) (B : X →L[ℝ] X)
    (hB : ∀ z : X, 0 ≤ AccretiveOperator.upperSemiInner (B z) z) :
    AccretiveOperator.IsAccretive (pmapToAccretive ((B : X →ₗ[ℝ] X) +ᵥ U.generator)) := by
  rw [AccretiveOperator.isAccretive_iff_upperSemiInner_nonneg]
  intro x y w₁ w₂ hw₁ hw₂
  rcases mem_pmapToAccretive_iff.mp hw₁ with ⟨hx, rfl⟩
  rcases mem_pmapToAccretive_iff.mp hw₂ with ⟨hy, rfl⟩
  have hxy : x - y ∈ U.domain := U.domain.sub_mem
    (by simpa only [LinearPMap.vadd_domain, U.generator_domain] using hx)
    (by simpa only [LinearPMap.vadd_domain, U.generator_domain] using hy)
  have hzero := (isometricGroup_semiInner_generator_zero U hiso ⟨x - y, hxy⟩).2
  have hBxy := hB (x - y)
  have hsub := AccretiveOperator.upperSemiInner_add_le
    (((B : X →ₗ[ℝ] X) +ᵥ U.generator) ⟨x, hx⟩ - ((B : X →ₗ[ℝ] X) +ᵥ U.generator) ⟨y, hy⟩)
    (-U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩) (x - y)
  have hid :
      (((B : X →ₗ[ℝ] X) +ᵥ U.generator) ⟨x, hx⟩ - ((B : X →ₗ[ℝ] X) +ᵥ U.generator) ⟨y, hy⟩) +
          -U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩ =
        B (x - y) := by
    rw [LinearPMap.vadd_apply, LinearPMap.vadd_apply, map_sub]
    have hgen :
        U.generator ⟨x, (LinearPMap.vadd_domain (B : X →ₗ[ℝ] X) U.generator).symm ▸ hx⟩ -
          U.generator ⟨y, (LinearPMap.vadd_domain (B : X →ₗ[ℝ] X) U.generator).symm ▸ hy⟩ =
        U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩ :=
      (U.generator.map_sub ⟨x, _⟩ ⟨y, _⟩).symm.trans (congrArg U.generator (Subtype.ext rfl))
    have hsplit : ((B : X →ₗ[ℝ] X) x + U.generator ⟨x, hx⟩) -
        ((B : X →ₗ[ℝ] X) y + U.generator ⟨y, hy⟩) +
        -U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩ =
        ((B : X →ₗ[ℝ] X) x - (B : X →ₗ[ℝ] X) y) +
          ((U.generator ⟨x, hx⟩ - U.generator ⟨y, hy⟩) -
            U.generator ⟨x - y, by rw [U.generator_domain]; exact hxy⟩) := by abel
    rw [hsplit, hgen, sub_self, add_zero]; rfl
  rw [hid] at hsub
  rw [AccretiveOperator.lowerSemiInner_def] at hzero
  linarith

/-- The zero-bounded group `StronglyContinuousGroup.ofBounded 0` has $m$-accretive zero
generator on `⊤` and equals the identity semigroup on `[0, ∞)`. -/
theorem identityGroup_generator_zero_accretive [CompleteSpace X] :
    (StronglyContinuousGroup.ofBounded (0 : X →L[ℝ] X)).domain = ⊤ ∧
      AccretiveOperator.IsMAccretive
        (pmapToAccretive (-(StronglyContinuousGroup.ofBounded (0 : X →L[ℝ] X)).generator)) ∧
      AccretiveOperator.IsMAccretive
        (pmapToAccretive (StronglyContinuousGroup.ofBounded (0 : X →L[ℝ] X)).generator) := by
  have hgen0 : (StronglyContinuousGroup.ofBounded (0 : X →L[ℝ] X)).generator = 0 := by
    rw [StronglyContinuousGroup.ofBounded_generator]
    exact LinearPMap.ext rfl fun _ _ _ ↦ by simp
  have hseq : (StronglyContinuousGroup.ofBounded (0 : X →L[ℝ] X)).toSemigroup =
      StronglyContinuousSemigroup.id X :=
    StronglyContinuousSemigroup.eq_id_of_generator_eq_zero
      (by rw [← StronglyContinuousGroup.generator_def]; exact hgen0)
  refine ⟨StronglyContinuousGroup.ofBounded_domain_eq_top (0 : X →L[ℝ] X), ?_, ?_⟩
  · have h := contractionSemigroup_neg_generator_isMAccretive (ContractionSemigroup.id X)
    rwa [ContractionSemigroup.id_toStronglyContinuousSemigroup, ← hseq,
      ← StronglyContinuousGroup.generator_def] at h
  · have h := contractionSemigroup_neg_generator_isMAccretive (ContractionSemigroup.id X)
    rw [ContractionSemigroup.id_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.id_generator_eq_zero, neg_zero] at h
    simpa only [hgen0] using h

end BoundedPerturbation

/-! ### 5. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Skew-symmetric rotation generator `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def skewRotTwoCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![-(x 1), x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change (-(x 1)) ^ 2 + (x 0) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2
      linarith)

/-- Defining formula for `skewRotTwoCLM`. -/
theorem skewRotTwoCLM_def (x : EuclideanSpace ℝ (Fin 2)) :
    skewRotTwoCLM x = WithLp.toLp 2 ![-(x 1), x 0] := by
  rw [skewRotTwoCLM]; rfl

/-- Zero-th coordinate of `skewRotTwoCLM x`. -/
@[simp]
theorem skewRotTwoCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    skewRotTwoCLM x 0 = -x 1 := by
  rw [skewRotTwoCLM_def]; rfl

/-- First coordinate of `skewRotTwoCLM x`. -/
@[simp]
theorem skewRotTwoCLM_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    skewRotTwoCLM x 1 = x 0 := by
  rw [skewRotTwoCLM_def]; rfl

/-- Orthogonality `⟪skewRotTwoCLM x, x⟫_ℝ = 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem skewRotTwoCLM_inner_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪skewRotTwoCLM x, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, skewRotTwoCLM_apply_zero, skewRotTwoCLM_apply_one]
  ring

/-- **Positive Banach/Hilbert witness on `ℝ²`**: `ofBounded skewRotTwoCLM` is a nontrivial
isometric $C_0$-group whose `±generator` are $m$-accretive and satisfy
`upperSemiInner = lowerSemiInner = 0` everywhere. -/
theorem rotationGroupR2_isometric_accretive_witness :
    let U := StronglyContinuousGroup.ofBounded skewRotTwoCLM
    (∀ t : ℝ, Isometry (U t)) ∧
      AccretiveOperator.IsMAccretive (pmapToAccretive U.generator) ∧
      AccretiveOperator.IsMAccretive (pmapToAccretive (-U.generator)) ∧
      (∀ x : U.domain,
        AccretiveOperator.upperSemiInner
            (U.generator ⟨(x : EuclideanSpace ℝ (Fin 2)), by
              rw [U.generator_domain]; exact x.2⟩) (x : EuclideanSpace ℝ (Fin 2)) = 0 ∧
          AccretiveOperator.lowerSemiInner
            (U.generator ⟨(x : EuclideanSpace ℝ (Fin 2)), by
              rw [U.generator_domain]; exact x.2⟩) (x : EuclideanSpace ℝ (Fin 2)) = 0) ∧
      skewRotTwoCLM (!₂[1, 0]) ≠ 0 := by
  intro U
  have hacc_pos : AccretiveOperator.IsAccretive (pmapToAccretive U.generator) := by
    rw [pmapToAccretive_ofBounded_generator,
      AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
    intro x y
    rw [AccretiveOperator.upperSemiInner_nonneg_iff_inner_nonneg, ← map_sub,
      skewRotTwoCLM_inner_self]
  have hacc_neg : AccretiveOperator.IsAccretive
      (pmapToAccretive (StronglyContinuousGroup.ofBounded (-skewRotTwoCLM)).generator) := by
    rw [pmapToAccretive_ofBounded_generator,
      AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
    intro x y
    rw [AccretiveOperator.upperSemiInner_nonneg_iff_inner_nonneg, ← map_sub,
      neg_apply, inner_neg_left, skewRotTwoCLM_inner_self, neg_zero]
  have hle_fwd : ∀ t : ℝ≥0, ‖U.toSemigroup t‖ ≤ 1 := by
    simpa only [neg_neg] using
      (ofBounded_neg_norm_le_one_iff_accretive (-skewRotTwoCLM)).mpr hacc_neg
  have hle_bwd := (ofBounded_neg_norm_le_one_iff_accretive skewRotTwoCLM).mpr hacc_pos
  have hiso : ∀ t : ℝ, Isometry (U t) := by
    refine U.isometry_of_forall_norm_le_one fun t ↦ ?_
    rcases le_or_gt 0 t with ht | ht
    · lift t to ℝ≥0 using ht
      simpa only [StronglyContinuousGroup.toSemigroup_apply] using hle_fwd t
    · lift -t to ℝ≥0 using (neg_nonneg.mpr ht.le) with s hs
      have heq : U t = (StronglyContinuousGroup.ofBounded (-skewRotTwoCLM)).toSemigroup s := by
        rw [StronglyContinuousGroup.toSemigroup_apply, hs,
          ← StronglyContinuousGroup.ofBounded_reflect, StronglyContinuousGroup.reflect_apply,
          neg_neg]
      rw [heq]; exact hle_bwd s
  have hm := isometricGroup_pmGenerator_mAccretive U hiso
  refine ⟨hiso, hm.1, hm.2, fun x ↦ isometricGroup_semiInner_generator_zero U hiso x, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  simp only [skewRotTwoCLM_apply_one, PiLp.zero_apply, Matrix.cons_val_zero] at h1
  norm_num at h1

/-- **Positive complex Stone-group witness on `ℂ`**: `ofBoundedExp (ContinuousLinearMap.id ℂ ℂ)`
is a nontrivial unitary $C_0$-group with self-adjoint Stone generator `id`, skew-adjoint complex
generator `I • id`, and vanishing semi-inner brackets for `I • stoneGenerator`. -/
theorem phaseGroupC_stone_semiInner_zero_witness :
    ∃ (U : StronglyContinuousGroup ℂ) (hU : U.IsUnitary),
      U = StronglyContinuousGroup.ofBounded
        ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ∧
      (U.complexGenerator hU).adjoint = -U.complexGenerator hU ∧
      IsSelfAdjoint (U.stoneGenerator hU) ∧
      (∀ x : (U.stoneGenerator hU).domain,
        AccretiveOperator.upperSemiInner (Complex.I • U.stoneGenerator hU x) (x : ℂ) = 0 ∧
          AccretiveOperator.lowerSemiInner (Complex.I • U.stoneGenerator hU x) (x : ℂ) = 0) ∧
      ∃ hx : (1 : ℂ) ∈ (U.stoneGenerator hU).domain,
        U.stoneGenerator hU ⟨1, hx⟩ = 1 := by
  let A : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  have hA : IsSelfAdjoint A :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by simp [A]
  let U : StronglyContinuousGroup ℂ := StronglyContinuousGroup.ofBoundedExp A
  have hU : U.IsUnitary := StronglyContinuousGroup.isUnitary_ofBoundedExp A hA
  have hUeq : U = StronglyContinuousGroup.ofBounded
      ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) :=
    StronglyContinuousGroup.eq_ofBounded_of_generator_eq _
      (StronglyContinuousGroup.ofBoundedExp_generator A)
  have hstone := stoneGenerator_skewAdjoint_semiInner_zero U hU
  have hx1 : (1 : ℂ) ∈ (U.stoneGenerator hU).domain := by
    rw [StronglyContinuousGroup.stoneGenerator_domain, U.mem_complexDomain_iff hU, hUeq,
      StronglyContinuousGroup.ofBounded_domain_eq_top]
    exact Submodule.mem_top
  have hval1 : U.stoneGenerator hU ⟨1, hx1⟩ = 1 := by
    rw [StronglyContinuousGroup.stoneGenerator_apply]
    have hcomp : U.complexGenerator hU ⟨1, by
        rw [StronglyContinuousGroup.complexGenerator_domain U hU,
          ← StronglyContinuousGroup.stoneGenerator_domain U hU]
        exact hx1⟩ = Complex.I := by
      rw [StronglyContinuousGroup.complexGenerator_apply,
        LinearPMap.congr_fun (StronglyContinuousGroup.ofBoundedExp_generator A) _ Submodule.mem_top]
      simp [A]
    rw [hcomp]; simp
  exact ⟨U, hU, hUeq, hstone.1, hstone.2.1, hstone.2.2, hx1, hval1⟩

/-- **Negative witness on `ℝ`**: for `U = ofBounded (-ContinuousLinearMap.id ℝ ℝ)`, `-U.generator`
is $m$-accretive while `U.generator` is not accretive (and `U` is not a group of isometries, with
explicit exponential decay `U 1 1 = Real.exp (-1) • 1`). -/
theorem realScalingGroup_not_accretive_witness :
    let U := StronglyContinuousGroup.ofBounded (-ContinuousLinearMap.id ℝ ℝ)
    AccretiveOperator.IsMAccretive (pmapToAccretive (-U.generator)) ∧
      ¬ AccretiveOperator.IsAccretive (pmapToAccretive U.generator) ∧
      ¬ (∀ t : ℝ, Isometry (U t)) ∧
      U.toSemigroup 1 1 = Real.exp (-1 : ℝ) := by
  intro U
  have hgen_neg : -U.generator =
      (StronglyContinuousGroup.ofBounded (ContinuousLinearMap.id ℝ ℝ)).generator := by
    rw [← StronglyContinuousGroup.reflect_generator, StronglyContinuousGroup.ofBounded_reflect,
      neg_neg]
  have hm_neg : AccretiveOperator.IsMAccretive (pmapToAccretive (-U.generator)) := by
    rw [hgen_neg, ofBounded_mAccretive_iff_accretive, pmapToAccretive_ofBounded_generator,
      AccretiveOperator.isAccretive_ofFun_iff_upperSemiInner_nonneg]
    intro x y; simp [AccretiveOperator.upperSemiInner_self]
  have hnot_acc : ¬ AccretiveOperator.IsAccretive (pmapToAccretive U.generator) := by
    intro hAcc
    have hneg : pmapToAccretive U.generator = AccretiveOperator.ofFun (fun x : ℝ ↦ -x) := by
      rw [pmapToAccretive_ofBounded_generator]; rfl
    rw [hneg] at hAcc
    exact AccretiveOperator.not_isAccretive_negReal hAcc
  have hnot_iso : ¬ (∀ t : ℝ, Isometry (U t)) := fun hiso ↦
    hnot_acc (isometricGroup_pmGenerator_accretive U hiso).1
  have horbit : U.toSemigroup 1 1 = Real.exp (-1 : ℝ) := by
    have hx : (1 : ℝ) ∈ U.toSemigroup.generator.domain := by
      rw [U.toSemigroup.generator_domain, ← U.domain_def,
        StronglyContinuousGroup.ofBounded_domain_eq_top]
      exact Submodule.mem_top
    have hgx : U.toSemigroup.generator ⟨(1 : ℝ), hx⟩ = (-1 : ℝ) • (1 : ℝ) := by
      have heq : U.toSemigroup.generator =
          ((-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).toPMap ⊤ :=
        U.generator_def.symm.trans
          (StronglyContinuousGroup.ofBounded_generator (-ContinuousLinearMap.id ℝ ℝ))
      rw [LinearPMap.congr_fun heq hx Submodule.mem_top]; simp
    simpa only [NNReal.coe_one, mul_one, smul_eq_mul] using
      U.toSemigroup.apply_eq_exp_smul_of_generator_eq_smul ⟨1, hx⟩ hgx 1
  exact ⟨hm_neg, hnot_acc, hnot_iso, horbit⟩

end Witnesses

end Analysis.C0GroupAccretiveInterop

end
