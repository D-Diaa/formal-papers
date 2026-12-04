/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Category
public import TauCeti.Geometry.Lie.Exponential.LocalInverse

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Geometry.Lie.Adjoint.Representation.Differential
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.BCH.Bracket
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Exponential.Trotter
import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Naturality of One-Parameter Subgroups, Local Exp/Log Inversion, Second-Order BCH,
  and Adjoint Differentiation

This module establishes a unified interoperability layer connecting `TauCeti.LieGroupCat`,
`mulInvariantExp`, `lieExp`, `oneParameterSubgroup`, `mulInvariantExpChart`, `mulInvariantLog`,
`lieLog`, `TauCeti.lieLocalBCH`, `TauCeti.Lie.Ad`, and real-analytic (`C^ω`) exponential and
logarithm chart regularity on real-analytic Lie groups under standard Lean axioms.

## Main declarations

* `Geometry.LieExpInterop.lieExp_naturality_lieGroupCatHom`,
  `Geometry.LieExpInterop.oneParameterSubgroup_naturality_lieGroupCatHom`,
  `Geometry.LieExpInterop.lieExp_naturality_lieGroupCatIso`,
  `Geometry.LieExpInterop.lieLog_naturality_eventuallyEq`: categorical naturality of `lieExp`,
  `oneParameterSubgroup`, and local `lieLog` under `TauCeti.LieGroupCat` morphisms and
  isomorphisms.
* `Geometry.LieExpInterop.lieExp_add_smul_eq_mul`,
  `Geometry.LieExpInterop.oneParameterSubgroup_add_commute`,
  `Geometry.LieExpInterop.commute_lieExp_of_lie_eq_zero`: additive one-parameter subgroup laws
  and exponential splitting when Lie brackets vanish or one-parameter subgroups commute.
* `Geometry.LieExpInterop.mulInvariantLog_exp_localCancel`,
  `Geometry.LieExpInterop.lieLog_lieExp_localCancel`,
  `Geometry.LieExpInterop.exists_open_analytic_exp_log_cancel`: two-sided local cancellation
  of `mulInvariantLog`/`mulInvariantExp` and `lieLog`/`lieExp`, together with open-neighborhood
  `C^ω` analyticity when the Lie group is real-analytic (`[LieGroup I ω G]`).
* `Geometry.LieExpInterop.lieLocalBCH_secondOrder_taylor`,
  `Geometry.LieExpInterop.lieTrotter_secondOrder_localCommutator`: second-order BCH expansion
  `lieLog (lieExp (t • X) * lieExp (t • Y)) = t • (X + Y) + ((t ^ 2 / 2) • ⁅X, Y⁆) + O(t ^ 3)`,
  Trotter product convergence, and the second-order group commutator asymptotic
  `lieLog (lieExp (t • X) * lieExp (t • Y) * (lieExp (t • X))⁻¹ * (lieExp (t • Y))⁻¹) -`
  `t ^ 2 • ⁅X, Y⁆ =o[𝓝 0] (t ^ 2)`.
* `Geometry.LieExpInterop.adjointAction_diff_eq_lieBracket`,
  `Geometry.LieExpInterop.adjointAction_naturality_lieGroupCatHom`,
  `Geometry.LieExpInterop.adjointAction_lieExp_eq_exp_ad`: differential at `t = 0` and at `1 : G`
  of the adjoint action equalling `ad X Y = ⁅X, Y⁆`, naturality in `LieGroupCat`, and
  `Ad (lieExp X) = exp (ad X)`.
* `Geometry.LieExpInterop.gl2_naturality_commutator_witness`: non-degenerate concrete witness
  in `(Matrix (Fin 2) (Fin 2) ℝ)ˣ` exhibiting non-commuting matrices, strict second-order
  commutator bracket, and `C^ω` exponential regularity.
-/

public section

noncomputable section

namespace Geometry.LieExpInterop

open CategoryTheory Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

/-! ### 1. Categorical Naturality of `lieExp`, `oneParameterSubgroup`, and Local `lieLog` -/

section CategoricalNaturality

universe u v w

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Categorical naturality of the Lie exponential**: every morphism `f : G ⟶ K` in
`TauCeti.LieGroupCat` satisfies `f (lieExp X) = lieExp (lieMap f.hom X)` for all `X` in the Lie
algebra of `G`, and commutes with `TauCeti.LieGroupCat.lieFunctor`. -/
theorem lieExp_naturality_lieGroupCatHom {G K : TauCeti.LieGroupCat.{u, v, w}} (f : G ⟶ K)
    (X : LeftInvariantDerivation G.modelWithCorners G) :
    f.hom (lieExp (I := G.modelWithCorners) (G := G) X) =
      lieExp (I := K.modelWithCorners) (G := K)
        ((TauCeti.LieGroupCat.lieFunctor.map f).hom.hom X) := by
  rw [TauCeti.LieGroupCat.lieFunctor_map_hom_hom]
  exact map_lieExp f.hom X

/-- **Categorical naturality of one-parameter subgroups**: every morphism `f : G ⟶ K` in
`TauCeti.LieGroupCat` intertwines the one-parameter subgroup generated by `X` with that generated
by `(lieFunctor.map f).hom.hom X`. -/
theorem oneParameterSubgroup_naturality_lieGroupCatHom {G K : TauCeti.LieGroupCat.{u, v, w}}
    (f : G ⟶ K) (X : LeftInvariantDerivation G.modelWithCorners G) (t : ℝ) :
    f.hom (oneParameterSubgroup (I := G.modelWithCorners) (G := G) X (Multiplicative.ofAdd t)) =
      oneParameterSubgroup (I := K.modelWithCorners) (G := K)
        ((TauCeti.LieGroupCat.lieFunctor.map f).hom.hom X) (Multiplicative.ofAdd t) := by
  have hL :
      f.hom (oneParameterSubgroup (I := G.modelWithCorners) (G := G) X (Multiplicative.ofAdd t)) =
        f.hom (lieExp (I := G.modelWithCorners) (G := G) (t • X)) := by
    rw [oneParameterSubgroup_apply]
  have hR :
      oneParameterSubgroup (I := K.modelWithCorners) (G := K)
          ((TauCeti.LieGroupCat.lieFunctor.map f).hom.hom X) (Multiplicative.ofAdd t) =
        lieExp (I := K.modelWithCorners) (G := K)
          (t • ((TauCeti.LieGroupCat.lieFunctor.map f).hom.hom X)) :=
    oneParameterSubgroup_apply (I := K.modelWithCorners) (G := K)
      ((TauCeti.LieGroupCat.lieFunctor.map f).hom.hom X) t
  rw [hL, hR, TauCeti.LieGroupCat.lieFunctor_map_hom_hom, map_lieExp]
  congr 1
  exact map_smul (_root_.lieMap f.hom) t X

/-- **Isomorphism naturality and inverse intertwining** in `TauCeti.LieGroupCat`: for `e : G ≅ K`,
both `e.hom` and `e.inv` intertwine `lieExp` with the Lie functor images. -/
theorem lieExp_naturality_lieGroupCatIso {G K : TauCeti.LieGroupCat.{u, v, w}} (e : G ≅ K) :
    (∀ X : LeftInvariantDerivation G.modelWithCorners G,
      e.hom.hom (lieExp (I := G.modelWithCorners) (G := G) X) =
        lieExp (I := K.modelWithCorners) (G := K)
          ((TauCeti.LieGroupCat.lieFunctor.map e.hom).hom.hom X)) ∧
      (∀ Y : LeftInvariantDerivation K.modelWithCorners K,
        e.inv.hom (lieExp (I := K.modelWithCorners) (G := K) Y) =
          lieExp (I := G.modelWithCorners) (G := G)
            ((TauCeti.LieGroupCat.lieFunctor.map e.inv).hom.hom Y)) :=
  ⟨fun X ↦ lieExp_naturality_lieGroupCatHom e.hom X,
   fun Y ↦ lieExp_naturality_lieGroupCatHom e.inv Y⟩

/-- **Local naturality of `lieLog`**: for any morphism `f : G ⟶ K` in `TauCeti.LieGroupCat`, in a
sufficiently small neighborhood of `1 : G`,
`lieLog (f g) = (lieFunctor.map f).hom.hom (lieLog g)`. -/
theorem lieLog_naturality_eventuallyEq {G K : TauCeti.LieGroupCat.{u, v, w}} (f : G ⟶ K) :
    ∀ᶠ g in 𝓝 (1 : G),
      lieLog (I := K.modelWithCorners) (G := K) (f.hom g) =
        (TauCeti.LieGroupCat.lieFunctor.map f).hom.hom
          (lieLog (I := G.modelWithCorners) (G := G) g) := by
  have hlogG : Tendsto (lieLog (I := G.modelWithCorners) (G := G)) (𝓝 (1 : G)) (𝓝 0) := by
    have hcont : ContinuousAt (lieLog (I := G.modelWithCorners) (G := G)) (1 : G) :=
      (contMDiffAt_lieLog_one (I := G.modelWithCorners) (G := G)).continuousAt
    simpa [lieLog_one] using hcont.tendsto
  have hmap_tendsto :
      Tendsto (fun g : G ↦
          lieMap f.hom (lieLog (I := G.modelWithCorners) (G := G) g))
        (𝓝 (1 : G)) (𝓝 0) := by
    have h0 := ((continuous_lieMap f.hom).tendsto 0).comp hlogG
    simpa [Function.comp_def] using h0
  filter_upwards [hmap_tendsto.eventually (eventually_lieLog_lieExp (I := K.modelWithCorners)
      (G := K)), eventually_lieExp_lieLog (I := G.modelWithCorners) (G := G)] with g hgK hgG
  rw [TauCeti.LieGroupCat.lieFunctor_map_hom_hom]
  rw [← map_lieExp f.hom (lieLog (I := G.modelWithCorners) (G := G) g), hgG] at hgK
  exact hgK

end CategoricalNaturality

/-! ### 2. Additive One-Parameter Subgroups, Commutativity, and Local Exp/Log Cancellation -/

section ExponentialLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Additive law for the exponential map along a generator**: `lieExp ((s + t) • X) =
lieExp (s • X) * lieExp (t • X)`, and similarly in `oneParameterSubgroup`. -/
theorem lieExp_add_smul_eq_mul (X : LeftInvariantDerivation I G) (s t : ℝ) :
    lieExp (I := I) ((s + t) • X) = lieExp (I := I) (s • X) * lieExp (I := I) (t • X) :=
  lieExp_add_smul X s t

/-- **Additive splitting and commutativity of exponentials**: if `⁅X, Y⁆ = 0`, then
`lieExp (t • (X + Y)) = lieExp (t • X) * lieExp (t • Y)` and the one-parameter subgroups of
`X` and `Y` commute pointwise (`oneParameterSubgroup (X + Y)` splits as their pointwise
product). -/
theorem oneParameterSubgroup_add_commute {X Y : LeftInvariantDerivation I G} (hXY : ⁅X, Y⁆ = 0) :
    (∀ s t : ℝ, Commute (oneParameterSubgroup (I := I) (G := G) X (Multiplicative.ofAdd s))
      (oneParameterSubgroup (I := I) (G := G) Y (Multiplicative.ofAdd t))) ∧
      (∀ t : ℝ, oneParameterSubgroup (I := I) (G := G) (X + Y) (Multiplicative.ofAdd t) =
        oneParameterSubgroup (I := I) (G := G) X (Multiplicative.ofAdd t) *
          oneParameterSubgroup (I := I) (G := G) Y (Multiplicative.ofAdd t)) ∧
      (∀ s t : ℝ, lieExp (I := I) ((s + t) • X) =
        lieExp (I := I) (s • X) * lieExp (I := I) (t • X)) := by
  refine ⟨fun s t ↦ ?_, fun t ↦ ?_, fun s t ↦ lieExp_add_smul X s t⟩
  · simp only [oneParameterSubgroup_apply]
    refine TauCeti.Lie.commute_lieExp_of_lie_eq_zero ?_
    rw [smul_lie, lie_smul, hXY, smul_zero, smul_zero]
  · simp only [oneParameterSubgroup_apply, smul_add]
    refine TauCeti.Lie.lieExp_add_of_lie_eq_zero ?_
    rw [smul_lie, lie_smul, hXY, smul_zero, smul_zero]

/-- **Derivations with zero Lie bracket have commuting exponentials and additive exponential**. -/
theorem commute_lieExp_of_lie_eq_zero {X Y : LeftInvariantDerivation I G} (hXY : ⁅X, Y⁆ = 0) :
    Commute (lieExp (I := I) X) (lieExp (I := I) Y) ∧
      lieExp (I := I) (X + Y) = lieExp (I := I) X * lieExp (I := I) Y :=
  ⟨TauCeti.Lie.commute_lieExp_of_lie_eq_zero hXY, TauCeti.Lie.lieExp_add_of_lie_eq_zero hXY⟩

/-- **Exact local two-sided inversion of `mulInvariantLog` and `mulInvariantExp`**: near `0 : E`
and `1 : G` respectively, `mulInvariantLog` and `mulInvariantExp` are mutual two-sided inverses,
with `mulInvariantLog 1 = 0` and `mulInvariantExp 0 = 1`. -/
theorem mulInvariantLog_exp_localCancel :
    (∀ᶠ v in 𝓝 (0 : E),
      (show E from mulInvariantLog (I := I) (G := G)
        (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G))) = v) ∧
      (∀ᶠ g in 𝓝 (1 : G),
        mulInvariantExp (I := I) (G := G) (mulInvariantLog (I := I) (G := G) g) = g) ∧
      mulInvariantLog (I := I) (G := G) (1 : G) = 0 ∧
      mulInvariantExp (I := I) (G := G) (0 : GroupLieAlgebra I G) = 1 :=
  ⟨eventually_mulInvariantLog_exp (I := I) (G := G),
   eventually_mulInvariantExp_log (I := I) (G := G),
   mulInvariantLog_one (I := I) (G := G),
   mulInvariantExp_zero (I := I) (G := G)⟩

/-- **Exact local two-sided inversion of `lieLog` and `lieExp`**: near `0` in the Lie algebra of
left-invariant derivations and near `1 : G`, `lieLog` and `lieExp` are mutual two-sided inverses,
with `lieLog 1 = 0` and `lieExp 0 = 1`. -/
theorem lieLog_lieExp_localCancel :
    (∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G),
      lieLog (I := I) (G := G) (lieExp (I := I) (G := G) X) = X) ∧
      (∀ᶠ g in 𝓝 (1 : G),
        lieExp (I := I) (G := G) (lieLog (I := I) (G := G) g) = g) ∧
      lieLog (I := I) (G := G) (1 : G) = 0 ∧
      lieExp (I := I) (G := G) 0 = 1 :=
  ⟨eventually_lieLog_lieExp (I := I) (G := G),
   eventually_lieExp_lieLog (I := I) (G := G),
   lieLog_one (I := I) (G := G),
   lieExp_zero (I := I) (G := G)⟩

end ExponentialLaws

/-! ### 2b. Self-Contained Real-Analytic (`C^ω`) Regularity of `lieExp` and `lieLog` -/

section AnalyticODEMajorant

private def scalarVecSeries (a : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

private def majorantSeries (M r : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k ↦ M / r ^ k)

private def majorantSol (M r t : ℝ) : ℝ :=
  r * (1 - (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))

private lemma majorantSeries_hasFPowerSeriesOnBall {M r : ℝ} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r) 0 ‖r‖ₑ := by
  have h1 := (Real.one_div_sub_hasFPowerSeriesOnBall_zero hr.ne').const_smul (c := M * r)
  have hser : (M * r) • FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (r ^ (n + 1))⁻¹) =
      majorantSeries M r := by
    rw [← FormalMultilinearSeries.ofScalars_smul]
    congr 1; ext n
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ, mul_inv]
    field_simp [hr.ne']
  rw [hser] at h1
  refine h1.congr fun y hy ↦ ?_
  have hrne : r ≠ 0 := hr.ne'
  have hsub : r - y ≠ 0 := by
    have hy' : |y| < r := by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Real.norm_of_nonneg hr.le,
        Real.norm_eq_abs] using hy
    linarith [(abs_lt.mp hy').2]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hrne, hsub]

private lemma majorantSol_hasDerivAt {M r t : ℝ} (hr : 0 < r)
    (ht : 0 < 1 - 2 * M * t / r) :
    HasDerivAt (majorantSol M r) (M / (1 - majorantSol M r t / r)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - 2 * M * s / r) (-(2 * M / r)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * M / r) * s) (2 * M / r) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * M / r)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - (2 * M / r) * s) (0 - 2 * M / r) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h1
    convert h2 using 1
    · ext s; ring
    · ring
  have hmul := ((hasDerivAt_const t (1 : ℝ)).sub
    (hinner.rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne'))).const_mul r
  have hexp : (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2 - 1) =
      ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show ((1 : ℝ) / 2 - 1 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le]
  have hdenom : 1 - majorantSol M r t / r = (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2) := by
    simp only [majorantSol]; field_simp [hr.ne']; ring
  have hval : r * (0 - -(2 * M / r) * ((1 : ℝ) / 2) * (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2 - 1)) =
      M / (1 - majorantSol M r t / r) := by
    rw [hdenom, hexp, zero_sub, neg_mul, neg_mul, neg_neg, div_eq_mul_inv]
    calc
      r * (2 * M / r * ((1 : ℝ) / 2) * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹)
          = (r * (2 * M / r) * ((1 : ℝ) / 2)) * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by ring
      _ = M * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by congr 1; field_simp [hr.ne']
  rw [← hval]
  exact hmul

private lemma majorantSol_analyticAt_zero {M r : ℝ} : AnalyticAt ℝ (majorantSol M r) 0 := by
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ (1 + (-(2 * M / r) * t)) ^ ((1 : ℝ) / 2)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt.comp_of_eq
      (analyticAt_const.mul analyticAt_id) (by simp)
  refine ((analyticAt_const (v := r)).mul ((analyticAt_const (v := (1 : ℝ))).sub hcomp)).congr
    (Eventually.of_forall fun t ↦ ?_)
  simp only [majorantSol, Pi.mul_apply, Pi.sub_apply]
  rw [show 1 + -(2 * M / r) * t = 1 - 2 * M * t / r by ring]

private def scalarCauchyCoeff (M r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    ((n + 1 : ℝ)⁻¹) *
      ∑ c : Composition n,
        (M / r ^ c.length) *
          ∏ i : Fin c.length,
            have : c.blocksFun i < n + 1 := Nat.lt_succ_of_le (c.blocksFun_le i)
            scalarCauchyCoeff M r (c.blocksFun i)
termination_by n => n

private lemma scalarCauchyCoeff_nonneg {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    ∀ n, 0 ≤ scalarCauchyCoeff M r n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp [scalarCauchyCoeff]
    · rw [scalarCauchyCoeff]
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun c _ ↦ ?_)
      refine mul_nonneg (div_nonneg hM (pow_nonneg hr.le _)) (Finset.prod_nonneg fun i _ ↦ ?_)
      exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma majorantSeries_apply (M r : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    majorantSeries M r k v = (M / r ^ k) * ∏ i, v i := by
  simp [majorantSeries, FormalMultilinearSeries.ofScalars, List.prod_ofFn]

private lemma radius_scalarVecSeries_pos {M r : ℝ} (hr : 0 < r) :
    0 < (scalarVecSeries (scalarCauchyCoeff M r)).radius := by
  obtain ⟨q, hq⟩ := majorantSol_analyticAt_zero (M := M) (r := r)
  have hZ0 : majorantSol M r 0 = 0 := by simp [majorantSol]
  have hq0 : q 0 (fun _ ↦ 0) = 0 := by rw [hq.coeff_zero, hZ0]
  have hmaj : HasFPowerSeriesAt (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r)
      (majorantSol M r 0) := by
    rw [hZ0]; exact (majorantSeries_hasFPowerSeriesOnBall (M := M) hr).hasFPowerSeriesAt
  have hcomp := hmaj.comp hq
  have hderiv : HasFPowerSeriesAt (deriv (majorantSol M r))
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries) 0 := by
    obtain ⟨ρ, hρ⟩ := hq
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall
      hρ.fderiv).hasFPowerSeriesAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (majorantSol M r) t = M / (1 - majorantSol M r t / r) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ 1 - 2 * M * t / r) 0 := by fun_prop
    filter_upwards [hcont.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 - 2 * M * 0 / r))]
      with t ht
    exact (majorantSol_hasDerivAt hr ht).deriv
  have hseries_eq := hderiv.eq_formalMultilinearSeries_of_eventually hcomp hev
  have hq_eq : ∀ n, q n (fun _ ↦ (1 : ℝ)) = scalarCauchyCoeff M r n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [scalarCauchyCoeff, show (fun _ : Fin 0 ↦ (1 : ℝ)) = (fun _ : Fin 0 ↦ (0 : ℝ)) from
          funext fun i ↦ Fin.elim0 i, hq0]
      · have hstep :=
          congrArg (fun S : FormalMultilinearSeries ℝ ℝ ℝ ↦ S m (fun _ ↦ (1 : ℝ))) hseries_eq
        simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.apply_apply, q.derivSeries_apply_diag m 1] at hstep
        have hrhs : ((majorantSeries M r).comp q) m (fun _ ↦ (1 : ℝ)) =
            ∑ c : Composition m,
              (M / r ^ c.length) *
                ∏ i : Fin c.length, scalarCauchyCoeff M r (c.blocksFun i) := by
          simp only [FormalMultilinearSeries.comp, sum_apply,
            FormalMultilinearSeries.compAlongComposition_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [majorantSeries_apply]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦
            ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))
        rw [hrhs, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hstep
        rw [scalarCauchyCoeff, ← hstep]
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
  have hq_vec : q = scalarVecSeries (scalarCauchyCoeff M r) := by
    ext n; rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (q n), hq_eq n]; rfl
  rw [hq_vec] at hq
  obtain ⟨ρ0, hρ0⟩ := hq
  exact lt_of_lt_of_le hρ0.r_pos hρ0.r_le

private def linearParamPrefix {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) : ℕ → FormalMultilinearSeries ℝ E F
  | 0 => 0
  | n + 1 =>
    let prev := linearParamPrefix p n
    fun k ↦ if h : k = n + 1 then
      h ▸ (((n + 1 : ℝ)⁻¹) • ((p.comp prev) n).uncurryRight)
    else prev k

private def linearParamSeries {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) : FormalMultilinearSeries ℝ E F :=
  fun n ↦ linearParamPrefix p n n

private lemma linearParamPrefix_eq_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) :
    ∀ {n k : ℕ}, k ≤ n → linearParamPrefix p n k = linearParamSeries p k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [linearParamPrefix, hkn, ↓reduceDIte]
      exact linearParamPrefix_eq_of_le p (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn))

private lemma linearParamSeries_succ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) (n : ℕ) :
    linearParamSeries p (n + 1) =
      ((n + 1 : ℝ)⁻¹) • ((p.comp (linearParamSeries p)) n).uncurryRight := by
  change linearParamPrefix p (n + 1) (n + 1) = _
  simp only [linearParamPrefix, ↓reduceDIte]
  congr 2
  simp only [FormalMultilinearSeries.comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ext m w
  simp only [FormalMultilinearSeries.compAlongComposition_apply]
  congr 2; ext i
  simp only [FormalMultilinearSeries.applyComposition,
    linearParamPrefix_eq_of_le p (c.blocksFun_le i)]

private lemma norm_linearParamSeries_le_majorant {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hp : ∀ k, ‖p k‖ * r ^ k ≤ M) :
    ∀ n, ‖linearParamSeries p n‖ ≤ scalarCauchyCoeff M r n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp [linearParamSeries, linearParamPrefix, scalarCauchyCoeff]
    · rw [linearParamSeries_succ, scalarCauchyCoeff, norm_smul,
        Real.norm_of_nonneg (by positivity), ContinuousMultilinearMap.uncurryRight_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [FormalMultilinearSeries.comp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      have hpk : ‖p c.length‖ ≤ M / r ^ c.length := (le_div_iff₀ (pow_pos hr _)).2 (hp c.length)
      calc
        ‖p.compAlongComposition (linearParamSeries p) c‖
            ≤ ‖p c.length‖ * ∏ i, ‖linearParamSeries p (c.blocksFun i)‖ :=
          p.compAlongComposition_norm (linearParamSeries p) c
        _ ≤ (M / r ^ c.length) * ∏ i, scalarCauchyCoeff M r (c.blocksFun i) := by
          refine mul_le_mul hpk ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (div_nonneg hM (pow_nonneg hr.le _))
          gcongr with i _
          exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma radius_linearParamSeries_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)} (hp : 0 < p.radius) :
    0 < (linearParamSeries p).radius := by
  obtain ⟨r0, hr0_pos, hr0_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr_pos : 0 < (r0 : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr0_pos)
  obtain ⟨C, hC_pos, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr0_lt
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp (radius_scalarVecSeries_pos (M := C) hr_pos)
  refine lt_of_lt_of_le hρ_pos (FormalMultilinearSeries.le_radius_of_norm_le_mul_pow (c := 1)
    (r := ρ) (p := scalarVecSeries (scalarCauchyCoeff C (r0 : ℝ)))
    (q := linearParamSeries p) (fun n ↦ ?_) (by simpa using hρ_lt))
  simp only [NNReal.coe_one, one_pow, one_mul, scalarVecSeries,
    ContinuousMultilinearMap.norm_mkPiRing,
    Real.norm_of_nonneg (scalarCauchyCoeff_nonneg hC_pos.le hr_pos n)]
  exact norm_linearParamSeries_le_majorant hC_pos.le hr_pos hC n

private lemma eqOn_Icc_of_hasDerivWithinAt_ode {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : F → F} {Z₁ Z₂ : ℝ → F}
    (hZ0 : Z₁ 0 = Z₂ 0) (hZ₁c : ContinuousOn Z₁ (Icc 0 1)) (hZ₂c : ContinuousOn Z₂ (Icc 0 1))
    (hZ₁d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z₁ (P (Z₁ t)) (Icc 0 1) t)
    (hZ₂d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z₂ (P (Z₂ t)) (Icc 0 1) t)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ P (Z₁ t)) :
    EqOn Z₁ Z₂ (Icc 0 1) := by
  let S : Set (Icc (0 : ℝ) 1) := {x | Z₁ x = Z₂ x}
  have hS_closed : IsClosed S := isClosed_eq hZ₁c.domRestrict hZ₂c.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨K, U, hU_mem, hlip⟩ := (hP x x.2).hasStrictFDerivAt.exists_lipschitzOnWith
    have hmem₁ : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (x : ℝ), Z₁ t ∈ U := (hZ₁c x x.2).eventually hU_mem
    have hmem₂ : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (x : ℝ), Z₂ t ∈ U :=
      (hZ₂c x x.2).eventually (hx ▸ hU_mem)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hmem₁.and hmem₂)
    refine Filter.mem_of_superset ((Metric.isOpen_ball (x := (x : ℝ)) (ε := ε)).preimage
      continuous_subtype_val |>.mem_nhds (Metric.mem_ball_self hε)) fun y hy ↦ ?_
    have hy_dist : dist (y : ℝ) (x : ℝ) < ε := hy
    rcases le_total (x : ℝ) (y : ℝ) with hle | hle
    · have hsub : Icc (x : ℝ) y ⊆ Icc 0 1 := Icc_subset_Icc x.2.1 y.2.2
      have hmemU : ∀ s ∈ Ico (x : ℝ) y, Z₁ s ∈ U ∧ Z₂ s ∈ U := fun s hs ↦
        hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hy_dist; linarith [hs.2],
          hsub (Ico_subset_Icc_self hs)⟩
      have hd := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ P) (s := fun _ ↦ U) (K := K)
        (a := x) (b := y) (δ := 0) (fun _ _ ↦ hlip) (hZ₁c.mono hsub)
        (fun s hs ↦ (hZ₁d s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨x.2.1.trans hs.1, hs.2.trans_le y.2.2⟩))
        (fun s hs ↦ (hmemU s hs).1) (hZ₂c.mono hsub)
        (fun s hs ↦ (hZ₂d s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨x.2.1.trans hs.1, hs.2.trans_le y.2.2⟩))
        (fun s hs ↦ (hmemU s hs).2) (by rw [hx, dist_self])
      have h0 := hd y ⟨hle, le_rfl⟩
      simp only [zero_mul] at h0
      exact dist_le_zero.mp h0
    · have hsub : Icc (y : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc y.2.1 x.2.2
      have hneg_lip : LipschitzOnWith K (fun z ↦ -P z) U := fun a ha b hb ↦ by
        simpa [edist_neg_neg] using hlip ha hb
      have hrc : ∀ {Z : ℝ → F}, ContinuousOn Z (Icc 0 1) →
          ContinuousOn (fun s ↦ Z (-s)) (Icc (-(x : ℝ)) (-y)) := fun hZ ↦
        hZ.comp continuousOn_neg fun s hs ↦ hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hrd : ∀ {Z : ℝ → F},
          (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (P (Z s)) (Icc 0 1) s) →
          ∀ s ∈ Ico (-(x : ℝ)) (-y),
            HasDerivWithinAt (fun u ↦ Z (-u)) (-P (Z (-s))) (Ici s) s := by
        intro Z hZ s hs
        have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc s (-y)) (Icc 0 1) := fun u hu ↦
          hsub ⟨by linarith [hu.2], by linarith [hu.1, hs.1]⟩
        have hc : HasDerivWithinAt (fun u ↦ Z (-u)) (-P (Z (-s))) (Icc s (-y)) s := by
          simpa [Function.comp_def] using (hZ (-s) (hsub ⟨by linarith [hs.2],
            by linarith [hs.1]⟩)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps
        exact hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
      have hmemU : ∀ s ∈ Ico (-(x : ℝ)) (-y), Z₁ (-s) ∈ U ∧ Z₂ (-s) ∈ U := fun s hs ↦
        hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at hy_dist; linarith [hs.2],
          hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
      have hd := dist_le_of_trajectories_ODE_of_mem (v := fun _ z ↦ -P z) (s := fun _ ↦ U) (K := K)
        (a := -(x : ℝ)) (b := -y) (δ := 0) (fun _ _ ↦ hneg_lip) (hrc hZ₁c) (hrd hZ₁d)
        (fun s hs ↦ (hmemU s hs).1) (hrc hZ₂c) (hrd hZ₂d) (fun s hs ↦ (hmemU s hs).2)
        (by simp only [neg_neg]; rw [hx, dist_self])
      have h0 := hd (-y) ⟨neg_le_neg hle, le_rfl⟩
      simp only [neg_neg, zero_mul] at h0
      exact dist_le_zero.mp h0
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have huniv : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, le_rfl, zero_le_one⟩, hZ0⟩
  intro t ht
  have : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈ S := by rw [huniv]; trivial
  exact this

private lemma analyticAt_zero_of_eventually_linear_param_ode {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : F → E →L[ℝ] F} {x₀ : F} {Ψ : E → F} (hA : AnalyticAt ℝ A x₀)
    (hΨ : ∀ᶠ v in 𝓝 (0 : E), ∃ γ : ℝ → F, γ 0 = x₀ ∧ γ 1 = Ψ v ∧
      ContinuousOn γ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (A (γ t) v) (Icc 0 1) t) :
    AnalyticAt ℝ Ψ 0 := by
  have hA0 : AnalyticAt ℝ (fun y : F ↦ A (x₀ + y)) 0 :=
    hA.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨p, rA, hp_ball⟩ := hA0
  set q : FormalMultilinearSeries ℝ E F := linearParamSeries p
  have hq_rad : 0 < q.radius :=
    radius_linearParamSeries_pos (lt_of_lt_of_le hp_ball.r_pos hp_ball.r_le)
  have hq_ball := q.hasFPowerSeriesOnBall hq_rad
  have hq_sum0 : q.sum 0 = 0 := by
    have hq0 : q 0 = 0 := rfl
    simp [← hq_ball.coeff_zero 0, hq0]
  let Φ : E → F := fun v ↦ x₀ + q.sum v
  have hΦ0 : Φ 0 = x₀ := by simp [Φ, hq_sum0]
  have hΦ_an_eball : AnalyticOnNhd ℝ Φ (Metric.eball 0 q.radius) := fun w hw ↦
    analyticAt_const.add (hq_ball.analyticAt_of_mem hw)
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq_rad
  have hΦ_cont0 : ContinuousAt Φ 0 :=
    (hΦ_an_eball 0 (Metric.mem_eball.mpr (by simpa using hq_rad))).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
    (hΦ_cont0.preimage_mem_nhds ((isOpen_analyticAt ℝ A).mem_nhds (by simpa [hΦ0] using hA)))
  set ρ : ℝ := min ((r₁ : ℝ) / 2) (r₂ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos (NNReal.coe_pos.mpr (by exact_mod_cast hr₁_pos)))
    (half_pos hr₂_pos)
  have hball_eball : ∀ w : E, ‖w‖ < 2 * ρ → w ∈ Metric.eball (0 : E) q.radius := fun w hw ↦ by
    rw [Metric.mem_eball, edist_zero_right]
    have hw1 : ‖w‖ < (r₁ : ℝ) := by linarith [min_le_left ((r₁ : ℝ) / 2) (r₂ / 2)]
    exact (eNorm_lt_coe.mpr (by exact_mod_cast hw1)).trans hr₁_lt
  have hball_A : ∀ w : E, ‖w‖ < 2 * ρ → AnalyticAt ℝ A (Φ w) := fun w hw ↦
    hr₂_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [min_le_right ((r₁ : ℝ) / 2) (r₂ / 2)])
  have hev : Φ =ᶠ[𝓝 (0 : E)] Ψ := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hρ_pos, hΨ] with v hv ⟨γ, hγ0, hγ1, hγc, hγd⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hnorm_tv : ∀ t ∈ Ioo (-2 : ℝ) 2, ‖t • v‖ < 2 * ρ := fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [abs_lt.mpr ht, norm_nonneg v, abs_nonneg t]
    let Lv : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
    have hLv : ∀ s : ℝ, Lv s = s • v := fun s ↦ by simp [Lv]
    have hqv_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ q.sum (s • v)) (Ioo (-2) 2) := by
      intro s hs
      have han_Lv : AnalyticAt ℝ (q.sum ∘ Lv) s :=
        (hq_ball.analyticAt_of_mem (by rw [hLv]; exact hball_eball (s • v) (hnorm_tv s hs)))
          |>.compContinuousLinearMap
      exact han_Lv.congr (Eventually.of_forall fun s' ↦ by simp [hLv])
    have hrhs_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ A (Φ (s • v)) v) (Ioo (-2) 2) := fun s hs ↦
      ((ContinuousLinearMap.apply ℝ F v).analyticAt _).comp_of_eq
        ((hball_A (s • v) (hnorm_tv s hs)).comp_of_eq (analyticAt_const.add (hqv_an s hs)) rfl) rfl
    let sv : FormalMultilinearSeries ℝ ℝ F := q.compContinuousLinearMap Lv
    have hsv_fps : HasFPowerSeriesAt (fun s : ℝ ↦ q.sum (s • v)) sv 0 := by
      have hq_Lv0 : HasFPowerSeriesAt q.sum q (Lv 0) := by
        rw [map_zero]; exact hq_ball.hasFPowerSeriesAt
      simpa [Function.comp_def, hLv] using hq_Lv0.compContinuousLinearMap
    have hderiv_fps : HasFPowerSeriesAt (deriv fun s : ℝ ↦ q.sum (s • v))
        ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).compFormalMultilinearSeries sv.derivSeries) 0 := by
      obtain ⟨r₀, hr₀⟩ := hsv_fps
      exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).comp_hasFPowerSeriesOnBall
        hr₀.fderiv).hasFPowerSeriesAt
    have hrhs_fps : HasFPowerSeriesAt (fun s : ℝ ↦ A (Φ (s • v)) v)
        ((ContinuousLinearMap.apply ℝ F v).compFormalMultilinearSeries (p.comp sv)) 0 := by
      have hA_at0 : HasFPowerSeriesAt (fun y : F ↦ A (x₀ + y)) p
          ((fun s : ℝ ↦ q.sum (s • v)) 0) := by
        dsimp only; rw [zero_smul, hq_sum0]; exact hp_ball.hasFPowerSeriesAt
      have hcomp_fps : HasFPowerSeriesAt (fun s : ℝ ↦ A (x₀ + q.sum (s • v))) (p.comp sv) 0 :=
        HasFPowerSeriesAt.comp (f := fun s : ℝ ↦ q.sum (s • v)) hA_at0 hsv_fps
      obtain ⟨rc, hrc⟩ := hcomp_fps
      exact ((ContinuousLinearMap.apply ℝ F v).comp_hasFPowerSeriesOnBall hrc).hasFPowerSeriesAt
    have hseries_eq :
        (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compFormalMultilinearSeries sv.derivSeries =
          (ContinuousLinearMap.apply ℝ F v).compFormalMultilinearSeries (p.comp sv) := by
      ext n
      rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
        (((ContinuousLinearMap.apply ℝ F (1 : ℝ)).compFormalMultilinearSeries sv.derivSeries) n),
        ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
        (((ContinuousLinearMap.apply ℝ F v).compFormalMultilinearSeries (p.comp sv)) n)]
      congr 1
      simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, sv.derivSeries_apply_diag n 1]
      have hsv_one : ∀ k, sv k (fun _ ↦ (1 : ℝ)) = q k (fun _ ↦ v) := fun k ↦ by
        simp [sv, FormalMultilinearSeries.compContinuousLinearMap, hLv]
      rw [hsv_one (n + 1)]
      have hnsmul : (n + 1) • (q (n + 1) (fun _ ↦ v)) = ((p.comp q) n (fun _ ↦ v)) v := by
        dsimp only [q]
        rw [linearParamSeries_succ, smul_apply,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
          mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_smul,
          ContinuousMultilinearMap.uncurryRight_apply]; rfl
      rw [hnsmul]
      congr 1
      simp only [FormalMultilinearSeries.comp, sum_apply,
        FormalMultilinearSeries.compAlongComposition_apply]
      exact Finset.sum_congr rfl fun c _ ↦
        congrArg (fun w ↦ (p c.length w) v) (funext fun i ↦ (hsv_one (c.blocksFun i)).symm)
    have hev0 : deriv (fun s : ℝ ↦ q.sum (s • v)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ A (Φ (s • v)) v := by
      rw [hseries_eq] at hderiv_fps
      obtain ⟨rd, hrd⟩ := hderiv_fps; obtain ⟨rc, hrc⟩ := hrhs_fps
      refine Filter.mem_of_superset (Metric.eball_mem_nhds 0 (lt_min hrd.r_pos hrc.r_pos))
        fun s hs ↦ ?_
      have hd := hrd.hasSum (Metric.eball_subset_eball (min_le_left _ _) hs)
      have hc := hrc.hasSum (Metric.eball_subset_eball (min_le_right _ _) hs)
      simp only [zero_add] at hd hc
      exact hd.unique hc
    have hlhs_an : AnalyticOnNhd ℝ (deriv fun s : ℝ ↦ q.sum (s • v)) (Ioo (-2) 2) :=
      fun s hs ↦ (hqv_an s hs).deriv
    have heq_Ioo := hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an
      isPreconnected_Ioo (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) hev0
    have hray : ∀ t ∈ Icc (0 : ℝ) 1,
        AnalyticAt ℝ A (Φ (t • v)) ∧ HasDerivAt (fun s : ℝ ↦ Φ (s • v)) (A (Φ (t • v)) v) t :=
      fun t ht ↦ by
        have ht' : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨hball_A (t • v) (hnorm_tv t ht'), ?_⟩
        have hdeq : deriv (fun s : ℝ ↦ q.sum (s • v)) t = A (Φ (t • v)) v := heq_Ioo ht'
        have hd : HasDerivAt (fun s : ℝ ↦ q.sum (s • v)) (A (Φ (t • v)) v) t := by
          rw [← hdeq]; exact (hqv_an t ht').differentiableAt.hasDerivAt
        simpa [Φ] using hd.const_add x₀
    have h1 := eqOn_Icc_of_hasDerivWithinAt_ode (P := fun y ↦ A y v) (by simp [hΦ0, hγ0])
      (fun s hs ↦ (hray s hs).2.continuousAt.continuousWithinAt) hγc
      (fun s hs ↦ (hray s hs).2.hasDerivWithinAt) hγd
      (fun s hs ↦ ((ContinuousLinearMap.apply ℝ F v).analyticAt _).comp_of_eq (hray s hs).1 rfl)
      ⟨zero_le_one, le_rfl⟩
    simpa [one_smul, hγ1] using h1
  exact (hΦ_an_eball 0 (Metric.mem_eball.mpr (by simpa using hq_rad))).congr hev

end AnalyticODEMajorant

section AnalyticExponentialLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ω G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma analyticAt_mulInvariantExpChart_zero_aux :
    AnalyticAt ℝ (mulInvariantExpChart (I := I) (G := G)) 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ContMDiffMul I (ω + 1) G := by simpa using (inferInstance : ContMDiffMul I ω G)
  let center : E := extChartAt I (1 : G) (1 : G)
  let A : E → E →L[ℝ] E := mulInvariantCoordinateLinearMap (I := I) (G := G)
  have hA : AnalyticAt ℝ A center :=
    (contDiffAt_mulInvariantCoordinateLinearMap_one (I := I) (G := G) (n := ω)
      BoundarylessManifold.isInteriorPoint).analyticAt
  obtain ⟨α, U, δ, hU, hδ, hαlocal, hαeq⟩ :=
    exists_local_coordinate_representation_mulInvariantIntegralCurve (I := I) (G := G)
  let c : ℝ := δ / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hcδ : c < δ := by dsimp [c]; linarith
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  refine analyticAt_zero_of_eventually_linear_param_ode (A := A) (x₀ := center)
    (Ψ := mulInvariantExpChart (I := I) (G := G)) hA ?_
  filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)] with v hv
  let p : E := e.symm v
  have hcp : c • p = v := e.apply_symm_apply v
  let γ : ℝ → E := fun t ↦ (α ((p, center), c * t)).2
  have htime : ∀ t ∈ Icc (0 : ℝ) 1, c * t ∈ Ioo (-δ) δ := fun t ht ↦
    ⟨by nlinarith [mul_nonneg hc.le ht.1], (mul_le_of_le_one_right hc.le ht.2).trans_lt hcδ⟩
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    dsimp only [γ]; rw [mul_zero]; exact congrArg Prod.snd (hαlocal p hv 0 h0).2.2.1
  · have ht1 : c * 1 ∈ Ioo (-δ) δ := htime 1 ⟨zero_le_one, le_rfl⟩
    have hint := (hαlocal p hv (c * 1) ht1).2.2.2.2
    have hcurve : (extChartAt I (1 : G)).symm (γ 1) =
        mulInvariantIntegralCurve (I := I) (G := G) (p : GroupLieAlgebra I G) 1 (c * 1) :=
      hαeq p hv ht1
    rw [mulInvariantExpChart_apply]
    calc
      γ 1 = extChartAt I (1 : G) ((extChartAt I (1 : G)).symm (γ 1)) :=
        ((extChartAt I (1 : G)).right_inv (interior_subset hint)).symm
      _ = extChartAt I (1 : G)
            (mulInvariantIntegralCurve (I := I) (G := G) (p : GroupLieAlgebra I G) 1 c) := by
        simpa only [mul_one] using congrArg (extChartAt I (1 : G)) hcurve
      _ = extChartAt I (1 : G)
            (mulInvariantExp (I := I) (G := G) ((c • p : E) : GroupLieAlgebra I G)) :=
        congrArg (extChartAt I (1 : G))
          (mulInvariantExp_smul (I := I) (G := G) (p : GroupLieAlgebra I G) c).symm
      _ = extChartAt I (1 : G) (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) := by
        rw [hcp]
  · intro t ht
    exact (continuousAt_snd.comp' ((hαlocal p hv (c * t) (htime t ht)).1.comp_of_eq
      (by fun_prop : ContinuousAt (fun s : ℝ ↦ ((p, center), c * s)) t) rfl)).continuousWithinAt
  · intro t ht
    have hloc := hαlocal p hv (c * t) (htime t ht)
    have hcomp := HasDerivAt.scomp t hloc.2.1 (hasDerivAt_const_mul c)
    refine ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
      hcomp).hasDerivWithinAt.congr_deriv ?_
    have hpair : α ((p, extChartAt I (1 : G) (1 : G)), c * t) = (p, γ t) :=
      Prod.ext hloc.2.2.2.1 rfl
    simp only [ContinuousLinearMap.map_smul, ContinuousLinearMap.coe_snd', hpair]
    rw [← mulInvariantCoordinateVectorField_smul, hcp, ← mulInvariantCoordinateLinearMap_apply]

/-- **Analytic local exp/log inversion on an open neighborhood of the identity**: when `G` carries
a real-analytic (`C^ω`) Lie group structure, `mulInvariantExpChart` is real-analytic at `0`,
`mulInvariantLogChart` is real-analytic at `extChartAt I 1 1`, `lieExp` is globally `C^ω`, and
there is an open neighborhood `U` of `1 : G` on which `lieLog` is `C^ω` and satisfies
`lieExp (lieLog g) = g`. -/
theorem exists_open_analytic_exp_log_cancel :
    AnalyticAt ℝ (mulInvariantExpChart (I := I) (G := G)) 0 ∧
      AnalyticAt ℝ (mulInvariantLogChart (I := I) (G := G)) (extChartAt I (1 : G) (1 : G)) ∧
      ContMDiff 𝓘(ℝ, LeftInvariantDerivation I G) I ω (lieExp (I := I) (G := G)) ∧
      ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
        ContMDiffOn I 𝓘(ℝ, LeftInvariantDerivation I G) ω (lieLog (I := I) (G := G)) U ∧
        ∀ g ∈ U, lieExp (lieLog (I := I) (G := G) g) = g := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hexpChart : AnalyticAt ℝ (mulInvariantExpChart (I := I) (G := G)) 0 :=
    analyticAt_mulInvariantExpChart_zero_aux
  have hlogChart :
      AnalyticAt ℝ (mulInvariantLogChart (I := I) (G := G)) (extChartAt I (1 : G) (1 : G)) := by
    let f : E → E := mulInvariantExpChart (I := I) (G := G)
    let center : E := extChartAt I (1 : G) (1 : G)
    have hf_fderiv : fderiv ℝ f 0 = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) :=
      (hasFDerivAt_mulInvariantExpChart_zero (I := I) (G := G)).fderiv
    have hstrict : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 :=
      hf_fderiv ▸ hexpChart.hasStrictFDerivAt
    have hψ_an :
        AnalyticAt ℝ (hstrict.localInverse f (ContinuousLinearEquiv.refl ℝ E) 0) center := by
      have h0 : f 0 = center := mulInvariantExpChart_zero (I := I) (G := G)
      rw [← h0]
      exact hstrict.analyticAt_localInverse hexpChart
    have hlog_tend : Tendsto (mulInvariantLogChart (I := I) (G := G)) (𝓝 center) (𝓝 0) := by
      simpa [center] using
        (contDiffAt_mulInvariantLogChart_one (I := I) (G := G)).continuousAt.tendsto
    have hev_right : ∀ᶠ y in 𝓝 center, f (mulInvariantLogChart (I := I) (G := G) y) = y :=
      eventually_mulInvariantExpChart_log (I := I) (G := G)
    refine hψ_an.congr ?_
    filter_upwards [hlog_tend.eventually hstrict.eventually_left_inverse, hev_right] with y hyl hyr
    rwa [hyr] at hyl
  have hexp0 : ContMDiffAt 𝓘(ℝ, E) I ω
      (fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) 0 := by
    rw [contMDiffAt_iff_target_of_mem_source (y := (1 : G)) (by
      convert mem_chart_source H (1 : G) using 1; exact mulInvariantExp_zero)]
    refine ⟨continuousAt_mulInvariantExp_modelSpace_zero (I := I) (G := G), ?_⟩
    have heq : (extChartAt I (1 : G) ∘ fun v : E ↦
        mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) =
        mulInvariantExpChart (I := I) (G := G) :=
      funext fun v ↦ (mulInvariantExpChart_apply (I := I) (G := G) v).symm
    rw [heq]; exact hexpChart.contDiffAt.contMDiffAt
  have hmulExp : ContMDiff 𝓘(ℝ, E) I ω
      (fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) := by
    intro x
    obtain ⟨ε, hε, hεnear⟩ := Metric.mem_nhds_iff.mp
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hexp0)
    obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ / ε)
    have hmpos : 0 < (m : ℝ) := (div_nonneg (norm_nonneg x) hε.le).trans_lt hm
    have hm0 : m ≠ 0 := by exact_mod_cast hmpos.ne'
    have hxsmall : (m : ℝ)⁻¹ • x ∈ Metric.ball (0 : E) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hmpos]
      exact (inv_mul_lt_iff₀ hmpos).2 ((div_lt_iff₀ hε).mp hm)
    have hpow : ContMDiffAt 𝓘(ℝ, E) I ω
        (fun y : E ↦ mulInvariantExp (I := I) (G := G)
          (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G) ^ m) x := by
      have hsc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ω (fun y : E ↦ (m : ℝ)⁻¹ • y) x :=
        (contDiff_const_smul (𝕜 := ℝ) (F := E) (m : ℝ)⁻¹).contDiffAt.contMDiffAt
      simpa only [Function.comp_def] using
        (contMDiff_pow m).contMDiffAt.comp x ((hεnear hxsmall).comp x hsc)
    refine hpow.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    symm
    calc
      mulInvariantExp (I := I) (G := G) (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G) ^ m =
          mulInvariantExp (I := I) (G := G)
            (m • (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G)) :=
        (mulInvariantExp_nsmul (I := I) (G := G)
          (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G) m).symm
      _ = mulInvariantExp (I := I) (G := G) (y : GroupLieAlgebra I G) := by
        congr 1
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          mul_inv_cancel₀ (by exact_mod_cast hm0), one_smul]
  let L := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  have hlieExp : ContMDiff 𝓘(ℝ, LeftInvariantDerivation I G) I ω (lieExp (I := I) (G := G)) := by
    refine (hmulExp.comp L.toContinuousLinearEquiv.contDiff.contMDiff).congr fun X ↦ ?_
    rw [lieExp_eq_mulInvariantExp]
    change mulInvariantExp (I := I) (G := G)
        (leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint X) =
      mulInvariantExp (I := I) (G := G) (L X : GroupLieAlgebra I G)
    rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply]
  have hlog_one :
      ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ω (lieLog (I := I) (G := G)) (1 : G) := by
    have hmulLog : ContMDiffAt I 𝓘(ℝ, E) ω
        (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) (1 : G) := by
      rw [show (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) = fun g : G ↦
          mulInvariantLogChart (I := I) (G := G) (extChartAt I (1 : G) g) from
        funext fun g ↦ mulInvariantLog_eq_chart (I := I) (G := G) g]
      exact hlogChart.contDiffAt.contMDiffAt.comp (1 : G)
        (contMDiffAt_extChartAt (I := I) (x := (1 : G)))
    rw [show lieLog (I := I) (G := G) =
        fun g : G ↦ L.symm (mulInvariantLog (I := I) (G := G) g) from
      funext fun g ↦ lieLog_eq (I := I) (G := G) g]
    exact L.toContinuousLinearEquiv.symm.contDiff.contMDiff.contMDiffAt.comp (1 : G) hmulLog
  let O₁ : Set G :=
    {g : G | ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ω (lieLog (I := I) (G := G)) g}
  obtain ⟨O₂, hO₂_sub, hO₂_open, h1_O₂⟩ :=
    mem_nhds_iff.mp (eventually_lieExp_lieLog (I := I) (G := G))
  exact ⟨hexpChart, hlogChart, hlieExp, O₁ ∩ O₂,
    (TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).inter hO₂_open, ⟨hlog_one, h1_O₂⟩,
    fun _ hg ↦ hg.1.contMDiffWithinAt, fun _ hg ↦ hO₂_sub hg.2⟩

end AnalyticExponentialLaws

/-! ### 3. Second-Order Local BCH, Trotter Product, and Group Commutator Asymptotics -/

section SecondOrderBCH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma isLittleO_pow3_pow2 : (fun t : ℝ ↦ t ^ 3) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
  calc |t| ^ 2 * |t| ≤ |t| ^ 2 * c :=
        mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg t) 2)
    _ = c * |t| ^ 2 := mul_comm _ _

private lemma isBigO_pow3_pow2 : (fun t : ℝ ↦ t ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 :=
  isLittleO_pow3_pow2.isBigO

private lemma isBigO_pow3_id : (fun t : ℝ ↦ t ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul, pow_succ]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg t, ht] : |t| ^ 2 ≤ 1)
    (abs_nonneg t)).trans_eq (one_mul _)

private lemma isBigO_sq_div_two_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    (fun t : ℝ ↦ (t ^ 2 / 2) • v) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (‖v‖ / 2) ?_
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, abs_pow]
  exact le_of_eq (by ring)

private lemma isBigO_pow2_id : (fun t : ℝ ↦ t ^ 2) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul, sq]
  exact (mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)).trans_eq (one_mul _)

/-- **Second-order local BCH Taylor expansion along scaled rays**: for any left-invariant
derivations `X, Y`,
`lieLog (lieExp (t • X) * lieExp (t • Y)) - (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆) =O[𝓝 0] (t ^ 3)`
and is `o(t ^ 2)` as `t → 0`. -/
theorem lieLocalBCH_secondOrder_taylor (X Y : LeftInvariantDerivation I G) :
    ((fun t : ℝ ↦
        lieLog (I := I) (G := G) (lieExp (t • X) * lieExp (t • Y)) -
          (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) ∧
      ((fun t : ℝ ↦
        lieLog (I := I) (G := G) (lieExp (t • X) * lieExp (t • Y)) -
          (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2) := by
  let γ : ℝ → LeftInvariantDerivation I G × LeftInvariantDerivation I G := fun t ↦ (t • X, t • Y)
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (0, 0)) := by
    have hcont : Continuous γ :=
      (continuous_id.smul continuous_const).prodMk (continuous_id.smul continuous_const)
    simpa [γ] using hcont.tendsto 0
  have hbch :=
    (TauCeti.isBigO_lieLocalBCH_representative_sub_bracket (I := I) (G := G)).comp_tendsto hγ_tend
  have hγ_bigO : (fun t : ℝ ↦ ‖γ t‖ ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
    refine Asymptotics.IsBigO.of_bound (‖(X, Y)‖ ^ 3) ?_
    filter_upwards with t
    have hnorm : ‖γ t‖ ≤ |t| * ‖(X, Y)‖ := by
      rw [Prod.norm_def, Prod.norm_def]; simp only [γ, norm_smul, Real.norm_eq_abs]
      rw [mul_max_of_nonneg _ _ (abs_nonneg t)]
    calc ‖‖γ t‖ ^ 3‖ = ‖γ t‖ ^ 3 := Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)
      _ ≤ (|t| * ‖(X, Y)‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnorm 3
      _ = ‖(X, Y)‖ ^ 3 * ‖t ^ 3‖ := by rw [Real.norm_eq_abs, abs_pow]; ring
  have hO3 : (fun t : ℝ ↦
      lieLog (I := I) (G := G) (lieExp (t • X) * lieExp (t • Y)) -
        (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
    refine (hbch.trans hγ_bigO).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp [γ, Function.comp_def]; congr 1
    rw [smul_add, smul_lie, lie_smul, smul_smul, smul_smul, mul_assoc,
      show (2⁻¹ : ℝ) * (t * t) = t ^ 2 / 2 by ring]
  exact ⟨hO3, hO3.trans_isLittleO isLittleO_pow3_pow2⟩

/-- **Trotter product formula and second-order group commutator asymptotic**:
(1) `(lieExp ((t / n) • X) * lieExp ((t / n) • Y)) ^ n → lieExp (t • (X + Y))` as `n → ∞`;
(2) `lieLog (lieExp (t • X) * lieExp (t • Y)) -`
`(t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆) =o[𝓝 0] (t ^ 2)`;
(3) the logarithmic group commutator satisfies
`lieLog (lieExp (t • X) * lieExp (t • Y) * (lieExp (t • X))⁻¹ * (lieExp (t • Y))⁻¹) -`
`t ^ 2 • ⁅X, Y⁆ =O[𝓝 0] (t ^ 3)` and is `o(t ^ 2)`. -/
theorem lieTrotter_secondOrder_localCommutator (X Y : LeftInvariantDerivation I G) :
    (∀ t : ℝ, Tendsto (fun n : ℕ ↦ (lieExp ((t / n) • X) * lieExp ((t / n) • Y)) ^ n) atTop
      (𝓝 (lieExp (t • (X + Y))))) ∧
      ((fun t : ℝ ↦
        lieLog (I := I) (G := G) (lieExp (t • X) * lieExp (t • Y)) -
          (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2) ∧
      ((fun t : ℝ ↦
        lieLog (I := I) (G := G)
          (lieExp (t • X) * lieExp (t • Y) * (lieExp (t • X))⁻¹ * (lieExp (t • Y))⁻¹) -
          t ^ 2 • ⁅X, Y⁆) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3) ∧
      ((fun t : ℝ ↦
        lieLog (I := I) (G := G)
          (lieExp (t • X) * lieExp (t • Y) * (lieExp (t • X))⁻¹ * (lieExp (t • Y))⁻¹) -
          t ^ 2 • ⁅X, Y⁆) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2) := by
  let 𝔤 := LeftInvariantDerivation I G
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let A : ℝ → 𝔤 := fun t ↦ lieLog (I := I) (G := G) (lieExp (t • X) * lieExp (t • Y))
  let B : ℝ → 𝔤 := fun t ↦ lieLog (I := I) (G := G) (lieExp ((-t) • X) * lieExp ((-t) • Y))
  have hA_bigO3 : (fun t : ℝ ↦ A t - (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := (lieLocalBCH_secondOrder_taylor (I := I) (G := G) X Y).1
  have hB_bigO3 : (fun t : ℝ ↦ B t - ((-t) • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := by
    have hcomp := hA_bigO3.comp_tendsto (continuous_neg.tendsto' (0 : ℝ) 0 (by simp))
    have hpow : (fun t : ℝ ↦ (-t) ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs])
    refine (hcomp.trans hpow).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    simp [A, B]
  have hprodA : Tendsto (fun t : ℝ ↦ lieExp (I := I) (t • X) * lieExp (I := I) (t • Y))
      (𝓝 (0 : ℝ)) (𝓝 (1 : G)) := by
    have hc : Continuous (fun t : ℝ ↦ lieExp (I := I) (t • X) * lieExp (I := I) (t • Y)) :=
      ((contMDiff_lieExp (I := I) (G := G)).continuous.comp
        (continuous_id.smul continuous_const)).mul
        ((contMDiff_lieExp (I := I) (G := G)).continuous.comp
          (continuous_id.smul continuous_const))
    simpa using hc.tendsto (0 : ℝ)
  have hprodB : Tendsto (fun t : ℝ ↦ lieExp (I := I) ((-t) • X) * lieExp (I := I) ((-t) • Y))
      (𝓝 (0 : ℝ)) (𝓝 (1 : G)) :=
    hprodA.comp (continuous_neg.tendsto' (0 : ℝ) 0 (by simp))
  have hlog_tend : Tendsto (lieLog (I := I) (G := G)) (𝓝 (1 : G)) (𝓝 0) := by
    simpa [lieLog_one] using (contMDiffAt_lieLog_one (I := I) (G := G)).continuousAt.tendsto
  have hA_tend : Tendsto A (𝓝 0) (𝓝 0) := hlog_tend.comp hprodA
  have hB_tend : Tendsto B (𝓝 0) (𝓝 0) := hlog_tend.comp hprodB
  have hA2 : (fun t : ℝ ↦ A t - t • (X + Y)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 :=
    ((hA_bigO3.trans isBigO_pow3_pow2).add (isBigO_sq_div_two_smul ⁅X, Y⁆)).congr'
      (Eventually.of_forall fun t ↦ by dsimp only; abel) EventuallyEq.rfl
  have hB2 : (fun t : ℝ ↦ B t + t • (X + Y)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 :=
    ((hB_bigO3.trans isBigO_pow3_pow2).add (isBigO_sq_div_two_smul ⁅X, Y⁆)).congr'
      (Eventually.of_forall fun t ↦ by dsimp only; rw [neg_smul]; abel) EventuallyEq.rfl
  have hlinXY : (fun t : ℝ ↦ t • (X + Y)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t :=
    Asymptotics.IsBigO.of_bound ‖X + Y‖ (Eventually.of_forall fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm])
  have hA_lin : A =O[𝓝 0] fun t : ℝ ↦ t :=
    ((hA2.trans isBigO_pow2_id).add hlinXY).congr'
      (Eventually.of_forall fun t ↦ by simp) EventuallyEq.rfl
  have hB_lin : B =O[𝓝 0] fun t : ℝ ↦ t :=
    ((hB2.trans isBigO_pow2_id).sub hlinXY).congr'
      (Eventually.of_forall fun t ↦ by simp) EventuallyEq.rfl
  have hAB_norm3 : (fun t : ℝ ↦ ‖(A t, B t)‖ ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
    obtain ⟨C, _, hC⟩ := Asymptotics.isBigO_iff'.mp (hA_lin.prod_left hB_lin)
    refine Asymptotics.IsBigO.of_bound (C ^ 3) ?_
    filter_upwards [hC] with t ht
    calc ‖‖(A t, B t)‖ ^ 3‖ = ‖(A t, B t)‖ ^ 3 :=
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)
      _ ≤ (C * ‖t‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) ht 3
      _ = C ^ 3 * ‖t ^ 3‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]; ring
  have hcomm_bch_err :
      (fun t : ℝ ↦ lieLog (I := I) (G := G) (lieExp (A t) * lieExp (B t)) -
          (A t + B t + (2⁻¹ : ℝ) • ⁅A t, B t⁆)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 :=
    ((TauCeti.isBigO_lieLocalBCH_representative_sub_bracket (I := I) (G := G)).comp_tendsto
      (hA_tend.prodMk_nhds hB_tend)).trans hAB_norm3
  have hcomm_eq : ∀ᶠ t : ℝ in 𝓝 0,
      lieExp (I := I) (A t) * lieExp (I := I) (B t) =
        lieExp (I := I) (t • X) * lieExp (I := I) (t • Y) *
          (lieExp (I := I) (t • X))⁻¹ * (lieExp (I := I) (t • Y))⁻¹ := by
    filter_upwards [hprodA.eventually (eventually_lieExp_lieLog (I := I) (G := G)),
      hprodB.eventually (eventually_lieExp_lieLog (I := I) (G := G))] with t hAt hBt
    dsimp [A, B]; rw [hAt, hBt, neg_smul, lieExp_neg, neg_smul, lieExp_neg, ← mul_assoc]
  have hlog_AB : (fun t : ℝ ↦ A t + B t - t ^ 2 • ⁅X, Y⁆) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
    refine (hA_bigO3.add hB_bigO3).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    have hc : (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆) +
        ((-t) • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆) = t ^ 2 • ⁅X, Y⁆ := by rw [neg_smul]; module
    dsimp only; rw [← hc]; abel
  have hlie_AB_O3 : (fun t : ℝ ↦ (2⁻¹ : ℝ) • ⁅A t, B t⁆) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
    let _ : FiniteDimensional ℝ 𝔤 :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let L : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 := LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ 𝔤 u)
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [LieAlgebra.ad_apply]
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [LieAlgebra.ad_apply] }
    have hsplit : ∀ t : ℝ, ⁅A t, B t⁆ =
        ⁅A t - t • (X + Y), B t⁆ + ⁅t • (X + Y), B t + t • (X + Y)⁆ := fun t ↦ by
      calc ⁅A t, B t⁆ = ⁅A t - t • (X + Y) + t • (X + Y), B t⁆ := by congr 1; abel
        _ = ⁅A t - t • (X + Y), B t⁆ + ⁅t • (X + Y), B t⁆ := add_lie _ _ _
        _ = ⁅A t - t • (X + Y), B t⁆ +
              ⁅t • (X + Y), B t + t • (X + Y) - t • (X + Y)⁆ := by congr 2; abel
        _ = ⁅A t - t • (X + Y), B t⁆ + ⁅t • (X + Y), B t + t • (X + Y)⁆ := by
              rw [lie_sub, lie_self, sub_zero]
    obtain ⟨C1, _, hC1⟩ := Asymptotics.isBigO_iff'.mp hA2
    obtain ⟨C2, _, hC2⟩ := Asymptotics.isBigO_iff'.mp hB_lin
    obtain ⟨C3, _, hC3⟩ := Asymptotics.isBigO_iff'.mp hB2
    refine Asymptotics.IsBigO.of_bound ((2⁻¹ : ℝ) * ‖L‖ * (C1 * C2 + ‖X + Y‖ * C3)) ?_
    filter_upwards [hC1, hC2, hC3] with t ht1 ht2 ht3
    rw [Real.norm_eq_abs, abs_pow] at ht1 ht3 ⊢
    rw [Real.norm_eq_abs] at ht2
    rw [hsplit t, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
    have h1 : ‖⁅A t - t • (X + Y), B t⁆‖ ≤ ‖L‖ * (C1 * |t| ^ 2) * (C2 * |t|) :=
      (L.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ht1 (norm_nonneg L)) ht2
        (norm_nonneg _) (by positivity))
    have h2 : ‖⁅t • (X + Y), B t + t • (X + Y)⁆‖ ≤ ‖L‖ * (|t| * ‖X + Y‖) * (C3 * |t| ^ 2) :=
      (L.le_opNorm₂ _ _).trans (mul_le_mul (by rw [norm_smul, Real.norm_eq_abs]) ht3
        (norm_nonneg _) (by positivity))
    have hsum : ‖⁅A t - t • (X + Y), B t⁆ + ⁅t • (X + Y), B t + t • (X + Y)⁆‖ ≤
        ‖L‖ * (C1 * C2 + ‖X + Y‖ * C3) * |t| ^ 3 :=
      (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    calc 2⁻¹ * ‖⁅A t - t • (X + Y), B t⁆ + ⁅t • (X + Y), B t + t • (X + Y)⁆‖
        ≤ 2⁻¹ * (‖L‖ * (C1 * C2 + ‖X + Y‖ * C3) * |t| ^ 3) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2⁻¹ * ‖L‖ * (C1 * C2 + ‖X + Y‖ * C3)) * |t| ^ 3 := by ring
  have hO3 : (fun t : ℝ ↦
      lieLog (I := I) (G := G)
        (lieExp (t • X) * lieExp (t • Y) * (lieExp (t • X))⁻¹ * (lieExp (t • Y))⁻¹) -
        t ^ 2 • ⁅X, Y⁆) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
    refine ((hcomm_bch_err.add hlog_AB).add hlie_AB_O3).congr' ?_ EventuallyEq.rfl
    filter_upwards [hcomm_eq] with t ht
    rw [← ht]; abel
  exact ⟨tendsto_lieExp_smul_mul_lieExp_smul_pow (I := I) (G := G) X Y,
    (lieLocalBCH_secondOrder_taylor (I := I) (G := G) X Y).2, hO3,
    hO3.trans_isLittleO isLittleO_pow3_pow2⟩

end SecondOrderBCH

/-! ### 4. Adjoint Action Differentiation, Exponential Formula, and Categorical Naturality -/

section AdjointDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Infinitesimal adjoint identity**: differentiating conjugation along a one-parameter
subgroup `s ↦ Ad (lieExp (s • X)) Y` at `s = 0` yields `⁅X, Y⁆`, and the manifold differential
of `g ↦ Ad g Y` at `1 : G` applied to `X` equals `ad X Y = ⁅X, Y⁆`. -/
theorem adjointAction_diff_eq_lieBracket (X Y : LeftInvariantDerivation I G) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.Lie.Ad (I := I) (lieExp (I := I) (s • X)) Y) ⁅X, Y⁆ 0 ∧
      (show LeftInvariantDerivation I G from
        mfderiv I 𝓘(ℝ, LeftInvariantDerivation I G)
          (fun g : G ↦ TauCeti.Lie.Ad (I := I) g Y) 1
          (pointDerivationEquivTangentSpace (I := I) 1
            BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) =
        LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X Y :=
  ⟨by simpa using TauCeti.Lie.hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) X Y, by simp⟩

/-- **Adjoint-exponential formula**: `Ad (lieExp X) Y = NormedSpace.exp (ad X) Y` as bounded
operators on `LeftInvariantDerivation I G`. -/
theorem adjointAction_lieExp_eq_exp_ad (X Y : LeftInvariantDerivation I G) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    TauCeti.Lie.Ad (I := I) (lieExp X) Y =
      NormedSpace.exp (LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X)) Y := by
  simpa using LeftInvariantDerivation.Ad_lieExp_apply X Y

universe u v w in
/-- **Categorical naturality of the adjoint action in `LieGroupCat`**: for any morphism
`f : G ⟶ K` in `TauCeti.LieGroupCat`, any `g : G`, and any `X` in the Lie algebra of `G`,
`(lieFunctor.map f).hom.hom (Ad g X) = Ad (f g) ((lieFunctor.map f).hom.hom X)`. -/
theorem adjointAction_naturality_lieGroupCatHom {G K : TauCeti.LieGroupCat.{u, v, w}}
    (f : G ⟶ K) (g : G) (X : LeftInvariantDerivation G.modelWithCorners G) :
    (TauCeti.LieGroupCat.lieFunctor.map f).hom.hom (TauCeti.Lie.Ad g X) =
      TauCeti.Lie.Ad (f.hom g) ((TauCeti.LieGroupCat.lieFunctor.map f).hom.hom X) := by
  let _ : LieGroup G.modelWithCorners 1 G := LieGroup.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : LieGroup K.modelWithCorners 1 K := LieGroup.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : CompleteSpace G.model := FiniteDimensional.completeSpace ℝ G.model
  let _ : CompleteSpace K.model := FiniteDimensional.completeSpace ℝ K.model
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := G.modelWithCorners) (G := G) BoundarylessManifold.isInteriorPoint
  let eK := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := K.modelWithCorners) (G := K) BoundarylessManifold.isInteriorPoint
  rw [TauCeti.LieGroupCat.lieFunctor_map_hom_hom]
  apply eK.injective
  have hL : eK (lieMap f.hom (TauCeti.Lie.Ad g X)) =
      (f.hom.toMonoidHom.groupLieAlgebraMap G.modelWithCorners K.modelWithCorners)
        (TauCeti.Lie.adjointContinuousLinearMap (I := G.modelWithCorners) g (eG X)) := by
    rw [leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap,
      TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, TauCeti.Lie.tangentAd_apply]
    exact (f.hom.toMonoidHom.groupLieAlgebraMap_apply G.modelWithCorners
      (TauCeti.Lie.adjointContinuousLinearMap (I := G.modelWithCorners) g (eG X))).symm
  have hR : eK (TauCeti.Lie.Ad (f.hom g) (lieMap f.hom X)) =
      TauCeti.Lie.adjointContinuousLinearMap (I := K.modelWithCorners) (f.hom g)
        ((f.hom.toMonoidHom.groupLieAlgebraMap G.modelWithCorners K.modelWithCorners) (eG X)) := by
    rw [TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
      leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap]
    have hmf : ((mfderiv G.modelWithCorners K.modelWithCorners f.hom 1) (eG X) :
        GroupLieAlgebra K.modelWithCorners K) =
        f.hom.toMonoidHom.groupLieAlgebraMap G.modelWithCorners K.modelWithCorners (eG X) :=
      (f.hom.toMonoidHom.groupLieAlgebraMap_apply G.modelWithCorners (eG X)).symm
    change TauCeti.Lie.tangentAd (I := K.modelWithCorners) (f.hom g)
        (((mfderiv G.modelWithCorners K.modelWithCorners f.hom 1) (eG X) :
          GroupLieAlgebra K.modelWithCorners K)) = _
    rw [hmf, TauCeti.Lie.tangentAd_apply]
  exact hL.trans ((MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap
    f.hom.toMonoidHom g (eG X)).trans hR.symm)

end AdjointDifferential

/-! ### 5. Concrete Non-Degenerate Witness on `GL_2(ℝ)` -/

section Witness

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Non-degenerate concrete witness on `GL_2(ℝ)`**: there exist derivations `X, Y` in the Lie
algebra of `(Matrix (Fin 2) (Fin 2) ℝ)ˣ` whose Lie bracket is nonzero, whose exponentials fail to
commute (`lieExp X * lieExp Y ≠ lieExp Y * lieExp X`), which satisfy the second-order local BCH
bracket expansion, and on which `lieExp` is globally real-analytic (`C^ω`). -/
theorem gl2_naturality_commutator_witness :
    ∃ X Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      ⁅X, Y⁆ ≠ 0 ∧
      lieExp X * lieExp Y ≠ lieExp Y * lieExp X ∧
      ContMDiff 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ω
        (lieExp (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)) ∧
      ((fun t : ℝ ↦
        lieLog (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
          (lieExp (t • X) * lieExp (t • Y)) -
          (t • (X + Y) + (t ^ 2 / 2) • ⁅X, Y⁆)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)
  let X := e.symm A
  let Y := e.symm B
  have hbr : ⁅X, Y⁆ ≠ 0 := by
    intro h0
    have h1 := congrArg e h0
    rw [e.map_lie, map_zero, e.apply_symm_apply, e.apply_symm_apply] at h1
    have h01 := congrFun (congrFun h1 0) 1
    simp [A, B, Ring.lie_def] at h01
  have hcomm : lieExp X * lieExp Y ≠ lieExp Y * lieExp X := by
    intro hmul
    have hcoe := congrArg (fun g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ))
      hmul
    simp only [Units.val_mul, lieExp_eq_expUnit, TauCeti.expUnit_coe] at hcoe
    have heX : unitsLieAlgebraEquiv X = A := by
      rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]; exact e.apply_symm_apply A
    have heY : unitsLieAlgebraEquiv Y = B := by
      rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]; exact e.apply_symm_apply B
    let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) :=
      NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 2) (Fin 2) ℝ)
    have hA2 : A * A = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hexpA : NormedSpace.exp A = 1 + A := by
      rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℝ)) A]
      rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hk))
        rw [pow_add, sq, hA2, mul_zero, smul_zero]]
      simp [Finset.sum_range_succ]
    have hexpB : NormedSpace.exp B = 1 + (Real.exp 1 - 1) • B := by
      have hB2 : B * B = B := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      have hBpow : ∀ k : ℕ, B ^ (k + 1) = B := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih => rw [pow_succ, ih, hB2]
      have hexp1 : Real.exp 1 = ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • (1 : ℝ) ^ n := by
        rw [Real.exp_eq_exp_ℝ]
        exact congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) 1
      rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℝ)) B, hexp1]
      have hs1 := NormedSpace.expSeries_summable' (𝕂 := ℝ) (1 : ℝ)
      rw [Summable.tsum_eq_zero_add (NormedSpace.expSeries_summable' B),
        Summable.tsum_eq_zero_add hs1]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_left,
        hBpow, one_pow, smul_eq_mul, mul_one]
      have hs1_shift : Summable fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℝ)⁻¹) := by
        simpa [one_pow] using (summable_nat_add_iff 1).mpr hs1
      rw [hs1_shift.tsum_smul_const B]
    rw [heX, heY, hexpA, hexpB] at hcoe
    have h01 := congrFun (congrFun hcoe 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, A, B] at h01
    norm_num at h01
    linarith [Real.one_lt_exp_iff.mpr one_pos]
  exact ⟨X, Y, hbr, hcomm,
    (exists_open_analytic_exp_log_cancel (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)).2.2.1,
    (lieLocalBCH_secondOrder_taylor X Y).2⟩

end Witness

end Geometry.LieExpInterop
