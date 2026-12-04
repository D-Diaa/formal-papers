/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Holder

/-!
# Propagator-Driven Terminal Controllability Maps and Finite-Horizon Gramians

Given real Hilbert spaces $Z$ (state space) and $U$ (control space), a time horizon $[t_0, a]$
with $t_0 \le a$, a continuous operator propagator $P \colon [0, a - t_0] \to \mathcal{L}(Z)$, and
a bounded input operator $B \in \mathcal{L}(U, Z)$, the **terminal linear controllability map**
$\mathcal{L}_{t_0}^a \colon L^2([t_0, a]; U) \to Z$ and **controllability Gramian**
$K_{t_0}^a \in \mathcal{L}(Z)$ are defined by
$$\mathcal{L}_{t_0}^a u = \int_{t_0}^a P(a - \nu) B u(\nu)\,d\nu, \qquad
  K_{t_0}^a = \int_{t_0}^a P(a - \nu) B B^* P(a - \nu)^*\,d\nu.$$
The Gramian $K_{t_0}^a$ is bounded, self-adjoint, and positive semidefinite, satisfying the duality
identity $\langle \mathcal{L}_{t_0}^a u, z \rangle = \int_{t_0}^a \langle u(\nu),
B^* P(a - \nu)^* z \rangle\,d\nu$ and the quadratic-form representation
$\langle K_{t_0}^a x, y \rangle = \int_{t_0}^a \langle B^* P(a - \nu)^* x,
B^* P(a - \nu)^* y \rangle\,d\nu$.

## Main declarations

* `PaperLib.SemilinearControl.propagatorControllabilityMap`,
  `PaperLib.SemilinearControl.propagatorControllabilityMap_def`,
  `PaperLib.SemilinearControl.propagatorControllabilityMap_zero`,
  `PaperLib.SemilinearControl.propagatorControllabilityMap_smul`,
  `PaperLib.SemilinearControl.propagatorControllabilityMap_zero_right`,
  `PaperLib.SemilinearControl.propagatorControllabilityMap_add`,
  `PaperLib.SemilinearControl.integrableOn_propagatorControllabilityIntegrand`: terminal linear
  controllability map $\mathcal{L}_{t_0}^a \colon L^2([t_0, a]; U) \to Z$ and its linearity and
  Bochner integrability properties.
* `PaperLib.SemilinearControl.propagatorControllabilityGramian`,
  `PaperLib.SemilinearControl.propagatorControllabilityGramian_def`,
  `PaperLib.SemilinearControl.propagatorControllabilityGramian_apply`,
  `PaperLib.SemilinearControl.inner_propagatorControllabilityGramian`,
  `PaperLib.SemilinearControl.inner_propagatorControllabilityGramian_self`,
  `PaperLib.SemilinearControl.inner_propagatorControllabilityGramian_self_nonneg`,
  `PaperLib.SemilinearControl.adjoint_propagatorControllabilityGramian`,
  `PaperLib.SemilinearControl.inner_propagatorControllabilityMap_eq`: finite-horizon controllability
  Gramian $K_{t_0}^a$, its pointwise evaluation, inner-product integral formulas, positivity,
  self-adjointness, and controllability-map duality.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.SemilinearControl

/-! ### Terminal linear controllability map -/

section ControllabilityMap

variable {Z U : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The **terminal linear controllability map** $\mathcal{L}_{t_0}^a \colon L^2([t_0, a]; U) \to Z$
sending a square-integrable control $u$ on $[t_0, a]$ to the Bochner integral
$\int_{t_0}^a P(a - \nu) B u(\nu)\,d\nu$. -/
noncomputable def propagatorControllabilityMap (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z)
    (t₀ a : ℝ) (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a))) : Z :=
  ∫ ν in Set.Icc t₀ a, P (a - ν) (B (u ν))

/-- Definitional unfolding of `PaperLib.SemilinearControl.propagatorControllabilityMap`. -/
theorem propagatorControllabilityMap_def (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z) (t₀ a : ℝ)
    (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a))) :
    propagatorControllabilityMap P B t₀ a u = ∫ ν in Set.Icc t₀ a, P (a - ν) (B (u ν)) := by
  rfl

@[simp, grind =]
theorem propagatorControllabilityMap_zero (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z) (t₀ a : ℝ) :
    propagatorControllabilityMap P B t₀ a 0 = 0 := by
  rw [propagatorControllabilityMap_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero U 2 (volume.restrict (Icc t₀ a))] with ν hν
  change (P (a - ν)) (B ((0 : Lp U 2 (volume.restrict (Icc t₀ a))) ν)) = 0
  rw [hν]
  simp

@[simp, grind =]
theorem propagatorControllabilityMap_smul (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z) (t₀ a : ℝ)
    (c : ℝ) (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a))) :
    propagatorControllabilityMap P B t₀ a (c • u) =
      c • propagatorControllabilityMap P B t₀ a u := by
  rw [propagatorControllabilityMap_def, propagatorControllabilityMap_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c u] with ν hν
  change (P (a - ν)) (B ((c • u : Lp U 2 (volume.restrict (Icc t₀ a))) ν)) =
    c • (P (a - ν)) (B (u ν))
  rw [hν]
  simp

@[simp, grind =]
theorem propagatorControllabilityMap_zero_right (P : ℝ → (Z →L[ℝ] Z)) (t₀ a : ℝ)
    (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a))) :
    propagatorControllabilityMap P (0 : U →L[ℝ] Z) t₀ a u = 0 := by
  simp [propagatorControllabilityMap_def]

private lemma continuousOn_propagator_sub {P : ℝ → (Z →L[ℝ] Z)} {t₀ a : ℝ}
    (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    ContinuousOn (fun ν ↦ P (a - ν)) (Set.Icc t₀ a) :=
  hP.comp (continuous_const.sub continuous_id).continuousOn fun _ hν ↦
    ⟨sub_nonneg.mpr hν.2, sub_le_sub_left hν.1 a⟩

/-- Bochner integrability of the controllability integrand $\nu \mapsto P(a - \nu) B u(\nu)$ on
$[t_0, a]$ for any $u \in L^2([t_0, a]; U)$ when $t_0 \le a$ and $P$ is continuous on
$[0, a - t_0]$. -/
theorem integrableOn_propagatorControllabilityIntegrand {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀)))
    (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a))) :
    MeasureTheory.Integrable (fun ν ↦ P (a - ν) (B (u ν)))
      (MeasureTheory.volume.restrict (Set.Icc t₀ a)) := by
  have hPa := continuousOn_propagator_sub hP
  obtain ⟨ν₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hta) hPa.norm
  have : IsFiniteMeasure (volume.restrict (Icc t₀ a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hu : Integrable u (volume.restrict (Icc t₀ a)) := (Lp.memLp u).integrable one_le_two
  exact (ContinuousLinearMap.id ℝ (Z →L[ℝ] Z)).integrable_of_bilin_of_bdd_left ‖P (a - ν₀)‖
    (hPa.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun ν hν ↦ hmax hν)
    (B.integrable_comp hu)

/-- Additivity of `PaperLib.SemilinearControl.propagatorControllabilityMap` for $t_0 \le a$ and $P$
continuous on $[0, a - t_0]$. -/
theorem propagatorControllabilityMap_add {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z} {t₀ a : ℝ}
    (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀)))
    (u v : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a))) :
    propagatorControllabilityMap P B t₀ a (u + v) =
      propagatorControllabilityMap P B t₀ a u + propagatorControllabilityMap P B t₀ a v := by
  rw [propagatorControllabilityMap_def, propagatorControllabilityMap_def,
    propagatorControllabilityMap_def,
    ← integral_add (integrableOn_propagatorControllabilityIntegrand hta hP u)
      (integrableOn_propagatorControllabilityIntegrand hta hP v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v] with ν hν
  rw [hν, Pi.add_apply, map_add, map_add]

end ControllabilityMap

/-! ### Finite-horizon controllability Gramian -/

section ControllabilityGramian

variable {Z U : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The **finite-horizon controllability Gramian**
$K_{t_0}^a = \int_{t_0}^a P(a - \nu) B B^* P(a - \nu)^*\,d\nu \in \mathcal{L}(Z)$. -/
noncomputable def propagatorControllabilityGramian (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z)
    (t₀ a : ℝ) : Z →L[ℝ] Z :=
  ∫ ν in Set.Icc t₀ a,
    P (a - ν) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L ContinuousLinearMap.adjoint (P (a - ν))

/-- Definitional unfolding of `PaperLib.SemilinearControl.propagatorControllabilityGramian`. -/
theorem propagatorControllabilityGramian_def (P : ℝ → (Z →L[ℝ] Z)) (B : U →L[ℝ] Z) (t₀ a : ℝ) :
    propagatorControllabilityGramian P B t₀ a =
      ∫ ν in Set.Icc t₀ a,
        P (a - ν) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
          ContinuousLinearMap.adjoint (P (a - ν)) := by
  rfl

private lemma continuousOn_gramianIntegrand {P : ℝ → (Z →L[ℝ] Z)} (B : U →L[ℝ] Z) {t₀ a : ℝ}
    (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    ContinuousOn
      (fun ν ↦ P (a - ν) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
        ContinuousLinearMap.adjoint (P (a - ν)))
      (Set.Icc t₀ a) := by
  have hPa := continuousOn_propagator_sub hP
  have hPa_adj : ContinuousOn (fun ν ↦ ContinuousLinearMap.adjoint (P (a - ν))) (Set.Icc t₀ a) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hPa
  exact ((hPa.clm_comp continuousOn_const).clm_comp continuousOn_const).clm_comp hPa_adj

private lemma integrableOn_gramianIntegrand {P : ℝ → (Z →L[ℝ] Z)} (B : U →L[ℝ] Z) {t₀ a : ℝ}
    (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    IntegrableOn
      (fun ν ↦ P (a - ν) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
        ContinuousLinearMap.adjoint (P (a - ν)))
      (Set.Icc t₀ a) volume := by
  have hcont := continuousOn_gramianIntegrand B hP
  obtain ⟨ν₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hta) hcont.norm
  have : Fact (volume (Set.Icc t₀ a) < ∞) := ⟨isCompact_Icc.measure_lt_top⟩
  refine ⟨hcont.aestronglyMeasurable measurableSet_Icc,
    HasFiniteIntegral.of_bounded (C := ‖P (a - ν₀) ∘L B ∘L B.adjoint ∘L (P (a - ν₀)).adjoint‖) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ν hν using hmax hν

/-- Pointwise evaluation of `PaperLib.SemilinearControl.propagatorControllabilityGramian` on a state
$z \in Z$. -/
theorem propagatorControllabilityGramian_apply {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z} {t₀ a : ℝ}
    (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (z : Z) :
    propagatorControllabilityGramian P B t₀ a z =
      ∫ ν in Set.Icc t₀ a, P (a - ν) (B (B.adjoint ((P (a - ν)).adjoint z))) := by
  rw [propagatorControllabilityGramian_def,
    ContinuousLinearMap.integral_apply (integrableOn_gramianIntegrand B hta hP) z]
  rfl

/-- Bilinear inner-product representation of
`PaperLib.SemilinearControl.propagatorControllabilityGramian`:
$\langle K_{t_0}^a x, y \rangle = \int_{t_0}^a \langle B^* P(a - \nu)^* x,
B^* P(a - \nu)^* y \rangle\,d\nu$. -/
theorem inner_propagatorControllabilityGramian {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (x y : Z) :
    inner ℝ (propagatorControllabilityGramian P B t₀ a x) y =
      ∫ ν in Set.Icc t₀ a,
        inner ℝ (B.adjoint ((P (a - ν)).adjoint x)) (B.adjoint ((P (a - ν)).adjoint y)) := by
  have hint : Integrable (fun ν ↦ P (a - ν) (B (B.adjoint ((P (a - ν)).adjoint x))))
      (volume.restrict (Set.Icc t₀ a)) :=
    (ContinuousLinearMap.apply ℝ Z x).integrable_comp (integrableOn_gramianIntegrand B hta hP)
  rw [propagatorControllabilityGramian_apply hta hP x, real_inner_comm, ← integral_inner hint y]
  refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_)
  dsimp only
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm]

/-- Quadratic-form norm-square representation of
`PaperLib.SemilinearControl.propagatorControllabilityGramian`:
$\langle K_{t_0}^a x, x \rangle = \int_{t_0}^a \|B^* P(a - \nu)^* x\|^2\,d\nu$. -/
theorem inner_propagatorControllabilityGramian_self {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) (x : Z) :
    inner ℝ (propagatorControllabilityGramian P B t₀ a x) x =
      ∫ ν in Set.Icc t₀ a, ‖B.adjoint ((P (a - ν)).adjoint x)‖ ^ 2 := by
  rw [inner_propagatorControllabilityGramian hta hP x x]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `PaperLib.SemilinearControl.propagatorControllabilityGramian`:
$0 \le \langle K_{t_0}^a x, x \rangle$ for all $x \in Z$. -/
theorem inner_propagatorControllabilityGramian_self_nonneg {P : ℝ → (Z →L[ℝ] Z)}
    {B : U →L[ℝ] Z} {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀)))
    (x : Z) :
    0 ≤ inner ℝ (propagatorControllabilityGramian P B t₀ a x) x := by
  rw [inner_propagatorControllabilityGramian_self hta hP x]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Self-adjointness of `PaperLib.SemilinearControl.propagatorControllabilityGramian`:
$(K_{t_0}^a)^* = K_{t_0}^a$. -/
theorem adjoint_propagatorControllabilityGramian {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀))) :
    ContinuousLinearMap.adjoint (propagatorControllabilityGramian P B t₀ a) =
      propagatorControllabilityGramian P B t₀ a := by
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
    inner_propagatorControllabilityGramian hta hP y x,
    inner_propagatorControllabilityGramian hta hP x y]
  simp_rw [real_inner_comm]

/-- Adjoint duality identity between `PaperLib.SemilinearControl.propagatorControllabilityMap`
and the observation map $\nu \mapsto B^* P(a - \nu)^* z$:
$\langle \mathcal{L}_{t_0}^a u, z \rangle = \int_{t_0}^a \langle u(\nu),
B^* P(a - \nu)^* z \rangle\,d\nu$. -/
theorem inner_propagatorControllabilityMap_eq {P : ℝ → (Z →L[ℝ] Z)} {B : U →L[ℝ] Z}
    {t₀ a : ℝ} (hta : t₀ ≤ a) (hP : ContinuousOn P (Set.Icc 0 (a - t₀)))
    (u : MeasureTheory.Lp U 2 (MeasureTheory.volume.restrict (Set.Icc t₀ a))) (z : Z) :
    inner ℝ (propagatorControllabilityMap P B t₀ a u) z =
      ∫ ν in Set.Icc t₀ a, inner ℝ (u ν) (B.adjoint ((P (a - ν)).adjoint z)) := by
  rw [propagatorControllabilityMap_def, real_inner_comm,
    ← integral_inner (integrableOn_propagatorControllabilityIntegrand hta hP u) z]
  refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_)
  dsimp only
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm]

end ControllabilityGramian

/-! ### Uncontrollable scalar witness -/

section Witness

/-- **Uncontrollable scalar witness** on $Z = U = \mathbb{R}$ and $[0, 1]$: when the input
operator is $B = 0$, the terminal controllability map $\mathcal{L}_0^1$ does not have dense range
in $\mathbb{R}$ for any propagator $P$. -/
private theorem not_dense_range_propagatorControllabilityMap_zero_witness (P : ℝ → (ℝ →L[ℝ] ℝ)) :
    ¬ Dense (Set.range (propagatorControllabilityMap P (0 : ℝ →L[ℝ] ℝ) 0 1)) := by
  intro hdense
  have h1 : (1 : ℝ) ∈ closure (Set.range (propagatorControllabilityMap P (0 : ℝ →L[ℝ] ℝ) 0 1)) :=
    hdense 1
  have hsub : Set.range (propagatorControllabilityMap P (0 : ℝ →L[ℝ] ℝ) 0 1) ⊆ {(0 : ℝ)} := by
    rintro _ ⟨u, rfl⟩
    simp
  have h0 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) :=
    closure_minimal hsub isClosed_singleton h1
  exact one_ne_zero h0

end Witness

end PaperLib.SemilinearControl
