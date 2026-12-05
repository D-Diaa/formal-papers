/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HyperbolicTrace.Operators

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Natural Boundary $L$-Traces and Half-Plane Green Identity

This module defines the four natural boundary $L$-traces $L_{(0)}, L_{(1)}, L_{(2)}, L_{(3)}$
along horizontal segments $x_2 = 0$ and establishes the upper-half-plane and whole-plane Green
integration-by-parts identities for fourth-order planar differential operators.

## Main declarations

* `HyperbolicTrace.iteratedPartialSnd`, `HyperbolicTrace.horizontalLTrace0`,
  `HyperbolicTrace.horizontalLTrace1`, `HyperbolicTrace.horizontalLTrace2`,
  `HyperbolicTrace.horizontalLTrace3`.
* `HyperbolicTrace.integral_planarFourthOrderOp_sub_adjoint_eq_horizontalLTraces`:
  half-plane Green identity pairing $L u - u L^+ v$ against normal derivatives of $v$ and
  natural boundary $L$-traces of $u$.
* `HyperbolicTrace.integral_mul_planarFourthOrderOp_eq_integral_planarFourthOrderAdjoint_mul`:
  whole-plane integration-by-parts identity for compactly supported $C^4$ functions.
-/

@[expose] public section

noncomputable section

namespace HyperbolicTrace

open PaperLib.HyperbolicTrace
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

private lemma partialFst_const_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : partialFst (fun _ : ℝ × ℝ ↦ c) = 0 :=
  funext fun p ↦ partialFst_const c p

private lemma partialSnd_const_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : partialSnd (fun _ : ℝ × ℝ ↦ c) = 0 :=
  funext fun p ↦ partialSnd_const c p

private lemma partialFst_zero_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    partialFst (0 : ℝ × ℝ → E) = 0 :=
  partialFst_const_fun 0

private lemma partialSnd_zero_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    partialSnd (0 : ℝ × ℝ → E) = 0 :=
  partialSnd_const_fun 0

/-! ### 2. Natural Boundary $L$-Traces and Green's Identity -/

section BoundaryTraces

/-- Iterated second partial derivative $\partial_2^j u$ of a planar map `u : ℝ × ℝ → E`. -/
def iteratedPartialSnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (ℝ × ℝ → E) → (ℝ × ℝ → E)
  | 0, u => u
  | j + 1, u => partialSnd (iteratedPartialSnd j u)

@[simp]
theorem iteratedPartialSnd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ × ℝ → E) : iteratedPartialSnd 0 u = u := rfl

@[simp]
theorem iteratedPartialSnd_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (u : ℝ × ℝ → E) :
    iteratedPartialSnd (j + 1) u = partialSnd (iteratedPartialSnd j u) := rfl

/-- Zeroth-order natural boundary $L$-trace along $x_2 = 0$:
$B_0 u(y) = -a_4 u(y, 0)$. -/
def horizontalLTrace0 (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  -a 4 * u (y, 0)

/-- Definitional unfolding of `HyperbolicTrace.horizontalLTrace0`. -/
theorem horizontalLTrace0_def (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) :
    horizontalLTrace0 a u y = -a 4 * u (y, 0) := rfl

@[simp]
theorem horizontalLTrace0_const (a : Fin 5 → ℝ) (c y : ℝ) :
    horizontalLTrace0 a (fun _ ↦ c) y = -a 4 * c := rfl

/-- First-order natural boundary $L$-trace along $x_2 = 0$:
$B_1 u(y) = -a_4 \partial_2 u(y, 0) - a_3 \partial_1 u(y, 0)$. -/
def horizontalLTrace1 (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  -a 4 * partialSnd u (y, 0) - a 3 * partialFst u (y, 0)

/-- Definitional unfolding of `HyperbolicTrace.horizontalLTrace1`. -/
theorem horizontalLTrace1_def (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) :
    horizontalLTrace1 a u y = -a 4 * partialSnd u (y, 0) - a 3 * partialFst u (y, 0) := rfl

@[simp]
theorem horizontalLTrace1_const (a : Fin 5 → ℝ) (c y : ℝ) :
    horizontalLTrace1 a (fun _ ↦ c) y = 0 := by
  simp [horizontalLTrace1_def]

/-- Second-order natural boundary $L$-trace along $x_2 = 0$:
$B_2 u(y) = -a_4 \partial_2^2 u(y, 0) - a_3 \partial_1 \partial_2 u(y, 0)
- a_2 \partial_1^2 u(y, 0)$. -/
def horizontalLTrace2 (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  -a 4 * partialSnd (partialSnd u) (y, 0) -
    a 3 * partialFst (partialSnd u) (y, 0) -
    a 2 * partialFst (partialFst u) (y, 0)

/-- Definitional unfolding of `HyperbolicTrace.horizontalLTrace2`. -/
theorem horizontalLTrace2_def (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) :
    horizontalLTrace2 a u y =
      -a 4 * partialSnd (partialSnd u) (y, 0) -
        a 3 * partialFst (partialSnd u) (y, 0) -
        a 2 * partialFst (partialFst u) (y, 0) := rfl

@[simp]
theorem horizontalLTrace2_const (a : Fin 5 → ℝ) (c y : ℝ) :
    horizontalLTrace2 a (fun _ ↦ c) y = 0 := by
  simp [horizontalLTrace2_def, partialFst_const_fun, partialSnd_const_fun,
    partialFst_zero_fun, partialSnd_zero_fun]

/-- Third-order natural boundary $L$-trace along $x_2 = 0$:
$B_3 u(y) = -a_4 \partial_2^3 u(y, 0) - a_3 \partial_1 \partial_2^2 u(y, 0)
- a_2 \partial_1^2 \partial_2 u(y, 0) - a_1 \partial_1^3 u(y, 0)$. -/
def horizontalLTrace3 (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  -a 4 * partialSnd (partialSnd (partialSnd u)) (y, 0) -
    a 3 * partialFst (partialSnd (partialSnd u)) (y, 0) -
    a 2 * partialFst (partialFst (partialSnd u)) (y, 0) -
    a 1 * partialFst (partialFst (partialFst u)) (y, 0)

/-- Definitional unfolding of `HyperbolicTrace.horizontalLTrace3`. -/
theorem horizontalLTrace3_def (a : Fin 5 → ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ) :
    horizontalLTrace3 a u y =
      -a 4 * partialSnd (partialSnd (partialSnd u)) (y, 0) -
        a 3 * partialFst (partialSnd (partialSnd u)) (y, 0) -
        a 2 * partialFst (partialFst (partialSnd u)) (y, 0) -
        a 1 * partialFst (partialFst (partialFst u)) (y, 0) := rfl

@[simp]
theorem horizontalLTrace3_const (a : Fin 5 → ℝ) (c y : ℝ) :
    horizontalLTrace3 a (fun _ ↦ c) y = 0 := by
  simp [horizontalLTrace3_def, partialFst_const_fun, partialSnd_const_fun,
    partialFst_zero_fun, partialSnd_zero_fun]

section GreensIdentityHelpers

private lemma contDiff_partialFst_three {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 3 (partialFst f) :=
  contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hf : ContDiffOn ℝ ((3 : WithTop ℕ∞) + 1) f univ).partialFst isOpen_univ)

private lemma contDiff_partialSnd_three {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 3 (partialSnd f) :=
  contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hf : ContDiffOn ℝ ((3 : WithTop ℕ∞) + 1) f univ).partialSnd isOpen_univ)

private lemma contDiff_partialFst_two {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (partialFst f) :=
  contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hf : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) f univ).partialFst isOpen_univ)

private lemma contDiff_partialSnd_two {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (partialSnd f) :=
  contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hf : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) f univ).partialSnd isOpen_univ)

private lemma contDiff_partialFst_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialFst f) :=
  contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hf : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) f univ).partialFst isOpen_univ)

private lemma contDiff_partialSnd_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialSnd f) :=
  contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hf : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) f univ).partialSnd isOpen_univ)

private lemma continuous_partialFst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialFst f) := by
  rw [← contDiffOn_univ] at hf
  exact continuousOn_univ.mp (ContDiffOn.partialFst (n := 0) hf isOpen_univ).continuousOn

private lemma continuous_partialSnd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialSnd f) := by
  rw [← contDiffOn_univ] at hf
  exact continuousOn_univ.mp (ContDiffOn.partialSnd (n := 0) hf isOpen_univ).continuousOn

private lemma continuous_planarFourthOrderOp (a : Fin 5 → ℝ) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) : Continuous (planarFourthOrderOp a u) := by
  have huF := contDiff_partialFst_three hu
  have huS := contDiff_partialSnd_three hu
  have huF2 := contDiff_partialFst_two huF
  have huFS := contDiff_partialFst_two huS
  have huS2 := contDiff_partialSnd_two huS
  rw [funext fun p ↦ planarFourthOrderOp_def a u p]
  exact ((((continuous_const.mul (continuous_partialFst (contDiff_partialFst_one huF2))).add
    (continuous_const.mul (continuous_partialFst (contDiff_partialFst_one huFS)))).add
    (continuous_const.mul (continuous_partialFst (contDiff_partialFst_one huS2)))).add
    (continuous_const.mul (continuous_partialFst (contDiff_partialSnd_one huS2)))).add
    (continuous_const.mul (continuous_partialSnd (contDiff_partialSnd_one huS2)))

private lemma tsupport_partialFst_subset {f : ℝ × ℝ → ℝ} :
    tsupport (partialFst f) ⊆ tsupport f := by
  rw [← compl_subset_compl]
  intro p hp
  have hopen : IsOpen (tsupport f)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := f))
  have hzero : ∀ q ∈ (tsupport f)ᶜ, partialFst f q = 0 := fun q hq ↦ by
    have hnhds : {x : ℝ | (x, q.2) ∈ (tsupport f)ᶜ} ∈ 𝓝 q.1 :=
      (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
    rw [partialFst_congr_of_eventuallyEq (G := 0) (eventually_of_mem hnhds fun r hr ↦
      image_eq_zero_of_notMem_tsupport hr), partialFst_zero_fun]
    rfl
  exact notMem_tsupport_iff_eventuallyEq.mpr (eventually_of_mem (hopen.mem_nhds hp) hzero)

private lemma tsupport_partialSnd_subset {f : ℝ × ℝ → ℝ} :
    tsupport (partialSnd f) ⊆ tsupport f := by
  rw [← compl_subset_compl]
  intro p hp
  have hopen : IsOpen (tsupport f)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := f))
  have hzero : ∀ q ∈ (tsupport f)ᶜ, partialSnd f q = 0 := fun q hq ↦ by
    have hnhds : {y : ℝ | (q.1, y) ∈ (tsupport f)ᶜ} ∈ 𝓝 q.2 :=
      (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
    rw [partialSnd_congr_of_eventuallyEq (G := 0) (eventually_of_mem hnhds fun r hr ↦
      image_eq_zero_of_notMem_tsupport hr), partialSnd_zero_fun]
    rfl
  exact notMem_tsupport_iff_eventuallyEq.mpr (eventually_of_mem (hopen.mem_nhds hp) hzero)

private lemma tsupport_sub_subset {α : Type*} [TopologicalSpace α] {E : Type*} [AddGroup E]
    (f g : α → E) : tsupport (f - g) ⊆ tsupport f ∪ tsupport g :=
  (closure_mono (Function.support_sub f g)).trans closure_union.subset

private lemma hasDerivAt_fst_of_contDiff1 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (x t : ℝ) : HasDerivAt (fun s ↦ f (s, t)) (partialFst f (x, t)) x := by
  simpa using hasDerivAt_comp_curve isOpen_univ hf.contDiffOn (mem_univ (x, t))
    (hasDerivAt_id x) (hasDerivAt_const x t)

private lemma hasDerivAt_snd_of_contDiff1 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (x t : ℝ) : HasDerivAt (fun s ↦ f (x, s)) (partialSnd f (x, t)) t := by
  simpa using hasDerivAt_comp_curve isOpen_univ hf.contDiffOn (mem_univ (x, t))
    (hasDerivAt_const t x) (hasDerivAt_id t)

private lemma eq_zero_of_tsupport_subset_box {f : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) {p : ℝ × ℝ}
    (hp : p.1 ∉ Ioo (-R) R ∨ p.2 ∉ Ioo (-R) R) : f p = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hbox := hf hmem
  rcases hp with h1 | h2
  · exact h1 hbox.1
  · exact h2 hbox.2

private def boxInt (c : ℝ) (F : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ x in (-R)..R, ∫ t in c..R, F (x, t)

private def lineAtInt (c : ℝ) (F : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ x in (-R)..R, F (x, c)

private lemma intervalIntegrable_box_inner {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (a b x : ℝ) : IntervalIntegrable (fun t ↦ F (x, t)) volume a b :=
  (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b

private lemma intervalIntegrable_box_outer {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (a b c d : ℝ) : IntervalIntegrable (fun x ↦ ∫ t in c..d, F (x, t)) volume a b :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t ↦ F (x, t)) hF c d).intervalIntegrable a b

private lemma boxInt_add (c : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) (R : ℝ) :
    boxInt c (fun p ↦ F p + G p) R = boxInt c F R + boxInt c G R := by
  simp only [boxInt]
  have h1 : (fun x ↦ ∫ t in c..R, (F (x, t) + G (x, t))) =
      fun x ↦ (∫ t in c..R, F (x, t)) + (∫ t in c..R, G (x, t)) :=
    funext fun x ↦ intervalIntegral.integral_add
      (intervalIntegrable_box_inner hF c R x) (intervalIntegrable_box_inner hG c R x)
  rw [h1, intervalIntegral.integral_add
    (intervalIntegrable_box_outer hF (-R) R c R) (intervalIntegrable_box_outer hG (-R) R c R)]

private lemma boxInt_sub (c : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) (R : ℝ) :
    boxInt c (fun p ↦ F p - G p) R = boxInt c F R - boxInt c G R := by
  simp only [boxInt]
  have h1 : (fun x ↦ ∫ t in c..R, (F (x, t) - G (x, t))) =
      fun x ↦ (∫ t in c..R, F (x, t)) - (∫ t in c..R, G (x, t)) :=
    funext fun x ↦ intervalIntegral.integral_sub
      (intervalIntegrable_box_inner hF c R x) (intervalIntegrable_box_inner hG c R x)
  rw [h1, intervalIntegral.integral_sub
    (intervalIntegrable_box_outer hF (-R) R c R) (intervalIntegrable_box_outer hG (-R) R c R)]

private lemma boxInt_const_mul (c k : ℝ) (F : ℝ × ℝ → ℝ) (R : ℝ) :
    boxInt c (fun p ↦ k * F p) R = k * boxInt c F R := by
  simp only [boxInt, intervalIntegral.integral_const_mul]

private lemma lineAtInt_partialFst_mul (c : ℝ) {f g : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : tsupport f ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    lineAtInt c (fun p ↦ partialFst f p * g p) R =
      -lineAtInt c (fun p ↦ f p * partialFst g p) R := by
  simp only [lineAtInt]
  have hf' := continuous_partialFst hf
  have hg' := continuous_partialFst hg
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_fst_of_contDiff1 hf x c)
    (fun x _ ↦ hasDerivAt_fst_of_contDiff1 hg x c)
    ((hf'.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
    ((hg'.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
  have hfR : f (R, c) = 0 :=
    eq_zero_of_tsupport_subset_box hfs (Or.inl fun h ↦ lt_irrefl R h.2)
  have hfmR : f (-R, c) = 0 :=
    eq_zero_of_tsupport_subset_box hfs (Or.inl fun h ↦ lt_irrefl (-R) h.1)
  rw [hfR, hfmR, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  linarith

private lemma lineAtInt_mul_partialFst (c : ℝ) {f g : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : tsupport f ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    lineAtInt c (fun p ↦ f p * partialFst g p) R =
      -lineAtInt c (fun p ↦ partialFst f p * g p) R := by
  rw [lineAtInt_partialFst_mul c hf hg hfs, neg_neg]

private lemma boxInt_partialFst_mul (c : ℝ) {f g : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : tsupport f ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    boxInt c (fun p ↦ partialFst f p * g p) R =
      -boxInt c (fun p ↦ f p * partialFst g p) R := by
  have hf' := continuous_partialFst hf
  have hg' := continuous_partialFst hg
  have hint1 : IntegrableOn (Function.uncurry fun x t ↦ partialFst f (x, t) * g (x, t))
      (Set.uIoc (-R) R ×ˢ Set.uIoc c R) volume :=
    ((hf'.mul hg.continuous).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hint2 : IntegrableOn (Function.uncurry fun x t ↦ f (x, t) * partialFst g (x, t))
      (Set.uIoc (-R) R ×ˢ Set.uIoc c R) volume :=
    ((hf.continuous.mul hg').continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  simp only [boxInt]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint1,
    MeasureTheory.intervalIntegral_intervalIntegral_swap hint2]
  have hinner : (fun t ↦ ∫ x in (-R)..R, partialFst f (x, t) * g (x, t)) =
      fun t ↦ -∫ x in (-R)..R, f (x, t) * partialFst g (x, t) := by
    ext t
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hasDerivAt_fst_of_contDiff1 hf x t)
      (fun x _ ↦ hasDerivAt_fst_of_contDiff1 hg x t)
      ((hf'.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
      ((hg'.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
    have hfR : f (R, t) = 0 :=
      eq_zero_of_tsupport_subset_box hfs (Or.inl fun h ↦ lt_irrefl R h.2)
    have hfmR : f (-R, t) = 0 :=
      eq_zero_of_tsupport_subset_box hfs (Or.inl fun h ↦ lt_irrefl (-R) h.1)
    rw [hfR, hfmR, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
    linarith
  rw [hinner, intervalIntegral.integral_neg]

private lemma boxInt_partialSnd_mul (c : ℝ) {f g : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : tsupport f ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    boxInt c (fun p ↦ partialSnd f p * g p) R =
      -lineAtInt c (fun p ↦ f p * g p) R - boxInt c (fun p ↦ f p * partialSnd g p) R := by
  have hf' := continuous_partialSnd hf
  have hg' := continuous_partialSnd hg
  simp only [boxInt, lineAtInt]
  have hinner : (fun x ↦ ∫ t in c..R, partialSnd f (x, t) * g (x, t)) =
      fun x ↦ (- (f (x, c) * g (x, c))) - ∫ t in c..R, f (x, t) * partialSnd g (x, t) := by
    ext x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_snd_of_contDiff1 hf x t)
      (fun t _ ↦ hasDerivAt_snd_of_contDiff1 hg x t)
      ((hf'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c R)
      ((hg'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c R)
    have hfR : f (x, R) = 0 :=
      eq_zero_of_tsupport_subset_box hfs (Or.inr fun h ↦ lt_irrefl R h.2)
    rw [hfR, zero_mul, zero_sub] at hibp
    linarith
  have hneg : Continuous (fun x ↦ -(f (x, c) * g (x, c))) :=
    ((hf.continuous.mul hg.continuous).comp (continuous_id.prodMk continuous_const)).neg
  have hfg' : Continuous (fun p ↦ f p * partialSnd g p) := hf.continuous.mul hg'
  rw [hinner, intervalIntegral.integral_sub (hneg.intervalIntegrable (-R) R)
    (intervalIntegrable_box_outer hfg' (-R) R c R),
    intervalIntegral.integral_neg]

private lemma lineAtInt_neg_radius {f g : ℝ × ℝ → ℝ} {R : ℝ}
    (hfs : tsupport f ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    lineAtInt (-R) (fun p ↦ f p * g p) R = 0 := by
  simp only [lineAtInt]
  have hzero : (fun x ↦ f (x, -R) * g (x, -R)) = fun _ ↦ (0 : ℝ) := by
    ext x
    rw [eq_zero_of_tsupport_subset_box hfs (Or.inr fun h ↦ lt_irrefl (-R) h.1), zero_mul]
  simp [hzero]

private lemma boxInt_neg_radius_partialSnd_mul {f g : ℝ × ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : tsupport f ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    boxInt (-R) (fun p ↦ partialSnd f p * g p) R =
      -boxInt (-R) (fun p ↦ f p * partialSnd g p) R := by
  rw [boxInt_partialSnd_mul (-R) hf hg hfs, lineAtInt_neg_radius hfs, neg_zero, zero_sub]

private lemma setIntegral_Ioi_eq_boxInt_zero {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {R : ℝ} (hR : 0 < R) (hFs : tsupport F ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), F p = boxInt 0 F R := by
  have hm1 : MeasurableSet ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hm2 : MeasurableSet (Ioc (-R) R ×ˢ Ioc 0 R) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hind : ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)).indicator F =
      (Ioc (-R) R ×ˢ Ioc 0 R).indicator F := by
    ext p
    simp only [indicator_apply, mem_prod, mem_univ, mem_Ioi, mem_Ioc, true_and]
    by_cases hp : p ∈ tsupport F
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hFs hp
      by_cases hp2 : 0 < p.2
      · simp [hp2, h1, h2.le, h4.le]
      · simp [hp2]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  rw [← integral_indicator hm1, hind, integral_indicator hm2]
  have hint : IntegrableOn F (Ioc (-R) R ×ˢ Ioc 0 R) volume :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hprod : (volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioc 0 R)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioc (-R) R ×ˢ Ioc 0 R) :=
    Measure.prod_restrict (Ioc (-R) R) (Ioc 0 R)
  change ∫ p, F p ∂((volume : Measure (ℝ × ℝ)).restrict (Ioc (-R) R ×ˢ Ioc 0 R)) = _
  rw [← hprod, integral_prod _ (by rwa [hprod])]
  simp only [boxInt]
  rw [intervalIntegral.integral_of_le (show (-R : ℝ) ≤ R by linarith)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
    (intervalIntegral.integral_of_le (show (0 : ℝ) ≤ R by linarith)).symm

private lemma integral_eq_boxInt_neg_radius {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {R : ℝ} (hR : 0 < R) (hFs : tsupport F ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    ∫ p : ℝ × ℝ, F p = boxInt (-R) F R := by
  have hm : MeasurableSet (Ioc (-R) R ×ˢ Ioc (-R) R) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hind : (Ioc (-R) R ×ˢ Ioc (-R) R).indicator F = F := by
    ext p
    simp only [indicator_apply, mem_prod, mem_Ioc]
    by_cases hp : p ∈ tsupport F
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hFs hp
      simp [h1, h2.le, h3, h4.le]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  nth_rw 1 [← hind]
  rw [integral_indicator hm]
  have hint : IntegrableOn F (Ioc (-R) R ×ˢ Ioc (-R) R) volume :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hprod : (volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioc (-R) R)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioc (-R) R ×ˢ Ioc (-R) R) :=
    Measure.prod_restrict (Ioc (-R) R) (Ioc (-R) R)
  change ∫ p, F p ∂((volume : Measure (ℝ × ℝ)).restrict (Ioc (-R) R ×ˢ Ioc (-R) R)) = _
  rw [← hprod, integral_prod _ (by rwa [hprod])]
  simp only [boxInt]
  rw [intervalIntegral.integral_of_le (show (-R : ℝ) ≤ R by linarith)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
    (intervalIntegral.integral_of_le (show (-R : ℝ) ≤ R by linarith)).symm

private lemma integral_eq_intervalIntegral_of_vanish_outside {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ y ∉ Ioo (-R) R, g y = 0) :
    ∫ y : ℝ, g y = ∫ y in (-R)..R, g y := by
  have hind : (Ioc (-R) R).indicator g = g := by
    ext y
    by_cases hy : y ∈ Ioc (-R) R
    · simp [hy]
    · simp [hy, (hg y fun h ↦ hy ⟨h.1, h.2.le⟩).symm]
  nth_rw 1 [← hind]
  rw [integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (show (-R : ℝ) ≤ R by linarith)]

private lemma exists_box_of_two_compact {u v : ℝ × ℝ → ℝ}
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    ∃ R : ℝ, 0 < R ∧
      tsupport u ⊆ Ioo (-R) R ×ˢ Ioo (-R) R ∧
      tsupport v ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := by
  obtain ⟨R₀, hR₀⟩ := (hcu.union hcv).isBounded.subset_ball (0 : ℝ × ℝ)
  refine ⟨max R₀ 1, by positivity, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hnorm : ‖p‖ < max R₀ 1 := lt_of_lt_of_le
      (by simpa [Metric.mem_ball, dist_zero_right] using hR₀ (Or.inl hp)) (le_max_left _ _)
    exact ⟨abs_lt.mp ((norm_fst_le p).trans_lt hnorm),
      abs_lt.mp ((norm_snd_le p).trans_lt hnorm)⟩
  · have hnorm : ‖p‖ < max R₀ 1 := lt_of_lt_of_le
      (by simpa [Metric.mem_ball, dist_zero_right] using hR₀ (Or.inr hp)) (le_max_left _ _)
    exact ⟨abs_lt.mp ((norm_fst_le p).trans_lt hnorm),
      abs_lt.mp ((norm_snd_le p).trans_lt hnorm)⟩

private lemma boxInt_planarFourthOrderOp_mul (c : ℝ) (a : Fin 5 → ℝ)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hv : Continuous v) (R : ℝ) :
    boxInt c (fun p ↦ planarFourthOrderOp a u p * v p) R =
      a 0 * boxInt c (fun p ↦ partialFst (partialFst (partialFst (partialFst u))) p * v p) R +
      a 1 * boxInt c (fun p ↦ partialFst (partialFst (partialFst (partialSnd u))) p * v p) R +
      a 2 * boxInt c (fun p ↦ partialFst (partialFst (partialSnd (partialSnd u))) p * v p) R +
      a 3 * boxInt c (fun p ↦ partialFst (partialSnd (partialSnd (partialSnd u))) p * v p) R +
      a 4 * boxInt c (fun p ↦ partialSnd (partialSnd (partialSnd (partialSnd u))) p * v p) R := by
  have huF := contDiff_partialFst_three hu
  have huS := contDiff_partialSnd_three hu
  have huF2 := contDiff_partialFst_two huF
  have huFS := contDiff_partialFst_two huS
  have huS2 := contDiff_partialSnd_two huS
  have h0 : Continuous (fun p ↦ partialFst (partialFst (partialFst (partialFst u))) p * v p) :=
    (continuous_partialFst (contDiff_partialFst_one huF2)).mul hv
  have h1 : Continuous (fun p ↦ partialFst (partialFst (partialFst (partialSnd u))) p * v p) :=
    (continuous_partialFst (contDiff_partialFst_one huFS)).mul hv
  have h2 : Continuous (fun p ↦ partialFst (partialFst (partialSnd (partialSnd u))) p * v p) :=
    (continuous_partialFst (contDiff_partialFst_one huS2)).mul hv
  have h3 : Continuous (fun p ↦ partialFst (partialSnd (partialSnd (partialSnd u))) p * v p) :=
    (continuous_partialFst (contDiff_partialSnd_one huS2)).mul hv
  have h4 : Continuous (fun p ↦ partialSnd (partialSnd (partialSnd (partialSnd u))) p * v p) :=
    (continuous_partialSnd (contDiff_partialSnd_one huS2)).mul hv
  simp only [planarFourthOrderOp_def, add_mul, mul_assoc]
  rw [boxInt_add c (by fun_prop) (h4.const_mul _) R,
    boxInt_add c (by fun_prop) (h3.const_mul _) R,
    boxInt_add c (by fun_prop) (h2.const_mul _) R,
    boxInt_add c (h0.const_mul _) (h1.const_mul _) R]
  simp only [boxInt_const_mul]

private lemma boxInt_mul_planarFourthOrderOp (c : ℝ) (a : Fin 5 → ℝ)
    {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : ContDiff ℝ 4 v) (R : ℝ) :
    boxInt c (fun p ↦ u p * planarFourthOrderOp a v p) R =
      a 0 * boxInt c (fun p ↦ u p * partialFst (partialFst (partialFst (partialFst v))) p) R +
      a 1 * boxInt c (fun p ↦ u p * partialFst (partialFst (partialFst (partialSnd v))) p) R +
      a 2 * boxInt c (fun p ↦ u p * partialFst (partialFst (partialSnd (partialSnd v))) p) R +
      a 3 * boxInt c (fun p ↦ u p * partialFst (partialSnd (partialSnd (partialSnd v))) p) R +
      a 4 * boxInt c (fun p ↦ u p * partialSnd (partialSnd (partialSnd (partialSnd v))) p) R := by
  have heq : (fun p ↦ u p * planarFourthOrderOp a v p) =
      fun p ↦ planarFourthOrderOp a v p * u p := funext fun p ↦ mul_comm _ _
  rw [heq, boxInt_planarFourthOrderOp_mul c a hv hu R]
  simp_rw [mul_comm _ (u _)]

private lemma boxInt_ibp_terms (c : ℝ) {u v : ℝ × ℝ → ℝ} {R : ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hus : tsupport u ⊆ Ioo (-R) R ×ˢ Ioo (-R) R) :
    (boxInt c (fun p ↦ partialFst (partialFst (partialFst (partialFst u))) p * v p) R =
      boxInt c (fun p ↦ u p * partialFst (partialFst (partialFst (partialFst v))) p) R) ∧
    (boxInt c (fun p ↦ partialFst (partialFst (partialFst (partialSnd u))) p * v p) R =
      -lineAtInt c (fun p ↦ partialFst (partialFst (partialFst u)) p * v p) R +
        boxInt c (fun p ↦ u p * partialFst (partialFst (partialFst (partialSnd v))) p) R) ∧
    (boxInt c (fun p ↦ partialFst (partialFst (partialSnd (partialSnd u))) p * v p) R =
      -lineAtInt c (fun p ↦ partialFst (partialFst (partialSnd u)) p * v p) R +
        lineAtInt c (fun p ↦ partialFst (partialFst u) p * partialSnd v p) R +
        boxInt c (fun p ↦ u p * partialFst (partialFst (partialSnd (partialSnd v))) p) R) ∧
    (boxInt c (fun p ↦ partialFst (partialSnd (partialSnd (partialSnd u))) p * v p) R =
      -lineAtInt c (fun p ↦ partialFst (partialSnd (partialSnd u)) p * v p) R +
        lineAtInt c (fun p ↦ partialFst (partialSnd u) p * partialSnd v p) R -
        lineAtInt c (fun p ↦ partialFst u p * partialSnd (partialSnd v) p) R +
        boxInt c (fun p ↦ u p * partialFst (partialSnd (partialSnd (partialSnd v))) p) R) ∧
    (boxInt c (fun p ↦ partialSnd (partialSnd (partialSnd (partialSnd u))) p * v p) R =
      -lineAtInt c (fun p ↦ partialSnd (partialSnd (partialSnd u)) p * v p) R +
        lineAtInt c (fun p ↦ partialSnd (partialSnd u) p * partialSnd v p) R -
        lineAtInt c (fun p ↦ partialSnd u p * partialSnd (partialSnd v) p) R +
        lineAtInt c (fun p ↦ u p * partialSnd (partialSnd (partialSnd v)) p) R +
        boxInt c (fun p ↦ u p * partialSnd (partialSnd (partialSnd (partialSnd v))) p) R) := by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hv1 := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have huF := contDiff_partialFst_three hu
  have huS := contDiff_partialSnd_three hu
  have hvF := contDiff_partialFst_three hv
  have hvS := contDiff_partialSnd_three hv
  have huF_1 := huF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have huS_1 := huS.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hvF_1 := hvF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hvS_1 := hvS.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have huF2 := contDiff_partialFst_two huF
  have huFS := contDiff_partialFst_two huS
  have huS2 := contDiff_partialSnd_two huS
  have hvF2 := contDiff_partialFst_two hvF
  have hvFS := contDiff_partialFst_two hvS
  have hvS2 := contDiff_partialSnd_two hvS
  have huF2_1 := huF2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have huFS_1 := huFS.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have huS2_1 := huS2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hvF2_1 := hvF2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hvFS_1 := hvFS.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hvS2_1 := hvS2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have huF3 := contDiff_partialFst_one huF2
  have huF2S := contDiff_partialFst_one huFS
  have huFS2 := contDiff_partialFst_one huS2
  have huS3 := contDiff_partialSnd_one huS2
  have hvF3 := contDiff_partialFst_one hvF2
  have hvS3 := contDiff_partialSnd_one hvS2
  have hvSF2 := contDiff_partialSnd_one hvF2
  have hvS2F := contDiff_partialSnd_one (contDiff_partialSnd_two hvF)
  have huFs := tsupport_partialFst_subset.trans hus
  have huSs := tsupport_partialSnd_subset.trans hus
  have huF2s := tsupport_partialFst_subset.trans huFs
  have huFSs := tsupport_partialFst_subset.trans huSs
  have huS2s := tsupport_partialSnd_subset.trans huSs
  have huF3s := tsupport_partialFst_subset.trans huF2s
  have huF2Ss := tsupport_partialFst_subset.trans huFSs
  have huFS2s := tsupport_partialFst_subset.trans huS2s
  have huS3s := tsupport_partialSnd_subset.trans huS2s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [boxInt_partialFst_mul c huF3 hv1 huF3s,
      boxInt_partialFst_mul c huF2_1 hvF_1 huF2s,
      boxInt_partialFst_mul c huF_1 hvF2_1 huFs,
      boxInt_partialFst_mul c hu1 hvF3 hus]
    ring
  · rw [boxInt_partialFst_mul c huF2S hv1 huF2Ss,
      boxInt_partialFst_mul c huFS_1 hvF_1 huFSs,
      boxInt_partialFst_mul c huS_1 hvF2_1 huSs,
      boxInt_partialSnd_mul c hu1 hvF3 hus,
      lineAtInt_mul_partialFst c hu1 hvF2_1 hus,
      lineAtInt_mul_partialFst c huF_1 hvF_1 huFs,
      lineAtInt_mul_partialFst c huF2_1 hv1 huF2s]
    have hsw : (fun p ↦ u p * partialSnd (partialFst (partialFst (partialFst v))) p) =
        fun p ↦ u p * partialFst (partialFst (partialFst (partialSnd v))) p :=
      funext fun p ↦ congrArg (u p * ·)
        (partialSnd_iterate_partialFst (i := 3) isOpen_univ hv.contDiffOn (mem_univ p))
    rw [hsw]
    ring
  · rw [boxInt_partialFst_mul c huFS2 hv1 huFS2s,
      boxInt_partialFst_mul c huS2_1 hvF_1 huS2s,
      boxInt_partialSnd_mul c huS_1 hvF2_1 huSs,
      boxInt_partialSnd_mul c hu1 hvSF2 hus]
    have hsw1 : (fun p ↦ u p * partialSnd (partialFst (partialFst v)) p) =
        fun p ↦ u p * partialFst (partialFst (partialSnd v)) p :=
      funext fun p ↦ congrArg (u p * ·)
        (partialSnd_iterate_partialFst (i := 2) isOpen_univ
          (hv.of_le (by norm_num)).contDiffOn (mem_univ p))
    have hsw2 : (fun p ↦ u p * partialSnd (partialSnd (partialFst (partialFst v))) p) =
        fun p ↦ u p * partialFst (partialFst (partialSnd (partialSnd v))) p :=
      funext fun p ↦ congrArg (u p * ·)
        (iterate_partialSnd_iterate_partialFst_eq (i := 2) (j := 2) isOpen_univ hv.contDiffOn
          (mem_univ p))
    rw [hsw1, hsw2,
      lineAtInt_mul_partialFst c huS_1 hvF_1 huSs,
      lineAtInt_mul_partialFst c huFS_1 hv1 huFSs,
      lineAtInt_mul_partialFst c hu1 hvFS_1 hus,
      lineAtInt_mul_partialFst c huF_1 hvS_1 huFs]
    ring
  · rw [boxInt_partialFst_mul c huS3 hv1 huS3s,
      boxInt_partialSnd_mul c huS2_1 hvF_1 huS2s,
      boxInt_partialSnd_mul c huS_1
        (contDiff_partialSnd_one (hvF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))) huSs,
      boxInt_partialSnd_mul c hu1 hvS2F hus]
    have hsw1 : (fun p ↦ partialSnd u p * partialSnd (partialFst v) p) =
        fun p ↦ partialSnd u p * partialFst (partialSnd v) p :=
      funext fun p ↦ by
        rw [partialSnd_partialFst_eq isOpen_univ (hv.of_le (by norm_num)).contDiffOn (mem_univ p)]
    have hsw2 : (fun p ↦ u p * partialSnd (partialSnd (partialFst v)) p) =
        fun p ↦ u p * partialFst (partialSnd (partialSnd v)) p :=
      funext fun p ↦ congrArg (u p * ·)
        (partialFst_iterate_partialSnd (j := 2) isOpen_univ
          (hv.of_le (by norm_num)).contDiffOn (mem_univ p)).symm
    have hsw3 : (fun p ↦ u p * partialSnd (partialSnd (partialSnd (partialFst v))) p) =
        fun p ↦ u p * partialFst (partialSnd (partialSnd (partialSnd v))) p :=
      funext fun p ↦ congrArg (u p * ·)
        (partialFst_iterate_partialSnd (j := 3) isOpen_univ hv.contDiffOn (mem_univ p)).symm
    rw [hsw1, hsw2, hsw3,
      lineAtInt_mul_partialFst c huS2_1 hv1 huS2s,
      lineAtInt_mul_partialFst c huS_1 hvS_1 huSs,
      lineAtInt_mul_partialFst c hu1 hvS2_1 hus]
    ring
  · rw [boxInt_partialSnd_mul c huS3 hv1 huS3s,
      boxInt_partialSnd_mul c huS2_1 hvS_1 huS2s,
      boxInt_partialSnd_mul c huS_1 hvS2_1 huSs,
      boxInt_partialSnd_mul c hu1 hvS3 hus]
    ring

end GreensIdentityHelpers

/-- **Upper-half-plane Green's identity** for `HyperbolicTrace.planarFourthOrderOp`: for compactly
supported `C⁴` functions $u, v : \mathbb{R}^2 \to \mathbb{R}$,
$$\iint_{\mathbb{R} \times (0, \infty)} \big( (L u)(p) \, v(p) - u(p) \, (L^* v)(p) \big) \, dp
  = \int_{\mathbb{R}} \sum_{j=0}^3 (-1)^j \, B_{3-j} u(y) \, (\partial_2^j v)(y, 0) \, dy.$$ -/
theorem integral_planarFourthOrderOp_sub_adjoint_eq_horizontalLTraces
    (a : Fin 5 → ℝ) {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hcu : HasCompactSupport u)
    (hv : ContDiff ℝ 4 v) (hcv : HasCompactSupport v) :
    ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (planarFourthOrderOp a u p * v p - u p * planarFourthOrderAdjoint a v p) =
      ∫ y : ℝ,
        horizontalLTrace3 a u y * ((-1 : ℝ) ^ (0 : ℕ) * iteratedPartialSnd 0 v (y, 0)) +
        horizontalLTrace2 a u y * ((-1 : ℝ) ^ (1 : ℕ) * iteratedPartialSnd 1 v (y, 0)) +
        horizontalLTrace1 a u y * ((-1 : ℝ) ^ (2 : ℕ) * iteratedPartialSnd 2 v (y, 0)) +
        horizontalLTrace0 a u y * ((-1 : ℝ) ^ (3 : ℕ) * iteratedPartialSnd 3 v (y, 0)) := by
  obtain ⟨R, hR, hus, hvs⟩ := exists_box_of_two_compact hcu hcv
  obtain ⟨hT0, hT1, hT2, hT3, hT4⟩ := boxInt_ibp_terms 0 hu hv hus
  have huF := contDiff_partialFst_three hu
  have huS := contDiff_partialSnd_three hu
  have hvF := contDiff_partialFst_three hv
  have hvS := contDiff_partialSnd_three hv
  have huF2 := contDiff_partialFst_two huF
  have huFS := contDiff_partialFst_two huS
  have huS2 := contDiff_partialSnd_two huS
  have hvS2 := contDiff_partialSnd_two hvS
  have huF3 := contDiff_partialFst_one huF2
  have huF2S := contDiff_partialFst_one huFS
  have huFS2 := contDiff_partialFst_one huS2
  have huS3 := contDiff_partialSnd_one huS2
  have hvS3 := contDiff_partialSnd_one hvS2
  have hvSs := tsupport_partialSnd_subset.trans hvs
  have hvSs2 := tsupport_partialSnd_subset.trans hvSs
  have hvS3s := tsupport_partialSnd_subset.trans hvSs2
  have hLu_cont : Continuous (fun p ↦ planarFourthOrderOp a u p * v p) :=
    (continuous_planarFourthOrderOp a hu).mul hv.continuous
  have hLv_cont : Continuous (fun p ↦ u p * planarFourthOrderOp a v p) :=
    hu.continuous.mul (continuous_planarFourthOrderOp a hv)
  have hL_cont : Continuous (fun p ↦
      planarFourthOrderOp a u p * v p - u p * planarFourthOrderAdjoint a v p) := by
    rw [planarFourthOrderAdjoint_real]
    exact hLu_cont.sub hLv_cont
  have hL_supp : tsupport (fun p ↦
      planarFourthOrderOp a u p * v p - u p * planarFourthOrderAdjoint a v p) ⊆
      Ioo (-R) R ×ˢ Ioo (-R) R :=
    (tsupport_sub_subset _ _).trans (union_subset
      (tsupport_mul_subset_right.trans hvs) (tsupport_mul_subset_left.trans hus))
  rw [setIntegral_Ioi_eq_boxInt_zero hL_cont hR hL_supp, planarFourthOrderAdjoint_real,
    boxInt_sub 0 hLu_cont hLv_cont,
    boxInt_planarFourthOrderOp_mul 0 a hu hv.continuous R,
    boxInt_mul_planarFourthOrderOp 0 a hu.continuous hv R,
    hT0, hT1, hT2, hT3, hT4]
  have hB_vanish : ∀ y ∉ Ioo (-R) R,
      horizontalLTrace3 a u y * ((-1 : ℝ) ^ (0 : ℕ) * iteratedPartialSnd 0 v (y, 0)) +
      horizontalLTrace2 a u y * ((-1 : ℝ) ^ (1 : ℕ) * iteratedPartialSnd 1 v (y, 0)) +
      horizontalLTrace1 a u y * ((-1 : ℝ) ^ (2 : ℕ) * iteratedPartialSnd 2 v (y, 0)) +
      horizontalLTrace0 a u y * ((-1 : ℝ) ^ (3 : ℕ) * iteratedPartialSnd 3 v (y, 0)) = 0 := by
    intro y hy
    simp only [iteratedPartialSnd_zero, iteratedPartialSnd_succ]
    rw [eq_zero_of_tsupport_subset_box hvs (Or.inl hy),
      eq_zero_of_tsupport_subset_box hvSs (Or.inl hy),
      eq_zero_of_tsupport_subset_box hvSs2 (Or.inl hy),
      eq_zero_of_tsupport_subset_box hvS3s (Or.inl hy)]
    ring
  rw [integral_eq_intervalIntegral_of_vanish_outside hR hB_vanish]
  have hi : ∀ {f g : ℝ × ℝ → ℝ}, Continuous f → Continuous g →
      IntervalIntegrable (fun y ↦ f (y, 0) * g (y, 0)) volume (-R) R :=
    fun hf hg ↦ ((hf.mul hg).comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R
  have h01 := hi huS3.continuous hv.continuous
  have h02 := hi huFS2.continuous hv.continuous
  have h03 := hi huF2S.continuous hv.continuous
  have h04 := hi huF3.continuous hv.continuous
  have h11 := hi huS2.continuous hvS.continuous
  have h12 := hi huFS.continuous hvS.continuous
  have h13 := hi huF2.continuous hvS.continuous
  have h21 := hi huS.continuous hvS2.continuous
  have h22 := hi huF.continuous hvS2.continuous
  have h31 := hi hu.continuous hvS3.continuous
  have hB_eq : (fun y ↦
      horizontalLTrace3 a u y * ((-1 : ℝ) ^ (0 : ℕ) * iteratedPartialSnd 0 v (y, 0)) +
      horizontalLTrace2 a u y * ((-1 : ℝ) ^ (1 : ℕ) * iteratedPartialSnd 1 v (y, 0)) +
      horizontalLTrace1 a u y * ((-1 : ℝ) ^ (2 : ℕ) * iteratedPartialSnd 2 v (y, 0)) +
      horizontalLTrace0 a u y * ((-1 : ℝ) ^ (3 : ℕ) * iteratedPartialSnd 3 v (y, 0))) =
      fun y ↦
        ((-a 4 * (partialSnd (partialSnd (partialSnd u)) (y, 0) * v (y, 0)) -
          a 3 * (partialFst (partialSnd (partialSnd u)) (y, 0) * v (y, 0))) -
         a 2 * (partialFst (partialFst (partialSnd u)) (y, 0) * v (y, 0)) -
         a 1 * (partialFst (partialFst (partialFst u)) (y, 0) * v (y, 0))) +
        (a 4 * (partialSnd (partialSnd u) (y, 0) * partialSnd v (y, 0)) +
         a 3 * (partialFst (partialSnd u) (y, 0) * partialSnd v (y, 0)) +
         a 2 * (partialFst (partialFst u) (y, 0) * partialSnd v (y, 0))) -
        (a 4 * (partialSnd u (y, 0) * partialSnd (partialSnd v) (y, 0)) +
         a 3 * (partialFst u (y, 0) * partialSnd (partialSnd v) (y, 0))) +
        a 4 * (u (y, 0) * partialSnd (partialSnd (partialSnd v)) (y, 0)) := by
    ext y
    simp only [horizontalLTrace0_def, horizontalLTrace1_def, horizontalLTrace2_def,
      horizontalLTrace3_def, iteratedPartialSnd_zero, iteratedPartialSnd_succ]
    ring
  have hB_line : (∫ y in (-R)..R,
      horizontalLTrace3 a u y * ((-1 : ℝ) ^ (0 : ℕ) * iteratedPartialSnd 0 v (y, 0)) +
      horizontalLTrace2 a u y * ((-1 : ℝ) ^ (1 : ℕ) * iteratedPartialSnd 1 v (y, 0)) +
      horizontalLTrace1 a u y * ((-1 : ℝ) ^ (2 : ℕ) * iteratedPartialSnd 2 v (y, 0)) +
      horizontalLTrace0 a u y * ((-1 : ℝ) ^ (3 : ℕ) * iteratedPartialSnd 3 v (y, 0))) =
      (-a 4 * lineAtInt 0 (fun p ↦ partialSnd (partialSnd (partialSnd u)) p * v p) R -
       a 3 * lineAtInt 0 (fun p ↦ partialFst (partialSnd (partialSnd u)) p * v p) R -
       a 2 * lineAtInt 0 (fun p ↦ partialFst (partialFst (partialSnd u)) p * v p) R -
       a 1 * lineAtInt 0 (fun p ↦ partialFst (partialFst (partialFst u)) p * v p) R) +
      (a 4 * lineAtInt 0 (fun p ↦ partialSnd (partialSnd u) p * partialSnd v p) R +
       a 3 * lineAtInt 0 (fun p ↦ partialFst (partialSnd u) p * partialSnd v p) R +
       a 2 * lineAtInt 0 (fun p ↦ partialFst (partialFst u) p * partialSnd v p) R) -
      (a 4 * lineAtInt 0 (fun p ↦ partialSnd u p * partialSnd (partialSnd v) p) R +
       a 3 * lineAtInt 0 (fun p ↦ partialFst u p * partialSnd (partialSnd v) p) R) +
      a 4 * lineAtInt 0 (fun p ↦ u p * partialSnd (partialSnd (partialSnd v)) p) R := by
    rw [hB_eq]
    simp only [lineAtInt]
    rw [intervalIntegral.integral_add
        (((((h01.const_mul (-a 4)).sub (h02.const_mul (a 3))).sub
          (h03.const_mul (a 2))).sub (h04.const_mul (a 1))).add
          (((h11.const_mul (a 4)).add (h12.const_mul (a 3))).add (h13.const_mul (a 2))) |>.sub
          ((h21.const_mul (a 4)).add (h22.const_mul (a 3))))
        (h31.const_mul (a 4)),
      intervalIntegral.integral_sub
        (((((h01.const_mul (-a 4)).sub (h02.const_mul (a 3))).sub
          (h03.const_mul (a 2))).sub (h04.const_mul (a 1))).add
          (((h11.const_mul (a 4)).add (h12.const_mul (a 3))).add (h13.const_mul (a 2))))
        ((h21.const_mul (a 4)).add (h22.const_mul (a 3))),
      intervalIntegral.integral_add
        ((((h01.const_mul (-a 4)).sub (h02.const_mul (a 3))).sub
          (h03.const_mul (a 2))).sub (h04.const_mul (a 1)))
        (((h11.const_mul (a 4)).add (h12.const_mul (a 3))).add (h13.const_mul (a 2))),
      intervalIntegral.integral_sub
        (((h01.const_mul (-a 4)).sub (h02.const_mul (a 3))).sub (h03.const_mul (a 2)))
        (h04.const_mul (a 1)),
      intervalIntegral.integral_sub
        ((h01.const_mul (-a 4)).sub (h02.const_mul (a 3)))
        (h03.const_mul (a 2)),
      intervalIntegral.integral_sub (h01.const_mul (-a 4)) (h02.const_mul (a 3)),
      intervalIntegral.integral_add ((h11.const_mul (a 4)).add (h12.const_mul (a 3)))
        (h13.const_mul (a 2)),
      intervalIntegral.integral_add (h11.const_mul (a 4)) (h12.const_mul (a 3)),
      intervalIntegral.integral_add (h21.const_mul (a 4)) (h22.const_mul (a 3))]
    simp only [intervalIntegral.integral_const_mul]
  rw [hB_line]
  ring

/-- Global whole-plane integration by parts for `HyperbolicTrace.planarFourthOrderOp`: for compactly
supported `C⁴` functions $u, v : \mathbb{R}^2 \to \mathbb{R}$,
$$\iint_{\mathbb{R}^2} (L u)(p) \, v(p) \, dp = \iint_{\mathbb{R}^2} u(p) \, (L^* v)(p) \, dp.$$ -/
theorem integral_mul_planarFourthOrderOp_eq_integral_planarFourthOrderAdjoint_mul
    (a : Fin 5 → ℝ) {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hcu : HasCompactSupport u)
    (hv : ContDiff ℝ 4 v) (hcv : HasCompactSupport v) :
    ∫ p : ℝ × ℝ, planarFourthOrderOp a u p * v p =
      ∫ p : ℝ × ℝ, u p * planarFourthOrderAdjoint a v p := by
  obtain ⟨R, hR, hus, hvs⟩ := exists_box_of_two_compact hcu hcv
  obtain ⟨hW0, hW1, hW2, hW3, hW4⟩ := boxInt_ibp_terms (-R) hu hv hus
  have huFs := tsupport_partialFst_subset.trans hus
  have huSs := tsupport_partialSnd_subset.trans hus
  have huF2s := tsupport_partialFst_subset.trans huFs
  have huFSs := tsupport_partialFst_subset.trans huSs
  have huS2s := tsupport_partialSnd_subset.trans huSs
  have huF3s := tsupport_partialFst_subset.trans huF2s
  have huF2Ss := tsupport_partialFst_subset.trans huFSs
  have huFS2s := tsupport_partialFst_subset.trans huS2s
  have huS3s := tsupport_partialSnd_subset.trans huS2s
  have hLu_cont : Continuous (fun p ↦ planarFourthOrderOp a u p * v p) :=
    (continuous_planarFourthOrderOp a hu).mul hv.continuous
  have hLv_cont : Continuous (fun p ↦ u p * planarFourthOrderAdjoint a v p) := by
    rw [planarFourthOrderAdjoint_real]
    exact hu.continuous.mul (continuous_planarFourthOrderOp a hv)
  rw [integral_eq_boxInt_neg_radius hLu_cont hR (tsupport_mul_subset_right.trans hvs),
    integral_eq_boxInt_neg_radius hLv_cont hR (tsupport_mul_subset_left.trans hus),
    planarFourthOrderAdjoint_real,
    boxInt_planarFourthOrderOp_mul (-R) a hu hv.continuous R,
    boxInt_mul_planarFourthOrderOp (-R) a hu.continuous hv R,
    hW0, hW1, hW2, hW3, hW4,
    lineAtInt_neg_radius huF3s, lineAtInt_neg_radius huF2Ss, lineAtInt_neg_radius huF2s,
    lineAtInt_neg_radius huFS2s, lineAtInt_neg_radius huFSs, lineAtInt_neg_radius huFs,
    lineAtInt_neg_radius huS3s, lineAtInt_neg_radius huS2s, lineAtInt_neg_radius huSs,
    lineAtInt_neg_radius hus]
  ring


/-- **Upper-half-plane integration by parts for `HyperbolicTrace.transportDeriv`**:
for compactly supported `C¹` functions $u, v : \mathbb{R}^2 \to \mathbb{R}$ and speed $\mu$,
$$\iint_{\mathbb{R} \times (0, \infty)}
  \bigl((D_\mu u)(p) \, v(p) + u(p) \, (D_\mu v)(p)\bigr) \, dp
  = -\int_{\mathbb{R}} u(y, 0) \, v(y, 0) \, dy.$$ -/
theorem integral_transportDeriv_mul_add_mul_transportDeriv_halfPlane
    (μ : ℝ) {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hcv : HasCompactSupport v) :
    ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (transportDeriv μ u p * v p + u p * transportDeriv μ v p) =
      -∫ y : ℝ, u (y, 0) * v (y, 0) := by
  obtain ⟨R, hR, hus, hvs⟩ := exists_box_of_two_compact hcu hcv
  have huF := continuous_partialFst hu
  have huS := continuous_partialSnd hu
  have hvF := continuous_partialFst hv
  have hvS := continuous_partialSnd hv
  have hSuv : Continuous (fun p ↦ partialSnd u p * v p) := huS.mul hv.continuous
  have huSv : Continuous (fun p ↦ u p * partialSnd v p) := hu.continuous.mul hvS
  have hFuv : Continuous (fun p ↦ partialFst u p * v p) := huF.mul hv.continuous
  have huFv : Continuous (fun p ↦ u p * partialFst v p) := hu.continuous.mul hvF
  have hS_cont : Continuous (fun p ↦ partialSnd u p * v p + u p * partialSnd v p) :=
    hSuv.add huSv
  have hF_cont : Continuous (fun p ↦ partialFst u p * v p + u p * partialFst v p) :=
    hFuv.add huFv
  have htot_cont : Continuous (fun p ↦
      transportDeriv μ u p * v p + u p * transportDeriv μ v p) := by
    have heq : (fun p ↦ transportDeriv μ u p * v p + u p * transportDeriv μ v p) =
        fun p ↦ (partialSnd u p * v p + u p * partialSnd v p) -
          μ * (partialFst u p * v p + u p * partialFst v p) := by
      ext p
      simp only [transportDeriv_def, smul_eq_mul]
      ring
    rw [heq]
    exact hS_cont.sub (continuous_const.mul hF_cont)
  have huFs := tsupport_partialFst_subset.trans hus
  have huSs := tsupport_partialSnd_subset.trans hus
  have htot_supp : tsupport (fun p ↦
      transportDeriv μ u p * v p + u p * transportDeriv μ v p) ⊆
      Ioo (-R) R ×ˢ Ioo (-R) R := by
    have heq : (fun p ↦ transportDeriv μ u p * v p + u p * transportDeriv μ v p) =
        ((fun p ↦ partialSnd u p * v p) + (fun p ↦ u p * partialSnd v p)) -
          (fun p ↦ μ * (partialFst u p * v p + u p * partialFst v p)) := by
      ext p
      simp only [Pi.sub_apply, Pi.add_apply, transportDeriv_def, smul_eq_mul]
      ring
    rw [heq]
    refine (tsupport_sub_subset _ _).trans (union_subset ?_ ?_)
    · exact (tsupport_add _ _).trans (union_subset
        (tsupport_mul_subset_right.trans hvs) (tsupport_mul_subset_left.trans hus))
    · refine tsupport_mul_subset_right.trans ((tsupport_add _ _).trans (union_subset
        (tsupport_mul_subset_right.trans hvs) (tsupport_mul_subset_left.trans hus)))
  rw [setIntegral_Ioi_eq_boxInt_zero htot_cont hR htot_supp]
  have hbox_eq : boxInt 0 (fun p ↦ transportDeriv μ u p * v p + u p * transportDeriv μ v p) R =
      boxInt 0 (fun p ↦ partialSnd u p * v p + u p * partialSnd v p) R -
        μ * boxInt 0 (fun p ↦ partialFst u p * v p + u p * partialFst v p) R := by
    have heq : (fun p ↦ transportDeriv μ u p * v p + u p * transportDeriv μ v p) =
        fun p ↦ (partialSnd u p * v p + u p * partialSnd v p) -
          μ * (partialFst u p * v p + u p * partialFst v p) := by
      ext p
      simp only [transportDeriv_def, smul_eq_mul]
      ring
    rw [heq, boxInt_sub 0 hS_cont (hF_cont.const_mul μ) R, boxInt_const_mul]
  have hS_box : boxInt 0 (fun p ↦ partialSnd u p * v p + u p * partialSnd v p) R =
      -lineAtInt 0 (fun p ↦ u p * v p) R := by
    rw [boxInt_add 0 hSuv huSv R, boxInt_partialSnd_mul 0 hu hv hus]
    ring
  have hF_box : boxInt 0 (fun p ↦ partialFst u p * v p + u p * partialFst v p) R = 0 := by
    rw [boxInt_add 0 hFuv huFv R, boxInt_partialFst_mul 0 hu hv hus]
    ring
  have hb_vanish : ∀ y ∉ Ioo (-R) R, u (y, 0) * v (y, 0) = 0 := by
    intro y hy
    rw [eq_zero_of_tsupport_subset_box hus (Or.inl hy), zero_mul]
  rw [hbox_eq, hS_box, hF_box, mul_zero, sub_zero,
    integral_eq_intervalIntegral_of_vanish_outside hR hb_vanish]
  rfl

end BoundaryTraces

end HyperbolicTrace
