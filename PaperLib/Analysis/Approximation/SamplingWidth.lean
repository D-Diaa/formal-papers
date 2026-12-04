/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Sampling Widths, Gelfand Widths, Approximation Widths, and Bounded Scalar RKHS Embeddings

This module formalizes linear sampling widths `PaperLib.Metric.linearSamplingWidth`
($g_m^{\mathrm{lin}}$) for continuous linear maps `ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞`, Gelfand
widths `PaperLib.Metric.gelfandWidth` ($c_n$) and approximation widths `PaperLib.Metric.approxWidth`
($a_n$) for general continuous linear maps `ι : F →L[𝕜] E` between normed spaces over `ℝ` or `ℂ`,
proves the Hilbert-domain equivalence $c_n = a_n$ (`PaperLib.Metric.gelfandWidth_eq_approxWidth`),
and develops the bounded scalar reproducing kernel Hilbert space (`RKHS`) embedding
`PaperLib.RKHS.toLpInftyCLM`, kernel translate dictionary `PaperLib.RKHS.kernelTranslateSet`, nodal
span `PaperLib.RKHS.nodalSpan`, power function `PaperLib.RKHS.powerFun`, and RKHS width
transference identities under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Metric.linearSamplingWidth`: linear sampling $m$-width $g_m^{\mathrm{lin}}$ in
  $\ell_\infty(D, \mathbb{K})$.
* `PaperLib.Metric.gelfandWidth`: Gelfand $n$-width $c_n$ for `ι : F →L[𝕜] E`.
* `PaperLib.Metric.approxWidth`: approximation $n$-width $a_n$ for `ι : F →L[𝕜] E`.
* `PaperLib.RKHS.IsBoundedKernel`, `PaperLib.RKHS.toLpInftyCLM`: bounded scalar kernel predicate
  and continuous linear $\ell_\infty$ evaluation embedding.
* `PaperLib.RKHS.kernelTranslateSet`, `PaperLib.RKHS.nodalSpan`, `PaperLib.RKHS.powerFun`: kernel
  translate dictionary, finite-node span, and kernel interpolation power function.

## Main results

* `PaperLib.Metric.linearSamplingWidth_def`, `PaperLib.Metric.bddAbove_linearSamplingError`,
  `PaperLib.Metric.linearSamplingWidth_nonneg`, `PaperLib.Metric.linearSamplingWidth_le`,
  `PaperLib.Metric.linearSamplingWidth_le_of_forall_le`,
  `PaperLib.Metric.le_linearSamplingWidth_iff`,
  `PaperLib.Metric.linearSamplingWidth_eq_zero_of_isEmpty`,
  `PaperLib.Metric.linearSamplingWidth_antitone`, `PaperLib.Metric.linearSamplingWidth_le_norm`,
  `PaperLib.Metric.linearSamplingWidth_zero`: linear sampling $m$-width calculus.
* `PaperLib.Metric.gelfandWidth_def`, `PaperLib.Metric.gelfandWidth_nonneg`,
  `PaperLib.Metric.gelfandWidth_le`, `PaperLib.Metric.gelfandWidth_le_of_forall_le`,
  `PaperLib.Metric.le_gelfandWidth_iff`, `PaperLib.Metric.gelfandWidth_antitone`,
  `PaperLib.Metric.gelfandWidth_le_norm`, `PaperLib.Metric.gelfandWidth_zero`,
  `PaperLib.Metric.gelfandWidth_le_linearSamplingWidth`: Gelfand $n$-width calculus.
* `PaperLib.Metric.approxWidth_def`, `PaperLib.Metric.approxWidth_nonneg`,
  `PaperLib.Metric.approxWidth_le`, `PaperLib.Metric.le_approxWidth_iff`,
  `PaperLib.Metric.approxWidth_eq_singularValue`, `PaperLib.Metric.approxWidth_antitone`,
  `PaperLib.Metric.approxWidth_le_norm`, `PaperLib.Metric.approxWidth_zero`: approximation
  $n$-width calculus and identification with `ContinuousLinearMap.singularValue`.
* `PaperLib.Metric.gelfandNumber_le_gelfandWidth`, `PaperLib.Metric.gelfandWidth_le_approxWidth`,
  `PaperLib.Metric.gelfandWidth_eq_approxWidth`, `PaperLib.Metric.gelfandWidth_eq_singularValue`:
  Hilbert-domain equivalence $c_n = a_n$.
* `PaperLib.RKHS.norm_kerFun_one_sq`, `PaperLib.RKHS.norm_kerFun_one_eq_sqrt_re`,
  `PaperLib.RKHS.norm_apply_le_norm_kerFun_one`, `PaperLib.RKHS.isBoundedKernel_def`,
  `PaperLib.RKHS.isBoundedKernel_iff_exists_norm_le`,
  `PaperLib.RKHS.isBoundedKernel_iff_bddAbove_sqrt_re`: bounded scalar kernel characterization.
* `PaperLib.RKHS.toLpInftyCLM_apply`, `PaperLib.RKHS.injective_toLpInftyCLM`,
  `PaperLib.RKHS.norm_toLpInftyCLM_le`, `PaperLib.RKHS.norm_toLpInftyCLM_eq`: properties of the
  $\ell_\infty$ evaluation embedding.
* `PaperLib.RKHS.kernelTranslateSet_def`, `PaperLib.RKHS.mem_kernelTranslateSet_iff`,
  `PaperLib.RKHS.nonempty_kernelTranslateSet`, `PaperLib.RKHS.isBounded_kernelTranslateSet`,
  `PaperLib.RKHS.nodalSpan_def`, `PaperLib.RKHS.kerFun_mem_nodalSpan`,
  `PaperLib.RKHS.finiteDimensional_nodalSpan`, `PaperLib.RKHS.rank_nodalSpan_le`,
  `PaperLib.RKHS.powerFun_def`, `PaperLib.RKHS.powerFun_nonneg`,
  `PaperLib.RKHS.powerFun_apply_mem`, `PaperLib.RKHS.powerFun_eq_norm_orthogonal_starProjection`,
  `PaperLib.RKHS.powerFun_le_norm`, `PaperLib.RKHS.bddAbove_range_powerFun`,
  `PaperLib.RKHS.sSup_range_powerFun_eq_worstApproxError`: kernel translate dictionary, nodal span,
  and power function API.
* `PaperLib.RKHS.norm_toLpInftyCLM_comp_orthogonal_subtypeL`,
  `PaperLib.RKHS.approxWidth_toLpInftyCLM_eq_kolmogorovWidth`,
  `PaperLib.RKHS.gelfandWidth_toLpInftyCLM_eq_kolmogorovWidth`,
  `PaperLib.RKHS.linearSamplingWidth_toLpInftyCLM_le_sSup_powerFun`,
  `PaperLib.RKHS.linearSamplingWidth_toLpInftyCLM_eq_sInf_powerFun`: RKHS transference identities.

## References

* A. Pinkus, *$n$-Widths in Approximation Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete
  (3), Vol. 7, Springer-Verlag, Berlin, 1985, `doi:10.1007/978-3-642-69894-1`.
* V. Temlyakov, *Greedy Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics, Vol. 20, Cambridge University Press, 2008, `doi:10.1017/cbo9780511762291`.
* A. Pietsch, *$s$-Numbers of operators in Banach spaces*, Studia Mathematica **51** (1974),
  201–223, `doi:10.4064/sm-51-3-201-223`.
* D. Krieg and M. Ullrich, *Function values are enough for $L_2$-approximation*, Foundations of
  Computational Mathematics **21** (2021), 1141–1151, `doi:10.1007/s10208-020-09481-w`.
* D. Krieg and M. Ullrich, *Function values are enough for $L_2$-approximation: Part II*, Journal
  of Complexity **66** (2021), 101569, `doi:10.1016/j.jco.2021.101569`.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace PaperLib

namespace Metric

/-! ### 1. Linear Sampling Widths, Gelfand Widths, and Approximation Widths -/

section Widths

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def sampleEvalCLM {D F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ} (x : Fin m → D) : F →L[𝕜] (Fin m → 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f i ↦ ι f (x i)
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp }
    ‖ι‖
    fun f ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg ι) (norm_nonneg f))).mpr fun i ↦
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (ι f) (x i)).trans (ι.le_opNorm f)

private lemma bddAbove_clm_closedBall {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : F →L[𝕜] E) :
    BddAbove ((fun f : F ↦ ‖T f‖) '' _root_.Metric.closedBall 0 1) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf1 : ‖f‖ ≤ 1 := by simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hf
  exact (T.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg T) hf1)

private lemma norm_le_of_symmetric_fooling {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (u c : E) {r : ℝ} (hp : ‖u - c‖ ≤ r) (hm : ‖-u - c‖ ≤ r) : ‖u‖ ≤ r := by
  have heq : ((2 : ℝ) : 𝕜) • u = (u - c) - (-u - c) := by
    rw [RCLike.ofReal_ofNat, two_smul]; abel
  have h2u : 2 * ‖u‖ ≤ 2 * r := calc
    2 * ‖u‖ = ‖((2 : ℝ) : 𝕜) • u‖ := by
      rw [norm_smul, RCLike.norm_ofReal]; norm_num
    _ = ‖(u - c) - (-u - c)‖ := by rw [heq]
    _ ≤ ‖u - c‖ + ‖-u - c‖ := norm_sub_le _ _
    _ ≤ r + r := add_le_add hp hm
    _ = 2 * r := by ring
  linarith

section LinearSampling

variable {D F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The linear sampling $m$-width $g_m^{\mathrm{lin}}$ of a bounded linear embedding
`ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞`: the infimum over `m` sample nodes `x : Fin m → D` and linear
reconstruction maps `φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞` of the worst-case error on the
closed unit ball `Metric.closedBall (0 : F) 1`. -/
@[expose] noncomputable def linearSamplingWidth (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
    BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
    sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) = r }

/-- Definitional formula for `PaperLib.Metric.linearSamplingWidth`. -/
theorem linearSamplingWidth_def (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    linearSamplingWidth ι m =
      sInf { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
        BddAbove
          ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) = r } :=
  rfl

/-- For every choice of sample nodes `x : Fin m → D` and linear reconstruction map
`φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞`, the linear sampling error is bounded above on the
closed unit ball of `F`. -/
theorem bddAbove_linearSamplingError (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ}
    (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) := by
  let φc : (Fin m → 𝕜) →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
    { toLinearMap := φ, cont := LinearMap.continuous_of_finiteDimensional φ }
  exact bddAbove_clm_closedBall (ι - φc ∘L sampleEvalCLM ι x)

private lemma bddBelow_linearSamplingWidthSet (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    BddBelow { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
      BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) = r } :=
  ⟨0, by
    rintro _ ⟨_, _, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

/-- The linear sampling $m$-width is always nonnegative. -/
theorem linearSamplingWidth_nonneg (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    0 ≤ linearSamplingWidth ι m :=
  Real.sInf_nonneg <| by
    rintro _ ⟨_, _, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

/-- Every admissible sampling scheme `(x, φ)` bounds `PaperLib.Metric.linearSamplingWidth ι m` from
above. -/
theorem linearSamplingWidth_le (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ} (x : Fin m → D)
    (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    linearSamplingWidth ι m ≤
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) :=
  csInf_le (bddBelow_linearSamplingWidthSet ι m)
    ⟨x, φ, bddAbove_linearSamplingError ι x φ, rfl⟩

/-- If a linear sampling scheme `(x, φ)` achieves error at most `r` on the unit ball, then
`PaperLib.Metric.linearSamplingWidth ι m ≤ r`. -/
theorem linearSamplingWidth_le_of_forall_le (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ}
    (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {r : ℝ}
    (h : ∀ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖ι f - φ (fun i ↦ ι f (x i))‖ ≤ r) :
    linearSamplingWidth ι m ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0 (_root_.Metric.mem_closedBall_self zero_le_one))
  refine (linearSamplingWidth_le ι x φ).trans (Real.sSup_le ?_ hr)
  rintro _ ⟨f, hf, rfl⟩; exact h f hf

/-- Lower-bound characterization of `PaperLib.Metric.linearSamplingWidth ι m` when `D` is
nonempty. -/
theorem le_linearSamplingWidth_iff [Nonempty D] (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ)
    {r : ℝ} :
    r ≤ linearSamplingWidth ι m ↔
      ∀ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
        r ≤ sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) := by
  have hne : { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
      BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) =
        r }.Nonempty :=
    let x : Fin m → D := fun _ ↦ Classical.arbitrary D
    ⟨_, x, 0, bddAbove_linearSamplingError ι x 0, rfl⟩
  rw [linearSamplingWidth_def, le_csInf_iff (bddBelow_linearSamplingWidthSet ι m) hne]
  exact ⟨fun h x φ ↦ h _ ⟨x, φ, bddAbove_linearSamplingError ι x φ, rfl⟩,
    by rintro h _ ⟨x, φ, -, rfl⟩; exact h x φ⟩

/-- When the domain `D` is empty, `lp (fun _ : D ↦ 𝕜) ∞` is trivial and
`PaperLib.Metric.linearSamplingWidth ι m = 0`. -/
@[simp, grind =]
theorem linearSamplingWidth_eq_zero_of_isEmpty [IsEmpty D]
    (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) : linearSamplingWidth ι m = 0 := by
  cases m with
  | zero =>
    refine le_antisymm ?_ (linearSamplingWidth_nonneg ι 0)
    exact linearSamplingWidth_le_of_forall_le ι Fin.elim0 0 fun f _ ↦ by
      simp [Subsingleton.elim (ι f) 0]
  | succ m =>
    have hempty : { r : ℝ | ∃ (x : Fin (m + 1) → D)
        (φ : (Fin (m + 1) → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
        BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) =
          r } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun x ↦ isEmptyElim (x 0)
    rw [linearSamplingWidth_def, hempty, Real.sInf_empty]

/-- Linear sampling width is antitone (nonincreasing) in the number of samples `m`. -/
theorem linearSamplingWidth_antitone (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    Antitone (linearSamplingWidth ι) := by
  intro m n hmn
  rcases isEmpty_or_nonempty D with hD | hD
  · simp
  refine (le_linearSamplingWidth_iff ι m).mpr fun x φ ↦ ?_
  let x' : Fin n → D := fun j ↦ if hj : j.1 < m then x ⟨j.1, hj⟩ else Classical.arbitrary D
  let proj : (Fin n → 𝕜) →ₗ[𝕜] (Fin m → 𝕜) :=
    { toFun := fun y i ↦ y (Fin.castLE hmn i), map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : ∀ f : F, (φ.comp proj) (fun j ↦ ι f (x' j)) = φ (fun i ↦ ι f (x i)) := fun f ↦ by
    change φ (proj (fun j ↦ ι f (x' j))) = φ (fun i ↦ ι f (x i))
    congr 1; funext i; simp [proj, x', i.isLt]
  refine (linearSamplingWidth_le ι x' (φ.comp proj)).trans_eq ?_
  simp only [hcomp]

/-- Linear sampling width is bounded above by the operator norm `‖ι‖`. -/
theorem linearSamplingWidth_le_norm (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    linearSamplingWidth ι m ≤ ‖ι‖ := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [norm_nonneg]
  refine (linearSamplingWidth_le ι (fun _ ↦ Classical.arbitrary D) 0).trans_eq ?_
  simpa using ι.sSup_unitClosedBall_eq_norm

/-- The $0$-sample linear sampling width equals the operator norm `‖ι‖`. -/
@[simp, grind =]
theorem linearSamplingWidth_zero (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    linearSamplingWidth ι 0 = ‖ι‖ := by
  refine le_antisymm (linearSamplingWidth_le_norm ι 0) ?_
  have hne : { r : ℝ | ∃ (x : Fin 0 → D) (φ : (Fin 0 → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
      BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) =
        r }.Nonempty :=
    ⟨‖ι‖, Fin.elim0, 0, bddAbove_linearSamplingError ι Fin.elim0 0, by
      simpa using ι.sSup_unitClosedBall_eq_norm⟩
  rw [linearSamplingWidth_def, le_csInf_iff (bddBelow_linearSamplingWidthSet ι 0) hne]
  rintro _ ⟨x, φ, -, rfl⟩
  have hzero : ∀ f : F, (fun i : Fin 0 ↦ ι f (x i)) = 0 := fun f ↦ Subsingleton.elim _ _
  have heq : (fun f : F ↦ ‖ι f - φ (fun i : Fin 0 ↦ ι f (x i))‖) = fun f : F ↦ ‖ι f‖ := by
    ext f; rw [hzero f, map_zero, sub_zero]
  rw [heq, ι.sSup_unitClosedBall_eq_norm]

end LinearSampling

section GeneralOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The $n$-th Gelfand width $c_n$ of a bounded linear map `ι : F →L[𝕜] E`: the infimum over all
bounded linear information maps `N : F →L[𝕜] (Fin n → 𝕜)` and arbitrary recovery maps
`φ : (Fin n → 𝕜) → E` of the worst-case error on `Metric.closedBall (0 : F) 1`. -/
@[expose] noncomputable def gelfandWidth (ι : F →L[𝕜] E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
    BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) ∧
    sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) = r }

/-- Definitional formula for `PaperLib.Metric.gelfandWidth`. -/
theorem gelfandWidth_def (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n =
      sInf { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
        BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) = r } :=
  rfl

private lemma bddBelow_gelfandWidthSet (ι : F →L[𝕜] E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
      BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) = r } :=
  ⟨0, by
    rintro _ ⟨_, _, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

private lemma nonempty_gelfandWidthSet (ι : F →L[𝕜] E) (n : ℕ) :
    { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
      BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) = r }.Nonempty :=
  ⟨‖ι‖, 0, 0, by simpa using bddAbove_clm_closedBall ι, by
    simpa using ι.sSup_unitClosedBall_eq_norm⟩

/-- The Gelfand $n$-width is always nonnegative. -/
theorem gelfandWidth_nonneg (ι : F →L[𝕜] E) (n : ℕ) : 0 ≤ gelfandWidth ι n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨_, _, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

/-- Any bounded-error information-recovery pair `(N, φ)` bounds `PaperLib.Metric.gelfandWidth ι n`
from above. -/
theorem gelfandWidth_le (ι : F →L[𝕜] E) {n : ℕ}
    (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E)
    (hbdd : BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1)) :
    gelfandWidth ι n ≤ sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) :=
  csInf_le (bddBelow_gelfandWidthSet ι n) ⟨N, φ, hbdd, rfl⟩

/-- If `(N, φ)` achieves error at most `r` on the closed unit ball of `F`, then
`PaperLib.Metric.gelfandWidth ι n ≤ r`. -/
theorem gelfandWidth_le_of_forall_le (ι : F →L[𝕜] E) {n : ℕ}
    (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E) {r : ℝ}
    (h : ∀ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ ≤ r) :
    gelfandWidth ι n ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0 (_root_.Metric.mem_closedBall_self zero_le_one))
  exact (gelfandWidth_le ι N φ ⟨r, by rintro _ ⟨f, hf, rfl⟩; exact h f hf⟩).trans
    (Real.sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact h f hf) hr)

/-- Lower-bound characterization of `PaperLib.Metric.gelfandWidth ι n`. -/
theorem le_gelfandWidth_iff (ι : F →L[𝕜] E) (n : ℕ) {r : ℝ} :
    r ≤ gelfandWidth ι n ↔
      ∀ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
        BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) →
          r ≤ sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) := by
  rw [gelfandWidth_def, le_csInf_iff (bddBelow_gelfandWidthSet ι n) (nonempty_gelfandWidthSet ι n)]
  exact ⟨fun h N φ hbdd ↦ h _ ⟨N, φ, hbdd, rfl⟩, by rintro h _ ⟨N, φ, hbdd, rfl⟩; exact h N φ hbdd⟩

/-- Gelfand width is antitone (nonincreasing) in `n`. -/
theorem gelfandWidth_antitone (ι : F →L[𝕜] E) : Antitone (gelfandWidth ι) := by
  intro m n hmn
  refine (le_gelfandWidth_iff ι m).mpr fun N φ hbdd ↦ ?_
  let pad : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y j ↦ if hj : j.1 < m then y ⟨j.1, hj⟩ else 0
        map_add' := fun _ _ ↦ by ext j; by_cases hj : j.1 < m <;> simp [hj]
        map_smul' := fun _ _ ↦ by ext j; by_cases hj : j.1 < m <;> simp [hj] }
  let φ' : (Fin n → 𝕜) → E := fun y ↦ φ (fun i ↦ y (Fin.castLE hmn i))
  have hcomp : ∀ f : F, φ' ((pad ∘L N) f) = φ (N f) := fun f ↦ by
    dsimp [φ', pad]; congr 1; ext i; simp [i.isLt]
  have hbdd' :
      BddAbove ((fun f : F ↦ ‖ι f - φ' ((pad ∘L N) f)‖) '' _root_.Metric.closedBall 0 1) := by
    simp only [hcomp]; exact hbdd
  refine (gelfandWidth_le ι (pad ∘L N) φ' hbdd').trans_eq ?_
  simp only [hcomp]

/-- Gelfand width is bounded above by the operator norm `‖ι‖`. -/
theorem gelfandWidth_le_norm (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n ≤ ‖ι‖ := by
  have hbdd : BddAbove ((fun f : F ↦ ‖ι f - (0 : (Fin n → 𝕜) → E)
      ((0 : F →L[𝕜] (Fin n → 𝕜)) f)‖) '' _root_.Metric.closedBall 0 1) := by
    simpa using bddAbove_clm_closedBall ι
  simpa using (gelfandWidth_le ι 0 0 hbdd).trans_eq (by simpa using ι.sSup_unitClosedBall_eq_norm)

/-- Gelfand $m$-width never exceeds linear sampling $m$-width. -/
theorem gelfandWidth_le_linearSamplingWidth {D : Type*}
    (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    gelfandWidth ι m ≤ linearSamplingWidth ι m := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have hι : ι = 0 := ContinuousLinearMap.ext fun f ↦ Subsingleton.elim _ _
    have h0 : gelfandWidth ι m ≤ 0 := by simpa [hι] using gelfandWidth_le_norm ι m
    rwa [linearSamplingWidth_eq_zero_of_isEmpty]
  exact (le_linearSamplingWidth_iff ι m).mpr fun x φ ↦
    gelfandWidth_le ι (sampleEvalCLM ι x) φ (bddAbove_linearSamplingError ι x φ)

/-- The $n$-th approximation width $a_n$ of a bounded linear map `ι : F →L[𝕜] E`: the infimum of
the unit-ball uniform error over continuous linear operators `T : F →L[𝕜] E` of rank at most
`n`. -/
@[expose] noncomputable def approxWidth (ι : F →L[𝕜] E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
    BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
    sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r }

/-- Definitional formula for `PaperLib.Metric.approxWidth`. -/
theorem approxWidth_def (ι : F →L[𝕜] E) (n : ℕ) :
    approxWidth ι n =
      sInf { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
        BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r } :=
  rfl

private lemma bddBelow_approxWidthSet (ι : F →L[𝕜] E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
      BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r } :=
  ⟨0, by
    rintro _ ⟨_, -, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

private lemma nonempty_approxWidthSet (ι : F →L[𝕜] E) (n : ℕ) :
    { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
      BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r }.Nonempty :=
  ⟨‖ι‖, 0, by simp, by simpa using bddAbove_clm_closedBall ι, by
    simpa using ι.sSup_unitClosedBall_eq_norm⟩

/-- The approximation $n$-width is always nonnegative. -/
theorem approxWidth_nonneg (ι : F →L[𝕜] E) (n : ℕ) : 0 ≤ approxWidth ι n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨_, -, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

/-- Any bounded linear operator `T` of rank at most `n` bounds `PaperLib.Metric.approxWidth ι n`
by `‖ι - T‖`. -/
theorem approxWidth_le (ι : F →L[𝕜] E) {n : ℕ}
    {T : F →L[𝕜] E} (hT : T.rank ≤ n) :
    approxWidth ι n ≤ ‖ι - T‖ := by
  have heq : (fun f : F ↦ ‖ι f - T f‖) = fun f : F ↦ ‖(ι - T) f‖ := rfl
  refine (csInf_le (bddBelow_approxWidthSet ι n) ⟨T, hT, ?_, rfl⟩).trans_eq ?_
  · rw [heq]; exact bddAbove_clm_closedBall (ι - T)
  · rw [heq]; exact (ι - T).sSup_unitClosedBall_eq_norm

/-- Lower-bound characterization of `PaperLib.Metric.approxWidth ι n`. -/
theorem le_approxWidth_iff (ι : F →L[𝕜] E) (n : ℕ) {r : ℝ} :
    r ≤ approxWidth ι n ↔
      ∀ T : F →L[𝕜] E, T.rank ≤ n → r ≤ ‖ι - T‖ := by
  rw [approxWidth_def, le_csInf_iff (bddBelow_approxWidthSet ι n) (nonempty_approxWidthSet ι n)]
  constructor
  · intro h T hT
    have heq : (fun f : F ↦ ‖ι f - T f‖) = fun f : F ↦ ‖(ι - T) f‖ := rfl
    have hbdd : BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) := by
      rw [heq]; exact bddAbove_clm_closedBall (ι - T)
    exact (h _ ⟨T, hT, hbdd, rfl⟩).trans_eq (by rw [heq]; exact (ι - T).sSup_unitClosedBall_eq_norm)
  · rintro h _ ⟨T, hT, -, rfl⟩
    have heq : (fun f : F ↦ ‖ι f - T f‖) = fun f : F ↦ ‖(ι - T) f‖ := rfl
    rw [heq, (ι - T).sSup_unitClosedBall_eq_norm]
    exact h T hT

/-- The approximation $n$-width equals the $n$-th approximation number (singular value)
`(ι.singularValue n : ℝ)`. -/
theorem approxWidth_eq_singularValue (ι : F →L[𝕜] E) (n : ℕ) :
    approxWidth ι n = (ι.singularValue n : ℝ) := by
  refine le_antisymm ?_ ?_
  · let c : ℝ≥0 := ⟨approxWidth ι n, approxWidth_nonneg ι n⟩
    change (c : ℝ) ≤ (ι.singularValue n : ℝ)
    rw [NNReal.coe_le_coe, ContinuousLinearMap.le_singularValue_iff]
    exact fun T hT ↦ by exact_mod_cast approxWidth_le ι hT
  · refine (le_approxWidth_iff ι n).mpr fun T hT ↦ ?_
    exact_mod_cast ι.singularValue_le_nnnorm_sub hT

/-- Approximation width is antitone (nonincreasing) in `n`. -/
theorem approxWidth_antitone (ι : F →L[𝕜] E) : Antitone (approxWidth ι) := by
  intro m n hmn
  rw [approxWidth_eq_singularValue, approxWidth_eq_singularValue]
  exact_mod_cast ι.antitone_singularValue hmn

/-- Approximation width is bounded above by `‖ι‖`. -/
theorem approxWidth_le_norm (ι : F →L[𝕜] E) (n : ℕ) :
    approxWidth ι n ≤ ‖ι‖ := by
  rw [approxWidth_eq_singularValue]
  exact_mod_cast ι.singularValue_le_nnnorm n

/-- The $0$-th approximation width equals `‖ι‖`. -/
@[simp, grind =]
theorem approxWidth_zero (ι : F →L[𝕜] E) : approxWidth ι 0 = ‖ι‖ := by
  simp [approxWidth_eq_singularValue]

/-! ### 2. Gelfand Numbers, Gelfand Widths, and Hilbert-Domain Equivalence -/

/-- **General Gelfand fooling lower bound**: for any continuous linear operator `ι : F →L[𝕜] E`,
its operator Gelfand number `(ι.gelfandNumber n : ℝ)` is bounded above by
`PaperLib.Metric.gelfandWidth ι n`. -/
theorem gelfandNumber_le_gelfandWidth (ι : F →L[𝕜] E) (n : ℕ) :
    (ι.gelfandNumber n : ℝ) ≤ gelfandWidth ι n := by
  refine (le_gelfandWidth_iff ι n).mpr fun N φ hbdd ↦ ?_
  set r : ℝ := sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1)
  have hr_nonneg : 0 ≤ r :=
    Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
  let M : Submodule 𝕜 F := LinearMap.ker (N : F →ₗ[𝕜] (Fin n → 𝕜))
  have hM : Module.rank 𝕜 (F ⧸ M) ≤ n := by
    have hrank : Module.rank 𝕜 (LinearMap.range (N : F →ₗ[𝕜] (Fin n → 𝕜))) ≤ n :=
      (Submodule.rank_le _).trans (by rw [← Module.finrank_eq_rank, Module.finrank_fin_fun])
    have hle := (N : F →ₗ[𝕜] (Fin n → 𝕜)).quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr hrank)
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using hle
  have hgn : (ι.gelfandNumber n : ℝ) ≤ ‖ι ∘L M.subtypeL‖ := by
    exact_mod_cast ι.gelfandNumber_le hM
  refine hgn.trans (ContinuousLinearMap.opNorm_le_bound _ hr_nonneg fun ⟨f, hfM⟩ ↦ ?_)
  change ‖ι f‖ ≤ r * ‖f‖
  by_cases hf0 : f = 0
  · simp [hf0]
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  let u : F := ((‖f‖⁻¹ : ℝ) : 𝕜) • f
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hfnorm.le),
      inv_mul_cancel₀ hfnorm.ne']
  have hu_mem : u ∈ _root_.Metric.closedBall (0 : F) 1 := by
    rw [_root_.Metric.mem_closedBall, dist_zero_right, hu_norm]
  have hnegu_mem : -u ∈ _root_.Metric.closedBall (0 : F) 1 := by
    rw [_root_.Metric.mem_closedBall, dist_zero_right, norm_neg, hu_norm]
  have hNu : N u = 0 := M.smul_mem _ hfM
  have hplus : ‖ι u - φ 0‖ ≤ r := by simpa [hNu] using le_csSup hbdd ⟨u, hu_mem, rfl⟩
  have hminus : ‖-(ι u) - φ 0‖ ≤ r := by
    simpa [hNu, map_neg] using le_csSup hbdd ⟨-u, hnegu_mem, rfl⟩
  have hur : ‖ι u‖ ≤ r := norm_le_of_symmetric_fooling (𝕜 := 𝕜) (ι u) (φ 0) hplus hminus
  have hfu : ι f = (‖f‖ : 𝕜) • ι u := by
    dsimp [u]
    rw [← map_smul, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hfnorm.ne',
      RCLike.ofReal_one, one_smul]
  calc
    ‖ι f‖ = ‖(‖f‖ : 𝕜) • ι u‖ := by rw [hfu]
    _ = ‖f‖ * ‖ι u‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hfnorm.le]
    _ ≤ ‖f‖ * r := mul_le_mul_of_nonneg_left hur hfnorm.le
    _ = r * ‖f‖ := mul_comm _ _

/-- The $0$-th Gelfand width equals `‖ι‖`. -/
@[simp, grind =]
theorem gelfandWidth_zero (ι : F →L[𝕜] E) : gelfandWidth ι 0 = ‖ι‖ := by
  refine le_antisymm (gelfandWidth_le_norm ι 0) ?_
  simpa using gelfandNumber_le_gelfandWidth ι 0

/-- Gelfand $n$-width never exceeds approximation $n$-width. -/
theorem gelfandWidth_le_approxWidth (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n ≤ approxWidth ι n := by
  refine (le_approxWidth_iff ι n).mpr fun T hT ↦ ?_
  let R : Submodule 𝕜 E := LinearMap.range (T : F →ₗ[𝕜] E)
  have hR_rank : Module.rank 𝕜 R ≤ n := hT
  have hfin : FiniteDimensional 𝕜 R :=
    Module.rank_lt_aleph0_iff.mp (hR_rank.trans_lt Cardinal.natCast_lt_aleph0)
  have hd : Module.finrank 𝕜 R ≤ n := by rwa [← Module.finrank_eq_rank, Nat.cast_le] at hR_rank
  let eR : R ≃L[𝕜] (Fin (Module.finrank 𝕜 R) → 𝕜) := (Module.finBasis 𝕜 R).equivFunL
  let pad : (Fin (Module.finrank 𝕜 R) → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y j ↦ if hj : j.1 < Module.finrank 𝕜 R then y ⟨j.1, hj⟩ else 0
        map_add' := fun _ _ ↦ by ext j; by_cases hj : j.1 < Module.finrank 𝕜 R <;> simp [hj]
        map_smul' := fun _ _ ↦ by ext j; by_cases hj : j.1 < Module.finrank 𝕜 R <;> simp [hj] }
  let TR : F →L[𝕜] R :=
    T.codRestrict R (LinearMap.mem_range_self (T : F →ₗ[𝕜] E))
  let N : F →L[𝕜] (Fin n → 𝕜) := pad ∘L eR.toContinuousLinearMap ∘L TR
  let φ : (Fin n → 𝕜) → E := fun y ↦
    (eR.symm (fun i : Fin (Module.finrank 𝕜 R) ↦ y (Fin.castLE hd i)) : E)
  have hfac : ∀ f : F, φ (N f) = T f := fun f ↦ by
    have hvec : (fun i : Fin (Module.finrank 𝕜 R) ↦ N f (Fin.castLE hd i)) = eR (TR f) := by
      ext i; simp [N, pad, i.isLt]
    dsimp [φ]; rw [hvec, eR.symm_apply_apply]; rfl
  have heq : (fun f : F ↦ ‖ι f - φ (N f)‖) = fun f : F ↦ ‖(ι - T) f‖ := by
    ext f; rw [hfac]; rfl
  have hbdd : BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) := by
    rw [heq]; exact bddAbove_clm_closedBall (ι - T)
  refine (gelfandWidth_le ι N φ hbdd).trans_eq ?_
  rw [heq]; exact (ι - T).sSup_unitClosedBall_eq_norm

end GeneralOperators

end Widths

section HilbertWidths

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Hilbert-domain Gelfand and approximation width equivalence**: when `F` is a complete inner
product space over `ℝ` or `ℂ`,
`PaperLib.Metric.gelfandWidth ι n = PaperLib.Metric.approxWidth ι n`. -/
theorem gelfandWidth_eq_approxWidth (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n = approxWidth ι n := by
  refine le_antisymm (gelfandWidth_le_approxWidth ι n) ?_
  calc
    approxWidth ι n = (ι.singularValue n : ℝ) := approxWidth_eq_singularValue ι n
    _ = (ι.gelfandNumber n : ℝ) := by
      rw [ContinuousLinearMap.gelfandNumber_eq_singularValue ι n]
    _ ≤ gelfandWidth ι n := gelfandNumber_le_gelfandWidth ι n

/-- Over a complete inner product domain `F`, `PaperLib.Metric.gelfandWidth ι n` equals
`(ι.singularValue n : ℝ)`. -/
theorem gelfandWidth_eq_singularValue (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n = (ι.singularValue n : ℝ) :=
  (gelfandWidth_eq_approxWidth ι n).trans (approxWidth_eq_singularValue ι n)

end HilbertWidths

end Metric

/-! ### 3. Bounded Scalar RKHS Embedding, Kernel Translates, and Width Transference -/

namespace RKHS

section BoundedScalarRKHS

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {D : Type*} [_root_.RKHS 𝕜 H D 𝕜]

/-- The squared norm of the reproducing kernel section `RKHS.kerFun H x 1` equals the real part
of the diagonal kernel value `RKHS.kernel H x x 1`. -/
theorem norm_kerFun_one_sq (x : D) :
    ‖_root_.RKHS.kerFun H x 1‖ ^ 2 = RCLike.re (_root_.RKHS.kernel H x x 1) := by
  have h1 : ‖_root_.RKHS.kerFun H x 1‖ ^ 2 =
      RCLike.re ⟪_root_.RKHS.kerFun H x 1, _root_.RKHS.kerFun H x 1⟫_𝕜 := by
    rw [inner_self_eq_norm_sq]
  rw [h1, ← _root_.RKHS.kernel_inner H x x 1 1]
  simp [RCLike.inner_apply]

/-- The norm of `RKHS.kerFun H x 1` equals `√(RCLike.re (RKHS.kernel H x x 1))`. -/
theorem norm_kerFun_one_eq_sqrt_re (x : D) :
    ‖_root_.RKHS.kerFun H x 1‖ = √(RCLike.re (_root_.RKHS.kernel H x x 1)) := by
  rw [← norm_kerFun_one_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise reproducing evaluation bound `‖f x‖ ≤ ‖RKHS.kerFun H x 1‖ * ‖f‖`. -/
theorem norm_apply_le_norm_kerFun_one (f : H) (x : D) :
    ‖f x‖ ≤ ‖_root_.RKHS.kerFun H x 1‖ * ‖f‖ := by
  have hfx : f x = ⟪_root_.RKHS.kerFun H x 1, f⟫_𝕜 := by
    rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
  rw [hfx]; exact norm_inner_le_norm _ _

omit [CompleteSpace H] [_root_.RKHS 𝕜 H D 𝕜] in
private lemma unit_rescaled_norm_eval (w : H) (hw : w ≠ 0) :
    ‖((‖w‖⁻¹ : ℝ) : 𝕜) • w‖ = 1 ∧ ⟪w, ((‖w‖⁻¹ : ℝ) : 𝕜) • w⟫_𝕜 = ((‖w‖ : ℝ) : 𝕜) := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hwpos.le),
      inv_mul_cancel₀ hwpos.ne']
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, sq, ← mul_assoc, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hwpos.ne', RCLike.ofReal_one, one_mul]

private lemma orthogonal_projection_unit_witness (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    (z : D) (hw : Vᗮ.starProjection (_root_.RKHS.kerFun H z 1) ≠ 0) :
    let w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)
    let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    f ∈ Vᗮ ∧ ‖f‖ = 1 ∧ ‖f z‖ = ‖w‖ := by
  set w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)
  let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
  have hfV : f ∈ Vᗮ := Vᗮ.smul_mem _ (Submodule.starProjection_apply_mem Vᗮ _)
  obtain ⟨hf_norm, hwf⟩ := unit_rescaled_norm_eval (𝕜 := 𝕜) w hw
  have hfz : ‖f z‖ = ‖w‖ := by
    have h1 : f z = ⟪_root_.RKHS.kerFun H z 1, f⟫_𝕜 := by
      rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
    have h2 : ⟪_root_.RKHS.kerFun H z 1, f⟫_𝕜 = ⟪w, f⟫_𝕜 := by
      dsimp [w]
      conv_lhs =>
        rw [← Vᗮ.starProjection_eq_self_iff.mpr hfV,
          (Submodule.inner_starProjection_left_eq_right Vᗮ _ f).symm]
    rw [h1, h2, hwf, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg w)]
  exact ⟨hfV, hf_norm, hfz⟩

variable (𝕜 H) in
/-- A scalar reproducing kernel Hilbert space `H` over `D` has a *bounded kernel* if the norms
`‖RKHS.kerFun H x 1‖` of its reproducing kernel sections are uniformly bounded above on `D`. -/
@[expose] def IsBoundedKernel : Prop :=
  BddAbove (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖)

/-- Definitional characterization of `PaperLib.RKHS.IsBoundedKernel`. -/
theorem isBoundedKernel_def :
    IsBoundedKernel 𝕜 H ↔ BddAbove (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖) :=
  Iff.rfl

/-- A scalar RKHS has a bounded kernel if and only if there exists a uniform real bound
`C : ℝ` on `‖RKHS.kerFun H x 1‖`. -/
theorem isBoundedKernel_iff_exists_norm_le :
    IsBoundedKernel 𝕜 H ↔ ∃ C : ℝ, ∀ x : D, ‖_root_.RKHS.kerFun H x 1‖ ≤ C :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩⟩

/-- A scalar RKHS has a bounded kernel if and only if `√(RCLike.re (RKHS.kernel H x x 1))` is
bounded above on `D`. -/
theorem isBoundedKernel_iff_bddAbove_sqrt_re :
    IsBoundedKernel 𝕜 H ↔
      BddAbove (Set.range fun x : D ↦ √(RCLike.re (_root_.RKHS.kernel H x x 1))) := by
  simp_rw [isBoundedKernel_def, norm_kerFun_one_eq_sqrt_re]

variable (𝕜 H) in
/-- The canonical continuous linear evaluation embedding `H →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞` of a
bounded scalar RKHS `H`. -/
@[expose] noncomputable def toLpInftyCLM (hK : IsBoundedKernel 𝕜 H) :
    H →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
  let R : ℝ := max 0 (sSup (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖))
  have hR0 : 0 ≤ R := le_max_left _ _
  have hker : ∀ x : D, ‖_root_.RKHS.kerFun H x 1‖ ≤ R := fun x ↦
    (le_csSup hK ⟨x, rfl⟩).trans (le_max_right _ _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ f x, memℓp_infty ⟨R * ‖f‖, by
        rintro _ ⟨x, rfl⟩
        exact (norm_apply_le_norm_kerFun_one f x).trans
          (mul_le_mul_of_nonneg_right (hker x) (norm_nonneg f))⟩⟩
      map_add' := fun f g ↦ lp.ext (funext fun x ↦ by
        change (f + g) x = f x + g x
        simp)
      map_smul' := fun c f ↦ lp.ext (funext fun x ↦ by
        change (c • f) x = c * f x
        simp) }
    R fun f ↦ lp.norm_le_of_forall_le (mul_nonneg hR0 (norm_nonneg f)) fun x ↦
      (norm_apply_le_norm_kerFun_one f x).trans
        (mul_le_mul_of_nonneg_right (hker x) (norm_nonneg f))

/-- Pointwise evaluation of `PaperLib.RKHS.toLpInftyCLM`. -/
@[simp, grind =]
theorem toLpInftyCLM_apply (hK : IsBoundedKernel 𝕜 H) (f : H) (x : D) :
    toLpInftyCLM 𝕜 H hK f x = f x :=
  rfl

/-- The evaluation embedding `PaperLib.RKHS.toLpInftyCLM` is injective. -/
theorem injective_toLpInftyCLM (hK : IsBoundedKernel 𝕜 H) :
    Function.Injective (toLpInftyCLM 𝕜 H hK) := by
  intro f g hfg
  refine _root_.RKHS.ext fun x ↦ ?_
  have hx := congrArg (fun u : lp (fun _ : D ↦ 𝕜) ∞ ↦ u x) hfg
  simpa only [toLpInftyCLM_apply] using hx

/-- Any nonnegative uniform bound on `‖RKHS.kerFun H x 1‖` bounds
`‖PaperLib.RKHS.toLpInftyCLM 𝕜 H hK‖`. -/
theorem norm_toLpInftyCLM_le (hK : IsBoundedKernel 𝕜 H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : D, ‖_root_.RKHS.kerFun H x 1‖ ≤ C) : ‖toLpInftyCLM 𝕜 H hK‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦
    lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg f)) fun x ↦ ?_
  rw [toLpInftyCLM_apply]
  exact (norm_apply_le_norm_kerFun_one f x).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg f))

/-- The operator norm `‖PaperLib.RKHS.toLpInftyCLM 𝕜 H hK‖` equals the kernel radius
`sSup (Set.range fun x : D ↦ ‖RKHS.kerFun H x 1‖)`. -/
theorem norm_toLpInftyCLM_eq (hK : IsBoundedKernel 𝕜 H) :
    ‖toLpInftyCLM 𝕜 H hK‖ = sSup (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖) := by
  refine le_antisymm ?_ ?_
  · refine norm_toLpInftyCLM_le hK (Real.sSup_nonneg ?_) fun x ↦ le_csSup hK ⟨x, rfl⟩
    rintro _ ⟨x, rfl⟩; exact norm_nonneg _
  · refine Real.sSup_le ?_ (norm_nonneg _)
    rintro _ ⟨x, rfl⟩
    by_cases hx : _root_.RKHS.kerFun H x 1 = 0
    · simp [hx]
    let f : H := ((‖_root_.RKHS.kerFun H x 1‖⁻¹ : ℝ) : 𝕜) • _root_.RKHS.kerFun H x 1
    obtain ⟨hf_norm, hinner⟩ := unit_rescaled_norm_eval (𝕜 := 𝕜) (_root_.RKHS.kerFun H x 1) hx
    have hfx : ‖f x‖ = ‖_root_.RKHS.kerFun H x 1‖ := by
      have hval : f x = ⟪_root_.RKHS.kerFun H x 1, f⟫_𝕜 := by
        rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
      rw [hval, hinner, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    calc
      ‖_root_.RKHS.kerFun H x 1‖ = ‖toLpInftyCLM 𝕜 H hK f x‖ := by
        rw [toLpInftyCLM_apply, hfx]
      _ ≤ ‖toLpInftyCLM 𝕜 H hK f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ x
      _ ≤ ‖toLpInftyCLM 𝕜 H hK‖ * ‖f‖ := (toLpInftyCLM 𝕜 H hK).le_opNorm f
      _ = ‖toLpInftyCLM 𝕜 H hK‖ := by rw [hf_norm, mul_one]

variable (𝕜 H) in
/-- The kernel translate dictionary `{ RKHS.kerFun H x 1 | x ∈ D } ⊆ H`. -/
@[expose] noncomputable def kernelTranslateSet : Set H :=
  Set.range fun x : D ↦ _root_.RKHS.kerFun H x 1

/-- Definitional formula for `PaperLib.RKHS.kernelTranslateSet`. -/
theorem kernelTranslateSet_def :
    kernelTranslateSet 𝕜 H = Set.range fun x : D ↦ _root_.RKHS.kerFun H x 1 := rfl

/-- Membership characterization for `PaperLib.RKHS.kernelTranslateSet`. -/
theorem mem_kernelTranslateSet_iff {v : H} :
    v ∈ kernelTranslateSet 𝕜 H ↔ ∃ x : D, _root_.RKHS.kerFun H x 1 = v := Iff.rfl

/-- When `D` is nonempty, `PaperLib.RKHS.kernelTranslateSet 𝕜 H` is nonempty. -/
theorem nonempty_kernelTranslateSet [Nonempty D] : (kernelTranslateSet 𝕜 H).Nonempty :=
  Set.range_nonempty _

/-- When `H` has a bounded kernel, `PaperLib.RKHS.kernelTranslateSet 𝕜 H` is bounded in `H`. -/
theorem isBounded_kernelTranslateSet (hK : IsBoundedKernel 𝕜 H) :
    Bornology.IsBounded (kernelTranslateSet 𝕜 H) := by
  obtain ⟨C, hC⟩ := isBoundedKernel_iff_exists_norm_le.mp hK
  refine (_root_.Metric.isBounded_closedBall (x := (0 : H)) (r := C)).subset ?_
  rintro _ ⟨x, rfl⟩
  simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hC x

variable (𝕜 H) in
/-- The finite-dimensional subspace spanned by the kernel translates at nodes `X : Finset D`. -/
@[expose] noncomputable def nodalSpan (X : Finset D) : Submodule 𝕜 H :=
  Submodule.span 𝕜 ((fun x ↦ _root_.RKHS.kerFun H x 1) '' (X : Set D))

/-- Definitional formula for `PaperLib.RKHS.nodalSpan`. -/
theorem nodalSpan_def (X : Finset D) :
    nodalSpan 𝕜 H X = Submodule.span 𝕜 ((fun x ↦ _root_.RKHS.kerFun H x 1) '' (X : Set D)) := rfl

/-- Every nodal kernel translate `RKHS.kerFun H x 1` (`x ∈ X`) lies in
`PaperLib.RKHS.nodalSpan 𝕜 H X`. -/
theorem kerFun_mem_nodalSpan {X : Finset D} {x : D} (hx : x ∈ X) :
    _root_.RKHS.kerFun H x 1 ∈ nodalSpan 𝕜 H X :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- `PaperLib.RKHS.nodalSpan 𝕜 H X` is finite-dimensional for every finite node set
`X : Finset D`. -/
theorem finiteDimensional_nodalSpan (X : Finset D) : FiniteDimensional 𝕜 (nodalSpan 𝕜 H X) :=
  FiniteDimensional.span_of_finite 𝕜 (X.finite_toSet.image _)

/-- The rank of `PaperLib.RKHS.nodalSpan 𝕜 H X` is at most `X.card`. -/
theorem rank_nodalSpan_le (X : Finset D) : Module.rank 𝕜 (nodalSpan 𝕜 H X) ≤ X.card := by
  have hfin : FiniteDimensional 𝕜 (nodalSpan 𝕜 H X) := finiteDimensional_nodalSpan X
  rw [← Module.finrank_eq_rank, Nat.cast_le, nodalSpan_def]
  have hrange : (fun x ↦ _root_.RKHS.kerFun H x 1) '' (X : Set D) =
      Set.range (fun x : X ↦ _root_.RKHS.kerFun H x.1 1) := by
    ext v; simp
  rw [hrange]
  exact (finrank_range_le_card (fun x : X ↦ _root_.RKHS.kerFun H x.1 1)).trans_eq
    (Fintype.card_coe X)

variable (𝕜 H) in
/-- The kernel interpolation power function at `x : D` relative to finite node set `X : Finset D`:
`Metric.infDist (RKHS.kerFun H x 1) (nodalSpan 𝕜 H X : Set H)`. -/
@[expose] noncomputable def powerFun (X : Finset D) (x : D) : ℝ :=
  _root_.Metric.infDist (_root_.RKHS.kerFun H x 1) (nodalSpan 𝕜 H X : Set H)

/-- Definitional formula for `PaperLib.RKHS.powerFun`. -/
theorem powerFun_def (X : Finset D) (x : D) :
    powerFun 𝕜 H X x =
      _root_.Metric.infDist (_root_.RKHS.kerFun H x 1) (nodalSpan 𝕜 H X : Set H) := rfl

/-- The kernel power function is everywhere nonnegative. -/
theorem powerFun_nonneg (X : Finset D) (x : D) : 0 ≤ powerFun 𝕜 H X x :=
  _root_.Metric.infDist_nonneg

/-- The kernel power function vanishes at every interpolation node `x ∈ X`. -/
@[simp, grind =]
theorem powerFun_apply_mem {X : Finset D} {x : D} (hx : x ∈ X) : powerFun 𝕜 H X x = 0 :=
  _root_.Metric.infDist_zero_of_mem (kerFun_mem_nodalSpan hx)

/-- Orthogonal-projection norm formula for `PaperLib.RKHS.powerFun`. -/
theorem powerFun_eq_norm_orthogonal_starProjection (X : Finset D) (x : D) :
    powerFun 𝕜 H X x = ‖(nodalSpan 𝕜 H X)ᗮ.starProjection (_root_.RKHS.kerFun H x 1)‖ := by
  have : FiniteDimensional 𝕜 (nodalSpan 𝕜 H X) := finiteDimensional_nodalSpan X
  exact _root_.Metric.infDist_eq_norm_orthogonal_starProjection
    (nodalSpan 𝕜 H X) (_root_.RKHS.kerFun H x 1)

/-- `PaperLib.RKHS.powerFun 𝕜 H X x` is bounded above by `‖RKHS.kerFun H x 1‖`. -/
theorem powerFun_le_norm (X : Finset D) (x : D) :
    powerFun 𝕜 H X x ≤ ‖_root_.RKHS.kerFun H x 1‖ := by
  simpa [powerFun_def, dist_zero_right] using
    _root_.Metric.infDist_le_dist_of_mem
      ((nodalSpan 𝕜 H X).zero_mem : (0 : H) ∈ (nodalSpan 𝕜 H X : Set H))

/-- For a bounded kernel, `Set.range (powerFun 𝕜 H X)` is bounded above for every
`X : Finset D`. -/
theorem bddAbove_range_powerFun (hK : IsBoundedKernel 𝕜 H) (X : Finset D) :
    BddAbove (Set.range (powerFun 𝕜 H X)) := by
  obtain ⟨C, hC⟩ := isBoundedKernel_iff_exists_norm_le.mp hK
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (powerFun_le_norm X x).trans (hC x)⟩

/-- The supremum of `PaperLib.RKHS.powerFun 𝕜 H X` over `D` equals `Metric.worstApproxError` of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` by `PaperLib.RKHS.nodalSpan 𝕜 H X`. -/
theorem sSup_range_powerFun_eq_worstApproxError (X : Finset D) :
    sSup (Set.range (powerFun 𝕜 H X)) =
      _root_.Metric.worstApproxError (kernelTranslateSet 𝕜 H) (nodalSpan 𝕜 H X) := by
  rw [_root_.Metric.worstApproxError_def]
  congr 1; ext r; simp [powerFun_def, kernelTranslateSet_def]

end BoundedScalarRKHS

/-! ### 4. RKHS Width Transference Identities -/

section Transference

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {D : Type*} [_root_.RKHS 𝕜 H D 𝕜]

/-- For any subspace `V ≤ H` admitting an orthogonal projection, the operator norm of
`PaperLib.RKHS.toLpInftyCLM 𝕜 H hK` restricted to `Vᗮ` equals `Metric.worstApproxError` of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` by `V`. -/
theorem norm_toLpInftyCLM_comp_orthogonal_subtypeL (hK : IsBoundedKernel 𝕜 H)
    (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    ‖(toLpInftyCLM 𝕜 H hK) ∘L Vᗮ.subtypeL‖ =
      _root_.Metric.worstApproxError (kernelTranslateSet 𝕜 H) V := by
  have hbdd :=
    _root_.Metric.bddAbove_image_infDist_of_isBounded (isBounded_kernelTranslateSet hK) V
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (_root_.Metric.worstApproxError_nonneg _ _)
      fun ⟨f, hfV⟩ ↦ lp.norm_le_of_forall_le
        (mul_nonneg (_root_.Metric.worstApproxError_nonneg _ _) (norm_nonneg f)) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, toLpInftyCLM_apply]
    have hfx : f x = ⟪Vᗮ.starProjection (_root_.RKHS.kerFun H x 1), f⟫_𝕜 := by
      have h1 : f x = ⟪_root_.RKHS.kerFun H x 1, f⟫_𝕜 := by
        rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
      conv_lhs =>
        rw [h1, ← Vᗮ.starProjection_eq_self_iff.mpr hfV,
          (Submodule.inner_starProjection_left_eq_right Vᗮ _ f).symm]
    rw [hfx]
    calc
      ‖⟪Vᗮ.starProjection (_root_.RKHS.kerFun H x 1), f⟫_𝕜‖
          ≤ ‖Vᗮ.starProjection (_root_.RKHS.kerFun H x 1)‖ * ‖f‖ := norm_inner_le_norm _ _
      _ = _root_.Metric.infDist (_root_.RKHS.kerFun H x 1) (V : Set H) * ‖f‖ := by
        rw [_root_.Metric.infDist_eq_norm_orthogonal_starProjection V]
      _ ≤ _root_.Metric.worstApproxError (kernelTranslateSet 𝕜 H) V * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          (_root_.Metric.infDist_le_worstApproxError hbdd ⟨x, rfl⟩) (norm_nonneg f)
  · refine _root_.Metric.worstApproxError_le (norm_nonneg _) ?_
    rintro _ ⟨x, rfl⟩
    rw [_root_.Metric.infDist_eq_norm_orthogonal_starProjection V]
    set w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H x 1)
    by_cases hw : w = 0
    · simp [hw]
    obtain ⟨hfV, hf_norm, hfx⟩ := orthogonal_projection_unit_witness V x hw
    let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    calc
      ‖w‖ = ‖((toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL) ⟨f, hfV⟩) x‖ := by
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, toLpInftyCLM_apply, hfx]
      _ ≤ ‖(toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL) ⟨f, hfV⟩‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero _ x
      _ ≤ ‖toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL‖ * ‖f‖ :=
        (toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL).le_opNorm ⟨f, hfV⟩
      _ = ‖toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL‖ := by rw [hf_norm, mul_one]

/-- **RKHS approximation-width transference**: the approximation $n$-width of
`PaperLib.RKHS.toLpInftyCLM 𝕜 H hK` equals the Kolmogorov $n$-width of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem approxWidth_toLpInftyCLM_eq_kolmogorovWidth (hK : IsBoundedKernel 𝕜 H) (n : ℕ) :
    Metric.approxWidth (toLpInftyCLM 𝕜 H hK) n =
      _root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n := by
  rw [Metric.approxWidth_eq_singularValue]
  refine le_antisymm ?_ ?_
  · refine (_root_.Metric.le_kolmogorovWidth_iff
      (isBounded_kernelTranslateSet hK)).mpr fun V hV ↦ ?_
    have : FiniteDimensional 𝕜 V :=
      Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
    rw [← norm_toLpInftyCLM_comp_orthogonal_subtypeL hK V]
    exact_mod_cast (toLpInftyCLM 𝕜 H hK).singularValue_le_nnnorm_comp_orthogonal hV
  · rw [ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal]
    have : Nonempty {V : Submodule 𝕜 H // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
    let c : ℝ≥0 := ⟨_root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n,
      _root_.Metric.kolmogorovWidth_nonneg 𝕜 _ n⟩
    change (c : ℝ) ≤ ((⨅ V : {V : Submodule 𝕜 H // Module.rank 𝕜 V ≤ n},
      ‖(toLpInftyCLM 𝕜 H hK) ∘L V.1ᗮ.subtypeL‖₊ : ℝ≥0) : ℝ)
    rw [NNReal.coe_le_coe]
    refine le_ciInf fun V ↦ ?_
    have : FiniteDimensional 𝕜 V.1 :=
      Module.rank_lt_aleph0_iff.mp (V.2.trans_lt Cardinal.natCast_lt_aleph0)
    change _root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n ≤
      ‖(toLpInftyCLM 𝕜 H hK) ∘L V.1ᗮ.subtypeL‖
    rw [norm_toLpInftyCLM_comp_orthogonal_subtypeL hK V.1]
    exact _root_.Metric.kolmogorovWidth_le_worstApproxError V.2
      (_root_.Metric.bddAbove_image_infDist_of_isBounded (isBounded_kernelTranslateSet hK) V.1)

/-- **RKHS Gelfand-width transference**: the Gelfand $n$-width of
`PaperLib.RKHS.toLpInftyCLM 𝕜 H hK` equals the Kolmogorov $n$-width of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem gelfandWidth_toLpInftyCLM_eq_kolmogorovWidth (hK : IsBoundedKernel 𝕜 H) (n : ℕ) :
    Metric.gelfandWidth (toLpInftyCLM 𝕜 H hK) n =
      _root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n :=
  (Metric.gelfandWidth_eq_approxWidth (toLpInftyCLM 𝕜 H hK) n).trans
    (approxWidth_toLpInftyCLM_eq_kolmogorovWidth hK n)

/-- **Kernel-power upper bound on linear sampling width**: every finite node set `X : Finset D`
with `X.card ≤ m` bounds `PaperLib.Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m` by
`sSup (Set.range (powerFun 𝕜 H X))`. -/
theorem linearSamplingWidth_toLpInftyCLM_le_sSup_powerFun (hK : IsBoundedKernel 𝕜 H)
    {m : ℕ} {X : Finset D} (hX : X.card ≤ m) :
    Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m ≤ sSup (Set.range (powerFun 𝕜 H X)) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · rw [Metric.linearSamplingWidth_eq_zero_of_isEmpty]
    exact Real.sSup_nonneg <| by rintro _ ⟨x, rfl⟩; exact powerFun_nonneg X x
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · refine Metric.linearSamplingWidth_le_of_forall_le
      (toLpInftyCLM 𝕜 H hK) (fun _ ↦ Classical.arbitrary D) 0 fun f hf ↦ ?_
    have hf1 : ‖f‖ ≤ 1 := by simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hf
    refine lp.norm_le_of_forall_le (Real.sSup_nonneg (by
      rintro _ ⟨z, rfl⟩; exact powerFun_nonneg ∅ z)) fun z ↦ ?_
    rw [LinearMap.zero_apply, sub_zero, toLpInftyCLM_apply]
    have hpow : ‖_root_.RKHS.kerFun H z 1‖ = powerFun 𝕜 H ∅ z := by
      simp [powerFun_def, nodalSpan_def, _root_.Metric.infDist_singleton, dist_zero_right]
    calc
      ‖f z‖ ≤ ‖_root_.RKHS.kerFun H z 1‖ * ‖f‖ := norm_apply_le_norm_kerFun_one f z
      _ ≤ ‖_root_.RKHS.kerFun H z 1‖ * 1 := mul_le_mul_of_nonneg_left hf1 (norm_nonneg _)
      _ = powerFun 𝕜 H ∅ z := by rw [mul_one, hpow]
      _ ≤ sSup (Set.range (powerFun 𝕜 H ∅)) := le_csSup (bddAbove_range_powerFun hK ∅) ⟨z, rfl⟩
  · obtain ⟨x₀, hx₀⟩ := hXne
    let e : Fin X.card ≃ X := X.equivFin.symm
    let x : Fin m → D := fun i ↦ if hi : i.1 < X.card then (e ⟨i.1, hi⟩).1 else x₀
    have hrange : Set.range x = (X : Set D) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; by_cases hi : i.1 < X.card <;> simp [x, hi, hx₀]
      · intro hz; let j : Fin X.card := e.symm ⟨z, hz⟩
        exact ⟨⟨j.1, j.2.trans_le hX⟩, by simp [x, j.2, j]⟩
    let V : Submodule 𝕜 H := nodalSpan 𝕜 H X
    have : FiniteDimensional 𝕜 V := finiteDimensional_nodalSpan X
    let E : V →ₗ[𝕜] (Fin m → 𝕜) :=
      { toFun := fun v i ↦ v.1 (x i), map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
    have hE_ker : LinearMap.ker E = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ hvE
      have hv_orth : v ∈ Vᗮ := by
        rw [V.mem_orthogonal]; intro u hu
        dsimp [V] at hu
        rw [nodalSpan_def] at hu
        induction hu using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨d, hd, rfl⟩ := hy
          obtain ⟨i, rfl⟩ := (hrange ▸ hd : d ∈ Set.range x)
          rw [_root_.RKHS.kerFun_inner, show v (x i) = 0 from congrFun hvE i]; simp
        | zero => simp
        | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
      have hv_bot : v ∈ V ⊓ Vᗮ := ⟨hv, hv_orth⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hv_bot
      exact Subtype.ext hv_bot
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE_ker
    let φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
      (toLpInftyCLM 𝕜 H hK).toLinearMap.comp (V.subtype.comp L)
    refine Metric.linearSamplingWidth_le_of_forall_le (toLpInftyCLM 𝕜 H hK) x φ fun f hf ↦ ?_
    have hf1 : ‖f‖ ≤ 1 := by simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hf
    have hproj_eq : L (fun i ↦ f (x i)) = V.orthogonalProjectionOnto f := by
      have hEv : E (V.orthogonalProjectionOnto f) = fun i ↦ f (x i) := by
        ext i
        change (V.orthogonalProjectionOnto f : H) (x i) = f (x i)
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        have hxi : _root_.RKHS.kerFun H (x i) 1 ∈ V :=
          kerFun_mem_nodalSpan (Finset.mem_coe.mp (hrange ▸ ⟨i, rfl⟩))
        have horth := (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal f) _ hxi
        rw [_root_.RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one,
          _root_.RKHS.coe_sub, Pi.sub_apply, sub_eq_zero] at horth
        exact horth.symm
      rw [← hEv]; exact LinearMap.congr_fun hL (V.orthogonalProjectionOnto f)
    have hφ_eq : φ (fun i ↦ (toLpInftyCLM 𝕜 H hK f) (x i)) =
        toLpInftyCLM 𝕜 H hK (V.starProjection f) := by
      dsimp [φ]; rw [hproj_eq]; rfl
    refine lp.norm_le_of_forall_le (Real.sSup_nonneg (by
      rintro _ ⟨z, rfl⟩; exact powerFun_nonneg X z)) fun z ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, hφ_eq, toLpInftyCLM_apply, toLpInftyCLM_apply]
    have hdiff : f z - (V.starProjection f) z =
        ⟪Vᗮ.starProjection (_root_.RKHS.kerFun H z 1), f - V.starProjection f⟫_𝕜 := by
      have h1 : f z - (V.starProjection f) z =
          ⟪_root_.RKHS.kerFun H z 1, f - V.starProjection f⟫_𝕜 := by
        rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
      conv_lhs =>
        rw [h1, ← Vᗮ.starProjection_eq_self_iff.mpr (V.sub_starProjection_mem_orthogonal f),
          (Submodule.inner_starProjection_left_eq_right Vᗮ _ _).symm]
    rw [hdiff]
    have hres : ‖f - V.starProjection f‖ ≤ 1 := by
      rw [← V.starProjection_orthogonal_val f]
      exact (Vᗮ.norm_starProjection_apply_le f).trans hf1
    calc
      ‖⟪Vᗮ.starProjection (_root_.RKHS.kerFun H z 1), f - V.starProjection f⟫_𝕜‖
          ≤ ‖Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)‖ * ‖f - V.starProjection f‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)‖ * 1 :=
        mul_le_mul_of_nonneg_left hres (norm_nonneg _)
      _ = powerFun 𝕜 H X z := by rw [mul_one, powerFun_eq_norm_orthogonal_starProjection]
      _ ≤ sSup (Set.range (powerFun 𝕜 H X)) :=
        le_csSup (bddAbove_range_powerFun hK X) ⟨z, rfl⟩

/-- **Linear sampling width power-function characterization**: for any bounded scalar RKHS `H`,
`PaperLib.Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m` equals the infimum of
`‖powerFun 𝕜 H X‖_∞` over all finite node sets `X : Finset D` of cardinality at most `m`. -/
theorem linearSamplingWidth_toLpInftyCLM_eq_sInf_powerFun (hK : IsBoundedKernel 𝕜 H) (m : ℕ) :
    Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m =
      sInf { r : ℝ | ∃ X : Finset D, X.card ≤ m ∧ sSup (Set.range (powerFun 𝕜 H X)) = r } := by
  classical
  have hne : { r : ℝ | ∃ X : Finset D, X.card ≤ m ∧
      sSup (Set.range (powerFun 𝕜 H X)) = r }.Nonempty := ⟨_, ∅, by simp, rfl⟩
  have hbddB : BddBelow { r : ℝ | ∃ X : Finset D, X.card ≤ m ∧
      sSup (Set.range (powerFun 𝕜 H X)) = r } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨X, -, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, rfl⟩; exact powerFun_nonneg X z
  refine le_antisymm ?_ ?_
  · rw [le_csInf_iff hbddB hne]
    rintro _ ⟨X, hX, rfl⟩; exact linearSamplingWidth_toLpInftyCLM_le_sSup_powerFun hK hX
  · rcases isEmpty_or_nonempty D with hD | hD
    · rw [Metric.linearSamplingWidth_eq_zero_of_isEmpty]
      refine csInf_le hbddB ⟨∅, by simp, ?_⟩
      simp [Set.range_eq_empty]
    refine (Metric.le_linearSamplingWidth_iff (toLpInftyCLM 𝕜 H hK) m).mpr fun x φ ↦ ?_
    let X : Finset D := Finset.image x Finset.univ
    have hX : X.card ≤ m := Finset.card_image_le.trans_eq (Fintype.card_fin m)
    refine (csInf_le hbddB ⟨X, hX, rfl⟩).trans ?_
    set r : ℝ := sSup ((fun f : H ↦ ‖toLpInftyCLM 𝕜 H hK f -
      φ (fun i ↦ toLpInftyCLM 𝕜 H hK f (x i))‖) '' _root_.Metric.closedBall 0 1)
    have hr_nonneg : 0 ≤ r := Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
    refine Real.sSup_le ?_ hr_nonneg
    rintro _ ⟨z, rfl⟩
    rw [powerFun_eq_norm_orthogonal_starProjection]
    let V : Submodule 𝕜 H := nodalSpan 𝕜 H X
    have : FiniteDimensional 𝕜 V := finiteDimensional_nodalSpan X
    set w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)
    by_cases hw : w = 0
    · simp [hw, hr_nonneg]
    obtain ⟨hfV, hf_norm, hfz⟩ := orthogonal_projection_unit_witness V z hw
    let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hf_mem : f ∈ _root_.Metric.closedBall (0 : H) 1 := by
      rw [_root_.Metric.mem_closedBall, dist_zero_right, hf_norm]
    have hnegu_mem : -f ∈ _root_.Metric.closedBall (0 : H) 1 := by
      rw [_root_.Metric.mem_closedBall, dist_zero_right, norm_neg, hf_norm]
    have hsample_f : (fun i : Fin m ↦ f (x i)) = 0 := by
      ext i
      have hxi : _root_.RKHS.kerFun H (x i) 1 ∈ V :=
        kerFun_mem_nodalSpan (Finset.mem_image_of_mem x (Finset.mem_univ i))
      have horth := (V.mem_orthogonal _).mp hfV _ hxi
      simp only [_root_.RKHS.kerFun_inner, RCLike.inner_apply, RingHom.map_one, mul_one] at horth
      exact horth
    have hsample_negf : (fun i : Fin m ↦ -f (x i)) = 0 := by
      ext i; simp [congrFun hsample_f i]
    have hbdd_err := Metric.bddAbove_linearSamplingError (toLpInftyCLM 𝕜 H hK) x φ
    have hplus : ‖toLpInftyCLM 𝕜 H hK f - φ 0‖ ≤ r := by
      convert le_csSup hbdd_err ⟨f, hf_mem, rfl⟩ using 1
      simp only [toLpInftyCLM_apply, hsample_f]
    have hminus : ‖-(toLpInftyCLM 𝕜 H hK f) - φ 0‖ ≤ r := by
      convert le_csSup hbdd_err ⟨-f, hnegu_mem, rfl⟩ using 1
      dsimp only
      rw [map_neg]
      simp only [lp.coeFn_neg, Pi.neg_apply, toLpInftyCLM_apply]
      rw [show (fun i : Fin m ↦ -f (x i)) = 0 from hsample_negf]
    have hnorm_le : ‖toLpInftyCLM 𝕜 H hK f‖ ≤ r :=
      Metric.norm_le_of_symmetric_fooling (𝕜 := 𝕜) (toLpInftyCLM 𝕜 H hK f) (φ 0) hplus hminus
    calc
      ‖w‖ = ‖(toLpInftyCLM 𝕜 H hK f) z‖ := by rw [toLpInftyCLM_apply, hfz]
      _ ≤ ‖toLpInftyCLM 𝕜 H hK f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ z
      _ ≤ r := hnorm_le

end Transference

end RKHS

end PaperLib
