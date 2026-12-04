module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.RegularizedDistance
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stein Reflection Operator and Pointwise Estimates on Lipschitz Hypographs

This module defines the no-branch Stein reflection operator $E_\delta \varphi$ for a regularized
distance $\delta$ in $\mathbb{R}^{n+1}$ ($n \in \mathbb{N}$), establishes the openness of
Lipschitz hypographs and the Lebesgue measure-zero property of Lipschitz graphs, proves $L^p$
bounds ($1 \le p \le \infty$) via the vertical reflection change of variables and Jensen's
inequality, and establishes $C^2$ regularity, universal pointwise integral bounds, and
near-boundary Taylor bounds under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.steinExt`: the no-branch Stein reflection operator
  $(E_\delta \varphi)(y) = \int_1^2 \phi(\lambda) \varphi(y - \lambda \delta(y) e_n)\,d\lambda$
  on $\mathbb{R}^{n+1}$.

## Main results

* `PaperLib.MeasureTheory.isOpen_hypograph_of_lipschitz`: openness of the hypograph
  $\{y \in \mathbb{R}^{n+1} : y_n < \psi(y')\}$ for a Lipschitz profile $\psi$.
* `PaperLib.MeasureTheory.volume_graph_eq_zero_of_lipschitz`: Lebesgue measure zero of the
  Lipschitz graph $\{y \in \mathbb{R}^{n+1} : y_n = \psi(y')\}$.
* `PaperLib.MeasureTheory.steinExt_def`, `PaperLib.MeasureTheory.steinExt_eq_self_of_zero`,
  `PaperLib.MeasureTheory.steinExt_sub_apply`, `PaperLib.MeasureTheory.steinExt_sub`,
  `PaperLib.MeasureTheory.steinExt_eq_zero_outside_ball`,
  `PaperLib.MeasureTheory.continuous_steinExt`: basic algebraic, support, and continuity properties
  of `steinExt`.
* `PaperLib.MeasureTheory.lpNorm_le_of_pointwise_integral_bound`: $L^p$ bound ($1 \le p \le \infty$)
  on the epigraph from a pointwise reflection integral estimate against a continuous $L^p$ function
  on the hypograph.
* `PaperLib.MeasureTheory.steinExt_contDiffOn_and_bounds`: $C^2$ regularity, universal pointwise
  integral bounds, and near-boundary Taylor bounds for `steinExt δ φ` on any open set $U$.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series, Vol. 30, Princeton University Press, 1970, Chapter VI, §3.
-/

noncomputable section

open Metric Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

section CoordinateMeasure

private abbrev Euclid (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

private abbrev Tang (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

private abbrev verticalUnit (n : ℕ) : Euclid n :=
  EuclideanSpace.single (Fin.last n) (1 : ℝ)

private lemma norm_verticalUnit (n : ℕ) : ‖verticalUnit n‖ = 1 := by
  simp [verticalUnit, PiLp.norm_single]

private lemma tangentialCoord_sub_smul_verticalUnit {n : ℕ} (y : Euclid n) (c : ℝ) :
    tangentialCoord (y - c • verticalUnit n) = tangentialCoord y := by
  ext i
  have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (n + 1) 1)⟩ : Fin (n + 1)) ≠
      Fin.last n := by
    intro h
    have hi := i.isLt
    have hv := congrArg Fin.val h
    simp only [Fin.val_last] at hv
    omega
  simp [tangentialCoord_apply, verticalUnit, EuclideanSpace.single, hne]

private lemma verticalCoord_sub_smul_verticalUnit {n : ℕ} (y : Euclid n) (c : ℝ) :
    verticalCoord (y - c • verticalUnit n) = verticalCoord y - c := by
  simp [verticalUnit, EuclideanSpace.single, Fin.last]

private lemma sub_smul_verticalUnit_eq_splitJoin {n : ℕ} (y : Euclid n) (c : ℝ) :
    y - c • verticalUnit n = euclideanSplitJoin (tangentialCoord y) (verticalCoord y - c) := by
  rw [← tangentialCoord_sub_smul_verticalUnit y c, ← verticalCoord_sub_smul_verticalUnit y c,
    euclideanSplitJoin_tangentialCoord_verticalCoord]

/-- Continuous linear equivalence splitting
$\mathbb{R}^{n+1} \simeq \mathbb{R}^n \times \mathbb{R}$. -/
private def splitEquiv (n : ℕ) : Euclid n ≃L[ℝ] Tang n × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ (tangentialCoord y, verticalCoord y)
      invFun := fun p ↦ euclideanSplitJoin p.1 p.2
      left_inv := euclideanSplitJoin_tangentialCoord_verticalCoord
      right_inv := fun p ↦ Prod.ext (tangentialCoord_euclideanSplitJoin (n := n + 1) p.1 p.2)
        (verticalCoord_euclideanSplitJoin (n := n + 1) (Nat.succ_pos n) p.1 p.2)
      map_add' := fun x y ↦ Prod.ext (tangentialCoord_add x y) (verticalCoord_add x y)
      map_smul' := fun c x ↦ Prod.ext (by ext i; simp [tangentialCoord_apply]) (by simp) }

private lemma continuous_tangentialCoord (n : ℕ) :
    Continuous (fun y : Euclid n ↦ tangentialCoord y) :=
  continuous_fst.comp (splitEquiv n).continuous

private lemma continuous_euclideanSplitJoin (n : ℕ) :
    Continuous (fun p : Tang n × ℝ ↦ @euclideanSplitJoin (n + 1) p.1 p.2) :=
  (splitEquiv n).symm.continuous

/-- Measurable coordinate splitting $\mathbb{R}^{n+1} \simeq \mathbb{R}^n \times \mathbb{R}$. -/
private def splitMeasEquiv (n : ℕ) : Euclid n ≃ᵐ Tang n × ℝ where
  toFun y := (tangentialCoord y, verticalCoord y)
  invFun p := euclideanSplitJoin p.1 p.2
  left_inv := euclideanSplitJoin_tangentialCoord_verticalCoord
  right_inv p := Prod.ext (tangentialCoord_euclideanSplitJoin (n := n + 1) p.1 p.2)
    (verticalCoord_euclideanSplitJoin (n := n + 1) (Nat.succ_pos n) p.1 p.2)
  measurable_toFun :=
    ((continuous_tangentialCoord n).prodMk (continuous_verticalCoord (n + 1))).measurable
  measurable_invFun := (continuous_euclideanSplitJoin n).measurable

private lemma measurePreserving_splitMeasEquiv (n : ℕ) :
    MeasurePreserving (splitMeasEquiv n) (volume : Measure (Euclid n))
      ((volume : Measure (Tang n)).prod (volume : Measure ℝ)) := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have h3 : MeasurePreserving Prod.swap
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have h4 : MeasurePreserving
      (Prod.map (@WithLp.toLp 2 (Fin n → ℝ)) id)
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
      ((volume : Measure (Tang n)).prod (volume : Measure ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin n)).prod (MeasurePreserving.id volume)
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  have hfun : (Prod.map (@WithLp.toLp 2 (Fin n → ℝ)) id ∘ Prod.swap ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) ∘
      @WithLp.ofLp 2 (Fin (n + 1) → ℝ)) = (splitMeasEquiv n : Euclid n → Tang n × ℝ) := by
    funext y
    refine Prod.ext ?_ ?_
    · ext i; simp [splitMeasEquiv, tangentialCoord_apply]; rfl
    · simp [splitMeasEquiv, Fin.last]
  rwa [hfun] at hcomp

private lemma measurePreserving_joinMeasEquiv (n : ℕ) :
    MeasurePreserving (splitMeasEquiv n).symm
      ((volume : Measure (Tang n)).prod (volume : Measure ℝ))
      (volume : Measure (Euclid n)) :=
  (measurePreserving_splitMeasEquiv n).symm (splitMeasEquiv n)

/-- Openness of the hypograph $\{y \in \mathbb{R}^{n+1} : y_n < \psi(y')\}$ of a Lipschitz profile
$\psi : \mathbb{R}^n \to \mathbb{R}$. -/
public theorem isOpen_hypograph_of_lipschitz {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) :
    IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | verticalCoord y < ψ (tangentialCoord y)} :=
  isOpen_lt (continuous_verticalCoord (n + 1))
    (hψ.continuous.comp (continuous_tangentialCoord n))

/-- Lebesgue measure zero of the Lipschitz graph
$\{y \in \mathbb{R}^{n+1} : y_n = \psi(y')\}$. -/
public theorem volume_graph_eq_zero_of_lipschitz {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    volume {y : EuclideanSpace ℝ (Fin (n + 1)) | verticalCoord y = ψ (tangentialCoord y)} = 0 := by
  let G : Set (Euclid n) := {y | verticalCoord y = ψ (tangentialCoord y)}
  let Gp : Set (Tang n × ℝ) := {p | p.2 = ψ p.1}
  have hGp_meas : MeasurableSet Gp :=
    (isClosed_eq continuous_snd (hψ.continuous.comp continuous_fst)).measurableSet
  have hpre : splitMeasEquiv n ⁻¹' Gp = G := by ext y; rfl
  change volume G = 0
  rw [← hpre,
    (measurePreserving_splitMeasEquiv n).measure_preimage hGp_meas.nullMeasurableSet,
    Measure.prod_apply hGp_meas]
  have hslice : ∀ y' : Tang n, volume (Prod.mk y' ⁻¹' Gp) = 0 := fun y' ↦ by
    have hset : Prod.mk y' ⁻¹' Gp = {ψ y'} := by ext t; simp [Gp]
    rw [hset, Real.volume_singleton]
  simp [hslice]

end CoordinateMeasure

section SteinReflection

private lemma volume_Icc_one_two_ne_top : volume (Icc (1 : ℝ) 2) ≠ ⊤ := by
  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

private lemma volume_real_Icc_one_two : volume.real (Icc (1 : ℝ) 2) = 1 := by
  rw [Measure.real, Real.volume_Icc]; norm_num

private lemma steinKernel_eq_zero_of_not_mem_Icc_one_two {lam : ℝ} (hlam : lam ∉ Icc (1 : ℝ) 2) :
    steinKernel lam = 0 :=
  steinKernel_eq_zero_of_not_mem fun h ↦ hlam ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma contDiffOn_two_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    {f' : E → E →L[ℝ] F} {f'' : E → E →L[ℝ] E →L[ℝ] F}
    (hd1 : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ U, HasFDerivAt f' (f'' x) x)
    (hc2 : ContinuousOn f'' U) :
    ContDiffOn ℝ 2 f U := by
  have hcd0 : ContDiffOn ℝ 0 f'' U := contDiffOn_zero.mpr hc2
  have hcd1 : ContDiffOn ℝ 1 f' U := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt, by simp,
      hcd0.congr fun x hx ↦ (hd2 x hx).fderiv⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt, by simp,
    hcd1.congr fun x hx ↦ (hd1 x hx).fderiv⟩

/-- No-branch Stein reflection extension operator
$(E_\delta \varphi)(y) = \int_1^2 \phi(\lambda) \varphi(y - \lambda \delta(y) e_n)\,d\lambda$
in $\mathbb{R}^{n+1}$. -/
public def steinExt {n : ℕ} (δ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ lam in Icc (1 : ℝ) 2,
    steinKernel lam * φ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ))

/-- Definitional unfolding of `steinExt`. -/
public theorem steinExt_def {n : ℕ} (δ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    steinExt δ φ y = ∫ lam in Icc (1 : ℝ) 2,
      steinKernel lam * φ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
  rfl

/-- At points where $\delta(y) = 0$, the Stein reflection agrees with $\varphi(y)$. -/
public theorem steinExt_eq_self_of_zero {n : ℕ} {δ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hδ : δ y = 0) :
    steinExt δ φ y = φ y := by
  simp [steinExt, hδ, integral_mul_const, setIntegral_steinKernel_Icc]

/-- Pointwise linearity of `steinExt` under subtraction for integrable reflections. -/
public theorem steinExt_sub_apply {n : ℕ} (δ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hφ₁ : IntegrableOn (fun lam : ℝ ↦
      steinKernel lam * φ₁ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)))
      (Icc (1 : ℝ) 2) volume)
    (hφ₂ : IntegrableOn (fun lam : ℝ ↦
      steinKernel lam * φ₂ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)))
      (Icc (1 : ℝ) 2) volume) :
    steinExt δ (fun z ↦ φ₁ z - φ₂ z) y = steinExt δ φ₁ y - steinExt δ φ₂ y := by
  have hfn : (fun lam : ℝ ↦ steinKernel lam *
      (φ₁ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) -
        φ₂ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)))) =
      fun lam ↦
        steinKernel lam * φ₁ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) -
          steinKernel lam * φ₂ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
    ext lam; ring
  simp only [steinExt, hfn]
  exact integral_sub hφ₁ hφ₂

/-- Linearity of `steinExt` under subtraction for continuous functions. -/
public theorem steinExt_sub {n : ℕ} (δ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    steinExt δ (fun y ↦ φ₁ y - φ₂ y) = fun y ↦ steinExt δ φ₁ y - steinExt δ φ₂ y := by
  ext y
  have hint {φ : Euclid n → ℝ} (hφ : Continuous φ) :
      IntegrableOn (fun lam : ℝ ↦
        steinKernel lam * φ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ)))
        (Icc (1 : ℝ) 2) volume :=
    (contDiff_steinKernel.continuous.mul
      (hφ.comp (continuous_const.sub
        ((continuous_id.mul continuous_const).smul continuous_const))))
      |>.continuousOn.integrableOn_Icc
  exact steinExt_sub_apply δ (hint hφ₁) (hint hφ₂)

/-- Compact support preservation: if $\varphi$ has compact support and $\delta$ vanishes outside
the epigraph while reflecting the epigraph across the Lipschitz graph, then both $\varphi$ and
`steinExt δ φ` vanish outside a sufficiently large ball. -/
public theorem steinExt_eq_zero_outside_ball {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {δ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hδ_zero : ∀ y ∉ {y : EuclideanSpace ℝ (Fin (n + 1)) | ψ (tangentialCoord y) < verticalCoord y},
      δ y = 0)
    (hδ_refl : ∀ y ∈ {y : EuclideanSpace ℝ (Fin (n + 1)) | ψ (tangentialCoord y) < verticalCoord y},
      ∀ lam ∈ Icc (1 : ℝ) 2,
        verticalCoord y - lam * δ y ≤ 2 * ψ (tangentialCoord y) - verticalCoord y)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)), R < ‖y‖ → φ y = 0 ∧ steinExt δ φ y = 0 := by
  obtain ⟨R₀, hR₀_sub⟩ := hφ.isBounded.subset_closedBall 0
  let R₁ : ℝ := max R₀ 0
  let B : ℝ := |ψ 0| + (K : ℝ) * R₁
  let R : ℝ := 2 * R₁ + 2 * B + 2
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hR₁_nn : 0 ≤ R₁ := le_max_right _ _
  have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg _) (mul_nonneg hK_nn hR₁_nn)
  have hφ_zero : ∀ z : Euclid n, R₁ < ‖z‖ → φ z = 0 := fun z hz ↦ by
    by_contra hne
    have hmem : z ∈ closedBall (0 : Euclid n) R₀ :=
      hR₀_sub (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [mem_closedBall_zero_iff] at hmem
    linarith [le_max_left R₀ 0]
  refine ⟨R, by dsimp [R]; linarith, fun y hy ↦ ?_⟩
  have hφy : φ y = 0 := hφ_zero y (by dsimp [R] at hy; linarith)
  refine ⟨hφy, ?_⟩
  by_cases hyU : y ∈ {y : Euclid n | ψ (tangentialCoord y) < verticalCoord y}
  · simp only [steinExt]
    refine setIntegral_eq_zero_of_forall_eq_zero fun lam hlam ↦ ?_
    suffices hzero : φ (y - (lam * δ y) • verticalUnit n) = 0 by simp [hzero]
    by_cases htang : R₁ < ‖tangentialCoord y‖
    · refine hφ_zero _ ?_
      calc R₁ < ‖tangentialCoord y‖ := htang
        _ = ‖tangentialCoord (y - (lam * δ y) • verticalUnit n)‖ := by
            rw [tangentialCoord_sub_smul_verticalUnit]
        _ ≤ ‖y - (lam * δ y) • verticalUnit n‖ := norm_tangentialCoord_le _
    · push Not at htang
      have hψ_bd : |ψ (tangentialCoord y)| ≤ B := by
        have hdiff : |ψ (tangentialCoord y) - ψ 0| ≤ (K : ℝ) * ‖tangentialCoord y‖ := by
          have hd := hψ.dist_le_mul (tangentialCoord y) 0
          rwa [Real.dist_eq, dist_zero_right] at hd
        have h1 : |ψ (tangentialCoord y)| ≤ |ψ 0| + |ψ (tangentialCoord y) - ψ 0| := by
          linarith [abs_sub_abs_le_abs_sub (ψ (tangentialCoord y)) (ψ 0)]
        have h2 : (K : ℝ) * ‖tangentialCoord y‖ ≤ (K : ℝ) * R₁ :=
          mul_le_mul_of_nonneg_left htang hK_nn
        dsimp [B]; linarith
      have hv_ge : R₁ + 2 * B + 1 < |verticalCoord y| := by
        have hsq := norm_sq_euclideanSplitJoin (n := n + 1) (Nat.succ_pos n)
          (tangentialCoord y) (verticalCoord y)
        rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
        have hsum : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
          have : ‖y‖ ^ 2 ≤ (‖tangentialCoord y‖ + |verticalCoord y|) ^ 2 := by
            nlinarith [norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y),
              sq_abs (verticalCoord y)]
          nlinarith [norm_nonneg y, norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y)]
        dsimp [R] at hy; linarith
      have hy3_gt : R₁ + 2 * B + 1 < verticalCoord y := by
        have hgt : -B < verticalCoord y := (neg_le_of_abs_le hψ_bd).trans_lt hyU
        rcases le_or_gt 0 (verticalCoord y) with hnn | hneg
        · rwa [abs_of_nonneg hnn] at hv_ge
        · rw [abs_of_neg hneg] at hv_ge; linarith
      have hrefl : verticalCoord (y - (lam * δ y) • verticalUnit n) < -R₁ := by
        rw [verticalCoord_sub_smul_verticalUnit]
        have hle := hδ_refl y hyU lam hlam
        have hψ_le : ψ (tangentialCoord y) ≤ B := le_of_abs_le hψ_bd
        linarith
      refine hφ_zero _ ?_
      have hv_norm : |verticalCoord (y - (lam * δ y) • verticalUnit n)| ≤
          ‖y - (lam * δ y) • verticalUnit n‖ := by
        rw [verticalCoord_apply_of_pos (Nat.succ_pos n)]
        exact PiLp.norm_apply_le (y - (lam * δ y) • verticalUnit n)
          ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩
      have habs : R₁ < |verticalCoord (y - (lam * δ y) • verticalUnit n)| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact habs.trans_le hv_norm
  · rw [steinExt_eq_self_of_zero (hδ_zero y hyU), hφy]

private lemma rpow_setIntegral_Icc_le {q : ℝ} (hq : 1 ≤ q) {h : ℝ → ℝ}
    (hh_nn : ∀ lam ∈ Icc (1 : ℝ) 2, 0 ≤ h lam) (hh_cont : ContinuousOn h (Icc (1 : ℝ) 2)) :
    (∫ lam in Icc (1 : ℝ) 2, h lam) ^ q ≤ ∫ lam in Icc (1 : ℝ) 2, (h lam) ^ q := by
  have hprob : IsProbabilityMeasure (volume.restrict (Icc (1 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hq0 : 0 ≤ q := by linarith
  exact (convexOn_rpow hq).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0) isClosed_Ici
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hh_nn))
    hh_cont.integrableOn_Icc
    ((hh_cont.rpow_const fun _ _ ↦ Or.inr hq0).integrableOn_Icc)

/-- One-dimensional reflection Jacobian estimate lifted to $\mathbb{R}^{n+1}$. -/
private lemma lintegral_reflect_le {n : ℕ} {ψ : Tang n → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {δ : Euclid n → ℝ} (hδ_cont : Continuous δ)
    (hδ_refl : ∀ y ∈ {y : Euclid n | ψ (tangentialCoord y) < verticalCoord y},
      ∀ lam ∈ Icc (1 : ℝ) 2,
        verticalCoord y - lam * δ y ≤ 2 * ψ (tangentialCoord y) - verticalCoord y)
    (hδ_deriv : ∀ y ∈ {y : Euclid n | ψ (tangentialCoord y) < verticalCoord y},
      ∀ lam ∈ Icc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ t - lam * δ (euclideanSplitJoin (tangentialCoord y) t))
          (1 - lam * fderiv ℝ δ y (verticalUnit n)) (verticalCoord y) ∧
          1 - lam * fderiv ℝ δ y (verticalUnit n) ≤ -1)
    {lam : ℝ} (hlam : lam ∈ Icc (1 : ℝ) 2)
    {G : Euclid n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in {y : Euclid n | ψ (tangentialCoord y) < verticalCoord y},
      G (y - (lam * δ y) • verticalUnit n) ≤
      ∫⁻ z in {z : Euclid n | verticalCoord z < ψ (tangentialCoord z)}, G z := by
  let U : Set (Euclid n) := {y | ψ (tangentialCoord y) < verticalCoord y}
  let H : Set (Euclid n) := {z | verticalCoord z < ψ (tangentialCoord z)}
  let Up : Set (Tang n × ℝ) := {p | ψ p.1 < p.2}
  let Hp : Set (Tang n × ℝ) := {p | p.2 < ψ p.1}
  have hU_meas : MeasurableSet U := (isOpen_lt
    (hψ.continuous.comp (continuous_tangentialCoord n))
    (continuous_verticalCoord (n + 1))).measurableSet
  have hH_meas : MeasurableSet H := (isOpen_hypograph_of_lipschitz hψ).measurableSet
  have hUp_meas : MeasurableSet Up :=
    (isOpen_lt (hψ.continuous.comp continuous_fst) continuous_snd).measurableSet
  have hHp_meas : MeasurableSet Hp :=
    (isOpen_lt continuous_snd (hψ.continuous.comp continuous_fst)).measurableSet
  have hLHS : (∫⁻ y in U, G (y - (lam * δ y) • verticalUnit n)) =
      ∫⁻ y' : Tang n, ∫⁻ t in Ioi (ψ y'),
        G (euclideanSplitJoin y' (t - lam * δ (euclideanSplitJoin y' t))) := by
    rw [← lintegral_indicator hU_meas,
      ← (measurePreserving_joinMeasEquiv n).lintegral_comp_emb
        (splitMeasEquiv n).symm.measurableEmbedding]
    have hcomp_eq : (fun p : Tang n × ℝ ↦
        U.indicator (fun y ↦ G (y - (lam * δ y) • verticalUnit n)) ((splitMeasEquiv n).symm p)) =
        Up.indicator (fun p ↦
          G (euclideanSplitJoin p.1 (p.2 - lam * δ (euclideanSplitJoin p.1 p.2)))) := by
      ext p
      have hmem : (splitMeasEquiv n).symm p ∈ U ↔ p ∈ Up := by
        change ψ (tangentialCoord (@euclideanSplitJoin (n + 1) p.1 p.2)) <
          verticalCoord (@euclideanSplitJoin (n + 1) p.1 p.2) ↔ ψ p.1 < p.2
        rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin (Nat.succ_pos n)]
      by_cases hp : p ∈ Up
      · rw [indicator_of_mem (hmem.mpr hp), indicator_of_mem hp]
        change G (@euclideanSplitJoin (n + 1) p.1 p.2 -
          (lam * δ (@euclideanSplitJoin (n + 1) p.1 p.2)) • verticalUnit n) = _
        rw [sub_smul_verticalUnit_eq_splitJoin, tangentialCoord_euclideanSplitJoin,
          verticalCoord_euclideanSplitJoin (Nat.succ_pos n)]
      · rw [indicator_of_notMem (mt hmem.mp hp), indicator_of_notMem hp]
    rw [hcomp_eq, lintegral_prod _ (by
      have hm : Measurable (fun p : Tang n × ℝ ↦
          G (euclideanSplitJoin p.1 (p.2 - lam * δ (euclideanSplitJoin p.1 p.2)))) :=
        hG.comp ((continuous_euclideanSplitJoin n).comp
          (continuous_fst.prodMk (continuous_snd.sub
            (continuous_const.mul (hδ_cont.comp (continuous_euclideanSplitJoin n)))))).measurable
      exact (hm.indicator hUp_meas).aemeasurable)]
    refine lintegral_congr fun y' ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : ψ y' < t <;> simp [Up, ht]
  have hRHS : (∫⁻ z in H, G z) =
      ∫⁻ y' : Tang n, ∫⁻ t in Iio (ψ y'), G (euclideanSplitJoin y' t) := by
    rw [← lintegral_indicator hH_meas,
      ← (measurePreserving_joinMeasEquiv n).lintegral_comp_emb
        (splitMeasEquiv n).symm.measurableEmbedding]
    have hcomp_eq : (fun p : Tang n × ℝ ↦ H.indicator G ((splitMeasEquiv n).symm p)) =
        Hp.indicator (fun p ↦ G (euclideanSplitJoin p.1 p.2)) := by
      ext p
      have hmem : (splitMeasEquiv n).symm p ∈ H ↔ p ∈ Hp := by
        change verticalCoord (@euclideanSplitJoin (n + 1) p.1 p.2) <
          ψ (tangentialCoord (@euclideanSplitJoin (n + 1) p.1 p.2)) ↔ p.2 < ψ p.1
        rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin (Nat.succ_pos n)]
      by_cases hp : p ∈ Hp
      · rw [indicator_of_mem (hmem.mpr hp), indicator_of_mem hp]; rfl
      · rw [indicator_of_notMem (mt hmem.mp hp), indicator_of_notMem hp]
    have hm : Measurable (fun p : Tang n × ℝ ↦ G (euclideanSplitJoin p.1 p.2)) :=
      hG.comp (continuous_euclideanSplitJoin n).measurable
    rw [hcomp_eq, lintegral_prod _ (hm.indicator hHp_meas).aemeasurable]
    refine lintegral_congr fun y' ↦ ?_
    rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t < ψ y' <;> simp [Hp, ht]
  rw [hLHS, hRHS]
  refine lintegral_mono fun y' ↦ ?_
  let f : ℝ → ℝ := fun t ↦ t - lam * δ (euclideanSplitJoin y' t)
  let f' : ℝ → ℝ := fun t ↦ 1 - lam * fderiv ℝ δ (euclideanSplitJoin y' t) (verticalUnit n)
  have hf_cont : Continuous f :=
    continuous_id.sub (continuous_const.mul
      (hδ_cont.comp ((continuous_euclideanSplitJoin n).comp
        (continuous_const.prodMk continuous_id))))
  have hmemU : ∀ t ∈ Ioi (ψ y'), @euclideanSplitJoin (n + 1) y' t ∈ U := fun t ht ↦ by
    change ψ (tangentialCoord (@euclideanSplitJoin (n + 1) y' t)) <
      verticalCoord (@euclideanSplitJoin (n + 1) y' t)
    rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin (Nat.succ_pos n)]
    exact ht
  have hf_deriv : ∀ t ∈ Ioi (ψ y'), HasDerivAt f (f' t) t ∧ f' t ≤ -1 := fun t ht ↦ by
    have hd := hδ_deriv (@euclideanSplitJoin (n + 1) y' t) (hmemU t ht) lam hlam
    rwa [tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin (Nat.succ_pos n)] at hd
  have hf_anti : StrictAntiOn f (Ioi (ψ y')) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (ψ y')) hf_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [(hf_deriv t ht).1.deriv]
    linarith [(hf_deriv t ht).2]
  have hf_sub : f '' Ioi (ψ y') ⊆ Iio (ψ y') := by
    rintro _ ⟨t, ht, rfl⟩
    have href := hδ_refl (@euclideanSplitJoin (n + 1) y' t) (hmemU t ht) lam hlam
    rw [tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin (Nat.succ_pos n)] at href
    have ht' : ψ y' < t := ht
    change t - lam * δ (@euclideanSplitJoin (n + 1) y' t) < ψ y'
    linarith
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (ψ y')) measurableSet_Ioi
    (fun t ht ↦ (hf_deriv t ht).1.hasDerivWithinAt) hf_anti.injOn
    (fun z ↦ G (euclideanSplitJoin y' z))
  calc ∫⁻ t in Ioi (ψ y'), G (euclideanSplitJoin y' (f t))
      ≤ ∫⁻ t in Ioi (ψ y'), ENNReal.ofReal |f' t| * G (euclideanSplitJoin y' (f t)) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)
        have habs : (1 : ℝ) ≤ |f' t| := by
          have hle := (hf_deriv t ht).2
          rw [abs_of_neg (by linarith)]; linarith
        have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |f' t| := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal habs
        calc G (euclideanSplitJoin y' (f t))
            = 1 * G (euclideanSplitJoin y' (f t)) := (one_mul _).symm
          _ ≤ ENNReal.ofReal |f' t| * G (euclideanSplitJoin y' (f t)) :=
              mul_le_mul_of_nonneg_right hone zero_le
    _ = ∫⁻ z in f '' Ioi (ψ y'), G (euclideanSplitJoin y' z) := hjac.symm
    _ ≤ ∫⁻ z in Iio (ψ y'), G (euclideanSplitJoin y' z) := lintegral_mono_set hf_sub

/-- $L^p(U)$ bound ($1 \le p \le \infty$) from a pointwise Stein-integral bound against a
continuous $L^p(H)$ function on the Lipschitz hypograph $H$. -/
public theorem lpNorm_le_of_pointwise_integral_bound {n : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    {δ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hδ_cont : Continuous δ)
    (hδ_refl : ∀ y ∈ {y : EuclideanSpace ℝ (Fin (n + 1)) | ψ (tangentialCoord y) < verticalCoord y},
      ∀ lam ∈ Icc (1 : ℝ) 2,
        verticalCoord y - lam * δ y ≤ 2 * ψ (tangentialCoord y) - verticalCoord y)
    (hδ_deriv :
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin (n + 1)) | ψ (tangentialCoord y) < verticalCoord y},
        ∀ lam ∈ Icc (1 : ℝ) 2,
          HasDerivAt (fun t : ℝ ↦ t - lam * δ (euclideanSplitJoin (tangentialCoord y) t))
            (1 - lam * fderiv ℝ δ y (EuclideanSpace.single (Fin.last n) (1 : ℝ)))
            (verticalCoord y) ∧
            1 - lam * fderiv ℝ δ y (EuclideanSpace.single (Fin.last n) (1 : ℝ)) ≤ -1)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → E₁} {G : EuclideanSpace ℝ (Fin (n + 1)) → E₂}
    {A : ℝ} (hA : 0 ≤ A)
    (hF_meas : AEStronglyMeasurable F
      (volume.restrict
        {y : EuclideanSpace ℝ (Fin (n + 1)) | ψ (tangentialCoord y) < verticalCoord y}))
    (hG_cont : Continuous G)
    (hG_mem : MemLp G p
      (volume.restrict
        {z : EuclideanSpace ℝ (Fin (n + 1)) | verticalCoord z < ψ (tangentialCoord z)}))
    (hbound : ∀ y ∈ {y : EuclideanSpace ℝ (Fin (n + 1)) | ψ (tangentialCoord y) < verticalCoord y},
      ‖F y‖ ≤ A * ∫ lam in Icc (1 : ℝ) 2,
        ‖G (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ))‖) :
    lpNorm F p
      (volume.restrict
        {y : EuclideanSpace ℝ (Fin (n + 1)) | ψ (tangentialCoord y) < verticalCoord y}) ≤
      A * lpNorm G p
        (volume.restrict
          {z : EuclideanSpace ℝ (Fin (n + 1)) | verticalCoord z < ψ (tangentialCoord z)}) := by
  let U : Set (Euclid n) := {y | ψ (tangentialCoord y) < verticalCoord y}
  let H : Set (Euclid n) := {z | verticalCoord z < ψ (tangentialCoord z)}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt (hψ.continuous.comp (continuous_tangentialCoord n))
      (continuous_verticalCoord (n + 1))).measurableSet
  have hH_open : IsOpen H := isOpen_hypograph_of_lipschitz hψ
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hG_top : eLpNorm G ⊤ (volume.restrict H) = eLpNormEssSup G (volume.restrict H) :=
      eLpNorm_exponent_top hG_mem.aestronglyMeasurable
    have hG_ne_top : eLpNorm G ⊤ (volume.restrict H) ≠ ⊤ := hG_mem.eLpNorm_lt_top.ne
    have hG_pt : ∀ z ∈ H, ‖G z‖ ≤ (eLpNorm G ⊤ (volume.restrict H)).toReal := fun z hz ↦ by
      have hle : ‖G z‖ₑ ≤ eLpNorm G ⊤ (volume.restrict H) := by
        rw [hG_top]
        by_contra hlt
        push Not at hlt
        set c := eLpNormEssSup G (volume.restrict H)
        have hV_open : IsOpen (H ∩ {x | c < ‖G x‖ₑ}) :=
          hH_open.inter (isOpen_lt continuous_const hG_cont.eNorm)
        have hV_pos : 0 < volume (H ∩ {x | c < ‖G x‖ₑ}) :=
          hV_open.measure_pos volume ⟨z, hz, hlt⟩
        have hae : ∀ᵐ x ∂(volume.restrict H), ‖G x‖ₑ ≤ c := ae_le_eLpNormEssSup
        have hzero : volume.restrict H {x | c < ‖G x‖ₑ} = 0 := by
          rw [ae_iff] at hae
          convert hae using 2; ext x; simp only [mem_ofPred_eq, not_le]
        have hle_m : volume.restrict H (H ∩ {x | c < ‖G x‖ₑ}) ≤
            volume.restrict H {x | c < ‖G x‖ₑ} := measure_mono inter_subset_right
        rw [hzero, nonpos_iff_eq_zero, Measure.restrict_apply hV_open.measurableSet,
          inter_right_comm, inter_self] at hle_m
        exact hV_pos.ne' hle_m
      rw [← ENNReal.toReal_ofReal (norm_nonneg (G z)), ofReal_norm]
      exact ENNReal.toReal_mono hG_ne_top hle
    have hF_pt : ∀ y ∈ U, ‖F y‖ₑ ≤ ENNReal.ofReal A * eLpNorm G ⊤ (volume.restrict H) :=
      fun y hy ↦ by
        have hh_cont : Continuous (fun lam : ℝ ↦ ‖G (y - (lam * δ y) • verticalUnit n)‖) :=
          (hG_cont.comp (continuous_const.sub
            ((continuous_id.mul continuous_const).smul continuous_const))).norm
        have hint_le : ∫ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ ≤
            (eLpNorm G ⊤ (volume.restrict H)).toReal := by
          calc ∫ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖
              ≤ ∫ _lam in Icc (1 : ℝ) 2, (eLpNorm G ⊤ (volume.restrict H)).toReal := by
                refine setIntegral_mono_on hh_cont.continuousOn.integrableOn_Icc
                  (integrableOn_const volume_Icc_one_two_ne_top) measurableSet_Icc
                  fun lam hlam ↦ hG_pt _ ?_
                change verticalCoord (y - (lam * δ y) • verticalUnit n) <
                  ψ (tangentialCoord (y - (lam * δ y) • verticalUnit n))
                rw [verticalCoord_sub_smul_verticalUnit, tangentialCoord_sub_smul_verticalUnit]
                have href := hδ_refl y hy lam hlam
                have hy' : ψ (tangentialCoord y) < verticalCoord y := hy
                linarith
            _ = (eLpNorm G ⊤ (volume.restrict H)).toReal := by
                rw [setIntegral_const, smul_eq_mul, volume_real_Icc_one_two, one_mul]
        have hF_real : ‖F y‖ ≤ A * (eLpNorm G ⊤ (volume.restrict H)).toReal :=
          (hbound y hy).trans (mul_le_mul_of_nonneg_left hint_le hA)
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal hG_ne_top, ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal hF_real
    have heLp_le : eLpNorm F ⊤ (volume.restrict U) ≤
        ENNReal.ofReal A * eLpNorm G ⊤ (volume.restrict H) := by
      rw [eLpNorm_exponent_top hF_meas, eLpNormEssSup]
      exact essSup_le_of_ae_le _ ((ae_restrict_iff' hU_meas).mpr (Eventually.of_forall hF_pt))
    rw [lpNorm, lpNorm]
    calc (eLpNorm F ⊤ (volume.restrict U)).toReal
        ≤ (ENNReal.ofReal A * eLpNorm G ⊤ (volume.restrict H)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_ne_top) heLp_le
      _ = A * (eLpNorm G ⊤ (volume.restrict H)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    let q : ℝ := p.toReal
    have hq : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp
    have hq_pos : 0 < q := by linarith
    have hq_nn : 0 ≤ q := hq_pos.le
    have hpt : ∀ y ∈ U, ‖F y‖ₑ ^ q ≤ ENNReal.ofReal (A ^ q) *
        ∫⁻ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ₑ ^ q := fun y hy ↦ by
      have hh_cont : Continuous (fun lam : ℝ ↦ ‖G (y - (lam * δ y) • verticalUnit n)‖) :=
        (hG_cont.comp (continuous_const.sub
          ((continuous_id.mul continuous_const).smul continuous_const))).norm
      have hrp1 : ‖F y‖ ^ q ≤
          A ^ q * (∫ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖) ^ q := by
        have hint_nn : 0 ≤ ∫ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ :=
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
        exact (Real.rpow_le_rpow (norm_nonneg _) (hbound y hy) hq_nn).trans_eq
          (Real.mul_rpow hA hint_nn)
      have hrp2 : ‖F y‖ ^ q ≤
          A ^ q * ∫ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ ^ q :=
        hrp1.trans (mul_le_mul_of_nonneg_left
          (rpow_setIntegral_Icc_le hq (fun _ _ ↦ norm_nonneg _) hh_cont.continuousOn)
          (Real.rpow_nonneg hA q))
      have hh_rp_int : IntegrableOn (fun lam : ℝ ↦ ‖G (y - (lam * δ y) • verticalUnit n)‖ ^ q)
          (Icc (1 : ℝ) 2) volume :=
        (hh_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr hq_nn).integrableOn_Icc
      have hRHS_int : ENNReal.ofReal
            (∫ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ ^ q) =
          ∫⁻ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ₑ ^ q := by
        rw [ofReal_integral_eq_lintegral_ofReal hh_rp_int
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
        refine lintegral_congr fun lam ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_nn]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_nn, ← hRHS_int,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hA q)]
      exact ENNReal.ofReal_le_ofReal hrp2
    have hmeas_prod : Measurable
        (fun p : Euclid n × ℝ ↦ ‖G (p.1 - (p.2 * δ p.1) • verticalUnit n)‖ₑ ^ q) :=
      ((hG_cont.comp (continuous_fst.sub
        ((continuous_snd.mul (hδ_cont.comp continuous_fst)).smul
          continuous_const))).eNorm.measurable).pow_const q
    have hint_le : (∫⁻ y in U, ‖F y‖ₑ ^ q) ≤
        ENNReal.ofReal (A ^ q) * ∫⁻ z in H, ‖G z‖ₑ ^ q := by
      calc ∫⁻ y in U, ‖F y‖ₑ ^ q
          ≤ ∫⁻ y in U, ENNReal.ofReal (A ^ q) *
              ∫⁻ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ₑ ^ q :=
            setLIntegral_mono_ae' hU_meas (Eventually.of_forall hpt)
        _ = ENNReal.ofReal (A ^ q) *
              ∫⁻ y in U, ∫⁻ lam in Icc (1 : ℝ) 2, ‖G (y - (lam * δ y) • verticalUnit n)‖ₑ ^ q :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (A ^ q) *
              ∫⁻ lam in Icc (1 : ℝ) 2, ∫⁻ y in U, ‖G (y - (lam * δ y) • verticalUnit n)‖ₑ ^ q := by
            rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
        _ ≤ ENNReal.ofReal (A ^ q) * ∫⁻ _lam in Icc (1 : ℝ) 2, ∫⁻ z in H, ‖G z‖ₑ ^ q := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun lam hlam ↦ ?_)
            exact lintegral_reflect_le hψ hδ_cont hδ_refl hδ_deriv hlam
              ((hG_cont.eNorm.measurable).pow_const q)
        _ = ENNReal.ofReal (A ^ q) * ∫⁻ z in H, ‖G z‖ₑ ^ q := by
            rw [setLIntegral_const, Real.volume_Icc]; norm_num
    have heLp_le : eLpNorm F p (volume.restrict U) ≤
        ENNReal.ofReal A * eLpNorm G p (volume.restrict H) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG_mem.aestronglyMeasurable]
      have hinv_nn : (0 : ℝ) ≤ 1 / q := div_nonneg zero_le_one hq_nn
      calc (∫⁻ y in U, ‖F y‖ₑ ^ q) ^ (1 / q)
          ≤ (ENNReal.ofReal (A ^ q) * ∫⁻ z in H, ‖G z‖ₑ ^ q) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hint_le hinv_nn
        _ = (ENNReal.ofReal (A ^ q)) ^ (1 / q) * (∫⁻ z in H, ‖G z‖ₑ ^ q) ^ (1 / q) :=
            ENNReal.mul_rpow_of_nonneg _ _ hinv_nn
        _ = ENNReal.ofReal A * (∫⁻ z in H, ‖G z‖ₑ ^ q) ^ (1 / q) := by
            congr 1
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA q) hinv_nn]
            congr 1
            rw [← Real.rpow_mul hA, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [lpNorm, lpNorm]
    calc (eLpNorm F p (volume.restrict U)).toReal
        ≤ (ENNReal.ofReal A * eLpNorm G p (volume.restrict H)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_mem.eLpNorm_lt_top.ne) heLp_le
      _ = A * (eLpNorm G p (volume.restrict H)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]

private def steinPt {n : ℕ} (δ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) : Euclid n :=
  y - (lam * δ y) • verticalUnit n

private lemma continuous_steinPt {n : ℕ} (δ : Euclid n → ℝ) (y : Euclid n) :
    Continuous (fun lam : ℝ ↦ steinPt δ y lam) :=
  continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)

private lemma hasDerivAt_steinPt {n : ℕ} (δ : Euclid n → ℝ) (y : Euclid n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ steinPt δ y s) (-(δ y • verticalUnit n)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s * δ y) • verticalUnit n) (δ y • verticalUnit n) t := by
    have h0 := ((hasDerivAt_id t).mul_const (δ y)).smul_const (verticalUnit n)
    rwa [one_mul] at h0
  have h2 := (hasDerivAt_const t y).fun_sub h1
  rwa [zero_sub] at h2

private lemma norm_steinPt_sub {n : ℕ} (δ : Euclid n → ℝ) (y : Euclid n) {t : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ y) : ‖steinPt δ y t - y‖ = t * δ y := by
  have : steinPt δ y t - y = -((t * δ y) • verticalUnit n) := by dsimp [steinPt]; abel
  rw [this, norm_neg, norm_smul, Real.norm_eq_abs, norm_verticalUnit, mul_one,
    abs_of_nonneg (mul_nonneg ht hδ)]

private def steinJac {n : ℕ} (δ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) :
    Euclid n →L[ℝ] Euclid n :=
  ContinuousLinearMap.id ℝ (Euclid n) - (lam • fderiv ℝ δ y).smulRight (verticalUnit n)

private def steinF1 {n : ℕ} (δ φ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) : Euclid n →L[ℝ] ℝ :=
  steinKernel lam • fderiv ℝ φ (steinPt δ y lam) -
    (lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))) • fderiv ℝ δ y

private def steinT1 {n : ℕ} (δ φ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) :
    Euclid n →L[ℝ] Euclid n →L[ℝ] ℝ :=
  steinKernel lam • ((fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)).comp (steinJac δ y lam))

private def steinA' {n : ℕ} (δ φ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) : Euclid n →L[ℝ] ℝ :=
  (lam * steinKernel lam) •
    (((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp
      (fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam))).comp (steinJac δ y lam))

private def steinT2 {n : ℕ} (δ φ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) :
    Euclid n →L[ℝ] Euclid n →L[ℝ] ℝ :=
  (steinA' δ φ y lam).smulRight (fderiv ℝ δ y)

private def steinT3 {n : ℕ} (δ φ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) :
    Euclid n →L[ℝ] Euclid n →L[ℝ] ℝ :=
  (lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))) •
    fderiv ℝ (fderiv ℝ δ) y

private def steinF2 {n : ℕ} (δ φ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) :
    Euclid n →L[ℝ] Euclid n →L[ℝ] ℝ :=
  steinT1 δ φ y lam - steinT2 δ φ y lam - steinT3 δ φ y lam

private lemma steinJac_norm_le {n : ℕ} {U : Set (Euclid n)} {δ : Euclid n → ℝ} {C₁ : ℝ}
    (hδ_d1 : ∀ y ∈ U, ‖fderiv ℝ δ y‖ ≤ C₁) {y : Euclid n} (hy : y ∈ U)
    {lam : ℝ} (hlam : lam ∈ Icc (1 : ℝ) 2) :
    ‖steinJac δ y lam‖ ≤ 1 + 2 * C₁ := by
  calc ‖steinJac δ y lam‖
      ≤ ‖ContinuousLinearMap.id ℝ (Euclid n)‖ +
          ‖(lam • fderiv ℝ δ y).smulRight (verticalUnit n)‖ := norm_sub_le _ _
    _ ≤ 1 + ‖lam • fderiv ℝ δ y‖ * ‖verticalUnit n‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
    _ ≤ 1 + (2 * C₁) * 1 := by
        rw [norm_verticalUnit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hlam.1])]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hlam.2 (hδ_d1 y hy) (norm_nonneg _) zero_le_two) zero_le_one)
    _ = 1 + 2 * C₁ := by ring

private lemma steinF1_eq {n : ℕ} (δ φ : Euclid n → ℝ) (y : Euclid n) (lam : ℝ) :
    steinF1 δ φ y lam =
      steinKernel lam • ((fderiv ℝ φ (steinPt δ y lam)).comp (steinJac δ y lam)) := by
  ext v
  simp only [steinF1, steinJac, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul,
    smul_eq_mul]
  ring

private lemma steinExt_hasFDerivAt_and_contDiffOn {n : ℕ} {U : Set (Euclid n)} (hU_open : IsOpen U)
    {δ : Euclid n → ℝ} (hδ_cd2 : ContDiffOn ℝ 2 δ U) {φ : Euclid n → ℝ} (hφ_cd : ContDiff ℝ 2 φ) :
    (∀ y ∈ U, HasFDerivAt (steinExt δ φ) (∫ lam in Icc (1 : ℝ) 2, steinF1 δ φ y lam) y) ∧
    (∀ y ∈ U, fderiv ℝ (fderiv ℝ (steinExt δ φ)) y = ∫ lam in Icc (1 : ℝ) 2, steinF2 δ φ y lam) ∧
    ContDiffOn ℝ 2 (steinExt δ φ) U := by
  have hδ_cd1 : ContDiffOn ℝ 1 (fderiv ℝ δ) U := hδ_cd2.fderiv_of_isOpen hU_open le_rfl
  have hδ_c2 : ContinuousOn (fderiv ℝ (fderiv ℝ δ)) U :=
    hδ_cd1.continuousOn_fderiv_of_isOpen hU_open le_rfl
  have hφ_cd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_cd.fderiv_right (m := 1) (by norm_num)
  have hφ_c2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ_cd1.continuous_fderiv (by norm_num)
  have hsub_u : U ×ˢ Icc (1 : ℝ) 2 ⊆ U ×ˢ (univ : Set ℝ) := prod_mono Subset.rfl (subset_univ _)
  have hfst_u : MapsTo Prod.fst (U ×ˢ (univ : Set ℝ)) U := fun _ hq ↦ hq.1
  have hp_u : ContinuousOn (fun q : Euclid n × ℝ ↦ steinPt δ q.1 q.2) (U ×ˢ univ) :=
    continuous_fst.continuousOn.sub
      ((continuous_snd.continuousOn.mul
        (hδ_cd2.continuousOn.comp continuous_fst.continuousOn hfst_u)).smul continuousOn_const)
  have hL_u : ContinuousOn (fun q : Euclid n × ℝ ↦ steinJac δ q.1 q.2) (U ×ˢ univ) := by
    have hsmul : Continuous (fun f : Euclid n →L[ℝ] ℝ ↦ f.smulRight (verticalUnit n)) :=
      ((ContinuousLinearMap.smulRightL ℝ (Euclid n) (Euclid n)).flip (verticalUnit n)).continuous
    exact continuousOn_const.sub (hsmul.continuousOn.comp
      (continuous_snd.continuousOn.smul
        (hδ_cd1.continuousOn.comp continuous_fst.continuousOn hfst_u)) fun _ _ ↦ mem_univ _)
  have hp_cont : ContinuousOn (fun q : Euclid n × ℝ ↦ steinPt δ q.1 q.2) (U ×ˢ Icc 1 2) :=
    hp_u.mono hsub_u
  have hp_deriv : ∀ y ∈ U, ∀ lam : ℝ,
      HasFDerivAt (fun z ↦ steinPt δ z lam) (steinJac δ y lam) y := fun y hy lam ↦ by
    have hδ_at : HasFDerivAt δ (fderiv ℝ δ y) y :=
      ((hδ_cd2.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    exact (hasFDerivAt_id y).fun_sub ((hδ_at.const_mul lam).smul_const (verticalUnit n))
  have hF₀_deriv : ∀ y ∈ U, ∀ lam : ℝ,
      HasFDerivAt (fun z ↦ steinKernel lam * φ (steinPt δ z lam)) (steinF1 δ φ y lam) y :=
    fun y hy lam ↦ by
      have hφ_at : HasFDerivAt φ (fderiv ℝ φ (steinPt δ y lam)) (steinPt δ y lam) :=
        (hφ_cd.differentiable (by norm_num) _).hasFDerivAt
      have hcomp := (hφ_at.comp y (hp_deriv y hy lam)).const_mul (steinKernel lam)
      rwa [← steinF1_eq δ φ y lam] at hcomp
  have hF₁_u : ContinuousOn (steinF1 δ φ).uncurry (U ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : Euclid n × ℝ ↦
        steinKernel q.2 • fderiv ℝ φ (steinPt δ q.1 q.2)) (U ×ˢ univ) :=
      (contDiff_steinKernel.continuous.comp continuous_snd).continuousOn.smul
        (hφ_cd1.continuous.continuousOn.comp hp_u fun _ _ ↦ mem_univ _)
    have h2 : ContinuousOn (fun q : Euclid n × ℝ ↦
        (q.2 * steinKernel q.2 * (fderiv ℝ φ (steinPt δ q.1 q.2) (verticalUnit n))) •
          fderiv ℝ δ q.1) (U ×ˢ univ) := by
      have heval : Continuous (fun l : Euclid n →L[ℝ] ℝ ↦ l (verticalUnit n)) :=
        (ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).continuous
      exact ((continuous_snd.continuousOn.mul
          (contDiff_steinKernel.continuous.comp continuous_snd).continuousOn).mul
          (heval.continuousOn.comp
            (hφ_cd1.continuous.continuousOn.comp hp_u fun _ _ ↦ mem_univ _)
            fun _ _ ↦ mem_univ _)).smul
        (hδ_cd1.continuousOn.comp continuous_fst.continuousOn hfst_u)
    exact h1.sub h2
  have hF₁_cont : ContinuousOn (steinF1 δ φ).uncurry (U ×ˢ Icc 1 2) := hF₁_u.mono hsub_u
  have hd1 : ∀ y ∈ U,
      HasFDerivAt (steinExt δ φ) (∫ lam in Icc (1 : ℝ) 2, steinF1 δ φ y lam) y := by
    intro y hy
    have hF₀_cont : ContinuousOn (fun q : Euclid n × ℝ ↦ steinKernel q.2 * φ (steinPt δ q.1 q.2))
        (U ×ˢ Icc 1 2) :=
      (contDiff_steinKernel.continuous.comp continuous_snd).continuousOn.mul
        (hφ_cd.continuous.continuousOn.comp hp_cont fun _ _ ↦ mem_univ _)
    have hF₀_fderiv_cont : ContinuousOn
        (fun q : Euclid n × ℝ ↦ fderiv ℝ (fun z ↦ steinKernel q.2 * φ (steinPt δ z q.2)) q.1)
        (U ×ˢ Icc 1 2) :=
      hF₁_cont.congr fun q hq ↦ (hF₀_deriv q.1 hq.1 q.2).fderiv
    have hset := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
      (F := fun z lam ↦ steinKernel lam * φ (steinPt δ z lam))
      (hU_open.mem_nhds hy) isCompact_Icc measurableSet_Icc volume_Icc_one_two_ne_top Subset.rfl
      hF₀_cont (fun lam _ z hz ↦ (hF₀_deriv z hz lam).differentiableAt.differentiableWithinAt)
      hF₀_fderiv_cont
    have hval : (∫ lam in Icc (1 : ℝ) 2,
          fderiv ℝ (fun z ↦ steinKernel lam * φ (steinPt δ z lam)) y) =
        ∫ lam in Icc (1 : ℝ) 2, steinF1 δ φ y lam :=
      setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ (hF₀_deriv y hy lam).fderiv
    rwa [hval] at hset
  have hF₁_deriv : ∀ y ∈ U, ∀ lam : ℝ,
      HasFDerivAt (fun z ↦ steinF1 δ φ z lam) (steinF2 δ φ y lam) y := fun y hy lam ↦ by
    have hφ1_at : HasFDerivAt (fderiv ℝ φ)
        (fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)) (steinPt δ y lam) :=
      (hφ_cd1.differentiable (by norm_num) _).hasFDerivAt
    have hp_at := hp_deriv y hy lam
    have hterm1 : HasFDerivAt (fun z ↦ steinKernel lam • fderiv ℝ φ (steinPt δ z lam))
        (steinT1 δ φ y lam) y := (hφ1_at.comp y hp_at).const_smul (steinKernel lam)
    have ha_at : HasFDerivAt
        (fun z ↦ lam * steinKernel lam * (fderiv ℝ φ (steinPt δ z lam) (verticalUnit n)))
        (steinA' δ φ y lam) y :=
      (((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).hasFDerivAt.comp
        (steinPt δ y lam) hφ1_at).comp y hp_at).const_mul (lam * steinKernel lam)
    have hδ1_at : HasFDerivAt (fderiv ℝ δ) (fderiv ℝ (fderiv ℝ δ) y) y :=
      ((hδ_cd1.contDiffAt (hU_open.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    have hsub := hterm1.fun_sub (ha_at.fun_smul hδ1_at)
    have heq : steinT1 δ φ y lam -
        ((lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))) •
          fderiv ℝ (fderiv ℝ δ) y + (steinA' δ φ y lam).smulRight (fderiv ℝ δ y)) =
        steinF2 δ φ y lam := by dsimp only [steinF2, steinT2, steinT3]; abel
    rwa [heq] at hsub
  have hF₂_u : ContinuousOn (steinF2 δ φ).uncurry (U ×ˢ univ) := by
    have hφ2_u : ContinuousOn (fun q : Euclid n × ℝ ↦
        fderiv ℝ (fderiv ℝ φ) (steinPt δ q.1 q.2)) (U ×ˢ univ) :=
      hφ_c2.continuousOn.comp hp_u fun _ _ ↦ mem_univ _
    have hcomp_cont := (ContinuousLinearMap.compL ℝ (Euclid n) (Euclid n)
      (Euclid n →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
    have hT₁_u : ContinuousOn (steinT1 δ φ).uncurry (U ×ˢ univ) :=
      (contDiff_steinKernel.continuous.comp continuous_snd).continuousOn.smul
        (hcomp_cont.continuousOn.comp (hφ2_u.prodMk hL_u) fun _ _ ↦ mem_univ _)
    have ha'_u : ContinuousOn (steinA' δ φ).uncurry (U ×ˢ univ) := by
      have hpost : Continuous
          (fun l : Euclid n →L[ℝ] Euclid n →L[ℝ] ℝ ↦
            (ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp l) :=
        ((ContinuousLinearMap.compL ℝ (Euclid n) (Euclid n →L[ℝ] ℝ) ℝ)
          (ContinuousLinearMap.apply ℝ ℝ (verticalUnit n))).continuous
      have hcomp2 := (ContinuousLinearMap.compL ℝ (Euclid n) (Euclid n) ℝ)
        |>.isBoundedBilinearMap.continuous
      exact (continuous_snd.continuousOn.mul
        (contDiff_steinKernel.continuous.comp continuous_snd).continuousOn).smul
        (hcomp2.continuousOn.comp
          ((hpost.continuousOn.comp hφ2_u fun _ _ ↦ mem_univ _).prodMk hL_u)
          fun _ _ ↦ mem_univ _)
    have hT₂_u : ContinuousOn (steinT2 δ φ).uncurry (U ×ˢ univ) := by
      have hsr := (ContinuousLinearMap.smulRightL ℝ (Euclid n)
        (Euclid n →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
      exact hsr.continuousOn.comp
        (ha'_u.prodMk (hδ_cd1.continuousOn.comp continuous_fst.continuousOn hfst_u))
        fun _ _ ↦ mem_univ _
    have hT₃_u : ContinuousOn (steinT3 δ φ).uncurry (U ×ˢ univ) := by
      have heval : Continuous (fun l : Euclid n →L[ℝ] ℝ ↦ l (verticalUnit n)) :=
        (ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).continuous
      exact ((continuous_snd.continuousOn.mul
          (contDiff_steinKernel.continuous.comp continuous_snd).continuousOn).mul
          (heval.continuousOn.comp
            (hφ_cd1.continuous.continuousOn.comp hp_u fun _ _ ↦ mem_univ _)
            fun _ _ ↦ mem_univ _)).smul
        (hδ_c2.comp continuous_fst.continuousOn hfst_u)
    exact (hT₁_u.sub hT₂_u).sub hT₃_u
  have hF₂_cont : ContinuousOn (steinF2 δ φ).uncurry (U ×ˢ Icc 1 2) := hF₂_u.mono hsub_u
  have hd2 : ∀ y ∈ U,
      HasFDerivAt (fun z ↦ ∫ lam in Icc (1 : ℝ) 2, steinF1 δ φ z lam)
        (∫ lam in Icc (1 : ℝ) 2, steinF2 δ φ y lam) y := fun y hy ↦ by
    have hF₁_fderiv_cont : ContinuousOn
        (fun q : Euclid n × ℝ ↦ fderiv ℝ (fun z ↦ steinF1 δ φ z q.2) q.1) (U ×ˢ Icc 1 2) :=
      hF₂_cont.congr fun q hq ↦ (hF₁_deriv q.1 hq.1 q.2).fderiv
    have hset := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
      (hU_open.mem_nhds hy) isCompact_Icc measurableSet_Icc volume_Icc_one_two_ne_top Subset.rfl
      hF₁_cont (fun lam _ z hz ↦ (hF₁_deriv z hz lam).differentiableAt.differentiableWithinAt)
      hF₁_fderiv_cont
    have hval : (∫ lam in Icc (1 : ℝ) 2, fderiv ℝ (fun z ↦ steinF1 δ φ z lam) y) =
        ∫ lam in Icc (1 : ℝ) 2, steinF2 δ φ y lam :=
      setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ (hF₁_deriv y hy lam).fderiv
    rwa [hval] at hset
  have hc2 : ContinuousOn (fun y : Euclid n ↦ ∫ lam in Icc (1 : ℝ) 2, steinF2 δ φ y lam) U := by
    have hzero : ∀ y lam, lam ∉ Icc (1 : ℝ) 2 → steinF2 δ φ y lam = 0 := fun y lam hlam ↦ by
      simp [steinF2, steinT1, steinT2, steinT3, steinA',
        steinKernel_eq_zero_of_not_mem_Icc_one_two hlam]
    refine (continuousOn_integral_of_compact_support
      (isCompact_Icc (a := (1 : ℝ)) (b := 2)) hF₂_u fun y lam _ hlam ↦ hzero y lam hlam).congr
      fun y _ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun lam hlam ↦ hzero y lam hlam
  have hd2_eq : ∀ y ∈ U,
      fderiv ℝ (fderiv ℝ (steinExt δ φ)) y = ∫ lam in Icc (1 : ℝ) 2, steinF2 δ φ y lam :=
    fun y hy ↦ ((hd2 y hy).congr_of_eventuallyEq
      (by filter_upwards [hU_open.mem_nhds hy] with z hz; exact (hd1 z hz).fderiv)).fderiv
  exact ⟨hd1, hd2_eq, contDiffOn_two_of_hasFDerivAt hU_open hd1 hd2 hc2⟩

private lemma steinExt_second_deriv_bound {n : ℕ} {U : Set (Euclid n)} {δ : Euclid n → ℝ}
    {C₁ C₂ S : ℝ} (hC₁ : 0 ≤ C₁) (hS_nn : 0 ≤ S)
    (hS_bd : ∀ lam ∈ Icc (1 : ℝ) 2, |steinKernel lam| ≤ S)
    (hδ_pos : ∀ y ∈ U, 0 < δ y)
    (hδ_d1 : ∀ y ∈ U, ‖fderiv ℝ δ y‖ ≤ C₁)
    (hδ_d2 : ∀ y ∈ U, δ y * ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C₂)
    {φ : Euclid n → ℝ} (hφ_cd : ContDiff ℝ 2 φ)
    (hd2_eq : ∀ y ∈ U, fderiv ℝ (fderiv ℝ (steinExt δ φ)) y =
      ∫ lam in Icc (1 : ℝ) 2, steinF2 δ φ y lam) :
    ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ (steinExt δ φ)) y‖ ≤
      (S * (1 + 2 * C₁) * (1 + 2 * C₁) + 2 * S * C₂) *
        ∫ lam in Icc (1 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by
  have hφ_cd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_cd.fderiv_right (m := 1) (by norm_num)
  have hφ_c2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ_cd1.continuous_fderiv (by norm_num)
  intro y hy
  rw [hd2_eq y hy]
  have hcont_p1 : Continuous (fun lam : ℝ ↦ steinPt δ y lam) := continuous_steinPt δ y
  have hcont_n2 : Continuous (fun lam : ℝ ↦ ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖) :=
    (hφ_c2.comp hcont_p1).norm
  have hL_c : Continuous (fun lam : ℝ ↦ steinJac δ y lam) := by
    have hsr : Continuous (fun f : Euclid n →L[ℝ] ℝ ↦ f.smulRight (verticalUnit n)) :=
      ((ContinuousLinearMap.smulRightL ℝ (Euclid n) (Euclid n)).flip (verticalUnit n)).continuous
    exact continuous_const.sub (hsr.comp (continuous_id.smul continuous_const))
  have hT₁_int : IntegrableOn (fun lam : ℝ ↦ steinT1 δ φ y lam) (Icc 1 2) volume := by
    have hcomp_cont := (ContinuousLinearMap.compL ℝ (Euclid n) (Euclid n)
      (Euclid n →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
    exact (contDiff_steinKernel.continuous.smul (hcomp_cont.comp
      ((hφ_c2.comp hcont_p1).prodMk hL_c))).continuousOn.integrableOn_Icc
  have hT₂_int : IntegrableOn (fun lam : ℝ ↦ steinT2 δ φ y lam) (Icc 1 2) volume := by
    have hsr : Continuous (fun f : Euclid n →L[ℝ] ℝ ↦ f.smulRight (fderiv ℝ δ y)) :=
      ((ContinuousLinearMap.smulRightL ℝ (Euclid n) (Euclid n →L[ℝ] ℝ)).flip _).continuous
    have hpost : Continuous
        (fun l : Euclid n →L[ℝ] Euclid n →L[ℝ] ℝ ↦
          (ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp l) :=
      ((ContinuousLinearMap.compL ℝ (Euclid n) (Euclid n →L[ℝ] ℝ) ℝ)
        (ContinuousLinearMap.apply ℝ ℝ (verticalUnit n))).continuous
    have hcomp2 := (ContinuousLinearMap.compL ℝ (Euclid n) (Euclid n) ℝ)
      |>.isBoundedBilinearMap.continuous
    exact (hsr.comp ((continuous_id.mul contDiff_steinKernel.continuous).smul
      (hcomp2.comp ((hpost.comp (hφ_c2.comp hcont_p1)).prodMk hL_c))))
        |>.continuousOn.integrableOn_Icc
  have hT₃_c_cont : Continuous (fun lam : ℝ ↦
      lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))) :=
    (continuous_id.mul contDiff_steinKernel.continuous).mul
      ((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).continuous.comp
        (hφ_cd1.continuous.comp hcont_p1))
  have hT₃_int : IntegrableOn (fun lam : ℝ ↦ steinT3 δ φ y lam) (Icc 1 2) volume :=
    (hT₃_c_cont.smul continuous_const).continuousOn.integrableOn_Icc
  have hT12_int : IntegrableOn (fun lam ↦ steinT1 δ φ y lam - steinT2 δ φ y lam) (Icc 1 2) volume :=
    hT₁_int.sub hT₂_int
  have hsplit : (∫ lam in Icc (1 : ℝ) 2, steinF2 δ φ y lam) =
      (∫ lam in Icc (1 : ℝ) 2, steinT1 δ φ y lam) -
        (∫ lam in Icc (1 : ℝ) 2, steinT2 δ φ y lam) -
        (∫ lam in Icc (1 : ℝ) 2, steinT3 δ φ y lam) := by
    change (∫ lam in Icc (1 : ℝ) 2, (steinT1 δ φ y lam - steinT2 δ φ y lam) -
      steinT3 δ φ y lam) = _
    rw [integral_sub hT12_int hT₃_int, integral_sub hT₁_int hT₂_int]
  rw [hsplit]
  have hnorm1 : ‖∫ lam in Icc (1 : ℝ) 2, steinT1 δ φ y lam‖ ≤
      (S * (1 + 2 * C₁)) * ∫ lam in Icc (1 : ℝ) 2,
        ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by
    calc ‖∫ lam in Icc (1 : ℝ) 2, steinT1 δ φ y lam‖
        ≤ ∫ lam in Icc (1 : ℝ) 2, ‖steinT1 δ φ y lam‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ lam in Icc (1 : ℝ) 2,
            (S * (1 + 2 * C₁)) * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by
          refine setIntegral_mono_on hT₁_int.norm
            (hcont_n2.continuousOn.integrableOn_Icc.const_mul _) measurableSet_Icc fun lam hlam ↦ ?_
          rw [steinT1, norm_smul, Real.norm_eq_abs]
          calc |steinKernel lam| *
                ‖(fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)).comp (steinJac δ y lam)‖
              ≤ S * (‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ * ‖steinJac δ y lam‖) :=
                mul_le_mul (hS_bd lam hlam) (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg _) hS_nn
            _ ≤ S * (‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ * (1 + 2 * C₁)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (steinJac_norm_le hδ_d1 hy hlam) (norm_nonneg _)) hS_nn
            _ = (S * (1 + 2 * C₁)) * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by ring
      _ = _ := integral_const_mul _ _
  have hnorm2 : ‖∫ lam in Icc (1 : ℝ) 2, steinT2 δ φ y lam‖ ≤
      (2 * S * C₁ * (1 + 2 * C₁)) * ∫ lam in Icc (1 : ℝ) 2,
        ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by
    have happ_le : ‖ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun l ↦ by
        rw [one_mul]
        exact (l.le_opNorm (verticalUnit n)).trans (by rw [norm_verticalUnit, mul_one])
    calc ‖∫ lam in Icc (1 : ℝ) 2, steinT2 δ φ y lam‖
        ≤ ∫ lam in Icc (1 : ℝ) 2, ‖steinT2 δ φ y lam‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ lam in Icc (1 : ℝ) 2,
            (2 * S * C₁ * (1 + 2 * C₁)) * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by
          refine setIntegral_mono_on hT₂_int.norm
            (hcont_n2.continuousOn.integrableOn_Icc.const_mul _) measurableSet_Icc fun lam hlam ↦ ?_
          have ha'_le : ‖steinA' δ φ y lam‖ ≤
              (2 * S * (1 + 2 * C₁)) * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by
            rw [steinA', norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hlam.1])]
            have hcomp_le : ‖((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp
                (fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam))).comp (steinJac δ y lam)‖ ≤
                ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ * (1 + 2 * C₁) := by
              calc _ ≤ ‖(ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp
                    (fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam))‖ * ‖steinJac δ y lam‖ :=
                      ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ (‖ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)‖ *
                      ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖) * (1 + 2 * C₁) :=
                      mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _)
                        (steinJac_norm_le hδ_d1 hy hlam)
                        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ ≤ (1 * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖) * (1 + 2 * C₁) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right happ_le (norm_nonneg _)) (by linarith)
                _ = ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ * (1 + 2 * C₁) := by ring
            calc lam * |steinKernel lam| * _
                ≤ (2 * S) * (‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ * (1 + 2 * C₁)) :=
                  mul_le_mul (mul_le_mul hlam.2 (hS_bd lam hlam) (abs_nonneg _) zero_le_two)
                    hcomp_le (norm_nonneg _) (by positivity)
              _ = (2 * S * (1 + 2 * C₁)) * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by ring
          calc ‖(steinA' δ φ y lam).smulRight (fderiv ℝ δ y)‖
              = ‖steinA' δ φ y lam‖ * ‖fderiv ℝ δ y‖ :=
                ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ ((2 * S * (1 + 2 * C₁)) * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖) * C₁ :=
                mul_le_mul ha'_le (hδ_d1 y hy) (norm_nonneg _) (by positivity)
            _ = (2 * S * C₁ * (1 + 2 * C₁)) * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by ring
      _ = _ := integral_const_mul _ _
  have hnorm3 : ‖∫ lam in Icc (1 : ℝ) 2, steinT3 δ φ y lam‖ ≤
      (2 * S * C₂) * ∫ lam in Icc (1 : ℝ) 2,
        ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ := by
    have hpull : (∫ lam in Icc (1 : ℝ) 2, steinT3 δ φ y lam) =
        (∫ lam in Icc (1 : ℝ) 2,
          lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))) •
          fderiv ℝ (fderiv ℝ δ) y :=
      integral_smul_const _ _
    have hsub_const : (∫ lam in Icc (1 : ℝ) 2,
          lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))) =
        ∫ lam in Icc (1 : ℝ) 2,
          lam * steinKernel lam *
            (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
              fderiv ℝ φ (steinPt δ y 1) (verticalUnit n)) := by
      have hconst_int : IntegrableOn (fun lam : ℝ ↦
          lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y 1) (verticalUnit n)))
          (Icc 1 2) volume :=
        ((continuous_id.mul contDiff_steinKernel.continuous).mul continuous_const)
          |>.continuousOn.integrableOn_Icc
      have hzero : (∫ lam in Icc (1 : ℝ) 2,
          lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y 1) (verticalUnit n))) = 0 := by
        rw [integral_mul_const, setIntegral_mul_steinKernel_Icc, zero_mul]
      have hfn : (fun lam : ℝ ↦ lam * steinKernel lam *
          (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
            fderiv ℝ φ (steinPt δ y 1) (verticalUnit n))) =
          fun lam ↦ lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n)) -
            lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y 1) (verticalUnit n)) := by
        ext lam; ring
      rw [hfn, integral_sub hT₃_c_cont.continuousOn.integrableOn_Icc hconst_int, hzero, sub_zero]
    have hftc : ∀ lam ∈ Icc (1 : ℝ) 2,
        |fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
          fderiv ℝ φ (steinPt δ y 1) (verticalUnit n)| ≤
          δ y * ∫ t in Icc (1 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t)‖ := fun lam hlam ↦ by
      let g : ℝ → ℝ := fun t ↦ fderiv ℝ φ (steinPt δ y t) (verticalUnit n)
      let g' : ℝ → ℝ := fun t ↦
        -(δ y * (fderiv ℝ (fderiv ℝ φ) (steinPt δ y t) (verticalUnit n) (verticalUnit n)))
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
        have hφ1_t : HasFDerivAt (fun z ↦ fderiv ℝ φ z (verticalUnit n))
            ((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp
              (fderiv ℝ (fderiv ℝ φ) (steinPt δ y t))) (steinPt δ y t) :=
          (ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).hasFDerivAt.comp (steinPt δ y t)
            (hφ_cd1.differentiable (by norm_num) _).hasFDerivAt
        have hc := hφ1_t.comp_hasDerivAt t (hasDerivAt_steinPt δ y t)
        have hval : ((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp
            (fderiv ℝ (fderiv ℝ φ) (steinPt δ y t))) (-(δ y • verticalUnit n)) = g' t := by
          simp [g', map_neg, map_smul, smul_eq_mul]
        rwa [hval] at hc
      have hg'_cont : Continuous g' := by
        have hev2 : Continuous (fun l : Euclid n →L[ℝ] Euclid n →L[ℝ] ℝ ↦
            l (verticalUnit n) (verticalUnit n)) :=
          ((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).comp
            (ContinuousLinearMap.apply ℝ (Euclid n →L[ℝ] ℝ) (verticalUnit n))).continuous
        exact (continuous_const.mul (hev2.comp (hφ_c2.comp hcont_p1))).neg
      have hsub_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (1 : ℝ)) (b := lam) (f := g) (f' := g')
        (fun t _ ↦ hg_deriv t) (hg'_cont.intervalIntegrable 1 lam)
      rw [← hsub_eq, intervalIntegral.integral_of_le hlam.1]
      calc |∫ t in Ioc (1 : ℝ) lam, g' t|
          ≤ ∫ t in Ioc (1 : ℝ) lam, |g' t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioc (1 : ℝ) lam, δ y * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t)‖ := by
            refine setIntegral_mono_on
              (hg'_cont.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              ((hcont_n2.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
              measurableSet_Ioc fun t _ ↦ ?_
            have hnn : 0 ≤ δ y := (hδ_pos y hy).le
            rw [abs_neg, abs_mul, abs_of_nonneg hnn]
            refine mul_le_mul_of_nonneg_left ?_ hnn
            rw [← Real.norm_eq_abs]
            calc ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t) (verticalUnit n) (verticalUnit n)‖
                ≤ ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t) (verticalUnit n)‖ * ‖verticalUnit n‖ :=
                  ContinuousLinearMap.le_opNorm _ (verticalUnit n)
              _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t)‖ * ‖verticalUnit n‖) *
                    ‖verticalUnit n‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ (verticalUnit n))
                    (norm_nonneg _)
              _ = ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t)‖ := by rw [norm_verticalUnit]; ring
        _ ≤ ∫ t in Icc (1 : ℝ) 2, δ y * ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t)‖ :=
            setIntegral_mono_set (hcont_n2.continuousOn.integrableOn_Icc.const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (hδ_pos y hy).le (norm_nonneg _))
              (Eventually.of_forall fun _ ht ↦ ⟨ht.1.le, ht.2.trans hlam.2⟩)
        _ = δ y * ∫ t in Icc (1 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t)‖ :=
            integral_const_mul _ _
    let I₂ : ℝ := ∫ t in Icc (1 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y t)‖
    have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have hcoeff_le : |∫ lam in Icc (1 : ℝ) 2,
          lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))| ≤
        (2 * S * δ y) * I₂ := by
      rw [hsub_const]
      have hcont_diff : Continuous (fun lam : ℝ ↦
          lam * steinKernel lam *
            (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
              fderiv ℝ φ (steinPt δ y 1) (verticalUnit n))) :=
        (continuous_id.mul contDiff_steinKernel.continuous).mul
          (((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).continuous.comp
            (hφ_cd1.continuous.comp hcont_p1)).sub continuous_const)
      calc |∫ lam in Icc (1 : ℝ) 2,
            lam * steinKernel lam *
              (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
                fderiv ℝ φ (steinPt δ y 1) (verticalUnit n))|
          ≤ ∫ lam in Icc (1 : ℝ) 2,
              |lam * steinKernel lam *
                (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
                  fderiv ℝ φ (steinPt δ y 1) (verticalUnit n))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _lam in Icc (1 : ℝ) 2, (2 * S * δ y) * I₂ := by
            refine setIntegral_mono_on hcont_diff.abs.continuousOn.integrableOn_Icc
              (integrableOn_const volume_Icc_one_two_ne_top) measurableSet_Icc fun lam hlam ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hlam.1])]
            calc lam * |steinKernel lam| *
                  |fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
                    fderiv ℝ φ (steinPt δ y 1) (verticalUnit n)|
                ≤ (2 * S) * (δ y * I₂) :=
                  mul_le_mul (mul_le_mul hlam.2 (hS_bd lam hlam) (abs_nonneg _) zero_le_two)
                    (hftc lam hlam) (abs_nonneg _) (by positivity)
              _ = (2 * S * δ y) * I₂ := by ring
        _ = (2 * S * δ y) * I₂ := by
            rw [setIntegral_const, smul_eq_mul, volume_real_Icc_one_two, one_mul]
    rw [hpull, norm_smul, Real.norm_eq_abs]
    calc |∫ lam in Icc (1 : ℝ) 2,
          lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))| *
            ‖fderiv ℝ (fderiv ℝ δ) y‖
        ≤ ((2 * S * δ y) * I₂) * ‖fderiv ℝ (fderiv ℝ δ) y‖ :=
          mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      _ = (2 * S * (δ y * ‖fderiv ℝ (fderiv ℝ δ) y‖)) * I₂ := by ring
      _ ≤ (2 * S * C₂) * I₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hδ_d2 y hy) (by positivity)) hI₂_nn
  calc ‖(∫ lam in Icc (1 : ℝ) 2, steinT1 δ φ y lam) - (∫ lam in Icc (1 : ℝ) 2, steinT2 δ φ y lam) -
        (∫ lam in Icc (1 : ℝ) 2, steinT3 δ φ y lam)‖
      ≤ ‖(∫ lam in Icc (1 : ℝ) 2, steinT1 δ φ y lam) -
          (∫ lam in Icc (1 : ℝ) 2, steinT2 δ φ y lam)‖ +
          ‖∫ lam in Icc (1 : ℝ) 2, steinT3 δ φ y lam‖ := norm_sub_le _ _
    _ ≤ ‖∫ lam in Icc (1 : ℝ) 2, steinT1 δ φ y lam‖ +
          ‖∫ lam in Icc (1 : ℝ) 2, steinT2 δ φ y lam‖ +
          ‖∫ lam in Icc (1 : ℝ) 2, steinT3 δ φ y lam‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by linarith [hnorm1, hnorm2, hnorm3]

private lemma steinExt_taylor_bounds {n : ℕ} {U : Set (Euclid n)} {δ : Euclid n → ℝ}
    {C₁ S A₂ : ℝ} (hC₁ : 0 ≤ C₁) (hS_nn : 0 ≤ S) (hA₂ : 0 ≤ A₂)
    (hS_bd : ∀ lam ∈ Icc (1 : ℝ) 2, |steinKernel lam| ≤ S)
    (hδ_pos : ∀ y ∈ U, 0 < δ y)
    (hδ_d1 : ∀ y ∈ U, ‖fderiv ℝ δ y‖ ≤ C₁)
    {φ : Euclid n → ℝ} (hφ_cd : ContDiff ℝ 2 φ)
    {M₂ : ℝ} (hM₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    (hd1 : ∀ y ∈ U, HasFDerivAt (steinExt δ φ) (∫ lam in Icc (1 : ℝ) 2, steinF1 δ φ y lam) y)
    (hbd2 : ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ (steinExt δ φ)) y‖ ≤
      A₂ * ∫ lam in Icc (1 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖) :
    ∃ D₀ D₁ D₂ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      (∀ y ∈ U, |steinExt δ φ y - φ y| ≤ D₀ * (δ y) ^ 2) ∧
      (∀ y ∈ U, ‖fderiv ℝ (steinExt δ φ) y - fderiv ℝ φ y‖ ≤ D₁ * δ y) ∧
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ (steinExt δ φ)) y - fderiv ℝ (fderiv ℝ φ) y‖ ≤ D₂) := by
  have hφ_cd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_cd.fderiv_right (m := 1) (by norm_num)
  have hφ_c2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ_cd1.continuous_fderiv (by norm_num)
  let M_raw : ℝ := max M₂ 0
  have hM_raw_nn : 0 ≤ M_raw := le_max_right _ _
  have hφ_d2_bd : ∀ z : Euclid n, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M_raw := fun z ↦
    (hM₂ z).trans (le_max_left _ _)
  refine ⟨4 * S * M_raw, S * (2 + 4 * C₁) * M_raw, (A₂ + 1) * M_raw,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro y hy
    have hδnn : 0 ≤ δ y := (hδ_pos y hy).le
    have hcont_p1 : Continuous (fun lam : ℝ ↦ steinPt δ y lam) := continuous_steinPt δ y
    let h : ℝ → ℝ := fun t ↦ φ (steinPt δ y t)
    let h' : ℝ → ℝ := fun t ↦ -(δ y * (fderiv ℝ φ (steinPt δ y t) (verticalUnit n)))
    have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
      have hc := ((hφ_cd.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_steinPt δ y t)
      have hval : fderiv ℝ φ (steinPt δ y t) (-(δ y • verticalUnit n)) = h' t := by
        simp [h', map_neg, map_smul, smul_eq_mul]
      rwa [hval] at hc
    have hrem : ∀ lam ∈ Icc (1 : ℝ) 2, |h lam - h 0 - lam * h' 0| ≤ 4 * M_raw * (δ y) ^ 2 := by
      intro lam hlam
      let q : ℝ → ℝ := fun t ↦ h t - t * h' 0
      have hq_deriv : ∀ t ∈ Icc (0 : ℝ) lam, HasDerivAt q (h' t - h' 0) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ s * h' 0) (h' 0) t := by
          have h0 := (hasDerivAt_id t).mul_const (h' 0); rwa [one_mul] at h0
        exact (hh_deriv t).fun_sub hlin
      have hq_bd : ∀ t ∈ Icc (0 : ℝ) lam, ‖h' t - h' 0‖ ≤ 2 * M_raw * (δ y) ^ 2 := fun t ht ↦ by
        rw [Real.norm_eq_abs]
        have hsub : h' t - h' 0 =
            -(δ y * ((fderiv ℝ φ (steinPt δ y t) - fderiv ℝ φ y) (verticalUnit n))) := by
          dsimp [h', steinPt]; simp; ring
        rw [hsub, abs_neg, abs_mul, abs_of_nonneg hδnn]
        have hmvt : ‖fderiv ℝ φ (steinPt δ y t) - fderiv ℝ φ y‖ ≤
            M_raw * ‖steinPt δ y t - y‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ hφ_cd1.differentiable (by norm_num) z)
            (fun z _ ↦ hφ_d2_bd z) (mem_univ y) (mem_univ (steinPt δ y t))
        rw [← Real.norm_eq_abs]
        calc δ y * ‖(fderiv ℝ φ (steinPt δ y t) - fderiv ℝ φ y) (verticalUnit n)‖
            ≤ δ y * (‖fderiv ℝ φ (steinPt δ y t) - fderiv ℝ φ y‖ * ‖verticalUnit n‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ (verticalUnit n)) hδnn
          _ ≤ δ y * ((M_raw * (t * δ y)) * 1) := by
              rw [norm_verticalUnit, ← norm_steinPt_sub δ y ht.1 hδnn]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hmvt zero_le_one) hδnn
          _ = t * (M_raw * (δ y) ^ 2) := by ring
          _ ≤ 2 * (M_raw * (δ y) ^ 2) :=
              mul_le_mul_of_nonneg_right (ht.2.trans hlam.2) (mul_nonneg hM_raw_nn (sq_nonneg _))
          _ = 2 * M_raw * (δ y) ^ 2 := by ring
      have hmvt_q := (convex_Icc (0 : ℝ) lam).norm_image_sub_le_of_norm_deriv_le
        (fun t ht ↦ (hq_deriv t ht).differentiableAt)
        (fun t ht ↦ by rw [(hq_deriv t ht).deriv]; exact hq_bd t ht)
        ⟨le_rfl, by linarith [hlam.1]⟩ ⟨by linarith [hlam.1], le_rfl⟩
      have hlam_abs : |lam| = lam := abs_of_nonneg (by linarith [hlam.1])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, hlam_abs] at hmvt_q
      have hq_sub : q lam - q 0 = h lam - h 0 - lam * h' 0 := by dsimp [q]; ring
      rw [hq_sub] at hmvt_q
      calc |h lam - h 0 - lam * h' 0| ≤ (2 * M_raw * (δ y) ^ 2) * lam := hmvt_q
        _ ≤ (2 * M_raw * (δ y) ^ 2) * 2 := mul_le_mul_of_nonneg_left hlam.2 (by positivity)
        _ = 4 * M_raw * (δ y) ^ 2 := by ring
    have hdiff_eq : steinExt δ φ y - φ y =
        ∫ lam in Icc (1 : ℝ) 2, steinKernel lam * (h lam - h 0 - lam * h' 0) := by
      have h1 : IntegrableOn (fun lam : ℝ ↦ steinKernel lam * h lam) (Icc 1 2) volume :=
        (contDiff_steinKernel.continuous.mul (hφ_cd.continuous.comp hcont_p1))
          |>.continuousOn.integrableOn_Icc
      have h2 : IntegrableOn (fun lam : ℝ ↦ steinKernel lam * h 0) (Icc 1 2) volume :=
        (contDiff_steinKernel.continuous.mul continuous_const).continuousOn.integrableOn_Icc
      have h12 : IntegrableOn
          (fun lam : ℝ ↦ steinKernel lam * h lam - steinKernel lam * h 0) (Icc 1 2) volume :=
        h1.sub h2
      have h3 : IntegrableOn (fun lam : ℝ ↦ (lam * steinKernel lam) * h' 0) (Icc 1 2) volume :=
        ((continuous_id.mul contDiff_steinKernel.continuous).mul continuous_const)
          |>.continuousOn.integrableOn_Icc
      have hfn : (fun lam : ℝ ↦ steinKernel lam * (h lam - h 0 - lam * h' 0)) =
          fun lam ↦ (steinKernel lam * h lam - steinKernel lam * h 0) -
            (lam * steinKernel lam) * h' 0 := by ext lam; ring
      rw [hfn, integral_sub h12 h3, integral_sub h1 h2, integral_mul_const,
        setIntegral_steinKernel_Icc, one_mul, integral_mul_const,
        setIntegral_mul_steinKernel_Icc, zero_mul, sub_zero]
      simp [steinExt, h, steinPt]
    rw [hdiff_eq]
    have hcont_rem : Continuous (fun lam : ℝ ↦ steinKernel lam * (h lam - h 0 - lam * h' 0)) :=
      contDiff_steinKernel.continuous.mul
        (((hφ_cd.continuous.comp hcont_p1).sub continuous_const).sub
          (continuous_id.mul continuous_const))
    calc |∫ lam in Icc (1 : ℝ) 2, steinKernel lam * (h lam - h 0 - lam * h' 0)|
        ≤ ∫ lam in Icc (1 : ℝ) 2, |steinKernel lam * (h lam - h 0 - lam * h' 0)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _lam in Icc (1 : ℝ) 2, 4 * S * M_raw * (δ y) ^ 2 := by
          refine setIntegral_mono_on hcont_rem.abs.continuousOn.integrableOn_Icc
            (integrableOn_const volume_Icc_one_two_ne_top) measurableSet_Icc fun lam hlam ↦ ?_
          rw [abs_mul]
          calc |steinKernel lam| * |h lam - h 0 - lam * h' 0|
              ≤ S * (4 * M_raw * (δ y) ^ 2) :=
                mul_le_mul (hS_bd lam hlam) (hrem lam hlam) (abs_nonneg _) hS_nn
            _ = 4 * S * M_raw * (δ y) ^ 2 := by ring
      _ = 4 * S * M_raw * (δ y) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, volume_real_Icc_one_two, one_mul]
  · intro y hy
    have hδnn : 0 ≤ δ y := (hδ_pos y hy).le
    have hcont_p1 : Continuous (fun lam : ℝ ↦ steinPt δ y lam) := continuous_steinPt δ y
    rw [(hd1 y hy).fderiv]
    let g₁ : ℝ → (Euclid n →L[ℝ] ℝ) := fun lam ↦
      steinKernel lam • (fderiv ℝ φ (steinPt δ y lam) - fderiv ℝ φ y)
    let g₂ : ℝ → (Euclid n →L[ℝ] ℝ) := fun lam ↦
      (lam * steinKernel lam *
        (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
          fderiv ℝ φ y (verticalUnit n))) • fderiv ℝ δ y
    have hdiff_eq : (∫ lam in Icc (1 : ℝ) 2, steinF1 δ φ y lam) - fderiv ℝ φ y =
        ∫ lam in Icc (1 : ℝ) 2, (g₁ lam - g₂ lam) := by
      have ha : IntegrableOn
          (fun lam : ℝ ↦ steinKernel lam • fderiv ℝ φ (steinPt δ y lam)) (Icc 1 2) volume :=
        (contDiff_steinKernel.continuous.smul (hφ_cd1.continuous.comp hcont_p1))
          |>.continuousOn.integrableOn_Icc
      have hb : IntegrableOn (fun lam : ℝ ↦ steinKernel lam • fderiv ℝ φ y) (Icc 1 2) volume :=
        (contDiff_steinKernel.continuous.smul continuous_const).continuousOn.integrableOn_Icc
      have hc : IntegrableOn (fun lam : ℝ ↦
          (lam * steinKernel lam * (fderiv ℝ φ (steinPt δ y lam) (verticalUnit n))) •
            fderiv ℝ δ y) (Icc 1 2) volume :=
        (((continuous_id.mul contDiff_steinKernel.continuous).mul
          ((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).continuous.comp
            (hφ_cd1.continuous.comp hcont_p1))).smul continuous_const)
          |>.continuousOn.integrableOn_Icc
      have hd : IntegrableOn (fun lam : ℝ ↦
          (lam * steinKernel lam * (fderiv ℝ φ y (verticalUnit n))) • fderiv ℝ δ y)
          (Icc 1 2) volume :=
        (((continuous_id.mul contDiff_steinKernel.continuous).mul continuous_const).smul
          continuous_const).continuousOn.integrableOn_Icc
      have hfn : (fun lam : ℝ ↦ g₁ lam - g₂ lam) =
          fun lam ↦ (steinF1 δ φ y lam - steinKernel lam • fderiv ℝ φ y) +
            (lam * steinKernel lam * (fderiv ℝ φ y (verticalUnit n))) • fderiv ℝ δ y := by
        ext lam v; simp only [g₁, g₂, steinF1, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
      have hF₁_int : IntegrableOn (fun lam : ℝ ↦ steinF1 δ φ y lam) (Icc 1 2) volume := ha.sub hc
      have hF₁b_int : IntegrableOn
          (fun lam : ℝ ↦ steinF1 δ φ y lam - steinKernel lam • fderiv ℝ φ y) (Icc 1 2) volume :=
        hF₁_int.sub hb
      have hb_val : (∫ lam in Icc (1 : ℝ) 2, steinKernel lam • fderiv ℝ φ y) = fderiv ℝ φ y := by
        rw [integral_smul_const, setIntegral_steinKernel_Icc, one_smul]
      have hd_val : (∫ lam in Icc (1 : ℝ) 2,
          (lam * steinKernel lam * (fderiv ℝ φ y (verticalUnit n))) • fderiv ℝ δ y) = 0 := by
        rw [integral_smul_const, integral_mul_const, setIntegral_mul_steinKernel_Icc, zero_mul,
          zero_smul]
      rw [hfn, integral_add hF₁b_int hd, integral_sub hF₁_int hb, hb_val, hd_val, add_zero]
    rw [hdiff_eq]
    have hcont_g : Continuous (fun lam : ℝ ↦ g₁ lam - g₂ lam) :=
      (contDiff_steinKernel.continuous.smul
        ((hφ_cd1.continuous.comp hcont_p1).sub continuous_const)).sub
        (((continuous_id.mul contDiff_steinKernel.continuous).mul
          (((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).continuous.comp
            (hφ_cd1.continuous.comp hcont_p1)).sub continuous_const)).smul continuous_const)
    calc ‖∫ lam in Icc (1 : ℝ) 2, (g₁ lam - g₂ lam)‖
        ≤ ∫ lam in Icc (1 : ℝ) 2, ‖g₁ lam - g₂ lam‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _lam in Icc (1 : ℝ) 2, S * (2 + 4 * C₁) * M_raw * δ y := by
          refine setIntegral_mono_on hcont_g.norm.continuousOn.integrableOn_Icc
            (integrableOn_const volume_Icc_one_two_ne_top) measurableSet_Icc fun lam hlam ↦ ?_
          have hmvt : ‖fderiv ℝ φ (steinPt δ y lam) - fderiv ℝ φ y‖ ≤ 2 * M_raw * δ y := by
            have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
              (fun z _ ↦ hφ_cd1.differentiable (by norm_num) z)
              (fun z _ ↦ hφ_d2_bd z) (mem_univ y) (mem_univ (steinPt δ y lam))
            rw [norm_steinPt_sub δ y (by linarith [hlam.1]) hδnn] at h1
            calc _ ≤ M_raw * (lam * δ y) := h1
              _ ≤ M_raw * (2 * δ y) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam.2 hδnn) hM_raw_nn
              _ = 2 * M_raw * δ y := by ring
          have hg₁_bd : ‖g₁ lam‖ ≤ S * (2 * M_raw * δ y) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hS_bd lam hlam) hmvt (norm_nonneg _) hS_nn
          have hg₂_bd : ‖g₂ lam‖ ≤ (2 * S * (2 * M_raw * δ y)) * C₁ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (by linarith [hlam.1])]
            have hev_le : |fderiv ℝ φ (steinPt δ y lam) (verticalUnit n) -
                fderiv ℝ φ y (verticalUnit n)| ≤ 2 * M_raw * δ y := by
              change |(fderiv ℝ φ (steinPt δ y lam) - fderiv ℝ φ y) (verticalUnit n)| ≤ _
              rw [← Real.norm_eq_abs]
              exact (ContinuousLinearMap.le_opNorm _ (verticalUnit n)).trans
                (by rw [norm_verticalUnit, mul_one]; exact hmvt)
            exact mul_le_mul
              (mul_le_mul (mul_le_mul hlam.2 (hS_bd lam hlam) (abs_nonneg _) zero_le_two)
                hev_le (abs_nonneg _) (by positivity))
              (hδ_d1 y hy) (norm_nonneg _) (by positivity)
          calc ‖g₁ lam - g₂ lam‖ ≤ ‖g₁ lam‖ + ‖g₂ lam‖ := norm_sub_le _ _
            _ ≤ S * (2 * M_raw * δ y) + (2 * S * (2 * M_raw * δ y)) * C₁ :=
                add_le_add hg₁_bd hg₂_bd
            _ = S * (2 + 4 * C₁) * M_raw * δ y := by ring
      _ = S * (2 + 4 * C₁) * M_raw * δ y := by
          rw [setIntegral_const, smul_eq_mul, volume_real_Icc_one_two, one_mul]
  · intro y hy
    have hcont_n2 : Continuous (fun lam : ℝ ↦ ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖) :=
      (hφ_c2.comp (continuous_steinPt δ y)).norm
    have hint_bd : ∫ lam in Icc (1 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖ ≤ M_raw := by
      calc ∫ lam in Icc (1 : ℝ) 2, ‖fderiv ℝ (fderiv ℝ φ) (steinPt δ y lam)‖
          ≤ ∫ _lam in Icc (1 : ℝ) 2, M_raw :=
            setIntegral_mono_on hcont_n2.continuousOn.integrableOn_Icc
              (integrableOn_const volume_Icc_one_two_ne_top)
              measurableSet_Icc fun lam _ ↦ hφ_d2_bd (steinPt δ y lam)
        _ = M_raw := by rw [setIntegral_const, smul_eq_mul, volume_real_Icc_one_two, one_mul]
    calc ‖fderiv ℝ (fderiv ℝ (steinExt δ φ)) y - fderiv ℝ (fderiv ℝ φ) y‖
        ≤ ‖fderiv ℝ (fderiv ℝ (steinExt δ φ)) y‖ + ‖fderiv ℝ (fderiv ℝ φ) y‖ := norm_sub_le _ _
      _ ≤ A₂ * M_raw + M_raw :=
          add_le_add ((hbd2 y hy).trans (mul_le_mul_of_nonneg_left hint_bd hA₂)) (hφ_d2_bd y)
      _ = (A₂ + 1) * M_raw := by ring

/-- $C^2$ regularity, universal pointwise integral bounds (constants independent of $\varphi$),
and near-boundary Taylor bounds for `steinExt δ φ` on an open set $U \subseteq \mathbb{R}^{n+1}$. -/
public theorem steinExt_contDiffOn_and_bounds {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : IsOpen U) {δ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hδ_cd2 : ContDiffOn ℝ 2 δ U)
    (hδ_pos : ∀ y ∈ U, 0 < δ y)
    (hδ_d1 : ∀ y ∈ U, ‖fderiv ℝ δ y‖ ≤ C₁)
    (hδ_d2 : ∀ y ∈ U, δ y * ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C₂) :
    ∃ A₀ A₁ A₂ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      ∀ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        ContDiff ℝ 2 φ →
        (∃ M₂ : ℝ, ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂) →
        ContDiffOn ℝ 2 (steinExt δ φ) U ∧
        (∀ y ∈ U, |steinExt δ φ y| ≤
          A₀ * ∫ lam in Icc (1 : ℝ) 2,
            |φ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ))|) ∧
        (∀ y ∈ U, ‖fderiv ℝ (steinExt δ φ) y‖ ≤
          A₁ * ∫ lam in Icc (1 : ℝ) 2,
            ‖fderiv ℝ φ (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ))‖) ∧
        (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ (steinExt δ φ)) y‖ ≤
          A₂ * ∫ lam in Icc (1 : ℝ) 2,
            ‖fderiv ℝ (fderiv ℝ φ)
              (y - (lam * δ y) • EuclideanSpace.single (Fin.last n) (1 : ℝ))‖) ∧
        ∃ D₀ D₁ D₂ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
          (∀ y ∈ U, |steinExt δ φ y - φ y| ≤ D₀ * (δ y) ^ 2) ∧
          (∀ y ∈ U, ‖fderiv ℝ (steinExt δ φ) y - fderiv ℝ φ y‖ ≤ D₁ * δ y) ∧
          (∀ y ∈ U,
            ‖fderiv ℝ (fderiv ℝ (steinExt δ φ)) y - fderiv ℝ (fderiv ℝ φ) y‖ ≤ D₂) := by
  obtain ⟨S_raw, hS_raw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn contDiff_steinKernel.continuous.continuousOn
  let S : ℝ := max S_raw 0
  have hS_nn : 0 ≤ S := le_max_right _ _
  have hS_bd : ∀ lam ∈ Icc (1 : ℝ) 2, |steinKernel lam| ≤ S := fun lam hlam ↦
    (hS_raw lam hlam).trans (le_max_left _ _)
  let A₀ : ℝ := S
  let A₁ : ℝ := S * (1 + 2 * C₁)
  let A₂ : ℝ := S * (1 + 2 * C₁) * (1 + 2 * C₁) + 2 * S * C₂
  refine ⟨A₀, A₁, A₂, hS_nn, by positivity, by positivity, ?_⟩
  intro φ hφ_cd hφ_M₂
  obtain ⟨M₂, hM₂⟩ := hφ_M₂
  obtain ⟨hd1, hd2_eq, hcd2⟩ := steinExt_hasFDerivAt_and_contDiffOn hU hδ_cd2 hφ_cd
  have hφ_cd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_cd.fderiv_right (m := 1) (by norm_num)
  have hbd0 : ∀ y ∈ U, |steinExt δ φ y| ≤
      A₀ * ∫ lam in Icc (1 : ℝ) 2, |φ (steinPt δ y lam)| := fun y _ ↦ by
    have hcont_p1 : Continuous (fun lam : ℝ ↦ steinPt δ y lam) := continuous_steinPt δ y
    have hcont_f : Continuous (fun lam : ℝ ↦ steinKernel lam * φ (steinPt δ y lam)) :=
      contDiff_steinKernel.continuous.mul (hφ_cd.continuous.comp hcont_p1)
    calc |steinExt δ φ y|
        ≤ ∫ lam in Icc (1 : ℝ) 2, |steinKernel lam * φ (steinPt δ y lam)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ lam in Icc (1 : ℝ) 2, S * |φ (steinPt δ y lam)| := by
          refine setIntegral_mono_on hcont_f.abs.continuousOn.integrableOn_Icc
            ((hφ_cd.continuous.comp hcont_p1).abs.continuousOn.integrableOn_Icc.const_mul S)
            measurableSet_Icc fun lam hlam ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hS_bd lam hlam) (abs_nonneg _)
      _ = A₀ * ∫ lam in Icc (1 : ℝ) 2, |φ (steinPt δ y lam)| := integral_const_mul S _
  have hbd1 : ∀ y ∈ U, ‖fderiv ℝ (steinExt δ φ) y‖ ≤
      A₁ * ∫ lam in Icc (1 : ℝ) 2, ‖fderiv ℝ φ (steinPt δ y lam)‖ := fun y hy ↦ by
    rw [(hd1 y hy).fderiv]
    have hcont_p1 : Continuous (fun lam : ℝ ↦ steinPt δ y lam) := continuous_steinPt δ y
    have hcont_F₁ : Continuous (fun lam : ℝ ↦ steinF1 δ φ y lam) :=
      (contDiff_steinKernel.continuous.smul (hφ_cd1.continuous.comp hcont_p1)).sub
        (((continuous_id.mul contDiff_steinKernel.continuous).mul
          ((ContinuousLinearMap.apply ℝ ℝ (verticalUnit n)).continuous.comp
            (hφ_cd1.continuous.comp hcont_p1))).smul continuous_const)
    calc ‖∫ lam in Icc (1 : ℝ) 2, steinF1 δ φ y lam‖
        ≤ ∫ lam in Icc (1 : ℝ) 2, ‖steinF1 δ φ y lam‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ lam in Icc (1 : ℝ) 2, A₁ * ‖fderiv ℝ φ (steinPt δ y lam)‖ := by
          refine setIntegral_mono_on hcont_F₁.norm.continuousOn.integrableOn_Icc
            ((hφ_cd1.continuous.comp hcont_p1).norm.continuousOn.integrableOn_Icc.const_mul A₁)
            measurableSet_Icc fun lam hlam ↦ ?_
          rw [steinF1_eq δ φ y lam, norm_smul, Real.norm_eq_abs]
          calc |steinKernel lam| *
                ‖(fderiv ℝ φ (steinPt δ y lam)).comp (steinJac δ y lam)‖
              ≤ S * (‖fderiv ℝ φ (steinPt δ y lam)‖ * ‖steinJac δ y lam‖) :=
                mul_le_mul (hS_bd lam hlam) (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg _) hS_nn
            _ ≤ S * (‖fderiv ℝ φ (steinPt δ y lam)‖ * (1 + 2 * C₁)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (steinJac_norm_le hδ_d1 hy hlam) (norm_nonneg _)) hS_nn
            _ = A₁ * ‖fderiv ℝ φ (steinPt δ y lam)‖ := by dsimp [A₁]; ring
      _ = _ := integral_const_mul A₁ _
  have hbd2 := steinExt_second_deriv_bound hC₁ hS_nn hS_bd hδ_pos hδ_d1 hδ_d2 hφ_cd hd2_eq
  exact ⟨hcd2, hbd0, hbd1, hbd2,
    steinExt_taylor_bounds hC₁ hS_nn (by positivity) hS_bd hδ_pos hδ_d1 hφ_cd hM₂ hd1 hbd2⟩

/-- Continuity of `steinExt δ φ` on all of $\mathbb{R}^{n+1}$ when both $\delta$ and $\varphi$ are
continuous. -/
public theorem continuous_steinExt {n : ℕ} {δ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hδ_cont : Continuous δ) (hφ_cont : Continuous φ) :
    Continuous (steinExt δ φ) := by
  have hfull : steinExt δ φ =
      fun y ↦ ∫ lam : ℝ, steinKernel lam * φ (y - (lam * δ y) • verticalUnit n) := by
    ext y
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun lam hlam ↦ by
      simp [steinKernel_eq_zero_of_not_mem_Icc_one_two hlam]
  rw [hfull]
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)) ?_ fun y lam _ hlam ↦ by
      simp [steinKernel_eq_zero_of_not_mem_Icc_one_two hlam])
  exact ((contDiff_steinKernel.continuous.comp continuous_snd).mul
    (hφ_cont.comp (continuous_fst.sub
      ((continuous_snd.mul (hδ_cont.comp continuous_fst)).smul continuous_const)))).continuousOn

end SteinReflection

end PaperLib.MeasureTheory
