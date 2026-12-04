/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.Viscosity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.SecondDiffFatou
import PaperLib.Analysis.Viscosity.SupConvolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Viscosity-to-Distributional Bridge for the Heat Equation

Pure-proof under standard Lean axioms that every continuous viscosity subsolution of $\partial_t u
- \Delta u \le 0$ on an
open space-time product $\Omega \times I \subseteq \mathbb{R}^n \times \mathbb{R}$ is a
distributional subsolution:
$$\int_{\mathbb{R}^n \times \mathbb{R}} u(x, t)\bigl(-\partial_t \varphi(x, t) -
  \Delta_x \varphi(x, t)\bigr)\,dx\,dt \le 0$$
for every nonnegative test function $\varphi \in C_c^2(\Omega \times I)$. Applying the result to
both $u$ and $-u$ gives the distributional heat identity for continuous heat viscosity solutions.

The proof uses space-time quadratic sup-convolution on `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`,
Alexandrov's theorem (`ConvexOn.ae_existsUnique_isPositive_isLittleO`) for the
$(1/\varepsilon)$-semiconvex regularization $u^\varepsilon$, the magic semijet transfer
(`mem_upperSemijet_of_supConvOn`) to obtain
$\partial_t u^\varepsilon - \Delta_{\mathrm{ac}} u^\varepsilon \le 0$ almost everywhere, Fatou's
lemma on nonnegative spatial second differences of
$g = u^\varepsilon + \frac{1}{2\varepsilon}(\|x\|^2 + t^2)$, absolute-continuity integration by
parts in time, and dominated convergence as $\varepsilon \to 0^+$.

## Main declarations

* `TauCeti.PDE.integral_heatAdjoint_mul_nonpos_of_smooth_tests`: distributional subsolution
  inequality assuming the viscosity subsolution test only for globally $C^\infty$ space-time
  test functions.
* `TauCeti.PDE.integral_heatAdjoint_mul_eq_zero_of_smooth_tests`: distributional heat equation
  identity assuming the viscosity subsolution test for $u$ and $-u$ against globally $C^\infty$
  space-time test functions.
* `TauCeti.PDE.integral_heatAdjoint_mul_nonpos_of_isHeatViscositySubsolutionOn`: distributional
  subsolution inequality for nonnegative compactly supported $C^2$ test functions on `Ω ×ˢ I`.
* `TauCeti.PDE.integral_heatAdjoint_mul_eq_zero_of_isHeatViscositySolutionOn`: distributional
  heat equation identity for all nonnegative compactly supported $C^2$ test functions on `Ω ×ˢ I`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory MeasureTheory.Measure Metric Set
  Topology
open scoped ContDiff ENNReal Gradient NNReal

namespace TauCeti.PDE

section DistributionalBridge

variable {n : ℕ}

/-- At an Alexandrov point $z = (x, t)$ of the convex function
$g(z) = u^\varepsilon(z) + \frac{1}{2\varepsilon}\|z\|^2$, the sup-convolution $u^\varepsilon$ has
upper semijet $(p, A - \varepsilon^{-1} I)$, where $p = \nabla g(z) - \varepsilon^{-1} z$. -/
private lemma mem_upperSemijet_of_alexandrov {U : Set (SpaceTime n)} {v : SpaceTime n → ℝ}
    {ε : ℝ} (hε : 0 < ε) {z : SpaceTime n} (hz : z ∈ U)
    {A : SpaceTime n →L[ℝ] SpaceTime n} (hA : A.IsPositive)
    (hT : (fun z' : SpaceTime n ↦
      (v z' + ‖z'‖ ^ 2 / (2 * ε)) - (v z + ‖z‖ ^ 2 / (2 * ε)) -
        ⟪gradient (fun w ↦ v w + ‖w‖ ^ 2 / (2 * ε)) z, z' - z⟫_ℝ -
        ⟪A (z' - z), z' - z⟫_ℝ / 2) =o[𝓝 z] fun z' ↦ ‖z' - z‖ ^ 2) :
    (gradient (fun w ↦ v w + ‖w‖ ^ 2 / (2 * ε)) z - (1 / ε) • z,
      A - (1 / ε) • ContinuousLinearMap.id ℝ (SpaceTime n)) ∈ upperSemijet U v z := by
  set p : SpaceTime n := gradient (fun w ↦ v w + ‖w‖ ^ 2 / (2 * ε)) z - (1 / ε) • z
  set X : SpaceTime n →L[ℝ] SpaceTime n := A - (1 / ε) • ContinuousLinearMap.id ℝ (SpaceTime n)
  rw [mem_upperSemijet_iff]
  refine ⟨hz, ?_, fun η hη ↦ ?_⟩
  · have hAsymm : A.IsSymmetric := hA.isSymmetric
    have hId : ((1 / ε) • ContinuousLinearMap.id ℝ (SpaceTime n)).IsSymmetric :=
      fun a b ↦ by
        change ⟪(1 / ε) • a, b⟫_ℝ = ⟪a, (1 / ε) • b⟫_ℝ
        rw [real_inner_smul_left, real_inner_smul_right]
    simpa [X, ContinuousLinearMap.toLinearMap_sub] using hAsymm.sub hId
  · filter_upwards [(hT.bound hη).filter_mono nhdsWithin_le_nhds] with z' hz'
    have hsq : ‖z'‖ ^ 2 - ‖z‖ ^ 2 = 2 * ⟪z, z' - z⟫_ℝ + ‖z' - z‖ ^ 2 := by
      have : z' = z + (z' - z) := by abel
      conv_lhs => rw [this, norm_add_sq_real]
      ring
    have hXeval : ⟪X (z' - z), z' - z⟫_ℝ = ⟪A (z' - z), z' - z⟫_ℝ - (1 / ε) * ‖z' - z‖ ^ 2 := by
      have hself : ⟪z' - z, z' - z⟫_ℝ = ‖z' - z‖ ^ 2 := real_inner_self_eq_norm_sq (z' - z)
      calc ⟪X (z' - z), z' - z⟫_ℝ
          = ⟪A (z' - z) - (1 / ε) • (z' - z), z' - z⟫_ℝ := rfl
        _ = ⟪A (z' - z), z' - z⟫_ℝ - (1 / ε) * ⟪z' - z, z' - z⟫_ℝ := by
              rw [inner_sub_left, real_inner_smul_left]
        _ = ⟪A (z' - z), z' - z⟫_ℝ - (1 / ε) * ‖z' - z‖ ^ 2 := by rw [hself]
    have hpeval : ⟪p, z' - z⟫_ℝ =
        ⟪gradient (fun w ↦ v w + ‖w‖ ^ 2 / (2 * ε)) z, z' - z⟫_ℝ - (1 / ε) * ⟪z, z' - z⟫_ℝ := by
      simp only [p, inner_sub_left, real_inner_smul_left]
    have hdiv : ‖z'‖ ^ 2 / (2 * ε) - ‖z‖ ^ 2 / (2 * ε) =
        (1 / ε) * ⟪z, z' - z⟫_ℝ + (1 / 2) * ((1 / ε) * ‖z' - z‖ ^ 2) := by
      rw [← sub_div, hsq]
      field_simp [hε.ne']
    have hquad_id :
        (v z' + ‖z'‖ ^ 2 / (2 * ε)) - (v z + ‖z‖ ^ 2 / (2 * ε)) -
          ⟪gradient (fun w ↦ v w + ‖w‖ ^ 2 / (2 * ε)) z, z' - z⟫_ℝ -
          ⟪A (z' - z), z' - z⟫_ℝ / 2 =
        v z' - (v z + ⟪p, z' - z⟫_ℝ + (1 / 2 : ℝ) * ⟪X (z' - z), z' - z⟫_ℝ) := by
      rw [hpeval, hXeval]
      linarith
    rw [hquad_id, Real.norm_eq_abs, norm_pow, norm_norm] at hz'
    linarith [(abs_le.mp hz').2]

/-- Space-time quadratic realization yields the pointwise PDE inequality
$p_t - \sum_i \langle X (e_i, 0), (e_i, 0)\rangle \le 0$ whenever
$(p, X) \in J^{2,+}_{\Omega \times I} u(y, s)$ and $u$ satisfies the heat viscosity subsolution
inequality against globally smooth space-time test functions on $\Omega \times I$. -/
private lemma heat_pde_le_of_mem_upperSemijet {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsub : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ ⊤ (Function.uncurry φ) → TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ →
      deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0)
    {z₀ p : SpaceTime n} {X : SpaceTime n →L[ℝ] SpaceTime n}
    (hjet : (p, X) ∈ upperSemijet ((WithLp.toLp 2) '' (Ω ×ˢ I))
      (fun z : SpaceTime n ↦ u z.ofLp.1 z.ofLp.2) z₀) :
    p.ofLp.2 - ∑ i : Fin n,
      ⟪X (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
        WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ ≤ 0 := by
  have htoLp_cont : Continuous (WithLp.toLp 2 : EuclideanSpace ℝ (Fin n) × ℝ → SpaceTime n) :=
    WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n)) ℝ
  have hfor_δ : ∀ δ : ℝ, 0 < δ →
      p.ofLp.2 - ∑ i : Fin n,
        ⟪X (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
          WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - (n : ℝ) * δ ≤ 0 := fun δ hδ ↦ by
    obtain ⟨hcd, hst, -, -⟩ := strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hjet hδ
    set A : SpaceTime n →L[ℝ] SpaceTime n := X + δ • ContinuousLinearMap.id ℝ (SpaceTime n)
    set φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
      let w : SpaceTime n := WithLp.toLp 2 (x, t)
      u z₀.ofLp.1 z₀.ofLp.2 + ⟪p, w - z₀⟫_ℝ + (1 / 2 : ℝ) * ⟪A (w - z₀), w - z₀⟫_ℝ
    have hz₀_mem : z₀.ofLp.1 ∈ Ω ∧ z₀.ofLp.2 ∈ I := by
      obtain ⟨q, hq, hqz⟩ := (mem_upperSemijet_iff.mp hjet).1
      have : q = z₀.ofLp := by rw [← hqz]
      rwa [← this]
    have htouch : TouchesSpaceTimeFromAbove Ω I u φ z₀.ofLp.1 z₀.ofLp.2 := by
      rw [touchesSpaceTimeFromAbove_iff]
      refine ⟨hz₀_mem.1, hz₀_mem.2, ?_, ?_⟩
      · simp [φ]
      · have hle := hst.touchesFromAboveOn
        rw [touchesFromAboveOn_iff] at hle
        have htend : Tendsto (WithLp.toLp 2 : EuclideanSpace ℝ (Fin n) × ℝ → SpaceTime n)
            (𝓝[Ω ×ˢ I] z₀.ofLp) (𝓝[(WithLp.toLp 2) '' (Ω ×ˢ I)] z₀) := by
          simpa using htoLp_cont.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)
        filter_upwards [htend.eventually hle.2.2] with q hq
        exact hq
    have hφ_cd : ContDiff ℝ ⊤ (Function.uncurry φ) :=
      hcd.comp (spaceTimeCLE n).symm.contDiff
    have hres := hsub z₀.ofLp.1 z₀.ofLp.2 φ hφ_cd htouch
    have hd_t : deriv (fun t ↦ φ z₀.ofLp.1 t) z₀.ofLp.2 = p.ofLp.2 := by
      have hrew : (fun t ↦ φ z₀.ofLp.1 t) = fun t ↦
          u z₀.ofLp.1 z₀.ofLp.2 + p.ofLp.2 * (t - z₀.ofLp.2) +
            (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (0, 1)), WithLp.toLp 2 (0, 1)⟫_ℝ *
              (t - z₀.ofLp.2) ^ 2 := funext fun t ↦ by
        have hsub_w : (WithLp.toLp 2 (z₀.ofLp.1, t) : SpaceTime n) - z₀ =
            (t - z₀.ofLp.2) • (WithLp.toLp 2 (0, 1) : SpaceTime n) := by
          rw [show z₀ = WithLp.toLp 2 (z₀.ofLp.1, z₀.ofLp.2) from rfl, toLp_sub_eq, toLp_smul_eq]
          simp
        simp only [φ, hsub_w, real_inner_smul_right, map_smul, real_inner_smul_left]
        have hp_in : ⟪p, (WithLp.toLp 2 (0, 1) : SpaceTime n)⟫_ℝ = p.ofLp.2 := by
          have : p = WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) := rfl
          conv_lhs => rw [this, inner_toLp]
          simp
        rw [hp_in]
        ring
      rw [hrew]
      have h1 : HasDerivAt (fun t : ℝ ↦ t - z₀.ofLp.2) 1 z₀.ofLp.2 :=
        (hasDerivAt_id _).sub_const _
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - z₀.ofLp.2) ^ 2) 0 z₀.ofLp.2 := by
        have h := h1.mul h1
        refine (h.congr_of_eventuallyEq (.of_forall fun t ↦ by
          simp only [Pi.mul_apply]; ring)).congr_deriv ?_
        ring
      have h3 : HasDerivAt (fun t : ℝ ↦ u z₀.ofLp.1 z₀.ofLp.2 + p.ofLp.2 * (t - z₀.ofLp.2) +
          (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (0, 1)), WithLp.toLp 2 (0, 1)⟫_ℝ *
            (t - z₀.ofLp.2) ^ 2) (p.ofLp.2) z₀.ofLp.2 := by
        have ha := ((hasDerivAt_const z₀.ofLp.2 (u z₀.ofLp.1 z₀.ofLp.2)).add
          (h1.const_mul p.ofLp.2)).add
          (h2.const_mul ((1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (0, 1)), WithLp.toLp 2 (0, 1)⟫_ℝ))
        exact ha.congr_deriv (by ring)
      exact h3.deriv
    have hΔ_x : Δ (fun x ↦ φ x z₀.ofLp.2) z₀.ofLp.1 =
        ∑ i : Fin n, ⟪A (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
          WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ := by
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      have hcd_x : ContDiff ℝ 2 (fun x ↦ φ x z₀.ofLp.2) :=
        (hφ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hcd_x.fderiv_right (by norm_num)).differentiable one_ne_zero z₀.ofLp.1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by simp [b]
      rw [hbi]
      set ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
      set ψ1 : ℝ → ℝ := fun s ↦ φ (z₀.ofLp.1 + s • ei) z₀.ofLp.2
      have hψ1_eq : ψ1 = fun s ↦
          u z₀.ofLp.1 z₀.ofLp.2 + ⟪p.ofLp.1, ei⟫_ℝ * s +
            (1 / 2 : ℝ) * ⟪A (WithLp.toLp 2 (ei, 0)), WithLp.toLp 2 (ei, 0)⟫_ℝ * s ^ 2 :=
        funext fun s ↦ by
          have hsub_w : (WithLp.toLp 2 (z₀.ofLp.1 + s • ei, z₀.ofLp.2) : SpaceTime n) - z₀ =
              s • (WithLp.toLp 2 (ei, 0) : SpaceTime n) := by
            rw [show z₀ = WithLp.toLp 2 (z₀.ofLp.1, z₀.ofLp.2) from rfl, toLp_sub_eq, toLp_smul_eq]
            simp
          simp only [ψ1, φ, hsub_w, real_inner_smul_right, map_smul, real_inner_smul_left]
          have hp_in : ⟪p, (WithLp.toLp 2 (ei, 0) : SpaceTime n)⟫_ℝ = ⟪p.ofLp.1, ei⟫_ℝ := by
            have : p = WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) := rfl
            conv_lhs => rw [this, inner_toLp]
            simp
          rw [hp_in]
          ring
      have hψ1' : ∀ s : ℝ, deriv ψ1 s =
          fderiv ℝ (fun x ↦ φ x z₀.ofLp.2) (z₀.ofLp.1 + s • ei) ei := fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ z₀.ofLp.1 + r • ei) ei s := by
          simpa using ((hasDerivAt_id s).smul_const ei).const_add z₀.ofLp.1
        exact ((hcd_x.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s h1).deriv
      have hψ1'' : deriv (deriv ψ1) 0 =
          fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ x z₀.ofLp.2) y ei) z₀.ofLp.1 ei := by
        rw [show deriv ψ1 = fun s ↦ fderiv ℝ (fun x ↦ φ x z₀.ofLp.2) (z₀.ofLp.1 + s • ei) ei from
          funext hψ1']
        have h1 : HasDerivAt (fun r : ℝ ↦ z₀.ofLp.1 + r • ei) ei (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add z₀.ofLp.1
        have hcd1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun x ↦ φ x z₀.ofLp.2) y ei) :=
          (hcd_x.fderiv_right (by norm_num)).clm_apply contDiff_const
        have h2 : HasFDerivAt (fun y ↦ fderiv ℝ (fun x ↦ φ x z₀.ofLp.2) y ei)
            (fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ x z₀.ofLp.2) y ei) z₀.ofLp.1)
            (z₀.ofLp.1 + (0 : ℝ) • ei) := by
          simpa using (hcd1.differentiable one_ne_zero z₀.ofLp.1).hasFDerivAt
        exact (h2.comp_hasDerivAt (0 : ℝ) h1).deriv
      rw [← hψ1'', hψ1_eq]
      set c1 : ℝ := ⟪p.ofLp.1, ei⟫_ℝ
      set c2 : ℝ := ⟪A (WithLp.toLp 2 (ei, 0)), WithLp.toLp 2 (ei, 0)⟫_ℝ
      have hderiv1 : deriv (fun s : ℝ ↦
          u z₀.ofLp.1 z₀.ofLp.2 + c1 * s + (1 / 2 : ℝ) * c2 * s ^ 2) =
          fun s : ℝ ↦ c1 + c2 * s := funext fun s ↦ by
        have hsq_d : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
          have h := (hasDerivAt_id s).mul (hasDerivAt_id s)
          refine (h.congr_of_eventuallyEq (.of_forall fun r ↦ by
            simp only [Pi.mul_apply, id_eq]; ring)).congr_deriv ?_
          simp only [id_eq]; ring
        have hd1 : HasDerivAt (fun r : ℝ ↦ u z₀.ofLp.1 z₀.ofLp.2 + c1 * r +
            (1 / 2 : ℝ) * c2 * r ^ 2) (c1 + c2 * s) s := by
          have ha := ((hasDerivAt_const s (u z₀.ofLp.1 z₀.ofLp.2)).add
            ((hasDerivAt_id s).const_mul c1)).add (hsq_d.const_mul ((1 / 2 : ℝ) * c2))
          exact ha.congr_deriv (by ring)
        exact hd1.deriv
      rw [hderiv1]
      have hd2 : HasDerivAt (fun r : ℝ ↦ c1 + c2 * r) c2 0 := by
        have ha := (hasDerivAt_const (0 : ℝ) c1).add ((hasDerivAt_id (0 : ℝ)).const_mul c2)
        exact ha.congr_deriv (by ring)
      exact hd2.deriv
    have hA_sum : ∑ i : Fin n, ⟪A (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
          WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ =
        (∑ i : Fin n, ⟪X (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
          WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ) + (n : ℝ) * δ := by
      have hterm : ∀ i : Fin n,
          ⟪A (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
            WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ =
          ⟪X (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
            WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ + δ := fun i ↦ by
        simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_toLp_sq]
        have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
          simp
        rw [hnorm1]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hd_t, hΔ_x, hA_sum] at hres
    linarith
  by_contra hpos
  push Not at hpos
  set L : ℝ := p.ofLp.2 - ∑ i : Fin n,
    ⟪X (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
      WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ
  have hcontra := hfor_δ (L / (2 * ((n : ℝ) + 1))) (by positivity)
  have hle : (n : ℝ) * (L / (2 * ((n : ℝ) + 1))) ≤ L / 2 := by
    have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

/-- Spatial second-derivative identification between `SpaceTime n` and
`EuclideanSpace ℝ (Fin n)`. -/
private lemma sum_fderiv_fderiv_spaceTime_eq_laplacian
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (z : SpaceTime n) :
    ∑ i : Fin n,
      fderiv ℝ (fun y : SpaceTime n ↦
        fderiv ℝ (fun w : SpaceTime n ↦ φ w.ofLp.1 w.ofLp.2) y
          (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) z
        (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) =
      Δ (fun y ↦ φ y z.ofLp.2) z.ofLp.1 := by
  set ψ : SpaceTime n → ℝ := fun w ↦ φ w.ofLp.1 w.ofLp.2
  have hψ_cd : ContDiff ℝ 2 ψ := hφ.comp (spaceTimeCLE n).contDiff
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hφx : ContDiff ℝ 2 (fun y ↦ φ y z.ofLp.2) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hφx.fderiv_right (by norm_num)).differentiable one_ne_zero z.ofLp.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by simp [b]
  rw [hbi]
  set ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  set eiL : SpaceTime n := WithLp.toLp 2 (ei, 0)
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ ψ (WithLp.toLp 2 (w, z.ofLp.2)) eiL = fderiv ℝ (fun y ↦ φ y z.ofLp.2) w ei :=
    fun w ↦ by
      have hwx : HasDerivAt (fun s : ℝ ↦ w + s • ei) ei (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add w
      have hp : HasDerivAt (fun s : ℝ ↦ (w + s • ei, z.ofLp.2)) (ei, 0) (0 : ℝ) :=
        hwx.prodMk (hasDerivAt_const (0 : ℝ) z.ofLp.2)
      have hlin := (spaceTimeCLE n).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
      have hfd1 : HasFDerivAt ψ (fderiv ℝ ψ (WithLp.toLp 2 (w, z.ofLp.2)))
          (WithLp.toLp 2 (w + (0 : ℝ) • ei, z.ofLp.2)) := by
        simpa using (hψ_cd.differentiable (by norm_num) (WithLp.toLp 2 (w, z.ofLp.2))).hasFDerivAt
      have hfd2 : HasFDerivAt (fun y ↦ φ y z.ofLp.2) (fderiv ℝ (fun y ↦ φ y z.ofLp.2) w)
          (w + (0 : ℝ) • ei) := by
        simpa using (hφx.differentiable (by norm_num) w).hasFDerivAt
      have hd1 := (hfd1.comp_hasDerivAt (0 : ℝ) hlin).deriv
      have hd2 := (hfd2.comp_hasDerivAt (0 : ℝ) hwx).deriv
      exact hd1.symm.trans hd2
  have hzx : HasDerivAt (fun s : ℝ ↦ z.ofLp.1 + s • ei) ei (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add z.ofLp.1
  have hp : HasDerivAt (fun s : ℝ ↦ (z.ofLp.1 + s • ei, z.ofLp.2)) (ei, 0) (0 : ℝ) :=
    hzx.prodMk (hasDerivAt_const (0 : ℝ) z.ofLp.2)
  have hlin := (spaceTimeCLE n).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have hcd1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y eiL) :=
    (hψ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hcd2 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun x ↦ φ x z.ofLp.2) y ei) :=
    (hφx.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hfd1 : HasFDerivAt (fun y ↦ fderiv ℝ ψ y eiL)
      (fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z)
      (WithLp.toLp 2 (z.ofLp.1 + (0 : ℝ) • ei, z.ofLp.2)) := by
    have hz_eq : (WithLp.toLp 2 (z.ofLp.1 + (0 : ℝ) • ei, z.ofLp.2) : SpaceTime n) = z := by
      simp only [zero_smul, add_zero]
    rw [hz_eq]
    exact (hcd1.differentiable one_ne_zero z).hasFDerivAt
  have hfd2 : HasFDerivAt (fun y ↦ fderiv ℝ (fun x ↦ φ x z.ofLp.2) y ei)
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ x z.ofLp.2) y ei) z.ofLp.1)
      (z.ofLp.1 + (0 : ℝ) • ei) := by
    simpa using (hcd2.differentiable one_ne_zero z.ofLp.1).hasFDerivAt
  have hd1 := (hfd1.comp_hasDerivAt (0 : ℝ) hlin).deriv
  have hd2 := (hfd2.comp_hasDerivAt (0 : ℝ) hzx).deriv
  have heq_d :
      ((fun y ↦ fderiv ℝ ψ y eiL) ∘ ⇑(spaceTimeCLE n).symm ∘
        fun s : ℝ ↦ (z.ofLp.1 + s • ei, z.ofLp.2)) =
      (fun y ↦ fderiv ℝ (fun x ↦ φ x z.ofLp.2) y ei) ∘ fun s : ℝ ↦ z.ofLp.1 + s • ei :=
    funext fun s ↦ h1 _
  rw [heq_d] at hd1
  exact hd1.symm.trans hd2

/-- **Smooth-test viscosity-to-distributional heat subsolution theorem (in Lean with standard
axioms)**:
if `Ω ⊆ ℝⁿ` and `I ⊆ ℝ` are open, `u` is continuous on `Ω ×ˢ I`, and `u` satisfies the heat
viscosity subsolution inequality against all globally $C^\infty$ space-time test functions
touching `u` from above on `Ω ×ˢ I`, then for every nonnegative compactly supported `C^2` test
function `φ` with `tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I`:
$$\int_{\mathbb{R}^n \times \mathbb{R}} u(x, t)\bigl(-\partial_t \varphi(x, t) -
  \Delta_x \varphi(x, t)\bigr)\,dx\,dt \le 0.$$ -/
theorem integral_heatAdjoint_mul_nonpos_of_smooth_tests
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsub : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ ⊤ (Function.uncurry φ) → TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ →
      deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφc : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    (hφ0 : ∀ x t, 0 ≤ φ x t) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
      u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) ≤ 0 := by
  have htoLp_cont : Continuous (WithLp.toLp 2 : EuclideanSpace ℝ (Fin n) × ℝ → SpaceTime n) :=
    WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n)) ℝ
  have hofLp_cont : Continuous (WithLp.ofLp : SpaceTime n → EuclideanSpace ℝ (Fin n) × ℝ) :=
    (spaceTimeCLE n).continuous
  set U : Set (SpaceTime n) := (WithLp.toLp 2) '' (Ω ×ˢ I)
  have hU_open : IsOpen U := by
    have hpre : U = (spaceTimeCLE n) ⁻¹' (Ω ×ˢ I) := by
      ext z
      simp only [U, mem_image, mem_preimage]
      exact ⟨fun ⟨p, hp, hpeq⟩ ↦ by rw [← hpeq]; exact hp,
        fun hz ↦ ⟨z.ofLp, hz, rfl⟩⟩
    rw [hpre]
    exact (hΩ.prod hI).preimage (spaceTimeCLE n).continuous
  set S₀ : Set (SpaceTime n) := (WithLp.toLp 2) '' tsupport (Function.uncurry φ)
  have hS₀_cpt : IsCompact S₀ := hφc.isCompact.image htoLp_cont
  have hS₀_sub : S₀ ⊆ U := Set.image_mono hφ_supp
  by_cases hS₀_ne : S₀.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hS₀_ne
    have hφ_zero : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, φ p.1 p.2 = 0 := fun p ↦
      show Function.uncurry φ p = 0 from
        image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) fun hm ↦ by
          have : (WithLp.toLp 2 p : SpaceTime n) ∈ S₀ := mem_image_of_mem _ hm
          rw [hS₀_ne] at this
          exact this
    have hzero_int : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
        u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0 := fun p ↦ by
      have hd : deriv (fun s ↦ φ p.1 s) p.2 = 0 := by
        rw [show (fun s ↦ φ p.1 s) = fun _ ↦ 0 from funext fun s ↦ hφ_zero (p.1, s), deriv_const]
      have hΔ : Δ (fun y ↦ φ y p.2) p.1 = 0 := by
        rw [show (fun y ↦ φ y p.2) = fun _ ↦ 0 from funext fun y ↦ hφ_zero (y, p.2),
          TauCeti.laplacian_eq_traceL]
        simp
      rw [hd, hΔ]
      ring
    simp [hzero_int]
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := hS₀_cpt.exists_cthickening_subset_open hU_open hS₀_sub
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  set K : Set (SpaceTime n) := cthickening δ S₀
  have hK_cpt : IsCompact K := hS₀_cpt.cthickening
  have hK_ne : K.Nonempty := hS₀_ne.mono (self_subset_cthickening S₀)
  have hK_sub_U : K ⊆ U := (cthickening_mono (half_le_self hδ₀.le) S₀).trans hδ₀_sub
  set uL : SpaceTime n → ℝ := fun z ↦ u z.ofLp.1 z.ofLp.2
  set ψ : SpaceTime n → ℝ := fun z ↦ φ z.ofLp.1 z.ofLp.2
  have huL_cont : ContinuousOn uL K := by
    have hcont_U : ContinuousOn uL U := by
      refine hu.comp hofLp_cont.continuousOn ?_
      rintro z ⟨p, hp, rfl⟩
      exact hp
    exact hcont_U.mono hK_sub_U
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn huL_cont
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have huL_bdd : ∀ z ∈ K, |uL z| ≤ M := fun z hz ↦ by
    have h := hM₀ z hz
    rw [Real.norm_eq_abs] at h
    linarith [le_max_left M₀ 0]
  have hψ_cd : ContDiff ℝ 2 ψ := hφ.comp (spaceTimeCLE n).contDiff
  have hψ_supp : HasCompactSupport ψ := hφc.comp_homeomorph (spaceTimeCLE n).toHomeomorph
  have hψ_tsupp : tsupport ψ = S₀ := by
    let he := (spaceTimeCLE n).toHomeomorph
    have h1 : tsupport (Function.uncurry φ ∘ he) = he ⁻¹' tsupport (Function.uncurry φ) :=
      tsupport_comp_eq_preimage (Function.uncurry φ) he
    have hψ_eq : ψ = Function.uncurry φ ∘ he := rfl
    rw [hψ_eq, h1]
    ext z
    simp only [S₀, mem_preimage, mem_image]
    exact ⟨fun hz ↦ ⟨z.ofLp, hz, rfl⟩, fun ⟨p, hp, hpeq⟩ ↦ by rwa [← hpeq]⟩
  set ε₀ : ℝ := δ ^ 2 / (16 * M)
  have hε₀ : 0 < ε₀ := by positivity
  have hφt_cont :
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) := by
    have hrew : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) := funext fun p ↦ by
      have hp_d : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (((hφ.differentiable (by norm_num) p).hasFDerivAt).comp_hasDerivAt p.2 hp_d).deriv
    rw [hrew]
    exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφt_supp : HasCompactSupport
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun p hp ↦ ?_
    by_contra hnot
    have hslice : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∉ tsupport (Function.uncurry φ) :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
    have heq0 : (fun s ↦ φ p.1 s) =ᶠ[𝓝 p.2] fun _ ↦ 0 :=
      hslice.mono fun s hs ↦
        show Function.uncurry φ (p.1, s) = 0 from image_eq_zero_of_notMem_tsupport hs
    exact hp (show deriv (fun s ↦ φ p.1 s) p.2 = 0 by rw [heq0.deriv_eq, deriv_const])
  have hΔ_cont :
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ φ y p.2) p.1) := by
    have hrew : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ φ y p.2) p.1) =
        fun p ↦ ∑ i : Fin n,
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)))
            (WithLp.toLp 2 p) (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) :=
      funext fun p ↦ (sum_fderiv_fderiv_spaceTime_eq_laplacian hφ (WithLp.toLp 2 p)).symm
    rw [hrew]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((((hψ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).comp htoLp_cont
  have hΔ_supp : HasCompactSupport
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ φ y p.2) p.1) := by
    refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun p hp ↦ ?_
    by_contra hnot
    have hslice : ∀ᶠ y in 𝓝 p.1, (y, p.2) ∉ tsupport (Function.uncurry φ) :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
    have heq0 : (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      hslice.mono fun y hy ↦
        show Function.uncurry φ (y, p.2) = 0 from image_eq_zero_of_notMem_tsupport hy
    have hfderiv0 : fderiv ℝ (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] 0 :=
      (eventually_eventually_nhds.mpr heq0).mono fun y (hy : (fun x ↦ φ x p.2) =ᶠ[𝓝 y] fun _ ↦ 0) ↦
        by rw [hy.fderiv_eq]; simp
    have h0 : Δ (fun y ↦ φ y p.2) p.1 = 0 := by
      rw [TauCeti.laplacian_eq_traceL, hfderiv0.fderiv_eq]; simp
    exact hp h0
  have hsup_ineq : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        supConvOn K uL ε (WithLp.toLp 2 p) *
          (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) ≤ 0 := fun ε hε hε_lt ↦ by
    classical
    set v : SpaceTime n → ℝ := supConvOn K uL ε
    set g : SpaceTime n → ℝ := fun z ↦ v z + ‖z‖ ^ 2 / (2 * ε)
    have huL_ub : ∀ z ∈ K, uL z ≤ M := fun z hz ↦ (abs_le.mp (huL_bdd z hz)).2
    have hg_conv : ConvexOn ℝ univ g := convexOn_supConvOn_add_sq hK_ne hε huL_ub
    have hv_cont : Continuous v := continuous_supConvOn hK_ne hK_cpt.isBounded hε huL_ub
    have hg_cont : Continuous g := hv_cont.add ((continuous_norm.pow 2).div_const _)
    have hv_lip : ∀ S : Set (SpaceTime n), IsCompact S → ∃ L : ℝ≥0, LipschitzOnWith L v S :=
      fun S hS ↦ by
        obtain ⟨R₁, hR₁⟩ := hS.isBounded.subset_closedBall 0
        obtain ⟨R₂, hR₂⟩ := hK_cpt.isBounded.subset_closedBall 0
        refine ⟨((max R₁ 0 + max R₂ 0) / ε).toNNReal,
          lipschitzOnWith_supConvOn hK_ne hε huL_ub (by positivity) fun x hx y hy ↦ ?_⟩
        have h1 : ‖x‖ ≤ max R₁ 0 := (by simpa [mem_closedBall] using hR₁ hx : ‖x‖ ≤ R₁).trans
          (le_max_left _ _)
        have h2 : ‖y‖ ≤ max R₂ 0 := (by simpa [mem_closedBall] using hR₂ hy : ‖y‖ ≤ R₂).trans
          (le_max_left _ _)
        exact (norm_sub_le x y).trans (add_le_add h1 h2)
    have halex := hg_conv.ae_existsUnique_isPositive_isLittleO (μ := volume)
    let hasAlex (z : SpaceTime n) : Prop :=
      DifferentiableAt ℝ g z ∧ ∃ A : SpaceTime n →L[ℝ] SpaceTime n, A.IsPositive ∧
        (fun z' ↦ g z' - g z - ⟪gradient g z, z' - z⟫_ℝ - ⟪A (z' - z), z' - z⟫_ℝ / 2) =o[𝓝 z]
          fun z' ↦ ‖z' - z‖ ^ 2
    have hae_alex : ∀ᵐ z : SpaceTime n, hasAlex z := by
      filter_upwards [halex] with z hz
      obtain ⟨hd, A, hA, -⟩ := hz (mem_univ z)
      exact ⟨hd, A, hA⟩
    let Afun : SpaceTime n → SpaceTime n →L[ℝ] SpaceTime n := fun z ↦
      if h : hasAlex z then Classical.choose h.2 else 0
    have hAfun_pos : ∀ᵐ z : SpaceTime n, (Afun z).IsPositive := by
      filter_upwards [hae_alex] with z hz
      simp only [Afun, hz, ↓reduceDIte]
      exact (Classical.choose_spec hz.2).1
    have hAfun_T : ∀ᵐ z : SpaceTime n,
        (fun z' ↦ g z' - g z - ⟪gradient g z, z' - z⟫_ℝ -
          ⟪Afun z (z' - z), z' - z⟫_ℝ / 2) =o[𝓝 z] fun z' ↦ ‖z' - z‖ ^ 2 := by
      filter_upwards [hae_alex] with z hz
      simp only [Afun, hz, ↓reduceDIte]
      exact (Classical.choose_spec hz.2).2
    have hsq_fderiv : ∀ z : SpaceTime n,
        HasFDerivAt (fun w : SpaceTime n ↦ ‖w‖ ^ 2 / (2 * ε))
          (InnerProductSpace.toDual ℝ (SpaceTime n) ((1 / ε) • z)) z := fun z ↦ by
      have h1 : HasFDerivAt (fun w : SpaceTime n ↦ ‖w‖ ^ 2)
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (SpaceTime n) z) z := by
        have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
        refine (h.congr_of_eventuallyEq (.of_forall fun w ↦
          (real_inner_self_eq_norm_sq w).symm)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        change ⟪z, w⟫_ℝ + ⟪w, z⟫_ℝ = 2 * ⟪z, w⟫_ℝ
        rw [real_inner_comm w z]
        ring
      have h2 : HasFDerivAt (fun w : SpaceTime n ↦ (2 * ε)⁻¹ * ‖w‖ ^ 2)
          ((2 * ε)⁻¹ • ((2 : ℝ) • InnerProductSpace.toDual ℝ (SpaceTime n) z)) z :=
        h1.const_mul (2 * ε)⁻¹
      refine (h2.congr_of_eventuallyEq (.of_forall fun w ↦ by ring)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        real_inner_smul_left]
      field_simp [hε.ne']
    have hv_ae_diff : ∀ᵐ z : SpaceTime n, DifferentiableAt ℝ v z := by
      filter_upwards [hae_alex] with z hz
      have : v = fun w ↦ g w - ‖w‖ ^ 2 / (2 * ε) := funext fun w ↦ by simp [g]
      rw [this]
      exact hz.1.sub (hsq_fderiv z).differentiableAt
    have hpde_ae : ∀ᵐ z : SpaceTime n,
        ψ z * (deriv (fun s ↦ v (WithLp.toLp 2 (z.ofLp.1, s))) z.ofLp.2 -
          ∑ i : Fin n, (⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
            WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε)) ≤ 0 := by
      filter_upwards [hae_alex, hAfun_pos, hAfun_T] with z hz hApos hAT
      by_cases hzS : z ∈ S₀
      · have hzK : z ∈ K := self_subset_cthickening S₀ hzS
        obtain ⟨y, hyK, hyeq⟩ := exists_mem_eq_supConvOn hK_cpt hK_ne huL_cont ε z
        have hdisp : ‖z - y‖ ≤ Real.sqrt (4 * ε * M) :=
          norm_sub_le_sqrt_of_eq_supConvOn hε huL_bdd hzK hyK hyeq
        have hlt_δ : Real.sqrt (4 * ε * M) < δ := by
          rw [Real.sqrt_lt' hδ]
          have h1 := (lt_div_iff₀ (show (0 : ℝ) < 16 * M by positivity)).mp hε_lt
          nlinarith
        have hy_int : y ∈ interior K := by
          have hball_sub : ball z δ ⊆ K := fun w hw ↦
            mem_cthickening_of_dist_le w z δ S₀ hzS (le_of_lt (by simpa [mem_ball] using hw))
          exact (interior_maximal hball_sub isOpen_ball) (by
            rw [mem_ball, dist_comm, dist_eq_norm]
            exact hdisp.trans_lt hlt_δ)
        have hjet_int : (gradient g z - (1 / ε) • z,
            Afun z - (1 / ε) • ContinuousLinearMap.id ℝ (SpaceTime n)) ∈
            upperSemijet (interior K) v z :=
          mem_upperSemijet_of_alexandrov hε
            ((interior_maximal (fun w hw ↦ mem_cthickening_of_dist_le w z δ S₀ hzS
              (le_of_lt (by simpa [mem_ball] using hw))) isOpen_ball) (mem_ball_self hδ))
            hApos hAT
        obtain ⟨-, hjet_y_int, -⟩ := mem_upperSemijet_of_supConvOn isOpen_interior interior_subset
          hε huL_ub hy_int hyeq hjet_int
        have hjet_y : (gradient g z - (1 / ε) • z,
            Afun z - (1 / ε) • ContinuousLinearMap.id ℝ (SpaceTime n)) ∈ upperSemijet U uL y := by
          rw [mem_upperSemijet_iff] at hjet_y_int ⊢
          refine ⟨hK_sub_U hyK, hjet_y_int.2.1, fun η hη ↦ ?_⟩
          have hb := hjet_y_int.2.2 η hη
          rw [isOpen_interior.nhdsWithin_eq hy_int] at hb
          exact hb.filter_mono nhdsWithin_le_nhds
        have hpde_y := heat_pde_le_of_mem_upperSemijet hsub hjet_y
        have hdt_eq : (gradient g z - (1 / ε) • z).ofLp.2 =
            deriv (fun s ↦ v (WithLp.toLp 2 (z.ofLp.1, s))) z.ofLp.2 := by
          have hg_fd : HasFDerivAt g (InnerProductSpace.toDual ℝ (SpaceTime n) (gradient g z)) z :=
            hasGradientAt_iff_hasFDerivAt.mp hz.1.hasGradientAt
          have hv_fd : HasFDerivAt v
              (InnerProductSpace.toDual ℝ (SpaceTime n) (gradient g z - (1 / ε) • z)) z := by
            have hsub_fd : HasFDerivAt (fun w ↦ g w - ‖w‖ ^ 2 / (2 * ε))
                (InnerProductSpace.toDual ℝ (SpaceTime n) (gradient g z) -
                  InnerProductSpace.toDual ℝ (SpaceTime n) ((1 / ε) • z)) z :=
              hg_fd.sub (hsq_fderiv z)
            refine (hsub_fd.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [g])).congr_fderiv ?_
            rw [← map_sub]
          have hslice : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 (z.ofLp.1, s) : SpaceTime n))
              (WithLp.toLp 2 (0, 1)) z.ofLp.2 :=
            (spaceTimeCLE n).symm.hasFDerivAt.comp_hasDerivAt z.ofLp.2
              ((hasDerivAt_const z.ofLp.2 z.ofLp.1).prodMk (hasDerivAt_id z.ofLp.2))
          have hcomp := hv_fd.comp_hasDerivAt z.ofLp.2 hslice
          have hval : InnerProductSpace.toDual ℝ (SpaceTime n) (gradient g z - (1 / ε) • z)
              (WithLp.toLp 2 (0, 1)) = (gradient g z - (1 / ε) • z).ofLp.2 := by
            rw [InnerProductSpace.toDual_apply_apply]
            set p0 := gradient g z - (1 / ε) • z
            have : p0 = WithLp.toLp 2 (p0.ofLp.1, p0.ofLp.2) := rfl
            conv_lhs => rw [this, inner_toLp]
            simp
          rw [hval] at hcomp
          exact hcomp.deriv.symm
        have hX_eval : ∀ i : Fin n,
            ⟪(Afun z - (1 / ε) • ContinuousLinearMap.id ℝ (SpaceTime n))
              (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
              WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ =
            ⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
              WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε := fun i ↦ by
          simp only [_root_.sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, norm_toLp_sq]
          have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
            simp
          rw [hnorm1]
          ring
        simp_rw [hX_eval] at hpde_y
        rw [hdt_eq] at hpde_y
        exact mul_nonpos_of_nonneg_of_nonpos (hφ0 z.ofLp.1 z.ofLp.2) hpde_y
      · have hψ0_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hψ_tsupp])
        rw [hψ0_z, zero_mul]
    have hfatou_i : ∀ i : Fin n,
        Integrable (fun z : SpaceTime n ↦
          ψ z * ⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
            WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ) volume ∧
        ∫ z : SpaceTime n,
            ψ z * ⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
              WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ ≤
          ∫ z : SpaceTime n,
            g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) z
              (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) := fun i ↦ by
      set eiL : SpaceTime n := WithLp.toLp 2 (EuclideanSpace.single i 1, 0)
      refine integral_mul_alexandrov_le hg_conv hg_cont hψ_cd hψ_supp
        (fun z ↦ hφ0 z.ofLp.1 z.ofLp.2) eiL ?_ ?_
      · filter_upwards [hAfun_pos] with z hz
        exact hz.2 eiL
      · filter_upwards [hAfun_T] with z hz
        exact tendsto_secondDiff_of_isLittleO hz eiL
    have hquad_ibp : ∀ i : Fin n,
        ∫ z : SpaceTime n,
            (‖z‖ ^ 2 / (2 * ε)) *
              fderiv ℝ (fun y ↦ fderiv ℝ ψ y (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) z
                (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) =
          ∫ z : SpaceTime n, ψ z * (1 / ε) := fun i ↦ by
      set eiL : SpaceTime n := WithLp.toLp 2 (EuclideanSpace.single i 1, 0)
      set q0 : SpaceTime n → ℝ := fun z ↦ ‖z‖ ^ 2 / (2 * ε)
      set q1 : SpaceTime n → ℝ := fun z ↦ fderiv ℝ q0 z eiL
      have hq0_cd : ContDiff ℝ 2 q0 := (contDiff_norm_sq ℝ).div_const _
      have hq1_eq : q1 = fun z ↦ (1 / ε) * ⟪z, eiL⟫_ℝ := funext fun z ↦ by
        rw [show q1 z = fderiv ℝ q0 z eiL from rfl, (hsq_fderiv z).fderiv,
          InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      have hq2_eq : ∀ z, fderiv ℝ q1 z eiL = 1 / ε := fun z ↦ by
        rw [hq1_eq]
        have h1 : HasFDerivAt (fun w : SpaceTime n ↦ (1 / ε) * ⟪w, eiL⟫_ℝ)
            ((1 / ε) • (innerSL ℝ eiL)) z := by
          have h := (innerSL ℝ eiL).hasFDerivAt (x := z)
          refine (h.const_mul (1 / ε)).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
          change (1 / ε) * ⟪w, eiL⟫_ℝ = (1 / ε) * ⟪eiL, w⟫_ℝ
          rw [real_inner_comm]
        rw [h1.fderiv]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
          real_inner_self_eq_norm_sq, eiL, norm_toLp_sq]
        have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
        rw [hnorm1]
        ring
      have hψ1_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y eiL) :=
        (hψ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
      have hψ1_supp : HasCompactSupport (fun y ↦ fderiv ℝ ψ y eiL) :=
        hψ_supp.fderiv_apply (𝕜 := ℝ) eiL
      have hstep1 : ∫ z, q0 z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL =
          -∫ z, q1 z * fderiv ℝ ψ z eiL := by
        have hint1 : Integrable (fun z ↦ q1 z * fderiv ℝ ψ z eiL) volume :=
          (((hq0_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
            hψ1_cd.continuous).integrable_of_hasCompactSupport hψ1_supp.mul_left
        have hint2 : Integrable (fun z ↦ q0 z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) volume :=
          (hq0_cd.continuous.mul ((hψ1_cd.continuous_fderiv one_ne_zero).clm_apply
            continuous_const)).integrable_of_hasCompactSupport
              (hψ1_supp.fderiv_apply (𝕜 := ℝ) eiL).mul_left
        have hint3 : Integrable (fun z ↦ q0 z * fderiv ℝ ψ z eiL) volume :=
          (hq0_cd.continuous.mul hψ1_cd.continuous).integrable_of_hasCompactSupport
            hψ1_supp.mul_left
        have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2 hint3
          (fun z _ ↦ hq0_cd.differentiable (by norm_num) z)
          (fun z _ ↦ hψ1_cd.differentiable one_ne_zero z)
        linarith
      have hstep2 : ∫ z, q1 z * fderiv ℝ ψ z eiL = -∫ z, (1 / ε) * ψ z := by
        have hq1_cd : ContDiff ℝ 1 q1 :=
          (hq0_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
        have hint1 : Integrable (fun z ↦ fderiv ℝ q1 z eiL * ψ z) volume :=
          (((hq1_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            hψ_cd.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
        have hint2 : Integrable (fun z ↦ q1 z * fderiv ℝ ψ z eiL) volume :=
          (hq1_cd.continuous.mul hψ1_cd.continuous).integrable_of_hasCompactSupport
            hψ1_supp.mul_left
        have hint3 : Integrable (fun z ↦ q1 z * ψ z) volume :=
          (hq1_cd.continuous.mul hψ_cd.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
        have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2 hint3
          (fun z _ ↦ hq1_cd.differentiable one_ne_zero z)
          (fun z _ ↦ hψ_cd.differentiable (by norm_num) z)
        simp_rw [hq2_eq] at h
        linarith
      rw [hstep1, hstep2, neg_neg]
      exact integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
    have hspatial_i : ∀ i : Fin n,
        Integrable (fun z : SpaceTime n ↦
          ψ z * (⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
            WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε)) volume ∧
        ∫ z : SpaceTime n,
            ψ z * (⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
              WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε) ≤
          ∫ z : SpaceTime n,
            v z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) z
              (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) := fun i ↦ by
      set eiL : SpaceTime n := WithLp.toLp 2 (EuclideanSpace.single i 1, 0)
      have hψ_const_int : Integrable (fun z : SpaceTime n ↦ ψ z * (1 / ε)) volume :=
        (hψ_cd.continuous.mul continuous_const).integrable_of_hasCompactSupport hψ_supp.mul_right
      have hsub_int : Integrable (fun z : SpaceTime n ↦
          ψ z * (⟪Afun z eiL, eiL⟫_ℝ - 1 / ε)) volume := by
        refine ((hfatou_i i).1.sub hψ_const_int).congr (.of_forall fun z ↦ ?_)
        change ψ z * ⟪Afun z eiL, eiL⟫_ℝ - ψ z * (1 / ε) = ψ z * (⟪Afun z eiL, eiL⟫_ℝ - 1 / ε)
        ring
      refine ⟨hsub_int, ?_⟩
      have hlhs : ∫ z : SpaceTime n, ψ z * (⟪Afun z eiL, eiL⟫_ℝ - 1 / ε) =
          (∫ z, ψ z * ⟪Afun z eiL, eiL⟫_ℝ) - ∫ z, ψ z * (1 / ε) := by
        simp_rw [mul_sub]
        exact integral_sub (hfatou_i i).1 hψ_const_int
      have hD2_cont : Continuous (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) :=
        (((hψ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
          one_ne_zero).clm_apply continuous_const
      have hD2_supp : HasCompactSupport (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) :=
        (hψ_supp.fderiv_apply (𝕜 := ℝ) eiL).fderiv_apply (𝕜 := ℝ) eiL
      have hvD2_int :
          Integrable (fun z ↦ v z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) volume :=
        (hv_cont.mul hD2_cont).integrable_of_hasCompactSupport hD2_supp.mul_left
      have hqD2_int : Integrable (fun z ↦ (‖z‖ ^ 2 / (2 * ε)) *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) volume :=
        (((continuous_norm.pow 2).div_const _).mul hD2_cont).integrable_of_hasCompactSupport
          hD2_supp.mul_left
      have hrhs : ∫ z, g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL =
          (∫ z, v z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) +
            ∫ z, (‖z‖ ^ 2 / (2 * ε)) * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL := by
        simp_rw [show ∀ z, g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL =
          v z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL +
            (‖z‖ ^ 2 / (2 * ε)) * fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL from fun z ↦ by
              simp only [g]; ring]
        exact integral_add hvD2_int hqD2_int
      linarith [(hfatou_i i).2, hquad_ibp i]
    obtain ⟨htime_int, htime_eq⟩ := integral_mul_deriv_time_eq_neg hφ hφc hv_lip hv_ae_diff
    have hsum_int : Integrable (fun z : SpaceTime n ↦
        ∑ i : Fin n, ψ z * (⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
          WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε)) volume :=
      integrable_finsetSum _ fun i _ ↦ (hspatial_i i).1
    have htot_nonpos :
        ∫ z : SpaceTime n,
          (ψ z * deriv (fun s ↦ v (WithLp.toLp 2 (z.ofLp.1, s))) z.ofLp.2 -
            ∑ i : Fin n, ψ z * (⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
              WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε)) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [hpde_ae] with z hz
      rw [← Finset.mul_sum, ← mul_sub]
      exact hz
    rw [integral_sub htime_int hsum_int,
      integral_finsetSum _ fun i _ ↦ (hspatial_i i).1] at htot_nonpos
    have hv_sum_int : ∀ i : Fin n,
        Integrable (fun z : SpaceTime n ↦
          v z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) z
            (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) volume := fun i ↦ by
      set eiL : SpaceTime n := WithLp.toLp 2 (EuclideanSpace.single i 1, 0)
      have hD2_cont : Continuous (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) :=
        (((hψ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
          one_ne_zero).clm_apply continuous_const
      have hD2_supp : HasCompactSupport (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y eiL) z eiL) :=
        (hψ_supp.fderiv_apply (𝕜 := ℝ) eiL).fderiv_apply (𝕜 := ℝ) eiL
      exact (hv_cont.mul hD2_cont).integrable_of_hasCompactSupport hD2_supp.mul_left
    have hsum_spatial :
        ∑ i : Fin n, ∫ z : SpaceTime n,
            ψ z * (⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
              WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε) ≤
        ∫ z : SpaceTime n, v z * Δ (fun y ↦ φ y z.ofLp.2) z.ofLp.1 := by
      calc ∑ i : Fin n, ∫ z : SpaceTime n,
              ψ z * (⟪Afun z (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)),
                WithLp.toLp 2 (EuclideanSpace.single i 1, 0)⟫_ℝ - 1 / ε)
          ≤ ∑ i : Fin n, ∫ z : SpaceTime n,
              v z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) z
                (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) :=
            Finset.sum_le_sum fun i _ ↦ (hspatial_i i).2
        _ = ∫ z : SpaceTime n, ∑ i : Fin n,
              v z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))) z
                (WithLp.toLp 2 (EuclideanSpace.single i 1, 0)) :=
            (integral_finsetSum _ fun i _ ↦ hv_sum_int i).symm
        _ = ∫ z : SpaceTime n, v z * Δ (fun y ↦ φ y z.ofLp.2) z.ofLp.1 :=
            integral_congr_ae (.of_forall fun z ↦ by
              dsimp only
              rw [← Finset.mul_sum, sum_fderiv_fderiv_spaceTime_eq_laplacian hφ z])
    have hcomb : (-(∫ z : SpaceTime n, v z * deriv (fun s ↦ φ z.ofLp.1 s) z.ofLp.2)) -
        ∫ z : SpaceTime n, v z * Δ (fun y ↦ φ y z.ofLp.2) z.ofLp.1 ≤ 0 := by
      linarith
    have hmp := WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin n)) ℝ
    have hmeas_emb :
        MeasurableEmbedding (WithLp.ofLp : SpaceTime n → EuclideanSpace ℝ (Fin n) × ℝ) :=
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)).symm.measurableEmbedding
    have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2) volume :=
      ((hv_cont.comp htoLp_cont).mul hφt_cont).integrable_of_hasCompactSupport hφt_supp.mul_left
    have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        v (WithLp.toLp 2 p) * Δ (fun y ↦ φ y p.2) p.1) volume :=
      ((hv_cont.comp htoLp_cont).mul hΔ_cont).integrable_of_hasCompactSupport hΔ_supp.mul_left
    have htr1 : ∫ z : SpaceTime n, v z * deriv (fun s ↦ φ z.ofLp.1 s) z.ofLp.2 =
        ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2 :=
      hmp.integral_comp hmeas_emb
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2)
    have htr2 : ∫ z : SpaceTime n, v z * Δ (fun y ↦ φ y z.ofLp.2) z.ofLp.1 =
        ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, v (WithLp.toLp 2 p) * Δ (fun y ↦ φ y p.2) p.1 :=
      hmp.integral_comp hmeas_emb
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ v (WithLp.toLp 2 p) * Δ (fun y ↦ φ y p.2) p.1)
    have hrew : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        v (WithLp.toLp 2 p) * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1)) =
      fun p ↦ -(v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2) -
        v (WithLp.toLp 2 p) * Δ (fun y ↦ φ y p.2) p.1 := funext fun p ↦ by ring
    have hsplit : ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        (-(v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2) -
          v (WithLp.toLp 2 p) * Δ (fun y ↦ φ y p.2) p.1) =
        -(∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
          v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2) -
        ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
          v (WithLp.toLp 2 p) * Δ (fun y ↦ φ y p.2) p.1 := by
      have h1 := integral_sub hint1.neg hint2
      simpa only [Pi.neg_apply, integral_neg] using h1
    rw [hrew, hsplit]
    linarith [htr1, htr2, hcomb]
  -- Pass `ε → 0⁺` via dominated convergence along `ε_k = ε₀ / (k + 2)`.
  set adj : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    -deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1
  have hadj_cont : Continuous adj := hφt_cont.neg.sub hΔ_cont
  have hadj_supp : tsupport adj ⊆ tsupport (Function.uncurry φ) := by
    refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport _)
    by_contra hnot
    have hopen : (tsupport (Function.uncurry φ))ᶜ ∈ 𝓝 p :=
      (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
    have ht_eq : (fun s ↦ φ p.1 s) =ᶠ[𝓝 p.2] fun _ ↦ 0 :=
      (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hopen).mono
        fun s hs ↦ show Function.uncurry φ (p.1, s) = 0 from image_eq_zero_of_notMem_tsupport hs
    have hx_eq : (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hopen).mono
        fun y hy ↦ show Function.uncurry φ (y, p.2) = 0 from image_eq_zero_of_notMem_tsupport hy
    have hd0 : deriv (fun s ↦ φ p.1 s) p.2 = 0 := by rw [ht_eq.deriv_eq, deriv_const]
    have hΔ0 : Δ (fun y ↦ φ y p.2) p.1 = 0 := by
      have hf0 : fderiv ℝ (fun y ↦ φ y p.2) =ᶠ[𝓝 p.1] 0 :=
        (eventually_eventually_nhds.mpr hx_eq).mono fun y
          (hy : (fun x ↦ φ x p.2) =ᶠ[𝓝 y] fun _ ↦ 0) ↦ by rw [hy.fderiv_eq]; simp
      rw [TauCeti.laplacian_eq_traceL, hf0.fderiv_eq]; simp
    exact hp (by simp [adj, hd0, hΔ0])
  have hadj_cpt : HasCompactSupport adj :=
    HasCompactSupport.of_support_subset_isCompact hφc.isCompact
      ((subset_tsupport adj).trans hadj_supp)
  have hseq_lim : Tendsto (fun k : ℕ ↦ ε₀ / ((k : ℝ) + 2)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      .of_forall fun k ↦ show (0 : ℝ) < ε₀ / ((k : ℝ) + 2) by positivity⟩
  have hdom_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ M * ‖adj p‖) volume :=
    (hadj_cont.norm.integrable_of_hasCompactSupport hadj_cpt.norm).const_mul M
  have hlim_int : Tendsto (fun k : ℕ ↦
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        supConvOn K uL (ε₀ / ((k : ℝ) + 2)) (WithLp.toLp 2 p) * adj p)
      atTop (𝓝 (∫ p : EuclideanSpace ℝ (Fin n) × ℝ, u p.1 p.2 * adj p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p ↦ M * ‖adj p‖)
      (fun k ↦ ?_) hdom_int (fun k ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · have hεk : 0 < ε₀ / ((k : ℝ) + 2) := by positivity
      exact (((continuous_supConvOn hK_ne hK_cpt.isBounded hεk
        (fun z hz ↦ (abs_le.mp (huL_bdd z hz)).2)).comp htoLp_cont).mul
          hadj_cont).aestronglyMeasurable
    · by_cases hp : p ∈ tsupport (Function.uncurry φ)
      · have hεk : 0 < ε₀ / ((k : ℝ) + 2) := by positivity
        have hpK : (WithLp.toLp 2 p : SpaceTime n) ∈ K :=
          self_subset_cthickening S₀ (mem_image_of_mem _ hp)
        have hup : supConvOn K uL (ε₀ / ((k : ℝ) + 2)) (WithLp.toLp 2 p) ≤ M :=
          supConvOn_le_of_bdd hK_ne hεk (fun z hz ↦ (abs_le.mp (huL_bdd z hz)).2) _
        have hlow : -M ≤ supConvOn K uL (ε₀ / ((k : ℝ) + 2)) (WithLp.toLp 2 p) :=
          ((abs_le.mp (huL_bdd _ hpK)).1).trans
            (le_supConvOn hεk (fun z hz ↦ (abs_le.mp (huL_bdd z hz)).2) hpK)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlow, hup⟩) (norm_nonneg _)
      · have hadj0 : adj p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hadj_supp hm)
        rw [hadj0, mul_zero, norm_zero, mul_zero]
    · by_cases hp : p ∈ tsupport (Function.uncurry φ)
      · have hpK : (WithLp.toLp 2 p : SpaceTime n) ∈ K :=
          self_subset_cthickening S₀ (mem_image_of_mem _ hp)
        have htend := (tendsto_supConvOn huL_bdd hpK (huL_cont _ hpK)).comp hseq_lim
        exact htend.mul_const (adj p)
      · have hadj0 : adj p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hadj_supp hm)
        simp [hadj0]
  refine le_of_tendsto hlim_int (.of_forall fun k ↦ ?_)
  have hεk_pos : 0 < ε₀ / ((k : ℝ) + 2) := by positivity
  have hεk_lt : ε₀ / ((k : ℝ) + 2) < ε₀ :=
    div_lt_self hε₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact hsup_ineq _ hεk_pos hεk_lt

/-- **Smooth-test viscosity-to-distributional heat solution theorem (in Lean with standard
axioms)**:
if `Ω ⊆ ℝⁿ` and `I ⊆ ℝ` are open, `u` is continuous on `Ω ×ˢ I`, and both `u` and `-u` satisfy
the heat viscosity subsolution inequality against all globally $C^\infty$ space-time test
functions touching from above on `Ω ×ˢ I`, then for every nonnegative compactly supported `C^2`
test function `φ` with `tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I`:
$$\int_{\mathbb{R}^n \times \mathbb{R}} u(x, t)\bigl(-\partial_t \varphi(x, t) -
  \Delta_x \varphi(x, t)\bigr)\,dx\,dt = 0.$$ -/
theorem integral_heatAdjoint_mul_eq_zero_of_smooth_tests
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsub : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ ⊤ (Function.uncurry φ) → TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ →
      deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0)
    (hsup : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ ⊤ (Function.uncurry φ) →
      TouchesSpaceTimeFromAbove Ω I (fun x t ↦ -u x t) φ x₀ t₀ →
      deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφc : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    (hφ0 : ∀ x t, 0 ≤ φ x t) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
      u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0 := by
  have hle := integral_heatAdjoint_mul_nonpos_of_smooth_tests hΩ hI hu hsub hφ hφc hφ_supp hφ0
  have hu_neg : ContinuousOn (Function.uncurry (fun x t ↦ -u x t)) (Ω ×ˢ I) := hu.neg
  have hge := integral_heatAdjoint_mul_nonpos_of_smooth_tests hΩ hI hu_neg hsup hφ hφc hφ_supp hφ0
  have hneg_eq :
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
          (-u p.1 p.2) * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) =
        -∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
          u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) := by
    simp_rw [neg_mul]
    exact integral_neg _
  linarith

/-- **Viscosity-to-distributional heat subsolution theorem (under standard Lean axioms)**:
if `Ω ⊆ ℝⁿ` and `I ⊆ ℝ` are open, `u` is continuous on `Ω ×ˢ I`, and `u` is a heat viscosity
subsolution on `Ω ×ˢ I`, then for every nonnegative compactly supported `C^2` test function
`φ` with `tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I`:
$$\int_{\mathbb{R}^n \times \mathbb{R}} u(x, t)\bigl(-\partial_t \varphi(x, t) -
  \Delta_x \varphi(x, t)\bigr)\,dx\,dt \le 0.$$ -/
theorem integral_heatAdjoint_mul_nonpos_of_isHeatViscositySubsolutionOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsub : IsHeatViscositySubsolutionOn Ω I u)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφc : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    (hφ0 : ∀ x t, 0 ≤ φ x t) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
      u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) ≤ 0 :=
  integral_heatAdjoint_mul_nonpos_of_smooth_tests hΩ hI hu
    (fun _ _ _ hφ' ht ↦ hsub.le_of_contDiff hφ' ht) hφ hφc hφ_supp hφ0

/-- **Viscosity-to-distributional heat solution theorem (under standard Lean axioms)**:
if `Ω ⊆ ℝⁿ` and `I ⊆ ℝ` are open, `u` is continuous on `Ω ×ˢ I`, and `u` is a heat viscosity
solution on `Ω ×ˢ I`, then for every nonnegative compactly supported `C^2` test function `φ`
with `tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I`:
$$\int_{\mathbb{R}^n \times \mathbb{R}} u(x, t)\bigl(-\partial_t \varphi(x, t) -
  \Delta_x \varphi(x, t)\bigr)\,dx\,dt = 0.$$ -/
theorem integral_heatAdjoint_mul_eq_zero_of_isHeatViscositySolutionOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsol : IsHeatViscositySolutionOn Ω I u)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφc : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    (hφ0 : ∀ x t, 0 ≤ φ x t) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
      u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0 :=
  integral_heatAdjoint_mul_eq_zero_of_smooth_tests hΩ hI hu
    (fun _ _ _ hφ' ht ↦ (isHeatViscositySolutionOn_iff.mp hsol).1.le_of_contDiff hφ' ht)
    (fun _ _ _ hφ' ht ↦
      (isHeatViscositySupersolutionOn_iff_neg.mp
        (isHeatViscositySolutionOn_iff.mp hsol).2).le_of_contDiff hφ' ht)
    hφ hφc hφ_supp hφ0

end DistributionalBridge

end TauCeti.PDE
