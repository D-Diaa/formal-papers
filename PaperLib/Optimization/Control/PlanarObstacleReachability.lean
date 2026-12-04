module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Planar Obstacle Reachability, Optimal Rays, and Scaling Covariance

This module develops isotropic planar obstacle reachability and containment problems on
`EuclideanSpace ℝ (Fin 2)`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ObstacleReachability.obstacleAdmissibleCurves`,
  `PaperLib.ObstacleReachability.obstacleOriginCurves`,
  `PaperLib.ObstacleReachability.obstacleENNDist`,
  `PaperLib.ObstacleReachability.obstacleMinTimeENN`,
  `PaperLib.ObstacleReachability.IsOptimalRay`:
  Lipschitz obstacle-avoiding curves, extended obstacle distance, minimum arrival time, and
  uniformly convergent optimal rays starting in $\overline{R_0}$.
* `PaperLib.ObstacleReachability.isotropicBurnedRegion`,
  `PaperLib.ObstacleReachability.cumulativeBurnedRegion`,
  `PaperLib.ObstacleReachability.IsIsotropicAdmissible`,
  `PaperLib.ObstacleReachability.IsIsotropicBlocking`,
  `PaperLib.ObstacleReachability.admissibilityFunctional`,
  `PaperLib.ObstacleReachability.saturatedSet`,
  `PaperLib.ObstacleReachability.IsDensityCompleteSet`,
  `PaperLib.ObstacleReachability.BressanFireConjecture`:
  static isotropic fire-blocking framework, extended-real admissibility functional, reachable
  saturated set, density completeness, and Bressan's open conjecture.

## Main results

* `PaperLib.ObstacleReachability.edist_le_obstacleENNDist`,
  `PaperLib.ObstacleReachability.edist_le_obstacleMinTimeENN_singleton`,
  `PaperLib.ObstacleReachability.eVariationOn_optimalRay_le`,
  `PaperLib.ObstacleReachability.obstacleMinTimeENN_singleton_eq_edist`,
  `PaperLib.ObstacleReachability.obstacleENNDist_eq_edist_of_openSeg`,
  `PaperLib.ObstacleReachability.obstacleMinTimeENN_le_add_obstacleENNDist`:
  Euclidean lower bounds, variation lower semicontinuity, straight-segment optimality, and the
  dynamic-programming triangle inequality.
* `PaperLib.ObstacleReachability.isDensityCompleteSet_of_isClosed`,
  `PaperLib.ObstacleReachability.admissibilityFunctional_nonneg_of_admissible`,
  `PaperLib.ObstacleReachability.isIsotropicBlocking_mono_source`,
  `PaperLib.ObstacleReachability.isIsotropicBlocking_translate`,
  `PaperLib.ObstacleReachability.isIsotropicBlocking_scale`,
  `PaperLib.ObstacleReachability.isIsotropicBlocking_ball_of_origin`:
  density-completeness of closed barriers, nonnegativity of the admissibility functional, source
  monotonicity, translation/dilation covariance, and ball-shift speed transformation.

## References

* A. Bressan, *Differential inclusions and the control of forest fires*, J. Differential Equations
  243 (2007), 179–207, `doi:10.1016/j.jde.2007.03.009`.
* A. Bressan and C. De Lellis, *Existence of optimal strategies for a fire confinement problem*,
  Comm. Pure Appl. Math. 62 (2009), 789–830, `doi:10.1002/cpa.20271`.
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton–Jacobi–Bellman Equations*, Birkhäuser Boston, 1997,
  `doi:10.1007/978-0-8176-4755-1`.
* P. Cannarsa and C. Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and Optimal
  Control*, Birkhäuser Boston, 2004, `doi:10.1007/b138356`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.ObstacleReachability

/-! ### 1. Isotropic Obstacle Distance, Minimum-Time Function, and Optimal Rays -/

/-- Obstacle-admissible paths $\Gamma_{x, y}(Z)$: Lipschitz curves
$\gamma : [0, 1] \to \mathbb{R}^2$ from $x$ to $y$ avoiding $Z$ on $(0, 1)$. -/
@[expose]
def obstacleAdmissibleCurves (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
  {γ | (∃ K : ℝ≥0, LipschitzOnWith K γ (Icc 0 1)) ∧
    γ 0 = x ∧ γ 1 = y ∧ ∀ τ ∈ Ioo (0 : ℝ) 1, γ τ ∉ Z}

theorem obstacleAdmissibleCurves_def (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    obstacleAdmissibleCurves Z x y =
      {γ | (∃ K : ℝ≥0, LipschitzOnWith K γ (Icc 0 1)) ∧
        γ 0 = x ∧ γ 1 = y ∧ ∀ τ ∈ Ioo (0 : ℝ) 1, γ τ ∉ Z} := by rfl

/-- Source-originating obstacle-avoiding paths $\Gamma_{R_0 \to x}(Z)$: Lipschitz curves
$\gamma : [0, 1] \to \mathbb{R}^2$ with $\gamma(0) \in R_0$, $\gamma(1) = x$, and
$\gamma(\tau) \notin Z$ for all $\tau \in [0, 1)$. -/
@[expose]
def obstacleOriginCurves (R₀ Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : Set (ℝ → EuclideanSpace ℝ (Fin 2)) :=
  {γ | (∃ K : ℝ≥0, LipschitzOnWith K γ (Icc 0 1)) ∧
    γ 0 ∈ R₀ ∧ γ 1 = x ∧ ∀ τ ∈ Ico (0 : ℝ) 1, γ τ ∉ Z}

theorem obstacleOriginCurves_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleOriginCurves R₀ Z x =
      {γ | (∃ K : ℝ≥0, LipschitzOnWith K γ (Icc 0 1)) ∧
        γ 0 ∈ R₀ ∧ γ 1 = x ∧ ∀ τ ∈ Ico (0 : ℝ) 1, γ τ ∉ Z} := by rfl

/-- Extended obstacle distance $d^Z(x, y) \in [0, \infty]$. -/
noncomputable def obstacleENNDist (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨅ γ ∈ obstacleAdmissibleCurves Z x y, eVariationOn γ (Icc 0 1)

theorem obstacleENNDist_def (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    obstacleENNDist Z x y =
      ⨅ γ ∈ obstacleAdmissibleCurves Z x y, eVariationOn γ (Icc 0 1) := by rfl

/-- Extended minimum arrival time $u^Z_{R_0}(x) \in [0, \infty]$ from $R_0$ to $x$. -/
noncomputable def obstacleMinTimeENN (R₀ Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨅ γ ∈ obstacleOriginCurves R₀ Z x, eVariationOn γ (Icc 0 1)

theorem obstacleMinTimeENN_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleMinTimeENN R₀ Z x =
      ⨅ γ ∈ obstacleOriginCurves R₀ Z x, eVariationOn γ (Icc 0 1) := by rfl

/-- Optimal ray from $R_0$ to $x$: a Lipschitz limit $\bar{\gamma} : [0, 1] \to \mathbb{R}^2$
with $\bar{\gamma}(0) \in \overline{R_0}$ and $\bar{\gamma}(1) = x$ of a variation-minimizing
sequence $\{\gamma_n\} \subseteq \Gamma_{R_0 \to x}(Z)$ converging uniformly on $[0, 1]$. -/
@[expose]
def IsOptimalRay (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (γbar : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ K : ℝ≥0, LipschitzOnWith K γbar (Icc 0 1)) ∧
    γbar 0 ∈ closure R₀ ∧ γbar 1 = x ∧
    ∃ γseq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ n, γseq n ∈ obstacleOriginCurves R₀ Z x) ∧
      Tendsto (fun n ↦ eVariationOn (γseq n) (Icc 0 1)) atTop
        (𝓝 (obstacleMinTimeENN R₀ Z x)) ∧
      TendstoUniformlyOn γseq γbar atTop (Icc 0 1)

theorem isOptimalRay_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (γbar : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsOptimalRay R₀ Z x γbar ↔
      (∃ K : ℝ≥0, LipschitzOnWith K γbar (Icc 0 1)) ∧
        γbar 0 ∈ closure R₀ ∧ γbar 1 = x ∧
        ∃ γseq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2),
          (∀ n, γseq n ∈ obstacleOriginCurves R₀ Z x) ∧
          Tendsto (fun n ↦ eVariationOn (γseq n) (Icc 0 1)) atTop
            (𝓝 (obstacleMinTimeENN R₀ Z x)) ∧
          TendstoUniformlyOn γseq γbar atTop (Icc 0 1) := by rfl

/-- Euclidean distance is bounded above by extended obstacle distance:
$d_{\mathbb{R}^2}(x, y) \le d^Z(x, y)$. -/
theorem edist_le_obstacleENNDist (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    edist x y ≤ obstacleENNDist Z x y := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  rw [← hγ.2.1, ← hγ.2.2.1]
  exact eVariationOn.edist_le γ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Euclidean distance from a singleton source $\{x_0\}$ is bounded above by $u^Z_{\{x_0\}}(x)$. -/
theorem edist_le_obstacleMinTimeENN_singleton (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    edist x₀ x ≤ obstacleMinTimeENN {x₀} Z x := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  have h0 : γ 0 = x₀ := mem_singleton_iff.mp hγ.2.1
  rw [← h0, ← hγ.2.2.1]
  exact eVariationOn.edist_le γ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Lower semicontinuity of arc-length along optimal rays:
$\mathrm{Var}_{[0, 1]}(\bar{\gamma}) \le u^Z_{R_0}(x)$, with equality whenever
$\bar{\gamma} \in \Gamma_{R_0 \to x}(Z)$. -/
theorem eVariationOn_optimalRay_le {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {γbar : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hray : IsOptimalRay R₀ Z x γbar) :
    eVariationOn γbar (Icc 0 1) ≤ obstacleMinTimeENN R₀ Z x ∧
      (γbar ∈ obstacleOriginCurves R₀ Z x →
        eVariationOn γbar (Icc 0 1) = obstacleMinTimeENN R₀ Z x) := by
  rcases hray with ⟨_, _, _, γseq, _, hvar, hunif⟩
  have hle : eVariationOn γbar (Icc 0 1) ≤ obstacleMinTimeENN R₀ Z x := by
    refine le_of_forall_lt_imp_le_of_dense fun v hv ↦ ?_
    have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ γseq n τ) atTop (𝓝 (γbar τ)) :=
      fun τ hτ ↦ hunif.tendsto_at hτ
    have hev : ∀ᶠ n in atTop, v < eVariationOn (γseq n) (Icc 0 1) :=
      eVariationOn.lowerSemicontinuous_aux hpt hv
    exact ge_of_tendsto hvar (hev.mono fun _ hn ↦ hn.le)
  exact ⟨hle, fun hmem ↦ le_antisymm hle (iInf₂_le γbar hmem)⟩

private lemma lipschitzWith_affineSeg (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    LipschitzWith (nndist x x₀) (fun τ : ℝ ↦ (1 - τ) • x₀ + τ • x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro τ₁ τ₂
  have hdiff : ((1 - τ₁) • x₀ + τ₁ • x) - ((1 - τ₂) • x₀ + τ₂ • x) =
      (τ₁ - τ₂) • (x - x₀) := by module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm,
    coe_nndist, mul_comm]

private lemma eVariationOn_affineSeg (x₀ x : EuclideanSpace ℝ (Fin 2))
    {a b : ℝ} (hab : a ≤ b) :
    eVariationOn (fun τ : ℝ ↦ (1 - τ) • x₀ + τ • x) (Icc a b) =
      ENNReal.ofReal ((b - a) * dist x₀ x) := by
  let γ := fun τ : ℝ ↦ (1 - τ) • x₀ + τ • x
  apply le_antisymm
  · rw [eVariationOn]
    refine iSup_le ?_
    rintro ⟨n, u, hu_mono, hu_mem⟩
    have hstep : ∀ i ∈ Finset.range n,
        edist (γ (u (i + 1))) (γ (u i)) =
          ENNReal.ofReal ((u (i + 1) - u i) * dist x₀ x) := by
      intro i _
      have hdiff : γ (u (i + 1)) - γ (u i) = (u (i + 1) - u i) • (x - x₀) := by
        dsimp [γ]
        module
      have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hle), ← dist_eq_norm, dist_comm x x₀]
    calc
      ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
          = ∑ i ∈ Finset.range n, ENNReal.ofReal ((u (i + 1) - u i) * dist x₀ x) :=
            Finset.sum_congr rfl hstep
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i) * dist x₀ x) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i _
            exact mul_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i))) dist_nonneg
      _ = ENNReal.ofReal ((u n - u 0) * dist x₀ x) := by
            rw [← Finset.sum_mul, Finset.sum_range_sub (fun i ↦ u i) n]
      _ ≤ ENNReal.ofReal ((b - a) * dist x₀ x) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
            linarith [(hu_mem n).2, (hu_mem 0).1]
  · have hdiff : γ b - γ a = (b - a) • (x - x₀) := by dsimp [γ]; module
    have hed : edist (γ a) (γ b) = ENNReal.ofReal ((b - a) * dist x₀ x) := by
      rw [edist_dist, dist_comm (γ a) (γ b), dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hab), ← dist_eq_norm, dist_comm x x₀]
    rw [← hed]
    exact eVariationOn.edist_le γ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩

/-- Straight-segment optimality: if the half-open line segment from $x_0$ to $x$ avoids $Z$, then
$u^Z_{\{x_0\}}(x) = \|x - x_0\|$ and $\bar{\gamma}(\tau) = (1 - \tau) x_0 + \tau x$ is an optimal
ray from $\{x_0\}$ to $x$. -/
theorem obstacleMinTimeENN_singleton_eq_edist {Z : Set (EuclideanSpace ℝ (Fin 2))}
    {x₀ x : EuclideanSpace ℝ (Fin 2)}
    (hseg : ∀ τ ∈ Ico (0 : ℝ) 1, (1 - τ) • x₀ + τ • x ∉ Z) :
    obstacleMinTimeENN {x₀} Z x = edist x₀ x ∧
      IsOptimalRay {x₀} Z x (fun τ ↦ (1 - τ) • x₀ + τ • x) := by
  let γbar : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ (1 - τ) • x₀ + τ • x
  have hlip : LipschitzOnWith (nndist x x₀) γbar (Icc 0 1) :=
    (lipschitzWith_affineSeg x₀ x).lipschitzOnWith
  have hmem : γbar ∈ obstacleOriginCurves {x₀} Z x := by
    refine ⟨⟨nndist x x₀, hlip⟩, ?_, ?_, hseg⟩
    · simp [γbar]
    · simp [γbar]
  have hvar : eVariationOn γbar (Icc 0 1) = edist x₀ x := by
    rw [eVariationOn_affineSeg x₀ x zero_le_one, sub_zero, one_mul, ← edist_dist]
  have heq : obstacleMinTimeENN {x₀} Z x = edist x₀ x :=
    le_antisymm ((iInf₂_le γbar hmem).trans_eq hvar) (edist_le_obstacleMinTimeENN_singleton Z x₀ x)
  refine ⟨heq, ⟨nndist x x₀, hlip⟩, subset_closure hmem.2.1, hmem.2.2.1,
    fun _ ↦ γbar, fun _ ↦ hmem, ?_, ?_⟩
  · simp [hvar, heq]
  · exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa [γbar] using hε

/-- Straight-segment bound for obstacle distance: if the open segment between $x$ and $y$ avoids
$Z$, then $d^Z(x, y) = d_{\mathbb{R}^2}(x, y)$. -/
theorem obstacleENNDist_eq_edist_of_openSeg {Z : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hseg : ∀ τ ∈ Ioo (0 : ℝ) 1, (1 - τ) • x + τ • y ∉ Z) :
    obstacleENNDist Z x y = edist x y := by
  let γbar : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ (1 - τ) • x + τ • y
  have hmem : γbar ∈ obstacleAdmissibleCurves Z x y := by
    refine ⟨⟨nndist y x, (lipschitzWith_affineSeg x y).lipschitzOnWith⟩, ?_, ?_, hseg⟩
    · simp [γbar]
    · simp [γbar]
  have hvar : eVariationOn γbar (Icc 0 1) = edist x y := by
    rw [eVariationOn_affineSeg x y zero_le_one, sub_zero, one_mul, ← edist_dist]
  exact le_antisymm ((iInf₂_le γbar hmem).trans_eq hvar) (edist_le_obstacleENNDist Z x y)

private lemma lipschitzOnWith_piecewise_half {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {K₁ K₂ : ℝ≥0} (hf : LipschitzOnWith K₁ f (Icc 0 (1 / 2)))
    (hg : LipschitzOnWith K₂ g (Icc (1 / 2) 1)) (hmid : f (1 / 2) = g (1 / 2)) :
    LipschitzOnWith (max K₁ K₂) (fun τ ↦ if τ ≤ 1 / 2 then f τ else g τ) (Icc 0 1) := by
  let K := max K₁ K₂
  have hfK : LipschitzOnWith K f (Icc 0 (1 / 2)) := hf.weaken (le_max_left _ _)
  have hgK : LipschitzOnWith K g (Icc (1 / 2) 1) := hg.weaken (le_max_right _ _)
  rw [lipschitzOnWith_iff_dist_le_mul] at hfK hgK ⊢
  have h_ord : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      dist (if a ≤ 1 / 2 then f a else g a) (if b ≤ 1 / 2 then f b else g b) ≤
        (K : ℝ) * dist a b := by
    intro a ha b hb hab
    by_cases hb_half : b ≤ 1 / 2
    · have ha_half : a ≤ 1 / 2 := hab.trans hb_half
      simp only [ha_half, hb_half, ↓reduceIte]
      exact hfK a ⟨ha.1, ha_half⟩ b ⟨hb.1, hb_half⟩
    · have hb_gt : 1 / 2 < b := not_le.mp hb_half
      by_cases ha_half : a ≤ 1 / 2
      · simp only [ha_half, hb_half, ↓reduceIte]
        calc
          dist (f a) (g b)
              ≤ dist (f a) (f (1 / 2)) + dist (f (1 / 2)) (g b) := dist_triangle _ _ _
          _ = dist (f a) (f (1 / 2)) + dist (g (1 / 2)) (g b) := by rw [hmid]
          _ ≤ (K : ℝ) * dist a (1 / 2) + (K : ℝ) * dist (1 / 2) b :=
              add_le_add (hfK a ⟨ha.1, ha_half⟩ (1 / 2) ⟨by norm_num, le_rfl⟩)
                (hgK (1 / 2) ⟨le_rfl, by norm_num⟩ b ⟨hb_gt.le, hb.2⟩)
          _ = (K : ℝ) * dist a b := by
              simp only [Real.dist_eq]
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
                abs_of_nonpos (by linarith)]
              ring
      · have ha_gt : 1 / 2 < a := not_le.mp ha_half
        simp only [ha_half, hb_half, ↓reduceIte]
        exact hgK a ⟨ha_gt.le, ha.2⟩ b ⟨hb_gt.le, hb.2⟩
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact h_ord a ha b hb hab
  · rw [dist_comm _ (if b ≤ 1 / 2 then f b else g b), dist_comm a b]
    exact h_ord b hb a ha hba

private lemma exists_lt_biInf_add {α : Type*} {s : Set α} {f : α → ℝ≥0∞}
    (hne : ⨅ x ∈ s, f x ≠ ⊤) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ x ∈ s, f x < (⨅ y ∈ s, f y) + δ := by
  have hlt : (⨅ y ∈ s, f y) < (⨅ y ∈ s, f y) + δ := ENNReal.lt_add_right hne hδ.ne'
  by_contra! hall
  exact not_le_of_gt hlt (le_iInf₂ hall)

/-- Dynamic-programming triangle inequality for the obstacle minimum-time function outside $Z$: if
$x \notin Z$, then $u^Z_{R_0}(y) \le u^Z_{R_0}(x) + d^Z(x, y)$. -/
theorem obstacleMinTimeENN_le_add_obstacleENNDist {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Z) :
    obstacleMinTimeENN R₀ Z y ≤ obstacleMinTimeENN R₀ Z x + obstacleENNDist Z x y := by
  by_cases h1 : obstacleMinTimeENN R₀ Z x = ⊤
  · simp [h1]
  by_cases h2 : obstacleENNDist Z x y = ⊤
  · simp [h2]
  have hstep : ∀ γ₁ ∈ obstacleOriginCurves R₀ Z x, ∀ γ₂ ∈ obstacleAdmissibleCurves Z x y,
      obstacleMinTimeENN R₀ Z y ≤ eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := by
    intro γ₁ hγ₁ γ₂ hγ₂
    rcases hγ₁.1 with ⟨K₁, hlip₁⟩
    rcases hγ₂.1 with ⟨K₂, hlip₂⟩
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ γ₁ (2 * τ)
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ γ₂ (2 * τ - 1)
    let γcat : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ if τ ≤ 1 / 2 then f τ else g τ
    have hlin₁ : LipschitzOnWith 2 (fun τ : ℝ ↦ 2 * τ) (Icc 0 (1 / 2)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a _ b _
      simp only [NNReal.coe_ofNat, Real.dist_eq]
      rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    have hf_lip : LipschitzOnWith (K₁ * 2) f (Icc 0 (1 / 2)) :=
      hlip₁.comp hlin₁ (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hlin₂ : LipschitzOnWith 2 (fun τ : ℝ ↦ 2 * τ - 1) (Icc (1 / 2) 1) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a _ b _
      simp only [NNReal.coe_ofNat, Real.dist_eq]
      rw [show (2 * a - 1) - (2 * b - 1) = 2 * (a - b) by ring, abs_mul,
        abs_of_nonneg (by norm_num)]
    have hg_lip : LipschitzOnWith (K₂ * 2) g (Icc (1 / 2) 1) :=
      hlip₂.comp hlin₂ (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hmid : f (1 / 2) = g (1 / 2) := by
      dsimp [f, g]
      norm_num
      rw [hγ₁.2.2.1, hγ₂.2.1]
    have hcat_lip := lipschitzOnWith_piecewise_half hf_lip hg_lip hmid
    have hcat_mem : γcat ∈ obstacleOriginCurves R₀ Z y := by
      refine ⟨⟨_, hcat_lip⟩, ?_, ?_, ?_⟩
      · dsimp [γcat, f]
        norm_num
        exact hγ₁.2.1
      · dsimp [γcat, g]
        norm_num
        exact hγ₂.2.2.1
      · intro τ hτ
        dsimp [γcat]
        split_ifs with hle
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · dsimp [f]
            norm_num
            rwa [hγ₁.2.2.1]
          · exact hγ₁.2.2.2 (2 * τ) ⟨by linarith [hτ.1], by linarith⟩
        · have hgt : 1 / 2 < τ := not_le.mp hle
          exact hγ₂.2.2.2 (2 * τ - 1) ⟨by linarith, by linarith [hτ.2]⟩
    have hvar_cat : eVariationOn γcat (Icc 0 1) =
        eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := by
      have hunion : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      rw [← hunion, eVariationOn.union γcat (isGreatest_Icc (by norm_num))
        (isLeast_Icc (by norm_num))]
      have hcongr₁ : EqOn γcat f (Icc 0 (1 / 2)) :=
        fun τ hτ ↦ by simp only [γcat, hτ.2, ↓reduceIte]
      have hcongr₂ : EqOn γcat g (Icc (1 / 2) 1) := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hlt
        · simp only [γcat, le_rfl, ↓reduceIte]
          exact hmid
        · have hn : ¬(τ ≤ 1 / 2) := not_le.mpr hlt
          simp only [γcat, hn, ↓reduceIte]
      rw [eVariationOn.congr hcongr₁, eVariationOn.congr hcongr₂]
      have hm₁ : MonotoneOn (fun τ : ℝ ↦ 2 * τ) (Icc 0 (1 / 2)) :=
        fun a _ b _ hab ↦ by linarith
      have hm₂ : MonotoneOn (fun τ : ℝ ↦ 2 * τ - 1) (Icc (1 / 2) 1) :=
        fun a _ b _ hab ↦ by linarith
      have himg₁ : (fun τ : ℝ ↦ 2 * τ) '' Icc 0 (1 / 2) = Icc 0 1 := by
        ext u
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        · intro hu
          exact ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
      have himg₂ : (fun τ : ℝ ↦ 2 * τ - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
        ext u
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        · intro hu
          exact ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
      change eVariationOn (γ₁ ∘ fun τ ↦ 2 * τ) (Icc 0 (1 / 2)) +
        eVariationOn (γ₂ ∘ fun τ ↦ 2 * τ - 1) (Icc (1 / 2) 1) = _
      rw [eVariationOn.comp_eq_of_monotoneOn γ₁ _ hm₁, himg₁,
        eVariationOn.comp_eq_of_monotoneOn γ₂ _ hm₂, himg₂, hunion]
    exact (iInf₂_le γcat hcat_mem).trans_eq hvar_cat
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') (by norm_num)
  obtain ⟨γ₁, hγ₁, hlt₁⟩ := exists_lt_biInf_add h1 hhalf_pos
  obtain ⟨γ₂, hγ₂, hlt₂⟩ := exists_lt_biInf_add h2 hhalf_pos
  calc
    obstacleMinTimeENN R₀ Z y
        ≤ eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := hstep γ₁ hγ₁ γ₂ hγ₂
    _ ≤ (obstacleMinTimeENN R₀ Z x + (ε : ℝ≥0∞) / 2) +
          (obstacleENNDist Z x y + (ε : ℝ≥0∞) / 2) := add_le_add hlt₁.le hlt₂.le
    _ = obstacleMinTimeENN R₀ Z x + obstacleENNDist Z x y + ε := by
          calc
            (obstacleMinTimeENN R₀ Z x + (ε : ℝ≥0∞) / 2) +
                (obstacleENNDist Z x y + (ε : ℝ≥0∞) / 2)
                = obstacleMinTimeENN R₀ Z x + obstacleENNDist Z x y +
                    ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
            _ = obstacleMinTimeENN R₀ Z x + obstacleENNDist Z x y + ε := by
                rw [ENNReal.add_halves]

example :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₁
    IsOptimalRay (Metric.ball 0 1) ∅ x (fun τ ↦ (1 - τ) • e₁ + τ • x) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₁]
  let x : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₁
  have hx_norm : ‖x‖ = 2 := by
    rw [norm_smul, he₁_norm, Real.norm_of_nonneg (by norm_num), mul_one]
  let γbar : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ (1 - τ) • e₁ + τ • x
  let γseq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun n τ ↦
    (1 - τ) • ((1 - 1 / ((n : ℝ) + 2)) • e₁) + τ • x
  have hmem : ∀ n, γseq n ∈ obstacleOriginCurves (Metric.ball 0 1) ∅ x := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcoeff_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one hn]
      linarith
    have hcoeff_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    refine ⟨⟨_, (lipschitzWith_affineSeg _ x).lipschitzOnWith⟩, ?_, ?_, fun _ _ ↦ by simp⟩
    · simp only [γseq, sub_zero, one_smul, zero_smul, add_zero, Metric.mem_ball, dist_zero_right,
        norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg hcoeff_pos.le]
      exact hcoeff_lt
    · simp [γseq]
  have hvar_seq : ∀ n, eVariationOn (γseq n) (Icc 0 1) =
      ENNReal.ofReal (1 + 1 / ((n : ℝ) + 2)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdist : dist ((1 - 1 / ((n : ℝ) + 2)) • e₁) x = 1 + 1 / ((n : ℝ) + 2) := by
      have hsub : (1 - 1 / ((n : ℝ) + 2)) • e₁ - x =
          (-(1 + 1 / ((n : ℝ) + 2))) • e₁ := by
        dsimp [x]
        module
      rw [dist_eq_norm, hsub, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (by positivity)]
    rw [show (γseq n) = fun τ ↦ (1 - τ) • ((1 - 1 / ((n : ℝ) + 2)) • e₁) + τ • x from rfl,
      eVariationOn_affineSeg _ x zero_le_one, sub_zero, one_mul, hdist]
  have hvar_tend : Tendsto (fun n ↦ eVariationOn (γseq n) (Icc 0 1)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    simp_rw [hvar_seq]
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa [add_assoc, one_add_one_eq_two] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa using ENNReal.tendsto_ofReal hreal
  have hmin_eq : obstacleMinTimeENN (Metric.ball 0 1) ∅ x = 1 := by
    refine le_antisymm ?_ ?_
    · refine ge_of_tendsto hvar_tend (Eventually.of_forall fun n ↦ ?_)
      rw [obstacleMinTimeENN_def]
      exact iInf₂_le (γseq n) (hmem n)
    · rw [obstacleMinTimeENN_def]
      refine le_iInf₂ fun γ hγ ↦ ?_
      have hg0 : ‖γ 0‖ < 1 := by simpa [dist_zero_right] using hγ.2.1
      have hg1 : ‖γ 1‖ = 2 := by rw [hγ.2.2.1, hx_norm]
      have htri : 1 ≤ dist (γ 0) (γ 1) := by
        have h1 : ‖γ 1‖ ≤ ‖γ 0‖ + ‖γ 1 - γ 0‖ := by
          simpa [add_sub_cancel] using norm_add_le (γ 0) (γ 1 - γ 0)
        rw [dist_comm, dist_eq_norm]
        linarith
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
        _ ≤ ENNReal.ofReal (dist (γ 0) (γ 1)) := ENNReal.ofReal_le_ofReal htri
        _ = edist (γ 0) (γ 1) := (edist_dist _ _).symm
        _ ≤ eVariationOn γ (Icc 0 1) :=
            eVariationOn.edist_le γ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨nndist x e₁, (lipschitzWith_affineSeg e₁ x).lipschitzOnWith⟩, ?_,
    by dsimp [γbar]; simp, γseq, hmem, hmin_eq.symm ▸ hvar_tend, ?_⟩
  · rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    dsimp [γbar]
    rw [sub_zero, one_smul, zero_smul, add_zero, Metric.mem_closedBall, dist_zero_right]
    exact he₁_norm.le
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [(tendsto_order.mp hzero).2 ε hε] with n hn τ hτ
    have hdiff : γbar τ - γseq n τ = ((1 - τ) / ((n : ℝ) + 2)) • e₁ := by
      dsimp [γbar, γseq]
      module
    rw [dist_eq_norm, hdiff, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hle : (1 - τ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_right (by linarith [hτ.1]) (by positivity)
    exact lt_of_le_of_lt hle hn

/-! ### 2. Static Isotropic Blocking, Density Completeness, and Geometric Covariance -/

/-- Burned region $R^Z_{R_0}(t) := \{x \in \mathbb{R}^2 \setminus Z : u^Z_{R_0}(x) \le t\}$. -/
@[expose]
def isotropicBurnedRegion (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∉ Z ∧ obstacleMinTimeENN R₀ Z x ≤ ENNReal.ofReal t}

theorem isotropicBurnedRegion_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    isotropicBurnedRegion R₀ Z t =
      {x | x ∉ Z ∧ obstacleMinTimeENN R₀ Z x ≤ ENNReal.ofReal t} := by rfl

/-- Cumulative burned region $R^Z_{R_0, \infty} := \bigcup_{t \ge 0} R^Z_{R_0}(t)$. -/
@[expose]
def cumulativeBurnedRegion (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ (t : ℝ) (_ : 0 ≤ t), isotropicBurnedRegion R₀ Z t

theorem cumulativeBurnedRegion_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) :
    cumulativeBurnedRegion R₀ Z =
      ⋃ (t : ℝ) (_ : 0 ≤ t), isotropicBurnedRegion R₀ Z t := by rfl

/-- Monotonicity of the burned region in time: $t_1 \le t_2 \implies R^Z_{R_0}(t_1) \subseteq
R^Z_{R_0}(t_2)$. -/
theorem isotropicBurnedRegion_mono_time {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    isotropicBurnedRegion R₀ Z t₁ ⊆ isotropicBurnedRegion R₀ Z t₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (ENNReal.ofReal_le_ofReal ht)⟩

/-- Static isotropic admissibility at speed $\sigma > 0$:
$\mathcal{H}^1(Z \cap \overline{R^Z_{R_0}(t)}) \le \sigma t$ for all $t \ge 0$. -/
@[expose]
def IsIsotropicAdmissible (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ t : ℝ, 0 ≤ t →
    μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z t)) ≤ ENNReal.ofReal (σ * t)

theorem isIsotropicAdmissible_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    IsIsotropicAdmissible R₀ Z σ ↔
      0 < σ ∧ ∀ t : ℝ, 0 ≤ t →
        μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z t)) ≤ ENNReal.ofReal (σ * t) := by rfl

/-- Static isotropic blocking strategy at speed $\sigma > 0$: isotropically admissible, finite
length $\mathcal{H}^1(Z) < \infty$, and bounded cumulative burned region $R^Z_{R_0, \infty}$. -/
@[expose]
def IsIsotropicBlocking (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) : Prop :=
  IsIsotropicAdmissible R₀ Z σ ∧ μH[1] Z < ⊤ ∧
    Bornology.IsBounded (cumulativeBurnedRegion R₀ Z)

theorem isIsotropicBlocking_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    IsIsotropicBlocking R₀ Z σ ↔
      IsIsotropicAdmissible R₀ Z σ ∧ μH[1] Z < ⊤ ∧
        Bornology.IsBounded (cumulativeBurnedRegion R₀ Z) := by rfl

/-- Admissibility functional $\mathcal{A}^Z_{R_0, \sigma}(x) \in [-\infty, +\infty]$: equals
$+\infty$ when $u^Z_{R_0}(x) = +\infty$, and
$u^Z_{R_0}(x) - \frac{1}{\sigma} \mathcal{H}^1(Z \cap \overline{R^Z_{R_0}(u^Z_{R_0}(x))})$
when $u^Z_{R_0}(x) < +\infty$. -/
noncomputable def admissibilityFunctional (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if obstacleMinTimeENN R₀ Z x = ⊤ then ⊤
  else
    let u := (obstacleMinTimeENN R₀ Z x).toReal
    (u : EReal) -
      ((1 / σ : ℝ) : EReal) * (μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z u))).toEReal

theorem admissibilityFunctional_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    admissibilityFunctional R₀ Z σ x =
      if obstacleMinTimeENN R₀ Z x = ⊤ then ⊤
      else
        let u := (obstacleMinTimeENN R₀ Z x).toReal
        (u : EReal) -
          ((1 / σ : ℝ) : EReal) *
            (μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z u))).toEReal := by rfl

/-- When $x$ is unreachable ($u^Z_{R_0}(x) = \infty$), $\mathcal{A}^Z_{R_0, \sigma}(x) = +\infty$.
-/
theorem admissibilityFunctional_top {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))} (σ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : obstacleMinTimeENN R₀ Z x = ⊤) :
    admissibilityFunctional R₀ Z σ x = ⊤ := by
  simp [admissibilityFunctional, hx]

/-- On reachable points ($u^Z_{R_0}(x) < \infty$) where the intercepted barrier has finite
$\mathcal{H}^1$-measure, $\mathcal{A}^Z_{R_0, \sigma}(x)$ equals the real difference
$u^Z_{R_0}(x) - \frac{1}{\sigma} \mathcal{H}^1(Z \cap \overline{R^Z_{R_0}(u^Z_{R_0}(x))})$. -/
theorem admissibilityFunctional_eq_of_lt_top {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))} (σ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : obstacleMinTimeENN R₀ Z x < ⊤)
    (hfin : μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z
      (obstacleMinTimeENN R₀ Z x).toReal)) < ⊤) :
    admissibilityFunctional R₀ Z σ x =
      (((obstacleMinTimeENN R₀ Z x).toReal -
        (1 / σ) * (μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z
          (obstacleMinTimeENN R₀ Z x).toReal))).toReal : ℝ) : EReal) := by
  rw [admissibilityFunctional_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne]
  dsimp only
  have hm : (μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z
      (obstacleMinTimeENN R₀ Z x).toReal))).toEReal =
      ((μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z
        (obstacleMinTimeENN R₀ Z x).toReal))).toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hm, ← EReal.coe_mul, ← EReal.coe_sub]

/-- Saturated set $\mathcal{S}(Z) := \{x \in Z : u^Z_{R_0}(x) < \infty \text{ and }
\mathcal{A}^Z_{R_0, \sigma}(x) = 0\}$. -/
@[expose]
def saturatedSet (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ Z | obstacleMinTimeENN R₀ Z x < ⊤ ∧ admissibilityFunctional R₀ Z σ x = 0}

theorem saturatedSet_def (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    saturatedSet R₀ Z σ =
      {x ∈ Z | obstacleMinTimeENN R₀ Z x < ⊤ ∧ admissibilityFunctional R₀ Z σ x = 0} := by rfl

/-- Density-completeness of a planar barrier $Z$: every point with strictly positive upper
$1$-density $\limsup_{r \to 0^+} \frac{\mathcal{H}^1(Z \cap B_r(x))}{2 r} > 0$ belongs to $Z$. -/
@[expose]
def IsDensityCompleteSet (Z : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2),
    0 < limsup (fun r : ℝ ↦ μH[1] (Z ∩ Metric.ball x r) / ENNReal.ofReal (2 * r)) (𝓝[>] 0) →
      x ∈ Z

theorem isDensityCompleteSet_def (Z : Set (EuclideanSpace ℝ (Fin 2))) :
    IsDensityCompleteSet Z ↔
      ∀ x : EuclideanSpace ℝ (Fin 2),
        0 < limsup (fun r : ℝ ↦ μH[1] (Z ∩ Metric.ball x r) / ENNReal.ofReal (2 * r))
          (𝓝[>] 0) → x ∈ Z := by rfl

/-- Bressan's isotropic fire blocking conjecture: for $0 < \sigma \le 2$, no finite-length
isotropically blocking barrier exists for $(B_1(0), \sigma)$. -/
@[expose]
def BressanFireConjecture : Prop :=
  ∀ σ : ℝ, 0 < σ → σ ≤ 2 → ¬∃ Z, IsIsotropicBlocking (Metric.ball 0 1) Z σ

@[simp, grind =]
theorem obstacleOriginCurves_empty_source (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleOriginCurves ∅ Z x = ∅ := by
  ext γ
  simp [obstacleOriginCurves]

@[simp, grind =]
theorem obstacleMinTimeENN_empty_source (Z : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleMinTimeENN ∅ Z x = ⊤ := by
  simp [obstacleMinTimeENN]

@[simp, grind =]
theorem isotropicBurnedRegion_empty_source (Z : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    isotropicBurnedRegion ∅ Z t = ∅ := by
  ext x
  simp [isotropicBurnedRegion, ENNReal.ofReal_ne_top]

@[simp, grind =]
theorem cumulativeBurnedRegion_empty_source (Z : Set (EuclideanSpace ℝ (Fin 2))) :
    cumulativeBurnedRegion ∅ Z = ∅ := by
  ext x
  simp [cumulativeBurnedRegion]

@[simp, grind =]
theorem saturatedSet_empty_barrier (R₀ : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    saturatedSet R₀ ∅ σ = ∅ := by
  ext x
  simp [saturatedSet]

@[simp, grind =]
theorem saturatedSet_empty_source (Z : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    saturatedSet ∅ Z σ = ∅ := by
  ext x
  simp [saturatedSet]

example :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let Z : Set (EuclideanSpace ℝ (Fin 2)) := {y | ‖y‖ = 1} ∪ {p}
    p ∈ Z ∧ obstacleMinTimeENN {0} Z p = ⊤ ∧ admissibilityFunctional {0} Z 1 p = ⊤ ∧
      p ∉ saturatedSet {0} Z 1 := by
  intro p Z
  have hpZ : p ∈ Z := Or.inr rfl
  have hp_norm : ‖p‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [p]
  have hemp : obstacleOriginCurves {0} Z p = ∅ := by
    ext γ
    simp only [obstacleOriginCurves_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hlip⟩, hγ0, hγ1, havoid⟩
    have h0 : ‖γ 0‖ = 0 := by rw [mem_singleton_iff.mp hγ0, norm_zero]
    have h1 : ‖γ 1‖ = 2 := by rw [hγ1, hp_norm]
    have hcont : ContinuousOn (fun τ ↦ ‖γ τ‖) (Icc 0 1) :=
      continuous_norm.comp_continuousOn hlip.continuousOn
    obtain ⟨τ, hτ, hτ_norm⟩ := intermediate_value_Icc zero_le_one hcont
      (show (1 : ℝ) ∈ Icc ‖γ 0‖ ‖γ 1‖ by rw [h0, h1]; norm_num)
    have hτ_lt : τ < 1 := by
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · dsimp at hτ_norm; linarith
      · exact hlt
    exact havoid τ ⟨hτ.1, hτ_lt⟩ (Or.inl hτ_norm)
  have htop : obstacleMinTimeENN {0} Z p = ⊤ := by
    simp [obstacleMinTimeENN_def, hemp]
  refine ⟨hpZ, htop, admissibilityFunctional_top 1 htop, ?_⟩
  simp [saturatedSet_def, htop]

/-! ### 3. Density-Completeness, Nonnegativity, and Geometric Covariance -/

/-- Every closed subset $Z \subseteq \mathbb{R}^2$ is density-complete. -/
theorem isDensityCompleteSet_of_isClosed {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hclosed : IsClosed Z) : IsDensityCompleteSet Z := by
  intro x hpos
  by_contra hx
  obtain ⟨r₀, hr₀_pos, hdisj⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx
  have hev : (fun r : ℝ ↦ μH[1] (Z ∩ Metric.ball x r) / ENNReal.ofReal (2 * r)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    have hemp : Z ∩ Metric.ball x r = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hyZ, hyB⟩
      exact hdisj (Metric.ball_subset_ball hr.2.le hyB) hyZ
    simp [hemp]
  rw [Filter.limsup_congr hev, limsup_const] at hpos
  exact lt_irrefl 0 hpos

/-- For an isotropically admissible barrier $Z$, $\mathcal{A}^Z_{R_0, \sigma}(x) \ge 0$ for all
$x \in \mathbb{R}^2$. -/
theorem admissibilityFunctional_nonneg_of_admissible {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))}
    {σ : ℝ} (hadm : IsIsotropicAdmissible R₀ Z σ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ admissibilityFunctional R₀ Z σ x := by
  by_cases htop : obstacleMinTimeENN R₀ Z x = ⊤
  · rw [admissibilityFunctional_top σ htop]
    exact le_top
  have hx : obstacleMinTimeENN R₀ Z x < ⊤ := lt_top_iff_ne_top.mpr htop
  rcases hadm with ⟨hσ_pos, hbound⟩
  set u := (obstacleMinTimeENN R₀ Z x).toReal
  have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
  have hle_enn := hbound u hu_nn
  have hfin : μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z u)) < ⊤ :=
    lt_of_le_of_lt hle_enn ENNReal.ofReal_lt_top
  rw [admissibilityFunctional_eq_of_lt_top σ hx hfin]
  have hle_real : (μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z u))).toReal ≤ σ * u := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg hσ_pos.le hu_nn)] at h
  have hdiv : (1 / σ) * (μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z u))).toReal ≤ u := by
    rw [one_div_mul_eq_div, div_le_iff₀' hσ_pos]
    exact hle_real
  exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hdiv)

/-- Source monotonicity: shrinking $R_0' \subseteq R_0$ preserves both isotropic admissibility and
isotropic blocking. -/
theorem isIsotropicBlocking_mono_source {R₀' R₀ Z : Set (EuclideanSpace ℝ (Fin 2))} {σ : ℝ}
    (hsub : R₀' ⊆ R₀) :
    (IsIsotropicAdmissible R₀ Z σ → IsIsotropicAdmissible R₀' Z σ) ∧
      (IsIsotropicBlocking R₀ Z σ → IsIsotropicBlocking R₀' Z σ) := by
  have hcurves : ∀ x, obstacleOriginCurves R₀' Z x ⊆ obstacleOriginCurves R₀ Z x :=
    fun _ _ hγ ↦ ⟨hγ.1, hsub hγ.2.1, hγ.2.2⟩
  have htime : ∀ x, obstacleMinTimeENN R₀ Z x ≤ obstacleMinTimeENN R₀' Z x :=
    fun x ↦ biInf_mono (hcurves x)
  have hreg : ∀ t, isotropicBurnedRegion R₀' Z t ⊆ isotropicBurnedRegion R₀ Z t :=
    fun t x hx ↦ ⟨hx.1, (htime x).trans hx.2⟩
  have hadm_imp : IsIsotropicAdmissible R₀ Z σ → IsIsotropicAdmissible R₀' Z σ := by
    rintro ⟨hσ, hb⟩
    refine ⟨hσ, fun t ht ↦ ?_⟩
    exact (measure_mono (inter_subset_inter_right Z (closure_mono (hreg t)))).trans (hb t ht)
  refine ⟨hadm_imp, fun hblk ↦ ⟨hadm_imp hblk.1, hblk.2.1, hblk.2.2.subset ?_⟩⟩
  refine iUnion₂_mono fun t _ ↦ hreg t

private lemma obstacleMinTimeENN_translate_le (v : EuclideanSpace ℝ (Fin 2))
    (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleMinTimeENN (v +ᵥ R₀) (v +ᵥ Z) (v + x) ≤ obstacleMinTimeENN R₀ Z x := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  rcases hγ.1 with ⟨K, hlip⟩
  let γv : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ v + γ τ
  have hlip_v : LipschitzOnWith K γv (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
    intro a ha b hb
    simpa [γv, dist_add_left] using hlip a ha b hb
  have hmem_v : γv ∈ obstacleOriginCurves (v +ᵥ R₀) (v +ᵥ Z) (v + x) := by
    refine ⟨⟨K, hlip_v⟩, ⟨γ 0, hγ.2.1, rfl⟩, by simp [γv, hγ.2.2.1], ?_⟩
    intro τ hτ ⟨z, hz, heq⟩
    have hgz : z = γ τ := add_left_cancel heq
    exact hγ.2.2.2 τ hτ (hgz ▸ hz)
  have hvar_v : eVariationOn γv (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
    simp only [eVariationOn, γv, edist_dist, dist_add_left]
  exact (iInf₂_le γv hmem_v).trans_eq hvar_v

/-- Translation covariance of isotropic admissibility and blocking under
$(R_0, Z) \mapsto (v + R_0, v + Z)$. -/
theorem isIsotropicBlocking_translate (v : EuclideanSpace ℝ (Fin 2))
    {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))} {σ : ℝ} :
    (IsIsotropicAdmissible R₀ Z σ → IsIsotropicAdmissible (v +ᵥ R₀) (v +ᵥ Z) σ) ∧
      (IsIsotropicBlocking R₀ Z σ → IsIsotropicBlocking (v +ᵥ R₀) (v +ᵥ Z) σ) := by
  let T : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) := IsometryEquiv.vaddConst v
  have hT_apply : ∀ x, T x = v + x := fun x ↦ by simp [T, vadd_eq_add, add_comm]
  have htime : ∀ x, obstacleMinTimeENN (v +ᵥ R₀) (v +ᵥ Z) (v + x) = obstacleMinTimeENN R₀ Z x := by
    intro x
    refine le_antisymm (obstacleMinTimeENN_translate_le v R₀ Z x) ?_
    have hinv := obstacleMinTimeENN_translate_le (-v) (v +ᵥ R₀) (v +ᵥ Z) (v + x)
    have h1 : (-v) +ᵥ (v +ᵥ R₀) = R₀ := neg_vadd_vadd v R₀
    have h2 : (-v) +ᵥ (v +ᵥ Z) = Z := neg_vadd_vadd v Z
    have h3 : -v + (v + x) = x := by abel
    rwa [h1, h2, h3] at hinv
  have hZ_eq : v +ᵥ Z = T '' Z := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by dsimp; rw [hT_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by dsimp; rw [hT_apply]⟩
  have hreg : ∀ t, isotropicBurnedRegion (v +ᵥ R₀) (v +ᵥ Z) t =
      T '' isotropicBurnedRegion R₀ Z t := by
    intro t
    ext y
    constructor
    · intro hy
      refine ⟨-v + y, ⟨?_, ?_⟩, by rw [hT_apply]; abel⟩
      · intro hz
        exact hy.1 ⟨-v + y, hz, by change v + (-v + y) = y; abel⟩
      · have heq := htime (-v + y)
        have hv : v + (-v + y) = y := by abel
        rw [hv] at heq
        exact heq ▸ hy.2
    · rintro ⟨x, hx, rfl⟩
      rw [hT_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, heq⟩
        have hzx : z = x := add_left_cancel heq
        exact hx.1 (hzx ▸ hz)
      · rw [htime x]
        exact hx.2
  have hadm_imp : IsIsotropicAdmissible R₀ Z σ →
      IsIsotropicAdmissible (v +ᵥ R₀) (v +ᵥ Z) σ := by
    rintro ⟨hσ, hb⟩
    refine ⟨hσ, fun t ht ↦ ?_⟩
    have hT_homeo :
        (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = T.toHomeomorph := rfl
    rw [hreg t, hT_homeo, ← T.toHomeomorph.image_closure, ← hT_homeo, hZ_eq,
      ← image_inter T.injective, T.hausdorffMeasure_image]
    exact hb t ht
  refine ⟨hadm_imp, fun hblk ↦ ⟨hadm_imp hblk.1, ?_, ?_⟩⟩
  · rw [hZ_eq, T.hausdorffMeasure_image]
    exact hblk.2.1
  · have hcum : cumulativeBurnedRegion (v +ᵥ R₀) (v +ᵥ Z) =
        T '' cumulativeBurnedRegion R₀ Z := by
      ext y
      simp only [cumulativeBurnedRegion, mem_iUnion, exists_prop, hreg, mem_image]
      constructor
      · rintro ⟨t, ht, x, hx, rfl⟩
        exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
      · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
        exact ⟨t, ht, x, hx, rfl⟩
    rw [hcum]
    exact T.isometry.lipschitzWith.isBounded_image hblk.2.2

private lemma eVariationOn_smul {r : ℝ} (hr : 0 < r)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) :
    eVariationOn (fun τ ↦ r • γ τ) s = ENNReal.ofReal r * eVariationOn γ s := by
  simp only [eVariationOn, edist_dist, dist_eq_norm]
  have hpoint : ∀ a b, ENNReal.ofReal ‖r • γ a - r • γ b‖ =
      ENNReal.ofReal r * ENNReal.ofReal ‖γ a - γ b‖ := by
    intro a b
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ENNReal.ofReal_mul hr.le]
  simp_rw [hpoint, ← Finset.mul_sum, ENNReal.mul_iSup]

private lemma obstacleMinTimeENN_scale_le {r : ℝ} (hr : 0 < r)
    (R₀ Z : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    obstacleMinTimeENN (r • R₀) (r • Z) (r • x) ≤
      ENNReal.ofReal r * obstacleMinTimeENN R₀ Z x := by
  by_cases htop : obstacleMinTimeENN R₀ Z x = ⊤
  · rw [htop, ENNReal.mul_top (by simp [hr])]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hδ : 0 < (ε : ℝ≥0∞) / ENNReal.ofReal r :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') ENNReal.ofReal_ne_top
  obtain ⟨γ, hγ, hlt⟩ := exists_lt_biInf_add htop hδ
  rcases hγ.1 with ⟨K, hlip⟩
  let γr : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ r • γ τ
  let r_nn : ℝ≥0 := ⟨r, hr.le⟩
  have hlip_r : LipschitzOnWith (r_nn * K) γr (Icc 0 1) := by
    have hcoe : ((r_nn * K : ℝ≥0) : ℝ) = r * (K : ℝ) := rfl
    rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
    intro a ha b hb
    dsimp only [γr]
    rw [hcoe, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      ← dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip a ha b hb) hr.le
  have hmem_r : γr ∈ obstacleOriginCurves (r • R₀) (r • Z) (r • x) := by
    refine ⟨⟨r_nn * K, hlip_r⟩, ⟨γ 0, hγ.2.1, rfl⟩, by simp [γr, hγ.2.2.1], ?_⟩
    intro τ hτ ⟨z, hz, heq⟩
    have hgz : z = γ τ := smul_right_injective _ hr.ne' heq
    exact hγ.2.2.2 τ hτ (hgz ▸ hz)
  have hlt' : eVariationOn γ (Icc 0 1) ≤
      obstacleMinTimeENN R₀ Z x + (ε : ℝ≥0∞) / ENNReal.ofReal r := hlt.le
  calc
    obstacleMinTimeENN (r • R₀) (r • Z) (r • x)
        ≤ eVariationOn γr (Icc 0 1) := iInf₂_le γr hmem_r
    _ = ENNReal.ofReal r * eVariationOn γ (Icc 0 1) := eVariationOn_smul hr γ (Icc 0 1)
    _ ≤ ENNReal.ofReal r * (obstacleMinTimeENN R₀ Z x + (ε : ℝ≥0∞) / ENNReal.ofReal r) := by
        gcongr
    _ = ENNReal.ofReal r * obstacleMinTimeENN R₀ Z x + ε := by
        rw [mul_add, ENNReal.mul_div_cancel (by simp [hr]) ENNReal.ofReal_ne_top]

/-- Positive dilation covariance of isotropic admissibility and blocking under
$(R_0, Z) \mapsto (r R_0, r Z)$ for $r > 0$. -/
theorem isIsotropicBlocking_scale {r : ℝ} (hr : 0 < r)
    {R₀ Z : Set (EuclideanSpace ℝ (Fin 2))} {σ : ℝ} :
    (IsIsotropicAdmissible R₀ Z σ → IsIsotropicAdmissible (r • R₀) (r • Z) σ) ∧
      (IsIsotropicBlocking R₀ Z σ → IsIsotropicBlocking (r • R₀) (r • Z) σ) := by
  have hr_ne : r ≠ 0 := hr.ne'
  have htime : ∀ x, obstacleMinTimeENN (r • R₀) (r • Z) (r • x) =
      ENNReal.ofReal r * obstacleMinTimeENN R₀ Z x := by
    intro x
    refine le_antisymm (obstacleMinTimeENN_scale_le hr R₀ Z x) ?_
    have hinv := obstacleMinTimeENN_scale_le (inv_pos.mpr hr) (r • R₀) (r • Z) (r • x)
    rw [inv_smul_smul₀ hr_ne, inv_smul_smul₀ hr_ne, inv_smul_smul₀ hr_ne] at hinv
    calc
      ENNReal.ofReal r * obstacleMinTimeENN R₀ Z x
          ≤ ENNReal.ofReal r *
              (ENNReal.ofReal r⁻¹ * obstacleMinTimeENN (r • R₀) (r • Z) (r • x)) := by gcongr
      _ = (ENNReal.ofReal r * ENNReal.ofReal r⁻¹) *
            obstacleMinTimeENN (r • R₀) (r • Z) (r • x) := (mul_assoc _ _ _).symm
      _ = obstacleMinTimeENN (r • R₀) (r • Z) (r • x) := by
            rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr_ne, ENNReal.ofReal_one, one_mul]
  let S_homeo : Homeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    Homeomorph.smul (Units.mk0 r hr_ne)
  have hS_apply : ∀ x, S_homeo x = r • x := fun _ ↦ rfl
  have hreg : ∀ t : ℝ, 0 ≤ t →
      isotropicBurnedRegion (r • R₀) (r • Z) (r * t) =
        S_homeo '' isotropicBurnedRegion R₀ Z t := by
    intro t ht
    ext y
    constructor
    · intro hy
      refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, by simp [hS_apply, smul_inv_smul₀ hr_ne]⟩
      · intro hz
        exact hy.1 ⟨r⁻¹ • y, hz, smul_inv_smul₀ hr_ne y⟩
      · have hinv := obstacleMinTimeENN_scale_le (inv_pos.mpr hr) (r • R₀) (r • Z) y
        rw [inv_smul_smul₀ hr_ne, inv_smul_smul₀ hr_ne] at hinv
        calc
          obstacleMinTimeENN R₀ Z (r⁻¹ • y)
              ≤ ENNReal.ofReal r⁻¹ * obstacleMinTimeENN (r • R₀) (r • Z) y := hinv
          _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r * t) := by gcongr; exact hy.2
          _ = ENNReal.ofReal t := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel_left₀ hr_ne]
    · rintro ⟨x, hx, rfl⟩
      rw [hS_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, heq⟩
        exact hx.1 (smul_right_injective _ hr_ne heq ▸ hz)
      · rw [htime x, ENNReal.ofReal_mul hr.le]
        gcongr
        exact hx.2
  have hnnnorm_r : ((‖r‖₊ ^ (1 : ℝ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [NNReal.rpow_one, Real.nnNorm_of_nonneg hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]
  have hadm_imp : IsIsotropicAdmissible R₀ Z σ →
      IsIsotropicAdmissible (r • R₀) (r • Z) σ := by
    rintro ⟨hσ, hb⟩
    refine ⟨hσ, fun t ht ↦ ?_⟩
    have ht_div : 0 ≤ t / r := div_nonneg ht hr.le
    have hrt : r * (t / r) = t := mul_div_cancel₀ t hr_ne
    have hZ_eq : r • Z = S_homeo '' Z := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [← hrt, hreg (t / r) ht_div, ← S_homeo.image_closure, hZ_eq,
      ← image_inter S_homeo.injective]
    have hsmul_set : S_homeo '' (Z ∩ closure (isotropicBurnedRegion R₀ Z (t / r))) =
        r • (Z ∩ closure (isotropicBurnedRegion R₀ Z (t / r))) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [hsmul_set, MeasureTheory.Measure.hausdorffMeasure_smul₀ zero_le_one hr_ne,
      ENNReal.smul_def, smul_eq_mul, hnnnorm_r]
    calc
      ENNReal.ofReal r * μH[1] (Z ∩ closure (isotropicBurnedRegion R₀ Z (t / r)))
          ≤ ENNReal.ofReal r * ENNReal.ofReal (σ * (t / r)) := by
              gcongr
              exact hb _ ht_div
      _ = ENNReal.ofReal (σ * (r * (t / r))) := by
          rw [← ENNReal.ofReal_mul hr.le]
          congr 1
          ring
  refine ⟨hadm_imp, fun hblk ↦ ⟨hadm_imp hblk.1, ?_, ?_⟩⟩
  · rw [MeasureTheory.Measure.hausdorffMeasure_smul₀ zero_le_one hr_ne, ENNReal.smul_def,
      smul_eq_mul, hnnnorm_r]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hblk.2.1
  · have hcum_sub : cumulativeBurnedRegion (r • R₀) (r • Z) ⊆
        (fun x ↦ r • x) '' cumulativeBurnedRegion R₀ Z := by
      rintro y ⟨_, ⟨t, rfl⟩, _, ⟨ht, rfl⟩, hy⟩
      have ht_div : 0 ≤ t / r := div_nonneg ht hr.le
      have hy' : y ∈ S_homeo '' isotropicBurnedRegion R₀ Z (t / r) := by
        rw [← hreg (t / r) ht_div, mul_div_cancel₀ t hr_ne]
        exact hy
      rcases hy' with ⟨x, hx, rfl⟩
      exact ⟨x, mem_iUnion₂.mpr ⟨t / r, ht_div, hx⟩, rfl⟩
    exact ((lipschitzWith_smul r).isBounded_image hblk.2.2).subset hcum_sub

/-- Ball-shift speed transformation: if $Z \cap B_1(0) = \emptyset$ and $Z$ blocks
$(\{0\}, \sigma)$, then for every $\varepsilon \in (0, 1)$, $Z$ blocks
$(B_\varepsilon(0), \sigma / (1 - \varepsilon))$. -/
theorem isIsotropicBlocking_ball_of_origin {Z : Set (EuclideanSpace ℝ (Fin 2))} {σ ε : ℝ}
    (hdisj : Z ∩ Metric.ball 0 1 = ∅) (hblk : IsIsotropicBlocking {0} Z σ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IsIsotropicBlocking (Metric.ball 0 ε) Z (σ / (1 - ε)) := by
  have hσ_pos : 0 < σ := hblk.1.1
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hshift_time : ∀ x, obstacleMinTimeENN {0} Z x ≤
      obstacleMinTimeENN (Metric.ball 0 ε) Z x + ENNReal.ofReal ε := by
    intro x
    by_cases htop : obstacleMinTimeENN (Metric.ball 0 ε) Z x = ⊤
    · simp [htop]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨γ, hγ, hlt_γ⟩ := exists_lt_biInf_add htop (by exact_mod_cast hδ : (0 : ℝ≥0∞) < δ)
    rcases hγ.1 with ⟨K, hlip⟩
    let y₀ := γ 0
    have hy₀_lt : ‖y₀‖ < ε := by simpa [y₀, dist_zero_right] using hγ.2.1
    let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun τ ↦ (1 - 2 * τ) • (0 : EuclideanSpace ℝ (Fin 2)) + (2 * τ) • y₀
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ γ (2 * τ - 1)
    let γcat : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ if τ ≤ 1 / 2 then f τ else g τ
    have hlin₁ : LipschitzOnWith 2 (fun τ : ℝ ↦ 2 * τ) (Icc 0 (1 / 2)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a _ b _
      simp only [NNReal.coe_ofNat, Real.dist_eq]
      rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    have hf_lip : LipschitzOnWith (nndist y₀ 0 * 2) f (Icc 0 (1 / 2)) :=
      (lipschitzWith_affineSeg 0 y₀).comp_lipschitzOnWith hlin₁
    have hlin₂ : LipschitzOnWith 2 (fun τ : ℝ ↦ 2 * τ - 1) (Icc (1 / 2) 1) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a _ b _
      simp only [NNReal.coe_ofNat, Real.dist_eq]
      rw [show (2 * a - 1) - (2 * b - 1) = 2 * (a - b) by ring, abs_mul,
        abs_of_nonneg (by norm_num)]
    have hg_lip : LipschitzOnWith (K * 2) g (Icc (1 / 2) 1) :=
      hlip.comp hlin₂ (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hmid : f (1 / 2) = g (1 / 2) := by
      dsimp [f, g, y₀]
      norm_num
    have hcat_lip := lipschitzOnWith_piecewise_half hf_lip hg_lip hmid
    have hcat_mem : γcat ∈ obstacleOriginCurves {0} Z x := by
      refine ⟨⟨_, hcat_lip⟩, ?_, ?_, ?_⟩
      · simp [γcat, f]
      · dsimp [γcat, g]
        norm_num
        exact hγ.2.2.1
      · intro τ hτ
        dsimp [γcat]
        split_ifs with hle
        · have hnorm : ‖f τ‖ < 1 := by
            dsimp [f]
            rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hτ.1])]
            nlinarith [norm_nonneg y₀, hε.1, hε.2]
          intro hz
          have hmem_inter : f τ ∈ Z ∩ Metric.ball 0 1 := ⟨hz, by simpa using hnorm⟩
          rw [hdisj] at hmem_inter
          exact hmem_inter
        · have hgt : 1 / 2 < τ := not_le.mp hle
          exact hγ.2.2.2 (2 * τ - 1) ⟨by linarith, by linarith [hτ.2]⟩
    have hvar_cat : eVariationOn γcat (Icc 0 1) ≤
        eVariationOn γ (Icc 0 1) + ENNReal.ofReal ε := by
      have hunion : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      have hcongr₁ : EqOn γcat f (Icc 0 (1 / 2)) :=
        fun τ hτ ↦ by simp only [γcat, hτ.2, ↓reduceIte]
      have hcongr₂ : EqOn γcat g (Icc (1 / 2) 1) := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hlt
        · simp only [γcat, le_rfl, ↓reduceIte]
          exact hmid
        · have hn : ¬(τ ≤ 1 / 2) := not_le.mpr hlt
          simp only [γcat, hn, ↓reduceIte]
      have hm₁ : MonotoneOn (fun τ : ℝ ↦ 2 * τ) (Icc 0 (1 / 2)) :=
        fun a _ b _ hab ↦ by linarith
      have hm₂ : MonotoneOn (fun τ : ℝ ↦ 2 * τ - 1) (Icc (1 / 2) 1) :=
        fun a _ b _ hab ↦ by linarith
      have himg₁ : (fun τ : ℝ ↦ 2 * τ) '' Icc 0 (1 / 2) = Icc 0 1 := by
        ext u; constructor
        · rintro ⟨τ, hτ, rfl⟩; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        · intro hu; exact ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
      have himg₂ : (fun τ : ℝ ↦ 2 * τ - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
        ext u; constructor
        · rintro ⟨τ, hτ, rfl⟩; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        · intro hu; exact ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
      have h1 : eVariationOn f (Icc 0 (1 / 2)) = ENNReal.ofReal ‖y₀‖ := by
        change eVariationOn ((fun u ↦ (1 - u) • (0 : EuclideanSpace ℝ (Fin 2)) + u • y₀) ∘
          fun τ ↦ 2 * τ) (Icc 0 (1 / 2)) = _
        rw [eVariationOn.comp_eq_of_monotoneOn _ _ hm₁, himg₁,
          eVariationOn_affineSeg 0 y₀ zero_le_one, sub_zero, one_mul, dist_zero_left]
      have h2 : eVariationOn g (Icc (1 / 2) 1) = eVariationOn γ (Icc 0 1) := by
        change eVariationOn (γ ∘ fun τ ↦ 2 * τ - 1) (Icc (1 / 2) 1) = _
        rw [eVariationOn.comp_eq_of_monotoneOn γ _ hm₂, himg₂]
      calc
        eVariationOn γcat (Icc 0 1)
            = eVariationOn γcat (Icc 0 (1 / 2) ∪ Icc (1 / 2) 1) := by rw [hunion]
        _ = eVariationOn γcat (Icc 0 (1 / 2)) + eVariationOn γcat (Icc (1 / 2) 1) :=
              eVariationOn.union γcat (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
        _ = ENNReal.ofReal ‖y₀‖ + eVariationOn γ (Icc 0 1) := by
              rw [eVariationOn.congr hcongr₁, eVariationOn.congr hcongr₂, h1, h2]
        _ = eVariationOn γ (Icc 0 1) + ENNReal.ofReal ‖y₀‖ := add_comm _ _
        _ ≤ eVariationOn γ (Icc 0 1) + ENNReal.ofReal ε := by gcongr
    have hlt_γ' : eVariationOn γ (Icc 0 1) ≤
        obstacleMinTimeENN (Metric.ball 0 ε) Z x + δ := hlt_γ.le
    calc
      obstacleMinTimeENN {0} Z x ≤ eVariationOn γcat (Icc 0 1) := iInf₂_le γcat hcat_mem
      _ ≤ eVariationOn γ (Icc 0 1) + ENNReal.ofReal ε := hvar_cat
      _ ≤ (obstacleMinTimeENN (Metric.ball 0 ε) Z x + δ) + ENNReal.ofReal ε := by
            gcongr
      _ = obstacleMinTimeENN (Metric.ball 0 ε) Z x + ENNReal.ofReal ε + δ := by ac_rfl
  have hreg_sub : ∀ t : ℝ, 0 ≤ t →
      isotropicBurnedRegion (Metric.ball 0 ε) Z t ⊆
        isotropicBurnedRegion {0} Z (t + ε) := by
    intro t ht x hx
    refine ⟨hx.1, (hshift_time x).trans ?_⟩
    rw [ENNReal.ofReal_add ht hε.1.le]
    gcongr
    exact hx.2
  refine ⟨⟨div_pos hσ_pos h1mε_pos, fun t ht ↦ ?_⟩, hblk.2.1, ?_⟩
  · by_cases ht_small : t < 1 - ε
    · have hball_sub : isotropicBurnedRegion {0} Z (t + ε) ⊆
          Metric.closedBall 0 (t + ε) := by
        intro x hx
        have hed := (edist_le_obstacleMinTimeENN_singleton Z 0 x).trans hx.2
        rw [edist_dist, dist_zero_left] at hed
        have hnorm : ‖x‖ ≤ t + ε :=
          (ENNReal.ofReal_le_ofReal_iff (by linarith [hε.1])).mp hed
        simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
      have hcl_sub : closure (isotropicBurnedRegion (Metric.ball 0 ε) Z t) ⊆
          Metric.ball 0 1 := by
        calc
          closure (isotropicBurnedRegion (Metric.ball 0 ε) Z t)
              ⊆ closure (isotropicBurnedRegion {0} Z (t + ε)) := closure_mono (hreg_sub t ht)
          _ ⊆ Metric.closedBall 0 (t + ε) :=
              closure_minimal hball_sub Metric.isClosed_closedBall
          _ ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball (by linarith)
      have hemp : Z ∩ closure (isotropicBurnedRegion (Metric.ball 0 ε) Z t) = ∅ :=
        eq_empty_of_subset (inter_subset_inter_right Z hcl_sub) hdisj
      simp [hemp]
    · have ht_ge : 1 - ε ≤ t := not_lt.mp ht_small
      have hineq : σ * (t + ε) ≤ σ / (1 - ε) * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mε_pos, mul_assoc]
        have hdeg2 : (t + ε) * (1 - ε) ≤ t := by nlinarith [hε.1, hε.2, ht_ge]
        exact mul_le_mul_of_nonneg_left hdeg2 hσ_pos.le
      calc
        μH[1] (Z ∩ closure (isotropicBurnedRegion (Metric.ball 0 ε) Z t))
            ≤ μH[1] (Z ∩ closure (isotropicBurnedRegion {0} Z (t + ε))) :=
              measure_mono (inter_subset_inter_right Z (closure_mono (hreg_sub t ht)))
        _ ≤ ENNReal.ofReal (σ * (t + ε)) := hblk.1.2 (t + ε) (by linarith [hε.1])
        _ ≤ ENNReal.ofReal (σ / (1 - ε) * t) := ENNReal.ofReal_le_ofReal hineq
  · refine hblk.2.2.subset ?_
    rintro x ⟨_, ⟨t, rfl⟩, _, ⟨ht, rfl⟩, hx⟩
    exact mem_iUnion₂.mpr ⟨t + ε, by linarith [hε.1], hreg_sub t ht hx⟩

end PaperLib.ObstacleReachability
