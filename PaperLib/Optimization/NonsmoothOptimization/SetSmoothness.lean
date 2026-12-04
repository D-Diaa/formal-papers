/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Set Smoothness, Hausdorff Lipschitz Set Maps, and Parametric Value Functions

Foundational nonsmooth variational analysis for set-valued mappings
$Y : E_1 \to \mathrm{Set}\, E_2$ and parametric optimal value functions over normed and inner
product spaces:

- **Effective domain & Hausdorff Lipschitz regularity**: `NonsmoothOptimization.setDom`,
  `NonsmoothOptimization.IsHausdorffLipschitzOn`, `NonsmoothOptimization.IsHausdorffLipschitz`
  (using `Metric.hausdorffEDist` to guard against the totalized zero default of
  `Metric.hausdorffDist`), with inf-distance and selection bounds.
- **Set smoothness**: `NonsmoothOptimization.HasQuadSetApproxOn`,
  `NonsmoothOptimization.IsSetSmoothOn`, `NonsmoothOptimization.IsSetSmooth`, exact Minkowski ball
  equivalences (`hasQuadSetApproxOn_iff_subset_add_closedBall`,
  `isSetSmoothOn_iff_subset_add_closedBall`), constant-set and smooth singleton constructions, and
  positive/negative witnesses on $\mathbb{R}$.
- **Parametric optimal value functions**: `NonsmoothOptimization.pessimisticValue`,
  `NonsmoothOptimization.optimisticValue`, `NonsmoothOptimization.hyperObjWeakModulus`, negation
  duality, sum-metric and Euclidean product-metric Lipschitz bounds, and weak convexity/concavity
  under set smoothness and joint smoothness.
- **Second-order remainder & residual backfilling**:
  `NonsmoothOptimization.norm_sub_fderiv_apply_le_half_mul_sq`,
  `NonsmoothOptimization.norm_convex_combo_sub_le_half_mul_sq` (and `WithLp 2 (E₁ × E₂)` forms),
  and `NonsmoothOptimization.residualBackfillPoint` synchronization identities.
-/

@[expose] public section

open Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### Effective domain and Hausdorff Lipschitz set-valued mappings -/

section SetDom

variable {α β : Type*}

/-- Effective domain $\mathrm{dom}(Y) = \{x \in \alpha \mid Y(x) \neq \emptyset\}$. -/
def setDom (Y : α → Set β) : Set α := {x : α | (Y x).Nonempty}

theorem setDom_def (Y : α → Set β) : setDom Y = {x : α | (Y x).Nonempty} := rfl

@[simp, grind =]
theorem mem_setDom_iff {Y : α → Set β} {x : α} : x ∈ setDom Y ↔ (Y x).Nonempty := Iff.rfl

theorem setDom_eq_univ_of_nonempty {Y : α → Set β} (h : ∀ x, (Y x).Nonempty) :
    setDom Y = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ mem_setDom_iff.mpr (h x)

@[simp]
theorem setDom_const_nonempty {s : Set β} (hs : s.Nonempty) :
    setDom (fun _ : α ↦ s) = Set.univ := setDom_eq_univ_of_nonempty fun _ ↦ hs

@[simp]
theorem setDom_const_empty : setDom (fun _ : α ↦ (∅ : Set β)) = ∅ := by ext x; simp

end SetDom

section HausdorffLipschitz

variable {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
  {L L₁ L₂ : ℝ} {D D₁ D₂ : Set E₁} {Y : E₁ → Set E₂}

/-- $L$-Hausdorff Lipschitz continuity of $Y : E_1 \to \mathrm{Set}\, E_2$ on $D \subseteq E_1$,
stated with `Metric.hausdorffEDist` to guard against the totalized zero default of
`Metric.hausdorffDist` on empty or unbounded images. -/
def IsHausdorffLipschitzOn (L : ℝ) (D : Set E₁) (Y : E₁ → Set E₂) : Prop :=
  0 ≤ L ∧
    ∀ x ∈ D, ∀ x' ∈ D, Metric.hausdorffEDist (Y x) (Y x') ≤ ENNReal.ofReal (L * dist x x')

@[simp]
theorem isHausdorffLipschitzOn_iff :
    IsHausdorffLipschitzOn L D Y ↔
      0 ≤ L ∧
        ∀ x ∈ D, ∀ x' ∈ D,
          Metric.hausdorffEDist (Y x) (Y x') ≤ ENNReal.ofReal (L * dist x x') := Iff.rfl

/-- Global $L$-Hausdorff Lipschitz continuity of $Y : E_1 \to \mathrm{Set}\, E_2$. -/
def IsHausdorffLipschitz (L : ℝ) (Y : E₁ → Set E₂) : Prop := IsHausdorffLipschitzOn L Set.univ Y

@[simp]
theorem isHausdorffLipschitz_iff :
    IsHausdorffLipschitz L Y ↔
      0 ≤ L ∧
        ∀ x x' : E₁, Metric.hausdorffEDist (Y x) (Y x') ≤ ENNReal.ofReal (L * dist x x') := by
  simp [IsHausdorffLipschitz, IsHausdorffLipschitzOn]

theorem IsHausdorffLipschitzOn.nonneg (h : IsHausdorffLipschitzOn L D Y) : 0 ≤ L := h.1

theorem IsHausdorffLipschitzOn.hausdorffEDist_le (h : IsHausdorffLipschitzOn L D Y)
    {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D) :
    Metric.hausdorffEDist (Y x) (Y x') ≤ ENNReal.ofReal (L * dist x x') := h.2 x hx x' hx'

theorem IsHausdorffLipschitzOn.hausdorffEDist_ne_top (h : IsHausdorffLipschitzOn L D Y)
    {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D) :
    Metric.hausdorffEDist (Y x) (Y x') ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.hausdorffEDist_le hx hx')

theorem IsHausdorffLipschitzOn.nonempty_of_mem (h : IsHausdorffLipschitzOn L D Y)
    {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D) (hne : (Y x).Nonempty) : (Y x').Nonempty :=
  Metric.nonempty_of_hausdorffEDist_ne_top hne (h.hausdorffEDist_ne_top hx hx')

theorem IsHausdorffLipschitzOn.mono (hL : L₁ ≤ L₂) (h : IsHausdorffLipschitzOn L₁ D Y) :
    IsHausdorffLipschitzOn L₂ D Y :=
  ⟨h.1.trans hL, fun x hx x' hx' ↦ (h.2 x hx x' hx').trans <|
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hL dist_nonneg)⟩

theorem IsHausdorffLipschitzOn.mono_set (hsub : D₁ ⊆ D₂) (h : IsHausdorffLipschitzOn L D₂ Y) :
    IsHausdorffLipschitzOn L D₁ Y :=
  ⟨h.1, fun x hx x' hx' ↦ h.2 x (hsub hx) x' (hsub hx')⟩

theorem IsHausdorffLipschitzOn.hausdorffDist_le (h : IsHausdorffLipschitzOn L D Y)
    {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D) :
    Metric.hausdorffDist (Y x) (Y x') ≤ L * dist x x' :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.1 dist_nonneg) (h.hausdorffEDist_le hx hx')

theorem IsHausdorffLipschitzOn.infEDist_le_of_mem (h : IsHausdorffLipschitzOn L D Y)
    {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D) {y : E₂} (hy : y ∈ Y x) :
    Metric.infEDist y (Y x') ≤ ENNReal.ofReal (L * dist x x') :=
  (Metric.infEDist_le_hausdorffEDist_of_mem hy).trans (h.hausdorffEDist_le hx hx')

theorem IsHausdorffLipschitzOn.infDist_le_of_mem (h : IsHausdorffLipschitzOn L D Y)
    {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D) {y : E₂} (hy : y ∈ Y x) :
    Metric.infDist y (Y x') ≤ L * dist x x' :=
  (Metric.infDist_le_hausdorffDist_of_mem hy (h.hausdorffEDist_ne_top hx hx')).trans
    (h.hausdorffDist_le hx hx')

/-- Approximate selection for Hausdorff Lipschitz set maps. -/
theorem IsHausdorffLipschitzOn.exists_dist_lt_of_mem (h : IsHausdorffLipschitzOn L D Y)
    {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D) {y : E₂} (hy : y ∈ Y x) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' ∈ Y x', dist y y' < L * dist x x' + ε :=
  Metric.exists_dist_lt_of_hausdorffDist_lt hy
    (lt_of_le_of_lt (h.hausdorffDist_le hx hx') (lt_add_of_pos_right _ hε))
    (h.hausdorffEDist_ne_top hx hx')

/-- Exact closest selection when $Y(x')$ is compact. -/
theorem IsHausdorffLipschitzOn.exists_mem_dist_le_of_mem_isCompact
    (h : IsHausdorffLipschitzOn L D Y) {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D)
    (hcomp : IsCompact (Y x')) {y : E₂} (hy : y ∈ Y x) :
    ∃ y' ∈ Y x', dist y y' ≤ L * dist x x' := by
  obtain ⟨y', hy', hdist⟩ := hcomp.exists_infDist_eq_dist (h.nonempty_of_mem hx hx' ⟨y, hy⟩) y
  exact ⟨y', hy', hdist ▸ h.infDist_le_of_mem hx hx' hy⟩

/-- Exact closest selection when $Y(x')$ is closed in a proper metric space. -/
theorem IsHausdorffLipschitzOn.exists_mem_dist_le_of_mem_isClosed [ProperSpace E₂]
    (h : IsHausdorffLipschitzOn L D Y) {x x' : E₁} (hx : x ∈ D) (hx' : x' ∈ D)
    (hclosed : IsClosed (Y x')) {y : E₂} (hy : y ∈ Y x) :
    ∃ y' ∈ Y x', dist y y' ≤ L * dist x x' := by
  obtain ⟨y', hy', hdist⟩ := hclosed.exists_infDist_eq_dist (h.nonempty_of_mem hx hx' ⟨y, hy⟩) y
  exact ⟨y', hy', hdist ▸ h.infDist_le_of_mem hx hx' hy⟩

/-- A constant set-valued map is $0$-Hausdorff Lipschitz on any domain. -/
theorem isHausdorffLipschitzOn_const (D : Set E₁) (s : Set E₂) :
    IsHausdorffLipschitzOn 0 D (fun _ ↦ s) := ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- A single-valued $L$-Lipschitz map $x \mapsto \{f(x)\}$ is $L$-Hausdorff Lipschitz on $D$. -/
theorem isHausdorffLipschitzOn_singleton {f : E₁ → E₂} (hL : 0 ≤ L)
    (hf : ∀ x ∈ D, ∀ x' ∈ D, dist (f x) (f x') ≤ L * dist x x') :
    IsHausdorffLipschitzOn L D (fun x ↦ {f x}) := by
  refine ⟨hL, fun x hx x' hx' ↦ ?_⟩
  rw [Metric.hausdorffEDist_singleton, edist_dist]
  exact ENNReal.ofReal_le_ofReal (hf x hx x' hx')

end HausdorffLipschitz

/-! ### Quadratic remainder and convex-combination bounds for Lipschitz derivatives -/

section SecondOrderRemainder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second-order quadratic remainder bound on a convex set: if $\Phi : E \to F$ has $H$-Lipschitz
Fréchet derivative $D\Phi$ on $S \subseteq E$, then
$\|\Phi(z') - \Phi(z) - D\Phi(z)(z' - z)\| \le \frac{H}{2}\|z' - z\|^2$. -/
theorem norm_sub_fderiv_apply_le_half_mul_sq
    {S : Set E} (hS : Convex ℝ S) {Φ : E → F} {DΦ : E → E →L[ℝ] F} {H : ℝ}
    (hderiv : ∀ w ∈ S, HasFDerivWithinAt Φ (DΦ w) S w)
    (hlip : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ‖DΦ w₁ - DΦ w₂‖ ≤ H * ‖w₁ - w₂‖)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖Φ z' - Φ z - DΦ z (z' - z)‖ ≤ (H / 2) * ‖z' - z‖ ^ 2 := by
  let d : E := z' - z
  let γ : ℝ → E := fun t ↦ z + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    rw [show γ t = (1 - t) • z + t • z' by simp only [γ, d]; module]
    exact hS hz hz' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add z
  let r : ℝ → F := fun t ↦ Φ (γ t) - Φ z - t • DΦ z d
  let r' : ℝ → F := fun t ↦ (DΦ (γ t) - DΦ z) d
  have hr_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt r (r' t) (Icc 0 1) t := fun t ht ↦
    (((hderiv (γ t) (hγ_mem t ht)).comp_hasDerivWithinAt t (hγ_deriv t).hasDerivWithinAt
      (fun s hs ↦ hγ_mem s hs)).sub_const (Φ z)).sub
      (by simpa using ((hasDerivAt_id t).smul_const (DΦ z d)).hasDerivWithinAt)
  let B : ℝ → ℝ := fun t ↦ (H / 2) * t ^ 2 * ‖d‖ ^ 2
  let B' : ℝ → ℝ := fun t ↦ H * t * ‖d‖ ^ 2
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (hp.const_mul (H / 2)).mul_const (‖d‖ ^ 2) using 1; simp only [B']; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := fun t ht ↦ by
    have h2 := hlip (γ t) (hγ_mem t ⟨ht.1, ht.2.le⟩) z hz
    have h3 : ‖γ t - z‖ = t * ‖d‖ := by
      simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact ((DΦ (γ t) - DΦ z).le_opNorm d).trans
      ((mul_le_mul_of_nonneg_right h2 (norm_nonneg d)).trans_eq (by rw [h3]; simp only [B']; ring))
  simpa [r, γ, d, B] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hr_deriv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by simp [r, γ, B]) hB hbound (right_mem_Icc.mpr zero_le_one)

/-- Convex-combination interpolation bound for $\Phi : E \to F$ with $H$-Lipschitz Fréchet
derivative on a convex set $S \subseteq E$. -/
theorem norm_convex_combo_sub_le_half_mul_sq
    {S : Set E} (hS : Convex ℝ S) {Φ : E → F} {DΦ : E → E →L[ℝ] F} {H : ℝ}
    (hderiv : ∀ w ∈ S, HasFDerivWithinAt Φ (DΦ w) S w)
    (hlip : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ‖DΦ w₁ - DΦ w₂‖ ≤ H * ‖w₁ - w₂‖)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖θ • Φ z₁ + (1 - θ) • Φ z₂ - Φ (θ • z₁ + (1 - θ) • z₂)‖ ≤
      (H / 2) * θ * (1 - θ) * ‖z₁ - z₂‖ ^ 2 := by
  let zθ : E := θ • z₁ + (1 - θ) • z₂
  have hθ₁' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hzθ : zθ ∈ S := hS hz₁ hz₂ hθ₀ hθ₁' (add_sub_cancel θ 1)
  have h1 := norm_sub_fderiv_apply_le_half_mul_sq hS hderiv hlip hzθ hz₁
  have h2 := norm_sub_fderiv_apply_le_half_mul_sq hS hderiv hlip hzθ hz₂
  have hd1 : z₁ - zθ = (1 - θ) • (z₁ - z₂) := by simp only [zθ]; module
  have hd2 : z₂ - zθ = -(θ • (z₁ - z₂)) := by simp only [zθ]; module
  have hlin : θ • (Φ z₁ - Φ zθ - DΦ zθ (z₁ - zθ)) + (1 - θ) • (Φ z₂ - Φ zθ - DΦ zθ (z₂ - zθ)) =
      θ • Φ z₁ + (1 - θ) • Φ z₂ - Φ zθ := by
    rw [hd1, hd2, map_smul, map_neg, map_smul]; module
  calc
    ‖θ • Φ z₁ + (1 - θ) • Φ z₂ - Φ zθ‖
      = ‖θ • (Φ z₁ - Φ zθ - DΦ zθ (z₁ - zθ)) +
          (1 - θ) • (Φ z₂ - Φ zθ - DΦ zθ (z₂ - zθ))‖ := by rw [hlin]
    _ ≤ θ * ‖Φ z₁ - Φ zθ - DΦ zθ (z₁ - zθ)‖ +
          (1 - θ) * ‖Φ z₂ - Φ zθ - DΦ zθ (z₂ - zθ)‖ := (norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₀, Real.norm_of_nonneg hθ₁']
    _ ≤ θ * ((H / 2) * ‖z₁ - zθ‖ ^ 2) + (1 - θ) * ((H / 2) * ‖z₂ - zθ‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hθ₀) (mul_le_mul_of_nonneg_left h2 hθ₁')
    _ = (H / 2) * θ * (1 - θ) * ‖z₁ - z₂‖ ^ 2 := by
        rw [hd1, hd2, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hθ₁',
          Real.norm_of_nonneg hθ₀, mul_pow, mul_pow]; ring

private lemma abs_sub_combo_eq (a b c θ : ℝ) :
    |c - θ * a - (1 - θ) * b| = |θ * a + (1 - θ) * b - c| := by rw [← abs_neg]; congr 1; ring

/-- Scalar secant inequality on a convex set for $f : E \to \mathbb{R}$ with $L$-Lipschitz
Fréchet derivative. -/
theorem abs_combo_sub_le_half_mul_norm_sq
    {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {L : ℝ}
    (hderiv : ∀ w ∈ S, HasFDerivWithinAt f (f' w) S w)
    (hlip : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ‖f' w₁ - f' w₂‖ ≤ L * ‖w₁ - w₂‖)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    |f (θ • z₁ + (1 - θ) • z₂) - θ * f z₁ - (1 - θ) * f z₂| ≤
      (L / 2) * θ * (1 - θ) * ‖z₁ - z₂‖ ^ 2 := by
  have h := norm_convex_combo_sub_le_half_mul_sq hS hderiv hlip hz₁ hz₂ hθ₀ hθ₁
  rw [Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, ← abs_sub_combo_eq] at h; exact h

end SecondOrderRemainder

section SecondOrderRemainderProd

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Set E₁} {K : Set E₂}

private lemma convex_preimage_prod (hD : Convex ℝ D) (hK : Convex ℝ K) :
    Convex ℝ (WithLp.ofLp ⁻¹' (D ×ˢ K) : Set (WithLp 2 (E₁ × E₂))) :=
  fun _ hz₁ _ hz₂ _ _ ha hb hab ↦ ⟨hD hz₁.1 hz₂.1 ha hb hab, hK hz₁.2 hz₂.2 ha hb hab⟩

/-- Euclidean product-space quadratic Taylor remainder bound on `WithLp 2 (E₁ × E₂)`. -/
theorem norm_sub_fderiv_prod_le_half_mul_sq (hD : Convex ℝ D) (hK : Convex ℝ K)
    {Φ : E₁ × E₂ → F} {DΦ : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) →L[ℝ] F} {H : ℝ}
    (hderiv : ∀ z ∈ WithLp.ofLp ⁻¹' (D ×ˢ K),
      HasFDerivWithinAt (fun w : WithLp 2 (E₁ × E₂) ↦ Φ (WithLp.ofLp w)) (DΦ z)
        (WithLp.ofLp ⁻¹' (D ×ˢ K)) z)
    (hlip : ∀ z₁ ∈ WithLp.ofLp ⁻¹' (D ×ˢ K), ∀ z₂ ∈ WithLp.ofLp ⁻¹' (D ×ˢ K),
      ‖DΦ z₁ - DΦ z₂‖ ≤ H * ‖z₁ - z₂‖)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) {y₁ y₂ : E₂} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K) :
    ‖Φ (x₁, y₁) - Φ (x₂, y₂) - DΦ (WithLp.toLp 2 (x₂, y₂)) (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))‖ ≤
      (H / 2) * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have hrem := norm_sub_fderiv_apply_le_half_mul_sq (convex_preimage_prod hD hK) hderiv hlip
    (z := WithLp.toLp 2 (x₂, y₂)) (z' := WithLp.toLp 2 (x₁, y₁)) ⟨hx₂, hy₂⟩ ⟨hx₁, hy₁⟩
  rw [WithLp.prod_norm_sq_eq_of_L2] at hrem; exact hrem

/-- Euclidean product-space convex-combination interpolation bound on `WithLp 2 (E₁ × E₂)`. -/
theorem norm_convex_combo_prod_sub_le_half_mul_sq (hD : Convex ℝ D) (hK : Convex ℝ K)
    {Φ : E₁ × E₂ → F} {DΦ : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) →L[ℝ] F} {H : ℝ}
    (hderiv : ∀ z ∈ WithLp.ofLp ⁻¹' (D ×ˢ K),
      HasFDerivWithinAt (fun w : WithLp 2 (E₁ × E₂) ↦ Φ (WithLp.ofLp w)) (DΦ z)
        (WithLp.ofLp ⁻¹' (D ×ˢ K)) z)
    (hlip : ∀ z₁ ∈ WithLp.ofLp ⁻¹' (D ×ˢ K), ∀ z₂ ∈ WithLp.ofLp ⁻¹' (D ×ˢ K),
      ‖DΦ z₁ - DΦ z₂‖ ≤ H * ‖z₁ - z₂‖)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) {y₁ y₂ : E₂} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖θ • Φ (x₁, y₁) + (1 - θ) • Φ (x₂, y₂) -
        Φ (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂)‖ ≤
      (H / 2) * θ * (1 - θ) * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have hcombo := norm_convex_combo_sub_le_half_mul_sq (convex_preimage_prod hD hK) hderiv hlip
    (z₁ := WithLp.toLp 2 (x₁, y₁)) (z₂ := WithLp.toLp 2 (x₂, y₂)) ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩ hθ₀ hθ₁
  rw [WithLp.prod_norm_sq_eq_of_L2] at hcombo; exact hcombo

/-- Joint convex-combination secant inequality for $g : E_1 \times E_2 \to \mathbb{R}$ with
$L_g$-Lipschitz Fréchet derivative on `WithLp 2 (E₁ × E₂)` over $D \times K$. -/
theorem abs_combo_sub_prod_le_half_mul_norm_sq_on (hD : Convex ℝ D) (hK : Convex ℝ K)
    {g : E₁ × E₂ → ℝ} {g' : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) →L[ℝ] ℝ} {L_g : ℝ}
    (hderiv : ∀ z ∈ WithLp.ofLp ⁻¹' (D ×ˢ K),
      HasFDerivWithinAt (fun w : WithLp 2 (E₁ × E₂) ↦ g (WithLp.ofLp w)) (g' z)
        (WithLp.ofLp ⁻¹' (D ×ˢ K)) z)
    (hlip : ∀ z₁ ∈ WithLp.ofLp ⁻¹' (D ×ˢ K), ∀ z₂ ∈ WithLp.ofLp ⁻¹' (D ×ˢ K),
      ‖g' z₁ - g' z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) {y₁ y₂ : E₂} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    |g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) -
        θ * g (x₁, y₁) - (1 - θ) * g (x₂, y₂)| ≤
      (L_g / 2) * θ * (1 - θ) * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have h := norm_convex_combo_prod_sub_le_half_mul_sq hD hK hderiv hlip hx₁ hx₂ hy₁ hy₂ hθ₀ hθ₁
  rw [Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, ← abs_sub_combo_eq] at h; exact h

end SecondOrderRemainderProd

/-! ### Set smoothness and Minkowski ball inclusion -/

section SetSmoothness

variable {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [Module ℝ E₁]
  [SeminormedAddCommGroup E₂] [Module ℝ E₂] {L L₁ L₂ : ℝ} {D D₁ D₂ : Set E₁} {Y : E₁ → Set E₂}

/-- Quadratic convex-combination approximation with modulus $L$ on a convex domain $D$. -/
def HasQuadSetApproxOn (L : ℝ) (D : Set E₁) (Y : E₁ → Set E₂) : Prop :=
  Convex ℝ D ∧
    ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
      ∀ ⦃y⦄, y ∈ Y (θ • x₁ + (1 - θ) • x₂) →
        ∃ y₁ ∈ Y x₁, ∃ y₂ ∈ Y x₂,
          ‖θ • y₁ + (1 - θ) • y₂ - y‖ ≤ (L / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2

@[simp]
theorem hasQuadSetApproxOn_iff :
    HasQuadSetApproxOn L D Y ↔
      Convex ℝ D ∧
        ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
          ∀ ⦃y⦄, y ∈ Y (θ • x₁ + (1 - θ) • x₂) →
            ∃ y₁ ∈ Y x₁, ∃ y₂ ∈ Y x₂,
              ‖θ • y₁ + (1 - θ) • y₂ - y‖ ≤ (L / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 := Iff.rfl

/-- $L$-set smoothness of $Y : E_1 \to \mathrm{Set}\, E_2$ on a convex domain $D \subseteq E_1$:
quadratic convex-combination approximation together with pairwise Lipschitz branch alignment
$\|y_1 - y_2\|^2 \le L\|x_1 - x_2\|^2$. -/
def IsSetSmoothOn (L : ℝ) (D : Set E₁) (Y : E₁ → Set E₂) : Prop :=
  Convex ℝ D ∧
    ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
      ∀ ⦃y⦄, y ∈ Y (θ • x₁ + (1 - θ) • x₂) →
        ∃ y₁ ∈ Y x₁, ∃ y₂ ∈ Y x₂,
          ‖θ • y₁ + (1 - θ) • y₂ - y‖ ≤ (L / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 ∧
          ‖y₁ - y₂‖ ^ 2 ≤ L * ‖x₁ - x₂‖ ^ 2

@[simp]
theorem isSetSmoothOn_iff :
    IsSetSmoothOn L D Y ↔
      Convex ℝ D ∧
        ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
          ∀ ⦃y⦄, y ∈ Y (θ • x₁ + (1 - θ) • x₂) →
            ∃ y₁ ∈ Y x₁, ∃ y₂ ∈ Y x₂,
              ‖θ • y₁ + (1 - θ) • y₂ - y‖ ≤ (L / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 ∧
              ‖y₁ - y₂‖ ^ 2 ≤ L * ‖x₁ - x₂‖ ^ 2 := Iff.rfl

/-- $L$-set smoothness of $Y$ on its effective domain $\mathrm{dom}(Y)$. -/
def IsSetSmooth (L : ℝ) (Y : E₁ → Set E₂) : Prop := IsSetSmoothOn L (setDom Y) Y

@[simp]
theorem isSetSmooth_iff : IsSetSmooth L Y ↔ IsSetSmoothOn L (setDom Y) Y := Iff.rfl

theorem isSetSmooth_iff_isSetSmoothOn_univ (h : ∀ x, (Y x).Nonempty) :
    IsSetSmooth L Y ↔ IsSetSmoothOn L Set.univ Y := by
  rw [isSetSmooth_iff, setDom_eq_univ_of_nonempty h]

theorem IsSetSmoothOn.convex_dom (h : IsSetSmoothOn L D Y) : Convex ℝ D := h.1

theorem IsSetSmoothOn.hasQuadSetApproxOn (h : IsSetSmoothOn L D Y) : HasQuadSetApproxOn L D Y :=
  ⟨h.1, fun _ hx₁ _ hx₂ _ hθ₀ hθ₁ _ hy ↦
    let ⟨y₁, hy₁, y₂, hy₂, h3, _⟩ := h.2 hx₁ hx₂ hθ₀ hθ₁ hy; ⟨y₁, hy₁, y₂, hy₂, h3⟩⟩

theorem IsSetSmoothOn.mono (hL : L₁ ≤ L₂) (h : IsSetSmoothOn L₁ D Y) : IsSetSmoothOn L₂ D Y := by
  refine ⟨h.1, fun x₁ hx₁ x₂ hx₂ θ hθ₀ hθ₁ y hy ↦ ?_⟩
  rcases h.2 hx₁ hx₂ hθ₀ hθ₁ hy with ⟨y₁, hy₁, y₂, hy₂, h3, h4⟩
  have hθ : 0 ≤ θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 :=
    mul_nonneg (mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁)) (sq_nonneg _)
  exact ⟨y₁, hy₁, y₂, hy₂, h3.trans (by nlinarith),
    h4.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))⟩

theorem IsSetSmoothOn.mono_set (hD₁ : Convex ℝ D₁) (hsub : D₁ ⊆ D₂) (h : IsSetSmoothOn L D₂ Y) :
    IsSetSmoothOn L D₁ Y :=
  ⟨hD₁, fun _ hx₁ _ hx₂ _ hθ₀ hθ₁ _ hy ↦ h.2 (hsub hx₁) (hsub hx₂) hθ₀ hθ₁ hy⟩

/-- Exact equivalence between `HasQuadSetApproxOn L D Y` and the Minkowski ball inclusion. -/
theorem hasQuadSetApproxOn_iff_subset_add_closedBall :
    HasQuadSetApproxOn L D Y ↔
      Convex ℝ D ∧
        ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
          Y (θ • x₁ + (1 - θ) • x₂) ⊆
            θ • Y x₁ + (1 - θ) • Y x₂ +
              Metric.closedBall (0 : E₂) ((L / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2) := by
  constructor
  · rintro ⟨hD, hY⟩
    refine ⟨hD, fun x₁ hx₁ x₂ hx₂ θ hθ₀ hθ₁ y hy ↦ ?_⟩
    rcases hY hx₁ hx₂ hθ₀ hθ₁ hy with ⟨y₁, hy₁, y₂, hy₂, hnorm⟩
    exact ⟨θ • y₁ + (1 - θ) • y₂,
      ⟨θ • y₁, Set.smul_mem_smul_set hy₁, (1 - θ) • y₂, Set.smul_mem_smul_set hy₂, rfl⟩,
      y - (θ • y₁ + (1 - θ) • y₂),
      by rwa [Metric.mem_closedBall, dist_zero_right, norm_sub_rev], add_sub_cancel _ _⟩
  · rintro ⟨hD, hsub⟩
    refine ⟨hD, fun x₁ hx₁ x₂ hx₂ θ hθ₀ hθ₁ y hy ↦ ?_⟩
    rcases hsub hx₁ hx₂ hθ₀ hθ₁ hy with ⟨_, ⟨_, ha, _, hb, rfl⟩, e, he, rfl⟩
    rcases Set.mem_smul_set.mp ha with ⟨y₁, hy₁, rfl⟩
    rcases Set.mem_smul_set.mp hb with ⟨y₂, hy₂, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at he
    exact ⟨y₁, hy₁, y₂, hy₂, by
      rwa [show θ • y₁ + (1 - θ) • y₂ - (θ • y₁ + (1 - θ) • y₂ + e) = -e by abel, norm_neg]⟩

/-- A constant set-valued map $x \mapsto C$ is $0$-set-smooth on any convex domain $D$. -/
theorem isSetSmoothOn_const (hD : Convex ℝ D) (C : Set E₂) : IsSetSmoothOn 0 D (fun _ ↦ C) :=
  ⟨hD, fun _ _ _ _ θ _ _ y hy ↦ ⟨y, hy, y, hy, by
    rw [show θ • y + (1 - θ) • y - y = 0 by module, norm_zero]; simp, by simp⟩⟩

end SetSmoothness

section SetSmoothnessNormed

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private lemma smul_closedBall_zero_one {r : ℝ} (hr : 0 ≤ r) :
    r • Metric.closedBall (0 : E₂) 1 = Metric.closedBall (0 : E₂) r := by
  ext y; simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst h; rw [norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hu hr).trans_eq (mul_one r)
  · rcases eq_or_lt_of_le hr with rfl | hpos
    · exact ⟨0, by simp, by simp [norm_le_zero_iff.mp hy]⟩
    · exact ⟨r⁻¹ • y, by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
        exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr)).trans_eq
          (inv_mul_cancel₀ hpos.ne'),
        by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩

/-- Exact Minkowski inclusion characterization of `IsSetSmoothOn L D Y` with branch synchronization
`‖y₁ - y₂‖ ^ 2 ≤ L * ‖x₁ - x₂‖ ^ 2`. -/
theorem isSetSmoothOn_iff_subset_add_closedBall
    {L : ℝ} {D : Set E₁} {Y : E₁ → Set E₂} :
    IsSetSmoothOn L D Y ↔
      Convex ℝ D ∧
        ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
          Y (θ • x₁ + (1 - θ) • x₂) ⊆
            ((fun p : E₂ × E₂ ↦ θ • p.1 + (1 - θ) • p.2) ''
              {p : E₂ × E₂ | p.1 ∈ Y x₁ ∧ p.2 ∈ Y x₂ ∧ ‖p.1 - p.2‖ ^ 2 ≤ L * ‖x₁ - x₂‖ ^ 2}) +
              Metric.closedBall (0 : E₂) ((L / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2) := by
  constructor
  · rintro ⟨hD, hY⟩
    refine ⟨hD, fun x₁ hx₁ x₂ hx₂ θ hθ₀ hθ₁ y hy ↦ ?_⟩
    rcases hY hx₁ hx₂ hθ₀ hθ₁ hy with ⟨y₁, hy₁, y₂, hy₂, hnorm, halign⟩
    exact ⟨θ • y₁ + (1 - θ) • y₂, ⟨(y₁, y₂), ⟨hy₁, hy₂, halign⟩, rfl⟩,
      y - (θ • y₁ + (1 - θ) • y₂),
      by rwa [Metric.mem_closedBall, dist_zero_right, norm_sub_rev], add_sub_cancel _ _⟩
  · rintro ⟨hD, hsub⟩
    refine ⟨hD, fun x₁ hx₁ x₂ hx₂ θ hθ₀ hθ₁ y hy ↦ ?_⟩
    rcases hsub hx₁ hx₂ hθ₀ hθ₁ hy with ⟨_, ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂, halign⟩, rfl⟩, e, he, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at he
    exact ⟨y₁, hy₁, y₂, hy₂, by
      rwa [show θ • y₁ + (1 - θ) • y₂ - (θ • y₁ + (1 - θ) • y₂ + e) = -e by abel, norm_neg],
      halign⟩

/-- Minkowski unit-ball inclusion for a set-smooth mapping. -/
theorem IsSetSmoothOn.image_combo_subset_add_smul_closedBall_unit
    {L : ℝ} {D : Set E₁} {Y : E₁ → Set E₂} (h : IsSetSmoothOn L D Y)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Y (θ • x₁ + (1 - θ) • x₂) ⊆
      θ • Y x₁ + (1 - θ) • Y x₂ +
        ((L / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2) • Metric.closedBall (0 : E₂) 1 := fun y hy ↦ by
  rcases h.2 hx₁ hx₂ hθ₀ hθ₁ hy with ⟨_, _, _, _, hnorm, _⟩
  rw [smul_closedBall_zero_one ((norm_nonneg _).trans hnorm)]
  exact (hasQuadSetApproxOn_iff_subset_add_closedBall.mp h.hasQuadSetApproxOn).2
    hx₁ hx₂ hθ₀ hθ₁ hy

/-- A single-valued mapping $x \mapsto \{h(x)\}$ with $H$-Lipschitz Fréchet derivative bounded by
$M$ on a convex set $D$ is $\max(H, M^2)$-set-smooth on $D$. -/
theorem isSetSmoothOn_singleton_of_hasFDerivWithinAt
    {D : Set E₁} (hD : Convex ℝ D) {h : E₁ → E₂} {Dh : E₁ → E₁ →L[ℝ] E₂} {H M : ℝ}
    (hderiv : ∀ x ∈ D, HasFDerivWithinAt h (Dh x) D x) (hbound : ∀ x ∈ D, ‖Dh x‖ ≤ M)
    (hlip : ∀ x₁ ∈ D, ∀ x₂ ∈ D, ‖Dh x₁ - Dh x₂‖ ≤ H * ‖x₁ - x₂‖) :
    IsSetSmoothOn (max H (M ^ 2)) D (fun x ↦ {h x}) := by
  refine ⟨hD, fun x₁ hx₁ x₂ hx₂ θ hθ₀ hθ₁ y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hy; subst hy
  refine ⟨h x₁, mem_singleton _, h x₂, mem_singleton _, ?_, ?_⟩
  · have hq := norm_convex_combo_sub_le_half_mul_sq hD hderiv hlip hx₁ hx₂ hθ₀ hθ₁
    have hθ : 0 ≤ θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 :=
      mul_nonneg (mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁)) (sq_nonneg _)
    exact hq.trans (by nlinarith [le_max_left H (M ^ 2)])
  · have hdist : ‖h x₁ - h x₂‖ ≤ M * ‖x₁ - x₂‖ := by
      simpa using hD.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hx₂ hx₁
    have hsq : ‖h x₁ - h x₂‖ ^ 2 ≤ M ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
      nlinarith [norm_nonneg (h x₁ - h x₂)]
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end SetSmoothnessNormed

/-! ### Parametric optimal value functions and Lipschitz regularity -/

section ValueFunctions

variable {E₁ E₂ : Type*} {g g₁ g₂ : E₁ × E₂ → ℝ} {Y Y₁ Y₂ : E₁ → Set E₂} {x : E₁}

/-- Pessimistic parametric optimal value function $\phi(x) = \sup_{y \in Y(x)} g(x, y)$. -/
noncomputable def pessimisticValue (g : E₁ × E₂ → ℝ) (Y : E₁ → Set E₂) (x : E₁) : ℝ :=
  sSup ((fun y ↦ g (x, y)) '' Y x)

/-- Optimistic parametric optimal value function $\psi(x) = \inf_{y \in Y(x)} g(x, y)$. -/
noncomputable def optimisticValue (g : E₁ × E₂ → ℝ) (Y : E₁ → Set E₂) (x : E₁) : ℝ :=
  sInf ((fun y ↦ g (x, y)) '' Y x)

theorem pessimisticValue_def (g : E₁ × E₂ → ℝ) (Y : E₁ → Set E₂) (x : E₁) :
    pessimisticValue g Y x = sSup ((fun y ↦ g (x, y)) '' Y x) := rfl

theorem optimisticValue_def (g : E₁ × E₂ → ℝ) (Y : E₁ → Set E₂) (x : E₁) :
    optimisticValue g Y x = sInf ((fun y ↦ g (x, y)) '' Y x) := rfl

@[simp]
theorem pessimisticValue_singleton (g : E₁ × E₂ → ℝ) (h : E₁ → E₂) (x : E₁) :
    pessimisticValue g (fun z ↦ {h z}) x = g (x, h x) := by simp [pessimisticValue_def]

@[simp]
theorem optimisticValue_singleton (g : E₁ × E₂ → ℝ) (h : E₁ → E₂) (x : E₁) :
    optimisticValue g (fun z ↦ {h z}) x = g (x, h x) := by simp [optimisticValue_def]

/-- Exact duality $\psi(x; g, Y) = -\phi(x; -g, Y)$. -/
theorem optimisticValue_eq_neg_pessimisticValue_neg (g : E₁ × E₂ → ℝ) (Y : E₁ → Set E₂) (x : E₁) :
    optimisticValue g Y x = -pessimisticValue (-g) Y x := by
  rw [optimisticValue_def, pessimisticValue_def, Real.sInf_def]; congr 2; ext r
  simp only [mem_image, Pi.neg_apply, mem_neg]
  exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, by linarith⟩, fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, by linarith⟩⟩

/-- Exact duality $\phi(x; g, Y) = -\psi(x; -g, Y)$. -/
theorem pessimisticValue_eq_neg_optimisticValue_neg (g : E₁ × E₂ → ℝ) (Y : E₁ → Set E₂) (x : E₁) :
    pessimisticValue g Y x = -optimisticValue (-g) Y x := by
  rw [optimisticValue_eq_neg_pessimisticValue_neg (-g) Y x, neg_neg, neg_neg]

theorem le_pessimisticValue {y : E₂} (hy : y ∈ Y x)
    (hbdd : BddAbove ((fun y' ↦ g (x, y')) '' Y x)) :
    g (x, y) ≤ pessimisticValue g Y x := le_csSup hbdd ⟨y, hy, rfl⟩

theorem optimisticValue_le {y : E₂} (hy : y ∈ Y x)
    (hbdd : BddBelow ((fun y' ↦ g (x, y')) '' Y x)) :
    optimisticValue g Y x ≤ g (x, y) := csInf_le hbdd ⟨y, hy, rfl⟩

theorem optimisticValue_le_pessimisticValue (hne : (Y x).Nonempty)
    (hbddBelow : BddBelow ((fun y ↦ g (x, y)) '' Y x))
    (hbddAbove : BddAbove ((fun y ↦ g (x, y)) '' Y x)) :
    optimisticValue g Y x ≤ pessimisticValue g Y x :=
  let ⟨_, hy⟩ := hne; (optimisticValue_le hy hbddBelow).trans (le_pessimisticValue hy hbddAbove)

theorem pessimisticValue_mono_fun (hne : (Y x).Nonempty)
    (hle : ∀ y ∈ Y x, g₁ (x, y) ≤ g₂ (x, y)) (hbdd₂ : BddAbove ((fun y ↦ g₂ (x, y)) '' Y x)) :
    pessimisticValue g₁ Y x ≤ pessimisticValue g₂ Y x :=
  csSup_le (hne.image _) fun _ ⟨y, hy, hr⟩ ↦ hr ▸ (hle y hy).trans (le_pessimisticValue hy hbdd₂)

theorem optimisticValue_mono_fun (hne : (Y x).Nonempty)
    (hle : ∀ y ∈ Y x, g₁ (x, y) ≤ g₂ (x, y)) (hbdd₁ : BddBelow ((fun y ↦ g₁ (x, y)) '' Y x)) :
    optimisticValue g₁ Y x ≤ optimisticValue g₂ Y x :=
  le_csInf (hne.image _) fun _ ⟨y, hy, hr⟩ ↦ hr ▸ (optimisticValue_le hy hbdd₁).trans (hle y hy)

theorem pessimisticValue_mono_set (hne₁ : (Y₁ x).Nonempty) (hsub : Y₁ x ⊆ Y₂ x)
    (hbdd₂ : BddAbove ((fun y ↦ g (x, y)) '' Y₂ x)) :
    pessimisticValue g Y₁ x ≤ pessimisticValue g Y₂ x :=
  csSup_le_csSup hbdd₂ (hne₁.image _) (image_mono hsub)

theorem optimisticValue_anti_set (hne₁ : (Y₁ x).Nonempty) (hsub : Y₁ x ⊆ Y₂ x)
    (hbdd₂ : BddBelow ((fun y ↦ g (x, y)) '' Y₂ x)) :
    optimisticValue g Y₂ x ≤ optimisticValue g Y₁ x :=
  csInf_le_csInf hbdd₂ (hne₁.image _) (image_mono hsub)

private lemma bddAbove_neg_image_of_bddBelow (h : BddBelow ((fun y ↦ g (x, y)) '' Y x)) :
    BddAbove ((fun y ↦ (-g) (x, y)) '' Y x) :=
  let ⟨m, hm⟩ := h; ⟨-m, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ neg_le_neg (hm ⟨y, hy, rfl⟩)⟩

private lemma abs_neg_sub_neg (a b : ℝ) : |-a - -b| = |a - b| := by
  rw [← abs_neg]; congr 1; ring

private lemma mul_div_add_one_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    M * (ε / (M + 1)) ≤ ε := by
  rw [show M * (ε / (M + 1)) = (M / (M + 1)) * ε by ring]
  exact (mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hε.le).trans_eq
    (one_mul ε)

end ValueFunctions

section ValueLipschitz

variable {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
  {L_Y M : ℝ} {D : Set E₁} {Y : E₁ → Set E₂} {g : E₁ × E₂ → ℝ}

private lemma pessimisticValue_sub_le_of_dist_bound {C : ℝ}
    (hY : IsHausdorffLipschitzOn L_Y D Y) {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hne₁ : (Y x₁).Nonempty) (hbdd₂ : BddAbove ((fun y ↦ g (x₂, y)) '' Y x₂))
    (hstep : ∀ ε > 0, ∃ δ > 0, ∀ y₁ ∈ Y x₁, ∀ y₂ ∈ Y x₂,
      dist y₁ y₂ < L_Y * dist x₁ x₂ + δ → g (x₁, y₁) - g (x₂, y₂) ≤ C + ε) :
    pessimisticValue g Y x₁ - pessimisticValue g Y x₂ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hbound⟩ := hstep ε hε
  have hsup : pessimisticValue g Y x₁ ≤ pessimisticValue g Y x₂ + C + ε :=
    csSup_le (hne₁.image _) fun _ ⟨y₁, hy₁, hr⟩ ↦ hr ▸
      let ⟨y₂, hy₂, hdist⟩ := hY.exists_dist_lt_of_mem hx₁ hx₂ hy₁ hδ
      by linarith [hbound y₁ hy₁ y₂ hy₂ hdist, le_pessimisticValue hy₂ hbdd₂]
  linarith

/-- One-sided Lipschitz bound for `pessimisticValue` under sum-metric $M$-Lipschitzness of $g$
and $L_Y$-Hausdorff Lipschitzness of $Y$ on $D$. -/
theorem IsHausdorffLipschitzOn.pessimisticValue_sub_le
    (hY : IsHausdorffLipschitzOn L_Y D Y) (hM : 0 ≤ M)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (hne₁ : (Y x₁).Nonempty)
    (hbdd₂ : BddAbove ((fun y ↦ g (x₂, y)) '' Y x₂))
    (hlip : ∀ y₁ ∈ Y x₁, ∀ y₂ ∈ Y x₂,
      |g (x₁, y₁) - g (x₂, y₂)| ≤ M * (dist x₁ x₂ + dist y₁ y₂)) :
    pessimisticValue g Y x₁ - pessimisticValue g Y x₂ ≤ M * (1 + L_Y) * dist x₁ x₂ :=
  pessimisticValue_sub_le_of_dist_bound hY hx₁ hx₂ hne₁ hbdd₂ fun ε hε ↦
    ⟨ε / (M + 1), div_pos hε (by linarith), fun y₁ hy₁ y₂ hy₂ hdist ↦ by
      have hg := (le_abs_self _).trans (hlip y₁ hy₁ y₂ hy₂)
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hdist.le (dist x₁ x₂)) hM
      linarith [mul_div_add_one_le hM hε]⟩

/-- Lipschitz continuity of `pessimisticValue` with modulus $M(1 + L_Y)$ under sum-metric
$M$-Lipschitzness of $g$ and $L_Y$-Hausdorff Lipschitzness of $Y$ on $D$. -/
theorem IsHausdorffLipschitzOn.abs_pessimisticValue_sub_le
    (hY : IsHausdorffLipschitzOn L_Y D Y) (hM : 0 ≤ M)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (hne₁ : (Y x₁).Nonempty)
    (hbdd₁ : BddAbove ((fun y ↦ g (x₁, y)) '' Y x₁))
    (hbdd₂ : BddAbove ((fun y ↦ g (x₂, y)) '' Y x₂))
    (hlip : ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ Y x, ∀ y' ∈ Y x',
      |g (x, y) - g (x', y')| ≤ M * (dist x x' + dist y y')) :
    |pessimisticValue g Y x₁ - pessimisticValue g Y x₂| ≤ M * (1 + L_Y) * dist x₁ x₂ :=
  abs_sub_le_iff.mpr
    ⟨hY.pessimisticValue_sub_le hM hx₁ hx₂ hne₁ hbdd₂ (hlip x₁ hx₁ x₂ hx₂),
     dist_comm x₁ x₂ ▸ hY.pessimisticValue_sub_le hM hx₂ hx₁
       (hY.nonempty_of_mem hx₁ hx₂ hne₁) hbdd₁ (hlip x₂ hx₂ x₁ hx₁)⟩

/-- Lipschitz continuity of `optimisticValue` with modulus $M(1 + L_Y)$ under sum-metric
$M$-Lipschitzness of $g$ and $L_Y$-Hausdorff Lipschitzness of $Y$ on $D$. -/
theorem IsHausdorffLipschitzOn.abs_optimisticValue_sub_le
    (hY : IsHausdorffLipschitzOn L_Y D Y) (hM : 0 ≤ M)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (hne₁ : (Y x₁).Nonempty)
    (hbdd₁ : BddBelow ((fun y ↦ g (x₁, y)) '' Y x₁))
    (hbdd₂ : BddBelow ((fun y ↦ g (x₂, y)) '' Y x₂))
    (hlip : ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ Y x, ∀ y' ∈ Y x',
      |g (x, y) - g (x', y')| ≤ M * (dist x x' + dist y y')) :
    |optimisticValue g Y x₁ - optimisticValue g Y x₂| ≤ M * (1 + L_Y) * dist x₁ x₂ := by
  rw [optimisticValue_eq_neg_pessimisticValue_neg, optimisticValue_eq_neg_pessimisticValue_neg,
    abs_neg_sub_neg]
  exact hY.abs_pessimisticValue_sub_le hM hx₁ hx₂ hne₁ (bddAbove_neg_image_of_bddBelow hbdd₁)
    (bddAbove_neg_image_of_bddBelow hbdd₂) fun x hx x' hx' y hy y' hy' ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, abs_neg_sub_neg]; exact hlip x hx x' hx' y hy y' hy'

/-- Sharp Euclidean product-metric Lipschitz bound for `pessimisticValue` with modulus
$M\sqrt{1 + L_Y^2}$. -/
theorem IsHausdorffLipschitzOn.abs_pessimisticValue_sub_le_sqrt
    (hY : IsHausdorffLipschitzOn L_Y D Y) (hM : 0 ≤ M)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (hne₁ : (Y x₁).Nonempty)
    (hbdd₁ : BddAbove ((fun y ↦ g (x₁, y)) '' Y x₁))
    (hbdd₂ : BddAbove ((fun y ↦ g (x₂, y)) '' Y x₂))
    (hlip : ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ Y x, ∀ y' ∈ Y x',
      |g (x, y) - g (x', y')| ≤ M * Real.sqrt (dist x x' ^ 2 + dist y y' ^ 2)) :
    |pessimisticValue g Y x₁ - pessimisticValue g Y x₂| ≤
      M * Real.sqrt (1 + L_Y ^ 2) * dist x₁ x₂ := by
  have honeSide : ∀ u ∈ D, ∀ v ∈ D, (Y u).Nonempty → BddAbove ((fun y ↦ g (v, y)) '' Y v) →
      pessimisticValue g Y u - pessimisticValue g Y v ≤
        M * Real.sqrt (1 + L_Y ^ 2) * dist u v := fun u hu v hv hneu hbddv ↦
    pessimisticValue_sub_le_of_dist_bound hY hu hv hneu hbddv fun ε hε ↦
      ⟨ε / (M + 1), div_pos hε (by linarith), fun y₁ hy₁ y₂ hy₂ hdist ↦ by
        let δ : ℝ := ε / (M + 1)
        have hδ : 0 < δ := div_pos hε (by linarith)
        have hdy : dist y₁ y₂ ^ 2 ≤ (L_Y * dist u v + δ) ^ 2 := by
          nlinarith [dist_nonneg (x := y₁) (y := y₂), hdist.le,
            mul_nonneg hY.1 (dist_nonneg (x := u) (y := v)), hδ.le]
        have hLle : L_Y ≤ Real.sqrt (1 + L_Y ^ 2) :=
          (Real.sqrt_sq hY.1).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
        have hcross := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLle (dist_nonneg (x := u) (y := v))) hδ.le
        have hsqrt_le : Real.sqrt (dist u v ^ 2 + dist y₁ y₂ ^ 2) ≤
            Real.sqrt (1 + L_Y ^ 2) * dist u v + δ :=
          (Real.sqrt_le_sqrt <| by
            nlinarith [hdy, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + L_Y ^ 2), hcross]
          ).trans_eq (Real.sqrt_sq (by positivity))
        have hg := (le_abs_self _).trans (hlip u hu v hv y₁ hy₁ y₂ hy₂)
        have hmul := mul_le_mul_of_nonneg_left hsqrt_le hM
        linarith [mul_div_add_one_le hM hε]⟩
  exact abs_sub_le_iff.mpr ⟨honeSide x₁ hx₁ x₂ hx₂ hne₁ hbdd₂,
    dist_comm x₁ x₂ ▸ honeSide x₂ hx₂ x₁ hx₁ (hY.nonempty_of_mem hx₁ hx₂ hne₁) hbdd₁⟩

/-- Sharp Euclidean product-metric Lipschitz bound for `optimisticValue` with modulus
$M\sqrt{1 + L_Y^2}$. -/
theorem IsHausdorffLipschitzOn.abs_optimisticValue_sub_le_sqrt
    (hY : IsHausdorffLipschitzOn L_Y D Y) (hM : 0 ≤ M)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (hne₁ : (Y x₁).Nonempty)
    (hbdd₁ : BddBelow ((fun y ↦ g (x₁, y)) '' Y x₁))
    (hbdd₂ : BddBelow ((fun y ↦ g (x₂, y)) '' Y x₂))
    (hlip : ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ Y x, ∀ y' ∈ Y x',
      |g (x, y) - g (x', y')| ≤ M * Real.sqrt (dist x x' ^ 2 + dist y y' ^ 2)) :
    |optimisticValue g Y x₁ - optimisticValue g Y x₂| ≤
      M * Real.sqrt (1 + L_Y ^ 2) * dist x₁ x₂ := by
  rw [optimisticValue_eq_neg_pessimisticValue_neg, optimisticValue_eq_neg_pessimisticValue_neg,
    abs_neg_sub_neg]
  exact hY.abs_pessimisticValue_sub_le_sqrt hM hx₁ hx₂ hne₁
    (bddAbove_neg_image_of_bddBelow hbdd₁) (bddAbove_neg_image_of_bddBelow hbdd₂)
    fun x hx x' hx' y hy y' hy' ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, abs_neg_sub_neg]; exact hlip x hx x' hx' y hy y' hy'

end ValueLipschitz

/-! ### Weak convexity and weak concavity of parametric value functions -/

section WeakConvexityFromSetSmoothness

/-- Weak convexity/concavity modulus $\rho = M_g L_Y + L_g(1 + L_Y)$. -/
def hyperObjWeakModulus (M_g L_g L_Y : ℝ) : ℝ := M_g * L_Y + L_g * (1 + L_Y)

theorem hyperObjWeakModulus_def (M_g L_g L_Y : ℝ) :
    hyperObjWeakModulus M_g L_g L_Y = M_g * L_Y + L_g * (1 + L_Y) := rfl

section NormedSecant

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Secant inequality for `pessimisticValue` under $L_Y$-set smoothness of $Y$,
$M_g$-Lipschitzness of $g(x^\theta, \cdot)$ on $\mathrm{Conv}(\bigcup_{x \in D} Y(x))$, and the
$L_g$-joint smoothness secant bound. -/
theorem IsSetSmoothOn.pessimisticValue_combo_le
    {D : Set E₁} {L_Y M_g L_g : ℝ} {Y : E₁ → Set E₂} {g : E₁ × E₂ → ℝ}
    (hY : IsSetSmoothOn L_Y D Y) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hneθ : (Y (θ • x₁ + (1 - θ) • x₂)).Nonempty)
    (hlipY : ∀ z₁ ∈ convexHull ℝ (⋃ x ∈ D, Y x), ∀ z₂ ∈ convexHull ℝ (⋃ x ∈ D, Y x),
      |g (θ • x₁ + (1 - θ) • x₂, z₁) - g (θ • x₁ + (1 - θ) • x₂, z₂)| ≤ M_g * ‖z₁ - z₂‖)
    (hsec : ∀ y₁ ∈ Y x₁, ∀ y₂ ∈ Y x₂,
      |g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) -
          θ * g (x₁, y₁) - (1 - θ) * g (x₂, y₂)| ≤
        (L_g / 2) * θ * (1 - θ) * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd₁ : BddAbove ((fun y' ↦ g (x₁, y')) '' Y x₁))
    (hbdd₂ : BddAbove ((fun y' ↦ g (x₂, y')) '' Y x₂)) :
    pessimisticValue g Y (θ • x₁ + (1 - θ) • x₂) ≤
      θ * pessimisticValue g Y x₁ + (1 - θ) * pessimisticValue g Y x₂ +
        (hyperObjWeakModulus M_g L_g L_Y / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 := by
  refine csSup_le (hneθ.image _) fun _ ⟨y, hy, hr⟩ ↦ hr ▸ ?_
  rcases hY.2 hx₁ hx₂ hθ₀ hθ₁ hy with ⟨y₁, hy₁, y₂, hy₂, h3, h4⟩
  have hθ₁' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hxθ : θ • x₁ + (1 - θ) • x₂ ∈ D := hY.1 hx₁ hx₂ hθ₀ hθ₁' (add_sub_cancel θ 1)
  have hy_mem : y ∈ convexHull ℝ (⋃ x ∈ D, Y x) := subset_convexHull ℝ _ (mem_biUnion hxθ hy)
  have hycombo_mem : θ • y₁ + (1 - θ) • y₂ ∈ convexHull ℝ (⋃ x ∈ D, Y x) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_biUnion hx₁ hy₁))
      (subset_convexHull ℝ _ (mem_biUnion hx₂ hy₂)) hθ₀ hθ₁' (add_sub_cancel θ 1)
  have hcoef : 0 ≤ (L_g / 2) * θ * (1 - θ) :=
    mul_nonneg (mul_nonneg (div_nonneg hLg zero_le_two) hθ₀) hθ₁'
  have hA : g (θ • x₁ + (1 - θ) • x₂, y) - g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) ≤
      (M_g * L_Y / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 :=
    ((le_abs_self _).trans (hlipY _ hy_mem _ hycombo_mem)).trans <| by
      rw [norm_sub_rev]; exact (mul_le_mul_of_nonneg_left h3 hMg).trans_eq (by ring)
  have hB : g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) -
        θ * g (x₁, y₁) - (1 - θ) * g (x₂, y₂) ≤
      (L_g * (1 + L_Y) / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 :=
    ((le_abs_self _).trans (hsec y₁ hy₁ y₂ hy₂)).trans <|
      (mul_le_mul_of_nonneg_left (add_le_add_right h4 _) hcoef).trans_eq (by ring)
  have hm₁ := mul_le_mul_of_nonneg_left (le_pessimisticValue hy₁ hbdd₁) hθ₀
  have hm₂ := mul_le_mul_of_nonneg_left (le_pessimisticValue hy₂ hbdd₂) hθ₁'
  rw [hyperObjWeakModulus_def]; linarith

end NormedSecant

section InnerProductWeakConvexity

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {D : Set E₁} {L_Y M_g L_g : ℝ} {Y : E₁ → Set E₂} {g : E₁ × E₂ → ℝ}

private lemma norm_sq_combo_eq_inner (x₁ x₂ : E₁) (θ : ℝ) :
    ‖θ • x₁ + (1 - θ) • x₂‖ ^ 2 =
      θ * ‖x₁‖ ^ 2 + (1 - θ) * ‖x₂‖ ^ 2 - θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2 := by
  have h1 : ‖θ • x₁ + (1 - θ) • x₂‖ ^ 2 =
      θ ^ 2 * ‖x₁‖ ^ 2 + 2 * θ * (1 - θ) * ⟪x₁, x₂⟫ + (1 - θ) ^ 2 * ‖x₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]; ring
  rw [h1, norm_sub_sq_real]; ring

private lemma convexOn_add_half_mul_norm_sq_of_secant
    {φ : E₁ → ℝ} {ρ : ℝ} (hD : Convex ℝ D)
    (hsec : ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ θ ∈ Icc (0 : ℝ) 1,
      φ (θ • x₁ + (1 - θ) • x₂) ≤
        θ * φ x₁ + (1 - θ) * φ x₂ + (ρ / 2) * θ * (1 - θ) * ‖x₁ - x₂‖ ^ 2) :
    ConvexOn ℝ D (fun x ↦ φ x + (ρ / 2) * ‖x‖ ^ 2) :=
  ⟨hD, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    obtain rfl : b = 1 - a := by linarith
    have hs := hsec x₁ hx₁ x₂ hx₂ a ⟨ha, by linarith⟩
    simp only [smul_eq_mul]
    linarith [congr_arg (fun t ↦ (ρ / 2) * t) (norm_sq_combo_eq_inner x₁ x₂ a)]⟩

/-- Weak convexity of `pessimisticValue`: $x \mapsto \phi(x) + \frac{\rho}{2}\|x\|^2$ is convex on
$D$ with $\rho = M_g L_Y + L_g(1 + L_Y)$. -/
theorem IsSetSmoothOn.convexOn_pessimisticValue_add_half_mul_norm_sq
    (hY : IsSetSmoothOn L_Y D Y) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hne : ∀ x ∈ D, (Y x).Nonempty)
    (hlipY : ∀ x ∈ D, ∀ z₁ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'), ∀ z₂ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'),
      |g (x, z₁) - g (x, z₂)| ≤ M_g * ‖z₁ - z₂‖)
    (hsec : ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ y₁ ∈ Y x₁, ∀ y₂ ∈ Y x₂,
        |g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) -
            θ * g (x₁, y₁) - (1 - θ) * g (x₂, y₂)| ≤
          (L_g / 2) * θ * (1 - θ) * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x ∈ D, BddAbove ((fun y' ↦ g (x, y')) '' Y x)) :
    ConvexOn ℝ D
      (fun x ↦ pessimisticValue g Y x + (hyperObjWeakModulus M_g L_g L_Y / 2) * ‖x‖ ^ 2) :=
  convexOn_add_half_mul_norm_sq_of_secant hY.1 fun x₁ hx₁ x₂ hx₂ θ hθ ↦
    let hxθ := hY.1 hx₁ hx₂ hθ.1 (sub_nonneg.mpr hθ.2) (add_sub_cancel θ 1)
    hY.pessimisticValue_combo_le hMg hLg hx₁ hx₂ hθ.1 hθ.2 (hne _ hxθ)
      (hlipY _ hxθ) (hsec x₁ hx₁ x₂ hx₂ θ hθ) (hbdd x₁ hx₁) (hbdd x₂ hx₂)

/-- Weak concavity of `optimisticValue`: $x \mapsto -\psi(x) + \frac{\rho}{2}\|x\|^2$ is convex on
$D$ with $\rho = M_g L_Y + L_g(1 + L_Y)$. -/
theorem IsSetSmoothOn.convexOn_neg_optimisticValue_add_half_mul_norm_sq
    (hY : IsSetSmoothOn L_Y D Y) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hne : ∀ x ∈ D, (Y x).Nonempty)
    (hlipY : ∀ x ∈ D, ∀ z₁ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'), ∀ z₂ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'),
      |g (x, z₁) - g (x, z₂)| ≤ M_g * ‖z₁ - z₂‖)
    (hsec : ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ y₁ ∈ Y x₁, ∀ y₂ ∈ Y x₂,
        |g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) -
            θ * g (x₁, y₁) - (1 - θ) * g (x₂, y₂)| ≤
          (L_g / 2) * θ * (1 - θ) * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x ∈ D, BddBelow ((fun y' ↦ g (x, y')) '' Y x)) :
    ConvexOn ℝ D
      (fun x ↦ -optimisticValue g Y x + (hyperObjWeakModulus M_g L_g L_Y / 2) * ‖x‖ ^ 2) := by
  have hconv := hY.convexOn_pessimisticValue_add_half_mul_norm_sq hMg hLg hne
    (fun x hx z₁ hz₁ z₂ hz₂ ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, abs_neg_sub_neg]; exact hlipY x hx z₁ hz₁ z₂ hz₂)
    (fun x₁ hx₁ x₂ hx₂ θ hθ y₁ hy₁ y₂ hy₂ ↦ by
      have hEq : |-g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) -
            θ * -g (x₁, y₁) - (1 - θ) * -g (x₂, y₂)| =
          |g (θ • x₁ + (1 - θ) • x₂, θ • y₁ + (1 - θ) • y₂) -
            θ * g (x₁, y₁) - (1 - θ) * g (x₂, y₂)| := by rw [← abs_neg]; congr 1; ring
      simpa only [Pi.neg_apply, hEq] using hsec x₁ hx₁ x₂ hx₂ θ hθ y₁ hy₁ y₂ hy₂)
    (fun x hx ↦ bddAbove_neg_image_of_bddBelow (hbdd x hx))
  convert hconv using 1; ext x; rw [optimisticValue_eq_neg_pessimisticValue_neg, neg_neg]

/-- Weak convexity of `pessimisticValue` directly from $L_g$-Lipschitz Fréchet differentiability
and $M_g$-Lipschitzness in $y$ of $g$ on $D \times \mathrm{Conv}(\bigcup_{x \in D} Y(x))$. -/
theorem IsSetSmoothOn.convexOn_pessimisticValue_of_lipschitz_fderiv
    {g' : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) →L[ℝ] ℝ}
    (hY : IsSetSmoothOn L_Y D Y) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hne : ∀ x ∈ D, (Y x).Nonempty)
    (hlipY : ∀ x ∈ D, ∀ z₁ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'), ∀ z₂ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'),
      |g (x, z₁) - g (x, z₂)| ≤ M_g * ‖z₁ - z₂‖)
    (hderiv : ∀ z ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      HasFDerivWithinAt (fun w : WithLp 2 (E₁ × E₂) ↦ g (WithLp.ofLp w)) (g' z)
        (WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x))) z)
    (hlipG : ∀ z₁ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      ∀ z₂ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)), ‖g' z₁ - g' z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hbdd : ∀ x ∈ D, BddAbove ((fun y' ↦ g (x, y')) '' Y x)) :
    ConvexOn ℝ D
      (fun x ↦ pessimisticValue g Y x + (hyperObjWeakModulus M_g L_g L_Y / 2) * ‖x‖ ^ 2) :=
  hY.convexOn_pessimisticValue_add_half_mul_norm_sq hMg hLg hne hlipY
    (fun _ hx₁ _ hx₂ _ hθ _ hy₁ _ hy₂ ↦ abs_combo_sub_prod_le_half_mul_norm_sq_on hY.1
      (convex_convexHull ℝ _) hderiv hlipG hx₁ hx₂ (subset_convexHull ℝ _ (mem_biUnion hx₁ hy₁))
      (subset_convexHull ℝ _ (mem_biUnion hx₂ hy₂)) hθ.1 hθ.2) hbdd

/-- Weak concavity of `optimisticValue` directly from $L_g$-Lipschitz Fréchet differentiability
and $M_g$-Lipschitzness in $y$ of $g$ on $D \times \mathrm{Conv}(\bigcup_{x \in D} Y(x))$. -/
theorem IsSetSmoothOn.convexOn_neg_optimisticValue_of_lipschitz_fderiv
    {g' : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) →L[ℝ] ℝ}
    (hY : IsSetSmoothOn L_Y D Y) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hne : ∀ x ∈ D, (Y x).Nonempty)
    (hlipY : ∀ x ∈ D, ∀ z₁ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'), ∀ z₂ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'),
      |g (x, z₁) - g (x, z₂)| ≤ M_g * ‖z₁ - z₂‖)
    (hderiv : ∀ z ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      HasFDerivWithinAt (fun w : WithLp 2 (E₁ × E₂) ↦ g (WithLp.ofLp w)) (g' z)
        (WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x))) z)
    (hlipG : ∀ z₁ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      ∀ z₂ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)), ‖g' z₁ - g' z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hbdd : ∀ x ∈ D, BddBelow ((fun y' ↦ g (x, y')) '' Y x)) :
    ConvexOn ℝ D
      (fun x ↦ -optimisticValue g Y x + (hyperObjWeakModulus M_g L_g L_Y / 2) * ‖x‖ ^ 2) :=
  hY.convexOn_neg_optimisticValue_add_half_mul_norm_sq hMg hLg hne hlipY
    (fun _ hx₁ _ hx₂ _ hθ _ hy₁ _ hy₂ ↦ abs_combo_sub_prod_le_half_mul_norm_sq_on hY.1
      (convex_convexHull ℝ _) hderiv hlipG hx₁ hx₂ (subset_convexHull ℝ _ (mem_biUnion hx₁ hy₁))
      (subset_convexHull ℝ _ (mem_biUnion hx₂ hy₂)) hθ.1 hθ.2) hbdd

end InnerProductWeakConvexity

end WeakConvexityFromSetSmoothness

/-! ### Residual backfilling synchronization identities -/

section ResidualBackfilling

variable {E₂ : Type*}

/-- Residual-backfilled endpoint candidate $\hat{y}_i = \bar{y}_i + (y - \hat{y})$. -/
def residualBackfillPoint [Add E₂] [Sub E₂] (yBar y yHat : E₂) : E₂ := yBar + (y - yHat)

theorem residualBackfillPoint_def [Add E₂] [Sub E₂] (yBar y yHat : E₂) :
    residualBackfillPoint yBar y yHat = yBar + (y - yHat) := rfl

/-- Translating two endpoint candidates by the same residual preserves their difference. -/
theorem residualBackfillPoint_sub_eq [AddCommGroup E₂] (yBar₁ yBar₂ y yHat : E₂) :
    residualBackfillPoint yBar₁ y yHat - residualBackfillPoint yBar₂ y yHat = yBar₁ - yBar₂ := by
  simp only [residualBackfillPoint_def]; abel

/-- Residual-backfilling synchronization identity:
$\theta \hat{y}_1 + (1 - \theta)\hat{y}_2 - y = (\theta \bar{y}_1 + (1 - \theta)\bar{y}_2)
- \hat{y}$. -/
theorem combo_residualBackfillPoint_sub_eq [AddCommGroup E₂] [Module ℝ E₂]
    (yBar₁ yBar₂ y yHat : E₂) (θ : ℝ) :
    θ • residualBackfillPoint yBar₁ y yHat + (1 - θ) • residualBackfillPoint yBar₂ y yHat - y =
      (θ • yBar₁ + (1 - θ) • yBar₂) - yHat := by
  simp only [residualBackfillPoint_def]; module

/-- Exact decomposition of $\theta y_1 + (1 - \theta)y_2 - y$ into endpoint and midpoint errors. -/
theorem combo_sub_eq_combo_sub_residualBackfillPoint_add [AddCommGroup E₂] [Module ℝ E₂]
    (y₁ y₂ yBar₁ yBar₂ y yHat : E₂) (θ : ℝ) :
    θ • y₁ + (1 - θ) • y₂ - y =
      θ • (y₁ - residualBackfillPoint yBar₁ y yHat) +
        (1 - θ) • (y₂ - residualBackfillPoint yBar₂ y yHat) +
        ((θ • yBar₁ + (1 - θ) • yBar₂) - yHat) := by
  rw [← combo_residualBackfillPoint_sub_eq yBar₁ yBar₂ y yHat θ]; module

/-- Triangle-inequality bound on $\|\theta y_1 + (1 - \theta)y_2 - y\|$ via residual-backfilled
candidates for $\theta \in [0, 1]$. -/
theorem norm_combo_sub_le_of_residualBackfillPoint [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (y₁ y₂ yBar₁ yBar₂ y yHat : E₂) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖θ • y₁ + (1 - θ) • y₂ - y‖ ≤
      θ * ‖y₁ - residualBackfillPoint yBar₁ y yHat‖ +
        (1 - θ) * ‖y₂ - residualBackfillPoint yBar₂ y yHat‖ +
        ‖(θ • yBar₁ + (1 - θ) • yBar₂) - yHat‖ := by
  rw [combo_sub_eq_combo_sub_residualBackfillPoint_add y₁ y₂ yBar₁ yBar₂ y yHat θ]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) le_rfl)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₀, Real.norm_of_nonneg (sub_nonneg.mpr hθ₁)]

end ResidualBackfilling

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness for `IsHausdorffLipschitzOn` on `ℝ`: $x \mapsto \{x\}$ is $1$-Hausdorff
Lipschitz on `Set.univ`. -/
theorem exists_isHausdorffLipschitzOn_real :
    ∃ (L : ℝ) (Y : ℝ → Set ℝ), IsHausdorffLipschitzOn L Set.univ Y :=
  ⟨1, fun x ↦ {x}, isHausdorffLipschitzOn_singleton zero_le_one fun x _ x' _ ↦ by simp⟩

/-- Negative witness for `IsHausdorffLipschitzOn` on `ℝ`: the step singleton map fails
`IsHausdorffLipschitzOn L Set.univ` for every $L \in \mathbb{R}$. -/
theorem exists_not_isHausdorffLipschitzOn_real :
    ∃ Y : ℝ → Set ℝ, ∀ L : ℝ, ¬ IsHausdorffLipschitzOn L Set.univ Y := by
  refine ⟨fun x ↦ if x ≤ 0 then {0} else {1}, fun L hL ↦ ?_⟩
  have hpos : 0 < (1 : ℝ) / (L + 1) := div_pos zero_lt_one (by linarith [hL.1])
  have hle := hL.hausdorffDist_le (x := 0) (x' := 1 / (L + 1)) (mem_univ _) (mem_univ _)
  simp only [le_refl, ↓reduceIte, not_le.mpr hpos, Metric.hausdorffDist_singleton,
    Real.dist_eq, zero_sub, abs_neg, abs_one, abs_of_pos hpos] at hle
  have hmul : L * (1 / (L + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith [hL.1])]; linarith
  linarith

/-- Positive witness for `IsSetSmoothOn` on `ℝ`: $x \mapsto \{x\}$ is $1$-set-smooth on
`Set.univ`. -/
theorem exists_isSetSmoothOn_real :
    ∃ (L : ℝ) (Y : ℝ → Set ℝ), IsSetSmoothOn L Set.univ Y :=
  ⟨1, fun x ↦ {x}, by
    simpa only [show max (0 : ℝ) ((1 : ℝ) ^ 2) = 1 by norm_num] using
      isSetSmoothOn_singleton_of_hasFDerivWithinAt (h := fun x : ℝ ↦ x)
        (Dh := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (H := 0) (M := 1) convex_univ
        (fun _ _ ↦ (ContinuousLinearMap.id ℝ ℝ).hasFDerivWithinAt)
        (fun _ _ ↦ ContinuousLinearMap.norm_id_le) (fun _ _ _ _ ↦ by simp)⟩

/-- Negative witness for `IsSetSmoothOn` on `ℝ`: the kinked singleton map $x \mapsto \{|x|\}$
fails `IsSetSmoothOn L Set.univ` for every $L \in \mathbb{R}$. -/
theorem exists_not_isSetSmoothOn_real :
    ∃ Y : ℝ → Set ℝ, ∀ L : ℝ, ¬ IsSetSmoothOn L Set.univ Y := by
  refine ⟨fun x ↦ {|x|}, fun L hL ↦ ?_⟩
  let ε : ℝ := 1 / (max L 0 + 1)
  have hεpos : 0 < ε := div_pos zero_lt_one (by linarith [le_max_right L 0])
  have hy : (0 : ℝ) ∈ ({|((1 / 2 : ℝ) • ε + (1 - 1 / 2 : ℝ) • (-ε))|} : Set ℝ) := by
    rw [show (1 / 2 : ℝ) • ε + (1 - 1 / 2 : ℝ) • (-ε) = 0 by ring, abs_zero]; exact mem_singleton 0
  rcases hL.2 (mem_univ ε) (mem_univ (-ε)) (by norm_num) (by norm_num) hy with
    ⟨y₁, hy₁, y₂, hy₂, h3, _⟩
  rw [mem_singleton_iff] at hy₁ hy₂; subst hy₁; subst hy₂
  rw [abs_of_pos hεpos, abs_neg, abs_of_pos hεpos, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, show (1 / 2 : ℝ) * ε + (1 - 1 / 2) * ε - 0 = ε by ring,
    show ε - (-ε) = 2 * ε by ring, abs_of_pos hεpos, abs_of_pos (by linarith)] at h3
  have hdiv : 1 ≤ (L / 2) * ε := by nlinarith
  have hbound : (L / 2) * ε < 1 :=
    (mul_le_mul_of_nonneg_right
      (show L / 2 ≤ max L 0 by linarith [le_max_left L 0, le_max_right L 0])
      hεpos.le).trans_lt <| by
      rw [show max L 0 * ε = max L 0 / (max L 0 + 1) by simp only [ε]; ring]
      exact (div_lt_one (by linarith [le_max_right L 0])).mpr (by linarith)
  linarith

end Witnesses

end NonsmoothOptimization
