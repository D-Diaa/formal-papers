module

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonsmooth Bundle Trust-Region Models, Aggregation, and Kolmogorov Descent

First-order and strict first-order models, composite Hermitian maximum-eigenvalue linearizations,
cutting planes, working models, quadratic regularization, Kiwiel 3-plane aggregation, Hilbert-space
ball normal-cone characterizations, PSD operator Cauchy–Schwarz, and Kolmogorov descent estimates
for nonsmooth bundle trust-region optimization on real inner-product spaces.

## Main definitions

- `PaperLib.BundleTrustRegion.firstVarSubdiff`: first-variable convex subdifferential
  $\partial_1 \phi(y, x)$.
- `PaperLib.BundleTrustRegion.IsFirstOrderModelM1`,
  `PaperLib.BundleTrustRegion.IsFirstOrderModelM2`,
  `PaperLib.BundleTrustRegion.IsStrictFirstOrderModelM2`,
  `PaperLib.BundleTrustRegion.IsFirstOrderModelM3`,
  `PaperLib.BundleTrustRegion.IsFirstOrderModel`,
  `PaperLib.BundleTrustRegion.IsStrictFirstOrderModel`: first-order and strict first-order model
  axioms.
- `PaperLib.BundleTrustRegion.affinePlane`, `PaperLib.BundleTrustRegion.linearModel`,
  `PaperLib.BundleTrustRegion.maxEigObj`, `PaperLib.BundleTrustRegion.maxEigLinearModel`: affine,
  linear Taylor, and composite Hermitian maximum-eigenvalue models.
- `PaperLib.BundleTrustRegion.cuttingPlane`, `PaperLib.BundleTrustRegion.exactnessPlane`,
  `PaperLib.BundleTrustRegion.IsWorkingModelAt`, `PaperLib.BundleTrustRegion.secondOrderModel`,
  `PaperLib.BundleTrustRegion.aggregatePlane`,
  `PaperLib.BundleTrustRegion.quadraticAggregateModel`,
  `PaperLib.BundleTrustRegion.kiwielThreePlaneModel`,
  `PaperLib.BundleTrustRegion.IsKiwielAggregatedWorkingModel`: working models, quadratic
  regularization, and Kiwiel three-plane aggregation.

## Main results

- **First-order & spectral models**:
  `PaperLib.BundleTrustRegion.firstVarSubdiff_eq_tauCeti_subdifferential`,
  `PaperLib.BundleTrustRegion.firstVarSubdiff_eq_clarkeGradSubdiff_of_convexOn`,
  `PaperLib.BundleTrustRegion.isStrictFirstOrderModel_linearModel`,
  `PaperLib.BundleTrustRegion.convexOn_maxEigLinearModel`,
  `PaperLib.BundleTrustRegion.abs_maxEigObj_sub_maxEigLinearModel_le`,
  `PaperLib.BundleTrustRegion.continuous_maxEigLinearModel`,
  `PaperLib.BundleTrustRegion.firstVarSubdiff_maxEigLinearModel_subset_clarkeGradSubdiff`,
  `PaperLib.BundleTrustRegion.isStrictFirstOrderModel_maxEigLinearModel`.
- **Working models & Kiwiel aggregation**:
  `PaperLib.BundleTrustRegion.convexOn_secondOrderModel`,
  `PaperLib.BundleTrustRegion.firstVarSubdiff_secondOrderModel`,
  `PaperLib.BundleTrustRegion.isKiwielAggregatedWorkingModel_kiwielThreePlaneModel`.
- **Ball normal cones, PSD Cauchy–Schwarz & Kolmogorov descent**:
  `PaperLib.BundleTrustRegion.convexNormalCone_closedBall_of_lt`,
  `PaperLib.BundleTrustRegion.mem_convexNormalCone_closedBall_iff_of_eq`,
  `PaperLib.BundleTrustRegion.inner_eq_norm_mul_norm_of_mem_convexNormalCone_closedBall`,
  `PaperLib.BundleTrustRegion.inner_eq_radius_mul_norm_of_mem_convexNormalCone_closedBall`,
  `PaperLib.BundleTrustRegion.norm_apply_sq_le_opNorm_mul_inner`,
  `PaperLib.BundleTrustRegion.kolmogorov_estimate_secondOrderModel`,
  `PaperLib.BundleTrustRegion.kolmogorov_estimate_workingModel`,
  `PaperLib.BundleTrustRegion.kolmogorov_estimate_equivNorm`.

## References

- K. C. Kiwiel, *Proximity control in bundle methods for convex nondifferentiable minimization*,
  Mathematical Programming 46 (1990), DOI: 10.1007/bf01585731.
- C. Helmberg and F. Rendl, *A Spectral Bundle Method for Semidefinite Programming*,
  SIAM Journal on Optimization 10 (2000), DOI: 10.1137/s1052623497328987.
- P. Apkarian, D. Noll, and O. Prot, *A Trust Region Spectral Bundle Method for Nonconvex
  Eigenvalue Optimization*, SIAM Journal on Optimization 19 (2008), DOI: 10.1137/060665191.
- F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM (1990),
  DOI: 10.1137/1.9781611971309.
- K. C. Kiwiel, *Methods of Descent for Nondifferentiable Optimization*, Springer (1985),
  DOI: 10.1007/bfb0074500.
- A. Bagirov, N. Karmitsa, and M. M. Mäkelä, *Introduction to Nonsmooth Optimization*,
  Springer (2014), DOI: 10.1007/978-3-319-08114-4.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace PaperLib.BundleTrustRegion

private lemma convexCombo_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (hab : a + b = 1) (u v x : E) :
    a • u + b • v - x = a • (u - x) + b • (v - x) := by
  have hx : x = (a + b) • x := by rw [hab, one_smul]
  conv_lhs => rw [hx]
  rw [add_smul, smul_sub, smul_sub]; abel

private lemma eventually_c1_taylor_remainder_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {G' : E → E →L[ℝ] F}
    (hG : ∀ x : E, HasFDerivAt G (G' x) x) (hG' : Continuous G') (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : E × E in 𝓝 (x, x), ‖G p.1 - (G p.2 + G' p.2 (p.1 - p.2))‖ ≤ ε * ‖p.1 - p.2‖ := by
  have hstrict : HasStrictFDerivAt G (G' x) x :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hG) hG'.continuousAt
  have hG'_nhds : ∀ᶠ p : E × E in 𝓝 (x, x), ‖G' x - G' p.2‖ ≤ ε / 2 :=
    ((continuous_const.sub (hG'.comp continuous_snd)).norm.continuousAt.tendsto.eventually
      (Iio_mem_nhds (by simpa using half_pos hε))).mono fun _ h ↦ h.le
  filter_upwards [hstrict.isLittleO.bound (half_pos hε), hG'_nhds] with p hrem hG'd
  rw [show G p.1 - (G p.2 + G' p.2 (p.1 - p.2)) =
      (G p.1 - G p.2 - G' x (p.1 - p.2)) + (G' x - G' p.2) (p.1 - p.2) by
    simp only [sub_apply]; abel]
  calc ‖(G p.1 - G p.2 - G' x (p.1 - p.2)) + (G' x - G' p.2) (p.1 - p.2)‖
      ≤ ‖G p.1 - G p.2 - G' x (p.1 - p.2)‖ + ‖(G' x - G' p.2) (p.1 - p.2)‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖p.1 - p.2‖ + ‖G' x - G' p.2‖ * ‖p.1 - p.2‖ :=
        add_le_add hrem ((G' x - G' p.2).le_opNorm _)
    _ ≤ (ε / 2) * ‖p.1 - p.2‖ + (ε / 2) * ‖p.1 - p.2‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hG'd (norm_nonneg _))
    _ = ε * ‖p.1 - p.2‖ := by ring

/-! ### First-Order and Strict First-Order Models -/

section FirstOrderModels

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Axiom $(M_2)$: for every $x \in E$, $f(y) \le \phi(y, x) + o(\|y - x\|)$ as $y \to x$. -/
@[expose] def IsFirstOrderModelM2 (f : E → ℝ) (φ : E → E → ℝ) : Prop :=
  ∀ x : E, ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, f y ≤ φ y x + ε * ‖y - x‖

@[grind =] theorem isFirstOrderModelM2_iff {f : E → ℝ} {φ : E → E → ℝ} :
    IsFirstOrderModelM2 f φ ↔
      ∀ x : E, ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, f y ≤ φ y x + ε * ‖y - x‖ := Iff.rfl

/-- Strict axiom $(\widehat{M}_2)$: uniformly as $(y, x') \to (x, x)$,
$f(y) \le \phi(y, x') + o(\|y - x'\|)$. -/
@[expose] def IsStrictFirstOrderModelM2 (f : E → ℝ) (φ : E → E → ℝ) : Prop :=
  ∀ x : E, ∀ ε > (0 : ℝ), ∀ᶠ p : E × E in 𝓝 (x, x), f p.1 ≤ φ p.1 p.2 + ε * ‖p.1 - p.2‖

@[grind =] theorem isStrictFirstOrderModelM2_iff {f : E → ℝ} {φ : E → E → ℝ} :
    IsStrictFirstOrderModelM2 f φ ↔
      ∀ x : E, ∀ ε > (0 : ℝ), ∀ᶠ p : E × E in 𝓝 (x, x), f p.1 ≤ φ p.1 p.2 + ε * ‖p.1 - p.2‖ :=
  Iff.rfl

/-- Strict axiom $(\widehat{M}_2)$ implies axiom $(M_2)$. -/
theorem IsStrictFirstOrderModelM2.toIsFirstOrderModelM2 {f : E → ℝ} {φ : E → E → ℝ}
    (h : IsStrictFirstOrderModelM2 f φ) : IsFirstOrderModelM2 f φ := fun x ε hε ↦
  (show Tendsto (fun y : E ↦ (y, x)) (𝓝 x) (𝓝 (x, x)) by
    rw [nhds_prod_eq]; exact tendsto_id.prodMk tendsto_const_nhds).eventually (h x ε hε)

/-- Axiom $(M_3)$: joint upper semicontinuity of $(y, x) \mapsto \phi(y, x)$ on $E \times E$. -/
@[expose] def IsFirstOrderModelM3 (φ : E → E → ℝ) : Prop :=
  UpperSemicontinuous (fun p : E × E ↦ φ p.1 p.2)

@[simp, grind =] theorem isFirstOrderModelM3_iff {φ : E → E → ℝ} :
    IsFirstOrderModelM3 φ ↔ UpperSemicontinuous (fun p : E × E ↦ φ p.1 p.2) := Iff.rfl

/-- Joint upper semicontinuity yields the sequential `limsup` upper bound of $(M_3)$. -/
theorem IsFirstOrderModelM3.limsup_le {ι : Type*} {l : Filter ι} {φ : E → E → ℝ}
    (hM3 : IsFirstOrderModelM3 φ) {ySeq xSeq : ι → E} {y x : E}
    (hy : Tendsto ySeq l (𝓝 y)) (hx : Tendsto xSeq l (𝓝 x)) :
    Filter.limsup (fun k ↦ (φ (ySeq k) (xSeq k) : EReal)) l ≤ (φ y x : EReal) := by
  have hprod : Tendsto (fun k ↦ (ySeq k, xSeq k)) l (𝓝 (y, x)) := by
    rw [nhds_prod_eq]; exact hy.prodMk hx
  have hle : ∀ r : ℝ, φ y x < r →
      Filter.limsup (fun k ↦ (φ (ySeq k) (xSeq k) : EReal)) l ≤ (r : EReal) := fun r hr ↦ by
    rw [Filter.limsup_eq]
    exact sInf_le ((hprod.eventually (hM3 (y, x) r hr)).mono fun _ hk ↦
      EReal.coe_le_coe_iff.2 hk.le)
  generalize Filter.limsup (fun k ↦ (φ (ySeq k) (xSeq k) : EReal)) l = z at hle ⊢
  induction z with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 (hle (φ y x + 1) (by linarith))))
  | coe a =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (hle (φ y x + ε) (by linarith))

end FirstOrderModels

section FirstOrderModelsNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Sequential remainder extraction from $(\widehat{M}_2)$: if $x_k, y_k \to x$ and
$f(z) \le \phi(z, z)$, there exist $\varepsilon_k \ge 0$ with $\varepsilon_k \to 0$ and
$f(y_k) \le \phi(y_k, x_k) + \varepsilon_k \|y_k - x_k\|$ for all $k$. -/
theorem IsStrictFirstOrderModelM2.exists_tendsto_zero_bound {f : E → ℝ} {φ : E → E → ℝ}
    (hM2 : IsStrictFirstOrderModelM2 f φ) (hdiag : ∀ z : E, f z ≤ φ z z) {x : E}
    {xSeq ySeq : ℕ → E} (hx : Tendsto xSeq atTop (𝓝 x)) (hy : Tendsto ySeq atTop (𝓝 x)) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ k, f (ySeq k) ≤ φ (ySeq k) (xSeq k) + ε k * ‖ySeq k - xSeq k‖ := by
  classical
  let ε : ℕ → ℝ := fun k ↦
    if ySeq k = xSeq k then 0 else max 0 ((f (ySeq k) - φ (ySeq k) (xSeq k)) / ‖ySeq k - xSeq k‖)
  have hε_nn : ∀ k, 0 ≤ ε k := fun k ↦ by
    dsimp [ε]; split_ifs; exacts [le_rfl, le_max_left 0 _]
  refine ⟨ε, hε_nn, Metric.tendsto_nhds.2 fun δ hδ ↦ ?_, fun k ↦ ?_⟩
  · have hprod : Tendsto (fun k ↦ (ySeq k, xSeq k)) atTop (𝓝 (x, x)) := by
      rw [nhds_prod_eq]; exact hy.prodMk hx
    filter_upwards [hprod.eventually (hM2 x (δ / 2) (half_pos hδ))] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn k)]; dsimp [ε]; split_ifs with hEq
    · exact hδ
    · exact (max_le (half_pos hδ).le ((div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hEq))).2
        (by linarith))).trans_lt (half_lt_self hδ)
  · dsimp [ε]; split_ifs with hEq
    · rw [hEq, sub_self, norm_zero, mul_zero, add_zero]; exact hdiag (xSeq k)
    · have hpos : 0 < ‖ySeq k - xSeq k‖ := norm_pos_iff.2 (sub_ne_zero.2 hEq)
      have hle := mul_le_mul_of_nonneg_right
        (le_max_right (0 : ℝ) ((f (ySeq k) - φ (ySeq k) (xSeq k)) / ‖ySeq k - xSeq k‖)) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hle; linarith

end FirstOrderModelsNormed

section FirstOrderModelsInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-variable convex subdifferential $\partial_1 \phi(y, x)$ of $\phi$ at $(y, x)$. -/
@[expose] def firstVarSubdiff (φ : E → E → ℝ) (y x : E) : Set E :=
  {g : E | ∀ z : E, φ y x + ⟪g, z - y⟫_ℝ ≤ φ z x}

/-- Definitional unfolding of `PaperLib.BundleTrustRegion.firstVarSubdiff`. -/
theorem firstVarSubdiff_def (φ : E → E → ℝ) (y x : E) :
    firstVarSubdiff φ y x = {g : E | ∀ z : E, φ y x + ⟪g, z - y⟫_ℝ ≤ φ z x} := rfl

@[grind =] theorem mem_firstVarSubdiff_iff {φ : E → E → ℝ} {y x g : E} :
    g ∈ firstVarSubdiff φ y x ↔ ∀ z : E, φ y x + ⟪g, z - y⟫_ℝ ≤ φ z x := Iff.rfl

theorem zero_mem_firstVarSubdiff_iff {φ : E → E → ℝ} {y x : E} :
    (0 : E) ∈ firstVarSubdiff φ y x ↔ ∀ z : E, φ y x ≤ φ z x := by simp [mem_firstVarSubdiff_iff]

/-- Bridge to `TauCeti.subdifferential` under the inner-product pairing `innerₗ E`. -/
theorem firstVarSubdiff_eq_tauCeti_subdifferential (φ : E → E → ℝ) (y x : E) :
    firstVarSubdiff φ y x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z x : EReal)) y := by
  ext g; rw [mem_firstVarSubdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun z ↦ ?_; change _ ↔ φ y x + ⟪z - y, g⟫_ℝ ≤ φ z x; rw [real_inner_comm]

/-- Bridge to `VariationalAnalysis.clarkeGradSubdiff` for convex `z ↦ φ z x` continuous at `y`. -/
theorem firstVarSubdiff_eq_clarkeGradSubdiff_of_convexOn {φ : E → E → ℝ} {y x : E}
    (hconv : ConvexOn ℝ Set.univ (fun z ↦ φ z x)) (hcont : ContinuousAt (fun z ↦ φ z x) y) :
    firstVarSubdiff φ y x = VariationalAnalysis.clarkeGradSubdiff (fun z ↦ φ z x) y :=
  (VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv hcont).symm

/-- Axiom $(M_1)$: $\phi(\cdot, x)$ is convex, $\phi(x, x) = f(x)$, and
$\partial_1 \phi(x, x) \subseteq \partial_C^H f(x)$ for every $x \in E$. -/
@[expose] def IsFirstOrderModelM1 (f : E → ℝ) (φ : E → E → ℝ) : Prop :=
  (∀ x : E, ConvexOn ℝ Set.univ (fun y ↦ φ y x)) ∧ (∀ x : E, φ x x = f x) ∧
  (∀ x : E, firstVarSubdiff φ x x ⊆ VariationalAnalysis.clarkeGradSubdiff f x)

@[grind =] theorem isFirstOrderModelM1_iff {f : E → ℝ} {φ : E → E → ℝ} :
    IsFirstOrderModelM1 f φ ↔
      (∀ x : E, ConvexOn ℝ Set.univ (fun y ↦ φ y x)) ∧ (∀ x : E, φ x x = f x) ∧
      (∀ x : E, firstVarSubdiff φ x x ⊆ VariationalAnalysis.clarkeGradSubdiff f x) := Iff.rfl

/-- A *first-order model* $\phi$ of $f$ satisfies axioms $(M_1)$, $(M_2)$, and $(M_3)$. -/
@[expose] def IsFirstOrderModel (f : E → ℝ) (φ : E → E → ℝ) : Prop :=
  IsFirstOrderModelM1 f φ ∧ IsFirstOrderModelM2 f φ ∧ IsFirstOrderModelM3 φ

@[grind =] theorem isFirstOrderModel_iff {f : E → ℝ} {φ : E → E → ℝ} :
    IsFirstOrderModel f φ ↔
      IsFirstOrderModelM1 f φ ∧ IsFirstOrderModelM2 f φ ∧ IsFirstOrderModelM3 φ := Iff.rfl

/-- A *strict first-order model* $\phi$ of $f$ satisfies $(M_1)$, $(\widehat{M}_2)$, and $(M_3)$. -/
@[expose] def IsStrictFirstOrderModel (f : E → ℝ) (φ : E → E → ℝ) : Prop :=
  IsFirstOrderModelM1 f φ ∧ IsStrictFirstOrderModelM2 f φ ∧ IsFirstOrderModelM3 φ

@[grind =] theorem isStrictFirstOrderModel_iff {f : E → ℝ} {φ : E → E → ℝ} :
    IsStrictFirstOrderModel f φ ↔
      IsFirstOrderModelM1 f φ ∧ IsStrictFirstOrderModelM2 f φ ∧ IsFirstOrderModelM3 φ := Iff.rfl

/-- Every strict first-order model is a first-order model. -/
theorem IsStrictFirstOrderModel.toIsFirstOrderModel {f : E → ℝ} {φ : E → E → ℝ}
    (h : IsStrictFirstOrderModel f φ) : IsFirstOrderModel f φ :=
  ⟨h.1, h.2.1.toIsFirstOrderModelM2, h.2.2⟩

/-- Any exact subgradient $g \in \partial_1 \phi(x, x)$ of a first-order model belongs to
$\partial_C^H f(x)$. -/
theorem IsFirstOrderModel.exact_subdiff_mem_clarkeGradSubdiff {f : E → ℝ} {φ : E → E → ℝ}
    (h : IsFirstOrderModel f φ) {x g : E} (hg : g ∈ firstVarSubdiff φ x x) :
    g ∈ VariationalAnalysis.clarkeGradSubdiff f x := h.1.2.2 x hg

/-- Affine plane $y \mapsto a + \langle g, y - y_0 \rangle$ through $(y_0, a)$ with slope $g$. -/
def affinePlane (a : ℝ) (g y₀ y : E) : ℝ := a + ⟪g, y - y₀⟫_ℝ

@[grind =] theorem affinePlane_def (a : ℝ) (g y₀ y : E) :
    affinePlane a g y₀ y = a + ⟪g, y - y₀⟫_ℝ := by rfl

@[simp] theorem affinePlane_self (a : ℝ) (g y₀ : E) : affinePlane a g y₀ y₀ = a := by
  simp [affinePlane_def]

/-- Every affine plane is convex on `Set.univ`. -/
theorem convexOn_affinePlane (a : ℝ) (g y₀ : E) : ConvexOn ℝ Set.univ (affinePlane a g y₀) := by
  refine ⟨convex_univ, fun u _ v _ c d _ _ hcd ↦ ?_⟩
  simp only [affinePlane_def, smul_eq_mul]
  rw [convexCombo_sub hcd, inner_add_right, inner_smul_right, inner_smul_right]
  have ha : a = c * a + d * a := by rw [← add_mul, hcd, one_mul]
  linarith

/-- First-order linear Taylor model $\phi(y, x) = f(x) + \langle \nabla f(x), y - x \rangle$. -/
def linearModel (f : E → ℝ) (grad : E → E) (y x : E) : ℝ := affinePlane (f x) (grad x) x y

@[grind =] theorem linearModel_def (f : E → ℝ) (grad : E → E) (y x : E) :
    linearModel f grad y x = f x + ⟪grad x, y - x⟫_ℝ := by rfl

@[simp] theorem linearModel_self (f : E → ℝ) (grad : E → E) (x : E) :
    linearModel f grad x x = f x := by simp [linearModel_def]

/-- The first-order linear Taylor model of any $C^1$ function is a strict first-order model. -/
theorem isStrictFirstOrderModel_linearModel {f : E → ℝ} {grad : E → E}
    (hf : ∀ x : E, HasFDerivAt f (innerSL ℝ (grad x)) x) (hgrad : Continuous grad) :
    IsStrictFirstOrderModel f (linearModel f grad) := by
  refine ⟨⟨fun x ↦ convexOn_affinePlane (f x) (grad x) x, fun x ↦ linearModel_self f grad x,
    fun x g hg ↦ ?_⟩, fun x ε hε ↦ ?_, ?_⟩
  · have hge : g = grad x := by
      have h0 : ∀ v : E, ⟪g - grad x, v⟫_ℝ ≤ 0 := fun v ↦ by
        have hv := hg (x + v); simp only [linearModel_def, sub_self, inner_zero_right, add_zero,
          add_sub_cancel_left] at hv; rw [inner_sub_left]; linarith
      exact sub_eq_zero.1 (real_inner_self_nonpos.1 (h0 (g - grad x)))
    rw [hge, HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
      (Eventually.of_forall hf) hgrad.continuousAt]; rfl
  · filter_upwards [eventually_c1_taylor_remainder_le hf ((innerSL ℝ).continuous.comp hgrad) x hε]
      with p hp
    simp only [linearModel_def]
    linarith [(le_abs_self _).trans (by simpa [Real.norm_eq_abs, innerSL_apply_apply] using hp)]
  · have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
    exact ((hf_cont.comp continuous_snd).add
      ((hgrad.comp continuous_snd).inner (continuous_fst.sub continuous_snd))).upperSemicontinuous

end FirstOrderModelsInner

/-! ### Composite Hermitian Maximum-Eigenvalue Strict First-Order Model -/

section MaxEigObj

variable {E 𝕜 : Type*} [RCLike 𝕜] {m : ℕ} [NeZero m]

/-- Composite maximum-eigenvalue objective $f(x) = \lambda_{\max}(F(x))$ for $m > 0$. -/
noncomputable def maxEigObj (F : E → Matrix (Fin m) (Fin m) 𝕜)
    (hF : ∀ x : E, (F x).IsHermitian) (x : E) : ℝ :=
  (hF x).eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩

@[grind =] theorem maxEigObj_def (F : E → Matrix (Fin m) (Fin m) 𝕜)
    (hF : ∀ x : E, (F x).IsHermitian) (x : E) :
    maxEigObj F hF x = (hF x).eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩ := by rfl

end MaxEigObj

section MaxEigModel

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [RCLike 𝕜] {m : ℕ}

private lemma isHermitian_real_smul {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (a : ℝ) :
    (a • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma eigenvalues₀_eq_of_eq {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A = B) (i : Fin (Fintype.card (Fin m))) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
  have h := hA.abs_eigenvalues₀_sub_le_norm hB i
  have h0 : ‖A - B‖ = 0 := by rw [hAB, sub_self, norm_zero]
  rw [h0] at h; exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

variable [NeZero m]

private lemma re_inner_toEuclideanLin_le_maxEig {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 (Fin m)} (hv : ‖v‖ = 1) :
    RCLike.re ⟪Matrix.toEuclideanLin A v, v⟫_𝕜 ≤
      hA.eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsum : ∑ i : Fin (Fintype.card (Fin m)),
      ‖(hT.eigenvectorBasis finrank_euclideanSpace).repr v i‖ ^ 2 = 1 := by
    have hnorm := (hT.eigenvectorBasis finrank_euclideanSpace).sum_sq_norm_inner_right v
    simp_rw [← (hT.eigenvectorBasis finrank_euclideanSpace).repr_apply_apply] at hnorm
    rw [hnorm, hv, one_pow]
  rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v]
  calc ∑ i : Fin (Fintype.card (Fin m)), hT.eigenvalues finrank_euclideanSpace i *
          ‖(hT.eigenvectorBasis finrank_euclideanSpace).repr v i‖ ^ 2
      ≤ ∑ i : Fin (Fintype.card (Fin m)),
          hT.eigenvalues finrank_euclideanSpace ⟨0, by simpa using NeZero.pos m⟩ *
            ‖(hT.eigenvectorBasis finrank_euclideanSpace).repr v i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hT.eigenvalues_antitone finrank_euclideanSpace (Fin.le_def.2 (Nat.zero_le _)))
          (sq_nonneg _)
    _ = hA.eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩ := by
        rw [← Finset.mul_sum, hsum, mul_one]; rfl

private lemma maxEig_smul_add_smul_le {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((isHermitian_real_smul hA a).add (isHermitian_real_smul hB b)).eigenvalues₀
        ⟨0, by simpa using NeZero.pos m⟩ ≤
      a * hA.eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩ +
        b * hB.eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩ := by
  have hC := (isHermitian_real_smul hA a).add (isHermitian_real_smul hB b)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
  let i0 : Fin (Fintype.card (Fin m)) := ⟨0, by simpa using NeZero.pos m⟩
  let v := hT.eigenvectorBasis finrank_euclideanSpace i0
  have hv1 : ‖v‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 i0
  have hveq : RCLike.re ⟪Matrix.toEuclideanLin (a • A + b • B) v, v⟫_𝕜 = hC.eigenvalues₀ i0 := by
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace i0, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, hv1, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]; rfl
  have hlin : Matrix.toEuclideanLin (a • A + b • B) v =
      (a : 𝕜) • Matrix.toEuclideanLin A v + (b : 𝕜) • Matrix.toEuclideanLin B v := by
    rw [map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜) a A,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) b B, map_smul, map_smul]; rfl
  rw [← hveq, hlin, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
    RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (re_inner_toEuclideanLin_le_maxEig hA hv1) ha)
    (mul_le_mul_of_nonneg_left (re_inner_toEuclideanLin_le_maxEig hB hv1) hb)

section MaxEigExplicit

variable (F : E → Matrix (Fin m) (Fin m) 𝕜) (F' : E → E →L[ℝ] Matrix (Fin m) (Fin m) 𝕜)
  (hF : ∀ x : E, (F x).IsHermitian) (hF' : ∀ x v : E, (F' x v).IsHermitian)

/-- Linearized composite maximum-eigenvalue model
$\phi(y, x) = \lambda_{\max}(F(x) + F'(x)(y - x))$. -/
noncomputable def maxEigLinearModel (y x : E) : ℝ :=
  ((hF x).add (hF' x (y - x))).eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩

@[grind =] theorem maxEigLinearModel_def (y x : E) : maxEigLinearModel F F' hF hF' y x =
    ((hF x).add (hF' x (y - x))).eigenvalues₀ ⟨0, by simpa using NeZero.pos m⟩ := by rfl

theorem maxEigLinearModel_self (x : E) :
    maxEigLinearModel F F' hF hF' x x = maxEigObj F hF x :=
  eigenvalues₀_eq_of_eq _ (hF x) (by simp) _

/-- Convexity of `maxEigLinearModel F F' hF hF' · x` on `Set.univ`. -/
theorem convexOn_maxEigLinearModel (x : E) :
    ConvexOn ℝ Set.univ (fun y ↦ maxEigLinearModel F F' hF hF' y x) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [maxEigLinearModel_def, smul_eq_mul]
  have hmat : F x + F' x (a • y₁ + b • y₂ - x) =
      a • (F x + F' x (y₁ - x)) + b • (F x + F' x (y₂ - x)) := by
    have hFx : F x = (a + b) • F x := by rw [hab, one_smul]
    rw [convexCombo_sub hab, map_add, map_smul, map_smul, smul_add, smul_add]
    conv_lhs => rw [hFx, add_smul]
    abel
  rw [eigenvalues₀_eq_of_eq _ ((isHermitian_real_smul ((hF x).add (hF' x (y₁ - x))) a).add
    (isHermitian_real_smul ((hF x).add (hF' x (y₂ - x))) b)) hmat]
  exact maxEig_smul_add_smul_le ((hF x).add (hF' x (y₁ - x))) ((hF x).add (hF' x (y₂ - x))) ha hb

/-- Weyl's perturbation bound between `maxEigObj` and `maxEigLinearModel`. -/
theorem abs_maxEigObj_sub_maxEigLinearModel_le (y x : E) :
    |maxEigObj F hF y - maxEigLinearModel F F' hF hF' y x| ≤ ‖F y - (F x + F' x (y - x))‖ :=
  (hF y).abs_eigenvalues₀_sub_le_norm ((hF x).add (hF' x (y - x))) ⟨0, by simpa using NeZero.pos m⟩

end MaxEigExplicit

section MaxEigRegularity

variable {F : E → Matrix (Fin m) (Fin m) 𝕜} {F' : E → E →L[ℝ] Matrix (Fin m) (Fin m) 𝕜}
  (hF : ∀ x : E, (F x).IsHermitian) (hF' : ∀ x v : E, (F' x v).IsHermitian)

/-- Joint continuity of `maxEigLinearModel` when `F` and `F'` are continuous. -/
theorem continuous_maxEigLinearModel (hF_cont : Continuous F) (hF'_cont : Continuous F') :
    Continuous (fun p : E × E ↦ maxEigLinearModel F F' hF hF' p.1 p.2) := by
  have hA : Continuous (fun p : E × E ↦ F p.2 + F' p.2 (p.1 - p.2)) :=
    (hF_cont.comp continuous_snd).add
      ((hF'_cont.comp continuous_snd).clm_apply (continuous_fst.sub continuous_snd))
  rw [Metric.continuous_iff]; intro p ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hA p ε hε
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hweyl := ((hF q.2).add (hF' q.2 (q.1 - q.2))).abs_eigenvalues₀_sub_le_norm
    ((hF p.2).add (hF' p.2 (p.1 - p.2))) ⟨0, by simpa using NeZero.pos m⟩
  rw [Real.dist_eq]; exact hweyl.trans_lt (by simpa [dist_eq_norm] using hball q hq)

/-- Subgradient inclusion $\partial_1 \phi(x, x) \subseteq \partial_C^H f(x)$ at any
Fréchet-differentiable point of $F$. -/
theorem firstVarSubdiff_maxEigLinearModel_subset_clarkeGradSubdiff {x : E}
    (hderiv : HasFDerivAt F (F' x) x) :
    firstVarSubdiff (maxEigLinearModel F F' hF hF') x x ⊆
      VariationalAnalysis.clarkeGradSubdiff (maxEigObj F hF) x := by
  intro g hg; rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
  refine VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff (maxEigObj F hF) x ?_
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]; intro ε hε
  filter_upwards [hderiv.isLittleO.bound hε] with y hy
  have hsub : maxEigObj F hF x + ⟪g, y - x⟫_ℝ ≤ maxEigLinearModel F F' hF hF' y x := by
    simpa [maxEigLinearModel_self] using hg y
  have hdiff := (abs_le.1 ((abs_maxEigObj_sub_maxEigLinearModel_le F F' hF hF' y x).trans
    (by simpa [sub_sub] using hy))).1
  simp only [innerSL_apply_apply]; linarith

/-- **Composite maximum-eigenvalue strict first-order model**: for any $C^1$ Hermitian-valued map
$F : E \to \mathrm{Mat}_{m \times m}(\mathbb{K})$ ($m > 0$), `maxEigLinearModel` is a strict
first-order model of `maxEigObj`. -/
theorem isStrictFirstOrderModel_maxEigLinearModel
    (hderiv : ∀ x : E, HasFDerivAt F (F' x) x) (hF'_cont : Continuous F') :
    IsStrictFirstOrderModel (maxEigObj F hF) (maxEigLinearModel F F' hF hF') := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  refine ⟨⟨fun x ↦ convexOn_maxEigLinearModel F F' hF hF' x,
    fun x ↦ maxEigLinearModel_self F F' hF hF' x,
    fun x ↦ firstVarSubdiff_maxEigLinearModel_subset_clarkeGradSubdiff hF hF' (hderiv x)⟩,
    fun x ε hε ↦ ?_, (continuous_maxEigLinearModel hF hF' hF_cont hF'_cont).upperSemicontinuous⟩
  filter_upwards [eventually_c1_taylor_remainder_le hderiv hF'_cont x hε] with p hp
  have hweyl := abs_maxEigObj_sub_maxEigLinearModel_le F F' hF hF' p.1 p.2
  linarith [(le_abs_self _).trans (hweyl.trans hp)]

end MaxEigRegularity

end MaxEigModel

/-! ### Cutting Planes, Working Models, Quadratic Regularization, and Kiwiel Aggregation -/

section WorkingModelsAndAggregation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cutting plane $m_z(y, x) = \phi(z, x) + \langle g, y - z \rangle$ at $(z, x)$. -/
def cuttingPlane (φ : E → E → ℝ) (z x g y : E) : ℝ := affinePlane (φ z x) g z y

@[grind =] theorem cuttingPlane_def (φ : E → E → ℝ) (z x g y : E) :
    cuttingPlane φ z x g y = φ z x + ⟪g, y - z⟫_ℝ := by rfl

@[simp] theorem cuttingPlane_self (φ : E → E → ℝ) (z x g : E) :
    cuttingPlane φ z x g z = φ z x := by simp [cuttingPlane_def]

/-- A cutting plane generated from $g \in \partial_1 \phi(z, x)$ lies below $\phi(\cdot, x)$. -/
theorem cuttingPlane_le_of_mem_firstVarSubdiff {φ : E → E → ℝ} {z x g : E}
    (hg : g ∈ firstVarSubdiff φ z x) (y : E) : cuttingPlane φ z x g y ≤ φ y x := hg y

/-- Exactness plane $m_x(y, x) = f(x) + \langle g, y - x \rangle$ at serious iterate $x$. -/
def exactnessPlane (f : E → ℝ) (x g y : E) : ℝ := affinePlane (f x) g x y

@[grind =] theorem exactnessPlane_def (f : E → ℝ) (x g y : E) :
    exactnessPlane f x g y = f x + ⟪g, y - x⟫_ℝ := by rfl

@[simp] theorem exactnessPlane_self (f : E → ℝ) (x g : E) :
    exactnessPlane f x g x = f x := by simp [exactnessPlane_def]

/-- When $\phi(x, x) = f(x)$, a cutting plane at $z = x$ coincides with the exactness plane. -/
theorem cuttingPlane_self_eq_exactnessPlane {f : E → ℝ} {φ : E → E → ℝ} {x g y : E}
    (hdiag : φ x x = f x) : cuttingPlane φ x x g y = exactnessPlane f x g y := by
  simp [cuttingPlane_def, exactnessPlane_def, hdiag]

/-- First-order working model predicate at $x$: convex on `Set.univ`, below $\phi(\cdot, x)$,
and dominating an exactness plane from some $g_0 \in \partial_1 \phi(x, x)$. -/
@[expose] def IsWorkingModelAt (f : E → ℝ) (φ : E → E → ℝ) (x : E) (φk : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ φk ∧ (∀ y : E, φk y ≤ φ y x) ∧
  (∃ g₀ ∈ firstVarSubdiff φ x x, ∀ y : E, exactnessPlane f x g₀ y ≤ φk y)

@[grind =] theorem isWorkingModelAt_iff {f : E → ℝ} {φ : E → E → ℝ} {x : E} {φk : E → ℝ} :
    IsWorkingModelAt f φ x φk ↔
      ConvexOn ℝ Set.univ φk ∧ (∀ y : E, φk y ≤ φ y x) ∧
      (∃ g₀ ∈ firstVarSubdiff φ x x, ∀ y : E, exactnessPlane f x g₀ y ≤ φk y) := Iff.rfl

/-- Every working model at $x$ is exact at $x$ whenever $\phi(x, x) = f(x)$. -/
theorem IsWorkingModelAt.eval_self {f : E → ℝ} {φ : E → E → ℝ} {x : E} {φk : E → ℝ}
    (hw : IsWorkingModelAt f φ x φk) (hdiag : φ x x = f x) : φk x = f x := by
  obtain ⟨_, hle, _, _, hex⟩ := hw
  exact le_antisymm ((hle x).trans_eq hdiag) (by simpa [exactnessPlane_def] using hex x)

/-- Second-order working model
$\Phi_k(y) = \phi_k(y) + \frac{1}{2} \langle y - x, Q(y - x) \rangle$. -/
noncomputable def secondOrderModel (φk : E → ℝ) (Q : E →L[ℝ] E) (x y : E) : ℝ :=
  φk y + (1 / 2 : ℝ) * ⟪y - x, Q (y - x)⟫_ℝ

@[grind =] theorem secondOrderModel_def (φk : E → ℝ) (Q : E →L[ℝ] E) (x y : E) :
    secondOrderModel φk Q x y = φk y + (1 / 2 : ℝ) * ⟪y - x, Q (y - x)⟫_ℝ := by rfl

@[simp] theorem secondOrderModel_self (φk : E → ℝ) (Q : E →L[ℝ] E) (x : E) :
    secondOrderModel φk Q x x = φk x := by simp [secondOrderModel_def]

private lemma quad_taylor_eq {Q : E →L[ℝ] E} (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (x y z : E) :
    (1 / 2 : ℝ) * ⟪z - x, Q (z - x)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪y - x, Q (y - x)⟫_ℝ + ⟪Q (y - x), z - y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪z - y, Q (z - y)⟫_ℝ := by
  have h1 : ⟪y - x, Q (z - y)⟫_ℝ = ⟪Q (y - x), z - y⟫_ℝ := (hQ_symm (y - x) (z - y)).symm
  have h2 : ⟪z - y, Q (y - x)⟫_ℝ = ⟪Q (y - x), z - y⟫_ℝ := real_inner_comm _ _
  rw [show z - x = (y - x) + (z - y) by abel, map_add, inner_add_left, inner_add_right,
    inner_add_right, h1, h2]; ring

/-- Convexity of `secondOrderModel φk Q x` when `φk` is convex and `Q` is symmetric PSD. -/
theorem convexOn_secondOrderModel {φk : E → ℝ} {Q : E →L[ℝ] E} {x : E}
    (hφk : ConvexOn ℝ Set.univ φk) (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) : ConvexOn ℝ Set.univ (secondOrderModel φk Q x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [secondOrderModel_def, smul_eq_mul]
  have hφ_le := hφk.2 (mem_univ u) (mem_univ v) ha hb hab; simp only [smul_eq_mul] at hφ_le
  set p := u - x; set q := v - x
  have hcross : ⟪q, Q p⟫_ℝ = ⟪p, Q q⟫_ℝ := by rw [real_inner_comm, hQ_symm]
  have hdiff : 0 ≤ a * b * (⟪p, Q p⟫_ℝ - 2 * ⟪p, Q q⟫_ℝ + ⟪q, Q q⟫_ℝ) := by
    have h0 := mul_nonneg (mul_nonneg ha hb) (hQ_psd (p - q))
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross] at h0; linarith
  have hexp : ⟪a • p + b • q, Q (a • p + b • q)⟫_ℝ =
      a ^ 2 * ⟪p, Q p⟫_ℝ + 2 * a * b * ⟪p, Q q⟫_ℝ + b ^ 2 * ⟪q, Q q⟫_ℝ := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hcross]; ring
  have hgap : a * ⟪p, Q p⟫_ℝ + b * ⟪q, Q q⟫_ℝ -
      (a ^ 2 * ⟪p, Q p⟫_ℝ + 2 * a * b * ⟪p, Q q⟫_ℝ + b ^ 2 * ⟪q, Q q⟫_ℝ) =
      a * b * (⟪p, Q p⟫_ℝ - 2 * ⟪p, Q q⟫_ℝ + ⟪q, Q q⟫_ℝ) := by
    linear_combination -(a * ⟪p, Q p⟫_ℝ + b * ⟪q, Q q⟫_ℝ) * hab
  rw [convexCombo_sub hab, hexp]; linarith

/-- Subdifferential sum rule for `secondOrderModel`: when `φk` is convex and `Q` is symmetric PSD,
$w \in \partial \Phi_k(y) \iff w - Q(y - x) \in \partial \phi_k(y)$. -/
theorem mem_firstVarSubdiff_secondOrderModel_iff {φk : E → ℝ} {Q : E →L[ℝ] E} {x y w : E}
    (hφk : ConvexOn ℝ Set.univ φk) (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) :
    w ∈ firstVarSubdiff (fun z _ ↦ secondOrderModel φk Q x z) y x ↔
      w - Q (y - x) ∈ firstVarSubdiff (fun z _ ↦ φk z) y x := by
  refine ⟨fun hw u ↦ ?_, fun hw z ↦ ?_⟩
  · suffices h : ⟪w - Q (y - x), u - y⟫_ℝ ≤ φk u - φk y by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set q := ⟪u - y, Q (u - y)⟫_ℝ; have hq_nn : 0 ≤ q := hQ_psd (u - y)
    let t : ℝ := min 1 (ε / (q + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    let z : E := y + t • (u - y)
    have hcomb : z = (1 - t) • y + t • u := by dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := hφk.2 (mem_univ y) (mem_univ u) (sub_nonneg.2 (min_le_left _ _)) ht_pos.le
      (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hzw := hw z; simp only [secondOrderModel_def] at hzw
    rw [quad_taylor_eq hQ_symm x y z, add_sub_cancel_left, inner_smul_right, inner_smul_right,
      map_smul, real_inner_smul_left, inner_smul_right] at hzw
    have hdiv : ⟪w, u - y⟫_ℝ ≤ φk u - φk y + ⟪Q (y - x), u - y⟫_ℝ + (t / 2) * q :=
      le_of_mul_le_mul_left (by nlinarith) ht_pos
    have h1 : t * q ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_nn).trans <| by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    rw [inner_sub_left]; nlinarith [mul_nonneg ht_pos.le hq_nn]
  · simp only [secondOrderModel_def]
    have h1 := hw z; rw [inner_sub_left] at h1
    rw [quad_taylor_eq hQ_symm x y z]; linarith [hQ_psd (z - y)]

/-- Set-level subdifferential sum rule for `secondOrderModel`:
$\partial \Phi_k(y) = \{g + Q(y - x) \mid g \in \partial \phi_k(y)\}$. -/
theorem firstVarSubdiff_secondOrderModel {φk : E → ℝ} {Q : E →L[ℝ] E} {x y : E}
    (hφk : ConvexOn ℝ Set.univ φk) (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) :
    firstVarSubdiff (fun z _ ↦ secondOrderModel φk Q x z) y x =
      (fun g ↦ g + Q (y - x)) '' firstVarSubdiff (fun z _ ↦ φk z) y x := by
  ext w; rw [mem_firstVarSubdiff_secondOrderModel_iff hφk hQ_symm hQ_psd]
  exact ⟨fun hw ↦ ⟨w - Q (y - x), hw, sub_add_cancel w _⟩,
    fun ⟨g, hg, hEq⟩ ↦ by rw [← hEq, add_sub_cancel_right]; exact hg⟩

/-- Aggregate plane $m_k^*(y) = \phi_k(y^k) + \langle g_k^*, y - y^k \rangle$. -/
def aggregatePlane (φk : E → ℝ) (yk gkStar y : E) : ℝ := affinePlane (φk yk) gkStar yk y

@[grind =] theorem aggregatePlane_def (φk : E → ℝ) (yk gkStar y : E) :
    aggregatePlane φk yk gkStar y = φk yk + ⟪gkStar, y - yk⟫_ℝ := by rfl

@[simp] theorem aggregatePlane_self (φk : E → ℝ) (yk gkStar : E) :
    aggregatePlane φk yk gkStar yk = φk yk := by simp [aggregatePlane_def]

/-- When $g_k^* \in \partial \phi_k(y^k)$, the aggregate plane lies below $\phi_k$. -/
theorem aggregatePlane_le_workingModel {φk : E → ℝ} {x yk gkStar : E}
    (hg : gkStar ∈ firstVarSubdiff (fun z _ ↦ φk z) yk x) (y : E) :
    aggregatePlane φk yk gkStar y ≤ φk y := hg y

/-- Quadratic aggregate model
$\Phi_k^*(y) = m_k^*(y) + \frac{1}{2} \langle y - x, Q(y - x) \rangle$. -/
noncomputable def quadraticAggregateModel (φk : E → ℝ) (Q : E →L[ℝ] E) (x yk gkStar y : E) : ℝ :=
  secondOrderModel (aggregatePlane φk yk gkStar) Q x y

@[grind =] theorem quadraticAggregateModel_def (φk : E → ℝ) (Q : E →L[ℝ] E)
    (x yk gkStar y : E) :
    quadraticAggregateModel φk Q x yk gkStar y =
      φk yk + ⟪gkStar, y - yk⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, Q (y - x)⟫_ℝ := by rfl

@[simp] theorem quadraticAggregateModel_self (φk : E → ℝ) (Q : E →L[ℝ] E) (x yk gkStar : E) :
    quadraticAggregateModel φk Q x yk gkStar yk = secondOrderModel φk Q x yk := by
  simp [quadraticAggregateModel_def, secondOrderModel_def]

/-- Exact quadratic expansion of $\Phi_k^*$ around $y^k$. -/
theorem quadraticAggregateModel_expansion {φk : E → ℝ} {Q : E →L[ℝ] E}
    (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ) (x yk gkStar y : E) :
    quadraticAggregateModel φk Q x yk gkStar y =
      quadraticAggregateModel φk Q x yk gkStar yk +
        ⟪gkStar + Q (yk - x), y - yk⟫_ℝ + (1 / 2 : ℝ) * ⟪y - yk, Q (y - yk)⟫_ℝ := by
  simp only [quadraticAggregateModel_def, sub_self, inner_zero_right, add_zero, inner_add_left]
  rw [quad_taylor_eq hQ_symm x yk y]; ring

/-- Kiwiel's 3-plane working model: pointwise max of the exactness, aggregate, and cutting
planes. -/
def kiwielThreePlaneModel (f : E → ℝ) (φ : E → E → ℝ) (φk : E → ℝ)
    (x yk zk g0 gkStar gk y : E) : ℝ :=
  max (max (exactnessPlane f x g0 y) (aggregatePlane φk yk gkStar y)) (cuttingPlane φ zk x gk y)

@[grind =] theorem kiwielThreePlaneModel_def (f : E → ℝ) (φ : E → E → ℝ) (φk : E → ℝ)
    (x yk zk g0 gkStar gk y : E) :
    kiwielThreePlaneModel f φ φk x yk zk g0 gkStar gk y =
      max (max (exactnessPlane f x g0 y) (aggregatePlane φk yk gkStar y))
        (cuttingPlane φ zk x gk y) := by rfl

/-- Working model updated via Kiwiel's aggregation rule, dominating all three planes. -/
@[expose] def IsKiwielAggregatedWorkingModel (f : E → ℝ) (φ : E → E → ℝ) (φk : E → ℝ)
    (x yk zk g0 gkStar gk : E) (φkNext : E → ℝ) : Prop :=
  IsWorkingModelAt f φ x φkNext ∧ (∀ y : E, exactnessPlane f x g0 y ≤ φkNext y) ∧
  (∀ y : E, aggregatePlane φk yk gkStar y ≤ φkNext y) ∧
  (∀ y : E, cuttingPlane φ zk x gk y ≤ φkNext y)

@[grind =] theorem isKiwielAggregatedWorkingModel_iff {f : E → ℝ} {φ : E → E → ℝ}
    {φk : E → ℝ} {x yk zk g0 gkStar gk : E} {φkNext : E → ℝ} :
    IsKiwielAggregatedWorkingModel f φ φk x yk zk g0 gkStar gk φkNext ↔
      IsWorkingModelAt f φ x φkNext ∧ (∀ y : E, exactnessPlane f x g0 y ≤ φkNext y) ∧
      (∀ y : E, aggregatePlane φk yk gkStar y ≤ φkNext y) ∧
      (∀ y : E, cuttingPlane φ zk x gk y ≤ φkNext y) := Iff.rfl

/-- Kiwiel's 3-plane model satisfies `IsKiwielAggregatedWorkingModel` and dominates all 3 planes. -/
theorem isKiwielAggregatedWorkingModel_kiwielThreePlaneModel {f : E → ℝ} {φ : E → E → ℝ}
    {φk : E → ℝ} {x yk zk g0 gkStar gk : E} (hdiag : φ x x = f x)
    (hg0 : g0 ∈ firstVarSubdiff φ x x) (hwk : IsWorkingModelAt f φ x φk)
    (hgkStar : gkStar ∈ firstVarSubdiff (fun z _ ↦ φk z) yk x)
    (hgk : gk ∈ firstVarSubdiff φ zk x) :
    IsKiwielAggregatedWorkingModel f φ φk x yk zk g0 gkStar gk
      (kiwielThreePlaneModel f φ φk x yk zk g0 gkStar gk) := by
  have hex : ∀ y : E, exactnessPlane f x g0 y ≤
      kiwielThreePlaneModel f φ φk x yk zk g0 gkStar gk y :=
    fun _ ↦ (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨⟨((convexOn_affinePlane (f x) g0 x).sup (convexOn_affinePlane (φk yk) gkStar yk)).sup
      (convexOn_affinePlane (φ zk x) gk zk), fun y ↦ max_le (max_le
        (by rw [← cuttingPlane_self_eq_exactnessPlane hdiag]; exact hg0 y)
        ((hgkStar y).trans (hwk.2.1 y))) (hgk y),
      ⟨g0, hg0, hex⟩⟩, hex, fun _ ↦ (le_max_right _ _).trans (le_max_left _ _),
    fun _ ↦ le_max_right _ _⟩

end WorkingModelsAndAggregation

/-! ### Ball Normal Cones, PSD Cauchy–Schwarz, and Kolmogorov Descent -/

section BallNormalConeAndKolmogorov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At any interior point of `Metric.closedBall x R` (`‖y - x‖ < R`), the convex normal cone is
`{0}`. -/
theorem convexNormalCone_closedBall_of_lt {x y : E} {R : ℝ} (hy : ‖y - x‖ < R) :
    VariationalAnalysis.convexNormalCone (Metric.closedBall x R) y = {0} := by
  have hy_mem : y ∈ Metric.closedBall x R :=
    Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hy.le)
  ext v; simp only [VariationalAnalysis.mem_convexNormalCone_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hy_mem, fun _ _ ↦ by simp⟩⟩
  by_contra hv0; have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set r : ℝ := R - ‖y - x‖; have hr : 0 < r := sub_pos.2 hy
  have hz_mem : y + (r / ‖v‖) • v ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm, show y + (r / ‖v‖) • v - x = (y - x) + (r / ‖v‖) • v by
      abel]
    calc ‖(y - x) + (r / ‖v‖) • v‖ ≤ ‖y - x‖ + ‖(r / ‖v‖) • v‖ := norm_add_le _ _
      _ = R := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le),
            div_mul_cancel₀ _ hv_pos.ne']; dsimp [r]; ring
  have hineq := hv _ hz_mem
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at hineq
  linarith [mul_pos (div_pos hr hv_pos) (sq_pos_of_pos hv_pos)]

/-- At a boundary point `‖y - x‖ = R` with `0 < R`, `v ∈ convexNormalCone (closedBall x R) y` iff
`v = t • (y - x)` for some `t ≥ 0`. -/
theorem mem_convexNormalCone_closedBall_iff_of_eq {x y v : E} {R : ℝ} (hR : 0 < R)
    (hy : ‖y - x‖ = R) :
    v ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) y ↔
      ∃ t : ℝ, 0 ≤ t ∧ v = t • (y - x) := by
  have hy_mem : y ∈ Metric.closedBall x R := by rw [Metric.mem_closedBall, dist_eq_norm, hy]
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun ⟨t, ht, hv_eq⟩ ↦ ⟨hy_mem, fun z hz ↦ ?_⟩⟩
  · set u : E := y - x; have hu_norm : ‖u‖ = R := hy
    have hvu_nn : 0 ≤ ⟪v, u⟫_ℝ := by
      have h1 := hv x (Metric.mem_closedBall_self hR.le)
      rw [show x - y = -u by dsimp [u]; abel, inner_neg_right] at h1; linarith
    set t : ℝ := ⟪v, u⟫_ℝ / R ^ 2; have ht_nn : 0 ≤ t := div_nonneg hvu_nn (sq_nonneg R)
    set w : E := v - t • u
    have hwu : ⟪w, u⟫_ℝ = 0 := by
      dsimp [w, t]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm,
        div_mul_cancel₀ _ (sq_pos_of_pos hR).ne', sub_self]
    have huw : ⟪u, w⟫_ℝ = 0 := by rw [real_inner_comm, hwu]
    have hw_zero : w = 0 := by
      by_contra hw0; have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      set s : ℝ := 1 / (t + 1); have hs_pos : 0 < s := by positivity
      set d : E := u + s • w
      have hd_sq : ‖d‖ ^ 2 = R ^ 2 + s ^ 2 * ‖w‖ ^ 2 := by
        dsimp [d]; rw [norm_add_sq_real, inner_smul_right, huw, mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_of_nonneg hs_pos.le, hu_norm]; ring
      have hd_pos : 0 < ‖d‖ := by nlinarith [norm_nonneg d, sq_pos_of_pos hR, sq_nonneg (s * ‖w‖)]
      have hz_mem : x + (R / ‖d‖) • d ∈ Metric.closedBall x R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
      have hineq := hv _ hz_mem
      rw [show x + (R / ‖d‖) • d - y = (R / ‖d‖) • d - u by dsimp [u]; abel, inner_sub_right,
        inner_smul_right] at hineq
      have hvd : ⟪v, d⟫_ℝ = t * R ^ 2 + s * ‖w‖ ^ 2 := by
        rw [show v = t • u + w by dsimp [w]; abel, show d = u + s • w from rfl, inner_add_left,
          inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
          inner_smul_right, inner_smul_right, huw, hwu, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hu_norm]; ring
      have hvu_eq : ⟪v, u⟫_ℝ = t * R ^ 2 := by
        dsimp [t]; rw [div_mul_cancel₀ _ (sq_pos_of_pos hR).ne']
      rw [hvd, hvu_eq] at hineq
      have hmul : R * (t * R ^ 2 + s * ‖w‖ ^ 2) ≤ t * R ^ 2 * ‖d‖ := by
        have h1 := mul_le_mul_of_nonneg_right hineq hd_pos.le
        rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hd_pos.ne', zero_mul] at h1; linarith
      have hd_le : ‖d‖ ≤ R + s ^ 2 * ‖w‖ ^ 2 / (2 * R) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hd_sq]; nlinarith [sq_nonneg (s ^ 2 * ‖w‖ ^ 2 / (2 * R)),
          show 2 * R * (s ^ 2 * ‖w‖ ^ 2 / (2 * R)) = s ^ 2 * ‖w‖ ^ 2 by field_simp [hR.ne']]
      have hstep : R * (s * ‖w‖ ^ 2) ≤ t * R ^ 2 * (s ^ 2 * ‖w‖ ^ 2 / (2 * R)) := by
        nlinarith [mul_le_mul_of_nonneg_left hd_le (mul_nonneg ht_nn (sq_nonneg R))]
      have hts : t * s < 1 := by dsimp [s]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
      have hbad : t * R ^ 2 * (s ^ 2 * ‖w‖ ^ 2 / (2 * R)) = (t * s / 2) * (R * (s * ‖w‖ ^ 2)) := by
        field_simp [hR.ne']
      rw [hbad] at hstep; nlinarith [mul_pos hR (mul_pos hs_pos (sq_pos_of_pos hw_pos))]
    exact ⟨t, ht_nn, sub_eq_zero.1 hw_zero⟩
  · rw [hv_eq, real_inner_smul_left]
    have hz' : ‖z - x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hcs : ⟪y - x, z - x⟫_ℝ ≤ R ^ 2 :=
      (real_inner_le_norm _ _).trans (by rw [hy, sq]; exact mul_le_mul_of_nonneg_left hz' hR.le)
    have hsub : ⟪y - x, z - y⟫_ℝ ≤ 0 := by
      rw [show z - y = (z - x) - (y - x) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq, hy]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos ht hsub

/-- Hilbert-space ball normal-cone alignment: `⟪v, y - x⟫_ℝ = ‖v‖ * ‖y - x‖`. -/
theorem inner_eq_norm_mul_norm_of_mem_convexNormalCone_closedBall {x y v : E} {R : ℝ}
    (hv : v ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) y) :
    ⟪v, y - x⟫_ℝ = ‖v‖ * ‖y - x‖ := by
  have hy_le : ‖y - x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv.1
  rcases lt_or_eq_of_le (norm_nonneg (y - x)) with hpos | hzero
  · rcases lt_or_eq_of_le hy_le with hlt | heq
    · have hv0 : v = 0 := by simpa [convexNormalCone_closedBall_of_lt hlt] using hv
      simp [hv0]
    · obtain ⟨t, ht, rfl⟩ :=
        (mem_convexNormalCone_closedBall_iff_of_eq (hpos.trans_le hy_le) heq).1 hv
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht]; ring
  · simp [norm_eq_zero.1 hzero.symm]

/-- Nonzero normal vectors to `Metric.closedBall x R` force boundary attainment and satisfy
`⟪v, y - x⟫_ℝ = R * ‖v‖`. -/
theorem inner_eq_radius_mul_norm_of_mem_convexNormalCone_closedBall {x y v : E} {R : ℝ}
    (hv : v ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) y) (hv0 : v ≠ 0) :
    ‖y - x‖ = R ∧ ⟪v, y - x⟫_ℝ = R * ‖v‖ := by
  have hy_le : ‖y - x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv.1
  have heq : ‖y - x‖ = R := by
    by_contra hne
    exact hv0 (by simpa [convexNormalCone_closedBall_of_lt (lt_of_le_of_ne hy_le hne)] using hv)
  exact ⟨heq, by rw [inner_eq_norm_mul_norm_of_mem_convexNormalCone_closedBall hv, heq, mul_comm]⟩

/-- **PSD operator Cauchy–Schwarz inequality**: for any symmetric PSD operator $Q : E \to E$,
$\|Q v\|^2 \le \|Q\| \langle v, Q v \rangle$ for all $v \in E$. -/
theorem norm_apply_sq_le_opNorm_mul_inner {Q : E →L[ℝ] E}
    (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ) (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) (v : E) :
    ‖Q v‖ ^ 2 ≤ ‖Q‖ * ⟪v, Q v⟫_ℝ := by
  have hcs_psd : ∀ u w : E, ⟪u, Q w⟫_ℝ ^ 2 ≤ ⟪u, Q u⟫_ℝ * ⟪w, Q w⟫_ℝ := fun u w ↦ by
    have hpoly : ∀ t : ℝ, 0 ≤ ⟪u, Q u⟫_ℝ + 2 * t * ⟪u, Q w⟫_ℝ + t ^ 2 * ⟪w, Q w⟫_ℝ := fun t ↦ by
      have h0 := hQ_psd (u + t • w)
      have hsym : ⟪w, Q u⟫_ℝ = ⟪u, Q w⟫_ℝ := by rw [real_inner_comm, hQ_symm]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, inner_smul_right, inner_smul_right, hsym] at h0; linarith
    rcases eq_or_lt_of_le (hQ_psd w) with hw0 | hw_pos
    · have hzero : ⟪u, Q w⟫_ℝ = 0 := by
        by_contra hne
        have h1 := hpoly (-(⟪u, Q u⟫_ℝ + 1) / (2 * ⟪u, Q w⟫_ℝ))
        rw [← hw0, mul_zero, add_zero, show 2 * (-(⟪u, Q u⟫_ℝ + 1) / (2 * ⟪u, Q w⟫_ℝ)) *
          ⟪u, Q w⟫_ℝ = -(⟪u, Q u⟫_ℝ + 1) by field_simp [hne]] at h1; linarith
      rw [hzero, zero_pow two_ne_zero, ← hw0, mul_zero]
    · have h1 := mul_nonneg (hpoly (-⟪u, Q w⟫_ℝ / ⟪w, Q w⟫_ℝ)) hw_pos.le
      have halg : (⟪u, Q u⟫_ℝ + 2 * (-⟪u, Q w⟫_ℝ / ⟪w, Q w⟫_ℝ) * ⟪u, Q w⟫_ℝ +
          (-⟪u, Q w⟫_ℝ / ⟪w, Q w⟫_ℝ) ^ 2 * ⟪w, Q w⟫_ℝ) * ⟪w, Q w⟫_ℝ =
          ⟪u, Q u⟫_ℝ * ⟪w, Q w⟫_ℝ - ⟪u, Q w⟫_ℝ ^ 2 := by field_simp [hw_pos.ne']; ring
      linarith
  have h1 := hcs_psd (Q v) v; rw [real_inner_self_eq_norm_sq] at h1
  have h2 : ⟪Q v, Q (Q v)⟫_ℝ ≤ ‖Q‖ * ‖Q v‖ ^ 2 := (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)
  rcases eq_or_lt_of_le (sq_nonneg ‖Q v‖) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (norm_nonneg Q) (hQ_psd v)
  · exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right h2 (hQ_psd v)]) hpos

private lemma inner_normal_le_descent_secondOrderModel {f φk : E → ℝ} {Q : E →L[ℝ] E}
    {x yk gkStar vk : E} (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) (hφk_x : φk x ≤ f x)
    (hgk : gkStar ∈ firstVarSubdiff (fun z _ ↦ φk z) yk x)
    (hopt : gkStar + Q (yk - x) + vk = 0) :
    ⟪vk, yk - x⟫_ℝ ≤ f x - secondOrderModel φk Q x yk := by
  have hsub := hgk x; have hvk_eq : vk = -(gkStar + Q (yk - x)) := eq_neg_of_add_eq_zero_right hopt
  simp only [secondOrderModel_def]
  have h1 : -⟪gkStar, yk - x⟫_ℝ ≤ f x - φk yk := by
    rw [show x - yk = -(yk - x) by abel, inner_neg_right] at hsub; linarith
  have h2 : ⟪vk, yk - x⟫_ℝ = -⟪gkStar, yk - x⟫_ℝ - ⟪yk - x, Q (yk - x)⟫_ℝ := by
    rw [hvk_eq, inner_neg_left, inner_add_left, real_inner_comm (Q (yk - x)) (yk - x)]; ring
  linarith [hQ_psd (yk - x)]

/-- **Kolmogorov descent estimate (second-order model, Hilbert trust region)**:
$f(x) - \Phi_k(z^k) \ge (\theta / M) \|g_k^* + Q(y^k - x)\| \|z^k - x\|$. -/
theorem kolmogorov_estimate_secondOrderModel {f φk : E → ℝ} {Q : E →L[ℝ] E}
    {x yk zk gkStar vk : E} {R θ M : ℝ}
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) (hφk_x : φk x ≤ f x)
    (hgk : gkStar ∈ firstVarSubdiff (fun z _ ↦ φk z) yk x)
    (hvk : vk ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) yk)
    (hopt : gkStar + Q (yk - x) + vk = 0) (hθ : 0 < θ) (hM : 0 < M)
    (hz_norm : ‖zk - x‖ ≤ M * ‖yk - x‖)
    (hz_dec : θ * (f x - secondOrderModel φk Q x yk) ≤ f x - secondOrderModel φk Q x zk) :
    (θ / M) * ‖gkStar + Q (yk - x)‖ * ‖zk - x‖ ≤ f x - secondOrderModel φk Q x zk := by
  have hdec_y := inner_normal_le_descent_secondOrderModel hQ_psd hφk_x hgk hopt
  have hnorm_vk : ‖vk‖ = ‖gkStar + Q (yk - x)‖ := by rw [eq_neg_of_add_eq_zero_right hopt, norm_neg]
  have hy_bound : (1 / M) * ‖zk - x‖ ≤ ‖yk - x‖ := by
    rw [one_div_mul_eq_div, div_le_iff₀ hM]; linarith
  calc (θ / M) * ‖gkStar + Q (yk - x)‖ * ‖zk - x‖
      = θ * (‖vk‖ * ((1 / M) * ‖zk - x‖)) := by rw [hnorm_vk]; ring
    _ ≤ θ * (‖vk‖ * ‖yk - x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_bound (norm_nonneg vk)) hθ.le
    _ = θ * ⟪vk, yk - x⟫_ℝ := by rw [inner_eq_norm_mul_norm_of_mem_convexNormalCone_closedBall hvk]
    _ ≤ θ * (f x - secondOrderModel φk Q x yk) := mul_le_mul_of_nonneg_left hdec_y hθ.le
    _ ≤ f x - secondOrderModel φk Q x zk := hz_dec

/-- **Kolmogorov descent estimate (first-order working model, Hilbert trust region)**:
$f(x) - \phi_k(z^k) \ge (\theta / M) \|g_k^* + Q(y^k - x)\| \|z^k - x\|$. -/
theorem kolmogorov_estimate_workingModel {f φk : E → ℝ} {Q : E →L[ℝ] E}
    {x yk zk gkStar vk : E} {R θ M : ℝ}
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) (hφk_x : φk x ≤ f x)
    (hgk : gkStar ∈ firstVarSubdiff (fun z _ ↦ φk z) yk x)
    (hvk : vk ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) yk)
    (hopt : gkStar + Q (yk - x) + vk = 0) (hθ : 0 < θ) (hM : 0 < M)
    (hz_norm : ‖zk - x‖ ≤ M * ‖yk - x‖)
    (hz_dec : θ * (f x - secondOrderModel φk Q x yk) ≤ f x - secondOrderModel φk Q x zk) :
    (θ / M) * ‖gkStar + Q (yk - x)‖ * ‖zk - x‖ ≤ f x - φk zk := by
  have h1 := kolmogorov_estimate_secondOrderModel hQ_psd hφk_x hgk hvk hopt hθ hM hz_norm hz_dec
  simp only [secondOrderModel_def] at h1; linarith [hQ_psd (zk - x)]

/-- **General equivalent-norm Kolmogorov descent estimate** (covering non-Euclidean trust regions
such as the $\ell^\infty$ box norm): for $c_1 \|u\| \le p(u) \le c_2 \|u\|$ ($c_1, c_2 > 0$) and
$\sigma = \theta c_1 / (c_2 M)$, both $f(x) - \Phi_k(z^k)$ and $f(x) - \phi_k(z^k)$ are at least
$\sigma \|g_k^* + Q(y^k - x)\| \|z^k - x\|$. -/
theorem kolmogorov_estimate_equivNorm {f φk p : E → ℝ} {Q : E →L[ℝ] E}
    {x yk zk gkStar vk : E} {R θ M c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp : ∀ u : E, c₁ * ‖u‖ ≤ p u ∧ p u ≤ c₂ * ‖u‖)
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) (hφk_x : φk x ≤ f x)
    (hgk : gkStar ∈ firstVarSubdiff (fun z _ ↦ φk z) yk x)
    (hvk : vk ∈ VariationalAnalysis.convexNormalCone {y : E | p (y - x) ≤ R} yk)
    (hopt : gkStar + Q (yk - x) + vk = 0) (hθ : 0 < θ) (hM : 0 < M)
    (hz_p : p (zk - x) ≤ M * p (yk - x))
    (hz_dec : θ * (f x - secondOrderModel φk Q x yk) ≤ f x - secondOrderModel φk Q x zk) :
    (θ * c₁ / (c₂ * M)) * ‖gkStar + Q (yk - x)‖ * ‖zk - x‖ ≤ f x - secondOrderModel φk Q x zk ∧
      (θ * c₁ / (c₂ * M)) * ‖gkStar + Q (yk - x)‖ * ‖zk - x‖ ≤ f x - φk zk := by
  have hnorm_vk : ‖vk‖ = ‖gkStar + Q (yk - x)‖ := by rw [eq_neg_of_add_eq_zero_right hopt, norm_neg]
  have hy_p : p (yk - x) ≤ R := hvk.1
  have hR_nn : 0 ≤ R := (mul_nonneg hc₁.le (norm_nonneg (yk - x))).trans ((hp _).1.trans hy_p)
  have hdec_y := inner_normal_le_descent_secondOrderModel hQ_psd hφk_x hgk hopt
  have hdual : (R / c₂) * ‖vk‖ ≤ ⟪vk, yk - x⟫_ℝ := by
    by_cases hv0 : vk = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖vk‖ := norm_pos_iff.2 hv0
      let w : E := (R / (c₂ * ‖vk‖)) • vk
      have hw_mem : x + w ∈ {y : E | p (y - x) ≤ R} := by
        change p (x + w - x) ≤ R; rw [add_sub_cancel_left]
        exact (hp w).2.trans <| by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_nn (by positivity))]
          field_simp [hc₂.ne', hv_pos.ne']; exact le_rfl
      have hvw := hvk.2 (x + w) hw_mem
      rw [show x + w - yk = w - (yk - x) by abel, inner_sub_right] at hvw
      have hinner_w : ⟪vk, w⟫_ℝ = (R / c₂) * ‖vk‖ := by
        dsimp [w]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hc₂.ne', hv_pos.ne']
      linarith
  have hz_le_R : (c₁ / M) * ‖zk - x‖ ≤ R := by
    have h1 : c₁ * ‖zk - x‖ ≤ M * R :=
      (hp _).1.trans (hz_p.trans (mul_le_mul_of_nonneg_left hy_p hM.le))
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]; linarith
  have hmain : (θ * c₁ / (c₂ * M)) * ‖gkStar + Q (yk - x)‖ * ‖zk - x‖ ≤
      f x - secondOrderModel φk Q x zk := by
    calc (θ * c₁ / (c₂ * M)) * ‖gkStar + Q (yk - x)‖ * ‖zk - x‖
        = θ * ((((c₁ / M) * ‖zk - x‖) / c₂) * ‖vk‖) := by rw [hnorm_vk]; ring
      _ ≤ θ * ((R / c₂) * ‖vk‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hz_le_R hc₂.le) (norm_nonneg vk)) hθ.le
      _ ≤ θ * ⟪vk, yk - x⟫_ℝ := mul_le_mul_of_nonneg_left hdual hθ.le
      _ ≤ θ * (f x - secondOrderModel φk Q x yk) := mul_le_mul_of_nonneg_left hdec_y hθ.le
      _ ≤ f x - secondOrderModel φk Q x zk := hz_dec
  exact ⟨hmain, by simp only [secondOrderModel_def] at hmain; linarith [hQ_psd (zk - x)]⟩

end BallNormalConeAndKolmogorov

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma convexOn_abs_real : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩

/-- Positive witness: `(y, _) ↦ |y|` is a strict first-order model of `x ↦ |x|` on `ℝ`. -/
theorem isStrictFirstOrderModel_abs :
    IsStrictFirstOrderModel (fun x : ℝ ↦ |x|) (fun y _ : ℝ ↦ |y|) := by
  refine ⟨⟨fun _ ↦ convexOn_abs_real, fun _ ↦ rfl, fun x g hg ↦ ?_⟩,
    fun x ε hε ↦ Eventually.of_forall fun p ↦ by
      linarith [mul_nonneg hε.le (norm_nonneg (p.1 - p.2))],
    (continuous_abs.comp continuous_fst).upperSemicontinuous⟩
  rw [← firstVarSubdiff_eq_clarkeGradSubdiff_of_convexOn (φ := fun y _ : ℝ ↦ |y|) (x := x)
    convexOn_abs_real continuous_abs.continuousAt]; exact hg

/-- Positive witness: the smooth linearization of `x ↦ x ^ 2` on `ℝ` is a strict first-order
model. -/
theorem isStrictFirstOrderModel_sq :
    IsStrictFirstOrderModel (fun x : ℝ ↦ x ^ 2)
      (linearModel (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x)) := by
  refine isStrictFirstOrderModel_linearModel (fun x ↦ ?_) (continuous_const.mul continuous_id)
  rw [show (fun z : ℝ ↦ z ^ 2) = fun z : ℝ ↦ ‖z‖ ^ 2 by ext z; simp]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1; ext; simp

/-- Negative witness: the constant model `(y, x) ↦ |x|` fails `(M_2)` for `x ↦ |x|` at `0`. -/
theorem not_isFirstOrderModelM2_abs_const :
    ¬ IsFirstOrderModelM2 (fun x : ℝ ↦ |x|) (fun _ x : ℝ ↦ |x|) := by
  intro hM2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hM2 0 (1 / 2) (by norm_num))
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have hineq : |r / 2| ≤ |0| + (1 / 2 : ℝ) * ‖r / 2 - 0‖ := hball hmem
  rw [abs_zero, zero_add, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hr)] at hineq; linarith

/-- Positive and negative `[Nontrivial]` witnesses for `IsWorkingModelAt` on `ℝ` (`f x = x ^ 2`). -/
theorem exists_nontrivial_workingModelAt_pos_neg :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) (φk φkBad : ℝ → ℝ),
      IsStrictFirstOrderModel f φ ∧ IsWorkingModelAt f φ x φk ∧ ¬ IsWorkingModelAt f φ x φkBad :=
  ⟨fun x ↦ x ^ 2, linearModel (fun x ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x), 1,
    fun y ↦ linearModel (fun x ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x) y 1,
    fun y ↦ linearModel (fun x ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x) y 1 + 1,
    isStrictFirstOrderModel_sq,
    ⟨isStrictFirstOrderModel_sq.1.1 1, fun _ ↦ le_rfl, 2, fun _ ↦ by simp [linearModel_def],
      fun _ ↦ by simp [exactnessPlane_def, linearModel_def]⟩,
    fun h ↦ by linarith [h.2.1 1]⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsKiwielAggregatedWorkingModel` on `ℝ`
(`f x = |x|`). -/
theorem exists_nontrivial_kiwielAggregated_pos_neg :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (φk : ℝ → ℝ) (x yk zk g0 gkStar gk : ℝ) (φkNext φkBad : ℝ → ℝ),
      IsStrictFirstOrderModel f φ ∧
      IsKiwielAggregatedWorkingModel f φ φk x yk zk g0 gkStar gk φkNext ∧
      ¬ IsKiwielAggregatedWorkingModel f φ φk x yk zk g0 gkStar gk φkBad := by
  let f : ℝ → ℝ := fun x ↦ |x|; let φ : ℝ → ℝ → ℝ := fun y _ ↦ |y|
  have hg0 : (0 : ℝ) ∈ firstVarSubdiff φ 0 0 := fun z ↦ by simp [φ]
  have hgk : (1 : ℝ) ∈ firstVarSubdiff φ 1 0 := fun z ↦ by
    change |1| + ⟪(1 : ℝ), z - 1⟫_ℝ ≤ |z|; rw [abs_one, RCLike.inner_apply]; simp [le_abs_self]
  have hwk : IsWorkingModelAt f φ 0 f :=
    ⟨convexOn_abs_real, fun _ ↦ le_rfl, 0, hg0, fun _ ↦ by simp [f, exactnessPlane_def]⟩
  have hgkStar : (0 : ℝ) ∈ firstVarSubdiff (fun z _ ↦ f z) 0 0 := fun z ↦ by simp [f]
  exact ⟨f, φ, f, 0, 0, 1, 0, 0, 1, kiwielThreePlaneModel f φ f 0 0 1 0 0 1, fun y ↦ |y| + 1,
    isStrictFirstOrderModel_abs,
    isKiwielAggregatedWorkingModel_kiwielThreePlaneModel rfl hg0 hwk hgkStar hgk,
    fun h ↦ by linarith [h.1.2.1 0]⟩

end Witnesses

end PaperLib.BundleTrustRegion
