module

public import PaperLib.Geometry.Convex.Tomography.Basic
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference

import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov

/-!
# Mahler Volume Invariance, Radial Hausdorff Continuity, and Symmetric Polytope Approximation

This module develops spherical radial and support extrema, outer-parallel radial stability,
Hausdorff continuity of polarity, Euclidean volume, and Mahler volume on origin-interior convex
bodies, full $\mathrm{GL}$-invariance of the Mahler volume across finite-dimensional real inner
product spaces, and inscribed Hausdorff approximation of origin-symmetric convex bodies by
origin-symmetric convex polytopes containing $0$ in their interior:

- **Spherical radial and support extrema** (`PaperLib.ConvexBody.minRadial`,
  `PaperLib.ConvexBody.maxRadial`, `PaperLib.ConvexBody.minSupport`,
  `PaperLib.ConvexBody.maxSupport`): pointwise bounds on the unit sphere,
  attainment in nontrivial finite dimensions, strict positivity $0 < r_0(K) \le r_1(K)$, centered
  ball sandwiching $\overline{B}(0, r_0(K)) \subseteq K \subseteq \overline{B}(0, r_1(K))$, and the
  identities $r_0(K) = h_{\min}(K)$ and $r_1(K) = h_{\max}(K)$ for $0 \in \mathrm{int}(K)$.
- **Outer-normal angle bound and outer-parallel radial stability**: frontier membership of
  $\rho_K(u) u$, the lower bound $\langle u, v \rangle \ge r_0(K) / r_1(K)$ for every outer unit
  normal $v$ at $\rho_K(u) u$, and the outer-parallel radial Lipschitz inequality
  $\rho_{K + t \overline{B}(0, 1)}(u) \le \rho_K(u) + \frac{r_1(K)}{r_0(K)} t$.
- **Uniform radial convergence and Mahler volume continuity**: open stability of
  $0 \in \mathrm{int}(K_i)$, equivalence of Hausdorff convergence $K_i \to K$ and uniform spherical
  radial convergence $\rho_{K_i} \to \rho_K$, and Hausdorff continuity of $K \mapsto K^\circ$,
  $K \mapsto \mathrm{vol}(K)$, and $K \mapsto \mathcal{M}(K)$.
- **Full $\mathrm{GL}$-invariance and origin-symmetric polytope approximation**: invariance
  $\mathcal{M}(T(K)) = \mathcal{M}(K)$ under arbitrary continuous linear and linear equivalences
  $T \colon E \xrightarrow{\sim} F$, inscribed approximation of origin-symmetric bodies by
  origin-symmetric polytopes containing $0$ in their interior, and two-dimensional Euclidean
  benchmarks on $Q_2 = [-1, 1]^2$ ($r_0(Q_2) = 1 < \sqrt{2} = r_1(Q_2)$ and
  $\mathcal{M}(T_0(Q_2)) = 8$).

## Main declarations

- `PaperLib.ConvexBody.minRadial`, `PaperLib.ConvexBody.maxRadial`,
  `PaperLib.ConvexBody.minSupport`, `PaperLib.ConvexBody.maxSupport`:
  spherical infima and suprema of the radial and inner support functions.
- `PaperLib.ConvexBody.minRadial_pos`, `PaperLib.ConvexBody.closedBall_minRadial_subset`,
  `PaperLib.ConvexBody.subset_closedBall_maxRadial`, `PaperLib.ConvexBody.minRadial_eq_minSupport`,
  `PaperLib.ConvexBody.maxRadial_eq_maxSupport`: positivity, ball sandwiching, and radial–support
  identities.
- `PaperLib.ConvexBody.radialFun_smul_mem_frontier`,
  `PaperLib.ConvexBody.minRadial_div_maxRadial_le_inner_of_isOuterNormal`,
  `PaperLib.ConvexBody.minRadial_div_maxRadial_le_abs_inner_of_isOuterNormal`,
  `PaperLib.ConvexBody.exists_isOuterNormal_radialFun_smul`,
  `PaperLib.ConvexBody.radialFun_add_smul_closedBall_le`,
  `PaperLib.ConvexBody.radialFun_add_smul_closedBallBody_le`: outer-normal angle bounds and
  outer-parallel radial stability.
- `PaperLib.ConvexBody.eventually_zero_mem_interior_of_tendsto`,
  `PaperLib.ConvexBody.tendstoUniformlyOn_radialFun_of_tendsto`,
  `PaperLib.ConvexBody.tendsto_iff_tendstoUniformlyOn_radialFun`,
  `PaperLib.ConvexBody.tendsto_polarBody_of_tendsto`,
  `PaperLib.ConvexBody.tendsto_volume_real_of_tendsto`,
  `PaperLib.ConvexBody.tendsto_mahlerVolume_of_tendsto`,
  `PaperLib.ConvexBody.continuous_mahlerVolume_subtype`:
  uniform radial convergence and Hausdorff continuity of polarity, volume, and Mahler volume.
- `PaperLib.ConvexBody.zero_mem_interior_map_continuousLinearEquiv'`,
  `PaperLib.ConvexBody.polarBody_map_continuousLinearEquiv'`,
  `PaperLib.ConvexBody.zero_mem_interior_map_linearEquiv'`,
  `PaperLib.ConvexBody.mahlerVolume_map_continuousLinearEquiv`,
  `PaperLib.ConvexBody.mahlerVolume_map_linearEquiv`: full $\mathrm{GL}$-invariance of Mahler
  volume.
- `PaperLib.ConvexBody.exists_isPolytope_isOriginSymmetric_dist_lt`,
  `PaperLib.ConvexBody.exists_seq_isPolytope_isOriginSymmetric_tendsto`: inscribed origin-symmetric
  polytope approximation.
- `PaperLib.ConvexBody.planarShearEquiv`,
  `PaperLib.ConvexBody.mahlerVolume_map_planarShearEquiv_euclideanUnitCube_two`,
  `PaperLib.ConvexBody.minRadial_euclideanUnitCube_two`,
  `PaperLib.ConvexBody.maxRadial_euclideanUnitCube_two`,
  `PaperLib.ConvexBody.minRadial_lt_maxRadial_euclideanUnitCube_two`: two-dimensional Euclidean
  benchmarks.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ConvexBody

open _root_.ConvexBody

/-! ### Private analytic and metric helpers -/

private lemma ne_zero_of_mem_sphere_one {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

private lemma unit_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma bddBelow_radialFun_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) : BddBelow (Convex.radialFun (K : Set E) '' sphere (0 : E) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  exact Convex.radialFun_nonneg (K : Set E) u

private lemma bddAbove_radialFun_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) : BddAbove (Convex.radialFun (K : Set E) '' sphere (0 : E) 1) := by
  obtain ⟨R, hR_pos, hKR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine Real.sSup_le (fun c hc ↦ ?_) hR_pos.le
  have hnorm : ‖c • u‖ ≤ R := hKR (c • u) hc.2
  rwa [norm_smul, Real.norm_of_nonneg hc.1, hu_norm, mul_one] at hnorm

private lemma bddBelow_innerSupportFun_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) :
    BddBelow (K.innerSupportFun '' sphere (0 : E) 1) := by
  obtain ⟨R, _, hKR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  refine ⟨-R, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have h1 : -‖x₀‖ * ‖u‖ ≤ ⟪x₀, u⟫ := by
    linarith [neg_le_abs ⟪x₀, u⟫, abs_real_inner_le_norm x₀ u]
  have h2 : -R ≤ -‖x₀‖ * ‖u‖ := by rw [hu_norm, mul_one]; linarith [hKR x₀ hx₀]
  exact (h2.trans h1).trans (K.inner_le_innerSupportFun u hx₀)

private lemma bddAbove_innerSupportFun_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) :
    BddAbove (K.innerSupportFun '' sphere (0 : E) 1) := by
  obtain ⟨R, _, hKR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  exact K.innerSupportFun_le_iff.mpr fun x hx ↦
    (real_inner_le_norm x u).trans (by rw [hu_norm, mul_one]; exact hKR x hx)

private lemma continuous_innerSupportFun_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) : Continuous K.innerSupportFun := by
  obtain ⟨R, hR_pos, hKR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hdir : ∀ u v : E, K.innerSupportFun u - K.innerSupportFun v ≤ R * ‖u - v‖ := fun u v ↦ by
    rw [sub_le_iff_le_add']
    refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    rw [show ⟪x, u⟫ = ⟪x, v⟫ + ⟪x, u - v⟫ by rw [inner_sub_right, add_sub_cancel]]
    refine add_le_add (K.inner_le_innerSupportFun v hx) ?_
    exact (real_inner_le_norm x (u - v)).trans
      (mul_le_mul_of_nonneg_right (hKR x hx) (norm_nonneg _))
  exact (LipschitzWith.of_dist_le_mul (K := ⟨R, hR_pos.le⟩) fun u v ↦ by
    change |K.innerSupportFun u - K.innerSupportFun v| ≤ R * dist u v
    rw [dist_eq_norm]
    exact abs_sub_le_iff.mpr ⟨hdir u v, by simpa [norm_sub_rev] using hdir v u⟩).continuous

private lemma abs_innerSupportFun_sub_le_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K L : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    |K.innerSupportFun u - L.innerSupportFun u| ≤ dist K L := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hdir : ∀ A B : ConvexBody E, A.innerSupportFun u - B.innerSupportFun u ≤ dist A B :=
    fun A B ↦ by
      refine sub_le_iff_le_add'.mpr (A.innerSupportFun_le_iff.mpr fun x hx ↦ ?_)
      obtain ⟨y, hy, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
      have hnorm : ‖x - y‖ ≤ dist A B := by
        rw [← dist_eq_norm, ← hxy, ← hausdorffDist_coe]
        exact infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top
      calc ⟪x, u⟫ = ⟪y, u⟫ + ⟪x - y, u⟫ := by rw [inner_sub_left]; ring
        _ ≤ B.innerSupportFun u + ‖x - y‖ * ‖u‖ :=
            add_le_add (B.inner_le_innerSupportFun u hy) (real_inner_le_norm (x - y) u)
        _ ≤ B.innerSupportFun u + dist A B := by rw [hu_norm, mul_one]; gcongr
  exact abs_sub_le_iff.mpr ⟨hdir K L, by simpa [dist_comm] using hdir L K⟩

private lemma dist_le_of_radialFun_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : ConvexBody E} (h0K : (0 : E) ∈ K) (h0L : (0 : E) ∈ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ u ∈ sphere (0 : E) 1,
      |Convex.radialFun (K : Set E) u - Convex.radialFun (L : Set E) u| ≤ δ) :
    dist K L ≤ δ := by
  have hdir : ∀ (A B : ConvexBody E), (0 : E) ∈ A → (0 : E) ∈ B →
      (∀ u ∈ sphere (0 : E) 1,
        Convex.radialFun (A : Set E) u - Convex.radialFun (B : Set E) u ≤ δ) →
      ∀ x ∈ (A : Set E), ∃ y ∈ (B : Set E), dist x y ≤ δ := by
    intro A B h0A h0B hle x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, h0B, by simp [hδ]⟩
    · let u : E := ‖x‖⁻¹ • x
      have hu : u ∈ sphere (0 : E) 1 := unit_smul_mem_sphere hx0
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hx_eq : ‖x‖ • u = x := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
      have hx_le_A : ‖x‖ ≤ Convex.radialFun (A : Set E) u :=
        (Convex.mem_iff_norm_le_radialFun A.isCompact (A.convex.starConvex h0A) hx0).mp hx
      rcases le_or_gt ‖x‖ (Convex.radialFun (B : Set E) u) with hxB | hBx
      · refine ⟨x, ?_, by simp [hδ]⟩
        rw [← hx_eq]
        exact (Convex.smul_mem_iff_le_radialFun B.isCompact (B.convex.starConvex h0B) h0B
          (ne_zero_of_mem_sphere_one hu) (norm_nonneg x)).mpr hxB
      · refine ⟨Convex.radialFun (B : Set E) u • u,
          Convex.radialFun_smul_mem B.isCompact h0B (ne_zero_of_mem_sphere_one hu), ?_⟩
        rw [dist_eq_norm, ← hx_eq, ← sub_smul, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr hBx.le)]
        linarith [hle u hu]
  rw [← hausdorffDist_coe]
  exact hausdorffDist_le_of_mem_dist hδ
    (hdir K L h0K h0L (fun u hu ↦ (le_abs_self _).trans (hdiff u hu)))
    (hdir L K h0L h0K (fun u hu ↦ by
      rw [← neg_sub]; exact (neg_le_abs _).trans (hdiff u hu)))

/-! ### 1. Spherical radial and support extrema -/

section RadialExtrema

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minimum spherical radius $r_0(K) = \inf_{u \in S(E)} \rho_K(u)$ of a convex body $K$. -/
noncomputable def minRadial (K : ConvexBody E) : ℝ :=
  sInf (Convex.radialFun (K : Set E) '' sphere (0 : E) 1)

/-- Definitional unfolding of `PaperLib.ConvexBody.minRadial`. -/
theorem minRadial_def (K : ConvexBody E) :
    minRadial K = sInf (Convex.radialFun (K : Set E) '' sphere (0 : E) 1) := (rfl)

/-- Maximum spherical radius $r_1(K) = \sup_{u \in S(E)} \rho_K(u)$ of a convex body $K$. -/
noncomputable def maxRadial (K : ConvexBody E) : ℝ :=
  sSup (Convex.radialFun (K : Set E) '' sphere (0 : E) 1)

/-- Definitional unfolding of `PaperLib.ConvexBody.maxRadial`. -/
theorem maxRadial_def (K : ConvexBody E) :
    maxRadial K = sSup (Convex.radialFun (K : Set E) '' sphere (0 : E) 1) := (rfl)

/-- Every unit vector $u \in S(E)$ satisfies $r_0(K) \le \rho_K(u)$. -/
theorem minRadial_le_radialFun (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    minRadial K ≤ Convex.radialFun (K : Set E) u :=
  csInf_le (bddBelow_radialFun_sphere K) ⟨u, hu, rfl⟩

/-- Every unit vector $u \in S(E)$ satisfies $\rho_K(u) \le r_1(K)$. -/
theorem radialFun_le_maxRadial (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    Convex.radialFun (K : Set E) u ≤ maxRadial K :=
  le_csSup (bddAbove_radialFun_sphere K) ⟨u, hu, rfl⟩

/-- The minimum spherical radius $r_0(K)$ is nonnegative for every convex body $K$. -/
theorem minRadial_nonneg (K : ConvexBody E) : 0 ≤ minRadial K := by
  rw [minRadial_def]
  exact Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact Convex.radialFun_nonneg (K : Set E) u)

/-- The minimum spherical radius never exceeds the maximum spherical radius:
$r_0(K) \le r_1(K)$. -/
theorem minRadial_le_maxRadial (K : ConvexBody E) : minRadial K ≤ maxRadial K := by
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
  · simp [minRadial_def, maxRadial_def, hemp]
  · exact (minRadial_le_radialFun K hu).trans (radialFun_le_maxRadial K hu)

/-- The maximum spherical radius $r_1(K)$ is nonnegative for every convex body $K$. -/
theorem maxRadial_nonneg (K : ConvexBody E) : 0 ≤ maxRadial K :=
  (minRadial_nonneg K).trans (minRadial_le_maxRadial K)

/-- In a nontrivial real normed space, $0 \in \mathrm{int}(K)$ implies $0 < r_0(K)$. -/
theorem minRadial_pos [Nontrivial E] (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    0 < minRadial K := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hne : (Convex.radialFun (K : Set E) '' sphere (0 : E) 1).Nonempty :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
  refine hr_pos.trans_le (le_csInf hne ?_)
  rintro _ ⟨u, hu, rfl⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine le_csSup (Convex.bddAbove_radialSet K.isCompact (ne_zero_of_mem_sphere_one hu))
    ⟨hr_pos.le, hr_sub ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]

/-- In a nontrivial real normed space, $0 \in \mathrm{int}(K)$ implies $0 < r_1(K)$. -/
theorem maxRadial_pos [Nontrivial E] (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    0 < maxRadial K :=
  (minRadial_pos K hK).trans_le (minRadial_le_maxRadial K)

/-- If $0 \in \mathrm{int}(K)$, then the centered closed ball $\overline{B}(0, r_0(K))$ is
contained in $K$. -/
theorem closedBall_minRadial_subset (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    Metric.closedBall (0 : E) (minRadial K) ⊆ (K : Set E) := by
  have h0K : (0 : E) ∈ (K : Set E) := interior_subset hK
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact h0K
  · rw [Convex.mem_iff_norm_le_radialFun K.isCompact (K.convex.starConvex h0K) hx0]
    exact (mem_closedBall_zero_iff.mp hx).trans
      (minRadial_le_radialFun K (unit_smul_mem_sphere hx0))

/-- If $0 \in \mathrm{int}(K)$, then $K$ is contained in the centered closed ball
$\overline{B}(0, r_1(K))$. -/
theorem subset_closedBall_maxRadial (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K : Set E) ⊆ Metric.closedBall (0 : E) (maxRadial K) := by
  have h0K : (0 : E) ∈ (K : Set E) := interior_subset hK
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [maxRadial_nonneg K]
  · rw [mem_closedBall_zero_iff]
    exact ((Convex.mem_iff_norm_le_radialFun K.isCompact (K.convex.starConvex h0K) hx0).mp
      hx).trans (radialFun_le_maxRadial K (unit_smul_mem_sphere hx0))

/-- For $0 \in \mathrm{int}(K)$ and $u \in S(E)$, the radial point $\rho_K(u) u$ lies on the
topological frontier $\partial K$. -/
theorem radialFun_smul_mem_frontier (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    Convex.radialFun (K : Set E) u • u ∈ frontier (K : Set E) := by
  have hstar : Convex.IsStarBody (K : Set E) :=
    Convex.isStarBody_of_isCompact_convex K.isCompact K.convex hK
  rw [← Convex.range_radialBoundaryMap_of_isStarBody hstar]
  exact ⟨⟨u, hu⟩, rfl⟩

end RadialExtrema

section RadialExtremaAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- In a nontrivial finite-dimensional real normed space, $r_0(K)$ is attained on $S(E)$ whenever
$0 \in \mathrm{int}(K)$. -/
theorem exists_mem_sphere_radialFun_eq_minRadial (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ u ∈ sphere (0 : E) 1, Convex.radialFun (K : Set E) u = minRadial K := by
  have hstar : Convex.IsStarBody (K : Set E) :=
    Convex.isStarBody_of_isCompact_convex K.isCompact K.convex hK
  have hcont : ContinuousOn (Convex.radialFun (K : Set E)) (sphere (0 : E) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hstar.continuous_radialFun
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont
  refine ⟨u, hu, le_antisymm ?_ (minRadial_le_radialFun K hu)⟩
  refine le_csInf ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact isMinOn_iff.mp hmin v hv

/-- In a nontrivial finite-dimensional real normed space, $r_1(K)$ is attained on $S(E)$ whenever
$0 \in \mathrm{int}(K)$. -/
theorem exists_mem_sphere_radialFun_eq_maxRadial (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ u ∈ sphere (0 : E) 1, Convex.radialFun (K : Set E) u = maxRadial K := by
  have hstar : Convex.IsStarBody (K : Set E) :=
    Convex.isStarBody_of_isCompact_convex K.isCompact K.convex hK
  have hcont : ContinuousOn (Convex.radialFun (K : Set E)) (sphere (0 : E) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hstar.continuous_radialFun
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont
  refine ⟨u, hu, le_antisymm (radialFun_le_maxRadial K hu) ?_⟩
  refine csSup_le ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact isMaxOn_iff.mp hmax v hv

end RadialExtremaAttainment

section SupportExtrema

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum spherical support value $h_{\min}(K) = \inf_{u \in S(E)} h_K(u)$ of a convex body
$K$. -/
noncomputable def minSupport (K : ConvexBody E) : ℝ :=
  sInf (K.innerSupportFun '' sphere (0 : E) 1)

/-- Definitional unfolding of `PaperLib.ConvexBody.minSupport`. -/
theorem minSupport_def (K : ConvexBody E) :
    minSupport K = sInf (K.innerSupportFun '' sphere (0 : E) 1) := (rfl)

/-- Maximum spherical support value $h_{\max}(K) = \sup_{u \in S(E)} h_K(u)$ of a convex body
$K$. -/
noncomputable def maxSupport (K : ConvexBody E) : ℝ :=
  sSup (K.innerSupportFun '' sphere (0 : E) 1)

/-- Definitional unfolding of `PaperLib.ConvexBody.maxSupport`. -/
theorem maxSupport_def (K : ConvexBody E) :
    maxSupport K = sSup (K.innerSupportFun '' sphere (0 : E) 1) := (rfl)

/-- Every unit vector $u \in S(E)$ satisfies $h_{\min}(K) \le h_K(u)$. -/
theorem minSupport_le_innerSupportFun (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    minSupport K ≤ K.innerSupportFun u :=
  csInf_le (bddBelow_innerSupportFun_sphere K) ⟨u, hu, rfl⟩

/-- Every unit vector $u \in S(E)$ satisfies $h_K(u) \le h_{\max}(K)$. -/
theorem innerSupportFun_le_maxSupport (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    K.innerSupportFun u ≤ maxSupport K :=
  le_csSup (bddAbove_innerSupportFun_sphere K) ⟨u, hu, rfl⟩

/-- **Spherical Minimum Identity**: for every convex body $K \subseteq E$ with
$0 \in \mathrm{int}(K)$, $r_0(K) = h_{\min}(K)$. -/
theorem minRadial_eq_minSupport (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    minRadial K = minSupport K := by
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with hemp | hne
  · simp [minRadial_def, minSupport_def, hemp]
  · have := K.finiteDimensional_of_zero_mem_interior hK
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    refine le_antisymm ?_ ?_
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hmem : minRadial K • u ∈ (K : Set E) := closedBall_minRadial_subset K hK <| by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (minRadial_nonneg K), hu_norm,
          mul_one]
      have hinner : ⟪minRadial K • u, u⟫ = minRadial K := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      exact hinner ▸ K.inner_le_innerSupportFun u hmem
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := K.exists_isOuterNormal ⟨0, hK⟩ (radialFun_smul_mem_frontier K hK hu)
      have hv_sph : v ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hv.norm_eq_one
      have hsup_le : K.innerSupportFun v ≤ ⟪Convex.radialFun (K : Set E) u • u, v⟫ :=
        K.innerSupportFun_le_iff.mpr fun y hy ↦ by
          rw [real_inner_comm v y, real_inner_comm v _]; exact hv.inner_le hy
      have hcs : ⟪Convex.radialFun (K : Set E) u • u, v⟫ ≤ Convex.radialFun (K : Set E) u := by
        rw [real_inner_smul_left]
        have huv : ⟪u, v⟫ ≤ 1 := (real_inner_le_norm u v).trans_eq <| by
          rw [mem_sphere_zero_iff_norm.mp hu, hv.norm_eq_one, mul_one]
        exact mul_le_of_le_one_right (Convex.radialFun_nonneg (K : Set E) u) huv
      exact (minSupport_le_innerSupportFun K hv_sph).trans (hsup_le.trans hcs)

/-- **Spherical Maximum Identity**: for every convex body $K \subseteq E$ with
$0 \in \mathrm{int}(K)$, $r_1(K) = h_{\max}(K)$. -/
theorem maxRadial_eq_maxSupport (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    maxRadial K = maxSupport K := by
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with hemp | hne
  · simp [maxRadial_def, maxSupport_def, hemp]
  · have h0K : (0 : E) ∈ (K : Set E) := interior_subset hK
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hx_mem : Convex.radialFun (K : Set E) u • u ∈ (K : Set E) :=
        Convex.radialFun_smul_mem K.isCompact h0K (ne_zero_of_mem_sphere_one hu)
      have hinner : ⟪Convex.radialFun (K : Set E) u • u, u⟫ = Convex.radialFun (K : Set E) u := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      exact (hinner ▸ K.inner_le_innerSupportFun u hx_mem).trans
        (innerSupportFun_le_maxSupport K hu)
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
      have hx_le : ‖x‖ ≤ maxRadial K := mem_closedBall_zero_iff.mp
        (subset_closedBall_maxRadial K hK hx)
      exact (real_inner_le_norm x u).trans (by rw [hu_norm, mul_one]; exact hx_le)

end SupportExtrema

section SupportExtremaAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- In a nontrivial finite-dimensional real inner product space, $h_{\min}(K)$ is attained on
$S(E)$. -/
theorem exists_mem_sphere_innerSupportFun_eq_minSupport (K : ConvexBody E) :
    ∃ u ∈ sphere (0 : E) 1, K.innerSupportFun u = minSupport K := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (continuous_innerSupportFun_aux K).continuousOn
  refine ⟨u, hu, le_antisymm ?_ (minSupport_le_innerSupportFun K hu)⟩
  refine le_csInf ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact isMinOn_iff.mp hmin v hv

/-- In a nontrivial finite-dimensional real inner product space, $h_{\max}(K)$ is attained on
$S(E)$. -/
theorem exists_mem_sphere_innerSupportFun_eq_maxSupport (K : ConvexBody E) :
    ∃ u ∈ sphere (0 : E) 1, K.innerSupportFun u = maxSupport K := by
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (continuous_innerSupportFun_aux K).continuousOn
  refine ⟨u, hu, le_antisymm (innerSupportFun_le_maxSupport K hu) ?_⟩
  refine csSup_le ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact isMaxOn_iff.mp hmax v hv

end SupportExtremaAttainment

/-! ### 2. Outer-normal angle bound and outer-parallel radial Lipschitz bound -/

section OuterParallelRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- **Outer-Normal Angle Bound**: for $0 \in \mathrm{int}(K)$, $u \in S(E)$, and any outer unit
normal $v$ to $K$ at $\rho_K(u) u$, we have $r_0(K) / r_1(K) \le \langle u, v \rangle$. -/
theorem minRadial_div_maxRadial_le_inner_of_isOuterNormal (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {u v : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : K.IsOuterNormal (Convex.radialFun (K : Set E) u • u) v) :
    minRadial K / maxRadial K ≤ ⟪u, v⟫ := by
  have hr₀_pos : 0 < minRadial K := minRadial_pos K hK
  have hr₁_pos : 0 < maxRadial K := maxRadial_pos K hK
  have hy_mem : minRadial K • v ∈ (K : Set E) := closedBall_minRadial_subset K hK <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr₀_pos.le, hv.norm_eq_one,
      mul_one]
  have hle := hv.inner_le hy_mem
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv.norm_eq_one, one_pow, mul_one,
    real_inner_smul_right, real_inner_comm u v] at hle
  have hρ_pos : 0 < Convex.radialFun (K : Set E) u :=
    hr₀_pos.trans_le (minRadial_le_radialFun K hu)
  have huv_pos : 0 < ⟪u, v⟫ := pos_of_mul_pos_right (hr₀_pos.trans_le hle) hρ_pos.le
  have hmul : minRadial K ≤ maxRadial K * ⟪u, v⟫ :=
    hle.trans (mul_le_mul_of_nonneg_right (radialFun_le_maxRadial K hu) huv_pos.le)
  exact (div_le_iff₀ hr₁_pos).mpr (by rwa [mul_comm])

/-- Absolute-value form of `minRadial_div_maxRadial_le_inner_of_isOuterNormal`:
$r_0(K) / r_1(K) \le |\langle u, v \rangle|$ for every outer unit normal $v$ at $\rho_K(u) u$. -/
theorem minRadial_div_maxRadial_le_abs_inner_of_isOuterNormal (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {u v : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : K.IsOuterNormal (Convex.radialFun (K : Set E) u • u) v) :
    minRadial K / maxRadial K ≤ |⟪u, v⟫| :=
  (minRadial_div_maxRadial_le_inner_of_isOuterNormal K hK hu hv).trans (le_abs_self _)

/-- At every radial boundary point $\rho_K(u) u$ ($u \in S(E)$, $0 \in \mathrm{int}(K)$), there
exists an outer unit normal $v$ satisfying $r_0(K) / r_1(K) \le \langle u, v \rangle$. -/
theorem exists_isOuterNormal_radialFun_smul [CompleteSpace E] (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    ∃ v : E, K.IsOuterNormal (Convex.radialFun (K : Set E) u • u) v ∧
      minRadial K / maxRadial K ≤ ⟪u, v⟫ := by
  obtain ⟨v, hv⟩ := K.exists_isOuterNormal ⟨0, hK⟩ (radialFun_smul_mem_frontier K hK hu)
  exact ⟨v, hv, minRadial_div_maxRadial_le_inner_of_isOuterNormal K hK hu hv⟩

/-- **Outer-Parallel Radial Inequality**: for $0 \in \mathrm{int}(K)$, $u \in S(E)$, and $t \ge 0$,
$\rho_{K + t \overline{B}(0, 1)}(u) \le \rho_K(u) + \frac{r_1(K)}{r_0(K)} t$. -/
theorem radialFun_add_smul_closedBall_le [CompleteSpace E] (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {u : E} (hu : u ∈ sphere (0 : E) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Convex.radialFun ((K : Set E) + t • Metric.closedBall (0 : E) 1) u ≤
      Convex.radialFun (K : Set E) u + maxRadial K / minRadial K * t := by
  obtain ⟨v, hv, huv⟩ := exists_isOuterNormal_radialFun_smul K hK hu
  have hr₀_pos : 0 < minRadial K := minRadial_pos K hK
  have hr₁_pos : 0 < maxRadial K := maxRadial_pos K hK
  have hquo_pos : 0 < minRadial K / maxRadial K := div_pos hr₀_pos hr₁_pos
  have huv_pos : 0 < ⟪u, v⟫ := hquo_pos.trans_le huv
  have h0_mem : (0 : E) ∈ (K : Set E) + t • Metric.closedBall (0 : E) 1 :=
    ⟨0, interior_subset hK, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero t⟩,
      add_zero 0⟩
  rw [Convex.radialFun_def]
  refine csSup_le ⟨0, le_rfl, by simpa using h0_mem⟩ ?_
  rintro c ⟨-, hc_mem⟩
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, hcyz⟩ := hc_mem
  have hpair : c * ⟪u, v⟫ ≤ Convex.radialFun (K : Set E) u * ⟪u, v⟫ + t := by
    have heq : ⟪c • u, v⟫ = ⟪y + t • z, v⟫ := congrArg (⟪·, v⟫) hcyz.symm
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left] at heq
    have hy_le : ⟪y, v⟫ ≤ Convex.radialFun (K : Set E) u * ⟪u, v⟫ := by
      calc ⟪y, v⟫ = ⟪v, y⟫ := real_inner_comm v y
        _ ≤ ⟪v, Convex.radialFun (K : Set E) u • u⟫ := hv.inner_le hy
        _ = Convex.radialFun (K : Set E) u * ⟪u, v⟫ := by
            rw [real_inner_smul_right, real_inner_comm u v]
    have hz_le : ⟪z, v⟫ ≤ 1 := (real_inner_le_norm z v).trans <| by
      rw [hv.norm_eq_one, mul_one]; exact mem_closedBall_zero_iff.mp hz
    linarith [mul_le_mul_of_nonneg_left hz_le ht]
  have hc_le : c ≤ Convex.radialFun (K : Set E) u + t / ⟪u, v⟫ := by
    have h1 : (c - Convex.radialFun (K : Set E) u) * ⟪u, v⟫ ≤ t := by linarith
    have h2 : c - Convex.radialFun (K : Set E) u ≤ t / ⟪u, v⟫ := (le_div_iff₀ huv_pos).mpr h1
    linarith
  have hdiv_le : t / ⟪u, v⟫ ≤ maxRadial K / minRadial K * t := by
    calc t / ⟪u, v⟫ ≤ t / (minRadial K / maxRadial K) :=
          div_le_div_of_nonneg_left ht hquo_pos huv
      _ = maxRadial K / minRadial K * t := by field_simp [hr₀_pos.ne', hr₁_pos.ne']
  linarith

/-- Bundled `ConvexBody` form of `radialFun_add_smul_closedBall_le` for the outer-parallel body
`K + t • ConvexBody.closedBall 0 zero_le_one`. -/
theorem radialFun_add_smul_closedBallBody_le [FiniteDimensional ℝ E] (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {u : E} (hu : u ∈ sphere (0 : E) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Convex.radialFun
        ((K + t • ConvexBody.closedBall (0 : E) 1 zero_le_one : ConvexBody E) : Set E) u ≤
      Convex.radialFun (K : Set E) u + maxRadial K / minRadial K * t := by
  rw [coe_add, coe_smul, coe_closedBall]
  exact radialFun_add_smul_closedBall_le K hK hu ht

end OuterParallelRadial

/-! ### 3. Uniform radial convergence and continuity of polarity, volume, and Mahler volume -/

section HausdorffContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Open Stability of Origin-Interior Membership**: if $0 \in \mathrm{int}(K)$ and $L_i \to K$
in the Hausdorff metric on `ConvexBody E`, then eventually $0 \in \mathrm{int}(L_i)$. -/
theorem eventually_zero_mem_interior_of_tendsto {ι : Type*} {l : Filter ι}
    {L : ι → ConvexBody E} {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hL : Tendsto L l (𝓝 K)) :
    ∀ᶠ i in l, (0 : E) ∈ interior (L i : Set E) :=
  (Convex.eventually_isOriginConvexBody_of_tendsto hL hK).mono fun _ hi ↦ hi.zero_mem_interior

/-- If $0 \in \mathrm{int}(K)$ and $L_i \to K$ in the Hausdorff metric, then $\rho_{L_i}$ converges
uniformly to $\rho_K$ on the unit sphere $S(E)$. -/
theorem tendstoUniformlyOn_radialFun_of_tendsto {ι : Type*} {l : Filter ι}
    {L : ι → ConvexBody E} {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hL : Tendsto L l (𝓝 K)) :
    TendstoUniformlyOn (fun i u ↦ Convex.radialFun (L i : Set E) u)
      (Convex.radialFun (K : Set E)) l (sphere (0 : E) 1) :=
  tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (Convex.tendstoUniformly_radialFun_of_tendsto hL hK)

/-- **Equivalence of Hausdorff and Uniform Spherical Radial Convergence**: for origin-interior
convex bodies $L_i, K$ ($0 \in \mathrm{int}(L_i)$, $0 \in \mathrm{int}(K)$), $L_i \to K$ in the
Hausdorff metric if and only if $\rho_{L_i} \to \rho_K$ uniformly on $S(E)$. -/
theorem tendsto_iff_tendstoUniformlyOn_radialFun {ι : Type*} {l : Filter ι}
    {L : ι → ConvexBody E} {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hLi : ∀ i, (0 : E) ∈ interior (L i : Set E)) :
    Tendsto L l (𝓝 K) ↔
      TendstoUniformlyOn (fun i u ↦ Convex.radialFun (L i : Set E) u)
        (Convex.radialFun (K : Set E)) l (sphere (0 : E) 1) := by
  refine ⟨tendstoUniformlyOn_radialFun_of_tendsto hK, fun hunif ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)] with i hi
  have hle : dist (L i) K ≤ ε / 2 :=
    dist_le_of_radialFun_sub_le (interior_subset (hLi i)) (interior_subset hK) (half_pos hε).le
      fun u hu ↦ by
        have h := hi u hu
        rw [Real.dist_eq, abs_sub_comm] at h
        exact h.le
  exact hle.trans_lt (half_lt_self hε)

/-- **Hausdorff Continuity of Polarity**: if $0 \in \mathrm{int}(K)$, $0 \in \mathrm{int}(L_i)$ for
all $i$, and $L_i \to K$ in the Hausdorff metric, then $L_i^\circ \to K^\circ$ in the Hausdorff
metric. -/
theorem tendsto_polarBody_of_tendsto {ι : Type*} {l : Filter ι}
    {L : ι → ConvexBody E} {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hLi : ∀ i, (0 : E) ∈ interior (L i : Set E)) (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun i ↦ (L i).polarBody (hLi i)) l (𝓝 (K.polarBody hK)) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · have heq : ∀ A B : ConvexBody E, A = B := fun A B ↦ ConvexBody.ext <| by
      obtain ⟨a, ha⟩ := A.nonempty; obtain ⟨b, hb⟩ := B.nonempty
      ext x
      exact ⟨fun _ ↦ Subsingleton.elim b x ▸ hb, fun _ ↦ Subsingleton.elim a x ▸ ha⟩
    refine tendsto_const_nhds.congr fun i ↦ heq (K.polarBody hK) ((L i).polarBody (hLi i))
  · rw [tendsto_iff_tendstoUniformlyOn_radialFun (K.zero_mem_interior_polarBody hK)
      (fun i ↦ (L i).zero_mem_interior_polarBody (hLi i)), Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hr₀ : 0 < minRadial K := minRadial_pos K hK
    have hK_min : ∀ u ∈ sphere (0 : E) 1, minRadial K ≤ K.innerSupportFun u := fun u hu ↦
      (minRadial_eq_minSupport K hK).trans_le (minSupport_le_innerSupportFun K hu)
    let δ : ℝ := min (minRadial K / 2) (ε * minRadial K ^ 2 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr₀) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.mp hL) δ hδ_pos] with i hi u hu
    have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere_one hu
    rw [PaperLib.ConvexBody.radialFun_polarBody (L i) (hLi i) hu_ne,
      PaperLib.ConvexBody.radialFun_polarBody K hK hu_ne, Real.dist_eq]
    have hsup_diff : |(L i).innerSupportFun u - K.innerSupportFun u| ≤ dist (L i) K :=
      abs_innerSupportFun_sub_le_dist (L i) K hu
    have hKu : minRadial K ≤ K.innerSupportFun u := hK_min u hu
    have hLiu : minRadial K / 2 ≤ (L i).innerSupportFun u := by
      have hd : dist (L i) K < minRadial K / 2 := hi.trans_le (min_le_left _ _)
      linarith [(abs_sub_le_iff.mp hsup_diff).2]
    have hKu_pos : 0 < K.innerSupportFun u := hr₀.trans_le hKu
    have hLiu_pos : 0 < (L i).innerSupportFun u := (half_pos hr₀).trans_le hLiu
    have hinv_eq : |(K.innerSupportFun u)⁻¹ - ((L i).innerSupportFun u)⁻¹| =
        |(L i).innerSupportFun u - K.innerSupportFun u| /
          (K.innerSupportFun u * (L i).innerSupportFun u) := by
      rw [inv_sub_inv hKu_pos.ne' hLiu_pos.ne', abs_div,
        abs_of_pos (mul_pos hKu_pos hLiu_pos)]
    rw [hinv_eq]
    have hden : minRadial K ^ 2 / 2 ≤ K.innerSupportFun u * (L i).innerSupportFun u := by
      calc minRadial K ^ 2 / 2 = minRadial K * (minRadial K / 2) := by ring
        _ ≤ K.innerSupportFun u * (L i).innerSupportFun u :=
            mul_le_mul hKu hLiu (half_pos hr₀).le hKu_pos.le
    calc |(L i).innerSupportFun u - K.innerSupportFun u| /
            (K.innerSupportFun u * (L i).innerSupportFun u)
        ≤ dist (L i) K / (minRadial K ^ 2 / 2) :=
          (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden).trans
            (div_le_div_of_nonneg_right hsup_diff (by positivity))
      _ < δ / (minRadial K ^ 2 / 2) := div_lt_div_of_pos_right hi (by positivity)
      _ ≤ (ε * minRadial K ^ 2 / 4) / (minRadial K ^ 2 / 2) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp [hr₀.ne']; ring
      _ < ε := half_lt_self hε

/-- **Hausdorff Continuity of Volume** on origin-interior convex bodies: if
$0 \in \mathrm{int}(K)$ and $L_i \to K$ in the Hausdorff metric, then
$\mathrm{vol}(L_i) \to \mathrm{vol}(K)$. -/
theorem tendsto_volume_real_of_tendsto [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} {L : ι → ConvexBody E} {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun i ↦ volume.real (L i : Set E)) l (𝓝 (volume.real (K : Set E))) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · have heq : ∀ A : ConvexBody E, (A : Set E) = (K : Set E) := fun A ↦ by
      obtain ⟨a, ha⟩ := A.nonempty; obtain ⟨b, hb⟩ := K.nonempty
      ext x
      exact ⟨fun _ ↦ Subsingleton.elim b x ▸ hb, fun _ ↦ Subsingleton.elim a x ▸ ha⟩
    exact tendsto_const_nhds.congr fun i ↦ by rw [heq (L i)]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let n := finrank ℝ E
    let V := volume.real (K : Set E)
    have _hV_pos : 0 < V := K.volume_real_pos_of_zero_mem_interior hK
    have hcont_lo : Continuous (fun θ : ℝ ↦ (1 - θ) ^ n * V) := by fun_prop
    have hcont_hi : Continuous (fun θ : ℝ ↦ (1 + θ) ^ n * V) := by fun_prop
    have ht_lo : Tendsto (fun θ : ℝ ↦ (1 - θ) ^ n * V) (𝓝 0) (𝓝 V) := by
      simpa using hcont_lo.tendsto 0
    have ht_hi : Tendsto (fun θ : ℝ ↦ (1 + θ) ^ n * V) (𝓝 0) (𝓝 V) := by
      simpa using hcont_hi.tendsto 0
    obtain ⟨η₁, hη₁, hlo⟩ := Metric.tendsto_nhds_nhds.mp ht_lo ε hε
    obtain ⟨η₂, hη₂, hhi⟩ := Metric.tendsto_nhds_nhds.mp ht_hi ε hε
    let θ : ℝ := min (1 / 2) (min (η₁ / 2) (η₂ / 2))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (lt_min (half_pos hη₁) (half_pos hη₂))
    have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
    have h1pθ_pos : 0 < 1 + θ := by linarith
    have hr₀ : 0 < minRadial K := minRadial_pos K hK
    have hunif := tendstoUniformlyOn_radialFun_of_tendsto hK hL
    filter_upwards [eventually_zero_mem_interior_of_tendsto hK hL,
      (Metric.tendstoUniformlyOn_iff.mp hunif) (θ * minRadial K) (mul_pos hθ_pos hr₀)] with
      i hLi0 hrad
    have h0K : (0 : E) ∈ (K : Set E) := interior_subset hK
    have h0Li : (0 : E) ∈ (L i : Set E) := interior_subset hLi0
    have hsub_lo : (1 - θ) • (K : Set E) ⊆ (L i : Set E) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_ne x 0 with rfl | hx0
      · simpa using h0Li
      · have htx0 : (1 - θ) • x ≠ 0 := smul_ne_zero h1mθ_pos.ne' hx0
        let u : E := ‖x‖⁻¹ • x
        have hu : u ∈ sphere (0 : E) 1 := unit_smul_mem_sphere hx0
        have hu_eq : ‖(1 - θ) • x‖⁻¹ • ((1 - θ) • x) = u := by
          dsimp [u]
          rw [norm_smul, Real.norm_of_nonneg h1mθ_pos.le, mul_inv, smul_smul,
            mul_comm (1 - θ)⁻¹ ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ h1mθ_pos.ne', mul_one]
        rw [Convex.mem_iff_norm_le_radialFun (L i).isCompact ((L i).convex.starConvex h0Li) htx0,
          hu_eq, norm_smul, Real.norm_of_nonneg h1mθ_pos.le]
        have hx_le : ‖x‖ ≤ Convex.radialFun (K : Set E) u :=
          (Convex.mem_iff_norm_le_radialFun K.isCompact (K.convex.starConvex h0K) hx0).mp hx
        have hdiff := hrad u hu
        rw [Real.dist_eq] at hdiff
        have hK_ge : minRadial K ≤ Convex.radialFun (K : Set E) u := minRadial_le_radialFun K hu
        have hrad_ge : (1 - θ) * Convex.radialFun (K : Set E) u ≤
            Convex.radialFun (L i : Set E) u := by
          linarith [(abs_lt.mp hdiff).2, mul_le_mul_of_nonneg_left hK_ge hθ_pos.le]
        exact (mul_le_mul_of_nonneg_left hx_le h1mθ_pos.le).trans hrad_ge
    have hsub_hi : (L i : Set E) ⊆ (1 + θ) • (K : Set E) := by
      intro x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, h0K, smul_zero _⟩
      · refine ⟨(1 + θ)⁻¹ • x, ?_, smul_inv_smul₀ h1pθ_pos.ne' x⟩
        have hwx0 : (1 + θ)⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero h1pθ_pos.ne') hx0
        let u : E := ‖x‖⁻¹ • x
        have hu : u ∈ sphere (0 : E) 1 := unit_smul_mem_sphere hx0
        have hu_eq : ‖(1 + θ)⁻¹ • x‖⁻¹ • ((1 + θ)⁻¹ • x) = u := by
          dsimp [u]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1pθ_pos.le), mul_inv, inv_inv,
            smul_smul, mul_comm (1 + θ) ‖x‖⁻¹, mul_assoc, mul_inv_cancel₀ h1pθ_pos.ne', mul_one]
        rw [Convex.mem_iff_norm_le_radialFun K.isCompact (K.convex.starConvex h0K) hwx0,
          hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1pθ_pos.le),
          inv_mul_le_iff₀ h1pθ_pos]
        have hx_le : ‖x‖ ≤ Convex.radialFun (L i : Set E) u :=
          (Convex.mem_iff_norm_le_radialFun (L i).isCompact ((L i).convex.starConvex h0Li) hx0).mp
            hx
        have hdiff := hrad u hu
        rw [Real.dist_eq] at hdiff
        have hK_ge : minRadial K ≤ Convex.radialFun (K : Set E) u := minRadial_le_radialFun K hu
        linarith [(abs_lt.mp hdiff).1, mul_le_mul_of_nonneg_left hK_ge hθ_pos.le]
    have hvol_smul : ∀ {c : ℝ}, 0 ≤ c → volume.real (c • (K : Set E)) = c ^ n * V :=
      fun {c} hc ↦ by
        rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hc _), ← measureReal_def]
    have hle_lo : (1 - θ) ^ n * V ≤ volume.real (L i : Set E) := by
      rw [← hvol_smul h1mθ_pos.le]
      exact measureReal_mono hsub_lo (L i).isCompact.measure_lt_top.ne
    have hle_hi : volume.real (L i : Set E) ≤ (1 + θ) ^ n * V := by
      rw [← hvol_smul h1pθ_pos.le]
      exact measureReal_mono hsub_hi (K.isCompact.smul (1 + θ)).measure_lt_top.ne
    have hθ_η₁ : dist θ 0 < η₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁)
    have hθ_η₂ : dist θ 0 < η₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη₂)
    have hlo' := hlo hθ_η₁; rw [Real.dist_eq] at hlo'
    have hhi' := hhi hθ_η₂; rw [Real.dist_eq] at hhi'
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hlo').1], by linarith [(abs_lt.mp hhi').2]⟩

/-- **Hausdorff Continuity of Mahler Volume**: if $0 \in \mathrm{int}(K)$,
$0 \in \mathrm{int}(L_i)$ for all $i$, and $L_i \to K$ in the Hausdorff metric, then
$\mathcal{M}(L_i) \to \mathcal{M}(K)$. -/
theorem tendsto_mahlerVolume_of_tendsto [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} {L : ι → ConvexBody E} {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hLi : ∀ i, (0 : E) ∈ interior (L i : Set E))
    (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun i ↦ (L i).mahlerVolume (hLi i)) l (𝓝 (K.mahlerVolume hK)) := by
  simp_rw [mahlerVolume_def]
  exact (tendsto_volume_real_of_tendsto hK hL).mul
    (tendsto_volume_real_of_tendsto (K.zero_mem_interior_polarBody hK)
      (tendsto_polarBody_of_tendsto hK hLi hL))

/-- Continuity of `ConvexBody.mahlerVolume` on the open subspace
`{K : ConvexBody E // (0 : E) ∈ interior (K : Set E)}`. -/
theorem continuous_mahlerVolume_subtype [MeasurableSpace E] [BorelSpace E] :
    Continuous (fun K : {K : ConvexBody E // (0 : E) ∈ interior (K : Set E)} ↦
      K.1.mahlerVolume K.2) :=
  continuous_iff_continuousAt.mpr fun K ↦
    tendsto_mahlerVolume_of_tendsto K.2 (fun L ↦ L.2) continuous_subtype_val.continuousAt

end HausdorffContinuity

/-! ### 4. Full $\mathrm{GL}$-invariance of Mahler volume & symmetric polytope approximation -/

section LinearInvariance

/-- Applying a continuous linear equivalence $T \colon E \simeq_L F$ between real normed spaces
preserves $0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_map_continuousLinearEquiv' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃L[ℝ] F) {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : F) ∈ interior (K.map T.toContinuousLinearMap : Set F) := by
  rw [coe_map]
  change (0 : F) ∈ interior (T.toHomeomorph '' (K : Set E))
  rw [← T.toHomeomorph.image_interior]
  exact ⟨0, hK, map_zero T⟩

/-- Equivariance of `ConvexBody.polarBody` under continuous linear equivalences
$T \colon E \simeq_L F$ between complete real inner product spaces:
$(T(K))^\circ = (T^{-1})^*(K^\circ)$. -/
@[simp, grind =]
theorem polarBody_map_continuousLinearEquiv' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E ≃L[ℝ] F) (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearMap).polarBody
        (zero_mem_interior_map_continuousLinearEquiv' T hK) =
      (K.polarBody hK).map T.symm.toContinuousLinearMap.adjoint := by
  apply ConvexBody.ext
  rw [coe_polarBody, coe_map, coe_map, coe_polarBody]
  exact PaperLib.Convex.oneSidedPolar_image_continuousLinearEquiv T (K : Set E)

/-- Applying a linear equivalence $T \colon E \simeq_{\mathbb{R}} F$ from a finite-dimensional
real normed space preserves $0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_map_linearEquiv' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃ₗ[ℝ] F) {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    have : FiniteDimensional ℝ F := Module.Finite.equiv T
    (0 : F) ∈ interior (K.map T.toContinuousLinearEquiv.toContinuousLinearMap : Set F) := by
  let _ : FiniteDimensional ℝ F := Module.Finite.equiv T
  exact zero_mem_interior_map_continuousLinearEquiv' T.toContinuousLinearEquiv hK

private lemma mahlerVolume_map_continuousLinearEquiv_self {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (A : E ≃L[ℝ] E) (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map A.toContinuousLinearMap).mahlerVolume
        (PaperLib.ConvexBody.zero_mem_interior_map_continuousLinearEquiv A hK) =
      K.mahlerVolume hK := by
  have hdet_adj : ∀ f : E →ₗ[ℝ] E, LinearMap.det (LinearMap.adjoint f) = LinearMap.det f :=
    fun f ↦ by
      let b := (stdOrthonormalBasis ℝ E).toBasis
      rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, LinearMap.toMatrix_adjoint,
        Matrix.det_conjTranspose]
      simp
  have hadj_toLin :
      A.symm.toContinuousLinearMap.adjoint.toLinearMap =
        LinearMap.adjoint A.symm.toLinearMap := by
    ext x
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right]
    exact ContinuousLinearMap.adjoint_inner_right A.symm.toContinuousLinearMap y x
  have hdet_prod :
      |LinearMap.det A.toLinearMap| *
        |LinearMap.det A.symm.toContinuousLinearMap.adjoint.toLinearMap| = 1 := by
    rw [hadj_toLin, hdet_adj, ← abs_mul, ← LinearMap.det_comp,
      show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by ext v; simp,
      LinearMap.det_id, abs_one]
  have hvol_map : ∀ (f : E →L[ℝ] E) (S : Set E),
      volume.real (f '' S) = |LinearMap.det f.toLinearMap| * volume.real S := fun f S ↦ by
    rw [measureReal_def, Measure.addHaar_image_continuousLinearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  rw [mahlerVolume_def, PaperLib.ConvexBody.polarBody_map_continuousLinearEquiv A K hK,
    coe_map, coe_map, hvol_map, hvol_map]
  calc (|LinearMap.det A.toLinearMap| * volume.real (K : Set E)) *
        (|LinearMap.det A.symm.toContinuousLinearMap.adjoint.toLinearMap| *
          volume.real (K.polarBody hK : Set E))
      = (|LinearMap.det A.toLinearMap| *
          |LinearMap.det A.symm.toContinuousLinearMap.adjoint.toLinearMap|) *
        (volume.real (K : Set E) * volume.real (K.polarBody hK : Set E)) := by ring
    _ = 1 * K.mahlerVolume hK := by rw [hdet_prod, mahlerVolume_def]
    _ = K.mahlerVolume hK := one_mul _

/-- **Full $\mathrm{GL}$-Invariance of Mahler Volume** (continuous linear equivalence form): for
any continuous linear equivalence $T \colon E \simeq_L F$ between finite-dimensional real inner
product spaces and any convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$,
$\mathcal{M}(T(K)) = \mathcal{M}(K)$. -/
@[simp, grind =]
theorem mahlerVolume_map_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (T : E ≃L[ℝ] F) (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearMap).mahlerVolume
        (zero_mem_interior_map_continuousLinearEquiv' T hK) = K.mahlerVolume hK := by
  have hdim : finrank ℝ F = finrank ℝ E := T.toLinearEquiv.finrank_eq.symm
  let U : E ≃ₗᵢ[ℝ] F :=
    (stdOrthonormalBasis ℝ E).repr.trans
      (((stdOrthonormalBasis ℝ F).reindex (finCongr hdim)).repr.symm)
  let A : E ≃L[ℝ] E := T.trans U.symm.toContinuousLinearEquiv
  have hmap_eq : K.map T.toContinuousLinearMap =
      (K.map A.toContinuousLinearMap).map U.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← map_comp]
    congr 1
    ext x
    simp [A]
  have h0A : (0 : E) ∈ interior (K.map A.toContinuousLinearMap : Set E) :=
    PaperLib.ConvexBody.zero_mem_interior_map_continuousLinearEquiv A hK
  have hcongr : ∀ (B₁ B₂ : ConvexBody F) (_hB : B₁ = B₂) (h₁ : (0 : F) ∈ interior (B₁ : Set F))
      (h₂ : (0 : F) ∈ interior (B₂ : Set F)), B₁.mahlerVolume h₁ = B₂.mahlerVolume h₂ := by
    rintro _ _ rfl _ _; rfl
  rw [hcongr _ _ hmap_eq _
      ((K.map A.toContinuousLinearMap).zero_mem_interior_map_linearIsometryEquiv' U h0A),
    mahlerVolume_map_linearIsometryEquiv U (K.map A.toContinuousLinearMap) h0A,
    mahlerVolume_map_continuousLinearEquiv_self A K hK]

/-- **Full $\mathrm{GL}$-Invariance of Mahler Volume** (linear equivalence form): for any linear
isomorphism $T \colon E \simeq_{\mathbb{R}} F$ between finite-dimensional real inner product spaces
and any convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$,
$\mathcal{M}(T(K)) = \mathcal{M}(K)$. -/
@[grind =]
theorem mahlerVolume_map_linearEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (T : E ≃ₗ[ℝ] F) (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).mahlerVolume
        (zero_mem_interior_map_linearEquiv' T hK) = K.mahlerVolume hK :=
  mahlerVolume_map_continuousLinearEquiv T.toContinuousLinearEquiv K hK

end LinearInvariance

section SymmetricPolytopeApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inscribed Origin-Symmetric Polytope Approximation**: for every origin-symmetric convex body
$K \subseteq E$ with $0 \in \mathrm{int}(K)$ and every $\varepsilon > 0$, there exists an
origin-symmetric convex polytope $P \subseteq K$ containing $0$ in its interior with
$\mathrm{dist}(P, K) < \varepsilon$. -/
theorem exists_isPolytope_isOriginSymmetric_dist_lt (K : ConvexBody E)
    (hsymm : K.IsOriginSymmetric) (hK : (0 : E) ∈ interior (K : Set E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexBody E,
      Convex.IsPolytope (P : Set E) ∧
      P.IsOriginSymmetric ∧
      (0 : E) ∈ interior (P : Set E) ∧
      (P : Set E) ⊆ (K : Set E) ∧
      dist P K < ε := by
  classical
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  let d := finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let Bpos : Finset E := Finset.univ.image fun i : Fin d ↦ r • b i
  let Bneg : Finset E := Finset.univ.image fun i : Fin d ↦ -(r • b i)
  let B : Finset E := insert 0 (Bpos ∪ Bneg)
  obtain ⟨C, hC_cov⟩ := K.isCompact.elim_finite_subcover
    (fun x : (K : Set E) ↦ Metric.ball (x : E) (ε / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hε)⟩)
  let S₀ : Finset E := C.image Subtype.val
  let S : Finset E := B ∪ S₀ ∪ S₀.image Neg.neg
  have hB_sub : (B : Set E) ⊆ (K : Set E) := by
    intro x hx
    simp only [B, Bpos, Bneg, Finset.coe_insert, Finset.coe_union, Finset.coe_image,
      Finset.coe_univ, image_univ, mem_insert_iff, mem_union, mem_range] at hx
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hsymm.zero_mem
    · exact hr_sub (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le,
        b.norm_eq_one, mul_one])
    · exact hr_sub (by rw [mem_closedBall_zero_iff, norm_neg, norm_smul,
        Real.norm_of_nonneg hr_pos.le, b.norm_eq_one, mul_one])
  have hS_sub : (S : Set E) ⊆ (K : Set E) := by
    intro x hx
    simp only [S, S₀, Finset.coe_union, Finset.coe_image, mem_union, mem_image] at hx
    rcases hx with (hxB | ⟨y, -, rfl⟩) | ⟨_, ⟨y, -, rfl⟩, rfl⟩
    · exact hB_sub hxB
    · exact y.2
    · exact hsymm.neg_mem y.2
  have hS_neg : ∀ x ∈ (S : Set E), -x ∈ (S : Set E) := by
    intro x hx
    simp only [S, B, Bpos, Bneg, S₀, Finset.coe_union, Finset.coe_insert, Finset.coe_image,
      Finset.coe_univ, image_univ, mem_union, mem_insert_iff, mem_range, mem_image] at hx ⊢
    rcases hx with ((rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · left; left; left; exact neg_zero
    · left; left; right; right; exact ⟨i, rfl⟩
    · left; left; right; left; exact ⟨i, (neg_neg _).symm⟩
    · right; exact ⟨y, ⟨y, hy, rfl⟩, rfl⟩
    · left; right; exact ⟨y, hy, (neg_neg _).symm⟩
  let P : ConvexBody E :=
    ⟨convexHull ℝ (S : Set E), convex_convexHull ℝ _, S.finite_toSet.isCompact_convexHull ℝ,
      ⟨0, subset_convexHull ℝ (S : Set E) (by simp [S, B])⟩⟩
  have hP_poly : Convex.IsPolytope (P : Set E) := ⟨S, rfl⟩
  have hP_sub : (P : Set E) ⊆ (K : Set E) := convexHull_min hS_sub K.convex
  have hP_symm : P.IsOriginSymmetric := isOriginSymmetric_iff.mpr fun x hx ↦ by
    have hneg_conv : Convex ℝ {z : E | -z ∈ convexHull ℝ (S : Set E)} :=
      fun z₁ hz₁ z₂ hz₂ a c ha hc hac ↦ by
        change -(a • z₁ + c • z₂) ∈ convexHull ℝ (S : Set E)
        rw [neg_add, ← smul_neg, ← smul_neg]
        exact (convex_convexHull ℝ (S : Set E)) hz₁ hz₂ ha hc hac
    exact convexHull_min
      (fun y hy ↦ show -y ∈ convexHull ℝ (S : Set E) from
        subset_convexHull ℝ (S : Set E) (hS_neg y hy))
      hneg_conv hx
  have hP_int : (0 : E) ∈ interior (P : Set E) := by
    let δ : ℝ := r / ((d : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
    refine mem_interior.mpr ⟨Metric.ball 0 δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    let s : Fin d → E := fun i ↦ if 0 ≤ ⟪b i, x⟫ then r • b i else -(r • b i)
    let w : Fin d → ℝ := fun i ↦ |⟪b i, x⟫| / r
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (abs_nonneg _) hr_pos.le
    have hw_lt : ∀ i, w i < 1 / ((d : ℝ) + 1) := fun i ↦ by
      dsimp [w]
      rw [div_lt_div_iff₀ hr_pos (by positivity)]
      have hcs : |⟪b i, x⟫| ≤ ‖x‖ :=
        (abs_real_inner_le_norm (b i) x).trans_eq (by rw [b.norm_eq_one, one_mul])
      have hx' : ‖x‖ * ((d : ℝ) + 1) < r := (lt_div_iff₀ (by positivity)).mp hx
      have hcs' : |⟪b i, x⟫| * ((d : ℝ) + 1) ≤ ‖x‖ * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hcs (by positivity)
      linarith
    have hsum_le : ∑ i : Fin d, w i ≤ 1 := by
      calc ∑ i : Fin d, w i
          ≤ ∑ _ : Fin d, (1 / ((d : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ (hw_lt i).le
        _ = (d : ℝ) / ((d : ℝ) + 1) := by simp [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    let ι := Option (Fin d)
    let pts : ι → E := Option.elim' 0 s
    let wts : ι → ℝ := Option.elim' (1 - ∑ i : Fin d, w i) w
    have hpts_mem : ∀ j : ι, pts j ∈ (S : Set E) := by
      rintro (_ | i)
      · simp [pts, S, B]
      · dsimp [pts, s]
        split_ifs
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
    have hwts_nn : ∀ j : ι, 0 ≤ wts j := by
      rintro (_ | i)
      · exact sub_nonneg.mpr hsum_le
      · exact hw_nn i
    have hwts_sum : ∑ j : ι, wts j = 1 := by
      rw [Fintype.sum_option]
      dsimp [wts]
      ring
    have hcomb : ∑ j : ι, wts j • pts j = x := by
      rw [Fintype.sum_option]
      dsimp [wts, pts]
      rw [smul_zero, zero_add, ← b.sum_repr' x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w, s]
      split_ifs with h
      · rw [abs_of_nonneg h, smul_smul, div_mul_cancel₀ _ hr_pos.ne']
      · rw [abs_of_neg (not_le.mp h), smul_neg, smul_smul, neg_div, neg_mul,
          div_mul_cancel₀ _ hr_pos.ne', neg_smul, neg_neg]
    rw [← hcomb]
    exact (convex_convexHull ℝ (S : Set E)).sum_mem
      (fun j _ ↦ hwts_nn j) hwts_sum (fun j _ ↦ subset_convexHull ℝ _ (hpts_mem j))
  have hdist : dist P K < ε := by
    have hle : dist P K ≤ ε / 2 := by
      rw [← hausdorffDist_coe]
      refine hausdorffDist_le_of_mem_dist (half_pos hε).le
        (fun x hx ↦ ⟨x, hP_sub hx, by simp [(half_pos hε).le]⟩) (fun y hy ↦ ?_)
      have hy_cov := hC_cov hy
      rw [mem_iUnion₂] at hy_cov
      obtain ⟨z, hzC, hyz⟩ := hy_cov
      refine ⟨(z : E), subset_convexHull ℝ (S : Set E) ?_, (Metric.mem_ball.mp hyz).le⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem Subtype.val hzC)))
    exact hle.trans_lt (half_lt_self hε)
  exact ⟨P, hP_poly, hP_symm, hP_int, hP_sub, hdist⟩

/-- Sequential corollary of `exists_isPolytope_isOriginSymmetric_dist_lt`: every origin-symmetric
convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$ is the Hausdorff limit of a sequence of
inscribed origin-symmetric convex polytopes containing $0$ in their interior. -/
theorem exists_seq_isPolytope_isOriginSymmetric_tendsto (K : ConvexBody E)
    (hsymm : K.IsOriginSymmetric) (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ P : ℕ → ConvexBody E,
      (∀ m, Convex.IsPolytope (P m : Set E)) ∧
      (∀ m, (P m).IsOriginSymmetric) ∧
      (∀ m, (0 : E) ∈ interior (P m : Set E)) ∧
      (∀ m, (P m : Set E) ⊆ (K : Set E)) ∧
      Tendsto P atTop (𝓝 K) := by
  have hex : ∀ m : ℕ, ∃ Q : ConvexBody E,
      Convex.IsPolytope (Q : Set E) ∧ Q.IsOriginSymmetric ∧
        (0 : E) ∈ interior (Q : Set E) ∧ (Q : Set E) ⊆ (K : Set E) ∧
        dist Q K < ((m : ℝ) + 1)⁻¹ :=
    fun m ↦ exists_isPolytope_isOriginSymmetric_dist_lt K hsymm hK (by positivity)
  choose P hpoly hPsymm hPint hPsub hPdist using hex
  refine ⟨P, hpoly, hPsymm, hPint, hPsub, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hN
  refine ⟨N, fun m hm ↦ (hPdist m).trans ?_⟩
  have hle : ((N : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
  exact (inv_anti₀ (by positivity) hle).trans_lt hN

end SymmetricPolytopeApprox

/-! ### 5. Non-vacuity & benchmark witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarBenchmarks

private noncomputable def planarShearLinearEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![2 * x 0 + x 1, x 1]
  invFun y := WithLp.toLp 2 ![(y 0 - y 1) / 2, y 1]
  map_add' x y := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  map_smul' c x := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i
    · simp; ring
    · simp

/-- Anisotropic planar shear equivalence $(x_0, x_1) \mapsto (2 x_0 + x_1, x_1)$ on
`EuclideanSpace ℝ (Fin 2)` ($\det = 2 \neq \pm 1$), mapping the unit square $Q_2$ to a
non-rectangular, non-rhombic parallelogram. -/
noncomputable def planarShearEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarShearLinearEquiv.toContinuousLinearEquiv

/-- Definitional unfolding of `PaperLib.ConvexBody.planarShearEquiv` on vectors. -/
theorem planarShearEquiv_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearEquiv x = WithLp.toLp 2 ![2 * x 0 + x 1, x 1] := (rfl)

/-- First coordinate of `PaperLib.ConvexBody.planarShearEquiv`. -/
@[simp, grind =]
theorem planarShearEquiv_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearEquiv x 0 = 2 * x 0 + x 1 := (rfl)

/-- Second coordinate of `PaperLib.ConvexBody.planarShearEquiv`. -/
@[simp, grind =]
theorem planarShearEquiv_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearEquiv x 1 = x 1 := (rfl)

/-- First coordinate of `PaperLib.ConvexBody.planarShearEquiv.symm`. -/
@[simp, grind =]
theorem planarShearEquiv_symm_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    planarShearEquiv.symm y 0 = (y 0 - y 1) / 2 := (rfl)

/-- Second coordinate of `PaperLib.ConvexBody.planarShearEquiv.symm`. -/
@[simp, grind =]
theorem planarShearEquiv_symm_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    planarShearEquiv.symm y 1 = y 1 := (rfl)

/-- Benchmark witness for $\mathrm{GL}_2(\mathbb{R})$-invariance: the anisotropic sheared
parallelogram `planarShearEquiv(Q₂)` in `EuclideanSpace ℝ (Fin 2)` has exact Mahler volume `8`. -/
theorem mahlerVolume_map_planarShearEquiv_euclideanUnitCube_two :
    ((euclideanUnitCube 2).map planarShearEquiv.toContinuousLinearMap).mahlerVolume
        (zero_mem_interior_map_continuousLinearEquiv' planarShearEquiv
          (zero_mem_interior_euclideanUnitCube 2)) = 8 := by
  rw [mahlerVolume_map_continuousLinearEquiv planarShearEquiv (euclideanUnitCube 2)
    (zero_mem_interior_euclideanUnitCube 2), mahlerVolume_euclideanUnitCube]
  norm_num [Nat.factorial]

/-- Exact minimum spherical radius of the planar unit cube $Q_2 = [-1, 1]^2$:
$r_0(Q_2) = 1$. -/
@[simp, grind =]
theorem minRadial_euclideanUnitCube_two :
    minRadial (euclideanUnitCube 2) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [e₀, PiLp.norm_single]
  refine le_antisymm ?_ ?_
  · refine (minRadial_le_radialFun (euclideanUnitCube 2) he₀).trans ?_
    rw [Convex.radialFun_def]
    refine csSup_le ⟨0, le_rfl, by simp⟩ ?_
    rintro c ⟨hc, hc_mem⟩
    have h0 := (mem_euclideanUnitCube.mp hc_mem) 0
    simpa [e₀, abs_of_nonneg hc] using h0
  · refine le_csInf ⟨_, e₀, he₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hu_mem : (1 : ℝ) • u ∈ (euclideanUnitCube 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [one_smul, coe_euclideanUnitCube, mem_ofPred_eq]
      intro i
      calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := PiLp.norm_apply_le u i
        _ = 1 := hu_norm
    exact le_csSup
      (Convex.bddAbove_radialSet (euclideanUnitCube 2).isCompact (ne_zero_of_mem_sphere_one hu))
      ⟨zero_le_one, hu_mem⟩

/-- Exact maximum spherical radius of the planar unit cube $Q_2 = [-1, 1]^2$:
$r_1(Q_2) = \sqrt{2}$. -/
@[simp, grind =]
theorem maxRadial_euclideanUnitCube_two :
    maxRadial (euclideanUnitCube 2) = Real.sqrt 2 := by
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hd_sph : d ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    dsimp [d]
    have hsq : |(Real.sqrt 2)⁻¹| ^ 2 + |(Real.sqrt 2)⁻¹| ^ 2 = 1 := by
      rw [abs_of_pos (inv_pos.mpr hsqrt_pos), inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    rw [hsq, Real.sqrt_one]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, d, hd_sph, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hmem : Convex.radialFun (euclideanUnitCube 2 : Set _) u • u ∈
        (euclideanUnitCube 2 : Set _) :=
      Convex.radialFun_smul_mem (euclideanUnitCube 2).isCompact
        (interior_subset (zero_mem_interior_euclideanUnitCube 2)) (ne_zero_of_mem_sphere_one hu)
    have h0 := (mem_euclideanUnitCube.mp hmem) 0
    have h1 := (mem_euclideanUnitCube.mp hmem) 1
    have hnorm_sq : ‖Convex.radialFun (euclideanUnitCube 2 : Set _) u • u‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0sq : (Convex.radialFun (euclideanUnitCube 2 : Set _) u • u) 0 ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp h0]
      have h1sq : (Convex.radialFun (euclideanUnitCube 2 : Set _) u • u) 1 ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp h1]
      linarith
    have hnorm_le : ‖Convex.radialFun (euclideanUnitCube 2 : Set _) u • u‖ ≤ Real.sqrt 2 :=
      Real.le_sqrt_of_sq_le hnorm_sq
    rwa [norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ u),
      mem_sphere_zero_iff_norm.mp hu, mul_one] at hnorm_le
  · refine le_trans ?_ (radialFun_le_maxRadial (euclideanUnitCube 2) hd_sph)
    have hd_mem : Real.sqrt 2 • d ∈ (euclideanUnitCube 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_euclideanUnitCube, mem_ofPred_eq]
      intro i
      fin_cases i <;> simp [d]
    exact le_csSup
      (Convex.bddAbove_radialSet (euclideanUnitCube 2).isCompact (ne_zero_of_mem_sphere_one hd_sph))
      ⟨hsqrt_pos.le, hd_mem⟩

/-- Strict spherical anisotropy witness on $Q_2 = [-1, 1]^2$:
$r_0(Q_2) = 1 < \sqrt{2} = r_1(Q_2)$. -/
theorem minRadial_lt_maxRadial_euclideanUnitCube_two :
    minRadial (euclideanUnitCube 2) < maxRadial (euclideanUnitCube 2) := by
  rw [minRadial_euclideanUnitCube_two, maxRadial_euclideanUnitCube_two]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

end PlanarBenchmarks

end PaperLib.ConvexBody
