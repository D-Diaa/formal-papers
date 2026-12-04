module

public import PaperLib.GroupTheory.GeometricGroupTheory.HyperbolicStraightening.SphereFlower

/-!
# Stage-2 Smeared Hat Kernels and Raw Straightened Rational Bicombings

This module constructs the Stage-2 ball-smeared transition kernel `SimpleGraph.hatStepKernel`, the
elementary step $1$-chain `SimpleGraph.hatStepChain`, and the fuel-stabilized raw straightened
rational bicombing `SimpleGraph.rawStraighten` on locally finite connected Gromov hyperbolic simple
graphs `X : SimpleGraph V`. We establish radial progress, $3 L_1$ geodesic-tube and index
monotonicity, geodesic-step Doeblin lower bounds, exponential left-basepoint contraction, `(GSB1)`,
`(GSB3)`, linear $\ell^1$ bounds, and uniform geodesic-neighborhood support containment.

## Main declarations

- `SimpleGraph.hatStepKernel`, `SimpleGraph.hatStepKernel_nonneg`,
  `SimpleGraph.zeroChainAugmentation_hatStepKernel`, `SimpleGraph.zeroChainL1Norm_hatStepKernel`,
  `SimpleGraph.Iso.mapZeroChain_hatStepKernel`, `SimpleGraph.mem_support_hatStepKernel_bounds`,
  `SimpleGraph.mem_support_hatStepKernel_tube`, `SimpleGraph.inv_le_hatStepKernel_near_getVert`,
  `SimpleGraph.zeroChainL1Norm_hatStepKernel_sub_le`: Stage-2 smeared rational probability kernel,
  strict radial progress, geodesic-tube invariance, geodesic-step lower bound, and exponential
  left-basepoint contraction.
- `SimpleGraph.hatStepChain`, `SimpleGraph.boundary_hatStepChain`,
  `SimpleGraph.l1Norm_hatStepChain_le`, `SimpleGraph.mapIso_hatStepChain`: one-step rational
  $1$-chain, boundary identity, $\ell^1$ bound, and automorphism equivariance.
- `SimpleGraph.rawStraighten`, `SimpleGraph.rawStraighten_of_lt`, `SimpleGraph.rawStraighten_of_ge`,
  `SimpleGraph.rawStraighten_self`, `SimpleGraph.isRatBicombing_rawStraighten`,
  `SimpleGraph.isEquivariantBicombing_rawStraighten`, `SimpleGraph.l1Norm_rawStraighten_le`,
  `SimpleGraph.unorientedSupport_rawStraighten_subset_edgeNbhd`: raw straightened rational
  bicombing, unfolding equations, `(GSB1)`, `(GSB3)`, linear $\ell^1$ bound, and support tube.
-/

public section

namespace SimpleGraph

/-! ### 1. Stage-2 Ball-Smeared Hat Kernel `hatStepKernel` and Step Chain `hatStepChain` -/

section HatStepKernel

variable {V : Type*}

/-- Stage-2 ball-smeared transition kernel `hatStepKernel X δ a u`: pushes the inner Stage-1
distribution `sphereFlow X δ 10 u a` forward along uniform distributions on closed vertex balls of
radius `2 * (30 * δ)`. -/
noncomputable def hatStepKernel (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (a u : V) : V →₀ ℚ :=
  pushZeroChain (fun w ↦ unifZeroChain (closedVertBall X (2 * (30 * δ)) w))
    (sphereFlow X δ 10 u a)

lemma hatStepKernel_def (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (a u : V) :
    hatStepKernel X δ a u =
      pushZeroChain (fun w ↦ unifZeroChain (closedVertBall X (2 * (30 * δ)) w))
        (sphereFlow X δ 10 u a) := by rfl

@[simp] theorem Iso.mapZeroChain_hatStepKernel {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] (f : X ≃g X) (δ : ℕ) (a u : V) :
    f.mapZeroChain (hatStepKernel X δ a u) = hatStepKernel X δ (f a) (f u) := by
  rw [hatStepKernel_def, hatStepKernel_def]
  rw [Iso.mapZeroChain_pushZeroChain f f
    (fun w ↦ unifZeroChain (closedVertBall X (2 * (30 * δ)) w))
    (fun w ↦ unifZeroChain (closedVertBall X (2 * (30 * δ)) w))
    (sphereFlow X δ 10 u a)]
  · rw [Iso.mapZeroChain_sphereFlow]
  · intro w _
    rw [Iso.mapZeroChain_unifZeroChain, Iso.map_closedVertBall]

/-- Nonnegativity of `hatStepKernel X δ a u` when `10 * (30 * δ) ≤ X.dist a u`. -/
theorem hatStepKernel_nonneg {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {a u : V} (hau : 10 * (30 * δ) ≤ X.dist a u) (z : V) :
    0 ≤ hatStepKernel X δ a u z := by
  have hua : 10 * (30 * δ) ≤ X.dist u a := by
    rwa [SimpleGraph.dist_comm]
  rw [hatStepKernel_def]
  exact pushZeroChain_nonneg (fun w _ ↦ sphereFlow_nonneg hδ hGrom hua w)
    (fun _ _ _ ↦ unifZeroChain_nonneg _ _) z

/-- Unit augmentation of `hatStepKernel X δ a u` when `10 * (30 * δ) ≤ X.dist a u`. -/
theorem zeroChainAugmentation_hatStepKernel {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {a u : V} (hau : 10 * (30 * δ) ≤ X.dist a u) :
    zeroChainAugmentation (hatStepKernel X δ a u) = 1 := by
  have hua : 10 * (30 * δ) ≤ X.dist u a := by
    rwa [SimpleGraph.dist_comm]
  rw [hatStepKernel_def, zeroChainAugmentation_pushZeroChain]
  · exact zeroChainAugmentation_sphereFlow hδ hGrom hua
  · intro w _
    exact zeroChainAugmentation_unifZeroChain (closedVertBall_nonempty X (2 * (30 * δ)) w)

/-- Unit $\ell^1$ norm of `hatStepKernel X δ a u` when `10 * (30 * δ) ≤ X.dist a u`. -/
theorem zeroChainL1Norm_hatStepKernel {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {a u : V} (hau : 10 * (30 * δ) ≤ X.dist a u) :
    zeroChainL1Norm (hatStepKernel X δ a u) = 1 := by
  rw [zeroChainL1Norm_eq_augmentation_of_nonneg (hatStepKernel_nonneg hδ hGrom hau),
    zeroChainAugmentation_hatStepKernel hδ hGrom hau, Rat.cast_one]

/-- Radial progress and step-length bounds for `z ∈ (hatStepKernel X δ a u).support`. -/
theorem mem_support_hatStepKernel_bounds {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {a u z : V} (hau : 20 * (30 * δ) ≤ X.dist a u)
    (hz : z ∈ (hatStepKernel X δ a u).support) :
    X.dist u z ≤ 12 * (30 * δ) ∧
      X.dist a u - 12 * (30 * δ) ≤ X.dist a z ∧
      X.dist a z ≤ X.dist a u - 7 * (30 * δ) := by
  have hua : 10 * (30 * δ) ≤ X.dist u a := by
    rw [SimpleGraph.dist_comm]
    omega
  rw [hatStepKernel_def] at hz
  obtain ⟨w, hw_sf, hz_ball⟩ := mem_support_pushZeroChain_imp hz
  have hdwz : X.dist w z ≤ 2 * (30 * δ) :=
    mem_closedVertBall_iff.mp (support_unifZeroChain_subset _ hz_ball)
  obtain ⟨hduw, hqw⟩ := mem_support_sphereFlow_dist_and_slice hδ hGrom hua hw_sf
  obtain ⟨qa, hqa⟩ := sphereSlice_nonempty X hua
  have hd_qaw : X.dist qa w ≤ 8 * δ := hqw qa hqa
  obtain ⟨hd_uqa, hgeo_qa⟩ := mem_sphereSlice_iff.mp hqa
  rw [X.mem_geodesicInterval_iff, SimpleGraph.dist_comm (u := qa) (v := a),
    SimpleGraph.dist_comm (u := u) (v := a)] at hgeo_qa
  have htri_uz := hconn.out.dist_triangle (u := u) (v := w) (w := z)
  have htri_az₁ := hconn.out.dist_triangle (u := a) (v := qa) (w := z)
  have htri_qaz := hconn.out.dist_triangle (u := qa) (v := w) (w := z)
  have htri_au := hconn.out.dist_triangle (u := a) (v := z) (w := u)
  rw [SimpleGraph.dist_comm (u := z) (v := u)] at htri_au
  exact ⟨by omega, by omega, by omega⟩

/-- Geodesic-tube and index-monotonicity invariance for `hatStepKernel`: if `u` lies within
`3 * (30 * δ)` of `γ.getVert i₀` along a geodesic walk `γ : X.Walk a b`, then every
`z ∈ (hatStepKernel X δ a u).support` lies within `3 * (30 * δ)` of `γ.getVert i₁` for some
`i₁ ≤ i₀`. -/
theorem mem_support_hatStepKernel_tube {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) {a b u z : V} {γ : X.Walk a b} (hγ : γ.IsGeodesic)
    {i₀ : ℕ} (hi₀ : i₀ ≤ γ.length) (hu_tube : X.dist u (γ.getVert i₀) ≤ 3 * (30 * δ))
    (hau : 20 * (30 * δ) ≤ X.dist a u) (hz : z ∈ (hatStepKernel X δ a u).support) :
    ∃ i₁ ≤ i₀, X.dist z (γ.getVert i₁) ≤ 3 * (30 * δ) := by
  have hua : 10 * (30 * δ) ≤ X.dist u a := by
    rw [SimpleGraph.dist_comm]
    omega
  rw [hatStepKernel_def] at hz
  obtain ⟨w, hw_sf, hz_ball⟩ := mem_support_pushZeroChain_imp hz
  have hdwz : X.dist w z ≤ 2 * (30 * δ) :=
    mem_closedVertBall_iff.mp (support_unifZeroChain_subset _ hz_ball)
  obtain ⟨-, hqw⟩ := mem_support_sphereFlow_dist_and_slice hδ hGrom hua hw_sf
  let γua := hconn.out.geodesicWalk u a
  have hlen_ua : 10 * (30 * δ) ≤ γua.length := by
    rwa [hconn.out.geodesicWalk_length]
  let qa := γua.getVert (10 * (30 * δ))
  have hd_uqa : X.dist u qa = 10 * (30 * δ) := by
    simpa using (hconn.out.isGeodesic_geodesicWalk u a).dist_getVert (Nat.zero_le _) hlen_ua
  have hqa_slice : qa ∈ sphereSlice X (10 * (30 * δ)) u a :=
    mem_sphereSlice_iff.mpr ⟨hd_uqa,
      mem_geodesicInterval_of_mem_support_of_length_eq_dist
        (hconn.out.geodesicWalk_length u a) (γua.getVert_mem_support _)⟩
  have hd_qaw : X.dist qa w ≤ 8 * δ := hqw qa hqa_slice
  let p₀ := γ.getVert i₀
  let γ₀ : X.Walk a p₀ := γ.take i₀
  have hγ₀_geo : γ₀.IsGeodesic := hγ.subwalk (γ.isSubwalk_take i₀)
  have hqa_rev : qa ∈ γua.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact γua.getVert_mem_support _
  obtain ⟨v, hv_or, hdv⟩ := hrips.2 (hconn.out.isGeodesic_geodesicWalk u a).reverse
    hγ₀_geo (hconn.out.isGeodesic_geodesicWalk p₀ u) qa hqa_rev
  rcases hv_or with hv_γ₀ | hv_p₀u
  · obtain ⟨i₁, rfl, hi₁_len⟩ := Walk.mem_support_iff_exists_getVert.mp hv_γ₀
    have hi₁_le_i₀ : i₁ ≤ i₀ := by
      dsimp only [γ₀] at hi₁_len
      rw [Walk.take_length] at hi₁_len
      omega
    dsimp only [γ₀] at hdv
    rw [Walk.take_getVert, min_eq_right hi₁_le_i₀] at hdv
    refine ⟨i₁, hi₁_le_i₀, ?_⟩
    have ht1 := hconn.out.dist_triangle (u := z) (v := w) (w := γ.getVert i₁)
    have ht2 := hconn.out.dist_triangle (u := w) (v := qa) (w := γ.getVert i₁)
    rw [SimpleGraph.dist_comm (u := z) (v := w)] at ht1
    rw [SimpleGraph.dist_comm (u := w) (v := qa)] at ht2
    omega
  · have hv_int := mem_geodesicInterval_of_mem_support_of_length_eq_dist
      (hconn.out.geodesicWalk_length p₀ u) hv_p₀u
    rw [X.mem_geodesicInterval_iff, SimpleGraph.dist_comm (u := p₀) (v := u)] at hv_int
    have htri := hconn.out.dist_triangle (u := u) (v := v) (w := qa)
    rw [SimpleGraph.dist_comm (u := u) (v := v), SimpleGraph.dist_comm (u := v) (v := qa)] at htri
    dsimp only [p₀] at hv_int
    omega

/-- Point-mass lower bound `(M₂ : ℚ)⁻¹ ≤ hatStepKernel X δ a u z*` for any vertex `z*` within
`2 * δ` of `γ.getVert (X.dist a u - s)` (`9 * (30 * δ) ≤ s ≤ 11 * (30 * δ)`) along a geodesic walk
`γ : X.Walk a u`. -/
theorem inv_le_hatStepKernel_near_getVert {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ M₂ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hM₂ : ∀ x : V, (closedVertBall X (2 * (30 * δ)) x).card ≤ M₂)
    {a u z_star : V} (hau : 20 * (30 * δ) ≤ X.dist a u)
    {γ : X.Walk a u} (hγ : γ.IsGeodesic) {s : ℕ}
    (hs_lo : 9 * (30 * δ) ≤ s) (hs_hi : s ≤ 11 * (30 * δ))
    (hz_star : X.dist (γ.getVert (X.dist a u - s)) z_star ≤ 2 * δ) :
    (M₂ : ℚ)⁻¹ ≤ hatStepKernel X δ a u z_star := by
  have hua : 10 * (30 * δ) ≤ X.dist u a := by
    rw [SimpleGraph.dist_comm]
    omega
  have hγ_len : γ.length = X.dist a u := hγ
  let idx₁₀ : ℕ := X.dist a u - 10 * (30 * δ)
  let qa := γ.getVert idx₁₀
  have hidx₁₀_le : idx₁₀ ≤ γ.length := by
    rw [hγ_len]
    omega
  have hd_uqa : X.dist u qa = 10 * (30 * δ) := by
    rw [SimpleGraph.dist_comm]
    have hd := hγ.dist_getVert hidx₁₀_le le_rfl
    rw [Walk.getVert_length, hγ_len] at hd
    dsimp only [qa, idx₁₀] at hd ⊢
    omega
  have hqa_slice : qa ∈ sphereSlice X (10 * (30 * δ)) u a := by
    refine mem_sphereSlice_iff.mpr ⟨hd_uqa, ?_⟩
    rw [X.geodesicInterval_comm]
    exact mem_geodesicInterval_of_mem_support_of_length_eq_dist hγ_len (γ.getVert_mem_support idx₁₀)
  let idx_s : ℕ := X.dist a u - s
  let p := γ.getVert idx_s
  have hidx_s_le : idx_s ≤ γ.length := by
    rw [hγ_len]
    omega
  have hd_qap : X.dist qa p ≤ 30 * δ := by
    rcases le_total idx₁₀ idx_s with hle | hle
    · have hd := hγ.dist_getVert hle hidx_s_le
      dsimp only [qa, p, idx₁₀, idx_s] at hd ⊢
      omega
    · rw [SimpleGraph.dist_comm]
      have hd := hγ.dist_getVert hle hidx₁₀_le
      dsimp only [qa, p, idx₁₀, idx_s] at hd ⊢
      omega
  let μ := sphereFlow X δ 10 u a
  let ev : (V →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply z_star
  change (M₂ : ℚ)⁻¹ ≤ ev (hatStepKernel X δ a u)
  rw [hatStepKernel_def, pushZeroChain_apply, map_sum]
  have hterm_ge : ∀ w ∈ μ.support,
      μ w * (M₂ : ℚ)⁻¹ ≤ ev (μ w • unifZeroChain (closedVertBall X (2 * (30 * δ)) w)) := by
    intro w hw
    rw [LinearMap.map_smul, smul_eq_mul]
    have hμ_nn : 0 ≤ μ w := sphereFlow_nonneg hδ hGrom hua w
    obtain ⟨-, hqw⟩ := mem_support_sphereFlow_dist_and_slice hδ hGrom hua hw
    have hd_qaw : X.dist qa w ≤ 8 * δ := hqw qa hqa_slice
    have hdwz : X.dist w z_star ≤ 2 * (30 * δ) := by
      have ht1 := hconn.out.dist_triangle (u := w) (v := qa) (w := z_star)
      have ht2 := hconn.out.dist_triangle (u := qa) (v := p) (w := z_star)
      rw [SimpleGraph.dist_comm (u := w) (v := qa)] at ht1
      dsimp only [p, idx_s] at hd_qap ht2
      omega
    have hz_mem : z_star ∈ closedVertBall X (2 * (30 * δ)) w := mem_closedVertBall_iff.mpr hdwz
    exact mul_le_mul_of_nonneg_left (inv_le_unifZeroChain_of_mem hz_mem (hM₂ w)) hμ_nn
  have hsum_eq : ∑ w ∈ μ.support, μ w * (M₂ : ℚ)⁻¹ = (M₂ : ℚ)⁻¹ := by
    rw [← Finset.sum_mul, ← zeroChainAugmentation_apply,
      zeroChainAugmentation_sphereFlow hδ hGrom hua, one_mul]
  rw [← hsum_eq]
  exact Finset.sum_le_sum hterm_ge

/-- Exponential left-basepoint contraction of `hatStepKernel` inherited from `sphereFlow`. -/
theorem zeroChainL1Norm_hatStepKernel_sub_le {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] {δ M₁ : ℕ} (hδ : 1 ≤ δ) (hM₁_pos : 1 ≤ M₁)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hM₁ : ∀ x : V, (closedVertBall X (8 * δ) x).card ≤ M₁)
    {M : ℕ} (hM : 11 ≤ M) {u a c : V}
    (hua : M * (30 * δ) ≤ X.dist u a) (huc : M * (30 * δ) ≤ X.dist u c)
    (hgp : 2 * (M * (30 * δ)) + X.dist a c ≤ X.dist u a + X.dist u c) :
    zeroChainL1Norm (hatStepKernel X δ a u - hatStepKernel X δ c u) ≤
      2 * (1 - (M₁ : ℝ)⁻¹) ^ (M - 11) := by
  rw [hatStepKernel_def, hatStepKernel_def, ← map_sub]
  have h1 := zeroChainL1Norm_pushZeroChain_le
    (K := fun w ↦ unifZeroChain (closedVertBall X (2 * (30 * δ)) w))
    (μ := sphereFlow X δ 10 u a - sphereFlow X δ 10 u c) (C := 1) fun w _ ↦ by
    rw [zeroChainL1Norm_unifZeroChain (closedVertBall_nonempty X (2 * (30 * δ)) w)]
  rw [one_mul] at h1
  have h2 := zeroChainL1Norm_sphereFlow_sub_le hδ hM₁_pos hGrom hM₁ hM hua huc hgp
  have hexp : M - 1 - 10 = M - 11 := by omega
  rw [hexp] at h2
  exact h1.trans h2

/-- One-step rational $1$-chain `hatStepChain X δ a u` connecting `hatStepKernel X δ a u` to `u`
via `X.geodesicAvgBicombing`. -/
noncomputable def hatStepChain (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (a u : V) : X.RatOneChain :=
  pushOneChain (fun z ↦ X.geodesicAvgBicombing z u) (hatStepKernel X δ a u)

lemma hatStepChain_def (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (a u : V) :
    hatStepChain X δ a u =
      pushOneChain (fun z ↦ X.geodesicAvgBicombing z u) (hatStepKernel X δ a u) := by rfl

private lemma sum_support_smul_single (μ : V →₀ ℚ) :
    ∑ z ∈ μ.support, μ z • Finsupp.single z (1 : ℚ) = μ := by
  classical
  ext v
  let ev : (V →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply v
  change ev (∑ z ∈ μ.support, μ z • Finsupp.single z (1 : ℚ)) = μ v
  rw [map_sum]
  by_cases hv : v ∈ μ.support
  · rw [Finset.sum_eq_single v]
    · simp [ev]
    · intro z _ hzv
      rw [LinearMap.map_smul, smul_eq_mul]
      change μ z * Finsupp.single z 1 v = 0
      rw [Finsupp.single_eq_of_ne hzv.symm, mul_zero]
    · exact fun hnot ↦ (hnot hv).elim
  · rw [Finsupp.notMem_support_iff.mp hv]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hzv : v ≠ z := fun h ↦ hv (h ▸ hz)
    rw [LinearMap.map_smul, smul_eq_mul]
    change μ z * Finsupp.single z 1 v = 0
    rw [Finsupp.single_eq_of_ne hzv, mul_zero]

/-- Boundary formula `∂(hatStepChain X δ a u) = u - hatStepKernel X δ a u` for
`10 * (30 * δ) ≤ X.dist a u`. -/
theorem boundary_hatStepChain {X : SimpleGraph V} [LocallyFinite X] [hconn : Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {a u : V} (hau : 10 * (30 * δ) ≤ X.dist a u) :
    RatOneChain.boundary (hatStepChain X δ a u) =
      Finsupp.single u 1 - hatStepKernel X δ a u := by
  rw [hatStepChain_def, boundary_pushOneChain, pushZeroChain_apply]
  have hrat := hconn.out.isRatBicombing_geodesicAvgBicombing.1
  have hcongr : ∑ z ∈ (hatStepKernel X δ a u).support,
      hatStepKernel X δ a u z • RatOneChain.boundary (X.geodesicAvgBicombing z u) =
      (∑ z ∈ (hatStepKernel X δ a u).support, hatStepKernel X δ a u z • Finsupp.single u 1) -
      (∑ z ∈ (hatStepKernel X δ a u).support, hatStepKernel X δ a u z • Finsupp.single z 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hrat z u, smul_sub]
  rw [hcongr, ← Finset.sum_smul, ← zeroChainAugmentation_apply,
    zeroChainAugmentation_hatStepKernel hδ hGrom hau, one_smul, sum_support_smul_single]

/-- Uniform $\ell^1$ bound `(hatStepChain X δ a u).l1Norm ≤ 12 * (30 * δ)` when
`20 * (30 * δ) ≤ X.dist a u`. -/
theorem l1Norm_hatStepChain_le {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {a u : V} (hau : 20 * (30 * δ) ≤ X.dist a u) :
    (hatStepChain X δ a u).l1Norm ≤ (12 * (30 * δ) : ℝ) := by
  rw [hatStepChain_def]
  have h1 := l1Norm_pushOneChain_le (F := fun z ↦ X.geodesicAvgBicombing z u)
    (μ := hatStepKernel X δ a u) (C := (12 * (30 * δ) : ℝ)) fun z hz ↦ by
    have hdz := (mem_support_hatStepKernel_bounds hδ hGrom hau hz).1
    rw [SimpleGraph.dist_comm] at hdz
    exact (X.l1Norm_geodesicAvgBicombing_le_dist z u).trans (by exact_mod_cast hdz)
  rw [zeroChainL1Norm_hatStepKernel hδ hGrom (by omega), mul_one] at h1
  exact h1

/-- Automorphism equivariance of `SimpleGraph.hatStepChain`. -/
theorem mapIso_hatStepChain {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    (f : X ≃g X) (δ : ℕ) (a u : V) :
    (hatStepChain X δ a u).mapIso f = hatStepChain X δ (f a) (f u) := by
  rw [hatStepChain_def, hatStepChain_def]
  rw [mapIso_pushOneChain f f (fun z ↦ X.geodesicAvgBicombing z u)
    (fun z ↦ X.geodesicAvgBicombing z (f u)) (hatStepKernel X δ a u)]
  · rw [Iso.mapZeroChain_hatStepKernel]
  · intro z _
    have heq := X.isEquivariantBicombing_geodesicAvgBicombing f z u
    rw [RatOneChain.smulChain_def] at heq
    have hiso : X.mulActionIso f = f := by
      ext v
      rfl
    rwa [hiso] at heq

private lemma unorientedSupport_geodesicAvgBicombing_subset {X : SimpleGraph V}
    [LocallyFinite X] [hconn : Fact X.Connected] {r : ℕ} {z u p₀ : V} {A : Set V}
    (hp₀ : p₀ ∈ A) (hpu : X.dist u p₀ ≤ 3 * (30 * r)) (huz : X.dist u z ≤ 12 * (30 * r)) :
    ((X.geodesicAvgBicombing z u).unorientedSupport : Set (Sym2 V)) ⊆
      X.edgeNbhd (20 * (30 * r) + 1) A := by
  intro e he
  obtain ⟨d, rfl, hne⟩ := RatOneChain.mem_unorientedSupport_iff.mp (Finset.mem_coe.mp he)
  have hfin := X.finite_geodesicWalkSet z u
  rw [geodesicAvgBicombing_of_finite hfin, RatOneChain.signedCoeff_smul,
    RatOneChain.signedCoeff_sum] at hne
  obtain ⟨q, hq_mem, hqd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  have hq_len : q.length = X.dist z u := hfin.mem_toFinset.mp hq_mem
  have hedge_in : d.edge ∈ { e' : Sym2 V | e' ∈ q.edges } :=
    RatOneChain.unorientedSupport_walkChain_subset q
      (RatOneChain.dart_edge_mem_unorientedSupport_iff.mpr hqd)
  obtain ⟨hd_edge, w, hw_supp, hdw⟩ := q.edges_subset_edgeNbhd_support le_rfl hedge_in
  have hw_int := mem_geodesicInterval_of_mem_support_of_length_eq_dist hq_len hw_supp
  rw [X.mem_geodesicInterval_iff] at hw_int
  have hwu : X.dist w u ≤ 12 * (30 * r) := by
    rw [SimpleGraph.dist_comm] at huz
    omega
  refine (X.mem_edgeNbhd_iff).mpr ⟨hd_edge, p₀, hp₀, fun v hv ↦ ?_⟩
  have h1 := hdw v hv
  have ht1 := hconn.out.dist_triangle (u := p₀) (v := u) (w := v)
  have ht2 := hconn.out.dist_triangle (u := u) (v := w) (w := v)
  rw [SimpleGraph.dist_comm (u := p₀) (v := u)] at ht1
  rw [SimpleGraph.dist_comm (u := u) (v := w)] at ht2
  omega

end HatStepKernel

/-! ### 2. Fuel-Stabilized Raw Straightened Bicombing `rawStraighten` -/

section RawStraighten

variable {V : Type*}

private noncomputable def rawStraightenFuel (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] (δ : ℕ) (a : V) : ℕ → V → X.RatOneChain
  | 0, u => X.geodesicAvgBicombing a u
  | fuel + 1, u =>
    if X.dist a u < 20 * (30 * δ) then
      X.geodesicAvgBicombing a u
    else
      hatStepChain X δ a u + pushOneChain (rawStraightenFuel X δ a fuel) (hatStepKernel X δ a u)

/-- **Raw Straightened Rational Bicombing** `rawStraighten X δ a u`: evaluates `rawStraightenFuel`
at fuel `X.dist a u`, terminating in at most `X.dist a u / (7 * 30 * δ)` steps. -/
noncomputable def rawStraighten (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (a u : V) : X.RatOneChain :=
  rawStraightenFuel X δ a (X.dist a u) u

private lemma rawStraighten_def (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (a u : V) :
    rawStraighten X δ a u = rawStraightenFuel X δ a (X.dist a u) u := rfl

private lemma rawStraightenFuel_eq_of_ge {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (a : V) :
    ∀ (n : ℕ) (u : V) (fuel : ℕ),
      X.dist a u ≤ n → X.dist a u ≤ fuel →
        rawStraightenFuel X δ a fuel u = rawStraighten X δ a u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u fuel hun huf
    rcases fuel with _ | f'
    · have hd0 : X.dist a u = 0 := Nat.eq_zero_of_le_zero huf
      rw [rawStraighten_def, hd0]
    · by_cases hlt : X.dist a u < 20 * (30 * δ)
      · simp only [rawStraightenFuel, hlt, ↓reduceIte]
        rw [rawStraighten_def]
        rcases hd_cases : X.dist a u with _ | d'
        · rfl
        · simp [rawStraightenFuel, hlt]
      · have hge : 20 * (30 * δ) ≤ X.dist a u := not_lt.mp hlt
        obtain ⟨d', hd'⟩ : ∃ d', X.dist a u = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [rawStraighten_def, hd']
        simp only [rawStraightenFuel, hlt, ↓reduceIte]
        congr 1
        refine pushOneChain_congr fun z hz ↦ ?_
        have hb := (mem_support_hatStepKernel_bounds hδ hGrom hge hz).2.2
        exact (ih (X.dist a z) (by omega) z f' le_rfl (by omega)).trans
          (ih (X.dist a z) (by omega) z d' le_rfl (by omega)).symm

/-- Below distance `20 * (30 * δ)`, `rawStraighten` coincides with `X.geodesicAvgBicombing`. -/
theorem rawStraighten_of_lt {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} {a u : V} (hlt : X.dist a u < 20 * (30 * δ)) :
    rawStraighten X δ a u = X.geodesicAvgBicombing a u := by
  rw [rawStraighten_def]
  rcases hd : X.dist a u with _ | d'
  · rfl
  · simp [rawStraightenFuel, hlt]

/-- At or above distance `20 * (30 * δ)`, `rawStraighten` satisfies the exact one-step fixed-point
equation `hatStepChain X δ a u + pushOneChain (rawStraighten X δ a) (hatStepKernel X δ a u)`. -/
theorem rawStraighten_of_ge {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {a u : V} (hge : 20 * (30 * δ) ≤ X.dist a u) :
    rawStraighten X δ a u =
      hatStepChain X δ a u + pushOneChain (rawStraighten X δ a) (hatStepKernel X δ a u) := by
  have hnot : ¬ (X.dist a u < 20 * (30 * δ)) := not_lt.mpr hge
  obtain ⟨d', hd'⟩ : ∃ d', X.dist a u = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [rawStraighten_def, hd']
  simp only [rawStraightenFuel, hnot, ↓reduceIte]
  congr 1
  refine pushOneChain_congr fun z hz ↦ ?_
  have hb := (mem_support_hatStepKernel_bounds hδ hGrom hge hz).2.2
  exact rawStraightenFuel_eq_of_ge hδ hGrom a (X.dist a z) z d' le_rfl (by omega)

@[simp] theorem rawStraighten_self (X : SimpleGraph V) [LocallyFinite X]
    [hconn : Fact X.Connected] (δ : ℕ) (a : V) :
    rawStraighten X δ a a = 0 := by
  rw [rawStraighten_def, SimpleGraph.dist_self]
  exact hconn.out.isRatBicombing_geodesicAvgBicombing.2 a

/-- `rawStraighten X δ` satisfies `(GSB1)` (`SimpleGraph.IsRatBicombing`). -/
theorem isRatBicombing_rawStraighten {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist) :
    X.IsRatBicombing (rawStraighten X δ) := by
  refine ⟨fun a u ↦ ?_, rawStraighten_self X δ⟩
  have hind : ∀ n : ℕ, ∀ v : V, X.dist a v ≤ n →
      RatOneChain.boundary (rawStraighten X δ a v) =
        Finsupp.single v 1 - Finsupp.single a 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hvn
      by_cases hlt : X.dist a v < 20 * (30 * δ)
      · rw [rawStraighten_of_lt hlt]
        exact hconn.out.isRatBicombing_geodesicAvgBicombing.1 a v
      · have hge : 20 * (30 * δ) ≤ X.dist a v := not_lt.mp hlt
        rw [rawStraighten_of_ge hδ hGrom hge, map_add,
          boundary_hatStepChain hδ hGrom (by omega), boundary_pushOneChain, pushZeroChain_apply]
        have hsum_bd : ∑ z ∈ (hatStepKernel X δ a v).support,
            hatStepKernel X δ a v z • RatOneChain.boundary (rawStraighten X δ a z) =
            hatStepKernel X δ a v - Finsupp.single a 1 := by
          have hcongr : ∑ z ∈ (hatStepKernel X δ a v).support,
              hatStepKernel X δ a v z • RatOneChain.boundary (rawStraighten X δ a z) =
              (∑ z ∈ (hatStepKernel X δ a v).support,
                hatStepKernel X δ a v z • Finsupp.single z 1) -
              (∑ z ∈ (hatStepKernel X δ a v).support,
                hatStepKernel X δ a v z • Finsupp.single a 1) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            have hb := (mem_support_hatStepKernel_bounds hδ hGrom hge hz).2.2
            rw [ih (X.dist a z) (by omega) z le_rfl, smul_sub]
          rw [hcongr, sum_support_smul_single, ← Finset.sum_smul, ← zeroChainAugmentation_apply,
            zeroChainAugmentation_hatStepKernel hδ hGrom (by omega), one_smul]
        rw [hsum_bd]
        abel
  exact hind (X.dist a u) u le_rfl

private lemma mapIso_rawStraightenFuel {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    (f : X ≃g X) (δ : ℕ) (a : V) :
    ∀ (fuel : ℕ) (u : V),
      (rawStraightenFuel X δ a fuel u).mapIso f = rawStraightenFuel X δ (f a) fuel (f u)
  | 0, u => by
    have heq := X.isEquivariantBicombing_geodesicAvgBicombing f a u
    rw [RatOneChain.smulChain_def] at heq
    have hiso : X.mulActionIso f = f := by
      ext v
      rfl
    rwa [hiso] at heq
  | fuel + 1, u => by
    simp only [rawStraightenFuel, f.dist_eq a u]
    by_cases hlt : X.dist a u < 20 * (30 * δ)
    · simp only [hlt, ↓reduceIte]
      exact mapIso_rawStraightenFuel f δ a 0 u
    · simp only [hlt, ↓reduceIte, RatOneChain.mapIso_add, mapIso_hatStepChain]
      congr 1
      rw [mapIso_pushOneChain f f (rawStraightenFuel X δ a fuel)
        (rawStraightenFuel X δ (f a) fuel) (hatStepKernel X δ a u)]
      · rw [Iso.mapZeroChain_hatStepKernel]
      · intro z _
        exact mapIso_rawStraightenFuel f δ a fuel z

/-- `rawStraighten X δ` satisfies `(GSB3)` (`Aut(X)`-equivariance). -/
theorem isEquivariantBicombing_rawStraighten (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] (δ : ℕ) :
    X.IsEquivariantBicombing (X ≃g X) (rawStraighten X δ) := by
  intro f a u
  change RatOneChain.smulChain f (rawStraighten X δ a u) = rawStraighten X δ (f a) (f u)
  rw [RatOneChain.smulChain_def]
  have hiso : X.mulActionIso f = f := by
    ext v
    rfl
  rw [hiso, rawStraighten_def, rawStraighten_def, f.dist_eq a u]
  exact mapIso_rawStraightenFuel f δ a (X.dist a u) u

/-- Linear $\ell^1$ upper bound `(rawStraighten X δ a u).l1Norm ≤ 2 * X.dist a u`. -/
theorem l1Norm_rawStraighten_le {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (a u : V) :
    (rawStraighten X δ a u).l1Norm ≤ 2 * (X.dist a u : ℝ) := by
  have hind : ∀ n : ℕ, ∀ v : V, X.dist a v ≤ n →
      (rawStraighten X δ a v).l1Norm ≤ 2 * (X.dist a v : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hvn
      by_cases hlt : X.dist a v < 20 * (30 * δ)
      · rw [rawStraighten_of_lt hlt]
        have h1 := X.l1Norm_geodesicAvgBicombing_le_dist a v
        have hnn : (0 : ℝ) ≤ (X.dist a v : ℝ) := Nat.cast_nonneg _
        linarith
      · have hge : 20 * (30 * δ) ≤ X.dist a v := not_lt.mp hlt
        rw [rawStraighten_of_ge hδ hGrom hge]
        have hstep := l1Norm_hatStepChain_le hδ hGrom hge
        have hpush := l1Norm_pushOneChain_le (F := rawStraighten X δ a)
          (μ := hatStepKernel X δ a v) (C := 2 * ((X.dist a v - 7 * (30 * δ) : ℕ) : ℝ))
          fun z hz ↦ by
            have hb := (mem_support_hatStepKernel_bounds hδ hGrom hge hz).2.2
            have hcast : (X.dist a z : ℝ) ≤ ((X.dist a v - 7 * (30 * δ) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hb
            linarith [ih (X.dist a z) (by omega) z le_rfl]
        rw [zeroChainL1Norm_hatStepKernel hδ hGrom (by omega), mul_one,
          Nat.cast_sub (by omega)] at hpush
        have htri := RatOneChain.l1Norm_add_le (hatStepChain X δ a v)
          (pushOneChain (rawStraighten X δ a) (hatStepKernel X δ a v))
        have hδ_r : (1 : ℝ) ≤ (δ : ℝ) := Nat.one_le_cast.mpr hδ
        push_cast at hstep hpush ⊢
        linarith
  exact hind (X.dist a u) u le_rfl

/-- Every unoriented edge in `(rawStraighten X δ a b).unorientedSupport` lies in
`X.edgeNbhd (20 * (30 * δ) + 1) { w | w ∈ γ.support }` for every shortest walk `γ : X.Walk a b`. -/
theorem unorientedSupport_rawStraighten_subset_edgeNbhd {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) {a b : V} {γ : X.Walk a b} (hγ : γ.IsGeodesic) :
    ((rawStraighten X δ a b).unorientedSupport : Set (Sym2 V)) ⊆
      X.edgeNbhd (20 * (30 * δ) + 1) { w : V | w ∈ γ.support } := by
  classical
  have hind : ∀ n : ℕ, ∀ u : V, X.dist a u ≤ n →
      (∃ i ≤ γ.length, X.dist u (γ.getVert i) ≤ 3 * (30 * δ)) →
      ((rawStraighten X δ a u).unorientedSupport : Set (Sym2 V)) ⊆
        X.edgeNbhd (20 * (30 * δ) + 1) { w : V | w ∈ γ.support } := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hun ⟨i₀, hi₀, hu_tube⟩
      by_cases hlt : X.dist a u < 20 * (30 * δ)
      · rw [rawStraighten_of_lt hlt]
        intro e he
        obtain ⟨d, rfl, hne⟩ := RatOneChain.mem_unorientedSupport_iff.mp (Finset.mem_coe.mp he)
        have hfin := X.finite_geodesicWalkSet a u
        rw [geodesicAvgBicombing_of_finite hfin, RatOneChain.signedCoeff_smul,
          RatOneChain.signedCoeff_sum] at hne
        obtain ⟨q, hq_mem, hqd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
        have hq_len : q.length = X.dist a u := hfin.mem_toFinset.mp hq_mem
        have hedge_in : d.edge ∈ { e' : Sym2 V | e' ∈ q.edges } :=
          RatOneChain.unorientedSupport_walkChain_subset q
            (RatOneChain.dart_edge_mem_unorientedSupport_iff.mpr hqd)
        obtain ⟨hd_edge, w, hw_supp, hdw⟩ := q.edges_subset_edgeNbhd_support le_rfl hedge_in
        have hw_int := mem_geodesicInterval_of_mem_support_of_length_eq_dist hq_len hw_supp
        rw [X.mem_geodesicInterval_iff] at hw_int
        refine (X.mem_edgeNbhd_iff).mpr ⟨hd_edge, a, γ.start_mem_support, fun v hv ↦ ?_⟩
        have h1 := hdw v hv
        have ht := hconn.out.dist_triangle (u := a) (v := w) (w := v)
        omega
      · have hge : 20 * (30 * δ) ≤ X.dist a u := not_lt.mp hlt
        rw [rawStraighten_of_ge hδ hGrom hge]
        intro e he
        have hsub := RatOneChain.unorientedSupport_add_subset (hatStepChain X δ a u)
          (pushOneChain (rawStraighten X δ a) (hatStepKernel X δ a u)) (Finset.mem_coe.mp he)
        rcases Finset.mem_union.mp hsub with hstep | hrec
        · rw [hatStepChain_def] at hstep
          refine unorientedSupport_pushOneChain_subset (fun z hz ↦ ?_) hstep
          have huz := (mem_support_hatStepKernel_bounds hδ hGrom hge hz).1
          exact unorientedSupport_geodesicAvgBicombing_subset (γ.getVert_mem_support i₀)
            hu_tube huz
        · refine unorientedSupport_pushOneChain_subset (fun z hz ↦ ?_) hrec
          have hb := (mem_support_hatStepKernel_bounds hδ hGrom hge hz).2.2
          obtain ⟨i₁, hi₁, hz_tube⟩ := mem_support_hatStepKernel_tube hδ hGrom hrips hγ hi₀
            hu_tube hge hz
          exact ih (X.dist a z) (by omega) z le_rfl ⟨i₁, hi₁.trans hi₀, hz_tube⟩
  refine hind (X.dist a b) b le_rfl ⟨γ.length, le_rfl, ?_⟩
  rw [Walk.getVert_length, SimpleGraph.dist_self]
  exact Nat.zero_le _

end RawStraighten

end SimpleGraph
