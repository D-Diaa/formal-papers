module

public import PaperLib.GroupTheory.GeometricGroupTheory.HyperbolicStraightening.RightStability

/-!
# Symmetric Leg Contraction, Antisymmetrization, and Mineyev's Globally Stable Bicombing

This module completes the finitary rational construction of Mineyev's globally stable bicombing on
locally finite connected quasi-transitive Gromov hyperbolic simple graphs `X : SimpleGraph V`.
Combining Stage-1 left-basepoint exponential contraction
(`SimpleGraph.zeroChainL1Norm_hatStepKernel_sub_le`) with Stage-2 uniform right-Lipschitz stability
(`SimpleGraph.exists_l1Norm_rawStraighten_sub_le_mul_dist`), we prove:

1. **Symmetric Tripod Leg Contraction (`SimpleGraph.exists_l1Norm_rawStraighten_leg_sub_le`)**:
   for any vertex quadruple `(x, y, z, m)` such that `m` lies within `2 * δ` of `[x, z]` and
   satisfies the approximate tree equality `X.dist y m + X.dist m z ≤ X.dist y z + 4 * δ`, the
   tripod leg difference between `(x, z, m)` and `(y, z, m)` of `SimpleGraph.rawStraighten` has
   uniformly bounded $\ell^1$ norm.
2. **Antisymmetrized Straightened Bicombing (`SimpleGraph.mineyevBicombing`)**:
   `mineyevBicombing X δ x y := (1 / 2 : ℚ) • (rawStraighten X δ x y - rawStraighten X δ y x)`
   satisfies `(GSB1)`--`(GSB5)` (`SimpleGraph.isGloballyStableBicombing_mineyevBicombing`), where
   bounded triangle defect `(GSB5)` follows from an exact three-fold cyclic cancellation identity
   around the symmetric tripod center `m` of `(a, b, c)`.
3. **Existence Theorem (`SimpleGraph.exists_isGloballyStableBicombing_of_isGromovHyperbolic`)**:
   every locally finite connected quasi-transitive Gromov hyperbolic simple graph supports a
   globally stable rational bicombing.

## Main declarations

- `SimpleGraph.exists_l1Norm_rawStraighten_leg_sub_le`: uniform $\ell^1$ bound on tripod leg
  differences of `SimpleGraph.rawStraighten`.
- `SimpleGraph.mineyevBicombing`, `SimpleGraph.mineyevBicombing_def`,
  `SimpleGraph.mineyevBicombing_self`: antisymmetrized rational straightened bicombing.
- `SimpleGraph.isRatBicombing_mineyevBicombing`,
  `SimpleGraph.isEquivariantBicombing_mineyevBicombing`,
  `SimpleGraph.isAntisymmetricBicombing_mineyevBicombing`,
  `SimpleGraph.hasBoundedDefect_mineyevBicombing`,
  `SimpleGraph.isQuasigeodesicBicombingWith_mineyevBicombing`,
  `SimpleGraph.isGloballyStableBicombing_mineyevBicombing`: verification of `(GSB1)`--`(GSB5)`.
- `SimpleGraph.exists_isGloballyStableBicombing_of_isGromovHyperbolic`: main existence theorem.
-/

public section

namespace SimpleGraph

/-! ### 1. Symmetric Tripod Leg Contraction for `rawStraighten` -/

section SymmetricLeg

variable {V : Type*}

private lemma pushOneChain_const {W : Type*} {Y : SimpleGraph W} (c : Y.RatOneChain)
    (μ : V →₀ ℚ) :
    pushOneChain (fun _ : V ↦ c) μ = zeroChainAugmentation μ • c := by
  rw [pushOneChain_apply, ← Finset.sum_smul, zeroChainAugmentation_apply]

private lemma pushOneChain_sub_fun {W : Type*} {Y : SimpleGraph W}
    (F₁ F₂ : V → Y.RatOneChain) (μ : V →₀ ℚ) :
    pushOneChain (fun u ↦ F₁ u - F₂ u) μ = pushOneChain F₁ μ - pushOneChain F₂ μ := by
  rw [pushOneChain_apply, pushOneChain_apply, pushOneChain_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_sub]

private noncomputable def legDiff (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (x y u m : V) : X.RatOneChain :=
  (rawStraighten X δ x u - rawStraighten X δ x m) -
    (rawStraighten X δ y u - rawStraighten X δ y m)

private lemma legDiff_def (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (x y u m : V) :
    legDiff X δ x y u m =
      (rawStraighten X δ x u - rawStraighten X δ x m) -
        (rawStraighten X δ y u - rawStraighten X δ y m) := rfl

private lemma legDiff_of_ge {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {x y u m : V} (hx : 20 * (30 * δ) ≤ X.dist x u) (hy : 20 * (30 * δ) ≤ X.dist y u) :
    legDiff X δ x y u m =
      (hatStepChain X δ x u - hatStepChain X δ y u) +
      pushOneChain (fun w ↦ rawStraighten X δ y w - rawStraighten X δ y m)
        (hatStepKernel X δ x u - hatStepKernel X δ y u) +
      pushOneChain (fun w ↦ legDiff X δ x y w m) (hatStepKernel X δ x u) := by
  have haug_x : zeroChainAugmentation (hatStepKernel X δ x u) = 1 :=
    zeroChainAugmentation_hatStepKernel hδ hGrom (by omega)
  have haug_y : zeroChainAugmentation (hatStepKernel X δ y u) = 1 :=
    zeroChainAugmentation_hatStepKernel hδ hGrom (by omega)
  let Fx : V → X.RatOneChain := fun w ↦ rawStraighten X δ x w - rawStraighten X δ x m
  let Fy : V → X.RatOneChain := fun w ↦ rawStraighten X δ y w - rawStraighten X δ y m
  have h1 : rawStraighten X δ x u - rawStraighten X δ x m =
      hatStepChain X δ x u + pushOneChain Fx (hatStepKernel X δ x u) := by
    dsimp only [Fx]
    rw [rawStraighten_of_ge hδ hGrom hx, pushOneChain_sub_fun, pushOneChain_const, haug_x, one_smul]
    abel
  have h2 : rawStraighten X δ y u - rawStraighten X δ y m =
      hatStepChain X δ y u + pushOneChain Fy (hatStepKernel X δ y u) := by
    dsimp only [Fy]
    rw [rawStraighten_of_ge hδ hGrom hy, pushOneChain_sub_fun, pushOneChain_const, haug_y, one_smul]
    abel
  have h3 : pushOneChain (fun w ↦ legDiff X δ x y w m) (hatStepKernel X δ x u) =
      pushOneChain Fx (hatStepKernel X δ x u) - pushOneChain Fy (hatStepKernel X δ x u) :=
    pushOneChain_sub_fun Fx Fy (hatStepKernel X δ x u)
  rw [legDiff_def, h1, h2, h3]
  change (hatStepChain X δ x u + pushOneChain Fx (hatStepKernel X δ x u)) -
      (hatStepChain X δ y u + pushOneChain Fy (hatStepKernel X δ y u)) =
    (hatStepChain X δ x u - hatStepChain X δ y u) +
      pushOneChain Fy (hatStepKernel X δ x u - hatStepKernel X δ y u) +
      (pushOneChain Fx (hatStepKernel X δ x u) - pushOneChain Fy (hatStepKernel X δ x u))
  rw [map_sub]
  abel

private lemma l1Norm_hatStepChain_sub_le {X : SimpleGraph V} [LocallyFinite X] [Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    {x y u : V} (hx : 20 * (30 * δ) ≤ X.dist x u) (hy : 20 * (30 * δ) ≤ X.dist y u) :
    (hatStepChain X δ x u - hatStepChain X δ y u).l1Norm ≤
      (12 * (30 * δ) : ℝ) * zeroChainL1Norm (hatStepKernel X δ x u - hatStepKernel X δ y u) := by
  classical
  rw [hatStepChain_def, hatStepChain_def, ← map_sub]
  refine l1Norm_pushOneChain_le fun w hw ↦ ?_
  have hduw : X.dist u w ≤ 12 * (30 * δ) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hw) with hwx | hwy
    · exact (mem_support_hatStepKernel_bounds hδ hGrom hx hwx).1
    · exact (mem_support_hatStepKernel_bounds hδ hGrom hy hwy).1
  rw [SimpleGraph.dist_comm] at hduw
  exact (X.l1Norm_geodesicAvgBicombing_le_dist w u).trans (by exact_mod_cast hduw)

private lemma legDiff_small_bound {X : SimpleGraph V} [LocallyFinite X] [hconn : Fact X.Connected]
    {δ : ℕ} (hδ : 1 ≤ δ) {C_R : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : ∀ a u v : V, (rawStraighten X δ a u - rawStraighten X δ a v).l1Norm ≤
      C_R * (X.dist u v : ℝ))
    {x y z m pm : V} (hd_m_pm : X.dist m pm ≤ 2 * δ)
    {γ : X.Walk x z} (hγ : γ.IsGeodesic) {idx_m : ℕ} (hget_pm : γ.getVert idx_m = pm)
    {u : V} {i_u : ℕ} (hidx_iu : idx_m ≤ i_u) (hiu_len : i_u ≤ γ.length)
    (hu_tube : X.dist u (γ.getVert i_u) ≤ 3 * (30 * δ))
    (hlt10 : (X.dist x u - idx_m) / (7 * (30 * δ)) < 10) :
    (legDiff X δ x y u m).l1Norm ≤ 2 * C_R * (77 * (30 * δ) : ℝ) := by
  have hpos_step : 0 < 7 * (30 * δ) := by omega
  have hsub_lt : X.dist x u - idx_m < 10 * (7 * (30 * δ)) :=
    (Nat.div_lt_iff_lt_mul hpos_step).mp hlt10
  have hd_x_pu : X.dist x (γ.getVert i_u) = i_u := by
    simpa using hγ.dist_getVert (Nat.zero_le i_u) hiu_len
  have hd_pm_pu : X.dist pm (γ.getVert i_u) = i_u - idx_m := by
    rw [← hget_pm]
    exact hγ.dist_getVert hidx_iu hiu_len
  have ht_xpu := hconn.out.dist_triangle (u := x) (v := u) (w := γ.getVert i_u)
  have ht_mu₁ := hconn.out.dist_triangle (u := u) (v := γ.getVert i_u) (w := m)
  have ht_mu₂ := hconn.out.dist_triangle (u := γ.getVert i_u) (v := pm) (w := m)
  rw [SimpleGraph.dist_comm (u := γ.getVert i_u) (v := pm)] at ht_mu₂
  rw [SimpleGraph.dist_comm (u := pm) (v := m)] at ht_mu₂
  have hdu_m : X.dist u m ≤ 77 * (30 * δ) := by omega
  have hcast : (X.dist u m : ℝ) ≤ (77 * (30 * δ) : ℝ) := by exact_mod_cast hdu_m
  have h1 := (hCR x u m).trans (mul_le_mul_of_nonneg_left hcast hCR_nn)
  have h2 := (hCR y u m).trans (mul_le_mul_of_nonneg_left hcast hCR_nn)
  have htri := RatOneChain.l1Norm_sub_le
    (rawStraighten X δ x u - rawStraighten X δ x m)
    (rawStraighten X δ y u - rawStraighten X δ y m)
  rw [legDiff_def]
  linarith

private lemma legDiff_large_step {X : SimpleGraph V} [LocallyFinite X] [hconn : Fact X.Connected]
    {δ M₁ : ℕ} (hδ : 1 ≤ δ) (hM₁_pos : 1 ≤ M₁)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ)
    (hM₁ : ∀ v : V, (closedVertBall X (8 * δ) v).card ≤ M₁)
    {C_R : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : ∀ a u v : V, (rawStraighten X δ a u - rawStraighten X δ a v).l1Norm ≤
      C_R * (X.dist u v : ℝ))
    {x y z m pm : V} (hd_m_pm : X.dist m pm ≤ 2 * δ)
    (hyz_m : X.dist y m + X.dist m z ≤ X.dist y z + 4 * δ)
    {γ : X.Walk x z} (hγ : γ.IsGeodesic) {idx_m : ℕ}
    (hget_pm : γ.getVert idx_m = pm) (hidx_le : idx_m ≤ γ.length)
    {k : ℕ} (hk10 : 10 ≤ k) {u : V}
    (hk_eq : (X.dist x u - idx_m) / (7 * (30 * δ)) = k)
    {i_u : ℕ} (hidx_iu : idx_m ≤ i_u) (hiu_len : i_u ≤ γ.length)
    (hu_tube : X.dist u (γ.getVert i_u) ≤ 3 * (30 * δ))
    {B_ih : ℝ}
    (h_ih : ∀ w : V,
      (∃ i_w, idx_m ≤ i_w ∧ i_w ≤ γ.length ∧ X.dist w (γ.getVert i_w) ≤ 3 * (30 * δ)) →
      (X.dist x w - idx_m) / (7 * (30 * δ)) < k →
      (legDiff X δ x y w m).l1Norm ≤ B_ih) :
    (legDiff X δ x y u m).l1Norm ≤
      B_ih + ((24 * (30 * δ) : ℝ) + (52 * (30 * δ) : ℝ) * C_R) *
        ((k + 1 : ℕ) : ℝ) * (1 - (M₁ : ℝ)⁻¹) ^ k := by
  classical
  let K_δ : ℕ := k * (30 * δ)
  have hK_ge : 10 * (30 * δ) ≤ K_δ := Nat.mul_le_mul_right (30 * δ) hk10
  have hpos_step : 0 < 7 * (30 * δ) := by omega
  have h7K : k * (7 * (30 * δ)) = 7 * K_δ := by
    dsimp only [K_δ]
    ring
  have h7K' : (7 * (30 * δ)) * k = 7 * K_δ := by
    dsimp only [K_δ]
    ring
  have hxu_sub_lo : 7 * K_δ ≤ X.dist x u - idx_m := by
    have h := Nat.div_mul_le_self (X.dist x u - idx_m) (7 * (30 * δ))
    rwa [hk_eq, h7K] at h
  have hxu_sub_hi : X.dist x u - idx_m < 7 * K_δ + 7 * (30 * δ) := by
    have hdiv := Nat.div_add_mod (X.dist x u - idx_m) (7 * (30 * δ))
    have hmod := Nat.mod_lt (X.dist x u - idx_m) hpos_step
    rw [hk_eq, h7K'] at hdiv
    omega
  have hxu_lo : idx_m + 7 * K_δ ≤ X.dist x u := by omega
  have hxu_hi : X.dist x u < idx_m + 7 * K_δ + 7 * (30 * δ) := by omega
  have hx_ge20 : 20 * (30 * δ) ≤ X.dist x u := by omega
  have hd_x_pm : X.dist x pm = idx_m := by
    rw [← hget_pm]
    simpa using hγ.dist_getVert (Nat.zero_le idx_m) hidx_le
  have hd_pm_z : X.dist pm z = γ.length - idx_m := by
    rw [← hget_pm]
    have h := hγ.dist_getVert hidx_le le_rfl
    rwa [Walk.getVert_length] at h
  have hd_x_m : X.dist x m ≤ idx_m + 2 * δ := by
    have ht := hconn.out.dist_triangle (u := x) (v := pm) (w := m)
    rw [SimpleGraph.dist_comm (u := pm) (v := m)] at ht
    omega
  have hd_x_pu : X.dist x (γ.getVert i_u) = i_u := by
    simpa using hγ.dist_getVert (Nat.zero_le i_u) hiu_len
  have hd_pm_pu : X.dist pm (γ.getVert i_u) = i_u - idx_m := by
    rw [← hget_pm]
    exact hγ.dist_getVert hidx_iu hiu_len
  have hd_pu_z : X.dist (γ.getVert i_u) z = γ.length - i_u := by
    have h := hγ.dist_getVert hiu_len le_rfl
    rwa [Walk.getVert_length] at h
  have ht_xu₁ := hconn.out.dist_triangle (u := x) (v := γ.getVert i_u) (w := u)
  have ht_xu₂ := hconn.out.dist_triangle (u := x) (v := u) (w := γ.getVert i_u)
  rw [SimpleGraph.dist_comm (u := γ.getVert i_u) (v := u)] at ht_xu₁
  have hiu_lo : idx_m + 7 * K_δ - 3 * (30 * δ) ≤ i_u := by omega
  have hiu_hi : i_u ≤ idx_m + 7 * K_δ + 10 * (30 * δ) := by omega
  have hyu_tree : X.dist y m + (i_u - idx_m) ≤ X.dist y u + 3 * (30 * δ) + 6 * δ := by
    have ht_yz := hconn.out.dist_triangle (u := y) (v := γ.getVert i_u) (w := z)
    have ht_pmz := hconn.out.dist_triangle (u := pm) (v := m) (w := z)
    have ht_ypu := hconn.out.dist_triangle (u := y) (v := u) (w := γ.getVert i_u)
    rw [SimpleGraph.dist_comm (u := pm) (v := m)] at ht_pmz
    omega
  have hy_ge20 : 20 * (30 * δ) ≤ X.dist y u := by omega
  let M : ℕ := k + 11
  have hM_mul : M * (30 * δ) = K_δ + 11 * (30 * δ) := by
    dsimp only [M, K_δ]
    ring
  have hM_ge11 : 11 ≤ M := by
    dsimp only [M]
    omega
  have hux_M : M * (30 * δ) ≤ X.dist u x := by
    rw [SimpleGraph.dist_comm, hM_mul]
    omega
  have huy_M : M * (30 * δ) ≤ X.dist u y := by
    rw [SimpleGraph.dist_comm, hM_mul]
    omega
  have hgp_M : 2 * (M * (30 * δ)) + X.dist x y ≤ X.dist u x + X.dist u y := by
    have ht_xy := hconn.out.dist_triangle (u := x) (v := m) (w := y)
    rw [SimpleGraph.dist_comm (u := m) (v := y)] at ht_xy
    rw [SimpleGraph.dist_comm (u := u) (v := x),
      SimpleGraph.dist_comm (u := u) (v := y), hM_mul]
    omega
  let r₁ : ℝ := 1 - (M₁ : ℝ)⁻¹
  have hr₁_nn : 0 ≤ r₁ := by
    dsimp only [r₁]
    have hinv : (M₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM₁_pos)
    linarith
  have hkern_contr :
      zeroChainL1Norm (hatStepKernel X δ x u - hatStepKernel X δ y u) ≤ 2 * r₁ ^ k := by
    have h := zeroChainL1Norm_hatStepKernel_sub_le hδ hM₁_pos hGrom hM₁
      hM_ge11 hux_M huy_M hgp_M
    have hexp : M - 11 = k := by
      dsimp only [M]
      omega
    rwa [hexp] at h
  have hterm1 : (hatStepChain X δ x u - hatStepChain X δ y u).l1Norm ≤
      (24 * (30 * δ) : ℝ) * ((k + 1 : ℕ) : ℝ) * r₁ ^ k := by
    have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    calc (hatStepChain X δ x u - hatStepChain X δ y u).l1Norm
      _ ≤ (12 * (30 * δ) : ℝ) * (2 * r₁ ^ k) :=
          (l1Norm_hatStepChain_sub_le hδ hGrom hx_ge20 hy_ge20).trans
            (mul_le_mul_of_nonneg_left hkern_contr (by positivity))
      _ = ((24 * (30 * δ) : ℝ) * r₁ ^ k) * 1 := by ring
      _ ≤ ((24 * (30 * δ) : ℝ) * r₁ ^ k) * ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hk1_ge1 (mul_nonneg (by positivity) (pow_nonneg hr₁_nn k))
      _ = (24 * (30 * δ) : ℝ) * ((k + 1 : ℕ) : ℝ) * r₁ ^ k := by ring
  have hterm2 : (pushOneChain (fun w ↦ rawStraighten X δ y w - rawStraighten X δ y m)
      (hatStepKernel X δ x u - hatStepKernel X δ y u)).l1Norm ≤
      (52 * (30 * δ) : ℝ) * C_R * ((k + 1 : ℕ) : ℝ) * r₁ ^ k := by
    have hpush := l1Norm_pushOneChain_le
      (F := fun w ↦ rawStraighten X δ y w - rawStraighten X δ y m)
      (μ := hatStepKernel X δ x u - hatStepKernel X δ y u)
      (C := C_R * ((26 * (30 * δ) : ℝ) * ((k + 1 : ℕ) : ℝ))) fun w hw ↦ ?_
    · calc (pushOneChain (fun w ↦ rawStraighten X δ y w - rawStraighten X δ y m)
            (hatStepKernel X δ x u - hatStepKernel X δ y u)).l1Norm
        _ ≤ C_R * ((26 * (30 * δ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (2 * r₁ ^ k) :=
            hpush.trans (mul_le_mul_of_nonneg_left hkern_contr (by positivity))
        _ = (52 * (30 * δ) : ℝ) * C_R * ((k + 1 : ℕ) : ℝ) * r₁ ^ k := by ring
    · have hduw : X.dist u w ≤ 12 * (30 * δ) := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hw) with hwx | hwy
        · exact (mem_support_hatStepKernel_bounds hδ hGrom hx_ge20 hwx).1
        · exact (mem_support_hatStepKernel_bounds hδ hGrom hy_ge20 hwy).1
      have ht1 := hconn.out.dist_triangle (u := w) (v := u) (w := m)
      have ht2 := hconn.out.dist_triangle (u := u) (v := γ.getVert i_u) (w := m)
      have ht3 := hconn.out.dist_triangle (u := γ.getVert i_u) (v := pm) (w := m)
      rw [SimpleGraph.dist_comm (u := w) (v := u)] at ht1
      rw [SimpleGraph.dist_comm (u := γ.getVert i_u) (v := pm),
        SimpleGraph.dist_comm (u := pm) (v := m)] at ht3
      have hdwm_le : X.dist w m ≤ 26 * (K_δ + 30 * δ) := by omega
      have h26 : 26 * (K_δ + 30 * δ) = 26 * (30 * δ) * (k + 1) := by
        dsimp only [K_δ]
        ring
      rw [h26] at hdwm_le
      have hcast : (X.dist w m : ℝ) ≤ (26 * (30 * δ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hdwm_le
      exact (hCR y w m).trans (mul_le_mul_of_nonneg_left hcast hCR_nn)
  have hterm3 : (pushOneChain (fun w ↦ legDiff X δ x y w m) (hatStepKernel X δ x u)).l1Norm ≤
      B_ih := by
    have hpush := l1Norm_pushOneChain_le
      (F := fun w ↦ legDiff X δ x y w m) (μ := hatStepKernel X δ x u) (C := B_ih) fun w hw ↦ ?_
    · rw [zeroChainL1Norm_hatStepKernel hδ hGrom (by omega), mul_one] at hpush
      exact hpush
    · obtain ⟨_, hxw_lo, hxw_hi⟩ := mem_support_hatStepKernel_bounds hδ hGrom hx_ge20 hw
      obtain ⟨i_w, hiw_le_iu, hw_tube⟩ :=
        mem_support_hatStepKernel_tube hδ hGrom hrips hγ hiu_len hu_tube hx_ge20 hw
      have hd_x_pw : X.dist x (γ.getVert i_w) = i_w := by
        simpa using hγ.dist_getVert (Nat.zero_le i_w) (hiw_le_iu.trans hiu_len)
      have ht_xpw := hconn.out.dist_triangle (u := x) (v := γ.getVert i_w) (w := w)
      rw [SimpleGraph.dist_comm (u := γ.getVert i_w) (v := w)] at ht_xpw
      have hidx_iw : idx_m ≤ i_w := by omega
      have hw_sub_lt : X.dist x w - idx_m < k * (7 * (30 * δ)) := by
        rw [h7K]
        omega
      exact h_ih w ⟨i_w, hidx_iw, hiw_le_iu.trans hiu_len, hw_tube⟩
        ((Nat.div_lt_iff_lt_mul hpos_step).mpr hw_sub_lt)
  rw [legDiff_of_ge hδ hGrom hx_ge20 hy_ge20]
  have htri1 := RatOneChain.l1Norm_add_le
    ((hatStepChain X δ x u - hatStepChain X δ y u) +
      pushOneChain (fun w ↦ rawStraighten X δ y w - rawStraighten X δ y m)
        (hatStepKernel X δ x u - hatStepKernel X δ y u))
    (pushOneChain (fun w ↦ legDiff X δ x y w m) (hatStepKernel X δ x u))
  have htri2 := RatOneChain.l1Norm_add_le
    (hatStepChain X δ x u - hatStepChain X δ y u)
    (pushOneChain (fun w ↦ rawStraighten X δ y w - rawStraighten X δ y m)
      (hatStepKernel X δ x u - hatStepKernel X δ y u))
  have hdist_A₁ : ((24 * (30 * δ) : ℝ) + (52 * (30 * δ) : ℝ) * C_R) *
      ((k + 1 : ℕ) : ℝ) * r₁ ^ k =
      (24 * (30 * δ) : ℝ) * ((k + 1 : ℕ) : ℝ) * r₁ ^ k +
        (52 * (30 * δ) : ℝ) * C_R * ((k + 1 : ℕ) : ℝ) * r₁ ^ k := by ring
  dsimp only [r₁] at hterm1 hterm2 hdist_A₁
  linarith

/-- **Symmetric Tripod Leg Contraction Lemma**: on a locally finite connected quasi-transitive
graph `X` with `1 ≤ δ`, `δ`-Gromov hyperbolicity, and `δ`-Rips slimness, there exists `C_leg ≥ 0`
such that for all `x, y, z, m : V` with `∃ pm ∈ X.geodesicInterval x z, X.dist m pm ≤ 2 * δ` and
`X.dist y m + X.dist m z ≤ X.dist y z + 4 * δ`, we have
`((rawStraighten X δ x z - rawStraighten X δ x m) -
  (rawStraighten X δ y z - rawStraighten X δ y m)).l1Norm ≤ C_leg`. -/
theorem exists_l1Norm_rawStraighten_leg_sub_le {X : SimpleGraph V} [LocallyFinite X]
    [hconn : Fact X.Connected] (hqt : X.IsQuasiTransitive) {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) :
    ∃ C_leg : ℝ, 0 ≤ C_leg ∧ ∀ x y z m : V,
      (∃ pm ∈ X.geodesicInterval x z, X.dist m pm ≤ 2 * δ) →
      X.dist y m + X.dist m z ≤ X.dist y z + 4 * δ →
      ((rawStraighten X δ x z - rawStraighten X δ x m) -
        (rawStraighten X δ y z - rawStraighten X δ y m)).l1Norm ≤ C_leg := by
  classical
  obtain ⟨M₀, _, hM₀⟩ := exists_card_closedVertBall_le_of_isQuasiTransitive X hqt (8 * δ)
  let M₁ : ℕ := max 2 M₀
  have hM₁_ge2 : 2 ≤ M₁ := le_max_left 2 M₀
  have hM₁_pos : 1 ≤ M₁ := by omega
  have hM₁ : ∀ v : V, (closedVertBall X (8 * δ) v).card ≤ M₁ := fun v ↦
    (hM₀ v).trans (le_max_right 2 M₀)
  obtain ⟨C_R, hCR_nn, hCR⟩ := exists_l1Norm_rawStraighten_sub_le_mul_dist hqt hδ hGrom hrips
  let r₁ : ℝ := 1 - (M₁ : ℝ)⁻¹
  have hinv_pos : 0 < (M₁ : ℝ)⁻¹ := by positivity
  have hinv_le_half : (M₁ : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by exact_mod_cast hM₁_ge2)
  have hr₁_nn : 0 ≤ r₁ := by
    dsimp only [r₁]
    linarith
  have hr₁_lt1 : r₁ < 1 := by
    dsimp only [r₁]
    linarith
  let B₀ : ℝ := 2 * C_R * (77 * (30 * δ) : ℝ)
  let A₁ : ℝ := (24 * (30 * δ) : ℝ) + (52 * (30 * δ) : ℝ) * C_R
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀]
    positivity
  have hA₁_nn : 0 ≤ A₁ := by
    dsimp only [A₁]
    positivity
  let C_leg : ℝ := B₀ + A₁ * ((1 - r₁) ^ 2)⁻¹
  have hCleg_nn : 0 ≤ C_leg := by
    dsimp only [C_leg]
    have hsq_pos : 0 < (1 - r₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr₁_lt1)
    exact add_nonneg hB₀_nn (mul_nonneg hA₁_nn (inv_nonneg.mpr hsq_pos.le))
  refine ⟨C_leg, hCleg_nn, fun x y z m ⟨pm, hpm_int, hd_m_pm⟩ hyz_m ↦ ?_⟩
  let γ₁ := hconn.out.geodesicWalk x pm
  let γ₂ := hconn.out.geodesicWalk pm z
  let γ : X.Walk x z := γ₁.append γ₂
  have hγ : γ.IsGeodesic := by
    change γ.length = X.dist x z
    dsimp only [γ]
    rw [Walk.length_append, hconn.out.geodesicWalk_length, hconn.out.geodesicWalk_length,
      (X.mem_geodesicInterval_iff).mp hpm_int]
  have hpm_supp : pm ∈ γ.support := by
    simp [γ, Walk.mem_support_append_iff]
  obtain ⟨idx_m, hget_pm, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp hpm_supp
  let stepIdx : V → ℕ := fun u ↦ (X.dist x u - idx_m) / (7 * (30 * δ))
  let OnFarTube : V → Prop := fun u ↦
    ∃ i_u, idx_m ≤ i_u ∧ i_u ≤ γ.length ∧ X.dist u (γ.getVert i_u) ≤ 3 * (30 * δ)
  have hind : ∀ n : ℕ, ∀ u : V, OnFarTube u → stepIdx u ≤ n →
      (legDiff X δ x y u m).l1Norm ≤
        B₀ + ∑ j ∈ Finset.range (n + 1), A₁ * ((j + 1 : ℕ) : ℝ) * r₁ ^ j := by
    intro n
    induction n with
    | zero =>
      intro u ⟨i_u, hidx_iu, hiu_len, hu_tube⟩ hle0
      dsimp only [stepIdx] at hle0
      have h0 : (legDiff X δ x y u m).l1Norm ≤ B₀ :=
        legDiff_small_bound hδ hCR_nn hCR hd_m_pm hγ hget_pm hidx_iu hiu_len hu_tube (by omega)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range 1, A₁ * ((j + 1 : ℕ) : ℝ) * r₁ ^ j :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg hA₁_nn (by positivity)) (pow_nonneg hr₁_nn j)
      linarith
    | succ n ih =>
      intro u htube hle_succ
      by_cases hle_n : stepIdx u ≤ n
      · have ihn := ih u htube hle_n
        have hmono : ∑ j ∈ Finset.range (n + 1), A₁ * ((j + 1 : ℕ) : ℝ) * r₁ ^ j ≤
            ∑ j ∈ Finset.range (n + 2), A₁ * ((j + 1 : ℕ) : ℝ) * r₁ ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ ↦ mul_nonneg (mul_nonneg hA₁_nn (by positivity)) (pow_nonneg hr₁_nn j)
        linarith
      · have hk_eq : stepIdx u = n + 1 := by omega
        dsimp only [stepIdx] at hk_eq
        obtain ⟨i_u, hidx_iu, hiu_len, hu_tube⟩ := htube
        by_cases hlt10 : n + 1 < 10
        · have h0 : (legDiff X δ x y u m).l1Norm ≤ B₀ :=
            legDiff_small_bound hδ hCR_nn hCR hd_m_pm hγ hget_pm hidx_iu hiu_len hu_tube (by omega)
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 2), A₁ * ((j + 1 : ℕ) : ℝ) * r₁ ^ j :=
            Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg hA₁_nn (by positivity)) (pow_nonneg hr₁_nn j)
          linarith
        · have hstep := legDiff_large_step hδ hM₁_pos hGrom hrips hM₁ hCR_nn hCR hd_m_pm hyz_m
            hγ hget_pm hidx_le (not_lt.mp hlt10) hk_eq hidx_iu hiu_len hu_tube
            (fun w hw_tube hw_lt ↦ ih w hw_tube (by
              dsimp only [stepIdx]
              omega))
          rw [Finset.sum_range_succ, ← add_assoc]
          exact hstep
  have hz_tube : OnFarTube z := by
    refine ⟨γ.length, hidx_le, le_rfl, ?_⟩
    rw [Walk.getVert_length, SimpleGraph.dist_self]
    exact Nat.zero_le _
  have hind_z := hind (stepIdx z) z hz_tube le_rfl
  have hag : ∑ j ∈ Finset.range (stepIdx z + 1), A₁ * ((j + 1 : ℕ) : ℝ) * r₁ ^ j ≤
      A₁ * ((1 - r₁) ^ 2)⁻¹ := by
    have hfactor : ∑ j ∈ Finset.range (stepIdx z + 1), A₁ * ((j + 1 : ℕ) : ℝ) * r₁ ^ j =
        A₁ * ∑ j ∈ Finset.range (stepIdx z + 1), ((j : ℝ) + 1) * r₁ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left
      (sum_succ_mul_pow_le_inv_sq_one_sub hr₁_nn hr₁_lt1 (stepIdx z + 1)) hA₁_nn
  rw [← legDiff_def]
  dsimp only [C_leg]
  linarith

end SymmetricLeg

/-! ### 2. Antisymmetrized Straightened Bicombing `mineyevBicombing` and `(GSB1)`--`(GSB5)` -/

section MineyevBicombing

/-- **Mineyev's Antisymmetrized Straightened Rational Bicombing** `mineyevBicombing X δ x y`:
`1 / 2` times the antisymmetric part `rawStraighten X δ x y - rawStraighten X δ y x`. -/
noncomputable def mineyevBicombing {V : Type*} (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] (δ : ℕ) (x y : V) : X.RatOneChain :=
  (1 / 2 : ℚ) • (rawStraighten X δ x y - rawStraighten X δ y x)

lemma mineyevBicombing_def {V : Type*} (X : SimpleGraph V) [LocallyFinite X] [Fact X.Connected]
    (δ : ℕ) (x y : V) :
    mineyevBicombing X δ x y =
      (1 / 2 : ℚ) • (rawStraighten X δ x y - rawStraighten X δ y x) := by rfl

@[simp] theorem mineyevBicombing_self {V : Type*} (X : SimpleGraph V) [LocallyFinite X]
    [Fact X.Connected] (δ : ℕ) (x : V) :
    mineyevBicombing X δ x x = 0 := by
  rw [mineyevBicombing_def, sub_self, smul_zero]

/-- `mineyevBicombing X δ` satisfies `(GSB4)` (`SimpleGraph.IsAntisymmetricBicombing`). -/
theorem isAntisymmetricBicombing_mineyevBicombing {V : Type*} (X : SimpleGraph V)
    [LocallyFinite X] [Fact X.Connected] (δ : ℕ) :
    X.IsAntisymmetricBicombing (mineyevBicombing X δ) := by
  intro x y
  rw [mineyevBicombing_def, mineyevBicombing_def, ← smul_neg]
  congr 1
  abel

/-- `mineyevBicombing X δ` satisfies `(GSB1)` (`SimpleGraph.IsRatBicombing`). -/
theorem isRatBicombing_mineyevBicombing {V : Type*} {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist) :
    X.IsRatBicombing (mineyevBicombing X δ) := by
  have hraw := isRatBicombing_rawStraighten hδ hGrom
  refine ⟨fun x y ↦ ?_, mineyevBicombing_self X δ⟩
  rw [mineyevBicombing_def, LinearMap.map_smul, map_sub, hraw.1 x y, hraw.1 y x]
  ext v
  simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- `mineyevBicombing X δ` satisfies `(GSB3)` (`Aut(X)`-equivariance). -/
theorem isEquivariantBicombing_mineyevBicombing {V : Type*} (X : SimpleGraph V)
    [LocallyFinite X] [Fact X.Connected] (δ : ℕ) :
    X.IsEquivariantBicombing (X ≃g X) (mineyevBicombing X δ) := by
  intro f x y
  have hraw := isEquivariantBicombing_rawStraighten X δ
  rw [mineyevBicombing_def, mineyevBicombing_def, RatOneChain.smulChain_smul, sub_eq_add_neg,
    RatOneChain.smulChain_add, RatOneChain.smulChain_neg, hraw f x y, hraw f y x, ← sub_eq_add_neg]

/-- `mineyevBicombing X δ` satisfies quantitative `(GSB2)` with constants
`(20 * (30 * δ) + 1, 2)`. -/
theorem isQuasigeodesicBicombingWith_mineyevBicombing {V : Type*} {X : SimpleGraph V}
    [LocallyFinite X] [Fact X.Connected] {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) :
    X.IsQuasigeodesicBicombingWith (20 * (30 * δ) + 1) 2 (mineyevBicombing X δ) := by
  refine ⟨by norm_num, fun x y ↦ ⟨fun p hp e he ↦ ?_, ?_⟩⟩
  · obtain ⟨d, rfl, hne⟩ := RatOneChain.mem_unorientedSupport_iff.mp (Finset.mem_coe.mp he)
    rw [mineyevBicombing_def, RatOneChain.signedCoeff_smul, RatOneChain.signedCoeff_sub] at hne
    have hsub_ne : (rawStraighten X δ x y).signedCoeff d -
        (rawStraighten X δ y x).signedCoeff d ≠ 0 := right_ne_zero_of_mul hne
    have hor : (rawStraighten X δ x y).signedCoeff d ≠ 0 ∨
        (rawStraighten X δ y x).signedCoeff d ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hsub_ne (by simp [hboth.1, hboth.2])
    rcases hor with hxy | hyx
    · exact unorientedSupport_rawStraighten_subset_edgeNbhd hδ hGrom hrips hp
        (RatOneChain.dart_edge_mem_unorientedSupport_iff.mpr hxy)
    · have hrev_geo : p.reverse.IsGeodesic := by
        change p.reverse.length = X.dist y x
        rw [Walk.length_reverse, SimpleGraph.dist_comm]
        exact hp
      have hsupp_eq : { w : V | w ∈ p.reverse.support } = { w : V | w ∈ p.support } := by
        ext w
        simp [Walk.support_reverse]
      rw [← hsupp_eq]
      exact unorientedSupport_rawStraighten_subset_edgeNbhd hδ hGrom hrips hrev_geo
        (RatOneChain.dart_edge_mem_unorientedSupport_iff.mpr hyx)
  · rw [mineyevBicombing_def, RatOneChain.l1Norm_smul]
    have h1 := l1Norm_rawStraighten_le hδ hGrom x y
    have h2 := l1Norm_rawStraighten_le hδ hGrom y x
    rw [SimpleGraph.dist_comm] at h2
    have htri := RatOneChain.l1Norm_sub_le (rawStraighten X δ x y) (rawStraighten X δ y x)
    have habs : |((1 / 2 : ℚ) : ℝ)| = (1 / 2 : ℝ) := by norm_num
    rw [habs]
    linarith

/-- `mineyevBicombing X δ` satisfies `(GSB5)` (`SimpleGraph.HasBoundedDefect`) via three-fold
cyclic cancellation around the symmetric tripod center of `(a, b, c)`. -/
theorem hasBoundedDefect_mineyevBicombing {V : Type*} {X : SimpleGraph V} [LocallyFinite X]
    [Fact X.Connected] (hqt : X.IsQuasiTransitive) {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) :
    X.HasBoundedDefect (mineyevBicombing X δ) := by
  obtain ⟨C_leg, hCleg_nn, hleg⟩ := exists_l1Norm_rawStraighten_leg_sub_le hqt hδ hGrom hrips
  refine ⟨(3 / 2 : ℝ) * C_leg, by positivity, fun a b c ↦ ?_⟩
  obtain ⟨m, ⟨pac, hpac, hdac⟩, ⟨pab, hpab, hdab⟩, ⟨pbc, hpbc, hdbc⟩, hab, hbc, hca⟩ :=
    hrips.exists_tripod_center hδ a b c
  have hcyc : (2 : ℚ) •
      (mineyevBicombing X δ a b + mineyevBicombing X δ b c + mineyevBicombing X δ c a) =
      legDiff X δ c b a m + legDiff X δ a c b m + legDiff X δ b a c m := by
    rw [mineyevBicombing_def, mineyevBicombing_def, mineyevBicombing_def,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have h2half : (2 : ℚ) * (1 / 2 : ℚ) = 1 := by norm_num
    rw [h2half, one_smul, one_smul, one_smul]
    dsimp only [legDiff]
    abel
  have hl1_2 := congrArg RatOneChain.l1Norm hcyc
  rw [RatOneChain.l1Norm_smul] at hl1_2
  have habs2 : |((2 : ℚ) : ℝ)| = 2 := by norm_num
  rw [habs2] at hl1_2
  have hpac_ca : pac ∈ X.geodesicInterval c a := by
    rwa [X.geodesicInterval_comm]
  have hl_cba : (legDiff X δ c b a m).l1Norm ≤ C_leg :=
    hleg c b a m ⟨pac, hpac_ca, hdac⟩
      (by
        rw [SimpleGraph.dist_comm (u := b) (v := m), SimpleGraph.dist_comm (u := m) (v := a),
          SimpleGraph.dist_comm (u := b) (v := a)]
        omega)
  have hl_acb : (legDiff X δ a c b m).l1Norm ≤ C_leg :=
    hleg a c b m ⟨pab, hpab, hdab⟩
      (by
        rw [SimpleGraph.dist_comm (u := c) (v := m), SimpleGraph.dist_comm (u := m) (v := b),
          SimpleGraph.dist_comm (u := c) (v := b)]
        omega)
  have hl_bac : (legDiff X δ b a c m).l1Norm ≤ C_leg :=
    hleg b a c m ⟨pbc, hpbc, hdbc⟩
      (by
        rw [SimpleGraph.dist_comm (u := a) (v := m), SimpleGraph.dist_comm (u := m) (v := c),
          SimpleGraph.dist_comm (u := a) (v := c)]
        omega)
  have htri1 := RatOneChain.l1Norm_add_le
    (legDiff X δ c b a m + legDiff X δ a c b m) (legDiff X δ b a c m)
  have htri2 := RatOneChain.l1Norm_add_le (legDiff X δ c b a m) (legDiff X δ a c b m)
  linarith

/-- `mineyevBicombing X δ` is a globally stable rational bicombing (`(GSB1)`--`(GSB5)`). -/
theorem isGloballyStableBicombing_mineyevBicombing {V : Type*} {X : SimpleGraph V}
    [LocallyFinite X] [Fact X.Connected] (hqt : X.IsQuasiTransitive) {δ : ℕ} (hδ : 1 ≤ δ)
    (hGrom : Metric.IsGromovHyperbolicWith (δ : ℝ) X.WithGraphDist)
    (hrips : X.IsRipsHyperbolicWith δ) :
    X.IsGloballyStableBicombing (mineyevBicombing X δ) :=
  ⟨isRatBicombing_mineyevBicombing hδ hGrom,
    ⟨20 * (30 * δ) + 1, 2, isQuasigeodesicBicombingWith_mineyevBicombing hδ hGrom hrips⟩,
    isEquivariantBicombing_mineyevBicombing X δ,
    isAntisymmetricBicombing_mineyevBicombing X δ,
    hasBoundedDefect_mineyevBicombing hqt hδ hGrom hrips⟩

universe u

/-- **Homological Straightening Theorem**: every locally finite connected Gromov hyperbolic simple
graph `X` on `V : Type u` with quasi-transitive automorphism group supports a globally stable
rational bicombing. -/
theorem exists_isGloballyStableBicombing_of_isGromovHyperbolic {V : Type u} (X : SimpleGraph V)
    [X.LocallyFinite] [Fact X.Connected] [Metric.IsGromovHyperbolic X.WithGraphDist]
    (hqt : X.IsQuasiTransitive) :
    ∃ q : V → V → X.RatOneChain, X.IsGloballyStableBicombing q := by
  obtain ⟨δ, hδ, hGrom, hrips⟩ := exists_rips_and_gromov_nat X
  exact ⟨mineyevBicombing X δ, isGloballyStableBicombing_mineyevBicombing hqt hδ hGrom hrips⟩

end MineyevBicombing

end SimpleGraph
