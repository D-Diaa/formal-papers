module

public import PaperLib.Geometry.Convex.CentroaffineSupport.SupportLaplacianIBP

/-!
# The Local Brunn–Minkowski Inequality on $\mathbb{S}^n$

This module proves the centroaffine local Brunn–Minkowski inequality on the unit sphere
$\mathbb{S}^n \subset \mathbb{R}^{n+1}$ ($n \ge 1$) for smooth strictly convex bodies
$K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, together with a concrete total-mass
witness on `EuclideanSpace ℝ (Fin 2)` (equality characterization and the gradient-to-Laplacian
Poincaré bound are developed in
`PaperLib.Geometry.Convex.CentroaffineSupport.BrunnMinkowskiEquality`):

- **Local Brunn–Minkowski inequality on $\mathbb{S}^n$**:
  `ConvexBody.localBrunnMinkowski_sphere`: for $f \in C^1(\mathbb{S}^n)$,
  $$n \int_{\mathbb{S}^n} f(x)^2\,\mathrm{d}V_K(x) \le
    \int_{\mathbb{S}^n} \mathcal{E}_K(f, f)(x)\,\mathrm{d}V_K(x) +
    \frac{n \left(\int_{\mathbb{S}^n} f(x)\,\mathrm{d}V_K(x)\right)^2}{V_K(\mathbb{S}^n)}.$$
- **Concrete witness**: `ConvexBody.coneVolumeMeasure_unitBall_fin_two_real_univ`.

## Main declarations

- `ConvexBody.localBrunnMinkowski_sphere`
- `ConvexBody.coneVolumeMeasure_unitBall_fin_two_real_univ`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Manifold Matrix Pointwise
open scoped RealInnerProductSpace

namespace ConvexBody

section LocalBrunnMinkowski

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma sphere_compactSpace {E : Type*} [NormedAddCommGroup E] [ProperSpace E] :
    CompactSpace (Metric.sphere (0 : E) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

/-- The tangent hyperplane $(\mathbb{R} x)^\perp$ at any point $x \in \mathbb{S}^n \subset
\mathbb{R}^{n+1}$ has real dimension $n$. -/
lemma finrank_orth_sphere {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Module.finrank ℝ (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ = n := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))
  rw [finrank_span_singleton (sphere_val_ne_zero x), finrank_euclideanSpace_fin] at h1; omega

private lemma continuousOn_fderiv_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} (hF : ContDiffOn ℝ 2 F ({0}ᶜ : Set E)) :
    ContinuousOn (fun z : E ↦ fderiv ℝ (gradient F) z) ({0}ᶜ : Set E) :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hz ↦ ((hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      le_rfl).contDiffWithinAt)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
    le_rfl

private lemma integrable_of_continuous_sphere {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace (Metric.sphere (0 : E) 1)] [OpensMeasurableSpace (Metric.sphere (0 : E) 1)]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ]
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f) : Integrable f μ :=
  let _ : CompactSpace (Metric.sphere (0 : E) 1) := sphere_compactSpace
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def mulHomogC2 {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) : homogC2Submodule (n + 1) :=
  ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z,
    mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf, supportMul_homog K f⟩⟩

private lemma tendsto_of_bound_one_div_add_one {α : Type*} [PseudoMetricSpace α] {u : ℕ → α}
    {a : α} (h : ∀ k : ℕ, dist (u k) a < 1 / ((k : ℝ) + 1)) : Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
  refine ⟨N, fun k hk ↦ (h k).trans ?_⟩
  have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1

/-- **Small $C^2_+$ radial perturbation**: for a $C^2_+$ convex body `K` with
$0 \in \mathrm{int}(K)$ and any `H : homogC2Submodule (n + 1)`, there exists $\delta > 0$ such that
for $|t| < \delta$, $h_K + t H$ is the support function of a $C^2_+$ convex body $K_t$ with
$0 \in \mathrm{int}(K_t)$. -/
lemma exists_pos_isC2Plus_add_smul_homogC2 {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (H : homogC2Submodule (n + 1)) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ Kt : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
        Kt.IsC2Plus ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (Kt : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        Kt.innerSupportFun = K.innerSupportFun + t • H.1 := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := sphere_compactSpace
  have hS_ne : (Set.univ : Set S).Nonempty :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩, Set.mem_univ _⟩
  obtain ⟨x_min, _, hx_min⟩ := isCompact_univ.exists_isMinOn hS_ne
    ((isC2Plus_iff.mp hK).1.continuousOn.comp_continuous continuous_subtype_val
      sphere_val_ne_zero).continuousOn
  set mh := K.innerSupportFun (x_min : E)
  have hmh_pos : 0 < mh := (zero_mem_interior_iff_forall_sphere_pos K).mp h0 x_min
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn
    (homogC2RestrictSphere (n + 1) H).continuous.continuousOn
  let P : Set (S × S) := {p | ⟪(p.1 : E), (p.2 : E)⟫ = 0}
  have hP_closed : IsClosed P :=
    isClosed_eq ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hP_ne : P.Nonempty := by
    let e₀ : S := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin (n + 1)) 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let e₁ : S := ⟨EuclideanSpace.single (⟨1, by omega⟩ : Fin (n + 1)) 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    refine ⟨(e₀, e₁), ?_⟩
    change ⟪EuclideanSpace.single (⟨0, by omega⟩ : Fin (n + 1)) (1 : ℝ),
      EuclideanSpace.single (⟨1, by omega⟩ : Fin (n + 1)) (1 : ℝ)⟫ = 0
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (by simp), mul_zero]
  have hq_cont (F : E → ℝ) (hF : ContDiffOn ℝ 2 F ({0}ᶜ : Set E)) :
      Continuous fun p : S × S ↦ ⟪fderiv ℝ (gradient F) (p.1 : E) (p.2 : E), (p.2 : E)⟫ :=
    (((continuousOn_fderiv_gradient hF).comp_continuous
      (continuous_subtype_val.comp continuous_fst) fun p ↦ sphere_val_ne_zero p.1).clm_apply
        (continuous_subtype_val.comp continuous_snd)).inner
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    hP_closed.isCompact.exists_isMinOn hP_ne
      (hq_cont K.innerSupportFun (isC2Plus_iff.mp hK).1).continuousOn
  set mA := ⟪fderiv ℝ (gradient K.innerSupportFun) (p_min.1 : E) (p_min.2 : E), (p_min.2 : E)⟫
  have hmA_pos : 0 < mA := by
    have hv_orth : (p_min.2 : E) ∈ (ℝ ∙ (p_min.1 : E))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp_min_mem
    exact (isC2Plus_iff.mp hK).2 p_min.1 ⟨(p_min.2 : E), hv_orth⟩
      fun h0' ↦ sphere_val_ne_zero p_min.2 (congrArg Subtype.val h0')
  have hH_mem := mem_homogC2Submodule_iff.mp H.2
  obtain ⟨MA, hMA⟩ := hP_closed.isCompact.exists_bound_of_continuousOn
    (hq_cont H.1 hH_mem.1).continuousOn
  set δ := min (mh / (max Mh 0 + 1)) (mA / (max MA 0 + 1))
  refine ⟨δ, lt_min (by positivity) (by positivity), fun t ht ↦ ?_⟩
  let Ft : E → ℝ := fun z ↦ K.innerSupportFun z + t * H.1 z
  have hFt_diff : ContDiffOn ℝ 2 Ft ({0}ᶜ : Set E) :=
    (isC2Plus_iff.mp hK).1.add (contDiffOn_const.mul hH_mem.1)
  have hFt_hom : ∀ z (c : ℝ), 0 ≤ c → Ft (c • z) = c * Ft z := fun z c hc ↦ by
    dsimp only [Ft]; rw [K.innerSupportFun_smul_of_nonneg z hc, hH_mem.2 z c hc]; ring
  have hFt_grad (z : E) (hz : z ≠ 0) :
      fderiv ℝ (gradient Ft) z =
        fderiv ℝ (gradient K.innerSupportFun) z + t • fderiv ℝ (gradient H.1) z := by
    have hev : gradient Ft =ᶠ[𝓝 z]
        fun y : E ↦ gradient K.innerSupportFun y + t • gradient H.1 y := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with y hy
      have hdK := (((isC2Plus_iff.mp hK).1.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hy)).differentiableAt
        (by norm_num)).hasGradientAt.hasFDerivAt
      have hdH := ((hH_mem.1.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hy)).differentiableAt
        (by norm_num)).hasGradientAt.hasFDerivAt
      exact (hasGradientAt_iff_hasFDerivAt.mpr (by
        convert hdK.add (hdH.const_mul t) using 1; ext w; simp)).gradient
    rw [hev.fderiv_eq]
    have hgK :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp z
      ((((isC2Plus_iff.mp hK).1.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
        le_rfl).differentiableAt one_ne_zero)
    have hgH :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp z
      (((hH_mem.1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
        le_rfl).differentiableAt one_ne_zero)
    exact (hgK.hasFDerivAt.add (hgH.hasFDerivAt.const_smul t)).fderiv
  have hFt_hess_pos (x : S) (v : (ℝ ∙ (x : E))ᗮ) (hv : v ≠ 0) :
      0 < ⟪fderiv ℝ (gradient Ft) (x : E) (v : E), (v : E)⟫ := by
    have hnv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv)
    let u : S := ⟨‖(v : E)‖⁻¹ • (v : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv_pos.le),
        inv_mul_cancel₀ hnv_pos.ne']⟩
    have hxu : (x, u) ∈ P := by
      change ⟪(x : E), ‖(v : E)‖⁻¹ • (v : E)⟫ = 0
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2,
        mul_zero]
    have hv_eq : (v : E) = ‖(v : E)‖ • (u : E) := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnv_pos.ne', one_smul]
    rw [hFt_grad (x : E) (sphere_val_ne_zero x)]
    have hquad :
        ⟪(fderiv ℝ (gradient K.innerSupportFun) (x : E) + t • fderiv ℝ (gradient H.1) (x : E))
            (v : E), (v : E)⟫ =
          ‖(v : E)‖ ^ 2 *
            (⟪fderiv ℝ (gradient K.innerSupportFun) (x : E) (u : E), (u : E)⟫ +
              t * ⟪fderiv ℝ (gradient H.1) (x : E) (u : E), (u : E)⟫) := by
      conv_lhs => rw [hv_eq]
      simp only [add_apply, smul_apply, map_smul,
        inner_add_left, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hquad]
    have hH_le : |⟪fderiv ℝ (gradient H.1) (x : E) (u : E), (u : E)⟫| ≤ max MA 0 :=
      (Real.norm_eq_abs _ ▸ hMA (x, u) hxu).trans (le_max_left MA 0)
    have ht_mul : |t| * (max MA 0 + 1) < mA :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le ht (min_le_right _ _))
    have hprod : |t * ⟪fderiv ℝ (gradient H.1) (x : E) (u : E), (u : E)⟫| ≤
        |t| * (max MA 0 + 1) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    have hmA_le : mA ≤ ⟪fderiv ℝ (gradient K.innerSupportFun) (x : E) (u : E), (u : E)⟫ :=
      hp_min hxu
    refine mul_pos (sq_pos_of_pos hnv_pos) ?_
    linarith [(abs_le.mp hprod).1]
  have hfin_ge : 2 ≤ Module.finrank ℝ E := by
    dsimp only [E]; rw [finrank_euclideanSpace_fin]; omega
  let Kt : ConvexBody E := ofInnerSupportFun Ft hFt_hom
    (subadd_of_tangentialHessian_nonneg hfin_ge hFt_diff hFt_hom
      fun x v ↦ by
        by_cases hv : v = 0
        · subst hv; simp
        · exact (hFt_hess_pos x v hv).le)
  have hKt_supp : Kt.innerSupportFun = K.innerSupportFun + t • H.1 := by
    rw [innerSupportFun_ofInnerSupportFun]; rfl
  refine ⟨Kt, isC2Plus_iff.mpr ⟨hKt_supp ▸ hFt_diff, fun x v hv ↦ by
    rw [hKt_supp]; exact hFt_hess_pos x v hv⟩, ?_, hKt_supp⟩
  rw [zero_mem_interior_iff_forall_sphere_pos]; intro x
  rw [hKt_supp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hH_le : |H.1 (x : E)| ≤ max Mh 0 := by
    have h1 := (Real.norm_eq_abs _ ▸ hMh x (Set.mem_univ x)).trans (le_max_left Mh 0)
    rwa [homogC2RestrictSphere_apply] at h1
  have ht_mul : |t| * (max Mh 0 + 1) < mh :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le ht (min_le_left _ _))
  have hprod : |t * H.1 (x : E)| ≤ |t| * (max Mh 0 + 1) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
  have hmh_le : mh ≤ K.innerSupportFun (x : E) := hx_min (Set.mem_univ x)
  linarith [(abs_le.mp hprod).1]

/-- Reversed Cauchy–Schwarz inequality for the constant-body mixed bilinear form `Q` of
`(K, ..., K)` when `0 ∈ int(K)`. -/
lemma mixedC2BilinForm_const_mul_self_le_sq {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (H : homogC2Submodule (n + 1)) :
    let Q := mixedC2BilinForm (by omega : 2 ≤ n + 1) (fun _ ↦ K)
    let hK_elem : homogC2Submodule (n + 1) :=
      ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
    Q H H * Q hK_elem hK_elem ≤ Q H hK_elem ^ 2 := by
  intro Q hK_elem
  obtain ⟨δ, hδ_pos, hpert⟩ := exists_pos_isC2Plus_add_smul_homogC2 hn hK h0 H
  let t := δ / 2; have ht_pos : 0 < t := half_pos hδ_pos
  obtain ⟨Kt, hKt_c2, _, hKt_supp⟩ := hpert t (by rw [abs_of_pos ht_pos]; exact half_lt_self hδ_pos)
  let hKt_elem : homogC2Submodule (n + 1) :=
    ⟨Kt.innerSupportFun, hKt_c2.innerSupportFun_mem_homogC2Submodule⟩
  have hKt_eq : hKt_elem = hK_elem + t • H := Subtype.ext hKt_supp
  have hsym := (mixedC2BilinForm_isSymm (by omega : 2 ≤ n + 1) (fun _ : Fin ((n + 1) - 2) ↦ K)).eq
  have haf := mixedVolume_afTuple_sq_ge_mul (by omega : 2 ≤ n + 1) Kt K (fun _ ↦ K)
  rw [← mixedC2BilinForm_apply_innerSupportFun (by omega : 2 ≤ n + 1) _ hKt_c2 hKt_c2,
    ← mixedC2BilinForm_apply_innerSupportFun (by omega : 2 ≤ n + 1) _ hK hK,
    ← mixedC2BilinForm_apply_innerSupportFun (by omega : 2 ≤ n + 1) _ hKt_c2 hK] at haf
  change Q hKt_elem hKt_elem * Q hK_elem hK_elem ≤ Q hKt_elem hK_elem ^ 2 at haf
  rw [hKt_eq, map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hsym hK_elem H] at haf
  change ((Q hK_elem) hK_elem + t * (Q H) hK_elem +
      t * ((Q H) hK_elem + t * (Q H) H)) * (Q hK_elem) hK_elem ≤
    ((Q hK_elem) hK_elem + t * (Q H) hK_elem) ^ 2 at haf
  have hquad : t ^ 2 * ((Q H) H * (Q hK_elem) hK_elem) ≤ t ^ 2 * ((Q H) hK_elem ^ 2) := by
    have hexp :
        ((Q hK_elem) hK_elem + t * (Q H) hK_elem +
            t * ((Q H) hK_elem + t * (Q H) H)) * (Q hK_elem) hK_elem -
          ((Q hK_elem) hK_elem + t * (Q H) hK_elem) ^ 2 =
        t ^ 2 * ((Q H) H * (Q hK_elem) hK_elem - (Q H) hK_elem ^ 2) := by ring
    linarith
  exact le_of_mul_le_mul_left hquad (sq_pos_of_pos ht_pos)

private lemma localBrunnMinkowski_sphere_of_contMDiff_two {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (n : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        f x ^ 2 ∂K.coneVolumeMeasure ≤
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) +
        (n : ℝ) * (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x ∂K.coneVolumeMeasure) ^ 2 / (K.coneVolumeMeasure Set.univ).toReal := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have : CompactSpace S := sphere_compactSpace; have _ := hK.isFiniteMeasure_coneVolumeMeasure
  let Q := mixedC2BilinForm (by omega : 2 ≤ n + 1) (fun _ ↦ K)
  let hK_elem : homogC2Submodule (n + 1) :=
    ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
  let Hf := mulHomogC2 hK hf
  have hQ_ff := mixedC2BilinForm_eq_integral_supportLaplacian hn hK h0 hf hf
  change (n : ℝ) * ((n : ℝ) + 1) * Q Hf Hf =
    ∫ x : S, f x * (K.supportLaplacian f x + (n : ℝ) * f x) ∂K.coneVolumeMeasure at hQ_ff
  have hibp := integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing hn hK h0 hf hf
  change ∫ x : S, f x * K.supportLaplacian f x ∂K.coneVolumeMeasure =
    -∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure at hibp
  have hrew_ff : (fun x : S ↦ f x * (K.supportLaplacian f x + (n : ℝ) * f x)) =
      fun x : S ↦ f x * K.supportLaplacian f x + (n : ℝ) * f x ^ 2 := by funext x; ring
  have hint_ff1 : Integrable (fun x : S ↦ f x * K.supportLaplacian f x) K.coneVolumeMeasure :=
    integrable_of_continuous_sphere _ (hf.continuous.mul (hK.continuous_supportLaplacian hf))
  have hint_ff2 : Integrable (fun x : S ↦ (n : ℝ) * f x ^ 2) K.coneVolumeMeasure :=
    integrable_of_continuous_sphere _ (continuous_const.mul (hf.continuous.pow 2))
  rw [hrew_ff, integral_add hint_ff1 hint_ff2, integral_const_mul, hibp] at hQ_ff
  have hQ_f1 := mixedC2BilinForm_eq_integral_supportLaplacian hn hK h0 hf
    (contMDiff_const (c := (1 : ℝ)))
  have h1_elem :
      (⟨fun z ↦ K.innerSupportFun z *
          Metric.sphereZeroHomogExt (fun _ : S ↦ (1 : ℝ)) z,
        mem_homogC2Submodule_iff.mpr
          ⟨supportMul_contDiffOn hK (contMDiff_const (c := (1 : ℝ))),
           supportMul_homog K (fun _ : S ↦ (1 : ℝ))⟩⟩ :
        homogC2Submodule (n + 1)) = hK_elem :=
    homogC2Submodule_ext_sphere fun x ↦ by
      dsimp only [hK_elem]; rw [Metric.sphereZeroHomogExt_coe_sphere, mul_one]
  rw [h1_elem] at hQ_f1
  simp only [hK.supportLaplacian_const (1 : ℝ), zero_add, mul_one] at hQ_f1
  have hQ_11 := mixedC2BilinForm_eq_integral_supportLaplacian hn hK h0
    (contMDiff_const (c := (1 : ℝ))) (contMDiff_const (c := (1 : ℝ)))
  rw [h1_elem] at hQ_11
  simp only [hK.supportLaplacian_const (1 : ℝ), zero_add, mul_one, one_mul, integral_const,
    smul_eq_mul] at hQ_11
  have haf := mixedC2BilinForm_const_mul_self_le_sq hn hK h0 Hf
  change Q Hf Hf * Q hK_elem hK_elem ≤
      Q ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z,
          mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf, supportMul_homog K f⟩⟩
        hK_elem ^ 2 at haf
  have hscaled :
      ((n : ℝ) * ((n : ℝ) + 1) * Q Hf Hf) * ((n : ℝ) * ((n : ℝ) + 1) * Q hK_elem hK_elem) ≤
        ((n : ℝ) * ((n : ℝ) + 1) *
          Q ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z,
              mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf, supportMul_homog K f⟩⟩
            hK_elem) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) * ((n : ℝ) + 1))]
  rw [hQ_ff, hQ_11, hQ_f1] at hscaled
  simp only [mul_comm _ (n : ℝ), integral_const_mul] at hscaled
  have hV_pos := coneVolumeMeasure_real_univ_pos hK h0
  have hcancel :
      ((-∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) +
          (n : ℝ) * ∫ x : S, f x ^ 2 ∂K.coneVolumeMeasure) *
        K.coneVolumeMeasure.real Set.univ ≤
      (n : ℝ) * (∫ x : S, f x ∂K.coneVolumeMeasure) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (n : ℝ))
    calc (n : ℝ) * (((-∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) +
              (n : ℝ) * ∫ x : S, f x ^ 2 ∂K.coneVolumeMeasure) *
            K.coneVolumeMeasure.real Set.univ)
        = ((-∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) +
              (n : ℝ) * ∫ x : S, f x ^ 2 ∂K.coneVolumeMeasure) *
            ((n : ℝ) * K.coneVolumeMeasure.real Set.univ) := by ring
      _ ≤ ((n : ℝ) * ∫ x : S, f x ∂K.coneVolumeMeasure) ^ 2 := hscaled
      _ = (n : ℝ) * ((n : ℝ) * (∫ x : S, f x ∂K.coneVolumeMeasure) ^ 2) := by ring
  have hdiv :
      (-∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) +
          (n : ℝ) * ∫ x : S, f x ^ 2 ∂K.coneVolumeMeasure ≤
        (n : ℝ) * (∫ x : S, f x ∂K.coneVolumeMeasure) ^ 2 /
          K.coneVolumeMeasure.real Set.univ :=
    (le_div_iff₀ hV_pos).mpr hcancel
  rw [Measure.real_def] at hdiv; linarith

/-- **Cubic-remainder expansion of $\det(A + t B)$**: when $n \ge 2$ and the first-order mixed
discriminant $D(B, A, \dots, A)$ vanishes, $\det(A[h_K]_y + t A[H]_y)$ expands as
$\det A + \binom{n}{2} d_2\,t^2 + t^3 R(t)$. -/
lemma det_tangentialHessian_add_smul_expansion {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}
    (H : homogC2Submodule (n + 1))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hd1 : LinearMap.mixedDiscriminant
      (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) ↦
        if j.1 = 0 then tangentialHessian H.1 (y : EuclideanSpace ℝ (Fin (n + 1)))
        else tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1)))) = 0)
    (t : ℝ) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let A := tangentialHessian K.innerSupportFun (y : E)
    let B := tangentialHessian H.1 (y : E)
    let d₂ := LinearMap.mixedDiscriminant
      (fun j : Fin (Module.finrank ℝ (ℝ ∙ (y : E))ᗮ) ↦ if j.1 ≤ 1 then B else A)
    LinearMap.det (A + t • B) =
      LinearMap.det A + t ^ 2 * ((n.choose 2 : ℝ) * d₂) +
        t ^ 3 * ∑ j ∈ Finset.univ.filter (fun j : Fin n → Fin 2 ↦
            3 ≤ (Finset.univ.filter fun i : Fin n ↦ j i = 1).card),
          LinearMap.mixedDiscriminant (fun i ↦
            if j (finCongr (finrank_orth_sphere y) i) = 0 then A else B) *
          t ^ ((Finset.univ.filter fun i : Fin n ↦ j i = 1).card - 3) := by
  intro E A B d₂
  let W := (ℝ ∙ (y : E))ᗮ
  have hsum_op : A + t • B =
      ∑ r : Fin 2, (if r = 0 then (1 : ℝ) else t) • (if r = 0 then A else B) := by
    rw [Fin.sum_univ_two]; simp
  rw [hsum_op, det_sum_smul_eq_sum_linearMap_mixedDiscriminant (finrank_orth_sphere y)]
  let cnt (j : Fin n → Fin 2) : ℕ := (Finset.univ.filter fun i : Fin n ↦ j i = 1).card
  have hprod (j : Fin n → Fin 2) :
      (∏ i : Fin n, if j i = 0 then (1 : ℝ) else t) = t ^ cnt j := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ j i = 1)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j i = 1),
        (if j i = 0 then (1 : ℝ) else t) = t ^ cnt j := by
      have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ j i = 1),
          (if j i = 0 then (1 : ℝ) else t) = t := fun i hi ↦ by
        have hji : j i = 1 := (Finset.mem_filter.mp hi).2; simp [hji]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬j i = 1),
        (if j i = 0 then (1 : ℝ) else t) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hji : j i ≠ 1 := (Finset.mem_filter.mp hi).2
        have hji0 : j i = 0 := by
          rcases Fin.exists_fin_two.mp ⟨j i, rfl⟩ with h | h
          · exact h
          · exact absurd h hji
        simp [hji0]
    rw [h1, h2, mul_one]
  simp_rw [hprod]
  let term (j : Fin n → Fin 2) : ℝ :=
    LinearMap.mixedDiscriminant (fun i ↦
      if j (finCongr (finrank_orth_sphere y) i) = 0 then A else B) * t ^ cnt j
  change ∑ j : Fin n → Fin 2, term j = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n → Fin 2 ↦ cnt j = 0),
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun j ↦ ¬cnt j = 0) (fun j ↦ cnt j = 1),
    ← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ.filter fun j ↦ ¬cnt j = 0).filter fun j ↦ ¬cnt j = 1) (fun j ↦ cnt j = 2)]
  have hs0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n → Fin 2 ↦ cnt j = 0), term j) =
      LinearMap.det A := by
    have hfilt : Finset.univ.filter (fun j : Fin n → Fin 2 ↦ cnt j = 0) = {fun _ ↦ 0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, cnt,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      refine ⟨fun hzero ↦ funext fun i ↦ ?_, fun hzero i _ ↦ by simp [hzero]⟩
      rcases Fin.exists_fin_two.mp ⟨j i, rfl⟩ with h | h
      · exact h
      · exact absurd h (by simp_all)
    rw [hfilt, Finset.sum_singleton]
    simp [term, cnt, LinearMap.mixedDiscriminant_const]
  have hs1 : (∑ j ∈ (Finset.univ.filter fun j : Fin n → Fin 2 ↦ ¬cnt j = 0).filter
      (fun j ↦ cnt j = 1), term j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hc1 : cnt j = 1 := (Finset.mem_filter.mp hj).2
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hc1
    let i₀ : Fin (Module.finrank ℝ W) := (finCongr (finrank_orth_sphere y)).symm a₀
    have hfun : (fun i : Fin (Module.finrank ℝ W) ↦
        if j (finCongr (finrank_orth_sphere y) i) = 0 then A else B) =
        Function.update (fun _ ↦ A) i₀ B := by
      funext i; by_cases hi : i = i₀
      · subst hi; have hmem : a₀ ∈ Finset.univ.filter (fun r : Fin n ↦ j r = 1) := by
          rw [ha₀]; exact Finset.mem_singleton_self a₀
        have hja : j a₀ = 1 := (Finset.mem_filter.mp hmem).2
        simp [i₀, hja]
      · have hne : finCongr (finrank_orth_sphere y) i ≠ a₀ := fun h ↦
          hi ((finCongr (finrank_orth_sphere y)).symm_apply_eq.mpr h.symm).symm
        have hnotmem : finCongr (finrank_orth_sphere y) i ∉
            Finset.univ.filter (fun r : Fin n ↦ j r = 1) := by
          rw [ha₀, Finset.mem_singleton]; exact hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
        have hj0 : j (Fin.cast (finrank_orth_sphere y) i) = 0 := by
          rcases Fin.exists_fin_two.mp ⟨j (Fin.cast (finrank_orth_sphere y) i), rfl⟩ with h | h
          · exact h
          · exact absurd h hnotmem
        simp [hj0, Function.update_of_ne hi]
    have hmd0 : LinearMap.mixedDiscriminant (Function.update (fun _ ↦ A) i₀ B) = 0 := by
      let z₀ : Fin (Module.finrank ℝ W) := ⟨0, by rw [finrank_orth_sphere y]; omega⟩
      have hupd0 : (fun r : Fin (Module.finrank ℝ W) ↦ if r.1 = 0 then B else A) =
          Function.update (fun _ ↦ A) z₀ B := by
        funext r; by_cases hr : r = z₀
        · subst hr; simp [z₀]
        · simp [hr, show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
      rw [hupd0] at hd1
      have hcomp_swap :
          (Function.update (fun _ : Fin (Module.finrank ℝ W) ↦ A) z₀ B) ∘ Equiv.swap z₀ i₀ =
            Function.update (fun _ ↦ A) i₀ B := by
        funext r; rw [Function.comp_apply]
        by_cases hr : r = i₀
        · subst hr; simp
        · by_cases hrz : r = z₀
          · subst hrz
            rw [Equiv.swap_apply_left, Function.update_of_ne hr, Function.update_of_ne (Ne.symm hr)]
          · rw [Equiv.swap_apply_of_ne_of_ne hrz hr, Function.update_of_ne hrz,
              Function.update_of_ne hr]
      rw [← hcomp_swap, LinearMap.mixedDiscriminant_comp_perm, hd1]
    dsimp only [term]; rw [hfun, hmd0, zero_mul]
  have hs2 :
      (∑ j ∈ ((Finset.univ.filter fun j : Fin n → Fin 2 ↦ ¬cnt j = 0).filter
          fun j ↦ ¬cnt j = 1).filter (fun j ↦ cnt j = 2), term j) =
        t ^ 2 * ((n.choose 2 : ℝ) * d₂) := by
    have hfilt_eq :
        ((Finset.univ.filter fun j : Fin n → Fin 2 ↦ ¬cnt j = 0).filter
          fun j ↦ ¬cnt j = 1).filter (fun j ↦ cnt j = 2) =
        Finset.univ.filter (fun j : Fin n → Fin 2 ↦ cnt j = 2) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt_eq]
    have hterm2 : ∀ j ∈ Finset.univ.filter (fun j : Fin n → Fin 2 ↦ cnt j = 2),
        term j = d₂ * t ^ 2 := by
      intro j hj
      have hc2 : cnt j = 2 := (Finset.mem_filter.mp hj).2
      obtain ⟨a₁, a₂, ha12, ha⟩ := Finset.card_eq_two.mp hc2
      let i₁ : Fin (Module.finrank ℝ W) := (finCongr (finrank_orth_sphere y)).symm a₁
      let i₂ : Fin (Module.finrank ℝ W) := (finCongr (finrank_orth_sphere y)).symm a₂
      have hi12 : i₁ ≠ i₂ := fun h ↦ ha12 ((finCongr (finrank_orth_sphere y)).symm.injective h)
      let z₀ : Fin (Module.finrank ℝ W) := ⟨0, by rw [finrank_orth_sphere y]; omega⟩
      let z₁ : Fin (Module.finrank ℝ W) := ⟨1, by rw [finrank_orth_sphere y]; omega⟩
      have hz01 : z₀ ≠ z₁ := fun h ↦ by have := congrArg Fin.val h; simp [z₀, z₁] at this
      let σ₁ := Equiv.swap z₀ i₁
      let σ₂ := Equiv.swap z₁ (σ₁ i₂)
      let τ : Equiv.Perm (Fin (Module.finrank ℝ W)) := σ₂.trans σ₁
      have hτ0 : τ z₀ = i₁ := by
        have hne_z0 : z₀ ≠ σ₁ i₂ := by
          intro h
          have h1 : σ₁ z₀ = σ₁ (σ₁ i₂) := congrArg σ₁ h
          rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
          exact hi12 h1
        change σ₁ (σ₂ z₀) = i₁
        rw [Equiv.swap_apply_of_ne_of_ne hz01 hne_z0, Equiv.swap_apply_left]
      have hτ1 : τ z₁ = i₂ := by
        change σ₁ (σ₂ z₁) = i₂
        rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
      have hcomp : (fun i : Fin (Module.finrank ℝ W) ↦
          if j (finCongr (finrank_orth_sphere y) i) = 0 then A else B) ∘ τ =
          fun i ↦ if i.1 ≤ 1 then B else A := by
        funext i; rw [Function.comp_apply]
        by_cases hi : i.1 ≤ 1
        · have hi_cases : i = z₀ ∨ i = z₁ := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h0 | h1
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h1)
          have hmem_s : finCongr (finrank_orth_sphere y) (τ i) ∈
              Finset.univ.filter (fun r : Fin n ↦ j r = 1) := by
            rw [ha, Finset.mem_insert, Finset.mem_singleton]
            rcases hi_cases with rfl | rfl
            · exact Or.inl (by simp [hτ0, i₁])
            · exact Or.inr (by simp [hτ1, i₂])
          have hji : j (Fin.cast (finrank_orth_sphere y) (τ i)) = 1 :=
            (Finset.mem_filter.mp hmem_s).2
          simp [hi, hji]
        · have hi_ne0 : i ≠ z₀ := fun h ↦ hi (by simp [h, z₀])
          have hi_ne1 : i ≠ z₁ := fun h ↦ hi (by simp [h, z₁])
          have hnotmem : finCongr (finrank_orth_sphere y) (τ i) ∉
              Finset.univ.filter (fun r : Fin n ↦ j r = 1) := by
            rw [ha, Finset.mem_insert, Finset.mem_singleton]
            rintro (h1 | h2)
            · exact hi_ne0 (τ.injective (hτ0.symm ▸ (finCongr (finrank_orth_sphere y)).injective
                (by simpa [i₁] using h1)))
            · exact hi_ne1 (τ.injective (hτ1.symm ▸ (finCongr (finrank_orth_sphere y)).injective
                (by simpa [i₂] using h2)))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotmem
          have hj0 : j (Fin.cast (finrank_orth_sphere y) (τ i)) = 0 := by
            rcases Fin.exists_fin_two.mp ⟨j (Fin.cast (finrank_orth_sphere y) (τ i)), rfl⟩ with
              h | h
            · exact h
            · exact absurd h hnotmem
          simp [hi, hj0]
      dsimp only [term]; rw [hc2, ← LinearMap.mixedDiscriminant_comp_perm _ τ, hcomp]
    have hcard : (Finset.univ.filter (fun j : Fin n → Fin 2 ↦ cnt j = 2)).card = n.choose 2 := by
      have hbij : (Finset.univ.filter (fun j : Fin n → Fin 2 ↦ cnt j = 2)).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij
          (fun j _ ↦ Finset.univ.filter fun i : Fin n ↦ j i = 1)
          (fun j hj ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            (Finset.mem_filter.mp hj).2⟩)
          (fun j₁ _ j₂ _ heq ↦ funext fun i ↦ ?_)
          (fun s hs ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, ?_⟩)
        · have hmem : (i ∈ Finset.univ.filter fun r : Fin n ↦ j₁ r = 1) ↔
              (i ∈ Finset.univ.filter fun r : Fin n ↦ j₂ r = 1) := by rw [heq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases Fin.exists_fin_two.mp ⟨j₁ i, rfl⟩ with h1 | h1 <;>
            rcases Fin.exists_fin_two.mp ⟨j₂ i, rfl⟩ with h2 | h2 <;> simp_all
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cnt]
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ (if i ∈ s then (1 :
            Fin 2) else 0) = 1) = s := by
            ext i; simp
          rw [hfilt]; exact (Finset.mem_powersetCard.mp hs).2
        · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm2, Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have hs3 :
      (∑ j ∈ ((Finset.univ.filter fun j : Fin n → Fin 2 ↦ ¬cnt j = 0).filter
          fun j ↦ ¬cnt j = 1).filter (fun j ↦ ¬cnt j = 2), term j) =
        t ^ 3 * ∑ j ∈ Finset.univ.filter (fun j : Fin n → Fin 2 ↦ 3 ≤ cnt j),
          LinearMap.mixedDiscriminant (fun i ↦
            if j (finCongr (finrank_orth_sphere y) i) = 0 then A else B) * t ^ (cnt j - 3) := by
    have hfilt3 :
        ((Finset.univ.filter fun j : Fin n → Fin 2 ↦ ¬cnt j = 0).filter
          fun j ↦ ¬cnt j = 1).filter (fun j ↦ ¬cnt j = 2) =
        Finset.univ.filter (fun j : Fin n → Fin 2 ↦ 3 ≤ cnt j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hc3 : 3 ≤ cnt j := (Finset.mem_filter.mp hj).2
    calc term j
        = LinearMap.mixedDiscriminant (fun i ↦
            if j (finCongr (finrank_orth_sphere y) i) = 0 then A else B) *
            t ^ ((cnt j - 3) + 3) := by
          dsimp only [term]; congr 2; omega
      _ = t ^ 3 * (LinearMap.mixedDiscriminant (fun i ↦
            if j (finCongr (finrank_orth_sphere y) i) = 0 then A else B) * t ^ (cnt j - 3)) := by
          rw [pow_add]; ring
  rw [hs0, hs1, hs2, hs3]
  simp only [zero_add, add_assoc]
  dsimp only [cnt]

/-- Continuity on $\mathbb{S}^n$ of any mixed discriminant of $A[h_K]$ and $A[H]$ for a $C^2_+$
convex body `K` and `H : homogC2Submodule (n + 1)`. -/
lemma continuous_det_tangentialHessian_mix_sphere {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (H : homogC2Submodule (n + 1)) (j : Fin n → Fin 2) :
    Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      LinearMap.mixedDiscriminant (fun i ↦
        if j (finCongr (finrank_orth_sphere y) i) = 0 then
          tangentialHessian K.innerSupportFun (y : EuclideanSpace ℝ (Fin (n + 1)))
        else tangentialHessian H.1 (y : EuclideanSpace ℝ (Fin (n + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let F : Fin n → E → ℝ := fun r ↦ if j r = 0 then K.innerSupportFun else H.1
  have hH_mem := mem_homogC2Submodule_iff.mp H.2
  have hmd := continuous_mixedDiscriminant_tangentialHessian (by omega : 1 ≤ n + 1) (F := F)
    (fun r ↦ by
      dsimp only [F]; split_ifs
      · exact (isC2Plus_iff.mp hK).1
      · exact hH_mem.1)
    (fun r z s hs ↦ by
      dsimp only [F]; split_ifs
      · exact K.innerSupportFun_smul_of_nonneg z hs
      · exact hH_mem.2 z s hs)
  exact hmd.congr fun y ↦ by
    dsimp only [F]; congr 1; funext i; split_ifs <;> rfl

/-- **Local Brunn–Minkowski inequality on $\mathbb{S}^n$**: for $n \ge 1$, a smooth strictly
convex body $K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, and every
$f \in C^1(\mathbb{S}^n)$,
$$n \int_{\mathbb{S}^n} f(x)^2\,\mathrm{d}V_K(x) \le
  \int_{\mathbb{S}^n} \mathcal{E}_K(f, f)(x)\,\mathrm{d}V_K(x) +
  \frac{n \left(\int_{\mathbb{S}^n} f(x)\,\mathrm{d}V_K(x)\right)^2}{V_K(\mathbb{S}^n)}.$$ -/
theorem localBrunnMinkowski_sphere {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    (n : ℝ) * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        f x ^ 2 ∂K.coneVolumeMeasure ≤
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.supportDirichletPairing f f x ∂K.coneVolumeMeasure) +
        (n : ℝ) * (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          f x ∂K.coneVolumeMeasure) ^ 2 / (K.coneVolumeMeasure Set.univ).toReal := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := sphere_compactSpace
  have : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hKc2 := hK.isC2Plus; have _ := hKc2.isFiniteMeasure_coneVolumeMeasure
  choose g hg_smooth hg_close using fun k : ℕ ↦
    Metric.exists_contMDiff_infty_approx_contMDiff_one hf
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  have hg_c2 (k : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (g k) := (hg_smooth k).of_le (by norm_num)
  have hg_c1 (k : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (g k) := (hg_smooth k).of_le (by norm_num)
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Metric.continuous_sphereGrad hf).continuousOn
  obtain ⟨CE, hCE_nonneg, hCE⟩ := hKc2.exists_bound_supportDirichletPairing h0
  have hgk_bound (k : ℕ) (x : S) : |g k x| ≤ max Bf 0 + 1 := by
    have h2 : |f x| ≤ max Bf 0 :=
      (Real.norm_eq_abs _ ▸ hBf x (Set.mem_univ x)).trans (le_max_left Bf 0)
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc |g k x| = |(g k x - f x) + f x| := by ring_nf
      _ ≤ |g k x - f x| + |f x| := abs_add_le _ _
      _ ≤ max Bf 0 + 1 := by linarith [(hg_close k x).1]
  have hgrad_bound (k : ℕ) (x : S) : ‖Metric.sphereGrad (g k) x‖ ≤ max Bg 0 + 1 := by
    have h2 : ‖Metric.sphereGrad f x‖ ≤ max Bg 0 :=
      (hBg x (Set.mem_univ x)).trans (le_max_left Bg 0)
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc ‖Metric.sphereGrad (g k) x‖
        = ‖(Metric.sphereGrad (g k) x - Metric.sphereGrad f x) + Metric.sphereGrad f x‖ := by
            abel_nf
      _ ≤ ‖Metric.sphereGrad (g k) x - Metric.sphereGrad f x‖ + ‖Metric.sphereGrad f x‖ :=
            norm_add_le _ _
      _ ≤ max Bg 0 + 1 := by linarith [(hg_close k x).2]
  have hpt_f (x : S) : Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)) :=
    tendsto_of_bound_one_div_add_one (u := fun k ↦ g k x) fun k ↦ (hg_close k x).1
  have hpt_grad (x : S) : Tendsto (fun k ↦ Metric.sphereGrad (g k) x) atTop
      (𝓝 (Metric.sphereGrad f x)) :=
    tendsto_of_bound_one_div_add_one (u := fun k ↦ Metric.sphereGrad (g k) x)
      fun k ↦ (hg_close k x).2
  have h_sq_tend :
      Tendsto (fun k : ℕ ↦ (n : ℝ) * ∫ x : S, g k x ^ 2 ∂K.coneVolumeMeasure)
        atTop (𝓝 ((n : ℝ) * ∫ x : S, f x ^ 2 ∂K.coneVolumeMeasure)) :=
    Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun _ ↦ (max Bf 0 + 1) ^ 2)
      (fun k ↦ ((hg_c1 k).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgk_bound k x) 2)
      (ae_of_all _ fun x ↦ (hpt_f x).pow 2))
  have h_mean_tend :
      Tendsto (fun k : ℕ ↦ ∫ x : S, g k x ∂K.coneVolumeMeasure)
        atTop (𝓝 (∫ x : S, f x ∂K.coneVolumeMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ max Bf 0 + 1)
      (fun k ↦ (hg_c1 k).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun x ↦ Real.norm_eq_abs _ ▸ hgk_bound k x) (ae_of_all _ hpt_f)
  have h_dir_tend :
      Tendsto (fun k : ℕ ↦ ∫ x : S, K.supportDirichletPairing (g k) (g k) x ∂K.coneVolumeMeasure)
        atTop (𝓝 (∫ x : S, K.supportDirichletPairing f f x ∂K.coneVolumeMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ CE * (max Bg 0 + 1) ^ 2)
      (fun k ↦ (hKc2.continuous_supportDirichletPairing (hg_c1 k)
        (hg_c1 k)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      calc |K.supportDirichletPairing (g k) (g k) x|
          ≤ CE * ‖Metric.sphereGrad (g k) x‖ * ‖Metric.sphereGrad (g k) x‖ := hCE (g k) (g k) x
        _ = CE * ‖Metric.sphereGrad (g k) x‖ ^ 2 := by ring
        _ ≤ CE * (max Bg 0 + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hgrad_bound k x) 2) hCE_nonneg
    · have h1 := hKc2.tendsto_supportDirichletPairing_left (f₂ := f) x (hpt_grad x)
      have hsym (k : ℕ) : K.supportDirichletPairing (g k) (g k) x =
          K.supportDirichletPairing (g k) f x +
            K.supportDirichletPairing (g k) (fun y ↦ g k y - f y) x := by
        have hgsub : Metric.sphereGrad (fun y ↦ g k y - f y) x =
            Metric.sphereGrad (g k) x - Metric.sphereGrad f x :=
          Metric.sphereGrad_sub (n := n) ((hg_c1 k x).mdifferentiableAt one_ne_zero)
            ((hf x).mdifferentiableAt one_ne_zero)
        simp only [supportDirichletPairing_def, hgsub, inner_sub_right]
        ring
      have hrem : Tendsto (fun k ↦ K.supportDirichletPairing (g k) (fun y ↦ g k y - f y) x)
          atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (g := fun k : ℕ ↦ CE * (max Bg 0 + 1) * (1 / ((k : ℝ) + 1)))
            (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
        · rw [Real.norm_eq_abs]
          have hgsub : Metric.sphereGrad (fun y ↦ g k y - f y) x =
              Metric.sphereGrad (g k) x - Metric.sphereGrad f x :=
            Metric.sphereGrad_sub (n := n) ((hg_c1 k x).mdifferentiableAt one_ne_zero)
              ((hf x).mdifferentiableAt one_ne_zero)
          calc |K.supportDirichletPairing (g k) (fun y ↦ g k y - f y) x|
              ≤ CE * ‖Metric.sphereGrad (g k) x‖ *
                  ‖Metric.sphereGrad (fun y ↦ g k y - f y) x‖ := hCE _ _ x
            _ ≤ CE * (max Bg 0 + 1) * (1 / ((k : ℝ) + 1)) := by
                rw [hgsub]
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_bound k x) hCE_nonneg)
                  (hg_close k x).2.le (norm_nonneg _) (by positivity)
        · simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hsum := h1.add hrem
      rw [add_zero] at hsum
      exact hsum.congr fun k ↦ (hsym k).symm
  exact le_of_tendsto_of_tendsto h_sq_tend
    (h_dir_tend.add (((h_mean_tend.pow 2).const_mul (n : ℝ)).div_const _))
    (Eventually.of_forall fun k ↦ localBrunnMinkowski_sphere_of_contMDiff_two hn hKc2 h0 (hg_c2 k))

/-- Concrete evaluation on `EuclideanSpace ℝ (Fin 2)`: the total cone-volume mass of the unit disk
is $V_{B^2}(\mathbb{S}^1) = 2\pi$. -/
theorem coneVolumeMeasure_unitBall_fin_two_real_univ :
    (unitBall 2).coneVolumeMeasure.real Set.univ = 2 * Real.pi := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (unitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitBall_def, coe_closedBall,
      interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact mem_ball_self zero_lt_one
  rw [coneVolumeMeasure_real_univ (isC2Plus_unitBall 2) h0,
    volume_real_unitBall_eq, unitBallVol_eq_closedBall, Measure.real,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring


end LocalBrunnMinkowski

end ConvexBody

end
