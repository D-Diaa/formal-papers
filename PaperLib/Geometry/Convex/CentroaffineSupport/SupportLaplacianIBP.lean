module

public import PaperLib.Geometry.Convex.CentroaffineSupport.SupportLaplacian

/-!
# Self-Adjointness and Integration by Parts for the Support Laplacian

This module proves the mixed-volume bilinear form identity, $L^2(\mathrm{d}V_K)$
self-adjointness, zero-integral property, and $C^2$/$C^1$ integration by parts for the
centroaffine support Laplacian $L_K$ and support Dirichlet pairing $\mathcal{E}_K$ on
$\mathbb{S}^n \subset \mathbb{R}^{n+1}$ ($n \ge 1$):

- **Mixed-volume bilinear form representation**:
  `ConvexBody.mixedC2BilinForm_eq_integral_supportLaplacian`:
  $$n(n + 1)\,Q_K(h_K \tilde{f}_1,\, h_K \tilde{f}_2) =
    \int_{\mathbb{S}^n} f_1(x)\bigl(L_K f_2(x) + n\,f_2(x)\bigr)\,\mathrm{d}V_K(x).$$
- **Self-adjointness and zero-integral property**:
  `ConvexBody.integral_mul_supportLaplacian_comm` and
  `ConvexBody.integral_supportLaplacian_eq_zero`.
- **$C^2$ and $C^1$ integration by parts**:
  `ConvexBody.integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing` and
  `ConvexBody.integral_mul_supportLaplacian_eq_neg_of_contMDiff_one`:
  $$\int_{\mathbb{S}^n} f_1(x)\,L_K f_2(x)\,\mathrm{d}V_K(x) =
    -\int_{\mathbb{S}^n} \mathcal{E}_K(f_1, f_2)(x)\,\mathrm{d}V_K(x).$$

## Main declarations

- `ConvexBody.mixedC2BilinForm_eq_integral_supportLaplacian`
- `ConvexBody.integral_mul_supportLaplacian_comm`
- `ConvexBody.integral_supportLaplacian_eq_zero`
- `ConvexBody.integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing`
- `ConvexBody.integral_mul_supportLaplacian_eq_neg_of_contMDiff_one`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Manifold Matrix Pointwise
  RealInnerProductSpace

namespace ConvexBody

section BilinearFormAndIBP

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma sphere_compactSpace {E : Type*} [NormedAddCommGroup E] [ProperSpace E] :
    CompactSpace (Metric.sphere (0 : E) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

private lemma finrank_orth_sphere {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Module.finrank ℝ (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ = n := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))
  rw [finrank_span_singleton (sphere_val_ne_zero x), finrank_euclideanSpace_fin] at h1; omega

private lemma integrable_of_continuous_sphere {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace (Metric.sphere (0 : E) 1)] [OpensMeasurableSpace (Metric.sphere (0 : E) 1)]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ]
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f) : Integrable f μ :=
  let _ : CompactSpace (Metric.sphere (0 : E) 1) := sphere_compactSpace
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma tendsto_of_bound_one_div_add_one {α : Type*} [PseudoMetricSpace α] {u : ℕ → α}
    {a : α} (h : ∀ k : ℕ, dist (u k) a < 1 / ((k : ℝ) + 1)) : Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
  refine ⟨N, fun k hk ↦ (h k).trans ?_⟩
  have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1

private def mulHomogC2 {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) : homogC2Submodule (n + 1) :=
  ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z,
    mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf, supportMul_homog K f⟩⟩

private lemma mulHomogC2_coe_sphere {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (mulHomogC2 hK hf).1 (x : EuclideanSpace ℝ (Fin (n + 1))) =
      K.innerSupportFun (x : EuclideanSpace ℝ (Fin (n + 1))) * f x := by
  dsimp only [mulHomogC2]; rw [Metric.sphereZeroHomogExt_coe_sphere]

/-- **Bilinear form representation via the support Laplacian**: for $n \ge 1$, a $C^2_+$ convex
body $K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, and $f_1, f_2 \in
C^2(\mathbb{S}^n)$,
$$n(n + 1)\,Q_K(h_K \tilde{f}_1,\, h_K \tilde{f}_2) =
  \int_{\mathbb{S}^n} f_1(x)\bigl(L_K f_2(x) + n\,f_2(x)\bigr)\,\mathrm{d}V_K(x).$$ -/
theorem mixedC2BilinForm_eq_integral_supportLaplacian {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₂) :
    (n : ℝ) * ((n : ℝ) + 1) *
        mixedC2BilinForm (by omega : 2 ≤ n + 1) (fun _ ↦ K)
          ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f₁ z,
            mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf₁, supportMul_homog K f₁⟩⟩
          ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f₂ z,
            mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf₂, supportMul_homog K f₂⟩⟩ =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        f₁ x * (K.supportLaplacian f₂ x + (n : ℝ) * f₂ x) ∂K.coneVolumeMeasure := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  let H₁ := mulHomogC2 hK hf₁; let H₂ := mulHomogC2 hK hf₂
  obtain ⟨L₁, L₂, hL₁, hL₂, hH₂⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule H₂.2
  have hQ := mixedC2BilinForm_apply_right_sub (by omega : 2 ≤ n + 1)
    (fun _ : Fin ((n + 1) - 2) ↦ K) H₁ H₂ L₁ L₂ hH₂
  rw [funMixedVolume_def, funMixedVolume_def,
    integral_mixedAreaMeasure_eq_integral_of_isC2Plus (by omega : 1 ≤ n + 1) (fun j ↦ by
      simp only [consTail_def]; split_ifs <;> assumption),
    integral_mixedAreaMeasure_eq_integral_of_isC2Plus (by omega : 1 ≤ n + 1) (fun j ↦ by
      simp only [consTail_def]; split_ifs <;> assumption)] at hQ
  let md (L : ConvexBody E) (x : S) : ℝ :=
    LinearMap.mixedDiscriminant (fun j : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ) ↦
      tangentialHessian ((consTail L (fun _ : Fin ((n + 1) - 2) ↦ K)
        (finCongr (finrank_orth_span_sphere (by omega : 1 ≤ n + 1) x) j)).innerSupportFun) (x : E))
  have hint_L (L : ConvexBody E) (hL : L.IsC2Plus) :
      Integrable (fun x : S ↦ H₁.1 (x : E) * md L x) (volume : Measure E).toSphere := by
    have hH₁_cont : Continuous fun x : S ↦ H₁.1 (x : E) := by
      dsimp only [H₁]
      simp_rw [mulHomogC2_coe_sphere hK hf₁]
      exact ((isC2Plus_iff.mp hK).1.continuousOn.comp_continuous continuous_subtype_val
        sphere_val_ne_zero).mul hf₁.continuous
    let F : Fin n → E → ℝ := fun r ↦ if r.1 = 0 then L.innerSupportFun else K.innerSupportFun
    have hmd_cont : Continuous fun x : S ↦ md L x := by
      have h1 := continuous_mixedDiscriminant_tangentialHessian (by omega : 1 ≤ n + 1) (F := F)
        (fun r ↦ by
          dsimp only [F]; split_ifs
          · exact (isC2Plus_iff.mp hL).1
          · exact (isC2Plus_iff.mp hK).1)
        (fun r z s hs ↦ by
          dsimp only [F]; split_ifs
          · exact L.innerSupportFun_smul_of_nonneg z hs
          · exact K.innerSupportFun_smul_of_nonneg z hs)
      refine h1.congr fun x ↦ ?_
      dsimp only [md, F]; congr 1; funext j; by_cases hj : j.1 = 0
      · simp [consTail_def, hj]
      · simp [consTail_def, hj]
    exact integrable_of_continuous_sphere (volume : Measure E).toSphere (hH₁_cont.mul hmd_cont)
  have hmd_sub (x : S) :
      md L₁ x - md L₂ x =
        (1 / (n : ℝ)) * LinearMap.det (tangentialHessian K.innerSupportFun (x : E)) *
          (K.supportLaplacian f₂ x + (n : ℝ) * f₂ x) := by
    have hfin_pos : 0 < Module.finrank ℝ (ℝ ∙ (x : E))ᗮ := by
      rw [finrank_orth_sphere x]; omega
    have hmd_upd (L : ConvexBody E) :
        md L x = LinearMap.mixedDiscriminant
          (Function.update (fun _ : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ) ↦
              tangentialHessian K.innerSupportFun (x : E))
            ⟨0, hfin_pos⟩ (tangentialHessian L.innerSupportFun (x : E))) := by
      dsimp only [md]; congr 1; funext j; by_cases hj : j = ⟨0, hfin_pos⟩
      · subst hj; simp [consTail_def]
      · have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [consTail_def, hj0, Function.update_of_ne hj]
    have hL₁_eq : L₁.innerSupportFun = fun z ↦ H₂.1 z + L₂.innerSupportFun z :=
      funext fun z ↦ by
        have hz := congrFun hH₂ z; simp only [Pi.sub_apply] at hz; linarith
    rw [hmd_upd L₁, hmd_upd L₂, hL₁_eq,
      tangentialHessian_add_of_contDiffOn (mem_homogC2Submodule_iff.mp H₂.2).1
        (isC2Plus_iff.mp hL₂).1 (sphere_val_ne_zero x),
      LinearMap.mixedDiscriminant_update_add, add_sub_cancel_right,
      LinearMap.mixedDiscriminant_update_eq_trace ⟨0, hfin_pos⟩
        (hK.tangentialHessianInv_comp_tangentialHessian x),
      finrank_orth_sphere x, supportLaplacian_def]
    dsimp only [H₂, mulHomogC2]
    ring
  rw [← mul_sub, ← integral_sub (hint_L L₁ hL₁) (hint_L L₂ hL₂)] at hQ
  have hintegrand :
      (fun x : S ↦ H₁.1 (x : E) * md L₁ x - H₁.1 (x : E) * md L₂ x) =
        fun x : S ↦ (1 / (n : ℝ)) *
          ((f₁ x * (K.supportLaplacian f₂ x + (n : ℝ) * f₂ x)) *
            (K.innerSupportFun (x : E) *
              LinearMap.det (tangentialHessian K.innerSupportFun (x : E)))) := by
    funext x; rw [← mul_sub, hmd_sub x, mulHomogC2_coe_sphere hK hf₁ x]; ring
  rw [hintegrand, integral_const_mul, ← integral_coneVolumeMeasure_eq_integral hK h0] at hQ
  have h1_def :
      (⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f₁ z,
        mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf₁, supportMul_homog K f₁⟩⟩ :
        homogC2Submodule (n + 1)) = H₁ := rfl
  have h2_def :
      (⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f₂ z,
        mem_homogC2Submodule_iff.mpr ⟨supportMul_contDiffOn hK hf₂, supportMul_homog K f₂⟩⟩ :
        homogC2Submodule (n + 1)) = H₂ := rfl
  rw [h1_def, h2_def, hQ, Nat.cast_add_one]
  field_simp [show (n : ℝ) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]

/-- **Self-adjointness of the support Laplacian** in $L^2(\mathbb{S}^n, \mathrm{d}V_K)$: for
$n \ge 1$, a $C^2_+$ convex body $K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, and
$f_1, f_2 \in C^2(\mathbb{S}^n)$,
$$\int_{\mathbb{S}^n} f_1\,L_K f_2\,\mathrm{d}V_K =
  \int_{\mathbb{S}^n} f_2\,L_K f_1\,\mathrm{d}V_K.$$ -/
theorem integral_mul_supportLaplacian_comm {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₂) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        f₁ x * K.supportLaplacian f₂ x ∂K.coneVolumeMeasure =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        f₂ x * K.supportLaplacian f₁ x ∂K.coneVolumeMeasure := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have _ := hK.isFiniteMeasure_coneVolumeMeasure
  have h1 := mixedC2BilinForm_eq_integral_supportLaplacian hn hK h0 hf₁ hf₂
  have h2 := mixedC2BilinForm_eq_integral_supportLaplacian hn hK h0 hf₂ hf₁
  have hsym := (mixedC2BilinForm_isSymm (by omega : 2 ≤ n + 1)
    (fun _ : Fin ((n + 1) - 2) ↦ K)).eq
    ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f₁ z, (mulHomogC2 hK hf₁).2⟩
    ⟨fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f₂ z, (mulHomogC2 hK hf₂).2⟩
  rw [hsym] at h1
  have heq := h1.symm.trans h2
  have hsplit (g₁ g₂ : S → ℝ) (hg₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g₁)
      (hg₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g₂) :
      (∫ x : S, g₁ x * (K.supportLaplacian g₂ x + (n : ℝ) * g₂ x) ∂K.coneVolumeMeasure) =
        (∫ x : S, g₁ x * K.supportLaplacian g₂ x ∂K.coneVolumeMeasure) +
          ∫ x : S, (n : ℝ) * (g₁ x * g₂ x) ∂K.coneVolumeMeasure := by
    have hrew : (fun x : S ↦ g₁ x * (K.supportLaplacian g₂ x + (n : ℝ) * g₂ x)) =
        fun x : S ↦ g₁ x * K.supportLaplacian g₂ x + (n : ℝ) * (g₁ x * g₂ x) :=
      funext fun _ ↦ by ring
    rw [hrew]
    have hint1 : Integrable (fun x : S ↦ g₁ x * K.supportLaplacian g₂ x) K.coneVolumeMeasure :=
      integrable_of_continuous_sphere K.coneVolumeMeasure
        (hg₁.continuous.mul (hK.continuous_supportLaplacian hg₂))
    have hint2 : Integrable (fun x : S ↦ (n : ℝ) * (g₁ x * g₂ x)) K.coneVolumeMeasure :=
      integrable_of_continuous_sphere K.coneVolumeMeasure
        (continuous_const.mul (hg₁.continuous.mul hg₂.continuous))
    exact integral_add hint1 hint2
  rw [hsplit f₁ f₂ hf₁ hf₂, hsplit f₂ f₁ hf₂ hf₁,
    show (fun x : S ↦ (n : ℝ) * (f₂ x * f₁ x)) = fun x : S ↦ (n : ℝ) * (f₁ x * f₂ x) from
      funext fun _ ↦ by ring] at heq
  linarith

/-- **Zero-integral property of the support Laplacian**: for $n \ge 1$, a $C^2_+$ convex body
$K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, and $f \in C^2(\mathbb{S}^n)$,
$$\int_{\mathbb{S}^n} L_K f(x)\,\mathrm{d}V_K(x) = 0.$$ -/
theorem integral_supportLaplacian_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.supportLaplacian f x ∂K.coneVolumeMeasure = 0 := by
  have hcomm := integral_mul_supportLaplacian_comm hn hK h0 (contMDiff_const (c := (1 : ℝ))) hf
  simp only [one_mul, hK.supportLaplacian_const (1 : ℝ), mul_zero, integral_zero] at hcomm
  exact hcomm

/-- **$C^2$ integration by parts for the support Laplacian**: for $n \ge 1$, a $C^2_+$ convex body
$K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, and $f_1, f_2 \in C^2(\mathbb{S}^n)$,
$$\int_{\mathbb{S}^n} f_1\,L_K f_2\,\mathrm{d}V_K =
  -\int_{\mathbb{S}^n} \mathcal{E}_K(f_1, f_2)\,\mathrm{d}V_K.$$ -/
theorem integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing
    {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₂) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        f₁ x * K.supportLaplacian f₂ x ∂K.coneVolumeMeasure =
      -∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.supportDirichletPairing f₁ f₂ x ∂K.coneVolumeMeasure := by
  have _ := hK.isFiniteMeasure_coneVolumeMeasure
  have h0_mul := integral_supportLaplacian_eq_zero hn hK h0 (hf₁.mul hf₂)
  have hmul_eq : K.supportLaplacian (f₁ * f₂) = K.supportLaplacian (fun y ↦ f₁ y * f₂ y) := rfl
  rw [hmul_eq] at h0_mul
  simp_rw [hK.supportLaplacian_mul hf₁ hf₂] at h0_mul
  have hint1 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      f₁ x * K.supportLaplacian f₂ x) K.coneVolumeMeasure :=
    integrable_of_continuous_sphere K.coneVolumeMeasure
      (hf₁.continuous.mul (hK.continuous_supportLaplacian hf₂))
  have hint2 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      f₂ x * K.supportLaplacian f₁ x) K.coneVolumeMeasure :=
    integrable_of_continuous_sphere K.coneVolumeMeasure
      (hf₂.continuous.mul (hK.continuous_supportLaplacian hf₁))
  have hint12 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      f₁ x * K.supportLaplacian f₂ x + f₂ x * K.supportLaplacian f₁ x) K.coneVolumeMeasure :=
    hint1.add hint2
  have hint3 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (2 : ℝ) * K.supportDirichletPairing f₁ f₂ x) K.coneVolumeMeasure :=
    integrable_of_continuous_sphere K.coneVolumeMeasure (continuous_const.mul
      (hK.continuous_supportDirichletPairing (hf₁.of_le (by norm_num))
        (hf₂.of_le (by norm_num))))
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_mul_supportLaplacian_comm hn hK h0 hf₂ hf₁] at h0_mul
  linarith

/-- **$C^1$ integration by parts for the support Laplacian**: for $n \ge 1$, a $C^2_+$ convex body
$K \subseteq \mathbb{R}^{n+1}$ with $0 \in \mathrm{int}(K)$, $f_1 \in C^1(\mathbb{S}^n)$, and
$f_2 \in C^2(\mathbb{S}^n)$,
$$\int_{\mathbb{S}^n} f_1\,L_K f_2\,\mathrm{d}V_K =
  -\int_{\mathbb{S}^n} \mathcal{E}_K(f_1, f_2)\,\mathrm{d}V_K.$$ -/
theorem integral_mul_supportLaplacian_eq_neg_of_contMDiff_one
    {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf₁ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f₁) (hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f₂) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        f₁ x * K.supportLaplacian f₂ x ∂K.coneVolumeMeasure =
      -∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K.supportDirichletPairing f₁ f₂ x ∂K.coneVolumeMeasure := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := sphere_compactSpace
  have : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have _ := hK.isFiniteMeasure_coneVolumeMeasure
  have hf₂_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f₂ := hf₂.of_le (by norm_num)
  choose g hg_smooth hg_close using fun k : ℕ ↦
    Metric.exists_contMDiff_infty_approx_contMDiff_one hf₁
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  have hg_c2 (k : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (g k) := (hg_smooth k).of_le (by norm_num)
  have hg_c1 (k : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (g k) := (hg_smooth k).of_le (by norm_num)
  obtain ⟨BL, hBL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hK.continuous_supportLaplacian hf₂).continuousOn
  obtain ⟨CE, hCE_nonneg, hCE⟩ := hK.exists_bound_supportDirichletPairing h0
  obtain ⟨Bf₁, hBf₁⟩ := isCompact_univ.exists_bound_of_continuousOn hf₁.continuous.continuousOn
  obtain ⟨Bg₁, hBg₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Metric.continuous_sphereGrad hf₁).continuousOn
  obtain ⟨Bg₂, hBg₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Metric.continuous_sphereGrad hf₂_c1).continuousOn
  have hgk_bound (k : ℕ) (x : S) : |g k x| ≤ max Bf₁ 0 + 1 := by
    have h2 : |f₁ x| ≤ max Bf₁ 0 :=
      (Real.norm_eq_abs _ ▸ hBf₁ x (Set.mem_univ x)).trans (le_max_left Bf₁ 0)
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc |g k x| = |(g k x - f₁ x) + f₁ x| := by ring_nf
      _ ≤ |g k x - f₁ x| + |f₁ x| := abs_add_le _ _
      _ ≤ max Bf₁ 0 + 1 := by linarith [(hg_close k x).1]
  have hgrad_gk_bound (k : ℕ) (x : S) : ‖Metric.sphereGrad (g k) x‖ ≤ max Bg₁ 0 + 1 := by
    have h2 : ‖Metric.sphereGrad f₁ x‖ ≤ max Bg₁ 0 :=
      (hBg₁ x (Set.mem_univ x)).trans (le_max_left Bg₁ 0)
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc ‖Metric.sphereGrad (g k) x‖
        = ‖(Metric.sphereGrad (g k) x - Metric.sphereGrad f₁ x) + Metric.sphereGrad f₁ x‖ := by
            abel_nf
      _ ≤ ‖Metric.sphereGrad (g k) x - Metric.sphereGrad f₁ x‖ + ‖Metric.sphereGrad f₁ x‖ :=
            norm_add_le _ _
      _ ≤ max Bg₁ 0 + 1 := by linarith [(hg_close k x).2]
  have hL_tend :
      Tendsto (fun k : ℕ ↦ ∫ x : S, g k x * K.supportLaplacian f₂ x ∂K.coneVolumeMeasure)
        atTop (𝓝 (∫ x : S, f₁ x * K.supportLaplacian f₂ x ∂K.coneVolumeMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (max Bf₁ 0 + 1) * max BL 0)
      (fun k ↦ ((hg_c1 k).continuous.mul (hK.continuous_supportLaplacian hf₂)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      have hBL_x : |K.supportLaplacian f₂ x| ≤ max BL 0 :=
        (Real.norm_eq_abs _ ▸ hBL x (Set.mem_univ x)).trans (le_max_left BL 0)
      exact mul_le_mul (hgk_bound k x) hBL_x (abs_nonneg _) (by positivity)
    · exact (tendsto_of_bound_one_div_add_one fun k ↦ (hg_close k x).1).mul tendsto_const_nhds
  have hE_tend :
      Tendsto (fun k : ℕ ↦ -∫ x : S, K.supportDirichletPairing (g k) f₂ x ∂K.coneVolumeMeasure)
        atTop (𝓝 (-∫ x : S, K.supportDirichletPairing f₁ f₂ x ∂K.coneVolumeMeasure)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun _ ↦ CE * (max Bg₁ 0 + 1) * max Bg₂ 0)
      (fun k ↦ (hK.continuous_supportDirichletPairing (hg_c1 k) hf₂_c1).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_))
    · rw [Real.norm_eq_abs]
      have hBg₂_x : ‖Metric.sphereGrad f₂ x‖ ≤ max Bg₂ 0 :=
        (hBg₂ x (Set.mem_univ x)).trans (le_max_left Bg₂ 0)
      calc |K.supportDirichletPairing (g k) f₂ x|
          ≤ CE * ‖Metric.sphereGrad (g k) x‖ * ‖Metric.sphereGrad f₂ x‖ := hCE (g k) f₂ x
        _ ≤ CE * (max Bg₁ 0 + 1) * max Bg₂ 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_gk_bound k x) hCE_nonneg)
              hBg₂_x (norm_nonneg _) (by positivity)
    · exact hK.tendsto_supportDirichletPairing_left x
        (tendsto_of_bound_one_div_add_one fun k ↦ (hg_close k x).2)
  have hseq (k : ℕ) :
      (∫ x : S, g k x * K.supportLaplacian f₂ x ∂K.coneVolumeMeasure) =
        -∫ x : S, K.supportDirichletPairing (g k) f₂ x ∂K.coneVolumeMeasure :=
    integral_mul_supportLaplacian_eq_neg_integral_supportDirichletPairing hn hK h0 (hg_c2 k) hf₂
  simp_rw [hseq] at hL_tend
  exact tendsto_nhds_unique hL_tend hE_tend

end BilinearFormAndIBP

end ConvexBody

end
