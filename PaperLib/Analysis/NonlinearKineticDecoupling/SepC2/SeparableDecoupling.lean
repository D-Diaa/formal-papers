module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.PramanikSeeger

/-!
# Bourgain–Demeter Decoupling for Separable $C^2 \oplus C^3$ Hypersurfaces

Complete proof under standard Lean axioms of
`MeasureTheory.bourgainDemeter_separable_c2_decoupling`, combining
`separable_reduce_to_modelCurve` and `pramanik_seeger_decoupling` with one-time curvature
normalization:

* **Base dimension $k = 0$**: reduces by a vertical shift directly to `modelDecoupling_critical 0`.
* **Positive fiber dimension $k \ge 1$**: partitions at the single curvature-dependent scale
  $s_0 \sim K^{-3/2}$, diagonalizes the Hessian via `exists_spectral_diag_of_det_bound` and
  `rescaledPhase_props`, and invokes $K$-free `pramanik_seeger_decoupling`, yielding quantitative
  constant $C_{\mathrm{dec}} K^{2(k + 1)} \delta^{-\varepsilon} (\#\mathcal{T})^{1/2 - 1/p}$.

## Main declarations

* `MeasureTheory.bourgainDemeter_separable_c2_decoupling_explicit`: quantitative Bourgain–Demeter
  $\ell^p(L^p)$ decoupling for separable $C^2 \oplus C^3$ hypersurfaces with explicit curvature
  factor $K^{2(k + 1)}$.
* `MeasureTheory.bourgainDemeter_separable_c2_decoupling_proof`: existential-exponent wrapper
  matching the exact signature of `MeasureTheory.bourgainDemeter_separable_c2_decoupling`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace Matrix

/-! ### One-Time Curvature Normalization and Main Proof -/

section MainProof

private lemma modelDecouplingScale_le_card_rpow {k : ℕ} {δ p : ℝ} (hδ0 : 0 < δ)
    (hp2 : 2 ≤ p) {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))}
    (h𝓣 : IsHypersurfaceCubeTiling (k + 1) (Real.sqrt δ) 𝓣) :
    modelDecouplingScale k p δ ≤ (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hexp_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hcard : (Real.sqrt δ) ^ (-(k + 1 : ℝ)) ≤ (𝓣.card : ℝ) := by
    have h2 := h𝓣.two_div_pow_le_card
    have h1 : (Real.sqrt δ) ^ (-(k + 1 : ℝ)) = (1 / Real.sqrt δ) ^ (k + 1) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hsqrt_pos.le]; push_cast; rfl
    rw [h1]
    exact (pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) (k + 1)).trans h2
  rw [modelDecouplingScale_apply]
  calc (Real.sqrt δ) ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))
      = ((Real.sqrt δ) ^ (-(k + 1 : ℝ))) ^ ((1 : ℝ) / 2 - 1 / p) := by
        rw [← Real.rpow_mul hsqrt_pos.le]; congr 1; ring
    _ ≤ (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hsqrt_pos.le _) hcard hexp_nn

/-- Base dimension `k = 0`: `ψ₁` is constant on `ℝ⁰`, reducing by a vertical shift to
`modelDecoupling_critical 0`. -/
private lemma separable_c2_decoupling_zero {ε p M c_eta A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ critExp 0)
    (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
      ∀ η₁, IsModelCurve η₁ M c_eta →
        ∀ ψ₁ : EuclideanSpace ℝ (Fin 0) → ℝ,
          ∀ 𝓣, IsHypersurfaceCubeTiling 1 (Real.sqrt δ) 𝓣 →
          ∀ f, IsHypersurfaceDecouplingSupported
            (hypersurfaceSeparableGraph η₁ ψ₁) δ A 𝓣 f →
            HypersurfaceDecouplingBound 𝓣 f p p
              (C_dec * K ^ (2 * ((0 : ℕ) + 1 : ℝ)) * δ ^ (-ε) *
                (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := by
  obtain ⟨B, hB_pos, hmod⟩ := modelDecouplingProp_le_critExp_thick
    (modelDecoupling_critical 0) (by linarith : 0 < 2 * ε) hM hc hA hA
  refine ⟨B, hB_pos, fun K δ hK hδ0 hδ1 η₁ hη₁ ψ₁ 𝓣 h𝓣 f hsupp ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqrt_le1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1.le
  let L := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Fin.snoc (0 : Fin 1 → ℝ) (ψ₁ 0))
  let g := fun c ↦ sepSchFreqAff L b (f c)
  have hg_supp : ∀ c ∈ 𝓣, tsupport (𝓕 (g c : EuclideanSpace ℝ (Fin 2) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η₁ Fin.elim0) (A * Real.sqrt δ ^ 2)
        (hypersurfaceCube c (A * Real.sqrt δ)) := by
    intro c hc ζ hζ
    have hmem := hsupp c hc (tsupport_fourier_schwartzFreqAffine_subset L b (f c) hζ)
    have hhor : hypersurfaceHorizProj (L ζ + b) = hypersurfaceHorizProj ζ := by
      ext i
      simp only [L, b, ContinuousLinearEquiv.refl_apply, map_add, hypersurfaceHorizProj_apply,
        WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc, Pi.zero_apply, add_zero]
    rw [mem_hypersurfaceVerticalNbhd_iff, hhor] at hmem
    refine ⟨hmem.1.2, ?_⟩
    have hlast : (L ζ + b) (Fin.last (0 + 1)) = ζ (Fin.last (0 + 1)) + ψ₁ 0 := by
      simp only [L, b, ContinuousLinearEquiv.refl_apply, WithLp.ofLp_add, Pi.add_apply,
        Fin.snoc_last]
    have htail0 : hypersurfaceTailProj (hypersurfaceHorizProj ζ) = 0 := Subsingleton.elim _ _
    have hsub : (L ζ + b) (Fin.last (0 + 1)) -
          hypersurfaceSeparableGraph η₁ ψ₁ (hypersurfaceHorizProj ζ) =
        ζ (Fin.last (0 + 1)) - modelPhase η₁ Fin.elim0 (hypersurfaceHorizProj ζ) := by
      rw [hlast, hypersurfaceSeparableGraph_apply, htail0, modelPhase_apply]
      simp
    rw [hsub] at hmem
    rw [Real.sq_sqrt hδ0.le]
    exact hmem.2
  have hσ0 : IsSignTuple (Fin.elim0 : Fin 0 → ℝ) := fun j ↦ j.elim0
  have hbd := hmod hp2 hp_hi hsqrt_pos hsqrt_le1 η₁ hη₁ Fin.elim0 hσ0 𝓣
    h𝓣.isPartialCubeTiling g hg_supp
  have hbd_f := hypersurfaceDecouplingBound_freqAffine L b f hp_pos hbd
  refine hbd_f.mono_const ?_
  have heps : Real.sqrt δ ^ (-(2 * ε)) = δ ^ (-ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ0.le]; congr 1; ring
  have hscale : Real.sqrt δ ^ (-(((0 : ℕ) + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) ≤
      (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
    simpa [modelDecouplingScale_apply] using modelDecouplingScale_le_card_rpow hδ0 hp2 h𝓣
  have hK1 : (1 : ℝ) ≤ K ^ (2 * ((0 : ℕ) + 1 : ℝ)) := Real.one_le_rpow hK (by norm_num)
  rw [heps]
  calc B * δ ^ (-ε) * Real.sqrt δ ^ (-(((0 : ℕ) + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))
      ≤ B * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by gcongr
    _ = B * 1 * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by ring
    _ ≤ B * K ^ (2 * ((0 : ℕ) + 1 : ℝ)) * δ ^ (-ε) *
          (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by gcongr

/-- Single-fiber reduction in the `k ≥ 1`, small-`δ` regime: diagonalize `H(x₀)` via
`exists_spectral_diag_of_det_bound`, normalize curvature via `rescaledPhase_props`, snap at
`r_eff = √δ / (2 * s₀)`, and invoke `K`-free `pramanik_seeger_decoupling`. -/
private lemma separable_c2_decoupling_pos_fiber {k : ℕ} (hk : 1 ≤ k)
    {ε p M c_eta A C_ps : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hA : 1 ≤ A) (hC_ps_pos : 0 < C_ps)
    {K δ : ℝ} (hK : 1 ≤ K) (hδ0 : 0 < δ)
    (hps : ∀ (δ' : ℝ), 0 < δ' → δ' < 1 →
      ∀ (σ : Fin k → ℝ), IsSignTuple σ →
      ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin k))), Convex ℝ Ω → UniqueDiffOn ℝ Ω →
      ∀ (ψ' : EuclideanSpace ℝ (Fin k) → ℝ), ContDiffOn ℝ 3 ψ' Ω →
        (∀ u ∈ Ω, (domainHessianMatrix Ω ψ' u).IsSymm) →
        (∀ u ∈ Ω, ‖iteratedFDerivWithin ℝ 3 ψ' Ω u‖ ≤ 1 / 16) →
        (∀ u ∈ Ω, ‖u‖ ≤ 2 → ∀ v : EuclideanSpace ℝ (Fin k),
          ‖WithLp.toLp 2 ((domainHessianMatrix Ω ψ' u - Matrix.diagonal σ) *ᵥ v.ofLp)‖ ≤
            (1 / 8 : ℝ) * ‖v‖) →
      ∀ (S : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
        IsPartialCubeTiling (k + 1) (Real.sqrt δ') S →
      ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
        (∀ q ∈ S, ∀ ζ ∈ tsupport (𝓕 (g q : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
          hypersurfaceHorizProj ζ ∈ hypersurfaceCube q (max 2 (A + 1) * Real.sqrt δ') ∧
          hypersurfaceTailProj (hypersurfaceHorizProj ζ) ∈ Ω ∧
          ‖hypersurfaceTailProj (hypersurfaceHorizProj ζ)‖ ≤ 2 ∧
          |ζ (Fin.last (k + 1)) -
            hypersurfaceSeparableGraph η' ψ' (hypersurfaceHorizProj ζ)| ≤
            max 2 (A + 1) * δ') →
        HypersurfaceDecouplingBound S g p p (C_ps * δ' ^ (-ε) * modelDecouplingScale k p δ'))
    {η₁ : ℝ → ℝ} (hη₁ : IsModelCurve η₁ M c_eta)
    {ψ₁ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ₁ : HasBoundedC3NormOnUnitCube k ψ₁ M)
    (hψK : HasNonzeroGaussianCurvatureOnUnitCube k ψ₁ K)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))}
    (h𝓣 : IsHypersurfaceCubeTiling (k + 1) (Real.sqrt δ) 𝓣)
    {f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)}
    (hsupp : IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η₁ ψ₁) δ A 𝓣 f)
    {N_s : ℕ} (hNs_pos : 0 < N_s)
    (hNs_ge : (2 * Real.sqrt (max 1 M) * Real.sqrt (k : ℝ)) *
      (16 * max 1 M * (Real.sqrt (K * (max 1 M) ^ k)) ^ 3) ≤ (N_s : ℝ))
    (hAδ_lt : A * Real.sqrt δ < (N_s : ℝ)⁻¹)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    let M₁ : ℝ := max 1 M
    let C_fib : ℝ := (3 * Real.sqrt (M₁ ^ k) * Real.sqrt M₁ * (k : ℝ)) ^ (k + 1)
    HypersurfaceDecouplingBound (𝓣.filter fun c ↦ boxGrid (k + 1) N_s c = b) f p p
      (C_ps * δ ^ (-ε) * modelDecouplingScale k p δ * (C_fib * K ^ ((k + 1 : ℝ) / 2))) := by
  intro M₁ C_fib
  let 𝓣_b := 𝓣.filter fun c ↦ boxGrid (k + 1) N_s c = b
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk_ge1
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := by linarith
  have hM₁_ge1 : (1 : ℝ) ≤ M₁ := le_max_left 1 M
  have hM_le_M₁ : M ≤ M₁ := le_max_right 1 M
  have hM₁_pos : 0 < M₁ := by linarith
  have hsqrt_M₁_ge1 : (1 : ℝ) ≤ Real.sqrt M₁ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₁_ge1
  have hsqrt_M₁_pos : 0 < Real.sqrt M₁ := by linarith
  have hK_pos : 0 < K := by linarith
  have hp_pos : 0 < p := by linarith
  have hNs_rpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hNs_pos
  let C_T : ℝ := Real.sqrt (K * M₁ ^ k)
  have hCT_ge1 : (1 : ℝ) ≤ C_T := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hM₁_ge1))
  have hCT_pos : 0 < C_T := by linarith
  let r_s : ℝ := (16 * M₁ * C_T ^ 3)⁻¹
  have hrs_pos : 0 < r_s := by positivity
  let s₀ : ℝ := r_s / (2 * Real.sqrt M₁ * Real.sqrt (k : ℝ))
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₁_le_s₀ : (N_s : ℝ)⁻¹ ≤ s₀ := by
    rw [inv_le_comm₀ hNs_rpos hs₀_pos]
    calc s₀⁻¹ = (2 * Real.sqrt M₁ * Real.sqrt (k : ℝ)) * (16 * M₁ * C_T ^ 3) := by
            dsimp only [s₀, r_s]
            field_simp [hsqrt_M₁_pos.ne', hsqrt_k_pos.ne', hM₁_pos.ne', hCT_pos.ne']
      _ ≤ (N_s : ℝ) := hNs_ge
  have h2s₀_le1 : 2 * s₀ ≤ 1 := by
    have hrs_le : r_s ≤ 1 / 16 := by
      dsimp only [r_s]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ M₁ * C_T ^ 3 :=
        one_le_mul_of_one_le_of_one_le hM₁_ge1 (one_le_pow₀ hCT_ge1)
      linarith
    have hden : (1 : ℝ) ≤ Real.sqrt M₁ * Real.sqrt (k : ℝ) :=
      one_le_mul_of_one_le_of_one_le hsqrt_M₁_ge1 hsqrt_k_ge1
    calc 2 * s₀ = r_s / (Real.sqrt M₁ * Real.sqrt (k : ℝ)) := by dsimp only [s₀]; ring
      _ ≤ r_s / 1 := div_le_div_of_nonneg_left hrs_pos.le zero_lt_one hden
      _ ≤ 1 := by linarith
  by_cases hempty :
      ∀ c ∈ 𝓣_b, tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) = ∅
  · exact hypersurfaceDecouplingBound_of_tsupport_empty 𝓣_b f p p _ hempty
  push Not at hempty
  obtain ⟨c_w, hc_w, hne_w⟩ := hempty
  obtain ⟨ξ_w, hξ_w⟩ := hne_w
  have hc_w_mem : c_w ∈ 𝓣 := (Finset.mem_filter.mp hc_w).1
  let x_w : EuclideanSpace ℝ (Fin (k + 1)) := hypersurfaceHorizProj ξ_w
  let x₀ : EuclideanSpace ℝ (Fin k) := hypersurfaceTailProj x_w
  have hw_info := hsupp c_w hc_w_mem hξ_w
  have hx₀_mem : x₀ ∈ unitFreqCube k := by
    rw [mem_unitFreqCube_iff_abs_le]
    intro j
    exact mem_unitFreqCube_iff_abs_le.mp hw_info.1.1 j.succ
  -- L∞ diameter of 𝓣_b is ≤ 2 * s₀
  have hc_b_dist : ∀ c ∈ 𝓣_b, ∀ i : Fin (k + 1), |c i - b i| ≤ (N_s : ℝ)⁻¹ / 2 :=
    fun c hc i ↦ by
      have hc𝓣 := (Finset.mem_filter.mp hc).1
      have hcb := (Finset.mem_filter.mp hc).2
      have hc2 : ∀ j : Fin (k + 1), |c j| ≤ 2 :=
        h𝓣.2.2.1 c hc𝓣 (by intro j; simp only [sub_self, abs_zero]; positivity)
      have hmem := mem_hypersurfaceCube_boxGrid hNs_pos hc2
      rw [hcb, mem_hypersurfaceCube_iff] at hmem
      exact hmem i
  have hxw_b_dist : ∀ i : Fin (k + 1), |x_w i - b i| ≤ (N_s : ℝ)⁻¹ := fun i ↦ by
    have h1 := mem_hypersurfaceCube_iff.mp hw_info.1.2 i
    have h2 := hc_b_dist c_w hc_w i
    calc |x_w i - b i| = |(x_w i - c_w i) + (c_w i - b i)| := by congr 1; ring
      _ ≤ |x_w i - c_w i| + |c_w i - b i| := abs_add_le _ _
      _ ≤ A * Real.sqrt δ / 2 + (N_s : ℝ)⁻¹ / 2 := add_le_add h1 h2
      _ ≤ (N_s : ℝ)⁻¹ := by linarith
  have hc_xw_dist : ∀ c ∈ 𝓣_b, ∀ i : Fin (k + 1), |c i - x_w i| ≤ 2 * s₀ :=
    fun c hc i ↦ by
      have h1 := hc_b_dist c hc i
      have h2 := hxw_b_dist i
      calc |c i - x_w i| = |(c i - b i) + (b i - x_w i)| := by congr 1; ring
        _ ≤ |c i - b i| + |b i - x_w i| := abs_add_le _ _
        _ = |c i - b i| + |x_w i - b i| := by rw [abs_sub_comm (b i) (x_w i)]
        _ ≤ (N_s : ℝ)⁻¹ / 2 + (N_s : ℝ)⁻¹ := add_le_add h1 h2
        _ ≤ 2 * (N_s : ℝ)⁻¹ := by linarith [inv_pos.mpr hNs_rpos]
        _ ≤ 2 * s₀ := by linarith
  have hx_xw_dist : ∀ c ∈ 𝓣_b,
      ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
      ∀ i : Fin (k + 1), |hypersurfaceHorizProj ξ i - x_w i| ≤ 2 * s₀ :=
    fun c hc ξ hξ i ↦ by
      have hc𝓣 := (Finset.mem_filter.mp hc).1
      have h1 := mem_hypersurfaceCube_iff.mp (hsupp c hc𝓣 hξ).1.2 i
      have h2 := hc_b_dist c hc i
      have h3 := hxw_b_dist i
      have hxb : |hypersurfaceHorizProj ξ i - b i| ≤ (N_s : ℝ)⁻¹ := by
        calc |hypersurfaceHorizProj ξ i - b i|
            = |(hypersurfaceHorizProj ξ i - c i) + (c i - b i)| := by congr 1; ring
          _ ≤ |hypersurfaceHorizProj ξ i - c i| + |c i - b i| := abs_add_le _ _
          _ ≤ A * Real.sqrt δ / 2 + (N_s : ℝ)⁻¹ / 2 := add_le_add h1 h2
          _ ≤ (N_s : ℝ)⁻¹ := by linarith
      calc |hypersurfaceHorizProj ξ i - x_w i|
          = |(hypersurfaceHorizProj ξ i - b i) + (b i - x_w i)| := by congr 1; ring
        _ ≤ |hypersurfaceHorizProj ξ i - b i| + |b i - x_w i| := abs_add_le _ _
        _ = |hypersurfaceHorizProj ξ i - b i| + |x_w i - b i| := by rw [abs_sub_comm (b i) (x_w i)]
        _ ≤ (N_s : ℝ)⁻¹ + (N_s : ℝ)⁻¹ := add_le_add hxb h3
        _ ≤ 2 * s₀ := by linarith
  -- Spectral diagonalization of H₀ := hypersurfaceHessianMatrix ψ₁ x₀
  have hH₀_symm : (hypersurfaceHessianMatrix ψ₁ x₀).IsSymm :=
    isSymm_hypersurfaceHessianMatrix_of_contDiffOn (hψ₁.2.1.of_le (by norm_num)) hx₀_mem
  have hH₀_op : ∀ v : EuclideanSpace ℝ (Fin k),
      ‖WithLp.toLp 2 (hypersurfaceHessianMatrix ψ₁ x₀ *ᵥ v.ofLp)‖ ≤ M₁ * ‖v‖ := by
    intro v
    have hle := norm_mulVec_le_of_multilinear_two
      (iteratedFDerivWithin ℝ 2 ψ₁ (unitFreqCube k) x₀)
      (hypersurfaceHessianMatrix ψ₁ x₀) (fun i j ↦ rfl) v
    have hM2 : ‖iteratedFDerivWithin ℝ 2 ψ₁ (unitFreqCube k) x₀‖ ≤ M₁ :=
      (hψ₁.2.2 x₀ hx₀_mem).2.2.1.trans hM_le_M₁
    exact hle.trans (mul_le_mul_of_nonneg_right hM2 (norm_nonneg v))
  obtain ⟨T, σ, hσ, hT_norm, hTinv_norm, hT_diag⟩ :=
    exists_spectral_diag_of_det_bound hH₀_symm hK hM₁_ge1 (hψK.2 x₀ hx₀_mem) hH₀_op
  -- Curvature normalization via rescaledPhase_props
  have hrs_small : r_s * M * C_T ^ 3 ≤ 1 / 16 := by
    calc r_s * M * C_T ^ 3 ≤ r_s * M₁ * C_T ^ 3 := by gcongr
      _ = 1 / 16 := by dsimp only [r_s]; field_simp [hM₁_pos.ne', hCT_pos.ne']
  obtain ⟨hΩ_conv, hΩ_u, _, hψ₀_sm, hψ₀_symm, hψ₀_D3, hψ₀_near⟩ :=
    rescaledPhase_props hψ₁ hx₀_mem T hrs_pos hT_norm hT_diag hrs_small
  let g₀ := fderivWithin ℝ ψ₁ (unitFreqCube k) x₀
  let Ω : Set (EuclideanSpace ℝ (Fin k)) := {u | x₀ + r_s • T u ∈ unitFreqCube k}
  let ψ₀ : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun u ↦ (r_s ^ 2)⁻¹ * (ψ₁ (x₀ + r_s • T u) - ψ₁ x₀ - g₀ (r_s • T u))
  let L_in := sepRescaleCLE T (deriv η₁ (x_w 0)) g₀ hrs_pos.ne'
  let b_in := graphPoint (hypersurfaceSeparableGraph η₁ ψ₁) x_w
  let η_new := parabolicRescaleCurve η₁ (x_w 0) r_s
  have hη_new : IsModelCurve η_new M c_eta :=
    parabolicRescaleCurve_isModelCurve hη₁ (x_w 0) hrs_pos
  -- Effective scale r_eff := √δ / (2 * s₀)
  let r_eff : ℝ := Real.sqrt δ / (2 * s₀)
  have hr_eff_pos : 0 < r_eff := by positivity
  have hr_eff_lt1 : r_eff < 1 := by
    rw [div_lt_one (by positivity)]
    have hle1 : Real.sqrt δ ≤ A * Real.sqrt δ :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hA
    linarith
  let δ_eff : ℝ := r_eff ^ 2
  have hδ_eff_pos : 0 < δ_eff := by positivity
  have hδ_eff_lt1 : δ_eff < 1 := by
    calc δ_eff < 1 ^ 2 := pow_lt_pow_left₀ hr_eff_lt1 hr_eff_pos.le (by norm_num)
      _ = 1 := one_pow 2
  have hsqrt_δ_eff : Real.sqrt δ_eff = r_eff := Real.sqrt_sq hr_eff_pos.le
  have hδ_le_δ_eff : δ ≤ δ_eff := by
    have h1 : Real.sqrt δ ≤ r_eff := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h2s₀_le1
    calc δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ0.le).symm
      _ ≤ r_eff ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hrs_reff_eq : r_s * r_eff = Real.sqrt M₁ * Real.sqrt (k : ℝ) * Real.sqrt δ := by
    dsimp only [r_eff, s₀]
    field_simp [hrs_pos.ne', hsqrt_M₁_pos.ne', hsqrt_k_pos.ne']
  let c_res : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun c ↦ (sepRescaleHorizCLE T hrs_pos.ne').symm (c - x_w)
  let π_snap : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun c ↦ snapGrid r_eff (c_res c)
  have hc_res_unit : ∀ c ∈ 𝓣_b, ∀ i : Fin (k + 1), |c_res c i| ≤ 1 := fun c hc i ↦ by
    refine Fin.cases ?_ ?_ i
    · simp only [c_res, sepRescaleHorizCLE_symm_zero, WithLp.ofLp_sub, Pi.sub_apply, abs_mul,
        abs_inv, abs_of_pos hrs_pos]
      calc r_s⁻¹ * |c 0 - x_w 0|
          ≤ r_s⁻¹ * (2 * s₀) := mul_le_mul_of_nonneg_left (hc_xw_dist c hc 0) (by positivity)
        _ = (Real.sqrt M₁ * Real.sqrt (k : ℝ))⁻¹ := by
            dsimp only [s₀]; field_simp [hrs_pos.ne', hsqrt_M₁_pos.ne', hsqrt_k_pos.ne']
        _ ≤ 1 := by
            rw [inv_le_one_iff₀]; right
            exact one_le_mul_of_one_le_of_one_le hsqrt_M₁_ge1 hsqrt_k_ge1
    · intro j
      have htail : ‖hypersurfaceTailProj (c_res c)‖ ≤ 1 := by
        have hcr : hypersurfaceTailProj (c_res c) =
            r_s⁻¹ • T.symm (hypersurfaceTailProj (c - x_w)) :=
          sepRescaleHorizCLE_symm_tail _ _ _
        rw [hcr, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrs_pos]
        have hsub_norm :
            ‖hypersurfaceTailProj (c - x_w)‖ ≤ Real.sqrt (k : ℝ) * (2 * s₀) :=
          norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦ hc_xw_dist c hc l.succ
        calc r_s⁻¹ * ‖T.symm (hypersurfaceTailProj (c - x_w))‖
            ≤ r_s⁻¹ * (Real.sqrt M₁ * ‖hypersurfaceTailProj (c - x_w)‖) :=
              mul_le_mul_of_nonneg_left (hTinv_norm _) (by positivity)
          _ ≤ r_s⁻¹ * (Real.sqrt M₁ * (Real.sqrt (k : ℝ) * (2 * s₀))) := by gcongr
          _ = 1 := by
              dsimp only [s₀]; field_simp [hrs_pos.ne', hsqrt_M₁_pos.ne', hsqrt_k_pos.ne']
      have hcoord : |c_res c j.succ| ≤ ‖hypersurfaceTailProj (c_res c)‖ := by
        rw [← hypersurfaceTailProj_apply]
        exact PiLp.norm_apply_le (hypersurfaceTailProj (c_res c)) j
      exact hcoord.trans htail
  let S_snap : Finset (EuclideanSpace ℝ (Fin (k + 1))) := 𝓣_b.image π_snap
  have hS_snap : IsPartialCubeTiling (k + 1) (Real.sqrt δ_eff) S_snap := by
    rw [hsqrt_δ_eff]
    have hImg : S_snap = (𝓣_b.image c_res).image (snapGrid r_eff) := by
      ext q; simp [S_snap, π_snap]
    rw [hImg]
    refine isPartialCubeTiling_image_snapGrid hr_eff_pos hr_eff_lt1.le (𝓣_b.image c_res) ?_
    intro u hu i
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    exact hc_res_unit c hc i
  let g_piece := fun c ↦ sepSchFreqAff L_in b_in (f c)
  have hscale_eff_nn : 0 ≤ modelDecouplingScale k p δ_eff := by
    rw [modelDecouplingScale_apply]; positivity
  have hbound_g : HypersurfaceDecouplingBound 𝓣_b g_piece p p
      (C_ps * δ_eff ^ (-ε) * modelDecouplingScale k p δ_eff *
        (C_fib * K ^ ((k + 1 : ℝ) / 2))) := by
    refine hypersurfaceDecouplingBound_repartition S_snap 𝓣_b π_snap
      (fun c hc ↦ Finset.mem_image_of_mem π_snap hc) g_piece hp_pos (by positivity) ?_ ?_
    · -- Outer decoupling on S_snap via K-free pramanik_seeger_decoupling
      refine hps δ_eff hδ_eff_pos hδ_eff_lt1 σ hσ η_new hη_new Ω hΩ_conv hΩ_u
        ψ₀ hψ₀_sm hψ₀_symm hψ₀_D3 hψ₀_near S_snap hS_snap _ ?_
      intro q hq ζ hζ
      obtain ⟨c, hc_fib, hζc⟩ := Set.mem_iUnion₂.mp (tsupp_four_sepSum_sub _ _ hζ)
      have hc_b : c ∈ 𝓣_b := (Finset.mem_filter.mp hc_fib).1
      have hc_q : π_snap c = q := (Finset.mem_filter.mp hc_fib).2
      have hc𝓣 : c ∈ 𝓣 := (Finset.mem_filter.mp hc_b).1
      let ξ := L_in ζ + b_in
      have hξ_mem : ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) :=
        tsupport_fourier_schwartzFreqAffine_subset L_in b_in (f c) hζc
      have hinfo := hsupp c hc𝓣 hξ_mem
      let x := hypersurfaceHorizProj ξ
      let y := hypersurfaceHorizProj ζ
      let u := hypersurfaceTailProj y
      have hx_eq : x = sepRescaleHorizCLE T hrs_pos.ne' y + x_w := by
        ext i
        simp only [x, ξ, L_in, b_in, y, map_add, sepRescaleCLE_horiz, hypersurfaceHorizProj_apply,
          WithLp.ofLp_add, Pi.add_apply, graphPoint_castSucc]
      have hy_eq : y = (sepRescaleHorizCLE T hrs_pos.ne').symm (x - x_w) := by
        rw [hx_eq, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
      have hu_Ω : u ∈ Ω := by
        change x₀ + r_s • T u ∈ unitFreqCube k
        have heq : x₀ + r_s • T u = hypersurfaceTailProj x := by
          dsimp only [x₀, u]
          rw [hx_eq, map_add, sepRescaleHorizCLE_tail, add_comm]
        rw [heq, mem_unitFreqCube_iff_abs_le]
        intro j
        exact mem_unitFreqCube_iff_abs_le.mp hinfo.1.1 j.succ
      have hu_norm : ‖u‖ ≤ 2 := by
        have h1 : ‖u‖ ≤ 1 := by
          have heq : u = r_s⁻¹ • T.symm (hypersurfaceTailProj (x - x_w)) := by
            dsimp only [u]; rw [hy_eq, sepRescaleHorizCLE_symm_tail]
          rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrs_pos]
          have hxn : ‖hypersurfaceTailProj (x - x_w)‖ ≤ Real.sqrt (k : ℝ) * (2 * s₀) :=
            norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦
              hx_xw_dist c hc_b ξ hξ_mem l.succ
          calc r_s⁻¹ * ‖T.symm (hypersurfaceTailProj (x - x_w))‖
              ≤ r_s⁻¹ * (Real.sqrt M₁ * ‖hypersurfaceTailProj (x - x_w)‖) :=
                mul_le_mul_of_nonneg_left (hTinv_norm _) (by positivity)
            _ ≤ r_s⁻¹ * (Real.sqrt M₁ * (Real.sqrt (k : ℝ) * (2 * s₀))) := by gcongr
            _ = 1 := by
                dsimp only [s₀]; field_simp [hrs_pos.ne', hsqrt_M₁_pos.ne', hsqrt_k_pos.ne']
        linarith
      have hhor_loc : y ∈ hypersurfaceCube q (max 2 (A + 1) * Real.sqrt δ_eff) := by
        rw [hsqrt_δ_eff, mem_hypersurfaceCube_iff]
        intro i
        have hsnap : |c_res c i - q i| ≤ r_eff / 2 := by
          rw [← hc_q]
          exact mem_hypersurfaceCube_iff.mp (mem_hypersurfaceCube_snapGrid hr_eff_pos (c_res c)) i
        have hy_c_eq : y - c_res c = (sepRescaleHorizCLE T hrs_pos.ne').symm (x - c) := by
          rw [hy_eq, ← map_sub]; congr 1; abel
        have hyc : |y i - c_res c i| ≤ A * r_eff / 2 := by
          change |(y - c_res c) i| ≤ A * r_eff / 2
          rw [hy_c_eq]
          refine Fin.cases ?_ ?_ i
          · simp only [sepRescaleHorizCLE_symm_zero, WithLp.ofLp_sub, Pi.sub_apply, abs_mul,
              abs_inv, abs_of_pos hrs_pos]
            have h0 := mem_hypersurfaceCube_iff.mp hinfo.1.2 0
            calc r_s⁻¹ * |x 0 - c 0|
                ≤ r_s⁻¹ * (A * Real.sqrt δ / 2) :=
                  mul_le_mul_of_nonneg_left h0 (by positivity)
              _ = A * r_eff / (2 * (Real.sqrt M₁ * Real.sqrt (k : ℝ))) := by
                  dsimp only [r_eff, s₀]
                  field_simp [hrs_pos.ne', hsqrt_M₁_pos.ne', hsqrt_k_pos.ne']
              _ ≤ A * r_eff / 2 := by
                  have hden : (2 : ℝ) ≤ 2 * (Real.sqrt M₁ * Real.sqrt (k : ℝ)) := by
                    have := one_le_mul_of_one_le_of_one_le hsqrt_M₁_ge1 hsqrt_k_ge1
                    linarith
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          · intro j
            have htail : ‖hypersurfaceTailProj
                ((sepRescaleHorizCLE T hrs_pos.ne').symm (x - c))‖ ≤ A * r_eff / 2 := by
              rw [sepRescaleHorizCLE_symm_tail, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hrs_pos]
              have hxc_norm : ‖hypersurfaceTailProj (x - c)‖ ≤
                  Real.sqrt (k : ℝ) * (A * Real.sqrt δ / 2) :=
                norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦
                  mem_hypersurfaceCube_iff.mp hinfo.1.2 l.succ
              calc r_s⁻¹ * ‖T.symm (hypersurfaceTailProj (x - c))‖
                  ≤ r_s⁻¹ * (Real.sqrt M₁ * ‖hypersurfaceTailProj (x - c)‖) :=
                    mul_le_mul_of_nonneg_left (hTinv_norm _) (by positivity)
                _ ≤ r_s⁻¹ * (Real.sqrt M₁ *
                      (Real.sqrt (k : ℝ) * (A * Real.sqrt δ / 2))) := by gcongr
                _ = A * r_eff / 2 := by
                    dsimp only [r_eff, s₀]
                    field_simp [hrs_pos.ne', hsqrt_M₁_pos.ne', hsqrt_k_pos.ne']
            have hcoord : |((sepRescaleHorizCLE T hrs_pos.ne').symm (x - c)) j.succ| ≤
                ‖hypersurfaceTailProj ((sepRescaleHorizCLE T hrs_pos.ne').symm (x - c))‖ := by
              rw [← hypersurfaceTailProj_apply]
              exact PiLp.norm_apply_le (hypersurfaceTailProj
                ((sepRescaleHorizCLE T hrs_pos.ne').symm (x - c))) j
            exact hcoord.trans htail
        have hle_max : A + 1 ≤ max 2 (A + 1) := le_max_right 2 (A + 1)
        calc |y i - q i| = |(y i - c_res c i) + (c_res c i - q i)| := by congr 1; ring
          _ ≤ |y i - c_res c i| + |c_res c i - q i| := abs_add_le _ _
          _ ≤ A * r_eff / 2 + r_eff / 2 := add_le_add hyc hsnap
          _ = (A + 1) * r_eff / 2 := by ring
          _ ≤ max 2 (A + 1) * r_eff / 2 := by gcongr
      have hvert_loc : |ζ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η_new ψ₀ y| ≤
          max 2 (A + 1) * δ_eff := by
        have hv := sepRescaleCLE_vertical_sub η₁ ψ₁ x_w T g₀ hrs_pos ζ
        dsimp only at hv
        have habs :
            r_s ^ 2 * |ζ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η_new ψ₀ y| ≤
              A * δ := by
          rw [← abs_of_pos (pow_pos hrs_pos 2), ← abs_mul, ← hv]
          exact hinfo.2
        have hδ_eff_eq : δ_eff = M₁ * (k : ℝ) * (δ / r_s ^ 2) := by
          dsimp only [δ_eff, r_eff, s₀]
          have h1 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
          have h2 : Real.sqrt M₁ ^ 2 = M₁ := Real.sq_sqrt hM₁_pos.le
          have h3 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
          rw [div_pow, h1]
          have h4 : (2 * (r_s / (2 * Real.sqrt M₁ * Real.sqrt (k : ℝ)))) ^ 2 =
              r_s ^ 2 / (M₁ * (k : ℝ)) := by
            have hsimp : 2 * (r_s / (2 * Real.sqrt M₁ * Real.sqrt (k : ℝ))) =
                r_s / (Real.sqrt M₁ * Real.sqrt (k : ℝ)) := by ring
            rw [hsimp, div_pow, mul_pow, h2, h3]
          rw [h4]
          field_simp [hrs_pos.ne', hM₁_pos.ne', hk_pos.ne']
        have hdiv : |ζ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η_new ψ₀ y| ≤
            A * (δ / r_s ^ 2) := by
          rw [← le_div_iff₀' (pow_pos hrs_pos 2)] at habs
          calc _ ≤ A * δ / r_s ^ 2 := habs
            _ = A * (δ / r_s ^ 2) := by ring
        have hMk1 : (1 : ℝ) ≤ M₁ * (k : ℝ) :=
          one_le_mul_of_one_le_of_one_le hM₁_ge1 hk_ge1
        have hA_le : A ≤ max 2 (A + 1) := (by linarith : A ≤ A + 1).trans (le_max_right _ _)
        calc |ζ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η_new ψ₀ y|
            ≤ A * (δ / r_s ^ 2) := hdiv
          _ ≤ A * (M₁ * (k : ℝ) * (δ / r_s ^ 2)) := by
              have hle : δ / r_s ^ 2 ≤ M₁ * (k : ℝ) * (δ / r_s ^ 2) :=
                le_mul_of_one_le_left (by positivity) hMk1
              exact mul_le_mul_of_nonneg_left hle (by positivity)
          _ = A * δ_eff := by rw [← hδ_eff_eq]
          _ ≤ max 2 (A + 1) * δ_eff := mul_le_mul_of_nonneg_right hA_le hδ_eff_pos.le
      exact ⟨hhor_loc, hu_Ω, hu_norm, hvert_loc⟩
    · -- Inner snapping fiber bound via volume packing + trivial Hölder
      intro q _
      let fib := 𝓣_b.filter fun c ↦ π_snap c = q
      let B_fib : ℝ := C_fib * K ^ ((k + 1 : ℝ) / 2)
      have hfib_card : (fib.card : ℝ) ≤ B_fib := by
        let c_q : EuclideanSpace ℝ (Fin (k + 1)) := x_w + sepRescaleHorizCLE T hrs_pos.ne' q
        have hpack := h𝓣.isPartialCubeTiling.card_filter_inter_cube_le (A := 1)
          (R := C_T * Real.sqrt M₁ * (k : ℝ) * Real.sqrt δ)
          zero_le_one (by positivity) c_q fib
          (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1) ?_
        · have h1 : ((C_T * Real.sqrt M₁ * (k : ℝ) * Real.sqrt δ + (1 + 1) * Real.sqrt δ) /
              Real.sqrt δ) ^ (k + 1) = (C_T * Real.sqrt M₁ * (k : ℝ) + 2) ^ (k + 1) := by
            congr 1; field_simp [(Real.sqrt_pos.mpr hδ0).ne']; ring
          have h2 :
              C_T * Real.sqrt M₁ * (k : ℝ) + 2 ≤ 3 * C_T * Real.sqrt M₁ * (k : ℝ) := by
            have hge1 : (1 : ℝ) ≤ C_T * Real.sqrt M₁ * (k : ℝ) :=
              one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le hCT_ge1 hsqrt_M₁_ge1) hk_ge1
            linarith
          have h3 : (3 * C_T * Real.sqrt M₁ * (k : ℝ)) ^ (k + 1) = B_fib := by
            dsimp only [B_fib, C_fib, C_T]
            rw [Real.sqrt_mul hK_pos.le]
            have hKpow : Real.sqrt K ^ (k + 1) = K ^ ((k + 1 : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
              congr 1; push_cast; ring
            calc (3 * (Real.sqrt K * Real.sqrt (M₁ ^ k)) * Real.sqrt M₁ * (k : ℝ)) ^ (k + 1)
                = (3 * Real.sqrt (M₁ ^ k) * Real.sqrt M₁ * (k : ℝ)) ^ (k + 1) *
                    Real.sqrt K ^ (k + 1) := by rw [← mul_pow]; congr 1; ring
              _ = _ := by rw [hKpow]
          calc (fib.card : ℝ) ≤ (C_T * Real.sqrt M₁ * (k : ℝ) + 2) ^ (k + 1) :=
                hpack.trans_eq h1
            _ ≤ (3 * C_T * Real.sqrt M₁ * (k : ℝ)) ^ (k + 1) :=
                pow_le_pow_left₀ (by positivity) h2 (k + 1)
            _ = B_fib := h3
        · intro c hc
          have hc_q : π_snap c = q := (Finset.mem_filter.mp hc).2
          refine ⟨c, ?_, ?_⟩
          · rw [mem_hypersurfaceCube_iff]; intro i; simp only [sub_self, abs_zero]; positivity
          · rw [mem_hypersurfaceCube_iff]
            have hdiff_eq : c - c_q = sepRescaleHorizCLE T hrs_pos.ne' (c_res c - q) := by
              dsimp only [c_q, c_res]
              rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]; abel
            have hsnap : ∀ l : Fin (k + 1), |c_res c l - q l| ≤ r_eff / 2 := fun l ↦ by
              rw [← hc_q]
              exact mem_hypersurfaceCube_iff.mp
                (mem_hypersurfaceCube_snapGrid hr_eff_pos (c_res c)) l
            intro i
            change |(c - c_q) i| ≤ C_T * Real.sqrt M₁ * (k : ℝ) * Real.sqrt δ / 2
            rw [hdiff_eq]
            refine Fin.cases ?_ ?_ i
            · simp only [sepRescaleHorizCLE_zero, abs_mul, abs_of_pos hrs_pos]
              have hsk : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
                have hsq : Real.sqrt (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
                  rw [Real.sq_sqrt hk_pos.le, sq]
                  exact le_mul_of_one_le_right hk_pos.le hk_ge1
                exact le_of_sq_le_sq hsq hk_pos.le
              calc r_s * |c_res c 0 - q 0|
                  ≤ r_s * (r_eff / 2) := mul_le_mul_of_nonneg_left (hsnap 0) hrs_pos.le
                _ = Real.sqrt M₁ * Real.sqrt (k : ℝ) * Real.sqrt δ / 2 := by
                    rw [← mul_div_assoc, hrs_reff_eq]
                _ ≤ C_T * Real.sqrt M₁ * (k : ℝ) * Real.sqrt δ / 2 := by
                    have h1 : Real.sqrt M₁ * Real.sqrt (k : ℝ) ≤
                        C_T * Real.sqrt M₁ * (k : ℝ) := by
                      calc Real.sqrt M₁ * Real.sqrt (k : ℝ)
                          = 1 * Real.sqrt M₁ * Real.sqrt (k : ℝ) := by ring
                        _ ≤ C_T * Real.sqrt M₁ * (k : ℝ) := by gcongr
                    gcongr
            · intro j
              have htail : ‖hypersurfaceTailProj
                  (sepRescaleHorizCLE T hrs_pos.ne' (c_res c - q))‖ ≤
                  C_T * Real.sqrt M₁ * (k : ℝ) * Real.sqrt δ / 2 := by
                rw [sepRescaleHorizCLE_tail, norm_smul, Real.norm_eq_abs, abs_of_pos hrs_pos]
                have hq_norm : ‖hypersurfaceTailProj (c_res c - q)‖ ≤
                    Real.sqrt (k : ℝ) * (r_eff / 2) :=
                  norm_le_sqrt_card_mul_of_abs_le (by positivity) fun l ↦ hsnap l.succ
                calc r_s * ‖T (hypersurfaceTailProj (c_res c - q))‖
                    ≤ r_s * (C_T * ‖hypersurfaceTailProj (c_res c - q)‖) :=
                      mul_le_mul_of_nonneg_left (hT_norm _) hrs_pos.le
                  _ ≤ r_s * (C_T * (Real.sqrt (k : ℝ) * (r_eff / 2))) := by gcongr
                  _ = C_T * (r_s * r_eff) * Real.sqrt (k : ℝ) / 2 := by ring
                  _ = C_T * (Real.sqrt M₁ * Real.sqrt (k : ℝ) * Real.sqrt δ) *
                        Real.sqrt (k : ℝ) / 2 := by rw [hrs_reff_eq]
                  _ = C_T * Real.sqrt M₁ * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) *
                        Real.sqrt δ / 2 := by ring
                  _ = C_T * Real.sqrt M₁ * (k : ℝ) * Real.sqrt δ / 2 := by
                        rw [Real.mul_self_sqrt hk_pos.le]
              have hcoord : |(sepRescaleHorizCLE T hrs_pos.ne' (c_res c - q)) j.succ| ≤
                  ‖hypersurfaceTailProj (sepRescaleHorizCLE T hrs_pos.ne' (c_res c - q))‖ := by
                rw [← hypersurfaceTailProj_apply]
                exact PiLp.norm_apply_le (hypersurfaceTailProj
                  (sepRescaleHorizCLE T hrs_pos.ne' (c_res c - q))) j
              exact hcoord.trans htail
      have hB_fib_ge1 : (1 : ℝ) ≤ B_fib := by
        dsimp only [B_fib, C_fib]
        have hM1k : (1 : ℝ) ≤ Real.sqrt (M₁ ^ k) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ hM₁_ge1)
        have hbase : (1 : ℝ) ≤ 3 * Real.sqrt (M₁ ^ k) * Real.sqrt M₁ * (k : ℝ) := by
          have := one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hM1k hsqrt_M₁_ge1) hk_ge1
          linarith
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbase)
          (Real.one_le_rpow hK (by positivity))
      refine (hypersurfaceDecouplingBound_trivial fib g_piece (by linarith)).mono_const ?_
      have hexp_nn : 0 ≤ 1 - 1 / p := by
        rw [sub_nonneg, div_le_one hp_pos]; linarith
      have hexp_le1 : 1 - 1 / p ≤ 1 := by
        have : 0 ≤ 1 / p := by positivity
        linarith
      calc (fib.card : ℝ) ^ (1 - 1 / p)
          ≤ B_fib ^ (1 - 1 / p) := Real.rpow_le_rpow (Nat.cast_nonneg _) hfib_card hexp_nn
        _ ≤ B_fib ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB_fib_ge1 hexp_le1
        _ = B_fib := Real.rpow_one B_fib
  have hbd_f := hypersurfaceDecouplingBound_freqAffine L_in b_in f hp_pos hbound_g
  refine hbd_f.mono_const ?_
  -- `δ ≤ δ_eff` implies `δ_eff^(-ε) ≤ δ^(-ε)` and `modelDecouplingScale` monotonicity.
  have heps_le : δ_eff ^ (-ε) ≤ δ ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hδ0 hδ_le_δ_eff (by linarith)
  have hscale_le : modelDecouplingScale k p δ_eff ≤ modelDecouplingScale k p δ := by
    rw [modelDecouplingScale_apply, modelDecouplingScale_apply]
    have hE_nn : 0 ≤ (k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) := by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact mul_nonneg (by positivity) (by linarith)
    exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hδ0) (Real.sqrt_le_sqrt hδ_le_δ_eff)
      (by linarith)
  gcongr

/-- Complete proof under standard Lean axioms of **Bourgain–Demeter separable $C^2 \oplus C^3$
hypersurface
$\ell^p(L^p)$ decoupling** with the explicit curvature factor `K ^ (2 * (k + 1 : ℝ))`. -/
theorem bourgainDemeter_separable_c2_decoupling_explicit (k : ℕ) :
    ∀ (ε p M c_eta A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((k + 1 : ℝ) + 2) / (k + 1 : ℝ) →
      0 ≤ M → 0 < c_eta → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ η, IsNonvanishingC2CurveOnUnitInterval η M c_eta →
          ∀ ψ, HasBoundedC3NormOnUnitCube k ψ M →
            (k = 0 ∨ HasNonzeroGaussianCurvatureOnUnitCube k ψ K) →
            ∀ 𝓣, IsHypersurfaceCubeTiling (k + 1) (Real.sqrt δ) 𝓣 → ∀ f,
              IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η ψ) δ A 𝓣 f →
                HypersurfaceDecouplingBound 𝓣 f p p
                  (C_dec * K ^ (2 * (k + 1 : ℝ)) * δ ^ (-ε) *
                    (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := by
  intro ε p M c_eta A hε hp2 hp_hi hM hc hA
  have hp_crit : p ≤ critExp k := hp_hi
  have hp_pos : 0 < p := by linarith
  -- Base dimension k = 0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨C_dec, hC_pos, h0⟩ := separable_c2_decoupling_zero hε hp2 hp_crit hM hc hA
    refine ⟨C_dec, hC_pos, fun K δ hK hδ0 hδ1 η hη ψ hψ hcurv 𝓣 h𝓣 f hsupp ↦ ?_⟩
    exact separable_reduce_to_modelCurve hp_pos hη hψ hcurv hsupp
      fun η₁ hη₁ ψ₁ _ _ g hg ↦ h0 K δ hK hδ0 hδ1 η₁ hη₁ ψ₁ 𝓣 h𝓣 g hg
  -- Positive fiber dimension k ≥ 1
  let A₀ : ℝ := max 2 (A + 1)
  have hA₀ : 2 ≤ A₀ := le_max_left 2 (A + 1)
  obtain ⟨C_ps, hC_ps_pos, hps⟩ :=
    pramanik_seeger_decoupling hk hε hp2 hp_crit hM hc hA₀
  let M₁ : ℝ := max 1 M
  have hM₁_ge1 : (1 : ℝ) ≤ M₁ := le_max_left 1 M
  have hM₁_pos : 0 < M₁ := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_k_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk_ge1
  have hsqrt_M₁_ge1 : (1 : ℝ) ≤ Real.sqrt M₁ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₁_ge1
  let C_s₀ : ℝ := 32 * M₁ * Real.sqrt M₁ * Real.sqrt (k : ℝ) * (Real.sqrt (M₁ ^ k)) ^ 3
  have hC_s₀_ge1 : (1 : ℝ) ≤ C_s₀ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (M₁ ^ k) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ hM₁_ge1)
    have h2 :
        (1 : ℝ) ≤ M₁ * Real.sqrt M₁ * Real.sqrt (k : ℝ) * (Real.sqrt (M₁ ^ k)) ^ 3 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hM₁_ge1 hsqrt_M₁_ge1) hsqrt_k_ge1)
        (one_le_pow₀ h1)
    dsimp only [C_s₀]; linarith
  let C_fib : ℝ := (3 * Real.sqrt (M₁ ^ k) * Real.sqrt M₁ * (k : ℝ)) ^ (k + 1)
  let C_dec : ℝ := max ((8 * A * C_s₀) ^ (k + 1)) ((8 * C_s₀) ^ (k + 1) * C_ps * C_fib)
  have hC_dec_pos : 0 < C_dec := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_dec, hC_dec_pos, ?_⟩
  intro K δ hK hδ0 hδ1 η hη ψ hψ hcurv 𝓣 h𝓣 f hsupp
  refine separable_reduce_to_modelCurve hp_pos hη hψ hcurv hsupp ?_
  intro η₁ hη₁ ψ₁ hψ₁ hcurv₁ g hg
  have hψK : HasNonzeroGaussianCurvatureOnUnitCube k ψ₁ K :=
    hcurv₁.resolve_left (Nat.pos_iff_ne_zero.mp hk)
  have hK_pos : 0 < K := by linarith
  let C_T : ℝ := Real.sqrt (K * M₁ ^ k)
  let S_inv : ℝ := (2 * Real.sqrt M₁ * Real.sqrt (k : ℝ)) * (16 * M₁ * C_T ^ 3)
  have hS_inv_eq : S_inv = C_s₀ * K ^ ((3 : ℝ) / 2) := by
    dsimp only [S_inv, C_s₀, C_T]
    rw [Real.sqrt_mul hK_pos.le, mul_pow]
    have hK32 : Real.sqrt K ^ 3 = K ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
      congr 1; norm_num
    rw [hK32]; ring
  have hS_inv_ge1 : (1 : ℝ) ≤ S_inv := by
    rw [hS_inv_eq]
    exact one_le_mul_of_one_le_of_one_le hC_s₀_ge1 (Real.one_le_rpow hK (by norm_num))
  let N_s : ℕ := ⌈S_inv⌉₊
  have hNs_ge : S_inv ≤ (N_s : ℝ) := Nat.le_ceil S_inv
  have hNs_pos : 0 < N_s := Nat.ceil_pos.mpr (by linarith)
  have hNs_rpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hNs_pos
  have hNs_le : (N_s : ℝ) ≤ 2 * S_inv := by
    have hlt : (N_s : ℝ) < S_inv + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  -- Split into large-δ and small-δ regimes relative to s₁ := N_s⁻¹
  by_cases hlarge : (N_s : ℝ)⁻¹ ≤ A * Real.sqrt δ
  · -- Large-δ regime: trivial Hölder bound
    refine (hypersurfaceDecouplingBound_trivial 𝓣 g (by linarith)).mono_const ?_
    have hcard_pos : (0 : ℝ) < (𝓣.card : ℝ) := Nat.cast_pos.mpr h𝓣.nonempty.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ (𝓣.card : ℝ) := by exact_mod_cast h𝓣.nonempty.card_pos
    have hsplit : (𝓣.card : ℝ) ^ (1 - 1 / p) =
        (𝓣.card : ℝ) ^ ((1 : ℝ) / 2) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
      rw [← Real.rpow_add hcard_pos]; congr 1; ring
    have hcard_half : (𝓣.card : ℝ) ^ ((1 : ℝ) / 2) ≤ (𝓣.card : ℝ) := by
      calc (𝓣.card : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (𝓣.card : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hcard_ge1 (by norm_num)
        _ = (𝓣.card : ℝ) := Real.rpow_one _
    have hcard_up : (𝓣.card : ℝ) ≤ (8 * A * C_s₀) ^ (k + 1) * K ^ (2 * (k + 1 : ℝ)) := by
      have hdiv : 4 / Real.sqrt δ ≤ 4 * A * (N_s : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hδ0)]
        have := mul_le_mul_of_nonneg_left hlarge (by positivity : (0 : ℝ) ≤ 4 * (N_s : ℝ))
        have hcancel : 4 * (N_s : ℝ) * (N_s : ℝ)⁻¹ = 4 := by field_simp [hNs_rpos.ne']
        linarith
      have hK_le : K ^ ((3 / 2 : ℝ) * (k + 1)) ≤ K ^ (2 * (k + 1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hK (by linarith)
      calc (𝓣.card : ℝ) ≤ (4 / Real.sqrt δ) ^ (k + 1) := h𝓣.card_le_four_div_pow
        _ ≤ (4 * A * (N_s : ℝ)) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hdiv (k + 1)
        _ ≤ (4 * A * (2 * S_inv)) ^ (k + 1) := by gcongr
        _ = (8 * A * C_s₀) ^ (k + 1) * (K ^ ((3 : ℝ) / 2)) ^ (k + 1) := by
            rw [hS_inv_eq, ← mul_pow]; congr 1; ring
        _ = (8 * A * C_s₀) ^ (k + 1) * K ^ ((3 / 2 : ℝ) * (k + 1)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; congr 1; push_cast; ring
        _ ≤ (8 * A * C_s₀) ^ (k + 1) * K ^ (2 * (k + 1 : ℝ)) := by gcongr
    have heps1 : (1 : ℝ) ≤ δ ^ (-ε) := by
      rw [Real.rpow_neg hδ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ0 _)]
      exact Real.rpow_le_one hδ0.le hδ1.le hε.le
    rw [hsplit]
    calc (𝓣.card : ℝ) ^ ((1 : ℝ) / 2) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)
        ≤ ((8 * A * C_s₀) ^ (k + 1) * K ^ (2 * (k + 1 : ℝ))) *
            (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
          mul_le_mul_of_nonneg_right (hcard_half.trans hcard_up) (by positivity)
      _ ≤ (C_dec * K ^ (2 * (k + 1 : ℝ)) * δ ^ (-ε)) *
            (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (8 * A * C_s₀) ^ (k + 1) * K ^ (2 * (k + 1 : ℝ))
              = (8 * A * C_s₀) ^ (k + 1) * K ^ (2 * (k + 1 : ℝ)) * 1 := by ring
            _ ≤ C_dec * K ^ (2 * (k + 1 : ℝ)) * δ ^ (-ε) := by
                gcongr
                exact le_max_left _ _
      _ = _ := by ring
  · -- Small-δ regime: partition by boxGrid (k + 1) N_s and invoke pos-fiber reduction
    push Not at hlarge
    let ℬ := 𝓣.image (boxGrid (k + 1) N_s)
    have hℬ : IsPartialCubeTiling (k + 1) (N_s : ℝ)⁻¹ ℬ :=
      isPartialCubeTiling_image_boxGrid hNs_pos 𝓣
    have hℬ_card :
        (ℬ.card : ℝ) ≤ (8 * C_s₀) ^ (k + 1) * K ^ ((3 / 2 : ℝ) * (k + 1)) := by
      calc (ℬ.card : ℝ) ≤ (4 / (N_s : ℝ)⁻¹) ^ (k + 1) := hℬ.card_le_four_div_pow
        _ = (4 * (N_s : ℝ)) ^ (k + 1) := by rw [div_inv_eq_mul]
        _ ≤ (4 * (2 * S_inv)) ^ (k + 1) := by gcongr
        _ = (8 * C_s₀) ^ (k + 1) * (K ^ ((3 : ℝ) / 2)) ^ (k + 1) := by
            rw [hS_inv_eq, ← mul_pow]; congr 1; ring
        _ = (8 * C_s₀) ^ (k + 1) * K ^ ((3 / 2 : ℝ) * (k + 1)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; congr 1; push_cast; ring
    have houter : HypersurfaceDecouplingBound ℬ
        (fun b ↦ ∑ c ∈ 𝓣.filter fun c ↦ boxGrid (k + 1) N_s c = b, g c) p p
        ((8 * C_s₀) ^ (k + 1) * K ^ ((3 / 2 : ℝ) * (k + 1))) := by
      refine (hypersurfaceDecouplingBound_trivial ℬ _ (by linarith)).mono_const ?_
      let B_out : ℝ := (8 * C_s₀) ^ (k + 1) * K ^ ((3 / 2 : ℝ) * (k + 1))
      have hB_ge1 : (1 : ℝ) ≤ B_out :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
          (Real.one_le_rpow hK (by positivity))
      have hexp_nn : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp_pos]; linarith
      have hexp_le1 : 1 - 1 / p ≤ 1 := by
        have : 0 ≤ 1 / p := by positivity
        linarith
      calc (ℬ.card : ℝ) ^ (1 - 1 / p)
          ≤ B_out ^ (1 - 1 / p) := Real.rpow_le_rpow (Nat.cast_nonneg _) hℬ_card hexp_nn
        _ ≤ B_out ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB_ge1 hexp_le1
        _ = B_out := Real.rpow_one B_out
    have hinner : ∀ b ∈ ℬ, HypersurfaceDecouplingBound
        (𝓣.filter fun c ↦ boxGrid (k + 1) N_s c = b) g p p
        (C_ps * δ ^ (-ε) * modelDecouplingScale k p δ *
          (C_fib * K ^ ((k + 1 : ℝ) / 2))) :=
      fun b _ ↦ separable_c2_decoupling_pos_fiber hk hε hp2 hA hC_ps_pos hK hδ0 hps
        hη₁ hψ₁ hψK h𝓣 hg hNs_pos hNs_ge hlarge b
    have hscale_δ_nn : 0 ≤ modelDecouplingScale k p δ := by
      rw [modelDecouplingScale_apply]; positivity
    have hcomb := hypersurfaceDecouplingBound_repartition ℬ 𝓣 (boxGrid (k + 1) N_s)
      (fun c hc ↦ Finset.mem_image_of_mem _ hc) g hp_pos (by positivity) houter hinner
    refine hcomb.mono_const ?_
    have hK_mul : K ^ ((3 / 2 : ℝ) * (k + 1)) * K ^ ((k + 1 : ℝ) / 2) =
        K ^ (2 * (k + 1 : ℝ)) := by
      rw [← Real.rpow_add hK_pos]; congr 1; ring
    have hscale_le : modelDecouplingScale k p δ ≤ (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
      modelDecouplingScale_le_card_rpow hδ0 hp2 h𝓣
    have hC_le : (8 * C_s₀) ^ (k + 1) * C_ps * C_fib ≤ C_dec := le_max_right _ _
    calc (8 * C_s₀) ^ (k + 1) * K ^ ((3 / 2 : ℝ) * (k + 1)) *
            (C_ps * δ ^ (-ε) * modelDecouplingScale k p δ *
              (C_fib * K ^ ((k + 1 : ℝ) / 2)))
        = ((8 * C_s₀) ^ (k + 1) * C_ps * C_fib) *
            (K ^ ((3 / 2 : ℝ) * (k + 1)) * K ^ ((k + 1 : ℝ) / 2)) *
            δ ^ (-ε) * modelDecouplingScale k p δ := by ring
      _ = ((8 * C_s₀) ^ (k + 1) * C_ps * C_fib) * K ^ (2 * (k + 1 : ℝ)) *
            δ ^ (-ε) * modelDecouplingScale k p δ := by rw [hK_mul]
      _ ≤ C_dec * K ^ (2 * (k + 1 : ℝ)) * δ ^ (-ε) *
            (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by gcongr

/-- Existential-exponent wrapper for **Bourgain–Demeter separable $C^2 \oplus C^3$ hypersurface
$\ell^p(L^p)$ decoupling** matching the exact signature of
`MeasureTheory.bourgainDemeter_separable_c2_decoupling`. -/
theorem bourgainDemeter_separable_c2_decoupling_proof (k : ℕ) :
    ∃ C_dim : ℝ, 0 < C_dim ∧ ∀ (ε p M c_eta A : ℝ),
      0 < ε → 2 ≤ p → p ≤ 2 * ((k + 1 : ℝ) + 2) / (k + 1 : ℝ) →
      0 ≤ M → 0 < c_eta → 1 ≤ A →
      ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ (K δ : ℝ), 1 ≤ K → 0 < δ → δ < 1 →
        ∀ η, IsNonvanishingC2CurveOnUnitInterval η M c_eta →
          ∀ ψ, HasBoundedC3NormOnUnitCube k ψ M →
            (k = 0 ∨ HasNonzeroGaussianCurvatureOnUnitCube k ψ K) →
            ∀ 𝓣, IsHypersurfaceCubeTiling (k + 1) (Real.sqrt δ) 𝓣 → ∀ f,
              IsHypersurfaceDecouplingSupported (hypersurfaceSeparableGraph η ψ) δ A 𝓣 f →
                HypersurfaceDecouplingBound 𝓣 f p p
                  (C_dec * K ^ C_dim * δ ^ (-ε) *
                    (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
  ⟨2 * (k + 1 : ℝ), by positivity, bourgainDemeter_separable_c2_decoupling_explicit k⟩

end MainProof

end MeasureTheory
