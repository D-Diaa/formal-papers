module

public import PaperLib.Analysis.PDE.DirichletSemigroup.Domination
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Linear Variation of Constants for the Dirichlet Laplacian Semigroup

Proves the linear Duhamel (variation-of-constants) identity in both $L^2(\Omega)$ and $L^1(\Omega)$
for compactly supported classical $C^{1,2}$ profiles on any bounded open set $\Omega \subseteq E$,
without any boundary regularity assumptions on $\Omega$.

## Main declarations

* `TauCeti.PDE.dirichletSemigroupL2_variation_of_constants`
* `TauCeti.PDE.dirichletSemigroupL1_variation_of_constants`
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric NormedSpace Set TopologicalSpace TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal Real Topology

section VariationOfConstants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem norm_L2_le_of_ae_bound {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {g : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfg : (f : E → ℝ) =ᵐ[volume.restrict Ω] g) (hbdd : ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ M) :
    ‖f‖ ≤ (volume Ω).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ * M := by
  rw [Lp.norm_def, eLpNorm_congr_ae hfg]
  have h1 := eLpNorm_le_of_ae_bound (p := 2) (C := M) ((Lp.aestronglyMeasurable f).congr hfg)
    (hbdd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hfin : (volume.restrict Ω Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M ≠
      (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        hΩ.measure_lt_top.ne) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hM] at h2

private def lpTwoToOneAux {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 1 (volume.restrict Ω) :=
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent one_le_two).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (f + g)).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent one_le_two).toLp f)
            (((Lp.memLp g).mono_exponent one_le_two).toLp g),
          ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp,
          ((Lp.memLp g).mono_exponent one_le_two).coeFn_toLp, Lp.coeFn_add f g] with
          x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • f)).mono_exponent one_le_two).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent one_le_two).toLp f),
          ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp, Lp.coeFn_smul c f] with
          x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    ((volume Ω).toReal ^ ((1 : ℝ) / 2)) fun f ↦ by
      change ‖((Lp.memLp f).mono_exponent one_le_two).toLp f‖ ≤ _
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
        (Lp.aestronglyMeasurable f)
      rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp,
        Lp.norm_def]
      have hfin : eLpNorm f 2 (volume.restrict Ω) *
          (volume.restrict Ω Set.univ) ^ ((1 : ℝ) - (2 : ℝ)⁻¹) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (by
          rw [Measure.restrict_apply_univ]
          exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ.measure_lt_top.ne)
      have hto := ENNReal.toReal_mono hfin
        (by simpa only [one_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, inv_one] using h1)
      rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, mul_comm] at hto
      simpa only [show (1 : ℝ) - (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num] using hto

private theorem coeFn_lpTwoToOneAux {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    (lpTwoToOneAux hΩ f : E → ℝ) =ᵐ[volume.restrict Ω] (f : E → ℝ) :=
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  ((Lp.memLp f).mono_exponent one_le_two).coeFn_toLp

private theorem inner_gradient_eq_neg_inner_laplacian {Ω : Opens E}
    {u : E → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω) {uW : W1p volume Ω 2}
    (hu_grad : W1p.gradient uW =ᵐ[volume.restrict (Ω : Set E)] ∇ u)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : (f : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] Δ u) (v : W1p0 volume Ω 2) :
    ⟪W1p.gradient uW, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
      -⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  have hweak := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
    (hu_cd.of_le one_le_two)
  have hclosed : IsClosed {w : W1p volume Ω 2 |
      ⟪W1p.gradient uW, W1p.gradientL w⟫_ℝ = -⟪f, W1p.valueL w⟫_ℝ} :=
    isClosed_eq (continuous_const.inner W1p.gradientL.continuous)
      (continuous_const.inner W1p.valueL.continuous).neg
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_) v.2
  · simpa only [Set.mem_ofPred_eq, W1p.gradientL_apply, W1p.valueL_apply] using hmem
  · simp only [Set.mem_ofPred_eq, W1p.gradientL_apply, W1p.valueL_apply, L2.inner_def]
    have hL : ∫ x in (Ω : Set E), ⟪W1p.gradient uW x,
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ =
        ∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ u x⟫_ℝ := by
      rw [integral_congr_ae (by
          filter_upwards [hu_grad,
            W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) ψ ▸
              gradientTestFunctionLp_apply_ae 2 ψ] with x h1 h2
          rw [h1, h2, real_inner_comm]), ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set E)
      · simp [Set.indicator_of_mem hx]
      · have hev : (ψ : _ → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (ψ.tsupport_subset h)
        rw [Set.indicator_of_notMem hx]; dsimp only
        rw [inner_gradient_left, hev.fderiv_eq, fderiv_const_apply]; rfl
    have hR : ∫ x in (Ω : Set E),
        ⟪f x, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ =
        ∫ x, (ψ : _ → ℝ) x * Δ u x := by
      rw [integral_congr_ae (by
          filter_upwards [hf, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with
            x h1 h2
          rw [RCLike.inner_apply, conj_trivial, h1, h2]),
        ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set E)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, ψ.zero_on_compl hx]
    have h3 := hweak.integral_laplacian_smul_eq_neg_integral_inner ψ
    have h4 := hu_cd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    rw [hL, hR]; simp only [smul_eq_mul] at h3 h4; linarith

/-- **Linear variation of constants in `L²(Ω)` for compactly supported classical $C^{1,2}$
profiles.** Works on any bounded open set `Ω ⊆ E` with no boundary regularity required. -/
theorem dirichletSemigroupL2_variation_of_constants {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {t₀ T : ℝ} (ht₀T : t₀ < T) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) {W : ℝ → E → ℝ}
    (hsupp : ∀ t ∈ Set.Icc t₀ T, tsupport (W t) ⊆ K)
    (hW_cont : ContinuousOn (Function.uncurry W) (Set.Icc t₀ T ×ˢ Set.univ))
    (hWt_cont : ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ W s p.2) p.1)
      (Set.Icc t₀ T ×ˢ Set.univ))
    (hWΔ_cont : ContinuousOn (fun p : ℝ × E ↦ Δ (W p.1) p.2) (Set.Icc t₀ T ×ˢ Set.univ))
    (hdiff : ∀ t ∈ Set.Icc t₀ T, ∀ x : E,
      DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x)
    {W_L2 F_L2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hW_L2 : ∀ t ∈ Set.Icc t₀ T, (W_L2 t : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] W t)
    (hF_L2 : ∀ t ∈ Set.Icc t₀ T, (F_L2 t : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ deriv (fun s ↦ W s x) t - Δ (W t) x) :
    ∀ t ∈ Set.Icc t₀ T,
      W_L2 t = dirichletSemigroupL2 Ω (t - t₀).toNNReal (W_L2 t₀) +
        ∫ s in t₀..t, dirichletSemigroupL2 Ω (t - s).toNNReal (F_L2 s) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hW_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, W s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp s hs h)
  have hWt_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, deriv (fun r ↦ W r x) s = 0 := fun s hs x hx ↦ by
    have hIoo : ∀ r ∈ Set.Ioo t₀ T, deriv (fun u ↦ W u x) r = 0 := fun r hr ↦ by
      have hev : (fun u ↦ W u x) =ᶠ[𝓝 r] 0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr)
        fun u hu ↦ hW_zero u (Ioo_subset_Icc_self hu) x hx
      rw [hev.deriv_eq]; exact deriv_const r 0
    have hcont_x : ContinuousOn (fun r ↦ deriv (fun u ↦ W u x) r) (Set.Icc t₀ T) :=
      hWt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, trivial⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (show s ∈ closure (Set.Ioo t₀ T) by rw [closure_Ioo ht₀T.ne]; exact hs)
    have h1 := (hcont_x s hs).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hu_lim (Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hu_mem k)))
    exact tendsto_nhds_unique (h1.congr fun k ↦ hIoo (u k) (hu_mem k)) tendsto_const_nhds
  have hWΔ_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, Δ (W s) x = 0 := fun s hs x hx ↦ by
    have hev : W s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp s hs h)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [(hev.iteratedFDeriv ℝ 2).self_of_nhds]; simp
  have hmem2 : ∀ {g : ℝ → E → ℝ}, ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.univ) → (∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, g s x = 0) →
      ∀ s ∈ Set.Icc t₀ T, MemLp (g s) 2 (volume.restrict (Ω : Set E)) := fun hg_cont hg_zero s hs ↦
    ((continuous_iff_continuousAt.mpr fun _ ↦
      (hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦
        ⟨hs, trivial⟩).continuousAt Filter.univ_mem).memLp_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
        by_contra hnk; exact hx (hg_zero s hs x hnk)) hK.isClosed))).restrict _
  let W2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦
    if hs : s ∈ Set.Icc t₀ T then (hmem2 hW_cont hW_zero s hs).toLp (W s) else 0
  let Wt2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦
    if hs : s ∈ Set.Icc t₀ T then
      (hmem2 (g := fun r x ↦ deriv (fun u ↦ W u x) r) hWt_cont hWt_zero s hs).toLp _ else 0
  let WΔ2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦
    if hs : s ∈ Set.Icc t₀ T then
      (hmem2 (g := fun r x ↦ Δ (W r) x) hWΔ_cont hWΔ_zero s hs).toLp _ else 0
  have hcont_L2 : ∀ {g : ℝ → E → ℝ} (hg_cont : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.univ)) (hg_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, g s x = 0),
      ContinuousOn (fun s ↦
        if hs : s ∈ Set.Icc t₀ T then (hmem2 hg_cont hg_zero s hs).toLp (g s) else 0)
        (Set.Icc t₀ T) := fun {g} hg_cont hg_zero ↦ by
    have hunif := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (hg_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    set Cvol : ℝ := (volume (Ω : Set E)).toReal ^ (2 : ℝ≥0∞).toReal⁻¹
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif
      (ε / (Cvol + 1)) (by positivity)
    refine ⟨δ, hδ, fun r hr hrs ↦ ?_⟩
    rw [dist_eq_norm]; simp only [hr, hs, ↓reduceDIte]
    have hae : (((hmem2 hg_cont hg_zero r hr).toLp (g r) -
        (hmem2 hg_cont hg_zero s hs).toLp (g s) : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
        E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ g r x - g s x := by
      filter_upwards [Lp.coeFn_sub ((hmem2 hg_cont hg_zero r hr).toLp (g r))
          ((hmem2 hg_cont hg_zero s hs).toLp (g s)),
        (hmem2 hg_cont hg_zero r hr).coeFn_toLp,
        (hmem2 hg_cont hg_zero s hs).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    refine (norm_L2_le_of_ae_bound hΩ (M := ε / (Cvol + 1)) (by positivity) hae
      (ae_of_all _ fun x ↦ ?_)).trans_lt ?_
    · by_cases hxK : x ∈ K
      · have hdist : dist (r, x) (s, x) < δ := by simpa [Prod.dist_eq] using hrs
        exact le_of_lt (by
          simpa [Real.dist_eq] using hδ_unif (r, x) ⟨hr, hxK⟩ (s, x) ⟨hs, hxK⟩ hdist)
      · rw [hg_zero r hr x hxK, hg_zero s hs x hxK, sub_self, abs_zero]; positivity
    · have hC : 0 ≤ Cvol := by positivity
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hW2_cont : ContinuousOn W2 (Set.Icc t₀ T) := hcont_L2 hW_cont hW_zero
  have hWt2_cont : ContinuousOn Wt2 (Set.Icc t₀ T) := hcont_L2 hWt_cont hWt_zero
  have hWΔ2_cont : ContinuousOn WΔ2 (Set.Icc t₀ T) := hcont_L2 hWΔ_cont hWΔ_zero
  have hdom : ∀ s ∈ Set.Icc t₀ T, ∃ hmem : W2 s ∈ (dirichletLaplacianL2 Ω).domain,
      dirichletLaplacianL2 Ω ⟨W2 s, hmem⟩ = WΔ2 s := fun s hs ↦ by
    have hcd : ContDiff ℝ 2 (W s) := contDiff_iff_contDiffAt.mpr fun x ↦ (hdiff s hs x).2
    have hgrad_m : MemLp (∇ (W s)) 2 (volume.restrict (Ω : Set E)) :=
      (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hcd.continuous_fderiv two_ne_zero)).memLp_of_hasCompactSupport
        ((HasCompactSupport.fderiv (𝕜 := ℝ)
          (hK.of_isClosed_subset (isClosed_tsupport _) (hsupp s hs))).comp_left
            (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _))).restrict _
    have hW2_ae : (W2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] W s := by
      simp only [W2, hs, ↓reduceDIte]; exact (hmem2 hW_cont hW_zero s hs).coeFn_toLp
    let wW : W1p volume Ω 2 := W1p.mk (W2 s) (hgrad_m.toLp (∇ (W s)))
      (((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
        (hcd.of_le one_le_two).contDiffOn).congr_ae hW2_ae.symm).congr_ae_deriv
        (hgrad_m.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]))
    have hwW_grad : W1p.gradient wW =ᵐ[volume.restrict (Ω : Set E)] ∇ (W s) := by
      rw [show W1p.gradient wW = hgrad_m.toLp (∇ (W s)) from W1p.gradient_mk _ _ _]
      exact hgrad_m.coeFn_toLp
    let wW0 : W1p0 volume Ω 2 := ⟨wW, W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top
      hK hKΩ (by
        rw [show W1p.value wW = W2 s from W1p.value_mk _ _ _]
        filter_upwards [hW2_ae] with x hx hnx; rw [hx]; exact hW_zero s hs x hnx)⟩
    have hWΔ_ae : (WΔ2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] Δ (W s) := by
      simp only [WΔ2, hs, ↓reduceDIte]; exact (hmem2 hWΔ_cont hWΔ_zero s hs).coeFn_toLp
    have hsol : wW0 = dirichletResolventW1p0 Ω one_pos (W2 s - WΔ2 s) :=
      eq_dirichletResolventW1p0 Ω one_pos fun v ↦ by
        rw [dirichletForm_apply, one_mul,
          inner_gradient_eq_neg_inner_laplacian hcd.contDiffOn hwW_grad hWΔ_ae v,
          inner_sub_left]; change -⟪WΔ2 s, _⟫_ℝ + ⟪W1p.value wW, _⟫_ℝ = _
        rw [show W1p.value wW = W2 s from W1p.value_mk _ _ _]; ring
    have hW2_eq : dirichletResolventL2 Ω one_pos (W2 s - WΔ2 s) = W2 s := by
      rw [dirichletResolventL2_apply, ← hsol]; exact W1p.value_mk _ _ _
    exact ⟨by rw [dirichletLaplacianL2_domain_def]; exact ⟨W2 s - WΔ2 s, hW2_eq⟩,
      by rw [dirichletLaplacianL2_def Ω hW2_eq]; abel⟩
  have hW2_deriv : ∀ s ∈ Set.Ioo t₀ T, HasDerivAt W2 (Wt2 s) s := fun s hs ↦ by
    have hunif := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (hWt_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    set Cvol : ℝ := (volume (Ω : Set E)).toReal ^ (2 : ℝ≥0∞).toReal⁻¹
    obtain ⟨δ₁, hδ₁, hδ₁_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif
      (ε / (Cvol + 1)) (by positivity)
    set δ : ℝ := min δ₁ (min (s - t₀) (T - s))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
    refine ⟨δ, hδ, fun r hr hrs ↦ ?_⟩
    have hr_Icc : r ∈ Set.Icc t₀ T := by
      rw [Real.dist_eq, abs_lt] at hrs
      have h1 : δ ≤ s - t₀ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ T - s := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hs_Icc : s ∈ Set.Icc t₀ T := Ioo_subset_Icc_self hs
    rw [dist_eq_norm, slope_def_module]
    have hae : (((r - s)⁻¹ • (W2 r - W2 s) - Wt2 s : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
        E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ (r - s)⁻¹ * (W r x - W s x) - deriv (fun u ↦ W u x) s := by
      have hW2r : (W2 r : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] W r := by
        simp only [W2, hr_Icc, ↓reduceDIte]; exact (hmem2 hW_cont hW_zero r hr_Icc).coeFn_toLp
      have hW2s : (W2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] W s := by
        simp only [W2, hs_Icc, ↓reduceDIte]; exact (hmem2 hW_cont hW_zero s hs_Icc).coeFn_toLp
      have hWt2s : (Wt2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦
          deriv (fun u ↦ W u x) s := by
        simp only [Wt2, hs_Icc, ↓reduceDIte]; exact (hmem2 hWt_cont hWt_zero s hs_Icc).coeFn_toLp
      filter_upwards [Lp.coeFn_sub ((r - s)⁻¹ • (W2 r - W2 s)) (Wt2 s),
        Lp.coeFn_smul (r - s)⁻¹ (W2 r - W2 s), Lp.coeFn_sub (W2 r) (W2 s),
        hW2r, hW2s, hWt2s] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6]
    refine (norm_L2_le_of_ae_bound hΩ (M := ε / (Cvol + 1)) (by positivity) hae
      (ae_of_all _ fun x ↦ ?_)).trans_lt ?_
    · by_cases hxK : x ∈ K
      · have hne : r ≠ s := Set.mem_compl_singleton_iff.mp hr
        set a := min r s; set b := max r s
        have hab : a < b := lt_of_le_of_ne min_le_max fun h ↦ hne (by
          rcases le_total r s with h1 | h1 <;> simp [a, b, h1] at h <;> linarith)
        have ha_ge : t₀ ≤ a := le_min hr_Icc.1 hs_Icc.1
        have hb_le : b ≤ T := max_le hr_Icc.2 hs_Icc.2
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ W u x)
          (fun u ↦ deriv (fun v ↦ W v x) u) hab
          (fun u hu ↦ ((hdiff u ⟨ha_ge.trans hu.1, hu.2.trans hb_le⟩ x).1).continuousAt
            |>.continuousWithinAt)
          (fun u hu ↦ (hdiff u ⟨ha_ge.trans hu.1.le, hu.2.le.trans hb_le⟩ x).1.hasDerivAt)
        have hd : dist (ξ, x) (s, x) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]; dsimp only
          rw [Real.dist_eq, abs_lt] at hrs; have hleδ : δ ≤ δ₁ := min_le_left _ _
          rcases le_total r s with hle | hle
          · simp only [a, b, min_eq_left hle, max_eq_right hle] at hξ
            constructor <;> linarith [hξ.1, hξ.2]
          · simp only [a, b, min_eq_right hle, max_eq_left hle] at hξ
            constructor <;> linarith [hξ.1, hξ.2]
        have hmv : (r - s)⁻¹ * (W r x - W s x) = deriv (fun u ↦ W u x) ξ := by
          rw [hslope]; rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [a, b, min_eq_left hlt.le, max_eq_right hlt.le]
            field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
          · simp only [a, b, min_eq_right hgt.le, max_eq_left hgt.le, inv_mul_eq_div]
        have hunif_ξ := hδ₁_unif (ξ, x) ⟨⟨ha_ge.trans hξ.1.le, hξ.2.le.trans hb_le⟩, hxK⟩
          (s, x) ⟨hs_Icc, hxK⟩ hd
        rw [hmv, ← Real.dist_eq]; exact le_of_lt hunif_ξ
      · rw [hW_zero r hr_Icc x hxK, hW_zero s hs_Icc x hxK, hWt_zero s hs_Icc x hxK, sub_self,
          mul_zero, sub_self, abs_zero]; positivity
    · have hC : 0 ≤ Cvol := by positivity
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  let S₂ := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
  have hgen_apply : ∀ {A B : Lp ℝ 2 (volume.restrict (Ω : Set E)) →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set E))} (hAB : A = B) {x} (hA : x ∈ A.domain)
      (hB : x ∈ B.domain), A ⟨x, hA⟩ = B ⟨x, hB⟩ := by
    rintro A _ rfl _ _ _; rfl
  have hW_eq : ∀ s ∈ Set.Icc t₀ T, W2 s = W_L2 s := fun s hs ↦ Lp.ext <| by
    simp only [W2, hs, ↓reduceDIte]
    exact (hmem2 hW_cont hW_zero s hs).coeFn_toLp.trans (hW_L2 s hs).symm
  have hF_eq : ∀ s ∈ Set.Icc t₀ T, Wt2 s - WΔ2 s = F_L2 s := fun s hs ↦ Lp.ext <| by
    have hWt_ae : (Wt2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦
        deriv (fun u ↦ W u x) s := by
      simp only [Wt2, hs, ↓reduceDIte]; exact (hmem2 hWt_cont hWt_zero s hs).coeFn_toLp
    have hWΔ_ae : (WΔ2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] Δ (W s) := by
      simp only [WΔ2, hs, ↓reduceDIte]; exact (hmem2 hWΔ_cont hWΔ_zero s hs).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (Wt2 s) (WΔ2 s), hWt_ae, hWΔ_ae, hF_L2 s hs] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
  intro t ht
  have hψ_int : IntervalIntegrable (fun s ↦ S₂.realOperator (t - s) (Wt2 s - WΔ2 s)) volume t₀ t :=
    (S₂.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      ((hWt2_cont.sub hWΔ2_cont).mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc
      ht.1
  have hL2_id : W2 t = S₂.realOperator (t - t₀) (W2 t₀) +
      ∫ s in t₀..t, S₂.realOperator (t - s) (Wt2 s - WΔ2 s) := by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp
    · let φ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦ S₂.realOperator (t - s) (W2 s)
      have hφ_cont : ContinuousOn φ (Set.Icc t₀ t) :=
        S₂.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
          (hW2_cont.mono (Set.Icc_subset_Icc_right ht.2))
      have hφ_deriv : ∀ s ∈ Set.Ioo t₀ t,
          HasDerivAt φ (S₂.realOperator (t - s) (Wt2 s - WΔ2 s)) s := fun s hs ↦ by
        obtain ⟨hmem, hact⟩ := hdom s ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hmemS : W2 s ∈ S₂.domain := by
          rw [← S₂.generator_domain, dirichletSemigroupL2_generator_eq]; exact hmem
        have hback : HasDerivAt (fun u ↦ S₂.realOperator (t - u) (W2 s))
            (-(S₂.realOperator (t - s) (WΔ2 s))) s := by
          have h1 := S₂.realOperator_hasDerivWithinAt_Ici ⟨W2 s, hmemS⟩ (sub_pos.mpr hs.2).le
          rw [S₂.realOperator_generator_map ⟨W2 s, hmemS⟩,
            hgen_apply (dirichletSemigroupL2_generator_eq Ω) _ hmem, hact] at h1
          exact (h1.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hs.2))).comp_const_sub t s
        rw [hasDerivAt_iff_tendsto_slope] at hback ⊢
        have h1 : Tendsto (fun u ↦ S₂.realOperator (t - u) (slope W2 s u)) (𝓝[≠] s)
            (𝓝 (S₂.realOperator (t - s) (Wt2 s))) :=
          S₂.tendsto_realOperator_apply
            (((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds)
            (hasDerivAt_iff_tendsto_slope.mp (hW2_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩))
        have hsum := h1.add hback; rw [← sub_eq_add_neg, ← map_sub] at hsum
        refine hsum.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
        simp only [φ, slope_def_module, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hφ_cont hφ_deriv
        hψ_int
      dsimp only [φ] at hftc; rw [sub_self, S₂.realOperator_zero_apply] at hftc; rw [hftc]; abel
  rw [← hW_eq t ht, hL2_id, S₂.realOperator_def, hW_eq t₀ ⟨le_rfl, ht₀T.le⟩]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [S₂.realOperator_def, hF_eq s ⟨hs.1, hs.2.trans ht.2⟩]; rfl

/-- **Linear variation of constants in `L¹(Ω)` for compactly supported classical $C^{1,2}$
profiles.** Works on any bounded open set `Ω ⊆ E` with no boundary regularity required. -/
theorem dirichletSemigroupL1_variation_of_constants {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {t₀ T : ℝ} (ht₀T : t₀ < T) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) {W : ℝ → E → ℝ}
    (hsupp : ∀ t ∈ Set.Icc t₀ T, tsupport (W t) ⊆ K)
    (hW_cont : ContinuousOn (Function.uncurry W) (Set.Icc t₀ T ×ˢ Set.univ))
    (hWt_cont : ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ W s p.2) p.1)
      (Set.Icc t₀ T ×ˢ Set.univ))
    (hWΔ_cont : ContinuousOn (fun p : ℝ × E ↦ Δ (W p.1) p.2) (Set.Icc t₀ T ×ˢ Set.univ))
    (hdiff : ∀ t ∈ Set.Icc t₀ T, ∀ x : E,
      DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x)
    {W_L1 F_L1 : ℝ → Lp ℝ 1 (volume.restrict (Ω : Set E))}
    (hW_L1 : ∀ t ∈ Set.Icc t₀ T, (W_L1 t : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] W t)
    (hF_L1 : ∀ t ∈ Set.Icc t₀ T, (F_L1 t : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ deriv (fun s ↦ W s x) t - Δ (W t) x) :
    ∀ t ∈ Set.Icc t₀ T,
      W_L1 t = dirichletSemigroupL1 hΩ (t - t₀).toNNReal (W_L1 t₀) +
        ∫ s in t₀..t, dirichletSemigroupL1 hΩ (t - s).toNNReal (F_L1 s) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hW_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, W s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp s hs h)
  have hWt_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, deriv (fun r ↦ W r x) s = 0 := fun s hs x hx ↦ by
    have hIoo : ∀ r ∈ Set.Ioo t₀ T, deriv (fun u ↦ W u x) r = 0 := fun r hr ↦ by
      have hev : (fun u ↦ W u x) =ᶠ[𝓝 r] 0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr)
        fun u hu ↦ hW_zero u (Ioo_subset_Icc_self hu) x hx
      rw [hev.deriv_eq]; exact deriv_const r 0
    have hcont_x : ContinuousOn (fun r ↦ deriv (fun u ↦ W u x) r) (Set.Icc t₀ T) :=
      hWt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, trivial⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (show s ∈ closure (Set.Ioo t₀ T) by rw [closure_Ioo ht₀T.ne]; exact hs)
    have h1 := (hcont_x s hs).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hu_lim (Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (hu_mem k)))
    exact tendsto_nhds_unique (h1.congr fun k ↦ hIoo (u k) (hu_mem k)) tendsto_const_nhds
  have hWΔ_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, Δ (W s) x = 0 := fun s hs x hx ↦ by
    have hev : W s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp s hs h)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [(hev.iteratedFDeriv ℝ 2).self_of_nhds]; simp
  have hmem2 : ∀ {g : ℝ → E → ℝ}, ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2)
      (Set.Icc t₀ T ×ˢ Set.univ) → (∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, g s x = 0) →
      ∀ s ∈ Set.Icc t₀ T, MemLp (g s) 2 (volume.restrict (Ω : Set E)) := fun hg_cont hg_zero s hs ↦
    ((continuous_iff_continuousAt.mpr fun _ ↦
      (hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦
        ⟨hs, trivial⟩).continuousAt Filter.univ_mem).memLp_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
        by_contra hnk; exact hx (hg_zero s hs x hnk)) hK.isClosed))).restrict _
  let W2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦
    if hs : s ∈ Set.Icc t₀ T then (hmem2 hW_cont hW_zero s hs).toLp (W s) else 0
  let F2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦
    if hs : s ∈ Set.Icc t₀ T then
      (hmem2 (g := fun r x ↦ deriv (fun u ↦ W u x) r - Δ (W r) x)
        (hWt_cont.sub hWΔ_cont)
        (fun r hr x hx ↦ by rw [hWt_zero r hr x hx, hWΔ_zero r hr x hx, sub_self]) s hs).toLp _
    else 0
  have hW2_ae : ∀ s ∈ Set.Icc t₀ T, (W2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] W s :=
    fun s hs ↦ by simp only [W2, hs, ↓reduceDIte]; exact (hmem2 hW_cont hW_zero s hs).coeFn_toLp
  have hF2_ae : ∀ s ∈ Set.Icc t₀ T, (F2 s : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ deriv (fun u ↦ W u x) s - Δ (W s) x := fun s hs ↦ by
    simp only [F2, hs, ↓reduceDIte]
    exact (hmem2 (g := fun r x ↦ deriv (fun u ↦ W u x) r - Δ (W r) x)
      (hWt_cont.sub hWΔ_cont)
      (fun r hr x hx ↦ by rw [hWt_zero r hr x hx, hWΔ_zero r hr x hx, sub_self]) s hs).coeFn_toLp
  have hL2 := dirichletSemigroupL2_variation_of_constants hΩ ht₀T hK hKΩ hsupp hW_cont hWt_cont
    hWΔ_cont hdiff hW2_ae hF2_ae
  have hF2_cont : ContinuousOn F2 (Set.Icc t₀ T) := by
    have hg_cont : ContinuousOn (fun p : ℝ × E ↦ deriv (fun u ↦ W u p.2) p.1 - Δ (W p.1) p.2)
        (Set.Icc t₀ T ×ˢ Set.univ) := hWt_cont.sub hWΔ_cont
    have hg_zero : ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, deriv (fun u ↦ W u x) s - Δ (W s) x = 0 :=
      fun s hs x hx ↦ by rw [hWt_zero s hs x hx, hWΔ_zero s hs x hx, sub_self]
    have hunif := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (hg_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    set Cvol : ℝ := (volume (Ω : Set E)).toReal ^ (2 : ℝ≥0∞).toReal⁻¹
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif
      (ε / (Cvol + 1)) (by positivity)
    refine ⟨δ, hδ, fun r hr hrs ↦ ?_⟩
    rw [dist_eq_norm]
    have hae : ((F2 r - F2 s : Lp ℝ 2 (volume.restrict (Ω : Set E))) : E → ℝ) =ᵐ[volume.restrict
        (Ω : Set E)] fun x ↦ (deriv (fun u ↦ W u x) r - Δ (W r) x) -
          (deriv (fun u ↦ W u x) s - Δ (W s) x) := by
      filter_upwards [Lp.coeFn_sub (F2 r) (F2 s), hF2_ae r hr, hF2_ae s hs] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    refine (norm_L2_le_of_ae_bound hΩ (M := ε / (Cvol + 1)) (by positivity) hae
      (ae_of_all _ fun x ↦ ?_)).trans_lt ?_
    · by_cases hxK : x ∈ K
      · have hdist : dist (r, x) (s, x) < δ := by simpa [Prod.dist_eq] using hrs
        have hu := hδ_unif (r, x) ⟨hr, hxK⟩ (s, x) ⟨hs, hxK⟩ hdist
        rw [Real.dist_eq] at hu; exact le_of_lt hu
      · rw [hg_zero r hr x hxK, hg_zero s hs x hxK, sub_self, abs_zero]; positivity
    · have hC : 0 ≤ Cvol := by positivity
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hW_eq : ∀ s ∈ Set.Icc t₀ T, lpTwoToOneAux hΩ (W2 s) = W_L1 s := fun s hs ↦
    Lp.ext <| (coeFn_lpTwoToOneAux hΩ _).trans ((hW2_ae s hs).trans (hW_L1 s hs).symm)
  have hF_eq : ∀ s ∈ Set.Icc t₀ T, lpTwoToOneAux hΩ (F2 s) = F_L1 s := fun s hs ↦
    Lp.ext <| (coeFn_lpTwoToOneAux hΩ _).trans ((hF2_ae s hs).trans (hF_L1 s hs).symm)
  have hS_comm : ∀ (τ : ℝ) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))),
      lpTwoToOneAux hΩ (dirichletSemigroupL2 Ω τ.toNNReal f) =
        dirichletSemigroupL1 hΩ τ.toNNReal (lpTwoToOneAux hΩ f) := fun τ f ↦ by
    have hf2 : MemLp (lpTwoToOneAux hΩ f : E → ℝ) 2 (volume.restrict (Ω : Set E)) :=
      (Lp.memLp f).ae_eq (coeFn_lpTwoToOneAux hΩ f).symm
    have h1 := dirichletSemigroupL1_apply_of_memLp_two hΩ τ.toNNReal (lpTwoToOneAux hΩ f) hf2
    rw [Lp.ext (hf2.coeFn_toLp.trans (coeFn_lpTwoToOneAux hΩ f))] at h1
    exact Lp.ext ((coeFn_lpTwoToOneAux hΩ _).trans h1.symm)
  let S₂ := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
  intro t ht
  have hψ_int : IntervalIntegrable (fun s ↦ dirichletSemigroupL2 Ω (t - s).toNNReal (F2 s))
      volume t₀ t := by
    have hcont : ContinuousOn (fun s ↦ S₂.realOperator (t - s) (F2 s)) (Set.Icc t₀ t) :=
      S₂.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (hF2_cont.mono (Set.Icc_subset_Icc_right ht.2))
    exact (hcont.congr fun s _ ↦ (congrArg (fun T ↦ T (F2 s)) (S₂.realOperator_def (t - s))).symm
      ).intervalIntegrable_of_Icc ht.1
  have hmap := congrArg (lpTwoToOneAux hΩ) (hL2 t ht)
  rw [hW_eq t ht, map_add, hS_comm, hW_eq t₀ ⟨le_rfl, ht₀T.le⟩,
    ← (lpTwoToOneAux hΩ).intervalIntegral_comp_comm hψ_int] at hmap
  rw [hmap]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [hS_comm, hF_eq s ⟨hs.1, hs.2.trans ht.2⟩]

end VariationOfConstants

end TauCeti.PDE
end
