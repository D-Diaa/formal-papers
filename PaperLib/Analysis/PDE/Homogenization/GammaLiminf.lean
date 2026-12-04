module

public import PaperLib.Analysis.PDE.Homogenization.PeriodicWeakAveraging

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Periodic Elliptic Homogenization: Tartar's Div-Curl $\Gamma$-Liminf Theorem

Proves Tartar's compensated-compactness / div-curl $\Gamma$-liminf inequality for heterogeneous
periodic elliptic Dirichlet energies on arbitrary open subsets $\Omega \subset \mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), in both extended-real (`EReal`) and real (`ℝ`) formulations:
whenever $u_i \to u$ strongly in $L^2(\Omega)$ along any filter $l$ with $\varepsilon_i \to 0^+$,
$\liminf_l F_{\varepsilon_i}(u_i; \Omega) \ge F_{\mathrm{hom}}(\Omega, u)$.

## Main declarations

- `PaperLib.PeriodicHomogenization.liminf_ereal_heterogeneousDirichletEnergy_ge`:
  `EReal`-valued $\Gamma$-liminf inequality along an arbitrary filter `l` with
  `Tendsto ε l (𝓝[>] 0)`.
- `PaperLib.PeriodicHomogenization.liminf_heterogeneousDirichletEnergy_ge`:
  `ℝ`-valued $\Gamma$-liminf inequality under `IsCoboundedUnder (· ≥ ·) l`.

## References

* G. Dal Maso, *An Introduction to Gamma-Convergence*, Springer, 1993,
  doi:10.1007/978-1-4612-0327-8.
* A. Braides, *Gamma-Convergence for Beginners*, Oxford University Press, 2002,
  doi:10.1093/acprof:oso/9780198507840.001.0001.
* L. Tartar, *The General Theory of Homogenization*, Springer, 2009,
  doi:10.1007/978-3-642-05195-1.
* F. Murat, "Compacité par compensation", *Mém. Soc. Math. France* 1 (1979), 125–127,
  doi:10.24033/msmf.265.
* G. Nguetseng, "A general convergence result for a functional related to the theory of
  homogenization", *SIAM J. Math. Anal.* 20 (1989), no. 3, 608–623, doi:10.1137/0520043.
* G. Allaire, "Homogenization and two-scale convergence", *SIAM J. Math. Anal.* 23 (1992),
  no. 6, 1482–1518, doi:10.1137/0523084.
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  Pointwise Topology

namespace PaperLib.PeriodicHomogenization

section TartarGammaLiminf

variable {d : ℕ}

private lemma quasiMeasurePreserving_inv_smul' {ε : ℝ} (hε : 0 < ε) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • x) volume volume := by
  refine ⟨(measurable_id.const_smul ε⁻¹).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hε.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hε d)]
  exact Measure.smul_absolutelyContinuous

private lemma memLp_smul_restrict_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))} (hUΩ : U ⊆ Ω)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : MemLp g 2 (volume.restrict Ω))
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : AEStronglyMeasurable ϕ (volume.restrict U))
    {M : ℝ} (hM : ∀ x, |ϕ x| ≤ M) :
    MemLp (fun x ↦ ϕ x • g x) 2 (volume.restrict U) := by
  have hgU : MemLp g 2 (volume.restrict U) :=
    hg.mono_measure (Measure.restrict_mono hUΩ le_rfl)
  refine MemLp.of_le_mul hgU (hϕ.smul hgU.aestronglyMeasurable) (c := M) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private lemma memLp_vec_smul_restrict_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))} (hUΩ : U ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    {G : EuclideanSpace ℝ (Fin d) → E} (hG : AEStronglyMeasurable G (volume.restrict U))
    {M : ℝ} (hM : ∀ x, ‖G x‖ ≤ M) :
    MemLp (fun x ↦ f x • G x) 2 (volume.restrict U) := by
  have hfU : MemLp f 2 (volume.restrict U) :=
    hf.mono_measure (Measure.restrict_mono hUΩ le_rfl)
  refine MemLp.of_le_mul hfU (hfU.aestronglyMeasurable.smul hG) (c := M) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private lemma integral_rescaled_cellFlux_inner_gradient_eq_zero
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsCoercivePeriodicWeight w)
    (ξ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ∫ x, ⟪cellFlux w ξ (ε⁻¹ • x), ∇ ψ x⟫_ℝ = 0 := by
  let ψs : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ (ε • y)
  have hψs_cd : ContDiff ℝ ∞ ψs := hψ.comp (contDiff_id.const_smul ε)
  have hψs_cpt : HasCompactSupport ψs :=
    hsupp.comp_homeomorph (Homeomorph.smul (Units.mk0 ε hε.ne'))
  have hgrad_ψs : ∀ y, ∇ ψs y = ε • ∇ ψ (ε • y) := fun y ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left]
    have hfd_smul : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ε • z) y =
        ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.const_smul ε).fderiv
    have hfd : fderiv ℝ ψs y = (fderiv ℝ ψ (ε • y)).comp
        (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
      have h := fderiv_comp y (hψ.differentiable (by simp) (ε • y))
        (differentiableAt_id.const_smul ε)
      rwa [hfd_smul] at h
    rw [hfd, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, ← inner_gradient_left, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
  have h0 := integral_cellFlux_inner_gradient_eq_zero hw ξ hψs_cd hψs_cpt
  have hsc := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun y ↦ ⟪cellFlux w ξ y, ∇ ψs y⟫_ℝ) hε.le
  simp only [finrank_euclideanSpace_fin] at hsc
  have h0' : ∫ y, ε * ⟪cellFlux w ξ y, ∇ ψ (ε • y)⟫_ℝ = 0 := by
    have heq : (fun y ↦ ε * ⟪cellFlux w ξ y, ∇ ψ (ε • y)⟫_ℝ) =
        fun y ↦ ⟪cellFlux w ξ y, ∇ ψs y⟫_ℝ := funext fun y ↦ by
      rw [hgrad_ψs y, inner_smul_right]
    rw [heq, h0]
  have hlhs : ∫ a, ⟪cellFlux w ξ (ε⁻¹ • a), ∇ ψs (ε⁻¹ • a)⟫_ℝ =
      ε * ∫ a, ⟪cellFlux w ξ (ε⁻¹ • a), ∇ ψ a⟫_ℝ := by
    simp_rw [hgrad_ψs, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, inner_smul_right]
    exact integral_const_mul _ _
  have hrhs : ∫ x, ⟪cellFlux w ξ x, ∇ ψs x⟫_ℝ = 0 := h0
  rw [hlhs, hrhs, smul_zero] at hsc
  exact (mul_eq_zero.mp hsc).resolve_left hε.ne'

private lemma compensated_flux_gradient_pairing
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsCoercivePeriodicWeight w)
    (ξ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : W1p volume Ω 2)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ)
    (hsupp : HasCompactSupport ϕ) (htsupp : tsupport ϕ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hKU : tsupport ϕ ⊆ U) (hUΩ : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∫ x in U, ϕ x * ⟪cellFlux w ξ (ε⁻¹ • x), W1p.gradient u x⟫_ℝ =
      - ∫ x in U, ⟪cellFlux w ξ (ε⁻¹ • x), W1p.value u x • ∇ ϕ x⟫_ℝ := by
  obtain ⟨Mϕ, hMϕ0, hvϕ, hgϕ⟩ := (hϕ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hsupp
  let vu : W1p volume Ω 2 :=
    W1p.contDiffSMul ϕ hϕ hMϕ0 (fun x _ ↦ hvϕ x) (fun x _ ↦ hgϕ x) u
  have hvu_mem0 : vu ∈ w1p0Submodule volume Ω 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hsupp.isCompact htsupp ?_
    filter_upwards [W1p.value_contDiffSMul_ae hϕ hMϕ0 (fun x _ ↦ hvϕ x) (fun x _ ↦ hgϕ x) u]
      with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul]
  let vu0 : W1p0 volume Ω 2 := ⟨vu, hvu_mem0⟩
  let vTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 :=
    (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) vu0 : W1p volume ⊤ 2)
  obtain ⟨δ, hδ_pos, hδU⟩ := hsupp.isCompact.exists_cthickening_subset_open hUo hKU
  have hΩ_sub_top : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) :=
    SetLike.coe_subset_coe.mpr le_top
  have hval_ext_top : (W1p.value vTop : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)]
      (Ω : Set _).indicator (W1p.value vu) := by
    rw [show W1p.value vTop = W1p.value (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) vu0 : W1p volume ⊤ 2)
      from rfl, W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet hΩ_sub_top (W1p.value vu)
  have hgrad_ext_top : (W1p.gradient vTop : EuclideanSpace ℝ (Fin d) → _) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)]
      (Ω : Set _).indicator (W1p.gradient vu) := by
    rw [show W1p.gradient vTop =
        W1p.gradient (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) vu0 : W1p volume ⊤ 2) from rfl,
      W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet hΩ_sub_top (W1p.gradient vu)
  have hvTop_zero : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)),
      x ∉ tsupport ϕ → (vTop : Sobolev1JetLp volume ⊤ 2) x = 0 := by
    have hvu_val : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) → W1p.value vu x = ϕ x • W1p.value u x :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp
        (W1p.value_contDiffSMul_ae hϕ hMϕ0 (fun x _ ↦ hvϕ x) (fun x _ ↦ hgϕ x) u)
    have hvu_grad : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) →
        W1p.gradient vu x = ϕ x • W1p.gradient u x + W1p.value u x • ∇ ϕ x :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp
        (W1p.gradient_contDiffSMul_ae hϕ hMϕ0 (fun x _ ↦ hvϕ x) (fun x _ ↦ hgϕ x) u)
    have hcoe := W1p.coe_ae_eq_toLp_value_gradient vTop
    have hvu_val_top : ∀ᵐ x ∂(volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))),
        x ∈ (Ω : Set _) → W1p.value vu x = ϕ x • W1p.value u x := by
      simpa [Opens.coe_top] using hvu_val
    have hvu_grad_top : ∀ᵐ x ∂(volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))),
        x ∈ (Ω : Set _) →
          W1p.gradient vu x = ϕ x • W1p.gradient u x + W1p.value u x • ∇ ϕ x := by
      simpa [Opens.coe_top] using hvu_grad
    filter_upwards [hcoe, hval_ext_top, hgrad_ext_top,
      hvu_val_top, hvu_grad_top] with x hc hv hg hvv hvg hxK
    rw [hc]
    have hv0 : W1p.value vTop x = 0 := by
      rw [hv]; by_cases hxΩ : x ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ, hvv hxΩ, image_eq_zero_of_notMem_tsupport hxK, zero_smul]
      · exact indicator_of_notMem hxΩ _
    have hg0 : W1p.gradient vTop x = 0 := by
      rw [hg]; by_cases hxΩ : x ∈ (Ω : Set _)
      · have hgf0 : ∇ ϕ x = 0 := by
          rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hxK, map_zero]
        rw [indicator_of_mem hxΩ, hvg hxΩ, image_eq_zero_of_notMem_tsupport hxK, hgf0, zero_smul,
          smul_zero, add_zero]
      · exact indicator_of_notMem hxΩ _
    rw [hv0, hg0]; rfl
  let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun m ↦
    ⟨δ / (2 * ((m : ℝ) + 2)), δ / ((m : ℝ) + 2), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      nlinarith [hm0]⟩
  have hbump_lim : Tendsto (fun m ↦ (bump m).rOut) atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_mul δ
    rw [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    dsimp [bump]; push_cast; ring
  have hmoll_lim : Tendsto (fun m ↦ W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m)
      vTop)) atTop (𝓝 (W1p.gradient vTop)) :=
    (W1p.tendsto_iff_value_gradient.mp
      (W1p.tendsto_normedBumpL ENNReal.ofNat_ne_top hbump_lim vTop)).2
  let hpU := memLp_comp_inv_smul_of_isBounded (isZPeriodic_cellFlux w ξ)
    (memLp_cellFlux_unitCube hw ξ) hUb hε
  let pU : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict U) :=
    hpU.toLp (fun x ↦ cellFlux w ξ (ε⁻¹ • x))
  have hU_le_top : volume.restrict U ≤
      (1 : ℝ≥0∞) • volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    simpa [Opens.coe_top, Measure.restrict_univ, one_smul] using
      (Measure.restrict_le_self : volume.restrict U ≤ volume)
  let resU : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict U) :=
    Lp.LpToLpOfMeasureLeSMul (E := EuclideanSpace ℝ (Fin d)) (p := 2) ENNReal.one_ne_top hU_le_top
  have hres_lim : Tendsto (fun m ↦ ⟪pU, resU (W1p.gradient
      (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop))⟫_ℝ) atTop
      (𝓝 ⟪pU, resU (W1p.gradient vTop)⟫_ℝ) :=
    ((innerSL ℝ pU).continuous.tendsto _).comp ((resU.continuous.tendsto _).comp hmoll_lim)
  have hseq_zero : ∀ m, ⟪pU, resU (W1p.gradient
      (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop))⟫_ℝ = 0 := fun m ↦ by
    obtain ⟨Ψ, hΨ⟩ := W1p.normedBumpL_mem_range_of_ae_eq_zero ENNReal.ofNat_ne_top (bump m)
      hsupp.isCompact hvTop_zero
    let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))
    have hν_eq : ν = volume := by simp [ν, Opens.coe_top]
    have hΨ_supp_U : tsupport (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ U := by
      intro x hx
      refine hδU ?_
      by_contra hnot
      have hopen_compl : IsOpen (Metric.cthickening δ (tsupport ϕ))ᶜ :=
        isClosed_cthickening.isOpen_compl
      have hval_Ψ : (W1p.value (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν] (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
        rw [← hΨ, W1p.value_ofTestFunctionₗ]
        exact testFunctionLp_apply_ae (mu := volume) 2 Ψ
      let Jtop : Sobolev1JetLp volume ⊤ 2 := vTop.1
      let jetFun : EuclideanSpace ℝ (Fin d) → Sobolev1Jet (EuclideanSpace ℝ (Fin d)) := Jtop
      have hJt_top : MemLp ((tsupport ϕ).indicator jetFun) 2 ν :=
        (Lp.memLp Jtop).indicator hsupp.isCompact.measurableSet.nullMeasurableSet
      have hJeq : hJt_top.toLp ((tsupport ϕ).indicator jetFun) = Jtop := by
        apply Lp.ext
        filter_upwards [hJt_top.coeFn_toLp, hvTop_zero] with z hz1 hz2
        rw [hz1]; by_cases hzK : z ∈ tsupport ϕ
        · exact indicator_of_mem hzK _
        · simp [jetFun, Jtop, hzK, hz2 hzK]
      have hconv_ae : ((W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop :
          Sobolev1JetLp volume ⊤ 2) : EuclideanSpace ℝ (Fin d) → _) =ᵐ[ν]
          ((bump m).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν]
            (tsupport ϕ).indicator jetFun) := by
        rw [W1p.coe_normedBumpL, show (vTop : Sobolev1JetLp volume ⊤ 2) = Jtop from rfl, ← hJeq]
        exact normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (bump m) hJt_top
      have hval_ae : (W1p.value (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν]
          fun z ↦ WithLp.fst ((W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop :
            Sobolev1JetLp volume ⊤ 2) z) :=
        W1p.value_apply_ae (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop)
      have hΨ_zero_ν : ∀ᵐ z ∂ν, z ∈ (Metric.cthickening δ (tsupport ϕ))ᶜ →
          (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) z = 0 := by
        filter_upwards [hval_Ψ.symm, hval_ae, hconv_ae] with z hzΨ hzv hzc hzout
        rw [hzΨ, hzv, hzc]
        have hcz : ((bump m).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν]
            (tsupport ϕ).indicator jetFun) z = 0 := by
          rw [hν_eq]
          simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
          refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
          by_cases ht : (bump m).normed volume t = 0
          · simp [ht]
          · have htnorm : ‖t‖ < δ := by
              have hsupp_t : t ∈ support ((bump m).normed volume) := ht
              rw [(bump m).support_normed_eq, mem_ball_zero_iff] at hsupp_t
              exact hsupp_t.trans_le (by
                change δ / ((m : ℝ) + 2) ≤ δ
                exact div_le_self hδ_pos.le (by linarith))
            have hzt_not : z - t ∉ tsupport ϕ := fun hztK ↦ hzout (by
              refine Metric.mem_cthickening_of_dist_le z (z - t) δ (tsupport ϕ) hztK ?_
              rw [dist_eq_norm, sub_sub_cancel]; exact htnorm.le)
            simp [indicator_of_notMem hzt_not]
        rw [hcz]; rfl
      have hΨ_zero_vol : ∀ᵐ z ∂volume, z ∈ (Metric.cthickening δ (tsupport ϕ))ᶜ →
          (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) z = 0 := by
        rwa [← hν_eq]
      have hΨ_restr : (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Metric.cthickening δ (tsupport ϕ))ᶜ] 0 :=
        (ae_restrict_iff' hopen_compl.measurableSet).mpr hΨ_zero_vol
      have hΨ_eq0_on : EqOn (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) 0
          (Metric.cthickening δ (tsupport ϕ))ᶜ :=
        Measure.eqOn_open_of_ae_eq hΨ_restr hopen_compl
          Ψ.contDiff.continuous.continuousOn continuousOn_const
      have hx_not_supp : x ∉ tsupport (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
        intro hxts
        have hnhds := hopen_compl.mem_nhds hnot
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hxts _ hnhds
        exact hy2 (hΨ_eq0_on hy1)
      exact hx_not_supp hx
    have hgΨ : (resU (W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop)) :
        EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume.restrict U]
        ∇ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      have h1 : (resU (W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop)) :
          EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume.restrict U]
          W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop) :=
        Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top _
      have h2' : (W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop) :
          EuclideanSpace ℝ (Fin d) → _) =ᵐ[ν] ∇ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
        rw [← hΨ, W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := volume) 2 Ψ
      have h2 : (W1p.gradient (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop) :
          EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume] ∇ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
        simpa only [hν_eq] using h2'
      exact h1.trans (ae_restrict_of_ae h2)
    rw [L2.inner_def]
    have hint_eq : ∫ x in U, ⟪pU x, (resU (W1p.gradient
        (W1p.normedBumpL ENNReal.ofNat_ne_top (bump m) vTop))) x⟫_ℝ =
        ∫ x in U, ⟪cellFlux w ξ (ε⁻¹ • x), ∇ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hpU.coeFn_toLp, hgΨ] with x hx1 hx2
      have h1 : pU x = cellFlux w ξ (ε⁻¹ • x) := hx1
      have h2 : (resU _) x = ∇ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) x := hx2
      change ⟪pU x, (resU _) x⟫_ℝ = _; rw [h1, h2]
    have hglob_eq : ∫ x in U, ⟪cellFlux w ξ (ε⁻¹ • x), ∇ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
        ∫ x, ⟪cellFlux w ξ (ε⁻¹ • x), ∇ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
        have hxts : x ∉ tsupport (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) := fun hs ↦ hxU (hΨ_supp_U hs)
        rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hxts, map_zero, inner_zero_right]
    rw [hint_eq, hglob_eq]
    exact integral_rescaled_cellFlux_inner_gradient_eq_zero hw ξ hε Ψ.contDiff Ψ.hasCompactSupport
  simp_rw [hseq_zero] at hres_lim
  have hlim0 : ⟪pU, resU (W1p.gradient vTop)⟫_ℝ = 0 :=
    tendsto_nhds_unique hres_lim tendsto_const_nhds
  have htop_eq : volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
    simp [Opens.coe_top]
  have hgrad_vTop_U : (resU (W1p.gradient vTop) : EuclideanSpace ℝ (Fin d) → _) =ᵐ[
      volume.restrict U] fun x ↦ ϕ x • W1p.gradient u x + W1p.value u x • ∇ ϕ x := by
    have h1 : (resU (W1p.gradient vTop) : EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume.restrict U]
        W1p.gradient vTop :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top _
    have h2 : (W1p.gradient vTop : EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume]
        (Ω : Set _).indicator (W1p.gradient vu) := by simpa [Opens.coe_top] using hgrad_ext_top
    have h3 : W1p.gradient vu =ᵐ[volume.restrict U]
        fun x ↦ ϕ x • W1p.gradient u x + W1p.value u x • ∇ ϕ x :=
      (W1p.gradient_contDiffSMul_ae hϕ hMϕ0 (fun x _ ↦ hvϕ x) (fun x _ ↦ hgϕ x) u).filter_mono
        (ae_mono (Measure.restrict_mono hUΩ le_rfl))
    filter_upwards [h1, ae_restrict_of_ae h2, h3, ae_restrict_mem hUo.measurableSet]
      with x hx1 hx2 hx3 hxU
    rw [hx1, hx2, indicator_of_mem (hUΩ hxU), hx3]
  rw [L2.inner_def] at hlim0
  have hgu_U : MemLp (fun x ↦ ϕ x • W1p.gradient u x) 2 (volume.restrict U) :=
    memLp_smul_restrict_open hUΩ (Lp.memLp (W1p.gradient u))
      hϕ.continuous.aestronglyMeasurable.restrict hvϕ
  have hvu_U : MemLp (fun x ↦ W1p.value u x • ∇ ϕ x) 2 (volume.restrict U) :=
    memLp_vec_smul_restrict_open hUΩ (Lp.memLp (W1p.value u))
      (((hϕ.of_le (by simp)).continuous_gradient one_ne_zero).aestronglyMeasurable.restrict) hgϕ
  have hi1 : Integrable (fun x ↦ ϕ x * ⟪cellFlux w ξ (ε⁻¹ • x), W1p.gradient u x⟫_ℝ)
      (volume.restrict U) := by
    refine (L2.integrable_inner pU (hgu_U.toLp _)).congr ?_
    filter_upwards [hpU.coeFn_toLp, hgu_U.coeFn_toLp] with x hx1 hx2
    have h1 : pU x = cellFlux w ξ (ε⁻¹ • x) := hx1
    have h2 : (hgu_U.toLp _) x = ϕ x • W1p.gradient u x := hx2
    change ⟪pU x, (hgu_U.toLp _) x⟫_ℝ = _; rw [h1, h2, inner_smul_right]
  have hi2 : Integrable (fun x ↦ ⟪cellFlux w ξ (ε⁻¹ • x), W1p.value u x • ∇ ϕ x⟫_ℝ)
      (volume.restrict U) := by
    refine (L2.integrable_inner pU (hvu_U.toLp _)).congr ?_
    filter_upwards [hpU.coeFn_toLp, hvu_U.coeFn_toLp] with x hx1 hx2
    have h1 : pU x = cellFlux w ξ (ε⁻¹ • x) := hx1
    have h2 : (hvu_U.toLp _) x = W1p.value u x • ∇ ϕ x := hx2
    change ⟪pU x, (hvu_U.toLp _) x⟫_ℝ = _; rw [h1, h2]
  have heq_sum_U : ∫ x in U, ⟪pU x, (resU (W1p.gradient vTop)) x⟫_ℝ =
      (∫ x in U, ϕ x * ⟪cellFlux w ξ (ε⁻¹ • x), W1p.gradient u x⟫_ℝ) +
        ∫ x in U, ⟪cellFlux w ξ (ε⁻¹ • x), W1p.value u x • ∇ ϕ x⟫_ℝ := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hpU.coeFn_toLp, hgrad_vTop_U] with x hx1 hx2
    have h1 : pU x = cellFlux w ξ (ε⁻¹ • x) := hx1
    have h2 : (resU (W1p.gradient vTop)) x = ϕ x • W1p.gradient u x + W1p.value u x • ∇ ϕ x := hx2
    change ⟪pU x, (resU (W1p.gradient vTop)) x⟫_ℝ = _
    rw [h1, h2, inner_add_right, inner_smul_right]
  rw [heq_sum_U] at hlim0
  linarith

private lemma localized_tartar_tendsto
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsCoercivePeriodicWeight w)
    (ξ : EuclideanSpace ℝ (Fin d)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUΩ : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ)
    (hsupp : HasCompactSupport ϕ) (hKU : tsupport ϕ ⊆ U)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0))
    {us : ι → W1p volume Ω 2} {u : W1p volume Ω 2}
    (hus : Tendsto (fun i ↦ W1p.value (us i)) l (𝓝 (W1p.value u))) :
    Tendsto (fun i ↦ ∫ x in U,
        (2 * ϕ x * ⟪cellFlux w ξ ((ε i)⁻¹ • x), W1p.gradient (us i) x⟫_ℝ -
          ϕ x * (w ((ε i)⁻¹ • x) *
            ‖ξ + unitPeriodicExtend (cellCorrectorGrad w ξ) ((ε i)⁻¹ • x)‖ ^ 2))) l
      (𝓝 (∫ x in U, ϕ x * (2 * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ -
        ⟪homogenizedMatrix w ξ, ξ⟫_ℝ))) := by
  obtain ⟨hw_per, hw_meas, α, β, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  let gExt := unitPeriodicExtend (cellCorrectorGrad w ξ)
  let qξ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ w y * ‖ξ + gExt y‖ ^ 2
  have hgExt_ae : gExt =ᵐ[volume.restrict (unitCubeIcc d)] cellCorrectorGrad w ξ :=
    unitPeriodicExtend_ae_eq_restrict_unitCubeIcc _
  have hqξ_per : IsZPeriodic qξ := fun y k ↦ by
    dsimp only [qξ]
    have hg_per : gExt (y + zLatticeVec k) = gExt y := isZPeriodic_unitPeriodicExtend _ y k
    have hw_y : w (y + zLatticeVec k) = w y := hw_per y k
    rw [← zLatticeVec_def, hw_y, hg_per]
  have hqξ_int : IntegrableOn qξ (unitCubeIcc d) volume := by
    have hg_Lp : MemLp (fun y ↦ ξ + gExt y) 2 (volume.restrict (unitCubeIcc d)) :=
      (memLp_const ξ).add ((Lp.memLp (cellCorrectorGrad w ξ)).ae_eq hgExt_ae.symm)
    refine (hg_Lp.norm.integrable_sq.bdd_mul hw_meas (c := β) (ae_of_all _ fun y ↦ ?_)).congr
      (ae_of_all _ fun _ ↦ rfl)
    rw [Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd y).1)]; exact (hbd y).2
  have hqξ_mean : ∫ y in unitCubeIcc d, qξ y = ⟪homogenizedMatrix w ξ, ξ⟫_ℝ := by
    rw [inner_homogenizedMatrix_self_eq_integral hw ξ]
    exact integral_congr_ae (hgExt_ae.mono fun y hy ↦ by
      have hy' : gExt y = cellCorrectorGrad w ξ y := hy
      dsimp [qξ]; rw [hy'])
  have hq_lim := tendsto_integral_mul_periodic_inv_smul hqξ_per hqξ_int hϕ hsupp hε
  rw [hqξ_mean] at hq_lim
  obtain ⟨Mϕ, hMϕ0, hvϕ, hgϕ⟩ := (hϕ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hsupp
  obtain ⟨Cp, hCp_pos, hCp_bd⟩ := eventually_norm_toLp_comp_inv_smul_le_of_isBounded
    (isZPeriodic_cellFlux w ξ) (memLp_cellFlux_unitCube hw ξ) hUb hε
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have hgradϕ_meas : AEStronglyMeasurable (∇ ϕ) (volume.restrict U) :=
    ((hϕ.of_le (by simp)).continuous_gradient one_ne_zero).aestronglyMeasurable.restrict
  have hdiff_zero : Tendsto (fun i ↦ ∫ x in U,
      ⟪cellFlux w ξ ((ε i)⁻¹ • x), (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x⟫_ℝ) l (𝓝 0) := by
    have hus_norm : Tendsto (fun i ↦ Cp * Mϕ * ‖W1p.value (us i) - W1p.value u‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hus).const_mul (Cp * Mϕ)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hus_norm)
    filter_upwards [hε_pos, hCp_bd] with i hεi hCpi
    rw [sub_zero, Real.norm_eq_abs]
    let hpU := memLp_comp_inv_smul_of_isBounded (isZPeriodic_cellFlux w ξ)
      (memLp_cellFlux_unitCube hw ξ) hUb hεi
    let hd_Lp : MemLp (fun x ↦ (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x) 2
        (volume.restrict U) :=
      memLp_vec_smul_restrict_open hUΩ
        ((Lp.memLp (W1p.value (us i))).sub (Lp.memLp (W1p.value u))) hgradϕ_meas hgϕ
    have hhd_norm : ‖hd_Lp.toLp _‖ ≤ Mϕ * ‖W1p.value (us i) - W1p.value u‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      have he_le : eLpNorm (fun x ↦ (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x) 2
          (volume.restrict U) ≤
          ENNReal.ofReal Mϕ * eLpNorm (W1p.value (us i) - W1p.value u) 2
            (volume.restrict (Ω : Set _)) := by
        calc eLpNorm (fun x ↦ (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x) 2 (volume.restrict U)
            ≤ ENNReal.ofReal Mϕ * eLpNorm (fun x ↦ W1p.value (us i) x - W1p.value u x) 2
                (volume.restrict U) :=
              eLpNorm_le_mul_eLpNorm_of_ae_le_mul hd_Lp.aestronglyMeasurable
                (ae_of_all _ fun x ↦ by
                  rw [norm_smul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hgϕ x) (norm_nonneg _)) 2
          _ ≤ ENNReal.ofReal Mϕ * eLpNorm (fun x ↦ W1p.value (us i) x - W1p.value u x) 2
                (volume.restrict (Ω : Set _)) :=
              mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono hUΩ le_rfl)) _
          _ = ENNReal.ofReal Mϕ * eLpNorm (W1p.value (us i) - W1p.value u) 2
                (volume.restrict (Ω : Set _)) := by
              congr 1; exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.eLpNorm_ne_top _)) he_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMϕ0] at htr
    have heq_in : ∫ x in U,
        ⟪cellFlux w ξ ((ε i)⁻¹ • x), (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x⟫_ℝ =
        ⟪hpU.toLp _, hd_Lp.toLp _⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hpU.coeFn_toLp, hd_Lp.coeFn_toLp] with x hx1 hx2
      have h1 : (hpU.toLp _) x = cellFlux w ξ ((ε i)⁻¹ • x) := hx1
      have h2 : (hd_Lp.toLp _) x = (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x := hx2
      change ⟪cellFlux w ξ ((ε i)⁻¹ • x), _⟫_ℝ = ⟪(hpU.toLp _) x, (hd_Lp.toLp _) x⟫_ℝ
      rw [h1, h2]
    rw [heq_in]
    calc |⟪hpU.toLp _, hd_Lp.toLp _⟫_ℝ|
        ≤ ‖hpU.toLp _‖ * ‖hd_Lp.toLp _‖ := abs_real_inner_le_norm _ _
      _ ≤ Cp * (Mϕ * ‖W1p.value (us i) - W1p.value u‖) :=
          mul_le_mul (hCpi hεi) hhd_norm (norm_nonneg _) hCp_pos.le
      _ = Cp * Mϕ * ‖W1p.value (us i) - W1p.value u‖ := by ring
  let hu_U : MemLp (fun x ↦ W1p.value u x • ∇ ϕ x) 2 (volume.restrict U) :=
    memLp_vec_smul_restrict_open hUΩ (Lp.memLp (W1p.value u)) hgradϕ_meas hgϕ
  have hu_weak := tendsto_setIntegral_inner_periodic_inv_smul (isZPeriodic_cellFlux w ξ)
    (memLp_cellFlux_unitCube hw ξ) hUo.measurableSet hUb (hu_U.toLp _) hε
  have hp_mean : ∫ y in unitCubeIcc d, cellFlux w ξ y = homogenizedMatrix w ξ :=
    (homogenizedMatrix_apply_of_isCoercivePeriodicWeight hw ξ).symm
  have hu_weak_congr : Tendsto (fun i ↦ ∫ x in U,
      ⟪cellFlux w ξ ((ε i)⁻¹ • x), W1p.value u x • ∇ ϕ x⟫_ℝ) l
      (𝓝 (∫ x in U, ⟪homogenizedMatrix w ξ, W1p.value u x • ∇ ϕ x⟫_ℝ)) := by
    rw [hp_mean] at hu_weak
    have heq_rhs : ∫ x in U, ⟪homogenizedMatrix w ξ, (hu_U.toLp _) x⟫_ℝ =
        ∫ x in U, ⟪homogenizedMatrix w ξ, W1p.value u x • ∇ ϕ x⟫_ℝ :=
      integral_congr_ae (hu_U.coeFn_toLp.mono fun x hx ↦ by
        have hx' : (hu_U.toLp _) x = W1p.value u x • ∇ ϕ x := hx
        change ⟪homogenizedMatrix w ξ, (hu_U.toLp _) x⟫_ℝ = _; rw [hx'])
    rw [heq_rhs] at hu_weak
    refine hu_weak.congr' ?_
    filter_upwards [hε_pos] with i _
    refine integral_congr_ae (hu_U.coeFn_toLp.mono fun x hx ↦ ?_)
    have hx' : (hu_U.toLp _) x = W1p.value u x • ∇ ϕ x := hx
    change ⟪cellFlux w ξ ((ε i)⁻¹ • x), (hu_U.toLp _) x⟫_ℝ = _; rw [hx']
  have hibp_u : - ∫ x in U, ⟪homogenizedMatrix w ξ, W1p.value u x • ∇ ϕ x⟫_ℝ =
      ∫ x in U, ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ := by
    let ϕT : 𝓓(Ω, ℝ) := ⟨ϕ, hϕ, hsupp, hKU.trans hUΩ⟩
    have hmem_u := (mem_w1pSubmodule_iff u.1).mp u.2 ϕT (homogenizedMatrix w ξ)
    have hmem_u' : ∫ x in (Ω : Set _),
        (lineDeriv ℝ (ϕT : EuclideanSpace ℝ (Fin d) → ℝ) x (homogenizedMatrix w ξ) *
          W1p.value u x +
        (ϕT : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ) = 0 := by
      refine hmem_u.symm ▸ integral_congr_ae ?_
      filter_upwards with x
      simp [W1p.value_coe, Sobolev1JetLp.candidateWeakFDeriv_apply, W1p.gradient_coe,
        real_inner_comm]
    have hgu_U : MemLp (fun x ↦ ϕ x • W1p.gradient u x) 2 (volume.restrict U) :=
      memLp_smul_restrict_open hUΩ (Lp.memLp (W1p.gradient u))
        hϕ.continuous.aestronglyMeasurable.restrict hvϕ
    have hlhs : ∫ x in (Ω : Set _),
        (lineDeriv ℝ (ϕT : EuclideanSpace ℝ (Fin d) → ℝ) x (homogenizedMatrix w ξ) *
          W1p.value u x +
        (ϕT : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ) =
        (∫ x in U, ⟪homogenizedMatrix w ξ, W1p.value u x • ∇ ϕ x⟫_ℝ) +
          ∫ x in U, ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ := by
      have hΩ_eq_U : ∫ x in (Ω : Set _),
          (lineDeriv ℝ ϕ x (homogenizedMatrix w ξ) * W1p.value u x +
            ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ) =
          ∫ x in U, (lineDeriv ℝ ϕ x (homogenizedMatrix w ξ) * W1p.value u x +
            ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ) := by
        rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator hUo.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxU : x ∈ U
        · rw [indicator_of_mem (hUΩ hxU), indicator_of_mem hxU]
        · have hxts : x ∉ tsupport ϕ := fun hs ↦ hxU (hKU hs)
          rw [indicator_of_notMem hxU]
          by_cases hxΩ : x ∈ (Ω : Set _)
          · rw [indicator_of_mem hxΩ, lineDeriv_of_notMem_tsupport hxts,
              image_eq_zero_of_notMem_tsupport hxts, zero_mul, zero_mul, add_zero]
          · exact indicator_of_notMem hxΩ _
      have hΩ_eq_U' : ∫ x in (Ω : Set _),
          (lineDeriv ℝ (ϕT : EuclideanSpace ℝ (Fin d) → ℝ) x (homogenizedMatrix w ξ) *
            W1p.value u x +
          (ϕT : EuclideanSpace ℝ (Fin d) → ℝ) x *
            ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ) =
          ∫ x in U, (lineDeriv ℝ ϕ x (homogenizedMatrix w ξ) * W1p.value u x +
            ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ) := hΩ_eq_U
      rw [hΩ_eq_U']
      have hline_eq : ∀ x, lineDeriv ℝ ϕ x (homogenizedMatrix w ξ) * W1p.value u x =
          ⟪homogenizedMatrix w ξ, W1p.value u x • ∇ ϕ x⟫_ℝ := fun x ↦ by
        rw [(hϕ.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_smul_right,
          inner_gradient_right, RCLike.conj_to_real, mul_comm]
      simp_rw [hline_eq]
      have hU_fin : volume U < ⊤ := by
        obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
        exact (measure_mono hR).trans_lt measure_closedBall_lt_top
      have : IsFiniteMeasure (volume.restrict U) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin⟩
      have hi_a : Integrable (fun x ↦ ⟪homogenizedMatrix w ξ, W1p.value u x • ∇ ϕ x⟫_ℝ)
          (volume.restrict U) :=
        ((innerSL ℝ (homogenizedMatrix w ξ)).integrable_comp (hu_U.integrable one_le_two)).congr
          (ae_of_all _ fun _ ↦ by simp [innerSL_apply_apply, inner_smul_right])
      have hi_b : Integrable (fun x ↦ ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ)
          (volume.restrict U) :=
        ((innerSL ℝ (homogenizedMatrix w ξ)).integrable_comp (hgu_U.integrable one_le_two)).congr
          (ae_of_all _ fun _ ↦ by simp [innerSL_apply_apply])
      exact integral_add hi_a hi_b
    rw [hlhs] at hmem_u'
    linarith
  have hflux_lim : Tendsto (fun i ↦ ∫ x in U,
      ϕ x * ⟪cellFlux w ξ ((ε i)⁻¹ • x), W1p.gradient (us i) x⟫_ℝ) l
      (𝓝 (∫ x in U, ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ)) := by
    rw [← hibp_u]
    have hsum_lim := (hdiff_zero.add hu_weak_congr).neg
    rw [zero_add] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [hε_pos] with i hεi
    rw [compensated_flux_gradient_pairing hw ξ hεi (us i) hϕ hsupp (hKU.trans hUΩ) hUo hUb hKU hUΩ]
    congr 1
    let hpU := memLp_comp_inv_smul_of_isBounded (isZPeriodic_cellFlux w ξ)
      (memLp_cellFlux_unitCube hw ξ) hUb hεi
    let hd_Lp : MemLp (fun x ↦ (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x) 2
        (volume.restrict U) :=
      memLp_vec_smul_restrict_open hUΩ
        ((Lp.memLp (W1p.value (us i))).sub (Lp.memLp (W1p.value u))) hgradϕ_meas hgϕ
    have hi_d : Integrable (fun x ↦ ⟪cellFlux w ξ ((ε i)⁻¹ • x),
        (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x⟫_ℝ) (volume.restrict U) := by
      refine (L2.integrable_inner (hpU.toLp _) (hd_Lp.toLp _)).congr ?_
      filter_upwards [hpU.coeFn_toLp, hd_Lp.coeFn_toLp] with x hx1 hx2
      have h1 : (hpU.toLp _) x = cellFlux w ξ ((ε i)⁻¹ • x) := hx1
      have h2 : (hd_Lp.toLp _) x = (W1p.value (us i) x - W1p.value u x) • ∇ ϕ x := hx2
      change ⟪(hpU.toLp _) x, (hd_Lp.toLp _) x⟫_ℝ = _; rw [h1, h2]
    have hi_u : Integrable (fun x ↦ ⟪cellFlux w ξ ((ε i)⁻¹ • x), W1p.value u x • ∇ ϕ x⟫_ℝ)
        (volume.restrict U) := by
      refine (L2.integrable_inner (hpU.toLp _) (hu_U.toLp _)).congr ?_
      filter_upwards [hpU.coeFn_toLp, hu_U.coeFn_toLp] with x hx1 hx2
      have h1 : (hpU.toLp _) x = cellFlux w ξ ((ε i)⁻¹ • x) := hx1
      have h2 : (hu_U.toLp _) x = W1p.value u x • ∇ ϕ x := hx2
      change ⟪(hpU.toLp _) x, (hu_U.toLp _) x⟫_ℝ = _; rw [h1, h2]
    rw [← integral_add hi_d hi_u]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← inner_add_right, sub_smul, sub_add_cancel])
  have hq_U_lim : Tendsto (fun i ↦ ∫ x in U, ϕ x * qξ ((ε i)⁻¹ • x)) l
      (𝓝 (⟪homogenizedMatrix w ξ, ξ⟫_ℝ * ∫ x in U, ϕ x)) := by
    have heq_ϕ : ∫ x, ϕ x = ∫ x in U, ϕ x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦
        image_eq_zero_of_notMem_tsupport fun hs ↦ hxU (hKU hs)).symm
    rw [heq_ϕ] at hq_lim
    refine hq_lim.congr' (Eventually.of_forall fun i ↦ ?_)
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
      have h0 : ϕ x = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦ hxU (hKU hs)
      rw [h0, zero_mul]).symm
  have hcomb := (hflux_lim.const_mul 2).sub hq_U_lim
  have hrhs_eq : 2 * (∫ x in U, ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ) -
      ⟪homogenizedMatrix w ξ, ξ⟫_ℝ * (∫ x in U, ϕ x) =
      ∫ x in U, ϕ x * (2 * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ -
        ⟪homogenizedMatrix w ξ, ξ⟫_ℝ) := by
    have hϕU_int : IntegrableOn ϕ U volume :=
      (hϕ.continuous.integrable_of_hasCompactSupport hsupp).integrableOn
    have hgu_U : MemLp (fun x ↦ ϕ x • W1p.gradient u x) 2 (volume.restrict U) :=
      memLp_smul_restrict_open hUΩ (Lp.memLp (W1p.gradient u))
        hϕ.continuous.aestronglyMeasurable.restrict hvϕ
    have hU_fin : volume U < ⊤ := by
      obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
      exact (measure_mono hR).trans_lt measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin⟩
    have hi_1 : Integrable (fun x ↦ ϕ x * ⟪homogenizedMatrix w ξ, W1p.gradient u x⟫_ℝ)
        (volume.restrict U) :=
      ((innerSL ℝ (homogenizedMatrix w ξ)).integrable_comp (hgu_U.integrable one_le_two)).congr
        (ae_of_all _ fun _ ↦ by simp [innerSL_apply_apply])
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi_1.const_mul 2) (hϕU_int.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  rw [hrhs_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hε_pos] with i hεi
  let hpU := memLp_comp_inv_smul_of_isBounded (isZPeriodic_cellFlux w ξ)
    (memLp_cellFlux_unitCube hw ξ) hUb hεi
  let hgu_i : MemLp (fun x ↦ ϕ x • W1p.gradient (us i) x) 2 (volume.restrict U) :=
    memLp_smul_restrict_open hUΩ (Lp.memLp (W1p.gradient (us i)))
      hϕ.continuous.aestronglyMeasurable.restrict hvϕ
  have hi_flux : Integrable (fun x ↦ ϕ x * ⟪cellFlux w ξ ((ε i)⁻¹ • x), W1p.gradient (us i) x⟫_ℝ)
      (volume.restrict U) := by
    refine (L2.integrable_inner (hpU.toLp _) (hgu_i.toLp _)).congr ?_
    filter_upwards [hpU.coeFn_toLp, hgu_i.coeFn_toLp] with x hx1 hx2
    have h1 : (hpU.toLp _) x = cellFlux w ξ ((ε i)⁻¹ • x) := hx1
    have h2 : (hgu_i.toLp _) x = ϕ x • W1p.gradient (us i) x := hx2
    change ⟪(hpU.toLp _) x, (hgu_i.toLp _) x⟫_ℝ = _; rw [h1, h2, inner_smul_right]
  have hi_q : Integrable (fun x ↦ ϕ x * qξ ((ε i)⁻¹ • x)) (volume.restrict U) := by
    have hq_U := memLp_comp_inv_smul_of_isBounded hqξ_per
      (memLp_one_iff_integrable.mpr hqξ_int) hUb hεi
    exact ((memLp_one_iff_integrable.mp hq_U).bdd_mul
      hϕ.continuous.aestronglyMeasurable.restrict (c := Mϕ)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hvϕ x)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [← integral_const_mul, ← integral_sub (hi_flux.const_mul 2) hi_q]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [qξ, gExt]; ring)

private lemma pointwise_flux_bound {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ξ : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ_nn : ∀ x, 0 ≤ ϕ x)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ x ∂volume,
      2 * ϕ x * ⟪cellFlux w ξ (ε⁻¹ • x), g x⟫_ℝ -
        ϕ x * (w (ε⁻¹ • x) * ‖ξ + unitPeriodicExtend (cellCorrectorGrad w ξ) (ε⁻¹ • x)‖ ^ 2) ≤
      ϕ x * (w (ε⁻¹ • x) * ‖g x‖ ^ 2) := by
  obtain ⟨hw_per, _, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  let diffFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    cellFlux w ξ y - w y • (ξ + unitPeriodicExtend (cellCorrectorGrad w ξ) y)
  have hper_diff : IsZPeriodic diffFun :=
    (isZPeriodic_cellFlux w ξ).sub (hw_per.smul ((isZPeriodic_const ξ).add
      (isZPeriodic_unitPeriodicExtend _)))
  have hae_Q : ∀ᵐ y ∂volume.restrict (unitCubeIcc d), diffFun y = 0 := by
    filter_upwards [cellFlux_ae_eq_unitCube w ξ,
      unitPeriodicExtend_ae_eq_restrict_unitCubeIcc (cellCorrectorGrad w ξ)] with y hy1 hy2
    have h1 : cellFlux w ξ y = w y • (ξ + cellCorrectorGrad w ξ y) := hy1
    have h2 : unitPeriodicExtend (cellCorrectorGrad w ξ) y = cellCorrectorGrad w ξ y := hy2
    dsimp [diffFun]; rw [h1, h2, sub_self]
  have hae_all : ∀ᵐ y ∂volume, cellFlux w ξ y =
      w y • (ξ + unitPeriodicExtend (cellCorrectorGrad w ξ) y) := by
    let N : Set (EuclideanSpace ℝ (Fin d)) := {y | diffFun y ≠ 0}
    have hN_inv : ∀ k : zLattice d, k +ᵥ N = N := fun k ↦ by
      ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, Set.mem_ofPred_eq, N]
      rw [hper_diff.apply_vadd_zLattice (-k) y]
    have hNQ : volume (N ∩ unitCubeIco d) = 0 := by
      have h1 : ∀ᵐ y ∂volume.restrict (unitCubeIco d), y ∉ N := by
        rw [Measure.restrict_congr_set (unitCubeIco_ae_eq_unitCubeIcc d)]
        exact hae_Q.mono fun y hy hmem ↦ hmem hy
      rwa [ae_restrict_iff' (measurableSet_unitCubeIco d), ae_iff,
        show {y | ¬ (y ∈ unitCubeIco d → y ∉ N)} = N ∩ unitCubeIco d by
          ext y; simp [and_comm]] at h1
    have hN0 := (isAddFundamentalDomain_unitCubeIco d).measure_zero_of_invariant N hN_inv hNQ
    have haeN : ∀ᵐ y ∂volume, y ∉ N := compl_mem_ae_iff.mpr hN0
    exact haeN.mono fun y hy ↦ sub_eq_zero.mp (not_not.mp hy)
  have hae_scaled : ∀ᵐ x ∂volume, cellFlux w ξ (ε⁻¹ • x) =
      w (ε⁻¹ • x) • (ξ + unitPeriodicExtend (cellCorrectorGrad w ξ) (ε⁻¹ • x)) :=
    (quasiMeasurePreserving_inv_smul' hε).ae hae_all
  filter_upwards [hae_scaled] with x hx
  rw [hx, inner_smul_left, RCLike.conj_to_real]
  set v := ξ + unitPeriodicExtend (cellCorrectorGrad w ξ) (ε⁻¹ • x)
  have hw_nn : 0 ≤ w (ε⁻¹ • x) := hα.le.trans (hbd _).1
  have hsq : 0 ≤ ϕ x * w (ε⁻¹ • x) * ‖g x - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hϕ_nn x) hw_nn) (sq_nonneg _)
  have hcomm : ⟪g x, v⟫_ℝ = ⟪v, g x⟫_ℝ := real_inner_comm _ _
  have hid : 2 * ϕ x * (w (ε⁻¹ • x) * ⟪v, g x⟫_ℝ) - ϕ x * (w (ε⁻¹ • x) * ‖v‖ ^ 2) =
      ϕ x * (w (ε⁻¹ • x) * ‖g x‖ ^ 2) - ϕ x * w (ε⁻¹ • x) * ‖g x - v‖ ^ 2 := by
    rw [norm_sub_sq_real, hcomm]; ring
  linarith

private lemma pairwiseDisjoint_compact_open_cutoffs
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {m : ℕ} {K : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hKc : ∀ j, IsCompact (K j)) (hKΩ : ∀ j, K j ⊆ Ω)
    (hKdisj : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (B : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB_int : ∀ j, IntegrableOn (B j) Ω volume)
    (hB_nn : ∀ j x, 0 ≤ B j x) {η : ℝ} (hη : 0 < η) :
    ∃ (U : Fin m → Set (EuclideanSpace ℝ (Fin d)))
      (ϕ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, IsOpen (U j) ∧ Bornology.IsBounded (U j) ∧ K j ⊆ U j ∧ U j ⊆ Ω) ∧
      Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      (∀ j, ContDiff ℝ ∞ (ϕ j) ∧ HasCompactSupport (ϕ j) ∧ tsupport (ϕ j) ⊆ U j ∧
        (∀ x, ϕ j x ∈ Icc (0 : ℝ) 1) ∧ EqOn (ϕ j) 1 (K j)) ∧
      ∑ j : Fin m, ∫ x in U j \ K j, B j x < η := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i,
      fun j ↦ Fin.elim0 j, by simp [hη]⟩
  have hsep : ∀ j : Fin m, ∃ r > 0, Metric.cthickening r (K j) ⊆ Ω ∧
      ∀ i : Fin m, i ≠ j → Disjoint (Metric.thickening r (K j)) (Metric.thickening r (K i)) := by
    intro j
    obtain ⟨r₁, hr₁, hr₁Ω⟩ := (hKc j).exists_cthickening_subset_open hΩ (hKΩ j)
    let L : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i ∈ Finset.univ.erase j, K i
    have hLc : IsCompact L := (Finset.finite_toSet _).isCompact_biUnion fun i _ ↦ hKc i
    have hdisjL : Disjoint (K j) L := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi; exact hKdisj (Finset.ne_of_mem_erase hi).symm
    rcases (K j).eq_empty_or_nonempty with hKj_emp | hKj_ne
    · refine ⟨r₁, hr₁, hr₁Ω, fun i _ ↦ by simp [hKj_emp]⟩
    · rcases L.eq_empty_or_nonempty with hL_emp | hL_ne
      · refine ⟨r₁, hr₁, hr₁Ω, fun i hij ↦ ?_⟩
        have hKi_emp : K i = ∅ := eq_empty_of_subset
          (subset_biUnion_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)) hL_emp
        simp [hKi_emp]
      · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
          (hKc j).exists_isMinOn hKj_ne (Metric.continuous_infDist_pt L).continuousOn
        have hnot_cl : x₀ ∉ closure L := by
          rw [hLc.isClosed.closure_eq]
          exact fun hxL ↦ hdisjL.le_bot ⟨hx₀_mem, hxL⟩
        have hdist_pos : 0 < Metric.infDist x₀ L :=
          (Metric.infDist_pos_iff_notMem_closure hL_ne).mp hnot_cl
        let δ₀ : ℝ := Metric.infDist x₀ L
        let r : ℝ := min r₁ (δ₀ / 3)
        have hr_pos : 0 < r := lt_min hr₁ (div_pos hdist_pos (by norm_num))
        refine ⟨r, hr_pos, (Metric.cthickening_mono (min_le_left _ _) _).trans hr₁Ω,
          fun i hij ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
        rw [Metric.mem_thickening_iff] at hz1 hz2
        obtain ⟨x, hxK, hzx⟩ := hz1
        obtain ⟨y, hyK, hzy⟩ := hz2
        have hyL : y ∈ L := subset_biUnion_of_mem
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hyK
        have hsep_xy : δ₀ ≤ dist x y :=
          (hx₀_min hxK).trans (Metric.infDist_le_dist_of_mem hyL)
        have htri := dist_triangle_left x y z
        have hr3 : r ≤ δ₀ / 3 := min_le_right _ _
        linarith
  choose rSep hrSep_pos hrSep_Ω hrSep_disj using hsep
  have hsmall : ∀ j : Fin m, ∃ r ∈ Ioo 0 (rSep j),
      Bornology.IsBounded (Metric.thickening r (K j)) ∧
      ∫ x in Metric.thickening r (K j) \ K j, B j x < η / (m : ℝ) := by
    intro j
    let rₙ : ℕ → ℝ := fun n ↦ rSep j / ((n : ℝ) + 2)
    have hrₙ_pos : ∀ n, 0 < rₙ n := fun n ↦ div_pos (hrSep_pos j) (by positivity)
    have hrₙ_lt : ∀ n, rₙ n < rSep j := fun n ↦ div_lt_self (hrSep_pos j) (by linarith)
    have hlim0 : Tendsto (fun n ↦ ∫ x in Metric.thickening (rₙ n) (K j) \ K j, B j x)
        atTop (𝓝 0) := by
      let fₙ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦
        (Metric.thickening (rₙ n) (K j) \ K j).indicator (B j)
      have heq_n : ∀ n, ∫ x in Metric.thickening (rₙ n) (K j) \ K j, B j x =
          ∫ x in Ω, fₙ n x := fun n ↦ by
        rw [← integral_indicator (isOpen_thickening.measurableSet.diff (hKc j).measurableSet)]
        symm
        rw [← integral_indicator hΩ.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ Metric.thickening (rₙ n) (K j) \ K j
        · have hxΩ : x ∈ Ω := hrSep_Ω j ((Metric.thickening_subset_cthickening _ _).trans
            (Metric.cthickening_mono (hrₙ_lt n).le _) hx.1)
          simp [fₙ, hx, hxΩ]
        · simp [fₙ, hx]
      simp_rw [heq_n]
      have hdom : Integrable (B j) (volume.restrict Ω) := hB_int j
      have hpt0 : ∀ x, Tendsto (fun n ↦ fₙ n x) atTop (𝓝 0) := fun x ↦ by
        by_cases hxK : x ∈ K j
        · simp [fₙ, hxK]
        · obtain ⟨δx, hδx, hball_disj⟩ := Metric.mem_nhds_iff.mp
            ((hKc j).isClosed.isOpen_compl.mem_nhds hxK)
          have hev : ∀ᶠ n in atTop, x ∉ Metric.thickening (rₙ n) (K j) := by
            have hr_lim : Tendsto rₙ atTop (𝓝 0) := by
              have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)).const_mul (rSep j)
              rw [mul_zero] at h1
              exact h1.congr fun n ↦ by dsimp [rₙ]; push_cast; ring
            filter_upwards [hr_lim.eventually (Iio_mem_nhds hδx)] with n hn hmem
            rw [Metric.mem_thickening_iff] at hmem
            obtain ⟨y, hyK, hxy⟩ := hmem
            exact hball_disj (mem_ball'.mpr (hxy.trans hn)) hyK
          exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp [fₙ, hn])
      simpa using tendsto_integral_of_dominated_convergence (bound := B j)
        (fun n ↦ hdom.aestronglyMeasurable.indicator
          (isOpen_thickening.measurableSet.diff (hKc j).measurableSet))
        hdom
        (fun n ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Metric.thickening (rₙ n) (K j) \ K j <;>
            simp [hx, abs_of_nonneg (hB_nn j x), hB_nn j x])
        (ae_of_all _ hpt0)
    obtain ⟨n, hn⟩ := (hlim0.eventually
      (Iio_mem_nhds (div_pos hη (Nat.cast_pos.mpr hm_pos)))).exists
    exact ⟨rₙ n, ⟨hrₙ_pos n, hrₙ_lt n⟩, (hKc j).isBounded.thickening, hn⟩
  choose r hr_mem hr_bdd hr_int using hsmall
  let rMin : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ r
  have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ (hr_mem j).1
  let U : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ Metric.thickening rMin (K j)
  have hU_sub_r : ∀ j, U j ⊆ Metric.thickening (r j) (K j) := fun j ↦
    Metric.thickening_mono (Finset.inf'_le r (Finset.mem_univ j)) (K j)
  have hU_props : ∀ j, IsOpen (U j) ∧ Bornology.IsBounded (U j) ∧ K j ⊆ U j ∧ U j ⊆ Ω := fun j ↦
    ⟨isOpen_thickening, (hr_bdd j).subset (hU_sub_r j),
      Metric.self_subset_thickening hrMin_pos (K j),
      (hU_sub_r j).trans (((Metric.thickening_mono (hr_mem j).2.le (K j)).trans
        (Metric.thickening_subset_cthickening _ _)).trans (hrSep_Ω j))⟩
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := by
    intro i j hij
    have hle_i : rMin ≤ rSep i :=
      (Finset.inf'_le r (Finset.mem_univ i)).trans (hr_mem i).2.le
    have hle_j : rMin ≤ rSep j :=
      (Finset.inf'_le r (Finset.mem_univ j)).trans (hr_mem j).2.le
    rcases le_total (rSep i) (rSep j) with _ | _
    · exact (hrSep_disj i j hij.symm).mono
        (Metric.thickening_mono hle_i _) (Metric.thickening_mono hle_i _)
    · exact (hrSep_disj j i hij).symm.mono
        (Metric.thickening_mono hle_j _) (Metric.thickening_mono hle_j _)
  have hcutoff : ∀ j : Fin m, ∃ ϕ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ϕ ∧ HasCompactSupport ϕ ∧ tsupport ϕ ⊆ U j ∧
      (∀ x, ϕ x ∈ Icc (0 : ℝ) 1) ∧ EqOn ϕ 1 (K j) := fun j ↦ by
    obtain ⟨ϕ, hϕ, hrange, hone, hcpt, hts⟩ :=
      (hKc j).exists_contDiff_cutoff (hU_props j).1 (hU_props j).2.2.1
    exact ⟨ϕ, hϕ, hcpt, hts, fun x ↦ hrange (mem_range_self x),
      fun x hx ↦ interior_subset (hone hx)⟩
  choose ϕ hϕ using hcutoff
  refine ⟨U, ϕ, hU_props, hU_disj, hϕ, ?_⟩
  calc ∑ j : Fin m, ∫ x in U j \ K j, B j x
      ≤ ∑ j : Fin m, ∫ x in Metric.thickening (r j) (K j) \ K j, B j x := by
        refine Finset.sum_le_sum fun j _ ↦ setIntegral_mono_set
          ((hB_int j).mono_set (sdiff_subset.trans
            (((Metric.thickening_mono (hr_mem j).2.le _).trans
              (Metric.thickening_subset_cthickening _ _)).trans (hrSep_Ω j))))
          (ae_of_all _ (hB_nn j))
          (Eventually.of_forall (sdiff_subset_sdiff_left (hU_sub_r j)))
    _ < ∑ _j : Fin m, η / (m : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ hr_int j
    _ = η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]

/-- **Tartar's Div-Curl $\Gamma$-Liminf Inequality in `EReal`
(`\label{thm:perhom-tartar-gamma-liminf}`)**:
along any filter `l` with `Tendsto ε l (𝓝[>] 0)` and $u_i \to u$ strongly in $L^2(\Omega)$,
`homogenizedDirichletEnergy w Ω u` is bounded above by the `EReal` lower limit of
`heterogeneousDirichletEnergy w (ε i) Ω (us i)`. -/
theorem liminf_ereal_heterogeneousDirichletEnergy_ge
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsCoercivePeriodicWeight w)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0))
    {us : ι → W1p volume Ω 2} {u : W1p volume Ω 2}
    (hus : Tendsto (fun i ↦ W1p.value (us i)) l (𝓝 (W1p.value u))) :
    (homogenizedDirichletEnergy w Ω u : EReal) ≤
      liminf (fun i ↦ (heterogeneousDirichletEnergy w (ε i) Ω (us i) : EReal)) l := by
  by_cases hl : l = ⊥
  · simp [hl]
  have : NeBot l := ⟨hl⟩
  obtain ⟨hw_per, hw_meas, α, β, hα, hαβ, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  have hβ_pos : 0 < β := hα.trans_le hαβ
  have hA_voigt : ∀ ζ, ⟪homogenizedMatrix w ζ, ζ⟫_ℝ ≤ β * ‖ζ‖ ^ 2 := fun ζ ↦
    (inner_homogenizedMatrix_self_le_voigt hw ζ).trans (voigt_le_mul_norm_sq hw hbd ζ)
  have hA_nn : ∀ ζ, 0 ≤ ⟪homogenizedMatrix w ζ, ζ⟫_ℝ := fun ζ ↦
    (mul_nonneg hα.le (sq_nonneg _)).trans
      ((mul_norm_sq_le_inv_integral_inv hw hα hbd ζ).trans
        (reuss_le_inner_homogenizedMatrix_self hw ζ))
  suffices hmain : ∀ η : ℝ, 0 < η →
      ((homogenizedDirichletEnergy w Ω u - (2 * β + 1) * η : ℝ) : EReal) ≤
        liminf (fun i ↦ (heterogeneousDirichletEnergy w (ε i) Ω (us i) : EReal)) l by
    refine le_of_forall_lt fun r hr ↦ ?_
    induction r using EReal.rec with
    | bot => exact (EReal.bot_lt_coe _).trans_le (hmain 1 zero_lt_one)
    | top => exact (not_top_lt hr).elim
    | coe r =>
      have hr' : r < homogenizedDirichletEnergy w Ω u := EReal.coe_lt_coe_iff.mp hr
      let η : ℝ := (homogenizedDirichletEnergy w Ω u - r) / (2 * (2 * β + 1))
      have hη_pos : 0 < η := div_pos (sub_pos.mpr hr') (by positivity)
      have hη_mul : (2 * β + 1) * η = (homogenizedDirichletEnergy w Ω u - r) / 2 := by
        dsimp [η]; field_simp
      have hr_lt : (r : EReal) <
          ((homogenizedDirichletEnergy w Ω u - (2 * β + 1) * η : ℝ) : EReal) := by
        rw [EReal.coe_lt_coe_iff, hη_mul]; linarith
      exact hr_lt.trans_le (hmain η hη_pos)
  intro η hη
  let Gu := W1p.gradient u
  obtain ⟨sf, hsf_lt, hsf_Lp⟩ := (Lp.memLp Gu).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (half_pos hη))).ne'
  have hsm_Ω : MemLp (fun x ↦ Gu x - sf x) 2 (volume.restrict (Ω : Set _)) :=
    (Lp.memLp Gu).sub hsf_Lp
  have hsf_sq : ∫ x in (Ω : Set _), ‖Gu x - sf x‖ ^ 2 < η / 2 := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hsm_Ω.aestronglyMeasurable
    have h1 : eLpNorm (fun x ↦ Gu x - sf x) 2 (volume.restrict (Ω : Set _)) <
        ENNReal.ofReal (Real.sqrt (η / 2)) := hsf_lt
    rw [he, ENNReal.toReal_ofNat] at h1
    have hpow := ENNReal.rpow_lt_rpow h1 (by norm_num : (0 : ℝ) < 2)
    have hr : ENNReal.ofReal (Real.sqrt (η / 2)) ^ (2 : ℝ) = ENNReal.ofReal (η / 2) := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (half_pos hη).le]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      hr] at hpow
    have hint_eq := ofReal_integral_eq_lintegral_ofReal hsm_Ω.norm.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hlint_eq : ∫⁻ x in (Ω : Set _), ENNReal.ofReal (‖Gu x - sf x‖ ^ 2) =
        ∫⁻ x in (Ω : Set _), ‖Gu x - sf x‖ₑ ^ (2 : ℝ) :=
      lintegral_congr fun x ↦ by
        rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← hlint_eq, ← hint_eq] at hpow
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hη)).mp hpow
  classical
  let vals : Finset (EuclideanSpace ℝ (Fin d)) := sf.range.erase 0
  let m : ℕ := vals.card
  let eFin : Fin m ≃ {v // v ∈ vals} := vals.equivFin.symm
  let ξs : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ (eFin j).1
  let E_set : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ (Ω : Set _) ∩ sf ⁻¹' {ξs j}
  have hEm : ∀ j, MeasurableSet (E_set j) := fun j ↦
    Ω.isOpen.measurableSet.inter (sf.measurableSet_fiber (ξs j))
  have hE_fin : ∀ j, volume (E_set j) ≠ ⊤ := fun j ↦ by
    have hne0 : ξs j ≠ 0 := Finset.ne_of_mem_erase (eFin j).2
    have hpos : 0 < ‖ξs j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne0)
    have hint_sq := hsf_Lp.norm.integrable_sq
    have hle : ENNReal.ofReal (‖ξs j‖ ^ 2) * volume (E_set j) ≤
        ∫⁻ x in (Ω : Set _), ENNReal.ofReal (‖sf x‖ ^ 2) := by
      have h1 : ENNReal.ofReal (‖ξs j‖ ^ 2) * volume (E_set j) =
          ∫⁻ _ in E_set j, ENNReal.ofReal (‖ξs j‖ ^ 2) := by
        rw [setLIntegral_const]
      have h2 : ∫⁻ x in E_set j, ENNReal.ofReal (‖ξs j‖ ^ 2) =
          ∫⁻ x in E_set j, ENNReal.ofReal (‖sf x‖ ^ 2) :=
        setLIntegral_congr_fun (hEm j) fun x hx ↦ by rw [hx.2]
      rw [h1, h2]
      exact lintegral_mono_set inter_subset_left
    have hlt_top : ∫⁻ x in (Ω : Set _), ENNReal.ofReal (‖sf x‖ ^ 2) < ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable hint_sq.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hint_sq |>.lt_top
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hle
    exact lt_irrefl ⊤ (hle.trans_lt hlt_top)
  have hK_exists : ∀ j : Fin m, ∃ K ⊆ E_set j, IsCompact K ∧
      ∫ x in E_set j \ K, ‖Gu x‖ ^ 2 < η / (2 * ((m : ℝ) + 1)) := by
    intro j
    have hseq : ∀ n : ℕ, ∃ K ⊆ E_set j, IsCompact K ∧
        volume (E_set j \ K) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
      (hEm j).exists_isCompact_sdiff_lt (hE_fin j)
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    choose Kₙ hKₙ_sub hKₙ_cpt hKₙ_meas using hseq
    let Lₙ : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ ⋃ k ∈ Finset.range (n + 1), Kₙ k
    have hLₙ_cpt : ∀ n, IsCompact (Lₙ n) := fun n ↦
      (Finset.finite_toSet _).isCompact_biUnion fun k _ ↦ hKₙ_cpt k
    have hLₙ_sub : ∀ n, Lₙ n ⊆ E_set j := fun n ↦ iUnion₂_subset fun k _ ↦ hKₙ_sub k
    have hLₙ_meas_lt : ∀ n, volume (E_set j \ Lₙ n) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      fun n ↦ (measure_mono (sdiff_subset_sdiff_right
        (subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))))).trans_lt (hKₙ_meas n)
    let N_null : Set (EuclideanSpace ℝ (Fin d)) := ⋂ n : ℕ, (E_set j \ Lₙ n)
    have hN_zero : volume N_null = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_) bot_le
      rw [zero_add]
      rcases eq_or_ne δ₀ ⊤ with rfl | hδ_ne_top
      · exact le_top
      · have hδ_real : 0 < δ₀.toReal := ENNReal.toReal_pos hδ₀.ne' hδ_ne_top
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_real
        calc volume N_null ≤ volume (E_set j \ Lₙ n) := measure_mono (iInter_subset _ n)
          _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := (hLₙ_meas_lt n).le
          _ ≤ ENNReal.ofReal δ₀.toReal := ENNReal.ofReal_le_ofReal hn.le
          _ = δ₀ := ENNReal.ofReal_toReal hδ_ne_top
    have hlim_int : Tendsto (fun n ↦ ∫ x in E_set j \ Lₙ n, ‖Gu x‖ ^ 2) atTop (𝓝 0) := by
      let fₙ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦
        (E_set j \ Lₙ n).indicator (fun x ↦ ‖Gu x‖ ^ 2)
      have heq_n : ∀ n, ∫ x in E_set j \ Lₙ n, ‖Gu x‖ ^ 2 = ∫ x in (Ω : Set _), fₙ n x :=
        fun n ↦ by
          rw [← integral_indicator ((hEm j).diff (hLₙ_cpt n).measurableSet)]
          symm; rw [← integral_indicator Ω.isOpen.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ E_set j \ Lₙ n
          · simp [fₙ, hx, hx.1.1]
          · simp [fₙ, hx]
      simp_rw [heq_n]
      have hae_pt : ∀ᵐ x ∂volume.restrict (Ω : Set _), Tendsto (fun n ↦ fₙ n x) atTop (𝓝 0) := by
        have haeN : ∀ᵐ x ∂volume, x ∉ N_null := compl_mem_ae_iff.mpr hN_zero
        filter_upwards [ae_restrict_of_ae haeN] with x hxN
        rw [Set.mem_iInter, not_forall] at hxN
        obtain ⟨n₀, hn₀⟩ := hxN
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.Ici_mem_atTop n₀] with n hn
        have hx_not : x ∉ E_set j \ Lₙ n := fun hmem ↦ hn₀ ⟨hmem.1, fun hxL₀ ↦ hmem.2 (by
          obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxL₀
          exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hn)), hxk⟩)⟩
        simp [fₙ, hx_not]
      simpa using tendsto_integral_of_dominated_convergence (bound := fun x ↦ ‖Gu x‖ ^ 2)
        (fun n ↦ (Lp.memLp Gu).norm.integrable_sq.aestronglyMeasurable.indicator
          ((hEm j).diff (hLₙ_cpt n).measurableSet))
        (Lp.memLp Gu).norm.integrable_sq
        (fun n ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ E_set j \ Lₙ n <;> simp [Gu, hx])
        hae_pt
    obtain ⟨n, hn⟩ := (hlim_int.eventually
      (Iio_mem_nhds (div_pos hη (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))))).exists
    exact ⟨Lₙ n, hLₙ_sub n, hLₙ_cpt n, hn⟩
  choose K hK_sub hKc hK_rem using hK_exists
  have hKΩ : ∀ j, K j ⊆ (Ω : Set _) := fun j ↦ (hK_sub j).trans inter_subset_left
  have hKdisj : Pairwise fun i j ↦ Disjoint (K i) (K j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ hij (eFin.injective (Subtype.ext (by
      exact ((hK_sub i) hxi).2.symm.trans ((hK_sub j) hxj).2)))
  have hV₀_exists : ∃ V₀ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen V₀ ∧ Bornology.IsBounded V₀ ∧ V₀ ⊆ (Ω : Set _) ∧ ∀ j, K j ⊆ V₀ := by
    choose r₀ hr₀_pos hr₀_Ω using fun j : Fin m ↦
      (hKc j).exists_cthickening_subset_open Ω.isOpen (hKΩ j)
    refine ⟨⋃ j : Fin m, Metric.thickening (r₀ j) (K j),
      isOpen_iUnion fun _ ↦ isOpen_thickening,
      Bornology.isBounded_iUnion.mpr fun j ↦ (hKc j).isBounded.thickening,
      iUnion_subset fun j ↦ (Metric.thickening_subset_cthickening _ _).trans (hr₀_Ω j),
      fun j ↦ subset_iUnion_of_subset j (Metric.self_subset_thickening (hr₀_pos j) _)⟩
  obtain ⟨V₀, hV₀_open, hV₀_bdd, hV₀_sub, hKV₀⟩ := hV₀_exists
  have hV₀_fin : volume V₀ < ⊤ := by
    obtain ⟨R, hR⟩ := hV₀_bdd.subset_closedBall 0
    exact (measure_mono hR).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict V₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hV₀_fin⟩
  let B : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    2 * ‖homogenizedMatrix w (ξs j)‖ * ‖Gu x‖ + ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ
  have hB_int : ∀ j, IntegrableOn (B j) V₀ volume := fun j ↦ by
    have hGu_V₀ : MemLp Gu 2 (volume.restrict V₀) :=
      (Lp.memLp Gu).mono_measure (Measure.restrict_mono hV₀_sub le_rfl)
    exact (((hGu_V₀.integrable one_le_two).norm).const_mul _).add (integrableOn_const hV₀_fin.ne)
  have hB_nn : ∀ j x, 0 ≤ B j x := fun j _ ↦
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _))
      (hA_nn (ξs j))
  obtain ⟨U, ϕ, hU_props, hU_disj, hϕ_props, hU_err⟩ :=
    pairwiseDisjoint_compact_open_cutoffs hV₀_open hKc hKV₀ hKdisj B hB_int hB_nn hη
  have hUΩ : ∀ j, U j ⊆ (Ω : Set _) := fun j ↦ (hU_props j).2.2.2.trans hV₀_sub
  let T : Fin m → ι → ℝ := fun j i ↦
    ∫ x in U j, (2 * ϕ j x * ⟪cellFlux w (ξs j) ((ε i)⁻¹ • x), W1p.gradient (us i) x⟫_ℝ -
      ϕ j x * (w ((ε i)⁻¹ • x) *
        ‖ξs j + unitPeriodicExtend (cellCorrectorGrad w (ξs j)) ((ε i)⁻¹ • x)‖ ^ 2))
  let I_lim : Fin m → ℝ := fun j ↦
    ∫ x in U j, ϕ j x * (2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
      ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ)
  have hT_lim : Tendsto (fun i ↦ ∑ j : Fin m, T j i) l (𝓝 (∑ j : Fin m, I_lim j)) := by
    have hsum : ∀ s : Finset (Fin m),
        Tendsto (fun i ↦ ∑ j ∈ s, T j i) l (𝓝 (∑ j ∈ s, I_lim j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (localized_tartar_tendsto hw (ξs a) (hU_props a).1 (hU_props a).2.1 (hUΩ a)
          (hϕ_props a).1 (hϕ_props a).2.1 (hϕ_props a).2.2.1 hε hus).add ih
    exact hsum Finset.univ
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have hT_le_energy : ∀ᶠ i in l,
      ((∑ j : Fin m, T j i : ℝ) : EReal) ≤
        (heterogeneousDirichletEnergy w (ε i) Ω (us i) : EReal) := by
    filter_upwards [hε_pos] with i hεi
    refine EReal.coe_le_coe_iff.mpr ?_
    have hcell_le : ∀ j : Fin m, T j i ≤
        ∫ x in U j, w ((ε i)⁻¹ • x) * ‖W1p.gradient (us i) x‖ ^ 2 := fun j ↦ by
      have hpt := pointwise_flux_bound hw (ξs j) hεi (fun x ↦ ((hϕ_props j).2.2.2.1 x).1)
        (W1p.gradient (us i))
      obtain ⟨Mϕ, _, hvϕ, _⟩ :=
        ((hϕ_props j).1.of_le (by simp)).exists_abs_le_and_norm_gradient_le (hϕ_props j).2.1
      let hpU := memLp_comp_inv_smul_of_isBounded (isZPeriodic_cellFlux w (ξs j))
        (memLp_cellFlux_unitCube hw (ξs j)) (hU_props j).2.1 hεi
      let hgu_i : MemLp (fun x ↦ ϕ j x • W1p.gradient (us i) x) 2 (volume.restrict (U j)) :=
        memLp_smul_restrict_open (hUΩ j) (Lp.memLp (W1p.gradient (us i)))
          (hϕ_props j).1.continuous.aestronglyMeasurable.restrict hvϕ
      have hi_flux : Integrable (fun x ↦ ϕ j x *
          ⟪cellFlux w (ξs j) ((ε i)⁻¹ • x), W1p.gradient (us i) x⟫_ℝ) (volume.restrict (U j)) := by
        refine (L2.integrable_inner (hpU.toLp _) (hgu_i.toLp _)).congr ?_
        filter_upwards [hpU.coeFn_toLp, hgu_i.coeFn_toLp] with x hx1 hx2
        have h1 : (hpU.toLp _) x = cellFlux w (ξs j) ((ε i)⁻¹ • x) := hx1
        have h2 : (hgu_i.toLp _) x = ϕ j x • W1p.gradient (us i) x := hx2
        change ⟪(hpU.toLp _) x, (hgu_i.toLp _) x⟫_ℝ = _; rw [h1, h2, inner_smul_right]
      let qξ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
        w y * ‖ξs j + unitPeriodicExtend (cellCorrectorGrad w (ξs j)) y‖ ^ 2
      have hqξ_per : IsZPeriodic qξ := fun y k ↦ by
        dsimp [qξ]
        have hg_per : unitPeriodicExtend (cellCorrectorGrad w (ξs j)) (y + zLatticeVec k) =
            unitPeriodicExtend (cellCorrectorGrad w (ξs j)) y :=
          isZPeriodic_unitPeriodicExtend _ y k
        have hw_y : w (y + zLatticeVec k) = w y := hw_per y k
        rw [← zLatticeVec_def, hw_y, hg_per]
      have hqξ_int : IntegrableOn qξ (unitCubeIcc d) volume := by
        have hg_Lp : MemLp (fun y ↦ ξs j + unitPeriodicExtend (cellCorrectorGrad w (ξs j)) y) 2
            (volume.restrict (unitCubeIcc d)) :=
          (memLp_const (ξs j)).add ((Lp.memLp (cellCorrectorGrad w (ξs j))).ae_eq
            (unitPeriodicExtend_ae_eq_restrict_unitCubeIcc _).symm)
        refine (hg_Lp.norm.integrable_sq.bdd_mul hw_meas (c := β)
          (ae_of_all _ fun y ↦ ?_)).congr (ae_of_all _ fun _ ↦ rfl)
        rw [Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd y).1)]; exact (hbd y).2
      have hi_q : Integrable (fun x ↦ ϕ j x * qξ ((ε i)⁻¹ • x)) (volume.restrict (U j)) := by
        have hq_U := memLp_comp_inv_smul_of_isBounded hqξ_per
          (memLp_one_iff_integrable.mpr hqξ_int) (hU_props j).2.1 hεi
        exact ((memLp_one_iff_integrable.mp hq_U).bdd_mul
          (hϕ_props j).1.continuous.aestronglyMeasurable.restrict (c := Mϕ)
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hvϕ x)).congr
          (ae_of_all _ fun _ ↦ rfl)
      have hi_lhs : Integrable (fun x ↦
          2 * ϕ j x * ⟪cellFlux w (ξs j) ((ε i)⁻¹ • x), W1p.gradient (us i) x⟫_ℝ -
            ϕ j x * qξ ((ε i)⁻¹ • x)) (volume.restrict (U j)) :=
        ((hi_flux.const_mul 2).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)).sub hi_q
      have hi_rhs : Integrable (fun x ↦ w ((ε i)⁻¹ • x) * ‖W1p.gradient (us i) x‖ ^ 2)
          (volume.restrict (U j)) :=
        (integrable_heterogeneousDirichletEnergy hw hεi Ω (us i)).mono_measure
          (Measure.restrict_mono (hUΩ j) le_rfl)
      refine integral_mono_ae hi_lhs hi_rhs ?_
      filter_upwards [ae_restrict_of_ae hpt] with x hx
      have hϕ1 : ϕ j x ≤ 1 := ((hϕ_props j).2.2.2.1 x).2
      have hw_nn : 0 ≤ w ((ε i)⁻¹ • x) * ‖W1p.gradient (us i) x‖ ^ 2 :=
        mul_nonneg (hα.le.trans (hbd _).1) (sq_nonneg _)
      exact hx.trans (mul_le_of_le_one_left hw_nn hϕ1)
    calc ∑ j : Fin m, T j i
        ≤ ∑ j : Fin m, ∫ x in U j, w ((ε i)⁻¹ • x) * ‖W1p.gradient (us i) x‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcell_le j
      _ = ∫ x in ⋃ j ∈ (Finset.univ : Finset (Fin m)), U j,
            w ((ε i)⁻¹ • x) * ‖W1p.gradient (us i) x‖ ^ 2 := by
          rw [integral_biUnion_finset Finset.univ (fun j _ ↦ (hU_props j).1.measurableSet)
            (fun i _ j _ hij ↦ hU_disj hij) fun j _ ↦
              (integrable_heterogeneousDirichletEnergy hw hεi Ω (us i)).mono_measure
                (Measure.restrict_mono (hUΩ j) le_rfl)]
      _ ≤ heterogeneousDirichletEnergy w (ε i) Ω (us i) :=
          setIntegral_mono_set (integrable_heterogeneousDirichletEnergy hw hεi Ω (us i))
            (ae_of_all _ fun _ ↦ mul_nonneg (hα.le.trans (hbd _).1) (sq_nonneg _))
            (Eventually.of_forall (iUnion₂_subset fun j _ ↦ hUΩ j))
  have hI_lim_ge : homogenizedDirichletEnergy w Ω u - (2 * β + 1) * η ≤ ∑ j : Fin m, I_lim j := by
    have hsplit_I : ∀ j : Fin m,
        (∫ x in K j, (2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
          ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ)) -
        (∫ x in U j \ K j, B j x) ≤ I_lim j := fun j ↦ by
      have hKj_sub : K j ⊆ U j := (hU_props j).2.2.1
      have hGu_Uj : MemLp Gu 2 (volume.restrict (U j)) :=
        (Lp.memLp Gu).mono_measure (Measure.restrict_mono (hUΩ j) le_rfl)
      have hUj_fin : volume (U j) < ⊤ :=
        (measure_mono (hU_props j).2.2.2).trans_lt hV₀_fin
      have : IsFiniteMeasure (volume.restrict (U j)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hUj_fin⟩
      let f_j : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        ϕ j x * (2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ - ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ)
      have hf_int : IntegrableOn f_j (U j) volume := by
        have h1 : IntegrableOn (fun x ↦ 2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
            ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ) (U j) volume :=
          ((((innerSL ℝ (homogenizedMatrix w (ξs j))).integrable_comp
            (hGu_Uj.integrable one_le_two)).congr
            (ae_of_all _ fun _ ↦ by simp [innerSL_apply_apply])).const_mul 2).sub
            (integrableOn_const hUj_fin.ne)
        exact h1.bdd_mul (hϕ_props j).1.continuous.aestronglyMeasurable.restrict (c := 1)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ((hϕ_props j).2.2.2.1 x).1]
            exact ((hϕ_props j).2.2.2.1 x).2)
      have hdecomp : I_lim j = (∫ x in K j, f_j x) + ∫ x in U j \ K j, f_j x := by
        dsimp [I_lim]
        rw [← setIntegral_union disjoint_sdiff_self_right
          ((hU_props j).1.measurableSet.diff (hKc j).measurableSet)
          (hf_int.mono_set hKj_sub) (hf_int.mono_set sdiff_subset),
          Set.union_sdiff_cancel hKj_sub]
      have hK_eq : ∫ x in K j, f_j x =
          ∫ x in K j, (2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
            ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ) :=
        setIntegral_congr_fun (hKc j).measurableSet fun x hx ↦ by
          dsimp [f_j]; rw [(hϕ_props j).2.2.2.2 hx, Pi.one_apply, one_mul]
      have hdiff_ge : -(∫ x in U j \ K j, B j x) ≤ ∫ x in U j \ K j, f_j x := by
        rw [← integral_neg]
        refine setIntegral_mono_on
          (((hB_int j).mono_set (sdiff_subset.trans (hU_props j).2.2.2)).neg)
          (hf_int.mono_set sdiff_subset)
          ((hU_props j).1.measurableSet.diff (hKc j).measurableSet) fun x _ ↦ ?_
        dsimp [f_j, B]
        have hϕ0 : 0 ≤ ϕ j x := ((hϕ_props j).2.2.2.1 x).1
        have hϕ1 : ϕ j x ≤ 1 := ((hϕ_props j).2.2.2.1 x).2
        have hcs : -⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ ≤
            ‖homogenizedMatrix w (ξs j)‖ * ‖Gu x‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hnn_ξ : 0 ≤ ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ := hA_nn (ξs j)
        have hlow : 2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
            ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ ≥
            -(2 * ‖homogenizedMatrix w (ξs j)‖ * ‖Gu x‖ +
              ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ) := by linarith
        have hB_nonneg : 0 ≤ 2 * ‖homogenizedMatrix w (ξs j)‖ * ‖Gu x‖ +
            ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ := by positivity
        nlinarith [hlow, hϕ0, hϕ1, hB_nonneg]
      linarith
    have hK_quad : ∀ j : Fin m,
        (∫ x in K j, ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ) -
          β * (∫ x in K j, ‖Gu x - sf x‖ ^ 2) ≤
        ∫ x in K j, (2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
          ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ) := fun j ↦ by
      have hKj_Ω : K j ⊆ (Ω : Set _) := hKΩ j
      have hi_A : IntegrableOn (fun x ↦ ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ) (K j) volume :=
        (integrable_homogenizedDirichletEnergy w Ω u).mono_measure
          (Measure.restrict_mono hKj_Ω le_rfl)
      have hi_err : IntegrableOn (fun x ↦ ‖Gu x - sf x‖ ^ 2) (K j) volume :=
        hsm_Ω.norm.integrable_sq.mono_measure (Measure.restrict_mono hKj_Ω le_rfl)
      have hKj_fin : volume (K j) < ⊤ := (hKc j).measure_lt_top
      have : IsFiniteMeasure (volume.restrict (K j)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hKj_fin⟩
      have hGu_Kj : MemLp Gu 2 (volume.restrict (K j)) :=
        (Lp.memLp Gu).mono_measure (Measure.restrict_mono hKj_Ω le_rfl)
      have hi_rhs : IntegrableOn (fun x ↦ 2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
          ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ) (K j) volume :=
        ((((innerSL ℝ (homogenizedMatrix w (ξs j))).integrable_comp
          (hGu_Kj.integrable one_le_two)).congr
          (ae_of_all _ fun _ ↦ by simp [innerSL_apply_apply])).const_mul 2).sub
          (integrableOn_const hKj_fin.ne)
      rw [← integral_const_mul, ← integral_sub hi_A (hi_err.const_mul β)]
      refine setIntegral_mono_on (hi_A.sub (hi_err.const_mul β)) hi_rhs (hKc j).measurableSet
        fun x hx ↦ ?_
      have hsf_x : sf x = ξs j := ((hK_sub j) hx).2
      rw [hsf_x]
      have hid : 2 * ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ -
          ⟪homogenizedMatrix w (ξs j), ξs j⟫_ℝ =
          ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ -
            ⟪homogenizedMatrix w (Gu x - ξs j), Gu x - ξs j⟫_ℝ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
        have hc : ⟪homogenizedMatrix w (Gu x), ξs j⟫_ℝ =
            ⟪homogenizedMatrix w (ξs j), Gu x⟫_ℝ :=
          (real_inner_comm _ _).trans (inner_homogenizedMatrix_symm w (ξs j) (Gu x)).symm
        linarith
      rw [hid]
      linarith [hA_voigt (Gu x - ξs j)]
    let K_all : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j ∈ (Finset.univ : Finset (Fin m)), K j
    have hK_all_meas : MeasurableSet K_all :=
      Finset.measurableSet_biUnion _ fun j _ ↦ (hKc j).measurableSet
    have hK_all_sub : K_all ⊆ (Ω : Set _) := iUnion₂_subset fun j _ ↦ hKΩ j
    have hi_hom : IntegrableOn (fun x ↦ ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ) (Ω : Set _) volume :=
      integrable_homogenizedDirichletEnergy w Ω u
    have hFhom_split : homogenizedDirichletEnergy w Ω u =
        (∑ j : Fin m, ∫ x in K j, ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ) +
          ∫ x in (Ω : Set _) \ K_all, ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ := by
      rw [homogenizedDirichletEnergy_def,
        ← integral_biUnion_finset Finset.univ (fun j _ ↦ (hKc j).measurableSet)
          (fun i _ j _ hij ↦ hKdisj hij) fun j _ ↦ hi_hom.mono_set (hKΩ j),
        ← setIntegral_union disjoint_sdiff_self_right
          (Ω.isOpen.measurableSet.diff hK_all_meas)
          (hi_hom.mono_set hK_all_sub) (hi_hom.mono_set sdiff_subset),
        Set.union_sdiff_cancel hK_all_sub]
    have hcompl_le : ∫ x in (Ω : Set _) \ K_all, ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ ≤
        β * η := by
      let E_all : Set (EuclideanSpace ℝ (Fin d)) :=
        ⋃ j ∈ (Finset.univ : Finset (Fin m)), E_set j
      have hE_all_meas : MeasurableSet E_all :=
        Finset.measurableSet_biUnion _ fun j _ ↦ hEm j
      have hsub_compl : (Ω : Set _) \ K_all ⊆
          ((Ω : Set _) \ E_all) ∪ ⋃ j ∈ (Finset.univ : Finset (Fin m)), (E_set j \ K j) := by
        intro x ⟨hxΩ, hxK⟩
        by_cases hxE : x ∈ E_all
        · obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hxE
          exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hxj,
            fun hxk ↦ hxK (mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hxk⟩)⟩)
        · exact Or.inl ⟨hxΩ, hxE⟩
      have hzero_on_compl : ∀ x ∈ (Ω : Set _) \ E_all, sf x = 0 := by
        intro x ⟨hxΩ, hxE⟩
        by_contra hne
        have hmem_vals : sf x ∈ vals :=
          Finset.mem_erase.mpr ⟨hne, sf.mem_range_self x⟩
        let j : Fin m := eFin.symm ⟨sf x, hmem_vals⟩
        have hξj : ξs j = sf x := by simp [ξs, j]
        exact hxE (mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hxΩ, hξj.symm⟩)
      have hi_sm_sq : IntegrableOn (fun x ↦ ‖Gu x - sf x‖ ^ 2) (Ω : Set _) volume :=
        hsm_Ω.norm.integrable_sq
      have hi_Gu_sq : IntegrableOn (fun x ↦ ‖Gu x‖ ^ 2) (Ω : Set _) volume :=
        (Lp.memLp Gu).norm.integrable_sq
      have hpart1 : ∫ x in (Ω : Set _) \ E_all, ‖Gu x‖ ^ 2 ≤ η / 2 := by
        have heq_zero : ∫ x in (Ω : Set _) \ E_all, ‖Gu x‖ ^ 2 =
            ∫ x in (Ω : Set _) \ E_all, ‖Gu x - sf x‖ ^ 2 :=
          setIntegral_congr_fun (Ω.isOpen.measurableSet.diff hE_all_meas) fun x hx ↦ by
            rw [hzero_on_compl x hx, sub_zero]
        rw [heq_zero]
        exact (setIntegral_mono_set hi_sm_sq
          (ae_of_all _ fun x ↦ sq_nonneg ‖Gu x - sf x‖)
          (Eventually.of_forall sdiff_subset)).trans hsf_sq.le
      have hpart2 : ∑ j : Fin m, ∫ x in E_set j \ K j, ‖Gu x‖ ^ 2 ≤ η / 2 := by
        calc ∑ j : Fin m, ∫ x in E_set j \ K j, ‖Gu x‖ ^ 2
            ≤ ∑ _j : Fin m, η / (2 * ((m : ℝ) + 1)) :=
              Finset.sum_le_sum fun j _ ↦ (hK_rem j).le
          _ = (m : ℝ) * (η / (2 * ((m : ℝ) + 1))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ η / 2 := by
              have hm1 : 0 < (m : ℝ) + 1 := by positivity
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
              nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hnorm_compl : ∫ x in (Ω : Set _) \ K_all, ‖Gu x‖ ^ 2 ≤ η := by
        have hE_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
            (fun j ↦ E_set j \ K j) := fun i _ j _ hij ↦
          Set.disjoint_left.mpr fun x hxi hxj ↦ hij (eFin.injective (Subtype.ext (by
            exact hxi.1.2.symm.trans hxj.1.2)))
        have hunion_le : ∫ x in ((Ω : Set _) \ E_all) ∪
              ⋃ j ∈ (Finset.univ : Finset (Fin m)), (E_set j \ K j), ‖Gu x‖ ^ 2 ≤
            (∫ x in (Ω : Set _) \ E_all, ‖Gu x‖ ^ 2) +
              ∑ j : Fin m, ∫ x in E_set j \ K j, ‖Gu x‖ ^ 2 := by
          have hdisj_outer : Disjoint ((Ω : Set _) \ E_all)
              (⋃ j ∈ (Finset.univ : Finset (Fin m)), (E_set j \ K j)) :=
            Set.disjoint_left.mpr fun x hx1 hx2 ↦ hx1.2 (by
              obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hx2
              exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hxj.1⟩)
          rw [setIntegral_union hdisj_outer
            (Finset.measurableSet_biUnion _ fun j _ ↦ (hEm j).diff (hKc j).measurableSet)
            (hi_Gu_sq.mono_set sdiff_subset)
            (hi_Gu_sq.mono_set (iUnion₂_subset fun j _ ↦ sdiff_subset.trans inter_subset_left)),
            integral_biUnion_finset Finset.univ
              (fun j _ ↦ (hEm j).diff (hKc j).measurableSet) hE_disj
              fun j _ ↦ hi_Gu_sq.mono_set (sdiff_subset.trans inter_subset_left)]
        have hmono := setIntegral_mono_set
          (hi_Gu_sq.mono_set (union_subset sdiff_subset
            (iUnion₂_subset fun j _ ↦ sdiff_subset.trans inter_subset_left)))
          (ae_of_all _ fun x ↦ sq_nonneg ‖Gu x‖) (Eventually.of_forall hsub_compl)
        linarith
      calc ∫ x in (Ω : Set _) \ K_all, ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ
          ≤ ∫ x in (Ω : Set _) \ K_all, β * ‖Gu x‖ ^ 2 :=
            setIntegral_mono_on
              (hi_hom.mono_set sdiff_subset)
              ((hi_Gu_sq.mono_set sdiff_subset).const_mul β)
              (Ω.isOpen.measurableSet.diff hK_all_meas) fun x _ ↦ hA_voigt (Gu x)
        _ = β * ∫ x in (Ω : Set _) \ K_all, ‖Gu x‖ ^ 2 := integral_const_mul _ _
        _ ≤ β * η := mul_le_mul_of_nonneg_left hnorm_compl hβ_pos.le
    have hK_err_sum : ∑ j : Fin m, ∫ x in K j, ‖Gu x - sf x‖ ^ 2 ≤ η := by
      have hi_sm_sq : IntegrableOn (fun x ↦ ‖Gu x - sf x‖ ^ 2) (Ω : Set _) volume :=
        hsm_Ω.norm.integrable_sq
      calc ∑ j : Fin m, ∫ x in K j, ‖Gu x - sf x‖ ^ 2
          = ∫ x in K_all, ‖Gu x - sf x‖ ^ 2 :=
            (integral_biUnion_finset Finset.univ (fun j _ ↦ (hKc j).measurableSet)
              (fun i _ j _ hij ↦ hKdisj hij) fun j _ ↦ hi_sm_sq.mono_set (hKΩ j)).symm
        _ ≤ ∫ x in (Ω : Set _), ‖Gu x - sf x‖ ^ 2 :=
            setIntegral_mono_set hi_sm_sq (ae_of_all _ fun x ↦ sq_nonneg ‖Gu x - sf x‖)
              (Eventually.of_forall hK_all_sub)
        _ ≤ η := hsf_sq.le.trans (by linarith)
    have hsum_I : (∑ j : Fin m, ∫ x in K j, ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ) -
        β * (∑ j : Fin m, ∫ x in K j, ‖Gu x - sf x‖ ^ 2) -
        (∑ j : Fin m, ∫ x in U j \ K j, B j x) ≤ ∑ j : Fin m, I_lim j := by
      have h1 : ∑ j : Fin m, ((∫ x in K j, ⟪homogenizedMatrix w (Gu x), Gu x⟫_ℝ) -
          β * (∫ x in K j, ‖Gu x - sf x‖ ^ 2) - ∫ x in U j \ K j, B j x) ≤
          ∑ j : Fin m, I_lim j :=
        Finset.sum_le_sum fun j _ ↦ (sub_le_sub_right (hK_quad j) _).trans (hsplit_I j)
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using h1
    nlinarith [hFhom_split, hcompl_le, hK_err_sum, hU_err.le, hβ_pos]
  have hT_ereal_lim : Tendsto (fun i ↦ ((∑ j : Fin m, T j i : ℝ) : EReal)) l
      (𝓝 ((∑ j : Fin m, I_lim j : ℝ) : EReal)) :=
    EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp hT_lim
  calc ((homogenizedDirichletEnergy w Ω u - (2 * β + 1) * η : ℝ) : EReal)
      ≤ ((∑ j : Fin m, I_lim j : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hI_lim_ge
    _ = liminf (fun i ↦ ((∑ j : Fin m, T j i : ℝ) : EReal)) l := hT_ereal_lim.liminf_eq.symm
    _ ≤ liminf (fun i ↦ (heterogeneousDirichletEnergy w (ε i) Ω (us i) : EReal)) l :=
        liminf_le_liminf hT_le_energy

/-- **Tartar's Div-Curl $\Gamma$-Liminf Inequality in `ℝ` under a boundedness assumption
(`\label{thm:perhom-tartar-gamma-liminf}`)**:
if `Tendsto ε l (𝓝[>] 0)` along a proper filter `l`, $u_i \to u$ strongly in $L^2(\Omega)$, and
`heterogeneousDirichletEnergy w (ε i) Ω (us i)` satisfies `IsCoboundedUnder (· ≥ ·) l`
(for example when bounded above along `l`), then
`homogenizedDirichletEnergy w Ω u` is bounded above by the real lower limit of
`heterogeneousDirichletEnergy w (ε i) Ω (us i)`. -/
theorem liminf_heterogeneousDirichletEnergy_ge
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsCoercivePeriodicWeight w)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0))
    {us : ι → W1p volume Ω 2} {u : W1p volume Ω 2}
    (hus : Tendsto (fun i ↦ W1p.value (us i)) l (𝓝 (W1p.value u)))
    (hbd : IsCoboundedUnder (· ≥ ·) l (fun i ↦ heterogeneousDirichletEnergy w (ε i) Ω (us i))) :
    homogenizedDirichletEnergy w Ω u ≤
      liminf (fun i ↦ heterogeneousDirichletEnergy w (ε i) Ω (us i)) l := by
  have hereal := liminf_ereal_heterogeneousDirichletEnergy_ge hw hε hus
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_contra hlt; push Not at hlt
  let r : ℝ := homogenizedDirichletEnergy w Ω u - δ / 2
  have hr_gt : liminf (fun i ↦ heterogeneousDirichletEnergy w (ε i) Ω (us i)) l < r := by
    dsimp [r]; linarith
  have hnot_ev : ¬ (∀ᶠ i in l, r ≤ heterogeneousDirichletEnergy w (ε i) Ω (us i)) :=
    fun hev ↦ hr_gt.not_ge (le_liminf_of_le hbd hev)
  have hfreq : ∃ᶠ i in l,
      (heterogeneousDirichletEnergy w (ε i) Ω (us i) : EReal) ≤ (r : EReal) := by
    rw [Filter.not_eventually] at hnot_ev
    exact hnot_ev.mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr (lt_of_not_ge hi).le
  have hle_r : liminf (fun i ↦ (heterogeneousDirichletEnergy w (ε i) Ω (us i) : EReal)) l ≤
      (r : EReal) :=
    liminf_le_of_frequently_le' hfreq
  have hbad := EReal.coe_le_coe_iff.mp (hereal.trans hle_r)
  dsimp [r] at hbad; linarith

end TartarGammaLiminf

end PaperLib.PeriodicHomogenization
