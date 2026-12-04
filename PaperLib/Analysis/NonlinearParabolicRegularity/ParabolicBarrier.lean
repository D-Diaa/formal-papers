module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannKernel
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Parabolic Neumann Minimum Principle, Bochner Barriers, and Heat Kernel Nonnegativity

This module develops the classical parabolic maximum/minimum principle and Bochner barrier
inequalities for smooth bounded domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) equipped with a global smooth defining
function `ρ`, and deduces nonnegativity and `L^∞` contractivity of the spectral Neumann heat kernel
and semigroup:

1. **Parabolic Neumann minimum principle** (`inward_ray_mem_of_definingFunction`,
   `parabolic_neumann_min_principle`): if `∂_t v ≥ Δ v` on `Ω × (0, T]` and
   `⟪∇v, ∇ρ⟫ ≤ 0` on `frontier Ω × (0, T]`, then `v ≥ inf_{closure Ω} v(·, 0)` on
   `closure Ω × [0, T]`.
2. **Tangential-symmetry boundary gradient bound and Bochner barrier**
   (`inner_gradient_norm_sq_ge_of_tangential_symm`, `inner_gradient_norm_sq_gradient_ge`,
   `laplacian_mul_norm_sq_ge`, `bochner_barrier_parabolic_le`): for any smooth tangential vector
   field `V` with symmetric normal-tangential derivative (`⟪DV(∇ρ), V⟫ = ⟪DV(V), ∇ρ⟫` on
   `frontier Ω`), `⟪∇‖V‖², ∇ρ⟫ ≥ -2κ ‖V‖²` on `frontier Ω`, yielding the pointwise parabolic
   comparison `e^{-α t} ψ ‖V‖² ≤ u`.
3. **Heat kernel nonnegativity and `L^∞` contractivity** (`neumannHeatKernel_nonneg`,
   `integral_abs_neumannHeatKernel_eq_one`, `neumannHeatSemigroup_nonneg`,
   `abs_neumannHeatSemigroup_le_of_bound`): rapid Fourier decay for `C_c^∞(Ω)` data yields joint
   continuity up to `t = 0`, whence the minimum principle gives `p(t, x, y) ≥ 0` and
   `‖e^{tΔ_N} h‖_∞ ≤ ‖h‖_∞`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

/-! ### Section 1: Inward Ray and Parabolic Neumann Minimum Principle -/

section ParabolicMinPrinciple

variable {n : ℕ}

private theorem mem_domain_of_defining_pos {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < ρ x) : x ∈ Ω := by
  by_contra hxΩ
  by_cases hcl : x ∈ closure Ω
  · have hfr : x ∈ frontier Ω := ⟨hcl, by rwa [hΩ.interior_eq]⟩
    linarith [hρ_zero x hfr]
  · linarith [hρ_neg x hcl]

private theorem mem_closure_cases {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) : x ∈ Ω ∨ x ∈ frontier Ω := by
  by_cases hxΩ : x ∈ Ω
  · exact Or.inl hxΩ
  · exact Or.inr ⟨hx, by rwa [hΩ.interior_eq]⟩

/-- From any boundary point `x₀ ∈ frontier Ω`, moving strictly along the inward unit normal
`∇ρ x₀` enters `Ω` immediately. -/
theorem inward_ray_mem_of_definingFunction {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) δ, x₀ + s • gradient ρ x₀ ∈ Ω := by
  set ν := gradient ρ x₀
  have hray : HasDerivAt (fun s : ℝ ↦ x₀ + s • ν) ν 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x₀
  have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ ν) (x₀ + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt.mp (hρ_cd.differentiable (by simp) x₀).hasGradientAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ ρ (x₀ + s • ν)) 1 0 := by
    have h1 := hρ_at.comp_hasDerivAt 0 hray
    have hval : (InnerProductSpace.toDual ℝ _ ν) ν = 1 := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, hρ_norm x₀ hx₀, one_pow]
    simpa only [Function.comp_def, hval] using h1
  have htend : Tendsto (slope (fun s : ℝ ↦ ρ (x₀ + s • ν)) 0) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun s hs ↦ ne_of_gt (Set.mem_Ioi.mp hs))
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) < slope (fun s : ℝ ↦ ρ (x₀ + s • ν)) 0 s :=
    htend.eventually (Ioi_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hdist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2
  have hsl := hδ_prop hdist hs.1
  rw [slope_def_field, sub_zero, zero_smul, add_zero, hρ_zero x₀ hx₀, sub_zero] at hsl
  have hpos : 0 < ρ (x₀ + s • ν) := by
    have hmul := mul_pos hsl hs.1
    rwa [div_mul_cancel₀ _ hs.1.ne'] at hmul
  exact mem_domain_of_defining_pos hΩ.isOpen hρ_zero hρ_neg hpos

private theorem fderiv_apply_eq_inner_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫_ℝ := by
  have hg := hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have h := congrArg (fun L ↦ L v) hg.fderiv
  simpa only [InnerProductSpace.toDual_apply_apply] using h

private theorem continuous_laplacian_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous (Laplacian.laplacian f) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hrew : Laplacian.laplacian f =
      fun x ↦ ∑ i : Fin n, iteratedFDeriv ℝ 2 f x ![b i, b i] :=
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b
  rw [hrew]
  exact (ContDiff.sum fun i _ ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![b i, b i]).contDiff.comp (hf.iteratedFDeriv_right (m := ∞) (by simp))).continuous

/-- **Parabolic Neumann minimum principle.** If `v` is continuous on `closure Ω × [0, T]`,
satisfies `Δ v ≤ ∂_t v` in `Ω × (0, T]` and `⟪∇v, ∇ρ⟫ ≤ 0` on `frontier Ω × (0, T]`, and
`m ≤ v(·, 0)` on `closure Ω`, then `m ≤ v` on `closure Ω × [0, T]`. -/
theorem parabolic_neumann_min_principle {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {T : ℝ} (hT : 0 < T) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (closure Ω ×ˢ Icc (0 : ℝ) T))
    (hv_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (v x) t)
    (hv_cd_x : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hv_diff_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ frontier Ω, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T,
      Laplacian.laplacian (fun y ↦ v y t) x ≤ deriv (v x) t)
    (hv_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T,
      ⟪gradient (fun y ↦ v y t) x, gradient ρ x⟫_ℝ ≤ 0)
    {m : ℝ} (hv_init : ∀ x ∈ closure Ω, m ≤ v x 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, m ≤ v x t := by
  obtain ⟨M₀, hM₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (continuous_laplacian_of_contDiff hρ_cd).continuousOn
  obtain ⟨R₀, hR₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hρ_cd.continuous.continuousOn
  set M : ℝ := max 0 M₀ + 1
  set R : ℝ := max 0 R₀
  have hM_gt : ∀ x ∈ closure Ω, |Laplacian.laplacian ρ x| < M := fun x hx ↦ by
    have hle : |Laplacian.laplacian ρ x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x hx
    have : M₀ ≤ max 0 M₀ := le_max_right 0 M₀
    linarith
  have hρ_nn : ∀ x ∈ closure Ω, 0 ≤ ρ x := fun x hx ↦ by
    rcases mem_closure_cases hΩ.isOpen hx with h1 | h2
    · exact (hρ_pos x h1).le
    · exact (hρ_zero x h2).ge
  have hρ_le : ∀ x ∈ closure Ω, ρ x ≤ R := fun x hx ↦ by
    have hle : |ρ x| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ x hx
    exact (le_abs_self (ρ x)).trans (hle.trans (le_max_right 0 R₀))
  have h_eps : ∀ ε : ℝ, 0 < ε → ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      m - ε * (M * T + R) ≤ v x t := by
    intro ε hε x hx t ht
    let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure Ω ×ˢ Icc (0 : ℝ) T
    have hK_cpt : IsCompact K := hΩ.isCompact_closure.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(x, t), hx, ht⟩
    let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ v z.1 z.2 + ε * (M * z.2 - ρ z.1)
    have hw_cont : ContinuousOn w K :=
      hv_cont.add (continuousOn_const.mul ((continuousOn_const.mul continuous_snd.continuousOn).sub
        (hρ_cd.continuous.comp continuous_fst).continuousOn))
    obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hw_cont
    have ht₀_zero : t₀ = 0 := by
      by_contra ht₀_ne
      have ht₀_Ioc : t₀ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht₀_ne), ht₀.2⟩
      rcases mem_closure_cases hΩ.isOpen hx₀ with hx₀Ω | hx₀fr
      · -- Interior minimum contradiction: `∂_t w ≤ 0` and `Δ w ≥ 0`.
        let φ : ℝ → ℝ := fun s ↦ v x₀ s + ε * (M * s - ρ x₀)
        have hφ_deriv : HasDerivAt φ (deriv (v x₀) t₀ + ε * M) t₀ := by
          have hd1 := (hv_diff_t x₀ hx₀Ω t₀ ht₀_Ioc).hasDerivAt
          have hd2 : HasDerivAt (fun s : ℝ ↦ ε * (M * s - ρ x₀)) (ε * M) t₀ := by
            have h1 : HasDerivAt (fun s : ℝ ↦ M * s) (M * 1) t₀ :=
              (hasDerivAt_id t₀).const_mul M
            have h2 : HasDerivAt (fun s : ℝ ↦ ε * (M * s - ρ x₀)) (ε * (M * 1)) t₀ :=
              (h1.sub_const (ρ x₀)).const_mul ε
            rwa [mul_one] at h2
          exact hd1.add hd2
        have hdt_le : deriv (v x₀) t₀ + ε * M ≤ 0 := by
          have htend := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
            (nhdsWithin_mono t₀ fun s hs ↦ ne_of_lt (Set.mem_Iio.mp hs))
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT ht₀_Ioc.1] with s hs
          have hmem : (x₀, s) ∈ K := ⟨hx₀, hs.1.le, hs.2.le.trans ht₀.2⟩
          have hle : φ t₀ ≤ φ s := hmin hmem
          rw [slope_def_field]
          exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_neg.mpr hs.2).le
        have hloc_min : IsLocalMin (fun y ↦ v y t₀ + ε * (M * t₀ - ρ y)) x₀ := by
          filter_upwards [hΩ.isOpen.mem_nhds hx₀Ω] with y hy
          exact hmin (a := (y, t₀)) ⟨subset_closure hy, ht₀⟩
        have hcd_w : ContDiffAt ℝ 2 (fun y ↦ v y t₀ + ε * (M * t₀ - ρ y)) x₀ :=
          (hv_cd_x t₀ ht₀_Ioc x₀ hx₀Ω).add
            (contDiffAt_const.mul (contDiffAt_const.sub (hρ_cd.contDiffAt.of_le (by simp))))
        have hlap_nn := TauCeti.laplacian_nonneg_of_isLocalMin hcd_w hloc_min
        have hlap_eq : Laplacian.laplacian (fun y ↦ v y t₀ + ε * (M * t₀ - ρ y)) x₀ =
            Laplacian.laplacian (fun y ↦ v y t₀) x₀ - ε * Laplacian.laplacian ρ x₀ := by
          have hcd1 : ContDiffAt ℝ 2 (fun y ↦ v y t₀) x₀ := hv_cd_x t₀ ht₀_Ioc x₀ hx₀Ω
          have hcd_c : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ ε * (M * t₀)) x₀ :=
            contDiffAt_const
          have hcd_ρ : ContDiffAt ℝ 2 ρ x₀ := hρ_cd.contDiffAt.of_le (by simp)
          have hcd_s : ContDiffAt ℝ 2 (ε • ρ) x₀ := hcd_ρ.const_smul ε
          have hlap_c : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ ε * (M * t₀)) x₀ =
              0 := by
            simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
              iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
          have hrew1 : (fun y ↦ v y t₀ + ε * (M * t₀ - ρ y)) =
              (fun y ↦ v y t₀) + fun x ↦ ε * (M * t₀) - (ε • ρ) x := by
            funext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hrew2 : (fun x ↦ ε * (M * t₀) - (ε • ρ) x) =
              (fun _ ↦ ε * (M * t₀)) - (ε • ρ) := rfl
          rw [hrew1, hcd1.laplacian_add (hcd_c.sub hcd_s), hrew2, hcd_c.laplacian_sub hcd_s,
            hlap_c, zero_sub, InnerProductSpace.laplacian_smul ε hcd_ρ, smul_eq_mul]
          ring
        rw [hlap_eq] at hlap_nn
        have hpde := hv_pde x₀ hx₀Ω t₀ ht₀_Ioc
        have hMρ := (abs_lt.mp (hM_gt x₀ hx₀)).1
        nlinarith
      · -- Boundary minimum contradiction along inward normal ray.
        obtain ⟨δ, hδ, hray⟩ :=
          inward_ray_mem_of_definingFunction hΩ hρ_cd hρ_zero hρ_neg hρ_norm hx₀fr
        set ν := gradient ρ x₀
        let ψ : ℝ → ℝ := fun s ↦ v (x₀ + s • ν) t₀ + ε * (M * t₀ - ρ (x₀ + s • ν))
        have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • ν) ν 0 := by
          simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x₀
        have hv_at : HasFDerivAt (fun y ↦ v y t₀)
            (InnerProductSpace.toDual ℝ _ (gradient (fun y ↦ v y t₀) x₀)) (x₀ + (0 : ℝ) • ν) := by
          rw [zero_smul, add_zero]
          exact hasGradientAt_iff_hasFDerivAt.mp
            (hv_diff_bd t₀ ht₀_Ioc x₀ hx₀fr).hasGradientAt
        have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ ν) (x₀ + (0 : ℝ) • ν) := by
          rw [zero_smul, add_zero]
          exact hasGradientAt_iff_hasFDerivAt.mp
            (hρ_cd.differentiable (by simp) x₀).hasGradientAt
        have hd_v : HasDerivAt (fun s : ℝ ↦ v (x₀ + s • ν) t₀)
            ⟪gradient (fun y ↦ v y t₀) x₀, ν⟫_ℝ 0 := by
          simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
            hv_at.comp_hasDerivAt 0 hline
        have hd_ρ : HasDerivAt (fun s : ℝ ↦ ρ (x₀ + s • ν)) 1 0 := by
          have h1 := hρ_at.comp_hasDerivAt 0 hline
          have hval : (InnerProductSpace.toDual ℝ _ ν) ν = 1 := by
            rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq,
              hρ_norm x₀ hx₀fr, one_pow]
          simpa only [Function.comp_def, hval] using h1
        have hψ_deriv : HasDerivAt ψ (⟪gradient (fun y ↦ v y t₀) x₀, ν⟫_ℝ - ε) 0 := by
          have h2 : HasDerivAt (fun s : ℝ ↦ ε * (M * t₀ - ρ (x₀ + s • ν))) (ε * (0 - 1)) 0 :=
            ((hasDerivAt_const (0 : ℝ) (M * t₀)).sub hd_ρ).const_mul ε
          have h3 : HasDerivAt ψ (⟪gradient (fun y ↦ v y t₀) x₀, ν⟫_ℝ + ε * (0 - 1)) 0 :=
            hd_v.add h2
          convert h3 using 1; ring
        have hge : 0 ≤ ⟪gradient (fun y ↦ v y t₀) x₀, ν⟫_ℝ - ε := by
          have htend := (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
            (nhdsWithin_mono 0 fun s hs ↦ ne_of_gt (Set.mem_Ioi.mp hs))
          refine ge_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
          have hmem : (x₀ + s • ν, t₀) ∈ K := ⟨subset_closure (hray s hs), ht₀⟩
          have hle : ψ 0 ≤ ψ s := by
            have h1 : w (x₀, t₀) ≤ w (x₀ + s • ν, t₀) := hmin hmem
            dsimp only [ψ, w] at h1 ⊢
            rwa [zero_smul, add_zero]
          rw [slope_def_field, sub_zero]
          exact div_nonneg (sub_nonneg.mpr hle) hs.1.le
        linarith [hv_bc x₀ hx₀fr t₀ ht₀_Ioc]
    have hmin_xt : w (x₀, 0) ≤ w (x, t) := by
      rw [← ht₀_zero]; exact hmin ⟨hx, ht⟩
    have hm_le : m ≤ v x₀ 0 := hv_init x₀ hx₀
    have hM_nn : 0 ≤ M := by linarith [le_max_left 0 M₀]
    have h1 : M * t ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM_nn
    have h2 : ρ x₀ ≤ R := hρ_le x₀ hx₀
    have h3 : 0 ≤ ρ x := hρ_nn x hx
    dsimp only [w] at hmin_xt
    nlinarith
  intro x hx t ht
  by_contra hlt
  push Not at hlt
  have hM_nn : 0 ≤ M := by linarith [le_max_left 0 M₀]
  have hR_nn : 0 ≤ R := le_max_left 0 R₀
  have hden : 0 < M * T + R + 1 := by nlinarith
  set ε : ℝ := (m - v x t) / (2 * (M * T + R + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  have hbd := h_eps ε hε x hx t ht
  have hmul : ε * (M * T + R) < (m - v x t) / 2 := by
    have hlt1 : ε * (M * T + R) < ε * (M * T + R + 1) := by nlinarith
    have heq : ε * (M * T + R + 1) = (m - v x t) / 2 := by
      dsimp only [ε]; field_simp [hden.ne']
    linarith
  linarith

end ParabolicMinPrinciple

/-! ### Section 2: Boundary Gradient Inequality and Bochner Parabolic Comparison -/

section BochnerBarrier

variable {n : ℕ}

private theorem inner_gradient_norm_sq_eq {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hV : DifferentiableAt ℝ V x)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (fun y ↦ ‖V y‖ ^ 2) x, w⟫_ℝ = 2 * ⟪fderiv ℝ V x w, V x⟫_ℝ := by
  have hsq : (fun y ↦ ‖V y‖ ^ 2) = fun y ↦ ⟪V y, V y⟫_ℝ :=
    funext fun y ↦ (real_inner_self_eq_norm_sq (V y)).symm
  have hd : HasFDerivAt (fun y ↦ ‖V y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ _ (V x)).comp (fderiv ℝ V x) +
        (InnerProductSpace.toDual ℝ _ (V x)).comp (fderiv ℝ V x)) x := by
    rw [hsq]
    have h1 := hV.hasFDerivAt.inner ℝ hV.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext u
    simp [real_inner_comm]
  rw [← fderiv_apply_eq_inner_gradient hd.differentiableAt w, hd.fderiv]
  simp [real_inner_comm (V x)]
  ring

/-- **Tangential-symmetry boundary gradient bound.** If a `C¹` vector field `V` is tangential on
`frontier Ω` (`⟪V, ∇ρ⟫ = 0`) and satisfies `⟪DV(x₀)(∇ρ x₀), V x₀⟫ = ⟪DV(x₀)(V x₀), ∇ρ x₀⟫` at
`x₀ ∈ frontier Ω`, then `⟪∇‖V‖² x₀, ∇ρ x₀⟫ ≥ -2 ‖D(∇ρ) x₀‖ ‖V x₀‖²`. -/
theorem inner_gradient_norm_sq_ge_of_tangential_symm (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (hV_diff : DifferentiableAt ℝ V x₀)
    (hV_tan : ∀ x ∈ frontier Ω, ⟪V x, gradient ρ x⟫_ℝ = 0)
    (hV_symm : ⟪fderiv ℝ V x₀ (gradient ρ x₀), V x₀⟫_ℝ =
      ⟪fderiv ℝ V x₀ (V x₀), gradient ρ x₀⟫_ℝ) :
    -(2 * ‖fderiv ℝ (gradient ρ) x₀‖ * ‖V x₀‖ ^ 2) ≤
      ⟪gradient (fun y ↦ ‖V y‖ ^ 2) x₀, gradient ρ x₀⟫_ℝ := by
  have hgrad_neg : gradient (fun x ↦ -ρ x) x₀ = -gradient ρ x₀ := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp
      (hρ_cd.differentiable (by simp) x₀).hasGradientAt).neg
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    refine h1.congr_fderiv ?_
    ext v; simp
  have hgrad_ne : gradient (fun x ↦ -ρ x) x₀ ≠ 0 := by
    rw [hgrad_neg, neg_ne_zero]
    intro h0; have := hρ_norm x₀ hx₀; rw [h0, norm_zero] at this; norm_num at this
  have hchart : Set.univ ∩ Ω = Set.univ ∩ {x | -ρ x < 0} := by
    ext x
    simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, neg_lt_zero]
    exact ⟨fun hx ↦ hρ_pos x hx, fun hx ↦ mem_domain_of_defining_pos hΩ.isOpen hρ_zero hρ_neg hx⟩
  obtain ⟨e, g, a, b, hex₀, he_normal, ha, hb, hg_cd, -, hg0, hdg0, -, -, -, hmem_fr, -⟩ :=
    exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen isOpen_univ (mem_univ x₀)
      hρ_cd.neg (by rw [hρ_zero x₀ hx₀, neg_zero]) hgrad_ne hchart
  have he_grad : e.linear (gradient ρ x₀) = WithLp.toLp 2 ((1 : ℝ), 0) := by
    have h1 : -(‖gradient (fun x ↦ -ρ x) x₀‖⁻¹ • gradient (fun x ↦ -ρ x) x₀) =
        gradient ρ x₀ := by
      rw [hgrad_neg, norm_neg, hρ_norm x₀ hx₀, inv_one, one_smul, neg_neg]
    rwa [h1] at he_normal
  set v_emb := e.linear (V x₀)
  set v' : EuclideanSpace ℝ (Fin (n - 1)) := (WithLp.ofLp v_emb).2
  have hv_fst : (WithLp.ofLp v_emb).1 = 0 := by
    have hin : ⟪WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))), v_emb⟫_ℝ = 0 := by
      rw [← he_grad]
      change ⟪e.linearIsometryEquiv (gradient ρ x₀), e.linearIsometryEquiv (V x₀)⟫_ℝ = 0
      rw [e.linearIsometryEquiv.inner_map_map, real_inner_comm]
      exact hV_tan x₀ hx₀
    simpa [WithLp.prod_inner_apply] using hin
  have hv_emb_eq : v_emb = WithLp.toLp 2 ((0 : ℝ), v') := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext hv_fst rfl
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ e.symm (WithLp.toLp 2 (g (s • v'), s • v'))
  have hγ0 : γ 0 = x₀ := by
    have : WithLp.toLp 2 (g ((0 : ℝ) • v'), (0 : ℝ) • v') = 0 :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
    simp only [γ, this, ← hex₀, e.symm_apply_apply]
  have hγ_deriv : HasDerivAt γ (V x₀) 0 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s • v') v' 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v'
    have hd2 : HasDerivAt (fun s : ℝ ↦ g (s • v')) 0 0 := by
      have hg_at : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) ((0 : ℝ) • v') := by
        simpa [hdg0] using (hg_cd.differentiable (by simp) 0).hasFDerivAt
      have hc := hg_at.comp_hasDerivAt 0 hd1
      change HasDerivAt (fun s : ℝ ↦ g (s • v')) ((0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) v') 0
        at hc
      simpa using hc
    have hd_prod : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (g (s • v'), s • v')) v_emb 0 := by
      rw [hv_emb_eq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin (n - 1)))).symm.hasFDerivAt.comp_hasDerivAt 0
        (HasDerivAt.prodMk hd2 hd1)
    have he_symm_fd : HasFDerivAt e.symm e.symm.linearIsometryEquiv.toContinuousLinearMap
        (WithLp.toLp 2 (g ((0 : ℝ) • v'), (0 : ℝ) • v')) := by
      have haff : (e.symm : _ → _) = fun z ↦ e.symm.linearIsometryEquiv z + e.symm 0 := by
        funext z
        have hm := e.symm.map_vadd 0 z
        rw [vadd_eq_add, add_zero, vadd_eq_add] at hm
        exact hm
      rw [haff]
      exact e.symm.linearIsometryEquiv.hasFDerivAt.add_const (e.symm 0)
    have hcomp := he_symm_fd.comp_hasDerivAt 0 hd_prod
    have hval : e.symm.linearIsometryEquiv.toContinuousLinearMap v_emb = V x₀ := by
      change e.linear.symm (e.linear (V x₀)) = V x₀
      exact e.linear.symm_apply_apply (V x₀)
    simpa only [Function.comp_def, γ, hval] using hcomp
  have hγ_fr : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ frontier Ω := by
    have hcont_z : Continuous (fun s : ℝ ↦ WithLp.toLp 2 (g (s • v'), s • v')) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous.comp
        ((hg_cd.continuous.comp (continuous_id.smul continuous_const)).prodMk
          (continuous_id.smul continuous_const))
    have h0_mem : WithLp.toLp 2 (g ((0 : ℝ) • v'), (0 : ℝ) • v') ∈ normalCylinder a b := by
      rw [mem_normalCylinder]
      simp [hg0, ha, hb]
    filter_upwards [hcont_z.continuousAt.preimage_mem_nhds
      ((isOpen_normalCylinder a b).mem_nhds h0_mem)] with s hs
    exact (hmem_fr _ hs).mpr rfl
  have hgradρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ_cd.fderiv_right (m := ∞) (by simp))
  have hd_inner : HasDerivAt (fun s : ℝ ↦ ⟪V (γ s), gradient ρ (γ s)⟫_ℝ)
      (⟪fderiv ℝ V x₀ (V x₀), gradient ρ x₀⟫_ℝ +
        ⟪V x₀, fderiv ℝ (gradient ρ) x₀ (V x₀)⟫_ℝ) 0 := by
    have hdV0 : HasFDerivAt V (fderiv ℝ V x₀) (γ 0) := hγ0 ▸ hV_diff.hasFDerivAt
    have hdG0 : HasFDerivAt (gradient ρ) (fderiv ℝ (gradient ρ) x₀) (γ 0) :=
      hγ0 ▸ (hgradρ_cd.differentiable (by simp) x₀).hasFDerivAt
    have hdV := hdV0.comp_hasDerivAt 0 hγ_deriv
    have hdG := hdG0.comp_hasDerivAt 0 hγ_deriv
    have hprod := hdV.inner ℝ hdG
    simpa only [Function.comp_def, hγ0, add_comm] using hprod
  have hzero : ⟪fderiv ℝ V x₀ (V x₀), gradient ρ x₀⟫_ℝ +
      ⟪V x₀, fderiv ℝ (gradient ρ) x₀ (V x₀)⟫_ℝ = 0 := by
    have hev0 : (fun s : ℝ ↦ ⟪V (γ s), gradient ρ (γ s)⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      hγ_fr.mono fun s hs ↦ hV_tan (γ s) hs
    exact hd_inner.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
  rw [inner_gradient_norm_sq_eq hV_diff, hV_symm]
  have h1 : ⟪fderiv ℝ V x₀ (V x₀), gradient ρ x₀⟫_ℝ =
      -⟪V x₀, fderiv ℝ (gradient ρ) x₀ (V x₀)⟫_ℝ := by linarith
  rw [h1]
  have hcs : |⟪V x₀, fderiv ℝ (gradient ρ) x₀ (V x₀)⟫_ℝ| ≤
      ‖fderiv ℝ (gradient ρ) x₀‖ * ‖V x₀‖ ^ 2 := by
    calc |⟪V x₀, fderiv ℝ (gradient ρ) x₀ (V x₀)⟫_ℝ|
        ≤ ‖V x₀‖ * ‖fderiv ℝ (gradient ρ) x₀ (V x₀)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖V x₀‖ * (‖fderiv ℝ (gradient ρ) x₀‖ * ‖V x₀‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (gradient ρ) x₀‖ * ‖V x₀‖ ^ 2 := by ring
  linarith [(abs_le.mp hcs).2]

/-- Specialization of `inner_gradient_norm_sq_ge_of_tangential_symm` to `V = ∇u` for a `C²`
scalar function `u` with homogeneous Neumann boundary condition `⟪∇u, ∇ρ⟫ = 0` on `frontier Ω`. -/
theorem inner_gradient_norm_sq_gradient_ge (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (hu_cd : ContDiffAt ℝ 2 u x₀)
    (hu_neumann : ∀ x ∈ frontier Ω, ⟪gradient u x, gradient ρ x⟫_ℝ = 0) :
    -(2 * ‖fderiv ℝ (gradient ρ) x₀‖ * ‖gradient u x₀‖ ^ 2) ≤
      ⟪gradient (fun y ↦ ‖gradient u y‖ ^ 2) x₀, gradient ρ x₀⟫_ℝ := by
  have hgrad_cd : ContDiffAt ℝ 1 (gradient u) x₀ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x₀
      (hu_cd.fderiv_right (m := 1) (by norm_num))
  have hsymm : ⟪fderiv ℝ (gradient u) x₀ (gradient ρ x₀), gradient u x₀⟫_ℝ =
      ⟪fderiv ℝ (gradient u) x₀ (gradient u x₀), gradient ρ x₀⟫_ℝ := by
    have hdual : ∀ v w : EuclideanSpace ℝ (Fin n),
        ⟪fderiv ℝ (gradient u) x₀ v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x₀ v w := fun v w ↦ by
      have hf' : DifferentiableAt ℝ (fderiv ℝ u) x₀ :=
        (hu_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hfd : fderiv ℝ (gradient u) x₀ =
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
            (fderiv ℝ (fderiv ℝ u) x₀) := by
        have hcomp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.hasFDerivAt.comp
          x₀ hf'.hasFDerivAt
        exact hcomp.fderiv
      rw [hfd, ContinuousLinearMap.comp_apply]
      change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fderiv ℝ u) x₀ v), w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x₀ v w
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
    rw [hdual, hdual]
    exact hu_cd.isSymmSndFDerivAt (by simp) (gradient ρ x₀) (gradient u x₀)
  exact inner_gradient_norm_sq_ge_of_tangential_symm hn hΩ hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
    hx₀ (hgrad_cd.differentiableAt (by norm_num)) hu_neumann hsymm

/-- **Pointwise weighted Bochner inequality.** For any positive `C²` weight `ψ` (`0 < ψ x`) and
`C²` vector field `V`,
`2 ψ ⟪V, ΔV⟫ - (|Δψ| + (2 / ψ) ‖∇ψ‖²) ‖V‖² ≤ Δ (ψ ‖V‖²)`. -/
theorem laplacian_mul_norm_sq_ge {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x) (hV : ContDiffAt ℝ 2 V x)
    (hψ_pos : 0 < ψ x) :
    2 * ψ x * ⟪V x, Laplacian.laplacian V x⟫_ℝ -
        (|Laplacian.laplacian ψ x| + (2 / ψ x) * ‖gradient ψ x‖ ^ 2) * ‖V x‖ ^ 2 ≤
      Laplacian.laplacian (fun y ↦ ψ y * ‖V y‖ ^ 2) x := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hVsq_cd : ContDiffAt ℝ 2 (fun y ↦ ‖V y‖ ^ 2) x := hV.norm_sq ℝ
  rw [hψ.laplacian_fun_mul hVsq_cd, hV.laplacian_norm_sq b]
  have hcross : 2 * ⟪gradient ψ x, gradient (fun y ↦ ‖V y‖ ^ 2) x⟫_ℝ =
      4 * ∑ i : Fin n, ⟪b i, gradient ψ x⟫_ℝ * ⟪fderiv ℝ V x (b i), V x⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_norm_sq_eq (hV.differentiableAt (by norm_num))]
    conv_lhs => rw [← b.sum_repr' (gradient ψ x)]
    rw [map_sum, sum_inner, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left]; ring
  rw [hcross]
  have hterm : ∀ i : Fin n,
      -(2 * ψ x * ‖fderiv ℝ V x (b i)‖ ^ 2 +
        (2 / ψ x) * ⟪b i, gradient ψ x⟫_ℝ ^ 2 * ‖V x‖ ^ 2) ≤
      4 * (⟪b i, gradient ψ x⟫_ℝ * ⟪fderiv ℝ V x (b i), V x⟫_ℝ) := fun i ↦ by
    set A := ‖fderiv ℝ V x (b i)‖
    set B := |⟪b i, gradient ψ x⟫_ℝ| * ‖V x‖
    have habs : |⟪b i, gradient ψ x⟫_ℝ * ⟪fderiv ℝ V x (b i), V x⟫_ℝ| ≤ A * B := by
      rw [abs_mul]
      calc |⟪b i, gradient ψ x⟫_ℝ| * |⟪fderiv ℝ V x (b i), V x⟫_ℝ|
          ≤ |⟪b i, gradient ψ x⟫_ℝ| * (‖fderiv ℝ V x (b i)‖ * ‖V x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = A * B := by dsimp only [A, B]; ring
    have hamgm : 4 * (A * B) ≤ 2 * ψ x * A ^ 2 + (2 / ψ x) * B ^ 2 := by
      have hsq : 0 ≤ (ψ x * A - B) ^ 2 := sq_nonneg _
      have h1 : 2 * ψ x * A * B ≤ ψ x ^ 2 * A ^ 2 + B ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hψ_pos.le)
      have hl : (2 / ψ x) * (2 * ψ x * A * B) = 4 * (A * B) := by
        field_simp [hψ_pos.ne']; ring
      have hr : (2 / ψ x) * (ψ x ^ 2 * A ^ 2 + B ^ 2) =
          2 * ψ x * A ^ 2 + (2 / ψ x) * B ^ 2 := by
        field_simp [hψ_pos.ne']
      rw [hl, hr] at h2
      exact h2
    have hBsq : B ^ 2 = ⟪b i, gradient ψ x⟫_ℝ ^ 2 * ‖V x‖ ^ 2 := by
      dsimp only [B]; rw [mul_pow, sq_abs]
    rw [hBsq] at hamgm
    linarith [(abs_le.mp habs).1]
  have hsum_le : -(2 * ψ x * ∑ i : Fin n, ‖fderiv ℝ V x (b i)‖ ^ 2 +
      (2 / ψ x) * ‖gradient ψ x‖ ^ 2 * ‖V x‖ ^ 2) ≤
      4 * ∑ i : Fin n, ⟪b i, gradient ψ x⟫_ℝ * ⟪fderiv ℝ V x (b i), V x⟫_ℝ := by
    have hparseval : ∑ i : Fin n, ⟪b i, gradient ψ x⟫_ℝ ^ 2 = ‖gradient ψ x‖ ^ 2 :=
      b.sum_sq_inner_right (gradient ψ x)
    have hlhs : ∑ i : Fin n, -(2 * ψ x * ‖fderiv ℝ V x (b i)‖ ^ 2 +
        (2 / ψ x) * ⟪b i, gradient ψ x⟫_ℝ ^ 2 * ‖V x‖ ^ 2) =
        -(2 * ψ x * ∑ i : Fin n, ‖fderiv ℝ V x (b i)‖ ^ 2 +
          (2 / ψ x) * ‖gradient ψ x‖ ^ 2 * ‖V x‖ ^ 2) := by
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, hparseval]
    rw [← hlhs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hlap_ψ : -(|Laplacian.laplacian ψ x| * ‖V x‖ ^ 2) ≤ ‖V x‖ ^ 2 * Laplacian.laplacian ψ x := by
    have := neg_abs_le (Laplacian.laplacian ψ x)
    nlinarith [sq_nonneg ‖V x‖]
  linarith

/-- **Parabolic Bochner comparison principle.** Given a curvature barrier `(κ, ψ)` with `1 ≤ ψ`,
`‖D(∇ρ)‖ ≤ κ` on `closure Ω`, `⟪∇ψ, ∇ρ⟫ = (2κ + 1) ψ` on `frontier Ω`, and `α` bounding
`|Δψ| + 2 ‖∇ψ‖²` on `closure Ω`, any vector heat solution `V` (tangential and boundary-symmetric)
and scalar Neumann heat supersolution `u` with `ψ ‖V(·, 0)‖² ≤ u(·, 0)` satisfy
`e^{-α t} ψ(x) ‖V(x, t)‖² ≤ u(x, t)` on `closure Ω × [0, T]`. -/
theorem bochner_barrier_parabolic_le (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure Ω)ᶜ, ρ x < 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {κ α : ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hκ_bd : ∀ x ∈ closure Ω, ‖fderiv ℝ (gradient ρ) x‖ ≤ κ)
    (hψ_ge_one : ∀ x ∈ closure Ω, 1 ≤ ψ x)
    (hψ_bc : ∀ x ∈ frontier Ω, ⟪gradient ψ x, gradient ρ x⟫_ℝ = (2 * κ + 1) * ψ x)
    (hα_bd : ∀ x ∈ closure Ω, |Laplacian.laplacian ψ x| + 2 * ‖gradient ψ x‖ ^ 2 ≤ α)
    {T : ℝ} (hT : 0 < T)
    {V : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry V) (closure Ω ×ˢ Icc (0 : ℝ) T))
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Icc (0 : ℝ) T))
    (hV_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (V x) t)
    (hu_diff_t : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (u x) t)
    (hV_cd_x : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ V y t) x)
    (hu_cd_x : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hV_diff_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ frontier Ω, DifferentiableAt ℝ (fun y ↦ V y t) x)
    (hu_diff_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ frontier Ω, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hV_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T,
      deriv (V x) t = Laplacian.laplacian (fun y ↦ V y t) x)
    (hu_pde : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T,
      Laplacian.laplacian (fun y ↦ u y t) x ≤ deriv (u x) t)
    (hV_tan : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T, ⟪V x t, gradient ρ x⟫_ℝ = 0)
    (hV_symm : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T,
      ⟪fderiv ℝ (fun y ↦ V y t) x (gradient ρ x), V x t⟫_ℝ =
        ⟪fderiv ℝ (fun y ↦ V y t) x (V x t), gradient ρ x⟫_ℝ)
    (hu_bc : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) T,
      ⟪gradient (fun y ↦ u y t) x, gradient ρ x⟫_ℝ ≤ 0)
    (hinit : ∀ x ∈ closure Ω, ψ x * ‖V x 0‖ ^ 2 ≤ u x 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T,
      Real.exp (-α * t) * ψ x * ‖V x t‖ ^ 2 ≤ u x t := by
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ u x t - Real.exp (-α * t) * ψ x * ‖V x t‖ ^ 2
  have hv_nn : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ v x t := by
    refine parabolic_neumann_min_principle hΩ hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hT
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hu_cont.sub
        (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
          (hψ_cd.continuous.comp continuous_fst).continuousOn).mul (hV_cont.norm.pow 2))
    · intro x hx t ht
      have hsq : (fun s ↦ ‖V x s‖ ^ 2) = fun s ↦ ⟪V x s, V x s⟫_ℝ :=
        funext fun s ↦ (real_inner_self_eq_norm_sq (V x s)).symm
      have hd_sq : DifferentiableAt ℝ (fun s ↦ ‖V x s‖ ^ 2) t := by
        rw [hsq]; exact (hV_diff_t x hx t ht).inner ℝ (hV_diff_t x hx t ht)
      exact (hu_diff_t x hx t ht).sub
        (((Real.differentiable_exp.differentiableAt.comp t
          (differentiableAt_id.const_mul (-α))).mul_const (ψ x)).mul hd_sq)
    · intro t ht x hx
      have hrew : (fun y ↦ v y t) = fun y ↦ u y t - Real.exp (-α * t) * (ψ y * ‖V y t‖ ^ 2) :=
        funext fun y ↦ by dsimp only [v]; ring
      rw [hrew]
      exact (hu_cd_x t ht x hx).sub
        (contDiffAt_const.mul
          ((hψ_cd.contDiffAt.of_le (by simp)).mul ((hV_cd_x t ht x hx).norm_sq ℝ)))
    · intro t ht x hx
      have hsq : (fun y ↦ ‖V y t‖ ^ 2) = fun y ↦ ⟪V y t, V y t⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq (V y t)).symm
      have hd_sq : DifferentiableAt ℝ (fun y ↦ ‖V y t‖ ^ 2) x := by
        rw [hsq]; exact (hV_diff_bd t ht x hx).inner ℝ (hV_diff_bd t ht x hx)
      exact (hu_diff_bd t ht x hx).sub
        ((differentiableAt_const _ |>.mul (hψ_cd.differentiable (by simp) x)).mul hd_sq)
    · -- Parabolic PDE inequality in `Ω × (0, T]`.
      intro x hx t ht
      have hsq : (fun s ↦ ‖V x s‖ ^ 2) = fun s ↦ ⟪V x s, V x s⟫_ℝ :=
        funext fun s ↦ (real_inner_self_eq_norm_sq (V x s)).symm
      have hd_sq : HasDerivAt (fun s ↦ ‖V x s‖ ^ 2) (2 * ⟪V x t, deriv (V x) t⟫_ℝ) t := by
        rw [hsq]
        have h1 := (hV_diff_t x hx t ht).hasDerivAt.inner ℝ (hV_diff_t x hx t ht).hasDerivAt
        have hval : ⟪V x t, deriv (V x) t⟫_ℝ + ⟪deriv (V x) t, V x t⟫_ℝ =
            2 * ⟪V x t, deriv (V x) t⟫_ℝ := by rw [real_inner_comm (deriv (V x) t)]; ring
        simpa only [hval] using h1
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s) * ψ x)
          (-α * Real.exp (-α * t) * ψ x) t := by
        have h1 := (Real.hasDerivAt_exp (-α * t)).comp t ((hasDerivAt_id t).const_mul (-α))
        have h2 := h1.mul_const (ψ x)
        have hval : Real.exp (-α * t) * (-α * 1) * ψ x = -α * Real.exp (-α * t) * ψ x := by ring
        simpa only [Function.comp_def, id_eq, hval] using h2
      have hd_prod := hd_exp.mul hd_sq
      have hdt_v : deriv (v x) t = deriv (u x) t -
          ((-α * Real.exp (-α * t) * ψ x) * ‖V x t‖ ^ 2 +
            (Real.exp (-α * t) * ψ x) * (2 * ⟪V x t, deriv (V x) t⟫_ℝ)) :=
        ((hu_diff_t x hx t ht).hasDerivAt.sub hd_prod).deriv
      have hcd_p : ContDiffAt ℝ 2 (fun y ↦ ψ y * ‖V y t‖ ^ 2) x :=
        (hψ_cd.contDiffAt.of_le (by simp)).mul ((hV_cd_x t ht x hx).norm_sq ℝ)
      have hrew : (fun y ↦ v y t) =
          (fun y ↦ u y t) - fun y ↦ Real.exp (-α * t) • (ψ y * ‖V y t‖ ^ 2) := by
        funext y; dsimp only [v]; simp [Pi.sub_apply, smul_eq_mul]; ring
      have hrew_s : (fun y ↦ Real.exp (-α * t) • (ψ y * ‖V y t‖ ^ 2)) =
          Real.exp (-α * t) • fun y ↦ ψ y * ‖V y t‖ ^ 2 := rfl
      have hlap_v : Laplacian.laplacian (fun y ↦ v y t) x =
          Laplacian.laplacian (fun y ↦ u y t) x -
            Real.exp (-α * t) * Laplacian.laplacian (fun y ↦ ψ y * ‖V y t‖ ^ 2) x := by
        rw [hrew, (hu_cd_x t ht x hx).laplacian_sub (hcd_p.const_smul _), hrew_s,
          InnerProductSpace.laplacian_smul _ hcd_p, smul_eq_mul]
      have hψ_ge1 : 1 ≤ ψ x := hψ_ge_one x (subset_closure hx)
      have hψ_pos : 0 < ψ x := by linarith
      have hboch := laplacian_mul_norm_sq_ge (hψ_cd.contDiffAt.of_le (by simp))
        (hV_cd_x t ht x hx) hψ_pos
      have hdiv_le : 2 / ψ x ≤ 2 := by
        rw [div_le_iff₀ hψ_pos]; linarith
      have hcoeff_le : |Laplacian.laplacian ψ x| + (2 / ψ x) * ‖gradient ψ x‖ ^ 2 ≤ α * ψ x := by
        have h1 : |Laplacian.laplacian ψ x| + (2 / ψ x) * ‖gradient ψ x‖ ^ 2 ≤ α := by
          have h2 : (2 / ψ x) * ‖gradient ψ x‖ ^ 2 ≤ 2 * ‖gradient ψ x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
          linarith [hα_bd x (subset_closure hx)]
        have hα_nn : 0 ≤ α := by
          have := hα_bd x (subset_closure hx)
          nlinarith [abs_nonneg (Laplacian.laplacian ψ x), sq_nonneg ‖gradient ψ x‖]
        nlinarith
      have hboch2 : 2 * ψ x * ⟪V x t, Laplacian.laplacian (fun y ↦ V y t) x⟫_ℝ -
          α * ψ x * ‖V x t‖ ^ 2 ≤ Laplacian.laplacian (fun y ↦ ψ y * ‖V y t‖ ^ 2) x := by
        nlinarith [sq_nonneg ‖V x t‖]
      rw [hdt_v, hlap_v, hV_pde x hx t ht]
      have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
      have hpde := hu_pde x hx t ht
      nlinarith
    · -- Boundary condition `⟪∇v, ∇ρ⟫ ≤ 0` on `frontier Ω × (0, T]`.
      intro x hx t ht
      have hsq_eq : (fun y ↦ ‖V y t‖ ^ 2) = fun y ↦ ⟪V y t, V y t⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq (V y t)).symm
      have hd_sq : DifferentiableAt ℝ (fun y ↦ ‖V y t‖ ^ 2) x := by
        rw [hsq_eq]; exact (hV_diff_bd t ht x hx).inner ℝ (hV_diff_bd t ht x hx)
      have hd_ψ : DifferentiableAt ℝ ψ x := hψ_cd.differentiable (by simp) x
      have hd_p : DifferentiableAt ℝ (fun y ↦ ψ y * ‖V y t‖ ^ 2) x := hd_ψ.mul hd_sq
      have hrew : (fun y ↦ v y t) =
          (fun y ↦ u y t) - fun y ↦ Real.exp (-α * t) * (ψ * fun y ↦ ‖V y t‖ ^ 2) y :=
        funext fun y ↦ by dsimp only [v, Pi.sub_apply, Pi.mul_apply]; ring
      have hd_v : DifferentiableAt ℝ (fun y ↦ v y t) x := by
        rw [hrew]; exact (hu_diff_bd t ht x hx).sub (hd_p.const_mul _)
      rw [← fderiv_apply_eq_inner_gradient hd_v]
      have hfd_v : fderiv ℝ (fun y ↦ v y t) x (gradient ρ x) =
          fderiv ℝ (fun y ↦ u y t) x (gradient ρ x) -
            Real.exp (-α * t) * (ψ x * fderiv ℝ (fun y ↦ ‖V y t‖ ^ 2) x (gradient ρ x) +
              ‖V x t‖ ^ 2 * fderiv ℝ ψ x (gradient ρ x)) := by
        have h1 := (hu_diff_bd t ht x hx).hasFDerivAt.sub
          ((hd_ψ.hasFDerivAt.mul hd_sq.hasFDerivAt).const_mul (Real.exp (-α * t)))
        rw [hrew, h1.fderiv]
        simp [smul_eq_mul]
        ring
      rw [hfd_v, fderiv_apply_eq_inner_gradient (hu_diff_bd t ht x hx),
        fderiv_apply_eq_inner_gradient hd_sq, fderiv_apply_eq_inner_gradient hd_ψ]
      have hgrad_bd := inner_gradient_norm_sq_ge_of_tangential_symm hn hΩ hρ_cd hρ_pos hρ_zero
        hρ_neg hρ_norm hx (hV_diff_bd t ht x hx) (fun y hy ↦ hV_tan y hy t ht) (hV_symm x hx t ht)
      have hκ_x := hκ_bd x (frontier_subset_closure hx)
      have hψ_ge1 : 1 ≤ ψ x := hψ_ge_one x (frontier_subset_closure hx)
      have hψ_b := hψ_bc x hx
      have hu_b := hu_bc x hx t ht
      have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
      have hgrad_bd' : -(2 * κ * ‖V x t‖ ^ 2) ≤
          ⟪gradient (fun y ↦ ‖V y t‖ ^ 2) x, gradient ρ x⟫_ℝ := by
        nlinarith [sq_nonneg ‖V x t‖]
      have hinner_nn : 0 ≤ ψ x * ⟪gradient (fun y ↦ ‖V y t‖ ^ 2) x, gradient ρ x⟫_ℝ +
          ‖V x t‖ ^ 2 * ⟪gradient ψ x, gradient ρ x⟫_ℝ := by
        rw [hψ_b]; nlinarith [sq_nonneg ‖V x t‖]
      nlinarith
    · intro x hx
      dsimp only [v]
      have h0 : Real.exp (-α * 0) = 1 := by simp
      rw [h0, one_mul]
      linarith [hinit x hx]
  intro x hx t ht
  linarith [hv_nn x hx t ht]

end BochnerBarrier

/-! ### Section 3: Compact-Support Fourier Decay, Kernel Nonnegativity, and `L^∞` Contractivity -/

section KernelNonnegativity

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private def iterNegLaplacian : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) →
    (EuclideanSpace ℝ (Fin n) → ℝ)
  | 0, f => f
  | k + 1, f => fun x ↦ -Laplacian.laplacian (iterNegLaplacian k f) x

private theorem contDiff_iterNegLaplacian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (iterNegLaplacian k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hrew : iterNegLaplacian (k + 1) f =
        fun x ↦ -(∑ i : Fin n, iteratedFDeriv ℝ 2 (iterNegLaplacian k f) x ![b i, b i]) := by
      funext x
      simp only [iterNegLaplacian,
        congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x]
    rw [hrew]
    refine (ContDiff.sum fun i _ ↦ ?_).neg
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![b i, b i]).contDiff.comp (ih.iteratedFDeriv_right (m := ∞) (by simp))

private theorem iterNegLaplacian_eventuallyEq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hzero : ∀ x ∈ U, f x = 0)
    (k : ℕ) : ∀ x ∈ U, iterNegLaplacian k f =ᶠ[𝓝 x] 0 := by
  induction k with
  | zero =>
    intro x hx
    filter_upwards [hU.mem_nhds hx] with y hy using hzero y hy
  | succ k ih =>
    intro x hx
    filter_upwards [hU.mem_nhds hx] with y hy
    change -Laplacian.laplacian (iterNegLaplacian k f) y = 0
    have hlap : Laplacian.laplacian (iterNegLaplacian k f) y =
        Laplacian.laplacian (0 : EuclideanSpace ℝ (Fin n) → ℝ) y :=
      (InnerProductSpace.laplacian_congr_nhds (ih y hy)).self_of_nhds
    rw [hlap]
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

private theorem eigval_pow_mul_repr_eq_integral (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : tsupport f ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hh : (h : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    (k : ℕ) (i : S.idx) :
    (S.eigval i) ^ k * S.basis.repr h i =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), iterNegLaplacian k f x * S.eigfun i x := by
  have hU_open : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hU_zero : ∀ x ∈ (tsupport f)ᶜ, f x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport hx
  have hfr_sub : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (tsupport f)ᶜ := fun x hx hmem ↦
    hx.2 (by rw [Ω.isOpen.interior_eq]; exact hf_supp hmem)
  induction k with
  | zero =>
    rw [pow_zero, one_mul, S.basis.repr_apply_apply h i, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [S.eigfun_ae i, hh] with x h1 h2
    rw [h1, h2]; simp [iterNegLaplacian]
  | succ k ih =>
    have hcd_k := contDiff_iterNegLaplacian hf_cd k
    have hN_k : ∀ x ∈ frontier (Ω : Set _),
        ⟪gradient (iterNegLaplacian k f) x, gradient ρ x⟫_ℝ = 0 := fun x hx ↦ by
      have hev := iterNegLaplacian_eventuallyEq_zero hU_open hU_zero k x (hfr_sub hx)
      have hgrad0 : gradient (iterNegLaplacian k f) x = 0 := by
        unfold gradient
        rw [hev.fderiv_eq]; simp
      rw [hgrad0, inner_zero_left]
    have h1 := greenFirstIdentity_zeroNeumann hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
      hρ_norm (hcd_k.of_le (by simp)) ((S.eigfun_contDiff i).of_le (by simp)) hN_k
    have h2 := greenFirstIdentity_zeroNeumann hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
      hρ_norm ((S.eigfun_contDiff i).of_le (by simp)) (hcd_k.of_le (by simp)) (S.eigfun_neumann i)
    have h3 : ∫ x in (Ω : Set _), Laplacian.laplacian (S.eigfun i) x * iterNegLaplacian k f x =
        -(S.eigval i) * ∫ x in (Ω : Set _), iterNegLaplacian k f x * S.eigfun i x := by
      have hcongr : ∫ x in (Ω : Set _),
            Laplacian.laplacian (S.eigfun i) x * iterNegLaplacian k f x =
          ∫ x in (Ω : Set _), (-(S.eigval i)) * (iterNegLaplacian k f x * S.eigfun i x) := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
        rw [S.eigfun_laplacian i x (subset_closure hx)]; ring
      rw [hcongr, integral_const_mul]
    have hsym : ∫ x in (Ω : Set _), ⟪gradient (iterNegLaplacian k f) x, gradient (S.eigfun i) x⟫_ℝ =
        ∫ x in (Ω : Set _), ⟪gradient (S.eigfun i) x, gradient (iterNegLaplacian k f) x⟫_ℝ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hstep : ∫ x in (Ω : Set _), iterNegLaplacian (k + 1) f x * S.eigfun i x =
        -(∫ x in (Ω : Set _), Laplacian.laplacian (iterNegLaplacian k f) x * S.eigfun i x) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [iterNegLaplacian]
    have hpow : (S.eigval i) ^ (k + 1) * S.basis.repr h i =
        S.eigval i * ((S.eigval i) ^ k * S.basis.repr h i) := by rw [pow_succ']; ring
    rw [hstep, h1, hsym, hpow, ih]
    linarith [h2, h3]

private theorem exists_fourier_decay_of_tsupport_subset (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : tsupport f ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hh : (h : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) (k : ℕ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ i : S.idx,
      |S.basis.repr h i| ≤ Ck * (1 + S.eigval i)⁻¹ ^ k := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hL2_bd : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : S.idx,
      |(S.eigval i) ^ m * S.basis.repr h i| ≤ B := fun m ↦ by
    have hcd_m := contDiff_iterNegLaplacian hf_cd m
    obtain ⟨M, hM⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hcd_m.continuous.continuousOn
    have hmem : MemLp (iterNegLaplacian m f) 2 (volume.restrict (Ω : Set _)) :=
      MemLp.of_bound hcd_m.continuous.aestronglyMeasurable M
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hM x (subset_closure hx))
    let gL2 := hmem.toLp (iterNegLaplacian m f)
    refine ⟨‖gL2‖, norm_nonneg _, fun i ↦ ?_⟩
    rw [eigval_pow_mul_repr_eq_integral S hρ_cd hρ_pos hρ_zero hρ_norm hf_cd hf_supp hh m i]
    have hin : ∫ x in (Ω : Set _), iterNegLaplacian m f x * S.eigfun i x = ⟪gL2, S.basis i⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp, S.eigfun_ae i] with x h1 h2
      rw [h1, h2]; exact mul_comm _ _
    rw [hin]
    calc |⟪gL2, S.basis i⟫_ℝ| ≤ ‖gL2‖ * ‖S.basis i‖ := abs_real_inner_le_norm _ _
      _ = ‖gL2‖ := by rw [S.basis.orthonormal.1 i, mul_one]
  obtain ⟨B0, hB0_nn, hB0⟩ := hL2_bd 0
  obtain ⟨Bk, hBk_nn, hBk⟩ := hL2_bd k
  have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  refine ⟨(2 : ℝ) ^ k * (B0 + Bk), mul_nonneg h2k_nn (add_nonneg hB0_nn hBk_nn), fun i ↦ ?_⟩
  have hlam : 0 ≤ S.eigval i := S.eigval_nonneg i
  have hpos : 0 < 1 + S.eigval i := by linarith
  have hpow : (1 + S.eigval i) ^ k ≤ (2 : ℝ) ^ k * (1 + (S.eigval i) ^ k) := by
    rcases le_total (S.eigval i) 1 with hle | hge
    · calc (1 + S.eigval i) ^ k ≤ (2 : ℝ) ^ k :=
            pow_le_pow_left₀ hpos.le (by linarith) k
        _ ≤ (2 : ℝ) ^ k * (1 + (S.eigval i) ^ k) :=
            le_mul_of_one_le_right h2k_nn (by linarith [pow_nonneg hlam k])
    · calc (1 + S.eigval i) ^ k ≤ (2 * S.eigval i) ^ k :=
            pow_le_pow_left₀ hpos.le (by linarith) k
        _ = (2 : ℝ) ^ k * (S.eigval i) ^ k := mul_pow 2 (S.eigval i) k
        _ ≤ (2 : ℝ) ^ k * (1 + (S.eigval i) ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith) h2k_nn
  have h1 := hB0 i; simp only [pow_zero, one_mul] at h1
  have h2 := hBk i; rw [abs_mul, abs_of_nonneg (pow_nonneg hlam k)] at h2
  have hmul : |S.basis.repr h i| * (1 + S.eigval i) ^ k ≤ (2 : ℝ) ^ k * (B0 + Bk) := by
    rw [mul_comm]
    calc (1 + S.eigval i) ^ k * |S.basis.repr h i|
        ≤ (2 : ℝ) ^ k * (1 + (S.eigval i) ^ k) * |S.basis.repr h i| :=
          mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ = (2 : ℝ) ^ k * (|S.basis.repr h i| + (S.eigval i) ^ k * |S.basis.repr h i|) := by ring
      _ ≤ (2 : ℝ) ^ k * (B0 + Bk) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h2k_nn
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos k)]
  exact hmul

/-- For a smooth compactly supported datum `f ∈ C_c^∞(Ω)`, the spectral Neumann heat semigroup
extends continuously to `closure Ω × [0, ∞)` with initial value `f` on `closure Ω`. -/
theorem continuousOn_neumannHeatSemigroup_of_tsupport_subset (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : tsupport f ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hh : (h : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t ↦ if t ≤ 0 then f x else neumannHeatSemigroup S h t x
    ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Ici (0 : ℝ)) := by
  intro u
  set k : ℕ := S.polyBoundDeg 0 + S.traceOrder
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨Ck, hCk_nn, hrepr_bd⟩ := exists_fourier_decay_of_tsupport_subset S hρ_cd hρ_pos hρ_zero
    hρ_norm hf_cd hf_supp hh k
  -- Define the globally continuous series `w (x, t) = ∑' i, exp (-λ_i max t 0) c_i φ_i x`.
  let c : S.idx → ℝ := fun i ↦ S.basis.repr h i
  let F : S.idx → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun i z ↦
    Real.exp (-(S.eigval i) * max z.2 0) * c i * S.eigfun i z.1
  let bound : S.idx → ℝ := fun i ↦ (Ck * S.polyBoundC 0) * (1 + S.eigval i)⁻¹ ^ S.traceOrder
  have hbound_sum : Summable bound := S.summable_inv_pow.mul_left _
  have hF_le : ∀ i z, ‖F i z‖ ≤ bound i := fun i z ↦ by
    dsimp only [F, bound, c]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(S.eigval i) * max z.2 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [S.eigval_nonneg i, le_max_right z.2 0])
    have h1 : |S.basis.repr h i| ≤ Ck * (1 + S.eigval i)⁻¹ ^ k := hrepr_bd i
    have h2 : |S.eigfun i z.1| ≤ S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0 := by
      have hraw := S.eigfun_iteratedFDeriv_le 0 i z.1
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hraw
    have hlam : 0 < 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    have hC0 := S.polyBoundC_nonneg 0
    have hsimp : (1 + S.eigval i)⁻¹ ^ k * (1 + S.eigval i) ^ S.polyBoundDeg 0 =
        (1 + S.eigval i)⁻¹ ^ S.traceOrder := by
      dsimp only [k]; rw [pow_add, inv_pow, inv_pow]
      field_simp [hlam.ne']
    have hm1 : Real.exp (-(S.eigval i) * max z.2 0) * |S.basis.repr h i| ≤
        Ck * (1 + S.eigval i)⁻¹ ^ k :=
      (mul_le_of_le_one_left (abs_nonneg _) hexp).trans h1
    have hm2 := mul_le_mul hm1 h2 (abs_nonneg _)
      (mul_nonneg hCk_nn (pow_nonneg (inv_nonneg.mpr hlam.le) _))
    calc Real.exp (-(S.eigval i) * max z.2 0) * |S.basis.repr h i| * |S.eigfun i z.1|
        ≤ (Ck * (1 + S.eigval i)⁻¹ ^ k) *
            (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) := hm2
      _ = (Ck * S.polyBoundC 0) *
            ((1 + S.eigval i)⁻¹ ^ k * (1 + S.eigval i) ^ S.polyBoundDeg 0) := by ring
      _ = (Ck * S.polyBoundC 0) * (1 + S.eigval i)⁻¹ ^ S.traceOrder := by rw [hsimp]
  have hw_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ∑' i : S.idx, F i z) :=
    continuous_tsum (fun i ↦
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_snd.max continuous_const))).mul continuous_const).mul
      ((S.eigfun_contDiff i).continuous.comp continuous_fst)) hbound_sum hF_le
  -- Show `w (x, 0) = f x` for all `x ∈ closure Ω` via `L²` convergence as `t → 0⁺`.
  have hw0_eq : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (∑' i : S.idx, F i (x, 0)) = f x := by
    let w0 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑' i : S.idx, F i (x, 0)
    have hw0_cont : Continuous w0 := hw_cont.comp (continuous_id.prodMk continuous_const)
    have hw0_mem : MemLp w0 2 (volume.restrict (Ω : Set _)) := by
      obtain ⟨M, hM⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
        hw0_cont.continuousOn
      exact MemLp.of_bound hw0_cont.aestronglyMeasurable M
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hM x (subset_closure hx))
    have htend_w : Tendsto (fun t : ℝ ↦ neumannHeatOpL2 S t h)
        (𝓝[>] (0 : ℝ)) (𝓝 (hw0_mem.toLp w0)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdom : Tendsto (fun t : ℝ ↦ ∫ x in (Ω : Set _),
          (neumannHeatSemigroup S h t x - w0 x) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        let Bsum : ℝ := ∑' i : S.idx, bound i
        have hBsum_nn : 0 ≤ Bsum := tsum_nonneg fun i ↦ by
          have := S.polyBoundC_nonneg 0; have := S.eigval_nonneg i; positivity
        have hlim : Tendsto (fun t : ℝ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              (neumannHeatSemigroup S h t x - w0 x) ^ 2)
            (𝓝[>] (0 : ℝ))
            (𝓝 (∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ))) :=
          tendsto_integral_filter_of_dominated_convergence
            (μ := volume.restrict (Ω : Set _))
            (F := fun t x ↦ (neumannHeatSemigroup S h t x - w0 x) ^ 2)
            (f := fun _ ↦ (0 : ℝ))
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ (2 * Bsum) ^ 2)
            (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              exact (((contDiff_neumannHeatSemigroup_space S h (Set.mem_Ioi.mp ht)).continuous.sub
                hw0_cont).pow 2).aestronglyMeasurable)
            (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              refine ae_of_all _ fun x ↦ ?_
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 : |neumannHeatSemigroup S h t x| ≤ Bsum := by
                have heq : neumannHeatSemigroup S h t x = ∑' i, F i (x, t) := by
                  rw [neumannHeatSemigroup_eq_tsum]; congr 1; funext i
                  simp [F, c, max_eq_left (Set.mem_Ioi.mp ht).le]
                rw [heq]
                have hs := Summable.of_norm_bounded hbound_sum (fun i ↦ hF_le i (x, t))
                calc |∑' i, F i (x, t)| ≤ ∑' i, ‖F i (x, t)‖ := norm_tsum_le_tsum_norm hs.norm
                  _ ≤ ∑' i, bound i :=
                    Summable.tsum_le_tsum (fun i ↦ hF_le i (x, t)) hs.norm hbound_sum
              have h2 : |w0 x| ≤ Bsum := by
                have hs := Summable.of_norm_bounded hbound_sum (fun i ↦ hF_le i (x, 0))
                calc |w0 x| ≤ ∑' i, ‖F i (x, 0)‖ := norm_tsum_le_tsum_norm hs.norm
                  _ ≤ ∑' i, bound i :=
                    Summable.tsum_le_tsum (fun i ↦ hF_le i (x, 0)) hs.norm hbound_sum
              have h3 : |neumannHeatSemigroup S h t x - w0 x| ≤ 2 * Bsum := by
                calc |neumannHeatSemigroup S h t x - w0 x|
                    ≤ |neumannHeatSemigroup S h t x| + |w0 x| := abs_sub _ _
                  _ ≤ Bsum + Bsum := add_le_add h1 h2
                  _ = 2 * Bsum := by ring
              nlinarith [sq_abs (neumannHeatSemigroup S h t x - w0 x),
                abs_nonneg (neumannHeatSemigroup S h t x - w0 x)])
            (integrable_const _)
            (ae_of_all _ fun x ↦ by
              have hct : Tendsto (fun t : ℝ ↦ (∑' i, F i (x, t) - w0 x) ^ 2)
                  (𝓝[>] (0 : ℝ)) (𝓝 0) := by
                have h1 : Continuous (fun t : ℝ ↦ (∑' i, F i (x, t) - w0 x) ^ 2) :=
                  ((hw_cont.comp (continuous_const.prodMk continuous_id)).sub
                    continuous_const).pow 2
                simpa [w0] using (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left
                  nhdsWithin_le_nhds
              refine hct.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t ht
              have heq : neumannHeatSemigroup S h t x = ∑' i, F i (x, t) := by
                rw [neumannHeatSemigroup_eq_tsum]; congr 1; funext i
                simp [F, c, max_eq_left (Set.mem_Ioi.mp ht).le]
              rw [heq])
        simpa using hlim
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdom
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      dsimp only [Function.comp_apply]
      have hsq : ‖neumannHeatOpL2 S t h - hw0_mem.toLp w0‖ ^ 2 =
          ∫ x in (Ω : Set _), (neumannHeatSemigroup S h t x - w0 x) ^ 2 := by
        have hin : ⟪neumannHeatOpL2 S t h - hw0_mem.toLp w0,
            neumannHeatOpL2 S t h - hw0_mem.toLp w0⟫_ℝ =
            ∫ x in (Ω : Set _), ⟪(neumannHeatOpL2 S t h - hw0_mem.toLp w0) x,
              (neumannHeatOpL2 S t h - hw0_mem.toLp w0) x⟫_ℝ := L2.inner_def _ _
        rw [real_inner_self_eq_norm_sq] at hin
        rw [hin]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (neumannHeatOpL2 S t h) (hw0_mem.toLp w0),
          neumannHeatOpL2_ae_eq_semigroup S h (Set.mem_Ioi.mp ht), hw0_mem.coeFn_toLp]
          with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]; simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have htend_h : Tendsto (fun t : ℝ ↦ neumannHeatOpL2 S t h) (𝓝[>] (0 : ℝ)) (𝓝 h) :=
      (tendsto_neumannHeatOpL2_zero S h).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hL2_eq : hw0_mem.toLp w0 = h := tendsto_nhds_unique htend_w htend_h
    have hae_eq : w0 =ᵐ[volume.restrict (Ω : Set _)] f :=
      (hw0_mem.coeFn_toLp.symm.trans (by rw [hL2_eq])).trans hh
    have hΩ_eq : EqOn w0 f (Ω : Set _) := fun x hx ↦ by
      by_contra hne
      have hopen : IsOpen ((Ω : Set _) ∩ {y | w0 y ≠ f y}) :=
        Ω.isOpen.inter (isOpen_ne_fun hw0_cont hf_cd.continuous)
      have hpos : 0 < volume ((Ω : Set _) ∩ {y | w0 y ≠ f y}) :=
        hopen.measure_pos volume ⟨x, hx, hne⟩
      have hzero : volume ((Ω : Set _) ∩ {y | w0 y ≠ f y}) = 0 := by
        have h1 : (volume.restrict (Ω : Set _)) {y | w0 y ≠ f y} = 0 := ae_iff.mp hae_eq
        rwa [Measure.restrict_apply' Ω.isOpen.measurableSet, inter_comm] at h1
      exact hpos.ne' hzero
    exact closure_minimal hΩ_eq (isClosed_eq hw0_cont hf_cd.continuous)
  refine hw_cont.continuousOn.congr fun z hz ↦ ?_
  rcases z with ⟨x, t⟩
  rcases mem_prod.mp hz with ⟨hx, ht⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with h0 | hpos
  · subst h0
    simp only [Function.uncurry_apply_pair, u, le_refl, ↓reduceIte]
    exact (hw0_eq x hx).symm
  · simp only [Function.uncurry_apply_pair, u, not_le.mpr hpos, ↓reduceIte]
    rw [neumannHeatSemigroup_eq_tsum]
    congr 1; funext i
    simp [F, c, max_eq_left hpos.le]

/-- **Heat kernel nonnegativity.** On any smooth connected domain `Ω ⊆ ℝⁿ` (`n ≥ 2`),
`0 ≤ neumannHeatKernel S t x y` for all `t > 0` and `x, y ∈ closure Ω`. -/
theorem neumannHeatKernel_nonneg (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {t : ℝ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set _))
    (hy : y ∈ closure (Ω : Set _)) :
    0 ≤ neumannHeatKernel S t x y := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  -- First prove nonnegativity for `y ∈ Ω`, then extend to `closure Ω` by continuity.
  have hΩ_nn : ∀ y₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ neumannHeatKernel S t x y₀ := by
    intro y₀ hy₀
    by_contra hneg
    push Not at hneg
    have hcont_y : Continuous (fun z ↦ neumannHeatKernel S t x z) := by
      have hrew : (fun z ↦ neumannHeatKernel S t x z) = fun z ↦ neumannHeatKernel S t z x :=
        funext fun z ↦ neumannHeatKernel_symm S t x z
      rw [hrew]
      exact (contDiff_neumannHeatKernel_left S ht x).continuous
    have hopen : IsOpen ((Ω : Set _) ∩ {z | neumannHeatKernel S t x z < 0}) :=
      Ω.isOpen.inter (isOpen_Iio.preimage hcont_y)
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hy₀, hneg⟩
    let χ : ContDiffBump y₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
    have hχ_cd : ContDiff ℝ ∞ χ := χ.contDiff
    have hχ_supp : tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ (Ω : Set _) := by
      rw [χ.tsupport_eq]
      exact (Metric.closedBall_subset_ball (show χ.rOut < r by dsimp [χ]; linarith)).trans
        (hr_sub.trans inter_subset_left)
    have hχ_mem : MemLp (χ : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict (Ω : Set _)) :=
      MemLp.of_bound hχ_cd.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]; exact χ.le_one)
    let hχ := hχ_mem.toLp (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    -- Nonnegativity of `neumannHeatSemigroup S hχ t x` by the parabolic minimum principle.
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun z s ↦ if s ≤ 0 then χ z else neumannHeatSemigroup S hχ s z
    have hu_cont : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc (0 : ℝ) t) :=
      (continuousOn_neumannHeatSemigroup_of_tsupport_subset S hρ_cd hρ_pos hρ_zero hρ_norm
        hχ_cd hχ_supp hχ_mem.coeFn_toLp).mono (prod_mono Subset.rfl Icc_subset_Ici_self)
    have hu_nn : 0 ≤ u x t := by
      refine parabolic_neumann_min_principle hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero hρ_neg
        hρ_norm ht hu_cont ?_ ?_ ?_ ?_ ?_ ?_ x hx t ⟨ht.le, le_rfl⟩
      · intro z _ s hs
        have hev : u z =ᶠ[𝓝 s] fun r ↦ neumannHeatSemigroup S hχ r z := by
          filter_upwards [isOpen_Ioi.mem_nhds hs.1] with r hr
          simp [u, not_le.mpr hr]
        exact ((hasDerivAt_neumannHeatSemigroup S hχ hs.1 z).congr_of_eventuallyEq
          hev).differentiableAt
      · intro s hs z _
        have hfn : (fun y ↦ u y s) = neumannHeatSemigroup S hχ s :=
          funext fun y ↦ by simp [u, not_le.mpr hs.1]
        rw [hfn]
        exact (contDiff_neumannHeatSemigroup_space S hχ hs.1).contDiffAt.of_le (by simp)
      · intro s hs z _
        have hfn : (fun y ↦ u y s) = neumannHeatSemigroup S hχ s :=
          funext fun y ↦ by simp [u, not_le.mpr hs.1]
        rw [hfn]
        exact (contDiff_neumannHeatSemigroup_space S hχ hs.1).differentiable (by simp) z
      · intro z hz s hs
        have hfn : (fun y ↦ u y s) = neumannHeatSemigroup S hχ s :=
          funext fun y ↦ by simp [u, not_le.mpr hs.1]
        have hev : u z =ᶠ[𝓝 s] fun r ↦ neumannHeatSemigroup S hχ r z := by
          filter_upwards [isOpen_Ioi.mem_nhds hs.1] with r hr
          simp [u, not_le.mpr hr]
        rw [hfn, hev.deriv_eq,
          deriv_neumannHeatSemigroup_eq_laplacian S hχ hs.1 (subset_closure hz)]
      · intro z hz s hs
        have hfn : (fun y ↦ u y s) = neumannHeatSemigroup S hχ s :=
          funext fun y ↦ by simp [u, not_le.mpr hs.1]
        rw [hfn, neumann_neumannHeatSemigroup S hχ hs.1 hz]
      · intro z _; simp [u, χ.nonneg]
    have hsemi_nn : 0 ≤ neumannHeatSemigroup S hχ t x := by
      simpa [u, not_le.mpr ht] using hu_nn
    -- On the other hand, `∫_Ω p(t, x, z) * χ z < 0`.
    have hint_eq : neumannHeatSemigroup S hχ t x =
        ∫ z in (Ω : Set _), neumannHeatKernel S t x z * χ z := by
      rw [neumannHeatSemigroup_eq_integral S hχ ht x]
      refine integral_congr_ae ?_
      filter_upwards [hχ_mem.coeFn_toLp] with z hz
      rw [hz]
    have hint_neg : ∫ z in (Ω : Set _), neumannHeatKernel S t x z * χ z < 0 := by
      have hle0 : ∀ z ∈ (Ω : Set _), neumannHeatKernel S t x z * χ z ≤ 0 := fun z _ ↦ by
        by_cases hzm : z ∈ Metric.ball y₀ (r / 2)
        · exact mul_nonpos_of_nonpos_of_nonneg
            (hr_sub (Metric.ball_subset_ball (by linarith) hzm)).2.le χ.nonneg
        · have h0 : χ z = 0 := by
            by_contra hne
            have hmem : z ∈ Function.support χ := hne
            rw [χ.support_eq] at hmem
            exact hzm hmem
          rw [h0, mul_zero]
      -- On `closedBall y₀ (r / 3)`, `χ = 1` and `p(t, x, ·) < 0`, so bounded above by `-c < 0`.
      have hcb_sub :
          Metric.closedBall y₀ (r / 3) ⊆ (Ω : Set _) ∩ {z | neumannHeatKernel S t x z < 0} :=
        (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
      obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall y₀ (r / 3)).exists_isMaxOn
        (Metric.nonempty_closedBall.mpr (by positivity)) hcont_y.continuousOn
      set c := -neumannHeatKernel S t x z₁
      have hc_pos : 0 < c := neg_pos.mpr (hcb_sub hz₁).2
      have hprod_int : IntegrableOn (fun z ↦ neumannHeatKernel S t x z * χ z) (Ω : Set _) volume :=
        ((hcont_y.mul hχ_cd.continuous).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hind_int : IntegrableOn (Set.indicator (Metric.ball y₀ (r / 3)) (fun _ ↦ -c))
          (Ω : Set _) volume :=
        (integrable_const (-c)).indicator Metric.isOpen_ball.measurableSet
      have hmono : ∫ z in (Ω : Set _), neumannHeatKernel S t x z * χ z ≤
          ∫ z in (Ω : Set _), Set.indicator (Metric.ball y₀ (r / 3)) (fun _ ↦ -c) z := by
        refine setIntegral_mono_on hprod_int hind_int Ω.isOpen.measurableSet fun z hz ↦ ?_
        by_cases hzb : z ∈ Metric.ball y₀ (r / 3)
        · rw [Set.indicator_of_mem hzb, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hzb),
            mul_one]
          have hle_z1 : neumannHeatKernel S t x z ≤ neumannHeatKernel S t x z₁ :=
            isMaxOn_iff.mp hmax z (Metric.ball_subset_closedBall hzb)
          linarith
        · rw [Set.indicator_of_notMem hzb]
          exact hle0 z hz
      have hball_sub : Metric.ball y₀ (r / 3) ⊆ (Ω : Set _) :=
        Metric.ball_subset_closedBall.trans (hcb_sub.trans inter_subset_left)
      have hind_val : ∫ z in (Ω : Set _), Set.indicator (Metric.ball y₀ (r / 3)) (fun _ ↦ -c) z =
          -c * volume.real (Metric.ball y₀ (r / 3)) := by
        rw [setIntegral_indicator Metric.isOpen_ball.measurableSet,
          inter_eq_right.mpr hball_sub, setIntegral_const, smul_eq_mul, mul_comm]
      have hvol_pos : 0 < volume.real (Metric.ball y₀ (r / 3)) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ (by positivity)).ne'
          measure_ball_lt_top.ne
      linarith [mul_pos hc_pos hvol_pos]
    linarith
  have hcont_y : Continuous (fun z ↦ neumannHeatKernel S t x z) := by
    have hrew : (fun z ↦ neumannHeatKernel S t x z) = fun z ↦ neumannHeatKernel S t z x :=
      funext fun z ↦ neumannHeatKernel_symm S t x z
    rw [hrew]
    exact (contDiff_neumannHeatKernel_left S ht x).continuous
  exact closure_minimal (fun y₀ hy₀ ↦ hΩ_nn y₀ hy₀) (isClosed_le continuous_const hcont_y) hy

/-- Since `p(t, x, y) ≥ 0` and `∫_Ω p(t, x, y) dy = 1`, we have `∫_Ω |p(t, x, y)| dy = 1`. -/
theorem integral_abs_neumannHeatKernel_eq_one (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set _)) :
    ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), |neumannHeatKernel S t x y| = 1 := by
  have heq : ∫ y in (Ω : Set _), |neumannHeatKernel S t x y| =
      ∫ y in (Ω : Set _), neumannHeatKernel S t x y :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦
      abs_of_nonneg (neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm ht hx
        (subset_closure hy))
  rw [heq, integral_neumannHeatKernel_eq_one S ht hx]

/-- Positivity preservation of the Neumann heat semigroup on `L²(Ω)`. -/
theorem neumannHeatSemigroup_nonneg (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hh : ∀ᵐ y ∂(volume.restrict (Ω : Set _)), 0 ≤ h y)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set _)) :
    0 ≤ neumannHeatSemigroup S h t x := by
  rw [neumannHeatSemigroup_eq_integral S h ht x]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hh] with y hy hhy
  exact mul_nonneg
    (neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm ht hx (subset_closure hy)) hhy

/-- **`L^∞` contractivity of the Neumann heat semigroup.** If `|h| ≤ M` a.e. on `Ω`, then
`|neumannHeatSemigroup S h t x| ≤ M` for every `t > 0` and `x ∈ closure Ω`. -/
theorem abs_neumannHeatSemigroup_le_of_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {M : ℝ} (hh : ∀ᵐ y ∂(volume.restrict (Ω : Set _)), |h y| ≤ M)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set _)) :
    |neumannHeatSemigroup S h t x| ≤ M := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  rw [neumannHeatSemigroup_eq_integral S h ht x]
  have hcont_y : Continuous (fun y ↦ neumannHeatKernel S t x y) := by
    have hrew : (fun y ↦ neumannHeatKernel S t x y) = fun y ↦ neumannHeatKernel S t y x :=
      funext fun y ↦ neumannHeatKernel_symm S t x y
    rw [hrew]
    exact (contDiff_neumannHeatKernel_left S ht x).continuous
  have hp_int : Integrable (fun y ↦ neumannHeatKernel S t x y) (volume.restrict (Ω : Set _)) :=
    (hcont_y.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
      subset_closure
  have hprod_int : Integrable (fun y ↦ neumannHeatKernel S t x y * h y)
      (volume.restrict (Ω : Set _)) := by
    obtain ⟨Mp, hMp⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hcont_y.continuousOn
    have hL1 : Integrable (h : EuclideanSpace ℝ (Fin n) → ℝ) (volume.restrict (Ω : Set _)) :=
      (Lp.memLp h).integrable one_le_two
    refine hL1.norm.const_mul Mp |>.mono'
      (hp_int.aestronglyMeasurable.mul hL1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMp y (subset_closure hy)) (norm_nonneg _)
  calc |∫ y in (Ω : Set _), neumannHeatKernel S t x y * h y|
      ≤ ∫ y in (Ω : Set _), |neumannHeatKernel S t x y * h y| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y ↦ neumannHeatKernel S t x y * h y)
    _ ≤ ∫ y in (Ω : Set _), neumannHeatKernel S t x y * M := by
        refine integral_mono_ae hprod_int.norm (hp_int.mul_const M) ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hh] with y hy hhy
        have hp_nn := neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm ht hx
          (subset_closure hy)
        rw [abs_mul, abs_of_nonneg hp_nn]
        exact mul_le_mul_of_nonneg_left hhy hp_nn
    _ = (∫ y in (Ω : Set _), neumannHeatKernel S t x y) * M := integral_mul_const _ _
    _ = M := by rw [integral_neumannHeatKernel_eq_one S ht hx, one_mul]

end KernelNonnegativity

end TauCeti.PDE
end
end
