module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.GalerkinSystem

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Compactness and Limit Extraction for Navier–Stokes Galerkin Approximations

This module develops the compactness and convergence machinery used to pass from the
finite-dimensional Galerkin approximations constructed in `GalerkinSystem` to a Leray–Hopf weak
solution on $\mathbb{R}^3 \times (0, T)$:

1. **Hilbert-space weak sequential compactness** (`exists_weak_limit_of_norm_le_of_tendsto_inner`):
   any norm-bounded sequence in a real Hilbert space whose inner products against all elements of
   the sequence converge along a subsequence admits a weak limit in the entire Hilbert space.
2. **Spatial mollifier $L^2$ error estimate** (`exists_mollifier_l2_error_bound`): for every
   $\delta > 0$, there exists a nonnegative smooth radial mollifier $\rho_\delta \in C_c^\infty$
   supported in $\overline{B_\delta(0)}$ with unit integral such that every $f \in C_c^\infty$
   satisfies $\|f - \rho_\delta * f\|_{L^2}^2 \le \delta^2 \|\nabla f\|_{L^2}^2$.
3. **Galerkin subsequence extraction** (`exists_galerkin_subseq`): extracts a single diagonal
   subsequence $\varphi$ along which all Galerkin modes converge uniformly on $[0, T]$ to
   continuous limits $c_{\lim, k}$ with $c_{\lim, k}(0) = \langle u_0, e_k \rangle_{L^2}$ and the
   spatial velocity gradients converge weakly in $L^2(\mathbb{R}^3 \times (0, T))$ to $G$.

## Main declarations

* `IncompressibleNavierStokes.exists_mollifier_l2_error_bound`
* `IncompressibleNavierStokes.exists_l2_series_limit`
* `IncompressibleNavierStokes.tendstoUniformlyOn_inner_of_modes`
* `IncompressibleNavierStokes.exists_galerkin_subseq`
-/

@[expose] public section

open MeasureTheory Set Filter Topology EuclideanSpace
open scoped ContDiff RealInnerProductSpace Gradient ENNReal Pointwise

namespace IncompressibleNavierStokes

/-! ### 1. Hilbert-space weak sequential compactness -/

/-- Any norm-bounded sequence in a real Hilbert space whose inner products against its own terms
converge along a subsequence converges weakly to a limit in the Hilbert space. -/
private lemma exists_weak_limit_of_norm_le_of_tendsto_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℕ → H} {M : ℝ} (hM : 0 ≤ M) (hx_bdd : ∀ n, ‖x n‖ ≤ M)
    {φ : ℕ → ℕ}
    (hconv : ∀ n, ∃ l : ℝ, Tendsto (fun r ↦ ⟪x (φ r), x n⟫) atTop (𝓝 l)) :
    ∃ x_lim : H,
      ∀ h : H, Tendsto (fun r ↦ ⟪x (φ r), h⟫) atTop (𝓝 ⟪x_lim, h⟫) := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  let V : Submodule ℝ H := S.topologicalClosure
  have : CompleteSpace V := S.isClosed_topologicalClosure.completeSpace_coe
  have hS_cauchy : ∀ w ∈ S, CauchySeq (fun r ↦ ⟪x (φ r), w⟫) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨n, rfl⟩
      obtain ⟨l, hl⟩ := hconv n
      exact hl.cauchySeq
    · simpa using cauchySeq_const (0 : ℝ)
    · intro u v _ _ hu hv
      have heq : (fun r ↦ ⟪x (φ r), u + v⟫) =
          (fun r ↦ ⟪x (φ r), u⟫) + fun r ↦ ⟪x (φ r), v⟫ :=
        funext fun r ↦ inner_add_right _ _ _
      rw [heq]
      exact hu.add hv
    · intro a u _ hu
      have heq : (fun r ↦ ⟪x (φ r), a • u⟫) =
          (fun t : ℝ ↦ a • t) ∘ fun r ↦ ⟪x (φ r), u⟫ :=
        funext fun r ↦ real_inner_smul_right _ _ _
      rw [heq]
      exact (uniformContinuous_const_smul a).comp_cauchySeq hu
  have hV_cauchy : ∀ w ∈ V, CauchySeq (fun r ↦ ⟪x (φ r), w⟫) := by
    intro w hw
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ_pos : 0 < ε / (3 * (M + 1)) := div_pos hε (by positivity)
    obtain ⟨w', hw'S, hw'_dist⟩ := Metric.mem_closure_iff.mp hw (ε / (3 * (M + 1))) hδ_pos
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hS_cauchy w' hw'S) (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : ∀ k, |⟪x (φ k), w⟫ - ⟪x (φ k), w'⟫| ≤ M * dist w w' := fun k ↦ by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hx_bdd (φ k)) (by rw [dist_eq_norm]) (norm_nonneg _) hM)
    have hM_bound : M * dist w w' < ε / 3 := by
      have h1 : M * dist w w' ≤ M * (ε / (3 * (M + 1))) :=
        mul_le_mul_of_nonneg_left hw'_dist.le hM
      have h2 : M * (ε / (3 * (M + 1))) < ε / 3 := by
        have hpos : 0 < 3 * (M + 1) := by positivity
        rw [mul_div_assoc', div_lt_div_iff₀ hpos three_pos]
        nlinarith
      exact h1.trans_lt h2
    have hmid : |⟪x (φ m), w'⟫ - ⟪x (φ n), w'⟫| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    rw [Real.dist_eq]
    have htri : ⟪x (φ m), w⟫ - ⟪x (φ n), w⟫ =
        (⟪x (φ m), w⟫ - ⟪x (φ m), w'⟫) + (⟪x (φ m), w'⟫ - ⟪x (φ n), w'⟫) -
          (⟪x (φ n), w⟫ - ⟪x (φ n), w'⟫) := by ring
    rw [htri]
    have hle1 := abs_sub
      ((⟪x (φ m), w⟫ - ⟪x (φ m), w'⟫) + (⟪x (φ m), w'⟫ - ⟪x (φ n), w'⟫))
      (⟪x (φ n), w⟫ - ⟪x (φ n), w'⟫)
    have hle2 := abs_add_le
      (⟪x (φ m), w⟫ - ⟪x (φ m), w'⟫) (⟪x (φ m), w'⟫ - ⟪x (φ n), w'⟫)
    linarith [hdiff m, hdiff n, hM_bound, hmid]
  have hall_conv :
      ∀ h : H, ∃ l : ℝ, Tendsto (fun r ↦ ⟪x (φ r), h⟫) atTop (𝓝 l) := by
    intro h
    have hproj_eq : ∀ r, ⟪x (φ r), h⟫ = ⟪x (φ r), V.starProjection h⟫ := fun r ↦ by
      have hmem : x (φ r) ∈ V :=
        S.le_topologicalClosure (Submodule.subset_span ⟨φ r, rfl⟩)
      have horth : ⟪h - V.starProjection h, x (φ r)⟫ = 0 :=
        V.starProjection_inner_eq_zero h (x (φ r)) hmem
      rw [real_inner_comm] at horth
      rw [inner_sub_right] at horth
      linarith
    simp_rw [hproj_eq]
    exact cauchySeq_tendsto_of_complete
      (hV_cauchy (V.starProjection h) (V.starProjection_apply_mem h))
  let Lfun : H → ℝ := fun h ↦ limUnder atTop (fun r ↦ ⟪x (φ r), h⟫)
  have hL_tendsto :
      ∀ h : H, Tendsto (fun r ↦ ⟪x (φ r), h⟫) atTop (𝓝 (Lfun h)) := fun h ↦ by
    obtain ⟨l, hl⟩ := hall_conv h
    have heq : Lfun h = l := hl.limUnder_eq
    rwa [heq]
  have hL_add : ∀ h₁ h₂ : H, Lfun (h₁ + h₂) = Lfun h₁ + Lfun h₂ :=
    fun h₁ h₂ ↦ by
    have h1 := hL_tendsto (h₁ + h₂)
    have h2 :
        Tendsto (fun r ↦ ⟪x (φ r), h₁ + h₂⟫) atTop (𝓝 (Lfun h₁ + Lfun h₂)) := by
      simpa only [inner_add_right] using (hL_tendsto h₁).add (hL_tendsto h₂)
    exact tendsto_nhds_unique h1 h2
  have hL_smul : ∀ (a : ℝ) (h : H), Lfun (a • h) = a * Lfun h := fun a h ↦ by
    have h1 := hL_tendsto (a • h)
    have h2 : Tendsto (fun r ↦ ⟪x (φ r), a • h⟫) atTop (𝓝 (a * Lfun h)) := by
      simpa only [real_inner_smul_right] using (hL_tendsto h).const_mul a
    exact tendsto_nhds_unique h1 h2
  have hL_bdd : ∀ h : H, ‖Lfun h‖ ≤ M * ‖h‖ := fun h ↦ by
    refine le_of_tendsto (hL_tendsto h).norm (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hx_bdd (φ r)) (norm_nonneg h))
  let L : H →L[ℝ] ℝ :=
    LinearMap.mkContinuous ⟨⟨Lfun, hL_add⟩, hL_smul⟩ M hL_bdd
  refine ⟨(InnerProductSpace.toDual ℝ H).symm L, fun h ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hL_tendsto h

/-! ### 2. Spatial mollifier $L^2$ error estimate -/

/-- Weighted Jensen inequality for a nonnegative integrable weight of integral `1`. -/
private lemma sq_integral_mul_le_integral_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w h : α → ℝ} (hw_int : Integrable w μ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_one : ∫ x, w x ∂μ = 1)
    (hwh : Integrable (fun x ↦ w x * h x) μ) (hwh2 : Integrable (fun x ↦ w x * h x ^ 2) μ) :
    (∫ x, w x * h x ∂μ) ^ 2 ≤ ∫ x, w x * h x ^ 2 ∂μ := by
  let c : ℝ := ∫ x, w x * h x ∂μ
  have hnn : 0 ≤ ∫ x, w x * (h x - c) ^ 2 ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hw_nn x) (sq_nonneg _)
  have hexp : ∀ x, w x * (h x - c) ^ 2 =
      w x * h x ^ 2 - (2 * c) * (w x * h x) + c ^ 2 * w x := fun x ↦ by ring
  simp_rw [hexp] at hnn
  have h12 : Integrable (fun x ↦ w x * h x ^ 2 - (2 * c) * (w x * h x)) μ :=
    hwh2.sub (hwh.const_mul _)
  rw [integral_add h12 (hw_int.const_mul _), integral_sub hwh2 (hwh.const_mul _),
    integral_const_mul, integral_const_mul, hw_one] at hnn
  have hc : ∫ x, w x * h x ∂μ = c := rfl
  rw [hc] at hnn
  linarith

/-- Scalar $L^2$ translation bound:
$\int_{\mathbb{R}^3} (f(x) - f(x - y))^2 \, dx \le \|y\|^2 \int \|\nabla f(x)\|^2 \, dx$
for every $f \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$ and $y \in \mathbb{R}^3$. -/
private lemma integral_sq_sub_translate_le {f : Vec3 → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_cs : HasCompactSupport f) (y : Vec3) :
    ∫ x, (f x - f (x - y)) ^ 2 ≤ ‖y‖ ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 := by
  -- Pointwise FTC along the segment `τ ↦ x - τ • y`.
  have hpt : ∀ x : Vec3, (f x - f (x - y)) ^ 2 ≤
      ‖y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, ‖∇ f (x - τ • y)‖ ^ 2 := by
    intro x
    have hderiv : ∀ τ : ℝ,
        HasDerivAt (fun s ↦ f (x - s • y)) (-⟪∇ f (x - τ • y), y⟫) τ := by
      intro τ
      have hline : HasDerivAt (fun s : ℝ ↦ x - s • y) (-y) τ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) τ :=
          (hasDerivAt_id τ).smul_const y
        simpa [one_smul] using h1.const_sub x
      have hf_at : HasFDerivAt f (fderiv ℝ f (x - τ • y)) (x - τ • y) :=
        (hf_cd.differentiable (by simp) (x - τ • y)).hasFDerivAt
      have hcomp := hf_at.comp_hasDerivAt τ hline
      have heval : fderiv ℝ f (x - τ • y) (-y) = -⟪∇ f (x - τ • y), y⟫ := by
        have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
          (y := fderiv ℝ f (x - τ • y)) (x := -y)
        rw [show ((InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f (x - τ • y))) =
          ∇ f (x - τ • y) from rfl] at h1
        rw [← h1, inner_neg_right]
      simpa only [Function.comp_def, heval] using hcomp
    have hg_cont : Continuous (fun τ : ℝ ↦ ⟪∇ f (x - τ • y), y⟫) :=
      ((hf_cd.gradient_right (m := ∞) (by simp)).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const))).inner continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv τ) (hg_cont.neg.intervalIntegrable 0 1)
    have hdiff : f x - f (x - y) = ∫ τ in (0 : ℝ)..1, ⟪∇ f (x - τ • y), y⟫ := by
      rw [one_smul, zero_smul, sub_zero, intervalIntegral.integral_neg] at hftc
      linarith
    rw [hdiff]
    have hIoc_eq :
        ∀ g : ℝ → ℝ, ∫ τ in (0 : ℝ)..1, g τ = ∫ τ in Set.Ioc (0 : ℝ) 1, g τ :=
      fun g ↦ intervalIntegral.integral_of_le zero_le_one
    rw [hIoc_eq, hIoc_eq]
    have hw_one : ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; ring
    have hjensen := sq_integral_mul_le_integral_mul_sq (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (w := fun _ ↦ (1 : ℝ)) (h := fun τ ↦ ⟪∇ f (x - τ • y), y⟫)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun _ ↦ zero_le_one) hw_one
      ((hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul 1)
      (((hg_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul 1)
    simp only [one_mul] at hjensen
    have hcs_int : ∫ τ in Set.Ioc (0 : ℝ) 1, ⟪∇ f (x - τ • y), y⟫ ^ 2 ≤
        ∫ τ in Set.Ioc (0 : ℝ) 1, ‖y‖ ^ 2 * ‖∇ f (x - τ • y)‖ ^ 2 := by
      have hgrad_tau : Continuous (fun τ : ℝ ↦ ‖y‖ ^ 2 * ‖∇ f (x - τ • y)‖ ^ 2) :=
        continuous_const.mul (((hf_cd.gradient_right (m := ∞) (by simp)).continuous.comp
          (continuous_const.sub (continuous_id.smul continuous_const))).norm.pow 2)
      refine setIntegral_mono_on
        ((hg_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hgrad_tau.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun τ _ ↦ ?_
      have h1 : |⟪∇ f (x - τ • y), y⟫| ≤ ‖∇ f (x - τ • y)‖ * ‖y‖ :=
        abs_real_inner_le_norm _ _
      have h2 : |⟪∇ f (x - τ • y), y⟫| ^ 2 ≤ (‖∇ f (x - τ • y)‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at h2
      linarith
    rw [integral_const_mul] at hcs_int
    exact hjensen.trans hcs_int
  -- Integrate the pointwise bound over `x : Vec3` and swap `x` and `τ`.
  have hgrad_cont : Continuous (fun x : Vec3 ↦ ‖∇ f x‖ ^ 2) :=
    ((hf_cd.gradient_right (m := ∞) (by simp)).continuous.norm).pow 2
  have hgrad_cs : HasCompactSupport (fun x : Vec3 ↦ ‖∇ f x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hf_cs fun x hx ↦ ?_
    by_contra hnot
    exact hx (by dsimp only; rw [TauCeti.gradient_of_notMem_tsupport hnot]; simp)
  let Ky : Set Vec3 := tsupport f + ((fun τ : ℝ ↦ τ • y) '' Set.Icc (0 : ℝ) 1)
  have hKy : IsCompact Ky :=
    IsCompact.add hf_cs (isCompact_Icc.image (continuous_id.smul continuous_const))
  have hG_cont : Continuous (fun z : Spacetime3 ↦ ‖∇ f (z.1 - z.2 • y)‖ ^ 2) :=
    hgrad_cont.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hG_int : IntegrableOn (fun z : Spacetime3 ↦ ‖∇ f (z.1 - z.2 • y)‖ ^ 2)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun z : Spacetime3 ↦ ‖∇ f (z.1 - z.2 • y)‖ ^ 2)
        (Ky ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
      (hG_cont.continuousOn.integrableOn_compact (hKy.prod isCompact_Icc)).mono_set
        (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
    have h2 : IntegrableOn (fun z : Spacetime3 ↦ ‖∇ f (z.1 - z.2 • y)‖ ^ 2)
        (Kyᶜ ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
      refine (integrableOn_zero (μ := volume) (s := Kyᶜ ×ˢ Set.Ioo (0 : ℝ) 1)).congr_fun ?_
        (hKy.isClosed.isOpen_compl.measurableSet.prod measurableSet_Ioo)
      intro z hz
      have hnot : z.1 - z.2 • y ∉ tsupport f := fun hm ↦
        hz.1 ⟨z.1 - z.2 • y, hm, z.2 • y, ⟨z.2, Ioo_subset_Icc_self hz.2, rfl⟩,
          sub_add_cancel _ _⟩
      symm
      dsimp only
      rw [TauCeti.gradient_of_notMem_tsupport hnot]; simp
    have hunion : (Set.univ : Set Vec3) ×ˢ Set.Ioo (0 : ℝ) 1 =
        (Ky ×ˢ Set.Ioo (0 : ℝ) 1) ∪ (Kyᶜ ×ˢ Set.Ioo (0 : ℝ) 1) := by
      ext ⟨x, τ⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [hunion]
    exact h1.union h2
  have hlhs_int : Integrable (fun x : Vec3 ↦ (f x - f (x - y)) ^ 2) volume := by
    have hcont : Continuous (fun x : Vec3 ↦ (f x - f (x - y)) ^ 2) :=
      (hf_cd.continuous.sub (hf_cd.continuous.comp (continuous_id.sub continuous_const))).pow 2
    have hcs : HasCompactSupport (fun x : Vec3 ↦ (f x - f (x - y)) ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (IsCompact.union hf_cs
          (IsCompact.image hf_cs (show Continuous (fun z : Vec3 ↦ z + y) from
            continuous_id.add continuous_const))) fun x hx ↦ ?_
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
      have h2 : f (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hnot.2 ⟨x - y, hm, sub_add_cancel x y⟩
      exact hx (by simp [h1, h2])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hprod_int : Integrable (fun z : Spacetime3 ↦ ‖∇ f (z.1 - z.2 • y)‖ ^ 2)
      (volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
    rw [IntegrableOn, hvol, ← Measure.prod_restrict, Measure.restrict_univ] at hG_int
    exact hG_int
  have hrhs_int : Integrable
      (fun x : Vec3 ↦ ∫ τ in (0 : ℝ)..1, ‖∇ f (x - τ • y)‖ ^ 2) volume := by
    have heq : (fun x : Vec3 ↦ ∫ τ in (0 : ℝ)..1, ‖∇ f (x - τ • y)‖ ^ 2) =
        fun x ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ‖∇ f (x - τ • y)‖ ^ 2 := by
      ext x; rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [heq]
    exact hprod_int.integral_prod_left
  have hswap : ∫ x : Vec3, ∫ τ in (0 : ℝ)..1, ‖∇ f (x - τ • y)‖ ^ 2 =
      ∫ x : Vec3, ‖∇ f x‖ ^ 2 := by
    have heq : (fun x : Vec3 ↦ ∫ τ in (0 : ℝ)..1, ‖∇ f (x - τ • y)‖ ^ 2) =
        fun x ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, ‖∇ f (x - τ • y)‖ ^ 2 := by
      ext x; rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [heq, integral_integral_swap hprod_int]
    have htrans : ∀ τ : ℝ,
        ∫ x : Vec3, ‖∇ f (x - τ • y)‖ ^ 2 = ∫ x : Vec3, ‖∇ f x‖ ^ 2 :=
      fun τ ↦ integral_sub_right_eq_self (fun x ↦ ‖∇ f x‖ ^ 2) (τ • y)
    simp_rw [htrans]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one]; ring
  calc ∫ x, (f x - f (x - y)) ^ 2
      ≤ ∫ x, ‖y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, ‖∇ f (x - τ • y)‖ ^ 2 :=
        integral_mono hlhs_int (hrhs_int.const_mul _) hpt
    _ = ‖y‖ ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 := by rw [integral_const_mul, hswap]

/-- For every $\delta > 0$, there exists a nonnegative smooth compactly supported radial mollifier
$\rho : \mathbb{R}^3 \to \mathbb{R}$ supported in $\overline{B_\delta(0)}$ with unit integral
such that every $f \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$ satisfies
$\int |f(x) - (\rho * f)(x)|^2 \, dx \le \delta^2 \int \|\nabla f(x)\|^2 \, dx$. -/
theorem exists_mollifier_l2_error_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : Vec3 → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∫ y, ρ y = 1) ∧
      (∀ y, δ < ‖y‖ → ρ y = 0) ∧
      ∀ (f : Vec3 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ x, (f x - ∫ y, ρ (x - y) * f y) ^ 2 ≤ δ ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 := by
  let b : ContDiffBump (0 : Vec3) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hb_int_pos : 0 < ∫ y, b y := by
    refine b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      b.hasCompactSupport b.nonneg' (x := 0) ?_
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    exact one_ne_zero
  let c : ℝ := (∫ y, b y)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hb_int_pos
  let ρ : Vec3 → ℝ := fun y ↦ c * b y
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul b.contDiff
  have hρ_cs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport fun y hy ↦
      subset_tsupport (b : Vec3 → ℝ) fun h0 ↦ hy (by simp [ρ, h0])
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y ↦ mul_nonneg hc_pos.le b.nonneg
  have hρ_one : ∫ y, ρ y = 1 := by
    dsimp only [ρ, c]; rw [integral_const_mul, inv_mul_cancel₀ hb_int_pos.ne']
  have hρ_zero : ∀ y, δ < ‖y‖ → ρ y = 0 := fun y hy ↦ by
    have hnot : y ∉ Metric.ball (0 : Vec3) b.rOut := by
      rw [Metric.mem_ball, dist_zero_right]; exact not_lt.mpr hy.le
    have hb0 : b y = 0 := by
      by_contra hne
      exact hnot (b.support_eq ▸ hne)
    simp [ρ, hb0]
  refine ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_one, hρ_zero, fun f hf_cd hf_cs ↦ ?_⟩
  -- Pointwise Jensen bound using `∫ y, ρ (x - y) * f y = ∫ y, ρ y * f (x - y)`.
  have hpt : ∀ x : Vec3, (f x - ∫ y, ρ (x - y) * f y) ^ 2 ≤
      ∫ y, ρ y * (f x - f (x - y)) ^ 2 := by
    intro x
    have hchg : ∫ y, ρ (x - y) * f y = ∫ y, ρ y * f (x - y) := by
      have h1 := integral_sub_left_eq_self (fun z ↦ ρ z * f (x - z)) volume x
      simpa only [sub_sub_cancel] using h1
    rw [hchg]
    have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
    have h1 : Integrable (fun y ↦ ρ y * f x) volume := hρ_int.mul_const (f x)
    have h2 : Integrable (fun y ↦ ρ y * f (x - y)) volume :=
      (hρ_cd.continuous.mul (hf_cd.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cs.mul_right
    have hsub : f x - ∫ y, ρ y * f (x - y) = ∫ y, ρ y * (f x - f (x - y)) := by
      have hfx : f x = ∫ y, ρ y * f x := by rw [integral_mul_const, hρ_one, one_mul]
      conv_lhs => rw [hfx]
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (.of_forall fun y ↦ by ring)
    rw [hsub]
    have hwh : Integrable (fun y ↦ ρ y * (f x - f (x - y))) volume :=
      (hρ_cd.continuous.mul (continuous_const.sub (hf_cd.continuous.comp
        (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport hρ_cs.mul_right
    have hwh2 : Integrable (fun y ↦ ρ y * (f x - f (x - y)) ^ 2) volume :=
      (hρ_cd.continuous.mul ((continuous_const.sub (hf_cd.continuous.comp
        (continuous_const.sub continuous_id))).pow 2)).integrable_of_hasCompactSupport
        hρ_cs.mul_right
    exact sq_integral_mul_le_integral_mul_sq hρ_int hρ_nn hρ_one hwh hwh2
  -- Product integrability of `(x, y) ↦ ρ y * (f x - f (x - y)) ^ 2`.
  have hprod_cont : Continuous (fun p : Vec3 × Vec3 ↦ ρ p.2 * (f p.1 - f (p.1 - p.2)) ^ 2) :=
    (hρ_cd.continuous.comp continuous_snd).mul
      (((hf_cd.continuous.comp continuous_fst).sub
        (hf_cd.continuous.comp (continuous_fst.sub continuous_snd))).pow 2)
  have hprod_cs :
      HasCompactSupport (fun p : Vec3 × Vec3 ↦ ρ p.2 * (f p.1 - f (p.1 - p.2)) ^ 2) := by
    let Kx : Set Vec3 := tsupport f ∪ (tsupport f + Metric.closedBall (0 : Vec3) δ)
    have hKx : IsCompact Kx :=
      IsCompact.union hf_cs (IsCompact.add hf_cs (isCompact_closedBall 0 δ))
    refine HasCompactSupport.of_support_subset_isCompact (hKx.prod (isCompact_closedBall 0 δ)) ?_
    intro p hp
    by_contra hnot
    rw [Set.mem_prod, not_and_or] at hnot
    rcases hnot with hx | hy
    · by_cases hy_in : p.2 ∈ Metric.closedBall (0 : Vec3) δ
      · rw [Set.mem_union, not_or] at hx
        have h1 : f p.1 = 0 := image_eq_zero_of_notMem_tsupport hx.1
        have h2 : f (p.1 - p.2) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx.2 ⟨p.1 - p.2, hm, p.2, hy_in, sub_add_cancel p.1 p.2⟩
        exact hp (by simp [h1, h2])
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy_in
        exact hp (by simp [hρ_zero p.2 hy_in])
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact hp (by simp [hρ_zero p.2 hy])
  have hprod_int : Integrable (fun p : Vec3 × Vec3 ↦ ρ p.2 * (f p.1 - f (p.1 - p.2)) ^ 2)
      (volume.prod volume) :=
    hprod_cont.integrable_of_hasCompactSupport hprod_cs
  have hlhs_int : Integrable (fun x : Vec3 ↦ (f x - ∫ y, ρ (x - y) * f y) ^ 2) volume := by
    have hconv_cont : Continuous (fun x : Vec3 ↦ ∫ y, ρ (x - y) * f y) := by
      have hrew :
          (fun x : Vec3 ↦ ∫ y, ρ (x - y) * f y) = fun x ↦ ∫ y, ρ y * f (x - y) := by
        ext x
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self (fun z ↦ ρ z * f (x - z)) volume x
      rw [hrew]
      obtain ⟨M, hM⟩ := hf_cs.exists_bound_of_continuous hf_cd.continuous
      refine continuous_of_dominated
        (bound := fun y ↦ ρ y * max M 0)
        (fun x ↦ (hρ_cd.continuous.mul (hf_cd.continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (fun x ↦ Eventually.of_forall fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hρ_nn y)]
          exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (hρ_nn y))
        ((hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs).mul_const _)
        (Eventually.of_forall fun y ↦ continuous_const.mul
          (hf_cd.continuous.comp (continuous_id.sub continuous_const)))
    have hcs : HasCompactSupport (fun x : Vec3 ↦ (f x - ∫ y, ρ (x - y) * f y) ^ 2) := by
      let Kx : Set Vec3 := tsupport f ∪ (tsupport f + Metric.closedBall (0 : Vec3) δ)
      have hKx : IsCompact Kx :=
        IsCompact.union hf_cs (IsCompact.add hf_cs (isCompact_closedBall 0 δ))
      refine HasCompactSupport.of_support_subset_isCompact hKx fun x hx ↦ ?_
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
      have h2 : ∫ y, ρ (x - y) * f y = 0 := by
        refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ tsupport f
        · have hgt : δ < ‖x - y‖ := by
            by_contra hle; push Not at hle
            exact hnot.2 ⟨y, hy, x - y,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
              add_sub_cancel y x⟩
          dsimp only
          rw [hρ_zero (x - y) hgt, zero_mul]
          rfl
        · dsimp only
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
          rfl
      exact hx (by simp [h1, h2])
    exact ((hf_cd.continuous.sub hconv_cont).pow 2).integrable_of_hasCompactSupport hcs
  have hrhs_int : Integrable (fun x : Vec3 ↦ ∫ y, ρ y * (f x - f (x - y)) ^ 2) volume :=
    hprod_int.integral_prod_left
  have hgrad_nn : 0 ≤ ∫ x, ‖∇ f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
  have hinner_int : Integrable (fun y : Vec3 ↦ ∫ x, ρ y * (f x - f (x - y)) ^ 2) volume :=
    hprod_int.integral_prod_right
  calc ∫ x, (f x - ∫ y, ρ (x - y) * f y) ^ 2
      ≤ ∫ x, ∫ y, ρ y * (f x - f (x - y)) ^ 2 := integral_mono hlhs_int hrhs_int hpt
    _ = ∫ y, ∫ x, ρ y * (f x - f (x - y)) ^ 2 := integral_integral_swap hprod_int
    _ ≤ ∫ y, ρ y * (δ ^ 2 * ∫ x, ‖∇ f x‖ ^ 2) := by
        refine integral_mono hinner_int (hρ_int.mul_const _) fun y ↦ ?_
        rw [integral_const_mul]
        by_cases hy : δ < ‖y‖
        · rw [hρ_zero y hy, zero_mul, zero_mul]
        · push Not at hy
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
          exact (integral_sq_sub_translate_le hf_cd hf_cs y).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hy 2) hgrad_nn)
    _ = δ ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 := by rw [integral_mul_const, hρ_one, one_mul]

/-! ### 3. Auxiliary lemmas for diagonal extraction and $L^2$-series -/

/-- Explicit countable dense sequence in `[0, T]` for `0 < T`. -/
private lemma exists_countable_dense_Icc {T : ℝ} (hT : 0 < T) :
    ∃ q : ℕ → ℝ, (∀ n, q n ∈ Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ δ : ℝ, 0 < δ → ∃ n, |q n - t| < δ := by
  let q : ℕ → ℝ := fun n ↦
    let p := Nat.unpair n
    ((min p.1 (p.2 + 1) : ℕ) : ℝ) / ((p.2 + 1 : ℕ) : ℝ) * T
  refine ⟨q, fun n ↦ ?_, fun t ht δ hδ ↦ ?_⟩
  · dsimp only [q]
    have hden : (0 : ℝ) < ((Nat.unpair n).2 + 1 : ℕ) := by positivity
    have hnum_le : ((min (Nat.unpair n).1 ((Nat.unpair n).2 + 1) : ℕ) : ℝ) ≤
        ((Nat.unpair n).2 + 1 : ℕ) := Nat.cast_le.mpr (min_le_right _ _)
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_right ((div_le_one hden).mpr hnum_le) hT.le).trans_eq (one_mul T)
  · obtain ⟨b, hb⟩ := exists_nat_gt (T / δ)
    have hb_pos : (0 : ℝ) < (b + 1 : ℕ) := by positivity
    have hstep : T / ((b + 1 : ℕ) : ℝ) < δ := by
      have h1 : T / δ < ((b + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact (div_lt_iff₀ hb_pos).mpr (by rwa [div_lt_iff₀ hδ, mul_comm] at h1)
    let a : ℕ := ⌊(t / T) * ((b + 1 : ℕ) : ℝ)⌋₊
    have ha_le : a ≤ b + 1 := by
      refine Nat.floor_le_of_le ?_
      have ht1 : t / T ≤ 1 := (div_le_one hT).mpr ht.2
      exact (mul_le_mul_of_nonneg_right ht1 hb_pos.le).trans_eq (one_mul _)
    refine ⟨Nat.pair a b, ?_⟩
    have hq_val : q (Nat.pair a b) = (a : ℝ) / ((b + 1 : ℕ) : ℝ) * T := by
      dsimp only [q]
      rw [Nat.unpair_pair, min_eq_left ha_le]
    rw [hq_val]
    have hlow : (a : ℝ) ≤ (t / T) * ((b + 1 : ℕ) : ℝ) :=
      Nat.floor_le (mul_nonneg (div_nonneg ht.1 hT.le) hb_pos.le)
    have hhigh : (t / T) * ((b + 1 : ℕ) : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle1 : (a : ℝ) / ((b + 1 : ℕ) : ℝ) * T ≤ t := by
      have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb_pos).mpr hlow) hT.le
      rwa [div_mul_cancel₀ t hT.ne'] at this
    have hlt2 : t - (a : ℝ) / ((b + 1 : ℕ) : ℝ) * T < T / ((b + 1 : ℕ) : ℝ) := by
      have h1 : t / T < ((a : ℝ) + 1) / ((b + 1 : ℕ) : ℝ) := (lt_div_iff₀ hb_pos).mpr hhigh
      have h2 := mul_lt_mul_of_pos_right h1 hT
      rw [div_mul_cancel₀ t hT.ne'] at h2
      have h3 : ((a : ℝ) + 1) / ((b + 1 : ℕ) : ℝ) * T =
          (a : ℝ) / ((b + 1 : ℕ) : ℝ) * T + T / ((b + 1 : ℕ) : ℝ) := by ring
      linarith
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Uniform equicontinuity on `[0, T]` with modulus `C * (√|t - s| + |t - s|)`. -/
private lemma equicontinuousOn_of_modulus {ι : Type*} {F : ι → ℝ → ℝ} {T C : ℝ}
    (hC : 0 ≤ C)
    (hmod : ∀ i, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |F i t - F i s| ≤ C * (Real.sqrt |t - s| + |t - s|)) :
    EquicontinuousOn F (Set.Icc 0 T) := by
  intro x hx
  rw [(Metric.nhdsWithin_basis_ball (s := Set.Icc 0 T) (x := x)).equicontinuousWithinAt_iff
    Metric.uniformity_basis_dist]
  intro ε hε
  let M : ℝ := C + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 ((ε / (2 * M)) ^ 2)
  have hδ : 0 < δ := lt_min one_pos (sq_pos_of_pos (div_pos hε (by positivity)))
  refine ⟨δ, hδ, fun y ⟨hdist, hy⟩ i ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [Metric.mem_ball, Real.dist_eq] at hdist
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : |y - x| < 1 := hdist.trans_le (min_le_left _ _)
  have h2 : |y - x| < (ε / (2 * M)) ^ 2 := hdist.trans_le (min_le_right _ _)
  have hsq : Real.sqrt |y - x| < ε / (2 * M) := by
    have := Real.sqrt_lt_sqrt (abs_nonneg _) h2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hlin : |y - x| ≤ Real.sqrt |y - x| :=
    Real.le_sqrt_of_sq_le (show |y - x| ^ 2 ≤ |y - x| by nlinarith [abs_nonneg (y - x), h1])
  have hbound : C * (Real.sqrt |y - x| + |y - x|) < ε := by
    have hhalf : ε / (2 * M) + ε / (2 * M) = ε / M := by field_simp [hM.ne']; ring
    have hsum : Real.sqrt |y - x| + |y - x| < ε / M := by linarith
    calc C * (Real.sqrt |y - x| + |y - x|)
        ≤ M * (Real.sqrt |y - x| + |y - x|) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hsum hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  exact (hmod i x hx y hy).trans_lt hbound

/-- Pointwise a.e. evaluation of a finite sum in `Lp`. -/
lemma lp_coeFn_finsetSum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero E p μ).mono fun x hx ↦ by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    simp only [Finset.sum_insert ha] at hadd ⊢
    rw [hadd, Pi.add_apply, hih]

/-- Orthonormal partial sums `∑ k ∈ range N, a k • eLp k` converge in `Lp Vec3 2 volume`
whenever `∀ N, ∑ k ∈ range N, a k ^ 2 ≤ E₀`. -/
theorem exists_l2_series_limit {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    {a : ℕ → ℝ} {E₀ : ℝ} (ha_sq : ∀ N, ∑ k ∈ Finset.range N, a k ^ 2 ≤ E₀) :
    let eLp : ℕ → Lp Vec3 2 volume := fun k ↦
      ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1).toLp (e k)
    ∃ v : Lp Vec3 2 volume,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k • eLp k) atTop (𝓝 v) ∧
      ‖v‖ ^ 2 ≤ E₀ ∧
      (∀ k, ⟪v, eLp k⟫ = a k) ∧
      v ∈ (Submodule.span ℝ (Set.range eLp)).topologicalClosure := by
  intro eLp
  have he_lp : ∀ k, MemLp (e k) 2 volume := fun k ↦
    (he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1
  have heLp_orth : ∀ i j, ⟪eLp i, eLp j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    rw [L2.inner_def]
    have hcongr : ∫ x, ⟪eLp i x, eLp j x⟫ = ∫ x, ⟪e i x, e j x⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [(he_lp i).coeFn_toLp, (he_lp j).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [hcongr, he_orth i j]
  let S : ℕ → Lp Vec3 2 volume := fun N ↦ ∑ k ∈ Finset.range N, a k • eLp k
  have hS_norm_sq : ∀ N, ‖S N‖ ^ 2 = ∑ k ∈ Finset.range N, a k ^ 2 := fun N ↦ by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [S]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    have hinner : ∑ j ∈ Finset.range N, ⟪eLp k, a j • eLp j⟫ = a k := by
      rw [Finset.sum_eq_single k]
      · simp only [real_inner_smul_right, heLp_orth k k, ↓reduceIte, mul_one]
      · intro j _ hjk
        simp only [real_inner_smul_right, heLp_orth k j, Ne.symm hjk, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hk hnot
    rw [hinner, sq]
  have hS_diff_sq : ∀ {N M : ℕ}, N ≤ M →
      ‖S M - S N‖ ^ 2 =
        (∑ k ∈ Finset.range M, a k ^ 2) - ∑ k ∈ Finset.range N, a k ^ 2 := by
    intro N M hNM
    have hsub : S M - S N = ∑ k ∈ Finset.Ico N M, a k • eLp k := by
      dsimp only [S]
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hsub, ← real_inner_self_eq_norm_sq, sum_inner]
    have hsum_ico :
        ∑ k ∈ Finset.Ico N M, ⟪a k • eLp k, ∑ j ∈ Finset.Ico N M, a j • eLp j⟫ =
          ∑ k ∈ Finset.Ico N M, a k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [real_inner_smul_left, inner_sum]
      rw [Finset.sum_eq_single k]
      · simp only [real_inner_smul_right, heLp_orth k k, ↓reduceIte, mul_one, sq]
      · intro j _ hjk
        simp only [real_inner_smul_right, heLp_orth k j, Ne.symm hjk, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hk hnot
    rw [hsum_ico]
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ a k ^ 2) hNM, add_sub_cancel_left]
  -- Monotone bounded sequence `N ↦ ∑ k ∈ range N, a k ^ 2` is Cauchy.
  have hmono : Monotone (fun N ↦ ∑ k ∈ Finset.range N, a k ^ 2) :=
    fun M N hMN ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
      fun _ _ _ ↦ sq_nonneg _
  have hsum_conv : ∃ L, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k ^ 2) atTop (𝓝 L) :=
    ⟨⨆ N, ∑ k ∈ Finset.range N, a k ^ 2,
      tendsto_atTop_ciSup hmono ⟨E₀, by rintro _ ⟨N, rfl⟩; exact ha_sq N⟩⟩
  obtain ⟨L, hL⟩ := hsum_conv
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖S m - S n‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev, hS_diff_sq hmn]
        have := hN₀ n hn m hm
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans_lt this
      · rw [hS_diff_sq hnm]
        have := hN₀ m hm n hn
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans_lt this
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at this
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · refine le_of_tendsto (hv.norm.pow 2) (Eventually.of_forall fun N ↦ ?_)
    rw [hS_norm_sq N]
    exact ha_sq N
  · intro k
    have h1 : Tendsto (fun N ↦ ⟪S N, eLp k⟫) atTop (𝓝 ⟪v, eLp k⟫) :=
      (hv.inner tendsto_const_nhds)
    have h2 : ∀ᶠ N in atTop, ⟪S N, eLp k⟫ = a k := by
      filter_upwards [eventually_gt_atTop k] with N hN
      dsimp only [S]
      rw [sum_inner, Finset.sum_eq_single k]
      · simp only [real_inner_smul_left, heLp_orth k k, ↓reduceIte, mul_one]
      · intro j _ hjk
        simp only [real_inner_smul_left, heLp_orth j k, hjk, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hN) hnot
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))
  · refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv
      (Eventually.of_forall fun N ↦ ?_)
    refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Uniform weak $L^2(\mathbb{R}^3)$ convergence on `[0, T]` from modewise uniform convergence
and uniform $L^2$ norm bounds inside the closed span of `{e_k}`. -/
theorem tendstoUniformlyOn_inner_of_modes {T E₀ : ℝ}
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    (he_orth : ∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0)
    {c_seq : ℕ → ℕ → ℝ → ℝ} {c_lim : ℕ → ℝ → ℝ}
    {m_seq : ℕ → ℕ} (hm_top : Tendsto m_seq atTop atTop)
    (hc_unif : ∀ k, TendstoUniformlyOn (fun r t ↦ c_seq r k t) (c_lim k) atTop (Set.Icc 0 T))
    (hc_bdd : ∀ r, ∀ t ∈ Set.Icc 0 T,
      ∑ k ∈ Finset.range (m_seq r), c_seq r k t ^ 2 ≤ E₀)
    {u_slice : ℝ → Lp Vec3 2 volume}
    (hu_norm : ∀ t ∈ Set.Icc 0 T, ‖u_slice t‖ ^ 2 ≤ E₀)
    (hu_inner : ∀ t ∈ Set.Icc 0 T, ∀ k,
      ⟪u_slice t, ((he_prop k).1.continuous.memLp_of_hasCompactSupport
        (he_prop k).2.1).toLp (e k)⟫ = c_lim k t)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, u_slice t ∈ (Submodule.span ℝ (Set.range fun k ↦
      ((he_prop k).1.continuous.memLp_of_hasCompactSupport
        (he_prop k).2.1).toLp (e k))).topologicalClosure)
    {v : Vec3 → Vec3} (hv : MemLp v 2 volume) :
    TendstoUniformlyOn
      (fun r t ↦ ∫ x, ⟪∑ k ∈ Finset.range (m_seq r), c_seq r k t • e k x, v x⟫)
      (fun t ↦ ∫ x, ⟪u_slice t x, v x⟫) atTop (Set.Icc 0 T) := by
  let eLp : ℕ → Lp Vec3 2 volume := fun k ↦
    ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1).toLp (e k)
  let V : Submodule ℝ (Lp Vec3 2 volume) :=
    (Submodule.span ℝ (Set.range eLp)).topologicalClosure
  have : CompleteSpace V :=
    (Submodule.span ℝ (Set.range eLp)).isClosed_topologicalClosure.completeSpace_coe
  let vLp : Lp Vec3 2 volume := hv.toLp v
  let pv : Lp Vec3 2 volume := V.starProjection vLp
  have hpv_mem : pv ∈ V := V.starProjection_apply_mem vLp
  -- Express both integrals via `L2.inner_def` against `pv`.
  let uLp : ℕ → ℝ → Lp Vec3 2 volume := fun r t ↦
    ∑ k ∈ Finset.range (m_seq r), c_seq r k t • eLp k
  have heLp_orth : ∀ i j, ⟪eLp i, eLp j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    rw [L2.inner_def]
    have hcongr : ∫ x, ⟪eLp i x, eLp j x⟫ = ∫ x, ⟪e i x, e j x⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [((he_prop i).1.continuous.memLp_of_hasCompactSupport
        (he_prop i).2.1).coeFn_toLp,
        ((he_prop j).1.continuous.memLp_of_hasCompactSupport
          (he_prop j).2.1).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [hcongr, he_orth i j]
  have huLp_norm : ∀ r, ∀ t ∈ Set.Icc 0 T,
      ‖uLp r t‖ ≤ Real.sqrt E₀ := fun r t ht ↦ by
    have hsq : ‖uLp r t‖ ^ 2 = ∑ k ∈ Finset.range (m_seq r), c_seq r k t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [uLp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single k]
      · simp only [real_inner_smul_right, heLp_orth k k, ↓reduceIte, mul_one, sq]
      · intro j _ hjk
        simp only [real_inner_smul_right, heLp_orth k j, Ne.symm hjk, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hk hnot
    exact Real.le_sqrt_of_sq_le (hsq.symm ▸ hc_bdd r t ht)
  have huLp_inner_v : ∀ r t,
      ∫ x, ⟪∑ k ∈ Finset.range (m_seq r), c_seq r k t • e k x, v x⟫ =
        ⟪uLp r t, pv⟫ := by
    intro r t
    have hcoe : (uLp r t : Vec3 → Vec3) =ᵐ[volume]
        fun x ↦ ∑ k ∈ Finset.range (m_seq r), c_seq r k t • e k x := by
      have h1 := lp_coeFn_finsetSum (Finset.range (m_seq r)) (fun k ↦ c_seq r k t • eLp k)
      have h2 : ∀ k, ((c_seq r k t • eLp k : Lp Vec3 2 volume) : Vec3 → Vec3) =ᵐ[volume]
          fun x ↦ c_seq r k t • e k x := fun k ↦ by
        filter_upwards [Lp.coeFn_smul (c_seq r k t) (eLp k),
          ((he_prop k).1.continuous.memLp_of_hasCompactSupport
            (he_prop k).2.1).coeFn_toLp] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2]
      have h3 : ∀ᵐ x ∂volume, ∀ k ∈ Finset.range (m_seq r),
          ((c_seq r k t • eLp k : Lp Vec3 2 volume) : Vec3 → Vec3) x = c_seq r k t • e k x :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h2 k
      filter_upwards [h1, h3] with x hx1 hx3
      rw [hx1]
      exact Finset.sum_congr rfl fun k hk ↦ hx3 k hk
    have hmem : uLp r t ∈ V :=
      Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    have horth : ⟪uLp r t, vLp⟫ = ⟪uLp r t, pv⟫ := by
      have h0 := V.starProjection_inner_eq_zero vLp (uLp r t) hmem
      rw [real_inner_comm, inner_sub_right] at h0
      linarith
    rw [← horth, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hcoe, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hu_slice_inner_v : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ⟪u_slice t x, v x⟫ = ⟪u_slice t, pv⟫ := fun t ht ↦ by
    have horth : ⟪u_slice t, vLp⟫ = ⟪u_slice t, pv⟫ := by
      have h0 := V.starProjection_inner_eq_zero vLp (u_slice t) (hu_mem t ht)
      rw [real_inner_comm, inner_sub_right] at h0
      linarith
    rw [← horth, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := 2 * Real.sqrt E₀ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨w, hwS, hw_dist⟩ := Metric.mem_closure_iff.mp hpv_mem (ε / (2 * M)) (by positivity)
  -- Express `w ∈ Submodule.span ℝ (Set.range eLp)` as a finite sum.
  change w ∈ Submodule.span ℝ (Set.range eLp) at hwS
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hwS
  obtain ⟨f, rfl⟩ := hwS
  let N : ℕ := f.support.sup id + 1
  have hsupp_sub : f.support ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hw_eq : (f.sum fun k a ↦ a • eLp k) = ∑ k ∈ Finset.range N, f k • eLp k := by
    rw [Finsupp.sum, Finset.sum_subset hsupp_sub]
    intro k _ hk; rw [Finsupp.notMem_support_iff.mp hk, zero_smul]
  have hM_tail :
      (2 * Real.sqrt E₀) * ‖pv - ∑ k ∈ Finset.range N, f k • eLp k‖ < ε / 2 := by
    have hnorm : ‖pv - ∑ k ∈ Finset.range N, f k • eLp k‖ < ε / (2 * M) := by
      rw [← hw_eq, ← dist_eq_norm]; exact hw_dist
    have h1 : (2 * Real.sqrt E₀) * ‖pv - ∑ k ∈ Finset.range N, f k • eLp k‖ ≤
        M * ‖pv - ∑ k ∈ Finset.range N, f k • eLp k‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : M * ‖pv - ∑ k ∈ Finset.range N, f k • eLp k‖ < ε / 2 := by
      calc M * ‖pv - ∑ k ∈ Finset.range N, f k • eLp k‖
          < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hnorm hM_pos
        _ = ε / 2 := by field_simp [hM_pos.ne']
    exact h1.trans_lt h2
  -- Modewise uniform convergence on `k < N` and `m_seq r ≥ N`.
  let Scoef : ℝ := ∑ k ∈ Finset.range N, |f k| + 1
  have hScoef : 0 < Scoef := by
    have : 0 ≤ ∑ k ∈ Finset.range N, |f k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hmode_ev : ∀ k ∈ Finset.range N, ∀ᶠ r in atTop,
      ∀ t ∈ Set.Icc 0 T, |c_lim k t - c_seq r k t| < ε / (2 * Scoef) := fun k _ ↦ by
    have h := Metric.tendstoUniformlyOn_iff.mp (hc_unif k) (ε / (2 * Scoef)) (by positivity)
    filter_upwards [h] with r hr t ht
    simpa [Real.dist_eq] using hr t ht
  have hall_modes : ∀ᶠ r in atTop, ∀ k ∈ Finset.range N,
      ∀ t ∈ Set.Icc 0 T, |c_lim k t - c_seq r k t| < ε / (2 * Scoef) :=
    (Finset.eventually_all (Finset.range N)).mpr hmode_ev
  have hm_ge : ∀ᶠ r in atTop, N ≤ m_seq r := hm_top.eventually_ge_atTop N
  filter_upwards [hall_modes, hm_ge] with r hr_modes hr_m t ht
  rw [hu_slice_inner_v t ht, huLp_inner_v r t, Real.dist_eq]
  let wN : Lp Vec3 2 volume := ∑ k ∈ Finset.range N, f k • eLp k
  have hsplit : ⟪u_slice t, pv⟫ - ⟪uLp r t, pv⟫ =
      ⟪u_slice t - uLp r t, wN⟫ + ⟪u_slice t - uLp r t, pv - wN⟫ := by
    rw [← inner_sub_left, ← inner_add_right, add_sub_cancel]
  rw [hsplit]
  have hhead : |⟪u_slice t - uLp r t, wN⟫| < ε / 2 := by
    have hinner_diff : ∀ k ∈ Finset.range N,
        ⟪u_slice t - uLp r t, eLp k⟫ = c_lim k t - c_seq r k t := fun k hk ↦ by
      rw [inner_sub_left, hu_inner t ht k]
      congr 1
      dsimp only [uLp]
      rw [sum_inner, Finset.sum_eq_single k]
      · simp only [real_inner_smul_left, heLp_orth k k, ↓reduceIte, mul_one]
      · intro j _ hjk
        simp only [real_inner_smul_left, heLp_orth j k, hjk, ↓reduceIte, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hr_m)) hnot
    have hsum_eq : ⟪u_slice t - uLp r t, wN⟫ =
        ∑ k ∈ Finset.range N, f k * (c_lim k t - c_seq r k t) := by
      dsimp only [wN]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [real_inner_smul_right, hinner_diff k hk]
    rw [hsum_eq]
    calc |∑ k ∈ Finset.range N, f k * (c_lim k t - c_seq r k t)|
        ≤ ∑ k ∈ Finset.range N, |f k| * |c_lim k t - c_seq r k t| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ k ∈ Finset.range N, |f k| * (ε / (2 * Scoef)) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hr_modes k hk t ht).le (abs_nonneg _)
      _ = (∑ k ∈ Finset.range N, |f k|) * (ε / (2 * Scoef)) := (Finset.sum_mul _ _ _).symm
      _ < Scoef * (ε / (2 * Scoef)) :=
          mul_lt_mul_of_pos_right (by dsimp only [Scoef]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hScoef.ne']
  have htail : |⟪u_slice t - uLp r t, pv - wN⟫| < ε / 2 := by
    have hnorm_diff : ‖u_slice t - uLp r t‖ ≤ 2 * Real.sqrt E₀ := by
      have h1 : ‖u_slice t‖ ≤ Real.sqrt E₀ := Real.le_sqrt_of_sq_le (hu_norm t ht)
      have h2 : ‖uLp r t‖ ≤ Real.sqrt E₀ := huLp_norm r t ht
      exact (norm_sub_le _ _).trans (by linarith)
    calc |⟪u_slice t - uLp r t, pv - wN⟫|
        ≤ ‖u_slice t - uLp r t‖ * ‖pv - wN‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * Real.sqrt E₀) * ‖pv - wN‖ :=
          mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)
      _ < ε / 2 := hM_tail
  exact (abs_add_le _ _).trans_lt (by linarith)

/-! ### 4. Main compactness and limit extraction theorem -/

/-- Every Galerkin approximation has square-integrable spatial velocity gradient on
$\mathbb{R}^3 \times (0, T)$. -/
theorem integrable_velGradNormSq_galerkin_subseq {T : ℝ} {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    {c : ℕ → ℝ → ℝ} (hc_cont : ∀ k, Continuous (c k)) (m : ℕ) :
    let u : Spacetime3 → Vec3 := fun z ↦ ∑ k ∈ Finset.range m, c k z.2 • e k z.1
    let gMat : Spacetime3 → EuclideanSpace ℝ (Fin 3 × Fin 3) := fun z ↦
      WithLp.toLp 2 fun p ↦ spatialVelGrad u z p.1 p.2
    MemLp gMat 2 (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)) := by
  intro u gMat
  have hgrad_formula : ∀ z i j, spatialVelGrad u z i j =
      ∑ k ∈ Finset.range m, c k z.2 * ∇ (fun y ↦ e k y i) z.1 j := by
    intro z i j
    rw [spatialVelGrad_apply]
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
      (y := fderiv ℝ (fun x ↦ u (x, z.2) i) z.1) (x := single j 1)
    rw [show ((InnerProductSpace.toDual ℝ Vec3).symm
      (fderiv ℝ (fun x ↦ u (x, z.2) i) z.1)) = ∇ (fun x ↦ u (x, z.2) i) z.1 from rfl] at h1
    have h1' : fderiv ℝ (fun x ↦ u (x, z.2) i) z.1 (single j 1) =
        ∇ (fun x ↦ u (x, z.2) i) z.1 j := by
      rw [← h1, EuclideanSpace.inner_single_right]; simp
    rw [← h1']
    have heq :
        (fun x ↦ u (x, z.2) i) = fun x ↦ ∑ k ∈ Finset.range m, c k z.2 * e k x i := by
      ext x; simp [u]
    have hdk : ∀ k, Differentiable ℝ (fun y ↦ e k y i) := fun k ↦
      ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (he_prop k).1).differentiable (by simp)
    rw [heq, fderiv_fun_sum fun k _ ↦ (hdk k z.1).const_mul (c k z.2),
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_mul (hdk k z.1), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hk1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
      (y := fderiv ℝ (fun y ↦ e k y i) z.1) (x := single j 1)
    rw [show ((InnerProductSpace.toDual ℝ Vec3).symm
      (fderiv ℝ (fun y ↦ e k y i) z.1)) = ∇ (fun y ↦ e k y i) z.1 from rfl] at hk1
    rw [← hk1, EuclideanSpace.inner_single_right]; simp
  have hcont_coord : ∀ p : Fin 3 × Fin 3, Continuous (fun z : Spacetime3 ↦
      spatialVelGrad u z p.1 p.2) := fun p ↦ by
    have heq : (fun z : Spacetime3 ↦ spatialVelGrad u z p.1 p.2) =
        fun z ↦ ∑ k ∈ Finset.range m, c k z.2 * ∇ (fun y ↦ e k y p.1) z.1 p.2 :=
      funext fun z ↦ hgrad_formula z p.1 p.2
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦
      ((hc_cont k).comp continuous_snd).mul
        ((((proj p.2 : Vec3 →L[ℝ] ℝ).contDiff.comp
          (((proj p.1 : Vec3 →L[ℝ] ℝ).contDiff.comp
            (he_prop k).1).gradient_right (m := ∞) (by simp))).continuous).comp continuous_fst)
  have hcont : Continuous gMat := by
    have hlin : Continuous (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm :=
      (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.continuous
    exact hlin.comp (continuous_pi fun p ↦ hcont_coord p)
  let K : Set Vec3 := ⋃ k ∈ Finset.range m, tsupport (e k)
  have hK : IsCompact K := (Finset.range m).isCompact_biUnion fun k _ ↦ (he_prop k).2.1
  have hzero : ∀ x s, x ∉ K → ‖gMat (x, s)‖ ^ 2 = 0 := fun x s hx ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hval : gMat (x, s) p = ∑ k ∈ Finset.range m, c k s * ∇ (fun y ↦ e k y p.1) x p.2 :=
      hgrad_formula (x, s) p.1 p.2
    rw [hval]
    have h0 : ∑ k ∈ Finset.range m, c k s * ∇ (fun y ↦ e k y p.1) x p.2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hxk : x ∉ tsupport (e k) := fun hm ↦ hx (Set.mem_biUnion hk hm)
      have hxkp : x ∉ tsupport (fun y ↦ e k y p.1) := fun hm ↦
        hxk (tsupport_comp_subset (g := fun v : Vec3 ↦ v p.1) (by simp) (e k) hm)
      rw [TauCeti.gradient_of_notMem_tsupport hxkp]; simp
    rw [h0, norm_zero, zero_pow two_ne_zero]
  have hsq_int : IntegrableOn (fun z : Spacetime3 ↦ ‖gMat z‖ ^ 2)
      (Set.univ ×ˢ Set.Ioo 0 T) volume := by
    have h1 : IntegrableOn (fun z : Spacetime3 ↦ ‖gMat z‖ ^ 2)
        (K ×ˢ Set.Ioo 0 T) volume :=
      ((hcont.norm.pow 2).continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
        (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
    have h2 : IntegrableOn (fun z : Spacetime3 ↦ ‖gMat z‖ ^ 2)
        (Kᶜ ×ˢ Set.Ioo 0 T) volume := by
      refine (integrableOn_zero (μ := volume) (s := Kᶜ ×ˢ Set.Ioo 0 T)).congr_fun ?_
        (hK.isClosed.isOpen_compl.measurableSet.prod measurableSet_Ioo)
      intro z hz
      exact (hzero z.1 z.2 hz.1).symm
    have hunion : (Set.univ : Set Vec3) ×ˢ Set.Ioo 0 T =
        (K ×ˢ Set.Ioo 0 T) ∪ (Kᶜ ×ˢ Set.Ioo 0 T) := by
      ext ⟨x, s⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [hunion]
    exact h1.union h2
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hsq_int

/-- Diagonal subsequence extraction for 3D Navier–Stokes Galerkin approximations: yields a single
strictly increasing subsequence `φ` along which every mode converges uniformly on `[0, T]` to a
continuous limit `c_lim k` and the spatial velocity gradients converge weakly in
$L^2(\mathbb{R}^3 \times (0, T))$ to `G`. -/
theorem exists_galerkin_subseq {T : ℝ} (hT : 0 < T) {u₀ : Vec3 → Vec3}
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    {c : ℕ → ℕ → ℝ → ℝ}
    (hc_zero : ∀ m k t, m ≤ k → c m k t = 0)
    (hc_cont : ∀ m k, Continuous (c m k))
    (hc_init : ∀ m k, k < m → c m k 0 = ∫ x, ⟪u₀ x, e k x⟫)
    (hc_bdd : ∀ m t, 0 ≤ t →
      ∑ k ∈ Finset.range m, c m k t ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2)
    (hc_energy : ∀ m, ∀ t ∈ Set.Icc 0 T,
      (∑ k ∈ Finset.range m, c m k t ^ 2) +
        2 * ∫ z in Set.univ ×ˢ Set.Ioo 0 t,
          velGradNormSq (spatialVelGrad
            (fun w ↦ ∑ k ∈ Finset.range m, c m k w.2 • e k w.1) z) =
      ∑ k ∈ Finset.range m, c m k 0 ^ 2)
    (hc_equi : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ m : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        |c m k t - c m k s| ≤ C * (Real.sqrt |t - s| + |t - s|)) :
    let u_gal : ℕ → Spacetime3 → Vec3 := fun m z ↦
      ∑ k ∈ Finset.range m, c m k z.2 • e k z.1
    ∃ (φ : ℕ → ℕ) (c_lim : ℕ → ℝ → ℝ) (G : Spacetime3 → VelGrad3),
      StrictMono φ ∧
      (∀ k, TendstoUniformlyOn (fun r t ↦ c (φ r) k t) (c_lim k) atTop (Set.Icc 0 T)) ∧
      (∀ k, ContinuousOn (c_lim k) (Set.Icc 0 T)) ∧
      (∀ k, c_lim k 0 = ∫ x, ⟪u₀ x, e k x⟫) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ N,
        ∑ k ∈ Finset.range N, c_lim k t ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2) ∧
      IntegrableOn (fun z ↦ velGradNormSq (G z)) (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
      (∀ i j, AEStronglyMeasurable (fun z ↦ G z i j)
        (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) ∧
      (∀ H : Spacetime3 → VelGrad3,
        (∀ i j, AEStronglyMeasurable (fun z ↦ H z i j)
          (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) →
        IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Set.Ioo 0 T) volume →
        Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
            velGradPairing (spatialVelGrad (u_gal (φ r)) z) (H z))
          atTop (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (H z)))) := by
  intro u_gal
  let E₀ : ℝ := ∫ x, ‖u₀ x‖ ^ 2
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let μQ : Measure Spacetime3 := volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)
  let Mat := EuclideanSpace ℝ (Fin 3 × Fin 3)
  -- Embed `spatialVelGrad (u_gal m)` into `Lp Mat 2 μQ`.
  let gMat : ℕ → Spacetime3 → Mat := fun m z ↦
    WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ spatialVelGrad (u_gal m) z p.1 p.2
  have hgMat_lp : ∀ m, MemLp (gMat m) 2 μQ := fun m ↦
    integrable_velGradNormSq_galerkin_subseq he_prop (hc_cont m) m
  let GLp : ℕ → Lp Mat 2 μQ := fun m ↦ (hgMat_lp m).toLp (gMat m)
  have hGLp_norm : ∀ m, ‖GLp m‖ ≤ Real.sqrt (E₀ / 2) := fun m ↦ by
    have hsq : ‖GLp m‖ ^ 2 = ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        velGradNormSq (spatialVelGrad (u_gal m) z) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(hgMat_lp m).coeFn_toLp] with z hz
      rw [hz, PiLp.norm_sq_eq_of_L2, velGradNormSq_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [gMat]
    have heT := hc_energy m T ⟨hT.le, le_rfl⟩
    have h0le : ∑ k ∈ Finset.range m, c m k 0 ^ 2 ≤ E₀ := hc_bdd m 0 le_rfl
    have hTnn : 0 ≤ ∑ k ∈ Finset.range m, c m k T ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact Real.le_sqrt_of_sq_le (by linarith)
  -- Dense sequence `q` in `[0, T]` and diagonal extraction via `isCompact_univ_pi`.
  obtain ⟨q, hq_mem, hq_dense⟩ := exists_countable_dense_Icc hT
  let B : ℝ := max (Real.sqrt E₀) (E₀ / 2)
  have hB : 0 ≤ B := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  let P : ℕ → ℕ → ℝ := fun m l ↦
    if l % 2 = 0 then
      let p := Nat.unpair (l / 2)
      c m p.1 (q p.2)
    else
      ⟪GLp m, GLp (l / 2)⟫
  have hP_mem : ∀ m, P m ∈ Set.univ.pi (fun _ : ℕ ↦ Set.Icc (-B) B) := by
    intro m l _
    dsimp only [P]
    split_ifs
    · set p := Nat.unpair (l / 2)
      have habs : |c m p.1 (q p.2)| ≤ Real.sqrt E₀ := by
        by_cases hk : p.1 < m
        · have hle : c m p.1 (q p.2) ^ 2 ≤ E₀ := by
            calc c m p.1 (q p.2) ^ 2
                ≤ ∑ k ∈ Finset.range m, c m k (q p.2) ^ 2 :=
                  Finset.single_le_sum (f := fun k ↦ c m k (q p.2) ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hk)
              _ ≤ E₀ := hc_bdd m (q p.2) (hq_mem p.2).1
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
        · rw [hc_zero m p.1 (q p.2) (not_lt.mp hk), abs_zero]
          exact Real.sqrt_nonneg _
      exact abs_le.mp (habs.trans (le_max_left _ _))
    · have habs : |⟪GLp m, GLp (l / 2)⟫| ≤ E₀ / 2 := by
        calc |⟪GLp m, GLp (l / 2)⟫|
            ≤ ‖GLp m‖ * ‖GLp (l / 2)‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt (E₀ / 2) * Real.sqrt (E₀ / 2) :=
              mul_le_mul (hGLp_norm m) (hGLp_norm _) (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = E₀ / 2 := Real.mul_self_sqrt (by linarith)
      exact abs_le.mp (habs.trans (le_max_right _ _))
  have hK : IsCompact (Set.univ.pi fun _ : ℕ ↦ Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨P_lim, _, φ, hφ_mono, hP_tendsto⟩ := hK.isSeqCompact hP_mem
  have hP_coord : ∀ l, Tendsto (fun r ↦ P (φ r) l) atTop (𝓝 (P_lim l)) :=
    fun l ↦ tendsto_pi_nhds.mp hP_tendsto l
  -- Modewise convergence on the dense set `{q n}` and equicontinuity on `[0, T]`.
  have hmode_dense : ∀ k n,
      Tendsto (fun r ↦ c (φ r) k (q n)) atTop (𝓝 (P_lim (2 * Nat.pair k n))) := by
    intro k n
    have h := hP_coord (2 * Nat.pair k n)
    have heq : (fun r ↦ P (φ r) (2 * Nat.pair k n)) = fun r ↦ c (φ r) k (q n) := by
      ext r
      dsimp only [P]
      have hmod : (2 * Nat.pair k n) % 2 = 0 := Nat.mul_mod_right 2 _
      have hdiv : (2 * Nat.pair k n) / 2 = Nat.pair k n := Nat.mul_div_right _ two_pos
      simp only [hmod, ↓reduceIte, hdiv, Nat.unpair_pair]
    rwa [heq] at h
  have hmode_cauchy : ∀ k, ∀ t ∈ Set.Icc 0 T, CauchySeq (fun r ↦ c (φ r) k t) := by
    intro k t ht
    obtain ⟨Ck, hCk0, hCk⟩ := hc_equi k
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := Ck + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := min 1 ((ε / (6 * M)) ^ 2)
    have hδ : 0 < δ := lt_min one_pos (sq_pos_of_pos (div_pos hε (by positivity)))
    obtain ⟨n, hn⟩ := hq_dense t ht δ hδ
    have hnear : ∀ m, |c m k t - c m k (q n)| < ε / 3 := fun m ↦ by
      have h1 : |t - q n| < 1 := by
        rw [abs_sub_comm]; exact hn.trans_le (min_le_left _ _)
      have h2 : |t - q n| < (ε / (6 * M)) ^ 2 := by
        rw [abs_sub_comm]; exact hn.trans_le (min_le_right _ _)
      have hsq : Real.sqrt |t - q n| < ε / (6 * M) := by
        have := Real.sqrt_lt_sqrt (abs_nonneg _) h2
        rwa [Real.sqrt_sq (by positivity)] at this
      have hlin : |t - q n| ≤ Real.sqrt |t - q n| :=
        Real.le_sqrt_of_sq_le (show |t - q n| ^ 2 ≤ |t - q n| by
          nlinarith [abs_nonneg (t - q n), h1])
      have hsum : Real.sqrt |t - q n| + |t - q n| < ε / (3 * M) := by
        have hhalf : ε / (6 * M) + ε / (6 * M) = ε / (3 * M) := by
          field_simp [hM.ne']; ring
        linarith
      calc |c m k t - c m k (q n)|
          ≤ Ck * (Real.sqrt |t - q n| + |t - q n|) := hCk m (q n) (hq_mem n) t ht
        _ ≤ M * (Real.sqrt |t - q n| + |t - q n|) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hsum hM
        _ = ε / 3 := by field_simp [hM.ne']
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp (hmode_dense k n).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun r hr s hs ↦ ?_⟩
    rw [Real.dist_eq]
    have hmid : |c (φ r) k (q n) - c (φ s) k (q n)| < ε / 3 := by
      simpa [Real.dist_eq] using hN r hr s hs
    have htri : c (φ r) k t - c (φ s) k t =
        (c (φ r) k t - c (φ r) k (q n)) + (c (φ r) k (q n) - c (φ s) k (q n)) -
          (c (φ s) k t - c (φ s) k (q n)) := by ring
    rw [htri]
    have hle1 := abs_sub
      ((c (φ r) k t - c (φ r) k (q n)) + (c (φ r) k (q n) - c (φ s) k (q n)))
      (c (φ s) k t - c (φ s) k (q n))
    have hle2 := abs_add_le
      (c (φ r) k t - c (φ r) k (q n)) (c (φ r) k (q n) - c (φ s) k (q n))
    linarith [hnear (φ r), hnear (φ s), hmid]
  let c_lim : ℕ → ℝ → ℝ := fun k t ↦ limUnder atTop (fun r ↦ c (φ r) k t)
  have hc_pt : ∀ k, ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun r ↦ c (φ r) k t) atTop (𝓝 (c_lim k t)) := by
    intro k t ht
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hmode_cauchy k t ht)
    have heq : c_lim k t = l := hl.limUnder_eq
    rwa [heq]
  have hc_unif : ∀ k,
      TendstoUniformlyOn (fun r t ↦ c (φ r) k t) (c_lim k) atTop (Set.Icc 0 T) := by
    intro k
    obtain ⟨Ck, hCk0, hCk⟩ := hc_equi k
    exact (equicontinuousOn_of_modulus hCk0
      (fun r s hs t ht ↦ hCk (φ r) s hs t ht)).tendstoUniformlyOn_of_tendsto
      isCompact_Icc (hc_pt k)
  have hc_lim_cont : ∀ k, ContinuousOn (c_lim k) (Set.Icc 0 T) := fun k ↦
    (hc_unif k).continuousOn
      (Eventually.of_forall fun r ↦ (hc_cont (φ r) k).continuousOn).frequently
  have hc_lim_init : ∀ k, c_lim k 0 = ∫ x, ⟪u₀ x, e k x⟫ := fun k ↦ by
    have h1 := hc_pt k 0 ⟨le_rfl, hT.le⟩
    have h2 : ∀ᶠ r in atTop, c (φ r) k 0 = ∫ x, ⟪u₀ x, e k x⟫ := by
      filter_upwards [eventually_gt_atTop k] with r hr
      exact hc_init (φ r) k (lt_of_lt_of_le hr (hφ_mono.id_le r))
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))
  have hc_lim_bdd : ∀ t ∈ Set.Icc 0 T, ∀ N,
      ∑ k ∈ Finset.range N, c_lim k t ^ 2 ≤ E₀ := by
    intro t ht N
    have htend : Tendsto (fun r ↦ ∑ k ∈ Finset.range N, c (φ r) k t ^ 2)
        atTop (𝓝 (∑ k ∈ Finset.range N, c_lim k t ^ 2)) :=
      tendsto_finsetSum _ fun k _ ↦ (hc_pt k t ht).pow 2
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with r hr
    have hsub : Finset.range N ⊆ Finset.range (φ r) :=
      Finset.range_mono (hr.trans (hφ_mono.id_le r))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      (hc_bdd (φ r) t ht.1)
  -- Weak limit of spatial gradients in `Lp Mat 2 μQ`.
  have hGLp_conv : ∀ n,
      ∃ l : ℝ, Tendsto (fun r ↦ ⟪GLp (φ r), GLp n⟫) atTop (𝓝 l) := by
    intro n
    refine ⟨P_lim (2 * n + 1), ?_⟩
    have h := hP_coord (2 * n + 1)
    have heq : (fun r ↦ P (φ r) (2 * n + 1)) = fun r ↦ ⟪GLp (φ r), GLp n⟫ := by
      ext r
      dsimp only [P]
      have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [hmod, ↓reduceIte, hdiv]
    rwa [heq] at h
  obtain ⟨GLp_lim, hGLp_weak⟩ := exists_weak_limit_of_norm_le_of_tendsto_inner
    (Real.sqrt_nonneg _) hGLp_norm hGLp_conv
  let G : Spacetime3 → VelGrad3 := fun z i j ↦ (GLp_lim : Spacetime3 → Mat) z (i, j)
  have hG_meas : ∀ i j, AEStronglyMeasurable (fun z ↦ G z i j) μQ := fun i j ↦
    (proj (i, j) : Mat →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable GLp_lim)
  have hG_int :
      IntegrableOn (fun z ↦ velGradNormSq (G z)) (Set.univ ×ˢ Set.Ioo 0 T) volume := by
    have hsq : Integrable (fun z ↦ ‖(GLp_lim : Spacetime3 → Mat) z‖ ^ 2) μQ :=
      (Lp.memLp GLp_lim).norm.integrable_sq
    refine hsq.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [PiLp.norm_sq_eq_of_L2, velGradNormSq_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [G]
  have hG_weak : ∀ H : Spacetime3 → VelGrad3,
      (∀ i j, AEStronglyMeasurable (fun z ↦ H z i j) μQ) →
      IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Set.Ioo 0 T) volume →
      Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          velGradPairing (spatialVelGrad (u_gal (φ r)) z) (H z))
        atTop (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (H z))) := by
    intro H hH_meas hH_int
    let hMat : Spacetime3 → Mat := fun z ↦
      WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ H z p.1 p.2
    have hhMat_meas : AEStronglyMeasurable hMat μQ := by
      have heq : hMat = fun z ↦ ∑ p : Fin 3 × Fin 3, H z p.1 p.2 • single p (1 : ℝ) := by
        funext z
        apply PiLp.ext
        intro q
        simp [hMat, Pi.single_apply]
      rw [heq]
      exact Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3 × Fin 3)) fun p _ ↦
        (hH_meas p.1 p.2).smul_const (single p (1 : ℝ))
    have hhMat_lp : MemLp hMat 2 μQ := by
      refine (memLp_two_iff_integrable_sq_norm hhMat_meas).mpr ?_
      refine hH_int.congr (.of_forall fun z ↦ ?_)
      dsimp only
      rw [PiLp.norm_sq_eq_of_L2, velGradNormSq_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [hMat]
    let HLp : Lp Mat 2 μQ := hhMat_lp.toLp hMat
    have hinner_r : ∀ r, ⟪GLp (φ r), HLp⟫ =
        ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          velGradPairing (spatialVelGrad (u_gal (φ r)) z) (H z) := fun r ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hgMat_lp (φ r)).coeFn_toLp, hhMat_lp.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, PiLp.inner_apply, velGradPairing_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [gMat, hMat, mul_comm]
    have hinner_lim : ⟪GLp_lim, HLp⟫ =
        ∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (H z) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hhMat_lp.coeFn_toLp] with z hz2
      rw [hz2, PiLp.inner_apply, velGradPairing_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [G, hMat, mul_comm]
    have h := hGLp_weak HLp
    simp_rw [hinner_r, hinner_lim] at h
    exact h
  exact ⟨φ, c_lim, G, hφ_mono, hc_unif, hc_lim_cont, hc_lim_init, hc_lim_bdd,
    hG_int, hG_meas, hG_weak⟩

end IncompressibleNavierStokes

end
