/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelEquation

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonnegativity, Convolution Semigroup, and Heat Semigroup for the Gaveau–Hulanicki Kernel

This module completes the analytic semigroup theory of the Gaveau–Hulanicki heat kernel
`HeisenbergGroupN.heisenbergHeatKernel` on the $n$-dimensional Heisenberg group ($n \ge 1$):
1. definition and basic API of the Heisenberg heat semigroup
   `HeisenbergGroupN.heisenbergHeatSemigroup`, including right-convolution equivalence and
   preservation of constants;
2. approximate-identity continuity, uniform spatial vanishing, $C^2$ spatial regularity, and the
   exact heat equation for convolutions of `heisenbergHeatKernel` with compactly supported
   continuous data;
3. pointwise nonnegativity $h_t(\eta) \ge 0$ and unit $L^1$ mass
   $\int_{\mathbf{H}_n} |h_t(\eta)|\,d\eta = 1$;
4. the exact convolution semigroup identity
   $\int_{\mathbf{H}_n} h_s(\zeta)\, h_t(\zeta^{-1} \eta)\, d\zeta = h_{s+t}(\eta)$.

## Main declarations

- `HeisenbergGroupN.heisenbergHeatSemigroup`, `HeisenbergGroupN.heisenbergHeatSemigroup_def`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_of_nonpos`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_zero`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_of_pos`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_apply_zero`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_eq_right`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_const`
- `HeisenbergGroupN.heisenbergHeatKernel_nonneg`,
  `HeisenbergGroupN.integral_abs_heisenbergHeatKernel_eq_one`
- `HeisenbergGroupN.heisenbergHeatKernel_conv`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace HeisenbergGroupN

/-! ### 1. The Heisenberg Heat Semigroup -/

section HeatSemigroup

/-- The **Heisenberg heat semigroup** $(e^{t \Delta_{\mathrm{H}}} v)(\eta)$ acting on a function
$v : \mathbf{H}_n \to \mathbb{R}$, given by convolution with `heisenbergHeatKernel n t` for $t > 0$
and by the identity $v(\eta)$ for $t \le 0$. -/
noncomputable def heisenbergHeatSemigroup (n : ℕ) (t : ℝ) (v : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) : ℝ :=
  if t ≤ 0 then v η else ∫ ζ : HeisenbergGroupN n, v ζ * heisenbergHeatKernel n t (ζ⁻¹ * η)

/-- Definitional unfolding of `HeisenbergGroupN.heisenbergHeatSemigroup`. -/
theorem heisenbergHeatSemigroup_def (n : ℕ) (t : ℝ) (v : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t v η =
      if t ≤ 0 then v η else ∫ ζ : HeisenbergGroupN n, v ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) :=
  rfl

/-- For nonpositive times $t \le 0$, `heisenbergHeatSemigroup` acts as the identity. -/
@[simp, grind =]
theorem heisenbergHeatSemigroup_of_nonpos {n : ℕ} {t : ℝ} (ht : t ≤ 0)
    (v : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t v η = v η := by
  simp [heisenbergHeatSemigroup_def, ht]

/-- At $t = 0$, `heisenbergHeatSemigroup` acts as the identity. -/
@[grind =]
theorem heisenbergHeatSemigroup_zero {n : ℕ} (v : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n 0 v η = v η :=
  heisenbergHeatSemigroup_of_nonpos le_rfl v η

/-- Convolution formula for `heisenbergHeatSemigroup` at positive times $t > 0$. -/
theorem heisenbergHeatSemigroup_of_pos {n : ℕ} {t : ℝ} (ht : 0 < t)
    (v : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t v η =
      ∫ ζ : HeisenbergGroupN n, v ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) := by
  simp [heisenbergHeatSemigroup_def, not_le.mpr ht]

/-- The Heisenberg heat semigroup maps the zero function to zero. -/
@[simp, grind =]
theorem heisenbergHeatSemigroup_apply_zero {n : ℕ} (t : ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t (fun _ ↦ 0) η = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact heisenbergHeatSemigroup_of_nonpos ht _ η
  · rw [heisenbergHeatSemigroup_of_pos ht]; simp

/-- Right-convolution representation of `heisenbergHeatSemigroup` for $t > 0$:
$(e^{t \Delta_{\mathrm{H}}} v)(\eta) =
  \int_{\mathbf{H}_n} v(\eta \zeta^{-1}) h_t(\zeta)\,d\zeta$. -/
theorem heisenbergHeatSemigroup_eq_right {n : ℕ} {t : ℝ} (ht : 0 < t)
    (v : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t v η =
      ∫ ζ : HeisenbergGroupN n, v (η * ζ⁻¹) * heisenbergHeatKernel n t ζ := by
  rw [heisenbergHeatSemigroup_of_pos ht, integral_mul_heisenbergHeatKernel_eq_right]

/-- Conservation of constants (nontrivial witness on `HeisenbergGroupN n` for $n \ge 1$):
$(e^{t \Delta_{\mathrm{H}}} c)(\eta) = c$ for all $t, c \in \mathbb{R}$ and
$\eta \in \mathbf{H}_n$. -/
theorem heisenbergHeatSemigroup_const {n : ℕ} (hn : 1 ≤ n) (t c : ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t (fun _ ↦ c) η = c := by
  rcases le_or_gt t 0 with ht | ht
  · exact heisenbergHeatSemigroup_of_nonpos ht _ η
  · rw [heisenbergHeatSemigroup_eq_right ht, integral_const_mul,
      integral_heisenbergHeatKernel hn ht, mul_one]

end HeatSemigroup

/-! ### 2. Compact-Support Convolution and Heat Equation -/

section CompactConvolution

private abbrev ProdSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private noncomputable def eval2CLM {n : ℕ} (u v : ProdSpace n) :
    (ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (ProdSpace n →L[ℝ] ℝ) u)

private noncomputable def subLaplacianCLM {n : ℕ} (η : HeisenbergGroupN n) :
    (ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (∑ j : Fin n, (eval2CLM (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
      eval2CLM (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) +
    (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)) • eval2CLM (0, 0, 1) (0, 0, 1) +
    (4 : ℝ) • ∑ j : Fin n,
      (η.x j • eval2CLM (0, EuclideanSpace.single j 1, 0) (0, 0, 1) +
        (-η.y j) • eval2CLM (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))

private theorem subLaplacian_eq_clm {n : ℕ} {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η)) :
    subLaplacian f η =
      subLaplacianCLM η (fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η)) := by
  rw [subLaplacian_eq_fderiv hf]
  simp only [subLaplacianCLM, eval2CLM, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, neg_mul,
    ← sub_eq_add_neg]

private theorem subLaplacian_sub_of_contDiffAt {n : ℕ} {f g : HeisenbergGroupN n → ℝ}
    {η : HeisenbergGroupN n} (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η))
    (hg : ContDiffAt ℝ 2 (g ∘ equivProd.symm) (equivProd η)) :
    subLaplacian (fun ξ ↦ f ξ - g ξ) η = subLaplacian f η - subLaplacian g η := by
  rw [subLaplacian_eq_clm (hf.sub hg), subLaplacian_eq_clm hf, subLaplacian_eq_clm hg, ← map_sub]
  congr 1
  have h1 : fderiv ℝ ((fun ξ ↦ f ξ - g ξ) ∘ equivProd.symm) =ᶠ[𝓝 (equivProd η)]
      fun p ↦ fderiv ℝ (f ∘ equivProd.symm) p - fderiv ℝ (g ∘ equivProd.symm) p := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with p ⟨hfp, hgp⟩
    exact fderiv_sub (hfp.differentiableAt (by norm_num)) (hgp.differentiableAt (by norm_num))
  rw [h1.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
    ((hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero)

private theorem contDiff_inv_mul_prodSpace (n : ℕ) :
    ContDiff ℝ ∞ (fun z : ProdSpace n × ProdSpace n ↦
      equivProd ((equivProd.symm z.2)⁻¹ * equivProd.symm z.1)) := by
  have hinner : ∀ {f g : ProdSpace n × ProdSpace n → EuclideanSpace ℝ (Fin n)},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ (fun z ↦ inner ℝ (f z) (g z)) :=
    fun {f g} hf hg ↦ by
      rw [show (fun z ↦ inner ℝ (f z) (g z)) = fun z ↦ ∑ j : Fin n, f z j * g z j by
        ext z; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]]
      exact ContDiff.sum fun j _ ↦
        ((EuclideanSpace.proj j).contDiff.comp hf).mul ((EuclideanSpace.proj j).contDiff.comp hg)
  have heq : (fun z : ProdSpace n × ProdSpace n ↦
      equivProd ((equivProd.symm z.2)⁻¹ * equivProd.symm z.1)) =
      fun z ↦ (-z.2.1 + z.1.1, -z.2.2.1 + z.1.2.1,
        -z.2.2.2 + z.1.2.2 + 2 * (inner ℝ (-z.2.1) z.1.2.1 - inner ℝ z.1.1 (-z.2.2.1))) := by
    ext z <;> simp
  rw [heq]
  have h11 : ContDiff ℝ ∞ (fun z : ProdSpace n × ProdSpace n ↦ z.1.1) :=
    contDiff_fst.comp contDiff_fst
  have h12 : ContDiff ℝ ∞ (fun z : ProdSpace n × ProdSpace n ↦ z.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have h21 : ContDiff ℝ ∞ (fun z : ProdSpace n × ProdSpace n ↦ -z.2.1) :=
    (contDiff_fst.comp contDiff_snd).neg
  have h22 : ContDiff ℝ ∞ (fun z : ProdSpace n × ProdSpace n ↦ -z.2.2.1) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).neg
  exact (h21.add h11).prodMk <| (h22.add h12).prodMk <|
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).neg.add
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).add
      (contDiff_const.mul ((hinner h21 h12).sub (hinner h11 h22)))

private theorem contDiffOn_fderiv_fst {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U) {H : E × F → G}
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : E × F ↦ fderiv ℝ (fun x ↦ H (x, z.2)) z.1) (U ×ˢ univ) := by
  have hopen : IsOpen (U ×ˢ (univ : Set F)) := hU.prod isOpen_univ
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ H) (U ×ˢ univ) :=
    (hH.fderivWithin hopen.uniqueDiffOn (by simp) : ContDiffOn ℝ ∞ _ _).congr
      fun z hz ↦ (fderivWithin_of_isOpen hopen hz).symm
  let inlL : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  let compL : (E × F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ E (E × F) G).flip inlL
  refine (hfderiv.continuousLinearMap_comp compL).congr fun z hz ↦ ?_
  have hinl : HasFDerivAt (fun x : E ↦ (x, z.2)) inlL z.1 := by
    simpa [inlL, ContinuousLinearMap.inl] using
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  exact (((hH.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp
    z.1 hinl).fderiv

private theorem exists_subset_closedBall_of_isCompact {n : ℕ} {K : Set (HeisenbergGroupN n)}
    (hK : IsCompact K) : ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall (1 : HeisenbergGroupN n) R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, empty_subset _⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne continuous_koranyiNorm.continuousOn
    exact ⟨koranyiNorm x₀, koranyiNorm_nonneg x₀, fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_eq] using isMaxOn_iff.mp hx₀ x hx⟩

private theorem exists_indicator_bound_compact {n : ℕ} {X F : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {S : Set X} (hS : IsCompact S)
    {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {g : X → HeisenbergGroupN n → F}
    (hg : ContinuousOn (fun p : X × HeisenbergGroupN n ↦ g p.1 p.2) (S ×ˢ tsupport φ)) :
    ∃ bound : HeisenbergGroupN n → ℝ, Integrable bound ∧
      ∀ x ∈ S, ∀ ξ, ‖φ ξ • g x ξ‖ ≤ bound ξ := by
  let K : Set (HeisenbergGroupN n) := tsupport φ
  have hK : IsCompact K := hφ_supp
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, integrable_zero _ _ _, fun _ hx ↦ False.elim hx⟩
  rcases K.eq_empty_or_nonempty with hKe | ⟨ξ₀, hξ₀⟩
  · refine ⟨0, integrable_zero _ _ _, fun _ _ ξ ↦ ?_⟩
    have hnot : ξ ∉ tsupport φ := by change ξ ∉ K; rw [hKe]; exact notMem_empty ξ
    simp [image_eq_zero_of_notMem_tsupport hnot]
  obtain ⟨Mφ, hMφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hMφ_nn : 0 ≤ Mφ := (norm_nonneg (φ 1)).trans (hMφ 1)
  obtain ⟨R, _, hKR⟩ := exists_subset_closedBall_of_isCompact hK
  obtain ⟨p₀, _, hp₀⟩ := (hS.prod hK).exists_isMaxOn ⟨(x₀, ξ₀), ⟨hx₀, hξ₀⟩⟩ hg.norm
  refine ⟨K.indicator fun _ ↦ Mφ * ‖g p₀.1 p₀.2‖,
    (integrableOn_const ((measure_mono hKR).trans_lt (volume_closedBall_lt_top 1 R)).ne)
      |>.integrable_indicator hK.measurableSet, fun x hx ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ K
  · rw [Set.indicator_of_mem hξ, norm_smul]
    exact mul_le_mul (hMφ ξ) (isMaxOn_iff.mp hp₀ (x, ξ) ⟨hx, hξ⟩) (norm_nonneg _) hMφ_nn
  · rw [Set.indicator_of_notMem hξ, image_eq_zero_of_notMem_tsupport hξ, zero_smul, norm_zero]

private theorem integrable_smul_of_hasCompactSupport {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : HeisenbergGroupN n → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) {g : HeisenbergGroupN n → F}
    (hg : Continuous g) : Integrable (fun ξ ↦ φ ξ • g ξ) := by
  obtain ⟨b, hb_int, hb_le⟩ := exists_indicator_bound_compact isCompact_singleton hφ_cont hφ_supp
    (g := fun (_ : Unit) ξ ↦ g ξ) (hg.comp continuous_snd).continuousOn
  exact hb_int.mono' (hφ_cont.smul hg).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ hb_le () (mem_singleton _) ξ)

private theorem hasFDerivAt_integral_compact_smooth_on {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    {H : E × ProdSpace n → F} (hH : ContDiffOn ℝ ∞ H (U ×ˢ univ)) :
    Integrable (fun ξ ↦ φ ξ • fderiv ℝ (fun x ↦ H (x, equivProd ξ)) x₀) ∧
    HasFDerivAt (fun x : E ↦ ∫ ξ : HeisenbergGroupN n, φ ξ • H (x, equivProd ξ))
      (∫ ξ : HeisenbergGroupN n, φ ξ • fderiv ℝ (fun x ↦ H (x, equivProd ξ)) x₀) x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hcb_sub : closedBall x₀ (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hH' := contDiffOn_fderiv_fst hU hH
  have hc0 : Continuous (fun ξ : HeisenbergGroupN n ↦ H (x₀, equivProd ξ)) :=
    hH.continuousOn.comp_continuous (continuous_const.prodMk homeomorphProd.continuous)
      fun _ ↦ ⟨hx₀, mem_univ _⟩
  have hc1 : Continuous (fun ξ : HeisenbergGroupN n ↦
      fderiv ℝ (fun x ↦ H (x, equivProd ξ)) x₀) :=
    hH'.continuousOn.comp_continuous (continuous_const.prodMk homeomorphProd.continuous)
      fun _ ↦ ⟨hx₀, mem_univ _⟩
  obtain ⟨b₁, hb₁_int, hb₁_le⟩ := exists_indicator_bound_compact
    (isCompact_closedBall x₀ (r / 2)) hφ_cont hφ_supp
    (g := fun x ξ ↦ fderiv ℝ (fun x' ↦ H (x', equivProd ξ)) x)
    (hH'.continuousOn.comp (continuous_fst.prodMk
      (homeomorphProd.continuous.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨hcb_sub hp.1, mem_univ _⟩)
  refine ⟨integrable_smul_of_hasCompactSupport hφ_cont hφ_supp hc1,
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x₀ (r / 2))
      (F := fun x ξ ↦ φ ξ • H (x, equivProd ξ))
      (F' := fun x ξ ↦ φ ξ • fderiv ℝ (fun x' ↦ H (x', equivProd ξ)) x) (bound := b₁)
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
      (by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with x hx
          exact (hφ_cont.smul (hH.continuousOn.comp_continuous
            (continuous_const.prodMk homeomorphProd.continuous)
            fun _ ↦ ⟨hcb_sub (ball_subset_closedBall hx), mem_univ _⟩)).aestronglyMeasurable)
      (integrable_smul_of_hasCompactSupport hφ_cont hφ_supp hc0)
      (hφ_cont.smul hc1).aestronglyMeasurable
      (Eventually.of_forall fun ξ x hx ↦ hb₁_le x (ball_subset_closedBall hx) ξ) hb₁_int
      (Eventually.of_forall fun ξ x hx ↦ (((hH.comp
        (contDiff_id.prodMk (contDiff_const (c := equivProd ξ))).contDiffOn
        fun u hu ↦ ⟨hu, mem_univ _⟩).contDiffAt
        (hU.mem_nhds (hcb_sub (ball_subset_closedBall hx)))).differentiableAt
        (by simp)).hasFDerivAt.const_smul (φ ξ))⟩

private theorem continuousAt_integral_compact_on {n : ℕ} {E F : Type*}
    [MetricSpace E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U)
    {H : E × ProdSpace n → F} (hH : ContinuousOn H (U ×ˢ univ)) :
    ContinuousAt (fun x : E ↦ ∫ ξ : HeisenbergGroupN n, φ ξ • H (x, equivProd ξ)) x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hcb_sub : closedBall x₀ (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨b, hb_int, hb_le⟩ := exists_indicator_bound_compact
    (isCompact_closedBall x₀ (r / 2)) hφ_cont hφ_supp (g := fun x ξ ↦ H (x, equivProd ξ))
    (hH.comp (continuous_fst.prodMk (homeomorphProd.continuous.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨hcb_sub hp.1, mem_univ _⟩)
  exact (continuousOn_of_dominated (s := ball x₀ (r / 2))
    (F := fun x ξ ↦ φ ξ • H (x, equivProd ξ)) (bound := b)
    (fun x hx ↦ (hφ_cont.smul (hH.comp_continuous
      (continuous_const.prodMk homeomorphProd.continuous)
      fun _ ↦ ⟨hcb_sub (ball_subset_closedBall hx), mem_univ _⟩)).aestronglyMeasurable)
    (fun x hx ↦ Eventually.of_forall fun ξ ↦ hb_le x (ball_subset_closedBall hx) ξ) hb_int
    (Eventually.of_forall fun ξ ↦ continuousOn_const.smul
      (hH.comp (continuous_id.prodMk (continuous_const (y := equivProd ξ))).continuousOn
        fun x hx ↦ ⟨hcb_sub (ball_subset_closedBall hx), mem_univ _⟩))).continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))

private theorem abs_integral_le_of_le {n : ℕ} {f b : HeisenbergGroupN n → ℝ}
    (hb : Integrable b) (h : ∀ ζ, |f ζ| ≤ b ζ) : |∫ ζ, f ζ| ≤ ∫ ζ, b ζ :=
  (show |∫ ζ, f ζ| ≤ ∫ ζ, |f ζ| by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hb
      (Eventually.of_forall h))

private theorem integral_pos_of_nonneg_ne_zero {n : ℕ} {f : HeisenbergGroupN n → ℝ}
    {x : HeisenbergGroupN n} (hf_cont : Continuous f) (hf_int : Integrable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hx : f x ≠ 0) : 0 < ∫ y, f y := by
  have : Measure.IsOpenPosMeasure (volume : Measure (HeisenbergGroupN n)) := by
    rw [← haarMeasure_eq_volume]; infer_instance
  exact integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int hf_nn hx

private theorem abs_heisenbergHeatKernel_le_time {n : ℕ} (hn : 1 ≤ n) :
    ∃ C₀ > 0, ∀ {t₀ t : ℝ}, 0 < t₀ → t₀ ≤ t → ∀ x : HeisenbergGroupN n,
      |heisenbergHeatKernel n t x| ≤ C₀ * t₀ ^ (-(n + 1 : ℤ)) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := abs_heisenbergHeatKernel_le hn
  refine ⟨C₀, hC₀, fun {t₀ t} ht₀ htt x ↦ (hbd₀ (ht₀.trans_le htt) x).trans ?_⟩
  have hexp : Real.exp (-koranyiNorm x ^ 2 / (40 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by linarith))
  have hzp : t ^ (-(n + 1 : ℤ)) ≤ t₀ ^ (-(n + 1 : ℤ)) := by
    rw [show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ht₀.le htt (n + 1))
  exact (mul_le_of_le_one_right (mul_nonneg hC₀.le (zpow_pos (ht₀.trans_le htt) _).le)
    hexp).trans (mul_le_mul_of_nonneg_left hzp hC₀.le)

private theorem tendsto_tail_abs_h1 {n : ℕ} (hn : 1 ≤ n) :
    ∀ ε > 0, ∃ M : ℝ, 0 < M ∧
      ∫ w : HeisenbergGroupN n,
        Set.indicator {w | M ≤ koranyiNorm w} (fun w ↦ |heisenbergHeatKernel n 1 w|) w < ε := by
  intro ε hε
  let g : ℕ → HeisenbergGroupN n → ℝ := fun k w ↦
    Set.indicator {w | (k : ℝ) ≤ koranyiNorm w} (fun w ↦ |heisenbergHeatKernel n 1 w|) w
  have hlim : Tendsto (fun k : ℕ ↦ ∫ w : HeisenbergGroupN n, g k w) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : HeisenbergGroupN n, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (F := g)
      (fun w ↦ |heisenbergHeatKernel n 1 w|)
      (fun k ↦ (continuous_heisenbergHeatKernel hn zero_lt_one).abs.aestronglyMeasurable.indicator
        (isClosed_le continuous_const continuous_koranyiNorm).measurableSet)
      (integrable_heisenbergHeatKernel hn zero_lt_one).abs
      (fun k ↦ Eventually.of_forall fun w ↦ by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ abs_nonneg _) w)
      (Eventually.of_forall fun w ↦ tendsto_atTop_of_eventually_const
        (i₀ := Nat.floor (koranyiNorm w) + 1) fun k hk ↦ by
          dsimp only [g]; rw [Set.indicator_of_notMem]
          simp only [Set.mem_ofPred_eq, not_le]
          exact (Nat.lt_floor_add_one (koranyiNorm w)).trans_le (by exact_mod_cast hk))
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨(max k 1 : ℕ), by positivity, ?_⟩
  have h1 := hk (max k 1) (le_max_left k 1)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun w ↦
    Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) w)] at h1

private theorem integral_tail_scale {n : ℕ} {t M : ℝ} (ht : 0 < t) :
    ∫ ζ : HeisenbergGroupN n,
      Set.indicator {ζ | M ≤ koranyiNorm ζ} (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ =
    ∫ w : HeisenbergGroupN n,
      Set.indicator {w | M / Real.sqrt t ≤ koranyiNorm w}
        (fun w ↦ |heisenbergHeatKernel n 1 w|) w := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hscale : (fun ζ : HeisenbergGroupN n ↦
      Set.indicator {ζ | M ≤ koranyiNorm ζ} (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ) =
      fun ζ ↦ t ^ (-(n + 1 : ℤ)) * Set.indicator {w | M / Real.sqrt t ≤ koranyiNorm w}
        (fun w ↦ |heisenbergHeatKernel n 1 w|) (dilation (Real.sqrt t)⁻¹ ζ) := by
    ext ζ
    have hk : M ≤ koranyiNorm ζ ↔ M / Real.sqrt t ≤ koranyiNorm (dilation (Real.sqrt t)⁻¹ ζ) := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hst), inv_mul_eq_div,
        div_le_div_iff_of_pos_right hst]
    by_cases h : M ≤ koranyiNorm ζ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hk.mp h),
        heisenbergHeatKernel_eq_unit n ht, abs_mul, abs_of_pos (zpow_pos ht _)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hk.mpr h), mul_zero]
  rw [hscale, integral_const_mul, integral_comp_dilation_real (inv_pos.mpr hst)]
  have hpow : t ^ (-(n + 1 : ℤ)) * (Real.sqrt t)⁻¹ ^ (-(2 * n + 2 : ℝ)) = 1 := by
    rw [Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, show ((1 / 2 : ℝ) * (2 * n + 2)) = ((n + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast,
      show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]
  rw [← mul_assoc, hpow, one_mul]

private theorem integral_tail_le_h1 {n : ℕ} (hn : 1 ≤ n) {t M M₀ : ℝ} (ht : 0 < t)
    (hM : M₀ ≤ M / Real.sqrt t) :
    ∫ ζ : HeisenbergGroupN n,
      Set.indicator {ζ | M ≤ koranyiNorm ζ} (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ ≤
    ∫ w : HeisenbergGroupN n,
      Set.indicator {w | M₀ ≤ koranyiNorm w} (fun w ↦ |heisenbergHeatKernel n 1 w|) w := by
  rw [integral_tail_scale ht]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun w ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
    ((integrable_heisenbergHeatKernel hn zero_lt_one).abs.indicator
      (isClosed_le continuous_const continuous_koranyiNorm).measurableSet)
    (Eventually.of_forall fun w ↦ ?_)
  by_cases h : M / Real.sqrt t ≤ koranyiNorm w
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hM.trans h)]
  · rw [Set.indicator_of_notMem h]; exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _

private theorem continuousWithinAt_heisenbergHeatSemigroup_zero {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    (hT : 0 < T) {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (η₀ : HeisenbergGroupN n) :
    ContinuousWithinAt (fun p : ℝ × HeisenbergGroupN n ↦ heisenbergHeatSemigroup n p.1 φ p.2)
      (Icc 0 T ×ˢ univ) (0, η₀) := by
  obtain ⟨Mφ, hMφ'⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hMφ : ∀ ξ, |φ ξ| ≤ Mφ := fun ξ ↦ by simpa [Real.norm_eq_abs] using hMφ' ξ
  have hMφ_nn : 0 ≤ Mφ := (abs_nonneg (φ 1)).trans (hMφ 1)
  have hmem0 : ((0 : ℝ), η₀) ∈ Icc 0 T ×ˢ (univ : Set (HeisenbergGroupN n)) :=
    ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hmem0, Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := ∫ w : HeisenbergGroupN n, |heisenbergHeatKernel n 1 w|
  have hL : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨δ₁, hδ₁, hφ_loc⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt
    (ε / (2 * (L + 1))) (by positivity)
  obtain ⟨M₀, hM₀, htail⟩ := tendsto_tail_abs_h1 hn (ε / (4 * (Mφ + 1))) (by positivity)
  let t_cut : ℝ := (δ₁ / (2 * M₀)) ^ 2
  refine ⟨min (δ₁ / 2) t_cut, lt_min (by linarith) (by positivity), fun ⟨⟨t, η⟩, ht, _⟩ hd ↦ ?_⟩
  simp only [Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hd
  have hη_dist : dist η η₀ < δ₁ / 2 := hd.2.trans_le (min_le_left _ _)
  have ht_lt : t < t_cut := by
    rw [abs_of_nonneg ht.1] at hd; exact hd.1.trans_le (min_le_right _ _)
  change dist (heisenbergHeatSemigroup n t φ η) (heisenbergHeatSemigroup n 0 φ η₀) < ε
  rw [heisenbergHeatSemigroup_zero]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [heisenbergHeatSemigroup_zero]
    exact (hφ_loc (hη_dist.trans (by linarith))).trans_le (div_le_self hε.le (by linarith))
  · rw [heisenbergHeatSemigroup_eq_right ht_pos, Real.dist_eq]
    have hint1 : Integrable (fun ζ ↦ φ (η * ζ⁻¹) * heisenbergHeatKernel n t ζ) :=
      ((integrable_heisenbergHeatKernel hn ht_pos).norm.const_mul Mφ).mono'
        ((hφ_cont.comp (continuous_const.mul continuous_inv)).mul
          (continuous_heisenbergHeatKernel hn ht_pos) |>.aestronglyMeasurable)
        (Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hMφ _) (abs_nonneg _))
    have hsub_eq : (∫ ζ, φ (η * ζ⁻¹) * heisenbergHeatKernel n t ζ) - φ η₀ =
        ∫ ζ, (φ (η * ζ⁻¹) - φ η₀) * heisenbergHeatKernel n t ζ := by
      rw [show (fun ζ ↦ (φ (η * ζ⁻¹) - φ η₀) * heisenbergHeatKernel n t ζ) =
          fun ζ ↦ φ (η * ζ⁻¹) * heisenbergHeatKernel n t ζ -
            φ η₀ * heisenbergHeatKernel n t ζ by ext ζ; ring,
        integral_sub hint1 ((integrable_heisenbergHeatKernel hn ht_pos).const_mul _),
        integral_const_mul, integral_heisenbergHeatKernel hn ht_pos, mul_one]
    rw [hsub_eq]
    let S : Set (HeisenbergGroupN n) := {ζ | δ₁ / 2 ≤ koranyiNorm ζ}
    have hS_meas : MeasurableSet S :=
      (isClosed_le continuous_const continuous_koranyiNorm).measurableSet
    have hpt : ∀ ζ : HeisenbergGroupN n,
        |(φ (η * ζ⁻¹) - φ η₀) * heisenbergHeatKernel n t ζ| ≤
          (ε / (2 * (L + 1))) * |heisenbergHeatKernel n t ζ| +
          (2 * Mφ) * S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ := fun ζ ↦ by
      rw [abs_mul]
      by_cases hζ : ζ ∈ S
      · rw [Set.indicator_of_mem hζ]
        have h2M : |φ (η * ζ⁻¹) - φ η₀| ≤ 2 * Mφ :=
          (abs_sub _ _).trans (by linarith [hMφ (η * ζ⁻¹), hMφ η₀])
        nlinarith [mul_le_mul_of_nonneg_right h2M (abs_nonneg (heisenbergHeatKernel n t ζ)),
          mul_nonneg (show 0 ≤ ε / (2 * (L + 1)) by positivity)
            (abs_nonneg (heisenbergHeatKernel n t ζ))]
      · rw [Set.indicator_of_notMem hζ, mul_zero, add_zero]
        have hkn : koranyiNorm ζ < δ₁ / 2 := not_le.mp (show ¬ δ₁ / 2 ≤ koranyiNorm ζ from hζ)
        have hd1 : dist (η * ζ⁻¹) η₀ < δ₁ := by
          calc dist (η * ζ⁻¹) η₀ ≤ dist (η * ζ⁻¹) η + dist η η₀ := dist_triangle _ _ _
            _ = koranyiNorm ζ + dist η η₀ := by rw [dist_eq, inv_mul_cancel_left, koranyiNorm_inv]
            _ < δ₁ := by linarith
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hφ_loc hd1).le)
          (abs_nonneg _)
    have hint_a := (integrable_heisenbergHeatKernel hn ht_pos).abs
    have hL_eq : ∫ ζ, |heisenbergHeatKernel n t ζ| = L := by
      simpa [koranyiNorm_nonneg] using integral_tail_scale (n := n) (M := 0) ht_pos
    have hle1 : |∫ ζ, (φ (η * ζ⁻¹) - φ η₀) * heisenbergHeatKernel n t ζ| ≤
        (ε / (2 * (L + 1))) * L +
        (2 * Mφ) * ∫ ζ, S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ := by
      refine (abs_integral_le_of_le (b := fun ζ ↦
          (ε / (2 * (L + 1))) * |heisenbergHeatKernel n t ζ| +
          (2 * Mφ) * S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ)
        ((hint_a.const_mul _).add ((hint_a.indicator hS_meas).const_mul _)) hpt).trans_eq ?_
      rw [integral_add (hint_a.const_mul _) ((hint_a.indicator hS_meas).const_mul _),
        integral_const_mul, integral_const_mul, hL_eq]
    have htail_le := integral_tail_le_h1 hn ht_pos (M := δ₁ / 2) (M₀ := M₀) (by
      have hst : Real.sqrt t < δ₁ / (2 * M₀) := (Real.sqrt_lt' (by positivity)).mpr ht_lt
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht_pos)]
      have h1 := mul_lt_mul_of_pos_left hst hM₀
      have h2 : M₀ * (δ₁ / (2 * M₀)) = δ₁ / 2 := by field_simp
      linarith)
    have h1 : (ε / (2 * (L + 1))) * L < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    have h2 : (2 * Mφ) * ∫ ζ, S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ < ε / 2 := by
      calc (2 * Mφ) * _ ≤ (2 * Mφ) * (ε / (4 * (Mφ + 1))) :=
            mul_le_mul_of_nonneg_left (htail_le.trans_lt htail).le (by positivity)
        _ < ε / 2 := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith

private theorem continuousOn_heisenbergHeatSemigroup_of_hasCompactSupport {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 < T) {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    ContinuousOn (fun p : ℝ × HeisenbergGroupN n ↦ heisenbergHeatSemigroup n p.1 φ p.2)
      (Icc 0 T ×ˢ univ) := by
  intro ⟨t₀, η₀⟩ ⟨ht₀, _⟩
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · exact continuousWithinAt_heisenbergHeatSemigroup_zero hn hT hφ_cont hφ_supp η₀
  · let U : Set (ℝ × ProdSpace n) := Ioi (0 : ℝ) ×ˢ univ
    let H : (ℝ × ProdSpace n) × ProdSpace n → ℝ := fun z ↦
      heisenbergHeatKernel n z.1.1 ((equivProd.symm z.2)⁻¹ * equivProd.symm z.1.2)
    have hH : ContinuousOn H (U ×ˢ univ) :=
      (continuousOn_heisenbergHeatKernel_prod hn).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((homeomorphProd.symm.continuous.comp continuous_snd).inv.mul
            (homeomorphProd.symm.continuous.comp
              (continuous_snd.comp continuous_fst)))).continuousOn
        fun z hz ↦ ⟨hz.1.1, mem_univ _⟩
    have hx₀ : (t₀, equivProd η₀) ∈ U := ⟨mem_Ioi.mpr ht₀_pos, mem_univ _⟩
    have hc0 := continuousAt_integral_compact_on hφ_cont hφ_supp (isOpen_Ioi.prod isOpen_univ)
      hx₀ hH
    let toP : ℝ × HeisenbergGroupN n → ℝ × ProdSpace n := fun p ↦ (p.1, homeomorphProd p.2)
    have htoP : ContinuousAt toP (t₀, η₀) :=
      (continuous_fst.prodMk (homeomorphProd.continuous.comp continuous_snd)).continuousAt
    refine ((ContinuousAt.comp (x := (t₀, η₀)) (by simpa [toP] using hc0) htoP).congr
      ?_).continuousWithinAt
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨mem_Ioi.mpr ht₀_pos, mem_univ η₀⟩]
      with p hp
    simp only [Function.comp_apply, toP, H]
    exact (heisenbergHeatSemigroup_of_pos (mem_Ioi.mp hp.1) φ p.2).symm

private theorem vanish_heisenbergHeatSemigroup_of_hasCompactSupport {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      R < koranyiNorm η → |heisenbergHeatSemigroup n t φ η| < ε := by
  intro ε hε
  obtain ⟨Mφ, hMφ'⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hMφ : ∀ ξ, |φ ξ| ≤ Mφ := fun ξ ↦ by simpa [Real.norm_eq_abs] using hMφ' ξ
  have hMφ_nn : 0 ≤ Mφ := (abs_nonneg (φ 1)).trans (hMφ 1)
  obtain ⟨Rφ, _, hKRφ⟩ := exists_subset_closedBall_of_isCompact hφ_supp
  obtain ⟨M₀, hM₀, htail⟩ := tendsto_tail_abs_h1 hn (ε / (Mφ + 1)) (by positivity)
  refine ⟨Rφ + M₀ * Real.sqrt T, fun t ht η hη ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [heisenbergHeatSemigroup_zero]
    have hnot : η ∉ tsupport φ := fun h ↦ by
      have hk : koranyiNorm η ≤ Rφ := by simpa [Metric.mem_closedBall, dist_eq] using hKRφ h
      linarith [mul_nonneg hM₀.le (Real.sqrt_nonneg T)]
    rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]; exact hε
  · rw [heisenbergHeatSemigroup_eq_right ht_pos]
    let S : Set (HeisenbergGroupN n) := {ζ | M₀ * Real.sqrt T ≤ koranyiNorm ζ}
    have hS_meas : MeasurableSet S :=
      (isClosed_le continuous_const continuous_koranyiNorm).measurableSet
    have hpt : ∀ ζ : HeisenbergGroupN n,
        |φ (η * ζ⁻¹) * heisenbergHeatKernel n t ζ| ≤
          Mφ * S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ := fun ζ ↦ by
      by_cases hmem : η * ζ⁻¹ ∈ tsupport φ
      · have hk1 : koranyiNorm (η * ζ⁻¹) ≤ Rφ := by
          simpa [Metric.mem_closedBall, dist_eq] using hKRφ hmem
        have hk2 : koranyiNorm η ≤ koranyiNorm (η * ζ⁻¹) + koranyiNorm ζ := by
          simpa [mul_assoc] using koranyiNorm_mul_le (η * ζ⁻¹) ζ
        rw [Set.indicator_of_mem (show ζ ∈ S by simp only [S, Set.mem_ofPred_eq]; linarith),
          abs_mul]
        exact mul_le_mul_of_nonneg_right (hMφ _) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hmem, zero_mul, abs_zero]
        exact mul_nonneg hMφ_nn (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
    have hle1 : |∫ ζ, φ (η * ζ⁻¹) * heisenbergHeatKernel n t ζ| ≤
        Mφ * ∫ ζ, S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ :=
      (abs_integral_le_of_le
        (b := fun ζ ↦ Mφ * S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ)
        (((integrable_heisenbergHeatKernel hn ht_pos).abs.indicator hS_meas).const_mul Mφ)
        hpt).trans_eq (integral_const_mul _ _)
    have hle2 := integral_tail_le_h1 hn ht_pos (M := M₀ * Real.sqrt T) (M₀ := M₀) (by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht_pos)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hM₀.le)
    have hlt : Mφ * ∫ ζ, S.indicator (fun ζ ↦ |heisenbergHeatKernel n t ζ|) ζ < ε := by
      calc Mφ * _ ≤ Mφ * (ε / (Mφ + 1)) :=
            mul_le_mul_of_nonneg_left (hle2.trans_lt htail).le hMφ_nn
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith

private theorem c2_subLaplacian_heisenbergHeatSemigroup {n : ℕ} (hn : 1 ≤ n)
    {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {t : ℝ} (ht_pos : 0 < t) (η : HeisenbergGroupN n) :
    ContDiffAt ℝ 2 (heisenbergHeatSemigroup n t φ ∘ equivProd.symm) (equivProd η) ∧
    subLaplacian (heisenbergHeatSemigroup n t φ) η =
      ∫ ξ, φ ξ * subLaplacian (heisenbergHeatKernel n t) (ξ⁻¹ * η) := by
  let H : ProdSpace n × ProdSpace n → ℝ := fun z ↦
    heisenbergHeatKernel n t ((equivProd.symm z.2)⁻¹ * equivProd.symm z.1)
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ univ) := by
    have heq : H = (heisenbergHeatKernel n t ∘ equivProd.symm) ∘
        fun z : ProdSpace n × ProdSpace n ↦
          equivProd ((equivProd.symm z.2)⁻¹ * equivProd.symm z.1) := by
      funext z; simp only [H, Function.comp_apply, Equiv.symm_apply_apply]
    rw [heq]
    exact ((contDiff_heisenbergHeatKernel_space hn ht_pos).comp
      (contDiff_inv_mul_prodSpace n)).contDiffOn
  let H' : ProdSpace n × ProdSpace n → (ProdSpace n →L[ℝ] ℝ) :=
    fun z ↦ fderiv ℝ (fun p' ↦ H (p', z.2)) z.1
  have hH' : ContDiffOn ℝ ∞ H' (univ ×ˢ univ) := contDiffOn_fderiv_fst isOpen_univ hH
  let H'' : ProdSpace n × ProdSpace n → (ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ) :=
    fun z ↦ fderiv ℝ (fun p' ↦ H' (p', z.2)) z.1
  have hH'' : ContDiffOn ℝ ∞ H'' (univ ×ˢ univ) := contDiffOn_fderiv_fst isOpen_univ hH'
  let g0 : ProdSpace n → ℝ := fun p ↦ ∫ ξ, φ ξ • H (p, equivProd ξ)
  let g1 : ProdSpace n → (ProdSpace n →L[ℝ] ℝ) := fun p ↦ ∫ ξ, φ ξ • H' (p, equivProd ξ)
  let g2 : ProdSpace n → (ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ) :=
    fun p ↦ ∫ ξ, φ ξ • H'' (p, equivProd ξ)
  have hd0 : ∀ p, HasFDerivAt g0 (g1 p) p := fun p ↦
    (hasFDerivAt_integral_compact_smooth_on hφ_cont hφ_supp isOpen_univ (mem_univ p) hH).2
  have hd1_full := fun p ↦
    hasFDerivAt_integral_compact_smooth_on hφ_cont hφ_supp isOpen_univ (mem_univ p) hH'
  have hg1_eq : fderiv ℝ g0 = g1 := funext fun p ↦ (hd0 p).fderiv
  have hg2_eq : fderiv ℝ g1 = g2 := funext fun p ↦ (hd1_full p).2.fderiv
  have hc1_g1 : ContDiff ℝ 1 g1 := by
    rw [contDiff_one_iff_fderiv, hg2_eq]
    exact ⟨fun p ↦ (hd1_full p).2.differentiableAt,
      continuous_iff_continuousAt.mpr fun p ↦
        continuousAt_integral_compact_on hφ_cont hφ_supp isOpen_univ (mem_univ p) hH''.continuousOn⟩
  have hc2_g0 : ContDiff ℝ 2 g0 := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv, hg1_eq]
    exact ⟨fun p ↦ (hd0 p).differentiableAt, by simp, hc1_g1⟩
  have heq : heisenbergHeatSemigroup n t φ ∘ equivProd.symm = g0 := by
    funext p; simp only [Function.comp_apply, g0, H, smul_eq_mul,
      heisenbergHeatSemigroup_of_pos ht_pos, Equiv.symm_apply_apply]
  have hc2_at : ContDiffAt ℝ 2 (heisenbergHeatSemigroup n t φ ∘ equivProd.symm) (equivProd η) := by
    rw [heq]; exact hc2_g0.contDiffAt
  refine ⟨hc2_at, ?_⟩
  rw [subLaplacian_eq_clm hc2_at, heq, hg1_eq, hg2_eq,
    ← (subLaplacianCLM η).integral_comp_comm (hd1_full (equivProd η)).1]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [map_smul, smul_eq_mul]
  congr 1
  let kξ : HeisenbergGroupN n → ℝ := fun w ↦ heisenbergHeatKernel n t (ξ⁻¹ * w)
  have hk_eq : kξ ∘ equivProd.symm = fun p ↦ H (p, equivProd ξ) := by
    funext p; simp only [Function.comp_apply, kξ, H, Equiv.symm_apply_apply]
  have hk_c2 : ContDiff ℝ ∞ (kξ ∘ equivProd.symm) := by
    rw [hk_eq]
    exact hH.comp_contDiff (contDiff_id.prodMk (contDiff_const (c := equivProd ξ)))
      fun _ ↦ ⟨mem_univ _, mem_univ _⟩
  have hsub : subLaplacian kξ η = subLaplacian (heisenbergHeatKernel n t) (ξ⁻¹ * η) :=
    subLaplacian_comp_mul_left (heisenbergHeatKernel n t) ξ⁻¹ η
  rw [← hsub, subLaplacian_eq_clm (hk_c2.contDiffAt.of_le (by simp)), hk_eq]

private theorem heatEq_heisenbergHeatSemigroup_of_hasCompactSupport {n : ℕ} (hn : 1 ≤ n)
    {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {t : ℝ} (ht_pos : 0 < t) (η : HeisenbergGroupN n) :
    DifferentiableAt ℝ (fun s ↦ heisenbergHeatSemigroup n s φ η) t ∧
    deriv (fun s ↦ heisenbergHeatSemigroup n s φ η) t =
      subLaplacian (heisenbergHeatSemigroup n t φ) η := by
  let Ft : ℝ × ProdSpace n → ℝ := fun z ↦
    heisenbergHeatKernel n z.1 ((equivProd.symm z.2)⁻¹ * η)
  have hFt_smooth : ContDiffOn ℝ ∞ Ft (Ioi (0 : ℝ) ×ˢ univ) := by
    have heq : Ft = (fun q : ℝ × ProdSpace n ↦ heisenbergHeatKernel n q.1 (equivProd.symm q.2)) ∘
        fun z : ℝ × ProdSpace n ↦
          (z.1, equivProd ((equivProd.symm z.2)⁻¹ * equivProd.symm (equivProd η))) := by
      funext z; simp only [Ft, Function.comp_apply, Equiv.symm_apply_apply]
    rw [heq]
    exact (contDiffOn_heisenbergHeatKernel hn).comp
      (contDiff_fst.prodMk ((contDiff_inv_mul_prodSpace n).comp
        ((contDiff_const (c := equivProd η)).prodMk contDiff_snd))).contDiffOn
      fun z (hz : z ∈ Ioi (0 : ℝ) ×ˢ univ) ↦ ⟨hz.1, mem_univ _⟩
  obtain ⟨hint, hfd⟩ := hasFDerivAt_integral_compact_smooth_on hφ_cont hφ_supp isOpen_Ioi
    (mem_Ioi.mpr ht_pos) hFt_smooth
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hev_t : (fun s ↦ heisenbergHeatSemigroup n s φ η) =ᶠ[𝓝 t]
      fun s ↦ ∫ ξ, φ ξ * Ft (s, equivProd ξ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
    rw [heisenbergHeatSemigroup_of_pos (mem_Ioi.mp hs)]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only [Ft, Equiv.symm_apply_apply])
  have hdt : HasDerivAt (fun s ↦ heisenbergHeatSemigroup n s φ η)
      (∫ ξ, φ ξ * deriv (fun s ↦ heisenbergHeatKernel n s (ξ⁻¹ * η)) t) t := by
    refine ((by simpa only [smul_eq_mul] using hfd.hasDerivAt :
      HasDerivAt (fun s ↦ ∫ ξ, φ ξ * Ft (s, equivProd ξ)) _ t).congr_of_eventuallyEq
      hev_t).congr_deriv ?_
    rw [show (∫ ξ, φ ξ • fderiv ℝ (fun x ↦ Ft (x, equivProd ξ)) t) 1 =
        eval1 (∫ ξ, φ ξ • fderiv ℝ (fun x ↦ Ft (x, equivProd ξ)) t) from rfl,
      ← eval1.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [eval1, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
      fderiv_apply_one_eq_deriv]
    congr 2
  refine ⟨hdt.differentiableAt, ?_⟩
  rw [hdt.deriv, (c2_subLaplacian_heisenbergHeatSemigroup hn hφ_cont hφ_supp ht_pos η).2]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [heatEq_heisenbergHeatKernel hn ht_pos])

end CompactConvolution

/-! ### 3. Nonnegativity and Unit $L^1$ Mass -/

section Nonnegativity

/-- **Nonnegativity** of the Gaveau–Hulanicki heat kernel: $h_t(\eta) \ge 0$ for all $n \ge 1$,
$t \in \mathbb{R}$, and $\eta \in \mathbf{H}_n$. -/
theorem heisenbergHeatKernel_nonneg {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (η : HeisenbergGroupN n) :
    0 ≤ heisenbergHeatKernel n t η := by
  rcases le_or_gt t 0 with ht | ht
  · rw [heisenbergHeatKernel_of_nonpos ht]
  by_contra hlt; push Not at hlt
  have hcont : Continuous (fun ξ : HeisenbergGroupN n ↦ heisenbergHeatKernel n t (ξ⁻¹ * η)) :=
    (continuous_heisenbergHeatKernel hn ht).comp (continuous_inv.mul continuous_const)
  obtain ⟨δ, hδ, hneg⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 1))
    (-heisenbergHeatKernel n t η) (by linarith)
  let φ : HeisenbergGroupN n → ℝ := fun ξ ↦ max 0 (1 - koranyiNorm ξ / δ)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub (continuous_koranyiNorm.div_const δ))
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_one δ) fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ; by_contra hnot
    have hgt : δ < koranyiNorm ξ := by simpa [Metric.mem_closedBall, dist_eq] using hnot
    exact hξ (max_eq_left (by rw [sub_nonpos, one_le_div hδ]; exact hgt.le))
  have hnn := parabolic_nonneg_of_heatEq ht
    (continuousOn_heisenbergHeatSemigroup_of_hasCompactSupport hn ht hφ_cont hφ_supp)
    (fun r hr ξ ↦ (c2_subLaplacian_heisenbergHeatSemigroup hn hφ_cont hφ_supp hr.1 ξ).1)
    (fun r hr ξ ↦ (heatEq_heisenbergHeatSemigroup_of_hasCompactSupport hn hφ_cont hφ_supp hr.1 ξ).1)
    (fun r hr ξ ↦ (heatEq_heisenbergHeatSemigroup_of_hasCompactSupport hn hφ_cont hφ_supp hr.1 ξ).2)
    (fun ξ ↦ by rw [heisenbergHeatSemigroup_zero]; exact le_max_left _ _)
    (vanish_heisenbergHeatSemigroup_of_hasCompactSupport hn hφ_cont hφ_supp)
    t ⟨ht.le, le_rfl⟩ η
  rw [heisenbergHeatSemigroup_of_pos ht] at hnn
  have hpos := integral_pos_of_nonneg_ne_zero (f := fun ξ ↦
      -(φ ξ * heisenbergHeatKernel n t (ξ⁻¹ * η))) (x := 1)
    (hφ_cont.mul hcont).neg
    (integrable_smul_of_hasCompactSupport hφ_cont hφ_supp hcont).neg
    (fun ξ ↦ by
      by_cases h1 : koranyiNorm ξ < δ
      · have hd1 : dist ξ (1 : HeisenbergGroupN n) < δ := by simpa [dist_eq] using h1
        have hval := hneg hd1; rw [Real.dist_eq] at hval
        have hlt_ξ : heisenbergHeatKernel n t (ξ⁻¹ * η) < 0 := by
          have := (abs_lt.mp hval).2; simp only [inv_one, one_mul] at this; linarith
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hlt_ξ.le)
      · have hφ0 : φ ξ = 0 := max_eq_left (by rw [sub_nonpos, one_le_div hδ]; exact not_lt.mp h1)
        simp [hφ0])
    (by simp [φ, hlt.ne])
  rw [integral_neg] at hpos; linarith

/-- Unit $L^1$ norm of the Gaveau–Hulanicki heat kernel:
$\int_{\mathbf{H}_n} |h_t(\eta)|\,d\eta = 1$ for $n \ge 1$ and $t > 0$. -/
theorem integral_abs_heisenbergHeatKernel_eq_one {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∫ η : HeisenbergGroupN n, |heisenbergHeatKernel n t η| = 1 := by
  simp_rw [abs_of_nonneg (heisenbergHeatKernel_nonneg hn t _)]
  exact integral_heisenbergHeatKernel hn ht

end Nonnegativity

/-! ### 4. Convolution Semigroup Identity -/

section ConvolutionSemigroup

private theorem vanish_heisenbergHeatKernel_shift {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    ∀ ε > 0, ∃ R : ℝ, ∀ r ∈ Icc 0 t, ∀ ξ : HeisenbergGroupN n,
      R < koranyiNorm ξ → |heisenbergHeatKernel n (s + r) ξ| < ε := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := abs_heisenbergHeatKernel_le hn
  intro ε hε
  let M : ℝ := C₀ * s ^ (-(n + 1 : ℤ))
  have hM : 0 < M := mul_pos hC₀ (zpow_pos hs _)
  refine ⟨Real.sqrt (40 * (s + t) * max 1 (Real.log (2 * M / ε))), fun r hr ξ hξ ↦ ?_⟩
  have hsr : 0 < s + r := by linarith [hr.1]
  have hzp : (s + r) ^ (-(n + 1 : ℤ)) ≤ s ^ (-(n + 1 : ℤ)) := by
    rw [show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hs.le (by linarith [hr.1]) (n + 1))
  have hsq : 40 * (s + t) * max 1 (Real.log (2 * M / ε)) < koranyiNorm ξ ^ 2 := by
    calc _ = (Real.sqrt (40 * (s + t) * max 1 (Real.log (2 * M / ε)))) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ < koranyiNorm ξ ^ 2 := pow_lt_pow_left₀ hξ (Real.sqrt_nonneg _) (by norm_num)
  have hexp : Real.exp (-koranyiNorm ξ ^ 2 / (40 * (s + r))) < ε / (2 * M) := by
    rw [← Real.exp_log (show 0 < ε / (2 * M) by positivity), Real.exp_lt_exp]
    have hlog : -Real.log (2 * M / ε) = Real.log (ε / (2 * M)) := by
      rw [Real.log_div (by positivity) hε.ne', Real.log_div hε.ne' (by positivity)]; ring
    rw [← hlog, neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
    have h1 : 40 * (s + r) * Real.log (2 * M / ε) ≤
        40 * (s + r) * max 1 (Real.log (2 * M / ε)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have h2 : 40 * (s + r) * max 1 (Real.log (2 * M / ε)) ≤
        40 * (s + t) * max 1 (Real.log (2 * M / ε)) :=
      mul_le_mul_of_nonneg_right (by linarith [hr.2])
        (by linarith [le_max_left (1 : ℝ) (Real.log (2 * M / ε))])
    linarith
  refine (hbd₀ hsr ξ).trans_lt ?_
  have h1 : C₀ * (s + r) ^ (-(n + 1 : ℤ)) ≤ M := mul_le_mul_of_nonneg_left hzp hC₀.le
  have h2 : M * Real.exp (-koranyiNorm ξ ^ 2 / (40 * (s + r))) < ε / 2 := by
    calc M * _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hexp hM
      _ = ε / 2 := by field_simp
  nlinarith [Real.exp_pos (-koranyiNorm ξ ^ 2 / (40 * (s + r)))]

private theorem heisenbergHeatKernel_conv_le {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (w : HeisenbergGroupN n) :
    ∫ ζ : HeisenbergGroupN n, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w) ≤
      heisenbergHeatKernel n (s + t) w := by
  obtain ⟨C₀, _, hbd⟩ := abs_heisenbergHeatKernel_le_time hn
  let χ : ℕ → HeisenbergGroupN n → ℝ := fun k ζ ↦ max 0 (min 1 ((k : ℝ) + 1 - koranyiNorm ζ))
  have hle_k : ∀ k : ℕ,
      ∫ ζ, χ k ζ * heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w) ≤
        heisenbergHeatKernel n (s + t) w := fun k ↦ by
    let φ : HeisenbergGroupN n → ℝ := fun ζ ↦ χ k ζ * heisenbergHeatKernel n s ζ
    have hχ_cont : Continuous (χ k) :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_koranyiNorm))
    have hφ_cont : Continuous φ := hχ_cont.mul (continuous_heisenbergHeatKernel hn hs)
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_one ((k : ℝ) + 1))
        fun ζ hζ ↦ ?_
      rw [Function.mem_support] at hζ; by_contra hnot
      have hgt : (k : ℝ) + 1 < koranyiNorm ζ := by
        simpa [Metric.mem_closedBall, dist_eq] using hnot
      have hχ0 : χ k ζ = 0 :=
        max_eq_left (min_le_of_right_le (by linarith : (k : ℝ) + 1 - koranyiNorm ζ ≤ 0))
      exact hζ (by dsimp only [φ]; rw [hχ0, zero_mul])
    let u : ℝ → HeisenbergGroupN n → ℝ := fun r ξ ↦
      heisenbergHeatKernel n (s + r) ξ - heisenbergHeatSemigroup n r φ ξ
    have hcont_h : ContinuousOn (fun p : ℝ × HeisenbergGroupN n ↦
        heisenbergHeatKernel n (s + p.1) p.2) (Icc 0 t ×ˢ univ) := by
      let shift : ℝ × HeisenbergGroupN n → ℝ × HeisenbergGroupN n := fun p ↦ (s + p.1, p.2)
      have hshift : Continuous shift :=
        ((continuous_const (y := s)).add continuous_fst).prodMk continuous_snd
      exact (continuousOn_heisenbergHeatKernel_prod hn).comp hshift.continuousOn
        fun p hp ↦ ⟨mem_Ioi.mpr (by dsimp only [shift]; linarith [hp.1.1]), mem_univ _⟩
    have hc2_h : ∀ r ∈ Ioc 0 t, ∀ ξ : HeisenbergGroupN n,
        ContDiffAt ℝ 2 (heisenbergHeatKernel n (s + r) ∘ equivProd.symm) (equivProd ξ) :=
      fun r hr ξ ↦ ((contDiff_heisenbergHeatKernel_space hn (by linarith [hr.1])).of_le
        (by simp)).contDiffAt
    have hdiff_h : ∀ r ∈ Ioc 0 t, ∀ ξ : HeisenbergGroupN n,
        DifferentiableAt ℝ (fun r' ↦ heisenbergHeatKernel n (s + r') ξ) r := fun r hr ξ ↦
      (((contDiffOn_heisenbergHeatKernel_time hn ξ).contDiffAt
        (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith [hr.1])))).differentiableAt (by simp)).comp
        r (differentiableAt_id.const_add s)
    have hu_nn := parabolic_nonneg_of_heatEq (u := u) ht
      (hcont_h.sub (continuousOn_heisenbergHeatSemigroup_of_hasCompactSupport hn ht hφ_cont
        hφ_supp))
      (fun r hr ξ ↦ (hc2_h r hr ξ).sub
        (c2_subLaplacian_heisenbergHeatSemigroup hn hφ_cont hφ_supp hr.1 ξ).1)
      (fun r hr ξ ↦ (hdiff_h r hr ξ).sub
        (heatEq_heisenbergHeatSemigroup_of_hasCompactSupport hn hφ_cont hφ_supp hr.1 ξ).1)
      (fun r hr ξ ↦ by
        have hφ_eq := heatEq_heisenbergHeatSemigroup_of_hasCompactSupport hn hφ_cont hφ_supp hr.1 ξ
        change deriv ((fun r' ↦ heisenbergHeatKernel n (s + r') ξ) -
            fun r' ↦ heisenbergHeatSemigroup n r' φ ξ) r =
          subLaplacian (fun ξ' ↦ heisenbergHeatKernel n (s + r) ξ' -
            heisenbergHeatSemigroup n r φ ξ') ξ
        rw [deriv_sub (hdiff_h r hr ξ) hφ_eq.1, hφ_eq.2,
          deriv_comp_const_add (a := s) (f := fun u' ↦ heisenbergHeatKernel n u' ξ),
          heatEq_heisenbergHeatKernel hn (by linarith [hr.1]),
          subLaplacian_sub_of_contDiffAt (hc2_h r hr ξ)
            (c2_subLaplacian_heisenbergHeatSemigroup hn hφ_cont hφ_supp hr.1 ξ).1])
      (fun ξ ↦ by
        dsimp only [u]; rw [add_zero, heisenbergHeatSemigroup_zero, sub_nonneg]
        exact (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
          (heisenbergHeatKernel_nonneg hn s ξ)).trans_eq (one_mul _))
      (fun ε hε ↦ by
        obtain ⟨R₁, hR₁⟩ := vanish_heisenbergHeatKernel_shift hn hs ht (ε / 2) (by linarith)
        obtain ⟨R₂, hR₂⟩ := vanish_heisenbergHeatSemigroup_of_hasCompactSupport (T := t) hn
          hφ_cont hφ_supp (ε / 2) (by linarith)
        refine ⟨max R₁ R₂, fun r hr ξ hξ ↦ (abs_sub _ _).trans_lt ?_⟩
        linarith [hR₁ r hr ξ ((le_max_left R₁ R₂).trans_lt hξ),
          hR₂ r hr ξ ((le_max_right R₁ R₂).trans_lt hξ)])
      t ⟨ht.le, le_rfl⟩ w
    dsimp only [u] at hu_nn; rw [heisenbergHeatSemigroup_of_pos ht] at hu_nn; linarith
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence
    (F := fun k ζ ↦ χ k ζ * heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w))
    (fun ζ ↦ C₀ * t ^ (-(n + 1 : ℤ)) * heisenbergHeatKernel n s ζ)
    (fun k ↦ (((continuous_const.max (continuous_const.min
      (continuous_const.sub continuous_koranyiNorm))).mul
      (continuous_heisenbergHeatKernel hn hs)).mul
      ((continuous_heisenbergHeatKernel hn ht).comp
        (continuous_inv.mul continuous_const))).aestronglyMeasurable)
    ((integrable_heisenbergHeatKernel hn hs).const_mul _)
    (fun k ↦ Eventually.of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (le_max_left _ _), abs_of_nonneg (heisenbergHeatKernel_nonneg hn s ζ)]
      have h1 : χ k ζ * heisenbergHeatKernel n s ζ ≤ heisenbergHeatKernel n s ζ :=
        (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
          (heisenbergHeatKernel_nonneg hn s ζ)).trans_eq (one_mul _)
      linarith [mul_le_mul h1 (hbd ht le_rfl (ζ⁻¹ * w)) (abs_nonneg _)
        (heisenbergHeatKernel_nonneg hn s ζ)])
    (Eventually.of_forall fun ζ ↦ tendsto_atTop_of_eventually_const
      (i₀ := Nat.floor (koranyiNorm ζ) + 1) fun k hk ↦ by
        have hk_ge : koranyiNorm ζ ≤ (k : ℝ) :=
          (Nat.lt_floor_add_one (koranyiNorm ζ)).le.trans (by exact_mod_cast hk)
        rw [show χ k ζ = 1 by dsimp only [χ]; rw [min_eq_left (by linarith),
          max_eq_right zero_le_one], one_mul])) (Eventually.of_forall hle_k)

private theorem integral_heisenbergHeatKernel_conv {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    ∫ w : HeisenbergGroupN n,
      ∫ ζ : HeisenbergGroupN n, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w) =
      1 := by
  have : SigmaFinite (volume : Measure (HeisenbergGroupN n)) := by
    rw [← haarMeasure_eq_volume]; infer_instance
  let μH : Measure (HeisenbergGroupN n) := volume
  have hprod_int : Integrable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦
      heisenbergHeatKernel n s p.1 * heisenbergHeatKernel n t p.2) (μH.prod μH) :=
    (integrable_heisenbergHeatKernel hn hs).mul_prod (integrable_heisenbergHeatKernel hn ht)
  let shear : HeisenbergGroupN n × HeisenbergGroupN n → HeisenbergGroupN n × HeisenbergGroupN n :=
    fun p ↦ (p.1, p.1⁻¹ * p.2)
  have hshear_meas : Measurable shear :=
    continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd) |>.measurable
  have hmp_shear : MeasurePreserving shear (μH.prod μH) (μH.prod μH) := by
    refine ⟨hshear_meas, (Measure.prod_eq (μ := μH) (ν := μH)
      (μν := Measure.map shear (μH.prod μH)) fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply hshear_meas (hA.prod hB), Measure.prod_apply (hshear_meas (hA.prod hB))]
    have hsec : ∀ ζ : HeisenbergGroupN n,
        μH (Prod.mk ζ ⁻¹' (shear ⁻¹' (A ×ˢ B))) = A.indicator (fun _ ↦ μH B) ζ := fun ζ ↦ by
      by_cases hζ : ζ ∈ A
      · rw [Set.indicator_of_mem hζ,
          show Prod.mk ζ ⁻¹' (shear ⁻¹' (A ×ˢ B)) = (fun w ↦ ζ⁻¹ * w) ⁻¹' B by
            ext w; simp [shear, hζ]]
        exact measure_preimage_mul μH ζ⁻¹ B
      · rw [Set.indicator_of_notMem hζ,
          show Prod.mk ζ ⁻¹' (shear ⁻¹' (A ×ˢ B)) = ∅ by ext w; simp [shear, hζ], measure_empty]
    simp_rw [hsec]; rw [lintegral_indicator hA, setLIntegral_const, mul_comm]
  have hjoint : Integrable (Function.uncurry fun w ζ : HeisenbergGroupN n ↦
      heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w)) (μH.prod μH) :=
    (Measure.measurePreserving_swap (μ := μH) (ν := μH)).integrable_comp_of_integrable
      (hmp_shear.integrable_comp_of_integrable hprod_int)
  change ∫ w : HeisenbergGroupN n,
      (∫ ζ : HeisenbergGroupN n,
        heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w) ∂μH) ∂μH = 1
  rw [integral_integral_swap hjoint, integral_congr_ae (Eventually.of_forall fun ζ ↦ by
    rw [integral_const_mul, integral_mul_left_eq_self (heisenbergHeatKernel n t) ζ⁻¹,
      integral_heisenbergHeatKernel hn ht, mul_one])]
  exact integral_heisenbergHeatKernel hn hs

/-- **Convolution semigroup property** of the Gaveau–Hulanicki heat kernel:
for every $n \ge 1$, $s > 0$, $t > 0$, and $\eta \in \mathbf{H}_n$,
$$\int_{\mathbf{H}_n} h_s(\zeta)\, h_t(\zeta^{-1} \eta)\, d\zeta = h_{s+t}(\eta).$$ -/
theorem heisenbergHeatKernel_conv {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    ∫ ζ : HeisenbergGroupN n, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
      heisenbergHeatKernel n (s + t) η := by
  obtain ⟨C₀, _, hbd⟩ := abs_heisenbergHeatKernel_le_time hn
  let f : HeisenbergGroupN n → ℝ := fun w ↦
    ∫ ζ : HeisenbergGroupN n, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w)
  have hle_all : ∀ w : HeisenbergGroupN n, f w ≤ heisenbergHeatKernel n (s + t) w :=
    heisenbergHeatKernel_conv_le hn hs ht
  have hf_cont : Continuous f :=
    continuous_of_dominated (bound := fun ζ ↦ C₀ * t ^ (-(n + 1 : ℤ)) * heisenbergHeatKernel n s ζ)
      (fun w ↦ ((continuous_heisenbergHeatKernel hn hs).mul
        ((continuous_heisenbergHeatKernel hn ht).comp
          (continuous_inv.mul continuous_const))).aestronglyMeasurable)
      (fun w ↦ Eventually.of_forall fun ζ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn s ζ)]
        linarith [mul_le_mul_of_nonneg_left (hbd ht le_rfl (ζ⁻¹ * w))
          (heisenbergHeatKernel_nonneg hn s ζ)])
      ((integrable_heisenbergHeatKernel hn hs).const_mul _)
      (Eventually.of_forall fun ζ ↦ continuous_const.mul
        ((continuous_heisenbergHeatKernel hn ht).comp (continuous_const.mul continuous_id)))
  have hf_nn : ∀ w, 0 ≤ f w := fun w ↦ integral_nonneg fun ζ ↦
    mul_nonneg (heisenbergHeatKernel_nonneg hn s ζ) (heisenbergHeatKernel_nonneg hn t _)
  have hf_int : Integrable f :=
    (integrable_heisenbergHeatKernel hn (add_pos hs ht)).mono' hf_cont.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn w)]; exact hle_all w)
  have hdiff_int0 : ∫ w : HeisenbergGroupN n, (heisenbergHeatKernel n (s + t) w - f w) = 0 := by
    rw [integral_sub (integrable_heisenbergHeatKernel hn (add_pos hs ht)) hf_int,
      integral_heisenbergHeatKernel hn (add_pos hs ht),
      integral_heisenbergHeatKernel_conv hn hs ht, sub_self]
  by_contra hne
  have hpos := integral_pos_of_nonneg_ne_zero
    (f := fun w ↦ heisenbergHeatKernel n (s + t) w - f w) (x := η)
    ((continuous_heisenbergHeatKernel hn (add_pos hs ht)).sub hf_cont)
    ((integrable_heisenbergHeatKernel hn (add_pos hs ht)).sub hf_int)
    (fun w ↦ sub_nonneg.mpr (hle_all w)) (sub_ne_zero.mpr (Ne.symm hne))
  linarith

end ConvolutionSemigroup

end HeisenbergGroupN
