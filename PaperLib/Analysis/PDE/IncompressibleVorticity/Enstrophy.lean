module

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Nonuniqueness

import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Three-Dimensional Vorticity Enstrophy, Integration by Parts, and Tychonoff Shear-Flow Lift

Whole-space $L^2$ vorticity enstrophy estimates, classical integration-by-parts identities on
$\mathbb{R}^3$, automatic $C^2$ pressure regularity bootstrapping, the $L^2$ enstrophy Grönwall
inequality, persistence of irrotationality under $H^2$ domination or locally uniform compact
vorticity support, and the 3D Navier–Stokes Tychonoff shear-flow lift exhibiting sharpness of the
growth and support hypotheses.

## Main declarations

* `vorticityEnstrophyField`: $L^2$ vorticity enstrophy functional
  $\mathcal{E}(w) = \frac{1}{2} \int_{\mathbb{R}^3} \|w(x)\|^2\,dx$, with `_def`, `_apply`,
  nonnegativity, zero characterization, and positive non-vacuity witness
  `exists_vorticityEnstrophyField_pos`.
* `integral_fderiv_single_eq_zero_of_hasCompactSupport`,
  `integral_spatialDiv_eq_zero_of_hasCompactSupport`, `integral_spatialDiv_eq_zero`,
  `integral_fderiv_single_eq_zero`: whole-space vanishing of integrals of partial derivatives and
  divergences for compactly supported or integrable $C^1$ fields.
* `spatialDiv_norm_sq_smul_eq_two_inner_spatialConvection`, `spatialDiv_coord_smul_gradient_eq`,
  `integral_inner_spatialConvection_self_eq_zero`, `integral_inner_laplacian_eq_neg_sum_sq`,
  `integral_inner_laplacian_nonpos`, `abs_inner_spatialConvection_le_mul_norm_sq`,
  `inner_spatialConvection_le_mul_norm_sq`: transport skew-symmetry, viscous dissipation, and
  pointwise vortex-stretching bounds.
* `contDiff_pressure_of_isClassicalNavierStokes3D`: automatic $C^2$ spatial pressure regularity
  from `IsClassicalNavierStokes3D` and joint $C^3$ velocity.
* `continuousOn_vorticityEnstrophyField`, `hasDerivAt_vorticityEnstrophyField`,
  `deriv_vorticityEnstrophyField_eq`, `deriv_vorticityEnstrophyField_le`,
  `vorticityEnstrophy_le_mul_exp_of_support_bound`, `vorticityEnstrophy_le_mul_exp`: exact
  enstrophy balance identity, differential inequality, and exponential Grönwall bound.
* `vecCurl_eq_zero_of_vecCurl_eq_zero_sobolev`,
  `vecCurl_eq_zero_of_vecCurl_eq_zero_compactSupport`: persistence of irrotationality under $H^2$
  Sobolev domination or locally uniform compact vorticity support.
* `tychonoffShearVel3D` (with `_def`, coordinate `@[simp]` lemmas, vanishing for $t \le t'$,
  joint $C^\infty$ smoothness, incompressibility, vanishing self-convection, global Navier–Stokes
  verification, exact vorticity formulas, and sharpness witness
  `exists_tychonoffShearVel3D_irrotational_failure`).
-/

public section
noncomputable section

namespace PaperLib.PDE

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Vorticity enstrophy functional -/

section EnstrophyFunctional

/-- Whole-space $L^2$ vorticity enstrophy functional
$\mathcal{E}(w) = \frac{1}{2} \int_{\mathbb{R}^3} \|w(x)\|^2\,dx$. -/
@[expose] def vorticityEnstrophyField (w : Vec3 → Vec3) : ℝ := (1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2

lemma vorticityEnstrophyField_def :
    vorticityEnstrophyField = fun w ↦ (1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 := rfl

@[grind =] lemma vorticityEnstrophyField_apply (w : Vec3 → Vec3) :
    vorticityEnstrophyField w = (1 / 2 : ℝ) * ∫ x, ‖w x‖ ^ 2 := rfl

/-- Nonnegativity of the vorticity enstrophy functional. -/
theorem vorticityEnstrophyField_nonneg (w : Vec3 → Vec3) : 0 ≤ vorticityEnstrophyField w :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp, grind =] lemma vorticityEnstrophyField_zero : vorticityEnstrophyField 0 = 0 := by
  simp [vorticityEnstrophyField_apply]

/-- The vorticity enstrophy vanishes if $w(x) = 0$ everywhere. -/
theorem vorticityEnstrophyField_eq_zero_of_eq_zero {w : Vec3 → Vec3} (hw : ∀ x, w x = 0) :
    vorticityEnstrophyField w = 0 := by simp [vorticityEnstrophyField_apply, hw]

/-- A continuous square-integrable vector field has zero enstrophy if and only if it vanishes
identically on $\mathbb{R}^3$. -/
theorem vorticityEnstrophyField_eq_zero_iff {w : Vec3 → Vec3} (hcont : Continuous w)
    (hint : Integrable (fun x ↦ ‖w x‖ ^ 2) volume) :
    vorticityEnstrophyField w = 0 ↔ ∀ x, w x = 0 := by
  refine ⟨fun h0 x ↦ ?_, vorticityEnstrophyField_eq_zero_of_eq_zero⟩
  have hint0 : (∫ y : Vec3, ‖w y‖ ^ 2) = 0 := by rw [vorticityEnstrophyField_apply] at h0; linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hint0
  have hfn := (Continuous.ae_eq_iff_eq volume (hcont.norm.pow 2) continuous_const).mp hae
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congr_fun hfn x))

/-- Vanishing of a continuous square-integrable vector field from zero enstrophy. -/
theorem eq_zero_of_vorticityEnstrophyField_eq_zero {w : Vec3 → Vec3} (hcont : Continuous w)
    (hint : Integrable (fun x ↦ ‖w x‖ ^ 2) volume) (h0 : vorticityEnstrophyField w = 0)
    (x : Vec3) : w x = 0 :=
  (vorticityEnstrophyField_eq_zero_iff hcont hint).mp h0 x

/-- Non-vacuity witness: there exists a smooth compactly supported vector field on $\mathbb{R}^3$
with strictly positive enstrophy. -/
theorem exists_vorticityEnstrophyField_pos :
    ∃ w : Vec3 → Vec3, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ 0 < vorticityEnstrophyField w := by
  let η : ContDiffBump (0 : Vec3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let w : Vec3 → Vec3 := fun x ↦ η x • single (0 : Fin 3) (1 : ℝ)
  have hcd : ContDiff ℝ ∞ w := ((η.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).smul contDiff_const
  have hcs : HasCompactSupport w := η.hasCompactSupport.smul_right
  have hc : Continuous (fun x ↦ ‖w x‖ ^ 2) := hcd.continuous.norm.pow 2
  have hint : Integrable (fun x ↦ ‖w x‖ ^ 2) volume :=
    hc.integrable_of_hasCompactSupport (hcs.comp_left (g := fun v : Vec3 ↦ ‖v‖ ^ 2) (by simp))
  refine ⟨w, hcd, hcs, lt_of_le_of_ne (vorticityEnstrophyField_nonneg w) fun h0 ↦ ?_⟩
  have hzero := congr_arg (fun v : Vec3 ↦ v 0)
    (eq_zero_of_vorticityEnstrophyField_eq_zero hcd.continuous hint h0.symm 0)
  have hη0 : η 0 = 1 := η.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  simp [w, hη0] at hzero

end EnstrophyFunctional

/-! ### 2. Whole-space divergence vanishing and integration-by-parts identities -/

section IntegrationByParts

private lemma grad_apply_eq_fderiv_single {f : Vec3 → ℝ} (x : Vec3) (j : Fin 3) :
    ∇ f x j = fderiv ℝ f x (single j 1) := by
  have h : ∇ f x j = ⟪∇ f x, single j 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [h, inner_gradient_left]

private lemma spatialConvection_coord_sum (a b : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    spatialConvection a b x i =
      ∑ j : Fin 3, a x j * fderiv ℝ (fun y ↦ b y i) x (single j 1) := by
  rw [spatialConvection_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, mul_comm]

private lemma contDiff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → Vec3} (hf : ContDiff ℝ n f) (i : Fin 3) :
    ContDiff ℝ n (fun x ↦ f x i) :=
  (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hf

private lemma hasCompactSupport_fderiv_single (j : Fin 3) {f : Vec3 → ℝ}
    (hcs : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ fderiv ℝ f x (single j 1)) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ ?_
  by_contra hnot
  have hev : f =ᶠ[𝓝 x] 0 :=
    eventuallyEq_of_mem (hcs.isCompact.isClosed.isOpen_compl.mem_nhds hnot) fun _ hy ↦
      image_eq_zero_of_notMem_tsupport hy
  exact hx (by change fderiv ℝ f x (single j 1) = 0; rw [hev.fderiv_eq]; simp)

private lemma continuous_fderiv_single {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    Continuous (fun x ↦ fderiv ℝ f x (single j 1)) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma fderiv_mul_single {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    fderiv ℝ (fun y ↦ f y * g y) x (single j 1) =
      fderiv ℝ f x (single j 1) * g x + f x * fderiv ℝ g x (single j 1) := by
  rw [fderiv_fun_mul hf hg]; simp [mul_comm, add_comm]

/-- For a compactly supported $C^1$ scalar function $f : \mathbb{R}^3 \to \mathbb{R}$, the
whole-space integral of every coordinate partial derivative $\partial_j f$ vanishes. -/
theorem integral_fderiv_single_eq_zero_of_hasCompactSupport (j : Fin 3) {f : Vec3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    ∫ x : Vec3, fderiv ℝ f x (single j 1) = 0 := by
  let e : Vec3 := single j (1 : ℝ)
  have hdf_cont : Continuous (fun x ↦ fderiv ℝ f x e) := continuous_fderiv_single hf j
  have hdf_cs : HasCompactSupport (fun x ↦ fderiv ℝ f x e) :=
    hasCompactSupport_fderiv_single j hcs
  obtain ⟨M, hM⟩ := hdf_cs.exists_bound_of_continuous hdf_cont
  obtain ⟨R, _, hR⟩ := hdf_cs.isCompact.isBounded.subset_ball_lt 0 (0 : Vec3)
  let bound : Vec3 → ℝ := (closedBall (0 : Vec3) (R + 2)).indicator fun _ ↦ max 0 M
  have hb_int : Integrable bound volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (y : Vec3) ↦ f (y + t • e))
    (F' := fun (t : ℝ) (y : Vec3) ↦ fderiv ℝ f (y + t • e) e)
    (x₀ := (0 : ℝ)) (s := ball (0 : ℝ) 1) (bound := bound) (ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦
      (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hcs)
    (by simpa using hdf_cont.aestronglyMeasurable)
    (Eventually.of_forall fun y t ht ↦ by
      by_cases hy : y + t • e ∈ tsupport (fun z ↦ fderiv ℝ f z e)
      · have hlt : ‖y + t • e‖ < R := by simpa [mem_ball, dist_zero_right] using hR hy
        have ht1 : |t| < 1 := by simpa [mem_ball] using ht
        have hmem : y ∈ closedBall (0 : Vec3) (R + 2) := by
          rw [mem_closedBall, dist_zero_right]
          have htri : ‖y‖ ≤ ‖y + t • e‖ + ‖t • e‖ := by
            simpa using norm_sub_le (y + t • e) (t • e)
          rw [norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, PiLp.norm_single],
            mul_one] at htri; linarith
        simpa [bound, indicator_of_mem hmem] using (hM (y + t • e)).trans (le_max_right 0 M)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ le_max_left 0 M) y)
    hb_int (Eventually.of_forall fun y t _ ↦ (hf.differentiable one_ne_zero
      (y + t • e)).hasFDerivAt.comp_hasDerivAt t (by
        simpa using ((hasDerivAt_id t).smul_const e).const_add y))).2
  rw [show (fun t : ℝ ↦ ∫ y : Vec3, f (y + t • e)) = fun _ ↦ ∫ y : Vec3, f y from
    funext fun t ↦ integral_add_right_eq_self f (t • e)] at hparam
  simpa using hparam.unique (hasDerivAt_const (0 : ℝ) (∫ y : Vec3, f y))

/-- For a compactly supported $C^1$ vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$, the
whole-space integral of its divergence vanishes: $\int_{\mathbb{R}^3} \mathrm{div}\,F(x)\,dx = 0$.
-/
theorem integral_spatialDiv_eq_zero_of_hasCompactSupport {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 1 F) (hcs : HasCompactSupport F) :
    ∫ x : Vec3, spatialDiv F x = 0 := by
  have hcoord_cs (j : Fin 3) : HasCompactSupport (fun y ↦ F y j) :=
    hcs.comp_left (map_zero (proj j : Vec3 →L[ℝ] ℝ))
  have hdiv : (fun y ↦ spatialDiv F y) =
      fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ F z j) y (single j 1) :=
    funext fun y ↦ spatialDiv_apply F y
  rw [hdiv, integral_finsetSum Finset.univ fun j _ ↦
    (continuous_fderiv_single (contDiff_coord hF j) j).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_single j (hcoord_cs j))]
  exact Finset.sum_eq_zero fun j _ ↦
    integral_fderiv_single_eq_zero_of_hasCompactSupport j (contDiff_coord hF j) (hcoord_cs j)

/-- **Whole-space divergence vanishing for integrable $C^1$ fields.** If $F \in C^1(\mathbb{R}^3;
\mathbb{R}^3)$ satisfies $F \in L^1(\mathbb{R}^3)$ and $\mathrm{div}\,F \in L^1(\mathbb{R}^3)$,
then $\int_{\mathbb{R}^3} \mathrm{div}\,F(x)\,dx = 0$. -/
theorem integral_spatialDiv_eq_zero {F : Vec3 → Vec3} (hF : ContDiff ℝ 1 F)
    (hF_int : Integrable F volume) (hdiv_int : Integrable (spatialDiv F) volume) :
    ∫ x : Vec3, spatialDiv F x = 0 := by
  let B : ContDiffBump (0 : Vec3) := ⟨1, 2, by norm_num, by norm_num⟩
  have hB_bdd : ∃ CB : ℝ, 0 ≤ CB ∧ ∀ (j : Fin 3) (z : Vec3),
      |fderiv ℝ B z (single j 1)| ≤ CB := by
    have hb (j : Fin 3) : ∃ Cj : ℝ, ∀ z, |fderiv ℝ B z (single j 1)| ≤ Cj := by
      obtain ⟨Cj, hCj⟩ := (hasCompactSupport_fderiv_single j
        B.hasCompactSupport).exists_bound_of_continuous
        (continuous_fderiv_single (B.contDiff (n := 1)) j)
      exact ⟨Cj, fun z ↦ by simpa [Real.norm_eq_abs] using hCj z⟩
    choose Cj hCj using hb
    exact ⟨∑ j : Fin 3, max 0 (Cj j), Finset.sum_nonneg fun _ _ ↦ le_max_left _ _,
      fun j z ↦ (hCj j z).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (Cj k)) (Finset.mem_univ j)))⟩
  obtain ⟨CB, hCB_nn, hCB⟩ := hB_bdd
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let Fn : ℕ → Vec3 → Vec3 := fun n y ↦ B ((r n)⁻¹ • y) • F y
  have hFn_c1 (n : ℕ) : ContDiff ℝ 1 (Fn n) :=
    ((B.contDiff (n := 1)).comp (contDiff_id.const_smul (r n)⁻¹)).smul hF
  have hFn_div_zero (n : ℕ) : ∫ y : Vec3, spatialDiv (Fn n) y = 0 := by
    have hr_pos : 0 < r n := by dsimp only [r]; positivity
    refine integral_spatialDiv_eq_zero_of_hasCompactSupport (hFn_c1 n)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * r n))
        fun y hy ↦ by
          by_contra hnot
          have hdist : 2 ≤ dist ((r n)⁻¹ • y) 0 := by
            rw [mem_closedBall, dist_zero_right, not_le] at hnot
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
            exact (le_inv_mul_iff₀ hr_pos).mpr (by linarith)
          exact hy (by simp [Fn, B.zero_of_le_dist hdist]))
  have hFn_formula (n : ℕ) (y : Vec3) : spatialDiv (Fn n) y =
      B ((r n)⁻¹ • y) * spatialDiv F y +
        ∑ j : Fin 3, ((r n)⁻¹ * fderiv ℝ B ((r n)⁻¹ • y) (single j 1)) * F y j := by
    rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hB_sc : HasFDerivAt (fun z : Vec3 ↦ B ((r n)⁻¹ • z))
        ((fderiv ℝ B ((r n)⁻¹ • y)).comp ((r n)⁻¹ • ContinuousLinearMap.id ℝ Vec3)) y :=
      ((B.contDiff (n := 1)).differentiable one_ne_zero ((r n)⁻¹ • y)).hasFDerivAt.comp y
        (((r n)⁻¹ • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt)
    have hFj := (contDiff_coord hF j).differentiable one_ne_zero y
    change fderiv ℝ (fun z ↦ B ((r n)⁻¹ • z) * F z j) y (single j 1) = _
    rw [fderiv_mul_single hB_sc.differentiableAt hFj j, hB_sc.fderiv]; simp; ring
  have htend : Tendsto (fun n : ℕ ↦ ∫ y : Vec3, spatialDiv (Fn n) y)
      atTop (𝓝 (∫ y : Vec3, spatialDiv F y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ ‖spatialDiv F y‖ + 3 * CB * ‖F y‖) (fun n ↦ ?_)
      (hdiv_int.norm.add (hF_int.norm.const_mul (3 * CB))) (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_)
    · rw [show spatialDiv (Fn n) = fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ Fn n z j) y (single j 1)
        from funext fun y ↦ spatialDiv_apply (Fn n) y]
      exact (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_fderiv_single (contDiff_coord (hFn_c1 n) j) j).aestronglyMeasurable
    · rw [hFn_formula n y, Real.norm_eq_abs]
      have hr_ge : 1 ≤ r n := by dsimp only [r]; linarith [Nat.cast_nonneg' (α := ℝ) n]
      have hrinv : |(r n)⁻¹| ≤ 1 := by
        rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hr_ge))]
        exact inv_le_one_of_one_le₀ hr_ge
      have h1 : |B ((r n)⁻¹ • y) * spatialDiv F y| ≤ ‖spatialDiv F y‖ := by
        rw [abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg B.nonneg]; exact B.le_one)
      have h2 : |∑ j : Fin 3, ((r n)⁻¹ * fderiv ℝ B ((r n)⁻¹ • y) (single j 1)) * F y j| ≤
          3 * CB * ‖F y‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin 3, |((r n)⁻¹ * fderiv ℝ B ((r n)⁻¹ • y) (single j 1)) * F y j|
            ≤ ∑ _ : Fin 3, CB * ‖F y‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul]
              have hfj : |F y j| ≤ ‖F y‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F y) j
              simpa [one_mul] using mul_le_mul (mul_le_mul hrinv (hCB j _) (abs_nonneg _)
                zero_le_one) hfj (abs_nonneg _) (by positivity)
          _ = 3 * CB * ‖F y‖ := by simp [mul_assoc]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hr_gt : ‖y‖ < r n := by dsimp only [r]; linarith [(Nat.cast_le (α := ℝ)).mpr hn]
      have hr_pos : 0 < r n := lt_of_le_of_lt (norm_nonneg y) hr_gt
      have hev : Fn n =ᶠ[𝓝 y] F := by
        filter_upwards [isOpen_ball.mem_nhds (by rwa [mem_ball, dist_zero_right] :
          y ∈ ball (0 : Vec3) (r n))] with z hz
        rw [mem_ball, dist_zero_right] at hz
        have hz_cb : (r n)⁻¹ • z ∈ closedBall 0 B.rIn := by
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr_pos)]
          exact ((inv_mul_lt_iff₀ hr_pos).mpr (by linarith)).le
        simp [Fn, B.one_of_mem_closedBall hz_cb]
      rw [spatialDiv_apply, spatialDiv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev_j : (fun z ↦ Fn n z j) =ᶠ[𝓝 y] fun z ↦ F z j :=
        hev.mono fun z hz ↦ congr_arg (fun v : Vec3 ↦ v j) hz
      rw [hev_j.fderiv_eq]
  exact tendsto_nhds_unique htend (by simp_rw [hFn_div_zero]; exact tendsto_const_nhds)

/-- **Whole-space 1D FTC vanishing on $\mathbb{R}^3$.** If $f \in C^1(\mathbb{R}^3)$ satisfies
$f \in L^1(\mathbb{R}^3)$ and $\partial_j f \in L^1(\mathbb{R}^3)$, then
$\int_{\mathbb{R}^3} \partial_j f(x)\,dx = 0$. -/
theorem integral_fderiv_single_eq_zero (j : Fin 3) {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_int : Integrable f volume)
    (hdf_int : Integrable (fun x ↦ fderiv ℝ f x (single j 1)) volume) :
    ∫ x : Vec3, fderiv ℝ f x (single j 1) = 0 := by
  let F : Vec3 → Vec3 := fun y ↦ f y • single j (1 : ℝ)
  have hF_c1 : ContDiff ℝ 1 F := hf.smul contDiff_const
  have hF_int : Integrable F volume := hf_int.smul_const _
  have hdiv_eq : spatialDiv F = fun y ↦ fderiv ℝ f y (single j 1) := by
    ext y; rw [spatialDiv_apply, Finset.sum_eq_single j]
    · rw [show (fun z ↦ F z j) = f by ext z; simp [F]]
    · intro k _ hkj
      have h0 : (fun z ↦ F z k) = fun _ ↦ (0 : ℝ) := funext fun z ↦ by
        simp [F, hkj]
      rw [h0, fderiv_fun_const]; simp
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have h0 := integral_spatialDiv_eq_zero hF_c1 hF_int (hdiv_eq ▸ hdf_int)
  rwa [hdiv_eq] at h0

/-- Pointwise divergence identity for transport: for $C^1$ vector fields $u, w$ with
$\mathrm{div}\,u(x) = 0$, $\mathrm{div}(\|w\|^2 u)(x) = 2\langle (u \cdot \nabla)w(x), w(x)
\rangle$. -/
theorem spatialDiv_norm_sq_smul_eq_two_inner_spatialConvection {u w : Vec3 → Vec3}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) {x : Vec3} (hdiv : spatialDiv u x = 0) :
    spatialDiv (fun y ↦ ‖w y‖ ^ 2 • u y) x = 2 * ⟪spatialConvection u w x, w x⟫_ℝ := by
  have hnsq_d : DifferentiableAt ℝ (fun z ↦ ‖w z‖ ^ 2) x :=
    ((contDiff_norm_sq ℝ).comp hw).differentiable one_ne_zero x
  have hpd_nsq (j : Fin 3) : fderiv ℝ (fun z ↦ ‖w z‖ ^ 2) x (single j 1) =
      ∑ i : Fin 3, 2 * w x i * fderiv ℝ (fun z ↦ w z i) x (single j 1) := by
    have hwi (i : Fin 3) := (contDiff_coord hw i).differentiable one_ne_zero x
    have hfn : (fun z ↦ ‖w z‖ ^ 2) = fun z ↦ ∑ i : Fin 3, w z i * w z i := funext fun z ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq]
    rw [hfn, fderiv_fun_sum (u := Finset.univ) (A := fun i z ↦ w z i * w z i)
        fun i _ ↦ (hwi i).fun_mul (hwi i), FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_mul_single (hwi i) (hwi i) j]; ring
  rw [spatialDiv_apply]
  have hsum : ∑ j : Fin 3, fderiv ℝ (fun z ↦ (‖w z‖ ^ 2 • u z) j) x (single j 1) =
      (∑ j : Fin 3, (∑ i : Fin 3, 2 * w x i * fderiv ℝ (fun z ↦ w z i) x (single j 1)) * u x j) +
        ‖w x‖ ^ 2 * spatialDiv u x := by
    rw [spatialDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change fderiv ℝ (fun z ↦ ‖w z‖ ^ 2 * u z j) x (single j 1) = _
    rw [fderiv_mul_single hnsq_d ((contDiff_coord hu j).differentiable one_ne_zero x) j, hpd_nsq j]
  rw [hsum, hdiv, mul_zero, add_zero, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, spatialConvection_coord_sum, Fin.sum_univ_three]
  ring

/-- Pointwise divergence identity for viscous dissipation: for $C^2$ $w : \mathbb{R}^3 \to
\mathbb{R}^3$ and each $i \in \{0, 1, 2\}$,
$\mathrm{div}(w_i \nabla w_i)(x) = \|\nabla w_i(x)\|^2 + w_i(x)\,\Delta w_i(x)$. -/
theorem spatialDiv_coord_smul_gradient_eq {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    (i : Fin 3) (x : Vec3) :
    spatialDiv (fun y ↦ w y i • ∇ (fun z ↦ w z i) y) x =
      ‖∇ (fun z ↦ w z i) x‖ ^ 2 + w x i * Δ (fun z ↦ w z i) x := by
  have hwi : ContDiff ℝ 2 (fun z ↦ w z i) := contDiff_coord hw i
  let b := basisFun (Fin 3) ℝ
  have hnsq : ‖∇ (fun z ↦ w z i) x‖ ^ 2 =
      ∑ j : Fin 3, (fderiv ℝ (fun z ↦ w z i) x (single j 1)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, grad_apply_eq_fderiv_single]
  have hlap : Δ (fun z ↦ w z i) x =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z i) y (single j 1)) x (single j 1) := by
    simpa [show ∀ j : Fin 3, b j = single j (1 : ℝ) from fun j ↦ by simp [b]] using
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hwi.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
  rw [spatialDiv_apply, hnsq, hlap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z i) y (single j 1)) x :=
    ((hwi.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := single j (1 : ℝ)))).differentiable one_ne_zero x
  have hfn : (fun y ↦ (w y i • ∇ (fun z ↦ w z i) y) j) =
      fun y ↦ w y i * fderiv ℝ (fun z ↦ w z i) y (single j 1) :=
    funext fun y ↦ by rw [PiLp.smul_apply, smul_eq_mul, grad_apply_eq_fderiv_single]
  rw [hfn, fderiv_mul_single (hwi.differentiable (by norm_num) x) hd2 j]; ring

/-- **Whole-space transport skew-symmetry.** For $C^1$ divergence-free $u$ and $C^1$ $w$ with
$\|w\|^2 u \in L^1(\mathbb{R}^3)$ and $\langle (u \cdot \nabla) w, w \rangle \in
L^1(\mathbb{R}^3)$, $\int_{\mathbb{R}^3} \langle (u \cdot \nabla) w, w \rangle = 0$. -/
theorem integral_inner_spatialConvection_self_eq_zero {u w : Vec3 → Vec3}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) (hdiv : ∀ x, spatialDiv u x = 0)
    (hflux : Integrable (fun x ↦ ‖w x‖ ^ 2 • u x) volume)
    (hint : Integrable (fun x ↦ ⟪spatialConvection u w x, w x⟫_ℝ) volume) :
    ∫ x : Vec3, ⟪spatialConvection u w x, w x⟫_ℝ = 0 := by
  have hF_c1 : ContDiff ℝ 1 (fun y ↦ ‖w y‖ ^ 2 • u y) :=
    ((contDiff_norm_sq ℝ).comp hw).smul hu
  have hdiv_eq : spatialDiv (fun y ↦ ‖w y‖ ^ 2 • u y) =
      fun y ↦ 2 * ⟪spatialConvection u w y, w y⟫_ℝ :=
    funext fun y ↦ spatialDiv_norm_sq_smul_eq_two_inner_spatialConvection hu hw (hdiv y)
  have h0 := integral_spatialDiv_eq_zero hF_c1 hflux (hdiv_eq ▸ hint.const_mul 2)
  rw [hdiv_eq, integral_const_mul] at h0; linarith

/-- **Whole-space viscous dissipation identity.** For $C^2$ $w : \mathbb{R}^3 \to \mathbb{R}^3$
with $w, \nabla w_i, \Delta w \in L^2(\mathbb{R}^3)$,
$\int_{\mathbb{R}^3} \langle \Delta w(x), w(x) \rangle\,dx =
-\int_{\mathbb{R}^3} \sum_{i=0}^2 \|\nabla w_i(x)\|^2\,dx$. -/
theorem integral_inner_laplacian_eq_neg_sum_sq {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    (hw_sq : Integrable (fun x ↦ ‖w x‖ ^ 2) volume)
    (hgrad_sq : ∀ i : Fin 3, Integrable (fun x ↦ ‖∇ (fun y ↦ w y i) x‖ ^ 2) volume)
    (hlap_sq : Integrable (fun x ↦ ‖Δ w x‖ ^ 2) volume) :
    ∫ x : Vec3, ⟪Δ w x, w x⟫_ℝ = -∫ x : Vec3, ∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2 := by
  have hlap_c (i : Fin 3) (x : Vec3) : Δ w x i = Δ (fun y ↦ w y i) x :=
    ((hw.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))).symm
  have hcoord_cd (i : Fin 3) : ContDiff ℝ 2 (fun y ↦ w y i) := contDiff_coord hw i
  have hprod_int (i : Fin 3) : Integrable (fun x ↦ w x i * Δ (fun y ↦ w y i) x) volume :=
    (hw_sq.add hlap_sq).mono'
      (((hcoord_cd i).continuous.mul ((hcoord_cd i).laplacian (m := 0)
        (by norm_num)).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
        have h1' : |w x i| ≤ ‖w x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w x) i
        have h2' : |Δ (fun y ↦ w y i) x| ≤ ‖Δ w x‖ := by
          rw [← hlap_c i x]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δ w x) i
        have h1 : |w x i| ^ 2 ≤ ‖w x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
        have h2 : |Δ (fun y ↦ w y i) x| ^ 2 ≤ ‖Δ w x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2' 2
        have ham := two_mul_le_add_sq |w x i| |Δ (fun y ↦ w y i) x|
        linarith [mul_nonneg (abs_nonneg (w x i)) (abs_nonneg (Δ (fun y ↦ w y i) x))])
  have hcoord_ibp (i : Fin 3) :
      ∫ x : Vec3, w x i * Δ (fun y ↦ w y i) x = -∫ x : Vec3, ‖∇ (fun y ↦ w y i) x‖ ^ 2 := by
    let Fi : Vec3 → Vec3 := fun y ↦ w y i • ∇ (fun z ↦ w z i) y
    have hFi_c1 : ContDiff ℝ 1 Fi :=
      ((hcoord_cd i).of_le (by norm_num)).smul ((hcoord_cd i).gradient_right (by norm_num))
    have hFi_int : Integrable Fi volume :=
      (hw_sq.add (hgrad_sq i)).mono' hFi_c1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.add_apply, Fi, norm_smul, Real.norm_eq_abs]
          have h1' : |w x i| ≤ ‖w x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w x) i
          have h1 : |w x i| ^ 2 ≤ ‖w x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
          have ham := two_mul_le_add_sq |w x i| ‖∇ (fun z ↦ w z i) x‖
          linarith [mul_nonneg (abs_nonneg (w x i)) (norm_nonneg (∇ (fun z ↦ w z i) x))])
    have hdiv_eq : spatialDiv Fi =
        fun x ↦ ‖∇ (fun y ↦ w y i) x‖ ^ 2 + w x i * Δ (fun y ↦ w y i) x :=
      funext fun x ↦ spatialDiv_coord_smul_gradient_eq hw i x
    have h0 := integral_spatialDiv_eq_zero hFi_c1 hFi_int (hdiv_eq ▸ (hgrad_sq i).add (hprod_int i))
    rw [hdiv_eq, integral_add (hgrad_sq i) (hprod_int i)] at h0; linarith
  have hinner_eq : (fun x ↦ ⟪Δ w x, w x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, w x i * Δ (fun y ↦ w y i) x := funext fun x ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial, hlap_c i x]
  rw [hinner_eq, integral_finsetSum Finset.univ (fun i _ ↦ hprod_int i),
    integral_finsetSum Finset.univ (fun i _ ↦ hgrad_sq i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord_ibp i

/-- Nonpositivity of the viscous dissipation integral
$\int_{\mathbb{R}^3} \langle \Delta w(x), w(x) \rangle\,dx \le 0$. -/
theorem integral_inner_laplacian_nonpos {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    (hw_sq : Integrable (fun x ↦ ‖w x‖ ^ 2) volume)
    (hgrad_sq : ∀ i : Fin 3, Integrable (fun x ↦ ‖∇ (fun y ↦ w y i) x‖ ^ 2) volume)
    (hlap_sq : Integrable (fun x ↦ ‖Δ w x‖ ^ 2) volume) :
    ∫ x : Vec3, ⟪Δ w x, w x⟫_ℝ ≤ 0 := by
  rw [integral_inner_laplacian_eq_neg_sum_sq hw hw_sq hgrad_sq hlap_sq, neg_nonpos]
  exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise absolute vortex-stretching bound: if $u$ is differentiable at $x$ with
$\|D u(x)\| \le M$, then $|\langle (w \cdot \nabla) u(x), w(x) \rangle| \le M \|w(x)\|^2$. -/
theorem abs_inner_spatialConvection_le_mul_norm_sq {u w : Vec3 → Vec3} {x : Vec3} {M : ℝ}
    (hu : DifferentiableAt ℝ u x) (hM : ‖fderiv ℝ u x‖ ≤ M) :
    |⟪spatialConvection w u x, w x⟫_ℝ| ≤ M * ‖w x‖ ^ 2 := by
  rw [spatialConvection_eq_directionalConvection hu, directionalConvection_apply]
  calc |⟪fderiv ℝ u x (w x), w x⟫_ℝ|
      ≤ ‖fderiv ℝ u x (w x)‖ * ‖w x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ u x‖ * ‖w x‖) * ‖w x‖ :=
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ u x‖ * ‖w x‖ ^ 2 := by ring
    _ ≤ M * ‖w x‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)

/-- Pointwise signed vortex-stretching bound: if $u$ is differentiable at $x$ with
$\|D u(x)\| \le M$, then $\langle (w \cdot \nabla) u(x), w(x) \rangle \le M \|w(x)\|^2$. -/
theorem inner_spatialConvection_le_mul_norm_sq {u w : Vec3 → Vec3} {x : Vec3} {M : ℝ}
    (hu : DifferentiableAt ℝ u x) (hM : ‖fderiv ℝ u x‖ ≤ M) :
    ⟪spatialConvection w u x, w x⟫_ℝ ≤ M * ‖w x‖ ^ 2 :=
  (le_abs_self _).trans (abs_inner_spatialConvection_le_mul_norm_sq hu hM)

end IntegrationByParts

/-! ### 3. Automatic pressure regularity bootstrap and $L^2$ enstrophy Grönwall inequality -/

section EnstrophyGronwall

private lemma contDiff_spatialConvection {m n : WithTop ℕ∞} {a b : Vec3 → Vec3}
    (ha : ContDiff ℝ m a) (hb : ContDiff ℝ n b) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (spatialConvection a b) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    ha.inner ℝ (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hb).gradient_right hmn))

private lemma contDiff_uncurry_vecCurl {m n : WithTop ℕ∞} {u : Vec3 → ℝ → Vec3}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry fun y s ↦ vecCurl (fun z ↦ u z s) y) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
  have heq : (Function.uncurry fun y s ↦ vecCurl (fun z ↦ u z s) y) =
      fun w : Vec3 × ℝ ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z (curlIndexPair j).2) w
          (single (curlIndexPair j).1 1, 0) -
        fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z (curlIndexPair j).1) w
          (single (curlIndexPair j).2 1, 0) := by
    ext ⟨y₀, s₀⟩ j
    have hdiff := hu.differentiable (by intro h0; rw [h0] at hn1; exact absurd hn1 (by decide))
      (y₀, s₀)
    have hslice (k i : Fin 3) : fderiv ℝ (fun y : Vec3 ↦ u y s₀ k) y₀ (single i 1) =
        fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z k) (y₀, s₀) (single i 1, 0) := by
      have hf : HasFDerivAt (fun z : Vec3 × ℝ ↦ Function.uncurry u z k)
          (fderiv ℝ (fun z : Vec3 × ℝ ↦ Function.uncurry u z k) (y₀, s₀)) (y₀, s₀) :=
        ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (y₀, s₀) hdiff).hasFDerivAt
      have hcomp := hf.comp y₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) y₀ s₀)
      have hfn : (fun z : Vec3 × ℝ ↦ Function.uncurry u z k) ∘ (fun y : Vec3 ↦ (y, s₀)) =
          fun y : Vec3 ↦ u y s₀ k := rfl
      rw [hfn] at hcomp; rw [hcomp.fderiv]; rfl
    simp only [Function.uncurry_apply_pair, vecCurl_apply,
      hslice (curlIndexPair j).2 (curlIndexPair j).1,
      hslice (curlIndexPair j).1 (curlIndexPair j).2]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr
    fun j ↦ ((((proj (curlIndexPair j).2 : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right
      hmn).clm_apply contDiff_const).sub
      ((((proj (curlIndexPair j).1 : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right
      hmn).clm_apply contDiff_const))

private lemma hasDerivAt_uncurry_time {n : WithTop ℕ∞} {v : Vec3 → ℝ → Vec3}
    (hv : ContDiff ℝ n (Function.uncurry v)) (hn : 1 ≤ n) (x : Vec3) (t : ℝ) :
    HasDerivAt (fun s ↦ v x s)
      (fderiv ℝ (Function.uncurry v) (x, t) ((0 : Vec3), (1 : ℝ))) t := by
  have hdiff := hv.differentiable (by intro h0; rw [h0] at hn; exact absurd hn (by decide)) (x, t)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private lemma contDiff_uncurry_timeDeriv {m n : WithTop ℕ∞} {v : Vec3 → ℝ → Vec3}
    (hv : ContDiff ℝ n (Function.uncurry v)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry fun x t ↦ deriv (fun s ↦ v x s) t) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
  have heq : (Function.uncurry fun x t ↦ deriv (fun s ↦ v x s) t) =
      fun w : Vec3 × ℝ ↦ fderiv ℝ (Function.uncurry v) w ((0 : Vec3), (1 : ℝ)) := by
    ext ⟨x, t⟩ i
    simpa [Function.uncurry_apply_pair] using
      congr_arg (fun a : Vec3 ↦ a i) (hasDerivAt_uncurry_time hv hn1 x t).deriv
  rw [heq]; exact (hv.fderiv_right hmn).clm_apply contDiff_const

/-- **Automatic $C^2$ pressure regularity bootstrap.** For any classical 3D incompressible
Navier–Stokes solution $(u, p)$ on $\mathbb{R}^3 \times I$ with velocity $u \in C^3(\mathbb{R}^3
\times \mathbb{R})$, each pressure slice $p(\cdot, t)$ ($t \in I$) is automatically $C^2$. -/
theorem contDiff_pressure_of_isClassicalNavierStokes3D {ρ ν : ℝ} {I : Set ℝ}
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 2 (fun x ↦ p x t) := by
  have hu_space : ContDiff ℝ 3 (fun x ↦ u x t) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hdt_cd : ContDiff ℝ 1 (fun x ↦ deriv (fun s ↦ u x s) t) :=
    (contDiff_uncurry_timeDeriv (m := 1) hu (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hconv_cd : ContDiff ℝ 1 (fun x ↦ spatialConvection (fun y ↦ u y t) (fun y ↦ u y t) x) :=
    contDiff_spatialConvection (hu_space.of_le (by norm_num)) hu_space (by norm_num)
  have hlap_cd : ContDiff ℝ 1 (fun x ↦ Δ (fun y ↦ u y t) x) :=
    hu_space.laplacian (m := 1) (by norm_num)
  have hgrad_eq : ∇ (fun y ↦ p y t) = fun x ↦ (-ρ) • (deriv (fun s ↦ u x s) t +
      spatialConvection (fun y ↦ u y t) (fun y ↦ u y t) x - ν • Δ (fun y ↦ u y t) x) := by
    ext x i
    have hm := congr_arg (fun v : Vec3 ↦ v i) (hns.momentum_eq x ht)
    have hρne : ρ ≠ 0 := hns.pos_rho.ne'
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
    field_simp [hρne] at hm ⊢; linarith
  have hgrad_cd : ContDiff ℝ 1 (∇ (fun y ↦ p y t)) := by
    rw [hgrad_eq]; exact ((hdt_cd.add hconv_cd).sub (hlap_cd.const_smul ν)).const_smul (-ρ)
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ p y t)) := by
    rw [← toDual_comp_gradient (𝕜 := ℝ) (F := Vec3)]
    exact (toDual ℝ Vec3).toContinuousLinearEquiv.contDiff.comp hgrad_cd
  exact contDiff_succ_iff_fderiv.mpr ⟨hns.differentiable_pressure ht, by simp, hfderiv_cd⟩

private lemma sobolev_parts_le {w : Vec3 → Vec3} {W : Vec3 → ℝ} {x : Vec3}
    (hsob : ‖w x‖ ^ 2 + (∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2) + ‖Δ w x‖ ^ 2 ≤ W x) :
    0 ≤ W x ∧ ‖w x‖ ^ 2 ≤ W x ∧ (∀ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2 ≤ W x) ∧
      ‖Δ w x‖ ^ 2 ≤ W x := by
  have hgs : 0 ≤ ∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by linarith [sq_nonneg ‖w x‖, sq_nonneg ‖Δ w x‖], by linarith [sq_nonneg ‖Δ w x‖],
    fun i ↦ ?_, by linarith [sq_nonneg ‖w x‖]⟩
  have hi : ‖∇ (fun y ↦ w y i) x‖ ^ 2 ≤ ∑ k : Fin 3, ‖∇ (fun y ↦ w y k) x‖ ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin 3 ↦ ‖∇ (fun y ↦ w y k) x‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_nonneg ‖w x‖, sq_nonneg ‖Δ w x‖]

private lemma integrable_norm_sq_of_sobolev {w : Vec3 → Vec3} {W : Vec3 → ℝ}
    (hw : Continuous w) (hW : Integrable W volume)
    (hsob : ∀ x, ‖w x‖ ^ 2 + (∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2) + ‖Δ w x‖ ^ 2 ≤ W x) :
    Integrable (fun x ↦ ‖w x‖ ^ 2) volume :=
  hW.mono' (hw.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (sobolev_parts_le (hsob x)).2.1)

private lemma integrable_stretch_of_sobolev {u w : Vec3 → Vec3} {W : Vec3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 2 w) (hW : Integrable W volume)
    (hDu : ∀ x, w x ≠ 0 → ‖fderiv ℝ u x‖ ≤ M)
    (hsob : ∀ x, ‖w x‖ ^ 2 + (∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2) + ‖Δ w x‖ ^ 2 ≤ W x) :
    Integrable (fun x ↦ ⟪spatialConvection w u x, w x⟫_ℝ) volume :=
  (hW.const_mul M).mono'
    ((contDiff_spatialConvection (m := 0) (hw.of_le (by norm_num)) hu
      (by norm_num)).continuous.inner hw.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; obtain ⟨hWx, hw2, _, _⟩ := sobolev_parts_le (hsob x)
      by_cases h0 : w x = 0
      · simp [h0, mul_nonneg hM hWx]
      · exact (abs_inner_spatialConvection_le_mul_norm_sq
          (hu.differentiable (by norm_num) x) (hDu x h0)).trans
          (mul_le_mul_of_nonneg_left hw2 hM))

private lemma inner_convection_bound_of_sobolev {U Wx : ℝ} {u w : Vec3 → Vec3} {x : Vec3}
    (hU : 0 ≤ U) (hWx : 0 ≤ Wx) (hu_le : w x ≠ 0 → ‖u x‖ ≤ U)
    (hsob : ‖w x‖ ^ 2 + (∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2) + ‖Δ w x‖ ^ 2 ≤ Wx) :
    |⟪spatialConvection u w x, w x⟫_ℝ| ≤ U * Wx := by
  by_cases h0 : w x = 0
  · simp [h0, mul_nonneg hU hWx]
  · have hconv_sq : ‖spatialConvection u w x‖ ^ 2 ≤
        ‖u x‖ ^ 2 * ∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, spatialConvection_apply]
      simpa [sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u x) (∇ (fun y ↦ w y i) x)) 2
    have hsum_le : ∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2 ≤ Wx := by
      linarith [sq_nonneg ‖w x‖, sq_nonneg ‖Δ w x‖]
    have hconv_le : ‖spatialConvection u w x‖ ≤ U * Real.sqrt Wx :=
      nonneg_le_nonneg_of_sq_le_sq (by positivity) (by
        rw [← sq, ← sq, mul_pow, Real.sq_sqrt hWx]
        exact hconv_sq.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu_le h0) 2) hsum_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg U)))
    have hw_le : ‖w x‖ ≤ Real.sqrt Wx :=
      Real.le_sqrt_of_sq_le (sobolev_parts_le (W := fun _ ↦ Wx) hsob).2.1
    calc |⟪spatialConvection u w x, w x⟫_ℝ|
        ≤ ‖spatialConvection u w x‖ * ‖w x‖ := abs_real_inner_le_norm _ _
      _ ≤ (U * Real.sqrt Wx) * Real.sqrt Wx :=
          mul_le_mul hconv_le hw_le (norm_nonneg _) (by positivity)
      _ = U * Wx := by rw [mul_assoc, ← sq, Real.sq_sqrt hWx]

private lemma vort_timeDeriv_eq {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) (hu : ContDiff ℝ 3 (Function.uncurry u))
    {t : ℝ} (ht : t ∈ I) (x : Vec3) :
    deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t =
      spatialConvection (vecCurl (fun y ↦ u y t)) (fun y ↦ u y t) x -
        spatialConvection (fun y ↦ u y t) (vecCurl (fun y ↦ u y t)) x +
        ν • Δ (vecCurl (fun y ↦ u y t)) x := by
  have hv := vorticity_equation_three (x := x) hns ht (hu.comp (contDiff_id.prodMk contDiff_const))
    (contDiff_pressure_of_isClassicalNavierStokes3D hns hu ht)
    ((hu.of_le (by norm_num)).contDiffAt (x := (x, t)))
  ext i; have hi := congr_arg (fun v : Vec3 ↦ v i) hv
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith

private lemma inner_vort_timeDeriv_bound_of_sobolev {ρ ν t' T U M : ℝ} (hν : 0 ≤ ν)
    (hU : 0 ≤ U) (hM : 0 ≤ M) {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {W : Vec3 → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Icc t' T) u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hu_bdd : ∀ t ∈ Icc t' T, ∀ x, vecCurl (fun y ↦ u y t) x ≠ 0 → ‖u x t‖ ≤ U)
    (hDu_bdd : ∀ t ∈ Icc t' T, ∀ x,
      vecCurl (fun y ↦ u y t) x ≠ 0 → ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M)
    (hsob : ∀ t ∈ Icc t' T, ∀ x,
      ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        (∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2) +
        ‖Δ (vecCurl (fun y ↦ u y t)) x‖ ^ 2 ≤ W x)
    {r : ℝ} (hr : r ∈ Icc t' T) (y : Vec3) :
    |⟪vecCurl (fun z ↦ u z r) y, deriv (fun s ↦ vecCurl (fun z ↦ u z s) y) r⟫_ℝ| ≤
      (M + U + ν) * W y := by
  have hsob_y := hsob r hr y
  obtain ⟨hWy, hw2, _, hlap2⟩ := sobolev_parts_le hsob_y
  rw [vort_timeDeriv_eq hns hu hr y, real_inner_comm, inner_add_left, inner_sub_left,
    real_inner_smul_left]
  have hst : |⟪spatialConvection (vecCurl (fun y ↦ u y r)) (fun y ↦ u y r) y,
      vecCurl (fun y ↦ u y r) y⟫_ℝ| ≤ M * W y := by
    by_cases h0 : vecCurl (fun y ↦ u y r) y = 0
    · simp [h0, mul_nonneg hM hWy]
    · exact (abs_inner_spatialConvection_le_mul_norm_sq
        ((hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) y)
        (hDu_bdd r hr y h0)).trans (mul_le_mul_of_nonneg_left hw2 hM)
  have hadv : |⟪spatialConvection (fun y ↦ u y r) (vecCurl (fun y ↦ u y r)) y,
      vecCurl (fun y ↦ u y r) y⟫_ℝ| ≤ U * W y :=
    inner_convection_bound_of_sobolev hU hWy (hu_bdd r hr y) hsob_y
  have hlap : |ν * ⟪Δ (vecCurl (fun y ↦ u y r)) y, vecCurl (fun y ↦ u y r) y⟫_ℝ| ≤ ν * W y := by
    rw [abs_mul, abs_of_nonneg hν]
    refine mul_le_mul_of_nonneg_left ?_ hν
    have h2ab : 2 * (‖Δ (vecCurl (fun y ↦ u y r)) y‖ * ‖vecCurl (fun y ↦ u y r) y‖) ≤ 2 * W y := by
      have ham := two_mul_le_add_sq ‖Δ (vecCurl (fun y ↦ u y r)) y‖ ‖vecCurl (fun y ↦ u y r) y‖
      calc 2 * (‖Δ (vecCurl (fun y ↦ u y r)) y‖ * ‖vecCurl (fun y ↦ u y r) y‖)
          = 2 * ‖Δ (vecCurl (fun y ↦ u y r)) y‖ * ‖vecCurl (fun y ↦ u y r) y‖ :=
            (mul_assoc _ _ _).symm
        _ ≤ ‖Δ (vecCurl (fun y ↦ u y r)) y‖ ^ 2 + ‖vecCurl (fun y ↦ u y r) y‖ ^ 2 := ham
        _ ≤ W y + W y := add_le_add hlap2 hw2
        _ = 2 * W y := (two_mul (W y)).symm
    exact (abs_real_inner_le_norm _ _).trans (le_of_mul_le_mul_left h2ab zero_lt_two)
  calc |⟪spatialConvection (vecCurl (fun y ↦ u y r)) (fun y ↦ u y r) y,
          vecCurl (fun y ↦ u y r) y⟫_ℝ -
        ⟪spatialConvection (fun y ↦ u y r) (vecCurl (fun y ↦ u y r)) y,
          vecCurl (fun y ↦ u y r) y⟫_ℝ +
        ν * ⟪Δ (vecCurl (fun y ↦ u y r)) y, vecCurl (fun y ↦ u y r) y⟫_ℝ|
      ≤ |⟪spatialConvection (vecCurl (fun y ↦ u y r)) (fun y ↦ u y r) y,
            vecCurl (fun y ↦ u y r) y⟫_ℝ| +
          |⟪spatialConvection (fun y ↦ u y r) (vecCurl (fun y ↦ u y r)) y,
            vecCurl (fun y ↦ u y r) y⟫_ℝ| +
          |ν * ⟪Δ (vecCurl (fun y ↦ u y r)) y, vecCurl (fun y ↦ u y r) y⟫_ℝ| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ M * W y + U * W y + ν * W y := add_le_add (add_le_add hst hadv) hlap
    _ = (M + U + ν) * W y := by ring

/-- Continuity of the vorticity enstrophy $s \mapsto \mathcal{E}(\omega(\cdot, s))$ on $[t', T]$
under integrable domination of $\|\omega(x, s)\|^2$. -/
theorem continuousOn_vorticityEnstrophyField {t' T : ℝ} {u : Vec3 → ℝ → Vec3} {W : Vec3 → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hW : Integrable W volume)
    (hdom : ∀ t ∈ Icc t' T, ∀ x, ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 ≤ W x) :
    ContinuousOn (fun s ↦ vorticityEnstrophyField (vecCurl (fun y ↦ u y s))) (Icc t' T) := by
  have hw_cont : Continuous (Function.uncurry fun y s ↦ vecCurl (fun z ↦ u z s) y) :=
    (contDiff_uncurry_vecCurl (m := 0) hu (by norm_num)).continuous
  rw [show (fun s ↦ vorticityEnstrophyField (vecCurl (fun y ↦ u y s))) =
      fun s ↦ ∫ y : Vec3, (1 / 2 : ℝ) * ‖vecCurl (fun z ↦ u z s) y‖ ^ 2 from
    funext fun s ↦ by rw [vorticityEnstrophyField_apply, integral_const_mul]]
  refine continuousOn_of_dominated
    (fun s _ ↦ (continuous_const.mul
      ((hw_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith [hdom s hs y, sq_nonneg ‖vecCurl (fun z ↦ u z s) y‖])
    hW (Eventually.of_forall fun y ↦
      (continuous_const.mul
        ((hw_cont.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).continuousOn)

/-- Differentiation under the integral sign for the vorticity enstrophy on $(t', T)$. -/
theorem hasDerivAt_vorticityEnstrophyField {ρ ν t' T U M : ℝ} (hν : 0 ≤ ν)
    (hU : 0 ≤ U) (hM : 0 ≤ M) {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {W : Vec3 → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Icc t' T) u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hW : Integrable W volume)
    (hu_bdd : ∀ t ∈ Icc t' T, ∀ x, vecCurl (fun y ↦ u y t) x ≠ 0 → ‖u x t‖ ≤ U)
    (hDu_bdd : ∀ t ∈ Icc t' T, ∀ x,
      vecCurl (fun y ↦ u y t) x ≠ 0 → ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M)
    (hsob : ∀ t ∈ Icc t' T, ∀ x,
      ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        (∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2) +
        ‖Δ (vecCurl (fun y ↦ u y t)) x‖ ^ 2 ≤ W x)
    {t : ℝ} (ht : t ∈ Ioo t' T) :
    HasDerivAt (fun s ↦ vorticityEnstrophyField (vecCurl (fun y ↦ u y s)))
      (∫ x : Vec3,
        ⟪vecCurl (fun y ↦ u y t) x, deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t⟫_ℝ) t := by
  let vort : Vec3 → ℝ → Vec3 := fun y s ↦ vecCurl (fun z ↦ u z s) y
  have hv_cd : ContDiff ℝ 2 (Function.uncurry vort) :=
    contDiff_uncurry_vecCurl (m := 2) hu (by norm_num)
  have hdt_cd : ContDiff ℝ 1 (Function.uncurry fun y s ↦ deriv (fun r ↦ vort y r) s) :=
    contDiff_uncurry_timeDeriv (m := 1) hv_cd (by norm_num)
  have hv_sl (r : ℝ) : Continuous (fun y ↦ vort y r) :=
    hv_cd.continuous.comp (continuous_id.prodMk continuous_const)
  have hdt_sl : Continuous (fun y ↦ deriv (fun s ↦ vort y s) t) :=
    hdt_cd.continuous.comp (continuous_id.prodMk continuous_const)
  rw [show (fun s ↦ vorticityEnstrophyField (vecCurl (fun y ↦ u y s))) =
      fun s ↦ ∫ y : Vec3, (1 / 2 : ℝ) * ‖vort y s‖ ^ 2 from
    funext fun s ↦ by rw [vorticityEnstrophyField_apply, integral_const_mul]]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (r : ℝ) (y : Vec3) ↦ (1 / 2 : ℝ) * ‖vort y r‖ ^ 2)
    (F' := fun (r : ℝ) (y : Vec3) ↦ ⟪vort y r, deriv (fun s ↦ vort y s) r⟫_ℝ)
    (x₀ := t) (s := Ioo t' T) (bound := fun y ↦ (M + U + ν) * W y)
    (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun r ↦
      (continuous_const.mul ((hv_sl r).norm.pow 2)).aestronglyMeasurable)
    (hW.mono' (continuous_const.mul ((hv_sl t).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        linarith [(sobolev_parts_le (hsob t ⟨ht.1.le, ht.2.le⟩ y)).2.1, sq_nonneg ‖vort y t‖]))
    ((hv_sl t).inner hdt_sl).aestronglyMeasurable
    (Eventually.of_forall fun y r hr ↦ by
      rw [Real.norm_eq_abs]
      exact inner_vort_timeDeriv_bound_of_sobolev hν hU hM hns hu hu_bdd hDu_bdd hsob
        ⟨hr.1.le, hr.2.le⟩ y)
    (hW.const_mul (M + U + ν))
    (Eventually.of_forall fun y r _ ↦ by
      have hd := ((hasDerivAt_uncurry_time hv_cd (by norm_num) y r).differentiableAt).hasDerivAt
      exact ((hd.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv (by
        rw [real_inner_comm]; ring))).2

/-- **Exact $L^2$ enstrophy balance identity** on $(t', T)$:
$\frac{d}{dt}\mathcal{E}(\omega(\cdot, t)) = \int_{\mathbb{R}^3} \langle (\omega \cdot \nabla) u,
\omega \rangle - \nu \int_{\mathbb{R}^3} \sum_{i=0}^2 \|\nabla \omega_i\|^2$. -/
theorem deriv_vorticityEnstrophyField_eq {ρ ν t' T U M : ℝ} (hν : 0 ≤ ν)
    (hU : 0 ≤ U) (hM : 0 ≤ M) {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {W : Vec3 → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Icc t' T) u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hW : Integrable W volume)
    (hu_bdd : ∀ t ∈ Icc t' T, ∀ x, vecCurl (fun y ↦ u y t) x ≠ 0 → ‖u x t‖ ≤ U)
    (hDu_bdd : ∀ t ∈ Icc t' T, ∀ x,
      vecCurl (fun y ↦ u y t) x ≠ 0 → ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M)
    (hsob : ∀ t ∈ Icc t' T, ∀ x,
      ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        (∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2) +
        ‖Δ (vecCurl (fun y ↦ u y t)) x‖ ^ 2 ≤ W x)
    {t : ℝ} (ht : t ∈ Ioo t' T) :
    deriv (fun s ↦ vorticityEnstrophyField (vecCurl (fun y ↦ u y s))) t =
      (∫ x : Vec3, ⟪spatialConvection (vecCurl (fun y ↦ u y t)) (fun y ↦ u y t) x,
          vecCurl (fun y ↦ u y t) x⟫_ℝ) -
        ν * ∫ x : Vec3, ∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2 := by
  have ht_cc : t ∈ Icc t' T := ⟨ht.1.le, ht.2.le⟩
  rw [(hasDerivAt_vorticityEnstrophyField hν hU hM hns hu hW hu_bdd hDu_bdd hsob ht).deriv]
  let w := vecCurl (fun y ↦ u y t)
  have hu_sl : ContDiff ℝ 3 (fun y ↦ u y t) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hw_cd : ContDiff ℝ 2 w := hu_sl.vecCurl (by norm_num)
  have hw_sq := integrable_norm_sq_of_sobolev hw_cd.continuous hW (hsob t ht_cc)
  have hgrad_sq (i : Fin 3) : Integrable (fun x ↦ ‖∇ (fun y ↦ w y i) x‖ ^ 2) volume :=
    hW.mono' ((((contDiff_coord hw_cd i).gradient_right (m := 1) (by norm_num)).continuous).norm.pow
      2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (sobolev_parts_le (hsob t ht_cc x)).2.2.1 i)
  have hlap_sq : Integrable (fun x ↦ ‖Δ w x‖ ^ 2) volume :=
    hW.mono' ((hw_cd.laplacian (m := 0) (by norm_num)).continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (sobolev_parts_le (hsob t ht_cc x)).2.2.2)
  have hflux : Integrable (fun x ↦ ‖w x‖ ^ 2 • u x t) volume :=
    (hW.const_mul U).mono'
      ((hw_cd.continuous.norm.pow 2).smul hu_sl.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        obtain ⟨hWx, hw2, _, _⟩ := sobolev_parts_le (hsob t ht_cc x)
        by_cases h0 : w x = 0
        · simp [h0, mul_nonneg hU hWx]
        · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
          simpa [mul_comm] using mul_le_mul hw2 (hu_bdd t ht_cc x h0) (norm_nonneg _) hWx)
  have hadv : Integrable (fun x ↦ ⟪spatialConvection (fun y ↦ u y t) w x, w x⟫_ℝ) volume :=
    (hW.const_mul U).mono'
      ((contDiff_spatialConvection (m := 0) (hu_sl.of_le (by norm_num)) hw_cd
        (by norm_num)).continuous.inner hw_cd.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact inner_convection_bound_of_sobolev hU (sobolev_parts_le (hsob t ht_cc x)).1
          (hu_bdd t ht_cc x) (hsob t ht_cc x))
  have hst := integrable_stretch_of_sobolev hM hu_sl hw_cd hW (hDu_bdd t ht_cc) (hsob t ht_cc)
  have hlap : Integrable (fun x ↦ ⟪Δ w x, w x⟫_ℝ) volume :=
    (hw_sq.add hlap_sq).mono'
      (((hw_cd.laplacian (m := 0) (by norm_num)).continuous).inner
        hw_cd.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        have hcs := abs_real_inner_le_norm (Δ w x) (w x)
        have ham := two_mul_le_add_sq ‖Δ w x‖ ‖w x‖
        linarith [mul_nonneg (norm_nonneg (Δ w x)) (norm_nonneg (w x))])
  have hsub : Integrable (fun x ↦ ⟪spatialConvection w (fun y ↦ u y t) x, w x⟫_ℝ -
      ⟪spatialConvection (fun y ↦ u y t) w x, w x⟫_ℝ) volume := hst.sub hadv
  have hpt : (fun x ↦ ⟪w x, deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t⟫_ℝ) =
      fun x ↦ (⟪spatialConvection w (fun y ↦ u y t) x, w x⟫_ℝ -
        ⟪spatialConvection (fun y ↦ u y t) w x, w x⟫_ℝ) + ν * ⟪Δ w x, w x⟫_ℝ := funext fun x ↦ by
    rw [vort_timeDeriv_eq hns hu ht_cc x, real_inner_comm, inner_add_left, inner_sub_left,
      real_inner_smul_left]
  rw [hpt, integral_add hsub (hlap.const_mul ν), integral_sub hst hadv,
    integral_const_mul, integral_inner_spatialConvection_self_eq_zero (hu_sl.of_le (by norm_num))
      (hw_cd.of_le (by norm_num)) (hns.spatialDiv_eq_zero ht_cc) hflux hadv, sub_zero,
    integral_inner_laplacian_eq_neg_sum_sq hw_cd hw_sq hgrad_sq hlap_sq]
  ring

/-- **Differential enstrophy inequality** on $(t', T)$:
$\frac{d}{dt}\mathcal{E}(\omega(\cdot, t)) \le 2 M\,\mathcal{E}(\omega(\cdot, t))$. -/
theorem deriv_vorticityEnstrophyField_le {ρ ν t' T U M : ℝ} (hν : 0 ≤ ν)
    (hU : 0 ≤ U) (hM : 0 ≤ M) {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {W : Vec3 → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Icc t' T) u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hW : Integrable W volume)
    (hu_bdd : ∀ t ∈ Icc t' T, ∀ x, vecCurl (fun y ↦ u y t) x ≠ 0 → ‖u x t‖ ≤ U)
    (hDu_bdd : ∀ t ∈ Icc t' T, ∀ x,
      vecCurl (fun y ↦ u y t) x ≠ 0 → ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M)
    (hsob : ∀ t ∈ Icc t' T, ∀ x,
      ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        (∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2) +
        ‖Δ (vecCurl (fun y ↦ u y t)) x‖ ^ 2 ≤ W x)
    {t : ℝ} (ht : t ∈ Ioo t' T) :
    deriv (fun s ↦ vorticityEnstrophyField (vecCurl (fun y ↦ u y s))) t ≤
      2 * M * vorticityEnstrophyField (vecCurl (fun y ↦ u y t)) := by
  have ht_cc : t ∈ Icc t' T := ⟨ht.1.le, ht.2.le⟩
  rw [deriv_vorticityEnstrophyField_eq hν hU hM hns hu hW hu_bdd hDu_bdd hsob ht]
  let w := vecCurl (fun y ↦ u y t)
  have hu_sl : ContDiff ℝ 3 (fun y ↦ u y t) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hw_cd : ContDiff ℝ 2 w := hu_sl.vecCurl (by norm_num)
  have hw_sq := integrable_norm_sq_of_sobolev hw_cd.continuous hW (hsob t ht_cc)
  have hst := integrable_stretch_of_sobolev hM hu_sl hw_cd hW (hDu_bdd t ht_cc) (hsob t ht_cc)
  have hle : (∫ x : Vec3, ⟪spatialConvection w (fun y ↦ u y t) x, w x⟫_ℝ) ≤
      ∫ x : Vec3, M * ‖w x‖ ^ 2 :=
    integral_mono hst (hw_sq.const_mul M) fun x ↦ by
      by_cases h0 : w x = 0
      · simp [h0]
      · exact inner_spatialConvection_le_mul_norm_sq
          (hu_sl.differentiable (by norm_num) x) (hDu_bdd t ht_cc x h0)
  have hvisc_nn : 0 ≤ ν * ∫ x : Vec3, ∑ i : Fin 3, ‖∇ (fun y ↦ w y i) x‖ ^ 2 :=
    mul_nonneg hν (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [integral_const_mul] at hle; rw [vorticityEnstrophyField_apply]; linarith

/-- **$L^2$ enstrophy Grönwall inequality (support-guarded form).** Under $H^2$ domination of
$\omega = \nabla \times u$ on $[t', T]$ and bounds on $u$ and $Du$ restricted to the support of
$\omega$, $\mathcal{E}(\omega(\cdot, t)) \le \mathcal{E}(\omega(\cdot, t')) e^{2 M (t - t')}$
for every $t \in [t', T]$. -/
theorem vorticityEnstrophy_le_mul_exp_of_support_bound {ρ ν t' T U M : ℝ} (hν : 0 ≤ ν)
    (hU : 0 ≤ U) (hM : 0 ≤ M) {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {W : Vec3 → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Icc t' T) u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hW : Integrable W volume)
    (hu_bdd : ∀ t ∈ Icc t' T, ∀ x, vecCurl (fun y ↦ u y t) x ≠ 0 → ‖u x t‖ ≤ U)
    (hDu_bdd : ∀ t ∈ Icc t' T, ∀ x,
      vecCurl (fun y ↦ u y t) x ≠ 0 → ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M)
    (hsob : ∀ t ∈ Icc t' T, ∀ x,
      ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        (∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2) +
        ‖Δ (vecCurl (fun y ↦ u y t)) x‖ ^ 2 ≤ W x)
    {t : ℝ} (ht : t ∈ Icc t' T) :
    vorticityEnstrophyField (vecCurl (fun y ↦ u y t)) ≤
      vorticityEnstrophyField (vecCurl (fun y ↦ u y t')) * Real.exp (2 * M * (t - t')) := by
  let E : ℝ → ℝ := fun s ↦ vorticityEnstrophyField (vecCurl (fun y ↦ u y s))
  let g : ℝ → ℝ := fun s ↦ E s * Real.exp (-(2 * M) * (s - t'))
  have hE_cont : ContinuousOn E (Icc t' T) :=
    continuousOn_vorticityEnstrophyField (hu.of_le (by norm_num)) hW fun s hs x ↦
      (sobolev_parts_le (hsob s hs x)).2.1
  have hg_hd (s : ℝ) (hs : s ∈ Ioo t' T) :
      HasDerivAt g ((deriv E s - 2 * M * E s) * Real.exp (-(2 * M) * (s - t'))) s := by
    have hE_hd := hasDerivAt_vorticityEnstrophyField hν hU hM hns hu hW hu_bdd hDu_bdd hsob hs
    have hexp_hd : HasDerivAt (fun r ↦ Real.exp (-(2 * M) * (r - t')))
        (-(2 * M) * Real.exp (-(2 * M) * (s - t'))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const t').const_mul (-(2 * M))).exp
    exact ((hE_hd.differentiableAt.hasDerivAt).mul hexp_hd).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Icc t' T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t' T)
      (hE_cont.mul ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousOn))
      (by rw [interior_Icc]; exact fun s hs ↦ (hg_hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hg_hd s hs).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (deriv_vorticityEnstrophyField_le hν hU hM hns hu hW hu_bdd hDu_bdd hsob hs))
          (Real.exp_pos _).le)
  have hgt : g t ≤ E t' := by
    simpa [g] using hg_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_pos (2 * M * (t - t'))).le
  have hcancel : g t * Real.exp (2 * M * (t - t')) = E t := by
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add, show -(2 * M) * (t - t') + 2 * M * (t - t') = 0 by ring,
      Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- **$L^2$ enstrophy Grönwall inequality.** Let $(u, p)$ be a classical 3D incompressible
Navier–Stokes solution on $[t', T]$ with $\nu \ge 0$ and $u \in C^3(\mathbb{R}^3 \times
\mathbb{R})$. If $u$ and $Du$ are uniformly bounded on $\mathbb{R}^3 \times [t', T]$ with
$\|D_x u(x, t)\| \le M$, and $\|\omega\|^2 + \sum_i \|\nabla \omega_i\|^2 + \|\Delta \omega\|^2
\le W(x)$ for an integrable profile $W \in L^1(\mathbb{R}^3)$, then
$\mathcal{E}(\omega(\cdot, t)) \le \mathcal{E}(\omega(\cdot, t')) e^{2 M (t - t')}$ for all
$t \in [t', T]$. -/
theorem vorticityEnstrophy_le_mul_exp {ρ ν t' T U M : ℝ} (hν : 0 ≤ ν)
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {W : Vec3 → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Icc t' T) u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hW : Integrable W volume)
    (hu_bdd : ∀ t ∈ Icc t' T, ∀ x, ‖u x t‖ ≤ U)
    (hDu_bdd : ∀ t ∈ Icc t' T, ∀ x, ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M)
    (hsob : ∀ t ∈ Icc t' T, ∀ x,
      ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        (∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2) +
        ‖Δ (vecCurl (fun y ↦ u y t)) x‖ ^ 2 ≤ W x)
    {t : ℝ} (ht : t ∈ Icc t' T) :
    vorticityEnstrophyField (vecCurl (fun y ↦ u y t)) ≤
      vorticityEnstrophyField (vecCurl (fun y ↦ u y t')) * Real.exp (2 * M * (t - t')) :=
  vorticityEnstrophy_le_mul_exp_of_support_bound hν
    ((norm_nonneg (u 0 t)).trans (hu_bdd t ht 0))
    ((norm_nonneg _).trans (hDu_bdd t ht 0))
    hns hu hW (fun s hs x _ ↦ hu_bdd s hs x) (fun s hs x _ ↦ hDu_bdd s hs x) hsob ht

end EnstrophyGronwall

/-! ### 4. Persistence of irrotationality -/

section IrrotationalPersistence

/-- **Persistence of irrotationality ($H^2$ Sobolev form).** Under $H^2$ vorticity domination and
uniform velocity/gradient bounds on $[t', T]$ with $\nu \ge 0$, if $\nabla \times u(\cdot, t') = 0$
everywhere on $\mathbb{R}^3$, then $\nabla \times u(\cdot, t) = 0$ everywhere for all
$t \in [t', T]$. -/
theorem vecCurl_eq_zero_of_vecCurl_eq_zero_sobolev {ρ ν t' T U M : ℝ} (hν : 0 ≤ ν)
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ} {W : Vec3 → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Icc t' T) u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hW : Integrable W volume)
    (hu_bdd : ∀ t ∈ Icc t' T, ∀ x, ‖u x t‖ ≤ U)
    (hDu_bdd : ∀ t ∈ Icc t' T, ∀ x, ‖fderiv ℝ (fun y ↦ u y t) x‖ ≤ M)
    (hsob : ∀ t ∈ Icc t' T, ∀ x,
      ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        (∑ i : Fin 3, ‖∇ (fun y ↦ vecCurl (fun z ↦ u z t) y i) x‖ ^ 2) +
        ‖Δ (vecCurl (fun y ↦ u y t)) x‖ ^ 2 ≤ W x)
    (hinit : ∀ x, vecCurl (fun y ↦ u y t') x = 0)
    {t : ℝ} (ht : t ∈ Icc t' T) (x : Vec3) :
    vecCurl (fun y ↦ u y t) x = 0 := by
  have hle := vorticityEnstrophy_le_mul_exp hν hns hu hW hu_bdd hDu_bdd hsob ht
  rw [vorticityEnstrophyField_eq_zero_of_eq_zero hinit, zero_mul] at hle
  have hw_cont : Continuous (vecCurl (fun y ↦ u y t)) :=
    ((hu.comp (contDiff_id.prodMk contDiff_const)).vecCurl (m := 2) (by norm_num)).continuous
  exact eq_zero_of_vorticityEnstrophyField_eq_zero hw_cont
    (integrable_norm_sq_of_sobolev hw_cont hW (hsob t ht))
    (le_antisymm hle (vorticityEnstrophyField_nonneg _)) x

private lemma continuous_uncurry_slice_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → ℝ → F}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    Continuous (fun q : E × ℝ ↦ fderiv ℝ (fun y ↦ v y q.2) q.1) := by
  have heq : (fun q : E × ℝ ↦ fderiv ℝ (fun y ↦ v y q.2) q.1) =
      fun q : E × ℝ ↦ (fderiv ℝ (Function.uncurry v) q).comp (inl ℝ E ℝ) := by
    ext ⟨x, t⟩ w
    have hcomp := (hv.differentiable one_ne_zero (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    have hfn : Function.uncurry v ∘ (fun y : E ↦ (y, t)) = fun y : E ↦ v y t := rfl
    rw [hfn] at hcomp; rw [hcomp.fderiv]
  rw [heq]
  exact ((compL ℝ E (E × ℝ) F).flip (inl ℝ E ℝ)).continuous.comp (hv.continuous_fderiv one_ne_zero)

private lemma continuous_uncurry_slice_grad {v : Vec3 → ℝ → Vec3}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (i : Fin 3) :
    Continuous (fun q : Vec3 × ℝ ↦ ∇ (fun y ↦ v y q.2 i) q.1) := by
  have hfd := continuous_uncurry_slice_fderiv (v := fun y s ↦ v y s i) (contDiff_coord hv i)
  have heq : (fun q : Vec3 × ℝ ↦ ∇ (fun y ↦ v y q.2 i) q.1) =
      fun q : Vec3 × ℝ ↦ (toDual ℝ Vec3).symm (fderiv ℝ (fun y ↦ v y q.2 i) q.1) :=
    funext fun q ↦ by simp [gradient]
  rw [heq]; exact (toDual ℝ Vec3).symm.continuous.comp hfd

private lemma continuous_uncurry_slice_laplacian {v : Vec3 → ℝ → Vec3}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) :
    Continuous (fun q : Vec3 × ℝ ↦ Δ (fun y ↦ v y q.2) q.1) := by
  let b := basisFun (Fin 3) ℝ
  have hbi (j : Fin 3) : b j = single j (1 : ℝ) := by simp [b]
  have h2 := (hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have heq : (fun q : Vec3 × ℝ ↦ Δ (fun y ↦ v y q.2) q.1) = fun q : Vec3 × ℝ ↦
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (Function.uncurry v)) q
        (single j 1, (0 : ℝ)) (single j 1, (0 : ℝ)) := funext fun ⟨x, t⟩ ↦ by
    have hv_sl : ContDiff ℝ 2 (fun y ↦ v y t) := hv.comp (contDiff_id.prodMk contDiff_const)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hv_sl.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfd1 : (fun y : Vec3 ↦ fderiv ℝ (fun z ↦ v z t) y (b j)) =
        fun y : Vec3 ↦ fderiv ℝ (Function.uncurry v) (y, t) (single j 1, (0 : ℝ)) :=
      funext fun y ↦ by
        have hcomp := (hv.differentiable (by norm_num) (y, t)).hasFDerivAt.comp y
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)
        have hfn : Function.uncurry v ∘ (fun z : Vec3 ↦ (z, t)) = fun z : Vec3 ↦ v z t := rfl
        rw [hfn] at hcomp; rw [hcomp.fderiv, hbi j]; rfl
    have hfd_y : HasFDerivAt (fun y : Vec3 ↦ fderiv ℝ (Function.uncurry v) (y, t))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry v)) (x, t)).comp (inl ℝ Vec3 ℝ)) x :=
      ((hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, t)).hasFDerivAt.comp
        x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    rw [hfd1, (hfd_y.clm_apply (hasFDerivAt_const (single j 1, (0 : ℝ)) x)).fderiv, hbi j]; simp
  rw [heq]
  exact continuous_finsetSum Finset.univ fun _ _ ↦
    (h2.clm_apply continuous_const).clm_apply continuous_const

/-- **Persistence of irrotationality (locally uniform compact vorticity support).** Let $(u, p)$
be a classical 3D incompressible Navier–Stokes solution on $[t', \infty)$ with $\nu \ge 0$ and
$u \in C^3(\mathbb{R}^3 \times \mathbb{R})$ (in particular, this holds for $u \in C^\infty$). If
on every compact horizon $[t', T]$ the vorticity $\nabla \times u(\cdot, t)$ is supported inside a
compact spatial set $K \subseteq \mathbb{R}^3$ (independent of $t \in [t', T]$) and
$\nabla \times u(\cdot, t') = 0$ everywhere, then $\nabla \times u(\cdot, t) = 0$ everywhere for
all $t \ge t'$. No global bound on $u$ or $Du$ is required. -/
theorem vecCurl_eq_zero_of_vecCurl_eq_zero_compactSupport {ρ ν t' : ℝ} (hν : 0 ≤ ν)
    {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν (Ici t') u p)
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hsupp : ∀ T ≥ t', ∃ K : Set Vec3, IsCompact K ∧
      ∀ t ∈ Icc t' T, Function.support (vecCurl (fun y ↦ u y t)) ⊆ K)
    (hinit : ∀ x, vecCurl (fun y ↦ u y t') x = 0)
    {t : ℝ} (ht : t' ≤ t) (x : Vec3) :
    vecCurl (fun y ↦ u y t) x = 0 := by
  obtain ⟨K, hK, hK_supp⟩ := hsupp t ht
  have hQ_comp : IsCompact (K ×ˢ Icc t' t) := hK.prod isCompact_Icc
  let vort : Vec3 → ℝ → Vec3 := fun y s ↦ vecCurl (fun z ↦ u z s) y
  have hv_cd : ContDiff ℝ 2 (Function.uncurry vort) :=
    contDiff_uncurry_vecCurl (m := 2) hu (by norm_num)
  obtain ⟨U₀, hU₀⟩ := hQ_comp.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := hQ_comp.exists_bound_of_continuousOn
    (continuous_uncurry_slice_fderiv (hu.of_le (by norm_num))).continuousOn
  let sobFn : Vec3 × ℝ → ℝ := fun q ↦
    ‖vort q.1 q.2‖ ^ 2 + (∑ i : Fin 3, ‖∇ (fun y ↦ vort y q.2 i) q.1‖ ^ 2) +
      ‖Δ (fun y ↦ vort y q.2) q.1‖ ^ 2
  have hsob_cont : Continuous sobFn :=
    ((hv_cd.continuous.norm.pow 2).add (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_uncurry_slice_grad (hv_cd.of_le (by norm_num)) i).norm.pow 2)).add
      ((continuous_uncurry_slice_laplacian hv_cd).norm.pow 2)
  obtain ⟨B₀, hB₀⟩ := hQ_comp.exists_bound_of_continuousOn hsob_cont.continuousOn
  let W : Vec3 → ℝ := K.indicator fun _ ↦ max 0 B₀
  have hW_int : Integrable W volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hsob_le : ∀ s ∈ Icc t' t, ∀ y, sobFn (y, s) ≤ W y := fun s hs y ↦ by
    dsimp only [W]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      have hnn : 0 ≤ sobFn (y, s) :=
        add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (sq_nonneg _)
      exact ((Real.norm_of_nonneg hnn).symm.trans_le (hB₀ (y, s) ⟨hy, hs⟩)).trans (le_max_right _ _)
    · rw [indicator_of_notMem hy]
      have hev : (fun z ↦ vort z s) =ᶠ[𝓝 y] 0 :=
        eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy) fun z hz ↦ by
          by_contra hne; exact hz (hK_supp s hs hne)
      have hgrad0 (i : Fin 3) : ∇ (fun z ↦ vort z s i) y = 0 := by
        have hevi : (fun z ↦ vort z s i) =ᶠ[𝓝 y] 0 :=
          hev.mono fun z hz ↦ congr_arg (fun v : Vec3 ↦ v i) hz
        simp [gradient, hevi.fderiv_eq]
      have hlap0 : Δ (fun z ↦ vort z s) y = 0 := by
        have h1 : fderiv ℝ (fun z ↦ vort z s) =ᶠ[𝓝 y] 0 := by
          filter_upwards [hev.eventuallyEq_nhds] with z hz; rw [hz.fderiv_eq]; simp
        rw [TauCeti.laplacian_eq_traceL, h1.fderiv_eq]; simp
      simp [sobFn, hev.self_of_nhds, hgrad0, hlap0]
  have hle := vorticityEnstrophy_le_mul_exp_of_support_bound hν (le_max_left 0 U₀)
    (le_max_left 0 M₀) (hns.mono fun _ hs ↦ hs.1) hu hW_int
    (fun s hs y hne ↦ (hU₀ (y, s) ⟨hK_supp s hs hne, hs⟩).trans (le_max_right _ _))
    (fun s hs y hne ↦ (hM₀ (y, s) ⟨hK_supp s hs hne, hs⟩).trans (le_max_right _ _))
    hsob_le ⟨ht, le_rfl⟩
  rw [vorticityEnstrophyField_eq_zero_of_eq_zero hinit, zero_mul] at hle
  have hwt_cont : Continuous (vecCurl (fun y ↦ u y t)) :=
    ((hu.comp (contDiff_id.prodMk contDiff_const)).vecCurl (m := 2) (by norm_num)).continuous
  exact eq_zero_of_vorticityEnstrophyField_eq_zero hwt_cont
    (integrable_norm_sq_of_sobolev hwt_cont hW_int (hsob_le t ⟨ht, le_rfl⟩))
    (le_antisymm hle (vorticityEnstrophyField_nonneg _)) x

end IrrotationalPersistence

/-! ### 5. 3D Navier–Stokes Tychonoff shear-flow lift -/

section TychonoffShear

/-- Three-dimensional Tychonoff shear velocity field
$u(x, t) = (0, v_{\nu, t'}(x_0, t), 0)$, obtained by lifting the odd 1D Tychonoff null solution
`tychonoffHeatSolOdd` of the heat equation via `shearVel3D`. -/
@[expose] def tychonoffShearVel3D (ν t' : ℝ) (x : Vec3) (t : ℝ) : Vec3 :=
  shearVel3D (tychonoffHeatSolOdd ν t') x t

lemma tychonoffShearVel3D_def (ν t' : ℝ) (x : Vec3) (t : ℝ) :
    tychonoffShearVel3D ν t' x t = shearVel3D (tychonoffHeatSolOdd ν t') x t := rfl

@[simp, grind =] lemma tychonoffShearVel3D_apply_zero (ν t' : ℝ) (x : Vec3) (t : ℝ) :
    tychonoffShearVel3D ν t' x t 0 = 0 := rfl

@[simp, grind =] lemma tychonoffShearVel3D_apply_one (ν t' : ℝ) (x : Vec3) (t : ℝ) :
    tychonoffShearVel3D ν t' x t 1 = tychonoffHeatSolOdd ν t' (x 0) t := rfl

@[simp, grind =] lemma tychonoffShearVel3D_apply_two (ν t' : ℝ) (x : Vec3) (t : ℝ) :
    tychonoffShearVel3D ν t' x t 2 = 0 := rfl

/-- The Tychonoff shear velocity field vanishes identically for all $t \le t'$. -/
theorem tychonoffShearVel3D_of_le (ν t' : ℝ) (x : Vec3) {t : ℝ} (ht : t ≤ t') :
    tychonoffShearVel3D ν t' x t = 0 := by
  ext i; fin_cases i <;> simp [tychonoffHeatSolOdd_of_le ht]

/-- Joint $C^\infty$ smoothness of `tychonoffShearVel3D` on $\mathbb{R}^3 \times \mathbb{R}$ for
$\nu > 0$. -/
theorem contDiff_tychonoffShearVel3D {ν : ℝ} (hν : 0 < ν) (t' : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (tychonoffShearVel3D ν t')) := by
  rw [show Function.uncurry (tychonoffShearVel3D ν t') = fun q : Vec3 × ℝ ↦
      tychonoffHeatSolOdd ν t' (q.1 0) q.2 • single (1 : Fin 3) (1 : ℝ) by
    ext ⟨x, t⟩ i; fin_cases i <;> simp]
  exact ((contDiff_tychonoffHeatSolOdd hν t').comp
    (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).prodMk contDiff_snd)).smul contDiff_const

/-- The Tychonoff shear velocity field is divergence-free everywhere. -/
theorem spatialDiv_tychonoffShearVel3D (ν t' : ℝ) (x : Vec3) (t : ℝ) :
    spatialDiv (fun y ↦ tychonoffShearVel3D ν t' y t) x = 0 := by
  rw [show (fun y ↦ tychonoffShearVel3D ν t' y t) =
      fun y ↦ shearVel3D (tychonoffHeatSolOdd ν t') y t from
    funext fun y ↦ tychonoffShearVel3D_def ν t' y t]
  exact spatialDiv_shearVel3D_eq_zero _ x t

/-- Self-convection $(u \cdot \nabla) u$ vanishes identically for `tychonoffShearVel3D`. -/
theorem spatialConvection_tychonoffShearVel3D_self (ν t' : ℝ) (x : Vec3) (t : ℝ) :
    spatialConvection (fun y ↦ tychonoffShearVel3D ν t' y t)
      (fun y ↦ tychonoffShearVel3D ν t' y t) x = 0 := by
  rw [show (fun y ↦ tychonoffShearVel3D ν t' y t) =
      fun y ↦ shearVel3D (tychonoffHeatSolOdd ν t') y t from
    funext fun y ↦ tychonoffShearVel3D_def ν t' y t]
  exact spatialConvection_shearVel3D_self_eq_zero _ x t

/-- **Global 3D Navier–Stokes solution.** For every $\rho > 0$ and $\nu > 0$,
`tychonoffShearVel3D ν t'` with zero pressure is a global classical 3D incompressible
Navier–Stokes solution on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem isClassicalNavierStokes3D_tychonoffShearVel3D {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (t' : ℝ) :
    IsClassicalNavierStokes3D ρ ν Set.univ (tychonoffShearVel3D ν t') (fun _ _ ↦ 0) := by
  rw [show tychonoffShearVel3D ν t' = shearVel3D (tychonoffHeatSolOdd ν t') from
    funext fun x ↦ funext fun t ↦ tychonoffShearVel3D_def ν t' x t]
  have hcd := contDiff_tychonoffHeatSolOdd hν t'
  exact isClassicalNavierStokes3D_shearVel3D hρ
    (fun t _ ↦ (hcd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
    (fun r t _ ↦ (hcd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
    (fun r t _ ↦ deriv_tychonoffHeatSolOdd_time hν t' r t)

/-- Exact vorticity of `tychonoffShearVel3D` for $\nu > 0$:
$(\nabla \times u)(x, t) = (0, 0, u_{\mathrm{even}}(x_0, t))$. -/
theorem vecCurl_tychonoffShearVel3D {ν : ℝ} (hν : 0 < ν) (t' : ℝ) (x : Vec3) (t : ℝ) :
    vecCurl (fun y ↦ tychonoffShearVel3D ν t' y t) x =
      single 2 (tychonoffHeatSolEven ν t' (x 0) t) := by
  rw [show (fun y ↦ tychonoffShearVel3D ν t' y t) =
      fun y ↦ shearVel3D (tychonoffHeatSolOdd ν t') y t from
    funext fun y ↦ tychonoffShearVel3D_def ν t' y t,
    vecCurl_shearVel3D, (hasDerivAt_tychonoffHeatSolOdd_space hν t' (x 0) t).deriv]

/-- The vorticity of `tychonoffShearVel3D` vanishes identically for all $t \le t'$. -/
theorem vecCurl_tychonoffShearVel3D_of_le (ν t' : ℝ) (x : Vec3) {t : ℝ} (ht : t ≤ t') :
    vecCurl (fun y ↦ tychonoffShearVel3D ν t' y t) x = 0 := by
  rw [show (fun y ↦ tychonoffShearVel3D ν t' y t) = 0 from
    funext fun y ↦ tychonoffShearVel3D_of_le ν t' y ht, vecCurl_zero]

/-- Vorticity of `tychonoffShearVel3D` at the spatial origin:
$(\nabla \times u)(0, t) = (0, 0, g(t - t'))$, where $g$ is the flat Gevrey-2 profile
`tychonoffFlatProfile`. -/
theorem vecCurl_tychonoffShearVel3D_zero {ν : ℝ} (hν : 0 < ν) (t' t : ℝ) :
    vecCurl (fun y ↦ tychonoffShearVel3D ν t' y t) 0 =
      single 2 (tychonoffFlatProfile (t - t')) := by
  rw [vecCurl_tychonoffShearVel3D hν t' 0 t]; simp

/-- For every $\nu > 0$ and $t > t'$, the vorticity of `tychonoffShearVel3D` is nonzero at the
spatial origin. -/
theorem vecCurl_tychonoffShearVel3D_zero_ne_zero {ν t' t : ℝ} (hν : 0 < ν) (ht : t' < t) :
    vecCurl (fun y ↦ tychonoffShearVel3D ν t' y t) 0 ≠ 0 := by
  rw [vecCurl_tychonoffShearVel3D_zero hν t' t]
  intro h0
  have h2 : tychonoffFlatProfile (t - t') = 0 := by
    simpa using congr_arg (fun v : Vec3 ↦ v 2) h0
  exact (tychonoffFlatProfile_pos (sub_pos.mpr ht)).ne' h2

/-- **Sharpness witness for persistence of irrotationality.** For every $\rho > 0$, $\nu > 0$,
and $t' \in \mathbb{R}$, there exists a globally smooth $C^\infty$ classical 3D incompressible
Navier–Stokes solution $(u, p)$ on $\mathbb{R}^3 \times \mathbb{R}$ that vanishes identically for
all $t \le t'$ (hence is irrotational for all $t \le t'$), yet develops nonzero vorticity at every
time $t > t'$. This shows that growth or support hypotheses cannot be dropped from persistence of
irrotationality. -/
theorem exists_tychonoffShearVel3D_irrotational_failure {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (t' : ℝ) :
    ∃ (u : Vec3 → ℝ → Vec3) (p : Vec3 → ℝ → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      IsClassicalNavierStokes3D ρ ν Set.univ u p ∧
      (∀ t ≤ t', ∀ x, u x t = 0) ∧
      (∀ t ≤ t', ∀ x, vecCurl (fun y ↦ u y t) x = 0) ∧
      (∀ t > t', ∃ x, vecCurl (fun y ↦ u y t) x ≠ 0) :=
  ⟨tychonoffShearVel3D ν t', fun _ _ ↦ 0, contDiff_tychonoffShearVel3D hν t',
    isClassicalNavierStokes3D_tychonoffShearVel3D hρ hν t',
    fun _ ht x ↦ tychonoffShearVel3D_of_le ν t' x ht,
    fun _ ht x ↦ vecCurl_tychonoffShearVel3D_of_le ν t' x ht,
    fun _ ht ↦ ⟨0, vecCurl_tychonoffShearVel3D_zero_ne_zero hν ht⟩⟩

end TychonoffShear

end PaperLib.PDE
end
