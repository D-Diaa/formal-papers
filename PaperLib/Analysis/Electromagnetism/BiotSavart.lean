module

public import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian

/-!
# Three-Dimensional Magnetic Helicity, Biot–Savart Potentials, and Gauge Invariance

Reusable three-dimensional classical magnetic helicity infrastructure on
`Vec3 = EuclideanSpace ℝ (Fin 3)`, including the Biot–Savart kernel and vector potential,
agreement with the Coulomb-potential Biot–Savart operator `PaperLib.PDE.biotSavartOp` and solenoidal
curl recovery, Gauss linking helicity, self-mutual subdomain decompositions, the Poincaré scalar
potential lemma on open convex domains, relative magnetic helicity, gauge invariance on 3D boxes
and horizontal slabs, and explicit non-vacuity witnesses.

## Main declarations

* Biot–Savart kernel and potential: `Electromagnetism.biotSavartKernel`,
  `Electromagnetism.inner_biotSavartKernel_swap`, `Electromagnetism.biotSavartPotentialOn`,
  `Electromagnetism.biotSavartPotential`, `Electromagnetism.integrable_biotSavartKernel`,
  `Electromagnetism.biotSavartPotential_eq_biotSavartOp`,
  `Electromagnetism.vecCurl_biotSavartPotential`.
* Classical helicity, Gauss linking, and decompositions: `Electromagnetism.classicalHelicity`,
  `Electromagnetism.gaussLinkingHelicity`, `Electromagnetism.gaussLinkingHelicity_symm`,
  `Electromagnetism.classicalHelicity_biotSavartOn_eq_gaussLinking`,
  `Electromagnetism.classicalHelicity_biotSavart_eq_gaussLinking`,
  `Electromagnetism.gaussLinkingHelicity_finset_decomp`,
  `Electromagnetism.gaussLinkingHelicity_add_decomp`.
* Relative helicity and gauge invariance on boxes and slabs:
  `Electromagnetism.relativeHelicity`,
  `Electromagnetism.poincare_scalarPotential_of_vecCurl_eq_zero`,
  `Electromagnetism.boxSet`, `Electromagnetism.integral_inner_gradient_eq_zero_of_box`,
  `Electromagnetism.classicalHelicity_gauge_invariant_box`,
  `Electromagnetism.relativeHelicity_gauge_invariant_box`, `Electromagnetism.slabBox`,
  `Electromagnetism.integral_inner_gradient_eq_zero_of_slab`,
  `Electromagnetism.relativeHelicity_gauge_invariant_slab`.
* Non-vacuity witnesses: `Electromagnetism.exists_nontrivial_gaussLinkingHelicity`,
  `Electromagnetism.exists_nontrivial_relativeHelicity`.
-/

@[expose] public section

noncomputable section

namespace Electromagnetism

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  MeasureTheory Metric PaperLib.PDE Set TauCeti.PDE TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Biot–Savart kernel and vector potential -/

section BiotSavart

/-- Three-dimensional Biot–Savart kernel
$K_{\mathrm{BS}}(B_y, x, y) = B_y \times \frac{x - y}{\|x - y\|^3}$ on `Vec3`
(extended by $0$ at the diagonal $x = y$ via Lean's totalized inverse). -/
def biotSavartKernel (B_y x y : Vec3) : Vec3 :=
  crossProduct3D B_y ((‖x - y‖ ^ 3)⁻¹ • (x - y))

lemma biotSavartKernel_def (B_y x y : Vec3) :
    biotSavartKernel B_y x y = crossProduct3D B_y ((‖x - y‖ ^ 3)⁻¹ • (x - y)) := rfl

@[grind =] lemma biotSavartKernel_apply (B_y x y : Vec3) :
    biotSavartKernel B_y x y = crossProduct3D B_y ((‖x - y‖ ^ 3)⁻¹ • (x - y)) := rfl

@[simp] lemma biotSavartKernel_zero_left (x y : Vec3) : biotSavartKernel 0 x y = 0 := by
  simp [biotSavartKernel_def]

@[simp] lemma biotSavartKernel_neg_left (B_y x y : Vec3) :
    biotSavartKernel (-B_y) x y = -biotSavartKernel B_y x y := by
  ext i; fin_cases i <;> simp [biotSavartKernel_def] <;> ring

@[simp] lemma biotSavartKernel_smul_left (c : ℝ) (B_y x y : Vec3) :
    biotSavartKernel (c • B_y) x y = c • biotSavartKernel B_y x y := by
  ext i; fin_cases i <;> simp [biotSavartKernel_def] <;> ring

lemma biotSavartKernel_add_left (B₁ B₂ x y : Vec3) :
    biotSavartKernel (B₁ + B₂) x y = biotSavartKernel B₁ x y + biotSavartKernel B₂ x y := by
  ext i; fin_cases i <;> simp [biotSavartKernel_def] <;> ring

lemma biotSavartKernel_sub_left (B₁ B₂ x y : Vec3) :
    biotSavartKernel (B₁ - B₂) x y = biotSavartKernel B₁ x y - biotSavartKernel B₂ x y := by
  ext i; fin_cases i <;> simp [biotSavartKernel_def] <;> ring

/-- Kernel exchange symmetry for the Gauss linking integrand:
$\langle B_1, K_{\mathrm{BS}}(B_2, x, y) \rangle = \langle B_2, K_{\mathrm{BS}}(B_1, y, x) \rangle$
for all $B_1, B_2, x, y \in \mathbb{R}^3$. -/
theorem inner_biotSavartKernel_swap (B₁ B₂ x y : Vec3) :
    ⟪B₁, biotSavartKernel B₂ x y⟫_ℝ = ⟪B₂, biotSavartKernel B₁ y x⟫_ℝ := by
  have hsub : y - x = -(x - y) := (neg_sub x y).symm
  simp only [biotSavartKernel_def, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two, PiLp.smul_apply, smul_eq_mul, hsub, norm_neg, PiLp.neg_apply]
  ring

private lemma norm_crossProduct3D_le (u v : Vec3) : ‖crossProduct3D u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, crossProduct3D_apply_zero,
    crossProduct3D_apply_one, crossProduct3D_apply_two]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

/-- Pointwise inverse-square bound $\|K_{\mathrm{BS}}(B_y, x, y)\| \le \|B_y\| \|x - y\|^{-2}$,
valid for all $x, y \in \mathbb{R}^3$ including the diagonal $x = y$. -/
theorem norm_biotSavartKernel_le (B_y x y : Vec3) :
    ‖biotSavartKernel B_y x y‖ ≤ ‖B_y‖ * (‖x - y‖ ^ 2)⁻¹ := by
  rw [biotSavartKernel_def]
  refine (norm_crossProduct3D_le B_y _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))]
  rcases eq_or_ne (x - y) 0 with hxy | hxy
  · simp [hxy]
  · have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
    field_simp [hn.ne']; rfl

/-- Biot–Savart vector potential on a domain $\Omega \subseteq \mathbb{R}^3$:
$$A_{\Omega}(x) = \frac{1}{4\pi} \int_\Omega B(y) \times \frac{x - y}{\|x - y\|^3} \, dy.$$ -/
def biotSavartPotentialOn (Ω : Set Vec3) (B : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  (4 * Real.pi)⁻¹ • ∫ y in Ω, biotSavartKernel (B y) x y

lemma biotSavartPotentialOn_def (Ω : Set Vec3) (B : Vec3 → Vec3) (x : Vec3) :
    biotSavartPotentialOn Ω B x = (4 * Real.pi)⁻¹ • ∫ y in Ω, biotSavartKernel (B y) x y := rfl

@[grind =] lemma biotSavartPotentialOn_apply (Ω : Set Vec3) (B : Vec3 → Vec3) (x : Vec3) :
    biotSavartPotentialOn Ω B x = (4 * Real.pi)⁻¹ • ∫ y in Ω, biotSavartKernel (B y) x y := rfl

@[simp] lemma biotSavartPotentialOn_empty (B : Vec3 → Vec3) (x : Vec3) :
    biotSavartPotentialOn ∅ B x = 0 := by simp [biotSavartPotentialOn_def]

/-- Full-space three-dimensional Biot–Savart vector potential
$$A(x) = \frac{1}{4\pi} \int_{\mathbb{R}^3} B(y) \times \frac{x - y}{\|x - y\|^3} \, dy.$$ -/
def biotSavartPotential (B : Vec3 → Vec3) : Vec3 → Vec3 := biotSavartPotentialOn Set.univ B

lemma biotSavartPotential_def (B : Vec3 → Vec3) :
    biotSavartPotential B = biotSavartPotentialOn Set.univ B := rfl

@[simp, grind =] lemma biotSavartPotential_apply (B : Vec3 → Vec3) (x : Vec3) :
    biotSavartPotential B x = (4 * Real.pi)⁻¹ • ∫ y, biotSavartKernel (B y) x y := by
  rw [biotSavartPotential_def, biotSavartPotentialOn_apply, Measure.restrict_univ]

private lemma volume_real_unitBall_three :
    volume.real (ball (0 : Vec3) 1) = Real.pi * 4 / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

private lemma norm_fderiv_newtonianKernel_three_eq (z : Vec3) :
    ‖fderiv ℝ (TauCeti.newtonianKernel 3) z‖ = (4 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [TauCeti.fderiv_newtonianKernel 3 (by decide) 0]
  · have hexp : (1 : ℝ) - ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [TauCeti.norm_fderiv_newtonianKernel 3 (by decide) hz, volume_real_unitBall_three,
      hexp, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
    congr 1; field_simp; ring

private lemma continuous_crossProduct3D :
    Continuous (fun q : Vec3 × Vec3 ↦ crossProduct3D q.1 q.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun m ↦ ?_)
  fin_cases m
  · exact ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
      ((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd) |>.sub
      (((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
        ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd))
  · exact ((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
      ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd) |>.sub
      (((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
        ((proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd))
  · exact ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
      ((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd) |>.sub
      (((proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst).mul
        ((proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd))

private lemma locallyIntegrable_fderiv_newtonianKernel_three_sub (x : Vec3) :
    LocallyIntegrable (fun y : Vec3 ↦ fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)) volume := by
  have hmp : Measure.map (⇑(Homeomorph.subLeft x)) volume = volume :=
    (Measure.measurePreserving_sub_left volume x).map_eq
  have h := (locallyIntegrable_map_homeomorph (Homeomorph.subLeft x)
    (f := fun z : Vec3 ↦ fderiv ℝ (TauCeti.newtonianKernel 3) z) (μ := volume)).mp
  rw [hmp] at h
  exact h (TauCeti.locallyIntegrable_fderiv_newtonianKernel 3)

/-- Integrability of the 3D Biot–Savart kernel against any continuous compactly supported vector
field $B : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem integrable_biotSavartKernel {B : Vec3 → Vec3}
    (hB : Continuous B) (hc : HasCompactSupport B) (x : Vec3) :
    Integrable (fun y ↦ biotSavartKernel (B y) x y) volume := by
  let K := tsupport B
  have hK_comp : IsCompact K := hc.isCompact
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hB.continuousOn
  have hloc_norm :
      LocallyIntegrable (fun y : Vec3 ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖) volume :=
    fun y ↦ (locallyIntegrable_fderiv_newtonianKernel_three_sub x y).norm
  have hK_int : IntegrableOn (fun y ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖) K volume :=
    hloc_norm.integrableOn_isCompact hK_comp
  have hmeas_snd : Measurable (fun z : Vec3 ↦ (‖x - z‖ ^ 3)⁻¹ • (x - z)) := by
    have hsub : Measurable (fun z : Vec3 ↦ x - z) := measurable_const.sub measurable_id
    exact ((hsub.norm.pow_const 3).inv).smul hsub
  have hmeas : AEStronglyMeasurable (fun y ↦ biotSavartKernel (B y) x y) volume :=
    continuous_crossProduct3D.comp_aestronglyMeasurable₂ hB.aestronglyMeasurable
      hmeas_snd.aestronglyMeasurable
  have hdom : IntegrableOn (fun y ↦ biotSavartKernel (B y) x y) K volume := by
    refine (hK_int.const_mul (M * (4 * Real.pi))).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hK_comp.measurableSet] with y hy
    refine (norm_biotSavartKernel_le (B y) x y).trans ?_
    have hinv : (‖x - y‖ ^ 2)⁻¹ =
        4 * Real.pi * ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖ := by
      rw [norm_fderiv_newtonianKernel_three_eq (x - y), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    rw [hinv]
    calc ‖B y‖ * (4 * Real.pi * ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖)
        ≤ M * (4 * Real.pi * ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖) :=
          mul_le_mul_of_nonneg_right (hM y hy) (by positivity)
      _ = M * (4 * Real.pi) * ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖ := by ring
  have hsupp : Function.support (fun y ↦ biotSavartKernel (B y) x y) ⊆ K := fun y hy ↦
    subset_tsupport B (by by_contra h; exact hy (by simp [Function.notMem_support.mp h]))
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hdom

private lemma fderiv_newtonianKernel_three_apply (z : Vec3) (j : Fin 3) :
    fderiv ℝ (TauCeti.newtonianKernel 3) z (single j 1) =
      -(4 * Real.pi)⁻¹ * ((‖z‖ ^ 3)⁻¹ * z j) := by
  have hinner : ⟪z, single j (1 : ℝ)⟫_ℝ = z j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hrpow : ‖z‖ ^ (-((3 : ℕ) : ℝ)) = (‖z‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
  rw [TauCeti.fderiv_newtonianKernel_apply 3 (by decide) z (single j 1),
    volume_real_unitBall_three, hinner, hrpow]
  field_simp; ring

private lemma integral_newtonianKernel_three_mul_fderiv {g : Vec3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x v : Vec3) :
    ∫ y : Vec3, TauCeti.newtonianKernel 3 (x - y) * fderiv ℝ g y v =
      ∫ y : Vec3, fderiv ℝ (TauCeti.newtonianKernel 3) (x - y) v * g y := by
  let hhomeo : Homeomorph Vec3 Vec3 :=
    { toFun := fun z ↦ x - z
      invFun := fun y ↦ x - y
      left_inv := fun z ↦ sub_sub_cancel x z
      right_inv := fun y ↦ sub_sub_cancel x y
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  have hg_shift : ContDiff ℝ 1 (g ∘ ⇑hhomeo) := hg.comp (contDiff_const.sub contDiff_id)
  have hc_shift : HasCompactSupport (g ∘ ⇑hhomeo) := hc.comp_homeomorph hhomeo
  have hibp := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul
    (n := 3) hg_shift hc_shift v
  have hfderiv_shift : ∀ z : Vec3, fderiv ℝ (g ∘ ⇑hhomeo) z v = -fderiv ℝ g (x - z) v :=
    fun z ↦ by
      have hcomp := (hg.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
      rw [show (g ∘ fun w : Vec3 ↦ x - w) = (g ∘ ⇑hhomeo) from rfl] at hcomp
      rw [hcomp.fderiv]; simp
  simp_rw [Function.comp_apply, hfderiv_shift, mul_neg, integral_neg, neg_inj] at hibp
  rw [← integral_sub_left_eq_self
      (fun y ↦ TauCeti.newtonianKernel 3 (x - y) * fderiv ℝ g y v) volume x,
    ← integral_sub_left_eq_self
      (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3) (x - y) v * g y) volume x]
  simpa [hhomeo, sub_sub_cancel] using hibp

/-- Agreement of the explicit Biot–Savart integral `biotSavartPotential B` with the
Coulomb-potential operator `PaperLib.PDE.biotSavartOp B = curl (G₃ ⋆ B)` for every
$B \in C^1_c(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem biotSavartPotential_eq_biotSavartOp {B : Vec3 → Vec3}
    (hB : ContDiff ℝ 1 B) (hc : HasCompactSupport B) (x : Vec3) :
    biotSavartPotential B x = biotSavartOp B x := by
  have hBc : ∀ k : Fin 3, ContDiff ℝ 1 (fun y ↦ B y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hB
  have hBcs : ∀ k : Fin 3, HasCompactSupport (fun y ↦ B y k) :=
    fun k ↦ hc.comp_left (map_zero (proj k : Vec3 →L[ℝ] ℝ))
  have hcoord : ∀ k : Fin 3, (fun y ↦ coulombPotential3D B y k) =
      coulombPotential3D (fun y ↦ B y k) := fun k ↦
    funext fun y ↦ coulombPotential3D_comp_clm (proj k : Vec3 →L[ℝ] ℝ) hB.continuous hc y
  have hint_coord : ∀ k : Fin 3, Integrable (fun y ↦ biotSavartKernel (B y) x y k) volume :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).integrable_comp (integrable_biotSavartKernel hB.continuous hc x)
  have hint_term : ∀ (k j : Fin 3),
      Integrable (fun y ↦ fderiv ℝ (TauCeti.newtonianKernel 3) (x - y) (single j 1) * B y k)
        volume := fun k j ↦ by
    have hsmul := (locallyIntegrable_fderiv_newtonianKernel_three_sub
      x).integrable_smul_left_of_hasCompactSupport (hBc k).continuous (hBcs k)
    simpa [smul_eq_mul, mul_comm] using hsmul.apply_continuousLinearMap (single j 1)
  ext m
  rw [biotSavartPotential_apply, PiLp.smul_apply, smul_eq_mul,
    eval_integral_piLp hint_coord m, biotSavartOp_apply, vecCurl_apply,
    hcoord (curlIndexPair m).2, hcoord (curlIndexPair m).1,
    fderiv_coulombPotential3D_apply (hBc _) (hBcs _) x _,
    fderiv_coulombPotential3D_apply (hBc _) (hBcs _) x _]
  have hconv_eq : ∀ (k j : Fin 3),
      coulombPotential3D (fun y ↦ fderiv ℝ (fun z ↦ B z k) y (single j 1)) x =
        ∫ y : Vec3, fderiv ℝ (TauCeti.newtonianKernel 3) (x - y) (single j 1) * B y k := by
    intro k j
    rw [coulombPotential3D_apply]
    simp_rw [← TauCeti.newtonianKernel_three, smul_eq_mul]
    exact integral_newtonianKernel_three_mul_fderiv (hBc k) (hBcs k) x (single j 1)
  rw [hconv_eq _ _, hconv_eq _ _,
    ← integral_sub (hint_term (curlIndexPair m).2 (curlIndexPair m).1)
      (hint_term (curlIndexPair m).1 (curlIndexPair m).2),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp_rw [fderiv_newtonianKernel_three_apply]
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two, biotSavartKernel_def, crossProduct3D_apply_zero, crossProduct3D_apply_one,
      crossProduct3D_apply_two, PiLp.smul_apply, smul_eq_mul] <;>
    ring

/-- Solenoidal Biot–Savart recovery: for every divergence-free
$B \in C^2_c(\mathbb{R}^3; \mathbb{R}^3)$,
$\mathrm{curl}(\mathrm{biotSavartPotential}\,B)(x) = B(x)$ at every $x \in \mathbb{R}^3$. -/
theorem vecCurl_biotSavartPotential {B : Vec3 → Vec3}
    (hB : ContDiff ℝ 2 B) (hc : HasCompactSupport B)
    (hdiv : ∀ x, spatialDiv B x = 0) (x : Vec3) :
    vecCurl (biotSavartPotential B) x = B x := by
  have heq : biotSavartPotential B = biotSavartOp B :=
    funext fun y ↦ biotSavartPotential_eq_biotSavartOp (hB.of_le one_le_two) hc y
  rw [heq]
  exact vecCurl_biotSavartOp_of_spatialDiv_eq_zero hB hc hdiv x

end BiotSavart

/-! ### Classical helicity, Gauss linking integral, and subdomain decompositions -/

section HelicityAndLinking

/-- Classical magnetic helicity $H(\Omega; A, B) = \int_\Omega \langle A(x), B(x) \rangle \, dx$
of a vector potential $A$ and magnetic field $B$ over $\Omega \subseteq \mathbb{R}^3$. -/
def classicalHelicity (Ω : Set Vec3) (A B : Vec3 → Vec3) : ℝ :=
  ∫ x in Ω, ⟪A x, B x⟫_ℝ

lemma classicalHelicity_def (Ω : Set Vec3) (A B : Vec3 → Vec3) :
    classicalHelicity Ω A B = ∫ x in Ω, ⟪A x, B x⟫_ℝ := rfl

@[grind =] lemma classicalHelicity_apply (Ω : Set Vec3) (A B : Vec3 → Vec3) :
    classicalHelicity Ω A B = ∫ x in Ω, ⟪A x, B x⟫_ℝ := rfl

@[simp] lemma classicalHelicity_empty (A B : Vec3 → Vec3) : classicalHelicity ∅ A B = 0 := by
  simp [classicalHelicity_def]

@[simp] lemma classicalHelicity_zero_left (Ω : Set Vec3) (B : Vec3 → Vec3) :
    classicalHelicity Ω 0 B = 0 := by simp [classicalHelicity_def]

@[simp] lemma classicalHelicity_zero_right (Ω : Set Vec3) (A : Vec3 → Vec3) :
    classicalHelicity Ω A 0 = 0 := by simp [classicalHelicity_def]

lemma classicalHelicity_add_left {Ω : Set Vec3} {A₁ A₂ B : Vec3 → Vec3}
    (h₁ : IntegrableOn (fun x ↦ ⟪A₁ x, B x⟫_ℝ) Ω volume)
    (h₂ : IntegrableOn (fun x ↦ ⟪A₂ x, B x⟫_ℝ) Ω volume) :
    classicalHelicity Ω (A₁ + A₂) B = classicalHelicity Ω A₁ B + classicalHelicity Ω A₂ B := by
  simp only [classicalHelicity_apply, Pi.add_apply, inner_add_left]; exact integral_add h₁ h₂

lemma classicalHelicity_add_right {Ω : Set Vec3} {A B₁ B₂ : Vec3 → Vec3}
    (h₁ : IntegrableOn (fun x ↦ ⟪A x, B₁ x⟫_ℝ) Ω volume)
    (h₂ : IntegrableOn (fun x ↦ ⟪A x, B₂ x⟫_ℝ) Ω volume) :
    classicalHelicity Ω A (B₁ + B₂) = classicalHelicity Ω A B₁ + classicalHelicity Ω A B₂ := by
  simp only [classicalHelicity_apply, Pi.add_apply, inner_add_right]; exact integral_add h₁ h₂

lemma classicalHelicity_sub_left {Ω : Set Vec3} {A₁ A₂ B : Vec3 → Vec3}
    (h₁ : IntegrableOn (fun x ↦ ⟪A₁ x, B x⟫_ℝ) Ω volume)
    (h₂ : IntegrableOn (fun x ↦ ⟪A₂ x, B x⟫_ℝ) Ω volume) :
    classicalHelicity Ω (A₁ - A₂) B = classicalHelicity Ω A₁ B - classicalHelicity Ω A₂ B := by
  simp only [classicalHelicity_apply, Pi.sub_apply, inner_sub_left]; exact integral_sub h₁ h₂

lemma classicalHelicity_sub_right {Ω : Set Vec3} {A B₁ B₂ : Vec3 → Vec3}
    (h₁ : IntegrableOn (fun x ↦ ⟪A x, B₁ x⟫_ℝ) Ω volume)
    (h₂ : IntegrableOn (fun x ↦ ⟪A x, B₂ x⟫_ℝ) Ω volume) :
    classicalHelicity Ω A (B₁ - B₂) = classicalHelicity Ω A B₁ - classicalHelicity Ω A B₂ := by
  simp only [classicalHelicity_apply, Pi.sub_apply, inner_sub_right]; exact integral_sub h₁ h₂

lemma classicalHelicity_smul_left (Ω : Set Vec3) (c : ℝ) (A B : Vec3 → Vec3) :
    classicalHelicity Ω (c • A) B = c * classicalHelicity Ω A B := by
  simp only [classicalHelicity_apply, Pi.smul_apply, real_inner_smul_left]
  exact integral_const_mul c (fun x ↦ ⟪A x, B x⟫_ℝ)

lemma classicalHelicity_smul_right (Ω : Set Vec3) (c : ℝ) (A B : Vec3 → Vec3) :
    classicalHelicity Ω A (c • B) = c * classicalHelicity Ω A B := by
  simp only [classicalHelicity_apply, Pi.smul_apply, real_inner_smul_right]
  exact integral_const_mul c (fun x ↦ ⟪A x, B x⟫_ℝ)

/-- Gauss linking magnetic helicity
$$\mathcal{L}(\Omega_1, \Omega_2; B_1, B_2) =
  \frac{1}{4\pi} \int_{\Omega_1 \times \Omega_2}
  \left\langle B_1(x), B_2(y) \times \frac{x - y}{\|x - y\|^3} \right\rangle \, dx \, dy.$$ -/
def gaussLinkingHelicity (Ω₁ Ω₂ : Set Vec3) (B₁ B₂ : Vec3 → Vec3) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ p in Ω₁ ×ˢ Ω₂, ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ

lemma gaussLinkingHelicity_def (Ω₁ Ω₂ : Set Vec3) (B₁ B₂ : Vec3 → Vec3) :
    gaussLinkingHelicity Ω₁ Ω₂ B₁ B₂ =
      (4 * Real.pi)⁻¹ * ∫ p in Ω₁ ×ˢ Ω₂, ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ := rfl

@[grind =] lemma gaussLinkingHelicity_apply (Ω₁ Ω₂ : Set Vec3) (B₁ B₂ : Vec3 → Vec3) :
    gaussLinkingHelicity Ω₁ Ω₂ B₁ B₂ =
      (4 * Real.pi)⁻¹ * ∫ p in Ω₁ ×ˢ Ω₂, ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ := rfl

@[simp] lemma gaussLinkingHelicity_empty_left (Ω₂ : Set Vec3) (B₁ B₂ : Vec3 → Vec3) :
    gaussLinkingHelicity ∅ Ω₂ B₁ B₂ = 0 := by simp [gaussLinkingHelicity_def]

@[simp] lemma gaussLinkingHelicity_empty_right (Ω₁ : Set Vec3) (B₁ B₂ : Vec3 → Vec3) :
    gaussLinkingHelicity Ω₁ ∅ B₁ B₂ = 0 := by simp [gaussLinkingHelicity_def]

/-- Symmetry of Gauss linking helicity:
$\mathcal{L}(\Omega_1, \Omega_2; B_1, B_2) = \mathcal{L}(\Omega_2, \Omega_1; B_2, B_1)$. -/
theorem gaussLinkingHelicity_symm (Ω₁ Ω₂ : Set Vec3) (B₁ B₂ : Vec3 → Vec3) :
    gaussLinkingHelicity Ω₁ Ω₂ B₁ B₂ = gaussLinkingHelicity Ω₂ Ω₁ B₂ B₁ := by
  rw [gaussLinkingHelicity_apply, gaussLinkingHelicity_apply,
    Measure.volume_eq_prod (α := Vec3) (β := Vec3)]
  have hswap := setIntegral_prod_swap (μ := volume) (ν := volume) Ω₂ Ω₁
    (fun p : Vec3 × Vec3 ↦ ⟪B₂ p.1, biotSavartKernel (B₁ p.2) p.1 p.2⟫_ℝ)
  have hcongr : (fun p : Vec3 × Vec3 ↦
      ⟪B₂ p.swap.1, biotSavartKernel (B₁ p.swap.2) p.swap.1 p.swap.2⟫_ℝ) =
      fun p : Vec3 × Vec3 ↦ ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ :=
    funext fun p ↦ (inner_biotSavartKernel_swap (B₁ p.1) (B₂ p.2) p.1 p.2).symm
  rw [hcongr] at hswap
  rw [hswap]

/-- Equivalence between classical helicity of the Biot–Savart potential on $\Omega_1$ induced by
$B_2$ on $\Omega_2$ and the Gauss linking integral over $\Omega_1 \times \Omega_2$. -/
theorem classicalHelicity_biotSavartOn_eq_gaussLinking
    {Ω₁ Ω₂ : Set Vec3} {B₁ B₂ : Vec3 → Vec3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hBS : ∀ᵐ x ∂(volume.restrict Ω₁), IntegrableOn (fun y ↦ biotSavartKernel (B₂ y) x y) Ω₂ volume)
    (hint : IntegrableOn
      (fun p : Vec3 × Vec3 ↦ ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ)
      (Ω₁ ×ˢ Ω₂) volume) :
    classicalHelicity Ω₁ (biotSavartPotentialOn Ω₂ B₂) B₁ =
      gaussLinkingHelicity Ω₁ Ω₂ B₁ B₂ := by
  let F : Vec3 × Vec3 → ℝ := fun p ↦ ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ
  have hprod : (∫ p in Ω₁ ×ˢ Ω₂, F p) = ∫ x in Ω₁, ∫ y in Ω₂, F (x, y) := by
    rw [← integral_indicator (hΩ₁.prod hΩ₂)]
    have hint' : Integrable ((Ω₁ ×ˢ Ω₂).indicator F) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff (hΩ₁.prod hΩ₂)).mpr hint
    rw [Measure.volume_eq_prod (α := Vec3) (β := Vec3), integral_prod _ hint']
    have hinner : ∀ x : Vec3, (∫ y : Vec3, (Ω₁ ×ˢ Ω₂).indicator F (x, y)) =
        Ω₁.indicator (fun u ↦ ∫ v in Ω₂, F (u, v)) x := fun x ↦ by
      by_cases hx : x ∈ Ω₁
      · have heq : (fun y : Vec3 ↦ (Ω₁ ×ˢ Ω₂).indicator F (x, y)) =
            Ω₂.indicator (fun v ↦ F (x, v)) := funext fun y ↦ by
          by_cases hy : y ∈ Ω₂ <;> simp [Set.indicator, Set.mem_prod, hx, hy]
        rw [heq, integral_indicator hΩ₂, Set.indicator_of_mem hx]
      · have heq : (fun y : Vec3 ↦ (Ω₁ ×ˢ Ω₂).indicator F (x, y)) = 0 := funext fun y ↦ by
          simp [Set.indicator, Set.mem_prod, hx]
        simp [hx]
    simp_rw [hinner, integral_indicator hΩ₁]
  rw [classicalHelicity_apply, gaussLinkingHelicity_apply]
  change (∫ x in Ω₁, ⟪(4 * Real.pi)⁻¹ • ∫ y in Ω₂, biotSavartKernel (B₂ y) x y, B₁ x⟫_ℝ) =
    (4 * Real.pi)⁻¹ * ∫ p in Ω₁ ×ˢ Ω₂, F p
  simp_rw [real_inner_smul_left]
  rw [integral_const_mul, hprod]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hBS] with x hx
  have hcomm := ((innerSL ℝ (B₁ x)).integral_comp_comm hx).symm
  simp_rw [innerSL_apply_apply] at hcomm
  rw [real_inner_comm, hcomm]

private lemma exists_nonneg_bound_on_tsupport {B : Vec3 → Vec3}
    (hB : Continuous B) (hc : HasCompactSupport B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ tsupport B, ‖B x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hB.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun x hx ↦ (hM x hx).trans (le_max_left M 0)⟩

/-- Product integrability of the Gauss linking integrand for continuous compactly supported
fields. -/
theorem integrableOn_inner_biotSavartKernel_prod (Ω₁ Ω₂ : Set Vec3) {B₁ B₂ : Vec3 → Vec3}
    (hB₁ : Continuous B₁) (hc₁ : HasCompactSupport B₁)
    (hB₂ : Continuous B₂) (hc₂ : HasCompactSupport B₂) :
    IntegrableOn (fun p : Vec3 × Vec3 ↦ ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ)
      (Ω₁ ×ˢ Ω₂) volume := by
  refine Integrable.integrableOn ?_
  let F : Vec3 × Vec3 → ℝ := fun p ↦ ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ
  have hmeas_snd : Measurable (fun p : Vec3 × Vec3 ↦ (‖p.1 - p.2‖ ^ 3)⁻¹ • (p.1 - p.2)) := by
    have hsub : Measurable (fun p : Vec3 × Vec3 ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
    exact ((hsub.norm.pow_const 3).inv).smul hsub
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    continuous_inner.comp_aestronglyMeasurable₂ hB₁.aestronglyMeasurable.comp_fst
      (continuous_crossProduct3D.comp_aestronglyMeasurable₂ hB₂.aestronglyMeasurable.comp_snd
        hmeas_snd.aestronglyMeasurable)
  rw [Measure.volume_eq_prod, integrable_prod_iff hF_meas]
  refine ⟨Eventually.of_forall fun x ↦
    (innerSL ℝ (B₁ x)).integrable_comp (integrable_biotSavartKernel hB₂ hc₂ x), ?_⟩
  obtain ⟨R₁, hR₁⟩ := hc₁.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hc₂.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max (max R₁ R₂) 0
  have hsub₁ : tsupport B₁ ⊆ closedBall 0 R :=
    hR₁.trans (closedBall_subset_closedBall (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hsub₂ : tsupport B₂ ⊆ closedBall 0 R :=
    hR₂.trans (closedBall_subset_closedBall (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_nonneg_bound_on_tsupport hB₁ hc₁
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_nonneg_bound_on_tsupport hB₂ hc₂
  let C_int : ℝ := M₁ * M₂ * (4 * Real.pi) *
    ∫ z in closedBall (0 : Vec3) (2 * R), ‖fderiv ℝ (TauCeti.newtonianKernel 3) z‖
  have hloc_z :
      LocallyIntegrable (fun z : Vec3 ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) z‖) volume :=
    fun z ↦ (TauCeti.locallyIntegrable_fderiv_newtonianKernel 3 z).norm
  have hbound : ∀ x ∈ tsupport B₁, (∫ y : Vec3, ‖F (x, y)‖) ≤ C_int := by
    intro x hx
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hsub₁ hx)
    have hint_y : Integrable (fun y : Vec3 ↦ ‖F (x, y)‖) volume :=
      ((innerSL ℝ (B₁ x)).integrable_comp (integrable_biotSavartKernel hB₂ hc₂ x)).norm
    have hint_z : IntegrableOn (fun z : Vec3 ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) z‖)
        (closedBall 0 (2 * R)) volume :=
      hloc_z.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))
    have hint_dom : Integrable (fun y : Vec3 ↦ M₁ * M₂ * (4 * Real.pi) *
        (closedBall (0 : Vec3) (2 * R)).indicator
          (fun z ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) z‖) (x - y)) volume :=
      (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (Homeomorph.subLeft x).measurableEmbedding).mpr
          ((integrable_indicator_iff measurableSet_closedBall).mpr hint_z)).const_mul
        (M₁ * M₂ * (4 * Real.pi))
    have hpt : ∀ y : Vec3, ‖F (x, y)‖ ≤ M₁ * M₂ * (4 * Real.pi) *
        (closedBall (0 : Vec3) (2 * R)).indicator
          (fun z ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) z‖) (x - y) := fun y ↦ by
      by_cases hy : y ∈ tsupport B₂
      · have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hsub₂ hy)
        have hxyR : x - y ∈ closedBall (0 : Vec3) (2 * R) := by
          rw [mem_closedBall_zero_iff]
          exact (norm_sub_le x y).trans (by linarith)
        rw [Set.indicator_of_mem hxyR]
        have hinv : (‖x - y‖ ^ 2)⁻¹ =
            4 * Real.pi * ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖ := by
          rw [norm_fderiv_newtonianKernel_three_eq (x - y), ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
        calc ‖F (x, y)‖
            ≤ ‖B₁ x‖ * ‖biotSavartKernel (B₂ y) x y‖ := abs_real_inner_le_norm _ _
          _ ≤ M₁ * (‖B₂ y‖ * (‖x - y‖ ^ 2)⁻¹) :=
              mul_le_mul (hM₁ x hx) (norm_biotSavartKernel_le (B₂ y) x y) (norm_nonneg _) hM₁_nn
          _ ≤ M₁ * (M₂ * (‖x - y‖ ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hM₂ y hy) (inv_nonneg.mpr (sq_nonneg _))) hM₁_nn
          _ = M₁ * M₂ * (4 * Real.pi) * ‖fderiv ℝ (TauCeti.newtonianKernel 3) (x - y)‖ := by
              rw [hinv]; ring
      · dsimp only [F]
        rw [image_eq_zero_of_notMem_tsupport hy, biotSavartKernel_zero_left, inner_zero_right,
          norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hM₁_nn hM₂_nn) (by positivity))
          (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) (x - y))
    refine (integral_mono hint_y hint_dom hpt).trans_eq ?_
    rw [integral_const_mul, integral_sub_left_eq_self
      (fun z ↦ (closedBall (0 : Vec3) (2 * R)).indicator
        (fun w ↦ ‖fderiv ℝ (TauCeti.newtonianKernel 3) w‖) z) volume x,
      integral_indicator measurableSet_closedBall]
  have hon : IntegrableOn (fun x : Vec3 ↦ ∫ y : Vec3, ‖F (x, y)‖) (tsupport B₁) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := C_int) (hs := hc₁.isCompact.measure_lt_top.ne))
      hF_meas.norm.integral_prod_right'.restrict ?_
    filter_upwards [ae_restrict_mem hc₁.isCompact.measurableSet] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hbound x hx
  have hsupp_x : Function.support (fun x : Vec3 ↦ ∫ y : Vec3, ‖F (x, y)‖) ⊆ tsupport B₁ := by
    intro x hx
    by_contra hnx
    have hBx : B₁ x = 0 := image_eq_zero_of_notMem_tsupport hnx
    exact hx (by simp [F, hBx])
  exact (integrableOn_iff_integrable_of_support_subset hsupp_x).mp hon

/-- Full-space equivalence between classical helicity of `biotSavartPotential B₂` against `B₁`
and the Gauss linking integral for continuous compactly supported vector fields. -/
theorem classicalHelicity_biotSavart_eq_gaussLinking {B₁ B₂ : Vec3 → Vec3}
    (hB₁ : Continuous B₁) (hc₁ : HasCompactSupport B₁)
    (hB₂ : Continuous B₂) (hc₂ : HasCompactSupport B₂) :
    classicalHelicity Set.univ (biotSavartPotential B₂) B₁ =
      gaussLinkingHelicity Set.univ Set.univ B₁ B₂ :=
  classicalHelicity_biotSavartOn_eq_gaussLinking MeasurableSet.univ MeasurableSet.univ
    (Eventually.of_forall fun x ↦ (integrable_biotSavartKernel hB₂ hc₂ x).integrableOn)
    (integrableOn_inner_biotSavartKernel_prod Set.univ Set.univ hB₁ hc₁ hB₂ hc₂)

/-- Finite subdomain self-and-mutual decomposition of Gauss linking helicity: for pairwise
disjoint measurable subdomains $\{\Omega_i\}_{i \in s}$ and $B = \sum_{i \in s} B_i$ with
$\mathrm{supp}(B_i) \subseteq \Omega_i$,
$$\mathcal{L}\!\left(\bigcup_{i \in s} \Omega_i, \bigcup_{i \in s} \Omega_i; B, B\right) =
  \sum_{i \in s} \mathcal{L}(\Omega_i, \Omega_i; B_i, B_i) +
  \sum_{i \in s} \sum_{j \in s \setminus \{i\}} \mathcal{L}(\Omega_i, \Omega_j; B_i, B_j).$$ -/
theorem gaussLinkingHelicity_finset_decomp {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (Ω : ι → Set Vec3) (B : ι → Vec3 → Vec3)
    (hΩ : ∀ i ∈ s, MeasurableSet (Ω i))
    (hdisj : (s : Set ι).PairwiseDisjoint Ω)
    (hsupp : ∀ i ∈ s, ∀ x ∉ Ω i, B i x = 0)
    (hint : ∀ i ∈ s, ∀ j ∈ s,
      IntegrableOn (fun p : Vec3 × Vec3 ↦ ⟪B i p.1, biotSavartKernel (B j p.2) p.1 p.2⟫_ℝ)
        (Ω i ×ˢ Ω j) volume) :
    gaussLinkingHelicity (⋃ i ∈ s, Ω i) (⋃ i ∈ s, Ω i) (∑ i ∈ s, B i) (∑ i ∈ s, B i) =
      (∑ i ∈ s, gaussLinkingHelicity (Ω i) (Ω i) (B i) (B i)) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, gaussLinkingHelicity (Ω i) (Ω j) (B i) (B j) := by
  let Btot : Vec3 → Vec3 := ∑ i ∈ s, B i
  let f : Vec3 × Vec3 → ℝ := fun p ↦ ⟪Btot p.1, biotSavartKernel (Btot p.2) p.1 p.2⟫_ℝ
  have hprod_eq : (⋃ i ∈ s, Ω i) ×ˢ (⋃ i ∈ s, Ω i) = ⋃ q ∈ s ×ˢ s, Ω q.1 ×ˢ Ω q.2 := by
    ext p; simp only [Set.mem_prod, Set.mem_iUnion, Finset.mem_product, Prod.exists]; tauto
  have hmeas_q : ∀ q ∈ s ×ˢ s, MeasurableSet (Ω q.1 ×ˢ Ω q.2) := fun q hq ↦
    (hΩ q.1 (Finset.mem_product.mp hq).1).prod (hΩ q.2 (Finset.mem_product.mp hq).2)
  have hdisj_q : ((s ×ˢ s : Finset (ι × ι)) : Set (ι × ι)).PairwiseDisjoint
      (fun q ↦ Ω q.1 ×ˢ Ω q.2) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
    by_cases h1 : q₁.1 = q₂.1
    · exact Set.disjoint_prod.mpr (Or.inr (hdisj hq₁.2 hq₂.2 fun h ↦ hne (Prod.ext h1 h)))
    · exact Set.disjoint_prod.mpr (Or.inl (hdisj hq₁.1 hq₂.1 h1))
  have hBtot_on : ∀ i ∈ s, ∀ x ∈ Ω i, Btot x = B i x := by
    intro i hi x hx
    simp only [Btot, Finset.sum_apply]
    refine Finset.sum_eq_single i (fun k hk hki ↦ ?_) (fun hi' ↦ absurd hi hi')
    exact hsupp k hk x (Set.disjoint_left.mp (hdisj hi hk hki.symm) hx)
  have hf_on : ∀ q ∈ s ×ˢ s, ∀ p ∈ Ω q.1 ×ˢ Ω q.2,
      f p = ⟪B q.1 p.1, biotSavartKernel (B q.2 p.2) p.1 p.2⟫_ℝ := by
    intro q hq p hp
    rw [Finset.mem_product] at hq; rw [Set.mem_prod] at hp
    simp only [f, hBtot_on q.1 hq.1 p.1 hp.1, hBtot_on q.2 hq.2 p.2 hp.2]
  have hint_q : ∀ q ∈ s ×ˢ s, IntegrableOn f (Ω q.1 ×ˢ Ω q.2) volume := fun q hq ↦
    (hint q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2).congr_fun
      (fun p hp ↦ (hf_on q hq p hp).symm) (hmeas_q q hq)
  rw [gaussLinkingHelicity_apply, hprod_eq,
    integral_biUnion_finset (s ×ˢ s) hmeas_q hdisj_q hint_q]
  have hterm : ∀ q ∈ s ×ˢ s, (∫ p in Ω q.1 ×ˢ Ω q.2, f p) =
      ∫ p in Ω q.1 ×ˢ Ω q.2, ⟪B q.1 p.1, biotSavartKernel (B q.2 p.2) p.1 p.2⟫_ℝ :=
    fun q hq ↦ setIntegral_congr_fun (hmeas_q q hq) (hf_on q hq)
  rw [Finset.sum_congr rfl hterm, Finset.sum_product, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← gaussLinkingHelicity_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦
    (Finset.add_sum_erase s (fun j ↦ gaussLinkingHelicity (Ω i) (Ω j) (B i) (B j)) hi).symm

/-- Two-subdomain self-and-mutual decomposition of Gauss linking helicity: for disjoint measurable
$\Omega_1, \Omega_2$ and $B_1, B_2$ supported in $\Omega_1, \Omega_2$ respectively,
$$\mathcal{L}(\Omega_1 \cup \Omega_2, \Omega_1 \cup \Omega_2; B_1 + B_2, B_1 + B_2) =
  \mathcal{L}(\Omega_1, \Omega_1; B_1, B_1) + \mathcal{L}(\Omega_2, \Omega_2; B_2, B_2) +
  2 \, \mathcal{L}(\Omega_1, \Omega_2; B_1, B_2).$$ -/
theorem gaussLinkingHelicity_add_decomp (Ω₁ Ω₂ : Set Vec3) (B₁ B₂ : Vec3 → Vec3)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂)
    (hsupp₁ : ∀ x ∉ Ω₁, B₁ x = 0) (hsupp₂ : ∀ x ∉ Ω₂, B₂ x = 0)
    (hint₁₁ : IntegrableOn
      (fun p : Vec3 × Vec3 ↦ ⟪B₁ p.1, biotSavartKernel (B₁ p.2) p.1 p.2⟫_ℝ)
      (Ω₁ ×ˢ Ω₁) volume)
    (hint₁₂ : IntegrableOn
      (fun p : Vec3 × Vec3 ↦ ⟪B₁ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ)
      (Ω₁ ×ˢ Ω₂) volume)
    (hint₂₂ : IntegrableOn
      (fun p : Vec3 × Vec3 ↦ ⟪B₂ p.1, biotSavartKernel (B₂ p.2) p.1 p.2⟫_ℝ)
      (Ω₂ ×ˢ Ω₂) volume) :
    gaussLinkingHelicity (Ω₁ ∪ Ω₂) (Ω₁ ∪ Ω₂) (B₁ + B₂) (B₁ + B₂) =
      gaussLinkingHelicity Ω₁ Ω₁ B₁ B₁ + gaussLinkingHelicity Ω₂ Ω₂ B₂ B₂ +
        2 * gaussLinkingHelicity Ω₁ Ω₂ B₁ B₂ := by
  have hint₂₁ : IntegrableOn
      (fun p : Vec3 × Vec3 ↦ ⟪B₂ p.1, biotSavartKernel (B₁ p.2) p.1 p.2⟫_ℝ)
      (Ω₂ ×ˢ Ω₁) volume := by
    have hsw := hint₁₂.swap
    rw [← Measure.volume_eq_prod] at hsw
    refine hsw.congr_fun (fun p _ ↦ ?_) (hΩ₂.prod hΩ₁)
    exact inner_biotSavartKernel_swap (B₁ p.2) (B₂ p.1) p.2 p.1
  let Ωf : Fin 2 → Set Vec3 := ![Ω₁, Ω₂]
  let Bf : Fin 2 → Vec3 → Vec3 := ![B₁, B₂]
  have hΩf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), MeasurableSet (Ωf i) :=
    fun i _ ↦ by fin_cases i <;> assumption
  have hdisjf : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint Ωf := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  have hsuppf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ x ∉ Ωf i, Bf i x = 0 :=
    fun i _ ↦ by fin_cases i <;> [exact hsupp₁; exact hsupp₂]
  have hintf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      IntegrableOn (fun p : Vec3 × Vec3 ↦ ⟪Bf i p.1, biotSavartKernel (Bf j p.2) p.1 p.2⟫_ℝ)
        (Ωf i ×ˢ Ωf j) volume := fun i _ j _ ↦ by
    fin_cases i <;> fin_cases j <;> [exact hint₁₁; exact hint₁₂; exact hint₂₁; exact hint₂₂]
  have hfin := gaussLinkingHelicity_finset_decomp Finset.univ Ωf Bf hΩf hdisjf hsuppf hintf
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin 2)), Ωf i) = Ω₁ ∪ Ω₂ := by
    ext x; simp [Ωf, Fin.exists_fin_two]
  have hB : (∑ i ∈ (Finset.univ : Finset (Fin 2)), Bf i) = B₁ + B₂ := by
    ext x m; simp [Bf, Fin.sum_univ_two]
  rw [hU, hB] at hfin
  rw [hfin]
  have he0 : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
  have he1 : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
  simp only [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Ωf, Bf,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [gaussLinkingHelicity_symm Ω₂ Ω₁ B₂ B₁]
  ring

end HelicityAndLinking

/-! ### Relative helicity and gauge invariance on 3D boxes and horizontal slabs -/

section GaugeInvariance

/-- Relative magnetic helicity
$$H_{\mathrm{rel}}(\Omega; A_1, A_2, B_1, B_2) =
  \int_\Omega \langle A_1(x) + A_2(x), B_1(x) - B_2(x) \rangle \, dx.$$ -/
def relativeHelicity (Ω : Set Vec3) (A₁ A₂ B₁ B₂ : Vec3 → Vec3) : ℝ :=
  ∫ x in Ω, ⟪A₁ x + A₂ x, B₁ x - B₂ x⟫_ℝ

lemma relativeHelicity_def (Ω : Set Vec3) (A₁ A₂ B₁ B₂ : Vec3 → Vec3) :
    relativeHelicity Ω A₁ A₂ B₁ B₂ = ∫ x in Ω, ⟪A₁ x + A₂ x, B₁ x - B₂ x⟫_ℝ := rfl

@[grind =] lemma relativeHelicity_apply (Ω : Set Vec3) (A₁ A₂ B₁ B₂ : Vec3 → Vec3) :
    relativeHelicity Ω A₁ A₂ B₁ B₂ = ∫ x in Ω, ⟪A₁ x + A₂ x, B₁ x - B₂ x⟫_ℝ := rfl

@[simp] lemma relativeHelicity_empty (A₁ A₂ B₁ B₂ : Vec3 → Vec3) :
    relativeHelicity ∅ A₁ A₂ B₁ B₂ = 0 := by simp [relativeHelicity_def]

@[simp] lemma relativeHelicity_self (Ω : Set Vec3) (A B : Vec3 → Vec3) :
    relativeHelicity Ω A A B B = 0 := by simp [relativeHelicity_def]

private lemma fderiv_coord_at {F : Vec3 → Vec3} {a : Vec3} (hF : DifferentiableAt ℝ F a)
    (i : Fin 3) (v : Vec3) : fderiv ℝ (fun y ↦ F y i) a v = fderiv ℝ F a v i := by
  have hcomp := ((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp a hF.hasFDerivAt).fderiv
  exact congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L v) hcomp

private lemma vec3_eq_sum_single (v : Vec3) : v = ∑ i : Fin 3, v i • single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- **Poincaré lemma for curl-free fields on open convex domains.** If $U \subseteq \mathbb{R}^3$
is open and convex and $F \in C^1(U; \mathbb{R}^3)$ satisfies $\mathrm{curl}\,F = 0$ on $U$, then
there exists $\varphi \in C^2(U; \mathbb{R})$ such that $\nabla \varphi = F$ on $U$. -/
theorem poincare_scalarPotential_of_vecCurl_eq_zero {U : Set Vec3}
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) {F : Vec3 → Vec3}
    (hF : ContDiffOn ℝ 1 F U) (hcurl : ∀ x ∈ U, vecCurl F x = 0) :
    ∃ φ : Vec3 → ℝ, ContDiffOn ℝ 2 φ U ∧ ∀ x ∈ U, ∇ φ x = F x := by
  let η : Vec3 → Vec3 →L[ℝ] ℝ := fun x ↦ innerSL ℝ (F x)
  have hη_diff : DifferentiableOn ℝ η U :=
    (innerSL ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ)).differentiable.comp_differentiableOn
      (hF.differentiableOn one_ne_zero)
  have hη_symm : ∀ a ∈ U, ∀ x y : Vec3, fderiv ℝ η a x y = fderiv ℝ η a y x := by
    intro a ha x y
    have hFa : DifferentiableAt ℝ F a :=
      (hF.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds ha)
    have hcomp : fderiv ℝ η a = (innerSL ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ)).comp (fderiv ℝ F a) :=
      ((innerSL ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ)).hasFDerivAt.comp a hFa.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hcurl_a := hcurl a ha
    have hc0 : fderiv ℝ (fun z ↦ F z 2) a (single 1 1) =
        fderiv ℝ (fun z ↦ F z 1) a (single 2 1) := by
      have h0 := congr_arg (fun v : Vec3 ↦ v 0) hcurl_a
      rw [vecCurl_apply, curlIndexPair_zero, PiLp.zero_apply] at h0
      exact sub_eq_zero.mp h0
    have hc1 : fderiv ℝ (fun z ↦ F z 0) a (single 2 1) =
        fderiv ℝ (fun z ↦ F z 2) a (single 0 1) := by
      have h1 := congr_arg (fun v : Vec3 ↦ v 1) hcurl_a
      rw [vecCurl_apply, curlIndexPair_one, PiLp.zero_apply] at h1
      exact sub_eq_zero.mp h1
    have hc2 : fderiv ℝ (fun z ↦ F z 1) a (single 0 1) =
        fderiv ℝ (fun z ↦ F z 0) a (single 1 1) := by
      have h2 := congr_arg (fun v : Vec3 ↦ v 2) hcurl_a
      rw [vecCurl_apply, curlIndexPair_two, PiLp.zero_apply] at h2
      exact sub_eq_zero.mp h2
    have hexpand : ∀ u v : Vec3, ⟪fderiv ℝ F a u, v⟫_ℝ =
        ∑ j : Fin 3, ∑ i : Fin 3, u i * v j * fderiv ℝ (fun z ↦ F z j) a (single i 1) := by
      intro u v
      conv_lhs => rw [vec3_eq_sum_single u, map_sum, sum_inner]
      simp_rw [map_smul, real_inner_smul_left, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, fderiv_coord_at hFa, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hexpand x y, hexpand y x]
    simp only [Fin.sum_univ_three, hc0, hc1, hc2]
    ring
  obtain ⟨φ, hφ⟩ := hU_conv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU_open hη_diff hη_symm
  refine ⟨φ, ?_, fun a ha ↦ ?_⟩
  · have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h2, contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU_open]
    refine ⟨fun a ha ↦ (hφ a ha).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    exact ((innerSL ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ)).contDiff.comp_contDiffOn hF).congr
      fun a ha ↦ (hφ a ha).fderiv
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, (hφ a ha).fderiv]
    simp [η]

/-- Closed coordinate box $\prod_{i=0}^2 [a_i, b_i] \subseteq \mathbb{R}^3$. -/
def boxSet (a b : Fin 3 → ℝ) : Set Vec3 := {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

lemma boxSet_def (a b : Fin 3 → ℝ) : boxSet a b = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

@[simp, grind =] lemma mem_boxSet_iff {a b : Fin 3 → ℝ} {x : Vec3} :
    x ∈ boxSet a b ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

@[measurability] lemma measurableSet_boxSet (a b : Fin 3 → ℝ) : MeasurableSet (boxSet a b) := by
  have heq : boxSet a b = ⋂ i : Fin 3, (proj i : Vec3 →L[ℝ] ℝ) ⁻¹' Set.Icc (a i) (b i) := by
    ext x; simp [boxSet_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (proj i : Vec3 →L[ℝ] ℝ).continuous.measurable

lemma isCompact_boxSet (a b : Fin 3 → ℝ) : IsCompact (boxSet a b) := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] Vec3 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm
  have himg : boxSet a b = e '' Set.Icc a b := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, forall_and.mp hx, WithLp.toLp_ofLp 2 x⟩,
      fun ⟨u, hu, hux⟩ ↦ hux ▸ fun i ↦ ⟨hu.1 i, hu.2 i⟩⟩
  rw [himg]
  exact isCompact_Icc.image e.continuous

/-- Orthogonality of gradients to divergence-free fields with vanishing normal trace on a box:
if $Q = [a_0, b_0] \times [a_1, b_1] \times [a_2, b_2]$ ($a \le b$),
$\varphi \in C^2(\mathbb{R}^3)$, $B \in C^1(\mathbb{R}^3; \mathbb{R}^3)$ satisfies
$\mathrm{div}\,B = 0$ on $Q$, and $B \cdot \nu = 0$ on all six faces of $Q$, then
$\int_Q \langle \nabla \varphi, B \rangle = 0$. -/
theorem integral_inner_gradient_eq_zero_of_box {a b : Fin 3 → ℝ} (hab : a ≤ b)
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ) {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    (hdiv : ∀ x ∈ boxSet a b, spatialDiv B x = 0)
    (hbdry : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      B (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0 ∧
      B (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0) :
    ∫ x in boxSet a b, ⟪∇ φ x, B x⟫_ℝ = 0 := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] Vec3 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm
  have hint_box : (∫ x in boxSet a b, ⟪∇ φ x, B x⟫_ℝ) =
      ∫ u in Set.Icc a b, ⟪∇ φ (e u), B (e u)⟫_ℝ := by
    have hset := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding (fun x ↦ ⟪∇ φ x, B x⟫_ℝ) (boxSet a b)
    have hpre : (WithLp.toLp 2 ⁻¹' boxSet a b) = Set.Icc a b := by ext u; exact forall_and
    change (∫ x in WithLp.toLp 2 ⁻¹' boxSet a b, ⟪∇ φ (e x), B (e x)⟫_ℝ) =
      ∫ y in boxSet a b, ⟪∇ φ y, B y⟫_ℝ at hset
    rw [hpre] at hset
    exact hset.symm
  let F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ↦ (φ ∘ ⇑e) * ((fun y ↦ B y i) ∘ ⇑e)
  let F' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i u ↦
    φ (e u) • ((fderiv ℝ (fun y ↦ B y i) (e u)).comp e.toContinuousLinearMap) +
    B (e u) i • ((fderiv ℝ φ (e u)).comp e.toContinuousLinearMap)
  have hBc : ∀ i : Fin 3, ContDiff ℝ 1 (fun y ↦ B y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hB
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have hF_cont : ∀ i : Fin 3, ContinuousOn (F i) (Set.Icc a b) := fun i ↦
    ((hφ1.continuous.comp e.continuous).mul ((hBc i).continuous.comp e.continuous)).continuousOn
  have hF_deriv : ∀ u ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ (∅ : Set (Fin 3 → ℝ)),
      ∀ i : Fin 3, HasFDerivAt (F i) (F' i u) u := fun u _ i ↦
    ((hφ1.differentiable one_ne_zero (e u)).hasFDerivAt.comp u
      e.toContinuousLinearMap.hasFDerivAt).mul
      (((hBc i).differentiable one_ne_zero (e u)).hasFDerivAt.comp u
        e.toContinuousLinearMap.hasFDerivAt)
  have hdiv_eq : ∀ u : Fin 3 → ℝ, (∑ i : Fin 3, F' i u (Pi.single i 1)) =
      φ (e u) * spatialDiv B (e u) + ⟪∇ φ (e u), B (e u)⟫_ℝ := by
    intro u
    have he_single : ∀ i : Fin 3, e (Pi.single i (1 : ℝ)) = single i (1 : ℝ) := fun i ↦ by
      ext j; simp [e]
    have hgrad_coord : ∀ i : Fin 3, fderiv ℝ φ (e u) (single i 1) = ∇ φ (e u) i := fun i ↦ by
      have hi : ∇ φ (e u) i = ⟪∇ φ (e u), single i 1⟫_ℝ := by rw [PiLp.inner_apply]; simp
      rw [hi, inner_gradient_left]
    simp only [F', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [he_single]
    rw [← spatialDiv_apply]
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hgrad_coord i, RCLike.inner_apply, conj_trivial]
  have hsum_cont : Continuous (fun u : Fin 3 → ℝ ↦ ∑ i : Fin 3, F' i u (Pi.single i 1)) := by
    simp_rw [hdiv_eq]
    exact ((hφ1.continuous.comp e.continuous).mul
      ((hB.spatialDiv (m := 0) le_rfl).continuous.comp e.continuous)).add
      (((hφ.continuous_gradient (by norm_num)).comp e.continuous).inner
        (hB.continuous.comp e.continuous))
  have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable' a b hab F F' ∅ countable_empty
    hF_cont hF_deriv hsum_cont.continuousOn.integrableOn_Icc
  have hcongr : (∫ u in Set.Icc a b, ⟪∇ φ (e u), B (e u)⟫_ℝ) =
      ∫ u in Set.Icc a b, ∑ i : Fin 3, F' i u (Pi.single i 1) := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    have heu : e u ∈ boxSet a b := fun i ↦ ⟨hu.1 i, hu.2 i⟩
    rw [hdiv_eq u, hdiv (e u) heu, mul_zero, zero_add]
  rw [hint_box, hcongr, hdiv_thm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfront : (fun y : Fin 2 → ℝ ↦ F i (i.insertNth (b i) y)) = 0 :=
    funext fun y ↦ by simp [F, e, (hbdry i y).2]
  have hback : (fun y : Fin 2 → ℝ ↦ F i (i.insertNth (a i) y)) = 0 :=
    funext fun y ↦ by simp [F, e, (hbdry i y).1]
  rw [hfront, hback]
  simp

private lemma setIntegral_add_eq_left_of_integrableOn_of_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f g : α → ℝ}
    (hg_int : IntegrableOn g s μ) (hg_zero : ∫ x in s, g x ∂μ = 0) :
    ∫ x in s, (f x + g x) ∂μ = ∫ x in s, f x ∂μ := by
  by_cases hf : IntegrableOn f s μ
  · rw [integral_add hf hg_int, hg_zero, add_zero]
  · have hfg : ¬ IntegrableOn (fun x ↦ f x + g x) s μ := fun h ↦
      hf ((h.sub hg_int).congr (Eventually.of_forall fun x ↦ add_sub_cancel_right (f x) (g x)))
    rw [integral_undef hfg, integral_undef hf]

private lemma relativeHelicity_gauge_integrand {φ₁ φ₂ : Vec3 → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂) (A₁ A₂ B₁ B₂ : Vec3 → Vec3) (x : Vec3) :
    ⟪(A₁ + ∇ φ₁) x + (A₂ + ∇ φ₂) x, B₁ x - B₂ x⟫_ℝ =
      ⟪A₁ x + A₂ x, B₁ x - B₂ x⟫_ℝ + ⟪∇ (φ₁ + φ₂) x, (B₁ - B₂) x⟫_ℝ := by
  have hgrad : ∇ (φ₁ + φ₂) x = ∇ φ₁ x + ∇ φ₂ x :=
    TauCeti.gradient_add (hφ₁.differentiable (by norm_num) x)
      (hφ₂.differentiable (by norm_num) x)
  rw [hgrad]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [show (A₁ x + ∇ φ₁ x) + (A₂ x + ∇ φ₂ x) = (A₁ x + A₂ x) + (∇ φ₁ x + ∇ φ₂ x) by abel,
    inner_add_left]

/-- Gauge invariance of classical magnetic helicity on a 3D coordinate box $Q$ under
$A \mapsto A + \nabla \varphi$ when $B$ is divergence-free on $Q$ with vanishing normal trace on
$\partial Q$. -/
theorem classicalHelicity_gauge_invariant_box {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (A : Vec3 → Vec3) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    (hdiv : ∀ x ∈ boxSet a b, spatialDiv B x = 0)
    (hbdry : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      B (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0 ∧
      B (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0) :
    classicalHelicity (boxSet a b) (A + ∇ φ) B = classicalHelicity (boxSet a b) A B := by
  have hg_int : IntegrableOn (fun x ↦ ⟪∇ φ x, B x⟫_ℝ) (boxSet a b) volume :=
    ((hφ.continuous_gradient (by norm_num)).inner hB.continuous).continuousOn.integrableOn_compact
      (isCompact_boxSet a b)
  have hg_zero : ∫ x in boxSet a b, ⟪∇ φ x, B x⟫_ℝ = 0 :=
    integral_inner_gradient_eq_zero_of_box hab hφ hB hdiv hbdry
  simp only [classicalHelicity_apply, Pi.add_apply, inner_add_left]
  exact setIntegral_add_eq_left_of_integrableOn_of_eq_zero hg_int hg_zero

/-- Gauge invariance of relative magnetic helicity on a 3D coordinate box $Q$ under independent
gauge transformations $A_1 \mapsto A_1 + \nabla \varphi_1$, $A_2 \mapsto A_2 + \nabla \varphi_2$
when $\mathrm{div}\,B_1 = \mathrm{div}\,B_2 = 0$ on $Q$ and $B_1 \cdot \nu = B_2 \cdot \nu$ on
$\partial Q$. -/
theorem relativeHelicity_gauge_invariant_box {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (A₁ A₂ : Vec3 → Vec3) {φ₁ φ₂ : Vec3 → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    {B₁ B₂ : Vec3 → Vec3} (hB₁ : ContDiff ℝ 1 B₁) (hB₂ : ContDiff ℝ 1 B₂)
    (hdiv₁ : ∀ x ∈ boxSet a b, spatialDiv B₁ x = 0)
    (hdiv₂ : ∀ x ∈ boxSet a b, spatialDiv B₂ x = 0)
    (hbdry : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      B₁ (WithLp.toLp 2 (i.insertNth (a i) y)) i =
        B₂ (WithLp.toLp 2 (i.insertNth (a i) y)) i ∧
      B₁ (WithLp.toLp 2 (i.insertNth (b i) y)) i =
        B₂ (WithLp.toLp 2 (i.insertNth (b i) y)) i) :
    relativeHelicity (boxSet a b) (A₁ + ∇ φ₁) (A₂ + ∇ φ₂) B₁ B₂ =
      relativeHelicity (boxSet a b) A₁ A₂ B₁ B₂ := by
  have hdiv_sub : ∀ x ∈ boxSet a b, spatialDiv (B₁ - B₂) x = 0 := fun x hx ↦ by
    rw [spatialDiv_sub (hB₁.differentiable one_ne_zero x) (hB₂.differentiable one_ne_zero x),
      hdiv₁ x hx, hdiv₂ x hx, sub_zero]
  have hbdry_sub : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      (B₁ - B₂) (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0 ∧
      (B₁ - B₂) (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0 := fun i y ↦
    ⟨sub_eq_zero.mpr (hbdry i y).1, sub_eq_zero.mpr (hbdry i y).2⟩
  have hg_int : IntegrableOn (fun x ↦ ⟪∇ (φ₁ + φ₂) x, (B₁ - B₂) x⟫_ℝ) (boxSet a b) volume :=
    (((hφ₁.add hφ₂).continuous_gradient (by norm_num)).inner
      (hB₁.sub hB₂).continuous).continuousOn.integrableOn_compact (isCompact_boxSet a b)
  have hg_zero : ∫ x in boxSet a b, ⟪∇ (φ₁ + φ₂) x, (B₁ - B₂) x⟫_ℝ = 0 :=
    integral_inner_gradient_eq_zero_of_box hab (hφ₁.add hφ₂) (hB₁.sub hB₂) hdiv_sub hbdry_sub
  simp only [relativeHelicity_apply, relativeHelicity_gauge_integrand hφ₁ hφ₂]
  exact setIntegral_add_eq_left_of_integrableOn_of_eq_zero hg_int hg_zero

/-- Horizontal slab $\{x \in \mathbb{R}^3 \mid z_0 \le x_2 \le z_1\}$. -/
def slabBox (z₀ z₁ : ℝ) : Set Vec3 := {x | x 2 ∈ Set.Icc z₀ z₁}

lemma slabBox_def (z₀ z₁ : ℝ) : slabBox z₀ z₁ = {x | x 2 ∈ Set.Icc z₀ z₁} := rfl

@[simp, grind =] lemma mem_slabBox_iff {z₀ z₁ : ℝ} {x : Vec3} :
    x ∈ slabBox z₀ z₁ ↔ x 2 ∈ Set.Icc z₀ z₁ := Iff.rfl

@[measurability] lemma measurableSet_slabBox (z₀ z₁ : ℝ) : MeasurableSet (slabBox z₀ z₁) :=
  measurableSet_Icc.preimage (proj 2 : Vec3 →L[ℝ] ℝ).continuous.measurable

private lemma slabBox_reduction_aux {z₀ z₁ : ℝ} (hz : z₀ ≤ z₁)
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ) {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    (hsupp : ∃ R : ℝ, ∀ x : Vec3, R ≤ ‖(x 0, x 1)‖ → B x = 0)
    (hdiv : ∀ x ∈ slabBox z₀ z₁, spatialDiv B x = 0)
    (hbdry : ∀ x₀ x₁ : ℝ,
      B (WithLp.toLp 2 ![x₀, x₁, z₀]) 2 = 0 ∧ B (WithLp.toLp 2 ![x₀, x₁, z₁]) 2 = 0) :
    IntegrableOn (fun x ↦ ⟪∇ φ x, B x⟫_ℝ) (slabBox z₀ z₁) volume ∧
      ∫ x in slabBox z₀ z₁, ⟪∇ φ x, B x⟫_ℝ = 0 := by
  obtain ⟨R, hR⟩ := hsupp
  set R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  let a : Fin 3 → ℝ := ![-R₀, -R₀, z₀]
  let b : Fin 3 → ℝ := ![R₀, R₀, z₁]
  have hab : a ≤ b := fun i ↦ by fin_cases i <;> simp [a, b, hR₀_nn, hz]
  have hsub : boxSet a b ⊆ slabBox z₀ z₁ := fun x hx ↦ hx 2
  have hzero_out : ∀ x ∈ slabBox z₀ z₁, x ∉ boxSet a b → B x = 0 := by
    intro x hx hnx
    rw [mem_boxSet_iff, not_forall] at hnx
    obtain ⟨i, hi⟩ := hnx
    have hnorm : R₀ < ‖(x 0, x 1)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff]
      fin_cases i
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
        left; rcases hi with h | h <;> rw [lt_abs] <;> simp [a, b] at h <;>
          [right; left] <;> linarith
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
        right; rcases hi with h | h <;> rw [lt_abs] <;> simp [a, b] at h <;>
          [right; left] <;> linarith
      · exact absurd (hx : x 2 ∈ Set.Icc z₀ z₁) hi
    exact hR x ((le_max_left R 0).trans hnorm.le)
  have hbdry_01 : ∀ (i : Fin 3) (c : ℝ) (y : Fin 2 → ℝ), R ≤ |c| → i ≠ 2 →
      B (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i c y)) i = 0 := by
    intro i c y hc hi2
    have hnorm : R ≤ ‖((WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i c y)) 0,
        (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i c y)) 1)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff]
      fin_cases i
      · left; simpa using hc
      · right; simpa using hc
      · exact absurd rfl hi2
    exact congr_arg (fun v : Vec3 ↦ v i) (hR _ hnorm)
  have hbdry_box : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      B (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0 ∧
      B (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0 := by
    intro i y
    fin_cases i
    · exact ⟨hbdry_01 0 (a 0) y (by simp [a, R₀, abs_of_nonneg hR₀_nn]) (by decide),
        hbdry_01 0 (b 0) y (by simp [b, R₀, abs_of_nonneg hR₀_nn]) (by decide)⟩
    · exact ⟨hbdry_01 1 (a 1) y (by simp [a, R₀, abs_of_nonneg hR₀_nn]) (by decide),
        hbdry_01 1 (b 1) y (by simp [b, R₀, abs_of_nonneg hR₀_nn]) (by decide)⟩
    · have ha2 : WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) 2 (a 2) y) =
          WithLp.toLp 2 ![y 0, y 1, z₀] := by ext k; fin_cases k <;> rfl
      have hb2 : WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) 2 (b 2) y) =
          WithLp.toLp 2 ![y 0, y 1, z₁] := by ext k; fin_cases k <;> rfl
      change B (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) 2 (a 2) y)) 2 = 0 ∧
        B (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) 2 (b 2) y)) 2 = 0
      rw [ha2, hb2]
      exact hbdry (y 0) (y 1)
  have hint_box : IntegrableOn (fun x ↦ ⟪∇ φ x, B x⟫_ℝ) (boxSet a b) volume :=
    ((hφ.continuous_gradient (by norm_num)).inner hB.continuous).continuousOn.integrableOn_compact
      (isCompact_boxSet a b)
  have hzero_box : ∫ x in boxSet a b, ⟪∇ φ x, B x⟫_ℝ = 0 :=
    integral_inner_gradient_eq_zero_of_box hab hφ hB (fun x hx ↦ hdiv x (hsub hx)) hbdry_box
  have hsdiff : ∀ x ∈ slabBox z₀ z₁ \ boxSet a b, ⟪∇ φ x, B x⟫_ℝ = 0 := fun x hx ↦ by
    rw [hzero_out x hx.1 hx.2, inner_zero_right]
  refine ⟨hint_box.of_forall_sdiff_eq_zero (measurableSet_slabBox z₀ z₁) hsdiff, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_slabBox z₀ z₁) hsub hsdiff,
    hzero_box]

/-- Orthogonality of gradients to horizontally compactly supported divergence-free fields with
vanishing vertical component on the boundary planes of a horizontal slab $\mathbb{R}^2 \times
[z_0, z_1]$. -/
theorem integral_inner_gradient_eq_zero_of_slab {z₀ z₁ : ℝ} (hz : z₀ ≤ z₁)
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 2 φ) {B : Vec3 → Vec3} (hB : ContDiff ℝ 1 B)
    (hsupp : ∃ R : ℝ, ∀ x : Vec3, R ≤ ‖(x 0, x 1)‖ → B x = 0)
    (hdiv : ∀ x ∈ slabBox z₀ z₁, spatialDiv B x = 0)
    (hbdry : ∀ x₀ x₁ : ℝ,
      B (WithLp.toLp 2 ![x₀, x₁, z₀]) 2 = 0 ∧ B (WithLp.toLp 2 ![x₀, x₁, z₁]) 2 = 0) :
    ∫ x in slabBox z₀ z₁, ⟪∇ φ x, B x⟫_ℝ = 0 :=
  (slabBox_reduction_aux hz hφ hB hsupp hdiv hbdry).2

/-- Gauge invariance of relative magnetic helicity on a horizontal slab
$\mathbb{R}^2 \times [z_0, z_1]$ for horizontally compactly supported divergence-free fields $B_1,
B_2$ with matching vertical component on the bottom and top planes $x_2 = z_0$ and $x_2 = z_1$. -/
theorem relativeHelicity_gauge_invariant_slab {z₀ z₁ : ℝ} (hz : z₀ ≤ z₁)
    (A₁ A₂ : Vec3 → Vec3) {φ₁ φ₂ : Vec3 → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    {B₁ B₂ : Vec3 → Vec3} (hB₁ : ContDiff ℝ 1 B₁) (hB₂ : ContDiff ℝ 1 B₂)
    (hsupp : ∃ R : ℝ, ∀ x : Vec3, R ≤ ‖(x 0, x 1)‖ → B₁ x = 0 ∧ B₂ x = 0)
    (hdiv₁ : ∀ x ∈ slabBox z₀ z₁, spatialDiv B₁ x = 0)
    (hdiv₂ : ∀ x ∈ slabBox z₀ z₁, spatialDiv B₂ x = 0)
    (hbdry : ∀ x₀ x₁ : ℝ,
      B₁ (WithLp.toLp 2 ![x₀, x₁, z₀]) 2 = B₂ (WithLp.toLp 2 ![x₀, x₁, z₀]) 2 ∧
      B₁ (WithLp.toLp 2 ![x₀, x₁, z₁]) 2 = B₂ (WithLp.toLp 2 ![x₀, x₁, z₁]) 2) :
    relativeHelicity (slabBox z₀ z₁) (A₁ + ∇ φ₁) (A₂ + ∇ φ₂) B₁ B₂ =
      relativeHelicity (slabBox z₀ z₁) A₁ A₂ B₁ B₂ := by
  obtain ⟨R, hR⟩ := hsupp
  have hsupp_sub : ∃ R' : ℝ, ∀ x : Vec3, R' ≤ ‖(x 0, x 1)‖ → (B₁ - B₂) x = 0 :=
    ⟨R, fun x hx ↦ by simp [(hR x hx).1, (hR x hx).2]⟩
  have hdiv_sub : ∀ x ∈ slabBox z₀ z₁, spatialDiv (B₁ - B₂) x = 0 := fun x hx ↦ by
    rw [spatialDiv_sub (hB₁.differentiable one_ne_zero x) (hB₂.differentiable one_ne_zero x),
      hdiv₁ x hx, hdiv₂ x hx, sub_zero]
  have hbdry_sub : ∀ x₀ x₁ : ℝ,
      (B₁ - B₂) (WithLp.toLp 2 ![x₀, x₁, z₀]) 2 = 0 ∧
      (B₁ - B₂) (WithLp.toLp 2 ![x₀, x₁, z₁]) 2 = 0 := fun x₀ x₁ ↦
    ⟨sub_eq_zero.mpr (hbdry x₀ x₁).1, sub_eq_zero.mpr (hbdry x₀ x₁).2⟩
  obtain ⟨hg_int, hg_zero⟩ :=
    slabBox_reduction_aux hz (hφ₁.add hφ₂) (hB₁.sub hB₂) hsupp_sub hdiv_sub hbdry_sub
  simp only [relativeHelicity_apply, relativeHelicity_gauge_integrand hφ₁ hφ₂]
  exact setIntegral_add_eq_left_of_integrableOn_of_eq_zero hg_int hg_zero

end GaugeInvariance

/-! ### Non-vacuity witnesses -/

section Witnesses

private def reflectZ : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun x := WithLp.toLp 2 ![x 0, x 1, -x 2]
  invFun x := WithLp.toLp 2 ![x 0, x 1, -x 2]
  map_add' x y := by ext i; fin_cases i <;> [simp; simp; (simp; ring)]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change x 0 ^ 2 + x 1 ^ 2 + (-x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

@[simp]
private lemma reflectZ_apply (x : Vec3) :
    reflectZ x = WithLp.toLp 2 ![x 0, x 1, -x 2] := rfl

private lemma vecCurl_reflectZ {F : Vec3 → Vec3} (hF : Differentiable ℝ F) (s : ℝ)
    (hsym : ∀ y, F (reflectZ y) = s • reflectZ (F y)) (x : Vec3) :
    vecCurl F (reflectZ x) = (-s) • reflectZ (vecCurl F x) := by
  have hFc : ∀ k : Fin 3, Differentiable ℝ (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).differentiable.comp hF
  have hfd_comp : ∀ k j : Fin 3,
      fderiv ℝ (fun y ↦ F (reflectZ y) k) x (single j 1) =
        fderiv ℝ (fun z ↦ F z k) (reflectZ x) (reflectZ (single j 1)) := fun k j ↦ by
    have hc := (hFc k (reflectZ x)).hasFDerivAt.comp x
      reflectZ.toContinuousLinearMap.hasFDerivAt
    exact congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) hc.fderiv
  have hfd_smul : ∀ (k : Fin 3) (c : ℝ), (∀ y, F (reflectZ y) k = c * F y k) →
      ∀ j : Fin 3, fderiv ℝ (fun y ↦ F (reflectZ y) k) x (single j 1) =
        c * fderiv ℝ (fun z ↦ F z k) x (single j 1) := fun k c hc j ↦ by
    have hfun : (fun y ↦ F (reflectZ y) k) = c • (fun y ↦ F y k) := funext hc
    rw [hfun, fderiv_const_smul (hFc k x), smul_apply, smul_eq_mul]
  have hfd0 := hfd_smul 0 s fun y ↦ by simpa using congr_arg (fun v : Vec3 ↦ v 0) (hsym y)
  have hfd1 := hfd_smul 1 s fun y ↦ by simpa using congr_arg (fun v : Vec3 ↦ v 1) (hsym y)
  have hfd2 := hfd_smul 2 (-s) fun y ↦ by
    simpa [neg_mul] using congr_arg (fun v : Vec3 ↦ v 2) (hsym y)
  have hs0 : reflectZ (single (0 : Fin 3) (1 : ℝ)) = single 0 1 := by ext i; fin_cases i <;> simp
  have hs1 : reflectZ (single (1 : Fin 3) (1 : ℝ)) = single 1 1 := by ext i; fin_cases i <;> simp
  have hs2 : reflectZ (single (2 : Fin 3) (1 : ℝ)) = -single 2 1 := by ext i; fin_cases i <;> simp
  ext m
  fin_cases m <;> dsimp
  · have h12 := hfd_comp 2 1; rw [hs1, hfd2 1] at h12
    have h21 := hfd_comp 1 2; rw [hs2, map_neg, hfd1 2] at h21
    have h21' : fderiv ℝ (fun z ↦ F z 1) (reflectZ x) (single 2 1) =
        -s * fderiv ℝ (fun z ↦ F z 1) x (single 2 1) := by linarith
    change fderiv ℝ (fun y ↦ F y 2) (reflectZ x) (single 1 1) -
      fderiv ℝ (fun y ↦ F y 1) (reflectZ x) (single 2 1) = (-s) * (vecCurl F x 0)
    rw [← h12, h21', vecCurl_apply, curlIndexPair_zero]; ring
  · have h20 := hfd_comp 0 2; rw [hs2, map_neg, hfd0 2] at h20
    have h02 := hfd_comp 2 0; rw [hs0, hfd2 0] at h02
    have h20' : fderiv ℝ (fun z ↦ F z 0) (reflectZ x) (single 2 1) =
        -s * fderiv ℝ (fun z ↦ F z 0) x (single 2 1) := by linarith
    change fderiv ℝ (fun y ↦ F y 0) (reflectZ x) (single 2 1) -
      fderiv ℝ (fun y ↦ F y 2) (reflectZ x) (single 0 1) = (-s) * (vecCurl F x 1)
    rw [h20', ← h02, vecCurl_apply, curlIndexPair_one]; ring
  · have h01 := hfd_comp 1 0; rw [hs0, hfd1 0] at h01
    have h10 := hfd_comp 0 1; rw [hs1, hfd0 1] at h10
    change fderiv ℝ (fun y ↦ F y 1) (reflectZ x) (single 0 1) -
      fderiv ℝ (fun y ↦ F y 0) (reflectZ x) (single 1 1) = (-s) * (-(vecCurl F x 2))
    rw [← h01, ← h10, vecCurl_apply, curlIndexPair_two]; ring

private lemma hasCompactSupport_inner_left {F G : Vec3 → Vec3} (hF : HasCompactSupport F) :
    HasCompactSupport (fun x ↦ ⟪F x, G x⟫_ℝ) :=
  HasCompactSupport.of_support_subset_isCompact hF.isCompact fun x hx ↦
    subset_tsupport F (by by_contra h; exact hx (by simp [Function.notMem_support.mp h]))

private lemma integral_inner_eq_zero_of_reflectZ {F G : Vec3 → Vec3}
    (s : ℝ) (hs : s ^ 2 = 1)
    (hF_sym : ∀ x, F (reflectZ x) = s • reflectZ (F x))
    (hG_sym : ∀ x, G (reflectZ x) = (-s) • reflectZ (G x)) :
    ∫ x : Vec3, ⟪F x, G x⟫_ℝ = 0 := by
  have hcomp := (reflectZ.measurePreserving).integral_comp
    reflectZ.toHomeomorph.measurableEmbedding (fun x : Vec3 ↦ ⟪F x, G x⟫_ℝ)
  have hodd : (fun x : Vec3 ↦ ⟪F (reflectZ x), G (reflectZ x)⟫_ℝ) =
      fun x : Vec3 ↦ -⟪F x, G x⟫_ℝ := funext fun x ↦ by
    rw [hF_sym x, hG_sym x, real_inner_smul_left, real_inner_smul_right,
      reflectZ.inner_map_map]
    calc s * (-s * ⟪F x, G x⟫_ℝ) = -(s ^ 2) * ⟪F x, G x⟫_ℝ := by ring
      _ = -⟪F x, G x⟫_ℝ := by rw [hs, neg_one_mul]
  have hneg : (∫ x : Vec3, ⟪F x, G x⟫_ℝ) = -∫ x : Vec3, ⟪F x, G x⟫_ℝ := by
    calc (∫ x : Vec3, ⟪F x, G x⟫_ℝ)
        = ∫ x : Vec3, ⟪F (reflectZ x), G (reflectZ x)⟫_ℝ := hcomp.symm
    _ = ∫ x : Vec3, -⟪F x, G x⟫_ℝ := by rw [hodd]
    _ = -∫ x : Vec3, ⟪F x, G x⟫_ℝ := integral_neg _
  linarith

private def bump1D : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩

private def witnessBumpEta : Vec3 → ℝ := fun x ↦ bump1D (‖x‖ ^ 2)

private lemma contDiff_witnessBumpEta : ContDiff ℝ ∞ witnessBumpEta := by
  have heq : witnessBumpEta = fun x : Vec3 ↦ bump1D ⟪x, x⟫_ℝ :=
    funext fun x ↦ by simp [witnessBumpEta]
  rw [heq]
  exact ((bump1D.contDiff (n := ⊤)).of_le (by simp)).comp
    ((contDiff_id (n := ∞)).inner ℝ (contDiff_id (n := ∞)))

private lemma tsupport_witnessBumpEta_subset : tsupport witnessBumpEta ⊆ closedBall 0 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  by_contra! hgt
  have hsq : (1 : ℝ) ≤ dist (‖x‖ ^ 2) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  exact hx (bump1D.zero_of_le_dist hsq)

private lemma witnessBumpEta_eq_one_on_ball {x : Vec3} (hx : x ∈ ball (0 : Vec3) (1 / 2)) :
    witnessBumpEta x = 1 := by
  rw [mem_ball_zero_iff] at hx
  refine bump1D.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  norm_num [bump1D]
  nlinarith [norm_nonneg x]

private def polySeed1 (z : Vec3) : Vec3 :=
  WithLp.toLp 2 ![-(z 1) * z 2 * z 2, z 0 * z 2 * z 2, 0]

private def polySeed2 (z : Vec3) : Vec3 :=
  WithLp.toLp 2 ![-2 * z 0 * z 2, -2 * z 1 * z 2, 2 * z 2 * z 2]

private def witnessToroidalSeed (x : Vec3) : Vec3 := witnessBumpEta x • polySeed1 x

private lemma contDiff_witnessToroidalSeed : ContDiff ℝ ∞ witnessToroidalSeed := by
  refine contDiff_witnessBumpEta.smul ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have h0 : ContDiff ℝ ∞ (fun x : Vec3 ↦ x 0) := (proj 0 : Vec3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Vec3 ↦ x 1) := (proj 1 : Vec3 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : Vec3 ↦ x 2) := (proj 2 : Vec3 →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (h1.neg.mul h2).mul h2
  · exact (h0.mul h2).mul h2
  · exact contDiff_const

private lemma tsupport_witnessToroidalSeed_subset :
    tsupport witnessToroidalSeed ⊆ closedBall 0 1 := by
  refine (closure_mono fun x hx ↦ ?_).trans tsupport_witnessBumpEta_subset
  by_contra hnx
  simp only [Function.mem_support, not_not] at hnx
  exact hx (by simp [witnessToroidalSeed, hnx])

private lemma witnessToroidalSeed_reflectZ (x : Vec3) :
    witnessToroidalSeed (reflectZ x) = (1 : ℝ) • reflectZ (witnessToroidalSeed x) := by
  have heta : witnessBumpEta (reflectZ x) = witnessBumpEta x := by
    change bump1D (‖reflectZ x‖ ^ 2) = bump1D (‖x‖ ^ 2)
    rw [reflectZ.norm_map]
  rw [witnessToroidalSeed, witnessToroidalSeed, heta]
  ext i
  fin_cases i <;> simp [polySeed1]

private lemma vecCurl_polySeed1 (y : Vec3) : vecCurl polySeed1 y = polySeed2 y := by
  have hp0 : HasFDerivAt (fun z : Vec3 ↦ z 0) (proj 0 : Vec3 →L[ℝ] ℝ) y :=
    (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Vec3 ↦ z 1) (proj 1 : Vec3 →L[ℝ] ℝ) y :=
    (proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun z : Vec3 ↦ z 2) (proj 2 : Vec3 →L[ℝ] ℝ) y :=
    (proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hd0 := (hp1.neg.mul hp2).mul hp2
  have hd1 := (hp0.mul hp2).mul hp2
  have hd2 : HasFDerivAt (fun _ : Vec3 ↦ (0 : ℝ)) (0 : Vec3 →L[ℝ] ℝ) y :=
    hasFDerivAt_const (0 : ℝ) y
  have h0 : (fun z : Vec3 ↦ polySeed1 z 0) = (-fun z ↦ z 1) * (fun z ↦ z 2) * (fun z ↦ z 2) :=
    rfl
  have h1 : (fun z : Vec3 ↦ polySeed1 z 1) = (fun z ↦ z 0) * (fun z ↦ z 2) * (fun z ↦ z 2) :=
    rfl
  have h2 : (fun z : Vec3 ↦ polySeed1 z 2) = fun _ : Vec3 ↦ (0 : ℝ) := rfl
  ext m
  fin_cases m <;> dsimp
  · rw [h2, h1, hd2.fderiv, hd1.fderiv]; simp [polySeed2]; ring
  · rw [h0, h2, hd0.fderiv, hd2.fderiv]; simp [polySeed2]; ring
  · rw [h1, h0, hd1.fderiv, hd0.fderiv]; simp [polySeed2]; ring

private lemma vecCurl_polySeed2 (y : Vec3) :
    vecCurl polySeed2 y = WithLp.toLp 2 ![2 * y 1, -2 * y 0, 0] := by
  have hp0 : HasFDerivAt (fun z : Vec3 ↦ z 0) (proj 0 : Vec3 →L[ℝ] ℝ) y :=
    (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Vec3 ↦ z 1) (proj 1 : Vec3 →L[ℝ] ℝ) y :=
    (proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun z : Vec3 ↦ z 2) (proj 2 : Vec3 →L[ℝ] ℝ) y :=
    (proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hd0 := (hp0.const_mul (-2 : ℝ)).mul hp2
  have hd1 := (hp1.const_mul (-2 : ℝ)).mul hp2
  have hd2 := (hp2.const_mul (2 : ℝ)).mul hp2
  have h0 : (fun z : Vec3 ↦ polySeed2 z 0) = (fun z ↦ (-2 : ℝ) * z 0) * (fun z ↦ z 2) := rfl
  have h1 : (fun z : Vec3 ↦ polySeed2 z 1) = (fun z ↦ (-2 : ℝ) * z 1) * (fun z ↦ z 2) := rfl
  have h2 : (fun z : Vec3 ↦ polySeed2 z 2) = (fun z ↦ (2 : ℝ) * z 2) * (fun z ↦ z 2) := rfl
  ext m
  fin_cases m <;> dsimp
  · rw [h2, h1, hd2.fderiv, hd1.fderiv]; simp
  · rw [h0, h2, hd0.fderiv, hd2.fderiv]; simp
  · rw [h1, h0, hd1.fderiv, hd0.fderiv]; simp

private lemma vecCurl_eq_of_eventuallyEq {F G : Vec3 → Vec3} {x : Vec3} (h : F =ᶠ[𝓝 x] G) :
    vecCurl F x = vecCurl G x := by
  have hc : ∀ k : Fin 3, (fun y ↦ F y k) =ᶠ[𝓝 x] fun y ↦ G y k :=
    fun k ↦ h.mono fun y hy ↦ congr_arg (fun v : Vec3 ↦ v k) hy
  ext m
  rw [vecCurl_apply, vecCurl_apply, (hc _).fderiv_eq, (hc _).fderiv_eq]

private lemma witness_helical_pair_exists :
    ∃ A B : Vec3 → Vec3, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      HasCompactSupport A ∧ HasCompactSupport B ∧
      tsupport A ⊆ closedBall 0 1 ∧ tsupport B ⊆ closedBall 0 1 ∧
      (∀ x, spatialDiv A x = 0) ∧ (∀ x, spatialDiv B x = 0) ∧
      B = vecCurl A ∧ 0 < ∫ x : Vec3, ⟪A x, B x⟫_ℝ := by
  let T := witnessToroidalSeed
  let U := vecCurl T
  let V := vecCurl U
  let A := U + V
  let B := vecCurl A
  have hT_cd : ContDiff ℝ ∞ T := contDiff_witnessToroidalSeed
  have hU_cd : ContDiff ℝ ∞ U := hT_cd.vecCurl (by simp)
  have hV_cd : ContDiff ℝ ∞ V := hU_cd.vecCurl (by simp)
  have hA_cd : ContDiff ℝ ∞ A := hU_cd.add hV_cd
  have hB_cd : ContDiff ℝ ∞ B := hA_cd.vecCurl (by simp)
  have hcurl_sub : ∀ w : Vec3 → Vec3, tsupport (vecCurl w) ⊆ tsupport w := fun w ↦
    closure_minimal (fun x hx ↦ by_contra fun hnx ↦ hx (vecCurl_of_notMem_tsupport hnx))
      (isClosed_tsupport w)
  have hU_sub : tsupport U ⊆ closedBall 0 1 :=
    (hcurl_sub T).trans tsupport_witnessToroidalSeed_subset
  have hV_sub : tsupport V ⊆ closedBall 0 1 := (hcurl_sub U).trans hU_sub
  have hA_sub : tsupport A ⊆ closedBall 0 1 :=
    (tsupport_add U V).trans (union_subset hU_sub hV_sub)
  have hB_sub : tsupport B ⊆ closedBall 0 1 := (hcurl_sub A).trans hA_sub
  have mk_cs : ∀ w : Vec3 → Vec3, tsupport w ⊆ closedBall 0 1 → HasCompactSupport w :=
    fun w hw ↦ HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      ((subset_tsupport w).trans hw)
  have hU_cs : HasCompactSupport U := mk_cs U hU_sub
  have hV_cs : HasCompactSupport V := mk_cs V hV_sub
  have hA_cs : HasCompactSupport A := mk_cs A hA_sub
  have hB_cs : HasCompactSupport B := mk_cs B hB_sub
  have hV2_cs : HasCompactSupport (fun x : Vec3 ↦ ‖V x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦
      hV_sub (subset_tsupport V (by by_contra h; exact hx (by simp [Function.notMem_support.mp h])))
  have hdivA : ∀ x, spatialDiv A x = 0 := fun x ↦ by
    rw [spatialDiv_add (hU_cd.differentiable (by simp) x) (hV_cd.differentiable (by simp) x),
      spatialDiv_vecCurl_eq_zero (hT_cd.of_le (by simp)) x,
      spatialDiv_vecCurl_eq_zero (hU_cd.of_le (by simp)) x, add_zero]
  have hdivB : ∀ x, spatialDiv B x = 0 := spatialDiv_vecCurl_eq_zero (hA_cd.of_le (by simp))
  have hU_sym : ∀ x, U (reflectZ x) = (-1 : ℝ) • reflectZ (U x) :=
    vecCurl_reflectZ (hT_cd.differentiable (by simp)) 1 witnessToroidalSeed_reflectZ
  have hV_sym : ∀ x, V (reflectZ x) = (1 : ℝ) • reflectZ (V x) := fun x ↦ by
    have h := vecCurl_reflectZ (hU_cd.differentiable (by simp)) (-1) hU_sym x
    rwa [neg_neg] at h
  have hcV_sym : ∀ x, vecCurl V (reflectZ x) = (-1 : ℝ) • reflectZ (vecCurl V x) :=
    vecCurl_reflectZ (hV_cd.differentiable (by simp)) 1 hV_sym
  have hV_sym' : ∀ x, V (reflectZ x) = (-(-1 : ℝ)) • reflectZ (V x) := fun x ↦ by
    rw [neg_neg]; exact hV_sym x
  have hint_UV : ∫ x : Vec3, ⟪U x, V x⟫_ℝ = 0 :=
    integral_inner_eq_zero_of_reflectZ (-1) (by norm_num) hU_sym hV_sym'
  have hint_VcV : ∫ x : Vec3, ⟪V x, vecCurl V x⟫_ℝ = 0 :=
    integral_inner_eq_zero_of_reflectZ 1 (by norm_num) hV_sym hcV_sym
  have hint_UcV : ∫ x : Vec3, ⟪U x, vecCurl V x⟫_ℝ = ∫ x : Vec3, ‖V x‖ ^ 2 := by
    rw [integral_inner_vecCurl_eq (hU_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)) hV_cd hV_cs]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (V x))
  have hV_pos_int : 0 < ∫ x : Vec3, ‖V x‖ ^ 2 := by
    have hT_ball : ∀ y ∈ ball (0 : Vec3) (1 / 2), T y = polySeed1 y := fun y hy ↦ by
      simp [T, witnessToroidalSeed, witnessBumpEta_eq_one_on_ball hy]
    have hU_ball : ∀ y ∈ ball (0 : Vec3) (1 / 2), U y = polySeed2 y := fun y hy ↦ by
      have hev : T =ᶠ[𝓝 y] polySeed1 := Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hT_ball
      rw [show U y = vecCurl T y from rfl, vecCurl_eq_of_eventuallyEq hev, vecCurl_polySeed1 y]
    let x₀ : Vec3 := (1 / 4 : ℝ) • single 0 1
    have hx₀ : x₀ ∈ ball (0 : Vec3) (1 / 2) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single]
      norm_num
    have hVx₀ : V x₀ = WithLp.toLp 2 ![0, -(1 / 2), 0] := by
      have hev : U =ᶠ[𝓝 x₀] polySeed2 := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀) hU_ball
      rw [show V x₀ = vecCurl U x₀ from rfl, vecCurl_eq_of_eventuallyEq hev, vecCurl_polySeed2 x₀]
      ext i; fin_cases i <;> simp [x₀]; norm_num
    have hnorm_pos : 0 < ‖V x₀‖ ^ 2 := by
      rw [hVx₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    have hf_cont : Continuous (fun x : Vec3 ↦ ‖V x‖ ^ 2) := hV_cd.continuous.norm.pow 2
    have hf_int : Integrable (fun x : Vec3 ↦ ‖V x‖ ^ 2) volume :=
      hf_cont.integrable_of_hasCompactSupport hV2_cs
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hf_int).mpr ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (hf_cont.continuousAt.eventually (lt_mem_nhds hnorm_pos))
    exact (measure_ball_pos volume x₀ hr).trans_le (measure_mono fun y hy ↦ (@hball y hy).ne')
  have hB_eq : B = V + vecCurl V := by
    ext x m
    rw [show B x = vecCurl (U + V) x from rfl,
      vecCurl_add (hU_cd.differentiable (by simp) x) (hV_cd.differentiable (by simp) x)]
    rfl
  have hint_AB : ∫ x : Vec3, ⟪A x, B x⟫_ℝ = 2 * ∫ x : Vec3, ‖V x‖ ^ 2 := by
    have mk_int : ∀ {F G : Vec3 → Vec3}, Continuous F → HasCompactSupport F → Continuous G →
        Integrable (fun x : Vec3 ↦ ⟪F x, G x⟫_ℝ) volume :=
      fun hFc hFcs hGc ↦ (hFc.inner hGc).integrable_of_hasCompactSupport
        (hasCompactSupport_inner_left hFcs)
    have hcV_cont : Continuous (vecCurl V) := (hV_cd.vecCurl (m := ∞) (by simp)).continuous
    have hi1 := mk_int hU_cd.continuous hU_cs hV_cd.continuous
    have hi2 := mk_int hU_cd.continuous hU_cs hcV_cont
    have hi3 : Integrable (fun x : Vec3 ↦ ‖V x‖ ^ 2) volume :=
      (hV_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport hV2_cs
    have hi4 := mk_int hV_cd.continuous hV_cs hcV_cont
    have hi12 : Integrable (fun x : Vec3 ↦ ⟪U x, V x⟫_ℝ + ⟪U x, vecCurl V x⟫_ℝ) volume :=
      hi1.add hi2
    have hi34 : Integrable (fun x : Vec3 ↦ ‖V x‖ ^ 2 + ⟪V x, vecCurl V x⟫_ℝ) volume :=
      hi3.add hi4
    have h12 : (∫ x : Vec3, ⟪U x, V x⟫_ℝ + ⟪U x, vecCurl V x⟫_ℝ) = ∫ x : Vec3, ‖V x‖ ^ 2 := by
      rw [integral_add hi1 hi2, hint_UV, hint_UcV, zero_add]
    have h34 : (∫ x : Vec3, ‖V x‖ ^ 2 + ⟪V x, vecCurl V x⟫_ℝ) = ∫ x : Vec3, ‖V x‖ ^ 2 := by
      rw [integral_add hi3 hi4, hint_VcV, add_zero]
    rw [integral_congr_ae (Eventually.of_forall fun x : Vec3 ↦ show ⟪A x, B x⟫_ℝ =
        (⟪U x, V x⟫_ℝ + ⟪U x, vecCurl V x⟫_ℝ) + (‖V x‖ ^ 2 + ⟪V x, vecCurl V x⟫_ℝ) by
      rw [hB_eq]; simp only [A, Pi.add_apply, inner_add_left, inner_add_right,
        real_inner_self_eq_norm_sq]; ring)]
    rw [integral_add hi12 hi34, h12, h34, two_mul]
  refine ⟨A, B, hA_cd, hB_cd, hA_cs, hB_cs, hA_sub, hB_sub, hdivA, hdivB, rfl, ?_⟩
  linarith

/-- Non-vacuity witness for Biot–Savart recovery, classical helicity, and Gauss linking helicity:
there exists a smooth compactly supported divergence-free vector field
$B \in C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$ satisfying
$\mathrm{curl}(\mathrm{biotSavartPotential}\,B) = B$,
$H(\mathbb{R}^3; \mathrm{biotSavartPotential}\,B, B) \ne 0$, and
$\mathcal{L}(\mathbb{R}^3, \mathbb{R}^3; B, B) \ne 0$. -/
theorem exists_nontrivial_gaussLinkingHelicity :
    ∃ B : Vec3 → Vec3, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      (∀ x, spatialDiv B x = 0) ∧
      vecCurl (biotSavartPotential B) = B ∧
      classicalHelicity Set.univ (biotSavartPotential B) B ≠ 0 ∧
      gaussLinkingHelicity Set.univ Set.univ B B ≠ 0 := by
  obtain ⟨A, B, hA_cd, hB_cd, hA_cs, hB_cs, _, _, hdivA, hdivB, rfl, hpos⟩ :=
    witness_helical_pair_exists
  have hpot : biotSavartPotential (vecCurl A) = A := by
    ext x m
    rw [biotSavartPotential_eq_biotSavartOp (hB_cd.of_le (by simp)) hB_cs x,
      biotSavartOp_vecCurl_eq_self_of_hasCompactSupport (hA_cd.of_le (by simp)) hA_cs hdivA x]
  have hcurl : vecCurl (biotSavartPotential (vecCurl A)) = vecCurl A := by rw [hpot]
  have hclass : classicalHelicity Set.univ (biotSavartPotential (vecCurl A)) (vecCurl A) ≠ 0 := by
    rw [hpot, classicalHelicity_apply, Measure.restrict_univ]
    exact hpos.ne'
  have hgauss : gaussLinkingHelicity Set.univ Set.univ (vecCurl A) (vecCurl A) ≠ 0 := by
    rw [← classicalHelicity_biotSavart_eq_gaussLinking
      hB_cd.continuous hB_cs hB_cd.continuous hB_cs]
    exact hclass
  exact ⟨vecCurl A, hB_cd, hB_cs, hdivB, hcurl, hclass, hgauss⟩

/-- Non-vacuity witness for classical and relative magnetic helicity on a box: there exists a
nondegenerate 3D box $Q = [a_0, b_0] \times [a_1, b_1] \times [a_2, b_2]$ and smooth divergence-free
fields $A, B \in C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$ with vanishing normal trace on $\partial Q$
such that $H(Q; A, B) \ne 0$ and $H_{\mathrm{rel}}(Q; A, 0, B, 0) \ne 0$. -/
theorem exists_nontrivial_relativeHelicity :
    ∃ (a b : Fin 3 → ℝ) (A B : Vec3 → Vec3),
      a ≤ b ∧ ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      HasCompactSupport A ∧ HasCompactSupport B ∧
      (∀ x, spatialDiv B x = 0) ∧
      (∀ (i : Fin 3) (y : Fin 2 → ℝ),
        B (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0 ∧
        B (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0) ∧
      classicalHelicity (boxSet a b) A B ≠ 0 ∧
      relativeHelicity (boxSet a b) A 0 B 0 ≠ 0 := by
  obtain ⟨A, B, hA_cd, hB_cd, hA_cs, hB_cs, _, hB_sub, _, hdivB, _, hpos⟩ :=
    witness_helical_pair_exists
  let a : Fin 3 → ℝ := fun _ ↦ -2
  let b : Fin 3 → ℝ := fun _ ↦ 2
  have hab : a ≤ b := fun _ ↦ by norm_num [a, b]
  have hsub : closedBall (0 : Vec3) 1 ⊆ boxSet a b := by
    intro x hx i
    rw [mem_closedBall_zero_iff] at hx
    have hi : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans hx
    rw [abs_le] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hB_box_sub : tsupport B ⊆ boxSet a b := hB_sub.trans hsub
  have hbdry : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      B (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0 ∧
      B (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0 := by
    intro i y
    have hout : ∀ c : ℝ, |c| = 2 →
        WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i c y) ∉ closedBall (0 : Vec3) 1 := by
      intro c hc hmem
      rw [mem_closedBall_zero_iff] at hmem
      have hle := PiLp.norm_apply_le (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i c y)) i
      simp only [Fin.insertNth_apply_same, Real.norm_eq_abs, hc] at hle
      linarith
    exact ⟨congr_arg (fun v : Vec3 ↦ v i)
        (image_eq_zero_of_notMem_tsupport fun h ↦ hout (a i) (by simp [a]) (hB_sub h)),
      congr_arg (fun v : Vec3 ↦ v i)
        (image_eq_zero_of_notMem_tsupport fun h ↦ hout (b i) (by simp [b]) (hB_sub h))⟩
  have hclass_eq : classicalHelicity (boxSet a b) A B = ∫ x : Vec3, ⟪A x, B x⟫_ℝ := by
    rw [classicalHelicity_apply]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hBx : B x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hB_box_sub h)
    simp [hBx]
  have hrel_eq : relativeHelicity (boxSet a b) A 0 B 0 = classicalHelicity (boxSet a b) A B := by
    simp [relativeHelicity_apply, classicalHelicity_apply]
  refine ⟨a, b, A, B, hab, hA_cd, hB_cd, hA_cs, hB_cs, hdivB, hbdry, ?_, ?_⟩
  · rw [hclass_eq]; exact hpos.ne'
  · rw [hrel_eq, hclass_eq]; exact hpos.ne'

end Witnesses

end Electromagnetism

end
