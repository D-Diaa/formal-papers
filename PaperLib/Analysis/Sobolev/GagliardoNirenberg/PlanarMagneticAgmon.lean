module

public import PaperLib.Analysis.Sobolev.GagliardoNirenberg.PlanarMagnetic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Planar Magnetic Agmon and Unit-Modulus-at-Infinity $L^\infty$ Sobolev Inequalities

Establishes two uniform $L^\infty(\mathbb{R}^2)$ Sobolev bounds for complex scalar fields
$\Phi \colon \mathbb{R}^2 \to \mathbb{C}$ coupled to an abelian $U(1)$ connection
$A \colon \mathbb{R}^2 \to \mathbb{R}^2$:

1. **Planar magnetic Agmon $L^\infty$ inequality**: for $A \in C^1(\mathbb{R}^2; \mathbb{R}^2)$
   and $\Phi \in C^2(\mathbb{R}^2; \mathbb{C})$ with $\Phi \in L^2(\mathbb{R}^2)$ and
   $\lvert \mathbf{D}^{(2)} \Phi \rvert \in L^2(\mathbb{R}^2)$,
   $$\lVert \Phi \rVert_{L^\infty(\mathbb{R}^2)} \le C_{\mathrm{Agm}}\,
     \lVert \Phi \rVert_{L^2(\mathbb{R}^2)}^{1/2}\,
     \bigl\lVert \lvert \mathbf{D}^{(2)} \Phi \rvert \bigr\rVert_{L^2(\mathbb{R}^2)}^{1/2}.$$
2. **Unit-modulus-at-infinity planar magnetic $L^\infty$ Sobolev inequality**: for
   $A \in C^1(\mathbb{R}^2; \mathbb{R}^2)$ and $\Phi \in C^2(\mathbb{R}^2; \mathbb{C})$ with
   $\Phi \in L^\infty(\mathbb{R}^2)$, $1 - \lVert \Phi \rVert^2 \in L^2(\mathbb{R}^2)$, and
   $\lvert \mathbf{D}^{(2)} \Phi \rvert \in L^2(\mathbb{R}^2)$,
   $$\lVert \Phi \rVert_{L^\infty(\mathbb{R}^2)} \le C_{\mathrm{Mod}}\Bigl(1 +
     \lVert 1 - \lVert \Phi \rVert^2 \rVert_{L^2(\mathbb{R}^2)}^{1/3}\,
     \bigl\lVert \lvert \mathbf{D}^{(2)} \Phi \rvert \bigr\rVert_{L^2(\mathbb{R}^2)}^{1/3}\Bigr).$$

## Main declarations

* `MagneticSchrodinger.planarMagneticAgmonConst`,
  `MagneticSchrodinger.planarMagneticAgmonConst_pos`,
  `MagneticSchrodinger.norm_le_magnetic_agmon`,
  `MagneticSchrodinger.eLpNorm_top_le_magnetic_agmon`,
  `MagneticSchrodinger.memLp_top_of_magnetic_agmon`.
* `MagneticSchrodinger.planarUnitModulusSobolevConst`,
  `MagneticSchrodinger.planarUnitModulusSobolevConst_pos`,
  `MagneticSchrodinger.eLpNorm_top_le_one_add_unitModulus_defect`,
  `MagneticSchrodinger.exists_planar_magnetic_agmon_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace MagneticSchrodinger

section AgmonAndUnitModulus

private lemma continuous_covariantCoordDeriv_aux
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : Continuous A) (hΦ : ContDiff ℝ 1 Φ) (a : Fin 2) :
    Continuous (covariantCoordDeriv A a Φ) := by
  have heq : covariantCoordDeriv A a Φ = fun x ↦
      fderiv ℝ Φ x (coordBasisVec a) - Complex.I * ((A x a : ℝ) : ℂ) * Φ x := by
    ext x
    rw [covariantCoordDeriv_def,
      ((hΦ.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv]
  rw [heq]
  have h1 : Continuous (fun x ↦ fderiv ℝ Φ x (coordBasisVec a)) :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun x ↦ Complex.I * ((A x a : ℝ) : ℂ) * Φ x) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp hA))).mul
      hΦ.continuous
  exact h1.sub h2

private lemma norm_fderiv_real_eq_sqrt_sum_aux
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ g x‖ = √(∑ a : Fin 2, |lineDeriv ℝ g x (coordBasisVec a)| ^ 2) := by
  rw [← toDual_gradient (𝕜 := ℝ) (f := g) (x := x), LinearIsometryEquiv.norm_map,
    EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ⟪∇ g x, coordBasisVec a⟫_ℝ = fderiv ℝ g x (coordBasisVec a) := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have h2 : ⟪∇ g x, coordBasisVec a⟫_ℝ = (∇ g x) a := by
    rw [coordBasisVec_def, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have h3 : fderiv ℝ g x (coordBasisVec a) = lineDeriv ℝ g x (coordBasisVec a) :=
    ((hg.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv).symm
  rw [Real.norm_eq_abs, h2.symm.trans (h1.trans h3)]

private lemma norm_le_toReal_eLpNorm_top_aux {F : Type*} [NormedAddCommGroup F]
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : Continuous u) (hu_top : MemLp u ⊤ volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖u x‖ ≤ (eLpNorm u ⊤ volume).toReal := by
  set M : ℝ := (eLpNorm u ⊤ volume).toReal
  have hae : ∀ᵐ y ∂volume, ‖u y‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := u) (μ := volume)
    rw [← eLpNorm_exponent_top (hu.aestronglyMeasurable (μ := volume))] at h1
    filter_upwards [h1] with y hy
    have htr := ENNReal.toReal_mono hu_top.eLpNorm_ne_top hy
    rwa [toReal_eNorm] at htr
  have hdense : Dense {y | ‖u y‖ ≤ M} := volume.dense_of_ae hae
  have hclosed : IsClosed {y | ‖u y‖ ≤ M} := isClosed_le hu.norm continuous_const
  have huniv : closure {y | ‖u y‖ ≤ M} = univ := hdense.closure_eq
  have hx_mem : x ∈ closure {y | ‖u y‖ ≤ M} := by rw [huniv]; trivial
  exact hclosed.closure_subset hx_mem

private def regModulusAux (ε : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(‖Φ x‖ ^ 2 + ε ^ 2) - ε

private lemma regModulusAux_props {ε : ℝ} (hε : 0 < ε)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hΦ : ContDiff ℝ 1 Φ) :
    ContDiff ℝ 1 (regModulusAux ε Φ) ∧
    (∀ x, 0 ≤ regModulusAux ε Φ x) ∧
    (∀ x, regModulusAux ε Φ x ≤ ‖Φ x‖) ∧
    (∀ x, ‖fderiv ℝ (regModulusAux ε Φ) x‖ ≤ covariantGradNorm A Φ x) := by
  have hsq0 : ContDiff ℝ 1 (fun y ↦ ‖Φ y‖ ^ 2) := by
    have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
      ext y; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
    rw [heq]
    exact Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hΦ).mul hΦ)
  have hsqrt_cd : ContDiff ℝ 1 (fun y ↦ √(‖Φ y‖ ^ 2 + ε ^ 2)) :=
    (hsq0.add contDiff_const).sqrt fun _ ↦ by positivity
  have hcd : ContDiff ℝ 1 (regModulusAux ε Φ) := hsqrt_cd.sub contDiff_const
  refine ⟨hcd, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp [regModulusAux]
    have hle : ε ≤ √(‖Φ x‖ ^ 2 + ε ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖Φ x‖])
    linarith
  · dsimp [regModulusAux]
    have hle : √(‖Φ x‖ ^ 2 + ε ^ 2) ≤ ‖Φ x‖ + ε :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (Φ x)]⟩
    linarith
  · rw [norm_fderiv_real_eq_sqrt_sum_aux (hcd.differentiable one_ne_zero x),
      covariantGradNorm_def]
    refine Real.sqrt_le_sqrt <| Finset.sum_le_sum fun a _ ↦ ?_
    have hsub_ld : lineDeriv ℝ (regModulusAux ε Φ) x (coordBasisVec a) =
        lineDeriv ℝ (fun y ↦ √(‖Φ y‖ ^ 2 + ε ^ 2)) x (coordBasisVec a) := by
      have hf := ((hsqrt_cd.differentiable one_ne_zero x).hasFDerivAt.sub_const ε).hasLineDerivAt
        (coordBasisVec a)
      exact hf.lineDeriv.trans
        (((hsqrt_cd.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
          (coordBasisVec a)).lineDeriv.symm)
    rw [hsub_ld]
    exact sq_le_sq.mpr (by
      rw [abs_abs, abs_norm]
      exact abs_lineDeriv_sqrt_norm_sq_add_le A a hε (hΦ.differentiable one_ne_zero x))

private lemma tendsto_regModulusAux (Φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ ↦ regModulusAux ((k : ℝ) + 1)⁻¹ Φ x) atTop (𝓝 ‖Φ x‖) := by
  have hε0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsq : Tendsto (fun k : ℕ ↦ ‖Φ x‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2) atTop
      (𝓝 (‖Φ x‖ ^ 2 + 0 ^ 2)) := tendsto_const_nhds.add (hε0.pow 2)
  have hsqrt : Tendsto (fun k : ℕ ↦ √(‖Φ x‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2)) atTop
      (𝓝 √(‖Φ x‖ ^ 2 + 0 ^ 2)) := (Real.continuous_sqrt.tendsto _).comp hsq
  simpa [regModulusAux, Real.sqrt_sq (norm_nonneg (Φ x))] using hsqrt.sub hε0

/-- Explicit positive constant for the planar magnetic Agmon $L^\infty$ inequality. -/
@[expose] def planarMagneticAgmonConst : ℝ≥0 :=
  MeasureTheory.planarMorreyL2W14Const *
    Real.toNNReal ((2 * (MeasureTheory.planarGNSConst 4 : ℝ) *
      (√2) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ))

/-- Definitional equality for `MagneticSchrodinger.planarMagneticAgmonConst`. -/
theorem planarMagneticAgmonConst_def :
    planarMagneticAgmonConst =
      MeasureTheory.planarMorreyL2W14Const *
        Real.toNNReal ((2 * (MeasureTheory.planarGNSConst 4 : ℝ) *
          (√2) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ)) := rfl

theorem planarMagneticAgmonConst_pos : 0 < planarMagneticAgmonConst := by
  rw [planarMagneticAgmonConst_def]
  have h1 := MeasureTheory.planarMorreyL2W14Const_pos
  have h2 : 0 < (MeasureTheory.planarGNSConst 4 : ℝ) :=
    mod_cast MeasureTheory.planarGNSConst_pos 4
  exact mul_pos h1 (Real.toNNReal_pos.mpr (by positivity))

/-- **Pointwise planar magnetic Agmon $L^\infty$ inequality**: for
$A \in C^1(\mathbb{R}^2; \mathbb{R}^2)$ and $\Phi \in C^2(\mathbb{R}^2; \mathbb{C})$ with
$\Phi \in L^2(\mathbb{R}^2)$ and $\mathrm{covariantHessNorm}\ A\ \Phi \in L^2(\mathbb{R}^2)$,
$\lVert \Phi(x) \rVert \le \mathrm{planarMagneticAgmonConst}\,
  \lVert \Phi \rVert_{L^2}^{1/2}\,
  \lVert \mathrm{covariantHessNorm}\ A\ \Phi \rVert_{L^2}^{1/2}$. -/
theorem norm_le_magnetic_agmon
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (hΦ2 : MemLp Φ 2 volume) (hHess2 : MemLp (covariantHessNorm A Φ) 2 volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Φ x‖ ≤ (planarMagneticAgmonConst : ℝ) *
      (eLpNorm Φ 2 volume).toReal ^ (1 / 2 : ℝ) *
      (eLpNorm (covariantHessNorm A Φ) 2 volume).toReal ^ (1 / 2 : ℝ) := by
  have hDab_cont (a b : Fin 2) :
      Continuous (covariantCoordDeriv A a (covariantCoordDeriv A b Φ)) :=
    continuous_covariantCoordDeriv_aux hA.continuous
      (contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) b) a
  have hDab_le (a b : Fin 2) :
      eLpNorm (covariantCoordDeriv A a (covariantCoordDeriv A b Φ)) 2 volume ≤
        eLpNorm (covariantHessNorm A Φ) 2 volume :=
    eLpNorm_mono_real ((hDab_cont a b).aestronglyMeasurable (μ := volume))
      (norm_covariantCoordDeriv_two_le_covariantHessNorm A Φ a b)
  have hDa_l2 (a : Fin 2) :
      eLpNorm (covariantCoordDeriv A a Φ) 2 volume ≤
        ENNReal.ofReal (√2) *
          eLpNorm Φ 2 volume ^ (1 / 2 : ℝ) *
          eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) := by
    have hDaa_mem : MemLp (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) 2 volume :=
      (hDab_le a a).trans_lt hHess2.eLpNorm_lt_top
    exact (eLpNorm_two_covariantCoordDeriv_le hA hΦ hΦ2 a hDaa_mem).trans
      (by gcongr; exact hDab_le a a)
  have hDa_mem2 (a : Fin 2) : MemLp (covariantCoordDeriv A a Φ) 2 volume := by
    refine (hDa_l2 a).trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hΦ2.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hHess2.eLpNorm_ne_top)
  have hDa_l4 (a : Fin 2) :
      eLpNorm (covariantCoordDeriv A a Φ) 4 volume ≤
        (MeasureTheory.planarGNSConst 4 : ℝ≥0∞) * ENNReal.ofReal ((√2) ^ (1 / 2 : ℝ)) *
          eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
          eLpNorm (covariantHessNorm A Φ) 2 volume ^ (3 / 4 : ℝ) := by
    have hΨ_cd : ContDiff ℝ 1 (covariantCoordDeriv A a Φ) :=
      contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) a
    have hgns4 := eLpNorm_le_magnetic_planar_gns (A := A) (p := 4) hΨ_cd (hDa_mem2 a)
      (by norm_num)
    rw [ENNReal.coe_ofNat, NNReal.coe_ofNat, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hgns4
    have hgrad_le_hess : eLpNorm (covariantGradNorm A (covariantCoordDeriv A a Φ)) 2 volume ≤
        eLpNorm (covariantHessNorm A Φ) 2 volume := by
      refine eLpNorm_mono_real
        ((continuous_covariantGradNorm hA.continuous hΨ_cd).aestronglyMeasurable (μ := volume))
        fun y ↦ ?_
      rw [Real.norm_of_nonneg (covariantGradNorm_nonneg _ _ _),
        covariantGradNorm_def, covariantHessNorm_def]
      refine Real.sqrt_le_sqrt ?_
      exact Finset.sum_le_sum fun c _ ↦
        Finset.single_le_sum
          (f := fun b : Fin 2 ↦ ‖covariantCoordDeriv A c (covariantCoordDeriv A b Φ) y‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    calc eLpNorm (covariantCoordDeriv A a Φ) 4 volume
        ≤ (MeasureTheory.planarGNSConst 4 : ℝ≥0∞) *
            (ENNReal.ofReal (√2) * eLpNorm Φ 2 volume ^ (1 / 2 : ℝ) *
              eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
            eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) :=
          hgns4.trans (by have := hDa_l2 a; gcongr)
      _ = (MeasureTheory.planarGNSConst 4 : ℝ≥0∞) * ENNReal.ofReal ((√2) ^ (1 / 2 : ℝ)) *
            eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
            eLpNorm (covariantHessNorm A Φ) 2 volume ^ (3 / 4 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
            show (MeasureTheory.planarGNSConst 4 : ℝ≥0∞) *
                (ENNReal.ofReal ((√2) ^ (1 / 2 : ℝ)) * eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
                  eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 4 : ℝ)) *
                eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) =
              (MeasureTheory.planarGNSConst 4 : ℝ≥0∞) * ENNReal.ofReal ((√2) ^ (1 / 2 : ℝ)) *
                eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
                (eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 4 : ℝ) *
                  eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ)) by ring,
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
  have hgrad_l4 : eLpNorm (covariantGradNorm A Φ) 4 volume ≤
      ENNReal.ofReal (2 * (MeasureTheory.planarGNSConst 4 : ℝ) * (√2) ^ (1 / 2 : ℝ)) *
        eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
        eLpNorm (covariantHessNorm A Φ) 2 volume ^ (3 / 4 : ℝ) := by
    have hpt_le : eLpNorm (covariantGradNorm A Φ) 4 volume ≤
        eLpNorm ((fun y ↦ ‖covariantCoordDeriv A 0 Φ y‖) +
          fun y ↦ ‖covariantCoordDeriv A 1 Φ y‖) 4 volume :=
      eLpNorm_mono_real
        ((continuous_covariantGradNorm hA.continuous
          (hΦ.of_le (by norm_num))).aestronglyMeasurable (μ := volume))
        fun y ↦ by
          rw [Real.norm_of_nonneg (covariantGradNorm_nonneg A Φ y), Pi.add_apply]
          exact covariantGradNorm_planar_le_add A Φ y
    have htri : eLpNorm ((fun y ↦ ‖covariantCoordDeriv A 0 Φ y‖) +
        fun y ↦ ‖covariantCoordDeriv A 1 Φ y‖) 4 volume ≤
        eLpNorm (covariantCoordDeriv A 0 Φ) 4 volume +
          eLpNorm (covariantCoordDeriv A 1 Φ) 4 volume := by
      have hDa_meas (a : Fin 2) : AEStronglyMeasurable (covariantCoordDeriv A a Φ) volume :=
        (continuous_covariantCoordDeriv_aux hA.continuous
          (hΦ.of_le (by norm_num)) a).aestronglyMeasurable
      have ht := eLpNorm_add_le
        (f := fun y ↦ ‖covariantCoordDeriv A 0 Φ y‖)
        (g := fun y ↦ ‖covariantCoordDeriv A 1 Φ y‖)
        (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      rw [eLpNorm_norm, eLpNorm_norm] at ht <;>
        first | exact ht | exact hDa_meas 0 | exact hDa_meas 1
    calc eLpNorm (covariantGradNorm A Φ) 4 volume
        ≤ eLpNorm (covariantCoordDeriv A 0 Φ) 4 volume +
            eLpNorm (covariantCoordDeriv A 1 Φ) 4 volume := hpt_le.trans htri
      _ ≤ (MeasureTheory.planarGNSConst 4 : ℝ≥0∞) * ENNReal.ofReal ((√2) ^ (1 / 2 : ℝ)) *
              eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
              eLpNorm (covariantHessNorm A Φ) 2 volume ^ (3 / 4 : ℝ) +
            (MeasureTheory.planarGNSConst 4 : ℝ≥0∞) * ENNReal.ofReal ((√2) ^ (1 / 2 : ℝ)) *
              eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
              eLpNorm (covariantHessNorm A Φ) 2 volume ^ (3 / 4 : ℝ) :=
          add_le_add (hDa_l4 0) (hDa_l4 1)
      _ = ENNReal.ofReal (2 * (MeasureTheory.planarGNSConst 4 : ℝ) * (√2) ^ (1 / 2 : ℝ)) *
            eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
            eLpNorm (covariantHessNorm A Φ) 2 volume ^ (3 / 4 : ℝ) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
          ring
  have hgrad_mem4 : MemLp (covariantGradNorm A Φ) 4 volume := by
    refine hgrad_l4.trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hΦ2.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hHess2.eLpNorm_ne_top)
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ regModulusAux ((k : ℝ) + 1)⁻¹ Φ
  have hk_pt (k : ℕ) :
      u k x ≤ (planarMagneticAgmonConst : ℝ) *
        (eLpNorm Φ 2 volume).toReal ^ (1 / 2 : ℝ) *
        (eLpNorm (covariantHessNorm A Φ) 2 volume).toReal ^ (1 / 2 : ℝ) := by
    have hε_pos : 0 < ((k : ℝ) + 1)⁻¹ :=
      inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hup := regModulusAux_props hε_pos (A := A) (hΦ.of_le (by norm_num))
    have hu_l2_le : eLpNorm (u k) 2 volume ≤ eLpNorm Φ 2 volume :=
      eLpNorm_mono_ae (hup.1.continuous.aestronglyMeasurable (μ := volume))
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hup.2.1 y)]; exact hup.2.2.1 y)
    have hdu_l4_le : eLpNorm (fderiv ℝ (u k)) 4 volume ≤
        eLpNorm (covariantGradNorm A Φ) 4 volume :=
      eLpNorm_mono_real
        ((hup.1.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := volume))
        hup.2.2.2
    have hu2_k : MemLp (u k) 2 volume := hu_l2_le.trans_lt hΦ2.eLpNorm_lt_top
    have hdu4_k : MemLp (fderiv ℝ (u k)) 4 volume := hdu_l4_le.trans_lt hgrad_mem4.eLpNorm_lt_top
    have hmor := MeasureTheory.norm_le_planar_l2_fderiv_four hup.1 hu2_k hdu4_k x
    rw [Real.norm_of_nonneg (hup.2.1 x)] at hmor
    set N2 : ℝ := (eLpNorm Φ 2 volume).toReal
    set NH : ℝ := (eLpNorm (covariantHessNorm A Φ) 2 volume).toReal
    set K4 : ℝ := 2 * (MeasureTheory.planarGNSConst 4 : ℝ) * (√2) ^ (1 / 2 : ℝ)
    have hK4_pos : 0 < K4 := by
      have : 0 < (MeasureTheory.planarGNSConst 4 : ℝ) :=
        mod_cast MeasureTheory.planarGNSConst_pos 4
      positivity
    have hN2_le : (eLpNorm (u k) 2 volume).toReal ≤ N2 :=
      ENNReal.toReal_mono hΦ2.eLpNorm_ne_top hu_l2_le
    have hN4_le : (eLpNorm (fderiv ℝ (u k)) 4 volume).toReal ≤
        K4 * N2 ^ (1 / 4 : ℝ) * NH ^ (3 / 4 : ℝ) := by
      have hcomb := hdu_l4_le.trans hgrad_l4
      have hrhs_ne_top : ENNReal.ofReal K4 * eLpNorm Φ 2 volume ^ (1 / 4 : ℝ) *
          eLpNorm (covariantHessNorm A Φ) 2 volume ^ (3 / 4 : ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΦ2.eLpNorm_ne_top))
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hHess2.eLpNorm_ne_top)
      have htr := ENNReal.toReal_mono hrhs_ne_top hcomb
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK4_pos.le,
        ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htr
    have hcoe_agm : (planarMagneticAgmonConst : ℝ) =
        (MeasureTheory.planarMorreyL2W14Const : ℝ) * K4 ^ (2 / 3 : ℝ) := by
      rw [planarMagneticAgmonConst_def, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    have hN2_nn : 0 ≤ N2 := ENNReal.toReal_nonneg
    have hN2_pow : N2 ^ (1 / 3 : ℝ) * N2 ^ (1 / 6 : ℝ) = N2 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg hN2_nn (by norm_num) (by norm_num)]
      norm_num
    calc u k x
        ≤ (MeasureTheory.planarMorreyL2W14Const : ℝ) *
            N2 ^ (1 / 3 : ℝ) *
            (K4 * N2 ^ (1 / 4 : ℝ) * NH ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ) :=
          hmor.trans (by gcongr)
      _ = (MeasureTheory.planarMorreyL2W14Const : ℝ) * K4 ^ (2 / 3 : ℝ) *
            (N2 ^ (1 / 3 : ℝ) * N2 ^ (1 / 6 : ℝ)) * NH ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hK4_pos.le (by positivity),
            ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
            show (1 / 4 : ℝ) * (2 / 3 : ℝ) = 1 / 6 by norm_num,
            show (3 / 4 : ℝ) * (2 / 3 : ℝ) = 1 / 2 by norm_num]
          ring
      _ = (planarMagneticAgmonConst : ℝ) * N2 ^ (1 / 2 : ℝ) * NH ^ (1 / 2 : ℝ) := by
          rw [hN2_pow, hcoe_agm]
  exact le_of_tendsto' (tendsto_regModulusAux Φ x) hk_pt

/-- **`eLpNorm ⊤` form of the planar magnetic Agmon $L^\infty$ inequality**. -/
theorem eLpNorm_top_le_magnetic_agmon
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (hΦ2 : MemLp Φ 2 volume) (hHess2 : MemLp (covariantHessNorm A Φ) 2 volume) :
    eLpNorm Φ ⊤ volume ≤
      (planarMagneticAgmonConst : ℝ≥0∞) *
        eLpNorm Φ 2 volume ^ (1 / 2 : ℝ) *
        eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_exponent_top (hΦ.continuous.aestronglyMeasurable (μ := volume))]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  have hpt := norm_le_magnetic_agmon hA hΦ hΦ2 hHess2 x
  have h1 : ‖Φ x‖ₑ ≤ ENNReal.ofReal ((planarMagneticAgmonConst : ℝ) *
      (eLpNorm Φ 2 volume).toReal ^ (1 / 2 : ℝ) *
      (eLpNorm (covariantHessNorm A Φ) 2 volume).toReal ^ (1 / 2 : ℝ)) := by
    rw [← ofReal_norm (Φ x)]
    exact ENNReal.ofReal_le_ofReal hpt
  refine h1.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hΦ2.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hHess2.eLpNorm_ne_top]

/-- `MemLp ⊤` consequence of `norm_le_magnetic_agmon`. -/
theorem memLp_top_of_magnetic_agmon
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (hΦ2 : MemLp Φ 2 volume) (hHess2 : MemLp (covariantHessNorm A Φ) 2 volume) :
    MemLp Φ ⊤ volume :=
  memLp_top_of_bound (hΦ.continuous.aestronglyMeasurable (μ := volume))
    ((planarMagneticAgmonConst : ℝ) * (eLpNorm Φ 2 volume).toReal ^ (1 / 2 : ℝ) *
      (eLpNorm (covariantHessNorm A Φ) 2 volume).toReal ^ (1 / 2 : ℝ))
    (Eventually.of_forall (norm_le_magnetic_agmon hA hΦ hΦ2 hHess2))

/-- Explicit positive constant for the unit-modulus-at-infinity planar magnetic $L^\infty$
Sobolev inequality. -/
@[expose] def planarUnitModulusSobolevConst : ℝ≥0 :=
  max 2 (MeasureTheory.planarMorreyL2W14Const *
    Real.toNNReal ((4 * √6) ^ (2 / 3 : ℝ)))

/-- Definitional equality for `MagneticSchrodinger.planarUnitModulusSobolevConst`. -/
theorem planarUnitModulusSobolevConst_def :
    planarUnitModulusSobolevConst =
      max 2 (MeasureTheory.planarMorreyL2W14Const *
        Real.toNNReal ((4 * √6) ^ (2 / 3 : ℝ))) := rfl

@[simp]
theorem two_le_planarUnitModulusSobolevConst : (2 : ℝ≥0) ≤ planarUnitModulusSobolevConst :=
  le_max_left 2 _

theorem planarUnitModulusSobolevConst_pos : 0 < planarUnitModulusSobolevConst :=
  zero_lt_two.trans_le two_le_planarUnitModulusSobolevConst

/-- **Unit-modulus-at-infinity planar magnetic $L^\infty$ Sobolev inequality**: for
$A \in C^1(\mathbb{R}^2; \mathbb{R}^2)$ and $\Phi \in C^2(\mathbb{R}^2; \mathbb{C})$ with
$\Phi \in L^\infty(\mathbb{R}^2)$, $1 - \lVert \Phi \rVert^2 \in L^2(\mathbb{R}^2)$, and
$\mathrm{covariantHessNorm}\ A\ \Phi \in L^2(\mathbb{R}^2)$,
$\lVert \Phi \rVert_{L^\infty(\mathbb{R}^2)} \le \mathrm{planarUnitModulusSobolevConst}
  \bigl(1 + \lVert 1 - \lVert \Phi \rVert^2 \rVert_{L^2}^{1/3}
    \lVert \mathrm{covariantHessNorm}\ A\ \Phi \rVert_{L^2}^{1/3}\bigr)$. -/
theorem eLpNorm_top_le_one_add_unitModulus_defect
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (hΦ_top : MemLp Φ ⊤ volume)
    (hdef2 : MemLp (fun x ↦ 1 - ‖Φ x‖ ^ 2) 2 volume)
    (hHess2 : MemLp (covariantHessNorm A Φ) 2 volume) :
    eLpNorm Φ ⊤ volume ≤
      (planarUnitModulusSobolevConst : ℝ≥0∞) *
        (1 + eLpNorm (fun x ↦ 1 - ‖Φ x‖ ^ 2) 2 volume ^ (1 / 3 : ℝ) *
          eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 3 : ℝ)) := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖Φ x‖ ^ 2
  have hw_cd : ContDiff ℝ 1 w := by
    have hsq0 : ContDiff ℝ 1 (fun y ↦ ‖Φ y‖ ^ 2) := by
      have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
        ext y; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
      rw [heq]
      exact Complex.reCLM.contDiff.comp
        ((Complex.conjCLE.contDiff.comp (hΦ.of_le (by norm_num))).mul (hΦ.of_le (by norm_num)))
    exact contDiff_const.sub hsq0
  set Minf : ℝ := (eLpNorm Φ ⊤ volume).toReal
  have hMinf_nn : 0 ≤ Minf := ENNReal.toReal_nonneg
  have hΦ_pt (x : EuclideanSpace ℝ (Fin 2)) : ‖Φ x‖ ≤ Minf :=
    norm_le_toReal_eLpNorm_top_aux hΦ.continuous hΦ_top x
  have hdw_pt (x : EuclideanSpace ℝ (Fin 2)) :
      ‖fderiv ℝ w x‖ ≤ (2 * Minf) * covariantGradNorm A Φ x := by
    rw [norm_fderiv_real_eq_sqrt_sum_aux (hw_cd.differentiable one_ne_zero x)]
    have hsq_diff : DifferentiableAt ℝ (fun y ↦ ‖Φ y‖ ^ 2) x := by
      have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
        ext y; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
      rw [heq]
      have h1 := (hΦ.of_le (by norm_num)).differentiable one_ne_zero x
      exact Complex.reCLM.differentiableAt.comp x
        ((Complex.conjCLE.differentiableAt.comp x h1).mul h1)
    have hsum_le : ∑ a : Fin 2, |lineDeriv ℝ w x (coordBasisVec a)| ^ 2 ≤
        (2 * Minf) ^ 2 * ∑ a : Fin 2, ‖covariantCoordDeriv A a Φ x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hw_ld : lineDeriv ℝ w x (coordBasisVec a) =
          -(2 * (starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re) := by
        have hf := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
          hsq_diff.hasFDerivAt).hasLineDerivAt (coordBasisVec a)
        exact hf.lineDeriv.trans (by
          rw [sub_apply, zero_apply, zero_sub,
            ← (hsq_diff.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv,
            covariant_norm_sq_deriv A a ((hΦ.of_le (by norm_num)).differentiable one_ne_zero x)])
      have habs : |lineDeriv ℝ w x (coordBasisVec a)| ≤
          (2 * Minf) * ‖covariantCoordDeriv A a Φ x‖ := by
        rw [hw_ld, abs_neg, abs_mul, abs_of_nonneg zero_le_two]
        have hre : |(starRingEnd ℂ (Φ x) * covariantCoordDeriv A a Φ x).re| ≤
            Minf * ‖covariantCoordDeriv A a Φ x‖ :=
          ((Complex.abs_re_le_norm _).trans (by simp)).trans
            (mul_le_mul_of_nonneg_right (hΦ_pt x) (norm_nonneg _))
        linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    calc √(∑ a : Fin 2, |lineDeriv ℝ w x (coordBasisVec a)| ^ 2)
        ≤ √((2 * Minf) ^ 2 * ∑ a : Fin 2, ‖covariantCoordDeriv A a Φ x‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
      _ = (2 * Minf) * covariantGradNorm A Φ x := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), covariantGradNorm_def]
  have hgrad4 := eLpNorm_four_covariantGradNorm_le hA hΦ hΦ_top hHess2
  have hgrad_mem4 : MemLp (covariantGradNorm A Φ) 4 volume := by
    refine hgrad4.trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hΦ_top.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hHess2.eLpNorm_ne_top)
  have hdw_l4_le : eLpNorm (fderiv ℝ w) 4 volume ≤
      ENNReal.ofReal (2 * Minf) * eLpNorm (covariantGradNorm A Φ) 4 volume := by
    have hsmul : eLpNorm (fun x ↦ (2 * Minf) • covariantGradNorm A Φ x) 4 volume =
        ENNReal.ofReal (2 * Minf) * eLpNorm (covariantGradNorm A Φ) 4 volume := by
      change eLpNorm ((2 * Minf) • covariantGradNorm A Φ) 4 volume = _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
    rw [← hsmul]
    exact eLpNorm_mono_ae
      ((hw_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := volume))
      (Eventually.of_forall fun x ↦ by
        rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
          (covariantGradNorm_nonneg A Φ x))]
        exact hdw_pt x)
  have hdw_mem4 : MemLp (fderiv ℝ w) 4 volume :=
    hdw_l4_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgrad_mem4.eLpNorm_lt_top)
  set ND : ℝ := (eLpNorm w 2 volume).toReal
  set NH : ℝ := (eLpNorm (covariantHessNorm A Φ) 2 volume).toReal
  set Q : ℝ := ND ^ (1 / 3 : ℝ) * NH ^ (1 / 3 : ℝ)
  have hQ_nn : 0 ≤ Q := by positivity
  set K : ℝ := (MeasureTheory.planarMorreyL2W14Const : ℝ) * (4 * √6) ^ (2 / 3 : ℝ)
  have hK_pos : 0 < K := by
    have := MeasureTheory.planarMorreyL2W14Const_pos; positivity
  have hw_pt (x : EuclideanSpace ℝ (Fin 2)) : |w x| ≤ K * Minf * Q := by
    have hmor := MeasureTheory.norm_le_planar_l2_fderiv_four hw_cd hdef2 hdw_mem4 x
    rw [Real.norm_eq_abs] at hmor
    have hdw4_real : (eLpNorm (fderiv ℝ w) 4 volume).toReal ≤
        (4 * √6) * Minf ^ (3 / 2 : ℝ) * NH ^ (1 / 2 : ℝ) := by
      have hcomb : eLpNorm (fderiv ℝ w) 4 volume ≤
          ENNReal.ofReal (2 * Minf) *
            (ENNReal.ofReal (2 * √6) * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
              eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ)) :=
        hdw_l4_le.trans (mul_le_mul_right hgrad4 _)
      have hrhs_ne : ENNReal.ofReal (2 * Minf) *
          (ENNReal.ofReal (2 * √6) * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
            eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΦ_top.eLpNorm_ne_top))
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hHess2.eLpNorm_ne_top))
      have htr := ENNReal.toReal_mono hrhs_ne hcomb
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htr
      have hM_pow : Minf * Minf ^ (1 / 2 : ℝ) = Minf ^ (3 / 2 : ℝ) := by
        rcases hMinf_nn.eq_or_lt with h0 | hpos
        · rw [← h0]
          simp [Real.zero_rpow]
        · have h1 := (Real.rpow_add hpos 1 (1 / 2 : ℝ)).symm
          rw [Real.rpow_one] at h1
          exact h1.trans (by norm_num)
      calc (eLpNorm (fderiv ℝ w) 4 volume).toReal
          ≤ (2 * Minf) * ((2 * √6) * Minf ^ (1 / 2 : ℝ) * NH ^ (1 / 2 : ℝ)) := htr
        _ = (4 * √6) * (Minf * Minf ^ (1 / 2 : ℝ)) * NH ^ (1 / 2 : ℝ) := by ring
        _ = (4 * √6) * Minf ^ (3 / 2 : ℝ) * NH ^ (1 / 2 : ℝ) := by rw [hM_pow]
    calc |w x|
        ≤ (MeasureTheory.planarMorreyL2W14Const : ℝ) * ND ^ (1 / 3 : ℝ) *
            ((4 * √6) * Minf ^ (3 / 2 : ℝ) * NH ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          hmor.trans (by gcongr)
      _ = K * Minf * Q := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hMinf_nn, ← Real.rpow_mul ENNReal.toReal_nonneg,
            show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
            show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num,
            Real.rpow_one]
          dsimp [K, Q]
          ring
  have hΦ_le_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
      ‖Φ x‖ ≤ √(1 + K * Minf * Q) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖Φ x‖ ^ 2 = 1 - w x := by dsimp [w]; ring
    have h2 : -w x ≤ |w x| := neg_le_abs _
    linarith [hw_pt x]
  have hMinf_le_sqrt : Minf ≤ √(1 + K * Minf * Q) := by
    have henn : eLpNorm Φ ⊤ volume ≤ ENNReal.ofReal (√(1 + K * Minf * Q)) := by
      rw [eLpNorm_exponent_top (hΦ.continuous.aestronglyMeasurable (μ := volume))]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
      rw [← ofReal_norm (Φ x)]
      exact ENNReal.ofReal_le_ofReal (hΦ_le_sqrt x)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htr
  have hMinf_sq : Minf ^ 2 ≤ 1 + K * Minf * Q := by
    have h1 : Minf ^ 2 ≤ (√(1 + K * Minf * Q)) ^ 2 :=
      pow_le_pow_left₀ hMinf_nn hMinf_le_sqrt 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hMinf_lin : Minf ≤ (planarUnitModulusSobolevConst : ℝ) * (1 + Q) := by
    have hyoung : 0 ≤ (Minf - K * Q) ^ 2 := sq_nonneg _
    have hsq2 : Minf ^ 2 ≤ (2 + K * Q) ^ 2 := by nlinarith [hMinf_sq, hyoung, hK_pos, hQ_nn]
    have hle_add : Minf ≤ 2 + K * Q := (abs_le_of_sq_le_sq' hsq2 (by positivity)).2
    have h2_le : (2 : ℝ) ≤ (planarUnitModulusSobolevConst : ℝ) :=
      mod_cast two_le_planarUnitModulusSobolevConst
    have hK_le : K ≤ (planarUnitModulusSobolevConst : ℝ) := by
      have hright : MeasureTheory.planarMorreyL2W14Const *
          Real.toNNReal ((4 * √6) ^ (2 / 3 : ℝ)) ≤ planarUnitModulusSobolevConst :=
        le_max_right 2 _
      have hcoe : (K : ℝ) = ((MeasureTheory.planarMorreyL2W14Const *
          Real.toNNReal ((4 * √6) ^ (2 / 3 : ℝ)) : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
      rw [hcoe]
      exact_mod_cast hright
    nlinarith [hle_add, h2_le, hK_le, hQ_nn]
  have heq_top : eLpNorm Φ ⊤ volume = ENNReal.ofReal Minf :=
    (ENNReal.ofReal_toReal hΦ_top.eLpNorm_ne_top).symm
  rw [heq_top]
  refine (ENNReal.ofReal_le_ofReal hMinf_lin).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_add zero_le_one hQ_nn, ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hdef2.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hHess2.eLpNorm_ne_top]

/-- **Non-vacuity witness on $\mathbb{R}^2$**: a smooth bump scalar field satisfies all hypotheses
of `eLpNorm_top_le_magnetic_agmon` with $\Phi(0) = 1$. -/
theorem exists_planar_magnetic_agmon_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Φ : EuclideanSpace ℝ (Fin 2) → ℂ),
      ContDiff ℝ 1 A ∧ ContDiff ℝ 2 Φ ∧ MemLp Φ 2 volume ∧
      MemLp (covariantHessNorm A Φ) 2 volume ∧ Φ 0 = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (b x : ℂ)
  have hA : ContDiff ℝ 1 A := contDiff_const
  have hΦ : ContDiff ℝ 2 Φ := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 2))
  have hΦ_cs : HasCompactSupport Φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦ2 : MemLp Φ 2 volume := hΦ.continuous.memLp_of_hasCompactSupport hΦ_cs
  have hHess_cs : HasCompactSupport (covariantHessNorm A Φ) := by
    refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hHess0 : covariantHessNorm A Φ x = 0 := by
      rw [covariantHessNorm_def]
      have hzero_ab (a c : Fin 2) :
          covariantCoordDeriv A a (covariantCoordDeriv A c Φ) x = 0 := by
        have hopen := (isClosed_tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ)).isOpen_compl
        have hDc_ev : covariantCoordDeriv A c Φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds hnot] with y hy
          have hy_ev : Φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := by
            filter_upwards [hopen.mem_nhds hy] with z hz
            simp [Φ, image_eq_zero_of_notMem_tsupport hz]
          have hfd0 : HasFDerivAt Φ 0 y :=
            (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq hy_ev
          simp [A, covariantCoordDeriv_def, (hfd0.hasLineDerivAt (coordBasisVec c)).lineDeriv]
        have hfd2 : HasFDerivAt (covariantCoordDeriv A c Φ) 0 x :=
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq hDc_ev
        simp [A, covariantCoordDeriv_def, (hfd2.hasLineDerivAt (coordBasisVec a)).lineDeriv]
      simp [hzero_ab]
    exact hx hHess0
  have hHess2 : MemLp (covariantHessNorm A Φ) 2 volume :=
    (continuous_covariantHessNorm hA hΦ).memLp_of_hasCompactSupport hHess_cs
  have hΦ0 : Φ 0 = 1 := by
    have h1 : b (0 : EuclideanSpace ℝ (Fin 2)) = 1 :=
      b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    simp [Φ, h1]
  exact ⟨A, Φ, hA, hΦ, hΦ2, hHess2, hΦ0⟩

end AgmonAndUnitModulus

end MagneticSchrodinger

end
