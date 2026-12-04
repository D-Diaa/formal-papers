module

public import PaperLib.Analysis.PDE.KineticFokkerPlanck.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kawashima Hypocoercivity, Second-Order Moments, and Adjoint Decay Symmetry

Second-order microscopic moments $\Gamma_{ij}$, field-term divergence decomposition and macroscopic
orthogonality, and Fourier-mode Kawashima hypocoercivity for the linearized kinetic Fokker–Planck
evolution $\partial_t \hat{u} + i(v \cdot \xi) \hat{u} = \mathcal{L} \hat{u}$ as well as its
formal adjoint $\mathcal{B}^* = v \cdot \nabla_x + \mathcal{L}$ via frequency reversal
$\xi \mapsto -\xi$.

## Main declarations

* `momentGamma`, `momentGamma_eq_integral`, `momentGamma_projP`, `momentGamma_microP`,
  `norm_momentGamma_le`, `momentGamma_microP_eq_integral_mul`,
  `momentGamma_microP_eq_integral_sub_one`: second-order microscopic moment $\Gamma_{ij}$.
* `kfpFieldTerm_eq_div_sub_half_add`, `integral_fderiv_single_eq_zero`,
  `integral_div_sub_half_mul_sqrtMaxwellian`, `integral_div_sub_half_mul_coord_sqrtMaxwellian`,
  `projP_of_ae_eq_div_sub_half_eq_zero`: field-term decomposition and macroscopic orthogonality.
* `kawashimaFunctional`, `hypocoerciveEnergy`, `kawashimaWeight`, `kawashimaDecayRate`,
  `abs_kawashimaFunctional_le`, `hypocoerciveEnergy_bounds`, `hasDerivAt_kawashimaFunctional`,
  `kawashima_hypocoerciveEnergy_deriv_le`, `kawashima_gronwall_sq_le`,
  `kawashima_gronwall_sq_le_of_nonneg`, `kawashima_homogeneous_decay`,
  `kawashima_gronwall_sq_le_of_hasDerivAt`: Kawashima hypocoercive energy estimates and decay.
* `kawashimaFunctional_neg`, `hypocoerciveEnergy_neg`, `kawashima_adjoint_gronwall_sq_le`,
  `kawashima_adjoint_homogeneous_decay`, `kawashima_adjoint_gronwall_sq_le_of_hasDerivAt`:
  $\xi \mapsto -\xi$ adjoint symmetry yielding identical hypocoercive decay for
  $\mathcal{B}^* = v \cdot \nabla_x + \mathcal{L}$.
* `kfp_witness_dim3_momentGamma`, `kfp_witness_dim3_kawashima`: non-vacuity and sharpness
  witnesses in dimension $d = 3$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Real
open scoped ENNReal InnerProductSpace Topology

local notation "μ[" d "]" => Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)

/-! ### Second-order moment functional `momentGamma` and field-term orthogonality -/

section MomentsAndField

/-- Second-order moment functional
$\Gamma_{ij}(f) = \langle (v_i v_j - \delta_{ij}) \sqrt{M_d}, f \rangle$. -/
def momentGamma (d : ℕ) (i j : Fin d) : Lp ℂ 2 μ[d] →L[ℂ] ℂ :=
  if i = j then ((Real.sqrt 2 : ℝ) : ℂ) • innerSL ℂ (kfpHermiteBasis d (Pi.single i 2))
  else innerSL ℂ (kfpHermiteBasis d (Pi.single i 1 + Pi.single j 1))

/-- Defining formula for `momentGamma`. -/
lemma momentGamma_def (d : ℕ) (i j : Fin d) :
    momentGamma d i j =
      if i = j then ((Real.sqrt 2 : ℝ) : ℂ) • innerSL ℂ (kfpHermiteBasis d (Pi.single i 2))
      else innerSL ℂ (kfpHermiteBasis d (Pi.single i 1 + Pi.single j 1)) :=
  momentGamma.eq_1 d i j

/-- Integral representation of `momentGamma d i j f`. -/
theorem momentGamma_eq_integral (d : ℕ) (i j : Fin d) (f : Lp ℂ 2 μ[d]) :
    momentGamma d i j f =
      ∫ v : Fin d → ℝ,
        (((v i * v j - if i = j then (1 : ℝ) else 0) * sqrtMaxwellian d v : ℝ) : ℂ) * f v
          ∂μ[d] := by
  rw [momentGamma_def]
  split_ifs with hij
  · subst hij
    rw [smul_apply, innerSL_apply_apply, MeasureTheory.L2.inner_def,
      ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kfpHermiteBasis d (Pi.single i 2)] with v hv
    rw [hv, RCLike.inner_apply, Complex.conj_ofReal, smul_eq_mul, kfpHermiteFun_single_two]
    have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast; field_simp
  · rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kfpHermiteBasis d (Pi.single i 1 + Pi.single j 1)] with v hv
    rw [hv, RCLike.inner_apply, Complex.conj_ofReal, kfpHermiteFun_single_add_single d hij]
    push_cast; ring

/-- `momentGamma d i j` vanishes on `Range (projP d)`. -/
@[simp]
lemma momentGamma_projP (d : ℕ) (i j : Fin d) (f : Lp ℂ 2 μ[d]) :
    momentGamma d i j (projP d f) = 0 := by
  rw [momentGamma_def]
  split_ifs with hij
  · rw [smul_apply, innerSL_apply_apply,
      ← (kfpHermiteBasis d).repr_apply_apply, repr_projP]
    simp
  · rw [innerSL_apply_apply, ← (kfpHermiteBasis d).repr_apply_apply, repr_projP]
    have hsum : ∑ l : Fin d, (Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) l = 2 := by
      simp [Finset.sum_add_distrib]
    rw [ite_eq_right (by omega)]

/-- `momentGamma d i j` depends only on `microP d f`. -/
@[simp]
lemma momentGamma_microP (d : ℕ) (i j : Fin d) (f : Lp ℂ 2 μ[d]) :
    momentGamma d i j (microP d f) = momentGamma d i j f := by
  rw [microP_apply, map_sub, momentGamma_projP, sub_zero]

/-- Sharp microscopic bound: $\|\Gamma_{ij}(f)\| \le \sqrt{2}\,\|(I - P) f\|$. -/
theorem norm_momentGamma_le (d : ℕ) (i j : Fin d) (f : Lp ℂ 2 μ[d]) :
    ‖momentGamma d i j f‖ ≤ Real.sqrt 2 * ‖microP d f‖ := by
  rw [← momentGamma_microP, momentGamma_def]
  split_ifs with hij
  · rw [smul_apply, innerSL_apply_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (kfpHermiteBasis d (Pi.single i 2)) (microP d f)
    rw [(kfpHermiteBasis d).orthonormal.norm_eq_one _, one_mul] at hcs
    exact mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg 2)
  · rw [innerSL_apply_apply]
    have hcs := norm_inner_le_norm (𝕜 := ℂ)
      (kfpHermiteBasis d (Pi.single i 1 + Pi.single j 1)) (microP d f)
    rw [(kfpHermiteBasis d).orthonormal.norm_eq_one _, one_mul] at hcs
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact le_trans hcs (le_mul_of_one_le_left (norm_nonneg _) h1)

private lemma integrable_sqrtMaxwellian_mul (d : ℕ) (g : Lp ℂ 2 μ[d]) :
    Integrable (fun v : Fin d → ℝ ↦ (sqrtMaxwellian d v : ℂ) * g v) μ[d] := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (kfpHermiteBasis d 0) g).congr ?_
  filter_upwards [coeFn_kfpHermiteBasis_zero d] with v hv
  rw [hv, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

private lemma integrable_coord_mul_sqrtMaxwellian_mul (d : ℕ) (i j : Fin d) (g : Lp ℂ 2 μ[d]) :
    Integrable (fun v : Fin d → ℝ ↦ ((v i * v j * sqrtMaxwellian d v : ℝ) : ℂ) * g v) μ[d] := by
  by_cases hij : i = j
  · subst hij
    have h1 := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (kfpHermiteBasis d (Pi.single i 2)) g).const_mul ((Real.sqrt 2 : ℝ) : ℂ)
    refine (h1.add (integrable_sqrtMaxwellian_mul d g)).congr ?_
    filter_upwards [coeFn_kfpHermiteBasis d (Pi.single i 2)] with v hv
    change ((Real.sqrt 2 : ℝ) : ℂ) * inner ℂ _ _ + _ = _
    rw [hv, RCLike.inner_apply, Complex.conj_ofReal, kfpHermiteFun_single_two]
    have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast; field_simp; ring
  · refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (kfpHermiteBasis d (Pi.single i 1 + Pi.single j 1)) g).congr ?_
    filter_upwards [coeFn_kfpHermiteBasis d (Pi.single i 1 + Pi.single j 1)] with v hv
    rw [hv, RCLike.inner_apply, Complex.conj_ofReal, kfpHermiteFun_single_add_single d hij]
    push_cast; ring

/-- On `(I - P) f`, `momentGamma` equals the raw second moment
$\langle v_i v_j \sqrt{M_d}, (I - P) f \rangle$. -/
theorem momentGamma_microP_eq_integral_mul (d : ℕ) (i j : Fin d) (f : Lp ℂ 2 μ[d]) :
    momentGamma d i j (microP d f) =
      ∫ v : Fin d → ℝ, ((v i * v j * sqrtMaxwellian d v : ℝ) : ℂ) * (microP d f) v ∂μ[d] := by
  rw [momentGamma_eq_integral]
  have hzero : ∫ v : Fin d → ℝ, (sqrtMaxwellian d v : ℂ) * (microP d f) v ∂μ[d] = 0 := by
    rw [← macroA_eq_integral, macroA_eq_repr, repr_microP]; simp
  split_ifs with hij
  · rw [show (fun v : Fin d → ℝ ↦
        (((v i * v j - 1) * sqrtMaxwellian d v : ℝ) : ℂ) * (microP d f) v) =
      fun v ↦ ((v i * v j * sqrtMaxwellian d v : ℝ) : ℂ) * (microP d f) v -
        (sqrtMaxwellian d v : ℂ) * (microP d f) v from funext fun v ↦ by push_cast; ring,
      integral_sub (integrable_coord_mul_sqrtMaxwellian_mul d i j _)
        (integrable_sqrtMaxwellian_mul d _), hzero, sub_zero]
  · simp

/-- On `(I - P) f`, `momentGamma` also equals
$\langle (v_i v_j - 1) \sqrt{M_d}, (I - P) f \rangle$. -/
theorem momentGamma_microP_eq_integral_sub_one (d : ℕ) (i j : Fin d) (f : Lp ℂ 2 μ[d]) :
    momentGamma d i j (microP d f) =
      ∫ v : Fin d → ℝ,
        (((v i * v j - 1) * sqrtMaxwellian d v : ℝ) : ℂ) * (microP d f) v ∂μ[d] := by
  rw [momentGamma_microP_eq_integral_mul]
  have hzero : ∫ v : Fin d → ℝ, (sqrtMaxwellian d v : ℂ) * (microP d f) v ∂μ[d] = 0 := by
    rw [← macroA_eq_integral, macroA_eq_repr, repr_microP]; simp
  rw [show (fun v : Fin d → ℝ ↦
      (((v i * v j - 1) * sqrtMaxwellian d v : ℝ) : ℂ) * (microP d f) v) =
    fun v ↦ ((v i * v j * sqrtMaxwellian d v : ℝ) : ℂ) * (microP d f) v -
      (sqrtMaxwellian d v : ℂ) * (microP d f) v from funext fun v ↦ by push_cast; ring,
    integral_sub (integrable_coord_mul_sqrtMaxwellian_mul d i j _)
      (integrable_sqrtMaxwellian_mul d _), hzero, sub_zero]

/-- Pointwise field-term decomposition: with $G_i(w) = -E_i (f(w) - a \sqrt{M_d(w)})$,
$-E \cdot \nabla_v f + \frac{1}{2}(E \cdot v) f =
(\nabla_v \cdot G - \frac{1}{2} v \cdot G) + E \cdot (a v \sqrt{M_d})$. -/
theorem kfpFieldTerm_eq_div_sub_half_add {d : ℕ} {f : (Fin d → ℝ) → ℝ} {v : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f v) (E : Fin d → ℝ) (a : ℝ) :
    ∑ i : Fin d, (-E i * fderiv ℝ f v (Pi.single i 1) + (1 / 2 : ℝ) * E i * v i * f v) =
      (∑ i : Fin d,
        (fderiv ℝ (fun w ↦ -E i * (f w - a * sqrtMaxwellian d w)) v (Pi.single i 1) -
          (1 / 2 : ℝ) * v i * (-E i * (f v - a * sqrtMaxwellian d v)))) +
      ∑ i : Fin d, E i * (a * v i * sqrtMaxwellian d v) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hG :=
    (hf.hasFDerivAt.fun_sub ((hasFDerivAt_sqrtMaxwellian d v).const_mul a)).const_mul (-E i)
  rw [hG.fderiv]
  simp only [smul_apply, sub_apply,
    sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Integration by parts on $\mathbb{R}^d$ along a coordinate direction. -/
theorem integral_fderiv_single_eq_zero {d : ℕ} (i : Fin d) {h : (Fin d → ℝ) → ℝ}
    (hdiff : Differentiable ℝ h) (hh : Integrable h μ[d])
    (hdh : Integrable (fun v : Fin d → ℝ ↦ fderiv ℝ h v (Pi.single i 1)) μ[d]) :
    ∫ v : Fin d → ℝ, fderiv ℝ h v (Pi.single i 1) ∂μ[d] = 0 := by
  rcases d with _ | m
  · exact Fin.elim0 i
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have hmp : MeasurePreserving e.symm (volume.prod μ[m]) μ[m + 1] :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i).symm
    have h1 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hh
    have h2 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hdh
    rw [← hmp.integral_comp e.symm.measurableEmbedding (fun v ↦ fderiv ℝ h v (Pi.single i 1))]
    change ∫ p : ℝ × (Fin m → ℝ),
      ((fun v ↦ fderiv ℝ h v (Pi.single i 1)) ∘ e.symm) p ∂(volume.prod μ[m]) = 0
    rw [integral_prod_symm _ h2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1.prod_left_ae, h2.prod_left_ae] with w hw1 hw2
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x ↦ ?_) hw2 hw1
    have hins : HasDerivAt (fun t : ℝ ↦ e.symm (t, w)) (Pi.single i 1) x := by
      rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']; intro j
      by_cases hji : j = i
      · subst hji
        have hfun : (fun t : ℝ ↦ e.symm (t, w) j) = id := funext fun t ↦ by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hfun]
        exact (hasDerivAt_id x).hasFDerivAt.congr_fderiv (by ext; simp)
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        have hfun : (fun t : ℝ ↦ e.symm (t, w) (i.succAbove k)) = fun _ ↦ w k := funext fun t ↦ by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hfun]
        exact (hasDerivAt_const x (w k)).hasFDerivAt.congr_fderiv
          (by ext; simp)
    exact (hdiff (e.symm (x, w))).hasFDerivAt.comp_hasDerivAt x hins

/-- Orthogonality of $\nabla_v \cdot G - \frac{1}{2} v \cdot G$ against $\sqrt{M_d}$. -/
theorem integral_div_sub_half_mul_sqrtMaxwellian {d : ℕ}
    (G : Fin d → (Fin d → ℝ) → ℝ) (hdiff : ∀ i, Differentiable ℝ (G i))
    (hG : ∀ i, Integrable (fun v ↦ G i v * sqrtMaxwellian d v) μ[d])
    (hdiv : ∀ i, Integrable (fun v ↦
      (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) * sqrtMaxwellian d v) μ[d]) :
    ∫ v : Fin d → ℝ,
      (∑ i : Fin d, (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v)) *
        sqrtMaxwellian d v ∂μ[d] = 0 := by
  simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ fun i _ ↦ hdiv i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfd : ∀ v : Fin d → ℝ,
      fderiv ℝ (fun w ↦ G i w * sqrtMaxwellian d w) v (Pi.single i 1) =
        (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) * sqrtMaxwellian d v :=
    fun v ↦ by
      rw [((hdiff i v).hasFDerivAt.fun_mul (hasFDerivAt_sqrtMaxwellian d v)).fderiv]
      simp only [add_apply, smul_apply,
        sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  simp_rw [← hfd]
  exact integral_fderiv_single_eq_zero i
    (fun v ↦ ((hdiff i v).hasFDerivAt.fun_mul (hasFDerivAt_sqrtMaxwellian d v)).differentiableAt)
    (hG i) (by simpa [hfd] using hdiv i)

/-- Pairing of $\nabla_v \cdot G - \frac{1}{2} v \cdot G$ against $v_j \sqrt{M_d}$:
equals $-\int G_j \sqrt{M_d}$, vanishing whenever $P_0 G_j = 0$. -/
theorem integral_div_sub_half_mul_coord_sqrtMaxwellian {d : ℕ}
    (G : Fin d → (Fin d → ℝ) → ℝ) (j : Fin d) (hdiff : ∀ i, Differentiable ℝ (G i))
    (hG0 : Integrable (fun v ↦ G j v * sqrtMaxwellian d v) μ[d])
    (hG1 : ∀ i, Integrable (fun v ↦ G i v * (v j * sqrtMaxwellian d v)) μ[d])
    (hdiv : ∀ i, Integrable (fun v ↦
      (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) *
        (v j * sqrtMaxwellian d v)) μ[d]) :
    ∫ v : Fin d → ℝ,
      (∑ i : Fin d, (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v)) *
        (v j * sqrtMaxwellian d v) ∂μ[d] =
      -∫ v : Fin d → ℝ, G j v * sqrtMaxwellian d v ∂μ[d] := by
  simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ fun i _ ↦ hdiv i]
  have hterm : ∀ i : Fin d,
      ∫ v : Fin d → ℝ, (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) *
          (v j * sqrtMaxwellian d v) ∂μ[d] =
        if i = j then -∫ v : Fin d → ℝ, G j v * sqrtMaxwellian d v ∂μ[d] else 0 := fun i ↦ by
    have hvj : ∀ v : Fin d → ℝ, HasFDerivAt (fun w : Fin d → ℝ ↦ w j * sqrtMaxwellian d w) _ v :=
      fun v ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt
        (x := v)).fun_mul (hasFDerivAt_sqrtMaxwellian d v)
    have hfd : ∀ v : Fin d → ℝ,
        fderiv ℝ (fun w ↦ G i w * (w j * sqrtMaxwellian d w)) v (Pi.single i 1) =
          (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) *
            (v j * sqrtMaxwellian d v) +
          if i = j then G i v * sqrtMaxwellian d v else 0 := fun v ↦ by
      rw [((hdiff i v).hasFDerivAt.fun_mul (hvj v)).fderiv]
      simp only [add_apply, smul_apply,
        sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]; ring
    have hint_if : Integrable (fun v : Fin d → ℝ ↦
        if i = j then G i v * sqrtMaxwellian d v else 0) μ[d] := by
      by_cases hij : i = j
      · subst hij; simpa using hG0
      · simp [hij]
    have h0 := integral_fderiv_single_eq_zero i
      (fun v ↦ ((hdiff i v).hasFDerivAt.fun_mul (hvj v)).differentiableAt)
      (hG1 i) (by simp_rw [hfd]; exact (hdiv i).add hint_if)
    simp_rw [hfd] at h0; rw [integral_add (hdiv i) hint_if] at h0
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at h0 ⊢; linarith
    · simp only [hij, ↓reduceIte, integral_zero, add_zero] at h0 ⊢; exact h0
  simp_rw [hterm]; simp

/-- $L^2$ orthogonality of $\nabla_v \cdot G - \frac{1}{2} v \cdot G$ to `Range (projP d)`
whenever $P_0 G_i = 0$ for all $i$. -/
theorem projP_of_ae_eq_div_sub_half_eq_zero {d : ℕ}
    (G : Fin d → (Fin d → ℝ) → ℝ) (hLp : Lp ℂ 2 μ[d])
    (hae : ⇑hLp =ᵐ[μ[d]] fun v : Fin d → ℝ ↦
      ((∑ i : Fin d, (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) : ℝ) : ℂ))
    (hdiff : ∀ i, Differentiable ℝ (G i))
    (hG0 : ∀ i, Integrable (fun v ↦ G i v * sqrtMaxwellian d v) μ[d])
    (hG0_zero : ∀ i, ∫ v : Fin d → ℝ, G i v * sqrtMaxwellian d v ∂μ[d] = 0)
    (hG1 : ∀ i j, Integrable (fun v ↦ G i v * (v j * sqrtMaxwellian d v)) μ[d])
    (hdiv0 : ∀ i, Integrable (fun v ↦
      (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) * sqrtMaxwellian d v) μ[d])
    (hdiv1 : ∀ i j, Integrable (fun v ↦
      (fderiv ℝ (G i) v (Pi.single i 1) - (1 / 2 : ℝ) * v i * G i v) *
        (v j * sqrtMaxwellian d v)) μ[d]) :
    projP d hLp = 0 := by
  have hA : macroA d hLp = 0 := by
    rw [macroA_eq_integral]
    have hc : ∫ v : Fin d → ℝ, (sqrtMaxwellian d v : ℂ) * hLp v ∂μ[d] =
        ∫ v : Fin d → ℝ, RCLike.ofReal ((∑ i : Fin d, (fderiv ℝ (G i) v (Pi.single i 1) -
          (1 / 2 : ℝ) * v i * G i v)) * sqrtMaxwellian d v) ∂μ[d] := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with v hv
      rw [hv, RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
    rw [hc, integral_ofReal, integral_div_sub_half_mul_sqrtMaxwellian G hdiff hG0 hdiv0]; simp
  have hB : ∀ j : Fin d, macroB d j hLp = 0 := fun j ↦ by
    rw [macroB_eq_integral]
    have hc : ∫ v : Fin d → ℝ, ((v j * sqrtMaxwellian d v : ℝ) : ℂ) * hLp v ∂μ[d] =
        ∫ v : Fin d → ℝ, RCLike.ofReal ((∑ i : Fin d, (fderiv ℝ (G i) v (Pi.single i 1) -
          (1 / 2 : ℝ) * v i * G i v)) * (v j * sqrtMaxwellian d v)) ∂μ[d] := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with v hv
      rw [hv, RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
    rw [hc, integral_ofReal,
      integral_div_sub_half_mul_coord_sqrtMaxwellian G j hdiff (hG0 j) (fun i ↦ hG1 i j)
        (fun i ↦ hdiv1 i j), hG0_zero j, neg_zero]; simp
  rw [projP_apply, projP0_apply, projP1_apply, hA, zero_smul, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hB j, zero_smul]

end MomentsAndField

/-! ### Kawashima pointwise hypocoercivity energy estimate and Grönwall decay -/

section Kawashima

/-- Kawashima cross functional at Fourier frequency $\xi \in \mathbb{R}^d$:
$K_\xi(u) = -(1 + |\xi|^2)^{-1} \mathrm{Re} \langle a(u), i \xi \cdot b(u) \rangle$. -/
def kawashimaFunctional {d : ℕ} (ξ : Fin d → ℝ) (u : Lp ℂ 2 μ[d]) : ℝ :=
  -(1 + ∑ i : Fin d, (ξ i) ^ 2)⁻¹ *
    (inner ℂ (macroA d u) (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i u)).re

/-- Defining formula for `kawashimaFunctional`. -/
lemma kawashimaFunctional_def {d : ℕ} (ξ : Fin d → ℝ) (u : Lp ℂ 2 μ[d]) :
    kawashimaFunctional ξ u = -(1 + ∑ i : Fin d, (ξ i) ^ 2)⁻¹ *
      (inner ℂ (macroA d u) (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i u)).re :=
  kawashimaFunctional.eq_1 ξ u

/-- Frequency reversal flips the sign of `kawashimaFunctional`: $K_{-\xi}(u) = -K_\xi(u)$. -/
@[simp]
lemma kawashimaFunctional_neg {d : ℕ} (ξ : Fin d → ℝ) (u : Lp ℂ 2 μ[d]) :
    kawashimaFunctional (-ξ) u = -kawashimaFunctional ξ u := by
  rw [kawashimaFunctional_def, kawashimaFunctional_def]
  simp only [Pi.neg_apply, neg_sq, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
    mul_neg, inner_neg_right, Complex.neg_re]

/-- Hypocoercive energy functional $\mathcal{E}_{\xi,\tau_1}(u) = \|u\|^2 + \tau_1 K_\xi(u)$. -/
def hypocoerciveEnergy {d : ℕ} (ξ : Fin d → ℝ) (τ₁ : ℝ) (u : Lp ℂ 2 μ[d]) : ℝ :=
  ‖u‖ ^ 2 + τ₁ * kawashimaFunctional ξ u

/-- Defining formula for `hypocoerciveEnergy`. -/
lemma hypocoerciveEnergy_def {d : ℕ} (ξ : Fin d → ℝ) (τ₁ : ℝ) (u : Lp ℂ 2 μ[d]) :
    hypocoerciveEnergy ξ τ₁ u = ‖u‖ ^ 2 + τ₁ * kawashimaFunctional ξ u :=
  hypocoerciveEnergy.eq_1 ξ τ₁ u

/-- Frequency reversal flips the Kawashima coupling sign:
$\mathcal{E}_{-\xi,\tau_1}(u) = \mathcal{E}_{\xi,-\tau_1}(u)$. -/
lemma hypocoerciveEnergy_neg {d : ℕ} (ξ : Fin d → ℝ) (τ₁ : ℝ) (u : Lp ℂ 2 μ[d]) :
    hypocoerciveEnergy (-ξ) τ₁ u = hypocoerciveEnergy ξ (-τ₁) u := by
  rw [hypocoerciveEnergy_def, hypocoerciveEnergy_def, kawashimaFunctional_neg]; ring

/-- Explicit Kawashima coupling weight $\tau_1(d, \kappa) = \min(1, \kappa / (4(1 + d^2)))$. -/
def kawashimaWeight (d : ℕ) (κ : ℝ) : ℝ := min 1 (κ / (4 * (1 + (d : ℝ) ^ 2)))

/-- Defining formula for `kawashimaWeight`. -/
lemma kawashimaWeight_def (d : ℕ) (κ : ℝ) :
    kawashimaWeight d κ = min 1 (κ / (4 * (1 + (d : ℝ) ^ 2))) := kawashimaWeight.eq_1 d κ

/-- Positivity of `kawashimaWeight` for $\kappa > 0$. -/
lemma kawashimaWeight_pos (d : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 < kawashimaWeight d κ := by
  rw [kawashimaWeight_def]; exact lt_min one_pos (by positivity)

/-- Upper bound `kawashimaWeight d κ ≤ 1`. -/
lemma kawashimaWeight_le_one (d : ℕ) (κ : ℝ) : kawashimaWeight d κ ≤ 1 := by
  rw [kawashimaWeight_def]; exact min_le_left _ _

/-- Explicit Kawashima decay rate $\lambda_2(d, \kappa) = \tau_1(d, \kappa) / 6$. -/
def kawashimaDecayRate (d : ℕ) (κ : ℝ) : ℝ := kawashimaWeight d κ / 6

/-- Defining formula for `kawashimaDecayRate`. -/
lemma kawashimaDecayRate_def (d : ℕ) (κ : ℝ) :
    kawashimaDecayRate d κ = kawashimaWeight d κ / 6 := kawashimaDecayRate.eq_1 d κ

/-- Positivity of `kawashimaDecayRate` for $\kappa > 0$. -/
lemma kawashimaDecayRate_pos (d : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 < kawashimaDecayRate d κ := by
  rw [kawashimaDecayRate_def]; linarith [kawashimaWeight_pos d hκ]

private lemma norm_sum_real_mul_sq_le {d : ℕ} (ξ : Fin d → ℝ) (b : Fin d → ℂ) :
    ‖∑ i : Fin d, (ξ i : ℂ) * b i‖ ^ 2 ≤ (∑ i : Fin d, (ξ i) ^ 2) * (∑ i : Fin d, ‖b i‖ ^ 2) := by
  have htri : ‖∑ i : Fin d, (ξ i : ℂ) * b i‖ ≤ ∑ i : Fin d, |ξ i| * ‖b i‖ :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ |ξ i|) (fun i ↦ ‖b i‖)
  simp_rw [sq_abs] at hcs
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs

/-- Pointwise bound $|K_\xi(u)| \le \frac{1}{2}\|u\|^2$. -/
theorem abs_kawashimaFunctional_le {d : ℕ} (ξ : Fin d → ℝ) (u : Lp ℂ 2 μ[d]) :
    |kawashimaFunctional ξ u| ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  set r : ℝ := ∑ i : Fin d, (ξ i) ^ 2
  set B : ℝ := ∑ i : Fin d, ‖macroB d i u‖ ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw : 0 < 1 + r := by linarith
  rw [kawashimaFunctional_def, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hw)]
  have hre : |(inner ℂ (macroA d u) (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i u)).re| ≤
      ‖macroA d u‖ * ‖∑ i : Fin d, (ξ i : ℂ) * macroB d i u‖ := by
    calc _ ≤ ‖inner ℂ (macroA d u) (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i u)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖macroA d u‖ * ‖Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i u‖ :=
          norm_inner_le_norm _ _
      _ = ‖macroA d u‖ * ‖∑ i : Fin d, (ξ i : ℂ) * macroB d i u‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
  have hS : ‖∑ i : Fin d, (ξ i : ℂ) * macroB d i u‖ ≤ Real.sqrt r * Real.sqrt B := by
    rw [← Real.sqrt_mul hr]; exact Real.le_sqrt_of_sq_le (norm_sum_real_mul_sq_le ξ _)
  have h1 : Real.sqrt r * (1 + r)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hw]; nlinarith [sq_nonneg (1 - Real.sqrt r), Real.sq_sqrt hr]
  have h2 : ‖macroA d u‖ * Real.sqrt B ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    nlinarith [norm_sq_eq_macro_add_micro d u, sq_nonneg (‖macroA d u‖ - Real.sqrt B),
      Real.sq_sqrt hB, sq_nonneg ‖microP d u‖]
  calc (1 + r)⁻¹ * |(inner ℂ (macroA d u) (Complex.I * ∑ i, (ξ i : ℂ) * macroB d i u)).re|
      ≤ (Real.sqrt r * (1 + r)⁻¹) * (‖macroA d u‖ * Real.sqrt B) := by
        have := mul_le_mul_of_nonneg_left
          (le_trans hre (mul_le_mul_of_nonneg_left hS (norm_nonneg _))) (inv_nonneg.mpr hw.le)
        linarith
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖u‖ ^ 2) :=
        mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]

/-- Norm equivalence for `hypocoerciveEnergy`: for $0 < \tau_1 \le 1$,
$\frac{1}{2}\|u\|^2 \le \mathcal{E}_{\xi,\tau_1}(u) \le \frac{3}{2}\|u\|^2$. -/
theorem hypocoerciveEnergy_bounds {d : ℕ} (ξ : Fin d → ℝ) {τ₁ : ℝ}
    (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1) (u : Lp ℂ 2 μ[d]) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ hypocoerciveEnergy ξ τ₁ u ∧
      hypocoerciveEnergy ξ τ₁ u ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 := by
  have habs := abs_le.mp (abs_kawashimaFunctional_le ξ u)
  rw [hypocoerciveEnergy_def]
  constructor <;> nlinarith [habs.1, habs.2, sq_nonneg ‖u‖]

/-- Time derivative of `kawashimaFunctional` along any curve satisfying the Fourier-mode
macroscopic equations. -/
theorem hasDerivAt_kawashimaFunctional {d : ℕ} (ξ : Fin d → ℝ) (u : ℝ → Lp ℂ 2 μ[d]) (t : ℝ)
    (ha : HasDerivAt (fun s ↦ macroA d (u s))
      (-Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)) t)
    (hb : ∀ j : Fin d, HasDerivAt (fun s ↦ macroB d j (u s))
      (-Complex.I * (ξ j : ℂ) * macroA d (u t) -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t)) t) :
    HasDerivAt (fun s ↦ kawashimaFunctional ξ (u s))
      (-(1 + ∑ i : Fin d, (ξ i) ^ 2)⁻¹ *
        ((∑ i : Fin d, (ξ i) ^ 2) * ‖macroA d (u t)‖ ^ 2 -
          ‖∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)‖ ^ 2 +
          (inner ℂ (macroA d (u t))
            (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
              momentGamma d j k (microP d (u t)))).re -
          (inner ℂ (macroA d (u t))
            (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t))).re)) t := by
  set S : ℂ := ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)
  set a : ℂ := macroA d (u t)
  have hstar : HasDerivAt (fun s ↦ (starRingEnd ℂ) (macroA d (u s)))
      ((starRingEnd ℂ) (-Complex.I * S)) t := by
    simpa [Function.comp_def] using (Complex.conjCLE.hasFDerivAt (x := a)).comp_hasDerivAt t ha
  have hI : HasDerivAt (fun s ↦ Complex.I * ∑ j : Fin d, (ξ j : ℂ) * macroB d j (u s))
      (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (-Complex.I * (ξ j : ℂ) * a -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t))) t :=
    (HasDerivAt.fun_sum fun j _ ↦ (hb j).const_mul (ξ j : ℂ)).const_mul Complex.I
  have hsc := ((Complex.reCLM.hasFDerivAt (x := _)).comp_hasDerivAt t (hstar.mul hI)).const_mul
    (-(1 + ∑ i : Fin d, (ξ i) ^ 2)⁻¹)
  rw [show (fun s ↦ kawashimaFunctional ξ (u s)) =
      fun s ↦ -(1 + ∑ i : Fin d, (ξ i) ^ 2)⁻¹ *
        Complex.reCLM ((starRingEnd ℂ) (macroA d (u s)) *
          (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * macroB d j (u s))) from
    funext fun s ↦ by
      rw [kawashimaFunctional_def, RCLike.inner_apply]; congr 1; rw [mul_comm]; rfl]
  refine hsc.congr_deriv (Eq.symm ?_)
  apply congrArg (-(1 + ∑ i : Fin d, (ξ i) ^ 2)⁻¹ * ·)
  have h1 : ((starRingEnd ℂ) (-Complex.I * S) * (Complex.I * S)).re = -‖S‖ ^ 2 := by
    have hm : (starRingEnd ℂ) (-Complex.I * S) * (Complex.I * S) = -((starRingEnd ℂ) S * S) := by
      rw [map_mul, map_neg, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring
    rw [hm, Complex.neg_re, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have h2 : Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (-Complex.I * (ξ j : ℂ) * a -
      Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
      macroB d j (u t)) =
      ((∑ j : Fin d, (ξ j) ^ 2 : ℝ) : ℂ) * a +
        (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
          momentGamma d j k (microP d (u t))) - Complex.I * S := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin d,
        Complex.I * ((ξ j : ℂ) * (-Complex.I * (ξ j : ℂ) * a -
          Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
          macroB d j (u t))) =
        ((ξ j ^ 2 : ℝ) : ℂ) * a +
          (∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) * momentGamma d j k (microP d (u t))) -
          Complex.I * ((ξ j : ℂ) * macroB d j (u t)) := fun j ↦ by
      have hI2 : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hsub : Complex.I * ((ξ j : ℂ) * (Complex.I *
          ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)))) =
          -(∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) * momentGamma d j k (microP d (u t))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          calc _ = (Complex.I * Complex.I) * ((ξ j : ℂ) * (ξ k : ℂ) *
                  momentGamma d j k (microP d (u t))) := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring
      rw [mul_sub, mul_sub, mul_sub, mul_sub, hsub]
      rw [show Complex.I * ((ξ j : ℂ) * (-Complex.I * (ξ j : ℂ) * a)) =
        ((ξ j ^ 2 : ℝ) : ℂ) * a by
          calc _ = (Complex.I * -Complex.I) * ((ξ j : ℂ) ^ 2 * a) := by ring
            _ = _ := by rw [hI2, one_mul, Complex.ofReal_pow]]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, ← Finset.mul_sum]; rfl
  change _ = ((starRingEnd ℂ) (-Complex.I * S) * (Complex.I * S) +
    (starRingEnd ℂ) a * (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (-Complex.I * (ξ j : ℂ) * a -
      Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
      macroB d j (u t)))).re
  rw [Complex.add_re, h1, h2, mul_sub, mul_add, Complex.sub_re, Complex.add_re]
  have h3 : ((starRingEnd ℂ) a * (((∑ j : Fin d, (ξ j) ^ 2 : ℝ) : ℂ) * a)).re =
      (∑ j : Fin d, (ξ j) ^ 2) * ‖a‖ ^ 2 := by
    rw [show (starRingEnd ℂ) a * (((∑ j : Fin d, (ξ j) ^ 2 : ℝ) : ℂ) * a) =
        ((∑ j : Fin d, (ξ j) ^ 2 : ℝ) : ℂ) * (a * (starRingEnd ℂ) a) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h4 : ∀ z : ℂ, ((starRingEnd ℂ) a * z).re = (inner ℂ a z).re := fun z ↦ by
    rw [RCLike.inner_apply, mul_comm]
  rw [h3, h4, h4]; ring

private lemma kawashima_cross_deriv_le {d : ℕ} (ξ : Fin d → ℝ) (v : Lp ℂ 2 μ[d]) :
    -(1 + ∑ i : Fin d, (ξ i) ^ 2)⁻¹ *
      ((∑ i : Fin d, (ξ i) ^ 2) * ‖macroA d v‖ ^ 2 -
        ‖∑ i : Fin d, (ξ i : ℂ) * macroB d i v‖ ^ 2 +
        (inner ℂ (macroA d v) (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
          momentGamma d j k (microP d v))).re -
        (inner ℂ (macroA d v) (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i v)).re) ≤
      -(1 / 2 : ℝ) * ((∑ i : Fin d, (ξ i) ^ 2) / (1 + ∑ i : Fin d, (ξ i) ^ 2)) * ‖macroA d v‖ ^ 2 +
        2 * (∑ i : Fin d, ‖macroB d i v‖ ^ 2) + 2 * (d : ℝ) ^ 2 * ‖microP d v‖ ^ 2 := by
  set r := ∑ i : Fin d, (ξ i) ^ 2
  set w := 1 + r
  set a := macroA d v
  set S := ∑ i : Fin d, (ξ i : ℂ) * macroB d i v
  set B := ∑ i : Fin d, ‖macroB d i v‖ ^ 2
  set M := ‖microP d v‖
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw : 0 < w := by dsimp only [w]; linarith
  have hrw_le : r / w ≤ 1 := (div_le_one hw).mpr (by dsimp only [w]; linarith)
  have hS2 : ‖S‖ ^ 2 ≤ r * B := norm_sum_real_mul_sq_le ξ fun i ↦ macroB d i v
  have hB1 : w⁻¹ * ‖S‖ ^ 2 ≤ B := by
    calc w⁻¹ * ‖S‖ ^ 2 ≤ w⁻¹ * (r * B) := mul_le_mul_of_nonneg_left hS2 (inv_nonneg.mpr hw.le)
      _ = (r / w) * B := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hrw_le hB
      _ = B := one_mul B
  have hG_norm : ‖∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
      momentGamma d j k (microP d v)‖ ≤ Real.sqrt 2 * (d : ℝ) * r * M := by
    have h1 : ‖∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
        momentGamma d j k (microP d v)‖ ≤
        (Real.sqrt 2 * M) * (∑ j : Fin d, |ξ j|) ^ 2 := by
      have htri : ‖∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
          momentGamma d j k (microP d v)‖ ≤
          ∑ j : Fin d, ∑ k : Fin d, |ξ j| * |ξ k| * (Real.sqrt 2 * M) :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (by simpa [momentGamma_microP] using norm_momentGamma_le d j k v) (by positivity)))
      have hfact : ∑ j : Fin d, ∑ k : Fin d, |ξ j| * |ξ k| * (Real.sqrt 2 * M) =
          (Real.sqrt 2 * M) * (∑ j : Fin d, |ξ j|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rwa [← hfact]
    have hsum_abs : (∑ j : Fin d, |ξ j|) ^ 2 ≤ (d : ℝ) * r := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
        (fun j ↦ |ξ j|)
      simpa [sq_abs] using hcs
    calc _ ≤ (Real.sqrt 2 * M) * ((d : ℝ) * r) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hsum_abs (by positivity))
      _ = Real.sqrt 2 * (d : ℝ) * r * M := by ring
  have hB2 : -w⁻¹ * (inner ℂ a (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
      momentGamma d j k (microP d v))).re ≤
      (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + 2 * (d : ℝ) ^ 2 * M ^ 2 := by
    have habs : - (inner ℂ a (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
        momentGamma d j k (microP d v))).re ≤ ‖a‖ * (Real.sqrt 2 * (d : ℝ) * r * M) :=
      le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm _)
        (le_trans (norm_inner_le_norm _ _) (mul_le_mul_of_nonneg_left hG_norm (norm_nonneg _))))
    set X : ℝ := Real.sqrt 2 * (d : ℝ) * M
    have hX2 : X ^ 2 = 2 * (d : ℝ) ^ 2 * M ^ 2 := by
      dsimp only [X]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hy : ‖a‖ * X ≤ (1 / 4 : ℝ) * ‖a‖ ^ 2 + 2 * (d : ℝ) ^ 2 * M ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖a‖ - X), hX2]
    calc -w⁻¹ * _ = w⁻¹ * (- _) := by ring
      _ ≤ w⁻¹ * (‖a‖ * (Real.sqrt 2 * (d : ℝ) * r * M)) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hw.le)
      _ = (r / w) * (‖a‖ * X) := by dsimp only [X]; rw [div_eq_mul_inv]; ring
      _ ≤ (r / w) * ((1 / 4 : ℝ) * ‖a‖ ^ 2 + 2 * (d : ℝ) ^ 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hy (div_nonneg hr hw.le)
      _ = (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + (r / w) * (2 * (d : ℝ) ^ 2 * M ^ 2) := by ring
      _ ≤ (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + 1 * (2 * (d : ℝ) ^ 2 * M ^ 2) := by gcongr
      _ = (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + 2 * (d : ℝ) ^ 2 * M ^ 2 := by ring
  have hB3 : w⁻¹ * (inner ℂ a (Complex.I * S)).re ≤ (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + B := by
    have habs : (inner ℂ a (Complex.I * S)).re ≤ ‖a‖ * ‖S‖ := by
      calc _ ≤ |(inner ℂ a (Complex.I * S)).re| := le_abs_self _
        _ ≤ ‖inner ℂ a (Complex.I * S)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖a‖ * ‖Complex.I * S‖ := norm_inner_le_norm _ _
        _ = ‖a‖ * ‖S‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have hS_le : ‖S‖ ≤ Real.sqrt r * Real.sqrt B := by
      rw [← Real.sqrt_mul hr]; exact Real.le_sqrt_of_sq_le hS2
    have hy : (Real.sqrt r * ‖a‖) * Real.sqrt B ≤ (1 / 4 : ℝ) * r * ‖a‖ ^ 2 + B := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * Real.sqrt r * ‖a‖ - Real.sqrt B),
        Real.sq_sqrt hr, Real.sq_sqrt hB]
    have hinv1 : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp only [w]; linarith)
    calc w⁻¹ * (inner ℂ a (Complex.I * S)).re
        ≤ w⁻¹ * ((1 / 4 : ℝ) * r * ‖a‖ ^ 2 + B) :=
          mul_le_mul_of_nonneg_left (le_trans (le_trans habs
            (mul_le_mul_of_nonneg_left hS_le (norm_nonneg _))) (by linarith)) (inv_nonneg.mpr hw.le)
      _ = (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + w⁻¹ * B := by rw [div_eq_mul_inv]; ring
      _ ≤ (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + 1 * B := by gcongr
      _ = (1 / 4 : ℝ) * (r / w) * ‖a‖ ^ 2 + B := by ring
  have hexp : -w⁻¹ * (r * ‖a‖ ^ 2 - ‖S‖ ^ 2 +
      (inner ℂ a (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
        momentGamma d j k (microP d v))).re - (inner ℂ a (Complex.I * S)).re) =
      -(r / w) * ‖a‖ ^ 2 + w⁻¹ * ‖S‖ ^ 2 +
      (-w⁻¹ * (inner ℂ a (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
        momentGamma d j k (microP d v))).re) + w⁻¹ * (inner ℂ a (Complex.I * S)).re := by
    rw [div_eq_mul_inv]; ring
  linarith

/-- Differential inequality for `hypocoerciveEnergy` at coupling weight `kawashimaWeight d κ`
and decay rate `kawashimaDecayRate d κ`. -/
theorem kawashima_hypocoerciveEnergy_deriv_le {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u : ℝ → Lp ℂ 2 μ[d]) (D rhs : ℝ → ℝ) (t : ℝ)
    (hu_norm : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (D t) t)
    (hD : D t + κ * ‖microP0 d (u t)‖ ^ 2 ≤ rhs t)
    (ha : HasDerivAt (fun s ↦ macroA d (u s))
      (-Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)) t)
    (hb : ∀ j : Fin d, HasDerivAt (fun s ↦ macroB d j (u s))
      (-Complex.I * (ξ j : ℂ) * macroA d (u t) -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t)) t) :
    ∃ E' : ℝ, HasDerivAt (fun s ↦ hypocoerciveEnergy ξ (kawashimaWeight d κ) (u s)) E' t ∧
      E' + kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) *
          hypocoerciveEnergy ξ (kawashimaWeight d κ) (u t) ≤ rhs t := by
  set τ₁ := kawashimaWeight d κ
  set r := ∑ i : Fin d, (ξ i) ^ 2
  set w := 1 + r
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw : 0 < w := by dsimp only [w]; linarith
  have hrw_le : r / w ≤ 1 := (div_le_one hw).mpr (by dsimp only [w]; linarith)
  have hτ0 : 0 < τ₁ := kawashimaWeight_pos d hκ
  have hτ1 : τ₁ ≤ 1 := kawashimaWeight_le_one d κ
  have hK := hasDerivAt_kawashimaFunctional ξ u t ha hb
  set K' : ℝ := -w⁻¹ * (r * ‖macroA d (u t)‖ ^ 2 -
    ‖∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)‖ ^ 2 +
    (inner ℂ (macroA d (u t)) (∑ j : Fin d, ∑ k : Fin d, (ξ j : ℂ) * (ξ k : ℂ) *
      momentGamma d j k (microP d (u t)))).re -
    (inner ℂ (macroA d (u t)) (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t))).re)
  refine ⟨D t + τ₁ * K', ?_, ?_⟩
  · rw [show (fun s ↦ hypocoerciveEnergy ξ τ₁ (u s)) =
      fun s ↦ ‖u s‖ ^ 2 + τ₁ * kawashimaFunctional ξ (u s) from
      funext fun s ↦ hypocoerciveEnergy_def ξ τ₁ (u s)]
    exact hu_norm.add (hK.const_mul τ₁)
  · have hK'_le := kawashima_cross_deriv_le ξ (u t)
    have h4 : 4 * (1 + (d : ℝ) ^ 2) * τ₁ ≤ κ :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < 4 * (1 + (d : ℝ) ^ 2))).mp
        (by dsimp only [τ₁]; rw [kawashimaWeight_def]; exact min_le_right _ _)
    have hτ_rw : (τ₁ / 2) * (r / w) ≤ τ₁ / 2 :=
      mul_le_of_le_one_right (by positivity) hrw_le
    have hcoeff_B : (τ₁ / 2) * (r / w) ≤ κ - 2 * τ₁ := by
      have h1 : 4 * τ₁ ≤ κ := by nlinarith [sq_nonneg (d : ℝ)]
      linarith
    have hcoeff_M : (τ₁ / 2) * (r / w) ≤ κ - 2 * (d : ℝ) ^ 2 * τ₁ := by
      have h1 : 4 * (d : ℝ) ^ 2 * τ₁ + 4 * τ₁ ≤ κ := by linarith
      have h2 : 0 ≤ (d : ℝ) ^ 2 * τ₁ := by positivity
      linarith
    have hB_nn : 0 ≤ ∑ i : Fin d, ‖macroB d i (u t)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hD' : D t + κ * ((∑ i : Fin d, ‖macroB d i (u t)‖ ^ 2) + ‖microP d (u t)‖ ^ 2) ≤
        rhs t := by
      rwa [norm_sq_microP0] at hD
    have hpyth := norm_sq_eq_macro_add_micro d (u t)
    have h1 := mul_le_mul_of_nonneg_left hK'_le hτ0.le
    have h2 := mul_le_mul_of_nonneg_right hcoeff_B hB_nn
    have h3 := mul_le_mul_of_nonneg_right hcoeff_M (sq_nonneg ‖microP d (u t)‖)
    have hE'_norm : D t + τ₁ * K' + (τ₁ / 2) * (r / w) * ‖u t‖ ^ 2 ≤ rhs t := by
      rw [hpyth]; linarith
    have hmin : (1 / 2 : ℝ) * min 1 r ≤ r / w := by
      rw [le_div_iff₀ hw]
      by_cases hle : r ≤ 1
      · rw [min_eq_right hle]; dsimp only [w]; nlinarith
      · rw [min_eq_left (le_of_not_ge hle)]; dsimp only [w]; nlinarith
    have hEb := hypocoerciveEnergy_bounds ξ hτ0 hτ1 (u t)
    have hdecay : kawashimaDecayRate d κ * min 1 r * hypocoerciveEnergy ξ τ₁ (u t) ≤
        (τ₁ / 2) * (r / w) * ‖u t‖ ^ 2 := by
      rw [kawashimaDecayRate_def]
      have hm0 : 0 ≤ min 1 r := le_min zero_le_one hr
      calc (τ₁ / 6) * min 1 r * hypocoerciveEnergy ξ τ₁ (u t)
          ≤ (τ₁ / 6) * min 1 r * ((3 / 2 : ℝ) * ‖u t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hEb.2 (by positivity)
        _ = (τ₁ / 2) * ((1 / 2 : ℝ) * min 1 r) * ‖u t‖ ^ 2 := by ring
        _ ≤ (τ₁ / 2) * (r / w) * ‖u t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmin (by positivity)) (sq_nonneg ‖u t‖)
    linarith

/-- Kawashima Grönwall energy estimate (sharp constants `3` and `2`, no sign restriction on
`rhs`): for all $t \ge 0$,
$\|u(t)\|^2 \le 3 e^{-\lambda_2 \min(1, |\xi|^2) t} \|u(0)\|^2 +
2 \int_0^t e^{-\lambda_2 \min(1, |\xi|^2) (t - \tau)} \mathrm{rhs}(\tau)\,d\tau$. -/
theorem kawashima_gronwall_sq_le {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u : ℝ → Lp ℂ 2 μ[d]) (D rhs : ℝ → ℝ) (hrhs : Continuous rhs)
    (hu_norm : ∀ t, HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (D t) t)
    (hD : ∀ t, D t + κ * ‖microP0 d (u t)‖ ^ 2 ≤ rhs t)
    (ha : ∀ t, HasDerivAt (fun s ↦ macroA d (u s))
      (-Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)) t)
    (hb : ∀ t (j : Fin d), HasDerivAt (fun s ↦ macroB d j (u s))
      (-Complex.I * (ξ j : ℂ) * macroA d (u t) -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ^ 2 ≤
      3 * Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..t,
        Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * (t - τ)) * rhs τ := by
  set τ₁ := kawashimaWeight d κ
  set μ0 := kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2)
  set E : ℝ → ℝ := fun s ↦ hypocoerciveEnergy ξ τ₁ (u s)
  let F : ℝ → ℝ := fun s ↦ Real.exp (μ0 * s) * E s -
    ∫ τ in (0 : ℝ)..s, Real.exp (μ0 * τ) * rhs τ
  have hcont : Continuous fun τ : ℝ ↦ Real.exp (μ0 * τ) * rhs τ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hrhs
  have hF_deriv : ∀ s : ℝ, ∃ F' : ℝ, HasDerivAt F F' s ∧ F' ≤ 0 := fun s ↦ by
    obtain ⟨E', hE', hE'le⟩ :=
      kawashima_hypocoerciveEnergy_deriv_le ξ hκ u D rhs s (hu_norm s) (hD s) (ha s) (hb s)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (μ0 * x)) (Real.exp (μ0 * s) * μ0) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul μ0).exp
    have hint : HasDerivAt (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, Real.exp (μ0 * τ) * rhs τ)
        (Real.exp (μ0 * s) * rhs s) s :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    refine ⟨Real.exp (μ0 * s) * μ0 * E s + Real.exp (μ0 * s) * E' - Real.exp (μ0 * s) * rhs s,
      (hexp.mul hE').sub hint, ?_⟩
    rw [show Real.exp (μ0 * s) * μ0 * E s + Real.exp (μ0 * s) * E' - Real.exp (μ0 * s) * rhs s =
      Real.exp (μ0 * s) * (E' + μ0 * E s - rhs s) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hFt : F t ≤ E 0 := by
    have hanti : Antitone F :=
      antitone_of_deriv_nonpos (fun s ↦ (hF_deriv s).choose_spec.1.differentiableAt) fun s ↦ by
        obtain ⟨F', hF', hle⟩ := hF_deriv s; rwa [hF'.deriv]
    simpa [F] using hanti ht
  have hEt : E t ≤ Real.exp (-μ0 * t) * E 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp (-μ0 * (t - τ)) * rhs τ := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hFt) (Real.exp_pos (-μ0 * t)).le
    rw [show Real.exp (-μ0 * t) * (Real.exp (μ0 * t) * E t) = E t by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul],
      mul_add, ← intervalIntegral.integral_const_mul] at hmul
    rwa [show (fun τ : ℝ ↦ Real.exp (-μ0 * t) * (Real.exp (μ0 * τ) * rhs τ)) =
      fun τ ↦ Real.exp (-μ0 * (t - τ)) * rhs τ from funext fun τ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring] at hmul
  have hτ0 := kawashimaWeight_pos d hκ
  have hτ1 := kawashimaWeight_le_one d κ
  have hEt_b := hypocoerciveEnergy_bounds ξ hτ0 hτ1 (u t)
  have hE0_b := hypocoerciveEnergy_bounds ξ hτ0 hτ1 (u 0)
  rw [show -μ0 * t = -kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t by
        dsimp only [μ0]; ring,
      show (fun τ : ℝ ↦ Real.exp (-μ0 * (t - τ)) * rhs τ) =
        fun τ ↦ Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * (t - τ)) *
          rhs τ from funext fun τ ↦ by dsimp only [μ0]; congr 2; ring] at hEt
  nlinarith [hEt_b.1, hE0_b.2, Real.exp_pos (-kawashimaDecayRate d κ *
    min 1 (∑ i : Fin d, (ξ i) ^ 2) * t)]

/-- Single-constant Kawashima Grönwall estimate when $\mathrm{rhs} \ge 0$ (`C = 3`). -/
theorem kawashima_gronwall_sq_le_of_nonneg {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u : ℝ → Lp ℂ 2 μ[d]) (D rhs : ℝ → ℝ) (hrhs : Continuous rhs) (hrhs_nn : ∀ τ, 0 ≤ rhs τ)
    (hu_norm : ∀ t, HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (D t) t)
    (hD : ∀ t, D t + κ * ‖microP0 d (u t)‖ ^ 2 ≤ rhs t)
    (ha : ∀ t, HasDerivAt (fun s ↦ macroA d (u s))
      (-Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)) t)
    (hb : ∀ t (j : Fin d), HasDerivAt (fun s ↦ macroB d j (u s))
      (-Complex.I * (ξ j : ℂ) * macroA d (u t) -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ^ 2 ≤
      3 * Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ ^ 2 +
      3 * ∫ τ in (0 : ℝ)..t,
        Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * (t - τ)) * rhs τ := by
  have hbase := kawashima_gronwall_sq_le ξ hκ u D rhs hrhs hu_norm hD ha hb ht
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t,
      Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * (t - τ)) * rhs τ :=
    intervalIntegral.integral_nonneg ht fun τ _ ↦ mul_nonneg (Real.exp_pos _).le (hrhs_nn τ)
  linarith

/-- Homogeneous Kawashima exponential decay (`rhs = 0`):
$\|u(t)\| \le \sqrt{3}\,e^{-(\lambda_2 / 2)\min(1, |\xi|^2) t}\,\|u(0)\|$. -/
theorem kawashima_homogeneous_decay {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u : ℝ → Lp ℂ 2 μ[d]) (D : ℝ → ℝ)
    (hu_norm : ∀ t, HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (D t) t)
    (hD : ∀ t, D t + κ * ‖microP0 d (u t)‖ ^ 2 ≤ 0)
    (ha : ∀ t, HasDerivAt (fun s ↦ macroA d (u s))
      (-Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)) t)
    (hb : ∀ t (j : Fin d), HasDerivAt (fun s ↦ macroB d j (u s))
      (-Complex.I * (ξ j : ℂ) * macroA d (u t) -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ Real.sqrt 3 *
      Real.exp (-(kawashimaDecayRate d κ / 2) * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ := by
  have hsq := kawashima_gronwall_sq_le ξ hκ u D (fun _ ↦ 0) continuous_const hu_norm hD ha hb ht
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hsq
  have hrhs_sq : (Real.sqrt 3 *
      Real.exp (-(kawashimaDecayRate d κ / 2) * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖) ^ 2 =
      3 * Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq (Real.exp _), ← Real.exp_add]
    congr 2; congr 1; ring
  rw [← hrhs_sq] at hsq; exact le_of_sq_le_sq hsq (by positivity)

/-- $C^1$ Hilbert-space curve specialization of `kawashima_gronwall_sq_le`. -/
theorem kawashima_gronwall_sq_le_of_hasDerivAt {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u u' : ℝ → Lp ℂ 2 μ[d]) (rhs : ℝ → ℝ) (hrhs : Continuous rhs)
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hdiss : ∀ t, 2 * (inner ℂ (u t) (u' t)).re + κ * ‖microP0 d (u t)‖ ^ 2 ≤ rhs t)
    (ha : ∀ t, macroA d (u' t) + Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t) = 0)
    (hb : ∀ t (j : Fin d), macroB d j (u' t) + Complex.I * (ξ j : ℂ) * macroA d (u t) +
      Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) +
      macroB d j (u t) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ^ 2 ≤
      3 * Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..t,
        Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * (t - τ)) * rhs τ := by
  have hu_norm : ∀ s, HasDerivAt (fun r ↦ ‖u r‖ ^ 2) (2 * (inner ℂ (u s) (u' s)).re) s := fun s ↦ by
    have h := @HasDerivAt.norm_sq (Lp ℂ 2 μ[d]) _ InnerProductSpace.complexToReal u (u' s) s (hu s)
    exact h
  have ha' : ∀ s, HasDerivAt (fun r ↦ macroA d (u r))
      (-Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u s)) s := fun s ↦ by
    have heq : macroA d (u' s) = -Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u s) := by
      linear_combination ha s
    have h := (((macroA d).restrictScalars ℝ).hasFDerivAt (x := u s)).comp_hasDerivAt s (hu s)
    exact heq ▸ h
  have hb' : ∀ s (j : Fin d), HasDerivAt (fun r ↦ macroB d j (u r))
      (-Complex.I * (ξ j : ℂ) * macroA d (u s) -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u s)) -
        macroB d j (u s)) s := fun s j ↦ by
    have heq : macroB d j (u' s) = -Complex.I * (ξ j : ℂ) * macroA d (u s) -
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u s)) -
        macroB d j (u s) := by linear_combination hb s j
    have h := (((macroB d j).restrictScalars ℝ).hasFDerivAt (x := u s)).comp_hasDerivAt s (hu s)
    exact heq ▸ h
  exact kawashima_gronwall_sq_le ξ hκ u (fun s ↦ 2 * (inner ℂ (u s) (u' s)).re) rhs hrhs
    hu_norm hdiss ha' hb' ht

/-! ### Adjoint operator $\mathcal{B}^* = v \cdot \nabla_x + \mathcal{L}$ via $\xi \mapsto -\xi$ -/

/-- Adjoint Kawashima Grönwall energy estimate for $\mathcal{B}^* = v \cdot \nabla_x + \mathcal{L}$
(where Fourier transport carries $+i(v \cdot \xi)$ in place of $-i(v \cdot \xi)$), obtained directly
from `kawashima_gronwall_sq_le` under frequency reversal $\xi \mapsto -\xi$. -/
theorem kawashima_adjoint_gronwall_sq_le {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u : ℝ → Lp ℂ 2 μ[d]) (D rhs : ℝ → ℝ) (hrhs : Continuous rhs)
    (hu_norm : ∀ t, HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (D t) t)
    (hD : ∀ t, D t + κ * ‖microP0 d (u t)‖ ^ 2 ≤ rhs t)
    (ha : ∀ t, HasDerivAt (fun s ↦ macroA d (u s))
      (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)) t)
    (hb : ∀ t (j : Fin d), HasDerivAt (fun s ↦ macroB d j (u s))
      (Complex.I * (ξ j : ℂ) * macroA d (u t) +
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ^ 2 ≤
      3 * Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..t,
        Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * (t - τ)) * rhs τ := by
  have ha' : ∀ s, HasDerivAt (fun r ↦ macroA d (u r))
      (-Complex.I * ∑ i : Fin d, (((-ξ) i : ℝ) : ℂ) * macroB d i (u s)) s := fun s ↦ by
    simpa [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using ha s
  have hb' : ∀ s (j : Fin d), HasDerivAt (fun r ↦ macroB d j (u r))
      (-Complex.I * (((-ξ) j : ℝ) : ℂ) * macroA d (u s) -
        Complex.I * ∑ k : Fin d, (((-ξ) k : ℝ) : ℂ) * momentGamma d j k (microP d (u s)) -
        macroB d j (u s)) s := fun s j ↦ by
    simpa [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] using hb s j
  have h := kawashima_gronwall_sq_le (-ξ) hκ u D rhs hrhs hu_norm hD ha' hb' ht
  simpa [Pi.neg_apply, neg_sq] using h

/-- Homogeneous exponential decay for the adjoint evolution
$\partial_t u = \mathcal{B}^* u = (v \cdot \nabla_x + \mathcal{L}) u$ at Fourier mode $\xi$,
with the identical decay rate $\lambda_2(d, \kappa)\min(1, |\xi|^2)$. -/
theorem kawashima_adjoint_homogeneous_decay {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u : ℝ → Lp ℂ 2 μ[d]) (D : ℝ → ℝ)
    (hu_norm : ∀ t, HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (D t) t)
    (hD : ∀ t, D t + κ * ‖microP0 d (u t)‖ ^ 2 ≤ 0)
    (ha : ∀ t, HasDerivAt (fun s ↦ macroA d (u s))
      (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t)) t)
    (hb : ∀ t (j : Fin d), HasDerivAt (fun s ↦ macroB d j (u s))
      (Complex.I * (ξ j : ℂ) * macroA d (u t) +
        Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) -
        macroB d j (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ Real.sqrt 3 *
      Real.exp (-(kawashimaDecayRate d κ / 2) * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ := by
  have ha' : ∀ s, HasDerivAt (fun r ↦ macroA d (u r))
      (-Complex.I * ∑ i : Fin d, (((-ξ) i : ℝ) : ℂ) * macroB d i (u s)) s := fun s ↦ by
    simpa [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using ha s
  have hb' : ∀ s (j : Fin d), HasDerivAt (fun r ↦ macroB d j (u r))
      (-Complex.I * (((-ξ) j : ℝ) : ℂ) * macroA d (u s) -
        Complex.I * ∑ k : Fin d, (((-ξ) k : ℝ) : ℂ) * momentGamma d j k (microP d (u s)) -
        macroB d j (u s)) s := fun s j ↦ by
    simpa [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] using hb s j
  have h := kawashima_homogeneous_decay (-ξ) hκ u D hu_norm hD ha' hb' ht
  simpa [Pi.neg_apply, neg_sq] using h

/-- $C^1$ Hilbert-space curve specialization of `kawashima_adjoint_gronwall_sq_le` for
$\mathcal{B}^* = v \cdot \nabla_x + \mathcal{L}$. -/
theorem kawashima_adjoint_gronwall_sq_le_of_hasDerivAt {d : ℕ} (ξ : Fin d → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (u u' : ℝ → Lp ℂ 2 μ[d]) (rhs : ℝ → ℝ) (hrhs : Continuous rhs)
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hdiss : ∀ t, 2 * (inner ℂ (u t) (u' t)).re + κ * ‖microP0 d (u t)‖ ^ 2 ≤ rhs t)
    (ha : ∀ t, macroA d (u' t) - Complex.I * ∑ i : Fin d, (ξ i : ℂ) * macroB d i (u t) = 0)
    (hb : ∀ t (j : Fin d), macroB d j (u' t) - Complex.I * (ξ j : ℂ) * macroA d (u t) -
      Complex.I * ∑ k : Fin d, (ξ k : ℂ) * momentGamma d j k (microP d (u t)) +
      macroB d j (u t) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ^ 2 ≤
      3 * Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * t) * ‖u 0‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..t,
        Real.exp (-kawashimaDecayRate d κ * min 1 (∑ i : Fin d, (ξ i) ^ 2) * (t - τ)) * rhs τ := by
  have ha' : ∀ s, macroA d (u' s) +
      Complex.I * ∑ i : Fin d, (((-ξ) i : ℝ) : ℂ) * macroB d i (u s) = 0 := fun s ↦ by
    simpa [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg] using ha s
  have hb' : ∀ s (j : Fin d), macroB d j (u' s) +
      Complex.I * (((-ξ) j : ℝ) : ℂ) * macroA d (u s) +
      Complex.I * ∑ k : Fin d, (((-ξ) k : ℝ) : ℂ) * momentGamma d j k (microP d (u s)) +
      macroB d j (u s) = 0 := fun s j ↦ by
    simpa [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg] using hb s j
  have h := kawashima_gronwall_sq_le_of_hasDerivAt (-ξ) hκ u u' rhs hrhs hu hdiss ha' hb' ht
  simpa [Pi.neg_apply, neg_sq] using h

end Kawashima

/-! ### Non-vacuity and sharpness witnesses in dimension $d = 3$ -/

section HypocoercivityWitnesses

/-- Sharpness witness for `momentGamma` in $d = 3$: `Pi.single 0 2` saturates
$\|\Gamma_{00}(f)\| = \sqrt{2}\,\|(I - P) f\|$ while `Pi.single 0 1` lies in
$\mathrm{ker}\,\Gamma_{00}$. -/
theorem kfp_witness_dim3_momentGamma :
    ‖momentGamma 3 0 0 (kfpHermiteBasis 3 (Pi.single 0 2))‖ =
      Real.sqrt 2 * ‖microP 3 (kfpHermiteBasis 3 (Pi.single 0 2))‖ ∧
      momentGamma 3 0 0 (kfpHermiteBasis 3 (Pi.single 0 1)) = 0 := by
  have hmic2 : microP 3 (kfpHermiteBasis 3 (Pi.single 0 2)) =
      kfpHermiteBasis 3 (Pi.single 0 2) := by
    apply (kfpHermiteBasis 3).repr.injective; ext k
    rw [repr_microP, (kfpHermiteBasis 3).repr_self, lp.single_apply]
    split_ifs with h2
    · rfl
    · have hk : k ≠ Pi.single 0 2 := by rintro rfl; simp at h2
      simp [hk]
  have hproj1 : projP 3 (kfpHermiteBasis 3 (Pi.single 0 1)) =
      kfpHermiteBasis 3 (Pi.single 0 1) := by
    apply (kfpHermiteBasis 3).repr.injective; ext k
    rw [repr_projP, (kfpHermiteBasis 3).repr_self, lp.single_apply]
    split_ifs with h1
    · rfl
    · have hk : k ≠ Pi.single 0 1 := by rintro rfl; simp at h1
      simp [hk]
  refine ⟨?_, ?_⟩
  · rw [hmic2, momentGamma_def]
    simp only [↓reduceIte, smul_apply, innerSL_apply_apply,
      inner_self_eq_norm_sq_to_K, (kfpHermiteBasis 3).orthonormal.norm_eq_one _,
      RCLike.ofReal_one, one_pow, smul_eq_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  · rw [← hproj1, momentGamma_projP]

/-- Non-vacuity witness for `kawashimaFunctional` and `hypocoerciveEnergy` in $d = 3$:
for $\xi = e_0$, the superposed state $u = \phi_0 + i \phi_{e_0}$ has nonzero Kawashima functional
$K_\xi(u) = 1/2$ and strictly positive decay rate $\lambda_2(3, 1) > 0$. -/
theorem kfp_witness_dim3_kawashima :
    let ξ : Fin 3 → ℝ := Pi.single 0 1
    let u : Lp ℂ 2 μ[3] := kfpHermiteBasis 3 0 + Complex.I • kfpHermiteBasis 3 (Pi.single 0 1)
    kawashimaFunctional ξ u = 1 / 2 ∧
      kawashimaFunctional (-ξ) u = -(1 / 2) ∧
      0 < kawashimaDecayRate 3 1 := by
  intro ξ u
  have ha : macroA 3 u = 1 := by
    rw [macroA_eq_repr, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, (kfpHermiteBasis 3).repr_self, (kfpHermiteBasis 3).repr_self,
      lp.single_apply_self, lp.single_apply,
      Pi.single_eq_of_ne (show (0 : Fin 3 → ℕ) ≠ Pi.single 0 1 by
        intro h; have := congrFun h 0; simp at this)]
    simp
  have hb0 : macroB 3 0 u = Complex.I := by
    rw [macroB_eq_repr, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, (kfpHermiteBasis 3).repr_self, (kfpHermiteBasis 3).repr_self,
      lp.single_apply_self, lp.single_apply,
      Pi.single_eq_of_ne (show (Pi.single 0 1 : Fin 3 → ℕ) ≠ 0 by
        intro h; have := congrFun h 0; simp at this)]
    simp
  have hsum_sq : ∑ i : Fin 3, (ξ i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [ξ, hj])
      (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    simp [ξ]
  have hsum_b : ∑ i : Fin 3, (ξ i : ℂ) * macroB 3 i u = Complex.I := by
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [ξ, hj])
      (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    simp [ξ, hb0]
  have hK : kawashimaFunctional ξ u = 1 / 2 := by
    rw [kawashimaFunctional_def, hsum_sq, ha, hsum_b, Complex.I_mul_I, RCLike.inner_apply,
      map_one, mul_one, Complex.neg_re, Complex.one_re]
    norm_num
  refine ⟨hK, ?_, kawashimaDecayRate_pos 3 one_pos⟩
  rw [kawashimaFunctional_neg, hK]

end HypocoercivityWitnesses

end TauCeti.PDE
