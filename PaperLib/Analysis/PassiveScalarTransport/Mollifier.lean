module

public import PaperLib.Analysis.PassiveScalarTransport.Operators
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trigonometric Periodic Mollifiers and Spatial Mollification on the Unit Flat Torus

Chart-free smooth periodic mollifier `periodicMollifier` and spatial mollification `periodicMollify`
on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (`UnitAddTorus (Fin d)`), together with
differentiation under the integral sign, weak-gradient commutation, Young $L^1$/$L^2$/$L^\infty$
contractivity, and $L^2(\mathbb{T}^d)$ approximation of the identity.

## Main declarations

- `UnitAddTorus.torusTrigEnergy`, `UnitAddTorus.rawPeriodicMollifier`,
  `UnitAddTorus.periodicMollifier`: chart-free $C^\infty$ even nonnegative probability mollifier on
  `UnitAddTorus (Fin d)` supported in `{z | dist z 0 < δ}`.
- `UnitAddTorus.periodicMollify`, `UnitAddTorus.isSmoothTorus_periodicMollify`,
  `UnitAddTorus.coordPartialDeriv_periodicMollify`,
  `UnitAddTorus.coordPartialDeriv_coordPartialDeriv_periodicMollify`,
  `UnitAddTorus.laplacian_periodicMollifier_sub`,
  `UnitAddTorus.laplacian_periodicMollify_eq_integral`,
  `UnitAddTorus.coordPartialDeriv_periodicMollify_eq_of_ibp`:
  periodic spatial mollification, smoothness for $L^1$ inputs, first- and second-order
  differentiation under the integral sign, Laplacian kernel symmetry, and commutation with weak
  derivatives.
- `UnitAddTorus.abs_periodicMollify_le_of_ae_bound`, `UnitAddTorus.integral_abs_periodicMollify_le`,
  `UnitAddTorus.l2NormSq_periodicMollify_le`,
  `UnitAddTorus.tendsto_l2NormSq_periodicMollify_sub_zero`,
  `UnitAddTorus.tendsto_spacetime_l2_periodicMollify_sub_zero`: Young $L^\infty$/$L^1$/$L^2$ bounds
  and spatial/spacetime $L^2$ approximation of the identity as $\delta \to 0^+$.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace UnitAddTorus

variable {d : ℕ}

private lemma integrable_of_continuous_moll {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Trigonometric quadratic distance proxy and smooth periodic mollifier -/

/-- Periodic trigonometric quadratic proxy $q_d(z) = \sum_{i=0}^{d-1} (1 - \cos(2\pi z_i))$ on
`UnitAddTorus (Fin d)`. -/
noncomputable def torusTrigEnergy (z : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, (1 - cosMode i z)

lemma torusTrigEnergy_def (z : UnitAddTorus (Fin d)) :
    torusTrigEnergy z = ∑ i : Fin d, (1 - cosMode i z) := rfl

@[simp] lemma torusTrigEnergy_zero : torusTrigEnergy (0 : UnitAddTorus (Fin d)) = 0 := by
  simp [torusTrigEnergy_def]

@[simp] lemma torusTrigEnergy_neg (z : UnitAddTorus (Fin d)) :
    torusTrigEnergy (-z) = torusTrigEnergy z := by
  simp [torusTrigEnergy_def]

lemma torusTrigEnergy_nonneg (z : UnitAddTorus (Fin d)) : 0 ≤ torusTrigEnergy z :=
  Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr ((le_abs_self _).trans (abs_cosMode_le_one i z))

lemma isSmoothTorus_torusTrigEnergy (n : WithTop ℕ∞) : IsSmoothTorus n (@torusTrigEnergy d) := by
  rw [isSmoothTorus_iff, show (@torusTrigEnergy d) ∘ mk =
      fun y : Fin d → ℝ ↦ ∑ i : Fin d, (1 - (cosMode i ∘ mk) y) from
    funext fun y ↦ torusTrigEnergy_def (mk y)]
  exact ContDiff.sum fun i _ ↦ contDiff_const.sub (isSmoothTorus_cosMode n i)

/-- Jordan's inequality on `UnitAddCircle`: $8 \, \mathrm{dist}(w, 0)^2 \le 1 - \cos(2\pi w)$ for
every $w \in \mathbb{R}/\mathbb{Z}$. -/
private lemma eight_mul_norm_sq_le_one_sub_cos (w : UnitAddCircle) :
    8 * ‖w‖ ^ 2 ≤ 1 - (fourier (T := (1 : ℝ)) 1 w).re := by
  let s : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) w : ℝ)
  have hs_mem : s ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := (AddCircle.equivIoc 1 (-1 / 2) w).2
  have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
  have hs_coe : (s : UnitAddCircle) = w := AddCircle.coe_equivIoc
  have hnorm : ‖w‖ = |s| := by
    rw [← hs_coe]
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hs_abs)
  have hre : (fourier (T := (1 : ℝ)) 1 w).re = Real.cos (2 * Real.pi * s) := by
    rw [← hs_coe, fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑s / ↑(1 : ℝ) =
        ↑(2 * Real.pi * s) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have htrig : 1 - Real.cos (2 * Real.pi * s) = 2 * Real.sin (Real.pi * |s|) ^ 2 := by
    have hcos_abs : Real.cos (2 * Real.pi * s) = Real.cos (2 * (Real.pi * |s|)) := by
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0]; ring_nf
      · rw [abs_of_neg hs0, show 2 * (Real.pi * -s) = -(2 * Real.pi * s) by ring, Real.cos_neg]
    rw [hcos_abs, Real.cos_two_mul']
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * |s|)
    linarith
  have hjordan : 2 * |s| ≤ Real.sin (Real.pi * |s|) := by
    have h0 : 0 ≤ Real.pi * |s| := mul_nonneg Real.pi_pos.le (abs_nonneg s)
    have h1 : Real.pi * |s| ≤ Real.pi / 2 := by
      nlinarith [Real.pi_pos, hs_abs]
    have hm := Real.mul_le_sin h0 h1
    have hsimpl : 2 / Real.pi * (Real.pi * |s|) = 2 * |s| := by
      field_simp [Real.pi_ne_zero]
    rwa [hsimpl] at hm
  rw [hnorm, hre, htrig]
  nlinarith [abs_nonneg s]

/-- Global lower bound $8 \, \mathrm{dist}(z, 0)^2 \le q_d(z)$ on `UnitAddTorus (Fin d)`. -/
lemma eight_mul_dist_sq_le_torusTrigEnergy (z : UnitAddTorus (Fin d)) :
    8 * dist z 0 ^ 2 ≤ torusTrigEnergy z := by
  rw [dist_zero_right]
  by_cases hd : d = 0
  · subst hd
    have hz : z = 0 := Subsingleton.elim z 0
    rw [hz, norm_zero]; simp [torusTrigEnergy]
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin d ↦ ‖z i‖₊)
    have hnorm : ‖z‖ = ‖z i₀‖ := by
      rw [Pi.norm_def]
      exact congrArg NNReal.toReal hi₀
    have hterm : 1 - cosMode i₀ z ≤ torusTrigEnergy z := by
      rw [torusTrigEnergy_def]
      exact Finset.single_le_sum
        (fun i _ ↦ sub_nonneg.mpr ((le_abs_self _).trans (abs_cosMode_le_one i z)))
        (Finset.mem_univ i₀)
    rw [hnorm]
    exact (eight_mul_norm_sq_le_one_sub_cos (z i₀)).trans hterm

/-- Unnormalized smooth periodic bump $\widetilde{K}_\delta(z) =
\mathrm{smoothTransition}(1 - q_d(z) / (8 \delta^2))$. -/
noncomputable def rawPeriodicMollifier (δ : ℝ) (z : UnitAddTorus (Fin d)) : ℝ :=
  Real.smoothTransition (1 - torusTrigEnergy z / (8 * δ ^ 2))

lemma rawPeriodicMollifier_def (δ : ℝ) (z : UnitAddTorus (Fin d)) :
    rawPeriodicMollifier δ z = Real.smoothTransition (1 - torusTrigEnergy z / (8 * δ ^ 2)) := rfl

lemma isSmoothTorus_rawPeriodicMollifier (δ : ℝ) :
    IsSmoothTorus (⊤ : ℕ∞) (@rawPeriodicMollifier d δ) := by
  rw [isSmoothTorus_iff, show (@rawPeriodicMollifier d δ) ∘ mk =
      fun y : Fin d → ℝ ↦
        Real.smoothTransition (1 - (torusTrigEnergy ∘ mk) y / (8 * δ ^ 2)) from
    funext fun y ↦ rawPeriodicMollifier_def δ (mk y)]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((isSmoothTorus_torusTrigEnergy (⊤ : ℕ∞)).div_const (8 * δ ^ 2)))

lemma rawPeriodicMollifier_nonneg (δ : ℝ) (z : UnitAddTorus (Fin d)) :
    0 ≤ rawPeriodicMollifier δ z :=
  Real.smoothTransition.nonneg _

@[simp] lemma rawPeriodicMollifier_zero (δ : ℝ) :
    rawPeriodicMollifier δ (0 : UnitAddTorus (Fin d)) = 1 := by
  simp [rawPeriodicMollifier_def]

@[simp] lemma rawPeriodicMollifier_neg (δ : ℝ) (z : UnitAddTorus (Fin d)) :
    rawPeriodicMollifier δ (-z) = rawPeriodicMollifier δ z := by
  simp [rawPeriodicMollifier_def]

lemma rawPeriodicMollifier_eq_zero_of_le_dist {δ : ℝ} (hδ : 0 < δ) {z : UnitAddTorus (Fin d)}
    (hz : δ ≤ dist z 0) : rawPeriodicMollifier δ z = 0 := by
  rw [rawPeriodicMollifier_def]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 8 * δ ^ 2 ≤ 8 * dist z 0 ^ 2 := by
    nlinarith [dist_nonneg (x := z) (y := (0 : UnitAddTorus (Fin d)))]
  have h2 : 8 * δ ^ 2 ≤ torusTrigEnergy z := h1.trans (eight_mul_dist_sq_le_torusTrigEnergy z)
  have hpos : 0 < 8 * δ ^ 2 := by positivity
  have hdiv : 1 ≤ torusTrigEnergy z / (8 * δ ^ 2) := (one_le_div hpos).mpr h2
  linarith

lemma integral_rawPeriodicMollifier_pos (δ : ℝ) :
    0 < ∫ w : UnitAddTorus (Fin d), rawPeriodicMollifier δ w := by
  have hcont := (isSmoothTorus_rawPeriodicMollifier (d := d) δ).continuous
  rw [integral_pos_iff_support_of_nonneg (rawPeriodicMollifier_nonneg δ)
    (integrable_of_continuous_moll hcont)]
  exact hcont.isOpen_support.measure_pos volume ⟨0, by simp⟩

/-- Normalized $C^\infty$ periodic probability mollifier $K_\delta$ on `UnitAddTorus (Fin d)`. -/
noncomputable def periodicMollifier (δ : ℝ) (z : UnitAddTorus (Fin d)) : ℝ :=
  rawPeriodicMollifier δ z / ∫ w : UnitAddTorus (Fin d), rawPeriodicMollifier δ w

lemma periodicMollifier_def (δ : ℝ) (z : UnitAddTorus (Fin d)) :
    periodicMollifier δ z =
      rawPeriodicMollifier δ z / ∫ w : UnitAddTorus (Fin d), rawPeriodicMollifier δ w := rfl

lemma isSmoothTorus_periodicMollifier (δ : ℝ) :
    IsSmoothTorus (⊤ : ℕ∞) (@periodicMollifier d δ) := by
  rw [isSmoothTorus_iff, show (@periodicMollifier d δ) ∘ mk =
      fun y : Fin d → ℝ ↦
        (rawPeriodicMollifier δ ∘ mk) y / ∫ w : UnitAddTorus (Fin d), rawPeriodicMollifier δ w from
    funext fun y ↦ periodicMollifier_def δ (mk y)]
  exact (isSmoothTorus_rawPeriodicMollifier δ).div_const _

lemma periodicMollifier_nonneg (δ : ℝ) (z : UnitAddTorus (Fin d)) :
    0 ≤ periodicMollifier δ z :=
  div_nonneg (rawPeriodicMollifier_nonneg δ z) (integral_rawPeriodicMollifier_pos δ).le

@[simp] lemma periodicMollifier_neg (δ : ℝ) (z : UnitAddTorus (Fin d)) :
    periodicMollifier δ (-z) = periodicMollifier δ z := by
  simp [periodicMollifier_def]

lemma periodicMollifier_sub_comm (δ : ℝ) (x y : UnitAddTorus (Fin d)) :
    periodicMollifier δ (x - y) = periodicMollifier δ (y - x) := by
  rw [← neg_sub y x, periodicMollifier_neg]

lemma periodicMollifier_eq_zero_of_le_dist {δ : ℝ} (hδ : 0 < δ) {z : UnitAddTorus (Fin d)}
    (hz : δ ≤ dist z 0) : periodicMollifier δ z = 0 := by
  simp [periodicMollifier_def, rawPeriodicMollifier_eq_zero_of_le_dist hδ hz]

@[simp] lemma integral_periodicMollifier_eq_one (δ : ℝ) :
    (∫ z : UnitAddTorus (Fin d), periodicMollifier δ z) = 1 := by
  simp only [periodicMollifier_def, div_eq_mul_inv]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ (integral_rawPeriodicMollifier_pos δ).ne'

lemma coordPartialDeriv_even_neg {K : UnitAddTorus (Fin d) → ℝ} (hK : IsSmoothTorus (⊤ : ℕ∞) K)
    (heven : ∀ z, K (-z) = K z) (i : Fin d) (z : UnitAddTorus (Fin d)) :
    coordPartialDeriv i K (-z) = -coordPartialDeriv i K z := by
  have hd1 := (hK.differentiableCoord i (-z)).hasDerivAt
  have hd2 : HasDerivAt (fun s : ℝ ↦ K (coordTranslate z i (-s))) (-coordPartialDeriv i K z) 0 := by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) (0 : ℝ) := hasDerivAt_neg' (0 : ℝ)
    have h0 : HasDerivAt (fun s : ℝ ↦ K (coordTranslate z i s))
        (coordPartialDeriv i K z) (-(0 : ℝ)) := by
      rw [neg_zero]; exact (hK.differentiableCoord i z).hasDerivAt
    simpa [Function.comp_def] using h0.comp (0 : ℝ) hneg
  have heq : (fun s : ℝ ↦ K (coordTranslate (-z) i s)) =
      fun s : ℝ ↦ K (coordTranslate z i (-s)) := by
    ext s
    have hsh : coordTranslate (-z) i s = -(coordTranslate z i (-s)) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [coordTranslate_def, add_comm]
      · simp [coordTranslate_def, Pi.single_eq_of_ne hji]
    rw [hsh, heven]
  have hd1' : HasDerivAt (fun s : ℝ ↦ K (coordTranslate z i (-s)))
      (deriv (fun s : ℝ ↦ K (coordTranslate (-z) i s)) 0) 0 := heq ▸ hd1
  simpa [coordPartialDeriv_def] using hd1'.unique hd2

/-! ### Spatial mollification, smoothness, and weak-gradient commutation -/

private lemma integrable_isSmoothTorus_sub_mul {K f : UnitAddTorus (Fin d) → ℝ}
    (hK : IsSmoothTorus (⊤ : ℕ∞) K) (hf : Integrable f volume) (x : UnitAddTorus (Fin d)) :
    Integrable (fun y ↦ K (x - y) * f y) volume := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  exact (hf.norm.const_mul (max C 0)).mono'
    ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC (x - y) (Set.mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _))

/-- Periodic spatial mollification
$(K_\delta * f)(x) = \int_{\mathbb{T}^d} K_\delta(x - y) f(y)\,dy$. -/
noncomputable def periodicMollify (δ : ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y) * f y

lemma periodicMollify_def (δ : ℝ) (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    periodicMollify δ f x = ∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y) * f y := rfl

lemma periodicMollify_eq_integral_sub_right (δ : ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    periodicMollify δ f x = ∫ z : UnitAddTorus (Fin d), periodicMollifier δ z * f (x - z) := by
  rw [periodicMollify_def]
  have hemb : MeasurableEmbedding (fun z : UnitAddTorus (Fin d) ↦ x - z) := by
    have heq : (fun z : UnitAddTorus (Fin d) ↦ x - z) =
        ((MeasurableEquiv.neg (UnitAddTorus (Fin d))).trans (MeasurableEquiv.addRight x)) := by
      ext z i; simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact ((MeasurableEquiv.neg (UnitAddTorus (Fin d))).trans
      (MeasurableEquiv.addRight x)).measurableEmbedding
  symm
  convert (measurePreserving_sub_left x).integral_comp hemb
    (fun y ↦ periodicMollifier δ (x - y) * f y) using 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [sub_sub_cancel]

lemma periodicMollify_const (δ : ℝ) (c : ℝ) (x : UnitAddTorus (Fin d)) :
    periodicMollify δ (fun _ ↦ c) x = c := by
  rw [periodicMollify_eq_integral_sub_right, integral_mul_const, integral_periodicMollifier_eq_one,
    one_mul]

lemma periodicMollify_add {δ : ℝ} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (x : UnitAddTorus (Fin d)) :
    periodicMollify δ (fun y ↦ f y + g y) x = periodicMollify δ f x + periodicMollify δ g x := by
  simp_rw [periodicMollify_def, mul_add]
  exact integral_add (integrable_isSmoothTorus_sub_mul (isSmoothTorus_periodicMollifier δ) hf x)
    (integrable_isSmoothTorus_sub_mul (isSmoothTorus_periodicMollifier δ) hg x)

lemma periodicMollify_smul (δ c : ℝ) (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    periodicMollify δ (fun y ↦ c * f y) x = c * periodicMollify δ f x := by
  simp_rw [periodicMollify_def, ← mul_assoc, mul_comm (periodicMollifier δ _) c, mul_assoc,
    integral_const_mul]

lemma periodicMollify_sub {δ : ℝ} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (x : UnitAddTorus (Fin d)) :
    periodicMollify δ (fun y ↦ f y - g y) x = periodicMollify δ f x - periodicMollify δ g x := by
  have h := periodicMollify_add (δ := δ) (f := f) (g := fun y ↦ -g y) hf hg.neg x
  have hneg : periodicMollify δ (fun y ↦ -g y) x = -periodicMollify δ g x := by
    simpa using periodicMollify_smul δ (-1) g x
  simpa only [sub_eq_add_neg, hneg] using h

/-- General smooth-kernel convolution operator on `UnitAddTorus (Fin d)`. -/
private noncomputable def kernelConv (K f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∫ w : UnitAddTorus (Fin d), K (x - w) * f w

private lemma fderiv_isSmoothTorus_eq_sum {K : UnitAddTorus (Fin d) → ℝ}
    (hK : IsSmoothTorus (⊤ : ℕ∞) K) (z v : Fin d → ℝ) :
    fderiv ℝ (K ∘ mk) z v = ∑ i : Fin d, v i * coordPartialDeriv i K (mk z) := by
  have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← hK.coordPartialDeriv_mk i z]

private lemma hasFDerivAt_kernelConv_mk {K f : UnitAddTorus (Fin d) → ℝ}
    (hK : IsSmoothTorus (⊤ : ℕ∞) K) (hf : Integrable f volume) (y₀ : Fin d → ℝ) :
    HasFDerivAt (kernelConv K f ∘ mk)
      (∑ i : Fin d, kernelConv (coordPartialDeriv i K) f (mk y₀) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) y₀ := by
  have hbound_i : ∀ i : Fin d, ∃ C : ℝ, ∀ z : UnitAddTorus (Fin d), |coordPartialDeriv i K z| ≤ C :=
    fun i ↦ by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (hK.coordPartialDeriv i).continuous.continuousOn
      exact ⟨C, fun z ↦ by simpa [Real.norm_eq_abs] using hC z (Set.mem_univ z)⟩
  choose Ci hCi using hbound_i
  let Ctot : ℝ := ∑ i : Fin d, max (Ci i) 0
  let F : (Fin d → ℝ) → UnitAddTorus (Fin d) → ℝ := fun y w ↦ K (mk y - w) * f w
  let F' : (Fin d → ℝ) → UnitAddTorus (Fin d) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun y w ↦
    ∑ i : Fin d, (coordPartialDeriv i K (mk y - w) * f w) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hF_meas : ∀ y : Fin d → ℝ, AEStronglyMeasurable (F y) volume := fun y ↦
    ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hF_int : Integrable (F y₀) volume := integrable_isSmoothTorus_sub_mul hK hf (mk y₀)
  have hF'_int_i : ∀ i : Fin d,
      Integrable (fun w ↦ coordPartialDeriv i K (mk y₀ - w) * f w) volume :=
    fun i ↦ integrable_isSmoothTorus_sub_mul (hK.coordPartialDeriv i) hf (mk y₀)
  have hF'_meas : AEStronglyMeasurable (F' y₀) volume :=
    Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun i _ ↦
      (hF'_int_i i).aestronglyMeasurable.smul_const _
  have h_bound : ∀ᵐ w : UnitAddTorus (Fin d) ∂volume, ∀ y ∈ (Set.univ : Set (Fin d → ℝ)),
      ‖F' y w‖ ≤ Ctot * ‖f w‖ := Eventually.of_forall fun w y _ ↦ by
    calc ‖F' y w‖
        ≤ ∑ i : Fin d, ‖(coordPartialDeriv i K (mk y - w) * f w) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, (max (Ci i) 0 * ‖f w‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, norm_mul, Real.norm_eq_abs]
          have hproj_le : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              simpa using norm_le_pi_norm v i
          have h1 : |coordPartialDeriv i K (mk y - w)| * ‖f w‖ ≤ max (Ci i) 0 * ‖f w‖ :=
            mul_le_mul_of_nonneg_right ((hCi i _).trans (le_max_left _ _)) (norm_nonneg _)
          exact (mul_le_of_le_one_right
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hproj_le).trans h1
      _ = Ctot * ‖f w‖ := by rw [Finset.sum_mul]
  have h_diff : ∀ᵐ w : UnitAddTorus (Fin d) ∂volume, ∀ y ∈ (Set.univ : Set (Fin d → ℝ)),
      HasFDerivAt (fun y' ↦ F y' w) (F' y w) y := Eventually.of_forall fun w y _ ↦ by
    obtain ⟨w₀, rfl⟩ := surjective_mk w
    have htr : HasFDerivAt (fun y' : Fin d → ℝ ↦ y' - w₀)
        (ContinuousLinearMap.id ℝ (Fin d → ℝ)) y :=
      (hasFDerivAt_id y).sub_const w₀
    have hK_fd : HasFDerivAt (K ∘ mk) (fderiv ℝ (K ∘ mk) (y - w₀)) (y - w₀) :=
      (hK.differentiable (by simp) (y - w₀)).hasFDerivAt
    have hcomp := (hK_fd.comp y htr).mul_const (f (mk w₀))
    convert hcomp using 1
    · ext y'; simp [F, mk_sub]
    · ext v
      dsimp [F']
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        ContinuousLinearMap.comp_id]
      rw [fderiv_isSmoothTorus_eq_sum hK (y - w₀) v, mk_sub, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hf.norm.const_mul Ctot) h_diff
  have hint_eq : (∫ w : UnitAddTorus (Fin d), F' y₀ w) =
      ∑ i : Fin d, kernelConv (coordPartialDeriv i K) f (mk y₀) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i := by
    rw [show F' y₀ = fun w ↦ ∑ i : Fin d, (coordPartialDeriv i K (mk y₀ - w) * f w) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i from rfl,
      integral_finsetSum Finset.univ fun i _ ↦ (hF'_int_i i).smul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_const, kernelConv]
  rwa [hint_eq] at hmain

private lemma contDiff_nat_kernelConv_mk {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f volume) :
    ∀ (m : ℕ) {K : UnitAddTorus (Fin d) → ℝ}, IsSmoothTorus (⊤ : ℕ∞) K →
      ContDiff ℝ m (kernelConv K f ∘ mk)
  | 0, K, hK =>
      contDiff_zero.mpr
        (continuous_iff_continuousAt.mpr fun y₀ ↦ (hasFDerivAt_kernelConv_mk hK hf y₀).continuousAt)
  | m + 1, K, hK => by
      push_cast
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun y ↦ (hasFDerivAt_kernelConv_mk hK hf y).differentiableAt, by simp, ?_⟩
      have hfderiv : fderiv ℝ (kernelConv K f ∘ mk) =
          fun y : Fin d → ℝ ↦ ∑ i : Fin d, (kernelConv (coordPartialDeriv i K) f ∘ mk) y •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i :=
        funext fun y ↦ (hasFDerivAt_kernelConv_mk hK hf y).fderiv
      rw [hfderiv]
      exact ContDiff.sum fun i _ ↦
        (contDiff_nat_kernelConv_mk hf m (hK.coordPartialDeriv i)).smul contDiff_const

private lemma coordPartialDeriv_kernelConv {K f : UnitAddTorus (Fin d) → ℝ}
    (hK : IsSmoothTorus (⊤ : ℕ∞) K) (hf : Integrable f volume) (i : Fin d)
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (kernelConv K f) x = kernelConv (coordPartialDeriv i K) f x := by
  obtain ⟨y₀, rfl⟩ := surjective_mk x
  have hsmooth : IsSmoothTorus (⊤ : ℕ∞) (kernelConv K f) :=
    isSmoothTorus_iff.mpr (contDiff_infty.mpr fun m ↦ contDiff_nat_kernelConv_mk hf m hK)
  rw [hsmooth.coordPartialDeriv_mk i y₀, (hasFDerivAt_kernelConv_mk hK hf y₀).fderiv]
  simp [Pi.single_apply]

/-- For every `Integrable f volume`, `periodicMollify δ f` belongs to $C^\infty(\mathbb{T}^d)$. -/
theorem isSmoothTorus_periodicMollify (δ : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) :
    IsSmoothTorus (⊤ : ℕ∞) (periodicMollify δ f) := by
  rw [isSmoothTorus_iff]
  change ContDiff ℝ (⊤ : ℕ∞) (kernelConv (periodicMollifier δ) f ∘ mk)
  exact contDiff_infty.mpr fun m ↦
    contDiff_nat_kernelConv_mk hf m (isSmoothTorus_periodicMollifier δ)

/-- Differentiation under the integral sign for `periodicMollify`. -/
theorem coordPartialDeriv_periodicMollify (δ : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (i : Fin d) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (periodicMollify δ f) x =
      ∫ y : UnitAddTorus (Fin d), coordPartialDeriv i (periodicMollifier δ) (x - y) * f y :=
  coordPartialDeriv_kernelConv (isSmoothTorus_periodicMollifier δ) hf i x

/-- Second-order differentiation under the integral sign for `periodicMollify`. -/
theorem coordPartialDeriv_coordPartialDeriv_periodicMollify (δ : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (i j : Fin d) (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (coordPartialDeriv j (periodicMollify δ f)) x =
      ∫ y : UnitAddTorus (Fin d),
        coordPartialDeriv i (coordPartialDeriv j (periodicMollifier δ)) (x - y) * f y := by
  have h1 : coordPartialDeriv j (periodicMollify δ f) =
      kernelConv (coordPartialDeriv j (periodicMollifier δ)) f :=
    funext (coordPartialDeriv_periodicMollify δ hf j)
  rw [h1, coordPartialDeriv_kernelConv
    ((isSmoothTorus_periodicMollifier δ).coordPartialDeriv j) hf i x]
  rfl

private lemma coordPartialDeriv_sub_left {K : UnitAddTorus (Fin d) → ℝ}
    (hK : IsSmoothTorus (⊤ : ℕ∞) K) (i : Fin d) (x y : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun z ↦ K (x - z)) y = -coordPartialDeriv i K (x - y) := by
  have hsh : (fun s : ℝ ↦ K (x - coordTranslate y i s)) =
      fun s : ℝ ↦ K (coordTranslate (x - y) i (-s)) := funext fun s ↦ by
    congr 1; ext j
    rcases eq_or_ne j i with rfl | hne
    · simp [coordTranslate_def, QuotientAddGroup.mk_neg, sub_eq_add_neg, add_assoc, add_comm]
    · simp [coordTranslate_def, Pi.single_eq_of_ne hne]
  have h0 : HasDerivAt (fun s : ℝ ↦ K (coordTranslate (x - y) i s))
      (coordPartialDeriv i K (x - y)) (-(0 : ℝ)) := by
    rw [neg_zero]; exact (hK.differentiableCoord i (x - y)).hasDerivAt
  rw [coordPartialDeriv_def, hsh]
  simpa [Function.comp_def] using (h0.comp (0 : ℝ) (hasDerivAt_neg' (0 : ℝ))).deriv

/-- Spatial Laplacian invariance for the reflected mollifier kernel
`z ↦ periodicMollifier δ (x - z)`. -/
theorem laplacian_periodicMollifier_sub (δ : ℝ) (x y : UnitAddTorus (Fin d)) :
    laplacian (fun z ↦ periodicMollifier δ (x - z)) y =
      laplacian (periodicMollifier δ) (x - y) := by
  have hK := isSmoothTorus_periodicMollifier (d := d) δ
  rw [laplacian_def, laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : coordPartialDeriv i (fun z ↦ periodicMollifier δ (x - z)) =
      fun z ↦ -coordPartialDeriv i (periodicMollifier δ) (x - z) :=
    funext (coordPartialDeriv_sub_left hK i x)
  rw [h1, coordPartialDeriv_def,
    show (fun s : ℝ ↦ -coordPartialDeriv i (periodicMollifier δ) (x - coordTranslate y i s)) =
      -(fun s : ℝ ↦ coordPartialDeriv i (periodicMollifier δ) (x - coordTranslate y i s)) from rfl,
    deriv.neg, ← coordPartialDeriv_def i
      (fun z ↦ coordPartialDeriv i (periodicMollifier δ) (x - z)) y,
    coordPartialDeriv_sub_left (hK.coordPartialDeriv i) i x y, neg_neg]

/-- Spatial Laplacian of `periodicMollify δ f` expressed against the reflected mollifier kernel. -/
theorem laplacian_periodicMollify_eq_integral (δ : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (x : UnitAddTorus (Fin d)) :
    laplacian (periodicMollify δ f) x =
      ∫ y : UnitAddTorus (Fin d), f y * laplacian (fun z ↦ periodicMollifier δ (x - z)) y := by
  have hK := isSmoothTorus_periodicMollifier (d := d) δ
  rw [laplacian_def]
  simp_rw [coordPartialDeriv_coordPartialDeriv_periodicMollify δ hf _ _ x]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_isSmoothTorus_sub_mul ((hK.coordPartialDeriv i).coordPartialDeriv i) hf x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [laplacian_periodicMollifier_sub δ x y, laplacian_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Weak-gradient commutation: if `f ∈ L^1(𝕋^d)` and `g` satisfy weak integration by parts along
`i` against all $C^\infty$ periodic test functions, then
`coordPartialDeriv i (periodicMollify δ f) = periodicMollify δ g`. -/
theorem coordPartialDeriv_periodicMollify_eq_of_ibp (δ : ℝ) {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (i : Fin d)
    (hibp : ∀ φ : UnitAddTorus (Fin d) → ℝ, IsSmoothTorus (⊤ : ℕ∞) φ →
      (∫ y : UnitAddTorus (Fin d), f y * coordPartialDeriv i φ y) =
        - ∫ y : UnitAddTorus (Fin d), g y * φ y)
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (periodicMollify δ f) x = periodicMollify δ g x := by
  obtain ⟨x₀, rfl⟩ := surjective_mk x
  let φ : UnitAddTorus (Fin d) → ℝ := fun y ↦ periodicMollifier δ (y - mk x₀)
  have hφ : IsSmoothTorus (⊤ : ℕ∞) φ := by
    rw [isSmoothTorus_iff, show φ ∘ mk =
        fun z : Fin d → ℝ ↦ (periodicMollifier δ ∘ mk) (z - x₀) from
      funext fun z ↦ by simp [φ, mk_sub]]
    exact (isSmoothTorus_periodicMollifier δ).comp (contDiff_id.sub contDiff_const)
  have hpd_φ : ∀ y : UnitAddTorus (Fin d),
      coordPartialDeriv i φ y = -coordPartialDeriv i (periodicMollifier δ) (mk x₀ - y) := fun y ↦ by
    have hsh : ∀ s : ℝ,
        φ (coordTranslate y i s) = periodicMollifier δ (coordTranslate (y - mk x₀) i s) :=
      fun s ↦ by simp [φ, coordTranslate_def, sub_add_eq_add_sub]
    have hd : coordPartialDeriv i φ y = coordPartialDeriv i (periodicMollifier δ) (y - mk x₀) := by
      simp only [coordPartialDeriv_def, hsh]
    rw [hd, ← neg_sub (mk x₀) y]
    exact coordPartialDeriv_even_neg (isSmoothTorus_periodicMollifier δ) (periodicMollifier_neg δ) i
      (mk x₀ - y)
  have h1 := hibp φ hφ
  have hLHS : (∫ y : UnitAddTorus (Fin d), f y * coordPartialDeriv i φ y) =
      - ∫ y : UnitAddTorus (Fin d),
        coordPartialDeriv i (periodicMollifier δ) (mk x₀ - y) * f y := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hpd_φ y]; ring)
  have hRHS : (∫ y : UnitAddTorus (Fin d), g y * φ y) =
      ∫ y : UnitAddTorus (Fin d), periodicMollifier δ (mk x₀ - y) * g y :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp [φ]; rw [periodicMollifier_sub_comm]; ring)
  rw [hLHS, hRHS] at h1
  rw [coordPartialDeriv_periodicMollify δ hf i (mk x₀), periodicMollify_def]
  linarith

/-! ### Young $L^\infty$, $L^1$, $L^2$ bounds and $L^2$ approximation of the identity -/

/-- Symmetry of `periodicMollify δ` in $L^1(\mathbb{T}^d) \times C(\mathbb{T}^d)$. -/
lemma integral_periodicMollify_mul (δ : ℝ) {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Continuous g) :
    (∫ x : UnitAddTorus (Fin d), periodicMollify δ f x * g x) =
      ∫ y : UnitAddTorus (Fin d), f y * periodicMollify δ g y := by
  obtain ⟨CK, hCK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isSmoothTorus_periodicMollifier (d := d) δ).continuous.continuousOn
  obtain ⟨CG, hCG⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let H : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ :=
    fun x y ↦ periodicMollifier δ (x - y) * f y * g x
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) :=
    (((isSmoothTorus_periodicMollifier δ).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_snd)).mul (hg.aestronglyMeasurable.comp_fst)
  have hdom : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      (max CK 0 * max CG 0) * ‖f p.2‖) (volume.prod volume) :=
    (integrable_const (max CK 0 * max CG 0)).mul_prod hf.norm
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) :=
    hdom.mono' hH_meas (Eventually.of_forall fun p ↦ by
      change ‖periodicMollifier δ (p.1 - p.2) * f p.2 * g p.1‖ ≤ _
      rw [norm_mul, norm_mul]
      have h1 : ‖periodicMollifier δ (p.1 - p.2)‖ ≤ max CK 0 :=
        (hCK _ (Set.mem_univ _)).trans (le_max_left _ _)
      have h2 : ‖g p.1‖ ≤ max CG 0 := (hCG _ (Set.mem_univ _)).trans (le_max_left _ _)
      have h12 : ‖periodicMollifier δ (p.1 - p.2)‖ * ‖f p.2‖ ≤ max CK 0 * ‖f p.2‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      calc ‖periodicMollifier δ (p.1 - p.2)‖ * ‖f p.2‖ * ‖g p.1‖
          ≤ (max CK 0 * ‖f p.2‖) * max CG 0 :=
            mul_le_mul h12 h2 (norm_nonneg _) (mul_nonneg (le_max_right CK 0) (norm_nonneg _))
        _ = max CK 0 * max CG 0 * ‖f p.2‖ := by ring)
  have hswap := MeasureTheory.integral_integral_swap hH_int
  have hL : (∫ x : UnitAddTorus (Fin d), ∫ y : UnitAddTorus (Fin d), H x y) =
      ∫ x : UnitAddTorus (Fin d), periodicMollify δ f x * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [H]; rw [integral_mul_const, periodicMollify_def]
  have hR : (∫ y : UnitAddTorus (Fin d), ∫ x : UnitAddTorus (Fin d), H x y) =
      ∫ y : UnitAddTorus (Fin d), f y * periodicMollify δ g y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have heq : (fun x : UnitAddTorus (Fin d) ↦ H x y) =
        fun x ↦ f y * (periodicMollifier δ (y - x) * g x) := funext fun x ↦ by
      dsimp [H]; rw [periodicMollifier_sub_comm]; ring
    simp_rw [heq]; rw [integral_const_mul, periodicMollify_def]
  linarith

/-- Essential uniform bound preservation $|(K_\delta * f)(x)| \le M$ for all
$x \in \mathbb{T}^d$. -/
lemma abs_periodicMollify_le_of_ae_bound (δ : ℝ) {M : ℝ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hbound : ∀ᵐ y : UnitAddTorus (Fin d), |f y| ≤ M)
    (x : UnitAddTorus (Fin d)) :
    |periodicMollify δ f x| ≤ M := by
  have hf_int : Integrable f volume :=
    (integrable_const M).mono' hf_meas (hbound.mono fun y hy ↦ by rwa [Real.norm_eq_abs])
  have hK_cont : Continuous (fun y : UnitAddTorus (Fin d) ↦ periodicMollifier δ (x - y)) :=
    (isSmoothTorus_periodicMollifier δ).continuous.comp (continuous_const.sub continuous_id)
  have hKf_int : Integrable (fun y ↦ periodicMollifier δ (x - y) * |f y|) volume :=
    integrable_isSmoothTorus_sub_mul (isSmoothTorus_periodicMollifier δ) hf_int.abs x
  calc |periodicMollify δ f x|
      = ‖∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y) * f y‖ := by
        rw [periodicMollify_def, Real.norm_eq_abs]
    _ ≤ ∫ y : UnitAddTorus (Fin d), ‖periodicMollifier δ (x - y) * f y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y) * |f y| :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicMollifier_nonneg δ _)])
    _ ≤ ∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y) * M :=
        integral_mono_ae hKf_int
          (integrable_of_continuous_moll (hK_cont.mul continuous_const))
          (hbound.mono fun y hy ↦
            mul_le_mul_of_nonneg_left hy (periodicMollifier_nonneg δ _))
    _ = periodicMollify δ (fun _ ↦ M) x := rfl
    _ = M := periodicMollify_const δ M x

/-- Pointwise quadratic Jensen bound $((K_\delta * f)(x))^2 \le (K_\delta * f^2)(x)$ via
nonnegativity of the mollified variance $\int K_\delta(z) (f(x - z) - (K_\delta * f)(x))^2\,dz$. -/
lemma sq_periodicMollify_le_periodicMollify_sq (δ : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (x : UnitAddTorus (Fin d)) :
    (periodicMollify δ f x) ^ 2 ≤ periodicMollify δ (fun y ↦ (f y) ^ 2) x := by
  let m : ℝ := periodicMollify δ f x
  have hf1 : Integrable f volume := hf.integrable one_le_two
  have hf2 : Integrable (fun y ↦ (f y) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hK_cont : Continuous (fun y : UnitAddTorus (Fin d) ↦ periodicMollifier δ (x - y)) :=
    (isSmoothTorus_periodicMollifier δ).continuous.comp (continuous_const.sub continuous_id)
  have hint_f : Integrable (fun y ↦ periodicMollifier δ (x - y) * f y) volume :=
    integrable_isSmoothTorus_sub_mul (isSmoothTorus_periodicMollifier δ) hf1 x
  have hint_f2 : Integrable (fun y ↦ periodicMollifier δ (x - y) * (f y) ^ 2) volume :=
    integrable_isSmoothTorus_sub_mul (isSmoothTorus_periodicMollifier δ) hf2 x
  have hint_K : Integrable (fun y ↦ periodicMollifier δ (x - y)) volume :=
    integrable_of_continuous_moll hK_cont
  have hnonneg : 0 ≤ ∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y) * (f y - m) ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (periodicMollifier_nonneg δ _) (sq_nonneg _)
  have hexpand : (fun y : UnitAddTorus (Fin d) ↦ periodicMollifier δ (x - y) * (f y - m) ^ 2) =
      fun y ↦ (periodicMollifier δ (x - y) * (f y) ^ 2 -
        2 * m * (periodicMollifier δ (x - y) * f y)) + m ^ 2 * periodicMollifier δ (x - y) := by
    ext y; ring
  rw [hexpand, integral_add
    (f := fun y ↦ periodicMollifier δ (x - y) * (f y) ^ 2 -
      2 * m * (periodicMollifier δ (x - y) * f y))
    (g := fun y ↦ m ^ 2 * periodicMollifier δ (x - y))
    (hint_f2.sub (hint_f.const_mul (2 * m))) (hint_K.const_mul (m ^ 2)),
    integral_sub (f := fun y ↦ periodicMollifier δ (x - y) * (f y) ^ 2)
      (g := fun y ↦ 2 * m * (periodicMollifier δ (x - y) * f y))
      hint_f2 (hint_f.const_mul (2 * m)),
    integral_const_mul, integral_const_mul] at hnonneg
  have hK1 : (∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y)) = 1 := by
    have h := periodicMollify_const δ 1 x
    simp only [periodicMollify_def, mul_one] at h
    exact h
  rw [hK1, mul_one, ← periodicMollify_def, ← periodicMollify_def] at hnonneg
  change 0 ≤ periodicMollify δ (fun y ↦ (f y) ^ 2) x - 2 * m * m + m ^ 2 at hnonneg
  nlinarith

/-- Young's $L^1$ contractivity $\int_{\mathbb{T}^d} |(K_\delta * f)(x)|\,dx \le
\int_{\mathbb{T}^d} |f(x)|\,dx$. -/
theorem integral_abs_periodicMollify_le (δ : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) :
    (∫ x : UnitAddTorus (Fin d), |periodicMollify δ f x|) ≤ ∫ x : UnitAddTorus (Fin d), |f x| := by
  obtain ⟨CK, hCK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isSmoothTorus_periodicMollifier (d := d) δ).continuous.continuousOn
  let H : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ :=
    fun x y ↦ periodicMollifier δ (x - y) * |f y|
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) :=
    ((isSmoothTorus_periodicMollifier δ).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hf.abs.aestronglyMeasurable.comp_snd)
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) :=
    ((integrable_const (max CK 0)).mul_prod hf.abs.norm).mono' hH_meas
      (Eventually.of_forall fun p ↦ by
        change ‖periodicMollifier δ (p.1 - p.2) * |f p.2|‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hCK _ (Set.mem_univ _)).trans (le_max_left _ _))
          (norm_nonneg _))
  have hpt :
      ∀ x : UnitAddTorus (Fin d), |periodicMollify δ f x| ≤ ∫ y : UnitAddTorus (Fin d), H x y :=
    fun x ↦ by
      calc |periodicMollify δ f x|
          = ‖∫ y : UnitAddTorus (Fin d), periodicMollifier δ (x - y) * f y‖ := by
            rw [periodicMollify_def, Real.norm_eq_abs]
        _ ≤ ∫ y : UnitAddTorus (Fin d), ‖periodicMollifier δ (x - y) * f y‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ y : UnitAddTorus (Fin d), H x y :=
            integral_congr_ae (Eventually.of_forall fun y ↦ by
              dsimp [H]
              rw [abs_mul, abs_of_nonneg (periodicMollifier_nonneg δ _)])
  calc (∫ x : UnitAddTorus (Fin d), |periodicMollify δ f x|)
      ≤ ∫ x : UnitAddTorus (Fin d), ∫ y : UnitAddTorus (Fin d), H x y :=
        integral_mono (integrable_of_continuous_moll
          (isSmoothTorus_periodicMollify δ hf).continuous.abs) hH_int.integral_prod_left hpt
    _ = ∫ y : UnitAddTorus (Fin d), ∫ x : UnitAddTorus (Fin d), H x y :=
        MeasureTheory.integral_integral_swap hH_int
    _ = ∫ y : UnitAddTorus (Fin d), |f y| := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp [H]
        rw [integral_mul_const]
        have hK1 : (∫ x : UnitAddTorus (Fin d), periodicMollifier δ (x - y)) = 1 := by
          simp [sub_eq_add_neg, integral_add_right_eq_self]
        rw [hK1, one_mul]

/-- Young's $L^2$ contractivity $\|K_\delta * f\|_{L^2(\mathbb{T}^d)}^2 \le
\|f\|_{L^2(\mathbb{T}^d)}^2$. -/
theorem l2NormSq_periodicMollify_le (δ : ℝ) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    l2NormSq (periodicMollify δ f) ≤ l2NormSq f := by
  have hf1 : Integrable f volume := hf.integrable one_le_two
  have hf2 : Integrable (fun y ↦ (f y) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have h1 : l2NormSq (periodicMollify δ f) ≤
      ∫ x : UnitAddTorus (Fin d), periodicMollify δ (fun y ↦ (f y) ^ 2) x :=
    integral_mono
      (integrable_of_continuous_moll ((isSmoothTorus_periodicMollify δ hf1).continuous.pow 2))
      (integrable_of_continuous_moll (isSmoothTorus_periodicMollify δ hf2).continuous)
      (sq_periodicMollify_le_periodicMollify_sq δ hf)
  have h2 : (∫ x : UnitAddTorus (Fin d), periodicMollify δ (fun y ↦ (f y) ^ 2) x) = l2NormSq f := by
    have hmul1 := integral_periodicMollify_mul δ hf2 (continuous_const (y := (1 : ℝ)))
    simpa [mul_one, periodicMollify_const δ 1, l2NormSq_def] using hmul1
  linarith

/-- Uniform convergence $\|K_\delta * h - h\|_{L^\infty(\mathbb{T}^d)} \to 0$ as $\delta \to 0^+$
for any continuous $h : \mathbb{T}^d \to \mathbb{R}$. -/
lemma exists_sup_periodicMollify_sub_le_of_continuous {h : UnitAddTorus (Fin d) → ℝ}
    (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ x : UnitAddTorus (Fin d),
      |periodicMollify δ h x - h x| ≤ ε := by
  have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hh
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ₀, hδ₀, hdist⟩ := huc ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ x ↦ ?_⟩
  have hdiff : periodicMollify δ h x - h x =
      ∫ z : UnitAddTorus (Fin d), periodicMollifier δ z * (h (x - z) - h x) := by
    have hK_cont := (isSmoothTorus_periodicMollifier (d := d) δ).continuous
    rw [periodicMollify_eq_integral_sub_right]
    have hexp : (fun z : UnitAddTorus (Fin d) ↦ periodicMollifier δ z * (h (x - z) - h x)) =
        fun z ↦ periodicMollifier δ z * h (x - z) - periodicMollifier δ z * h x := by
      ext z; ring
    rw [hexp, integral_sub
      (f := fun z ↦ periodicMollifier δ z * h (x - z))
      (g := fun z ↦ periodicMollifier δ z * h x)
      (integrable_of_continuous_moll (hK_cont.mul (hh.comp (continuous_const.sub continuous_id))))
      (integrable_of_continuous_moll (hK_cont.mul continuous_const)),
      integral_mul_const, integral_periodicMollifier_eq_one, one_mul]
  rw [hdiff]
  have hpt : ∀ z : UnitAddTorus (Fin d),
      |periodicMollifier δ z * (h (x - z) - h x)| ≤ periodicMollifier δ z * ε := fun z ↦ by
    rw [abs_mul, abs_of_nonneg (periodicMollifier_nonneg δ z)]
    rcases lt_or_ge (dist z 0) δ with hlt | hge
    · have hxz : dist (x - z) x < δ₀ := by
        have hd : dist (x - z) x = dist z 0 := by simp [dist_eq_norm]
        exact (hd ▸ hlt).trans hδ.2
      exact mul_le_mul_of_nonneg_left (le_of_lt (hdist hxz)) (periodicMollifier_nonneg δ z)
    · rw [periodicMollifier_eq_zero_of_le_dist hδ.1 hge, zero_mul, zero_mul]
  have hK_cont := (isSmoothTorus_periodicMollifier (d := d) δ).continuous
  calc |∫ z : UnitAddTorus (Fin d), periodicMollifier δ z * (h (x - z) - h x)|
      = ‖∫ z : UnitAddTorus (Fin d), periodicMollifier δ z * (h (x - z) - h x)‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ ∫ z : UnitAddTorus (Fin d), ‖periodicMollifier δ z * (h (x - z) - h x)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ z : UnitAddTorus (Fin d), |periodicMollifier δ z * (h (x - z) - h x)| :=
        integral_congr_ae (Eventually.of_forall fun z ↦ Real.norm_eq_abs _)
    _ ≤ ∫ z : UnitAddTorus (Fin d), periodicMollifier δ z * ε :=
        integral_mono
          (integrable_of_continuous_moll ((hK_cont.mul
            ((hh.comp (continuous_const.sub continuous_id)).sub continuous_const)).abs))
          (integrable_of_continuous_moll (hK_cont.mul continuous_const)) hpt
    _ = ε := by rw [integral_mul_const, integral_periodicMollifier_eq_one, one_mul]

private lemma l2NormSq_eq_eLpNorm_sq {g : UnitAddTorus (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    l2NormSq g = (eLpNorm g 2 volume).toReal ^ 2 := by
  have he : eLpNorm g 2 volume =
      ENNReal.ofReal ((∫ a : UnitAddTorus (Fin d), ‖g a‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    simpa [ENNReal.toReal_ofNat, one_div] using
      MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hg
  have hnonneg : 0 ≤ ∫ a : UnitAddTorus (Fin d), ‖g a‖ ^ 2 :=
    integral_nonneg fun a ↦ sq_nonneg _
  have hrpow : ((∫ a : UnitAddTorus (Fin d), ‖g a‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
      ∫ a : UnitAddTorus (Fin d), ‖g a‖ ^ 2 := by
    rw [← Real.rpow_mul hnonneg]; norm_num
  rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.rpow_natCast _ 2]
  push_cast
  rw [hrpow, l2NormSq_def]
  exact integral_congr_ae (Eventually.of_forall fun a ↦ by simp [Real.norm_eq_abs])

/-- $L^2(\mathbb{T}^d)$ approximation of the identity:
$\lim_{\delta \to 0^+} \|K_\delta * f - f\|_{L^2(\mathbb{T}^d)}^2 = 0$ for every
`MemLp f 2 volume`. -/
theorem tendsto_l2NormSq_periodicMollify_sub_zero {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    Tendsto (fun δ : ℝ ↦ l2NormSq (fun x ↦ periodicMollify δ f x - f x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := Real.sqrt (ε / 12)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : η ^ 2 = ε / 12 := Real.sq_sqrt (by positivity)
  have hdense := ContinuousMap.toLp_denseRange ℝ (volume : Measure (UnitAddTorus (Fin d))) ℝ
    (p := 2) (by simp)
  rw [Metric.denseRange_iff] at hdense
  obtain ⟨h, hh_dist⟩ := hdense (hf.toLp f) η hη
  have hcoe_f : (hf.toLp f : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] f := hf.coeFn_toLp
  have hcoe_h : ((ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ h :
      Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
      (h : UnitAddTorus (Fin d) → ℝ) := ContinuousMap.coeFn_toLp volume h
  obtain ⟨Ch, hCh⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  have hh_mem : MemLp (h : UnitAddTorus (Fin d) → ℝ) 2 volume :=
    MemLp.of_bound h.continuous.aestronglyMeasurable Ch
      (Eventually.of_forall fun x ↦ hCh x (Set.mem_univ x))
  have hfh_mem : MemLp (fun x ↦ f x - h x) 2 volume := hf.sub hh_mem
  have hfh_l2 : l2NormSq (fun x ↦ f x - h x) ≤ ε / 12 := by
    have hnorm_sub : ‖hf.toLp f -
        ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ h‖ < η := by
      rwa [dist_eq_norm] at hh_dist
    have hae_sub : ((hf.toLp f -
        ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ h :
        Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ f x - h x := by
      filter_upwards [Lp.coeFn_sub (hf.toLp f)
        (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ h), hcoe_f, hcoe_h]
        with x hx hfx hhx
      rw [hx, Pi.sub_apply, hfx, hhx]
    have heLp : (eLpNorm (fun x ↦ f x - h x) 2 volume).toReal =
        ‖hf.toLp f - ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ h‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae_sub.symm]
    rw [l2NormSq_eq_eLpNorm_sq hfh_mem, heLp, ← hη_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (hf.toLp f -
      ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ h)]) hnorm_sub.le
  obtain ⟨δ₀, hδ₀, hsup_h⟩ := exists_sup_periodicMollify_sub_le_of_continuous h.continuous hη
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds hδ₀))] with δ ⟨hδ0, hδ1⟩
  have hconv_sub : ∀ x : UnitAddTorus (Fin d),
      periodicMollify δ f x - f x =
        periodicMollify δ (fun y ↦ f y - h y) x + (periodicMollify δ h x - h x) -
          (f x - h x) := fun x ↦ by
    rw [periodicMollify_sub (hf.integrable one_le_two)
      (integrable_of_continuous_moll h.continuous)]
    ring
  have hpt_three : ∀ a b c : ℝ, (a + b - c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 :=
    fun a b c ↦ by nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
  have hconv_fh_int : Integrable (fun x ↦ (periodicMollify δ (fun y ↦ f y - h y) x) ^ 2) volume :=
    integrable_of_continuous_moll
      ((isSmoothTorus_periodicMollify δ (hfh_mem.integrable one_le_two)).continuous.pow 2)
  have hconv_h_int : Integrable (fun x ↦ (periodicMollify δ h x - h x) ^ 2) volume :=
    integrable_of_continuous_moll
      (((isSmoothTorus_periodicMollify δ
        (integrable_of_continuous_moll h.continuous)).continuous.sub h.continuous).pow 2)
  have hfh_int : Integrable (fun x ↦ (f x - h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hfh_mem.aestronglyMeasurable).mp hfh_mem
  have htot_int : Integrable (fun x ↦ (periodicMollify δ f x - f x) ^ 2) volume := by
    have heq : (fun x ↦ (periodicMollify δ f x - f x) ^ 2) =
        fun x ↦ (periodicMollify δ (fun y ↦ f y - h y) x + (periodicMollify δ h x - h x) -
          (f x - h x)) ^ 2 :=
      funext fun x ↦ by rw [hconv_sub]
    rw [heq]
    have hconv_fh_meas : AEStronglyMeasurable (periodicMollify δ (fun y ↦ f y - h y)) volume :=
      (isSmoothTorus_periodicMollify δ
        (hfh_mem.integrable one_le_two)).continuous.aestronglyMeasurable
    exact (((hconv_fh_int.const_mul 3).add (hconv_h_int.const_mul 3)).add
      (hfh_int.const_mul 3)).mono'
      ((hconv_fh_meas.add
        (((isSmoothTorus_periodicMollify δ
          (integrable_of_continuous_moll h.continuous)).continuous.sub
          h.continuous).aestronglyMeasurable)).sub hfh_mem.aestronglyMeasurable |>.pow 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt_three _ _ _)
  have hmid_le : l2NormSq (fun x ↦ periodicMollify δ h x - h x) ≤ ε / 12 := by
    calc l2NormSq (fun x ↦ periodicMollify δ h x - h x)
        ≤ ∫ _ : UnitAddTorus (Fin d), η ^ 2 :=
          integral_mono hconv_h_int (integrable_const (η ^ 2)) fun x ↦ by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (periodicMollify δ h x - h x)])
              (hsup_h δ ⟨hδ0, hδ1⟩ x)
      _ = ε / 12 := by simp [hη_sq]
  have h1_le : l2NormSq (periodicMollify δ (fun y ↦ f y - h y)) ≤ ε / 12 :=
    (l2NormSq_periodicMollify_le δ hfh_mem).trans hfh_l2
  have hbound_tot : l2NormSq (fun x ↦ periodicMollify δ f x - f x) ≤ 3 * (ε / 12) + 3 * (ε / 12) +
      3 * (ε / 12) := by
    calc l2NormSq (fun x ↦ periodicMollify δ f x - f x)
        ≤ ∫ x : UnitAddTorus (Fin d),
            ((3 * (periodicMollify δ (fun y ↦ f y - h y) x) ^ 2 +
              3 * (periodicMollify δ h x - h x) ^ 2) + 3 * (f x - h x) ^ 2) :=
          integral_mono htot_int
            (((hconv_fh_int.const_mul 3).add (hconv_h_int.const_mul 3)).add (hfh_int.const_mul 3))
            (fun x ↦ by dsimp only; rw [hconv_sub]; exact hpt_three _ _ _)
      _ = 3 * l2NormSq (periodicMollify δ (fun y ↦ f y - h y)) +
            3 * l2NormSq (fun x ↦ periodicMollify δ h x - h x) +
            3 * l2NormSq (fun x ↦ f x - h x) := by
          rw [integral_add
            (f := fun x ↦ 3 * (periodicMollify δ (fun y ↦ f y - h y) x) ^ 2 +
              3 * (periodicMollify δ h x - h x) ^ 2)
            (g := fun x ↦ 3 * (f x - h x) ^ 2)
            ((hconv_fh_int.const_mul 3).add (hconv_h_int.const_mul 3)) (hfh_int.const_mul 3),
            integral_add
              (f := fun x ↦ 3 * (periodicMollify δ (fun y ↦ f y - h y) x) ^ 2)
              (g := fun x ↦ 3 * (periodicMollify δ h x - h x) ^ 2)
              (hconv_fh_int.const_mul 3) (hconv_h_int.const_mul 3),
            integral_const_mul, integral_const_mul, integral_const_mul]
          rfl
      _ ≤ 3 * (ε / 12) + 3 * (ε / 12) + 3 * (ε / 12) := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (l2NormSq_nonneg _)]
  linarith

/-- Spacetime $L^2((0, T] \times \mathbb{T}^d)$ approximation of the identity along any positive
sequence $\delta_n \to 0^+$ for $0 \le T$. -/
theorem tendsto_spacetime_l2_periodicMollify_sub_zero {T : ℝ} (hT : 0 ≤ T)
    {G : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hG : MemLp (Function.uncurry G) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume))
    {δSeq : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δSeq n) (hδ_lim : Tendsto δSeq atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
      ∫ t in (0 : ℝ)..T, l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x))
      atTop (nhds 0) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hμI : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hG_int : Integrable (Function.uncurry G) (μI.prod volume) := hG.integrable one_le_two
  have hG_sq : Integrable (Function.uncurry fun t (x : UnitAddTorus (Fin d)) ↦ (G t x) ^ 2)
      (μI.prod volume) := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG
  have hae_slice : ∀ᵐ t ∂μI, MemLp (G t) 2 volume := by
    filter_upwards [hG_int.prod_right_ae, hG_sq.prod_right_ae] with t hint hsq
    exact (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr hsq
  have hδ_within : Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, Eventually.of_forall hδ_pos⟩
  have hdom : Integrable (fun t : ℝ ↦ 4 * l2NormSq (G t)) μI :=
    (hG_sq.integral_prod_left).const_mul 4
  have hconv_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x)) μI := fun n ↦ by
    have hK_meas : AEStronglyMeasurable
        (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦
          periodicMollifier (δSeq n) (q.1.2 - q.2) * G q.1.1 q.2)
        ((μI.prod volume).prod volume) := by
      have h1 : Continuous (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦
          periodicMollifier (δSeq n) (q.1.2 - q.2)) :=
        (isSmoothTorus_periodicMollifier (δSeq n)).continuous.comp
          ((continuous_snd.comp continuous_fst).sub continuous_snd)
      let μT : Measure (UnitAddTorus (Fin d)) := volume
      have he1 := MeasureTheory.measurePreserving_prodAssoc μI μT μT
      have he2 := (MeasurePreserving.id μI).prod
        (Measure.measurePreserving_swap (μ := μT) (ν := μT))
      have he3 := (MeasureTheory.measurePreserving_prodAssoc μI μT μT).symm
        MeasurableEquiv.prodAssoc
      have hqmp : QuasiMeasurePreserving
          (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦ (q.1.1, q.2))
          ((μI.prod μT).prod μT) (μI.prod μT) :=
        Measure.quasiMeasurePreserving_fst.comp (he3.comp (he2.comp he1)).quasiMeasurePreserving
      exact h1.aestronglyMeasurable.mul
        (hG.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    have hconv_p : AEStronglyMeasurable
        (fun p : ℝ × UnitAddTorus (Fin d) ↦ periodicMollify (δSeq n) (G p.1) p.2)
        (μI.prod volume) := hK_meas.integral_prod_right'
    exact ((hconv_p.sub hG.aestronglyMeasurable).pow 2).integral_prod_right'
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂μI,
      ‖l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x)‖ ≤ 4 * l2NormSq (G t) :=
    fun n ↦ by
      filter_upwards [hae_slice] with t ht
      rw [Real.norm_of_nonneg (l2NormSq_nonneg _)]
      have hconv_int : Integrable (fun x ↦ (periodicMollify (δSeq n) (G t) x) ^ 2) volume :=
        integrable_of_continuous_moll
          ((isSmoothTorus_periodicMollify (δSeq n) (ht.integrable one_le_two)).continuous.pow 2)
      have ht_int : Integrable (fun x ↦ (G t x) ^ 2) volume :=
        (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
      have hsub_int : Integrable (fun x ↦ (periodicMollify (δSeq n) (G t) x - G t x) ^ 2) volume :=
        ((hconv_int.const_mul 2).add (ht_int.const_mul 2)).mono'
          (((isSmoothTorus_periodicMollify (δSeq n)
            (ht.integrable one_le_two)).continuous.aestronglyMeasurable.sub
            ht.aestronglyMeasurable).pow 2)
          (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg (periodicMollify (δSeq n) (G t) x + G t x)])
      calc l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x)
          ≤ ∫ x : UnitAddTorus (Fin d),
              (2 * (periodicMollify (δSeq n) (G t) x) ^ 2 + 2 * (G t x) ^ 2) :=
            integral_mono hsub_int ((hconv_int.const_mul 2).add (ht_int.const_mul 2)) fun x ↦ by
              nlinarith [sq_nonneg (periodicMollify (δSeq n) (G t) x + G t x)]
        _ = 2 * l2NormSq (periodicMollify (δSeq n) (G t)) + 2 * l2NormSq (G t) := by
            rw [integral_add
              (f := fun x ↦ 2 * (periodicMollify (δSeq n) (G t) x) ^ 2)
              (g := fun x ↦ 2 * (G t x) ^ 2)
              (hconv_int.const_mul 2) (ht_int.const_mul 2),
              integral_const_mul, integral_const_mul]; rfl
        _ ≤ 4 * l2NormSq (G t) := by linarith [l2NormSq_periodicMollify_le (δSeq n) ht]
  have hlim_ae : ∀ᵐ t ∂μI,
      Tendsto (fun n : ℕ ↦ l2NormSq (fun x ↦ periodicMollify (δSeq n) (G t) x - G t x))
        atTop (nhds 0) :=
    hae_slice.mono fun t ht ↦ (tendsto_l2NormSq_periodicMollify_sub_zero ht).comp hδ_within
  have hlim := tendsto_integral_of_dominated_convergence (fun t ↦ 4 * l2NormSq (G t))
    hconv_meas hdom hbound hlim_ae
  simpa [μI, intervalIntegral.integral_of_le hT] using hlim

end UnitAddTorus
