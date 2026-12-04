module

public import PaperLib.Probability.HypoellipticDiffusion.TransitionExpectation

/-!
# Hypoelliptic Transition Regularity, Gaussian Lower Bounds, and Log Integrability

This module establishes quantitative space–time regularity and entropy integrability for the
evolved hypoelliptic density `B.evolvedRho f₀ t` and relative density `B.evolvedDensity f₀ t`:

1. Derivative representations and norm estimates linking `coordPartial`, iterated
   `coordPartial`, and `vecFieldAct` to `iteratedFDeriv`.
2. Uniform-in-time (`s ∈ [ε, T]`) polynomial-weighted bounds on
   `‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖` and joint `(s, y)` continuity on
   `(0, ∞) × (ι → ℝ)`.
3. Uniform-in-time Gaussian lower bounds on `B.evolvedRho f₀ s y`, uniform quadratic bounds
   on `|Real.log (B.evolvedDensity f₀ s y)|`, and finite relative entropy
   `Integrable (fun y ↦ B.evolvedDensity f₀ t y * Real.log (B.evolvedDensity f₀ t y))` for
   every `t ≥ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion
  Filter Topology Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-! ### Section 1: Derivative Representations and Norm Bounds -/

section DerivativeNormHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Representation of `coordPartial i f y` as `iteratedFDeriv ℝ 1 f y` on `Pi.single i 1`. -/
theorem coordPartial_eq_iteratedFDeriv_one {f : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hf : DifferentiableAt ℝ f y) (i : ι) :
    coordPartial i f y = iteratedFDeriv ℝ 1 f y (fun _ ↦ Pi.single i (1 : ℝ)) := by
  rw [coordPartial_apply, hf.lineDeriv_eq_fderiv, iteratedFDeriv_one_apply]

/-- Representation of `coordPartial j (coordPartial i f) y` as `iteratedFDeriv ℝ 2 f y` on
`![Pi.single j 1, Pi.single i 1]`. -/
theorem coordPartial_coordPartial_eq_iteratedFDeriv_two {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : ι) (y : ι → ℝ) :
    coordPartial j (coordPartial i f) y =
      iteratedFDeriv ℝ 2 f y ![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] := by
  have hd_f : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : coordPartial i f =
      fun z ↦ iteratedFDeriv ℝ 1 f z (fun _ ↦ Pi.single i (1 : ℝ)) :=
    funext fun z ↦ coordPartial_eq_iteratedFDeriv_one (hd_f z) i
  have hd_it1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) y :=
    ((hf.iteratedFDeriv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ι → ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ι → ℝ) ℝ (fun _ ↦ Pi.single i (1 : ℝ))
  have hcomp : HasFDerivAt (fun z ↦ ev (iteratedFDeriv ℝ 1 f z))
      (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 1 f) y)) y :=
    ev.hasFDerivAt.comp y hd_it1.hasFDerivAt
  have hfun : coordPartial i f = fun z ↦ ev (iteratedFDeriv ℝ 1 f z) := h1
  rw [hfun, coordPartial_apply, hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv,
    ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (iteratedFDeriv ℝ 1 f) y (Pi.single j (1 : ℝ))) (fun _ ↦ Pi.single i (1 : ℝ)) = _
  rw [iteratedFDeriv_succ_apply_left]
  congr 1
  ext k
  fin_cases k
  rfl

/-- Norm bound `‖coordPartial i f y‖ ≤ ‖iteratedFDeriv ℝ 1 f y‖`. -/
theorem norm_coordPartial_le_iteratedFDeriv_one {f : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hf : DifferentiableAt ℝ f y) (i : ι) :
    ‖coordPartial i f y‖ ≤ ‖iteratedFDeriv ℝ 1 f y‖ := by
  rw [coordPartial_eq_iteratedFDeriv_one hf i]
  refine (iteratedFDeriv ℝ 1 f y).le_opNorm (fun _ ↦ Pi.single i (1 : ℝ)) |>.trans ?_
  have hprod : (∏ _k : Fin 1, ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖) = 1 := by
    simp [Pi.norm_single]
  rw [hprod, mul_one]

/-- Norm bound `‖coordPartial j (coordPartial i f) y‖ ≤ ‖iteratedFDeriv ℝ 2 f y‖`. -/
theorem norm_coordPartial_coordPartial_le_iteratedFDeriv_two {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : ι) (y : ι → ℝ) :
    ‖coordPartial j (coordPartial i f) y‖ ≤ ‖iteratedFDeriv ℝ 2 f y‖ := by
  rw [coordPartial_coordPartial_eq_iteratedFDeriv_two hf i j y]
  refine (iteratedFDeriv ℝ 2 f y).le_opNorm ![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] |>.trans ?_
  have hprod :
      (∏ k : Fin 2, ‖(![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] : Fin 2 → ι → ℝ) k‖) = 1 := by
    simp [Fin.prod_univ_two, Pi.norm_single]
  rw [hprod, mul_one]

/-- Coordinate expansion `vecFieldAct V f y = ∑ i, V y i * coordPartial i f y`. -/
theorem vecFieldAct_eq_sum_coordPartial {V : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hf : DifferentiableAt ℝ f y) :
    vecFieldAct V f y = ∑ i : ι, V y i * coordPartial i f y := by
  have hV : V y = ∑ i : ι, V y i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [vecFieldAct_eq_fderiv V hf]
  conv_lhs => rw [hV]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordPartial_apply, hf.lineDeriv_eq_fderiv]

omit [DecidableEq ι] in
/-- Norm bound `‖vecFieldAct V f y‖ ≤ ‖V y‖ * ‖iteratedFDeriv ℝ 1 f y‖`. -/
theorem norm_vecFieldAct_le_norm_mul_iteratedFDeriv_one {V : (ι → ℝ) → (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} {y : ι → ℝ} (hf : DifferentiableAt ℝ f y) :
    ‖vecFieldAct V f y‖ ≤ ‖V y‖ * ‖iteratedFDeriv ℝ 1 f y‖ := by
  rw [vecFieldAct_eq_fderiv V hf, norm_iteratedFDeriv_one, mul_comm]
  exact (fderiv ℝ f y).le_opNorm (V y)

/-- Coordinate expansion of `vecFieldAct V (vecFieldAct V f) y`. -/
theorem vecFieldAct_vecFieldAct_eq_sum_coordPartial {V : (ι → ℝ) → (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 2 f) (y : ι → ℝ) :
    vecFieldAct V (vecFieldAct V f) y =
      ∑ j : ι, V y j * ∑ i : ι,
        (coordPartial j (fun z ↦ V z i) y * coordPartial i f y +
          V y i * coordPartial j (coordPartial i f) y) := by
  have hd_f : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd_V : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hd_Vi (i : ι) : Differentiable ℝ (fun z : ι → ℝ ↦ V z i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).differentiable.comp hd_V
  have hd_cp (i : ι) : Differentiable ℝ (coordPartial i f) := by
    have hc1 : ContDiff ℝ 1 (coordPartial i f) := by
      have h1 : coordPartial i f = fun z ↦ fderiv ℝ f z (Pi.single i (1 : ℝ)) :=
        funext fun z ↦ by rw [coordPartial_apply, (hd_f z).lineDeriv_eq_fderiv]
      rw [h1]
      exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hc1.differentiable one_ne_zero
  have hVF_eq : vecFieldAct V f = fun z ↦ ∑ i : ι, V z i * coordPartial i f z :=
    funext fun z ↦ vecFieldAct_eq_sum_coordPartial (hd_f z)
  have hd_VF : DifferentiableAt ℝ (vecFieldAct V f) y := by
    rw [hVF_eq]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    exact (hd_Vi i y).mul (hd_cp i y)
  rw [vecFieldAct_eq_sum_coordPartial hd_VF]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [hVF_eq, coordPartial_eq_deriv_update]
  have hterm (i : ι) : HasDerivAt
      (fun r : ℝ ↦ V (Function.update y j r) i * coordPartial i f (Function.update y j r))
      (coordPartial j (fun z ↦ V z i) y * coordPartial i f y +
        V y i * coordPartial j (coordPartial i f) y) (y j) := by
    have hd1 : DifferentiableAt ℝ (fun r : ℝ ↦ V (Function.update y j r) i) (y j) :=
      ((hd_Vi i).comp (differentiable_update_coord y j)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun r : ℝ ↦ coordPartial i f (Function.update y j r)) (y j) :=
      ((hd_cp i).comp (differentiable_update_coord y j)).differentiableAt
    have hmul := hd1.hasDerivAt.fun_mul hd2.hasDerivAt
    simp only [Function.update_eq_self] at hmul
    have hc1 : deriv (fun r : ℝ ↦ V (Function.update y j r) i) (y j) =
        coordPartial j (fun z ↦ V z i) y :=
      (coordPartial_eq_deriv_update j (fun z ↦ V z i) y).symm
    have hc2 : deriv (fun r : ℝ ↦ coordPartial i f (Function.update y j r)) (y j) =
        coordPartial j (coordPartial i f) y :=
      (coordPartial_eq_deriv_update j (coordPartial i f) y).symm
    rwa [hc1, hc2] at hmul
  exact (HasDerivAt.fun_sum fun i _ ↦ hterm i).deriv

end DerivativeNormHelpers

/-! ### Section 2: Uniform Weighted Derivative Bounds and Joint Space–Time Continuity -/

section UniformDerivativeBounds

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Core uniform-in-`s ∈ [ε, T]` weighted majorant for `iteratedFDeriv ℝ n (gaussDensity m_s C_s)`
factored cleanly in `(x, ω)`. -/
theorem BoundaryLangevinDiffusion.exists_uniform_gaussDensity_majorant
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (n p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᵐ ω ∂(multiWienerMeasure κ),
        ∀ s ∈ Set.Icc ε T, ∀ x y : ι → ℝ,
          (1 + dotProduct y y) ^ p *
              ‖iteratedFDeriv ℝ n
                (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y‖ ≤
            K * (1 + dotProduct x x) ^ p *
              (1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (Fintype.card ι + n)) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have hε' : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.mpr hε
  let T' : ℝ≥0 := T.toNNReal
  have hT'_coe : (T' : ℝ) = T := Real.coe_toNNReal T (hε.le.trans hεT)
  let d : ℕ := Fintype.card ι
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_weighted_norm_iteratedFDeriv_gaussDensity_le (ι := ι) n p
  obtain ⟨KF, hKF_nn, hKF⟩ := B.exists_forcingIntegral_dot_le_mul_sq T'
  let M_C : ℝ := max (B.TMinus : ℝ) (B.TPlus : ℝ)
  have hMC_pos : 0 < M_C :=
    lt_of_lt_of_le (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)) (le_max_right _ _)
  let cT : ℝ := Real.exp (-(B.scale * B.γTilde * T))
  have hcT_pos : 0 < cT := Real.exp_pos _
  let αm : ℝ := 2 + 2 * KF * T ^ 2
  have hαm_pos : 0 < αm := by positivity
  let K : ℝ := K₀ * αm ^ p * (1 + M_C) ^ p * ((Real.sqrt cT)⁻¹ ^ (d + n))
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [ae_forall_flowMat_props B hA₀ hX, ae_forall_covMat_identity_and_bounds B hA₀ hX,
    B.ae_forall_covMat_minQuadForm_ge hA₀ hX, B.ae_forall_covMat_posDef hA₀ hX,
    B.ae_minQuadForm_gramianMat_pos hA₀ hX hε'] with ω hflow hcov hlb hpos hKε_pos s hs x y
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs_pos
  have hεs' : ε.toNNReal ≤ s.toNNReal := Real.toNNReal_le_toNNReal hs.1
  have hsT' : s.toNNReal ≤ T' := Real.toNNReal_le_toNNReal hs.2
  have hC : (covMat B s.toNNReal ω).PosDef := hpos s.toNNReal hs'
  have hMC_bd : ∀ v : ι → ℝ, dotProduct v ((covMat B s.toNNReal ω).mulVec v) ≤
      M_C * dotProduct v v := fun v ↦ (hcov s.toNNReal).2 v |>.2.2.2
  have hbase := hK₀ hC hMC_pos hMC_bd y (m := B.condMean s.toNNReal ω x)
  have hm_dot : dotProduct (B.condMean s.toNNReal ω x) (B.condMean s.toNNReal ω x) ≤
      2 * dotProduct x x + 2 * KF * T ^ 2 := by
    rw [BoundaryLangevinDiffusion.condMean_def]
    have hsplit : dotProduct
        ((flowMat B s.toNNReal ω).mulVec (x + B.forcingIntegral s.toNNReal ω))
        ((flowMat B s.toNNReal ω).mulVec (x + B.forcingIntegral s.toNNReal ω)) ≤
        dotProduct (x + B.forcingIntegral s.toNNReal ω) (x + B.forcingIntegral s.toNNReal ω) :=
      (hflow.2.2.2.2.2.1 s.toNNReal (x + B.forcingIntegral s.toNNReal ω)).2.1
    have hadd : dotProduct (x + B.forcingIntegral s.toNNReal ω)
        (x + B.forcingIntegral s.toNNReal ω) ≤
        2 * dotProduct x x +
          2 * dotProduct (B.forcingIntegral s.toNNReal ω) (B.forcingIntegral s.toNNReal ω) := by
      have hsub : 0 ≤ dotProduct (x - B.forcingIntegral s.toNNReal ω)
          (x - B.forcingIntegral s.toNNReal ω) := dotProduct_self_nonneg _
      have hid : dotProduct (x + B.forcingIntegral s.toNNReal ω)
            (x + B.forcingIntegral s.toNNReal ω) +
          dotProduct (x - B.forcingIntegral s.toNNReal ω)
            (x - B.forcingIntegral s.toNNReal ω) =
          2 * dotProduct x x +
            2 * dotProduct (B.forcingIntegral s.toNNReal ω) (B.forcingIntegral s.toNNReal ω) := by
        simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hF_bd : dotProduct (B.forcingIntegral s.toNNReal ω) (B.forcingIntegral s.toNNReal ω) ≤
        KF * T ^ 2 := by
      have h1 := hKF s.toNNReal hsT' ω
      rw [Real.coe_toNNReal s hs_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs.2 2) hKF_nn)
    linarith
  have hm_one : 1 + dotProduct (B.condMean s.toNNReal ω x) (B.condMean s.toNNReal ω x) ≤
      αm * (1 + dotProduct x x) := by
    have hx_nn : 0 ≤ dotProduct x x := dotProduct_self_nonneg x
    have hKFT : 0 ≤ KF * T ^ 2 := mul_nonneg hKF_nn (sq_nonneg T)
    dsimp only [αm]; nlinarith
  have hm_pow : (1 + dotProduct (B.condMean s.toNNReal ω x) (B.condMean s.toNNReal ω x)) ^ p ≤
      αm ^ p * (1 + dotProduct x x) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by have := dotProduct_self_nonneg (B.condMean s.toNNReal ω x); linarith)
      hm_one p
  have hmin_ge : cT * minQuadForm (gramianMat B ε.toNNReal ω) ≤
      minQuadForm (covMat B s.toNNReal ω) := by
    have h1 := hlb ε.toNNReal s.toNNReal T' hεs' hsT'
    rwa [hT'_coe] at h1
  have hsqrt_le : (Real.sqrt (minQuadForm (covMat B s.toNNReal ω)))⁻¹ ^ (d + n) ≤
      (Real.sqrt cT)⁻¹ ^ (d + n) *
        (1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (d + n)) := by
    have h1 : (Real.sqrt (minQuadForm (covMat B s.toNNReal ω)))⁻¹ ≤
        (Real.sqrt cT)⁻¹ * (Real.sqrt (minQuadForm (gramianMat B ε.toNNReal ω)))⁻¹ := by
      rw [← mul_inv, ← Real.sqrt_mul hcT_pos.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hcT_pos hKε_pos)) (Real.sqrt_le_sqrt hmin_ge)
    calc (Real.sqrt (minQuadForm (covMat B s.toNNReal ω)))⁻¹ ^ (d + n)
        ≤ ((Real.sqrt cT)⁻¹ *
            (Real.sqrt (minQuadForm (gramianMat B ε.toNNReal ω)))⁻¹) ^ (d + n) :=
          pow_le_pow_left₀ (by positivity) h1 (d + n)
      _ = (Real.sqrt cT)⁻¹ ^ (d + n) *
            (Real.sqrt (minQuadForm (gramianMat B ε.toNNReal ω)))⁻¹ ^ (d + n) := mul_pow _ _ _
      _ ≤ (Real.sqrt cT)⁻¹ ^ (d + n) *
            (1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (d + n)) :=
          mul_le_mul_of_nonneg_left
            (inv_sqrt_pow_le_one_add_inv_pow hKε_pos (d + n)) (by positivity)
  have hpos3 : 0 ≤ K₀ * (αm ^ p * (1 + dotProduct x x) ^ p) * (1 + M_C) ^ p := by
    have := dotProduct_self_nonneg x; positivity
  calc (1 + dotProduct y y) ^ p *
        ‖iteratedFDeriv ℝ n
          (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y‖
      ≤ K₀ * (1 + dotProduct (B.condMean s.toNNReal ω x) (B.condMean s.toNNReal ω x)) ^ p *
          (1 + M_C) ^ p * (Real.sqrt (minQuadForm (covMat B s.toNNReal ω)))⁻¹ ^ (d + n) := hbase
    _ ≤ K₀ * (αm ^ p * (1 + dotProduct x x) ^ p) * (1 + M_C) ^ p *
          (Real.sqrt (minQuadForm (covMat B s.toNNReal ω)))⁻¹ ^ (d + n) := by gcongr
    _ ≤ K₀ * (αm ^ p * (1 + dotProduct x x) ^ p) * (1 + M_C) ^ p *
          ((Real.sqrt cT)⁻¹ ^ (d + n) *
            (1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (d + n))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hpos3
    _ = K * (1 + dotProduct x x) ^ p *
          (1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (d + n)) := by
        dsimp only [K]; ring

/-- Uniform-in-time (`s ∈ [ε, T]`) polynomial-weighted bound on
`‖iteratedFDeriv ℝ n (B.transitionKernel s x) y‖`. -/
theorem BoundaryLangevinDiffusion.exists_uniform_weighted_norm_iteratedFDeriv_transitionKernel_le
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (n p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc ε T, ∀ x y : ι → ℝ,
      (1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ n (B.transitionKernel s x) y‖ ≤
        M * (1 + dotProduct x x) ^ p := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have hε' : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.mpr hε
  obtain ⟨K, hK_nn, hmaj⟩ := B.exists_uniform_gaussDensity_majorant hA₀ hX hε hεT n p
  let bd : MultiWienerSpace κ → ℝ := fun ω ↦
    1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (Fintype.card ι + n)
  have hbd_int : Integrable bd (multiWienerMeasure κ) :=
    (integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_gramianMat_pow hA₀ hX hε' (Fintype.card ι + n))
  have hbd_nn : ∀ᵐ ω ∂(multiWienerMeasure κ), 0 ≤ bd ω := by
    filter_upwards [B.ae_minQuadForm_gramianMat_pos hA₀ hX hε'] with ω hpos
    dsimp only [bd]; positivity
  let M : ℝ := K * ∫ ω, bd ω ∂(multiWienerMeasure κ)
  refine ⟨M, mul_nonneg hK_nn (integral_nonneg_of_ae hbd_nn), fun s hs x y ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
  have hy_pos : 0 < (1 + dotProduct y y) ^ p := by
    have := dotProduct_self_nonneg y; positivity
  rw [B.iteratedFDeriv_transitionKernel hA₀ hX hs_pos x y n]
  have hnorm_le : ‖∫ ω, iteratedFDeriv ℝ n
        (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y
        ∂(multiWienerMeasure κ)‖ ≤
      ∫ ω, ‖iteratedFDeriv ℝ n
        (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y‖
        ∂(multiWienerMeasure κ) := norm_integral_le_integral_norm _
  have hdom : Integrable (fun ω ↦ K * (1 + dotProduct x x) ^ p * bd ω) (multiWienerMeasure κ) :=
    hbd_int.const_mul (K * (1 + dotProduct x x) ^ p)
  have hpt : ∀ᵐ ω ∂(multiWienerMeasure κ),
      (1 + dotProduct y y) ^ p *
          ‖iteratedFDeriv ℝ n
            (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y‖ ≤
        K * (1 + dotProduct x x) ^ p * bd ω := by
    filter_upwards [hmaj] with ω hω; exact hω s hs x y
  have hint_norm : Integrable (fun ω ↦ ‖iteratedFDeriv ℝ n
      (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y‖)
      (multiWienerMeasure κ) := by
    refine (hdom.div_const ((1 + dotProduct y y) ^ p)).mono'
      (B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX hs_pos x y n).norm ?_
    filter_upwards [hpt] with ω hω
    rw [norm_norm, le_div_iff₀ hy_pos, mul_comm]
    exact hω
  calc (1 + dotProduct y y) ^ p *
        ‖∫ ω, iteratedFDeriv ℝ n
          (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y
          ∂(multiWienerMeasure κ)‖
      ≤ (1 + dotProduct y y) ^ p *
          ∫ ω, ‖iteratedFDeriv ℝ n
            (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y‖
            ∂(multiWienerMeasure κ) := mul_le_mul_of_nonneg_left hnorm_le hy_pos.le
    _ = ∫ ω, (1 + dotProduct y y) ^ p *
          ‖iteratedFDeriv ℝ n
            (gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω)) y‖
          ∂(multiWienerMeasure κ) := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, K * (1 + dotProduct x x) ^ p * bd ω ∂(multiWienerMeasure κ) :=
        integral_mono_ae (hint_norm.const_mul _) hdom hpt
    _ = M * (1 + dotProduct x x) ^ p := by
        rw [integral_const_mul]; dsimp only [M]; ring

/-- Uniform-in-time (`s ∈ [ε, T]`) polynomial-weighted bound on
`‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖`. -/
theorem BoundaryLangevinDiffusion.exists_uniform_weighted_norm_iteratedFDeriv_evolvedRho_le
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (n p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      (1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y‖ ≤ M := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    B.exists_uniform_weighted_norm_iteratedFDeriv_transitionKernel_le hA₀ hX hε hεT n p
  have hpoly_x : HasPolynomialGrowth (fun x : ι → ℝ ↦ (1 + dotProduct x x) ^ p) := by
    have hdot : HasPolynomialGrowth (fun x : ι → ℝ ↦ dotProduct x x) :=
      HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦ by
        simpa only [sq] using (isAdmissibleObservable_eval i).hasPolynomialGrowth.sq
    have hbase : HasPolynomialGrowth (fun x : ι → ℝ ↦ 1 + dotProduct x x) :=
      (hasPolynomialGrowth_const 1).add hdot
    have hpow : ∀ m : ℕ, HasPolynomialGrowth (fun x : ι → ℝ ↦ (1 + dotProduct x x) ^ m) := by
      intro m
      induction m with
      | zero => exact hasPolynomialGrowth_const (1 : ℝ)
      | succ k ih => simpa only [pow_succ] using ih.mul hbase
    exact hpow p
  have hcont_x : Continuous (fun x : ι → ℝ ↦ (1 + dotProduct x x) ^ p) := by
    refine (continuous_const.add ?_).pow p
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).fun_mul (continuous_apply i)
  have hint_x : Integrable (fun x : ι → ℝ ↦ (1 + dotProduct x x) ^ p * f₀ x)
      (gaussianRefMeasure ι B.TPlus) :=
    hf₀.2.2.2.1 hcont_x hpoly_x
  have hnn_x : ∀ x : ι → ℝ, 0 ≤ M₀ * ((1 + dotProduct x x) ^ p * f₀ x) := fun x ↦ by
    have := dotProduct_self_nonneg x; have := hf₀.2.1 x; positivity
  let M : ℝ := ∫ x, M₀ * ((1 + dotProduct x x) ^ p * f₀ x) ∂(gaussianRefMeasure ι B.TPlus)
  refine ⟨M, integral_nonneg hnn_x, fun s hs y ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
  have hy_pos : 0 < (1 + dotProduct y y) ^ p := by
    have := dotProduct_self_nonneg y; positivity
  rw [B.iteratedFDeriv_evolvedRho hA₀ hX hf₀ hs_pos y n]
  have hnorm_le := norm_integral_le_integral_norm (μ := gaussianRefMeasure ι B.TPlus)
    (fun x ↦ f₀ x • iteratedFDeriv ℝ n (B.transitionKernel s x) y)
  have hcont_kern : Continuous (fun x ↦ iteratedFDeriv ℝ n (B.transitionKernel s x) y) :=
    B.continuous_iteratedFDeriv_transitionKernel_x hA₀ hX hs_pos y n
  have hint_norm : Integrable
      (fun x ↦ ‖f₀ x • iteratedFDeriv ℝ n (B.transitionKernel s x) y‖)
      (gaussianRefMeasure ι B.TPlus) := by
    refine ((hint_x.const_mul M₀).div_const ((1 + dotProduct y y) ^ p)).mono'
      ((hf₀.1.continuous.smul hcont_kern).norm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x), le_div_iff₀ hy_pos]
    calc f₀ x * ‖iteratedFDeriv ℝ n (B.transitionKernel s x) y‖ * (1 + dotProduct y y) ^ p
        = f₀ x * ((1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ n (B.transitionKernel s x) y‖) := by
          ring
      _ ≤ f₀ x * (M₀ * (1 + dotProduct x x) ^ p) :=
          mul_le_mul_of_nonneg_left (hM₀ s hs x y) (hf₀.2.1 x).le
      _ = M₀ * ((1 + dotProduct x x) ^ p * f₀ x) := by ring
  calc (1 + dotProduct y y) ^ p *
        ‖∫ x, f₀ x • iteratedFDeriv ℝ n (B.transitionKernel s x) y
          ∂(gaussianRefMeasure ι B.TPlus)‖
      ≤ (1 + dotProduct y y) ^ p *
          ∫ x, ‖f₀ x • iteratedFDeriv ℝ n (B.transitionKernel s x) y‖
            ∂(gaussianRefMeasure ι B.TPlus) := mul_le_mul_of_nonneg_left hnorm_le hy_pos.le
    _ = ∫ x, (1 + dotProduct y y) ^ p *
          ‖f₀ x • iteratedFDeriv ℝ n (B.transitionKernel s x) y‖
          ∂(gaussianRefMeasure ι B.TPlus) := (integral_const_mul _ _).symm
    _ ≤ M := by
        refine integral_mono (hint_norm.const_mul _) (hint_x.const_mul M₀) fun x ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x)]
        calc (1 + dotProduct y y) ^ p * (f₀ x * ‖iteratedFDeriv ℝ n (B.transitionKernel s x) y‖)
            = f₀ x * ((1 + dotProduct y y) ^ p *
                ‖iteratedFDeriv ℝ n (B.transitionKernel s x) y‖) := by ring
          _ ≤ f₀ x * (M₀ * (1 + dotProduct x x) ^ p) :=
              mul_le_mul_of_nonneg_left (hM₀ s hs x y) (hf₀.2.1 x).le
          _ = M₀ * ((1 + dotProduct x x) ^ p * f₀ x) := by ring

/-- Joint continuity on `(0, ∞) × (ι → ℝ)` of
`(s, y) ↦ iteratedFDeriv ℝ n (B.transitionKernel s x) y` for fixed `x`. -/
private lemma continuousOn_iteratedFDeriv_transitionKernel
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (n : ℕ) (x : ι → ℝ) :
    ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ iteratedFDeriv ℝ n (B.transitionKernel q.1 x) q.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  intro ⟨s₀, y₀⟩ ⟨hs₀, _⟩
  have hs₀_pos : 0 < s₀ := hs₀
  let ε : ℝ := s₀ / 2
  let T : ℝ := s₀ + 1
  have hε : 0 < ε := half_pos hs₀_pos
  have hεT : ε ≤ T := by dsimp only [ε, T]; linarith
  have hε' : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.mpr hε
  obtain ⟨K, _, hmaj⟩ := B.exists_uniform_gaussDensity_majorant hA₀ hX hε hεT n 0
  let bd : MultiWienerSpace κ → ℝ := fun ω ↦
    K * (1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (Fintype.card ι + n))
  have hbd_int : Integrable bd (multiWienerMeasure κ) :=
    ((integrable_const (1 : ℝ)).add
      (B.integrable_inv_minQuadForm_gramianMat_pow hA₀ hX hε' (Fintype.card ι + n))).const_mul K
  let S : Set (ℝ × (ι → ℝ)) := Set.Icc ε T ×ˢ Set.univ
  have hS_cont : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦
        ∫ ω, iteratedFDeriv ℝ n
          (gaussDensity (B.condMean q.1.toNNReal ω x) (covMat B q.1.toNNReal ω)) q.2
          ∂(multiWienerMeasure κ)) S := by
    refine continuousOn_of_dominated (bound := bd) ?_ ?_ hbd_int ?_
    · intro q hq
      exact B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX
        (lt_of_lt_of_le hε hq.1.1) x q.2 n
    · intro q hq
      filter_upwards [hmaj] with ω hω
      simpa only [pow_zero, one_mul, mul_one] using hω q.1 hq.1 x q.2
    · filter_upwards [B.ae_forall_condMean_covMat_cont hA₀ hX,
        B.ae_forall_covMat_posDef hA₀ hX] with ω hcont hpos
      have hmap_cont : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦
          ((B.condMean q.1.toNNReal ω x, covMat B q.1.toNNReal ω), q.2)) S :=
        (((hcont.2.2.1 x).comp (continuous_real_toNNReal.comp continuous_fst)).prodMk
          (hcont.2.2.2.2.1.comp (continuous_real_toNNReal.comp continuous_fst))).prodMk
            continuous_snd |>.continuousOn
      have hmaps : Set.MapsTo (fun q : ℝ × (ι → ℝ) ↦
          ((B.condMean q.1.toNNReal ω x, covMat B q.1.toNNReal ω), q.2)) S
          ((Set.univ ×ˢ {C : Matrix ι ι ℝ | 0 < C.det}) ×ˢ Set.univ) := fun q hq ↦
        ⟨⟨trivial, (hpos q.1.toNNReal (Real.toNNReal_pos.mpr
          (lt_of_lt_of_le hε hq.1.1))).det_pos⟩, trivial⟩
      exact (continuousOn_iteratedFDeriv_gaussDensity (ι := ι) n).comp hmap_cont hmaps
  have hS_eq : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ iteratedFDeriv ℝ n (B.transitionKernel q.1 x) q.2) S :=
    hS_cont.congr fun q hq ↦
      B.iteratedFDeriv_transitionKernel hA₀ hX (lt_of_lt_of_le hε hq.1.1) x q.2 n
  have hmem : S ∈ 𝓝 (s₀, y₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by dsimp only [ε]; linarith) (by dsimp only [T]; linarith)) Filter.univ_mem
  exact (hS_eq.continuousAt hmem).continuousWithinAt

/-- Joint space–time continuity of `(s, y) ↦ iteratedFDeriv ℝ n (B.evolvedRho f₀ s) y`
on `(0, ∞) × (ι → ℝ)`. -/
theorem BoundaryLangevinDiffusion.continuousOn_iteratedFDeriv_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) (n : ℕ) :
    ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ iteratedFDeriv ℝ n (B.evolvedRho f₀ q.1) q.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  intro ⟨s₀, y₀⟩ ⟨hs₀, _⟩
  have hs₀_pos : 0 < s₀ := hs₀
  let ε : ℝ := s₀ / 2
  let T : ℝ := s₀ + 1
  have hε : 0 < ε := half_pos hs₀_pos
  have hεT : ε ≤ T := by dsimp only [ε, T]; linarith
  obtain ⟨M, _, hM⟩ :=
    B.exists_uniform_weighted_norm_iteratedFDeriv_transitionKernel_le hA₀ hX hε hεT n 0
  have hf₀_int : Integrable f₀ (gaussianRefMeasure ι B.TPlus) := by
    simpa only [one_mul] using
      hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
  let S : Set (ℝ × (ι → ℝ)) := Set.Icc ε T ×ˢ Set.univ
  have hS_cont : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦
        ∫ x, f₀ x • iteratedFDeriv ℝ n (B.transitionKernel q.1 x) q.2
          ∂(gaussianRefMeasure ι B.TPlus)) S := by
    refine continuousOn_of_dominated (bound := fun x ↦ M * f₀ x) ?_ ?_ (hf₀_int.const_mul M) ?_
    · intro q hq
      have hcont_x := B.continuous_iteratedFDeriv_transitionKernel_x hA₀ hX
        (lt_of_lt_of_le hε hq.1.1) q.2 n
      exact (hf₀.1.continuous.smul hcont_x).aestronglyMeasurable
    · intro q hq
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x), mul_comm]
      have hbd := hM q.1 hq.1 x q.2
      simp only [pow_zero, one_mul, mul_one] at hbd
      exact mul_le_mul_of_nonneg_right hbd (hf₀.2.1 x).le
    · refine ae_of_all _ fun x ↦ ?_
      have hsub : S ⊆ Set.Ioi 0 ×ˢ Set.univ := fun q hq ↦ ⟨lt_of_lt_of_le hε hq.1.1, trivial⟩
      exact ((continuousOn_iteratedFDeriv_transitionKernel B hA₀ hX n x).mono hsub).const_smul
        (f₀ x)
  have hS_eq : ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ iteratedFDeriv ℝ n (B.evolvedRho f₀ q.1) q.2) S :=
    hS_cont.congr fun q hq ↦
      B.iteratedFDeriv_evolvedRho hA₀ hX hf₀ (lt_of_lt_of_le hε hq.1.1) q.2 n
  have hmem : S ∈ 𝓝 (s₀, y₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by dsimp only [ε]; linarith) (by dsimp only [T]; linarith)) Filter.univ_mem
  exact (hS_eq.continuousAt hmem).continuousWithinAt

/-- Joint continuity of `(s, y) ↦ B.evolvedRho f₀ s y` on `(0, ∞) × (ι → ℝ)`. -/
theorem BoundaryLangevinDiffusion.continuousOn_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ B.evolvedRho f₀ q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have h := (continuous_eval_const (0 : Fin 0 → ι → ℝ)).comp_continuousOn
    (B.continuousOn_iteratedFDeriv_evolvedRho hA₀ hX hf₀ 0)
  exact h.congr fun q _ ↦ by simp [iteratedFDeriv_zero_apply]

/-- Joint continuity of `(s, y) ↦ coordPartial i (B.evolvedRho f₀ s) y` on `(0, ∞) × (ι → ℝ)`. -/
theorem BoundaryLangevinDiffusion.continuousOn_coordPartial_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) (i : ι) :
    ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ coordPartial i (B.evolvedRho f₀ q.1) q.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have h := (continuous_eval_const (fun _ : Fin 1 ↦ Pi.single i (1 : ℝ))).comp_continuousOn
    (B.continuousOn_iteratedFDeriv_evolvedRho hA₀ hX hf₀ 1)
  refine h.congr fun q hq ↦ ?_
  have hd := ((B.contDiff_evolvedRho hA₀ hX hf₀ hq.1.le).differentiable (by simp)) q.2
  exact coordPartial_eq_iteratedFDeriv_one hd i

/-- Joint continuity of `(s, y) ↦ coordPartial j (coordPartial i (B.evolvedRho f₀ s)) y`
on `(0, ∞) × (ι → ℝ)`. -/
theorem BoundaryLangevinDiffusion.continuousOn_coordPartial_coordPartial_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) (i j : ι) :
    ContinuousOn
      (fun q : ℝ × (ι → ℝ) ↦ coordPartial j (coordPartial i (B.evolvedRho f₀ q.1)) q.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have h := (continuous_eval_const
      (![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] : Fin 2 → ι → ℝ)).comp_continuousOn
    (B.continuousOn_iteratedFDeriv_evolvedRho hA₀ hX hf₀ 2)
  refine h.congr fun q hq ↦ ?_
  have hc2 : ContDiff ℝ 2 (B.evolvedRho f₀ q.1) :=
    (B.contDiff_evolvedRho hA₀ hX hf₀ hq.1.le).of_le (by simp)
  exact coordPartial_coordPartial_eq_iteratedFDeriv_two hc2 i j q.2

/-- Joint continuity of `(s, y) ↦ B.evolvedDensity f₀ s y` on `(0, ∞) × (ι → ℝ)`. -/
theorem BoundaryLangevinDiffusion.continuousOn_evolvedDensity
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ B.evolvedDensity f₀ q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hden : ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ gaussianRefDensity ι B.TPlus q.2)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    ((contDiff_gaussianRefDensity B.TPlus).continuous.comp continuous_snd).continuousOn
  refine ((B.continuousOn_evolvedRho hA₀ hX hf₀).div hden
    (fun q _ ↦ (gaussianRefDensity_pos B.TPlus_ne_zero q.2).ne')).congr fun q hq ↦ ?_
  exact B.evolvedDensity_of_pos f₀ hq.1 q.2

end UniformDerivativeBounds

/-! ### Section 3: Uniform Gaussian Lower Bounds and Relative-Entropy Integrability -/

section GaussianLowerBoundAndLog

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
/-- Positive `gaussianRefMeasure ι T` mass of the unit cube `[-1, 1]^ι` when `T ≠ 0`. -/
private lemma gaussianRefMeasure_unitCube_pos {T : ℝ≥0} (hT : T ≠ 0) :
    0 < (gaussianRefMeasure ι T (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1)).toReal := by
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1
  have hmeas_lt_top : gaussianRefMeasure ι T K ≠ ⊤ := measure_ne_top _ K
  refine ENNReal.toReal_pos ?_ hmeas_lt_top
  rw [gaussianRefMeasure_eq_withDensity hT, withDensity_apply _
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  intro hzero
  have hm_g : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (gaussianRefDensity ι T x)) :=
    (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal
  have hzero_ae : ∀ᵐ y ∂(volume.restrict K),
      ENNReal.ofReal (gaussianRefDensity ι T y) = 0 :=
    (lintegral_eq_zero_iff hm_g).mp hzero
  have hvol_pos : (volume : Measure (ι → ℝ)) K ≠ 0 := by
    have hvol : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) := rfl
    rw [hvol, Measure.pi_pi]
    have hcard : ∀ i : ι, (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := fun _ ↦ by
      rw [Real.volume_Icc]; norm_num
    rw [Finset.prod_congr rfl fun i _ ↦ hcard i, Finset.prod_const]
    exact pow_ne_zero _ (by simp)
  have hne : volume.restrict K ≠ 0 := by
    intro h0
    have hK : volume.restrict K Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ] at hK
    exact hvol_pos hK
  obtain ⟨y, hy⟩ := @Filter.Eventually.exists _ _ _ (ae_neBot.mpr hne) hzero_ae
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (gaussianRefDensity ι T y) :=
    ENNReal.ofReal_pos.mpr (gaussianRefDensity_pos hT y)
  exact hpos.ne' hy

/-- Uniform-in-time (`s ∈ [ε, T]`) Gaussian lower bound for `B.evolvedRho f₀ s y`. -/
theorem BoundaryLangevinDiffusion.exists_uniform_gaussian_lower_bound_evolvedRho
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      c * Real.exp (-A * (1 + dotProduct y y)) ≤ B.evolvedRho f₀ s y := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have hε' : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.mpr hε
  let T' : ℝ≥0 := T.toNNReal
  have hT'_coe : (T' : ℝ) = T := Real.coe_toNNReal T (hε.le.trans hεT)
  let d : ℕ := Fintype.card ι
  let E : ℕ → Set (MultiWienerSpace κ) := fun n ↦
    {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ minQuadForm (gramianMat B ε.toNNReal ω)}
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    (continuous_minQuadForm.measurable.comp (B.measurable_gramianMat ε.toNNReal))
      measurableSet_Ici
  have hpos_union : ∃ n₀ : ℕ, multiWienerMeasure κ (E n₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hnull : multiWienerMeasure κ (⋃ n : ℕ, E n) = 0 := measure_iUnion_null hall
    have hsub : {ω | 0 < minQuadForm (gramianMat B ε.toNNReal ω)} ⊆ ⋃ n : ℕ, E n := by
      intro ω hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < minQuadForm (gramianMat B ε.toNNReal ω)
        from hω)
      exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
    have hnull_pos : multiWienerMeasure κ {ω | 0 < minQuadForm (gramianMat B ε.toNNReal ω)} = 0 :=
      measure_mono_null hsub hnull
    have hcompl : multiWienerMeasure κ
        {ω | ¬ 0 < minQuadForm (gramianMat B ε.toNNReal ω)} = 0 :=
      ae_iff.mp (B.ae_minQuadForm_gramianMat_pos hA₀ hX hε')
    have huniv : (Set.univ : Set (MultiWienerSpace κ)) =
        {ω | 0 < minQuadForm (gramianMat B ε.toNNReal ω)} ∪
          {ω | ¬ 0 < minQuadForm (gramianMat B ε.toNNReal ω)} := by
      ext ω; exact ⟨fun _ ↦ em _, fun _ ↦ trivial⟩
    have h1 : multiWienerMeasure κ Set.univ = 0 := by
      rw [huniv]; exact measure_union_null hnull_pos hcompl
    rw [measure_univ] at h1
    exact one_ne_zero h1
  obtain ⟨n₀, hn₀_ne⟩ := hpos_union
  let δ₀ : ℝ := (1 : ℝ) / ((n₀ : ℝ) + 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let Good : MultiWienerSpace κ → Prop := fun ω ↦
    (∀ (t : ℝ≥0) (v : ι → ℝ),
      dotProduct ((flowMat B t ω).mulVec v) ((flowMat B t ω).mulVec v) ≤ dotProduct v v) ∧
    (∀ (t : ℝ≥0) (v : ι → ℝ),
      dotProduct v ((covMat B t ω).mulVec v) ≤
        max (B.TMinus : ℝ) (B.TPlus : ℝ) * dotProduct v v) ∧
    (∀ (e t U : ℝ≥0), e ≤ t → t ≤ U →
      Real.exp (-(B.scale * B.γTilde * (U : ℝ))) * minQuadForm (gramianMat B e ω) ≤
        minQuadForm (covMat B t ω)) ∧
    (∀ t : ℝ≥0, 0 < t → (covMat B t ω).PosDef)
  have hGood_ae : ∀ᵐ ω ∂(multiWienerMeasure κ), Good ω := by
    filter_upwards [ae_forall_flowMat_props B hA₀ hX,
      ae_forall_covMat_identity_and_bounds B hA₀ hX,
      B.ae_forall_covMat_minQuadForm_ge hA₀ hX, B.ae_forall_covMat_posDef hA₀ hX] with
      ω hflow hcov hlb hpos
    exact ⟨fun t v ↦ (hflow.2.2.2.2.2.1 t v).2.1, fun t v ↦ (hcov t).2 v |>.2.2.2, hlb, hpos⟩
  let N : Set (MultiWienerSpace κ) := toMeasurable (multiWienerMeasure κ) {ω | ¬ Good ω}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : multiWienerMeasure κ N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hGood_ae
  let Aω : Set (MultiWienerSpace κ) := E n₀ \ N
  have hAω_meas : MeasurableSet Aω := (hE_meas n₀).diff hN_meas
  have hAω_pos : 0 < (multiWienerMeasure κ Aω).toReal := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ Aω)
    rw [measure_sdiff_null hN_zero]; exact hn₀_ne
  let Kx : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1
  have hKx_compact : IsCompact Kx := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKx_ne : Kx.Nonempty := ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨x₀, _, hx₀_min⟩ := hKx_compact.exists_isMinOn hKx_ne hf₀.1.continuous.continuousOn
  have hf_min_pos : 0 < f₀ x₀ := hf₀.2.1 x₀
  obtain ⟨KF, hKF_nn, hKF⟩ := B.exists_forcingIntegral_dot_le_mul_sq T'
  let M_C : ℝ := max (B.TMinus : ℝ) (B.TPlus : ℝ)
  have hMC_pos : 0 < M_C :=
    lt_of_lt_of_le (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)) (le_max_right _ _)
  let δ₁ : ℝ := Real.exp (-(B.scale * B.γTilde * T)) * δ₀
  have hδ₁_pos : 0 < δ₁ := mul_pos (Real.exp_pos _) hδ₀_pos
  let c₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt (M_C ^ d))⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  let A : ℝ := δ₁⁻¹ * (1 + 2 * (d : ℝ) + 2 * KF * T ^ 2)
  have hA_nn : 0 ≤ A := by positivity
  have hgd_lb : ∀ s ∈ Set.Icc ε T, ∀ x ∈ Kx, ∀ ω ∈ Aω, ∀ y : ι → ℝ,
      c₀ * Real.exp (-A * (1 + dotProduct y y)) ≤
        gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω) y := by
    intro s hs x hx ω hω y
    have hGood_ω : Good ω := by
      by_contra hng
      exact hω.2 (subset_toMeasurable (multiWienerMeasure κ) {ω | ¬ Good ω} hng)
    have hKε_ge : δ₀ ≤ minQuadForm (gramianMat B ε.toNNReal ω) := hω.1
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
    have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs_pos
    have hεs' : ε.toNNReal ≤ s.toNNReal := Real.toNNReal_le_toNNReal hs.1
    have hsT' : s.toNNReal ≤ T' := Real.toNNReal_le_toNNReal hs.2
    have hC : (covMat B s.toNNReal ω).PosDef := hGood_ω.2.2.2 s.toNNReal hs'
    have hdet_le : (covMat B s.toNNReal ω).det ≤ M_C ^ d :=
      det_le_pow_of_quad_le hC (hGood_ω.2.1 s.toNNReal)
    have hdet_inv : (Real.sqrt (M_C ^ d))⁻¹ ≤ (Real.sqrt (covMat B s.toNNReal ω).det)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hC.det_pos) (Real.sqrt_le_sqrt hdet_le)
    have hmin_ge : δ₁ ≤ minQuadForm (covMat B s.toNNReal ω) := by
      have h1 := hGood_ω.2.2.1 ε.toNNReal s.toNNReal T' hεs' hsT'
      rw [hT'_coe] at h1
      calc δ₁ = Real.exp (-(B.scale * B.γTilde * T)) * δ₀ := rfl
        _ ≤ Real.exp (-(B.scale * B.γTilde * T)) * minQuadForm (gramianMat B ε.toNNReal ω) :=
            mul_le_mul_of_nonneg_left hKε_ge (Real.exp_pos _).le
        _ ≤ minQuadForm (covMat B s.toNNReal ω) := h1
    have hx_dot : dotProduct x x ≤ (d : ℝ) := by
      calc dotProduct x x = ∑ i : ι, x i ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
        _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have habs : |x i| ≤ 1 := abs_le.mpr (hx i (Set.mem_univ i))
            nlinarith [sq_abs (x i), abs_nonneg (x i)]
        _ = (d : ℝ) := by simp [d]
    have hm_dot : dotProduct (B.condMean s.toNNReal ω x) (B.condMean s.toNNReal ω x) ≤
        2 * (d : ℝ) + 2 * KF * T ^ 2 := by
      rw [BoundaryLangevinDiffusion.condMean_def]
      have h1 := hGood_ω.1 s.toNNReal (x + B.forcingIntegral s.toNNReal ω)
      have h2 : dotProduct (x + B.forcingIntegral s.toNNReal ω)
          (x + B.forcingIntegral s.toNNReal ω) ≤
          2 * dotProduct x x +
            2 * dotProduct (B.forcingIntegral s.toNNReal ω) (B.forcingIntegral s.toNNReal ω) := by
        have hsub : 0 ≤ dotProduct (x - B.forcingIntegral s.toNNReal ω)
            (x - B.forcingIntegral s.toNNReal ω) := dotProduct_self_nonneg _
        have hid : dotProduct (x + B.forcingIntegral s.toNNReal ω)
              (x + B.forcingIntegral s.toNNReal ω) +
            dotProduct (x - B.forcingIntegral s.toNNReal ω)
              (x - B.forcingIntegral s.toNNReal ω) =
            2 * dotProduct x x +
              2 * dotProduct (B.forcingIntegral s.toNNReal ω) (B.forcingIntegral s.toNNReal ω) := by
          simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      have hF_bd : dotProduct (B.forcingIntegral s.toNNReal ω) (B.forcingIntegral s.toNNReal ω) ≤
          KF * T ^ 2 := by
        have h3 := hKF s.toNNReal hsT' ω
        rw [Real.coe_toNNReal s hs_pos.le] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs.2 2) hKF_nn)
      linarith
    have hdiff_dot : dotProduct (y - B.condMean s.toNNReal ω x)
        (y - B.condMean s.toNNReal ω x) ≤
        2 * dotProduct y y + 2 * dotProduct (B.condMean s.toNNReal ω x)
          (B.condMean s.toNNReal ω x) := by
      have hsub : 0 ≤ dotProduct (y + B.condMean s.toNNReal ω x)
          (y + B.condMean s.toNNReal ω x) := dotProduct_self_nonneg _
      have hid : dotProduct (y - B.condMean s.toNNReal ω x) (y - B.condMean s.toNNReal ω x) +
          dotProduct (y + B.condMean s.toNNReal ω x) (y + B.condMean s.toNNReal ω x) =
          2 * dotProduct y y +
            2 * dotProduct (B.condMean s.toNNReal ω x) (B.condMean s.toNNReal ω x) := by
        simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hquad_le : (1 / 2 : ℝ) * dotProduct (y - B.condMean s.toNNReal ω x)
        ((covMat B s.toNNReal ω)⁻¹.mulVec (y - B.condMean s.toNNReal ω x)) ≤
        A * (1 + dotProduct y y) := by
      have hinv_le : (minQuadForm (covMat B s.toNNReal ω))⁻¹ ≤ δ₁⁻¹ := inv_anti₀ hδ₁_pos hmin_ge
      have hq := dotProduct_inv_mulVec_le hC (y - B.condMean s.toNNReal ω x)
      have hnn_diff : 0 ≤ dotProduct (y - B.condMean s.toNNReal ω x)
          (y - B.condMean s.toNNReal ω x) := dotProduct_self_nonneg _
      have hstep : dotProduct (y - B.condMean s.toNNReal ω x)
          ((covMat B s.toNNReal ω)⁻¹.mulVec (y - B.condMean s.toNNReal ω x)) ≤
          δ₁⁻¹ * (2 * dotProduct y y + 2 * (2 * (d : ℝ) + 2 * KF * T ^ 2)) := by
        calc dotProduct (y - B.condMean s.toNNReal ω x)
              ((covMat B s.toNNReal ω)⁻¹.mulVec (y - B.condMean s.toNNReal ω x))
            ≤ (minQuadForm (covMat B s.toNNReal ω))⁻¹ *
                dotProduct (y - B.condMean s.toNNReal ω x) (y - B.condMean s.toNNReal ω x) := hq
          _ ≤ δ₁⁻¹ * dotProduct (y - B.condMean s.toNNReal ω x)
                (y - B.condMean s.toNNReal ω x) := mul_le_mul_of_nonneg_right hinv_le hnn_diff
          _ ≤ δ₁⁻¹ * (2 * dotProduct y y + 2 * (2 * (d : ℝ) + 2 * KF * T ^ 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hδ₁_pos.le)
      have hy_nn : 0 ≤ dotProduct y y := dotProduct_self_nonneg y
      have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have hF_nn : 0 ≤ KF * T ^ 2 := by positivity
      have hinv_nn : 0 ≤ δ₁⁻¹ := inv_nonneg.mpr hδ₁_pos.le
      have hhalf : (1 / 2 : ℝ) *
          (δ₁⁻¹ * (2 * dotProduct y y + 2 * (2 * (d : ℝ) + 2 * KF * T ^ 2))) ≤
          A * (1 + dotProduct y y) := by
        dsimp only [A]
        have hlin : dotProduct y y + (2 * (d : ℝ) + 2 * KF * T ^ 2) ≤
            (1 + 2 * (d : ℝ) + 2 * KF * T ^ 2) * (1 + dotProduct y y) := by nlinarith
        calc (1 / 2 : ℝ) * (δ₁⁻¹ * (2 * dotProduct y y + 2 * (2 * (d : ℝ) + 2 * KF * T ^ 2)))
            = δ₁⁻¹ * (dotProduct y y + (2 * (d : ℝ) + 2 * KF * T ^ 2)) := by ring
          _ ≤ δ₁⁻¹ * ((1 + 2 * (d : ℝ) + 2 * KF * T ^ 2) * (1 + dotProduct y y)) :=
              mul_le_mul_of_nonneg_left hlin hinv_nn
          _ = δ₁⁻¹ * (1 + 2 * (d : ℝ) + 2 * KF * T ^ 2) * (1 + dotProduct y y) := by ring
      linarith
    rw [gaussDensity_apply]
    have hpre : c₀ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Real.sqrt (covMat B s.toNNReal ω).det)⁻¹ :=
      mul_le_mul_of_nonneg_left hdet_inv (by positivity)
    have hexp : Real.exp (-A * (1 + dotProduct y y)) ≤
        Real.exp (-(1 / 2 : ℝ) * dotProduct (y - B.condMean s.toNNReal ω x)
          ((covMat B s.toNNReal ω)⁻¹.mulVec (y - B.condMean s.toNNReal ω x))) := by
      refine Real.exp_le_exp.mpr ?_; linarith
    exact mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
  have hKx_pos : 0 < (gaussianRefMeasure ι B.TPlus Kx).toReal :=
    gaussianRefMeasure_unitCube_pos B.TPlus_ne_zero
  let c : ℝ := f₀ x₀ * (gaussianRefMeasure ι B.TPlus Kx).toReal *
    (c₀ * (multiWienerMeasure κ Aω).toReal)
  refine ⟨c, A, by positivity, hA_nn, fun s hs y ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
  have hkern_lb : ∀ x ∈ Kx,
      c₀ * (multiWienerMeasure κ Aω).toReal * Real.exp (-A * (1 + dotProduct y y)) ≤
        B.transitionKernel s x y := fun x hx ↦ by
    rw [BoundaryLangevinDiffusion.transitionKernel_apply]
    have hint_ω : Integrable (fun ω ↦
        gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω) y)
        (multiWienerMeasure κ) := by
      obtain ⟨M₁, _, hM₁⟩ := B.exists_uniform_gaussDensity_majorant hA₀ hX hε hεT 0 0
      have hbd : Integrable (fun ω ↦
          M₁ * (1 + (minQuadForm (gramianMat B ε.toNNReal ω))⁻¹ ^ (d + 0)))
          (multiWienerMeasure κ) :=
        ((integrable_const (1 : ℝ)).add
          (B.integrable_inv_minQuadForm_gramianMat_pow hA₀ hX hε' (d + 0))).const_mul M₁
      refine hbd.mono' ?_ ?_
      · have hm0 := B.aestronglyMeasurable_iteratedFDeriv_gaussDensity_omega hA₀ hX hs_pos x y 0
        refine ((continuous_eval_const (0 : Fin 0 → ι → ℝ)).comp_aestronglyMeasurable hm0).congr
          (ae_of_all _ fun ω ↦ by simp [iteratedFDeriv_zero_apply])
      · filter_upwards [hM₁] with ω hω
        have h1 := hω s hs x y
        simp only [pow_zero, one_mul, mul_one, norm_iteratedFDeriv_zero] at h1
        exact h1
    have hnn_ω : ∀ᵐ ω ∂(multiWienerMeasure κ),
        0 ≤ gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω) y := by
      filter_upwards [B.ae_forall_covMat_posDef hA₀ hX] with ω hpos
      exact gaussDensity_nonneg (hpos s.toNNReal (Real.toNNReal_pos.mpr hs_pos)) y
    have hset_le : ∫ ω in Aω, c₀ * Real.exp (-A * (1 + dotProduct y y)) ∂(multiWienerMeasure κ) ≤
        ∫ ω in Aω, gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω) y
          ∂(multiWienerMeasure κ) :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top _ Aω)) hint_ω.integrableOn hAω_meas
        fun ω hω ↦ hgd_lb s hs x hx ω hω y
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at hset_le
    have hle_full := setIntegral_le_integral hint_ω hnn_ω (s := Aω)
    calc c₀ * (multiWienerMeasure κ Aω).toReal * Real.exp (-A * (1 + dotProduct y y))
        = (multiWienerMeasure κ Aω).toReal * (c₀ * Real.exp (-A * (1 + dotProduct y y))) := by ring
      _ ≤ ∫ ω in Aω, gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω) y
            ∂(multiWienerMeasure κ) := hset_le
      _ ≤ ∫ ω, gaussDensity (B.condMean s.toNNReal ω x) (covMat B s.toNNReal ω) y
            ∂(multiWienerMeasure κ) := hle_full
  rw [B.evolvedRho_of_pos f₀ hs_pos y]
  have hint_x : Integrable (fun x ↦ f₀ x * B.transitionKernel s x y)
      (gaussianRefMeasure ι B.TPlus) := by
    obtain ⟨M₀, _, hM₀⟩ := B.exists_norm_iteratedFDeriv_transitionKernel_le hA₀ hX hs_pos 0
    have hf₀_int : Integrable f₀ (gaussianRefMeasure ι B.TPlus) := by
      simpa only [one_mul] using hf₀.2.2.2.1 continuous_const (hasPolynomialGrowth_const 1)
    have hcont_k : Continuous (fun x ↦ B.transitionKernel s x y) := by
      have hc0 := (continuous_eval_const (0 : Fin 0 → ι → ℝ)).comp
        (B.continuous_iteratedFDeriv_transitionKernel_x hA₀ hX hs_pos y 0)
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using hc0
    refine (hf₀_int.const_mul M₀).mono' (hf₀.1.continuous.mul hcont_k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hf₀.2.1 x), mul_comm]
    have h0 := hM₀ x y
    rw [norm_iteratedFDeriv_zero] at h0
    exact mul_le_mul_of_nonneg_right h0 (hf₀.2.1 x).le
  have hnn_x : ∀ᵐ x ∂(gaussianRefMeasure ι B.TPlus), 0 ≤ f₀ x * B.transitionKernel s x y :=
    ae_of_all _ fun x ↦ mul_nonneg (hf₀.2.1 x).le (B.transitionKernel_pos hA₀ hX hs_pos x y).le
  have hKx_meas : MeasurableSet Kx := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hset_x : ∫ _x in Kx,
      f₀ x₀ * (c₀ * (multiWienerMeasure κ Aω).toReal * Real.exp (-A * (1 + dotProduct y y)))
      ∂(gaussianRefMeasure ι B.TPlus) ≤
      ∫ x in Kx, f₀ x * B.transitionKernel s x y ∂(gaussianRefMeasure ι B.TPlus) :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top _ Kx)) hint_x.integrableOn hKx_meas
      fun x hx ↦ mul_le_mul (hx₀_min hx) (hkern_lb x hx) (by positivity) (hf₀.2.1 x).le
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hset_x
  have hfull_x := setIntegral_le_integral hint_x hnn_x (s := Kx)
  calc c * Real.exp (-A * (1 + dotProduct y y))
      = (gaussianRefMeasure ι B.TPlus Kx).toReal *
          (f₀ x₀ * (c₀ * (multiWienerMeasure κ Aω).toReal *
            Real.exp (-A * (1 + dotProduct y y)))) := by dsimp only [c]; ring
    _ ≤ ∫ x in Kx, f₀ x * B.transitionKernel s x y ∂(gaussianRefMeasure ι B.TPlus) := hset_x
    _ ≤ ∫ x, f₀ x * B.transitionKernel s x y ∂(gaussianRefMeasure ι B.TPlus) := hfull_x

/-- Uniform-in-time (`s ∈ [ε, T]`) quadratic bound on `|Real.log (B.evolvedDensity f₀ s y)|`. -/
theorem BoundaryLangevinDiffusion.exists_uniform_abs_log_evolvedDensity_le
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc ε T, ∀ y : ι → ℝ,
      |Real.log (B.evolvedDensity f₀ s y)| ≤ C * (1 + dotProduct y y) := by
  obtain ⟨M₀, _, hM₀⟩ :=
    B.exists_uniform_weighted_norm_iteratedFDeriv_evolvedRho_le hA₀ hX hf₀ hε hεT 0 0
  obtain ⟨c, A, hc_pos, hA_nn, hlb⟩ :=
    B.exists_uniform_gaussian_lower_bound_evolvedRho hA₀ hX hf₀ hε hεT
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let cPlus : ℝ := (2 * Real.pi * (B.TPlus : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2)
  have hTp_pos : (0 : ℝ) < B.TPlus := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)
  have hcPlus_pos : 0 < cPlus := by positivity
  let C₁ : ℝ := |Real.log (M / cPlus)| + (2 * (B.TPlus : ℝ))⁻¹
  let C₂ : ℝ := |Real.log (c / cPlus)| + A
  let C : ℝ := max C₁ C₂
  refine ⟨C, by positivity, fun s hs y ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
  have hf_eq : B.evolvedDensity f₀ s y = B.evolvedRho f₀ s y / gaussianRefDensity ι B.TPlus y :=
    B.evolvedDensity_of_pos f₀ hs_pos y
  have hg_eq : gaussianRefDensity ι B.TPlus y =
      cPlus * Real.exp (-(1 / (2 * (B.TPlus : ℝ))) * dotProduct y y) := by
    rw [gaussianRefDensity_eq_exp_halfSumSq B.TPlus_ne_zero y, halfSumSq_def]
    congr 2
    have hdot : dotProduct y y = ∑ i : ι, y i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (y i)).symm
    rw [hdot]; ring
  have hrho_pos : 0 < B.evolvedRho f₀ s y := B.evolvedRho_pos hA₀ hX hf₀ hs_pos.le y
  have hg_pos : 0 < gaussianRefDensity ι B.TPlus y := gaussianRefDensity_pos B.TPlus_ne_zero y
  have hy_nn : 0 ≤ dotProduct y y := dotProduct_self_nonneg y
  have hrho_le : B.evolvedRho f₀ s y ≤ M := by
    have h0 := hM₀ s hs y
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      abs_of_pos hrho_pos] at h0
    exact h0.trans (le_max_right _ _)
  have hlog_ub : Real.log (B.evolvedDensity f₀ s y) ≤ C * (1 + dotProduct y y) := by
    have hdiv_le : B.evolvedDensity f₀ s y ≤
        (M / cPlus) * Real.exp ((1 / (2 * (B.TPlus : ℝ))) * dotProduct y y) := by
      rw [hf_eq, hg_eq, div_mul_eq_div_div]
      have h1 : B.evolvedRho f₀ s y / cPlus ≤ M / cPlus :=
        div_le_div_of_nonneg_right hrho_le hcPlus_pos.le
      calc B.evolvedRho f₀ s y / cPlus /
              Real.exp (-(1 / (2 * (B.TPlus : ℝ))) * dotProduct y y)
          = B.evolvedRho f₀ s y / cPlus *
              Real.exp ((1 / (2 * (B.TPlus : ℝ))) * dotProduct y y) := by
            rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
        _ ≤ (M / cPlus) * Real.exp ((1 / (2 * (B.TPlus : ℝ))) * dotProduct y y) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hlog := Real.log_le_log (B.evolvedDensity_pos hA₀ hX hf₀ hs_pos.le y) hdiv_le
    rw [Real.log_mul (div_pos hM_pos hcPlus_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hle1 : Real.log (M / cPlus) ≤ |Real.log (M / cPlus)| := le_abs_self _
    have hinv_nn : 0 ≤ (2 * (B.TPlus : ℝ))⁻¹ := by positivity
    have hle2 : Real.log (M / cPlus) + (1 / (2 * (B.TPlus : ℝ))) * dotProduct y y ≤
        C₁ * (1 + dotProduct y y) := by
      dsimp only [C₁]; rw [one_div]; nlinarith [abs_nonneg (Real.log (M / cPlus))]
    exact hlog.trans (hle2.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by linarith)))
  have hlog_lb : -(C * (1 + dotProduct y y)) ≤ Real.log (B.evolvedDensity f₀ s y) := by
    have hg_le : gaussianRefDensity ι B.TPlus y ≤ cPlus := by
      rw [hg_eq]
      have hinv_nn : 0 ≤ 1 / (2 * (B.TPlus : ℝ)) := by positivity
      have hexp : Real.exp (-(1 / (2 * (B.TPlus : ℝ))) * dotProduct y y) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      calc cPlus * Real.exp (-(1 / (2 * (B.TPlus : ℝ))) * dotProduct y y)
          ≤ cPlus * 1 := mul_le_mul_of_nonneg_left hexp hcPlus_pos.le
        _ = cPlus := mul_one _
    have hdiv_ge : (c / cPlus) * Real.exp (-A * (1 + dotProduct y y)) ≤
        B.evolvedDensity f₀ s y := by
      rw [hf_eq]
      calc (c / cPlus) * Real.exp (-A * (1 + dotProduct y y))
          = (c * Real.exp (-A * (1 + dotProduct y y))) / cPlus := by ring
        _ ≤ B.evolvedRho f₀ s y / cPlus := div_le_div_of_nonneg_right (hlb s hs y) hcPlus_pos.le
        _ ≤ B.evolvedRho f₀ s y / gaussianRefDensity ι B.TPlus y :=
            div_le_div_of_nonneg_left hrho_pos.le hg_pos hg_le
    have hlog := Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_mul (div_pos hc_pos hcPlus_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hge1 : -|Real.log (c / cPlus)| ≤ Real.log (c / cPlus) := neg_abs_le _
    have hge2 : -(C₂ * (1 + dotProduct y y)) ≤
        Real.log (c / cPlus) + -A * (1 + dotProduct y y) := by
      dsimp only [C₂]; nlinarith [abs_nonneg (Real.log (c / cPlus))]
    have hge3 : -(C * (1 + dotProduct y y)) ≤ -(C₂ * (1 + dotProduct y y)) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by linarith))
    exact hge3.trans (hge2.trans hlog)
  exact abs_le.mpr ⟨hlog_lb, hlog_ub⟩

/-- Relative entropy integrability `Integrable (fun y ↦ f_t y * log (f_t y)) ν_{T_+}` for all
`t ≥ 0`. -/
theorem BoundaryLangevinDiffusion.integrable_evolvedDensity_mul_log
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsAdmissibleInitialDensity B.TPlus f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y ↦ B.evolvedDensity f₀ t y * Real.log (B.evolvedDensity f₀ t y))
      (gaussianRefMeasure ι B.TPlus) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa only [BoundaryLangevinDiffusion.evolvedDensity_zero] using hf₀.2.2.2.2
  · obtain ⟨C, _, hC⟩ :=
      B.exists_uniform_abs_log_evolvedDensity_le hA₀ hX hf₀ ht_pos le_rfl
    have hcont_G : Continuous (fun y : ι → ℝ ↦ C * (1 + dotProduct y y)) :=
      continuous_const.mul (continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).fun_mul (continuous_apply i)))
    have hpoly_G : HasPolynomialGrowth (fun y : ι → ℝ ↦ C * (1 + dotProduct y y)) := by
      have hdot : HasPolynomialGrowth (fun y : ι → ℝ ↦ dotProduct y y) :=
        HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦ by
          simpa only [sq] using (isAdmissibleObservable_eval i).hasPolynomialGrowth.sq
      exact ((hasPolynomialGrowth_const 1).add hdot).const_mul C
    have hdom : Integrable (fun y ↦ C * (1 + dotProduct y y) * B.evolvedDensity f₀ t y)
        (gaussianRefMeasure ι B.TPlus) :=
      (B.integrable_evolvedMeasure_of_hasPolynomialGrowth hA₀ hX hf₀ hcont_G hpoly_G ht).2.1
    have hf_cont : Continuous (B.evolvedDensity f₀ t) :=
      (B.contDiff_evolvedDensity hA₀ hX hf₀ ht).continuous
    have hmeas : AEStronglyMeasurable
        (fun y ↦ B.evolvedDensity f₀ t y * Real.log (B.evolvedDensity f₀ t y))
        (gaussianRefMeasure ι B.TPlus) :=
      (hf_cont.mul (hf_cont.log fun y ↦
        (B.evolvedDensity_pos hA₀ hX hf₀ ht y).ne')).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (B.evolvedDensity_pos hA₀ hX hf₀ ht y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t ⟨le_rfl, le_rfl⟩ y)
      (B.evolvedDensity_pos hA₀ hX hf₀ ht y).le

end GaussianLowerBoundAndLog

end ProbabilityTheory
