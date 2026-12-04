/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixApprox
public import PaperLib.Geometry.IndexTheory.RoughLaplacianFrame

/-!
# Regular Kernel Families and Kernel Composition Operations

Defines general orthonormal-frame kernel coordinates `formKernelToExtCoord`, patch-level
coordinates `patchKernelCoord` / `patchKernelInFrame` for arbitrary form degree `p`, spatial kernel
composition `spatialKernelComp`, Volterra time convolution `formKernelConv`, its `ε`-truncated
regularization `formKernelConvTrunc`, and the `(T, m, r)`-regularity predicate
`IsRegularKernelFamily T m r H` for time-dependent `p`-form kernels with `O(s ^ r)` derivative
bounds.

Main results:
- `PaperLib.aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable`: iterated Fréchet
  derivatives of an `a.e.` `C^m` family of measurable maps on an open set in a finite-dimensional
  real normed space are automatically `AEStronglyMeasurable`.
- `PaperLib.formKernelHSNorm_integral_le`, `PaperLib.formKernelToExtCoord_integral`,
  `PaperLib.patchKernelInFrame_integral`: Bochner-integral commutativity and Hilbert–Schmidt norm
  estimates for arbitrary dimension `n` and form degree `p`.
- `PaperLib.isRegularKernelFamily_parametrixRemainder`: the order-`N` parametrix remainder
  satisfies the `r = 2` specialization `IsRegularKernelFamily hdim o T m 2` whenever `2 * k ≤ N` and
  `m + 4 ≤ 2 * (N - 2 * k)`.
- `PaperLib.integrable_parametrix_comp_regular` and
  `PaperLib.kernelInFrame_spatialKernelComp_eq_sum`: integrability and partition-of-unity
  frame-coordinate expansion of spatial kernel compositions.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace PaperLib

open TauCeti

/-! ### 1. General measurability, Hilbert–Schmidt, and frame-coordinate helpers -/

section GeneralHelpers

/-- If `F : E' → α → W` on an open set `U` in a finite-dimensional real normed space `E'` is
`AEStronglyMeasurable` in `a` at every `u ∈ U` and `a.e.` `ContDiffOn ℝ m` in `u` on `U`, then
every `iteratedFDeriv ℝ j` (`j ≤ m`) is `AEStronglyMeasurable` in `a` at every `u ∈ U`. -/
theorem aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
    {α E' W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set E'} (hU : IsOpen U) {F : E' → α → W} {m : ℕ}
    (hmeas : ∀ u ∈ U, AEStronglyMeasurable (F u) μ)
    (hdiff : ∀ᵐ a ∂μ, ContDiffOn ℝ (m : WithTop ℕ∞) (F · a) U) :
    ∀ j ≤ m, ∀ u ∈ U,
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ j (F · a) u) μ := by
  intro j
  induction j with
  | zero =>
    intro _ u hu
    let e0 := (continuousMultilinearCurryFin0 ℝ E' W).symm
    have hEq : (fun a ↦ iteratedFDeriv ℝ 0 (F · a) u) = fun a ↦ e0 (F u a) := by
      funext a; ext m'; simp [e0]
    rw [hEq]
    exact e0.continuous.comp_aestronglyMeasurable (hmeas u hu)
  | succ j ih =>
    intro hjm u hu
    have hj_meas : ∀ u' ∈ U,
        AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ j (F · a) u') μ :=
      ih (Nat.le_of_succ_le hjm)
    have hj_diff : ∀ᵐ a ∂μ,
        DifferentiableAt ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u :=
      hdiff.mono fun a ha ↦ by
        have hcd : ContDiffAt ℝ (m : WithTop ℕ∞) (F · a) u := ha.contDiffAt (hU.mem_nhds hu)
        have hcd_j : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedFDeriv ℝ j (F · a)) u := by
          have hle : ((1 : ℕ) + j : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
            norm_cast; omega
          exact (hcd.of_le hle).iteratedFDeriv_right (m := (1 : ℕ)) le_rfl
        exact hcd_j.differentiableAt one_ne_zero
    have hdir : ∀ v : E',
        AEStronglyMeasurable
          (fun a ↦ fderiv ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u v) μ :=
      fun v ↦ by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU u hu
        let hn : ℕ → ℝ := fun n ↦ (r / (2 * (‖v‖ + 1))) / ((n : ℝ) + 1)
        have hn_pos : ∀ n : ℕ, 0 < hn n := fun n ↦ by dsimp only [hn]; positivity
        have hn_mem : ∀ n : ℕ, u + hn n • v ∈ U := fun n ↦ by
          apply hr_sub
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hn_pos n).le]
          have h1 : (r / (2 * (‖v‖ + 1))) / ((n : ℝ) + 1) ≤ r / (2 * (‖v‖ + 1)) :=
            div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have h2 : (r / (2 * (‖v‖ + 1))) * ‖v‖ < r := by
            have hlt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
            calc (r / (2 * (‖v‖ + 1))) * ‖v‖
                = r * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
              _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hlt) hr_pos
              _ = r := mul_one r
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans_lt h2
        have hn_tendsto : Tendsto hn atTop (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall hn_pos⟩
          have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [hn, div_eq_mul_inv] using h0.const_mul (r / (2 * (‖v‖ + 1)))
        have hstep_meas : ∀ n : ℕ,
            AEStronglyMeasurable (fun a ↦ (hn n)⁻¹ •
              (iteratedFDeriv ℝ j (F · a) (u + hn n • v) -
                iteratedFDeriv ℝ j (F · a) u)) μ :=
          fun n ↦ ((hj_meas _ (hn_mem n)).sub (hj_meas u hu)).const_smul (hn n)⁻¹
        refine aestronglyMeasurable_of_tendsto_ae atTop hstep_meas (hj_diff.mono fun a ha ↦ ?_)
        have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
          have hsm : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
            (hasDerivAt_id (0 : ℝ)).smul_const v
          simpa only [one_smul] using hsm.const_add u
        have ha' : HasFDerivAt (fun u' ↦ iteratedFDeriv ℝ j (F · a) u')
            (fderiv ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u) (u + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using ha.hasFDerivAt
        have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ j (F · a) (u + t • v))
            (fderiv ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u v) 0 := by
          simpa only [Function.comp_def] using ha'.comp_hasDerivAt 0 hline
        have hslope := hcomp.tendsto_slope_zero_right.comp hn_tendsto
        simpa [Function.comp_def, slope_def_module, smul_eq_mul] using hslope
    have hfderiv_meas :
        AEStronglyMeasurable
          (fun a ↦ fderiv ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u) μ := by
      let B := Module.finBasis ℝ E'
      have hEq : (fun a ↦ fderiv ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u) =
          fun a ↦ ∑ r : Fin (Module.finrank ℝ E'),
            (B.coord r).toContinuousLinearMap.smulRight
              (fderiv ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u (B r)) := by
        funext a
        apply ContinuousLinearMap.ext
        intro w
        conv_lhs => rw [← B.sum_repr w]
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, ContinuousLinearMap.smulRight_apply]
        rfl
      rw [hEq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦ ?_
      exact (ContinuousLinearMap.smulRightL ℝ E' (E' [×j]→L[ℝ] W)
        (B.coord r).toContinuousLinearMap).continuous.comp_aestronglyMeasurable (hdir (B r))
    let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E') W).symm
    have hEq_succ : (fun a ↦ iteratedFDeriv ℝ (j + 1) (F · a) u) =
        fun a ↦ eL (fderiv ℝ (fun u' ↦ iteratedFDeriv ℝ j (F · a) u') u) := by
      funext a
      ext m'
      exact iteratedFDeriv_succ_apply_left (f := (F · a)) (x := u) m'
    rw [hEq_succ]
    exact eL.continuous.comp_aestronglyMeasurable hfderiv_meas

/-- The Hilbert–Schmidt norm of a Bochner integral of form-fiber kernels is at most the integral
of their Hilbert–Schmidt norms. -/
theorem formKernelHSNorm_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {p : ℕ} {F : α → (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)}
    (hF : Integrable F μ) :
    formKernelHSNorm (∫ a, F a ∂μ) ≤ ∫ a, formKernelHSNorm (F a) ∂μ := by
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
  let Φ : ((V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin (Module.finrank ℝ (⋀[ℝ]^p V)) ↦ ⋀[ℝ]^p W) :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun i ↦ formKernelToExtPow A (e i))
      map_add' := fun A B ↦ by ext i; simp
      map_smul' := fun c A ↦ by ext i; simp }
  let Φc := Φ.toContinuousLinearMap
  have hnorm : ∀ A, ‖Φc A‖ = formKernelHSNorm A := fun A ↦ by
    have hsq : ‖Φc A‖ ^ 2 = (formKernelHSNorm A) ^ 2 := by
      rw [formKernelHSNorm_sq, formKernelHSInner_eq_sum e, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Φc, Φ]
    nlinarith [norm_nonneg (Φc A), formKernelHSNorm_nonneg A]
  calc formKernelHSNorm (∫ a, F a ∂μ)
      = ‖Φc (∫ a, F a ∂μ)‖ := (hnorm _).symm
    _ = ‖∫ a, Φc (F a) ∂μ‖ := by rw [Φc.integral_comp_comm hF]
    _ ≤ ∫ a, ‖Φc (F a)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ a, formKernelHSNorm (F a) ∂μ := integral_congr_ae (ae_of_all _ fun a ↦ hnorm (F a))

/-- Leibniz norm bound for `iteratedFDeriv` of the pointwise composition `u ↦ (f u).comp (g u)`
on an open set `U`. -/
theorem norm_iteratedFDeriv_clm_comp_le {E₁ F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {U : Set E₁} (hU : IsOpen U) {u : E₁} (hu : u ∈ U) {N : WithTop ℕ∞} {n : ℕ}
    {f : E₁ → (F₂ →L[ℝ] F₃)} {g : E₁ → (F₁ →L[ℝ] F₂)}
    (hf : ContDiffOn ℝ N f U) (hg : ContDiffOn ℝ N g U) (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun u' ↦ (f u').comp (g u')) u‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f u‖ * ‖iteratedFDeriv ℝ (n - i) g u‖ := by
  let B : (F₂ →L[ℝ] F₃) →L[ℝ] (F₁ →L[ℝ] F₂) →L[ℝ] (F₁ →L[ℝ] F₃) :=
    ContinuousLinearMap.compL ℝ F₁ F₂ F₃
  have hB : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun T ↦ ?_
    exact ContinuousLinearMap.opNorm_comp_le A T
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf hg hU.uniqueDiffOn hu hn hB
  rw [iteratedFDerivWithin_of_isOpen n hU hu] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [iteratedFDerivWithin_of_isOpen i hU hu, iteratedFDerivWithin_of_isOpen (n - i) hU hu]

/-- Restricting a `C^∞` function `F : E₁ × E₂ → G` on an open product to its second variable
gives `ContinuousOn` of `iteratedFDeriv ℝ r` in `(t, u)`. -/
theorem continuousOn_iteratedFDeriv_snd_of_contDiffOn {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {O : Set (E₁ × E₂)} (hO : IsOpen O) {F : E₁ × E₂ → G} (hF : ContDiffOn ℝ ∞ F O)
    (r : ℕ) :
    ContinuousOn
      (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ r (fun u' ↦ F (p.1, u')) p.2) O := by
  let L : ((E₁ × E₂) [×r]→L[ℝ] G) →L[ℝ] (E₂ [×r]→L[ℝ] G) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦
          T.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ E₁ E₂)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun T ↦ by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hprod : ∏ _i : Fin r, ‖ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ 1 := by
          rw [Finset.prod_const, Finset.card_fin]
          exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E₁ E₂)
        simpa [one_mul] using mul_le_mul_of_nonneg_left hprod (norm_nonneg T)
  have hcont_F : ContinuousOn (fun p ↦ iteratedFDeriv ℝ r F p) O :=
    (hF.continuousOn_iteratedFDerivWithin (by simp) hO.uniqueDiffOn).congr fun p hp ↦
      (iteratedFDerivWithin_of_isOpen r hO hp).symm
  refine (L.continuous.comp_continuousOn hcont_F).congr fun p hp ↦ ?_
  let g : E₂ →ᴬ[ℝ] E₁ × E₂ :=
    { toFun := fun u' ↦ (p.1, u')
      linear := LinearMap.inr ℝ E₁ E₂
      map_vadd' := fun _ _ ↦ by simp
      cont := continuous_const.prodMk continuous_id }
  let U₂ : Set E₂ := g ⁻¹' O
  have hU₂ : IsOpen U₂ := hO.preimage g.continuous
  have hp₂ : p.2 ∈ U₂ := hp
  have htay : HasFTaylorSeriesUpToOn r F (ftaylorSeriesWithin ℝ F O) O :=
    (hF.of_le (by simp)).ftaylorSeriesWithin hO.uniqueDiffOn
  have htay_comp : HasFTaylorSeriesUpToOn r (F ∘ g)
      (fun u' i ↦ (ftaylorSeriesWithin ℝ F O (g u') i).compContinuousLinearMap
        (fun _ ↦ g.contLinear)) U₂ :=
    (htay.comp_continuousAffineMap g).mono fun _ hz ↦ hz
  change iteratedFDeriv ℝ r (F ∘ g) p.2 = L (iteratedFDeriv ℝ r F p)
  rw [← iteratedFDerivWithin_of_isOpen r hU₂ hp₂,
    ← htay_comp.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hU₂.uniqueDiffOn hp₂]
  change (iteratedFDerivWithin ℝ r F O p).compContinuousLinearMap (fun _ ↦ g.contLinear) = _
  rw [iteratedFDerivWithin_of_isOpen r hO hp]
  rfl

end GeneralHelpers

section OrthonormalFrameCoord

variable {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The degree projection `extDegProj n p` is non-expansive on `ExteriorSpace n`. -/
theorem norm_extDegProj_le (n p : ℕ) (v : ExteriorSpace n) :
    ‖extDegProj n p v‖ ≤ ‖v‖ := by
  have hcoord : ∀ S : Finset (Fin n),
      (extDegProj n p v) S = if S.card = p then v S else 0 := fun S ↦ by
    have hv : v = ∑ T : Finset (Fin n), v T • extBasis T := by
      ext T
      simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
      simp
    conv_lhs => rw [hv]
    rw [← inner_extBasis_left, map_sum, inner_sum]
    simp_rw [map_smul, real_inner_smul_right, extDegProj_apply_extBasis]
    have hterm : ∀ T : Finset (Fin n),
        v T * ⟪extBasis S, if T.card = p then extBasis T else 0⟫_ℝ =
          if T = S then (if S.card = p then v S else 0) else 0 := fun T ↦ by
      by_cases hT : T.card = p
      · simp only [hT, ↓reduceIte, inner_extBasis]
        by_cases hTS : T = S
        · subst hTS; simp [hT]
        · have hST : S ≠ T := Ne.symm hTS
          simp [hTS, hST]
      · simp only [hT, ↓reduceIte, inner_zero_right, mul_zero]
        by_cases hTS : T = S
        · subst hTS; simp [hT]
        · simp [hTS]
    simp_rw [hterm]
    simp
  have hsq : ‖extDegProj n p v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [hcoord S]
    split_ifs
    · exact le_rfl
    · simp [sq_nonneg]
  nlinarith [norm_nonneg (extDegProj n p v), norm_nonneg v]

/-- For any orthonormal basis `e` of `V` and arbitrary form degree `p`, `‖formToExt e p α‖` equals
the pointwise Euclidean form norm `formNorm V p α`. -/
theorem norm_formToExt_eq_formNorm {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    ‖formToExt e p α‖ = formNorm V p α := by
  have hsq : ‖formToExt e p α‖ ^ 2 = (formNorm V p α) ^ 2 := by
    rw [formNorm_sq, ← inner_formToExt e p, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (formToExt e p α), formNorm_nonneg p α]

/-- Express a fiberwise `p`-form kernel `A : Λ^p V →L Λ^p W` as an endomorphism of
`ExteriorSpace n` with respect to orthonormal bases `eW` of `W` and `eV` of `V`. -/
@[expose] def formKernelToExtCoord {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    ExteriorSpace n →L[ℝ] ExteriorSpace n :=
  (formToExt eW p).toContinuousLinearMap.comp
    (A.comp (extToForm eV p).toContinuousLinearMap)

theorem formKernelToExtCoord_def {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelToExtCoord eW eV p A =
      (formToExt eW p).toContinuousLinearMap.comp
        (A.comp (extToForm eV p).toContinuousLinearMap) := by rfl

theorem extEndToFormKernel_formKernelToExtCoord {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    extEndToFormKernel eW eV p (formKernelToExtCoord eW eV p A) = A := by
  ext α v
  rw [extEndToFormKernel_apply]
  simp only [formKernelToExtCoord, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', extToForm_formToExt]

theorem formKernelToExtCoord_comp {n : ℕ} (eU : OrthonormalBasis (Fin n) ℝ U)
    (eW : OrthonormalBasis (Fin n) ℝ W) (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (A : (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (U [⋀^Fin p]→L[ℝ] ℝ))
    (B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelToExtCoord eU eV p (A.comp B) =
      (formKernelToExtCoord eU eW p A).comp (formKernelToExtCoord eW eV p B) := by
  ext v S
  simp only [formKernelToExtCoord, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', extToForm_formToExt]

theorem formKernelToExtCoord_comp_apply {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ))
    (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    formToExt eW p (A α) = formKernelToExtCoord eW eV p A (formToExt eV p α) := by
  simp only [formKernelToExtCoord, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', extToForm_formToExt]

/-- Hilbert–Schmidt norm of `A` is bounded by `√(C(n, p))` times the operator norm of
`formKernelToExtCoord eW eV p A`. -/
theorem formKernelHSNorm_le_of_formKernelToExtCoord {n : ℕ}
    (eW : OrthonormalBasis (Fin n) ℝ W) (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSNorm A ≤
      Real.sqrt (Fintype.card (Set.powersetCard (Fin n) p)) *
        ‖formKernelToExtCoord eW eV p A‖ := by
  conv_lhs => rw [← extEndToFormKernel_formKernelToExtCoord eW eV p A]
  exact formKernelHSNorm_extEndToFormKernel_le eW eV (p := p) _

/-- Operator norm of `formKernelToExtCoord eW eV p A` is bounded by `formKernelHSNorm A`. -/
theorem norm_formKernelToExtCoord_le_formKernelHSNorm {n : ℕ}
    (eW : OrthonormalBasis (Fin n) ℝ W) (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    ‖formKernelToExtCoord eW eV p A‖ ≤ formKernelHSNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (formKernelHSNorm_nonneg A) fun v ↦ ?_
  rw [formKernelToExtCoord_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap',
    norm_formToExt_eq_formNorm eW p]
  refine (formNorm_apply_le A _).trans ?_
  rw [← norm_formToExt_eq_formNorm eV p, formToExt_extToForm]
  exact mul_le_mul_of_nonneg_left (norm_extDegProj_le n p v) (formKernelHSNorm_nonneg A)

/-- `formKernelToExtCoord` commutes with Bochner integration over any measure space. -/
theorem formKernelToExtCoord_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W) (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    {F : α → (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)} (hF : Integrable F μ) :
    formKernelToExtCoord eW eV p (∫ a, F a ∂μ) =
      ∫ a, formKernelToExtCoord eW eV p (F a) ∂μ := by
  let L : ((V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) →L[ℝ]
      (ExteriorSpace n →L[ℝ] ExteriorSpace n) :=
    LinearMap.toContinuousLinearMap
      { toFun := formKernelToExtCoord eW eV p
        map_add' := fun A B ↦ by ext v S; simp [formKernelToExtCoord_def]
        map_smul' := fun c A ↦ by ext v S; simp [formKernelToExtCoord_def] }
  exact (L.integral_comp_comm hF).symm

end OrthonormalFrameCoord

/-! ### 2. Patch-level frame coordinates for arbitrary form degree -/

section KernelOperations

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Frame-coordinate endomorphism of `ExteriorSpace (4 * k)` representing a fiberwise `p`-form
kernel `A : Λ^p_y →L Λ^p_x` on normal frame patches `Qx` and `Py`. -/
@[expose] def patchKernelCoord {p : ℕ} (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) p x y) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  formKernelToExtCoord (Qx.frameBasisAt hx) (Py.frameBasisAt hy) p A

theorem patchKernelCoord_def {p : ℕ} (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) p x y) :
    patchKernelCoord Qx Py hx hy A =
      formKernelToExtCoord (Qx.frameBasisAt hx) (Py.frameBasisAt hy) p A := by rfl

theorem patchKernelCoord_two_mul (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    patchKernelCoord Qx Py hx hy A = frameKernelCoord Qx Py hx hy A := by
  rw [patchKernelCoord_def, formKernelToExtCoord_def, frameKernelCoord_def]

/-- Express a `p`-form kernel `A` in chart coordinates `u ∈ Qx.frameCoord` and
`y ∈ Py.frameSet`. -/
@[expose] def patchKernelInFrame {p : ℕ} (Qx Py : NormalFramePatch hdim o)
    (A : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    (u : EuclideanSpace ℝ (Fin (4 * k))) (y : M) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  @dite _ (u ∈ Qx.frameCoord ∧ y ∈ Py.frameSet) (Classical.propDecidable _)
    (fun h ↦ patchKernelCoord Qx Py (Qx.chartFromV_mem_frameSet h.1) h.2 (A (Qx.chartFromV u) y))
    (fun _ ↦ 0)

theorem patchKernelInFrame_of_mem {p : ℕ} (Qx Py : NormalFramePatch hdim o)
    (A : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet) :
    patchKernelInFrame Qx Py A u y =
      patchKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy (A (Qx.chartFromV u) y) := by
  simp [patchKernelInFrame, hu, hy]

theorem patchKernelInFrame_of_not_mem {p : ℕ} (Qx Py : NormalFramePatch hdim o)
    (A : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (h : ¬ (u ∈ Qx.frameCoord ∧ y ∈ Py.frameSet)) :
    patchKernelInFrame Qx Py A u y = 0 := by
  simp [patchKernelInFrame, h]

theorem patchKernelInFrame_two_mul (Qx Py : NormalFramePatch hdim o)
    (A : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y)
    (u : EuclideanSpace ℝ (Fin (4 * k))) (y : M) :
    patchKernelInFrame Qx Py A u y = kernelInFrame Qx Py A u y := by
  by_cases h : u ∈ Qx.frameCoord ∧ y ∈ Py.frameSet
  · rw [patchKernelInFrame_of_mem Qx Py A h.1 h.2, kernelInFrame_of_mem Qx Py A h.1 h.2,
      patchKernelCoord_two_mul]
  · rw [patchKernelInFrame_of_not_mem Qx Py A h, kernelInFrame_of_not_mem Qx Py A h]

/-- Operator norm of `patchKernelCoord Qx Py hx hy A` is bounded by `formKernelHSNorm A`. -/
theorem norm_patchKernelCoord_le_formKernelHSNorm {p : ℕ} (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) p x y) :
    ‖patchKernelCoord Qx Py hx hy A‖ ≤ formKernelHSNorm A :=
  norm_formKernelToExtCoord_le_formKernelHSNorm (Qx.frameBasisAt hx) (Py.frameBasisAt hy) p A

/-- Operator norm of `frameKernelCoord Qx Py hx hy A` is bounded by `formKernelHSNorm A`. -/
theorem norm_frameKernelCoord_le_formKernelHSNorm (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    ‖frameKernelCoord Qx Py hx hy A‖ ≤ formKernelHSNorm A := by
  rw [← patchKernelCoord_two_mul]
  exact norm_patchKernelCoord_le_formKernelHSNorm Qx Py hx hy A

/-- `patchKernelCoord` commutes with Bochner integration for arbitrary form degree `p`. -/
theorem patchKernelCoord_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℕ}
    (Qx Py : NormalFramePatch hdim o) {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    {F : α → FormKernelFiber 𝓘(ℝ, E) p x y} (hF : Integrable F μ) :
    patchKernelCoord Qx Py hx hy (∫ a, F a ∂μ) =
      ∫ a, patchKernelCoord Qx Py hx hy (F a) ∂μ :=
  formKernelToExtCoord_integral (Qx.frameBasisAt hx) (Py.frameBasisAt hy) p hF

/-- `frameKernelCoord` commutes with Bochner integration over any measure space. -/
theorem frameKernelCoord_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Qx Py : NormalFramePatch hdim o) {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    {F : α → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y} (hF : Integrable F μ) :
    frameKernelCoord Qx Py hx hy (∫ a, F a ∂μ) =
      ∫ a, frameKernelCoord Qx Py hx hy (F a) ∂μ := by
  simp_rw [← patchKernelCoord_two_mul]
  exact patchKernelCoord_integral Qx Py hx hy hF

/-- `patchKernelInFrame` commutes with Bochner integration for arbitrary form degree `p`. -/
theorem patchKernelInFrame_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℕ}
    (Qx Py : NormalFramePatch hdim o) {u : EuclideanSpace ℝ (Fin (4 * k))}
    {y : M} (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet)
    {F : α → ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) p x' y'}
    (hF : Integrable (fun a ↦ F a (Qx.chartFromV u) y) μ) :
    patchKernelInFrame Qx Py (fun x' y' ↦ ∫ a, F a x' y' ∂μ) u y =
      ∫ a, patchKernelInFrame Qx Py (F a) u y ∂μ := by
  rw [patchKernelInFrame_of_mem Qx Py _ hu hy, patchKernelCoord_integral Qx Py _ hy hF]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (patchKernelInFrame_of_mem Qx Py _ hu hy).symm)

/-- `kernelInFrame` commutes with Bochner integration over any measure space. -/
theorem kernelInFrame_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Qx Py : NormalFramePatch hdim o) {u : EuclideanSpace ℝ (Fin (4 * k))}
    {y : M} (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet)
    {F : α → ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y'}
    (hF : Integrable (fun a ↦ F a (Qx.chartFromV u) y) μ) :
    kernelInFrame Qx Py (fun x' y' ↦ ∫ a, F a x' y' ∂μ) u y =
      ∫ a, kernelInFrame Qx Py (F a) u y ∂μ := by
  simp_rw [← patchKernelInFrame_two_mul]
  exact patchKernelInFrame_integral Qx Py hu hy hF

end KernelOperations

section VolumeOps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {p : ℕ}

/-- Spatial composition `(A ∘_M B)(x, y) = ∫_M A(x, z) ∘ B(z, y) dV(z)` of two fiberwise
`p`-form kernels. -/
def spatialKernelComp
    (A B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    (x y : M) : FormKernelFiber 𝓘(ℝ, E) p x y :=
  ∫ z, (A x z).comp (B z y) ∂riemannianVolume 𝓘(ℝ, E) M

theorem spatialKernelComp_def
    (A B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y) (x y : M) :
    spatialKernelComp A B x y =
      ∫ z, (A x z).comp (B z y) ∂riemannianVolume 𝓘(ℝ, E) M := by rfl

@[simp]
theorem spatialKernelComp_zero_left
    (B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y) (x y : M) :
    spatialKernelComp (fun _ _ ↦ (0 : FormKernelFiber 𝓘(ℝ, E) p _ _)) B x y = 0 := by
  simp [spatialKernelComp_def]

@[simp]
theorem spatialKernelComp_zero_right
    (A : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y) (x y : M) :
    spatialKernelComp A (fun _ _ ↦ (0 : FormKernelFiber 𝓘(ℝ, E) p _ _)) x y = 0 := by
  simp [spatialKernelComp_def]

theorem spatialKernelComp_apply
    {A B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y} {x y : M}
    (hint : Integrable (fun z ↦ (A x z).comp (B z y)) (riemannianVolume 𝓘(ℝ, E) M))
    (v : TangentSpace 𝓘(ℝ, E) y [⋀^Fin p]→L[ℝ] ℝ) :
    spatialKernelComp A B x y v =
      ∫ z, A x z (B z y v) ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [spatialKernelComp_def]
  let ev : FormKernelFiber 𝓘(ℝ, E) p x y →L[ℝ]
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) v
  exact (ev.integral_comp_comm hint).symm

theorem spatialKernelComp_sum_left {ι : Type*} (s : Finset ι)
    (A : ι → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    (B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y) {x y : M}
    (hint : ∀ i ∈ s,
      Integrable (fun z ↦ (A i x z).comp (B z y)) (riemannianVolume 𝓘(ℝ, E) M)) :
    spatialKernelComp (fun x' y' ↦ ∑ i ∈ s, A i x' y') B x y =
      ∑ i ∈ s, spatialKernelComp (A i) B x y := by
  simp_rw [spatialKernelComp_def]
  have hfun : (fun z ↦ (∑ i ∈ s, A i x z).comp (B z y)) =
      fun z ↦ ∑ i ∈ s, (A i x z).comp (B z y) := funext fun z ↦ by
    ext v w; simp
  rw [hfun, integral_finsetSum s hint]

/-- Volterra time-space convolution
`(A ⋆ B)(t, x, y) = ∫_{0}^{t} (A(t - s) ∘_M B(s))(x, y) ds`. -/
def formKernelConv
    (A B : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    (t : ℝ) (x y : M) : FormKernelFiber 𝓘(ℝ, E) p x y :=
  ∫ s in Set.Ioo (0 : ℝ) t, spatialKernelComp (A (t - s)) (B s) x y

theorem formKernelConv_def
    (A B : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y) (t : ℝ) (x y : M) :
    formKernelConv A B t x y =
      ∫ s in Set.Ioo (0 : ℝ) t, spatialKernelComp (A (t - s)) (B s) x y := by rfl

@[simp]
theorem formKernelConv_zero_right
    (A : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y) (t : ℝ) (x y : M) :
    formKernelConv A (fun _ _ _ ↦ 0) t x y = 0 := by
  simp [formKernelConv_def]

theorem formKernelConv_apply
    {A B : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y} {t : ℝ} {x y : M}
    (hint : IntegrableOn (fun s ↦ spatialKernelComp (A (t - s)) (B s) x y) (Set.Ioo (0 : ℝ) t))
    (v : TangentSpace 𝓘(ℝ, E) y [⋀^Fin p]→L[ℝ] ℝ) :
    formKernelConv A B t x y v =
      ∫ s in Set.Ioo (0 : ℝ) t, spatialKernelComp (A (t - s)) (B s) x y v := by
  rw [formKernelConv_def]
  let ev : FormKernelFiber 𝓘(ℝ, E) p x y →L[ℝ]
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) v
  exact (ev.integral_comp_comm hint).symm

/-- `ε`-truncated Volterra convolution
`(A ⋆_ε B)(t, x, y) = ∫_{0}^{t - ε} (A(t - s) ∘_M B(s))(x, y) ds`. -/
def formKernelConvTrunc
    (ε : ℝ) (A B : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    (t : ℝ) (x y : M) : FormKernelFiber 𝓘(ℝ, E) p x y :=
  ∫ s in Set.Ioo (0 : ℝ) (t - ε), spatialKernelComp (A (t - s)) (B s) x y

theorem formKernelConvTrunc_def
    (ε : ℝ) (A B : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    (t : ℝ) (x y : M) :
    formKernelConvTrunc ε A B t x y =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε), spatialKernelComp (A (t - s)) (B s) x y := by rfl

@[simp]
theorem formKernelConvTrunc_zero_right
    (ε : ℝ) (A : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y)
    (t : ℝ) (x y : M) :
    formKernelConvTrunc ε A (fun _ _ _ ↦ 0) t x y = 0 := by
  simp [formKernelConvTrunc_def]

theorem formKernelConvTrunc_apply
    {ε : ℝ} {A B : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    {t : ℝ} {x y : M}
    (hint : IntegrableOn (fun s ↦ spatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioo (0 : ℝ) (t - ε)))
    (v : TangentSpace 𝓘(ℝ, E) y [⋀^Fin p]→L[ℝ] ℝ) :
    formKernelConvTrunc ε A B t x y v =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε), spatialKernelComp (A (t - s)) (B s) x y v := by
  rw [formKernelConvTrunc_def]
  let ev : FormKernelFiber 𝓘(ℝ, E) p x y →L[ℝ]
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℝ) v
  exact (ev.integral_comp_comm hint).symm

theorem formKernelConv_sub_formKernelConvTrunc
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε < t)
    {A B : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y} {x y : M}
    (hint : IntegrableOn (fun s ↦ spatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioo (0 : ℝ) t)) :
    formKernelConv A B t x y - formKernelConvTrunc ε A B t x y =
      ∫ s in Set.Ioo (t - ε) t, spatialKernelComp (A (t - s)) (B s) x y := by
  rw [formKernelConv_def, formKernelConvTrunc_def]
  have h1 : Set.Ioo (0 : ℝ) t = Set.Ioc (0 : ℝ) (t - ε) ∪ Set.Ioo (t - ε) t :=
    (Set.Ioc_union_Ioo_eq_Ioo (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (t - ε)) (Set.Ioo (t - ε) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hint1 : IntegrableOn (fun s ↦ spatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioc (0 : ℝ) (t - ε)) :=
    hint.mono_set (Set.Ioc_subset_Ioo_right (by linarith))
  have hint2 : IntegrableOn (fun s ↦ spatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioo (t - ε) t) :=
    hint.mono_set (Set.Ioo_subset_Ioo_left (by linarith))
  have hadd : ∫ s in Set.Ioo (0 : ℝ) t, spatialKernelComp (A (t - s)) (B s) x y =
      (∫ s in Set.Ioc (0 : ℝ) (t - ε), spatialKernelComp (A (t - s)) (B s) x y) +
      (∫ s in Set.Ioo (t - ε) t, spatialKernelComp (A (t - s)) (B s) x y) := by
    rw [h1, setIntegral_union hdisj measurableSet_Ioo hint1 hint2]
  rw [hadd, integral_Ioc_eq_integral_Ioo, add_sub_cancel_left]

end VolumeOps

section RegularFamily

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- A time-dependent `p`-form kernel family `H` is `(T, m, r)`-regular if for every pair of normal
frame patches `(Qx, Py)`:
1. `u ↦ patchKernelInFrame Qx Py (H s) u y` is `C^m` on `Qx.frameCoord` for each `s ∈ (0, T]`, `y`;
2. `(s, u, w) ↦ patchKernelInFrame Qx Py (H s) u (Py.chartFromV w)` is jointly continuous on
   `(0, T] × Qx.frameCoord × Py.frameCoord`;
3. on every compact `Kx ⊆ Qx.frameCoord`, all `u`-derivatives of order `0..m` satisfy a uniform
   `B * s ^ r` bound across `s ∈ (0, T]` and `y ∈ Py.frameSet`. -/
structure IsRegularKernelFamily (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k)))
    (T : ℝ) (m r : ℕ) {p : ℕ}
    (H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y) : Prop where
  contDiffOn_x : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ (Qx Py : NormalFramePatch hdim o),
    ∀ y ∈ Py.frameSet,
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ patchKernelInFrame Qx Py (H s) u y) Qx.frameCoord
  continuousOn_joint : ∀ (Qx Py : NormalFramePatch hdim o),
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        patchKernelInFrame Qx Py (H q.1) q.2.1 (Py.chartFromV q.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord)
  exists_bound : ∀ (Qx Py : NormalFramePatch hdim o),
    ∀ {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))}, IsCompact Kx → Kx ⊆ Qx.frameCoord →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun u' ↦ patchKernelInFrame Qx Py (H s) u' y) u‖ ≤ B * s ^ r

theorem IsRegularKernelFamily.of_le {T : ℝ} {m m' r : ℕ} (hm : m' ≤ m) {p : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    (hH : IsRegularKernelFamily hdim o T m r H) :
    IsRegularKernelFamily hdim o T m' r H where
  contDiffOn_x := fun s hs Qx Py y hy ↦
    (hH.contDiffOn_x s hs Qx Py y hy).of_le (by exact_mod_cast hm)
  continuousOn_joint := hH.continuousOn_joint
  exists_bound := fun Qx Py {Kx} hKx hKx_sub ↦ by
    obtain ⟨B, hB_nn, hB_le⟩ := hH.exists_bound Qx Py hKx hKx_sub
    exact ⟨B, hB_nn, fun s hs y hy u hu j hj ↦ hB_le s hs y hy u hu j (hj.trans hm)⟩

/-- Global uniform Hilbert–Schmidt `O(s ^ r)` bound for any `(T, m, r)`-regular kernel family. -/
theorem IsRegularKernelFamily.exists_bound_hsNorm [CompactSpace M]
    (C : NormalFrameCover hdim o) {T : ℝ} {m r p : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    (hH : IsRegularKernelFamily hdim o T m r H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      formKernelHSNorm (H s x y) ≤ B * s ^ r := by
  classical
  have hpair : ∀ i j : Fin C.numPatches, ∃ B_ij : ℝ, 0 ≤ B_ij ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ x ∈ tsupport (C.pou i), ∀ y ∈ (C.patch j).frameSet,
        ‖patchKernelInFrame (C.patch i) (C.patch j) (H s) ((C.patch i).chartToV x) y‖ ≤
          B_ij * s ^ r := fun i j ↦ by
    let Ki : Set (EuclideanSpace ℝ (Fin (4 * k))) := (C.patch i).chartToV '' tsupport (C.pou i)
    have hKi : IsCompact Ki :=
      (C.isCompact_tsupport i).image_of_continuousOn
        ((C.patch i).contMDiffOn_chartToV.continuousOn.mono
          ((C.tsupport_subset_baseSet i).trans (C.patch i).baseSet_subset_frameSet))
    have hKi_sub : Ki ⊆ (C.patch i).frameCoord := by
      rintro _ ⟨x, hx, rfl⟩
      exact (C.patch i).chartToV_mem_frameCoord
        ((C.patch i).baseSet_subset_frameSet (C.tsupport_subset_baseSet i hx))
    obtain ⟨B_ij, hB_ij_nn, hB_ij_le⟩ := hH.exists_bound (C.patch i) (C.patch j) hKi hKi_sub
    refine ⟨B_ij, hB_ij_nn, fun s hs x hx y hy ↦ ?_⟩
    have h0 := hB_ij_le s hs y hy ((C.patch i).chartToV x) ⟨x, hx, rfl⟩ 0 (Nat.zero_le m)
    simpa only [norm_iteratedFDeriv_zero] using h0
  choose B_ij hB_ij_nn hB_ij_le using hpair
  let cdim : ℝ := Real.sqrt (Fintype.card (Set.powersetCard (Fin (4 * k)) p))
  let Bmax : ℝ := ∑ i : Fin C.numPatches, ∑ j : Fin C.numPatches, B_ij i j
  refine ⟨cdim * Bmax, mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB_ij_nn i j),
    fun s hs x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.exists_mem_support x
  obtain ⟨j, hj⟩ := C.exists_mem_support y
  have hx_fr : x ∈ (C.patch i).frameSet :=
    (C.patch i).baseSet_subset_frameSet (C.support_subset_baseSet i hi)
  have hy_fr : y ∈ (C.patch j).frameSet :=
    (C.patch j).baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  have h1 := formKernelHSNorm_le_of_formKernelToExtCoord
    ((C.patch i).frameBasisAt hx_fr) ((C.patch j).frameBasisAt hy_fr) p (H s x y)
  have hcoord : patchKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y) =
      patchKernelInFrame (C.patch i) (C.patch j) (H s) ((C.patch i).chartToV x) y := by
    rw [patchKernelInFrame_of_mem (C.patch i) (C.patch j) _
      ((C.patch i).chartToV_mem_frameCoord hx_fr) hy_fr]
    have hcongr : ∀ {x' : M} (hx' : x' ∈ (C.patch i).frameSet), x' = x →
        patchKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y) =
        patchKernelCoord (C.patch i) (C.patch j) hx' hy_fr (H s x' y) := by
      rintro _ _ rfl; rfl
    exact hcongr _ ((C.patch i).chartFromV_chartToV hx_fr)
  have h2 : ‖patchKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y)‖ ≤
      Bmax * s ^ r := by
    rw [hcoord]
    refine (hB_ij_le i j s hs x (subset_tsupport _ hi) y hy_fr).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs.1.le r)
    exact (Finset.single_le_sum (f := fun j' ↦ B_ij i j') (fun j' _ ↦ hB_ij_nn i j')
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin C.numPatches, B_ij i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_ij_nn i' j') (Finset.mem_univ i))
  calc formKernelHSNorm (H s x y)
      ≤ cdim * ‖patchKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y)‖ := h1
    _ ≤ cdim * (Bmax * s ^ r) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = cdim * Bmax * s ^ r := by ring

/-- Applying a `(T, m, r)`-regular kernel family at fixed `s ∈ (0, T]`, `y : M`, `v_y` produces a
`C^m` `p`-form in `x`. -/
theorem IsRegularKernelFamily.isSmoothForm_x (C : NormalFrameCover hdim o) {T : ℝ} {m r p : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    (hH : IsRegularKernelFamily hdim o T m r H)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin p]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) (m : WithTop ℕ∞) (fun x ↦ H s x y v_y) := by
  obtain ⟨j, hj⟩ := C.exists_mem_support y
  let Py := C.patch j
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) (by simp) fun x₀ ↦ ?_
  obtain ⟨i, hi⟩ := C.exists_mem_support x₀
  let Qx := C.patch i
  have hx₀ : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet i hi)
  refine ⟨Qx, hx₀, ?_⟩
  let w_y : ExteriorSpace (4 * k) := formToExt (Py.frameBasisAt hy) p v_y
  have hcd_coord : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ patchKernelInFrame Qx Py (H s) u y w_y) Qx.frameCoord :=
    (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w_y).contDiff.comp_contDiffOn
      (hH.contDiffOn_x s hs Qx Py y hy)
  have hcd_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) (m : WithTop ℕ∞)
      (fun x ↦ patchKernelInFrame Qx Py (H s) (Qx.chartToV x) y w_y) Qx.frameSet :=
    hcd_coord.contMDiffOn.comp (Qx.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Qx.chartToV_mem_frameCoord hx
  refine (hcd_M.contMDiffAt (Qx.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal p _ hx,
    frameOrthonormalBasis_eq_frameBasisAt Qx hx, patchKernelInFrame_of_mem Qx Py _
      (Qx.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
      formToExt (Qx.frameBasisAt hx) p (H s x y v_y) =
      patchKernelCoord Qx Py hx' hy (H s x' y) w_y := by
    rintro x' hx' rfl
    exact formKernelToExtCoord_comp_apply (Qx.frameBasisAt hx') (Py.frameBasisAt hy)
      p (H s x' y) v_y
  exact hcongr _ (Qx.chartFromV_chartToV hx)

/-- Uniform-in-`z` continuity in `s` at `t₀ ∈ (0, T]` for `H s z y v_y`. -/
theorem IsRegularKernelFamily.exists_uniform_cont_s [CompactSpace M]
    (C : NormalFrameCover hdim o) {T : ℝ} {m r p : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    (hH : IsRegularKernelFamily hdim o T m r H)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) T) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin p]→L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) T, |s - t₀| < δ → ∀ z : M,
      formNorm (TangentSpace 𝓘(ℝ, E) z) p (H s z y v_y - H t₀ z y v_y) < ε := by
  obtain ⟨j, hj⟩ := C.exists_mem_support y
  let Py := C.patch j
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  let w_y : ExteriorSpace (4 * k) := formToExt (Py.frameBasisAt hy) p v_y
  have hpatch : ∀ i : Fin C.numPatches, ∃ δ_i > 0,
      ∀ s ∈ Set.Ioc (0 : ℝ) T, |s - t₀| < δ_i → ∀ z ∈ tsupport (C.pou i),
        formNorm (TangentSpace 𝓘(ℝ, E) z) p (H s z y v_y - H t₀ z y v_y) < ε :=
    fun i ↦ by
      let Qx := C.patch i
      let Kx : Set (EuclideanSpace ℝ (Fin (4 * k))) := Qx.chartToV '' tsupport (C.pou i)
      have hKx : IsCompact Kx :=
        (C.isCompact_tsupport i).image_of_continuousOn
          (Qx.contMDiffOn_chartToV.continuousOn.mono
            ((C.tsupport_subset_baseSet i).trans Qx.baseSet_subset_frameSet))
      have hKx_sub : Kx ⊆ Qx.frameCoord := by
        rintro _ ⟨z, hz, rfl⟩
        exact Qx.chartToV_mem_frameCoord
          (Qx.baseSet_subset_frameSet (C.tsupport_subset_baseSet i hz))
      let f : ℝ × EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k) :=
        fun q ↦ patchKernelInFrame Qx Py (H q.1) q.2 y w_y
      have hf_cont : ContinuousOn f (Set.Icc (t₀ / 2) T ×ˢ Kx) := by
        have h1 := (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w_y).continuous
          |>.comp_continuousOn ((hH.continuousOn_joint Qx Py).comp
            (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
            (fun q (hq : q ∈ Set.Icc (t₀ / 2) T ×ˢ Kx) ↦
              ⟨⟨by linarith [hq.1.1, ht₀.1], hq.1.2⟩, hKx_sub hq.2,
                Py.chartToV_mem_frameCoord hy⟩))
        exact h1.congr fun q _ ↦ by
          change patchKernelInFrame Qx Py (H q.1) q.2 y w_y =
            patchKernelInFrame Qx Py (H q.1) q.2 (Py.chartFromV (Py.chartToV y)) w_y
          rw [Py.chartFromV_chartToV hy]
      have huc := (isCompact_Icc.prod hKx).uniformContinuousOn_of_continuous hf_cont
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := huc ε hε
      refine ⟨min δ₁ (t₀ / 2), lt_min hδ₁_pos (by linarith [ht₀.1]),
        fun s hs hst z hz ↦ ?_⟩
      have hz_fr : z ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.tsupport_subset_baseSet i hz)
      have hs_cc : s ∈ Set.Icc (t₀ / 2) T := by
        have habs : |s - t₀| < t₀ / 2 := hst.trans_le (min_le_right _ _)
        exact ⟨by linarith [(abs_lt.mp habs).1], hs.2⟩
      have ht₀_cc : t₀ ∈ Set.Icc (t₀ / 2) T := ⟨by linarith [ht₀.1], ht₀.2⟩
      have hdist : dist (s, Qx.chartToV z) (t₀, Qx.chartToV z) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
        exact (Real.dist_eq s t₀ ▸ hst.trans_le (min_le_left _ _))
      have hlt := hδ₁_lt (s, Qx.chartToV z) ⟨hs_cc, ⟨z, hz, rfl⟩⟩
        (t₀, Qx.chartToV z) ⟨ht₀_cc, ⟨z, hz, rfl⟩⟩ hdist
      rw [dist_eq_norm] at hlt
      have hEq_f : ∀ s' : ℝ, f (s', Qx.chartToV z) =
          formToExt (Qx.frameBasisAt hz_fr) p (H s' z y v_y) := fun s' ↦ by
        dsimp only [f]
        rw [patchKernelInFrame_of_mem Qx Py _ (Qx.chartToV_mem_frameCoord hz_fr) hy]
        have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = z →
            patchKernelCoord Qx Py hx' hy (H s' x' y) w_y =
            formToExt (Qx.frameBasisAt hz_fr) p (H s' z y v_y) := by
          rintro x' hx' rfl
          exact (formKernelToExtCoord_comp_apply (Qx.frameBasisAt hx') (Py.frameBasisAt hy) p
            (H s' x' y) v_y).symm
        exact hcongr _ (Qx.chartFromV_chartToV hz_fr)
      rw [hEq_f s, hEq_f t₀, ← map_sub, norm_formToExt_eq_formNorm (Qx.frameBasisAt hz_fr) p] at hlt
      exact hlt
  choose δ_i hδi_pos hδi_lt using hpatch
  by_cases hpos : 0 < C.numPatches
  · have hne : (Finset.univ : Finset (Fin C.numPatches)).Nonempty :=
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne δ_i
    refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i, fun s hs hst z ↦ ?_⟩
    obtain ⟨i, hi⟩ := C.exists_mem_support z
    exact hδi_lt i s hs (hst.trans_le (Finset.inf'_le δ_i (Finset.mem_univ i))) z
      (subset_tsupport _ hi)
  · refine ⟨1, one_pos, fun _ _ _ z ↦ ?_⟩
    obtain ⟨i, _⟩ := C.exists_mem_support z
    exact False.elim (hpos (Nat.pos_of_ne_zero (Fin.pos i).ne'))

/-- The order-`N` parametrix remainder `parametrixRemainder C N` is `(T, m, 2)`-regular whenever
`2 * k ≤ N` and `m + 4 ≤ 2 * (N - 2 * k)`. -/
theorem isRegularKernelFamily_parametrixRemainder [CompactSpace M]
    (C : NormalFrameCover hdim o) {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    {T : ℝ} (hT : 0 < T) :
    IsRegularKernelFamily hdim o T m 2 (parametrixRemainder C N) where
  contDiffOn_x := fun s hs Qx Py y hy ↦ by
    have hjoint := contDiffOn_kernelInFrame_parametrixRemainder_joint C N Qx Py
    have hEq : (fun u ↦ patchKernelInFrame Qx Py (parametrixRemainder C N s) u y) =
        fun u ↦ kernelInFrame Qx Py (parametrixRemainder C N s) u
          (Py.chartFromV (Py.chartToV y)) := funext fun u ↦ by
      rw [patchKernelInFrame_two_mul, Py.chartFromV_chartToV hy]
    rw [hEq]
    exact (hjoint.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
      fun u hu ↦ ⟨hs.1, hu, Py.chartToV_mem_frameCoord hy⟩).of_le (by simp)
  continuousOn_joint := fun Qx Py ↦
    ((contDiffOn_kernelInFrame_parametrixRemainder_joint C N Qx Py).continuousOn.mono
      (Set.prod_mono Set.Ioc_subset_Ioi_self Subset.rfl)).congr fun q _ ↦
        patchKernelInFrame_two_mul Qx Py (parametrixRemainder C N q.1) q.2.1
          (Py.chartFromV q.2.2)
  exists_bound := fun Qx Py {Kx} hKx hKx_sub ↦ by
    obtain ⟨B, hB_nn, hB_le⟩ :=
      exists_bound_iteratedFDeriv_kernelInFrame_parametrixRemainder C hN hm hT Qx Py hKx hKx_sub
    exact ⟨B, hB_nn, fun s hs y hy u hu j hj ↦ by
      simpa only [patchKernelInFrame_two_mul] using hB_le s hs y hy u hu j hj⟩

/-- Construct `IsRegularKernelFamily` for `2k`-forms directly from `TauCeti.kernelInFrame`
hypotheses. -/
theorem IsRegularKernelFamily.of_kernelInFrame {T : ℝ} {m r : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hcd : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ (Qx Py : NormalFramePatch hdim o),
      ∀ y ∈ Py.frameSet,
        ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ kernelInFrame Qx Py (H s) u y) Qx.frameCoord)
    (hjoint : ∀ (Qx Py : NormalFramePatch hdim o),
      ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          kernelInFrame Qx Py (H q.1) q.2.1 (Py.chartFromV q.2.2))
        (Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord))
    (hbound : ∀ (Qx Py : NormalFramePatch hdim o),
      ∀ {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))}, IsCompact Kx → Kx ⊆ Qx.frameCoord →
        ∃ B : ℝ, 0 ≤ B ∧
          ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
            ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (H s) u' y) u‖ ≤ B * s ^ r) :
    IsRegularKernelFamily hdim o T m r H where
  contDiffOn_x := fun s hs Qx Py y hy ↦ by
    simpa only [patchKernelInFrame_two_mul] using hcd s hs Qx Py y hy
  continuousOn_joint := fun Qx Py ↦
    (hjoint Qx Py).congr fun q _ ↦
      patchKernelInFrame_two_mul Qx Py (H q.1) q.2.1 (Py.chartFromV q.2.2)
  exists_bound := fun Qx Py {Kx} hKx hKx_sub ↦ by
    obtain ⟨B, hB_nn, hB_le⟩ := hbound Qx Py hKx hKx_sub
    exact ⟨B, hB_nn, fun s hs y hy u hu j hj ↦ by
      simpa only [patchKernelInFrame_two_mul] using hB_le s hs y hy u hu j hj⟩

theorem IsRegularKernelFamily.contDiffOn_x_kernelInFrame {T : ℝ} {m r : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m r H)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T) (Qx Py : NormalFramePatch hdim o)
    {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ kernelInFrame Qx Py (H s) u y) Qx.frameCoord := by
  simpa only [patchKernelInFrame_two_mul] using hH.contDiffOn_x s hs Qx Py y hy

theorem IsRegularKernelFamily.continuousOn_joint_kernelInFrame {T : ℝ} {m r : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m r H) (Qx Py : NormalFramePatch hdim o) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (H q.1) q.2.1 (Py.chartFromV q.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) :=
  (hH.continuousOn_joint Qx Py).congr fun q _ ↦
    (patchKernelInFrame_two_mul Qx Py (H q.1) q.2.1 (Py.chartFromV q.2.2)).symm

theorem IsRegularKernelFamily.exists_bound_kernelInFrame {T : ℝ} {m r : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m r H) (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))}
    (hKx : IsCompact Kx) (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (H s) u' y) u‖ ≤ B * s ^ r := by
  obtain ⟨B, hB_nn, hB_le⟩ := hH.exists_bound Qx Py hKx hKx_sub
  exact ⟨B, hB_nn, fun s hs y hy u hu j hj ↦ by
    simpa only [patchKernelInFrame_two_mul] using hB_le s hs y hy u hu j hj⟩

end RegularFamily

/-! ### 3. Spatial composition `A τ ∘_M H s` -/

section SpatialParametrixComp

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Continuity of `z ↦ (A x z).comp (H s z y)` for any `p`-form kernel `A` continuous in local
frame coordinates and any `(T, m, r)`-regular `p`-form kernel family `H`. -/
theorem continuous_comp_regular_of_continuousOn
    (C : NormalFrameCover hdim o) {T : ℝ} {m r p : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    (hH : IsRegularKernelFamily hdim o T m r H)
    {A : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    (hA_cont : ∀ i j : Fin C.numPatches,
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        patchKernelInFrame (C.patch i) (C.patch j) A q.1 ((C.patch j).chartFromV q.2))
        ((C.patch i).frameCoord ×ˢ (C.patch j).frameCoord))
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Continuous (fun z : M ↦ (A x z).comp (H s z y)) := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  let back : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
      FormKernelFiber 𝓘(ℝ, E) p x y :=
    LinearMap.toContinuousLinearMap
      { toFun := extEndToFormKernel (Qx.frameBasisAt hx) (Py.frameBasisAt hy) p
        map_add' := fun _ _ ↦ by ext α v; simp [extEndToFormKernel_apply]
        map_smul' := fun _ _ ↦ by ext α v; simp [extEndToFormKernel_apply] }
  have hEq : (fun z : M ↦ (A x z).comp (H s z y)) =
      fun z ↦ back (patchKernelCoord Qx Py hx hy ((A x z).comp (H s z y))) := funext fun z ↦
    (extEndToFormKernel_formKernelToExtCoord (Qx.frameBasisAt hx) (Py.frameBasisAt hy) p _).symm
  rw [hEq]
  refine back.continuous.comp (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  obtain ⟨iz, hiz⟩ := C.exists_mem_support z₀
  let Pz := C.patch iz
  have hz₀ : z₀ ∈ Pz.frameSet := Pz.baseSet_subset_frameSet (C.support_subset_baseSet iz hiz)
  have h1 : ContinuousOn (fun z ↦ patchKernelInFrame Qx Pz A (Qx.chartToV x) z) Pz.frameSet := by
    have hcomp : ContinuousOn
        (fun z ↦ patchKernelInFrame Qx Pz A (Qx.chartToV x) (Pz.chartFromV (Pz.chartToV z)))
        Pz.frameSet :=
      (hA_cont ix iz).comp (continuousOn_const.prodMk Pz.contMDiffOn_chartToV.continuousOn)
        fun z hz ↦ ⟨Qx.chartToV_mem_frameCoord hx, Pz.chartToV_mem_frameCoord hz⟩
    exact hcomp.congr fun z hz ↦ by simp only [Pz.chartFromV_chartToV hz]
  have h2 : ContinuousOn (fun z ↦ patchKernelInFrame Pz Py (H s) (Pz.chartToV z) y)
      Pz.frameSet := by
    have hcomp : ContinuousOn
        (fun z ↦ patchKernelInFrame Pz Py (H s) (Pz.chartToV z) (Py.chartFromV (Py.chartToV y)))
        Pz.frameSet :=
      (hH.continuousOn_joint Pz Py).comp
        (continuousOn_const.prodMk (Pz.contMDiffOn_chartToV.continuousOn.prodMk continuousOn_const))
        fun z hz ↦ ⟨hs, Pz.chartToV_mem_frameCoord hz, Py.chartToV_mem_frameCoord hy⟩
    exact hcomp.congr fun z _ ↦ by simp only [Py.chartFromV_chartToV hy]
  have hprod : ContinuousOn
      (fun z ↦ (patchKernelInFrame Qx Pz A (Qx.chartToV x) z).comp
        (patchKernelInFrame Pz Py (H s) (Pz.chartToV z) y)) Pz.frameSet :=
    ((ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
      (ExteriorSpace (4 * k))).continuous₂).comp_continuousOn (h1.prodMk h2)
  refine (hprod.continuousAt (Pz.isOpen_frameSet.mem_nhds hz₀)).congr ?_
  filter_upwards [Pz.isOpen_frameSet.mem_nhds hz₀] with z hz
  rw [patchKernelCoord_def,
    formKernelToExtCoord_comp (Qx.frameBasisAt hx) (Pz.frameBasisAt hz) (Py.frameBasisAt hy) p,
    ← patchKernelCoord_def, ← patchKernelCoord_def,
    patchKernelInFrame_of_mem Qx Pz A (Qx.chartToV_mem_frameCoord hx) hz,
    patchKernelInFrame_of_mem Pz Py (H s) (Pz.chartToV_mem_frameCoord hz) hy]
  have hcongr1 : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
      patchKernelCoord Qx Pz hx' hz (A x' z) = patchKernelCoord Qx Pz hx hz (A x z) := by
    rintro _ _ rfl; rfl
  have hcongr2 : ∀ {z' : M} (hz' : z' ∈ Pz.frameSet), z' = z →
      patchKernelCoord Pz Py hz' hy (H s z' y) = patchKernelCoord Pz Py hz hy (H s z y) := by
    rintro _ _ rfl; rfl
  rw [hcongr1 _ (Qx.chartFromV_chartToV hx), hcongr2 _ (Pz.chartFromV_chartToV hz)]

/-- Specialization of `continuous_comp_regular_of_continuousOn` for `2k`-form kernels expressed
via `TauCeti.kernelInFrame`. -/
theorem continuous_comp_regular_of_kernelInFrame_continuousOn
    (C : NormalFrameCover hdim o) {T : ℝ} {m r : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m r H)
    {A : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hA_cont : ∀ i j : Fin C.numPatches,
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame (C.patch i) (C.patch j) A q.1 ((C.patch j).chartFromV q.2))
        ((C.patch i).frameCoord ×ˢ (C.patch j).frameCoord))
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Continuous (fun z : M ↦ (A x z).comp (H s z y)) :=
  continuous_comp_regular_of_continuousOn C hH (A := A)
    (fun a b ↦ (hA_cont a b).congr fun q _ ↦
      patchKernelInFrame_two_mul (C.patch a) (C.patch b) A q.1 ((C.patch b).chartFromV q.2))
    hs x y

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

theorem integrable_parametrixTerm_comp_regular
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ) {T : ℝ} {m r : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m r H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Integrable (fun z ↦ (parametrixTerm C i N τ x z).comp (H s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont := continuous_comp_regular_of_continuousOn C hH
    (A := parametrixTerm C i N τ) (fun a b ↦
      ((contDiffOn_kernelInFrame_parametrixTerm_joint C i N
        (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun q hq ↦ ⟨hτ, (Set.mem_prod.mp hq).1, (Set.mem_prod.mp hq).2⟩)).congr fun q _ ↦
        patchKernelInFrame_two_mul (C.patch a) (C.patch b) (parametrixTerm C i N τ) q.1
          ((C.patch b).chartFromV q.2)) hs x y
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_parametrix_comp_regular
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m r : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m r H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Integrable (fun z ↦ (parametrix C N τ x z).comp (H s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont := continuous_comp_regular_of_continuousOn C hH
    (A := parametrix C N τ) (fun a b ↦
      ((contDiffOn_kernelInFrame_parametrix_joint C N
        (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun q hq ↦ ⟨hτ, (Set.mem_prod.mp hq).1, (Set.mem_prod.mp hq).2⟩)).congr fun q _ ↦
        patchKernelInFrame_two_mul (C.patch a) (C.patch b) (parametrix C N τ) q.1
          ((C.patch b).chartFromV q.2)) hs x y
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_regular_comp_regular
    (C : NormalFrameCover hdim o) {T : ℝ} {m₁ m₂ r₁ r₂ p : ℕ}
    {H₁ H₂ : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    (hH₁ : IsRegularKernelFamily hdim o T m₁ r₁ H₁)
    (hH₂ : IsRegularKernelFamily hdim o T m₂ r₂ H₂)
    {τ s : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) T) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Integrable (fun z ↦ (H₁ τ x z).comp (H₂ s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont := continuous_comp_regular_of_continuousOn C hH₂ (A := H₁ τ) (fun a b ↦
    (hH₁.continuousOn_joint (C.patch a) (C.patch b)).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Weighted partition-of-unity formula for `patchKernelCoord` of a spatial composition of
arbitrary-degree `p`-form kernels. -/
theorem patchKernelCoord_weighted_spatialKernelComp_eq_sum
    (C : NormalFrameCover hdim o) (Qx Py : NormalFramePatch hdim o) {p : ℕ}
    {A B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet)
    {w : M → ℝ} (hw_cont : Continuous w) (hw_bd : ∀ z, ‖w z‖ ≤ 1)
    (hint : Integrable (fun z ↦ (A (Qx.chartFromV u) z).comp (B z y))
      (riemannianVolume 𝓘(ℝ, E) M)) :
    ∫ z, w z • patchKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy
        ((A (Qx.chartFromV u) z).comp (B z y)) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∑ r : Fin C.numPatches,
        ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
          (w z * C.pou r z) • (patchKernelInFrame Qx (C.patch r) A u z).comp
            (patchKernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  let L : FormKernelFiber 𝓘(ℝ, E) p (Qx.chartFromV u) y →L[ℝ]
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
    LinearMap.toContinuousLinearMap
      { toFun := patchKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy
        map_add' := fun X Y ↦ by ext v S; simp [patchKernelCoord_def, formKernelToExtCoord_def]
        map_smul' := fun c X ↦ by ext v S; simp [patchKernelCoord_def, formKernelToExtCoord_def] }
  have hL_int : Integrable (fun z ↦ L ((A (Qx.chartFromV u) z).comp (B z y)))
      (riemannianVolume 𝓘(ℝ, E) M) := L.integrable_comp hint
  have hterm_eq : ∀ (r : Fin C.numPatches) (z : M),
      Set.indicator (C.patch r).frameSet (fun z ↦
          (w z * C.pou r z) • (patchKernelInFrame Qx (C.patch r) A u z).comp
            (patchKernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z =
      (w z * C.pou r z) • patchKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy
        ((A (Qx.chartFromV u) z).comp (B z y)) := fun r z ↦ by
    by_cases hz : z ∈ (C.patch r).frameSet
    · simp only [Set.indicator_of_mem hz, patchKernelCoord_def,
        formKernelToExtCoord_comp (Qx.frameBasisAt (Qx.chartFromV_mem_frameSet hu))
          ((C.patch r).frameBasisAt hz) (Py.frameBasisAt hy) p,
        patchKernelInFrame_of_mem Qx (C.patch r) A hu hz,
        patchKernelInFrame_of_mem (C.patch r) Py B ((C.patch r).chartToV_mem_frameCoord hz) hy]
      have hcongr : ∀ {z' : M} (hz' : z' ∈ (C.patch r).frameSet), z' = z →
          formKernelToExtCoord ((C.patch r).frameBasisAt hz') (Py.frameBasisAt hy) p (B z' y) =
          formKernelToExtCoord ((C.patch r).frameBasisAt hz) (Py.frameBasisAt hy) p (B z y) := by
        rintro _ _ rfl; rfl
      rw [hcongr _ ((C.patch r).chartFromV_chartToV hz)]
    · have hp0 : C.pou r z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          hz ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hmem))
      simp only [Set.indicator_of_notMem hz, hp0, mul_zero, zero_smul]
  have hpt : ∀ z : M,
      w z • patchKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy
          ((A (Qx.chartFromV u) z).comp (B z y)) =
      ∑ r : Fin C.numPatches,
        Set.indicator (C.patch r).frameSet (fun z ↦
          (w z * C.pou r z) • (patchKernelInFrame Qx (C.patch r) A u z).comp
            (patchKernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z := fun z ↦ by
    simp_rw [hterm_eq, ← Finset.sum_smul, ← Finset.mul_sum, C.sum_pou_eq_one, mul_one]
  have hint_r : ∀ r : Fin C.numPatches,
      Integrable (fun z ↦ Set.indicator (C.patch r).frameSet (fun z ↦
          (w z * C.pou r z) • (patchKernelInFrame Qx (C.patch r) A u z).comp
            (patchKernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z)
        (riemannianVolume 𝓘(ℝ, E) M) := fun r ↦ by
    simp_rw [hterm_eq]
    have hbd : ∀ z, ‖w z * C.pou r z‖ ≤ 1 := fun z ↦ by
      rw [norm_mul, Real.norm_of_nonneg (C.pou.nonneg r z)]
      have hp1 : C.pou r z ≤ 1 :=
        (Finset.single_le_sum (f := fun i ↦ C.pou i z)
          (fun i _ ↦ C.pou.nonneg i z) (Finset.mem_univ r)).trans_eq (C.sum_pou_eq_one z)
      exact (mul_le_of_le_one_left (C.pou.nonneg r z) (hw_bd z)).trans hp1
    refine hL_int.norm.mono'
      ((hw_cont.mul (C.pou r).2.continuous).aestronglyMeasurable.smul hL_int.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbd z)
  rw [show (fun z ↦ w z • patchKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy
        ((A (Qx.chartFromV u) z).comp (B z y))) =
      fun z ↦ ∑ r : Fin C.numPatches,
        Set.indicator (C.patch r).frameSet (fun z ↦
          (w z * C.pou r z) • (patchKernelInFrame Qx (C.patch r) A u z).comp
            (patchKernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z from funext hpt]
  exact integral_finsetSum Finset.univ fun r _ ↦ hint_r r

/-- Partition-of-unity formula for `patchKernelInFrame Qx Py (spatialKernelComp A B) u y` at
arbitrary form degree `p`. -/
theorem patchKernelInFrame_spatialKernelComp_eq_sum
    (C : NormalFrameCover hdim o) (Qx Py : NormalFramePatch hdim o) {p : ℕ}
    {A B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) p x y}
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet)
    (hint : Integrable (fun z ↦ (A (Qx.chartFromV u) z).comp (B z y))
      (riemannianVolume 𝓘(ℝ, E) M)) :
    patchKernelInFrame Qx Py (spatialKernelComp A B) u y =
      ∑ r : Fin C.numPatches,
        ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
          C.pou r z • (patchKernelInFrame Qx (C.patch r) A u z).comp
            (patchKernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [patchKernelInFrame_of_mem Qx Py _ hu hy, spatialKernelComp_def,
    patchKernelCoord_integral Qx Py (Qx.chartFromV_mem_frameSet hu) hy hint]
  have h := patchKernelCoord_weighted_spatialKernelComp_eq_sum C Qx Py hu hy
    (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ by simp) hint
  simpa only [one_smul, one_mul] using h

/-- Weighted partition-of-unity formula for `frameKernelCoord` of a spatial composition. -/
theorem frameKernelCoord_weighted_spatialKernelComp_eq_sum
    (C : NormalFrameCover hdim o) (Qx Py : NormalFramePatch hdim o)
    {A B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet)
    {w : M → ℝ} (hw_cont : Continuous w) (hw_bd : ∀ z, ‖w z‖ ≤ 1)
    (hint : Integrable (fun z ↦ (A (Qx.chartFromV u) z).comp (B z y))
      (riemannianVolume 𝓘(ℝ, E) M)) :
    ∫ z, w z • frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy
        ((A (Qx.chartFromV u) z).comp (B z y)) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∑ r : Fin C.numPatches,
        ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
          (w z * C.pou r z) • (kernelInFrame Qx (C.patch r) A u z).comp
            (kernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  simpa only [patchKernelCoord_two_mul, patchKernelInFrame_two_mul] using
    patchKernelCoord_weighted_spatialKernelComp_eq_sum C Qx Py hu hy hw_cont hw_bd hint

/-- Partition-of-unity formula for `kernelInFrame Qx Py (spatialKernelComp A B) u y`. -/
theorem kernelInFrame_spatialKernelComp_eq_sum
    (C : NormalFrameCover hdim o) (Qx Py : NormalFramePatch hdim o)
    {A B : ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet)
    (hint : Integrable (fun z ↦ (A (Qx.chartFromV u) z).comp (B z y))
      (riemannianVolume 𝓘(ℝ, E) M)) :
    kernelInFrame Qx Py (spatialKernelComp A B) u y =
      ∑ r : Fin C.numPatches,
        ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
          C.pou r z • (kernelInFrame Qx (C.patch r) A u z).comp
            (kernelInFrame (C.patch r) Py B ((C.patch r).chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  simpa only [patchKernelInFrame_two_mul] using
    patchKernelInFrame_spatialKernelComp_eq_sum C Qx Py hu hy hint

end SpatialParametrixComp

end PaperLib

end
