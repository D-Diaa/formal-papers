module

public import PaperLib.Geometry.Contact.QuotientApprox

/-!
# Strict Contact Transition Model and Near-Peak Error Bounds

This module sets up the strict contact chart transition decomposition, the degree-`≤ 2`
quadratic model polynomials `nearPeakModelPolys`, and the uniform `C¹` remainder bounds
`nearPeak_error_bounds` used in `ContactNearPeakApprox`.

The proof decomposes the strict contact chart transition `ψ = U.chart p ∘ (U.chart q).symm` via
`strictContact_decomposition_and_cubic_bound` and `heisenbergTranslate`, isolates the exact
degree-`≤ 2` quadratic model exponent `P₂` with `(P₂.eval x).re ≤ 1` (preventing any `exp(L²)`
amplification of the `O(L³ / √k)` transition error), and expands `exp P₂` via
`CpxPoly.norm_exp_sub_eval_expTaylor_le`.

## References
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, J. Differential Geom.
  44 (1996), no. 4, 666–705. DOI: 10.4310/jdg/1214459407.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter TauCeti

public section

namespace PaperLib.Contact

section TransitionModel

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-! ### 1. Calculus Helpers for `delU` and `Complex.exp` -/

/-- Elementary exponential perturbation bound `‖exp b - 1‖ ≤ ‖b‖ * exp ‖b‖` for all `b : ℂ`. -/
theorem norm_exp_sub_one_le (b : ℂ) :
    ‖Complex.exp b - 1‖ ≤ ‖b‖ * Real.exp ‖b‖ := by
  let φ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * b)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (b * Complex.exp ((t : ℂ) * b)) (Set.Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * b) ((1 : ℂ) * b) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const b
    rw [one_mul] at h1
    have h2 : HasDerivAt φ (Complex.exp ((t : ℂ) * b) * b) t := h1.cexp
    rw [mul_comm] at h2
    exact h2.hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖b * Complex.exp ((t : ℂ) * b)‖ ≤ ‖b‖ * Real.exp ‖b‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg b)
    have hre : ((t : ℂ) * b).re ≤ ‖(t : ℂ) * b‖ := Complex.re_le_norm _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at hre
    exact hre.trans (by nlinarith [ht.2, norm_nonneg b])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [φ] using hmvt

theorem delU_congr {f g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (h : f =ᶠ[𝓝 x] g) :
    delU f x = delU g x := by
  dsimp only [delU_def]; rw [h.fderiv_eq]

theorem delU_mul {f g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    delU (fun u ↦ f u * g u) x = delU f x * g x + f x * delU g x := by
  dsimp only [delU_def]
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem delU_cexp {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    delU (fun u ↦ Complex.exp (f u)) x = delU f x * Complex.exp (f x) := by
  dsimp only [delU_def]
  have hc := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  have heq : (fun u ↦ Complex.exp (f u)) = Complex.exp ∘ f := rfl
  rw [heq, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

theorem norm_delU_le {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} :
    ‖delU f x‖ ≤ ‖fderiv ℝ f x‖ := by
  dsimp only [delU_def]
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  have hs0 : ‖(Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)‖ = 1 := by simp [Pi.norm_single]
  have hs1 : ‖(Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)‖ = 1 := by simp [Pi.norm_single]
  have h0 : ‖fderiv ℝ f x (Pi.single 0 1)‖ ≤ ‖fderiv ℝ f x‖ := by
    simpa [hs0] using (fderiv ℝ f x).le_opNorm (Pi.single 0 1)
  have h1 : ‖Complex.I * fderiv ℝ f x (Pi.single 1 1)‖ ≤ ‖fderiv ℝ f x‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa [hs1] using (fderiv ℝ f x).le_opNorm (Pi.single 1 1)
  have hsub := norm_sub_le (fderiv ℝ f x (Pi.single 0 1)) (Complex.I * fderiv ℝ f x (Pi.single 1 1))
  linarith

theorem norm_delU_ofReal_le {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    ‖delU (fun u ↦ (φ u : ℂ)) x‖ ≤ ‖fderiv ℝ φ x‖ := by
  have hc : HasFDerivAt (fun u ↦ (φ u : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt
  have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  calc ‖delU (fun u ↦ (φ u : ℂ)) x‖
      ≤ ‖fderiv ℝ (fun u ↦ (φ u : ℂ)) x‖ := norm_delU_le
    _ = ‖Complex.ofRealCLM.comp (fderiv ℝ φ x)‖ := by rw [hc.fderiv]
    _ ≤ ‖Complex.ofRealCLM‖ * ‖fderiv ℝ φ x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ φ x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖fderiv ℝ φ x‖ := one_mul _

/-- Linear map `x ↦ uCoord x / √k : (Fin 3 → ℝ) →L[ℝ] ℂ` with operator norm `≤ 2 / √k`. -/
@[expose] noncomputable def uScaledCLM (k : ℝ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (scaleCubeCLM k)

theorem uScaledCLM_apply (k : ℝ) (x : Fin 3 → ℝ) :
    uScaledCLM k x = ((Real.sqrt k)⁻¹ : ℝ) • uCoord x := by
  change (scaleCubeCLM k x).1 = ((Real.sqrt k)⁻¹ : ℝ) • uCoord x
  rw [scaleCubeCLM_apply]
  dsimp [scaleCube_def]
  apply Complex.ext <;>
    simp only [uCoord_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      div_eq_mul_inv] <;> ring

theorem norm_uScaledCLM_le {k : ℝ} (hk : 0 < k) :
    ‖uScaledCLM k‖ ≤ 2 / Real.sqrt k := by
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [uScaledCLM_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq)]
  have hu : ‖uCoord x‖ ≤ 2 * ‖x‖ := by
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    have hle : ‖uCoord x‖ ≤ |x 0| + |x 1| := Complex.norm_le_abs_re_add_abs_im (uCoord x)
    linarith
  calc (Real.sqrt k)⁻¹ * ‖uCoord x‖ ≤ (Real.sqrt k)⁻¹ * (2 * ‖x‖) :=
        mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hsq.le)
    _ = (2 / Real.sqrt k) * ‖x‖ := by ring

/-! ### 2. Strict Contact Transition Decomposition and Quadratic Model Polynomials -/

/-- Strict contact transition decomposition around `q` into `U.chart p` when
`U.distY q p < U.δTr`. -/
theorem strictContact_transition_decomp {q p : Y} (hqp : U.distY q p < U.δTr) :
    let ψ := fun z ↦ U.chart p ((U.chart q).symm z)
    let z₀ := U.chart p q
    let g : ℂ → ℂ := fun w ↦ (ψ (w, 0)).1 - z₀.1
    let h : ℂ → ℝ := fun w ↦ (ψ (w, 0)).2 - z₀.2 + (1 / 2 : ℝ) * cpxOmega z₀.1 (ψ (w, 0)).1
    let A : ℂ →L[ℝ] ℂ := fderiv ℝ g 0
    (∀ z ∈ Metric.ball (0 : ℂ × ℝ) U.rTr,
      ψ z = (g z.1 + z₀.1, z.2 + h z.1 + z₀.2 - (1 / 2 : ℝ) * cpxOmega z₀.1 (g z.1))) ∧
    g 0 = 0 ∧ h 0 = 0 ∧
    ‖A‖ ≤ U.CTr ∧
    ContDiffOn ℝ ∞ g (Metric.ball 0 U.rTr) ∧
    ContDiffOn ℝ ∞ h (Metric.ball 0 U.rTr) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖fderiv ℝ g w - A‖ ≤ U.M₂ * ‖w‖) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖g w - A w‖ ≤ U.M₂ * ‖w‖ ^ 2) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      ‖fderiv ℝ h w‖ ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 2) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      |h w| ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 3) := by
  intro ψ z₀ g h A
  have hq0 : (U.chart q).symm 0 = q := by
    have h1 := (U.chart q).toPartialEquiv.left_inv (U.mem_source q)
    rwa [U.chart_self q] at h1
  let φ : ℂ × ℝ → ℂ × ℝ := fun z ↦ (heisenbergTranslate z₀).symm (ψ z)
  have hφ_eq : ∀ z : ℂ × ℝ, φ z =
      ((ψ z).1 - z₀.1, (ψ z).2 - z₀.2 + (1 / 2 : ℝ) * cpxOmega z₀.1 (ψ z).1) := fun z ↦
    heisenbergTranslate_symm_apply z₀ (ψ z)
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, ψ]; rw [hq0]; exact heisenbergTranslate_symm_self z₀
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Metric.ball 0 U.rTr) := U.trans_contDiffOn q p hqp
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 U.rTr) :=
    ((contMDiff_iff_contDiff.mp (heisenbergTranslate z₀).symm.contMDiff).comp_contDiffOn hψ_cd)
  have hφ_surj : ∀ z ∈ Metric.ball (0 : ℂ × ℝ) U.rTr, Function.Surjective (fderiv ℝ φ z) := by
    intro z hz
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.rTr := Metric.ball_subset_closedBall hz
    have hzt : z ∈ (U.chart q).target :=
      U.closedBall_subset_target q
        (Metric.closedBall_subset_closedBall (by linarith [U.rTr_le, U.r₀_pos]) hz_cl)
    have hmp := U.trans_mapsTo q p hqp z hz_cl
    have hψz_t : ψ z ∈ (U.chart p).target :=
      U.closedBall_subset_target p (Metric.ball_subset_closedBall hmp.2)
    let φ_inv : ℂ × ℝ → ℂ × ℝ :=
      fun u ↦ U.chart q ((U.chart p).symm (heisenbergTranslate z₀ u))
    have hinv_at : DifferentiableAt ℝ φ_inv (φ z) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (heisenbergTranslate z₀) (φ z) :=
        (heisenbergTranslate z₀).contMDiff.contMDiffAt
      have htr : heisenbergTranslate z₀ (φ z) = ψ z := (heisenbergTranslate z₀).right_inv (ψ z)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart p).symm
          (heisenbergTranslate z₀ (φ z)) := by
        rw [htr]
        exact (U.chart p).symm.contMDiffOn.contMDiffAt ((U.chart p).open_target.mem_nhds hψz_t)
      have hli : (U.chart p).symm (heisenbergTranslate z₀ (φ z)) = (U.chart q).symm z := by
        rw [htr]; exact (U.chart p).toPartialEquiv.left_inv hmp.1
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ (U.chart q)
          ((U.chart p).symm (heisenbergTranslate z₀ (φ z))) := by
        rw [hli]; exact (U.chart q).contMDiffOn.contMDiffAt
          ((U.chart q).open_source.mem_nhds ((U.chart q).map_target hzt))
      exact (contMDiffAt_iff_contDiffAt.mp (h3.comp (φ z) (h2.comp (φ z) h1))).differentiableAt
        (by simp)
    have hφ_at : DifferentiableAt ℝ φ z :=
      (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hcomp_id : φ ∘ φ_inv =ᶠ[𝓝 (φ z)] id := by
      have hcont_H : ContinuousAt (heisenbergTranslate z₀) (φ z) :=
        (heisenbergTranslate z₀).continuous.continuousAt
      have htr : heisenbergTranslate z₀ (φ z) = ψ z := (heisenbergTranslate z₀).right_inv (ψ z)
      have hopen1 : IsOpen ((U.chart p).target ∩ (U.chart p).symm ⁻¹' (U.chart q).source) :=
        (U.chart p).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
          (U.chart p).open_target (U.chart q).open_source
      have hmem1 : heisenbergTranslate z₀ (φ z) ∈
          (U.chart p).target ∩ (U.chart p).symm ⁻¹' (U.chart q).source := by
        rw [htr]
        refine ⟨hψz_t, ?_⟩
        rw [mem_preimage]
        dsimp only [ψ]
        have hli : (U.chart p).symm.toPartialEquiv
            ((U.chart p).toPartialEquiv ((U.chart q).symm.toPartialEquiv z)) =
            (U.chart q).symm.toPartialEquiv z := (U.chart p).toPartialEquiv.left_inv hmp.1
        rw [hli]
        exact (U.chart q).map_target hzt
      filter_upwards [hcont_H.preimage_mem_nhds (hopen1.mem_nhds hmem1)] with u hu
      dsimp only [Function.comp, id, φ, ψ, φ_inv]
      have hq_li : (U.chart q).symm (U.chart q ((U.chart p).symm (heisenbergTranslate z₀ u))) =
          (U.chart p).symm (heisenbergTranslate z₀ u) := (U.chart q).left_inv hu.2
      have hp_ri : U.chart p ((U.chart p).symm (heisenbergTranslate z₀ u)) =
          heisenbergTranslate z₀ u := (U.chart p).right_inv hu.1
      rw [hq_li, hp_ri]
      exact (heisenbergTranslate z₀).symm_apply_apply u
    have hφ_inv_self : φ_inv (φ z) = z := by
      dsimp only [φ_inv, φ, ψ]
      rw [(heisenbergTranslate z₀).apply_symm_apply]
      have hli : (U.chart p).symm.toPartialEquiv
          ((U.chart p).toPartialEquiv ((U.chart q).symm.toPartialEquiv z)) =
          (U.chart q).symm.toPartialEquiv z := (U.chart p).toPartialEquiv.left_inv hmp.1
      rw [hli]
      exact (U.chart q).toPartialEquiv.right_inv hzt
    have hderiv_id : (fderiv ℝ φ z).comp (fderiv ℝ φ_inv (φ z)) =
        ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
      have h1 := hcomp_id.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_id] at h1
      rw [← h1, fderiv_comp (φ z) (by rwa [hφ_inv_self]) hinv_at, hφ_inv_self]
    intro v
    refine ⟨fderiv ℝ φ_inv (φ z) v, ?_⟩
    have := congrArg (fun L : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) ↦ L v) hderiv_id
    simpa using this
  have hφ_pb : ∀ z ∈ Metric.ball (0 : ℂ × ℝ) U.rTr, ∀ v : ℂ × ℝ,
      symDarbouxForm.1 (φ z) ![fderiv ℝ φ z v] = symDarbouxForm.1 z ![v] := by
    intro z hz v
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.rTr := Metric.ball_subset_closedBall hz
    have hzt : z ∈ (U.chart q).target :=
      U.closedBall_subset_target q
        (Metric.closedBall_subset_closedBall (by linarith [U.rTr_le, U.r₀_pos]) hz_cl)
    have hmp := U.trans_mapsTo q p hqp z hz_cl
    have hψ_at : DifferentiableAt ℝ ψ z :=
      (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hfd : fderiv ℝ φ z v = heisenbergLin (-z₀.1) (fderiv ℝ ψ z v) := by
      have hc : HasFDerivAt φ ((heisenbergLin (-z₀.1)).comp (fderiv ℝ ψ z)) z :=
        (hasFDerivAt_heisenbergTranslate_symm z₀ (ψ z)).comp z hψ_at.hasFDerivAt
      rw [hc.fderiv]; rfl
    rw [hfd]
    have hpb_H : symDarbouxForm.1 (φ z) ![heisenbergLin (-z₀.1) (fderiv ℝ ψ z v)] =
        symDarbouxForm.1 (ψ z) ![fderiv ℝ ψ z v] := by
      rw [symDarbouxForm_apply, symDarbouxForm_apply, hφ_eq, heisenbergLin_apply]
      simp only [cpxOmega_def, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [hpb_H]
    exact transition_symDarbouxForm_pullback U q p hzt hmp.1 v
  have hg_eq : (fun w : ℂ ↦ (φ (w, 0)).1) = g := funext fun w ↦ by simp [g, hφ_eq]
  have hh_eq : (fun w : ℂ ↦ (φ (w, 0)).2) = h := funext fun w ↦ by simp [h, hφ_eq]
  have hD2g : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun u : ℂ ↦ (φ (u, 0)).1) z) w‖ ≤ U.M₂ := by
    intro w hw
    have hw0 : (w, (0 : ℝ)) ∈ Metric.ball (0 : ℂ × ℝ) U.rTr := by
      rw [mem_ball_zero_iff, Prod.norm_def]; simpa using mem_ball_zero_iff.mp hw
    have hopen_c : IsOpen (Metric.ball (0 : ℂ) U.rTr) := Metric.isOpen_ball
    have h1_ev : fderiv ℝ (fun u : ℂ ↦ (φ (u, 0)).1) =ᶠ[𝓝 w]
        fun z : ℂ ↦ ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
          ((fderiv ℝ ψ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))) := by
      filter_upwards [hopen_c.mem_nhds hw] with z hz
      have hz0 : (z, (0 : ℝ)) ∈ Metric.ball (0 : ℂ × ℝ) U.rTr := by
        rw [mem_ball_zero_iff, Prod.norm_def]; simpa using mem_ball_zero_iff.mp hz
      have hψ_at : DifferentiableAt ℝ ψ (z, 0) :=
        (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz0)).differentiableAt (by simp)
      have hc : HasFDerivAt g
          ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
            ((fderiv ℝ ψ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))) z := by
        have hinl : HasFDerivAt (fun u : ℂ ↦ (u, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
          (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
        have hcomp := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp z
          (hψ_at.hasFDerivAt.comp z hinl)
        exact hcomp.sub_const z₀.1
      rw [hg_eq]
      exact hc.fderiv
    let L_post : ((ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℂ ℝ)).comp
        ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) (ℂ × ℝ)).flip (ContinuousLinearMap.inl ℝ ℂ ℝ))
    have hL_norm : ‖L_post‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u ↦ ?_
      change ‖(M (u, 0)).1‖ ≤ ‖M‖ * ‖u‖
      calc ‖(M (u, 0)).1‖ ≤ ‖M (u, 0)‖ := norm_fst_le _
        _ ≤ ‖M‖ * ‖(u, (0 : ℝ))‖ := M.le_opNorm _
        _ = ‖M‖ * ‖u‖ := by simp [Prod.norm_def]
    have hDψ_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (w, 0) := by
      have h2 := hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw0)
      exact (h2.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)
    have hcomp_d : HasFDerivAt (fun z : ℂ ↦ L_post (fderiv ℝ ψ (z, 0)))
        (L_post.comp ((fderiv ℝ (fderiv ℝ ψ) (w, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))) w := by
      have hinl : HasFDerivAt (fun z : ℂ ↦ (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) w :=
        (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
      exact L_post.hasFDerivAt.comp w (hDψ_diff.hasFDerivAt.comp w hinl)
    have hfun_eq : (fun z : ℂ ↦ (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        ((fderiv ℝ ψ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))) =
        fun z : ℂ ↦ L_post (fderiv ℝ ψ (z, 0)) := rfl
    rw [h1_ev.fderiv_eq, hfun_eq, hcomp_d.fderiv]
    have hinl : ‖ContinuousLinearMap.inl ℝ ℂ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      simp [Prod.norm_def]
    calc ‖L_post.comp ((fderiv ℝ (fderiv ℝ ψ) (w, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))‖
        ≤ ‖L_post‖ * ‖(fderiv ℝ (fderiv ℝ ψ) (w, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ ψ) (w, 0)‖ * ‖ContinuousLinearMap.inl ℝ ℂ ℝ‖) :=
          mul_le_mul hL_norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (U.M₂ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (U.trans_fderiv2_le q p hqp (w, 0) hw0) hinl (norm_nonneg _) U.M₂_nonneg)
            zero_le_one
      _ = U.M₂ := by ring
  obtain ⟨hsplit, hg0, hh0, _, hDg_sub, hg_sub, hDh_b, hh_b⟩ :=
    strictContact_decomposition_and_cubic_bound U.rTr_pos U.M₂_nonneg
      (hψ_cd := hφ_cd.of_le (by simp)) hφ0 hφ_surj hφ_pb hD2g
  rw [hg_eq] at hg0 hDg_sub hg_sub hDh_b hh_b
  rw [hh_eq] at hh0 hDh_b hh_b
  have hA_norm : ‖A‖ ≤ U.CTr := by
    have hψ_at : DifferentiableAt ℝ ψ 0 :=
      (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self U.rTr_pos))).differentiableAt
        (by simp)
    have hAg : HasFDerivAt g
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
          ((fderiv ℝ ψ 0).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))) 0 := by
      have hinl : HasFDerivAt (fun w : ℂ ↦ (w, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) 0 :=
        (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
      have hcomp := HasFDerivAt.comp (f := fun w : ℂ ↦ (w, (0 : ℝ))) (0 : ℂ)
        hψ_at.hasFDerivAt hinl
      exact ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp (0 : ℂ) hcomp).sub_const z₀.1
    change ‖fderiv ℝ g 0‖ ≤ U.CTr
    rw [hAg.fderiv]
    have htr : ‖fderiv ℝ ψ 0‖ ≤ U.CTr :=
      U.trans_fderiv_le q p hqp 0 (mem_ball_self U.rTr_pos)
    refine ContinuousLinearMap.opNorm_le_bound _ U.CTr_pos.le fun u ↦ ?_
    change ‖(fderiv ℝ ψ 0 (u, 0)).1‖ ≤ U.CTr * ‖u‖
    calc ‖(fderiv ℝ ψ 0 (u, 0)).1‖ ≤ ‖fderiv ℝ ψ 0 (u, 0)‖ := norm_fst_le _
      _ ≤ ‖fderiv ℝ ψ 0‖ * ‖(u, (0 : ℝ))‖ := (fderiv ℝ ψ 0).le_opNorm _
      _ ≤ U.CTr * ‖u‖ := by
          simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right htr (norm_nonneg u)
  have hψ_split : ∀ z ∈ Metric.ball (0 : ℂ × ℝ) U.rTr,
      ψ z = (g z.1 + z₀.1, z.2 + h z.1 + z₀.2 - (1 / 2 : ℝ) * cpxOmega z₀.1 (g z.1)) := by
    intro z hz
    have h1 := hsplit z hz
    have h2 : ψ z = heisenbergTranslate z₀ (φ z) :=
      ((heisenbergTranslate z₀).apply_symm_apply (ψ z)).symm
    have hg1 : (φ (z.1, 0)).1 = g z.1 := congrFun hg_eq z.1
    have hh1 : (φ (z.1, 0)).2 = h z.1 := congrFun hh_eq z.1
    rw [h2, h1, heisenbergTranslate_apply]
    dsimp only
    rw [hg1, hh1]
  have hCh_le : (2 * ‖A‖ + U.M₂ * U.rTr) * U.M₂ ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ :=
    mul_le_mul_of_nonneg_right (by linarith) U.M₂_nonneg
  have hinl_cd : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (w, (0 : ℝ))) (Metric.ball 0 U.rTr) :=
    (ContinuousLinearMap.inl ℝ ℂ ℝ).contDiff.contDiffOn
  have hmaps_inl : MapsTo (fun w : ℂ ↦ (w, (0 : ℝ)))
      (Metric.ball 0 U.rTr) (Metric.ball 0 U.rTr) :=
    fun w hw ↦ by rw [mem_ball_zero_iff, Prod.norm_def]; simpa using mem_ball_zero_iff.mp hw
  have hφ_inl : ContDiffOn ℝ ∞ (fun w : ℂ ↦ φ (w, 0)) (Metric.ball 0 U.rTr) :=
    hφ_cd.comp hinl_cd hmaps_inl
  have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 U.rTr) := by
    rw [← hg_eq]; exact contDiff_fst.comp_contDiffOn hφ_inl
  have hh_cd : ContDiffOn ℝ ∞ h (Metric.ball 0 U.rTr) := by
    rw [← hh_eq]; exact contDiff_snd.comp_contDiffOn hφ_inl
  refine ⟨hψ_split, hg0, hh0, hA_norm, hg_cd, hh_cd, hDg_sub, hg_sub,
    fun w hw ↦ (hDh_b w hw).trans (mul_le_mul_of_nonneg_right hCh_le (sq_nonneg ‖w‖)),
    fun w hw ↦ (hh_b w hw).trans (mul_le_mul_of_nonneg_right hCh_le (pow_nonneg (norm_nonneg w) 3))⟩

/-- Build the degree-`≤ 2` quadratic model exponent `P_2`, its holomorphic derivative `dP_2`,
the linear amplitude `Q_1`, and its derivative `dQ_1` as explicit `CpxPoly`s. -/
@[expose] noncomputable def nearPeakModelPolys (u₀ : ℂ) (s₀ : ℝ) (A : ℂ →L[ℝ] ℂ) :
    CpxPoly × CpxPoly × CpxPoly × CpxPoly :=
  let x0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let a1 : ℂ := A 1
  let a2 : ℂ := A Complex.I
  let Wre : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C u₀.re + MvPolynomial.C a1.re * x0 + MvPolynomial.C a2.re * x1
  let Wim : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C u₀.im + MvPolynomial.C a1.im * x0 + MvPolynomial.C a2.im * x1
  let Q1 : CpxPoly := ⟨Wre, Wim⟩
  let dQ1 : CpxPoly := CpxPoly.const ((1 / 2 : ℂ) * (a1 - Complex.I * a2))
  let P2_im : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (-(1 / 2 : ℝ) * cpxOmega u₀ a1) * x0 +
    MvPolynomial.C (-(1 / 2 : ℝ) * cpxOmega u₀ a2) * x1
  let P2_re : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (-(1 / 4 : ℝ)) * (Wre * Wre + Wim * Wim - x0 * x0 - x1 * x1) -
    MvPolynomial.C ((1 / 2 : ℝ) * s₀ ^ 2) - MvPolynomial.C s₀ * x2
  let P2 : CpxPoly := ⟨P2_re, P2_im⟩
  let d0_re : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (-(1 / 2 : ℝ)) *
      (MvPolynomial.C a1.re * Wre + MvPolynomial.C a1.im * Wim - x0)
  let d1_re : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (-(1 / 2 : ℝ)) *
      (MvPolynomial.C a2.re * Wre + MvPolynomial.C a2.im * Wim - x1)
  let d0_P2 : CpxPoly := ⟨d0_re, MvPolynomial.C (-(1 / 2 : ℝ) * cpxOmega u₀ a1)⟩
  let d1_P2 : CpxPoly := ⟨d1_re, MvPolynomial.C (-(1 / 2 : ℝ) * cpxOmega u₀ a2)⟩
  let dP2 : CpxPoly := (d0_P2.sub (d1_P2.smul Complex.I)).smul (1 / 2 : ℂ)
  (P2, dP2, Q1, dQ1)

theorem nearPeakModelPolys_deg (u₀ : ℂ) (s₀ : ℝ) (A : ℂ →L[ℝ] ℂ) :
    let polys := nearPeakModelPolys u₀ s₀ A
    polys.1.deg ≤ 2 ∧ polys.2.1.deg ≤ 1 ∧ polys.2.2.1.deg ≤ 1 ∧ polys.2.2.2.deg = 0 := by
  dsimp only [nearPeakModelPolys]
  have hX : ∀ i : Fin 3, (MvPolynomial.X (R := ℝ) i).totalDegree ≤ 1 := fun i ↦ by
    rw [MvPolynomial.totalDegree_X]
  have hCX : ∀ (c : ℝ) (i : Fin 3), (MvPolynomial.C c * MvPolynomial.X i).totalDegree ≤ 1 :=
    fun c i ↦ (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hlin : ∀ (c₀ c₁ c₂ : ℝ),
      (MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 3) +
        MvPolynomial.C c₂ * MvPolynomial.X (1 : Fin 3)).totalDegree ≤ 1 := fun c₀ c₁ c₂ ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hCX c₂ 1))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by rw [MvPolynomial.totalDegree_C]; omega) (hCX c₁ 0))
  have hWre := hlin u₀.re (A 1).re (A Complex.I).re
  have hWim := hlin u₀.im (A 1).im (A Complex.I).im
  have hmul2 : ∀ p q : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ 1 → q.totalDegree ≤ 1 →
      (p * q).totalDegree ≤ 2 := fun p q hp hq ↦
    (MvPolynomial.totalDegree_mul p q).trans (by omega)
  have hCmul1 : ∀ (c : ℝ) (p : MvPolynomial (Fin 3) ℝ), p.totalDegree ≤ 1 →
      (MvPolynomial.C c * p).totalDegree ≤ 1 := fun c p hp ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C]; omega)
  have hCmul2 : ∀ (c : ℝ) (p : MvPolynomial (Fin 3) ℝ), p.totalDegree ≤ 2 →
      (MvPolynomial.C c * p).totalDegree ≤ 2 := fun c p hp ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C]; omega)
  refine ⟨?_, ?_, max_le hWre hWim, CpxPoly.deg_const _⟩
  · refine max_le ?_ ?_
    · refine (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ?_ ((hCX s₀ 2).trans (by omega)))
      refine (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
      refine hCmul2 _ _ ?_
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hmul2 _ _ (hX 1) (hX 1)))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hmul2 _ _ (hX 0) (hX 0)))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hmul2 _ _ hWre hWre) (hmul2 _ _ hWim hWim))
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((hCX _ 0).trans (by omega)) ((hCX _ 1).trans (by omega)))
  · refine (CpxPoly.deg_smul _ _).trans ((CpxPoly.deg_sub _ _).trans (max_le ?_ ?_))
    · refine max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega)
      refine hCmul1 _ _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hX 0)))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hCmul1 _ _ hWre) (hCmul1 _ _ hWim))
    · refine (CpxPoly.deg_smul _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
      refine hCmul1 _ _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hX 1)))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hCmul1 _ _ hWre) (hCmul1 _ _ hWim))

theorem nearPeakModelPolys_eval (u₀ : ℂ) (s₀ : ℝ) (A : ℂ →L[ℝ] ℂ) (x : Fin 3 → ℝ) :
    let polys := nearPeakModelPolys u₀ s₀ A
    polys.2.2.1.eval x = u₀ + A (uCoord x) ∧
    polys.1.eval x =
      Complex.I * ((-(1 / 2 : ℝ) * cpxOmega u₀ (A (uCoord x)) : ℝ) : ℂ) -
        ((1 / 4 : ℝ) * (‖u₀ + A (uCoord x)‖ ^ 2 - ‖uCoord x‖ ^ 2) +
          (1 / 2 : ℝ) * ((s₀ + x 2) ^ 2 - (x 2) ^ 2) : ℝ) ∧
    delU (polys.1.eval) x = polys.2.1.eval x ∧
    delU (polys.2.2.1.eval) x = polys.2.2.2.eval x ∧
    DifferentiableAt ℝ (polys.1.eval) x ∧
    DifferentiableAt ℝ (polys.2.2.1.eval) x := by
  intro polys
  have hAu : ∀ v : Fin 3 → ℝ, A (uCoord v) = v 0 • A 1 + v 1 • A Complex.I := fun v ↦ by
    have hu : uCoord v = v 0 • (1 : ℂ) + v 1 • Complex.I := by
      apply Complex.ext <;> simp [uCoord_def]
    rw [hu, map_add, map_smul, map_smul]
  have hQ1 : ∀ v : Fin 3 → ℝ, polys.2.2.1.eval v = u₀ + A (uCoord v) := fun v ↦ by
    rw [hAu v]
    apply Complex.ext <;> simp [polys, nearPeakModelPolys, CpxPoly.eval_def] <;> ring
  have hP2 : ∀ v : Fin 3 → ℝ, polys.1.eval v =
      Complex.I * ((-(1 / 2 : ℝ) * cpxOmega u₀ (A (uCoord v)) : ℝ) : ℂ) -
        ((1 / 4 : ℝ) * (‖u₀ + A (uCoord v)‖ ^ 2 - ‖uCoord v‖ ^ 2) +
          (1 / 2 : ℝ) * ((s₀ + v 2) ^ 2 - (v 2) ^ 2) : ℝ) := fun v ↦ by
    have hW : (u₀ + A (uCoord v)).re = u₀.re + (A 1).re * v 0 + (A Complex.I).re * v 1 ∧
        (u₀ + A (uCoord v)).im = u₀.im + (A 1).im * v 0 + (A Complex.I).im * v 1 := by
      rw [hAu v]; constructor <;> simp <;> ring
    have hnsq : ‖u₀ + A (uCoord v)‖ ^ 2 =
        (u₀ + A (uCoord v)).re ^ 2 + (u₀ + A (uCoord v)).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have husq : ‖uCoord v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [uCoord_def]; ring
    have hω : cpxOmega u₀ (A (uCoord v)) =
        v 0 * cpxOmega u₀ (A 1) + v 1 * cpxOmega u₀ (A Complex.I) := by
      rw [hAu v, cpxOmega_add_right, cpxOmega_smul_right, cpxOmega_smul_right]
    apply Complex.ext
    · rw [hnsq, husq, hW.1, hW.2]
      simp only [polys, nearPeakModelPolys, CpxPoly.eval_def, Complex.sub_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
        sub_zero, map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rw [hω]
      simp only [polys, nearPeakModelPolys, CpxPoly.eval_def, Complex.sub_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul,
        sub_zero, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  have hQ1_hd : HasFDerivAt polys.2.2.1.eval
      (p0.smulRight (A 1) + p1.smulRight (A Complex.I)) x := by
    have heq : polys.2.2.1.eval = fun v ↦
        u₀ + (p0.smulRight (A 1) + p1.smulRight (A Complex.I)) v := by
      funext v; rw [hQ1 v, hAu v]; simp [p0, p1]
    rw [heq]; exact (ContinuousLinearMap.hasFDerivAt _).const_add u₀
  have hdelQ1 : delU (polys.2.2.1.eval) x = polys.2.2.2.eval x := by
    dsimp only [delU_def]
    rw [hQ1_hd.fderiv]
    simp [polys, nearPeakModelPolys, CpxPoly.eval_const, p0, p1]
  let W_re : (Fin 3 → ℝ) → ℝ := fun v ↦ u₀.re + (A 1).re * v 0 + (A Complex.I).re * v 1
  let W_im : (Fin 3 → ℝ) → ℝ := fun v ↦ u₀.im + (A 1).im * v 0 + (A Complex.I).im * v 1
  have hWre_d : HasFDerivAt W_re (((A 1).re • p0) + ((A Complex.I).re • p1)) x :=
    (((p0.hasFDerivAt (x := x)).const_mul (A 1).re).const_add u₀.re).fun_add
      ((p1.hasFDerivAt (x := x)).const_mul (A Complex.I).re)
  have hWim_d : HasFDerivAt W_im (((A 1).im • p0) + ((A Complex.I).im • p1)) x :=
    (((p0.hasFDerivAt (x := x)).const_mul (A 1).im).const_add u₀.im).fun_add
      ((p1.hasFDerivAt (x := x)).const_mul (A Complex.I).im)
  have hre_d : HasFDerivAt (fun v ↦ (polys.1.eval v).re)
      ((-(1 / 4 : ℝ)) •
        (((2 * W_re x) • (((A 1).re • p0) + ((A Complex.I).re • p1)) +
          (2 * W_im x) • (((A 1).im • p0) + ((A Complex.I).im • p1))) -
          (2 * x 0) • p0 - (2 * x 1) • p1) - s₀ • p2) x := by
    have hsq1 : HasFDerivAt (fun v ↦ W_re v ^ 2)
        ((2 * W_re x) • (((A 1).re • p0) + ((A Complex.I).re • p1))) x := by
      simpa [pow_one, mul_assoc] using hWre_d.pow 2
    have hsq2 : HasFDerivAt (fun v ↦ W_im v ^ 2)
        ((2 * W_im x) • (((A 1).im • p0) + ((A Complex.I).im • p1))) x := by
      simpa [pow_one, mul_assoc] using hWim_d.pow 2
    have hx0 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (v 0) ^ 2) ((2 * x 0) • p0) x := by
      change HasFDerivAt (fun v : Fin 3 → ℝ ↦ (p0 v) ^ 2) ((2 * p0 x) • p0) x
      simpa [pow_one, mul_assoc] using (p0.hasFDerivAt (x := x)).pow 2
    have hx1 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (v 1) ^ 2) ((2 * x 1) • p1) x := by
      change HasFDerivAt (fun v : Fin 3 → ℝ ↦ (p1 v) ^ 2) ((2 * p1 x) • p1) x
      simpa [pow_one, mul_assoc] using (p1.hasFDerivAt (x := x)).pow 2
    have hall := (((((hsq1.fun_add hsq2).fun_sub hx0).fun_sub hx1).const_mul
      (-(1 / 4 : ℝ))).sub_const ((1 / 2 : ℝ) * s₀ ^ 2)).fun_sub
      ((p2.hasFDerivAt (x := x)).const_mul s₀)
    have hfeq : (fun v ↦ (polys.1.eval v).re) = fun v ↦
        (-(1 / 4 : ℝ)) * (W_re v ^ 2 + W_im v ^ 2 - v 0 ^ 2 - v 1 ^ 2) -
          (1 / 2 : ℝ) * s₀ ^ 2 - s₀ * p2 v := by
      funext v
      simp only [polys, nearPeakModelPolys, CpxPoly.eval_def, W_re, W_im, p2,
        ContinuousLinearMap.proj_apply, map_sub, map_add, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    rw [hfeq]; exact hall
  have him_d : HasFDerivAt (fun v ↦ (polys.1.eval v).im)
      ((-(1 / 2 : ℝ) * cpxOmega u₀ (A 1)) • p0 +
        (-(1 / 2 : ℝ) * cpxOmega u₀ (A Complex.I)) • p1) x := by
    have hall := ((p0.hasFDerivAt (x := x)).const_mul (-(1 / 2 : ℝ) * cpxOmega u₀ (A 1))).fun_add
      ((p1.hasFDerivAt (x := x)).const_mul (-(1 / 2 : ℝ) * cpxOmega u₀ (A Complex.I)))
    have hfeq : (fun v ↦ (polys.1.eval v).im) = fun v ↦
        (-(1 / 2 : ℝ) * cpxOmega u₀ (A 1)) * p0 v +
          (-(1 / 2 : ℝ) * cpxOmega u₀ (A Complex.I)) * p1 v := by
      funext v
      simp only [polys, nearPeakModelPolys, CpxPoly.eval_def, p0, p1,
        ContinuousLinearMap.proj_apply, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [hfeq]; exact hall
  have hP2_d : HasFDerivAt polys.1.eval
      (Complex.ofRealCLM.comp
        ((-(1 / 4 : ℝ)) •
          (((2 * W_re x) • (((A 1).re • p0) + ((A Complex.I).re • p1)) +
            (2 * W_im x) • (((A 1).im • p0) + ((A Complex.I).im • p1))) -
            (2 * x 0) • p0 - (2 * x 1) • p1) - s₀ • p2) +
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp
        ((-(1 / 2 : ℝ) * cpxOmega u₀ (A 1)) • p0 +
          (-(1 / 2 : ℝ) * cpxOmega u₀ (A Complex.I)) • p1))) x := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt (x := (polys.1.eval x).re)).comp x hre_d
    have h2 := (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp x
      (Complex.ofRealCLM.hasFDerivAt.comp x him_d)
    have hfeq : polys.1.eval = fun v ↦
        Complex.ofRealCLM (polys.1.eval v).re +
          Complex.I * Complex.ofRealCLM (polys.1.eval v).im := by
      funext v; apply Complex.ext <;> simp
    rw [hfeq]; exact h1.fun_add h2
  have hdelP2 : delU (polys.1.eval) x = polys.2.1.eval x := by
    dsimp only [delU_def]
    rw [hP2_d.fderiv]
    apply Complex.ext
    · simp only [polys, nearPeakModelPolys, CpxPoly.eval_def, CpxPoly.smul_def, CpxPoly.sub_def,
        CpxPoly.mul_def,
        CpxPoly.const_def, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, FunLike.coe_smul, Pi.smul_apply,
        p0, p1, p2, ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, ite_true,
        one_ne_zero, zero_ne_one, Fin.reduceEq, ite_false, smul_eq_mul, W_re, W_im,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · simp only [polys, nearPeakModelPolys, CpxPoly.eval_def, CpxPoly.smul_def, CpxPoly.sub_def,
        CpxPoly.mul_def,
        CpxPoly.const_def, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, FunLike.coe_smul, Pi.smul_apply,
        p0, p1, p2, ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, ite_true,
        one_ne_zero, zero_ne_one, Fin.reduceEq, ite_false, smul_eq_mul, W_re, W_im,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
  exact ⟨hQ1 x, hP2 x, hdelP2, hdelQ1, hP2_d.differentiableAt, hQ1_hd.differentiableAt⟩


/-! ### 3. Uniform `C¹` Remainder Bounds on `unitCube` -/

/-- Uniform `C¹` remainder bounds for `E_W` and `h ∘ uScaledCLM k` on `unitCube`. -/
private theorem nearPeak_E_W_h_bounds
    {k : ℝ} (hk : 1 ≤ k) (h4_rtr : 4 / Real.sqrt k < U.rTr / 2)
    {g : ℂ → ℂ} {h : ℂ → ℝ} {A : ℂ →L[ℝ] ℂ}
    (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 U.rTr))
    (hh_cd : ContDiffOn ℝ ∞ h (Metric.ball 0 U.rTr))
    (hDg_sub : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖fderiv ℝ g w - A‖ ≤ U.M₂ * ‖w‖)
    (hg_sub : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖g w - A w‖ ≤ U.M₂ * ‖w‖ ^ 2)
    (hDh_b : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      ‖fderiv ℝ h w‖ ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 2)
    (hh_b : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      |h w| ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 3)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    let C_h : ℝ := (2 * U.CTr + U.M₂ * U.rTr) * U.M₂
    let E_W : (Fin 3 → ℝ) → ℂ :=
      fun u ↦ (Real.sqrt k : ℂ) * (g (uScaledCLM k u) - A (uScaledCLM k u))
    DifferentiableAt ℝ g (uScaledCLM k x) ∧
    DifferentiableAt ℝ (fun u ↦ g (uScaledCLM k u)) x ∧
    DifferentiableAt ℝ (fun u ↦ h (uScaledCLM k u)) x ∧
    DifferentiableAt ℝ E_W x ∧
    ‖E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k ∧
    ‖fderiv ℝ E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k ∧
    ‖delU E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k ∧
    |h (uScaledCLM k x)| ≤ 8 * C_h / (k * Real.sqrt k) ∧
    ‖fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x‖ ≤ 8 * C_h / (k * Real.sqrt k) := by
  intro C_h E_W
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hCh_nn : 0 ≤ C_h :=
    mul_nonneg (by linarith [U.CTr_pos, mul_nonneg U.M₂_nonneg U.rTr_pos.le]) U.M₂_nonneg
  set w := uScaledCLM k x
  have hw_norm : ‖w‖ ≤ 2 / Real.sqrt k := by
    dsimp only [w]; rw [uScaledCLM_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsqk_pos)]
    calc (Real.sqrt k)⁻¹ * ‖uCoord x‖ ≤ (Real.sqrt k)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (norm_uCoord_le hx) (inv_nonneg.mpr hsqk_pos.le)
      _ = 2 / Real.sqrt k := by ring
  have hw_ball : w ∈ Metric.ball (0 : ℂ) U.rTr := by
    rw [mem_ball_zero_iff]
    have h24 : 2 / Real.sqrt k < 4 / Real.sqrt k :=
      div_lt_div_of_pos_right (by norm_num) hsqk_pos
    linarith [U.rTr_pos]
  have hg_at : DifferentiableAt ℝ g w :=
    (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw_ball)).differentiableAt (by simp)
  have hh_at : DifferentiableAt ℝ h w :=
    (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw_ball)).differentiableAt (by simp)
  have hgu_at : DifferentiableAt ℝ (fun u ↦ g (uScaledCLM k u)) x :=
    hg_at.comp x (uScaledCLM k).differentiableAt
  have hhu_at : DifferentiableAt ℝ (fun u ↦ h (uScaledCLM k u)) x :=
    hh_at.comp x (uScaledCLM k).differentiableAt
  have hEW_hd : HasFDerivAt E_W
      ((ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)).comp
        (((fderiv ℝ g w) - A).comp (uScaledCLM k))) x := by
    have h1 : HasFDerivAt (fun u ↦ g (uScaledCLM k u) - A (uScaledCLM k u))
        (((fderiv ℝ g w) - A).comp (uScaledCLM k)) x := by
      have ha : HasFDerivAt (fun u ↦ g (uScaledCLM k u))
          ((fderiv ℝ g w).comp (uScaledCLM k)) x :=
        hg_at.hasFDerivAt.comp x (uScaledCLM k).hasFDerivAt
      have hb : HasFDerivAt (fun u ↦ A (uScaledCLM k u)) (A.comp (uScaledCLM k)) x :=
        (A.comp (uScaledCLM k)).hasFDerivAt (x := x)
      rw [ContinuousLinearMap.sub_comp]
      exact ha.fun_sub hb
    exact ((ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)).hasFDerivAt).comp x h1
  have hEW_diff : DifferentiableAt ℝ E_W x := hEW_hd.differentiableAt
  have hEW_norm : ‖E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k := by
    dsimp only [E_W]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqk_pos]
    have hsub := hg_sub w hw_ball
    have hw2 : ‖w‖ ^ 2 ≤ 4 / k := by
      calc ‖w‖ ^ 2 ≤ (2 / Real.sqrt k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
        _ = 4 / k := by rw [div_pow, Real.sq_sqrt hk_pos.le]; norm_num
    calc Real.sqrt k * ‖g w - A w‖ ≤ Real.sqrt k * (U.M₂ * (4 / k)) :=
          mul_le_mul_of_nonneg_left (hsub.trans (mul_le_mul_of_nonneg_left hw2 U.M₂_nonneg))
            hsqk_pos.le
      _ = 4 * U.M₂ / Real.sqrt k := by
          have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk_pos.le
          field_simp [hsqk_pos.ne', hk_pos.ne']
          rw [hsq]
          ring
  have hM2_nn : 0 ≤ U.M₂ := U.M₂_nonneg
  have hDEW_norm : ‖fderiv ℝ E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k := by
    rw [hEW_hd.fderiv]
    have hmul_op : ‖ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)‖ ≤ Real.sqrt k := by
      refine ContinuousLinearMap.opNorm_le_bound _ hsqk_pos.le fun v ↦ ?_
      simp only [ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsqk_pos, le_refl]
    calc ‖(ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)).comp
            (((fderiv ℝ g w) - A).comp (uScaledCLM k))‖
        ≤ ‖ContinuousLinearMap.mul ℝ ℂ (Real.sqrt k : ℂ)‖ *
            ‖((fderiv ℝ g w) - A).comp (uScaledCLM k)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.sqrt k * (‖fderiv ℝ g w - A‖ * ‖uScaledCLM k‖) :=
          mul_le_mul hmul_op (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) hsqk_pos.le
      _ ≤ Real.sqrt k * ((U.M₂ * (2 / Real.sqrt k)) * (2 / Real.sqrt k)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            ((hDg_sub w hw_ball).trans (mul_le_mul_of_nonneg_left hw_norm hM2_nn))
            (norm_uScaledCLM_le hk_pos) (norm_nonneg _) (by positivity)) hsqk_pos.le
      _ = 4 * U.M₂ / Real.sqrt k := by field_simp [hsqk_pos.ne']; ring
  have hdelEW_norm : ‖delU E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k :=
    norm_delU_le.trans hDEW_norm
  have hhu_abs : |h w| ≤ 8 * C_h / (k * Real.sqrt k) := by
    have hw3 : ‖w‖ ^ 3 ≤ 8 / (k * Real.sqrt k) := by
      calc ‖w‖ ^ 3 ≤ (2 / Real.sqrt k) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 3
        _ = 8 / (k * Real.sqrt k) := by
            rw [div_pow, show (Real.sqrt k) ^ 3 = (Real.sqrt k) ^ 2 * Real.sqrt k by ring,
              Real.sq_sqrt hk_pos.le]
            ring
    exact (hh_b w hw_ball).trans (by
      calc C_h * ‖w‖ ^ 3 ≤ C_h * (8 / (k * Real.sqrt k)) :=
            mul_le_mul_of_nonneg_left hw3 hCh_nn
        _ = 8 * C_h / (k * Real.sqrt k) := by ring)
  have hDhu_norm : ‖fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x‖ ≤ 8 * C_h / (k * Real.sqrt k) := by
    have hc := hh_at.hasFDerivAt.comp x (uScaledCLM k).hasFDerivAt
    have heq_h : (fun u ↦ h (uScaledCLM k u)) = h ∘ uScaledCLM k := rfl
    rw [heq_h, hc.fderiv]
    have hw2 : ‖w‖ ^ 2 ≤ 4 / k := by
      calc ‖w‖ ^ 2 ≤ (2 / Real.sqrt k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
        _ = 4 / k := by rw [div_pow, Real.sq_sqrt hk_pos.le]; norm_num
    calc ‖(fderiv ℝ h w).comp (uScaledCLM k)‖
        ≤ ‖fderiv ℝ h w‖ * ‖uScaledCLM k‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C_h * (4 / k)) * (2 / Real.sqrt k) :=
          mul_le_mul ((hDh_b w hw_ball).trans (mul_le_mul_of_nonneg_left hw2 hCh_nn))
            (norm_uScaledCLM_le hk_pos) (norm_nonneg _) (by positivity)
      _ = 8 * C_h / (k * Real.sqrt k) := by ring
  exact ⟨hg_at, hgu_at, hhu_at, hEW_diff, hEW_norm, hDEW_norm, hdelEW_norm, hhu_abs, hDhu_norm⟩

/-- Uniform `C¹` remainder bounds for `E_S2` on `unitCube`. -/
private theorem nearPeak_E_S2_bounds
    {L k : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k) (h4_rtr : 4 / Real.sqrt k < U.rTr / 2)
    {z₀ : ℂ × ℝ} (hz₀_norm : ‖z₀‖ ≤ (L / U.cLip) / Real.sqrt k)
    {g : ℂ → ℂ} {h : ℂ → ℝ} {A : ℂ →L[ℝ] ℂ} (hA_norm : ‖A‖ ≤ U.CTr)
    (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 U.rTr))
    (hh_cd : ContDiffOn ℝ ∞ h (Metric.ball 0 U.rTr))
    (hDg_sub : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖fderiv ℝ g w - A‖ ≤ U.M₂ * ‖w‖)
    (hg_sub : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖g w - A w‖ ≤ U.M₂ * ‖w‖ ^ 2)
    (hDh_b : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      ‖fderiv ℝ h w‖ ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 2)
    (hh_b : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      |h w| ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 3)
    (hE0_le1 :
      let M_c : ℝ := 1 / U.cLip + 2 * U.CTr + 1
      let B : ℝ := M_c + U.CTr + 1
      let C_h : ℝ := (2 * U.CTr + U.M₂ * U.rTr) * U.M₂
      let C_e : ℝ := 64 * (C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1) * B ^ 3
      C_e * L ^ 2 / Real.sqrt k ≤ 1)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    let M_c : ℝ := 1 / U.cLip + 2 * U.CTr + 1
    let B : ℝ := M_c + U.CTr + 1
    let C_h : ℝ := (2 * U.CTr + U.M₂ * U.rTr) * U.M₂
    let K_c : ℝ := C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1
    let s₀ : ℝ := Real.sqrt k * z₀.2
    let E_S : (Fin 3 → ℝ) → ℝ := fun u ↦
      Real.sqrt k * (h (uScaledCLM k u) - (1 / 2 : ℝ) * cpxOmega z₀.1 (g (uScaledCLM k u)))
    let E_S2 : (Fin 3 → ℝ) → ℝ := fun u ↦
      -(1 / 2 : ℝ) * (2 * (s₀ + u 2) * E_S u + (E_S u) ^ 2)
    DifferentiableAt ℝ E_S2 x ∧
    |E_S2 x| ≤ 36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k ∧
    ‖delU (fun u ↦ (E_S2 u : ℂ)) x‖ ≤ 36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
  intro M_c B C_h K_c s₀ E_S E_S2
  set C_e : ℝ := 64 * K_c * B ^ 3
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hL_pos : 0 < L := by linarith
  have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
  have h1_le_L2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hMc_ge : 1 ≤ M_c := by
    dsimp only [M_c]; linarith [div_pos one_pos U.cLip_pos, U.CTr_pos]
  have hB_ge : 1 ≤ B := by dsimp only [B]; linarith [U.CTr_pos]
  have hCh_nn : 0 ≤ C_h :=
    mul_nonneg (by linarith [U.CTr_pos, mul_nonneg U.M₂_nonneg U.rTr_pos.le]) U.M₂_nonneg
  have hM2_nn : 0 ≤ U.M₂ := U.M₂_nonneg
  have hs₀_abs : |s₀| ≤ L / U.cLip := by
    dsimp only [s₀]
    rw [abs_mul, abs_of_pos hsqk_pos]
    have h1 : |z₀.2| ≤ (L / U.cLip) / Real.sqrt k := by
      simpa [Real.norm_eq_abs] using (norm_snd_le z₀).trans hz₀_norm
    calc Real.sqrt k * |z₀.2| ≤ Real.sqrt k * ((L / U.cLip) / Real.sqrt k) :=
          mul_le_mul_of_nonneg_left h1 hsqk_pos.le
      _ = L / U.cLip := by field_simp [hsqk_pos.ne']
  have hA_M : |s₀| ≤ M_c * L := by
    have h1 : L / U.cLip ≤ M_c * L := by
      have : 1 / U.cLip ≤ M_c := by dsimp only [M_c]; linarith [U.CTr_pos]
      calc L / U.cLip = (1 / U.cLip) * L := by ring
        _ ≤ M_c * L := mul_le_mul_of_nonneg_right this hL_pos.le
    exact hs₀_abs.trans h1
  set w := uScaledCLM k x
  have hw_norm : ‖w‖ ≤ 2 / Real.sqrt k := by
    dsimp only [w]; rw [uScaledCLM_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsqk_pos)]
    calc (Real.sqrt k)⁻¹ * ‖uCoord x‖ ≤ (Real.sqrt k)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (norm_uCoord_le hx) (inv_nonneg.mpr hsqk_pos.le)
      _ = 2 / Real.sqrt k := by ring
  have hw_ball : w ∈ Metric.ball (0 : ℂ) U.rTr := by
    rw [mem_ball_zero_iff]
    have h24 : 2 / Real.sqrt k < 4 / Real.sqrt k :=
      div_lt_div_of_pos_right (by norm_num) hsqk_pos
    linarith [U.rTr_pos]
  obtain ⟨hg_at, hgu_at, hhu_at, _, _, _, _, hhu_abs, hDhu_norm⟩ :=
    nearPeak_E_W_h_bounds U hk h4_rtr hg_cd hh_cd hDg_sub hg_sub hDh_b hh_b hx
  let ω_z0 : ℂ →L[ℝ] ℝ :=
    z₀.1.re • Complex.imCLM - z₀.1.im • Complex.reCLM
  have hω_z0_eq : ∀ v : ℂ, ω_z0 v = cpxOmega z₀.1 v := fun v ↦ by
    simp [ω_z0, cpxOmega_def]
  have hω_z0_norm : ‖ω_z0‖ ≤ 2 * ‖z₀.1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hω_z0_eq, Real.norm_eq_abs]
    exact (abs_cpxOmega_le z₀.1 v).trans (by ring_nf; exact le_rfl)
  -- Bounds on `g w` and `fderiv g w`
  have hgw_norm : ‖g w‖ ≤ (U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k) := by
    have h1 : ‖g w‖ ≤ ‖A w‖ + ‖g w - A w‖ := by
      have := norm_add_le (A w) (g w - A w); simpa using this
    have h2 : ‖A w‖ ≤ U.CTr * ‖w‖ :=
      (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg w))
    have h3 : ‖g w - A w‖ ≤ U.M₂ * U.rTr * ‖w‖ := by
      have hwr : ‖w‖ ≤ U.rTr := (mem_ball_zero_iff.mp hw_ball).le
      calc ‖g w - A w‖ ≤ U.M₂ * ‖w‖ ^ 2 := hg_sub w hw_ball
        _ = U.M₂ * ‖w‖ * ‖w‖ := by ring
        _ ≤ U.M₂ * U.rTr * ‖w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwr hM2_nn) (norm_nonneg w)
    calc ‖g w‖ ≤ (U.CTr + U.M₂ * U.rTr) * ‖w‖ := by linarith
      _ ≤ (U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k) :=
          mul_le_mul_of_nonneg_left hw_norm
            (by linarith [U.CTr_pos, mul_nonneg hM2_nn U.rTr_pos.le])
  have hDgw_norm : ‖fderiv ℝ g w‖ ≤ U.CTr + U.M₂ * U.rTr := by
    have h1 : ‖fderiv ℝ g w‖ ≤ ‖A‖ + ‖fderiv ℝ g w - A‖ := by
      have := norm_add_le A (fderiv ℝ g w - A); simpa using this
    have hwr : ‖w‖ ≤ U.rTr := (mem_ball_zero_iff.mp hw_ball).le
    have h2 : ‖fderiv ℝ g w - A‖ ≤ U.M₂ * U.rTr :=
      (hDg_sub w hw_ball).trans (mul_le_mul_of_nonneg_left hwr hM2_nn)
    linarith
  -- Bounds on `E_S` and `fderiv E_S`
  have hES_eq : E_S = fun u ↦ Real.sqrt k * h (uScaledCLM k u) -
      ((Real.sqrt k / 2 : ℝ) * ω_z0 (g (uScaledCLM k u))) := by
    funext u; dsimp only [E_S]; rw [hω_z0_eq]; ring
  have hES_diff : DifferentiableAt ℝ E_S x := by
    rw [hES_eq]
    exact (hhu_at.const_mul (Real.sqrt k)).sub
      ((ω_z0.differentiableAt.comp x hgu_at).const_mul (Real.sqrt k / 2))
  set K_c : ℝ := C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1
  have hKc_ge1 : 1 ≤ K_c := by
    dsimp only [K_c]
    linarith [hCh_nn, hM2_nn, sq_nonneg U.M₂, mul_nonneg hM2_nn U.rTr_pos.le]
  have hCe_eq : C_e = 64 * K_c * B ^ 3 := rfl
  have hz0_1_le : ‖z₀.1‖ ≤ M_c * L / Real.sqrt k := by
    calc ‖z₀.1‖ ≤ (L / U.cLip) / Real.sqrt k := (norm_fst_le z₀).trans hz₀_norm
      _ ≤ (M_c * L) / Real.sqrt k := by
          refine div_le_div_of_nonneg_right ?_ hsqk_pos.le
          have : 1 / U.cLip ≤ M_c := by dsimp only [M_c]; linarith [U.CTr_pos]
          calc L / U.cLip = (1 / U.cLip) * L := by ring
            _ ≤ M_c * L := mul_le_mul_of_nonneg_right this hL_pos.le
  have hES_abs : |E_S x| ≤ (8 * C_h + 2 * (U.CTr + U.M₂ * U.rTr) * M_c * L) / Real.sqrt k := by
    dsimp only [E_S]
    have h1 : |Real.sqrt k * h w| ≤ 8 * C_h / Real.sqrt k := by
      rw [abs_mul, abs_of_pos hsqk_pos]
      calc Real.sqrt k * |h w| ≤ Real.sqrt k * (8 * C_h / (k * Real.sqrt k)) :=
            mul_le_mul_of_nonneg_left hhu_abs hsqk_pos.le
        _ = 8 * C_h / k := by field_simp [hsqk_pos.ne']
        _ ≤ 8 * C_h / Real.sqrt k := by
            have hsqk_le_k : Real.sqrt k ≤ k := by nlinarith [Real.sq_sqrt hk_pos.le]
            exact div_le_div_of_nonneg_left (by positivity) hsqk_pos hsqk_le_k
    have h2 : |Real.sqrt k * ((1 / 2 : ℝ) * cpxOmega z₀.1 (g w))| ≤
        2 * (U.CTr + U.M₂ * U.rTr) * M_c * L / Real.sqrt k := by
      rw [abs_mul, abs_mul, abs_of_pos hsqk_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hω : |cpxOmega z₀.1 (g w)| ≤ 2 * (‖z₀.1‖ * ‖g w‖) := by
        simpa [mul_assoc] using abs_cpxOmega_le z₀.1 (g w)
      have hprod : ‖z₀.1‖ * ‖g w‖ ≤
          (M_c * L / Real.sqrt k) * ((U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k)) :=
        mul_le_mul hz0_1_le hgw_norm (norm_nonneg _) (by positivity)
      have hcalc : Real.sqrt k * ((1 / 2 : ℝ) *
          (2 * ((M_c * L / Real.sqrt k) * ((U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k))))) =
          2 * (U.CTr + U.M₂ * U.rTr) * M_c * L / Real.sqrt k := by
        field_simp [hsqk_pos.ne']
      calc Real.sqrt k * ((1 / 2 : ℝ) * |cpxOmega z₀.1 (g w)|)
          ≤ Real.sqrt k * ((1 / 2 : ℝ) * (2 * (‖z₀.1‖ * ‖g w‖))) := by gcongr
        _ ≤ Real.sqrt k * ((1 / 2 : ℝ) *
            (2 * ((M_c * L / Real.sqrt k) * ((U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k))))) := by
            gcongr
        _ = _ := hcalc
    have htri : |Real.sqrt k * (h w - (1 / 2 : ℝ) * cpxOmega z₀.1 (g w))| ≤
        |Real.sqrt k * h w| + |Real.sqrt k * ((1 / 2 : ℝ) * cpxOmega z₀.1 (g w))| := by
      rw [mul_sub]; exact abs_sub _ _
    have hadd := add_le_add h1 h2
    rw [← add_div] at hadd
    exact htri.trans hadd
  have hC_h_le_Kc : C_h ≤ K_c := by
    dsimp only [K_c]; linarith [hM2_nn, sq_nonneg U.M₂, mul_nonneg hM2_nn U.rTr_pos.le]
  have hM2_le_Kc : U.M₂ ≤ K_c := by
    dsimp only [K_c]; linarith [hCh_nn, sq_nonneg U.M₂, mul_nonneg hM2_nn U.rTr_pos.le]
  have hMc_le_B : M_c ≤ B := by dsimp only [B]; linarith [U.CTr_pos]
  have hCtr_le_B : U.CTr ≤ B := by dsimp only [B]; linarith [hMc_ge]
  have hCM_le : U.CTr + U.M₂ * U.rTr ≤ 2 * K_c * B := by
    have hmr : U.M₂ * U.rTr ≤ K_c := by
      dsimp only [K_c]; linarith [hCh_nn, hM2_nn, sq_nonneg U.M₂]
    have h1 : U.CTr ≤ K_c * B := by
      calc U.CTr = 1 * U.CTr := (one_mul _).symm
        _ ≤ K_c * B := mul_le_mul hKc_ge1 hCtr_le_B U.CTr_pos.le (by linarith)
    have h2 : U.M₂ * U.rTr ≤ K_c * B := by
      calc U.M₂ * U.rTr = (U.M₂ * U.rTr) * 1 := (mul_one _).symm
        _ ≤ K_c * B := mul_le_mul hmr hB_ge zero_le_one (by linarith)
    linarith
  have hB2_ge1 : 1 ≤ B ^ 2 := one_le_pow₀ hB_ge
  have hB2_le_B3 : B ^ 2 ≤ B ^ 3 := by
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB_ge (sq_nonneg B)
      _ = B ^ 3 := by ring
  have h1_le_B3 : 1 ≤ B ^ 3 := hB2_ge1.trans hB2_le_B3
  have hB_le_B3 : B ≤ B ^ 3 := by
    calc B = B * 1 := (mul_one _).symm
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_left hB2_ge1 (by linarith)
      _ = B ^ 3 := by ring
  have h1_le_BL : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB_ge hL
  have h1_le_B3L2 : 1 ≤ B ^ 3 * L ^ 2 := one_le_mul_of_one_le_of_one_le h1_le_B3 h1_le_L2
  have hBL_le_B3L2 : B * L ≤ B ^ 3 * L ^ 2 :=
    mul_le_mul hB_le_B3 hL_le_L2 hL_pos.le (by positivity)
  have hCh_le_prod : C_h ≤ K_c * B ^ 2 * L := by
    have h1 : 1 ≤ B ^ 2 * L := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ B ^ 2 * L := mul_le_mul hB2_ge1 hL zero_le_one (sq_nonneg B)
    calc C_h ≤ K_c := hC_h_le_Kc
      _ = K_c * 1 := (mul_one _).symm
      _ ≤ K_c * (B ^ 2 * L) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = K_c * B ^ 2 * L := by ring
  have hES_simple : |E_S x| ≤ 12 * K_c * B ^ 2 * L / Real.sqrt k := by
    refine hES_abs.trans (div_le_div_of_nonneg_right ?_ hsqk_pos.le)
    have h1 : (U.CTr + U.M₂ * U.rTr) * M_c ≤ 2 * K_c * B ^ 2 := by
      calc (U.CTr + U.M₂ * U.rTr) * M_c ≤ (2 * K_c * B) * B :=
            mul_le_mul hCM_le hMc_le_B (by linarith) (by positivity)
        _ = 2 * K_c * B ^ 2 := by ring
    have h2 : (U.CTr + U.M₂ * U.rTr) * M_c * L ≤ 2 * K_c * B ^ 2 * L :=
      mul_le_mul_of_nonneg_right h1 hL_pos.le
    linarith
  have hDES_norm : ‖fderiv ℝ E_S x‖ ≤ 12 * K_c * B ^ 2 * L / Real.sqrt k := by
    have hc1 : HasFDerivAt (fun u ↦ Real.sqrt k * h (uScaledCLM k u))
        (Real.sqrt k • fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x) x :=
      hhu_at.hasFDerivAt.const_mul (Real.sqrt k)
    have hc2 : HasFDerivAt (fun u ↦ (Real.sqrt k / 2 : ℝ) * ω_z0 (g (uScaledCLM k u)))
        ((Real.sqrt k / 2 : ℝ) •
          (ω_z0.comp ((fderiv ℝ g w).comp (uScaledCLM k)))) x :=
      (ω_z0.hasFDerivAt.comp x
        (hg_at.hasFDerivAt.comp x (uScaledCLM k).hasFDerivAt)).const_mul (Real.sqrt k / 2)
    have hsub_d : HasFDerivAt E_S
        (Real.sqrt k • fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x -
          (Real.sqrt k / 2 : ℝ) • (ω_z0.comp ((fderiv ℝ g w).comp (uScaledCLM k)))) x := by
      rw [hES_eq]; exact hc1.fun_sub hc2
    rw [hsub_d.fderiv]
    have ht1 : ‖Real.sqrt k • fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x‖ ≤
        8 * C_h / Real.sqrt k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsqk_pos]
      calc Real.sqrt k * ‖fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x‖
          ≤ Real.sqrt k * (8 * C_h / (k * Real.sqrt k)) :=
            mul_le_mul_of_nonneg_left hDhu_norm hsqk_pos.le
        _ = 8 * C_h / k := by field_simp [hsqk_pos.ne']
        _ ≤ 8 * C_h / Real.sqrt k := by
            have hsqk_le_k : Real.sqrt k ≤ k := by
              calc Real.sqrt k = Real.sqrt k * 1 := (mul_one _).symm
                _ ≤ Real.sqrt k * Real.sqrt k :=
                    mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hk) hsqk_pos.le
                _ = k := Real.mul_self_sqrt hk_pos.le
            exact div_le_div_of_nonneg_left (by positivity) hsqk_pos hsqk_le_k
    have ht2 : ‖(Real.sqrt k / 2 : ℝ) •
        (ω_z0.comp ((fderiv ℝ g w).comp (uScaledCLM k)))‖ ≤
        4 * K_c * B ^ 2 * L / Real.sqrt k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.sqrt k / 2)]
      have hcomp : ‖ω_z0.comp ((fderiv ℝ g w).comp (uScaledCLM k))‖ ≤
          (2 * (M_c * L / Real.sqrt k)) * ((U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k)) := by
        calc _ ≤ ‖ω_z0‖ * ‖(fderiv ℝ g w).comp (uScaledCLM k)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (2 * ‖z₀.1‖) * (‖fderiv ℝ g w‖ * ‖uScaledCLM k‖) :=
              mul_le_mul hω_z0_norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
                (by positivity)
          _ ≤ (2 * (M_c * L / Real.sqrt k)) * ((U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k)) :=
              mul_le_mul (by linarith) (mul_le_mul hDgw_norm (norm_uScaledCLM_le hk_pos)
                (norm_nonneg _) (by linarith [U.CTr_pos, mul_nonneg hM2_nn U.rTr_pos.le]))
                (by positivity) (by positivity)
      have hprod : (Real.sqrt k / 2) *
          ((2 * (M_c * L / Real.sqrt k)) * ((U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k))) =
          2 * (U.CTr + U.M₂ * U.rTr) * M_c * L / Real.sqrt k := by
        field_simp [hsqk_pos.ne']
      have h1 : (U.CTr + U.M₂ * U.rTr) * M_c ≤ 2 * K_c * B ^ 2 := by
        calc _ ≤ (2 * K_c * B) * B := mul_le_mul hCM_le hMc_le_B (by linarith) (by positivity)
          _ = 2 * K_c * B ^ 2 := by ring
      calc _ ≤ (Real.sqrt k / 2) *
            ((2 * (M_c * L / Real.sqrt k)) * ((U.CTr + U.M₂ * U.rTr) * (2 / Real.sqrt k))) :=
            mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = 2 * (U.CTr + U.M₂ * U.rTr) * M_c * L / Real.sqrt k := hprod
        _ ≤ 4 * K_c * B ^ 2 * L / Real.sqrt k := by
            refine div_le_div_of_nonneg_right ?_ hsqk_pos.le
            have := mul_le_mul_of_nonneg_right h1 hL_pos.le
            linarith
    have hadd := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
    rw [← add_div] at hadd
    exact hadd.trans (div_le_div_of_nonneg_right (by linarith [hCh_le_prod]) hsqk_pos.le)
  have hES_le1 : |E_S x| ≤ 1 := by
    have h1 : 12 * K_c * B ^ 2 * L ≤ C_e * L ^ 2 := by
      rw [hCe_eq]
      have h2 : K_c * (B ^ 2 * L) ≤ K_c * (B ^ 3 * L ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hB2_le_B3 hL_le_L2 hL_pos.le (by positivity))
          (by linarith)
      linarith
    exact hES_simple.trans ((div_le_div_of_nonneg_right h1 hsqk_pos.le).trans hE0_le1)
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  have hs2_diff : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ s₀ + u 2) x :=
    (differentiableAt_const s₀).add p2.differentiableAt
  have hES2_diff : DifferentiableAt ℝ E_S2 x :=
    (((hs2_diff.const_mul 2).mul hES_diff).add (hES_diff.pow 2)).const_mul (-(1 / 2 : ℝ))
  have hs0x2 : |s₀ + x 2| ≤ 2 * B * L := by
    have h1 : |s₀ + x 2| ≤ |s₀| + |x 2| := abs_add_le _ _
    have h2 : |x 2| ≤ 1 := hx 2
    have h4 : |s₀| ≤ B * L := hA_M.trans (mul_le_mul_of_nonneg_right hMc_le_B hL_pos.le)
    linarith
  have hES2_abs : |E_S2 x| ≤ 36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
    dsimp only [E_S2]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri : |2 * (s₀ + x 2) * E_S x + E_S x ^ 2| ≤
        2 * |s₀ + x 2| * |E_S x| + |E_S x| ^ 2 := by
      calc _ ≤ |2 * (s₀ + x 2) * E_S x| + |E_S x ^ 2| := abs_add_le _ _
        _ = 2 * |s₀ + x 2| * |E_S x| + |E_S x| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have hsq : |E_S x| ^ 2 ≤ |E_S x| := by
      calc |E_S x| ^ 2 = |E_S x| * |E_S x| := sq _
        _ ≤ |E_S x| * 1 := mul_le_mul_of_nonneg_left hES_le1 (abs_nonneg _)
        _ = |E_S x| := mul_one _
    have h2BL : 2 * |s₀ + x 2| + 1 ≤ 6 * B * L := by linarith
    have hprod : (2 * |s₀ + x 2| + 1) * |E_S x| ≤
        (6 * B * L) * (12 * K_c * B ^ 2 * L / Real.sqrt k) :=
      mul_le_mul h2BL hES_simple (abs_nonneg _) (by positivity)
    have hcomb : 2 * |s₀ + x 2| * |E_S x| + |E_S x| ^ 2 ≤ (2 * |s₀ + x 2| + 1) * |E_S x| := by
      linarith
    have heq : (1 / 2 : ℝ) * ((6 * B * L) * (12 * K_c * B ^ 2 * L / Real.sqrt k)) =
        36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by ring
    linarith
  have hdelES2_norm : ‖delU (fun u ↦ (E_S2 u : ℂ)) x‖ ≤
      36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
    have hs2_del : delU (fun u : Fin 3 → ℝ ↦ ((s₀ + u 2 : ℝ) : ℂ)) x = 0 := by
      have hd : HasFDerivAt (fun u : Fin 3 → ℝ ↦ ((s₀ + u 2 : ℝ) : ℂ))
          (Complex.ofRealCLM.comp p2) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (p2.hasFDerivAt (x := x) |>.const_add s₀)
      dsimp only [delU_def]; rw [hd.fderiv]; simp [p2]
    have hES_c_diff : DifferentiableAt ℝ (fun u ↦ (E_S u : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hES_diff
    have hs2_c_diff : DifferentiableAt ℝ (fun u ↦ ((s₀ + u 2 : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hs2_diff
    have h1d := (hs2_c_diff.const_mul (2 : ℂ)).fun_mul hES_c_diff
    have h2d := hES_c_diff.fun_mul hES_c_diff
    have heq : (fun u ↦ (E_S2 u : ℂ)) = fun u ↦
        (-(1 / 2 : ℂ)) * (((2 : ℂ) * ((s₀ + u 2 : ℝ) : ℂ)) * (E_S u : ℂ) +
          (E_S u : ℂ) * (E_S u : ℂ)) := by
      funext u; dsimp only [E_S2]; push_cast; ring
    rw [heq, delU_const_mul _ (h1d.fun_add h2d), delU_add h1d h2d,
      delU_mul (hs2_c_diff.const_mul 2) hES_c_diff,
      delU_const_mul 2 hs2_c_diff, hs2_del, delU_mul hES_c_diff hES_c_diff]
    have hsimp : -(1 / 2 : ℂ) *
        (2 * 0 * ↑(E_S x) + 2 * ↑(s₀ + x 2) * delU (fun u ↦ ↑(E_S u)) x +
          (delU (fun u ↦ ↑(E_S u)) x * ↑(E_S x) + ↑(E_S x) * delU (fun u ↦ ↑(E_S u)) x)) =
        -((s₀ + x 2 + E_S x : ℝ) : ℂ) * delU (fun u ↦ (E_S u : ℂ)) x := by
      push_cast; ring
    rw [hsimp, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hfac : |s₀ + x 2 + E_S x| ≤ 3 * B * L :=
      (abs_add_le _ _).trans (by linarith)
    have hdel_le : ‖delU (fun u ↦ (E_S u : ℂ)) x‖ ≤ 12 * K_c * B ^ 2 * L / Real.sqrt k :=
      (norm_delU_ofReal_le hES_diff).trans hDES_norm
    calc |s₀ + x 2 + E_S x| * ‖delU (fun u ↦ (E_S u : ℂ)) x‖
        ≤ (3 * B * L) * (12 * K_c * B ^ 2 * L / Real.sqrt k) :=
          mul_le_mul hfac hdel_le (norm_nonneg _) (by positivity)
      _ = 36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by ring
  exact ⟨hES2_diff, hES2_abs, hdelES2_norm⟩

/-- Bounds on `E_W2` and `fderiv ℝ E_W2 x` given `C¹` bounds on `Q1` and `E_W`. -/
private theorem nearPeak_E_W2_bounds {B K_c M₂ L k : ℝ} {Q1 E_W : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hL : 1 ≤ L) (hsqk_pos : 0 < Real.sqrt k) (hB_ge : 1 ≤ B) (hM2_nn : 0 ≤ M₂)
    (hM2_le_Kc : M₂ ≤ K_c) (h1_le_BL : 1 ≤ B * L) (hBL_le_B3L2 : B * L ≤ B ^ 3 * L ^ 2)
    (hQ1_diff : DifferentiableAt ℝ Q1 x) (hEW_diff : DifferentiableAt ℝ E_W x)
    (hQ1_norm : ‖Q1 x‖ ≤ B * L) (hDQ1_norm : ‖fderiv ℝ Q1 x‖ ≤ 2 * B)
    (hEW_norm : ‖E_W x‖ ≤ 4 * M₂ / Real.sqrt k)
    (hDEW_norm : ‖fderiv ℝ E_W x‖ ≤ 4 * M₂ / Real.sqrt k)
    (hEW_le1 : ‖E_W x‖ ≤ 1) :
    let E_W2 : (Fin 3 → ℝ) → ℝ := fun u ↦
      -(1 / 4 : ℝ) * (2 * ((Q1 u).re * (E_W u).re + (Q1 u).im * (E_W u).im) +
        (E_W u).re ^ 2 + (E_W u).im ^ 2)
    DifferentiableAt ℝ E_W2 x ∧
    |E_W2 x| ≤ 8 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k ∧
    ‖fderiv ℝ E_W2 x‖ ≤ 16 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
  intro E_W2
  have hQ1_re_diff : DifferentiableAt ℝ (fun u ↦ (Q1 u).re) x :=
    Complex.reCLM.differentiableAt.comp x hQ1_diff
  have hQ1_im_diff : DifferentiableAt ℝ (fun u ↦ (Q1 u).im) x :=
    Complex.imCLM.differentiableAt.comp x hQ1_diff
  have hEW_re_diff : DifferentiableAt ℝ (fun u ↦ (E_W u).re) x :=
    Complex.reCLM.differentiableAt.comp x hEW_diff
  have hEW_im_diff : DifferentiableAt ℝ (fun u ↦ (E_W u).im) x :=
    Complex.imCLM.differentiableAt.comp x hEW_diff
  have hEW2_diff : DifferentiableAt ℝ E_W2 x :=
    (((((hQ1_re_diff.mul hEW_re_diff).add (hQ1_im_diff.mul hEW_im_diff)).const_mul 2).add
      (hEW_re_diff.pow 2)).add (hEW_im_diff.pow 2)).const_mul (-(1 / 4 : ℝ))
  have hKc_nn : 0 ≤ K_c := hM2_nn.trans hM2_le_Kc
  have hB_pos : 0 < B := by linarith
  have hL_pos : 0 < L := by linarith
  have hMBL_le : M₂ * (B * L) ≤ K_c * (B ^ 3 * L ^ 2) :=
    mul_le_mul hM2_le_Kc hBL_le_B3L2 (by positivity) hKc_nn
  have hEW2_abs : |E_W2 x| ≤ 8 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
    dsimp only [E_W2]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hreQ := (Complex.abs_re_le_norm (Q1 x)).trans hQ1_norm
    have himQ := (Complex.abs_im_le_norm (Q1 x)).trans hQ1_norm
    have hreE := Complex.abs_re_le_norm (E_W x)
    have himE := Complex.abs_im_le_norm (E_W x)
    have hp1 : |(Q1 x).re * (E_W x).re| ≤ (B * L) * ‖E_W x‖ := by
      rw [abs_mul]; exact mul_le_mul hreQ hreE (abs_nonneg _) (by positivity)
    have hp2 : |(Q1 x).im * (E_W x).im| ≤ (B * L) * ‖E_W x‖ := by
      rw [abs_mul]; exact mul_le_mul himQ himE (abs_nonneg _) (by positivity)
    have hs1 : |(E_W x).re ^ 2| ≤ ‖E_W x‖ := by
      rw [abs_pow, sq]
      exact (mul_le_mul (hreE.trans hEW_le1) hreE (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hs2 : |(E_W x).im ^ 2| ≤ ‖E_W x‖ := by
      rw [abs_pow, sq]
      exact (mul_le_mul (himE.trans hEW_le1) himE (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hta : |2 * ((Q1 x).re * (E_W x).re + (Q1 x).im * (E_W x).im) +
        (E_W x).re ^ 2 + (E_W x).im ^ 2| ≤
        2 * (|(Q1 x).re * (E_W x).re| + |(Q1 x).im * (E_W x).im|) +
        |(E_W x).re ^ 2| + |(E_W x).im ^ 2| := by
      calc _ ≤ |2 * ((Q1 x).re * (E_W x).re + (Q1 x).im * (E_W x).im) + (E_W x).re ^ 2| +
            |(E_W x).im ^ 2| := abs_add_le _ _
        _ ≤ |2 * ((Q1 x).re * (E_W x).re + (Q1 x).im * (E_W x).im)| +
            |(E_W x).re ^ 2| + |(E_W x).im ^ 2| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le ((Q1 x).re * (E_W x).re) ((Q1 x).im * (E_W x).im)]
    have hEN : ‖E_W x‖ ≤ B * L * ‖E_W x‖ := by
      calc ‖E_W x‖ = 1 * ‖E_W x‖ := (one_mul _).symm
        _ ≤ (B * L) * ‖E_W x‖ := mul_le_mul_of_nonneg_right h1_le_BL (norm_nonneg _)
    have htri : |2 * ((Q1 x).re * (E_W x).re + (Q1 x).im * (E_W x).im) +
        (E_W x).re ^ 2 + (E_W x).im ^ 2| ≤ 6 * B * L * ‖E_W x‖ := by linarith
    have h6 : (1 / 4 : ℝ) * (6 * B * L * ‖E_W x‖) ≤
        (6 * (M₂ * (B * L))) / Real.sqrt k := by
      have := mul_le_mul_of_nonneg_left hEW_norm (by positivity : 0 ≤ 6 * B * L)
      linarith [show (1 / 4 : ℝ) * (6 * B * L * (4 * M₂ / Real.sqrt k)) =
        (6 * (M₂ * (B * L))) / Real.sqrt k by ring]
    have hfin : (6 * (M₂ * (B * L))) / Real.sqrt k ≤ 8 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
      refine div_le_div_of_nonneg_right ?_ hsqk_pos.le
      have : 0 ≤ K_c * (B ^ 3 * L ^ 2) := by positivity
      linarith [show 8 * K_c * B ^ 3 * L ^ 2 = 8 * (K_c * (B ^ 3 * L ^ 2)) by ring]
    linarith
  have hDEW2_norm : ‖fderiv ℝ E_W2 x‖ ≤ 16 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
    have hprod_d : ∀ (a b : (Fin 3 → ℝ) → ℝ), DifferentiableAt ℝ a x → DifferentiableAt ℝ b x →
        ‖fderiv ℝ (fun u ↦ a u * b u) x‖ ≤
          |a x| * ‖fderiv ℝ b x‖ + |b x| * ‖fderiv ℝ a x‖ := fun a b ha hb ↦ by
      rw [(ha.hasFDerivAt.fun_mul hb.hasFDerivAt).fderiv]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    have hre_op : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
    have him_op : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
    have hD_Qre : ‖fderiv ℝ (fun u ↦ (Q1 u).re) x‖ ≤ 2 * B := by
      change ‖fderiv ℝ (Complex.reCLM ∘ Q1) x‖ ≤ 2 * B
      rw [(Complex.reCLM.hasFDerivAt.comp x hQ1_diff.hasFDerivAt).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hre_op hDQ1_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hD_Qim : ‖fderiv ℝ (fun u ↦ (Q1 u).im) x‖ ≤ 2 * B := by
      change ‖fderiv ℝ (Complex.imCLM ∘ Q1) x‖ ≤ 2 * B
      rw [(Complex.imCLM.hasFDerivAt.comp x hQ1_diff.hasFDerivAt).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul him_op hDQ1_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hD_Ere : ‖fderiv ℝ (fun u ↦ (E_W u).re) x‖ ≤ 4 * M₂ / Real.sqrt k := by
      change ‖fderiv ℝ (Complex.reCLM ∘ E_W) x‖ ≤ 4 * M₂ / Real.sqrt k
      rw [(Complex.reCLM.hasFDerivAt.comp x hEW_diff.hasFDerivAt).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hre_op hDEW_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hD_Eim : ‖fderiv ℝ (fun u ↦ (E_W u).im) x‖ ≤ 4 * M₂ / Real.sqrt k := by
      change ‖fderiv ℝ (Complex.imCLM ∘ E_W) x‖ ≤ 4 * M₂ / Real.sqrt k
      rw [(Complex.imCLM.hasFDerivAt.comp x hEW_diff.hasFDerivAt).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul him_op hDEW_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have h8MBL : 8 * M₂ * B ≤ 8 * M₂ * B * L :=
      (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hL (by positivity))
    have hd1 : ‖fderiv ℝ (fun u ↦ (Q1 u).re * (E_W u).re) x‖ ≤
        12 * M₂ * B * L / Real.sqrt k := by
      have h1 := hprod_d _ _ hQ1_re_diff hEW_re_diff
      have ha := mul_le_mul ((Complex.abs_re_le_norm _).trans hQ1_norm) hD_Ere
        (norm_nonneg _) (by positivity)
      have hb := mul_le_mul ((Complex.abs_re_le_norm _).trans hEW_norm) hD_Qre
        (norm_nonneg _) (by positivity)
      have hL1 : (4 * M₂ / Real.sqrt k) * (2 * B) ≤ 8 * M₂ * B * L / Real.sqrt k := by
        rw [show (4 * M₂ / Real.sqrt k) * (2 * B) = (8 * M₂ * B) / Real.sqrt k by ring]
        exact div_le_div_of_nonneg_right h8MBL hsqk_pos.le
      have ha' : B * L * (4 * M₂ / Real.sqrt k) = 4 * M₂ * B * L / Real.sqrt k := by ring
      linarith [show 4 * M₂ * B * L / Real.sqrt k + 8 * M₂ * B * L / Real.sqrt k =
        12 * M₂ * B * L / Real.sqrt k by ring]
    have hd2 : ‖fderiv ℝ (fun u ↦ (Q1 u).im * (E_W u).im) x‖ ≤
        12 * M₂ * B * L / Real.sqrt k := by
      have h1 := hprod_d _ _ hQ1_im_diff hEW_im_diff
      have ha := mul_le_mul ((Complex.abs_im_le_norm _).trans hQ1_norm) hD_Eim
        (norm_nonneg _) (by positivity)
      have hb := mul_le_mul ((Complex.abs_im_le_norm _).trans hEW_norm) hD_Qim
        (norm_nonneg _) (by positivity)
      have hL1 : (4 * M₂ / Real.sqrt k) * (2 * B) ≤ 8 * M₂ * B * L / Real.sqrt k := by
        rw [show (4 * M₂ / Real.sqrt k) * (2 * B) = (8 * M₂ * B) / Real.sqrt k by ring]
        exact div_le_div_of_nonneg_right h8MBL hsqk_pos.le
      have ha' : B * L * (4 * M₂ / Real.sqrt k) = 4 * M₂ * B * L / Real.sqrt k := by ring
      linarith [show 4 * M₂ * B * L / Real.sqrt k + 8 * M₂ * B * L / Real.sqrt k =
        12 * M₂ * B * L / Real.sqrt k by ring]
    have hd3 : ‖fderiv ℝ (fun u ↦ (E_W u).re ^ 2) x‖ ≤ 8 * M₂ / Real.sqrt k := by
      rw [show (fun u ↦ (E_W u).re ^ 2) = fun u ↦ (E_W u).re * (E_W u).re from
        funext fun u ↦ sq _]
      have h1 := hprod_d _ _ hEW_re_diff hEW_re_diff
      have ha := mul_le_mul ((Complex.abs_re_le_norm _).trans hEW_le1) hD_Ere
        (norm_nonneg _) zero_le_one
      linarith [show 1 * (4 * M₂ / Real.sqrt k) + 1 * (4 * M₂ / Real.sqrt k) =
        8 * M₂ / Real.sqrt k by ring]
    have hd4 : ‖fderiv ℝ (fun u ↦ (E_W u).im ^ 2) x‖ ≤ 8 * M₂ / Real.sqrt k := by
      rw [show (fun u ↦ (E_W u).im ^ 2) = fun u ↦ (E_W u).im * (E_W u).im from
        funext fun u ↦ sq _]
      have h1 := hprod_d _ _ hEW_im_diff hEW_im_diff
      have ha := mul_le_mul ((Complex.abs_im_le_norm _).trans hEW_le1) hD_Eim
        (norm_nonneg _) zero_le_one
      linarith [show 1 * (4 * M₂ / Real.sqrt k) + 1 * (4 * M₂ / Real.sqrt k) =
        8 * M₂ / Real.sqrt k by ring]
    have hfd_eq : fderiv ℝ E_W2 x = (-(1 / 4 : ℝ)) •
        ((2 : ℝ) • (fderiv ℝ (fun u ↦ (Q1 u).re * (E_W u).re) x +
            fderiv ℝ (fun u ↦ (Q1 u).im * (E_W u).im) x) +
          fderiv ℝ (fun u ↦ (E_W u).re ^ 2) x + fderiv ℝ (fun u ↦ (E_W u).im ^ 2) x) :=
      ((((((hQ1_re_diff.mul hEW_re_diff).hasFDerivAt.fun_add
        (hQ1_im_diff.mul hEW_im_diff).hasFDerivAt).const_mul 2).fun_add
        (hEW_re_diff.pow 2).hasFDerivAt).fun_add
        (hEW_im_diff.pow 2).hasFDerivAt).const_mul (-(1 / 4 : ℝ))).fderiv
    rw [hfd_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 : ‖(2 : ℝ) • (fderiv ℝ (fun u ↦ (Q1 u).re * (E_W u).re) x +
        fderiv ℝ (fun u ↦ (Q1 u).im * (E_W u).im) x)‖ ≤ 48 * M₂ * B * L / Real.sqrt k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := (norm_add_le _ _).trans (add_le_add hd1 hd2)
      linarith [show 2 * (12 * M₂ * B * L / Real.sqrt k + 12 * M₂ * B * L / Real.sqrt k) =
        48 * M₂ * B * L / Real.sqrt k by ring]
    have h8 : 8 * M₂ / Real.sqrt k ≤ 8 * M₂ * B * L / Real.sqrt k := by
      refine div_le_div_of_nonneg_right ?_ hsqk_pos.le
      calc 8 * M₂ = (8 * M₂) * 1 := (mul_one _).symm
        _ ≤ (8 * M₂) * (B * L) := mul_le_mul_of_nonneg_left h1_le_BL (by positivity)
        _ = 8 * M₂ * B * L := by ring
    have hta := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 hd3)) hd4)
    have htri : ‖(2 : ℝ) • (fderiv ℝ (fun u ↦ (Q1 u).re * (E_W u).re) x +
          fderiv ℝ (fun u ↦ (Q1 u).im * (E_W u).im) x) +
          fderiv ℝ (fun u ↦ (E_W u).re ^ 2) x + fderiv ℝ (fun u ↦ (E_W u).im ^ 2) x‖ ≤
        64 * M₂ * B * L / Real.sqrt k := by
      linarith [show 48 * M₂ * B * L / Real.sqrt k + 8 * M₂ * B * L / Real.sqrt k +
        8 * M₂ * B * L / Real.sqrt k = 64 * M₂ * B * L / Real.sqrt k by ring]
    have hfin : (1 / 4 : ℝ) * (64 * M₂ * B * L / Real.sqrt k) ≤
        16 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
      rw [show (1 / 4 : ℝ) * (64 * M₂ * B * L / Real.sqrt k) =
        (16 * (M₂ * (B * L))) / Real.sqrt k by ring]
      refine div_le_div_of_nonneg_right ?_ hsqk_pos.le
      linarith [show 16 * K_c * B ^ 3 * L ^ 2 = 16 * (K_c * (B ^ 3 * L ^ 2)) by ring]
    linarith
  exact ⟨hEW2_diff, hEW2_abs, hDEW2_norm⟩

/-- Uniform differentiability, `C⁰`, and `delU` bounds for the transition error terms `E_W` and
`E_Φ` on `unitCube`. -/
theorem nearPeak_error_bounds
    {L k : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k) (h4_rtr : 4 / Real.sqrt k < U.rTr / 2)
    {z₀ : ℂ × ℝ} (hz₀_norm : ‖z₀‖ ≤ (L / U.cLip) / Real.sqrt k)
    {g : ℂ → ℂ} {h : ℂ → ℝ} {A : ℂ →L[ℝ] ℂ} (hA_norm : ‖A‖ ≤ U.CTr)
    (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 U.rTr))
    (hh_cd : ContDiffOn ℝ ∞ h (Metric.ball 0 U.rTr))
    (hDg_sub : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖fderiv ℝ g w - A‖ ≤ U.M₂ * ‖w‖)
    (hg_sub : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr, ‖g w - A w‖ ≤ U.M₂ * ‖w‖ ^ 2)
    (hDh_b : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      ‖fderiv ℝ h w‖ ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 2)
    (hh_b : ∀ w ∈ Metric.ball (0 : ℂ) U.rTr,
      |h w| ≤ (2 * U.CTr + U.M₂ * U.rTr) * U.M₂ * ‖w‖ ^ 3)
    (hE0_le1 :
      let M_c : ℝ := 1 / U.cLip + 2 * U.CTr + 1
      let B : ℝ := M_c + U.CTr + 1
      let C_h : ℝ := (2 * U.CTr + U.M₂ * U.rTr) * U.M₂
      let C_e : ℝ := 64 * (C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1) * B ^ 3
      C_e * L ^ 2 / Real.sqrt k ≤ 1)
    {x : Fin 3 → ℝ} (hx : x ∈ unitCube) :
    let M_c : ℝ := 1 / U.cLip + 2 * U.CTr + 1
    let B : ℝ := M_c + U.CTr + 1
    let C_h : ℝ := (2 * U.CTr + U.M₂ * U.rTr) * U.M₂
    let C_e : ℝ := 64 * (C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1) * B ^ 3
    let u₀ : ℂ := (Real.sqrt k : ℂ) * z₀.1
    let s₀ : ℝ := Real.sqrt k * z₀.2
    let Q1 : CpxPoly := (nearPeakModelPolys u₀ s₀ A).2.2.1
    let E_W : (Fin 3 → ℝ) → ℂ :=
      fun u ↦ (Real.sqrt k : ℂ) * (g (uScaledCLM k u) - A (uScaledCLM k u))
    let E_S : (Fin 3 → ℝ) → ℝ := fun u ↦
      Real.sqrt k * (h (uScaledCLM k u) - (1 / 2 : ℝ) * cpxOmega z₀.1 (g (uScaledCLM k u)))
    let E_W2 : (Fin 3 → ℝ) → ℝ := fun u ↦
      -(1 / 4 : ℝ) * (2 * ((Q1.eval u).re * (E_W u).re + (Q1.eval u).im * (E_W u).im) +
        (E_W u).re ^ 2 + (E_W u).im ^ 2)
    let E_S2 : (Fin 3 → ℝ) → ℝ := fun u ↦
      -(1 / 2 : ℝ) * (2 * (s₀ + u 2) * E_S u + (E_S u) ^ 2)
    let E_im : (Fin 3 → ℝ) → ℝ := fun u ↦
      k * h (uScaledCLM k u) - (1 / 2 : ℝ) * cpxOmega u₀ (E_W u)
    let E_Φ : (Fin 3 → ℝ) → ℂ := fun u ↦
      ((E_W2 u + E_S2 u : ℝ) : ℂ) + Complex.I * ((E_im u : ℝ) : ℂ)
    DifferentiableAt ℝ E_W x ∧ DifferentiableAt ℝ E_Φ x ∧
    ‖E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k ∧
    ‖delU E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k ∧
    ‖E_Φ x‖ ≤ C_e * L ^ 2 / Real.sqrt k ∧
    ‖delU E_Φ x‖ ≤ C_e * L ^ 2 / Real.sqrt k := by
  intro M_c B C_h C_e u₀ s₀ Q1 E_W E_S E_W2 E_S2 E_im E_Φ
  set K_c : ℝ := C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hL_pos : 0 < L := by linarith
  have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
  have h1_le_L2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hMc_ge : 1 ≤ M_c := by dsimp only [M_c]; linarith [div_pos one_pos U.cLip_pos, U.CTr_pos]
  have hB_ge : 1 ≤ B := by dsimp only [B]; linarith [U.CTr_pos]
  have hM2_nn : 0 ≤ U.M₂ := U.M₂_nonneg
  have hCh_nn : 0 ≤ C_h := by dsimp only [C_h]; have := U.CTr_pos; have := U.rTr_pos; positivity
  have hKc_ge1 : 1 ≤ K_c := by
    dsimp only [K_c]; linarith [hCh_nn, hM2_nn, sq_nonneg U.M₂, mul_nonneg hM2_nn U.rTr_pos.le]
  have hC_h_le_Kc : C_h ≤ K_c := by
    dsimp only [K_c]; linarith [hM2_nn, sq_nonneg U.M₂, mul_nonneg hM2_nn U.rTr_pos.le]
  have hM2_le_Kc : U.M₂ ≤ K_c := by
    dsimp only [K_c]; linarith [hCh_nn, sq_nonneg U.M₂, mul_nonneg hM2_nn U.rTr_pos.le]
  have hMc_le_B : M_c ≤ B := by dsimp only [B]; linarith [U.CTr_pos]
  have hCtr_le_B : U.CTr ≤ B := by dsimp only [B]; linarith [hMc_ge]
  have hB_le_B3 : B ≤ B ^ 3 := (mul_one B).symm.trans_le
    ((mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hB_ge) (by linarith)).trans_eq (by ring))
  have h1_le_B3 : 1 ≤ B ^ 3 := hB_ge.trans hB_le_B3
  have h1_le_BL : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB_ge hL
  have h1_le_B3L2 : 1 ≤ B ^ 3 * L ^ 2 := one_le_mul_of_one_le_of_one_le h1_le_B3 h1_le_L2
  have hBL_le_B3L2 : B * L ≤ B ^ 3 * L ^ 2 := mul_le_mul hB_le_B3 hL_le_L2 hL_pos.le (by positivity)
  have hu₀_norm : ‖u₀‖ ≤ L / U.cLip := by
    dsimp only [u₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqk_pos]
    calc Real.sqrt k * ‖z₀.1‖ ≤ Real.sqrt k * ((L / U.cLip) / Real.sqrt k) :=
          mul_le_mul_of_nonneg_left ((norm_fst_le z₀).trans hz₀_norm) hsqk_pos.le
      _ = L / U.cLip := by field_simp [hsqk_pos.ne']
  have hu0_B : ‖u₀‖ ≤ B * L := by
    have h1 : 1 / U.cLip ≤ M_c := by dsimp only [M_c]; linarith [U.CTr_pos]
    exact hu₀_norm.trans (by
      rw [show L / U.cLip = (1 / U.cLip) * L by ring]
      exact mul_le_mul_of_nonneg_right (h1.trans hMc_le_B) hL_pos.le)
  obtain ⟨_, _, hhu_at, hEW_diff, hEW_norm, hDEW_norm, hdelEW_norm, hhu_abs, hDhu_norm⟩ :=
    nearPeak_E_W_h_bounds U hk h4_rtr hg_cd hh_cd hDg_sub hg_sub hDh_b hh_b hx
  obtain ⟨hES2_diff, hES2_abs, hdelES2_norm⟩ :=
    nearPeak_E_S2_bounds U hL hk h4_rtr hz₀_norm hA_norm hg_cd hh_cd hDg_sub hg_sub
      hDh_b hh_b hE0_le1 hx
  have hEW_le1 : ‖E_W x‖ ≤ 1 := by
    have h1 : 4 * U.M₂ ≤ C_e * L ^ 2 := by
      have h3 : K_c ≤ K_c * (B ^ 3 * L ^ 2) :=
        (mul_one K_c).symm.trans_le (mul_le_mul_of_nonneg_left h1_le_B3L2 (by linarith))
      have : C_e * L ^ 2 = 64 * (K_c * (B ^ 3 * L ^ 2)) := by dsimp only [C_e]; ring
      linarith [hM2_le_Kc]
    exact hEW_norm.trans ((div_le_div_of_nonneg_right h1 hsqk_pos.le).trans hE0_le1)
  obtain ⟨hQ1_ev, _, _, _, _, hQ1_diff⟩ := nearPeakModelPolys_eval u₀ s₀ A x
  have hQ1_norm : ‖Q1.eval x‖ ≤ B * L := by
    rw [hQ1_ev]
    have hAu : ‖A (uCoord x)‖ ≤ 2 * U.CTr :=
      (A.le_opNorm _).trans ((mul_le_mul hA_norm (norm_uCoord_le hx) (norm_nonneg _)
        U.CTr_pos.le).trans_eq (mul_comm _ _))
    have hsum : L / U.cLip + 2 * U.CTr ≤ M_c * L := by
      have h1 : 2 * U.CTr ≤ 2 * U.CTr * L :=
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hL (by linarith [U.CTr_pos]))
      rw [show L / U.cLip = (1 / U.cLip) * L by ring]; dsimp only [M_c]; linarith
    exact (norm_add_le _ _).trans (by
      have := mul_le_mul_of_nonneg_right hMc_le_B hL_pos.le; linarith)
  have hDQ1_norm : ‖fderiv ℝ Q1.eval x‖ ≤ 2 * B := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
    have heq : Q1.eval = fun v ↦ u₀ + (p0.smulRight (A 1) + p1.smulRight (A Complex.I)) v := by
      funext v; rw [(nearPeakModelPolys_eval u₀ s₀ A v).1]
      rw [show uCoord v = v 0 • (1 : ℂ) + v 1 • Complex.I by
          apply Complex.ext <;> simp [uCoord_def],
        map_add, map_smul, map_smul]; simp [p0, p1]
    rw [(by rw [heq]; exact (ContinuousLinearMap.hasFDerivAt _).const_add u₀ :
      HasFDerivAt Q1.eval (p0.smulRight (A 1) + p1.smulRight (A Complex.I)) x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply]
    have ha1 : ‖A 1‖ ≤ U.CTr := by
      simpa using (A.le_opNorm 1).trans (by rw [norm_one, mul_one]; exact hA_norm)
    have ha2 : ‖A Complex.I‖ ≤ U.CTr := by
      simpa using (A.le_opNorm Complex.I).trans (by rw [Complex.norm_I, mul_one]; exact hA_norm)
    have h0 : ‖p0 v • A 1‖ ≤ U.CTr * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (by simpa [p0, Real.norm_eq_abs] using norm_le_pi_norm v 0) ha1
        (norm_nonneg _) (norm_nonneg v)).trans_eq (mul_comm _ _)
    have h1 : ‖p1 v • A Complex.I‖ ≤ U.CTr * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (by simpa [p1, Real.norm_eq_abs] using norm_le_pi_norm v 1) ha2
        (norm_nonneg _) (norm_nonneg v)).trans_eq (mul_comm _ _)
    have hCB := mul_le_mul_of_nonneg_right hCtr_le_B (norm_nonneg v)
    exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨hEW2_diff, hEW2_abs, hDEW2_norm⟩ := nearPeak_E_W2_bounds hL hsqk_pos hB_ge hM2_nn
    hM2_le_Kc h1_le_BL hBL_le_B3L2 hQ1_diff hEW_diff hQ1_norm hDQ1_norm hEW_norm hDEW_norm hEW_le1
  -- Bounds on `E_im` and `fderiv E_im`
  let ω_u0 : ℂ →L[ℝ] ℝ := u₀.re • Complex.imCLM - u₀.im • Complex.reCLM
  have hω_u0_eq : ∀ v : ℂ, ω_u0 v = cpxOmega u₀ v := fun v ↦ by simp [ω_u0, cpxOmega_def]
  have hω_u0_norm : ‖ω_u0‖ ≤ 2 * ‖u₀‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [hω_u0_eq, Real.norm_eq_abs]
      exact (abs_cpxOmega_le u₀ v).trans (by ring_nf; exact le_rfl)
  have hEim_eq : E_im = fun u ↦ k * h (uScaledCLM k u) - (1 / 2 : ℝ) * ω_u0 (E_W u) := by
    funext u; dsimp only [E_im]; rw [hω_u0_eq]
  have hEim_diff : DifferentiableAt ℝ E_im x := by
    rw [hEim_eq]
    exact (hhu_at.const_mul k).sub ((ω_u0.differentiableAt.comp x hEW_diff).const_mul (1 / 2))
  have ha8 : 8 * C_h ≤ 8 * K_c * B ^ 3 * L ^ 2 := by
    have := mul_le_mul hC_h_le_Kc h1_le_B3L2 zero_le_one (by linarith)
    linarith [show 8 * K_c * B ^ 3 * L ^ 2 = 8 * (K_c * (B ^ 3 * L ^ 2)) by ring]
  have hb4 : 4 * U.M₂ * B * L ≤ 4 * K_c * B ^ 3 * L ^ 2 := by
    have := mul_le_mul hM2_le_Kc hBL_le_B3L2 (by positivity) (by linarith)
    linarith [show 4 * U.M₂ * B * L = 4 * (U.M₂ * (B * L)) by ring,
      show 4 * K_c * B ^ 3 * L ^ 2 = 4 * (K_c * (B ^ 3 * L ^ 2)) by ring]
  have hEim_abs : |E_im x| ≤ 12 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
    dsimp only [E_im]
    have h1 : |k * h (uScaledCLM k x)| ≤ 8 * C_h / Real.sqrt k := by
      rw [abs_mul, abs_of_pos hk_pos]
      calc k * |h (uScaledCLM k x)| ≤ k * (8 * C_h / (k * Real.sqrt k)) :=
            mul_le_mul_of_nonneg_left hhu_abs hk_pos.le
        _ = 8 * C_h / Real.sqrt k := by field_simp [hk_pos.ne', hsqk_pos.ne']
    have h2 : |(1 / 2 : ℝ) * cpxOmega u₀ (E_W x)| ≤ 4 * U.M₂ * B * L / Real.sqrt k := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hω := abs_cpxOmega_le u₀ (E_W x)
      have hprod := mul_le_mul hu0_B hEW_norm (norm_nonneg _) (by positivity)
      linarith [show B * L * (4 * U.M₂ / Real.sqrt k) = 4 * U.M₂ * B * L / Real.sqrt k by ring]
    have htri := (abs_sub _ _).trans (add_le_add h1 h2)
    rw [← add_div] at htri
    exact htri.trans (div_le_div_of_nonneg_right (by linarith) hsqk_pos.le)
  have hDEim_norm : ‖fderiv ℝ E_im x‖ ≤ 12 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
    have hc1 := hhu_at.hasFDerivAt.const_mul k
    have hc2 := (ω_u0.hasFDerivAt.comp x hEW_diff.hasFDerivAt).const_mul (1 / 2 : ℝ)
    rw [(by rw [hEim_eq]; exact hc1.fun_sub hc2 : HasFDerivAt E_im
      (k • fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x -
        (1 / 2 : ℝ) • (ω_u0.comp (fderiv ℝ E_W x))) x).fderiv]
    have h1 : ‖k • fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x‖ ≤ 8 * C_h / Real.sqrt k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
      calc k * ‖fderiv ℝ (fun u ↦ h (uScaledCLM k u)) x‖
          ≤ k * (8 * C_h / (k * Real.sqrt k)) := mul_le_mul_of_nonneg_left hDhu_norm hk_pos.le
        _ = 8 * C_h / Real.sqrt k := by field_simp [hk_pos.ne', hsqk_pos.ne']
    have h2 : ‖(1 / 2 : ℝ) • (ω_u0.comp (fderiv ℝ E_W x))‖ ≤ 4 * U.M₂ * B * L / Real.sqrt k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hω_le : ‖ω_u0‖ ≤ 2 * (B * L) := hω_u0_norm.trans (by linarith)
      have hcomp := (ContinuousLinearMap.opNorm_comp_le ω_u0 (fderiv ℝ E_W x)).trans
        (mul_le_mul hω_le hDEW_norm (norm_nonneg _) (by positivity))
      linarith [show (1 / 2 : ℝ) * (2 * (B * L) * (4 * U.M₂ / Real.sqrt k)) =
        4 * U.M₂ * B * L / Real.sqrt k by ring]
    have htri := (norm_sub_le _ _).trans (add_le_add h1 h2)
    rw [← add_div] at htri
    exact htri.trans (div_le_div_of_nonneg_right (by linarith) hsqk_pos.le)
  -- Combine `E_W2`, `E_S2`, `E_im` into `E_Φ`
  have hEΦ_diff : DifferentiableAt ℝ E_Φ x :=
    (Complex.ofRealCLM.differentiableAt.comp x (hEW2_diff.add hES2_diff)).add
      ((Complex.ofRealCLM.differentiableAt.comp x hEim_diff).const_mul Complex.I)
  have hEΦ_norm : ‖E_Φ x‖ ≤ C_e * L ^ 2 / Real.sqrt k := by
    have hre : ‖((E_W2 x + E_S2 x : ℝ) : ℂ)‖ ≤ |E_W2 x| + |E_S2 x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_add_le _ _
    have him : ‖Complex.I * ((E_im x : ℝ) : ℂ)‖ = |E_im x| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have htri := norm_add_le ((E_W2 x + E_S2 x : ℝ) : ℂ) (Complex.I * ((E_im x : ℝ) : ℂ))
    have h56 : 56 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k ≤ C_e * L ^ 2 / Real.sqrt k :=
      div_le_div_of_nonneg_right (by linarith [show C_e * L ^ 2 = 64 * K_c * B ^ 3 * L ^ 2 from rfl,
        show (0 : ℝ) ≤ K_c * B ^ 3 * L ^ 2 by positivity]) hsqk_pos.le
    linarith [show 8 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k + 36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k +
      12 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k = 56 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k by ring]
  have hdelEΦ_norm : ‖delU E_Φ x‖ ≤ C_e * L ^ 2 / Real.sqrt k := by
    have heq : E_Φ = fun u ↦ ((E_W2 u : ℂ) + (E_S2 u : ℂ)) + Complex.I * (E_im u : ℂ) :=
      funext fun u ↦ by dsimp only [E_Φ]; push_cast; rfl
    let ofR {g : (Fin 3 → ℝ) → ℝ} (hg : DifferentiableAt ℝ g x) :
        DifferentiableAt ℝ (fun u ↦ (g u : ℂ)) x := Complex.ofRealCLM.differentiableAt.comp x hg
    have h1_d := ofR hEW2_diff; have h2_d := ofR hES2_diff; have h3_d := ofR hEim_diff
    rw [heq, delU_add (h1_d.fun_add h2_d) (h3_d.const_mul Complex.I), delU_add h1_d h2_d,
      delU_const_mul Complex.I h3_d]
    have hn1 := (norm_delU_ofReal_le hEW2_diff).trans hDEW2_norm
    have hn3 : ‖Complex.I * delU (fun u ↦ (E_im u : ℂ)) x‖ ≤
        12 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_delU_ofReal_le hEim_diff).trans hDEim_norm
    have htri := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hn1 hdelES2_norm)) hn3)
    linarith [show 16 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k + 36 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k +
      12 * K_c * B ^ 3 * L ^ 2 / Real.sqrt k = C_e * L ^ 2 / Real.sqrt k by dsimp only [C_e]; ring]
  exact ⟨hEW_diff, hEΦ_diff, hEW_norm, hdelEW_norm, hEΦ_norm, hdelEΦ_norm⟩
end TransitionModel
end PaperLib.Contact
