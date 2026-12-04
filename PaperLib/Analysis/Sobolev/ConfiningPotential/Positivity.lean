module

public import PaperLib.Analysis.Sobolev.ConfiningPotential.EuclideanPositivity

import PaperLib.Analysis.Sobolev.ConfiningPotential.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Positivity and Local Lower Bounds for Weak Schrödinger Supersolutions

Establishes strict almost-everywhere positivity and local essential positive lower bounds on balls
in every dimension `N ≥ 1` for nonnegative nonzero weak supersolutions `u ∈ W^{1,2}(E)` of
Schrödinger-type inequalities `-Δ u + q(x) u ≥ 0` on a finite-dimensional real inner product
space `E` carrying an additive Haar measure `μ`, whenever `q⁺ = max q 0 ∈ Lʳ_loc(E)` with `r > 1`
and `2 r > dim_ℝ E`, and in particular whenever `q` is locally essentially bounded above on closed
balls.

## Main declarations

* `TauCeti.W1p.exists_pos_ae_le_value_ball_of_weakSupersolution_memLp`: local essential positive
  lower bound on every ball `B(0, rad)` for `q⁺ ∈ Lʳ_loc` (`r > 1`, `2 r > dim E`).
* `TauCeti.W1p.ae_pos_value_of_weakSupersolution_memLp`: whole-space strict a.e. positivity for
  `q⁺ ∈ Lʳ_loc`.
* `TauCeti.W1p.exists_pos_ae_le_value_ball_of_signed_weakSupersolution_memLp` and
  `TauCeti.W1p.ae_pos_value_of_signed_weakSupersolution_memLp`: convenience wrappers from the
  signed pairing `∫ ⟪∇u, ∇φ⟫ + ∫ q u φ ≥ 0`.
* `TauCeti.W1p.exists_pos_ae_le_value_ball_of_weakSupersolution` and
  `TauCeti.W1p.ae_pos_value_of_weakSupersolution`: local essential lower bound and strict a.e.
  positivity when `q` is locally essentially bounded above on closed balls (requiring no
  measurability of `q`).
* `TauCeti.W1p.exists_gaussian_weakSupersolution_witness` and
  `TauCeti.W1p.exists_zero_weakSupersolution_not_ae_pos`: non-vacuity and sharpness witnesses on
  `(ℝ, volume)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

open ConfinedH1 (ae_of_restrict_top ae_restrict_top_of_ae restrict_top_eq)

/-! ### General finite-dimensional inner product spaces and public theorems -/

section GeneralPositivity

private theorem ae_pos_ball_of_exists_pos_ae_ball {E' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [BorelSpace E']
    {ν : Measure E'} [ν.IsAddHaarMeasure] (u : W1p ν ⊤ 2)
    (hball : ∀ rad : ℝ, ∃ c > 0, ∀ᵐ x ∂ν.restrict (ball 0 rad), c ≤ W1p.value u x) :
    ∀ᵐ x ∂ν, 0 < W1p.value u x := by
  have hmem : ∀ n : ℕ, ∀ᵐ x ∂ν.restrict (ball (0 : E') (n + 1)), 0 < W1p.value u x := fun n ↦ by
    obtain ⟨c, hc, hle⟩ := hball ((n : ℝ) + 1)
    exact hle.mono fun x hx ↦ hc.trans_le hx
  have hcov : (univ : Set E') = ⋃ n : ℕ, ball (0 : E') (n + 1) := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_ball, dist_zero_right, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, hn.trans (by linarith)⟩
  have hres : ∀ᵐ x ∂ν.restrict (⋃ n : ℕ, ball (0 : E') (n + 1)), 0 < W1p.value u x :=
    (ae_restrict_iUnion_iff (fun n : ℕ ↦ ball (0 : E') (n + 1)) _).2 hmem
  rwa [← hcov, Measure.restrict_univ] at hres

private def toEuclidBasisEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  (stdOrthonormalBasis ℝ E).repr

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
private theorem measurePreserving_symm_toEuclidBasis :
    MeasurePreserving (toEuclidBasisEquiv E).symm (μ.map (toEuclidBasisEquiv E)) μ := by
  refine ⟨(toEuclidBasisEquiv E).symm.continuous.measurable, ?_⟩
  rw [Measure.map_map (toEuclidBasisEquiv E).symm.continuous.measurable
    (toEuclidBasisEquiv E).continuous.measurable]
  simp [Function.comp_def]

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
private theorem measurePreserving_toEuclidBasis :
    MeasurePreserving (toEuclidBasisEquiv E) μ (μ.map (toEuclidBasisEquiv E)) :=
  ⟨(toEuclidBasisEquiv E).continuous.measurable, rfl⟩

private theorem transport_weakSupersolution_ball {r_exp : ℝ≥0} (hr1 : 1 < r_exp)
    (hrE : (finrank ℝ E : ℝ) < 2 * r_exp) {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hstep : ∀ R > 0, ∃ q_loc : E → ℝ,
      MemLp (fun x ↦ max (q_loc x) 0) r_exp (μ.restrict (ball 0 R)) ∧
      (∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) → (∀ x ∉ ball (0 : E) R, φ x = 0) →
        0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
          ∫ x, max (q_loc x) 0 * W1p.value u x * φ x ∂μ))
    (rad : ℝ) :
    ∃ c > 0, ∀ᵐ x ∂μ.restrict (ball 0 rad), c ≤ W1p.value u x := by
  have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 finrank_pos
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidBasisEquiv E
  let ν : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E))) := μ.map e
  have : ν.IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  have hmp_symm : MeasurePreserving e.symm ν μ := measurePreserving_symm_toEuclidBasis
  have hmp : MeasurePreserving e μ ν := measurePreserving_toEuclidBasis
  have hM : ∀ x ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))) : Set _),
      ‖fderiv ℝ (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) → E) x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    have hf : fderiv ℝ (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) → E) x =
        (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) :=
      (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E).hasFDerivAt.fderiv
    rw [hf]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; exact (e.symm.norm_map y).le
  let u' : W1p ν ⊤ 2 := W1p.compMeasurePreservingL (p := 2) hmp_symm (by simp)
    e.symm.lipschitzWith.locallyLipschitz.locallyLipschitzOn hM u
  have hu'_val : W1p.value u' =ᵐ[ν] fun y ↦ W1p.value u (e.symm y) :=
    ae_of_restrict_top (W1p.value_compMeasurePreservingL_ae (p := 2) hmp_symm (by simp)
      e.symm.lipschitzWith.locallyLipschitz.locallyLipschitzOn hM u)
  have hu'_grad : W1p.gradient u' =ᵐ[ν] fun y ↦ e (W1p.gradient u (e.symm y)) := by
    have hg := ae_of_restrict_top
      (W1p.gradient_compMeasurePreservingL_ae (p := 2) hmp_symm (by simp)
        e.symm.lipschitzWith.locallyLipschitz.locallyLipschitzOn hM u)
    refine hg.mono fun y hy ↦ ?_
    have hf : fderiv ℝ (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) → E) y =
        (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) :=
      (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E).hasFDerivAt.fderiv
    rw [hy]; dsimp only
    rw [hf, LinearIsometryEquiv.adjoint_eq_symm]; rfl
  have hu'_nn : ∀ᵐ y ∂ν, 0 ≤ W1p.value u' y := by
    filter_upwards [hu'_val, hmp_symm.quasiMeasurePreserving.ae hu_nn] with y h1 h2
    rw [h1]; exact h2
  have hu'_ne : u' ≠ 0 := by
    intro h0
    have h0v : W1p.value u' =ᵐ[ν] 0 := by
      have : W1p.value (0 : W1p ν ⊤ 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
      rw [h0, this]; exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
    have hu0 : W1p.value u =ᵐ[μ] 0 := by
      have h1 : (fun x ↦ W1p.value u' (e x)) =ᵐ[μ] 0 := hmp.quasiMeasurePreserving.ae h0v
      have h2 : (fun x ↦ W1p.value u' (e x)) =ᵐ[μ] W1p.value u := by
        filter_upwards [hmp.quasiMeasurePreserving.ae hu'_val] with x hx
        simpa [e] using hx
      exact h2.symm.trans h1
    exact hu_ne (W1p.ext_value (Lp.ext (by
      have h0u : W1p.value (0 : W1p μ ⊤ 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
      rw [h0u]
      exact Filter.EventuallyEq.trans (ae_restrict_top_of_ae hu0)
        (Lp.coeFn_zero ℝ 2 (μ.restrict ((⊤ : Opens E) : Set E))).symm)))
  have hstep' : ∀ R > 0, ∃ q' : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ,
      MemLp (fun y ↦ max (q' y) 0) r_exp (ν.restrict (ball 0 R)) ∧
      (∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))), ℝ),
        (∀ y, 0 ≤ ψ y) →
        (∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) R, ψ y = 0) →
        0 ≤ (∫ y, ⟪W1p.gradient u' y,
              ∇ (ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) y⟫_ℝ ∂ν) +
          ∫ y, max (q' y) 0 * W1p.value u' y * ψ y ∂ν) := by
    intro R hR_pos
    obtain ⟨q_loc, hq_loc_mem, hsuper_loc⟩ := hstep R hR_pos
    let q' : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun y ↦ q_loc (e.symm y)
    have hmp_symm_ball :
        MeasurePreserving e.symm (ν.restrict (ball 0 R)) (μ.restrict (ball 0 R)) := by
      have hpre' : e.symm ⁻¹' ball (0 : E) R =
          ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) R := by
        ext y; simp [mem_ball, dist_zero_right]
      exact hpre' ▸ hmp_symm.restrict_preimage isOpen_ball.measurableSet
    refine ⟨q', hq_loc_mem.comp_measurePreserving hmp_symm_ball, fun ψ hψ_nn hψ_supp ↦ ?_⟩
    let φ : 𝓓((⊤ : Opens E), ℝ) :=
      e.symm.toContinuousLinearEquiv.transportTestFunction (mapsTo_univ _ _) ψ
    have hφ_apply (x : E) : φ x = ψ (e x) := by
      simp [φ, e, ContinuousLinearEquiv.transportTestFunction_apply]
    have hφ_supp : ∀ x ∉ ball (0 : E) R, φ x = 0 := fun x hx ↦ by
      rw [hφ_apply]
      exact hψ_supp (e x) (by simpa [mem_ball, dist_zero_right] using hx)
    have hs := hsuper_loc φ (fun x ↦ by rw [hφ_apply]; exact hψ_nn (e x)) hφ_supp
    have hgrad_eq : ∫ y, ⟪W1p.gradient u' y,
        ∇ (ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) y⟫_ℝ ∂ν =
        ∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
      have h1 : ∫ y, ⟪W1p.gradient u' y,
          ∇ (ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) y⟫_ℝ ∂ν =
          ∫ y, ⟪W1p.gradient u (e.symm y), ∇ (φ : E → ℝ) (e.symm y)⟫_ℝ ∂ν := by
        refine integral_congr_ae (hu'_grad.mono fun y hy ↦ ?_)
        dsimp only
        rw [hy, real_inner_comm, inner_gradient_left, real_inner_comm, inner_gradient_left]
        have hfd : fderiv ℝ (φ : E → ℝ) (e.symm y) =
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) y).comp
              (e : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) := by
          simp [φ, e]
        rw [hfd]; rfl
      rw [h1, hmp_symm.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun x ↦ ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ)]
    have hq_eq : ∫ y, max (q' y) 0 * W1p.value u' y * ψ y ∂ν =
        ∫ x, max (q_loc x) 0 * W1p.value u x * φ x ∂μ := by
      have h1 : ∫ y, max (q' y) 0 * W1p.value u' y * ψ y ∂ν =
          ∫ y, max (q_loc (e.symm y)) 0 * W1p.value u (e.symm y) * φ (e.symm y) ∂ν :=
        integral_congr_ae (hu'_val.mono fun y hy ↦ by simp [q', hy, hφ_apply])
      rw [h1, hmp_symm.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun x ↦ max (q_loc x) 0 * W1p.value u x * φ x)]
    linarith
  obtain ⟨c, hc, hball'⟩ := W1p.exists_pos_ae_le_value_ball_of_local_weakSupersolution_euclid
    hr1 (by simpa [finrank_euclideanSpace, Fintype.card_fin] using hrE) hu'_nn hu'_ne hstep' rad
  refine ⟨c, hc, ?_⟩
  have hpre_rad : e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) rad = ball (0 : E) rad := by
    ext x; simp [mem_ball, dist_zero_right]
  have hmp_rad : MeasurePreserving e (μ.restrict (ball 0 rad)) (ν.restrict (ball 0 rad)) :=
    hpre_rad ▸ hmp.restrict_preimage isOpen_ball.measurableSet
  filter_upwards [hmp_rad.quasiMeasurePreserving.ae hball',
    ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae hu'_val)] with x hbx hvx
  simpa [e] using hbx.trans_eq hvx

/-- **Local essential positive lower bound for weak supersolutions (`q⁺ ∈ Lʳ_loc`).**
If `u ∈ W^{1,2}(E)` is nonnegative a.e., nonzero, and satisfies
`∫ ⟪∇u, ∇φ⟫ + ∫ q⁺ u φ ≥ 0` for all nonnegative `φ ∈ C_c^∞(E)`, with `q⁺ ∈ Lʳ_loc(E)`,
`r > 1`, and `2 r > dim_ℝ E`, then on every ball `B(0, rad)` there is `c > 0` with `c ≤ u(x)`
a.e. -/
theorem W1p.exists_pos_ae_le_value_ball_of_weakSupersolution_memLp
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrE : (finrank ℝ E : ℝ) < 2 * r_exp)
    {q : E → ℝ} {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hq : ∀ R : ℝ, MemLp (fun x ↦ max (q x) 0) r_exp (μ.restrict (ball 0 R)))
    (hsuper : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, max (q x) 0 * W1p.value u x * φ x ∂μ)
    (rad : ℝ) :
    ∃ c > 0, ∀ᵐ x ∂μ.restrict (ball 0 rad), c ≤ W1p.value u x :=
  transport_weakSupersolution_ball hr1 hrE hu_nn hu_ne
    (fun R _ ↦ ⟨q, hq R, fun φ hφ _ ↦ hsuper φ hφ⟩) rad

/-- **Strict almost-everywhere positivity for weak supersolutions (`q⁺ ∈ Lʳ_loc`).**
Under the hypotheses of `W1p.exists_pos_ae_le_value_ball_of_weakSupersolution_memLp`,
`0 < W1p.value u x` for `μ`-almost every `x ∈ E`. -/
theorem W1p.ae_pos_value_of_weakSupersolution_memLp
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrE : (finrank ℝ E : ℝ) < 2 * r_exp)
    {q : E → ℝ} {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hq : ∀ R : ℝ, MemLp (fun x ↦ max (q x) 0) r_exp (μ.restrict (ball 0 R)))
    (hsuper : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, max (q x) 0 * W1p.value u x * φ x ∂μ) :
    ∀ᵐ x ∂μ, 0 < W1p.value u x :=
  ae_pos_ball_of_exists_pos_ae_ball u
    (W1p.exists_pos_ae_le_value_ball_of_weakSupersolution_memLp hr1 hrE hu_nn hu_ne hq hsuper)

private theorem weakSupersolution_posPart_of_signed
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrE : (finrank ℝ E : ℝ) < 2 * r_exp)
    {q : E → ℝ} {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x)
    (hq : ∀ R : ℝ, MemLp (fun x ↦ max (q x) 0) r_exp (μ.restrict (ball 0 R)))
    (hint_q : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      Integrable (fun x ↦ q x * W1p.value u x * φ x) μ)
    (hsuper : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, q x * W1p.value u x * φ x ∂μ) :
    ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, max (q x) 0 * W1p.value u x * φ x ∂μ := by
  intro φ hφ
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport (φ : E → ℝ) ⊆ ball 0 R := by
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
    exact ⟨max C 1, by positivity, hC.trans (ball_subset_ball (le_max_left _ _))⟩
  have hint_pos_ball : Integrable (fun x ↦ max (q x) 0 * W1p.value u x)
      (μ.restrict (ball 0 R)) :=
    W1p.integrableOn_posPart_mul_value_ball hr1 hrE (hq R) u
  have hint_pos : Integrable (fun x ↦ max (q x) 0 * W1p.value u x * φ x) μ := by
    obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.isCompact.bddAbove_image φ.continuous.continuousOn
    have hbd_ball : Integrable (fun x ↦ max (q x) 0 * W1p.value u x * φ x)
        (μ.restrict (ball 0 R)) := by
      refine (hint_pos_ball.norm.const_mul (max Mφ 0)).mono'
        (hint_pos_ball.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) ?_
      filter_upwards with x
      have hφ_le : |φ x| ≤ max Mφ 0 := by
        rw [abs_of_nonneg (hφ x)]
        by_cases hx : x ∈ tsupport (φ : E → ℝ)
        · exact (hMφ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx]; exact le_max_right _ _
      rw [Real.norm_eq_abs, abs_mul, mul_comm (max Mφ 0)]
      exact mul_le_mul_of_nonneg_left hφ_le (abs_nonneg _)
    have hEq : (fun x ↦ max (q x) 0 * W1p.value u x * φ x) =
        (ball (0 : E) R).indicator (fun x ↦ max (q x) 0 * W1p.value u x * φ x) := by
      ext x
      by_cases hx : x ∈ ball (0 : E) R
      · simp [hx]
      · have hnot : x ∉ tsupport (φ : E → ℝ) := fun ht ↦ hx (hR.2 ht)
        simp [hx, image_eq_zero_of_notMem_tsupport hnot]
    rw [hEq, integrable_indicator_iff isOpen_ball.measurableSet]
    exact hbd_ball
  have hle_int : ∫ x, q x * W1p.value u x * φ x ∂μ ≤
      ∫ x, max (q x) 0 * W1p.value u x * φ x ∂μ := by
    refine integral_mono_ae (hint_q φ hφ) hint_pos ?_
    filter_upwards [hu_nn] with x hnn
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn) (hφ x)
  linarith [hsuper φ hφ]

/-- **Local essential positive lower bound from the signed weak supersolution inequality.** -/
theorem W1p.exists_pos_ae_le_value_ball_of_signed_weakSupersolution_memLp
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrE : (finrank ℝ E : ℝ) < 2 * r_exp)
    {q : E → ℝ} {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hq : ∀ R : ℝ, MemLp (fun x ↦ max (q x) 0) r_exp (μ.restrict (ball 0 R)))
    (hint_q : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      Integrable (fun x ↦ q x * W1p.value u x * φ x) μ)
    (hsuper : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, q x * W1p.value u x * φ x ∂μ)
    (rad : ℝ) :
    ∃ c > 0, ∀ᵐ x ∂μ.restrict (ball 0 rad), c ≤ W1p.value u x :=
  W1p.exists_pos_ae_le_value_ball_of_weakSupersolution_memLp hr1 hrE hu_nn hu_ne hq
    (weakSupersolution_posPart_of_signed hr1 hrE hu_nn hq hint_q hsuper) rad

/-- **Strict almost-everywhere positivity from the signed weak supersolution inequality.** -/
theorem W1p.ae_pos_value_of_signed_weakSupersolution_memLp
    {r_exp : ℝ≥0} (hr1 : 1 < r_exp) (hrE : (finrank ℝ E : ℝ) < 2 * r_exp)
    {q : E → ℝ} {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hq : ∀ R : ℝ, MemLp (fun x ↦ max (q x) 0) r_exp (μ.restrict (ball 0 R)))
    (hint_q : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      Integrable (fun x ↦ q x * W1p.value u x * φ x) μ)
    (hsuper : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, q x * W1p.value u x * φ x ∂μ) :
    ∀ᵐ x ∂μ, 0 < W1p.value u x :=
  ae_pos_ball_of_exists_pos_ae_ball u
    (W1p.exists_pos_ae_le_value_ball_of_signed_weakSupersolution_memLp
      hr1 hrE hu_nn hu_ne hq hint_q hsuper)

/-- **Local essential positive lower bound for weak supersolutions with locally bounded `q`.**
Assume `q` is locally essentially bounded above on closed balls (`∀ R, ∃ C, q ≤ C` a.e. on
`closedBall 0 R`; no measurability of `q` is required) and `u ∈ W^{1,2}(E)` is nonnegative a.e.,
nonzero, and satisfies `∫ ⟪∇u, ∇φ⟫ + ∫ q u φ ≥ 0` for all nonnegative `φ ∈ C_c^∞(E)`.
Then on every ball `B(0, rad)` there exists `c > 0` with `c ≤ u(x)` a.e. -/
theorem W1p.exists_pos_ae_le_value_ball_of_weakSupersolution
    {q : E → ℝ} {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hq_loc : ∀ R : ℝ, ∃ C : ℝ, ∀ᵐ x ∂μ.restrict (closedBall 0 R), q x ≤ C)
    (hsuper : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, q x * W1p.value u x * φ x ∂μ)
    (rad : ℝ) :
    ∃ c > 0, ∀ᵐ x ∂μ.restrict (ball 0 rad), c ≤ W1p.value u x := by
  let r_exp : ℝ≥0 := (finrank ℝ E : ℝ≥0) + 2
  have hr1 : 1 < r_exp := by dsimp [r_exp]; norm_cast; omega
  have hrE : (finrank ℝ E : ℝ) < 2 * r_exp := by dsimp [r_exp]; push_cast; linarith
  refine transport_weakSupersolution_ball hr1 hrE hu_nn hu_ne (fun R _ ↦ ?_) rad
  obtain ⟨C, hC⟩ := hq_loc R
  let Cpos : ℝ := max C 0
  have hCpos_nn : 0 ≤ Cpos := le_max_right _ _
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmax : max Cpos 0 = Cpos := max_eq_left hCpos_nn
  refine ⟨fun _ ↦ Cpos, by simpa only [hmax] using
    (memLp_const Cpos : MemLp (fun _ : E ↦ Cpos) r_exp (μ.restrict (ball 0 R))),
    fun φ hφ hφ_supp ↦ ?_⟩
  have hφ_ball : ∀ᵐ x ∂μ, q x * W1p.value u x * φ x ≤ Cpos * W1p.value u x * φ x := by
    have hCb : ∀ᵐ x ∂μ.restrict (ball (0 : E) R), q x ≤ Cpos :=
      (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hC).mono
        fun _ hx ↦ hx.trans (le_max_left _ _)
    rw [ae_restrict_iff' isOpen_ball.measurableSet] at hCb
    filter_upwards [hCb, hu_nn] with x hx hnn
    by_cases hxb : x ∈ ball (0 : E) R
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hx hxb) hnn) (hφ x)
    · rw [hφ_supp x hxb, mul_zero, mul_zero]
  have hint_C : Integrable (fun x ↦ Cpos * W1p.value u x * φ x) μ := by
    have hu2 : MemLp (W1p.value u) 2 μ := by
      simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value u)
    have hφ2 : MemLp (φ : E → ℝ) 2 μ :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    exact ((hu2.integrable_mul hφ2).const_mul Cpos).congr
      (Eventually.of_forall fun x ↦ by simp [mul_assoc])
  have hle_int : ∫ x, q x * W1p.value u x * φ x ∂μ ≤
      ∫ x, Cpos * W1p.value u x * φ x ∂μ := by
    by_cases hint_q : Integrable (fun x ↦ q x * W1p.value u x * φ x) μ
    · exact integral_mono_ae hint_q hint_C hφ_ball
    · rw [integral_undef hint_q]
      exact integral_nonneg_of_ae (hu_nn.mono fun x hnn ↦
        mul_nonneg (mul_nonneg hCpos_nn hnn) (hφ x))
  simpa [hmax] using (hsuper φ hφ).trans (add_le_add_right hle_int _)

/-- **Strict almost-everywhere positivity for weak supersolutions with locally bounded `q`.** -/
theorem W1p.ae_pos_value_of_weakSupersolution
    {q : E → ℝ} {u : W1p μ ⊤ 2}
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ W1p.value u x) (hu_ne : u ≠ 0)
    (hq_loc : ∀ R : ℝ, ∃ C : ℝ, ∀ᵐ x ∂μ.restrict (closedBall 0 R), q x ≤ C)
    (hsuper : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
        ∫ x, q x * W1p.value u x * φ x ∂μ) :
    ∀ᵐ x ∂μ, 0 < W1p.value u x :=
  ae_pos_ball_of_exists_pos_ae_ball u
    (W1p.exists_pos_ae_le_value_ball_of_weakSupersolution hu_nn hu_ne hq_loc hsuper)

end GeneralPositivity

/-! ### Non-vacuity and sharpness witnesses on `(ℝ, volume)` -/

section Witnesses

/-- Non-vacuity witness: on `(ℝ, volume)`, the Gaussian `u(x) = exp (-x² / 2)` and harmonic
potential `q(x) = x² + 1` satisfy all hypotheses of `W1p.ae_pos_value_of_weakSupersolution`, and
`u > 0` everywhere. -/
theorem W1p.exists_gaussian_weakSupersolution_witness :
    ∃ (q : ℝ → ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2),
      (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ W1p.value u x) ∧
      u ≠ 0 ∧
      (∀ R : ℝ, ∃ C : ℝ,
        ∀ᵐ x ∂(volume : Measure ℝ).restrict (closedBall 0 R), q x ≤ C) ∧
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), (∀ x, 0 ≤ φ x) →
        0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ)) +
          ∫ x, q x * W1p.value u x * φ x ∂(volume : Measure ℝ)) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 < W1p.value u x) := by
  let q : ℝ → ℝ := fun x ↦ x ^ 2 + 1
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2))
  let g : ℝ → ℝ := fun x ↦ -x * Real.exp (-(x ^ 2 / 2))
  have hf_diff : ContDiff ℝ 1 f := Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)
  have hf_deriv (x : ℝ) : HasDerivAt f (g x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring
    simpa [f, g, mul_comm] using h1.exp
  have hf_grad (x : ℝ) : ∇ f x = g x := by rw [gradient_eq_deriv]; exact (hf_deriv x).deriv
  have htop_vol : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume :=
    restrict_top_eq volume
  have hf_mem : MemLp f 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [htop_vol]
    refine (memLp_two_iff_integrable_sq_norm hf_diff.continuous.aestronglyMeasurable).2
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
        (Eventually.of_forall fun x ↦ by
          change Real.exp (-1 * x ^ 2) = ‖Real.exp (-(x ^ 2 / 2))‖ ^ 2
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 1; ring))
  have hg_cont : Continuous g := continuous_id.neg.mul hf_diff.continuous
  have hg_mem : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [htop_vol]
    refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).2
      (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
        (hg_cont.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs,
      show g x ^ 2 = x ^ 2 * Real.exp (-(x ^ 2)) by
        dsimp only [g]; rw [mul_pow, neg_sq, ← Real.exp_nat_mul]; congr 2; ring]
    calc x ^ 2 * Real.exp (-(x ^ 2))
        ≤ 2 * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x ^ 2 / 2)])
            (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2) * x ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hweak : HasWeakFDerivOn (volume : Measure ℝ) ⊤ (hf_mem.toLp f)
      (fun x ↦ innerSL ℝ (hg_mem.toLp g x)) :=
    ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      hf_diff.contDiffOn).congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv
      (hg_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, hf_grad])
  let u : W1p (volume : Measure ℝ) ⊤ 2 := W1p.mk (hf_mem.toLp f) (hg_mem.toLp g) hweak
  have hu_val : W1p.value u =ᵐ[(volume : Measure ℝ)] f :=
    ae_of_restrict_top <| by
      rw [show W1p.value u = hf_mem.toLp f from W1p.value_mk _ _ _]
      exact hf_mem.coeFn_toLp
  have hu_grad : W1p.gradient u =ᵐ[(volume : Measure ℝ)] g :=
    ae_of_restrict_top <| by
      rw [show W1p.gradient u = hg_mem.toLp g from W1p.gradient_mk _ _ _]
      exact hg_mem.coeFn_toLp
  have hu_nn : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ W1p.value u x :=
    hu_val.mono fun x hx ↦ hx ▸ (Real.exp_pos _).le
  have hu_ne : u ≠ 0 := by
    intro h0
    have h0v : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    have hae0 : f =ᵐ[(volume : Measure ℝ)] fun _ ↦ (0 : ℝ) := by
      have h : (W1p.value u : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)] 0 := by
        rw [h0, h0v]
        exact ae_of_restrict_top
          (Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
      exact hu_val.symm.trans h
    have hall := (hf_diff.continuous.ae_eq_iff_eq (volume : Measure ℝ) continuous_const).1 hae0
    have h0val := congrFun hall 0
    change Real.exp (-(0 ^ 2 / 2)) = 0 at h0val
    linarith [Real.exp_pos (-(0 ^ 2 / 2 : ℝ))]
  have hq_loc : ∀ R : ℝ, ∃ C : ℝ,
      ∀ᵐ x ∂(volume : Measure ℝ).restrict (closedBall 0 R), q x ≤ C :=
    fun R ↦ ⟨(max R 0) ^ 2 + 1,
      (ae_restrict_mem isClosed_closedBall.measurableSet).mono fun x hx ↦ by
        have hax : |x| ≤ max R 0 :=
          (by simpa [mem_closedBall, Real.dist_eq] using hx : |x| ≤ R).trans (le_max_left R 0)
        change x ^ 2 + 1 ≤ (max R 0) ^ 2 + 1
        nlinarith [sq_abs x, abs_nonneg x]⟩
  have hsuper : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ)) +
        ∫ x, q x * W1p.value u x * φ x ∂(volume : Measure ℝ) := by
    intro φ hφ
    obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ tsupport (φ : ℝ → ℝ) ⊆ Ioo (-M) M := by
      obtain ⟨C, hC⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℝ)
      refine ⟨max C 1, by positivity, fun x hx ↦ ?_⟩
      have hx' : |x| < C := by simpa [Real.dist_eq] using hC hx
      exact abs_lt.1 (hx'.trans_le (le_max_left C 1))
    have hg_deriv (x : ℝ) : HasDerivAt g ((x ^ 2 - 1) * f x) x := by
      have h : HasDerivAt (fun y : ℝ ↦ (-y) * f y) ((-1) * f x + (-x) * g x) x :=
        (hasDerivAt_id x).neg.mul (hf_deriv x)
      exact h.congr_deriv (by dsimp only [f, g]; ring)
    have hg'_cont : Continuous (fun x : ℝ ↦ (x ^ 2 - 1) * f x) :=
      ((continuous_pow 2).sub continuous_const).mul hf_diff.continuous
    have hgrad_φ_cont : Continuous (fun x ↦ ∇ (φ : ℝ → ℝ) x) :=
      (φ.contDiff.continuous_deriv (by simp)).congr fun x ↦ by simp [gradient_eq_deriv]
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g) (u' := fun x ↦ (x ^ 2 - 1) * f x)
      (v := (φ : ℝ → ℝ)) (v' := fun x ↦ ∇ (φ : ℝ → ℝ) x)
      (fun x _ ↦ hg_deriv x)
      (fun x _ ↦ by
        rw [gradient_eq_deriv]; exact (φ.contDiff.differentiable (by simp) x).hasDerivAt)
      (hg'_cont.intervalIntegrable (-M) M) (hgrad_φ_cont.intervalIntegrable (-M) M)
    have hφ_M : (φ : ℝ → ℝ) M = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hM h).2]
    have hφ_nM : (φ : ℝ → ℝ) (-M) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hM h).1]
    have hleft_eq : ∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ) =
        ∫ x in (-M)..M, g x * ∇ (φ : ℝ → ℝ) x := by
      have h1 : ∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ) =
          ∫ x, g x * ∇ (φ : ℝ → ℝ) x ∂(volume : Measure ℝ) :=
        integral_congr_ae (hu_grad.mono fun x hx ↦ by
          simp [hx, RCLike.inner_apply, mul_comm])
      rw [h1, intervalIntegral.integral_of_le (by linarith), ← setIntegral_univ,
        ← integral_indicator MeasurableSet.univ, ← integral_indicator measurableSet_Ioc]
      congr 1; ext x
      by_cases hx : x ∈ Ioc (-M) M
      · simp [hx]
      · have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun ht ↦ hx (Ioo_subset_Ioc_self (hM ht))
        have hz : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
        have hgrad0 : ∇ (φ : ℝ → ℝ) x = 0 := by rw [gradient_eq_deriv, hz.deriv_eq]; simp
        simp [hx, hgrad0]
    have hright_eq : ∫ x in (-M)..M, (x ^ 2 - 1) * f x * φ x =
        ∫ x, (x ^ 2 - 1) * f x * φ x ∂(volume : Measure ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_univ,
        ← integral_indicator MeasurableSet.univ, ← integral_indicator measurableSet_Ioc]
      congr 1; ext x
      by_cases hx : x ∈ Ioc (-M) M
      · simp [hx]
      · have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun ht ↦ hx (Ioo_subset_Ioc_self (hM ht))
        simp [hx, image_eq_zero_of_notMem_tsupport hnot]
    have hibp_whole : ∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ) =
        ∫ x, (1 - x ^ 2) * f x * φ x ∂(volume : Measure ℝ) := by
      rw [hleft_eq, hIBP, hφ_M, hφ_nM, mul_zero, mul_zero, sub_zero, zero_sub, hright_eq,
        ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hq_cont : Continuous (fun x : ℝ ↦ q x * f x * φ x) :=
      (((continuous_pow 2).add (continuous_const (y := (1 : ℝ)))).mul hf_diff.continuous).mul
        φ.continuous
    have hq_int : Integrable (fun x ↦ q x * W1p.value u x * φ x) (volume : Measure ℝ) :=
      (hq_cont.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).congr
        (hu_val.mono fun x hx ↦ by dsimp only; rw [hx])
    have h1_int : Integrable (fun x ↦ (1 - x ^ 2) * f x * φ x) (volume : Measure ℝ) :=
      ((continuous_const.sub (continuous_pow 2)).mul hf_diff.continuous |>.mul
        φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hsum_eq : (∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ)) +
        ∫ x, q x * W1p.value u x * φ x ∂(volume : Measure ℝ) =
        ∫ x, 2 * f x * φ x ∂(volume : Measure ℝ) := by
      rw [hibp_whole, ← integral_add h1_int hq_int]
      refine integral_congr_ae (hu_val.mono fun x hx ↦ ?_)
      dsimp only [q]; rw [hx]; ring
    rw [hsum_eq]
    exact integral_nonneg fun x ↦ mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) (hφ x)
  exact ⟨q, u, hu_nn, hu_ne, hq_loc, hsuper,
    W1p.ae_pos_value_of_weakSupersolution hu_nn hu_ne hq_loc hsuper⟩

/-- Sharpness witness: the nonzero hypothesis `u ≠ 0` in `W1p.ae_pos_value_of_weakSupersolution`
is sharp, as `u = 0` is a nonnegative weak supersolution of `-Δu + u ≥ 0` on `(ℝ, volume)` that is
not strictly positive almost everywhere. -/
theorem W1p.exists_zero_weakSupersolution_not_ae_pos :
    ∃ (q : ℝ → ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2),
      (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ W1p.value u x) ∧
      (∀ R : ℝ, ∃ C : ℝ,
        ∀ᵐ x ∂(volume : Measure ℝ).restrict (closedBall 0 R), q x ≤ C) ∧
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), (∀ x, 0 ≤ φ x) →
        0 ≤ (∫ x, ⟪W1p.gradient u x, ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ)) +
          ∫ x, q x * W1p.value u x * φ x ∂(volume : Measure ℝ)) ∧
      ¬ (∀ᵐ x ∂(volume : Measure ℝ), 0 < W1p.value u x) := by
  have h0v : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have h0g : W1p.gradient (0 : W1p (volume : Measure ℝ) ⊤ 2) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  have h0v_ae : (W1p.value (0 : W1p (volume : Measure ℝ) ⊤ 2) : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)]
      0 := by
    rw [h0v]
    exact ae_of_restrict_top
      (Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
  have h0g_ae : (W1p.gradient (0 : W1p (volume : Measure ℝ) ⊤ 2) : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)]
      0 := by
    rw [h0g]
    exact ae_of_restrict_top
      (Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
  refine ⟨fun _ ↦ 1, 0, h0v_ae.mono fun x hx ↦ by rw [hx]; rfl,
    fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ le_rfl⟩, ?_, ?_⟩
  · intro φ _
    have hI1 : ∫ x, ⟪W1p.gradient (0 : W1p (volume : Measure ℝ) ⊤ 2) x,
        ∇ (φ : ℝ → ℝ) x⟫_ℝ ∂(volume : Measure ℝ) = 0 :=
      integral_eq_zero_of_ae (h0g_ae.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
    have hI2 : ∫ x, (1 : ℝ) * W1p.value (0 : W1p (volume : Measure ℝ) ⊤ 2) x * φ x
        ∂(volume : Measure ℝ) = 0 :=
      integral_eq_zero_of_ae (h0v_ae.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
    linarith
  · intro hpos
    have hfalse : ∀ᵐ x ∂(volume : Measure ℝ), False := by
      filter_upwards [hpos, h0v_ae] with x hp h0
      rw [h0] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    exact absurd (ae_iff.1 hfalse) (by simp)

end Witnesses

end TauCeti
