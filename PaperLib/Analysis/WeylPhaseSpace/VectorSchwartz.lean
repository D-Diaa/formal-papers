/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Vector-Valued Schwartz Hermite Expansions and Polynomial-Growth Distributions

Vector-valued Schwartz space infrastructure for phase-space Weyl analysis:

1. Complex conjugation `SchwartzMap.conjCLE` on `𝓢(E, ℂ)` preserving `hermitePiSchwartz`.
2. Phase-space coordinate splitting `SchwartzMap.phaseCoordLIE` / `SchwartzMap.phaseCoordCLE` of
   `EuclideanSpace ℝ (Fin (2 * d))` into `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`.
3. Elementary Schwartz-vector tensors `SchwartzMap.smulVec` (`smulVecCLM`, `smulVecLeftCLM`) with
   seminorm and `L²` norm/inner-product factorization formulas.
4. Vector-valued Hermite expansions (`hermiteVecCoeffCLM`, `hasSum_hermite_expansion_vec`), Bochner
   integral commutation (`integral_clm_vec_eq_of_seminorm_integrable`,
   `integral_clm_eq_of_seminorm_integrable`), and `L²` density (`dense_schwartzSubmodule`,
   `dense_hermiteSpan_lp`) without separability assumptions on `K`.
5. Polynomial-growth functions (`TemperedDistribution.HasPolyBound`) and their tempered
   distributions (`TemperedDistribution.ofPolyBound`, `lineDerivOp_ofPolyBound`), with
   non-vacuity witnesses on `‖z‖ ^ 2` and `ℓ²(ℕ, ℂ)`.

## Main declarations

- `SchwartzMap.conjCLE` with `conjCLE_apply`, `conjCLE_symm`, `conjCLE_conjCLE`,
  `conjCLE_smul_complex`, `conjCLE_hermitePiSchwartz`
- `SchwartzMap.phaseCoordLIE`, `SchwartzMap.phaseCoordCLE` with `phaseCoordCLE_apply`,
  `phaseCoordCLE_symm_apply`, `norm_sq_phaseCoordCLE`, `measurePreserving_phaseCoordCLE`,
  `measurePreserving_phaseCoordCLE_symm`
- `SchwartzMap.smulVec`, `SchwartzMap.smulVecCLM`, `SchwartzMap.smulVecLeftCLM` with
  `smulVec_apply`, `seminorm_smulVec_le`, `inner_toLp_smulVec`, `norm_toLp_smulVec`
- `SchwartzMap.hermiteVecCoeffCLM` with `hermiteVecCoeffCLM_apply`, `hermiteVecCoeffCLM_smulVec`,
  `exists_pow_mul_norm_hermiteVecCoeffCLM_le`, `SchwartzMap.hasSum_hermite_expansion_vec`,
  `SchwartzMap.integral_clm_vec_eq_of_seminorm_integrable`,
  `SchwartzMap.integral_clm_eq_of_seminorm_integrable`, `SchwartzMap.schwartzSubmodule`,
  `SchwartzMap.mem_schwartzSubmodule_iff`, `SchwartzMap.dense_schwartzSubmodule`,
  `SchwartzMap.dense_hermiteSpan_lp`
- `TemperedDistribution.HasPolyBound`, `TemperedDistribution.hasPolyBound_def`,
  `TemperedDistribution.HasPolyBound.of_contDiff_two_bound`, `TemperedDistribution.ofPolyBound`,
  `TemperedDistribution.ofPolyBound_apply`, `TemperedDistribution.lineDerivOp_ofPolyBound`,
  `TemperedDistribution.ofPolyBound_norm_sq_ne_zero`,
  `SchwartzMap.hermiteVecCoeffCLM_lp_single_ne_zero`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace LineDeriv NNReal SchwartzMap

/-! ### 1. Complex conjugation on Schwartz space -/

namespace SchwartzMap

section Conjugation

/-- Pointwise complex conjugation as a continuous real-linear involution on `𝓢(E, ℂ)`. -/
noncomputable def conjCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓢(E, ℂ) ≃L[ℝ] 𝓢(E, ℂ) where
  toLinearMap := (postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toLinearMap
  invFun := postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  continuous_toFun := (postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous
  continuous_invFun := (postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise evaluation of `SchwartzMap.conjCLE`. -/
@[simp, grind =]
theorem conjCLE_apply (f : 𝓢(E, ℂ)) (x : E) : conjCLE E f x = star (f x) := rfl

/-- The inverse of `SchwartzMap.conjCLE` is itself. -/
@[simp, grind =]
theorem conjCLE_symm : (conjCLE E).symm = conjCLE E := rfl

/-- `SchwartzMap.conjCLE` is an involution on `𝓢(E, ℂ)`. -/
@[simp, grind =]
theorem conjCLE_conjCLE (f : 𝓢(E, ℂ)) : conjCLE E (conjCLE E f) = f := by ext x; simp

/-- `SchwartzMap.conjCLE` is conjugate-linear with respect to complex scalar multiplication. -/
@[simp, grind =]
theorem conjCLE_smul_complex (c : ℂ) (f : 𝓢(E, ℂ)) :
    conjCLE E (c • f) = star c • conjCLE E f := by ext x; simp

end

/-- Every multidimensional Hermite Schwartz function `hermitePiSchwartz d α` is real-valued, hence
fixed by `SchwartzMap.conjCLE`. -/
@[simp, grind =]
theorem conjCLE_hermitePiSchwartz (d : ℕ) (α : Fin d → ℕ) :
    conjCLE (EuclideanSpace ℝ (Fin d)) (hermitePiSchwartz d α) = hermitePiSchwartz d α := by
  ext x; simp [hermitePiSchwartz_apply, star_prod]

end Conjugation

/-! ### 2. Phase-space coordinate splitting -/

section PhaseCoord

/-- Isometric splitting of phase space `EuclideanSpace ℝ (Fin (2 * d))` into the `L²` direct sum
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`. -/
noncomputable def phaseCoordLIE (d : ℕ) :
    EuclideanSpace ℝ (Fin (2 * d)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((finCongr (two_mul d)).trans finSumFinEquiv.symm)).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ : Fin d ⊕ Fin d ↦ ℝ)

/-- Continuous linear equivalence splitting phase space `EuclideanSpace ℝ (Fin (2 * d))` into
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def phaseCoordCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin (2 * d)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (phaseCoordLIE d).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

/-- Explicit coordinate formula for `SchwartzMap.phaseCoordLIE`. -/
@[simp, grind =]
theorem phaseCoordLIE_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    phaseCoordLIE d z =
      WithLp.toLp 2
        (WithLp.toLp 2 fun i : Fin d ↦ z (Fin.cast (two_mul d).symm (Fin.castAdd d i)),
         WithLp.toLp 2 fun i : Fin d ↦ z (Fin.cast (two_mul d).symm (Fin.natAdd d i))) := by
  refine WithLp.ofLp_injective 2 ?_
  ext i <;>
    simp [phaseCoordLIE, PiLp.sumPiLpEquivProdLpPiLp, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Explicit coordinate formula for the inverse of `SchwartzMap.phaseCoordLIE`. -/
@[simp, grind =]
theorem phaseCoordLIE_symm_apply (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (phaseCoordLIE d).symm p =
      WithLp.toLp 2 fun k : Fin (2 * d) ↦
        Fin.append (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp (WithLp.ofLp p).2)
          (Fin.cast (two_mul d) k) := by
  rw [LinearIsometryEquiv.symm_apply_eq, phaseCoordLIE_apply]
  refine WithLp.ofLp_injective 2 ?_
  ext i <;> simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, Fin.append_right]

/-- Explicit coordinate formula for `SchwartzMap.phaseCoordCLE`. -/
@[simp, grind =]
theorem phaseCoordCLE_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    phaseCoordCLE d z =
      (WithLp.toLp 2 fun i : Fin d ↦ z (Fin.cast (two_mul d).symm (Fin.castAdd d i)),
       WithLp.toLp 2 fun i : Fin d ↦ z (Fin.cast (two_mul d).symm (Fin.natAdd d i))) := by
  simp [phaseCoordCLE]

/-- Explicit coordinate formula for `(SchwartzMap.phaseCoordCLE d).symm`. -/
@[simp, grind =]
theorem phaseCoordCLE_symm_apply (d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (phaseCoordCLE d).symm p =
      WithLp.toLp 2 fun k : Fin (2 * d) ↦
        Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2) (Fin.cast (two_mul d) k) := by
  simp [phaseCoordCLE]

/-- Euclidean norm squared splits additively under `SchwartzMap.phaseCoordCLE`. -/
theorem norm_sq_phaseCoordCLE (d : ℕ) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ‖z‖ ^ 2 = ‖(phaseCoordCLE d z).1‖ ^ 2 + ‖(phaseCoordCLE d z).2‖ ^ 2 := by
  calc ‖z‖ ^ 2 = ‖phaseCoordLIE d z‖ ^ 2 := by rw [(phaseCoordLIE d).norm_map]
    _ = ‖(phaseCoordCLE d z).1‖ ^ 2 + ‖(phaseCoordCLE d z).2‖ ^ 2 := by
        simpa [phaseCoordCLE] using WithLp.prod_norm_sq_eq_of_L2 (phaseCoordLIE d z)

/-- `SchwartzMap.phaseCoordCLE d` preserves Lebesgue volume. -/
theorem measurePreserving_phaseCoordCLE (d : ℕ) :
    MeasurePreserving (phaseCoordCLE d) volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    (phaseCoordLIE d).measurePreserving

/-- `(SchwartzMap.phaseCoordCLE d).symm` preserves Lebesgue volume. -/
theorem measurePreserving_phaseCoordCLE_symm (d : ℕ) :
    MeasurePreserving (phaseCoordCLE d).symm (volume.prod volume) volume :=
  (phaseCoordLIE d).symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

end PhaseCoord

/-! ### 3. Elementary Schwartz-vector tensors -/

section SmulVec

section Normed

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Elementary Schwartz-vector tensor `ψ ⊗ k = (x ↦ ψ x • k)` in `𝓢(E, K)`. -/
noncomputable def smulVec (ψ : 𝓢(E, ℂ)) (k : K) : 𝓢(E, K) :=
  ψ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ k)

/-- Pointwise evaluation of `SchwartzMap.smulVec`. -/
@[simp, grind =]
theorem smulVec_apply (ψ : 𝓢(E, ℂ)) (k : K) (x : E) : smulVec ψ k x = ψ x • k := rfl

/-- Postcomposition of an elementary tensor `smulVec ψ k` with a continuous linear map `L`. -/
@[simp, grind =]
theorem postcompCLM_smulVec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : K →L[ℂ] G) (ψ : 𝓢(E, ℂ)) (k : K) :
    (smulVec ψ k).postcompCLM L = smulVec ψ (L k) := by ext x; simp

/-- Postcomposition of `smulVec ψ k` with a complex linear functional `L : K →L[ℂ] ℂ`. -/
theorem postcompCLM_smulVec_complex (L : K →L[ℂ] ℂ) (ψ : 𝓢(E, ℂ)) (k : K) :
    (smulVec ψ k).postcompCLM L = L k • ψ := by ext x; simp [mul_comm]

/-- Exact seminorm upper bound for an elementary tensor `smulVec ψ v`. -/
theorem seminorm_smulVec_le (ψ : 𝓢(E, ℂ)) (v : K) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m (smulVec ψ v) ≤ SchwartzMap.seminorm ℂ k m ψ * ‖v‖ := by
  refine (smulVec ψ v).seminorm_le_bound ℂ k m (by positivity) fun x ↦ ?_
  let L : ℂ →L[ℝ] K := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  have hcomp : ⇑(smulVec ψ v) = L ∘ ⇑ψ := funext fun _ ↦ rfl
  rw [hcomp, L.iteratedFDeriv_comp_left (ψ.smooth ⊤).contDiffAt (mod_cast le_top)]
  calc ‖x‖ ^ k * ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ m ψ x)‖
      ≤ ‖x‖ ^ k * (‖L‖ * ‖iteratedFDeriv ℝ m ψ x‖) := by
        gcongr; exact L.norm_compContinuousMultilinearMap_le _
    _ = (‖x‖ ^ k * ‖iteratedFDeriv ℝ m ψ x‖) * ‖v‖ := by
        rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
        ring
    _ ≤ SchwartzMap.seminorm ℂ k m ψ * ‖v‖ := by gcongr; exact ψ.le_seminorm ℂ k m x

/-- Elementary Schwartz-vector tensor `k ↦ smulVec ψ k` bundled as a continuous `ℂ`-linear map
`K →L[ℂ] 𝓢(E, K)`. -/
noncomputable def smulVecCLM (ψ : 𝓢(E, ℂ)) : K →L[ℂ] 𝓢(E, K) :=
  ContinuousLinearMap.mk
    { toFun := smulVec ψ
      map_add' := fun _ _ ↦ by ext x; simp [smul_add]
      map_smul' := fun c k ↦ by ext x; simp [smul_comm (ψ x) c] }
    (WithSeminorms.continuous_of_isBounded (norm_withSeminorms ℂ K)
      (schwartz_withSeminorms ℂ E K) _ fun ⟨k, m⟩ ↦
      ⟨{()}, (⟨SchwartzMap.seminorm ℂ k m ψ, apply_nonneg _ _⟩ : ℝ≥0),
        Seminorm.le_def.2 fun v ↦ by
          rw [Finset.sup_singleton, Seminorm.comp_apply]
          exact seminorm_smulVec_le ψ v k m⟩)

/-- Evaluation formula for `SchwartzMap.smulVecCLM`. -/
@[simp, grind =]
theorem smulVecCLM_apply (ψ : 𝓢(E, ℂ)) (k : K) : smulVecCLM ψ k = smulVec ψ k := rfl

/-- Elementary Schwartz-vector tensor `ψ ↦ smulVec ψ k` bundled as a continuous `ℂ`-linear map
`𝓢(E, ℂ) →L[ℂ] 𝓢(E, K)`. -/
noncomputable def smulVecLeftCLM (k : K) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, K) :=
  postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ k)

/-- Evaluation formula for `SchwartzMap.smulVecLeftCLM`. -/
@[simp, grind =]
theorem smulVecLeftCLM_apply (k : K) (ψ : 𝓢(E, ℂ)) : smulVecLeftCLM k ψ = smulVec ψ k := rfl

end Normed

section LpFactorization

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- The `L²(μ)` norm of an elementary tensor `smulVec ψ v` factors as `‖ψ.toLp 2 μ‖ * ‖v‖`,
for any complex normed space `K` without separability assumptions. -/
@[simp, grind =]
theorem norm_toLp_smulVec [NormedAddCommGroup K] [NormedSpace ℂ K]
    (ψ : 𝓢(E, ℂ)) (v : K) {μ : Measure E} [μ.HasTemperateGrowth] :
    ‖(smulVec ψ v).toLp 2 μ‖ = ‖ψ.toLp 2 μ‖ * ‖v‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num),
    SchwartzMap.norm_toLp' (by norm_num) (by norm_num), h2]
  have hfun : (fun x : E ↦ ‖smulVec ψ v x‖ ^ (2 : ℝ)) =
      fun x : E ↦ ‖ψ x‖ ^ (2 : ℝ) * ‖v‖ ^ (2 : ℝ) := by
    funext x
    simp only [smulVec_apply, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hfun, integral_mul_const,
    Real.mul_rpow (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ← Real.rpow_mul (norm_nonneg v)]
  norm_num

/-- The `L²(μ)` inner product of two elementary tensors factors as the product of the scalar
`L²(μ)` inner product and the inner product on `K`. -/
@[simp, grind =]
theorem inner_toLp_smulVec [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (φ ψ : 𝓢(E, ℂ)) (w v : K) {μ : Measure E} [μ.HasTemperateGrowth] :
    ⟪(smulVec φ w).toLp 2 μ, (smulVec ψ v).toLp 2 μ⟫_ℂ =
      ⟪φ.toLp 2 μ, ψ.toLp 2 μ⟫_ℂ * ⟪w, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, ⟪((smulVec φ w).toLp 2 μ) x, ((smulVec ψ v).toLp 2 μ) x⟫_ℂ ∂μ =
      ∫ x, ⟪φ x, ψ x⟫_ℂ * ⟪w, v⟫_ℂ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(smulVec φ w).coeFn_toLp 2 μ, (smulVec ψ v).coeFn_toLp 2 μ] with x hφ hψ
    rw [hφ, hψ, smulVec_apply, smulVec_apply, inner_smul_left, inner_smul_right,
      RCLike.inner_apply', starRingEnd_apply]
    ring
  have h2 : ∫ x, ⟪(φ.toLp 2 μ) x, (ψ.toLp 2 μ) x⟫_ℂ ∂μ = ∫ x, ⟪φ x, ψ x⟫_ℂ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 μ, ψ.coeFn_toLp 2 μ] with x hφ hψ
    rw [hφ, hψ]
  rw [h1, integral_mul_const, h2]

end LpFactorization

end SmulVec

/-! ### 4. Vector-valued Hermite expansion and Bochner integral commutation -/

section HermiteVec

section Coeff

/-- The `α`-th multidimensional vector-valued Hermite coefficient functional on
`𝓢(EuclideanSpace ℝ (Fin d), K)`, given by `f ↦ ∫ x, hermitePiSchwartz d α x • f x`. -/
noncomputable def hermiteVecCoeffCLM (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] (α : Fin d → ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] K :=
  (SchwartzMap.integralCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
    (SchwartzMap.bilinLeftCLM
      (ContinuousLinearMap.lsmul ℂ ℂ (E := K)).flip
      (hermitePiSchwartz d α).hasTemperateGrowth)

/-- Evaluation formula for `SchwartzMap.hermiteVecCoeffCLM`. -/
@[simp, grind =]
theorem hermiteVecCoeffCLM_apply (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    hermiteVecCoeffCLM d K α f =
      ∫ x : EuclideanSpace ℝ (Fin d), hermitePiSchwartz d α x • f x := by
  simp [hermiteVecCoeffCLM, SchwartzMap.integralCLM_apply, SchwartzMap.bilinLeftCLM_apply]

/-- For scalar target `K = ℂ`, `hermiteVecCoeffCLM` agrees with `hermiteCoeffCLM`. -/
theorem hermiteVecCoeffCLM_complex (d : ℕ) (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hermiteVecCoeffCLM d ℂ α f = hermiteCoeffCLM d α f := by
  simp [hermiteVecCoeffCLM_apply, hermiteCoeffCLM_apply]

private theorem seminorm_postcompCLM_le {E' K' G' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup K'] [NormedSpace ℂ K']
    [NormedAddCommGroup G'] [NormedSpace ℂ G']
    (L : K' →L[ℂ] G') (f : 𝓢(E', K')) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m (f.postcompCLM L) ≤ ‖L‖ * SchwartzMap.seminorm ℂ k m f := by
  refine (f.postcompCLM L).seminorm_le_bound ℂ k m (by positivity) fun x ↦ ?_
  have hcomp : ⇑(f.postcompCLM L) = (L.restrictScalars ℝ) ∘ ⇑f := funext fun y ↦ rfl
  rw [hcomp,
    (L.restrictScalars ℝ).iteratedFDeriv_comp_left (f.smooth ⊤).contDiffAt (mod_cast le_top)]
  calc ‖x‖ ^ k *
        ‖(L.restrictScalars ℝ).compContinuousMultilinearMap (iteratedFDeriv ℝ m f x)‖
      ≤ ‖x‖ ^ k * (‖L‖ * ‖iteratedFDeriv ℝ m f x‖) := by
        gcongr
        simpa [ContinuousLinearMap.norm_restrictScalars] using
          (L.restrictScalars ℝ).norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ m f x)
    _ = ‖L‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖) := by ring
    _ ≤ ‖L‖ * SchwartzMap.seminorm ℂ k m f := by gcongr; exact f.le_seminorm ℂ k m x

end Coeff

section CompleteCoeff

/-- Evaluation of `hermiteVecCoeffCLM` on an elementary tensor `smulVec ψ k`. -/
@[grind =]
theorem hermiteVecCoeffCLM_smulVec (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    (α : Fin d → ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : K) :
    hermiteVecCoeffCLM d K α (smulVec ψ k) = hermiteCoeffCLM d α ψ • k := by
  rw [hermiteVecCoeffCLM_apply, hermiteCoeffCLM_apply]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ hermitePiSchwartz d α x • smulVec ψ k x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (hermitePiSchwartz d α x * ψ x) • k := by
    funext x; simp [smulVec_apply, smul_smul]
  rw [hfun, integral_smul_const]

private theorem dual_hermiteVecCoeffCLM {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    (α : Fin d → ℕ) (L : K →L[ℂ] ℂ) (f : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    L (hermiteVecCoeffCLM d K α f) = hermiteCoeffCLM d α (f.postcompCLM L) := by
  rw [hermiteVecCoeffCLM_apply, hermiteCoeffCLM_apply]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ hermitePiSchwartz d α x • f x) :=
    (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ (E := K)).flip
      (hermitePiSchwartz d α).hasTemperateGrowth f).integrable
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [map_smul, smul_eq_mul]

/-- Rapid decay of vector-valued Hermite coefficients, uniformly controlled by a finite supremum of
Schwartz seminorms of `f : 𝓢(EuclideanSpace ℝ (Fin d), K)`. -/
theorem exists_pow_mul_norm_hermiteVecCoeffCLM_le (d N : ℕ) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), K)) (α : Fin d → ℕ),
        (1 + ∑ i : Fin d, (α i : ℝ)) ^ N * ‖hermiteVecCoeffCLM d K α f‖ ≤
          C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) f := by
  obtain ⟨s, C, hC, hbound⟩ := exists_pow_mul_norm_hermiteCoeffCLM_le d N
  refine ⟨s, C, hC, fun f α ↦ ?_⟩
  obtain ⟨L, hLnorm, hLval⟩ := exists_dual_vector'' ℂ (hermiteVecCoeffCLM d K α f)
  have hnorm : ‖hermiteVecCoeffCLM d K α f‖ = ‖L (hermiteVecCoeffCLM d K α f)‖ := by
    simp only [hLval, RCLike.norm_ofReal, abs_norm]
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) (f.postcompCLM L) ≤
      (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) f :=
    Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦ by
      have h1 := seminorm_postcompCLM_le L f p.1 p.2
      have h2 : ‖L‖ * SchwartzMap.seminorm ℂ p.1 p.2 f ≤ SchwartzMap.seminorm ℂ p.1 p.2 f :=
        mul_le_of_le_one_left (apply_nonneg _ _) hLnorm
      exact h1.trans (h2.trans (Seminorm.le_def.1
        (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K) hp) f))
  calc (1 + ∑ i : Fin d, (α i : ℝ)) ^ N * ‖hermiteVecCoeffCLM d K α f‖
      = (1 + ∑ i : Fin d, (α i : ℝ)) ^ N * ‖hermiteCoeffCLM d α (f.postcompCLM L)‖ := by
        rw [hnorm, dual_hermiteVecCoeffCLM]
    _ ≤ C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
          (f.postcompCLM L) := hbound (f.postcompCLM L) α
    _ ≤ C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) f :=
        mul_le_mul_of_nonneg_left hsup hC

/-- **Unconditional vector-valued Hermite expansion in Schwartz space**: every `f ∈ 𝓢(ℝ^d, K)`
into a complex Banach space `K` equals the unconditionally convergent series
`∑' α, smulVec (hermitePiSchwartz d α) (hermiteVecCoeffCLM d K α f)` in `𝓢(ℝ^d, K)`. -/
theorem hasSum_hermite_expansion_vec {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    HasSum (fun α : Fin d → ℕ ↦
      smulVec (hermitePiSchwartz d α) (hermiteVecCoeffCLM d K α f)) f := by
  obtain ⟨g, hg⟩ : Summable fun α : Fin d → ℕ ↦
      smulVec (hermitePiSchwartz d α) (hermiteVecCoeffCLM d K α f) := by
    refine WithSeminorms.summable_of_summable_seminorm
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) K) fun ⟨k, m⟩ ↦ ?_
    obtain ⟨C₁, hC₁, N₁, h1⟩ := exists_seminorm_hermitePiSchwartz_le d k m
    obtain ⟨s, C₂, hC₂, h2⟩ := exists_pow_mul_norm_hermiteVecCoeffCLM_le d (N₁ + 2 * d) K
    set Q : ℝ := C₂ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) f
    refine ((summable_inv_one_add_sum_pow d).mul_left (C₁ * Q)).of_nonneg_of_le
      (fun _ ↦ apply_nonneg _ _) fun α ↦ ?_
    set W : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)
    have hWpos : 0 < W := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
    have hc : ‖hermiteVecCoeffCLM d K α f‖ ≤ Q * (W ^ (N₁ + 2 * d))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos _), mul_comm]; exact h2 f α
    calc SchwartzMap.seminorm ℂ k m
          (smulVec (hermitePiSchwartz d α) (hermiteVecCoeffCLM d K α f))
        ≤ SchwartzMap.seminorm ℂ k m (hermitePiSchwartz d α) *
            ‖hermiteVecCoeffCLM d K α f‖ := seminorm_smulVec_le _ _ k m
      _ ≤ (C₁ * W ^ N₁) * (Q * (W ^ (N₁ + 2 * d))⁻¹) :=
          mul_le_mul (h1 α) hc (norm_nonneg _) (by positivity)
      _ = (C₁ * Q) * (W ^ (2 * d))⁻¹ := by
          rw [pow_add, mul_inv]; have hWN : W ^ N₁ ≠ 0 := (pow_pos hWpos N₁).ne'; field_simp [hWN]
  have heq : g = f := by
    ext x; rw [← sub_eq_zero]
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun L ↦ ?_
    have h1 : HasSum (fun α ↦ hermiteCoeffCLM d α (f.postcompCLM L) • hermitePiSchwartz d α)
        (g.postcompCLM L) :=
      ((ContinuousLinearMap.hasSum (postcompCLM (𝕜 := ℂ) L) hg)).congr_fun fun α ↦
        ((postcompCLM_smulVec_complex L _ _).trans (by rw [dual_hermiteVecCoeffCLM])).symm
    have h2 : HasSum (fun α ↦ hermiteCoeffCLM d α (f.postcompCLM L) • hermitePiSchwartz d α)
        (f.postcompCLM L) := hasSum_hermite_expansion (f.postcompCLM L)
    simpa [postcompCLM_apply, map_sub, sub_eq_zero] using DFunLike.congr_fun (h1.unique h2) x
  exact heq ▸ hg

end CompleteCoeff

section IntegralCommutation

private theorem exists_finset_hermitePiSchwartz_le {d : ℕ} (s : Finset (ℕ × ℕ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ α : Fin d → ℕ,
      (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) (hermitePiSchwartz d α) ≤
        C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N := by
  choose Cp hCp Np hpp using fun p : ℕ × ℕ ↦ exists_seminorm_hermitePiSchwartz_le d p.1 p.2
  let C : ℝ := ∑ p ∈ s, Cp p
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun p _ ↦ (hCp p).le
  refine ⟨C, s.sup Np, hC0, fun α ↦ Seminorm.finset_sup_apply_le (mul_nonneg hC0 (by positivity))
    fun p hp ↦ ?_⟩
  have hW1 : 1 ≤ 1 + ∑ i : Fin d, (α i : ℝ) := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  exact (hpp p α).trans <| (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp)) (hCp p).le).trans <|
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)

private theorem integrable_finsetSup_seminorm {d : ℕ} {K Z : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [MeasurableSpace Z] {μ : Measure Z}
    (g : Z → 𝓢(EuclideanSpace ℝ (Fin d), K))
    (hsem : ∀ k m : ℕ, Integrable (fun z ↦ SchwartzMap.seminorm ℂ k m (g z)) μ)
    (s : Finset (ℕ × ℕ)) :
    ∃ S : Z → ℝ, (∀ z, 0 ≤ S z) ∧ Integrable S μ ∧
      ∀ z, (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K)) (g z) ≤ S z :=
  ⟨fun z ↦ ∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 (g z),
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _,
    integrable_finsetSum s fun p _ ↦ hsem p.1 p.2, fun _ ↦
      Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
        fun _ hp ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hp⟩

/-- **Bochner integral commutation for continuous linear maps on vector-valued Schwartz space**:
if `g : Z → 𝓢(ℝ^d, K)` has integrable Schwartz seminorms, `L ∘ g` and each Hermite coefficient
`hermiteVecCoeffCLM d K α ∘ g` are a.e. strongly measurable, and `∫ z, c_α(g z) ∂μ = c_α(K₀)`,
then `∫ z, L (g z) ∂μ = L K₀`. -/
theorem integral_clm_vec_eq_of_seminorm_integrable
    {d : ℕ} {K G Z : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [MeasurableSpace Z]
    {μ : Measure Z} (L : 𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] G)
    (g : Z → 𝓢(EuclideanSpace ℝ (Fin d), K)) (K₀ : 𝓢(EuclideanSpace ℝ (Fin d), K))
    (hsem : ∀ k m : ℕ, Integrable (fun z ↦ SchwartzMap.seminorm ℂ k m (g z)) μ)
    (hLg : AEStronglyMeasurable (fun z ↦ L (g z)) μ)
    (hcoeff_meas : ∀ α : Fin d → ℕ, AEStronglyMeasurable (fun z ↦ hermiteVecCoeffCLM d K α (g z)) μ)
    (hcoeff_eq : ∀ α : Fin d → ℕ,
      ∫ z, hermiteVecCoeffCLM d K α (g z) ∂μ = hermiteVecCoeffCLM d K α K₀) :
    ∫ z, L (g z) ∂μ = L K₀ := by
  obtain ⟨s₀, C₀, -, hLbound⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) K)
    ((normSeminorm ℂ G).comp L.toLinearMap) (continuous_norm.comp L.continuous)
  obtain ⟨S₀, _, hS₀_int, hS₀_ge⟩ := integrable_finsetSup_seminorm g hsem s₀
  have hLg_int : Integrable (fun z ↦ L (g z)) μ :=
    (hS₀_int.const_mul (C₀ : ℝ)).mono' hLg (.of_forall fun z ↦
      (hLbound (g z)).trans (mul_le_mul_of_nonneg_left (hS₀_ge z) C₀.coe_nonneg))
  obtain ⟨C₁, N₁, hC₁, hherm⟩ := exists_finset_hermitePiSchwartz_le (d := d) s₀
  obtain ⟨s₁, C₂, hC₂, hdecay⟩ := exists_pow_mul_norm_hermiteVecCoeffCLM_le d (N₁ + 2 * d) K
  obtain ⟨S₁, hS₁_nonneg, hS₁_int, hS₁_ge⟩ := integrable_finsetSup_seminorm g hsem s₁
  let T : (Fin d → ℕ) → K →L[ℂ] G := fun α ↦ L.comp (smulVecCLM (hermitePiSchwartz d α))
  let F : (Fin d → ℕ) → Z → G := fun α z ↦ T α (hermiteVecCoeffCLM d K α (g z))
  let W : (Fin d → ℕ) → ℝ := fun α ↦ 1 + ∑ i : Fin d, (α i : ℝ)
  have hWpos : ∀ α, 0 < W α := fun α ↦ by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  have hT_bound : ∀ (α : Fin d → ℕ) (v : K), ‖T α v‖ ≤ (C₀ : ℝ) * C₁ * W α ^ N₁ * ‖v‖ := by
    intro α v
    have hsmul : (s₀.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) K))
        (smulVec (hermitePiSchwartz d α) v) ≤ C₁ * W α ^ N₁ * ‖v‖ :=
      (Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦
        (seminorm_smulVec_le _ v p.1 p.2).trans (mul_le_mul_of_nonneg_right (Seminorm.le_def.1
          (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) hp)
          (hermitePiSchwartz d α)) (norm_nonneg v))).trans
        (mul_le_mul_of_nonneg_right (hherm α) (norm_nonneg v))
    exact (hLbound _).trans <| (mul_le_mul_of_nonneg_left hsmul C₀.coe_nonneg).trans_eq (by ring)
  have hF_bound : ∀ (α : Fin d → ℕ) (z : Z),
      ‖F α z‖ ≤ ((C₀ : ℝ) * C₁ * C₂ * (W α ^ (2 * d))⁻¹) * S₁ z := fun α z ↦ by
    have hcoeff : ‖hermiteVecCoeffCLM d K α (g z)‖ ≤ C₂ * S₁ z * (W α ^ (N₁ + 2 * d))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hWpos α) _), mul_comm]
      exact (hdecay (g z) α).trans (mul_le_mul_of_nonneg_left (hS₁_ge z) hC₂)
    calc ‖F α z‖ ≤ (C₀ : ℝ) * C₁ * W α ^ N₁ * ‖hermiteVecCoeffCLM d K α (g z)‖ := hT_bound α _
      _ ≤ (C₀ : ℝ) * C₁ * W α ^ N₁ * (C₂ * S₁ z * (W α ^ (N₁ + 2 * d))⁻¹) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = ((C₀ : ℝ) * C₁ * C₂ * (W α ^ (2 * d))⁻¹) * S₁ z := by
          rw [pow_add, mul_inv]; have hWN : W α ^ N₁ ≠ 0 := (pow_pos (hWpos α) N₁).ne'
          field_simp [hWN]
  have hcoeff_int : ∀ α : Fin d → ℕ,
      Integrable (fun z ↦ hermiteVecCoeffCLM d K α (g z)) μ := fun α ↦ by
    obtain ⟨s₂, C₃, hC₃, hdec0⟩ := exists_pow_mul_norm_hermiteVecCoeffCLM_le d 0 K
    obtain ⟨S₂, _, hS₂_int, hS₂_ge⟩ := integrable_finsetSup_seminorm g hsem s₂
    exact (hS₂_int.const_mul C₃).mono' (hcoeff_meas α) (.of_forall fun z ↦ by
      simpa using (hdec0 (g z) α).trans (mul_le_mul_of_nonneg_left (hS₂_ge z) hC₃))
  have hF_int : ∀ α : Fin d → ℕ, Integrable (F α) μ := fun α ↦
    (hS₁_int.const_mul _).mono' ((T α).continuous.comp_aestronglyMeasurable (hcoeff_meas α))
      (.of_forall fun z ↦ hF_bound α z)
  let M : ℝ := (C₀ : ℝ) * C₁ * C₂ * ∑' α : Fin d → ℕ, (W α ^ (2 * d))⁻¹
  have hpartial_bound : ∀ (s : Finset (Fin d → ℕ)) (z : Z),
      ‖L (g z) - ∑ α ∈ s, F α z‖ ≤ ‖L (g z)‖ + M * S₁ z := fun s z ↦ by
    have hsum_bd : ‖∑ α ∈ s, F α z‖ ≤ M * S₁ z := (norm_sum_le _ _).trans <| by
      calc ∑ α ∈ s, ‖F α z‖
          ≤ ∑ α ∈ s, ((C₀ : ℝ) * C₁ * C₂ * (W α ^ (2 * d))⁻¹) * S₁ z :=
            Finset.sum_le_sum fun α _ ↦ hF_bound α z
        _ = ((C₀ : ℝ) * C₁ * C₂ * ∑ α ∈ s, (W α ^ (2 * d))⁻¹) * S₁ z := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ M * S₁ z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((summable_inv_one_add_sum_pow d).sum_le_tsum s fun _ _ ↦ by positivity)
            (by positivity)) (hS₁_nonneg z)
    calc ‖L (g z) - ∑ α ∈ s, F α z‖ ≤ ‖L (g z)‖ + ‖∑ α ∈ s, F α z‖ := norm_sub_le _ _
      _ ≤ ‖L (g z)‖ + M * S₁ z := by gcongr
  have h_diff_tendsto : Tendsto (fun s : Finset (Fin d → ℕ) ↦
      ∫ z, ‖L (g z) - ∑ α ∈ s, F α z‖ ∂μ) atTop (𝓝 0) := by
    have hlim : ∀ z : Z, Tendsto (fun s : Finset (Fin d → ℕ) ↦ ‖L (g z) - ∑ α ∈ s, F α z‖)
        atTop (𝓝 0) := fun z ↦ by
      have hhas : HasSum (fun α ↦ F α z) (L (g z)) :=
        (L.hasSum (hasSum_hermite_expansion_vec (g z))).congr_fun fun _ ↦ rfl
      simpa [norm_sub_rev] using ((tendsto_const_nhds (x := L (g z))).sub hhas).norm
    simpa using tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖L (g z)‖ + M * S₁ z)
      (.of_forall fun s ↦ (hLg_int.aestronglyMeasurable.sub
        (Finset.aestronglyMeasurable_fun_sum s fun α _ ↦
          (hF_int α).aestronglyMeasurable)).norm)
      (.of_forall fun s ↦ .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpartial_bound s z)
      (hLg_int.norm.add (hS₁_int.const_mul M)) (.of_forall hlim)
  have h_sum_tendsto : Tendsto (fun s : Finset (Fin d → ℕ) ↦
      ‖∫ z, L (g z) ∂μ - ∑ α ∈ s, ∫ z, F α z ∂μ‖) atTop (𝓝 ‖∫ z, L (g z) ∂μ - L K₀‖) := by
    have hhasK : HasSum (fun α ↦ ∫ z, F α z ∂μ) (L K₀) :=
      (L.hasSum (hasSum_hermite_expansion_vec K₀)).congr_fun fun α ↦ by
        change ∫ z, F α z ∂μ = T α (hermiteVecCoeffCLM d K α K₀)
        rw [← hcoeff_eq α, ← (T α).integral_comp_comm (hcoeff_int α)]
    exact ((tendsto_const_nhds (x := ∫ z, L (g z) ∂μ)).sub hhasK).norm
  have hle0 : ‖∫ z, L (g z) ∂μ - L K₀‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto h_sum_tendsto h_diff_tendsto (.of_forall fun s ↦ ?_)
    dsimp only
    rw [← integral_finsetSum s fun α _ ↦ hF_int α,
      ← integral_sub hLg_int (integrable_finsetSum s fun α _ ↦ hF_int α)]
    exact norm_integral_le_integral_norm _
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Scalar corollary of `integral_clm_vec_eq_of_seminorm_integrable` for `K = ℂ`. -/
theorem integral_clm_eq_of_seminorm_integrable
    {d : ℕ} {G Z : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [MeasurableSpace Z] {μ : Measure Z}
    (L : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] G)
    (g : Z → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (K₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hsem : ∀ k m : ℕ, Integrable (fun z ↦ SchwartzMap.seminorm ℂ k m (g z)) μ)
    (hLg : AEStronglyMeasurable (fun z ↦ L (g z)) μ)
    (hcoeff_meas : ∀ α : Fin d → ℕ, AEStronglyMeasurable (fun z ↦ hermiteCoeffCLM d α (g z)) μ)
    (hcoeff_eq : ∀ α : Fin d → ℕ, ∫ z, hermiteCoeffCLM d α (g z) ∂μ = hermiteCoeffCLM d α K₀) :
    ∫ z, L (g z) ∂μ = L K₀ :=
  integral_clm_vec_eq_of_seminorm_integrable L g K₀ hsem hLg
    (fun α ↦ by simpa only [hermiteVecCoeffCLM_complex] using hcoeff_meas α)
    (fun α ↦ by simpa only [hermiteVecCoeffCLM_complex] using hcoeff_eq α)

end IntegralCommutation

/-! ### 4c. `L²` density of Schwartz functions and elementary Hermite tensors -/

section Density

/-- The complex submodule of `L²(ℝ^d; K)` consisting of Schwartz functions embedded via
`SchwartzMap.toLpCLM`. -/
noncomputable def schwartzSubmodule (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] :
    Submodule ℂ (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.range
    (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toLinearMap

/-- Membership in `SchwartzMap.schwartzSubmodule d K` characterizes `L²` vectors represented by a
Schwartz function. -/
@[simp, grind =]
theorem mem_schwartzSubmodule_iff {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (u : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    u ∈ schwartzSubmodule d K ↔ ∃ f : 𝓢(EuclideanSpace ℝ (Fin d), K), f.toLp 2 volume = u :=
  Iff.rfl

/-- The Schwartz submodule `schwartzSubmodule d K` is norm-dense in `Lp K 2 volume` for every
complex normed space `K` without separability assumptions. -/
theorem dense_schwartzSubmodule (d : ℕ) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] :
    Dense (schwartzSubmodule d K :
      Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  have hrange : (schwartzSubmodule d K :
      Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) =
      Set.range (SchwartzMap.toLpCLM ℝ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    ext u; simp [schwartzSubmodule]
  rw [hrange]
  exact SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := K)
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top

/-- The complex linear span of elementary Hermite tensors
`(smulVec (hermitePiSchwartz d α) k).toLp 2` is norm-dense in `Lp K 2 volume` for every complex
Banach space `K`. -/
theorem dense_hermiteSpan_lp (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K] :
    Dense (Submodule.span ℂ
      (Set.range fun p : (Fin d → ℕ) × K ↦
        (smulVec (hermitePiSchwartz d p.1) p.2).toLp 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let S : Submodule ℂ (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    Submodule.span ℂ (Set.range fun p : (Fin d → ℕ) × K ↦
      (smulVec (hermitePiSchwartz d p.1) p.2).toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hsub : (schwartzSubmodule d K :
      Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) ⊆ closure (S : Set _) := by
    rintro _ ⟨f, rfl⟩
    have hhas : HasSum (fun α : Fin d → ℕ ↦
        (smulVec (hermitePiSchwartz d α) (hermiteVecCoeffCLM d K α f)).toLp 2 volume)
        (f.toLp 2 volume) :=
      (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).hasSum
        (hasSum_hermite_expansion_vec f)
    refine mem_closure_of_tendsto hhas (.of_forall fun s ↦ Submodule.sum_mem S fun α _ ↦ ?_)
    exact Submodule.subset_span ⟨(α, hermiteVecCoeffCLM d K α f), rfl⟩
  intro u
  exact closure_minimal hsub isClosed_closure (dense_schwartzSubmodule d K u)

end Density

end HermiteVec

end SchwartzMap

/-! ### 5. Polynomial-growth tempered distributions -/

namespace TemperedDistribution

section PolyBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A function `f : E → F` between normed spaces has polynomial growth (`HasPolyBound f`) if
there exist `k : ℕ` and `C ≥ 0` such that `‖f x‖ ≤ C * (1 + ‖x‖) ^ k` for all `x`. -/
def HasPolyBound (f : E → F) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k

/-- Definitional equivalence for `TemperedDistribution.HasPolyBound`. -/
theorem hasPolyBound_def (f : E → F) :
    HasPolyBound f ↔ ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k :=
  Iff.rfl

/-- Every uniformly bounded function has polynomial growth. -/
theorem HasPolyBound.of_bound {f : E → F} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : HasPolyBound f :=
  ⟨0, max C 0, le_max_right _ _, fun x ↦ by simpa using (hC x).trans (le_max_left C 0)⟩

/-- Constant functions have polynomial growth. -/
theorem HasPolyBound.const (c : F) : HasPolyBound (fun _ : E ↦ c) :=
  HasPolyBound.of_bound fun _ ↦ le_rfl

/-- The zero function has polynomial growth. -/
theorem HasPolyBound.zero : HasPolyBound (0 : E → F) := HasPolyBound.const 0

/-- Polynomial growth is closed under pointwise negation. -/
theorem HasPolyBound.neg {f : E → F} (hf : HasPolyBound f) : HasPolyBound (-f) :=
  let ⟨k, C, hC, h⟩ := hf
  ⟨k, C, hC, fun x ↦ by simpa only [Pi.neg_apply, norm_neg] using h x⟩

/-- Polynomial growth is closed under pointwise addition. -/
theorem HasPolyBound.add {f g : E → F} (hf : HasPolyBound f) (hg : HasPolyBound g) :
    HasPolyBound (f + g) := by
  obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf; obtain ⟨k₂, C₂, hC₂, h₂⟩ := hg
  refine ⟨max k₁ k₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  have hx1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖x‖) ^ k₁ + C₂ * (1 + ‖x‖) ^ k₂ := add_le_add (h₁ x) (h₂ x)
    _ ≤ C₁ * (1 + ‖x‖) ^ max k₁ k₂ + C₂ * (1 + ‖x‖) ^ max k₁ k₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (le_max_left _ _)) hC₁)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (le_max_right _ _)) hC₂)
    _ = (C₁ + C₂) * (1 + ‖x‖) ^ max k₁ k₂ := by ring

/-- Polynomial growth is closed under pointwise subtraction. -/
theorem HasPolyBound.sub {f g : E → F} (hf : HasPolyBound f) (hg : HasPolyBound g) :
    HasPolyBound (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Polynomial growth is closed under constant scalar multiplication. -/
theorem HasPolyBound.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    (c : 𝕜) {f : E → F} (hf : HasPolyBound f) : HasPolyBound (c • f) :=
  let ⟨k, C, hC, h⟩ := hf
  ⟨k, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x ↦ by
    simpa [norm_smul, mul_assoc] using mul_le_mul_of_nonneg_left (h x) (norm_nonneg c)⟩

/-- Polynomial growth is closed under pointwise scalar multiplication by a polynomially bounded
scalar function. -/
theorem HasPolyBound.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    {φ : E → 𝕜} {f : E → F} (hφ : HasPolyBound φ) (hf : HasPolyBound f) :
    HasPolyBound (φ • f) := by
  obtain ⟨k₁, C₁, hC₁, h₁⟩ := hφ; obtain ⟨k₂, C₂, hC₂, h₂⟩ := hf
  refine ⟨k₁ + k₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  calc ‖φ x • f x‖ = ‖φ x‖ * ‖f x‖ := norm_smul _ _
    _ ≤ (C₁ * (1 + ‖x‖) ^ k₁) * (C₂ * (1 + ‖x‖) ^ k₂) :=
        mul_le_mul (h₁ x) (h₂ x) (norm_nonneg _) (mul_nonneg hC₁ (by positivity))
    _ = (C₁ * C₂) * (1 + ‖x‖) ^ (k₁ + k₂) := by rw [pow_add]; ring

private theorem norm_le_norm_zero_add_mul_of_fderiv_le [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (x : E) :
    ‖f x‖ ≤ ‖f 0‖ + M * ‖x‖ := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z)
    (fun z _ ↦ hM z) (mem_univ 0) (mem_univ x)
  rw [sub_zero] at hmvt
  calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ M * ‖x‖ + ‖f 0‖ := by gcongr
    _ = ‖f 0‖ + M * ‖x‖ := add_comm _ _

/-- A differentiable function with globally bounded Fréchet derivative grows at most linearly,
hence satisfies `HasPolyBound`. -/
theorem HasPolyBound.of_fderiv_bound [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    HasPolyBound f := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨1, ‖f 0‖ + M, by positivity, fun x ↦ ?_⟩
  calc ‖f x‖ ≤ ‖f 0‖ + M * ‖x‖ := norm_le_norm_zero_add_mul_of_fderiv_le hf hM x
    _ ≤ (‖f 0‖ + M) * (1 + ‖x‖) ^ 1 := by
        rw [pow_one]; nlinarith [norm_nonneg (f 0), norm_nonneg x]

/-- For a `C²` function with globally bounded second derivative, its Fréchet derivative `fderiv ℝ f`
has polynomial (linear) growth. -/
theorem HasPolyBound.fderiv_of_contDiff_two_bound [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) :
    HasPolyBound (fderiv ℝ f) :=
  HasPolyBound.of_fderiv_bound
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    fun x ↦ by simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using hM x

/-- A `C²` function with globally bounded second derivative grows at most quadratically, hence
satisfies `HasPolyBound`. -/
theorem HasPolyBound.of_contDiff_two_bound [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) :
    HasPolyBound f := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfderiv_bd : ∀ z : E, ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f 0‖ + M * ‖z‖ :=
    norm_le_norm_zero_add_mul_of_fderiv_le hd1 fun w ↦ by
      simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using hM w
  refine ⟨2, ‖f 0‖ + ‖fderiv ℝ f 0‖ + M, by positivity, fun x ↦ ?_⟩
  have hmvt := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (C := ‖fderiv ℝ f 0‖ + M * ‖x‖) (fun z _ ↦ hf.differentiable (by norm_num) z)
    (fun z hz ↦ (hfderiv_bd z).trans <| by
      have hzx : ‖z‖ ≤ ‖x‖ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      gcongr)
    (Metric.mem_closedBall_self (norm_nonneg x))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  rw [sub_zero] at hmvt
  have hfx : ‖f x‖ ≤ ‖f 0‖ + ‖fderiv ℝ f 0‖ * ‖x‖ + M * ‖x‖ ^ 2 := by
    calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ f 0‖ + M * ‖x‖) * ‖x‖ + ‖f 0‖ := by gcongr
      _ = ‖f 0‖ + ‖fderiv ℝ f 0‖ * ‖x‖ + M * ‖x‖ ^ 2 := by ring
  have h1 : 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have hx1 : ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have hx2 : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  calc ‖f x‖ ≤ ‖f 0‖ * (1 + ‖x‖) ^ 2 + ‖fderiv ℝ f 0‖ * (1 + ‖x‖) ^ 2 + M * (1 + ‖x‖) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (f 0)),
          mul_le_mul_of_nonneg_left hx1 (norm_nonneg (fderiv ℝ f 0)),
          mul_le_mul_of_nonneg_left hx2 hM0]
    _ = (‖f 0‖ + ‖fderiv ℝ f 0‖ + M) * (1 + ‖x‖) ^ 2 := by ring

end PolyBound

section OfPolyBound

private theorem norm_smul_le_of_poly_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {k n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) (g : 𝓢(E, ℂ)) (x : E) :
    ‖g x • f x‖ ≤
      (C * 2 ^ (k + n) * ((Finset.Iic (k + n, 0)).sup (schwartzSeminormFamily ℂ E ℂ)) g) *
        (1 + ‖x‖) ^ (-(n : ℝ)) := by
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hsup := g.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + n, 0)) le_rfl le_rfl x
  rw [norm_iteratedFDeriv_zero] at hsup
  have hsplit : (1 + ‖x‖) ^ k = (1 + ‖x‖) ^ (-(n : ℝ)) * (1 + ‖x‖) ^ (k + n) := by
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, pow_add]; field_simp
  calc ‖g x • f x‖ = ‖g x‖ * ‖f x‖ := norm_smul _ _
    _ ≤ ‖g x‖ * (C * (1 + ‖x‖) ^ k) := mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
    _ = C * (1 + ‖x‖) ^ (-(n : ℝ)) * ((1 + ‖x‖) ^ (k + n) * ‖g x‖) := by rw [hsplit]; ring
    _ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ)) *
          (2 ^ (k + n) * ((Finset.Iic (k + n, 0)).sup (schwartzSeminormFamily ℂ E ℂ)) g) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = (C * 2 ^ (k + n) * ((Finset.Iic (k + n, 0)).sup (schwartzSeminormFamily ℂ E ℂ)) g) *
          (1 + ‖x‖) ^ (-(n : ℝ)) := by ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every Schwartz function `g : 𝓢(E, ℂ)` paired with a continuous polynomially bounded function
`f : E → F` yields an integrable function `x ↦ g x • f x` against any temperate-growth measure
`μ`. -/
theorem HasPolyBound.integrable_smul {f : E → F} (hf_cont : Continuous f) (hf_poly : HasPolyBound f)
    (g : 𝓢(E, ℂ)) (μ : Measure E := by volume_tac) [hμ : μ.HasTemperateGrowth] :
    Integrable (fun x ↦ g x • f x) μ := by
  obtain ⟨k, C, hC, hbound⟩ := hf_poly; obtain ⟨n, hn⟩ := hμ.exists_integrable
  let M : ℝ := C * 2 ^ (k + n) * ((Finset.Iic (k + n, 0)).sup (schwartzSeminormFamily ℂ E ℂ)) g
  exact (hn.const_mul M).mono' (g.continuous.smul hf_cont).aestronglyMeasurable
    (.of_forall fun x ↦ norm_smul_le_of_poly_bound hC hbound g x)

/-- Construct a tempered distribution `𝓢'(E, F)` from a continuous function `f : E → F` obeying a
polynomial growth bound `HasPolyBound f`, acting by `g ↦ ∫ x, g x • f x ∂μ`. -/
noncomputable def ofPolyBound (f : E → F) (hf_cont : Continuous f) (hf_poly : HasPolyBound f)
    (μ : Measure E := by volume_tac) [hμ : μ.HasTemperateGrowth] : 𝓢'(E, F) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ F <|
    SchwartzMap.mkCLMtoNormedSpace (fun g ↦ ∫ x, g x • f x ∂μ)
      (fun g₁ g₂ ↦ by
        simpa only [add_apply, add_smul] using
          integral_add (hf_poly.integrable_smul hf_cont g₁ μ)
            (hf_poly.integrable_smul hf_cont g₂ μ))
      (fun c g ↦ by
        simpa only [smul_apply, smul_eq_mul, ← smul_smul, RingHom.id_apply] using
          integral_smul c (fun x ↦ g x • f x))
      (by
        have hpoly := hf_poly
        obtain ⟨k, C, hC, hbound⟩ := hpoly; obtain ⟨n, hn⟩ := hμ.exists_integrable
        let K : ℝ := C * 2 ^ (k + n) * ∫ x : E, (1 + ‖x‖) ^ (-(n : ℝ)) ∂μ
        refine ⟨Finset.Iic (k + n, 0), K, by positivity, fun g ↦ ?_⟩
        exact (norm_integral_le_integral_norm _).trans <|
          (integral_mono (hf_poly.integrable_smul hf_cont g μ).norm (hn.const_mul _)
            (fun x ↦ norm_smul_le_of_poly_bound hC hbound g x)).trans_eq
            (by rw [integral_const_mul]; dsimp only [K]; ring))

/-- Evaluation formula for `TemperedDistribution.ofPolyBound`. -/
@[simp, grind =]
theorem ofPolyBound_apply (f : E → F) (hf_cont : Continuous f) (hf_poly : HasPolyBound f)
    {μ : Measure E} [μ.HasTemperateGrowth] (g : 𝓢(E, ℂ)) :
    ofPolyBound f hf_cont hf_poly μ g = ∫ x, g x • f x ∂μ := rfl

end OfPolyBound

section LineDerivOfPolyBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The distributional directional derivative of a `C¹` polynomially bounded function whose
directional derivative is also polynomially bounded equals the tempered distribution of the
classical directional derivative. -/
theorem lineDerivOp_ofPolyBound {f : E → F} (hf : ContDiff ℝ 1 f) (hf_poly : HasPolyBound f)
    (m : E) (hdf_poly : HasPolyBound (fun x ↦ fderiv ℝ f x m))
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    ∂_{m} (ofPolyBound f hf.continuous hf_poly μ) =
      ofPolyBound (fun x ↦ fderiv ℝ f x m)
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) hdf_poly μ := by
  ext g
  have hdf_cont : Continuous fun x ↦ fderiv ℝ f x m :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [lineDerivOp_apply_apply, ofPolyBound_apply, ofPolyBound_apply]
  have hneg : ∫ x, (-∂_{m} g) x • f x ∂μ = -∫ x, fderiv ℝ g x m • f x ∂μ := by
    simp only [neg_apply, neg_smul, integral_neg]; rfl
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := ⇑g) (g := f) (v := m)
    (by
      simpa only [← SchwartzMap.lineDerivOp_apply_eq_fderiv] using
        hf_poly.integrable_smul hf.continuous (∂_{m} g) μ)
    (hdf_poly.integrable_smul hdf_cont g μ) (hf_poly.integrable_smul hf.continuous g μ)
    (fun x _ ↦ g.differentiableAt) (fun x _ ↦ hf.differentiable one_ne_zero x)
  rw [hneg, ← hibp]

end LineDerivOfPolyBound

end TemperedDistribution

/-! ### 6. Non-vacuity witnesses -/

section NonVacuity

namespace TemperedDistribution

/-- Non-vacuity witness: `z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)` on `EuclideanSpace ℝ (Fin 2)` has
polynomial growth. -/
theorem hasPolyBound_norm_sq :
    HasPolyBound (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
  ⟨2, 1, zero_le_one, fun z ↦ by
    rw [one_mul, Complex.norm_real, norm_pow, norm_norm]; nlinarith [norm_nonneg z]⟩

/-- Non-vacuity witness: `ofPolyBound` applied to `z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)` on
`EuclideanSpace ℝ (Fin 2)` is a nonzero tempered distribution. -/
theorem ofPolyBound_norm_sq_ne_zero :
    ofPolyBound (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ))
      (by fun_prop) hasPolyBound_norm_sq ≠ 0 := by
  intro h
  let φ := SchwartzMap.hermitePiSchwartz 2 0
  have hval := DFunLike.congr_fun h φ
  rw [ofPolyBound_apply, zero_apply] at hval
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (∏ i : Fin 2, TauCeti.hermiteFunction 0 (z i)) * ‖z‖ ^ 2
  have hψ_cont : Continuous ψ := by
    have hre : ψ = fun z ↦ (φ z).re * ‖z‖ ^ 2 := by
      funext z
      simp only [φ, ψ, SchwartzMap.hermitePiSchwartz_apply, Pi.zero_apply,
        ← Complex.ofReal_prod, Complex.ofReal_re]
    rw [hre]; exact (Complex.continuous_re.comp φ.continuous).mul (continuous_norm.pow 2)
  have hψ_nonneg : ∀ z, 0 ≤ ψ z := fun z ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ by rw [TauCeti.hermiteFunction_zero]; positivity)
      (sq_nonneg _)
  have h_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ z • ((‖z‖ ^ 2 : ℝ) : ℂ)) =
      fun z ↦ (ψ z : ℂ) := by
    funext z
    simp only [φ, ψ, SchwartzMap.hermitePiSchwartz_apply, Pi.zero_apply, smul_eq_mul,
      Complex.ofReal_mul, ← Complex.ofReal_prod]
  have h_re : ∫ z : EuclideanSpace ℝ (Fin 2), ψ z = 0 := by
    rw [h_eq, integral_complex_ofReal, Complex.ofReal_eq_zero] at hval; exact hval
  have h_int : Integrable ψ (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    have hint := hasPolyBound_norm_sq.integrable_smul (by fun_prop) φ volume
    rw [h_eq] at hint
    simpa [Complex.norm_real, Real.norm_of_nonneg (hψ_nonneg _)] using hint.norm
  have h_zero := congrFun ((hψ_cont.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hψ_nonneg h_int).mp h_re)) (EuclideanSpace.single 0 1)
  simp only [Pi.zero_apply] at h_zero
  have hpos : 0 < ψ (EuclideanSpace.single 0 1) :=
    mul_pos (Finset.prod_pos fun _ _ ↦ by rw [TauCeti.hermiteFunction_zero]; positivity)
      (by simp [PiLp.norm_single])
  linarith

end TemperedDistribution

namespace SchwartzMap

/-- Non-vacuity witness: evaluating `hermiteVecCoeffCLM` on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2` recovers the nonzero basis vector `lp.single 2 0 (1 : ℂ)`. -/
theorem hermiteVecCoeffCLM_lp_single_ne_zero (d : ℕ) (α : Fin d → ℕ) :
    hermiteVecCoeffCLM d (lp (fun _ : ℕ ↦ ℂ) 2) α
      (smulVec (hermitePiSchwartz d α) (lp.single 2 0 (1 : ℂ))) ≠ 0 := by
  rw [hermiteVecCoeffCLM_smulVec, hermiteCoeffCLM_hermitePiSchwartz]
  simp only [↓reduceIte, one_smul]
  intro h; have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h; simp at h0

end SchwartzMap

end NonVacuity
