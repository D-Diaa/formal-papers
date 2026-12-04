module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Vector-Valued Convolution Along Diagonal Slices

This module develops the vector-valued diagonal slice integral
`MeasureTheory.bochnerSliceIntegral K t = ∫ p : ℝ, K (p, t - p)` for Bochner integrable functions
`K : ℝ × ℝ → E` valued in a real normed space `E`:

1. **Shear-coordinate integrability and a.e. slice integrability**: via the Lebesgue
   measure-preserving shear equivalence `(p, t) ↦ (p, t - p)` on `ℝ × ℝ`, the sheared kernel
   `(p, t) ↦ K (p, t - p)` is Bochner integrable with the same `L¹` norm
   (`MeasureTheory.integrable_bochnerSlice_shear`,
   `MeasureTheory.integral_norm_bochnerSlice_shear`),
   and `p ↦ K (p, t - p)` is Bochner integrable for Lebesgue-a.e. `t : ℝ`
   (`MeasureTheory.ae_integrable_bochnerSlice`).
2. **Bochner integrability, pointwise norm bound, and `L¹` contractivity**:
   `t ↦ bochnerSliceIntegral K t` is Bochner integrable
   (`MeasureTheory.integrable_bochnerSliceIntegral`), satisfies the pointwise norm bound
   `‖bochnerSliceIntegral K t‖ ≤ ∫ p : ℝ, ‖K (p, t - p)‖`
   (`MeasureTheory.norm_bochnerSliceIntegral_le`), and is `L¹`-contractive:
   `∫ t : ℝ, ‖bochnerSliceIntegral K t‖ ≤ ∫ z : ℝ × ℝ, ‖K z‖`
   (`MeasureTheory.integral_norm_bochnerSliceIntegral_le`).
3. **Contractive `L¹` operator**: `MeasureTheory.bochnerSliceCLM` packages diagonal slicing as a
   continuous linear contraction
   `Lp E 1 (volume : Measure (ℝ × ℝ)) →L[𝕜] Lp E 1 (volume : Measure ℝ)`.

## Main declarations

- `MeasureTheory.bochnerSliceIntegral`, `MeasureTheory.bochnerSliceIntegral_def`: diagonal slice
  Bochner integral `∫ p : ℝ, K (p, t - p)`.
- `MeasureTheory.integrable_bochnerSlice_shear`, `MeasureTheory.ae_integrable_bochnerSlice`,
  `MeasureTheory.integrable_bochnerSliceIntegral`: shear and slice integrability theorems.
- `MeasureTheory.norm_bochnerSliceIntegral_le`,
  `MeasureTheory.integral_norm_bochnerSliceIntegral_le`: pointwise and `L¹` norm bounds.
- `MeasureTheory.bochnerSliceCLM`, `MeasureTheory.norm_bochnerSliceCLM_le`: contractive linear
  operator on `Lp E 1`.
-/

public section

open Filter Topology

namespace MeasureTheory

section Defs

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Diagonal slice Bochner integral** `t ↦ ∫ p : ℝ, K (p, t - p)` of a kernel
`K : ℝ × ℝ → E`. -/
noncomputable def bochnerSliceIntegral (K : ℝ × ℝ → E) (t : ℝ) : E :=
  ∫ p : ℝ, K (p, t - p)

/-- Definitional formula for `MeasureTheory.bochnerSliceIntegral`. -/
theorem bochnerSliceIntegral_def (K : ℝ × ℝ → E) (t : ℝ) :
    bochnerSliceIntegral K t = ∫ p : ℝ, K (p, t - p) := (rfl)

/-- Pointwise norm bound `‖bochnerSliceIntegral K t‖ ≤ ∫ p : ℝ, ‖K (p, t - p)‖`. -/
theorem norm_bochnerSliceIntegral_le (K : ℝ × ℝ → E) (t : ℝ) :
    ‖bochnerSliceIntegral K t‖ ≤ ∫ p : ℝ, ‖K (p, t - p)‖ :=
  norm_integral_le_integral_norm fun p ↦ K (p, t - p)

end Defs

section BochnerSlice

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lebesgue measure-preserving shear measurable equivalence `(p, t) ↦ (p, t - p)` on
`ℝ × ℝ`. -/
private noncomputable def sliceShearEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toEquiv :=
    { toFun z := (z.1, z.2 - z.1)
      invFun z := (z.1, z.2 + z.1)
      left_inv z := by ext <;> simp
      right_inv z := by ext <;> simp }
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)

private theorem measurePreserving_sliceShearEquiv :
    MeasurePreserving sliceShearEquiv (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact MeasurePreserving.skew_product (MeasurePreserving.id volume)
    (measurable_snd.sub measurable_fst)
    (Eventually.of_forall fun p ↦ (measurePreserving_sub_right volume p).map_eq)

omit [NormedSpace ℝ E] in
/-- If `K : ℝ × ℝ → E` is Bochner integrable on `ℝ × ℝ`, then the sheared function
`(p, t) ↦ K (p, t - p)` is Bochner integrable on `ℝ × ℝ`. -/
theorem integrable_bochnerSlice_shear {K : ℝ × ℝ → E}
    (hK : Integrable K (volume : Measure (ℝ × ℝ))) :
    Integrable (fun z : ℝ × ℝ ↦ K (z.1, z.2 - z.1)) (volume : Measure (ℝ × ℝ)) :=
  (measurePreserving_sliceShearEquiv.integrable_comp_emb
    sliceShearEquiv.measurableEmbedding).mpr hK

omit [NormedSpace ℝ E] in
/-- The `L¹` norm of the sheared kernel `(p, t) ↦ K (p, t - p)` equals `∫ z, ‖K z‖`. -/
theorem integral_norm_bochnerSlice_shear (K : ℝ × ℝ → E) :
    (∫ z : ℝ × ℝ, ‖K (z.1, z.2 - z.1)‖) = ∫ z : ℝ × ℝ, ‖K z‖ :=
  measurePreserving_sliceShearEquiv.integral_comp' (fun z ↦ ‖K z‖)

omit [NormedSpace ℝ E] in
/-- For a Bochner integrable kernel `K : ℝ × ℝ → E`, the slice `p ↦ K (p, t - p)` is Bochner
integrable on `ℝ` for Lebesgue-almost every `t : ℝ`. -/
theorem ae_integrable_bochnerSlice {K : ℝ × ℝ → E}
    (hK : Integrable K (volume : Measure (ℝ × ℝ))) :
    ∀ᵐ t : ℝ, Integrable (fun p : ℝ ↦ K (p, t - p)) volume := by
  have hsh : Integrable (fun z : ℝ × ℝ ↦ K (z.1, z.2 - z.1))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_bochnerSlice_shear hK
  exact hsh.prod_left_ae

/-- For a Bochner integrable kernel `K : ℝ × ℝ → E`, the diagonal slice integral
`t ↦ bochnerSliceIntegral K t` is Bochner integrable on `ℝ`. -/
theorem integrable_bochnerSliceIntegral {K : ℝ × ℝ → E}
    (hK : Integrable K (volume : Measure (ℝ × ℝ))) :
    Integrable (bochnerSliceIntegral K) volume := by
  have hsh : Integrable (fun z : ℝ × ℝ ↦ K (z.1, z.2 - z.1))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_bochnerSlice_shear hK
  exact hsh.integral_prod_right

/-- **`L¹` contractivity of diagonal slicing**: for any Bochner integrable `K : ℝ × ℝ → E`,
`∫ t : ℝ, ‖bochnerSliceIntegral K t‖ ≤ ∫ z : ℝ × ℝ, ‖K z‖`. -/
theorem integral_norm_bochnerSliceIntegral_le {K : ℝ × ℝ → E}
    (hK : Integrable K (volume : Measure (ℝ × ℝ))) :
    (∫ t : ℝ, ‖bochnerSliceIntegral K t‖) ≤ ∫ z : ℝ × ℝ, ‖K z‖ := by
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  have hsh : Integrable (fun z : ℝ × ℝ ↦ K (z.1, z.2 - z.1))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← hvol]
    exact integrable_bochnerSlice_shear hK
  calc
    (∫ t : ℝ, ‖bochnerSliceIntegral K t‖)
        ≤ ∫ t : ℝ, ∫ p : ℝ, ‖K (p, t - p)‖ :=
          integral_mono (integrable_bochnerSliceIntegral hK).norm hsh.norm.integral_prod_right
            (norm_bochnerSliceIntegral_le K)
    _ = ∫ z : ℝ × ℝ, ‖K (z.1, z.2 - z.1)‖ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          (integral_prod_symm (fun z : ℝ × ℝ ↦ ‖K (z.1, z.2 - z.1)‖) hsh.norm).symm
    _ = ∫ z : ℝ × ℝ, ‖K (z.1, z.2 - z.1)‖ := by rw [← hvol]
    _ = ∫ z : ℝ × ℝ, ‖K z‖ := integral_norm_bochnerSlice_shear K

/-- Linearity of `bochnerSliceIntegral` under addition of Bochner integrable kernels. -/
theorem bochnerSliceIntegral_add {K₁ K₂ : ℝ × ℝ → E}
    (hK₁ : Integrable K₁ (volume : Measure (ℝ × ℝ)))
    (hK₂ : Integrable K₂ (volume : Measure (ℝ × ℝ))) :
    bochnerSliceIntegral (K₁ + K₂) =ᵐ[volume]
      bochnerSliceIntegral K₁ + bochnerSliceIntegral K₂ := by
  filter_upwards [ae_integrable_bochnerSlice hK₁, ae_integrable_bochnerSlice hK₂] with t ht₁ ht₂
  simp only [Pi.add_apply, bochnerSliceIntegral_def]
  exact integral_add ht₁ ht₂

/-- Linearity of `bochnerSliceIntegral` under scalar multiplication. -/
theorem bochnerSliceIntegral_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (K : ℝ × ℝ → E) :
    bochnerSliceIntegral (c • K) = fun t ↦ c • bochnerSliceIntegral K t := by
  ext t
  simp only [Pi.smul_apply, bochnerSliceIntegral_def]
  exact integral_smul c fun p ↦ K (p, t - p)

/-- If `K₁ =ᵐ K₂` on `ℝ × ℝ`, then `bochnerSliceIntegral K₁ =ᵐ bochnerSliceIntegral K₂` on `ℝ`. -/
theorem bochnerSliceIntegral_congr_ae {K₁ K₂ : ℝ × ℝ → E}
    (h : K₁ =ᵐ[(volume : Measure (ℝ × ℝ))] K₂) :
    bochnerSliceIntegral K₁ =ᵐ[volume] bochnerSliceIntegral K₂ := by
  have hsh :
      (fun z : ℝ × ℝ ↦ K₁ (z.1, z.2 - z.1)) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
        fun z : ℝ × ℝ ↦ K₂ (z.1, z.2 - z.1) := by
    rw [← Measure.volume_eq_prod]
    exact measurePreserving_sliceShearEquiv.quasiMeasurePreserving.ae_eq_comp h
  have hswap :
      (fun z : ℝ × ℝ ↦ K₁ (z.2, z.1 - z.2)) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
        fun z : ℝ × ℝ ↦ K₂ (z.2, z.1 - z.2) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hsh
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with t ht
  exact integral_congr_ae ht

/-- **Diagonal slicing as a contractive linear operator on `L¹(ℝ × ℝ, E)`**: maps
`K ∈ Lp E 1 volume` to the `L¹(ℝ, E)` class of `t ↦ ∫ p, K (p, t - p)` with operator norm `≤ 1`.
-/
noncomputable def bochnerSliceCLM (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] :
    Lp E 1 (volume : Measure (ℝ × ℝ)) →L[𝕜] Lp E 1 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun K :=
        (integrable_bochnerSliceIntegral (L1.integrable_coeFn K)).toL1
          (bochnerSliceIntegral K)
      map_add' K₁ K₂ := by
        rw [← Integrable.toL1_add, Integrable.toL1_eq_toL1_iff]
        exact (bochnerSliceIntegral_congr_ae (Lp.coeFn_add K₁ K₂)).trans
          (bochnerSliceIntegral_add (L1.integrable_coeFn K₁) (L1.integrable_coeFn K₂))
      map_smul' c K := by
        rw [← Integrable.toL1_smul, Integrable.toL1_eq_toL1_iff]
        exact (bochnerSliceIntegral_congr_ae (Lp.coeFn_smul c K)).trans
          (Eventually.of_forall (congrFun (bochnerSliceIntegral_smul c K))) }
    1 fun K ↦ by
      rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      have hae : (fun t : ℝ ↦
          ‖((integrable_bochnerSliceIntegral (L1.integrable_coeFn K)).toL1
            (bochnerSliceIntegral K) : ℝ → E) t‖) =ᵐ[volume]
          fun t : ℝ ↦ ‖bochnerSliceIntegral K t‖ :=
        (Integrable.coeFn_toL1 (integrable_bochnerSliceIntegral (L1.integrable_coeFn K))).fun_comp
          norm
      exact (integral_congr_ae hae).trans_le
        (integral_norm_bochnerSliceIntegral_le (L1.integrable_coeFn K))

/-- Operator norm bound `‖bochnerSliceCLM 𝕜 (E := E)‖ ≤ 1`. -/
theorem norm_bochnerSliceCLM_le (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] :
    ‖bochnerSliceCLM 𝕜 (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- A.e. representative of `bochnerSliceCLM 𝕜 K` is `bochnerSliceIntegral K`. -/
theorem coeFn_bochnerSliceCLM (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    (K : Lp E 1 (volume : Measure (ℝ × ℝ))) :
    (bochnerSliceCLM 𝕜 K : ℝ → E) =ᵐ[volume] bochnerSliceIntegral K :=
  Integrable.coeFn_toL1 (integrable_bochnerSliceIntegral (L1.integrable_coeFn K))

end BochnerSlice

end MeasureTheory
