module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Compactness and Hilbert–Schmidt Energy of Integral Operators

For $s$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$ (in fact only `[SFinite ν]` is required)
and a square-integrable scalar kernel $K \in L^2(X \times Y, \mu \otimes \nu; \mathbb{K})$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the integral operator
$\mathcal{T}_K \colon L^2(Y, \nu; \mathbb{K}) \to L^2(X, \mu; \mathbb{K})$ defined by
`MeasureTheory.hilbertSchmidtIntegralCLM` has finite Hilbert–Schmidt energy bounded by
$\|K\|_{L^2(\mu \otimes \nu)}^2$ in every Hilbert basis of $L^2(\nu)$, Hilbert–Schmidt norm at
most $\|K\|_{L^2(\mu \otimes \nu)}$, and is therefore a compact linear operator.

## Main declarations

- `MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_le`: for any Hilbert basis $b$ of
  $L^2(\nu)$, $E_b(\mathcal{T}_K) \le \|K\|_{L^2(\mu \otimes \nu)}^2$ in
  $\mathbb{R}_{\ge 0}^\infty$.
- `MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top`:
  $E_b(\mathcal{T}_K) < \infty$.
- `MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le`:
  $\|\mathcal{T}_K\|_{\mathrm{HS}} \le \|K\|_{L^2(\mu \otimes \nu)}$.
- `MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM`: every $L^2$-kernel integral operator
  $\mathcal{T}_K$ is a compact operator.
- `MeasureTheory.eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral`,
  `MeasureTheory.isCompactOperator_of_ae_eq_integral_of_memLp`,
  `MeasureTheory.isCompactOperator_of_ae_eq_integral_of_bounded`: operator identification and
  compactness criteria for bounded linear operators represented a.e. by an $L^2$ kernel or an
  a.e.-bounded measurable kernel on finite measure spaces.
- `MeasureTheory.not_finiteDimensional_Lp_unitIccMeasure`,
  `MeasureTheory.not_isCompactOperator_id_Lp_unitIccMeasure`,
  `MeasureTheory.hilbertSchmidtIntegralCLM_unitIcc_const_one_ne_zero`,
  `MeasureTheory.exists_nonzero_compact_and_not_compact_unitIcc`: concrete nontrivial witnesses on
  $[0, 1]$ exhibiting a nonzero compact integral operator alongside the non-compact identity
  operator on $L^2([0, 1])$.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

section EnergyAndCompactness

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private theorem enorm_sq_eq_lintegral_enorm_sq {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} (f : Lp 𝕜 2 ρ) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ρ := by
  have h : ‖f‖ₑ = eLpNorm f 2 ρ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private theorem inner_conj_slice_eq_integral {f : β → 𝕜} (hf : MemLp f 2 ν) (u : Lp 𝕜 2 ν) :
    ⟪hf.star.toLp (star f), u⟫_𝕜 = ∫ y, f y * u y ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.star.coeFn_toLp] with y hy
  rw [hy, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
    RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private theorem sum_enorm_sq_integral_kernel_mul_le {ι : Type*}
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (s : Finset ι) {f : β → 𝕜} (hf : MemLp f 2 ν) :
    ∑ i ∈ s, ‖∫ y, f y * b i y ∂ν‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν := by
  set k : Lp 𝕜 2 ν := hf.star.toLp (star f)
  have hterm : ∀ i : ι, ‖∫ y, f y * b i y ∂ν‖ₑ ^ 2 = ENNReal.ofReal (‖⟪b i, k⟫_𝕜‖ ^ 2) := fun i ↦ by
    rw [← inner_conj_slice_eq_integral hf (b i), norm_inner_symm,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ∑ i ∈ s, ‖∫ y, f y * b i y ∂ν‖ₑ ^ 2
      = ENNReal.ofReal (∑ i ∈ s, ‖⟪b i, k⟫_𝕜‖ ^ 2) := by
        simp_rw [hterm]
        exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
    _ ≤ ENNReal.ofReal (‖k‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (b.orthonormal.sum_inner_products_le k)
    _ = ‖k‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ∫⁻ y, ‖k y‖ₑ ^ 2 ∂ν := enorm_sq_eq_lintegral_enorm_sq k
    _ = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hf.star.coeFn_toLp] with y hy
        rw [hy, Pi.star_apply, RCLike.star_def, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

/-- **Hilbert–Schmidt energy bound for $L^2$-kernel integral operators**: for every Hilbert basis
$b$ of $L^2(\nu)$ and every kernel $K \in L^2(\mu \otimes \nu)$,
$E_b(\mathcal{T}_K) \le \|K\|_{L^2(\mu \otimes \nu)}^2$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_le [SFinite ν] {ι : Type*}
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (‖K‖ ^ 2) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hcol : ∀ i : ι, ‖hilbertSchmidtIntegralCLM K (b i)‖ₑ ^ 2 =
      ∫⁻ x, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 ∂μ := fun i ↦ by
    rw [enorm_sq_eq_lintegral_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM K (b i)] with x hx
    rw [hx]
  have hmeas : ∀ i : ι, AEMeasurable (fun x ↦ ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2) μ := fun i ↦
    ((memLp_integral_kernel_mul K (b i)).aestronglyMeasurable.eNorm).pow_const 2
  calc ∑ i ∈ s, ‖hilbertSchmidtIntegralCLM K (b i)‖ₑ ^ 2
      = ∫⁻ x, (∑ i ∈ s, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2) ∂μ := by
        simp_rw [hcol]
        exact (lintegral_finsetSum' s fun i _ ↦ hmeas i).symm
    _ ≤ ∫⁻ x, ∫⁻ y, ‖K (x, y)‖ₑ ^ 2 ∂ν ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [(Lp.memLp K).ae_memLp_prod_right] with x hx
        exact sum_enorm_sq_integral_kernel_mul_le b s hx
    _ = ∫⁻ p, ‖K p‖ₑ ^ 2 ∂(μ.prod ν) :=
        (lintegral_prod _ ((Lp.aestronglyMeasurable K).eNorm.pow_const 2)).symm
    _ = ENNReal.ofReal (‖K‖ ^ 2) := by
        rw [← enorm_sq_eq_lintegral_enorm_sq K, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Every $L^2$-kernel integral operator $\mathcal{T}_K$ has finite Hilbert–Schmidt energy in any
Hilbert basis of $L^2(\nu)$. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top [SFinite ν] {ι : Type*}
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b ≠ ⊤ :=
  ((hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_le b K).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Hilbert–Schmidt norm bound for $L^2$-kernel integral operators**:
$\|\mathcal{T}_K\|_{\mathrm{HS}} \le \|K\|_{L^2(\mu \otimes \nu)}$. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm ≤ ‖K‖ := by
  obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b]
  calc √((hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b).toReal
      ≤ √(ENNReal.ofReal (‖K‖ ^ 2)).toReal := Real.sqrt_le_sqrt
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_le b K))
    _ = ‖K‖ := by rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg K)]

/-- **Compactness of Hilbert–Schmidt integral operators**: for every $K \in L^2(\mu \otimes \nu)$,
the integral operator $\mathcal{T}_K \colon L^2(\nu) \to L^2(\mu)$ is compact. -/
theorem isCompactOperator_hilbertSchmidtIntegralCLM [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    IsCompactOperator (hilbertSchmidtIntegralCLM K) := by
  obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b K)

/-- A continuous linear operator $T \colon L^2(\nu) \to L^2(\mu)$ represented $\mu$-a.e. by
integration against a square-integrable kernel $k \in L^2(\mu \otimes \nu)$ equals
`hilbertSchmidtIntegralCLM (hk.toLp k)`. -/
theorem eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral [SFinite ν]
    {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜} (hk : MemLp k 2 (μ.prod ν))
    (hT : ∀ u : Lp 𝕜 2 ν, (T u : α → 𝕜) =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * u y ∂ν) :
    T = hilbertSchmidtIntegralCLM (hk.toLp k) := by
  refine ContinuousLinearMap.ext fun u ↦ (hilbertSchmidtIntegralCLM_eq_iff.2 ?_).symm
  filter_upwards [Measure.ae_ae_of_ae_prod hk.coeFn_toLp, hT u] with x hkx hTx
  rw [hTx]
  exact integral_congr_ae (hkx.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Any continuous linear operator $T \colon L^2(\nu) \to L^2(\mu)$ represented $\mu$-a.e. by
integration against an $L^2(\mu \otimes \nu)$ kernel is a compact operator. -/
theorem isCompactOperator_of_ae_eq_integral_of_memLp [SFinite ν]
    {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜} (hk : MemLp k 2 (μ.prod ν))
    (hT : ∀ u : Lp 𝕜 2 ν, (T u : α → 𝕜) =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * u y ∂ν) :
    IsCompactOperator T :=
  eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral hk hT ▸
    isCompactOperator_hilbertSchmidtIntegralCLM (hk.toLp k)

/-- On finite measure spaces $(X, \mu)$ and $(Y, \nu)$, any continuous linear operator
$T \colon L^2(\nu) \to L^2(\mu)$ represented $\mu$-a.e. by integration against an a.e.-bounded
strongly measurable kernel is compact. -/
theorem isCompactOperator_of_ae_eq_integral_of_bounded [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : α × β → 𝕜}
    (hmeas : AEStronglyMeasurable k (μ.prod ν))
    (hbound : ∃ C : ℝ, ∀ᵐ p ∂(μ.prod ν), ‖k p‖ ≤ C)
    (hT : ∀ u : Lp 𝕜 2 ν, (T u : α → 𝕜) =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * u y ∂ν) :
    IsCompactOperator T := by
  obtain ⟨C, hC⟩ := hbound
  exact isCompactOperator_of_ae_eq_integral_of_memLp (MemLp.of_bound hmeas C hC) hT

end EnergyAndCompactness

/-! ### Concrete nontrivial witnesses on $[0, 1]$ -/

section UnitIntervalWitnesses

private theorem unitIccMeasure_real_univ' : unitIccMeasure.real Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1
  simp [Measure.real, Real.volume_Icc]

/-- $L^2([0, 1], dx; \mathbb{K})$ is infinite-dimensional over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$. -/
theorem not_finiteDimensional_Lp_unitIccMeasure (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (Lp 𝕜 2 unitIccMeasure) := by
  have h : unitIccMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [h]
  exact L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo ⟨1 / 2, by norm_num⟩

/-- The identity operator on $L^2([0, 1], dx; \mathbb{K})$ is not compact. -/
theorem not_isCompactOperator_id_Lp_unitIccMeasure (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 unitIccMeasure)) := fun h ↦
  not_finiteDimensional_Lp_unitIccMeasure 𝕜 (FiniteDimensional.of_isCompactOperator_id h)

/-- On $[0, 1]$ with Lebesgue measure, the integral operator with constant kernel $K \equiv 1$
is nonzero on $L^2([0, 1], dx; \mathbb{K})$. -/
theorem hilbertSchmidtIntegralCLM_unitIcc_const_one_ne_zero (𝕜 : Type*) [RCLike 𝕜] :
    hilbertSchmidtIntegralCLM (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)) ≠ 0 := by
  intro h0
  set u : Lp 𝕜 2 unitIccMeasure := Lp.const 2 unitIccMeasure (1 : 𝕜)
  have hu : hilbertSchmidtIntegralCLM (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)) u =
      u := by
    refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
    filter_upwards [Measure.ae_ae_of_ae_prod
        (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)),
      Lp.coeFn_const 2 unitIccMeasure (1 : 𝕜)] with x hxK hxu
    rw [hxu, Function.const_apply]
    have hint : ∫ y, Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜) (x, y) *
        u y ∂unitIccMeasure = ∫ _ : ℝ, (1 : 𝕜) ∂unitIccMeasure :=
      integral_congr_ae ((hxK.and (Lp.coeFn_const 2 unitIccMeasure (1 : 𝕜))).mono
        fun y ⟨hyK, hyu⟩ ↦ by
          change Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜) (x, y) *
            Lp.const 2 unitIccMeasure (1 : 𝕜) y = 1
          simp only [hyK, hyu, Function.const_apply, mul_one])
    rw [hint, integral_const, unitIccMeasure_real_univ', one_smul]
  have hu0 : u = 0 := by simpa [h0] using hu.symm
  have hnorm : ‖u‖ = 1 := by
    rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, unitIccMeasure_real_univ',
      Real.one_rpow, mul_one, norm_one]
  rw [hu0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Positive and negative compactness witnesses on $L^2([0, 1], dx; \mathbb{K})$**: the integral
operator with constant kernel $1$ is nonzero and compact, whereas the identity operator on
$L^2([0, 1], dx; \mathbb{K})$ is not compact. -/
theorem exists_nonzero_compact_and_not_compact_unitIcc (𝕜 : Type*) [RCLike 𝕜] :
    let K := Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)
    hilbertSchmidtIntegralCLM K ≠ 0 ∧ IsCompactOperator (hilbertSchmidtIntegralCLM K) ∧
      ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 unitIccMeasure)) :=
  ⟨hilbertSchmidtIntegralCLM_unitIcc_const_one_ne_zero 𝕜,
    isCompactOperator_hilbertSchmidtIntegralCLM _,
    not_isCompactOperator_id_Lp_unitIccMeasure 𝕜⟩

end UnitIntervalWitnesses

end MeasureTheory
