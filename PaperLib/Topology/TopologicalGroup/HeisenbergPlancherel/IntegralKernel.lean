module

public import PaperLib.Analysis.HeisenbergHeat.Group
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Integral-Kernel Hilbert–Schmidt Operators and the Heisenberg Plancherel Identity

This module establishes three foundational analytic ingredients for the Schrödinger representations
and Plancherel theorem of the 3-dimensional real Heisenberg group `HeisenbergGroupN 1`, proved
unconditionally under standard Lean axioms:

1. **Integral-kernel Hilbert–Schmidt criterion (`PaperLib.MeasureTheory`)**:
   If `K ∈ L²(ℝ × ℝ, ℂ)` and `T : L²(ℝ) →L[ℂ] L²(ℝ)` acts on the Hermite orthonormal basis
   `TauCeti.hermiteHilbertBasis ℂ` as the integral operator with kernel `K`, then `T` is
   Hilbert–Schmidt with exact Hilbert–Schmidt energy
   `T.hilbertSchmidtEnergy (TauCeti.hermiteHilbertBasis ℂ) = ENNReal.ofReal (∫ p, ‖K p‖ ^ 2)`
   and squared Hilbert–Schmidt norm `T.hilbertSchmidtNorm ^ 2 = ∫ p, ‖K p‖ ^ 2`.
2. **Schrödinger integral kernel and Plancherel identity (`PaperLib.HeisenbergGroupN`)**:
   For `f : C_c(HeisenbergGroupN 1, ℂ)` and `t : ℝ`, the Schrödinger integral kernel
   `PaperLib.HeisenbergGroupN.schrodingerKernel t f` represents the integrated Schrödinger operator
   on `L²(ℝ)`, lies in `L²(ℝ × ℝ)` for every `t ≠ 0`, and satisfies the exact Plancherel identity
   `∫ η, ‖f η‖ ^ 2 = ∫ t : {t : ℝ // t ≠ 0}, (∫ p, ‖schrodingerKernel t.1 f p‖ ^ 2) ∂μPl`
   with respect to the Plancherel measure `μPl = (1 / 4) |t| dt`.
3. **Gaussian rank-one projection and irreducibility helpers (`PaperLib.HeisenbergGroupN`)**:
   The unit-norm ground-state Gaussian `PaperLib.HeisenbergGroupN.schrodingerGaussianVec` yields an
   explicit integrable Gaussian phase-space weight
   `PaperLib.HeisenbergGroupN.schrodingerGaussianWeight t` whose integrated Schrödinger matrix
   coefficients produce the rank-one projection `⟪ψ, γ⟫_ℂ * ⟪γ, φ⟫_ℂ`, and any `h ∈ L²(ℝ)`
   orthogonal to all Schrödinger translates of `γ` vanishes identically.

## Main declarations

- `PaperLib.MeasureTheory.hilbertSchmidtEnergy_of_integralKernel`,
  `PaperLib.MeasureTheory.isHilbertSchmidt_of_integralKernel`,
  `PaperLib.MeasureTheory.hilbertSchmidtNorm_sq_of_integralKernel`: Hilbert–Schmidt identity for
  `L²` integral-kernel operators on `Lp ℂ 2 (volume : Measure ℝ)`.
- `PaperLib.HeisenbergGroupN.schrodingerKernel`,
  `PaperLib.HeisenbergGroupN.ae_eq_integral_schrodingerKernel`,
  `PaperLib.HeisenbergGroupN.memLp_schrodingerKernel`,
  `PaperLib.HeisenbergGroupN.integral_norm_sq_schrodingerKernel`,
  `PaperLib.HeisenbergGroupN.integrable_plancherel_schrodingerKernel`,
  `PaperLib.HeisenbergGroupN.plancherel_identity_schrodingerKernel`: Schrödinger integral kernel
  and exact Plancherel identity on `HeisenbergGroupN 1`.
- `PaperLib.HeisenbergGroupN.schrodingerGaussianVec`,
  `PaperLib.HeisenbergGroupN.norm_schrodingerGaussianVec`,
  `PaperLib.HeisenbergGroupN.schrodingerGaussianWeight`,
  `PaperLib.HeisenbergGroupN.integrable_schrodingerGaussianWeight`,
  `PaperLib.HeisenbergGroupN.schrodinger_gaussian_rankOne_inner`,
  `PaperLib.HeisenbergGroupN.eq_zero_of_orthogonal_schrodinger_gaussian`: Gaussian ground-state
  rank-one projection and cyclicity/irreducibility identities.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal FourierTransform NNReal InnerProductSpace Real

/-! ### Part 1: Integral-Kernel Hilbert–Schmidt Theorem on `Lp ℂ 2 (volume : Measure ℝ)` -/

namespace PaperLib.MeasureTheory

private theorem ofReal_norm_eq_eNorm_aux {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private theorem eNorm_conj_aux (z : ℂ) : ‖starRingEnd ℂ z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm_eq_eNorm_aux, ← ofReal_norm_eq_eNorm_aux, Complex.norm_conj]

private theorem integrable_sq_norm_of_memLp_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
  simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)

private theorem ofReal_integral_norm_sq_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_eNorm_aux]

private theorem enorm_sq_Lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) :
    ‖g‖ₑ ^ 2 = ∫⁻ w, ‖(g : α → ℂ) w‖ₑ ^ 2 ∂μ := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hsq : ∀ a : ℝ≥0∞, (a ^ ((2 : ℝ)⁻¹)) ^ 2 = a := by
    intro a
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [ENNReal.rpow_ofNat] using hsq (∫⁻ w, ‖(g : α → ℂ) w‖ₑ ^ (2 : ℝ) ∂μ)

/-- **Integral-kernel Hilbert–Schmidt energy formula on `L²(ℝ)`**: if `K ∈ L²(ℝ × ℝ, ℂ)` and a
bounded operator `T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume` acts on every Hermite basis vector `b n`
as the integral operator `(T (b n)) w = ∫ u, K (w, u) * (b n) u` a.e., then its Hilbert–Schmidt
energy in the Hermite basis equals `ENNReal.ofReal (∫ p, ‖K p‖ ^ 2)`. -/
theorem hilbertSchmidtEnergy_of_integralKernel
    {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume))
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hT : ∀ n : ℕ, (T (TauCeti.hermiteHilbertBasis ℂ n) : ℝ → ℂ) =ᵐ[volume]
      fun w ↦ ∫ u : ℝ, K (w, u) * (TauCeti.hermiteHilbertBasis ℂ n : ℝ → ℂ) u) :
    T.hilbertSchmidtEnergy (TauCeti.hermiteHilbertBasis ℂ) =
      ENNReal.ofReal (∫ p : ℝ × ℝ, ‖K p‖ ^ 2) := by
  let b := TauCeti.hermiteHilbertBasis ℂ
  have hK_sq_int : Integrable (fun p : ℝ × ℝ ↦ ‖K p‖ ^ 2) (volume.prod volume) :=
    integrable_sq_norm_of_memLp_aux hK
  have hsum_eq :
      T.hilbertSchmidtEnergy b = ∫⁻ w : ℝ, ∑' n : ℕ, ‖(T (b n) : ℝ → ℂ) w‖ₑ ^ 2 := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    simp_rw [enorm_sq_Lp_two]
    exact (lintegral_tsum fun n ↦ (Lp.aestronglyMeasurable (T (b n))).eNorm.pow_const 2).symm
  rw [hsum_eq]
  have hae_parseval :
      (fun w : ℝ ↦ ∑' n : ℕ, ‖(T (b n) : ℝ → ℂ) w‖ₑ ^ 2) =ᵐ[volume]
        fun w : ℝ ↦ ∫⁻ u : ℝ, ‖K (w, u)‖ₑ ^ 2 := by
    filter_upwards [hK_sq_int.prod_right_ae, hK.aestronglyMeasurable.prodMk_left, ae_all_iff.mpr hT]
      with w hw_int hw_meas hw_T
    let Kw : ℝ → ℂ := fun u ↦ starRingEnd ℂ (K (w, u))
    have hKw_mem : MemLp Kw 2 volume :=
      (memLp_two_iff_integrable_sq_norm
        (Complex.continuous_conj.comp_aestronglyMeasurable hw_meas)).mpr
        (by simpa [Kw] using hw_int)
    let kw : Lp ℂ 2 (volume : Measure ℝ) := hKw_mem.toLp Kw
    have hinner : ∀ n : ℕ, ‖(T (b n) : ℝ → ℂ) w‖ₑ = ‖⟪b n, kw⟫_ℂ‖ₑ := by
      intro n
      have h1 : ⟪kw, b n⟫_ℂ = ∫ u : ℝ, K (w, u) * (b n : ℝ → ℂ) u := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hKw_mem.coeFn_toLp] with u hu
        rw [hu]
        simp [Kw, RCLike.inner_apply, mul_comm]
      rw [hw_T n, ← h1, ← inner_conj_symm (b n) kw]
      exact (eNorm_conj_aux _).symm
    simp_rw [hinner]
    rw [HilbertBasis.tsum_enorm_sq_inner b kw, enorm_sq_Lp_two kw]
    refine lintegral_congr_ae ?_
    filter_upwards [hKw_mem.coeFn_toLp] with u hu
    rw [hu]
    simp [Kw]
  rw [lintegral_congr_ae hae_parseval,
    ← lintegral_prod (fun p : ℝ × ℝ ↦ ‖K p‖ₑ ^ 2) (hK.aestronglyMeasurable.eNorm.pow_const 2),
    Measure.volume_eq_prod, ofReal_integral_norm_sq_eq_lintegral hK_sq_int]

/-- **Integral-kernel Hilbert–Schmidt membership on `L²(ℝ)`**: any bounded operator on
`Lp ℂ 2 volume` whose action on the Hermite basis is represented by an `L²(ℝ × ℝ)` kernel is
Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_integralKernel
    {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume))
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hT : ∀ n : ℕ, (T (TauCeti.hermiteHilbertBasis ℂ n) : ℝ → ℂ) =ᵐ[volume]
      fun w ↦ ∫ u : ℝ, K (w, u) * (TauCeti.hermiteHilbertBasis ℂ n : ℝ → ℂ) u) :
    T.IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T
    (TauCeti.hermiteHilbertBasis ℂ), hilbertSchmidtEnergy_of_integralKernel hK T hT]
  exact ENNReal.ofReal_ne_top

/-- **Integral-kernel squared Hilbert–Schmidt norm identity on `L²(ℝ)`**: under the hypotheses of
`hilbertSchmidtEnergy_of_integralKernel`, `T.hilbertSchmidtNorm ^ 2 = ∫ p, ‖K p‖ ^ 2`. -/
theorem hilbertSchmidtNorm_sq_of_integralKernel
    {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (volume.prod volume))
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hT : ∀ n : ℕ, (T (TauCeti.hermiteHilbertBasis ℂ n) : ℝ → ℂ) =ᵐ[volume]
      fun w ↦ ∫ u : ℝ, K (w, u) * (TauCeti.hermiteHilbertBasis ℂ n : ℝ → ℂ) u) :
    T.hilbertSchmidtNorm ^ 2 = ∫ p : ℝ × ℝ, ‖K p‖ ^ 2 := by
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm T (TauCeti.hermiteHilbertBasis ℂ),
    hilbertSchmidtEnergy_of_integralKernel hK T hT,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

end PaperLib.MeasureTheory

/-! ### Part 2: Exact Schrödinger Integral Kernel and Plancherel Identity -/

namespace PaperLib.HeisenbergGroupN

open _root_.HeisenbergGroupN PaperLib.MeasureTheory

section Coordinates

private theorem eNorm_exp_ofReal_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ₑ = 1 := by
  rw [← ofReal_norm_eq_eNorm_aux, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]

private theorem eNorm_ofReal_complex (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm_eq_eNorm_aux, ← ofReal_norm_eq_eNorm_aux, Complex.norm_real]

private theorem lintegral_comp_mul_left_real (g : ℝ → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    (∫⁻ x : ℝ, g (r * x)) = ENNReal.ofReal |r⁻¹| * ∫⁻ x : ℝ, g x := by
  simpa [smul_eq_mul, Module.finrank_self, pow_one] using
    Measure.lintegral_comp_smul (μ := (volume : Measure ℝ)) g hr

private theorem measurePreserving_sub_left_real (w : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ w - x) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have hcomp : (fun x : ℝ ↦ w - x) = (fun u : ℝ ↦ u + w) ∘ (fun x : ℝ ↦ -x) :=
    funext fun _ ↦ by simp [sub_eq_neg_add]
  rw [hcomp]
  exact (measurePreserving_add_right (volume : Measure ℝ) w).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))

private theorem abs_gt_of_notMem_Icc {R x : ℝ} (hx : x ∉ Set.Icc (-R) R) : |x| > R := by
  by_contra hle; push Not at hle; exact hx (abs_le.mp hle)

private theorem measure_Icc_prod_Icc_ne_top (R : ℝ) :
    (volume.prod volume : Measure (ℝ × ℝ)) (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ≠ ∞ := by
  rw [← Measure.volume_eq_prod]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

private noncomputable def euc1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x.ofLp 0
  invFun r := EuclideanSpace.single 0 r
  left_inv x := by ext i; fin_cases i; simp [EuclideanSpace.single]
  right_inv r := by simp [EuclideanSpace.single]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  norm_map' x := by change |x.ofLp 0| = ‖x‖; rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private noncomputable def fromCoords1 (x y τ : ℝ) : HeisenbergGroupN 1 :=
  ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y, τ⟩

private noncomputable def coordsEquiv1 : ℝ × ℝ × ℝ ≃ᵐ HeisenbergGroupN 1 :=
  (euc1EquivReal.symm.toHomeomorph.toMeasurableEquiv.prodCongr
    (euc1EquivReal.symm.toHomeomorph.toMeasurableEquiv.prodCongr
      (MeasurableEquiv.refl ℝ))).trans measurableEquivProd.symm

private theorem continuous_coordsEquiv1 :
    Continuous (coordsEquiv1 : ℝ × ℝ × ℝ → HeisenbergGroupN 1) :=
  homeomorphProd.symm.continuous.comp ((euc1EquivReal.symm.continuous.comp continuous_fst).prodMk
    ((euc1EquivReal.symm.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))

private theorem continuous_coordsEquiv1_symm :
    Continuous (coordsEquiv1.symm : HeisenbergGroupN 1 → ℝ × ℝ × ℝ) :=
  (euc1EquivReal.continuous.comp (continuous_fst.comp homeomorphProd.continuous)).prodMk
    ((euc1EquivReal.continuous.comp
      (continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous))).prodMk
      (continuous_snd.comp (continuous_snd.comp homeomorphProd.continuous)))

private theorem continuous_fromCoords1_comp {X : Type*} [TopologicalSpace X]
    {fx fy fτ : X → ℝ} (hfx : Continuous fx) (hfy : Continuous fy) (hfτ : Continuous fτ) :
    Continuous (fun z : X ↦ fromCoords1 (fx z) (fy z) (fτ z)) :=
  continuous_coordsEquiv1.comp (hfx.prodMk (hfy.prodMk hfτ))

private theorem measurePreserving_coordsEquiv1 :
    MeasurePreserving coordsEquiv1 (volume : Measure (ℝ × ℝ × ℝ))
      (volume : Measure (HeisenbergGroupN 1)) := by
  have hheis : MeasurePreserving measurableEquivProd.symm
      (volume : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ))
      (volume : Measure (HeisenbergGroupN 1)) := by
    rw [volume_def]; exact measurableEquivProd.symm.measurable.measurePreserving volume
  exact hheis.comp (euc1EquivReal.symm.measurePreserving.prod
    (euc1EquivReal.symm.measurePreserving.prod (MeasurePreserving.id volume)))

private theorem integral_heisenberg1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : HeisenbergGroupN 1 → E) :
    ∫ η : HeisenbergGroupN 1, g η = ∫ p : ℝ × ℝ × ℝ, g (fromCoords1 p.1 p.2.1 p.2.2) := by
  rw [← measurePreserving_coordsEquiv1.integral_comp coordsEquiv1.measurableEmbedding]; rfl

private theorem exists_box_bound_of_compactSupport (f : C_c(HeisenbergGroupN 1, ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧
      (∀ η : HeisenbergGroupN 1, ‖f η‖ ≤ M) ∧
      (∀ x y τ : ℝ, (|x| > R ∨ |y| > R ∨ |τ| > R) → f (fromCoords1 x y τ) = 0) := by
  have hcomp : IsCompact (coordsEquiv1.symm '' tsupport (f : HeisenbergGroupN 1 → ℂ)) :=
    f.hasCompactSupport.isCompact.image continuous_coordsEquiv1_symm
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  let R : ℝ := max R₀ 1
  obtain ⟨M₀, hM₀⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), max M₀ 0, le_max_right M₀ 0,
    fun η ↦ (hM₀ η).trans (le_max_left _ _), ?_⟩
  intro x y τ hgt
  by_contra hne
  have hmem_img : (x, y, τ) ∈ coordsEquiv1.symm '' tsupport (f : HeisenbergGroupN 1 → ℂ) :=
    ⟨fromCoords1 x y τ, subset_tsupport _ (Function.mem_support.mpr hne),
      coordsEquiv1.symm_apply_apply (x, y, τ)⟩
  have hdist : ‖(x, y, τ)‖ ≤ R₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem_img
  have hleR : ‖(x, y, τ)‖ ≤ R := hdist.trans (le_max_left R₀ 1)
  have hx : |x| ≤ R := (le_max_left _ _).trans hleR
  have hy : |y| ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hleR
  have hτ : |τ| ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hleR
  rcases hgt with h | h | h <;> linarith

private theorem hasCompactSupport_comp_coordsEquiv1 (f : C_c(HeisenbergGroupN 1, ℂ)) :
    HasCompactSupport (fun p : ℝ × ℝ × ℝ ↦ f (fromCoords1 p.1 p.2.1 p.2.2)) := by
  obtain ⟨R, _, _, _, _, hzero⟩ := exists_box_bound_of_compactSupport f
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))) ?_
  rintro ⟨x, y, τ⟩ hne
  by_contra hnot
  simp only [Set.mem_prod, not_and_or] at hnot
  rcases hnot with hx | hy | hτ
  · exact hne (hzero x y τ (Or.inl (abs_gt_of_notMem_Icc hx)))
  · exact hne (hzero x y τ (Or.inr (Or.inl (abs_gt_of_notMem_Icc hy))))
  · exact hne (hzero x y τ (Or.inr (Or.inr (abs_gt_of_notMem_Icc hτ))))

/-- 1D Plancherel identity on `ℝ` for `L¹ ∩ L²` complex functions, derived from `TauCeti`'s
`MeasureTheory.Integrable.eLpNorm_fourier_two_eq`. -/
private theorem integral_norm_sq_fourier_eq {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hf₂ : MemLp (𝓕 g) 2 := hg.memLp_fourier_two hg₂
  have hsq : (eLpNorm (𝓕 g) 2 volume) ^ 2 = (eLpNorm g 2 volume) ^ 2 := by
    rw [hg.eLpNorm_fourier_two_eq hg₂]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf₂.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg₂.aestronglyMeasurable]
    at hsq
  simp only [ENNReal.toReal_ofNat, one_div] at hsq
  have hpow : ∀ a : ℝ≥0∞, (a ^ ((2 : ℝ)⁻¹)) ^ 2 = a := by
    intro a
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hlin : ∫⁻ ξ : ℝ, ‖𝓕 g ξ‖ₑ ^ 2 = ∫⁻ x : ℝ, ‖g x‖ₑ ^ 2 := by
    simpa only [ENNReal.rpow_ofNat] using (hpow _).symm.trans (hsq.trans (hpow _))
  have hof : ENNReal.ofReal (∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2) = ENNReal.ofReal (∫ x : ℝ, ‖g x‖ ^ 2) := by
    rw [ofReal_integral_norm_sq_eq_lintegral (integrable_sq_norm_of_memLp_aux hf₂),
      ofReal_integral_norm_sq_eq_lintegral (integrable_sq_norm_of_memLp_aux hg₂), hlin]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hof

/-- Explicit exponential formula for the 1D Fourier transform `𝓕 g ξ` on `ℝ → ℂ`. -/
private theorem fourier_real_eq (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 g ξ = ∫ x : ℝ, g x * Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

end Coordinates

section SchrodingerKernel

/-- The Schrödinger integral kernel on `ℝ × ℝ` associated to a compactly supported continuous
function `f : C_c(HeisenbergGroupN 1, ℂ)` at frequency `t : ℝ`:
\[
  K_{t, f}(w, u)
  = \int_{\mathbb{R}} \int_{\mathbb{R}} f(w - u, y, \tau)\,
    e^{i(\frac{\pi}{2} t \tau - \pi t y (w + u))}\, d\tau\, dy.
\] -/
noncomputable def schrodingerKernel (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ)) (p : ℝ × ℝ) : ℂ :=
  ∫ y : ℝ, ∫ τ : ℝ,
    f ⟨EuclideanSpace.single 0 (p.1 - p.2), EuclideanSpace.single 0 y, τ⟩ *
      Complex.exp (((Real.pi / 2 * t * τ - Real.pi * t * y * (p.1 + p.2) : ℝ) : ℂ) * Complex.I)

/-- Definitional formula for `PaperLib.HeisenbergGroupN.schrodingerKernel`. -/
theorem schrodingerKernel_def (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ)) (p : ℝ × ℝ) :
    schrodingerKernel t f p =
      ∫ y : ℝ, ∫ τ : ℝ,
        f ⟨EuclideanSpace.single 0 (p.1 - p.2), EuclideanSpace.single 0 y, τ⟩ *
          Complex.exp (((Real.pi / 2 * t * τ - Real.pi * t * y * (p.1 + p.2) : ℝ) : ℂ) *
            Complex.I) := by
  rfl

/-- The Schrödinger integral kernel of the zero function vanishes identically. -/
@[simp]
theorem schrodingerKernel_zero (t : ℝ) (p : ℝ × ℝ) :
    schrodingerKernel t 0 p = 0 := by
  simp [schrodingerKernel]

/-- Partial central Fourier transform `g_t(a, y) = ∫ τ, f(a, y, τ) exp(i (π / 2) t τ)`. -/
private noncomputable def partialCentralFourier (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ))
    (a y : ℝ) : ℂ :=
  ∫ τ : ℝ, f (fromCoords1 a y τ) *
    Complex.exp (((Real.pi / 2 * t * τ : ℝ) : ℂ) * Complex.I)

private theorem continuous_uncurry_partialCentralFourier (f : C_c(HeisenbergGroupN 1, ℂ)) :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ partialCentralFourier q.1 f q.2.1 q.2.2) := by
  obtain ⟨R, _, M, _, hMbound, hzero⟩ := exists_box_bound_of_compactSupport f
  let bound : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun _ ↦ M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · intro q
    exact ((f.continuous.comp (continuous_fromCoords1_comp continuous_const continuous_const
      continuous_id)).mul (by fun_prop)).aestronglyMeasurable
  · intro q
    refine Eventually.of_forall fun τ ↦ ?_
    dsimp only [bound]
    by_cases hτ : τ ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hτ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hMbound _
    · rw [Set.indicator_of_notMem hτ,
        hzero q.2.1 q.2.2 τ (Or.inr (Or.inr (abs_gt_of_notMem_Icc hτ))), zero_mul, norm_zero]
  · refine Eventually.of_forall fun τ ↦ ?_
    exact (f.continuous.comp (continuous_fromCoords1_comp
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
      continuous_const)).mul (by fun_prop)

private theorem continuous_partialCentralFourier (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ)) :
    Continuous (Function.uncurry (partialCentralFourier t f)) :=
  (continuous_uncurry_partialCentralFourier f).comp (continuous_const.prodMk continuous_id)

private theorem partialCentralFourier_eq_zero_of_gt (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ))
    {R : ℝ} (hzero : ∀ x y τ : ℝ, (|x| > R ∨ |y| > R ∨ |τ| > R) → f (fromCoords1 x y τ) = 0)
    {a y : ℝ} (hgt : |a| > R ∨ |y| > R) :
    partialCentralFourier t f a y = 0 := by
  unfold partialCentralFourier
  refine integral_eq_zero_of_ae (Eventually.of_forall fun τ ↦ ?_)
  dsimp only [Pi.zero_apply]
  rcases hgt with ha | hy
  · rw [hzero a y τ (Or.inl ha), zero_mul]
  · rw [hzero a y τ (Or.inr (Or.inl hy)), zero_mul]

private theorem norm_integral_le_of_support_Icc {R M : ℝ} (hR : 0 < R) {h : ℝ → ℂ}
    (hcont : Continuous h) (hbound : ∀ x, ‖h x‖ ≤ M) (hsupp : ∀ x, x ∉ Set.Icc (-R) R → h x = 0) :
    ‖∫ x : ℝ, h x‖ ≤ (2 * R) * M := by
  have heq : h = Set.indicator (Set.Icc (-R) R) h := by
    ext x; by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hsupp x hx]
  rw [heq, integral_indicator measurableSet_Icc]
  calc ‖∫ x in Set.Icc (-R) R, h x‖
      ≤ ∫ x in Set.Icc (-R) R, ‖h x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Icc (-R) R, M :=
        setIntegral_mono_on hcont.norm.integrableOn_Icc (integrableOn_const (by simp))
          measurableSet_Icc fun x _ ↦ hbound x
    _ = (2 * R) * M := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring

private theorem norm_partialCentralFourier_le (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ))
    {R M : ℝ} (hR : 0 < R) (hMbound : ∀ η, ‖f η‖ ≤ M)
    (hzero : ∀ x y τ : ℝ, (|x| > R ∨ |y| > R ∨ |τ| > R) → f (fromCoords1 x y τ) = 0)
    (a y : ℝ) :
    ‖partialCentralFourier t f a y‖ ≤ (2 * R) * M :=
  norm_integral_le_of_support_Icc hR
    ((f.continuous.comp (continuous_fromCoords1_comp continuous_const continuous_const
      continuous_id)).mul (by fun_prop))
    (fun τ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hMbound _)
    (fun τ hτ ↦ by rw [hzero a y τ (Or.inr (Or.inr (abs_gt_of_notMem_Icc hτ))), zero_mul])

private theorem schrodingerKernel_eq_integral_partialCentralFourier
    (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ)) (p : ℝ × ℝ) :
    schrodingerKernel t f p =
      ∫ y : ℝ, partialCentralFourier t f (p.1 - p.2) y *
        Complex.exp (((-Real.pi * t * y * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) := by
  rw [schrodingerKernel_def]
  congr 1; ext y; rw [partialCentralFourier, ← integral_mul_const]; congr 1; ext τ
  have hexp :
      Complex.exp (((Real.pi / 2 * t * τ - Real.pi * t * y * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / 2 * t * τ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-Real.pi * t * y * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  change f (fromCoords1 (p.1 - p.2) y τ) * _ = _
  rw [hexp, ← mul_assoc]

private theorem continuous_schrodingerKernel (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ)) :
    Continuous (schrodingerKernel t f) := by
  obtain ⟨R, hR, M, _, hMbound, hzero⟩ := exists_box_bound_of_compactSupport f
  rw [funext (schrodingerKernel_eq_integral_partialCentralFourier t f)]
  let bound : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun _ ↦ (2 * R) * M)
  refine continuous_of_dominated (bound := bound)
    (fun _ ↦ (((continuous_partialCentralFourier t f).comp
      (continuous_const.prodMk continuous_id)).mul (by fun_prop)).aestronglyMeasurable)
    (fun p ↦ Eventually.of_forall fun y ↦ ?_)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall fun _ ↦ ((continuous_partialCentralFourier t f).comp
      ((continuous_fst.sub continuous_snd).prodMk continuous_const)).mul (by fun_prop))
  dsimp only [bound]
  by_cases hy : y ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hy, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_partialCentralFourier_le t f hR hMbound hzero _ _
  · rw [Set.indicator_of_notMem hy,
      partialCentralFourier_eq_zero_of_gt t f hzero (Or.inr (abs_gt_of_notMem_Icc hy)),
      zero_mul, norm_zero]

private theorem schrodingerKernel_bound (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : ℝ × ℝ, ‖schrodingerKernel t f p‖ ≤
        Set.indicator (Set.Icc (-R) R) (fun _ ↦ C) (p.1 - p.2) := by
  obtain ⟨R, hR, M, hM, hMbound, hzero⟩ := exists_box_bound_of_compactSupport f
  refine ⟨R, hR, (2 * R) * ((2 * R) * M), by positivity, fun p ↦ ?_⟩
  rw [schrodingerKernel_eq_integral_partialCentralFourier]
  by_cases ha : p.1 - p.2 ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem ha]
    exact norm_integral_le_of_support_Icc hR
      (((continuous_partialCentralFourier t f).comp
        (continuous_const.prodMk continuous_id)).mul (by fun_prop))
      (fun y ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact norm_partialCentralFourier_le t f hR hMbound hzero _ _)
      (fun y hy ↦ by
        rw [partialCentralFourier_eq_zero_of_gt t f hzero (Or.inr (abs_gt_of_notMem_Icc hy)),
          zero_mul])
  · rw [Set.indicator_of_notMem ha]
    have h0 : ∫ y : ℝ, partialCentralFourier t f (p.1 - p.2) y *
        Complex.exp (((-Real.pi * t * y * (p.1 + p.2) : ℝ) : ℂ) * Complex.I) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [partialCentralFourier_eq_zero_of_gt t f hzero (Or.inl (abs_gt_of_notMem_Icc ha)),
        zero_mul]
    rw [h0, norm_zero]

private theorem measurePreserving_shearSub :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) := by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm hs, Measure.prod_apply_symm (hm hs)]
  refine lintegral_congr fun y ↦ ?_
  have hsec : MeasurableSet {x : ℝ | (x, y) ∈ s} :=
    hs.preimage (measurable_id.prodMk measurable_const)
  simpa [Set.preimage] using
    (measurePreserving_sub_right (volume : Measure ℝ) y).measure_preimage hsec.nullMeasurableSet

private theorem aestronglyMeasurable_comp_sub (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (φ : ℝ → ℂ) (p.1 - p.2)) (volume.prod volume) :=
  (Lp.aestronglyMeasurable φ).comp_fst.comp_measurePreserving measurePreserving_shearSub

private theorem lintegral_enorm_mul_shift_le (ψ φ : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) :
    ∫⁻ w : ℝ, ‖(ψ : ℝ → ℂ) w‖ₑ * ‖(φ : ℝ → ℂ) (w - x)‖ₑ ≤ ‖ψ‖ₑ * ‖φ‖ₑ := by
  have hshift_meas : AEStronglyMeasurable (fun w : ℝ ↦ (φ : ℝ → ℂ) (w - x)) volume :=
    (Lp.aestronglyMeasurable φ).comp_measurePreserving (measurePreserving_sub_right volume x)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (Lp.aestronglyMeasurable ψ).eNorm hshift_meas.eNorm
  have h1 : (∫⁻ w : ℝ, ‖(ψ : ℝ → ℂ) w‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ = ‖ψ‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable ψ)]
    simp
  have h2 : (∫⁻ w : ℝ, ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ = ‖φ‖ₑ := by
    have hmp := (measurePreserving_sub_right volume x).lintegral_comp_emb
      (measurableEmbedding_subRight x) (fun u : ℝ ↦ ‖(φ : ℝ → ℂ) u‖ₑ ^ (2 : ℝ))
    rw [hmp, Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable φ)]
    simp
  simpa only [Pi.mul_apply, one_div, h1, h2] using hholder

private theorem memLp_integral_schrodingerKernel (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ))
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun w : ℝ ↦ ∫ u : ℝ, schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u) 2 volume := by
  obtain ⟨R, hR, C, hC, hKbound⟩ := schrodingerKernel_bound t f
  have hmeas : AEStronglyMeasurable
      (fun w : ℝ ↦ ∫ u : ℝ, schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u) volume :=
    ((continuous_schrodingerKernel t f).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable φ).comp_snd).integral_prod_right'
  have hpt : ∀ w : ℝ,
      ‖∫ u : ℝ, schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * R * C ^ 2) *
          ∫⁻ x : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
            ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ 2 := by
    intro w
    have h1 := eNorm_integral_le_lintegral_eNorm
      (μ := (volume : Measure ℝ)) (fun u ↦ schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u)
    have h2 :
        ∫⁻ u : ℝ, ‖schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u‖ₑ ≤
          ∫⁻ x : ℝ, ENNReal.ofReal (Set.indicator (Set.Icc (-R) R) (fun _ ↦ C) x) *
            (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
              ‖(φ : ℝ → ℂ) (w - x)‖ₑ) := by
      rw [← lintegral_sub_left_eq_self
        (fun u ↦ ‖schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u‖ₑ) w]
      refine lintegral_mono fun x ↦ ?_
      rw [eNorm_mul]
      have hb := hKbound (w, w - x)
      simp only [sub_sub_cancel] at hb
      by_cases hx : x ∈ Set.Icc (-R) R
      · simp only [Set.indicator_of_mem hx, one_mul]
        rw [← ofReal_norm_eq_eNorm_aux]
        have hb' : ENNReal.ofReal ‖schrodingerKernel t f (w, w - x)‖ ≤ ENNReal.ofReal C :=
          ENNReal.ofReal_le_ofReal (by simpa [hx] using hb)
        gcongr
      · simp only [Set.indicator_of_notMem hx, ENNReal.ofReal_zero, zero_mul]
        have h0 : schrodingerKernel t f (w, w - x) = 0 :=
          norm_le_zero_iff.mp (by simpa [hx] using hb)
        simp [h0]
    have h3 :
        ∫⁻ x : ℝ, ENNReal.ofReal (Set.indicator (Set.Icc (-R) R) (fun _ ↦ C) x) *
            (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x * ‖(φ : ℝ → ℂ) (w - x)‖ₑ) ≤
          (∫⁻ x : ℝ, ENNReal.ofReal (Set.indicator (Set.Icc (-R) R) (fun _ ↦ C) x) ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2) *
          (∫⁻ x : ℝ, (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
            ‖(φ : ℝ → ℂ) (w - x)‖ₑ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hmeas_a : AEMeasurable
          (fun x : ℝ ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-R) R) (fun _ ↦ C) x)) volume :=
        (measurable_const.indicator measurableSet_Icc).ennreal_ofReal.aemeasurable
      have hmeas_b : AEMeasurable
          (fun x : ℝ ↦ Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
            ‖(φ : ℝ → ℂ) (w - x)‖ₑ) volume :=
        (measurable_const.indicator measurableSet_Icc).aemeasurable.mul
          ((Lp.aestronglyMeasurable φ).comp_measurePreserving
            (measurePreserving_sub_left_real w)).eNorm
      simpa only [Pi.mul_apply, one_div] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hmeas_a hmeas_b
    have hsq_mono := pow_le_pow_left' ((h1.trans h2).trans h3) 2
    rw [mul_pow] at hsq_mono
    have hrpow_sq : ∀ a : ℝ≥0∞, (a ^ ((1 : ℝ) / 2)) ^ 2 = a := fun a ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [hrpow_sq, hrpow_sq] at hsq_mono
    have hind1 :
        ∫⁻ x : ℝ, ENNReal.ofReal (Set.indicator (Set.Icc (-R) R) (fun _ ↦ C) x) ^ (2 : ℝ) =
          ENNReal.ofReal (2 * R * C ^ 2) := by
      have heq : (fun x : ℝ ↦
          ENNReal.ofReal (Set.indicator (Set.Icc (-R) R) (fun _ ↦ C) x) ^ (2 : ℝ)) =
          Set.indicator (Set.Icc (-R) R) (fun _ ↦ ENNReal.ofReal (C ^ 2)) := by
        ext x; by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx, ENNReal.rpow_ofNat,
          ENNReal.ofReal_pow hC]
      rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        ← ENNReal.ofReal_mul (sq_nonneg C)]
      congr 1; ring
    have hind2 : ∀ x : ℝ,
        (Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x * ‖(φ : ℝ → ℂ) (w - x)‖ₑ) ^
            (2 : ℝ) =
          Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
            ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ 2 := fun x ↦ by
      by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx, ENNReal.rpow_ofNat]
    simpa only [hind1, hind2] using hsq_mono
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hswap :
      (∫⁻ w : ℝ, ∫⁻ x : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
          ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ 2) =
        ∫⁻ x : ℝ, ∫⁻ w : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
          ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ 2 :=
    lintegral_lintegral_swap
      (((measurable_const.indicator measurableSet_Icc).comp measurable_snd).aemeasurable.mul
        ((aestronglyMeasurable_comp_sub φ).eNorm.pow_const 2))
  have hinner_val :
      (∫⁻ x : ℝ, ∫⁻ w : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
          ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ 2) =
        ENNReal.ofReal (2 * R) * ‖φ‖ₑ ^ 2 := by
    have hshift : ∀ x : ℝ,
        (∫⁻ w : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
            ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ 2) =
          Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x * ‖φ‖ₑ ^ 2 := fun x ↦ by
      rw [lintegral_const_mul' _ _ (by by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx]),
        lintegral_sub_right_eq_self (fun u ↦ ‖(φ : ℝ → ℂ) u‖ₑ ^ 2) x,
        ← MeasureTheory.enorm_sq_Lp_two φ]
    simp_rw [hshift]
    rw [lintegral_mul_const'' _ (measurable_const.indicator measurableSet_Icc).aemeasurable,
      lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc]
    congr 2; ring
  calc ∫⁻ w : ℝ, ‖∫ u : ℝ, schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * R * C ^ 2) *
          ∫⁻ w : ℝ, ∫⁻ x : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ (1 : ℝ≥0∞)) x *
            ‖(φ : ℝ → ℂ) (w - x)‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono hpt
    _ = ENNReal.ofReal (2 * R * C ^ 2) * (ENNReal.ofReal (2 * R) * ‖φ‖ₑ ^ 2) := by
        rw [hswap, hinner_val]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top eNorm_lt_top))

/-- **Integral-kernel representation of the integrated Schrödinger operator**: if `Tφ ∈ L²(ℝ)`
satisfies the weak integrated Schrödinger formula for `f : C_c(HeisenbergGroupN 1, ℂ)` and
`φ ∈ L²(ℝ)`, then `(Tφ : ℝ → ℂ) =ᵐ[volume] fun w ↦ ∫ u, schrodingerKernel t f (w, u) * φ u`. -/
theorem ae_eq_integral_schrodingerKernel (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ))
    (φ Tφ : Lp ℂ 2 (volume : Measure ℝ))
    (hTφ : ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      ⟪ψ, Tφ⟫_ℂ = ∫ η : HeisenbergGroupN 1, f η *
        ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
          (Complex.exp (((Real.pi / 2 * t * η.τ + Real.pi * t * η.y.ofLp 0 * η.x.ofLp 0 -
            2 * Real.pi * t * η.y.ofLp 0 * w : ℝ) : ℂ) * Complex.I) *
            (φ : ℝ → ℂ) (w - η.x.ofLp 0))) :
    (Tφ : ℝ → ℂ) =ᵐ[volume] fun w ↦ ∫ u : ℝ, schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u := by
  let g : ℝ → ℂ := fun w ↦ ∫ u : ℝ, schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u
  have hg_mem : MemLp g 2 volume := memLp_integral_schrodingerKernel t f φ
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp g
  have hEq : Tφ = G := by
    refine ext_inner_left ℂ fun ψ ↦ ?_
    rw [hTφ ψ, L2.inner_def]
    have hinnerG :
        (∫ w : ℝ, ⟪(ψ : ℝ → ℂ) w, (G : ℝ → ℂ) w⟫_ℂ) =
          ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) * g w := by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with w hw
      rw [hw]
      simp [RCLike.inner_apply, mul_comm]
    rw [hinnerG]
    let Φ : (ℝ × ℝ × ℝ) × ℝ → ℂ := fun q ↦
      f (fromCoords1 q.1.1 q.1.2.1 q.1.2.2) *
        (starRingEnd ℂ ((ψ : ℝ → ℂ) q.2) *
          (Complex.exp (((Real.pi / 2 * t * q.1.2.2 + Real.pi * t * q.1.2.1 * q.1.1 -
            2 * Real.pi * t * q.1.2.1 * q.2 : ℝ) : ℂ) * Complex.I) *
            (φ : ℝ → ℂ) (q.2 - q.1.1)))
    have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) := by
      have hφ_m : AEStronglyMeasurable
          (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (φ : ℝ → ℂ) (q.2 - q.1.1)) (volume.prod volume) := by
        have h1 : MeasurePreserving (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ (q.2, q.1))
            (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
        have h2 : MeasurePreserving (fun r : ℝ × (ℝ × ℝ × ℝ) ↦ ((r.1, r.2.1), r.2.2))
            (volume.prod volume) ((volume.prod volume).prod (volume.prod volume)) := by
          rw [show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod (volume.prod volume) by
            simp [Measure.volume_eq_prod]]
          exact (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
            (volume.prod volume)).symm (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ × ℝ))
        exact (aestronglyMeasurable_comp_sub φ).comp_fst.comp_measurePreserving (h2.comp h1)
      have hf_m : AEStronglyMeasurable
          (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ f (fromCoords1 q.1.1 q.1.2.1 q.1.2.2))
          (volume.prod volume) :=
        (f.continuous.comp (continuous_coordsEquiv1.comp continuous_fst)).aestronglyMeasurable
      have hψ_m : AEStronglyMeasurable
          (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ starRingEnd ℂ ((ψ : ℝ → ℂ) q.2)) (volume.prod volume) :=
        Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ).comp_snd
      exact hf_m.mul (hψ_m.mul ((Continuous.aestronglyMeasurable (by fun_prop)).mul hφ_m))
    have hΦ_int : Integrable Φ (volume.prod volume) := by
      refine ⟨hΦ_meas, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hΦ_meas.eNorm]
      have hinner_le : ∀ p : ℝ × ℝ × ℝ,
          ∫⁻ w : ℝ, ‖Φ (p, w)‖ₑ ≤ ‖f (fromCoords1 p.1 p.2.1 p.2.2)‖ₑ * (‖ψ‖ₑ * ‖φ‖ₑ) := fun p ↦ by
        have heq : (fun w : ℝ ↦ ‖Φ (p, w)‖ₑ) =
            fun w : ℝ ↦ ‖f (fromCoords1 p.1 p.2.1 p.2.2)‖ₑ *
              (‖(ψ : ℝ → ℂ) w‖ₑ * ‖(φ : ℝ → ℂ) (w - p.1)‖ₑ) := by
          ext w; dsimp only [Φ]
          rw [eNorm_mul, eNorm_mul, eNorm_mul, eNorm_conj_aux, eNorm_exp_ofReal_mul_I, one_mul]
        rw [heq, lintegral_const_mul' _ _ eNorm_ne_top]
        have hle := lintegral_enorm_mul_shift_le ψ φ p.1
        gcongr
      have hf_int : Integrable (fun p : ℝ × ℝ × ℝ ↦ f (fromCoords1 p.1 p.2.1 p.2.2)) volume :=
        (f.continuous.comp continuous_coordsEquiv1).integrable_of_hasCompactSupport
          (hasCompactSupport_comp_coordsEquiv1 f)
      calc ∫⁻ p : ℝ × ℝ × ℝ, ∫⁻ w : ℝ, ‖Φ (p, w)‖ₑ
          ≤ (∫⁻ p : ℝ × ℝ × ℝ, ‖f (fromCoords1 p.1 p.2.1 p.2.2)‖ₑ) * (‖ψ‖ₑ * ‖φ‖ₑ) := by
            rw [← lintegral_mul_const' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
            exact lintegral_mono hinner_le
        _ < ⊤ := ENNReal.mul_lt_top hf_int.2 (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
    have hLHS :
        (∫ η : HeisenbergGroupN 1, f η *
          ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
            (Complex.exp (((Real.pi / 2 * t * η.τ + Real.pi * t * η.y.ofLp 0 * η.x.ofLp 0 -
              2 * Real.pi * t * η.y.ofLp 0 * w : ℝ) : ℂ) * Complex.I) *
              (φ : ℝ → ℂ) (w - η.x.ofLp 0))) =
          ∫ w : ℝ, ∫ p : ℝ × ℝ × ℝ, Φ (p, w) := by
      rw [integral_heisenberg1]
      have hpush :
          (fun p : ℝ × ℝ × ℝ ↦ f (fromCoords1 p.1 p.2.1 p.2.2) *
            ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
              (Complex.exp (((Real.pi / 2 * t * (fromCoords1 p.1 p.2.1 p.2.2).τ +
                Real.pi * t * (fromCoords1 p.1 p.2.1 p.2.2).y.ofLp 0 *
                  (fromCoords1 p.1 p.2.1 p.2.2).x.ofLp 0 -
                2 * Real.pi * t * (fromCoords1 p.1 p.2.1 p.2.2).y.ofLp 0 * w : ℝ) : ℂ) *
                Complex.I) * (φ : ℝ → ℂ) (w - (fromCoords1 p.1 p.2.1 p.2.2).x.ofLp 0))) =
            fun p : ℝ × ℝ × ℝ ↦ ∫ w : ℝ, Φ (p, w) := by
        ext p
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        simp [Φ, fromCoords1, EuclideanSpace.single]
      rw [hpush]
      exact integral_integral_swap hΦ_int
    rw [hLHS]
    refine integral_congr_ae ?_
    filter_upwards [hΦ_int.prod_left_ae] with w hw_int
    rw [Measure.volume_eq_prod] at hw_int ⊢
    rw [integral_prod _ hw_int]
    have hinner_x : ∀ x : ℝ,
        (∫ r : ℝ × ℝ, Φ ((x, r), w)) =
          starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
            (schrodingerKernel t f (w, w - x) * (φ : ℝ → ℂ) (w - x)) := fun x ↦ by
      have hfactor : (fun r : ℝ × ℝ ↦ Φ ((x, r), w)) = fun r : ℝ × ℝ ↦
          starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
            ((f (fromCoords1 x r.1 r.2) *
              Complex.exp (((Real.pi / 2 * t * r.2 - Real.pi * t * r.1 * (w + (w - x)) : ℝ) : ℂ) *
                Complex.I)) * (φ : ℝ → ℂ) (w - x)) := by
        ext ⟨y, τ⟩
        have hphase :
            Real.pi / 2 * t * τ + Real.pi * t * y * x - 2 * Real.pi * t * y * w =
              Real.pi / 2 * t * τ - Real.pi * t * y * (w + (w - x)) := by ring
        simp only [Φ, hphase]; ring
      rw [hfactor, integral_const_mul, integral_mul_const]
      congr 2
      have hf_r_int : Integrable
          (fun r : ℝ × ℝ ↦ f (fromCoords1 x r.1 r.2) *
            Complex.exp (((Real.pi / 2 * t * r.2 - Real.pi * t * r.1 * (w + (w - x)) : ℝ) : ℂ) *
              Complex.I)) (volume.prod volume) := by
        obtain ⟨R, _, M, _, hMbound, hzero⟩ := exists_box_bound_of_compactSupport f
        refine Integrable.mono'
          (g := Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) (fun _ ↦ M))
          ((integrableOn_const (measure_Icc_prod_Icc_ne_top R)).integrable_indicator
            (measurableSet_Icc.prod measurableSet_Icc))
          (((f.continuous.comp (continuous_fromCoords1_comp continuous_const continuous_fst
            continuous_snd)).mul (by fun_prop)).aestronglyMeasurable) ?_
        refine Eventually.of_forall fun ⟨y, τ⟩ ↦ ?_
        by_cases hmem : (y, τ) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hMbound _
        · rw [Set.indicator_of_notMem hmem]
          rw [Set.mem_prod, not_and_or] at hmem
          rcases hmem with hy | hτ
          · rw [hzero x y τ (Or.inr (Or.inl (abs_gt_of_notMem_Icc hy))), zero_mul, norm_zero]
          · rw [hzero x y τ (Or.inr (Or.inr (abs_gt_of_notMem_Icc hτ))), zero_mul, norm_zero]
      rw [Measure.volume_eq_prod, integral_prod _ hf_r_int, schrodingerKernel_def]
      simp only [sub_sub_cancel, fromCoords1]
    simp_rw [hinner_x]
    rw [integral_const_mul]
    congr 1
    exact integral_sub_left_eq_self (fun u ↦ schrodingerKernel t f (w, u) * (φ : ℝ → ℂ) u) volume w
  rw [hEq]
  exact hg_mem.coeFn_toLp

private theorem schrodingerKernel_eq_fourier {t : ℝ} (f : C_c(HeisenbergGroupN 1, ℂ)) (a b : ℝ) :
    schrodingerKernel t f ((a + b) / 2, (b - a) / 2) =
      𝓕 (partialCentralFourier t f a) (t / 2 * b) := by
  rw [schrodingerKernel_eq_integral_partialCentralFourier, fourier_real_eq]
  have h1 : (a + b) / 2 - (b - a) / 2 = a := by ring
  have h2 : (a + b) / 2 + (b - a) / 2 = b := by ring
  rw [h1, h2]
  congr 1; ext y; congr 2; push_cast; ring

private theorem integrable_partialCentralFourier_slice (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ))
    (a : ℝ) :
    Integrable (partialCentralFourier t f a) volume ∧
      MemLp (partialCentralFourier t f a) 2 volume := by
  obtain ⟨R, _, _, _, _, hzero⟩ := exists_box_bound_of_compactSupport f
  have hcont : Continuous (partialCentralFourier t f a) :=
    (continuous_partialCentralFourier t f).comp (continuous_const.prodMk continuous_id)
  have hsupp : HasCompactSupport (partialCentralFourier t f a) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro y hy
    by_contra hnot
    exact hy (partialCentralFourier_eq_zero_of_gt t f hzero (Or.inr (abs_gt_of_notMem_Icc hnot)))
  exact ⟨hcont.integrable_of_hasCompactSupport hsupp, hcont.memLp_of_hasCompactSupport hsupp⟩

private theorem integrable_norm_sq_partialCentralFourier (t : ℝ) (f : C_c(HeisenbergGroupN 1, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ ‖partialCentralFourier t f p.1 p.2‖ ^ 2)
      (volume.prod volume) := by
  obtain ⟨R, _, _, _, _, hzero⟩ := exists_box_bound_of_compactSupport f
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖partialCentralFourier t f p.1 p.2‖ ^ 2) :=
    ((continuous_partialCentralFourier t f).norm).pow 2
  have hsupp : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖partialCentralFourier t f p.1 p.2‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) ?_
    rintro ⟨a, y⟩ hne
    by_contra hnot
    rw [Set.mem_prod, not_and_or] at hnot
    rcases hnot with ha | hy
    · exact hne (by simp [partialCentralFourier_eq_zero_of_gt t f hzero
        (Or.inl (abs_gt_of_notMem_Icc ha))])
    · exact hne (by simp [partialCentralFourier_eq_zero_of_gt t f hzero
        (Or.inr (abs_gt_of_notMem_Icc hy))])
  rw [← Measure.volume_eq_prod]
  exact hcont.integrable_of_hasCompactSupport hsupp

private theorem lintegral_norm_sq_schrodingerKernel_eq {t : ℝ} (ht : t ≠ 0)
    (f : C_c(HeisenbergGroupN 1, ℂ)) :
    (∫⁻ p : ℝ × ℝ, ‖schrodingerKernel t f p‖ₑ ^ 2 ∂(volume.prod volume)) =
      ENNReal.ofReal (|t|⁻¹ * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) := by
  have hcov :
      (∫⁻ p : ℝ × ℝ, ‖schrodingerKernel t f p‖ₑ ^ 2 ∂(volume.prod volume)) =
        ENNReal.ofReal (1 / 2) *
          ∫⁻ a : ℝ, ∫⁻ b : ℝ, ‖schrodingerKernel t f ((a + b) / 2, (b - a) / 2)‖ₑ ^ 2 := by
    rw [lintegral_prod _
      ((continuous_schrodingerKernel t f).aestronglyMeasurable.eNorm.pow_const 2)]
    have h1 : ∀ w : ℝ, (∫⁻ u : ℝ, ‖schrodingerKernel t f (w, u)‖ₑ ^ 2) =
        ∫⁻ a : ℝ, ‖schrodingerKernel t f (w, w - a)‖ₑ ^ 2 := fun w ↦
      (lintegral_sub_left_eq_self (fun u ↦ ‖schrodingerKernel t f (w, u)‖ₑ ^ 2) w).symm
    simp_rw [h1]
    have hmeas_sub : AEMeasurable
        (Function.uncurry fun w a : ℝ ↦ ‖schrodingerKernel t f (w, w - a)‖ₑ ^ 2)
        (volume.prod volume) :=
      (((continuous_schrodingerKernel t f).comp
        (continuous_fst.prodMk (continuous_fst.sub continuous_snd))).aestronglyMeasurable.eNorm
        |>.pow_const 2)
    rw [lintegral_lintegral_swap hmeas_sub, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun a ↦ ?_
    let H : ℝ → ℝ≥0∞ := fun b ↦ ‖schrodingerKernel t f ((a + b) / 2, (b - a) / 2)‖ₑ ^ 2
    have h2 : ∀ w : ℝ, ‖schrodingerKernel t f (w, w - a)‖ₑ ^ 2 = H (2 * w - a) := fun w ↦ by
      dsimp only [H]
      rw [show (a + (2 * w - a)) / 2 = w by ring, show (2 * w - a - a) / 2 = w - a by ring]
    simp_rw [h2]
    rw [lintegral_comp_mul_left_real (fun s : ℝ ↦ H (s - a)) two_ne_zero,
      show |(2 : ℝ)⁻¹| = 1 / 2 by norm_num, lintegral_sub_right_eq_self H a]
  rw [hcov]
  have hinner : ∀ a : ℝ,
      (∫⁻ b : ℝ, ‖schrodingerKernel t f ((a + b) / 2, (b - a) / 2)‖ₑ ^ 2) =
        ENNReal.ofReal (2 * |t|⁻¹ * ∫ y : ℝ, ‖partialCentralFourier t f a y‖ ^ 2) := fun a ↦ by
    obtain ⟨h1, h2⟩ := integrable_partialCentralFourier_slice t f a
    have hfb_int := integrable_sq_norm_of_memLp_aux (h1.memLp_fourier_two h2)
    have hfb_eq :
        (∫⁻ b : ℝ, ‖schrodingerKernel t f ((a + b) / 2, (b - a) / 2)‖ₑ ^ 2) =
          ∫⁻ b : ℝ, ‖𝓕 (partialCentralFourier t f a) (t / 2 * b)‖ₑ ^ 2 :=
      lintegral_congr fun b ↦ by rw [schrodingerKernel_eq_fourier]
    rw [hfb_eq, lintegral_comp_mul_left_real
      (fun ξ : ℝ ↦ ‖𝓕 (partialCentralFourier t f a) ξ‖ₑ ^ 2) (div_ne_zero ht two_ne_zero),
      show |(t / 2)⁻¹| = 2 * |t|⁻¹ by
        rw [inv_div, abs_div, abs_of_pos two_pos, div_eq_mul_inv],
      ← ofReal_integral_norm_sq_eq_lintegral hfb_int, integral_norm_sq_fourier_eq h1 h2,
      ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hinner]
  have hpcf_int := integrable_norm_sq_partialCentralFourier t f
  rw [← ofReal_integral_eq_lintegral_ofReal (hpcf_int.integral_prod_left.const_mul (2 * |t|⁻¹))
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity), integral_const_mul, ← integral_prod _ hpcf_int,
    ← Measure.volume_eq_prod]
  congr 1; ring

/-- For every nonzero frequency `t ≠ 0` and every `f : C_c(HeisenbergGroupN 1, ℂ)`, the
Schrödinger integral kernel `schrodingerKernel t f` lies in `L²(ℝ × ℝ, ℂ)`. -/
theorem memLp_schrodingerKernel {t : ℝ} (ht : t ≠ 0) (f : C_c(HeisenbergGroupN 1, ℂ)) :
    MemLp (schrodingerKernel t f) 2 (volume.prod volume) := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (continuous_schrodingerKernel t f).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [lintegral_norm_sq_schrodingerKernel_eq ht f]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- **Squared `L²` norm of the Schrödinger integral kernel**: for `t ≠ 0` and
`f : C_c(HeisenbergGroupN 1, ℂ)`,
\[
  \iint_{\mathbb{R}^2} |K_{t, f}(w, u)|^2\, dw\, du
  = |t|^{-1} \iint_{\mathbb{R}^2}
    \left|\int_{\mathbb{R}} f(x, y, \tau) e^{\frac{\pi i t}{2} \tau}\, d\tau\right|^2 dx\, dy.
\] -/
theorem integral_norm_sq_schrodingerKernel {t : ℝ} (ht : t ≠ 0) (f : C_c(HeisenbergGroupN 1, ℂ)) :
    ∫ p : ℝ × ℝ, ‖schrodingerKernel t f p‖ ^ 2 =
      |t|⁻¹ * ∫ p : ℝ × ℝ,
        ‖∫ τ : ℝ, f ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2, τ⟩ *
          Complex.exp (((Real.pi / 2 * t * τ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have hof : ENNReal.ofReal (∫ p : ℝ × ℝ, ‖schrodingerKernel t f p‖ ^ 2) =
      ENNReal.ofReal (|t|⁻¹ * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) := by
    rw [Measure.volume_eq_prod,
      ofReal_integral_norm_sq_eq_lintegral
        (integrable_sq_norm_of_memLp_aux (memLp_schrodingerKernel ht f)),
      lintegral_norm_sq_schrodingerKernel_eq ht f, ← Measure.volume_eq_prod]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hof

private theorem lintegral_plancherel_partialCentralFourier (f : C_c(HeisenbergGroupN 1, ℂ)) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((1 / 4 : ℝ) *
        ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2)) =
      ENNReal.ofReal (∫ η : HeisenbergGroupN 1, ‖f η‖ ^ 2) := by
  have hstep1 : ∀ t : ℝ,
      ENNReal.ofReal ((1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) =
        ENNReal.ofReal (1 / 4) * ∫⁻ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ₑ ^ 2 :=
    fun t ↦ by
      rw [ENNReal.ofReal_mul (by positivity), Measure.volume_eq_prod,
        ofReal_integral_norm_sq_eq_lintegral (integrable_norm_sq_partialCentralFourier t f),
        ← Measure.volume_eq_prod]
  simp_rw [hstep1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap
      ((continuous_uncurry_partialCentralFourier f).aestronglyMeasurable.eNorm.pow_const 2)]
  have hinner_t : ∀ p : ℝ × ℝ,
      (∫⁻ t : ℝ, ‖partialCentralFourier t f p.1 p.2‖ₑ ^ 2) =
        ENNReal.ofReal (4 * ∫ τ : ℝ, ‖f (fromCoords1 p.1 p.2 τ)‖ ^ 2) := fun p ↦ by
    let fp : ℝ → ℂ := fun τ ↦ f (fromCoords1 p.1 p.2 τ)
    have hfp_cont : Continuous fp :=
      f.continuous.comp
        (continuous_fromCoords1_comp continuous_const continuous_const continuous_id)
    have hfp_supp : HasCompactSupport fp := by
      obtain ⟨R, _, _, _, _, hzero⟩ := exists_box_bound_of_compactSupport f
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro τ hτ; by_contra hnot
      exact hτ (hzero p.1 p.2 τ (Or.inr (Or.inr (abs_gt_of_notMem_Icc hnot))))
    have hfp_int : Integrable fp volume := hfp_cont.integrable_of_hasCompactSupport hfp_supp
    have hfp_mem : MemLp fp 2 volume := hfp_cont.memLp_of_hasCompactSupport hfp_supp
    have hfour : ∀ t : ℝ, partialCentralFourier t f p.1 p.2 = 𝓕 fp ((-1 / 4 : ℝ) * t) := fun t ↦ by
      rw [partialCentralFourier, fourier_real_eq]
      congr 1; ext τ; congr 2; push_cast; ring
    simp_rw [hfour]
    rw [lintegral_comp_mul_left_real (fun ξ : ℝ ↦ ‖𝓕 fp ξ‖ₑ ^ 2) (by norm_num : (-1 / 4 : ℝ) ≠ 0),
      show |(-1 / 4 : ℝ)⁻¹| = 4 by norm_num,
      ← ofReal_integral_norm_sq_eq_lintegral
        (integrable_sq_norm_of_memLp_aux (hfp_int.memLp_fourier_two hfp_mem)),
      integral_norm_sq_fourier_eq hfp_int hfp_mem, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hinner_t]
  have hf_sq_coords : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ ‖f (fromCoords1 q.1.1 q.1.2 q.2)‖ ^ 2)
      ((volume.prod volume).prod volume) := by
    have h1_supp : HasCompactSupport (fun p : ℝ × ℝ × ℝ ↦ ‖f (fromCoords1 p.1 p.2.1 p.2.2)‖ ^ 2) :=
      (hasCompactSupport_comp_coordsEquiv1 f).comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
    have h1 : Integrable (fun p : ℝ × ℝ × ℝ ↦ ‖f (fromCoords1 p.1 p.2.1 p.2.2)‖ ^ 2) volume :=
      ((f.continuous.comp continuous_coordsEquiv1).norm.pow 2).integrable_of_hasCompactSupport
        h1_supp
    rw [show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod (volume.prod volume) by
      simp [Measure.volume_eq_prod]] at h1
    exact ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
      (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurableEmbedding).mpr h1
  rw [Measure.volume_eq_prod,
    ← ofReal_integral_eq_lintegral_ofReal (hf_sq_coords.integral_prod_left.const_mul 4)
      (Eventually.of_forall fun _ ↦
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity), integral_const_mul, ← integral_prod _ hf_sq_coords]
  congr 1
  have hreassoc :
      (∫ q : (ℝ × ℝ) × ℝ, ‖f (fromCoords1 q.1.1 q.1.2 q.2)‖ ^ 2
        ∂((volume.prod volume).prod volume)) =
        ∫ η : HeisenbergGroupN 1, ‖f η‖ ^ 2 := by
    rw [integral_heisenberg1, show (volume : Measure (ℝ × ℝ × ℝ)) =
      volume.prod (volume.prod volume) by simp [Measure.volume_eq_prod]]
    exact (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
      (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurableEmbedding
      (fun q : ℝ × ℝ × ℝ ↦ ‖f (fromCoords1 q.1 q.2.1 q.2.2)‖ ^ 2)
  rw [hreassoc]; ring

private theorem measurableSet_ne_zero_real : MeasurableSet {t : ℝ | t ≠ 0} :=
  (isOpen_ne_fun (continuous_id : Continuous (fun t : ℝ ↦ t)) continuous_const).measurableSet

private theorem measurableEmbedding_val_ne_zero :
    MeasurableEmbedding (Subtype.val : {t : ℝ // t ≠ 0} → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_ne_zero_real

private theorem measurePreserving_val_ne_zero :
    MeasurePreserving (Subtype.val : {t : ℝ // t ≠ 0} → ℝ)
      ((volume : Measure ℝ).comap (Subtype.val : {t : ℝ // t ≠ 0} → ℝ))
      (volume : Measure ℝ) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  refine (map_comap_subtype_coe measurableSet_ne_zero_real (volume : Measure ℝ)).trans ?_
  ext s hs
  rw [Measure.restrict_apply hs]
  have hdiff : s ∩ {t : ℝ | t ≠ 0} = s \ {0} := by ext x; simp
  rw [hdiff, measure_sdiff_null (measure_singleton (0 : ℝ))]

private theorem integrable_partialCentralFourier_plancherel_real
    (f : C_c(HeisenbergGroupN 1, ℂ)) :
    Integrable
      (fun t : ℝ ↦ (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) volume := by
  have hcont : Continuous
      (fun t : ℝ ↦ (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) := by
    refine continuous_const.mul ?_
    obtain ⟨R, hR, M, _, hMbound, hzero⟩ := exists_box_bound_of_compactSupport f
    let bound : ℝ × ℝ → ℝ :=
      Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) (fun _ ↦ ((2 * R) * M) ^ 2)
    have hbound_int : Integrable bound volume := by
      have hne : (volume : Measure (ℝ × ℝ)) (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ≠ ∞ :=
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      exact (integrableOn_const hne).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    refine continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro t
      exact ((continuous_partialCentralFourier t f).norm.pow 2).aestronglyMeasurable
    · intro t
      refine Eventually.of_forall fun p ↦ ?_
      dsimp only [bound]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hmem : p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hmem]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_partialCentralFourier_le t f hR hMbound hzero p.1 p.2) 2
      · rw [Set.indicator_of_notMem hmem]
        rw [Set.mem_prod, not_and_or] at hmem
        rcases hmem with ha | hy
        · simp [partialCentralFourier_eq_zero_of_gt t f hzero (Or.inl (abs_gt_of_notMem_Icc ha))]
        · simp [partialCentralFourier_eq_zero_of_gt t f hzero (Or.inr (abs_gt_of_notMem_Icc hy))]
    · refine Eventually.of_forall fun p ↦ ?_
      exact (((continuous_uncurry_partialCentralFourier f).comp
        (continuous_id.prodMk continuous_const)).norm).pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun t : ℝ ↦
      ‖(1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2‖ₑ) =
      fun t : ℝ ↦ ENNReal.ofReal
        ((1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) := by
    ext t
    exact Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  rw [heq, lintegral_plancherel_partialCentralFourier f]
  exact ENNReal.ofReal_lt_top

/-- **Integrability of the Plancherel integrand**: for every `f : C_c(HeisenbergGroupN 1, ℂ)`,
the Hilbert–Schmidt kernel energy `t ↦ ∫ p, ‖schrodingerKernel t.1 f p‖ ^ 2` is integrable on
`{t : ℝ // t ≠ 0}` with respect to the Plancherel measure `(1 / 4) |t| dt`. -/
theorem integrable_plancherel_schrodingerKernel (f : C_c(HeisenbergGroupN 1, ℂ)) :
    Integrable (fun t : {t : ℝ // t ≠ 0} ↦ ∫ p : ℝ × ℝ, ‖schrodingerKernel t.1 f p‖ ^ 2)
      ((volume.comap Subtype.val).withDensity (fun t ↦ ENNReal.ofReal (|t.1| / 4))) := by
  have hmeas_w : Measurable (fun t : {t : ℝ // t ≠ 0} ↦ ENNReal.ofReal (|t.1| / 4)) := by fun_prop
  rw [integrable_withDensity_iff hmeas_w (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp :
      (fun t : {t : ℝ // t ≠ 0} ↦
        (∫ p : ℝ × ℝ, ‖schrodingerKernel t.1 f p‖ ^ 2) * (ENNReal.ofReal (|t.1| / 4)).toReal) =
        (fun t : ℝ ↦
          (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) ∘ Subtype.val := by
    ext ⟨t, ht⟩
    rw [Function.comp_apply, integral_norm_sq_schrodingerKernel ht f,
      ENNReal.toReal_ofReal (by positivity)]
    have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
    change |t|⁻¹ * (∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) * (|t| / 4) = _
    field_simp [habs]
  rw [hsimp, measurePreserving_val_ne_zero.integrable_comp_emb measurableEmbedding_val_ne_zero]
  exact integrable_partialCentralFourier_plancherel_real f

/-- **Exact Plancherel identity for `HeisenbergGroupN 1`** via the Schrödinger integral kernel:
for every `f : C_c(HeisenbergGroupN 1, ℂ)`,
\[
  \int_{\mathbf{H}_1} |f(\eta)|^2\, d\eta
  = \int_{\mathbb{R} \setminus \{0\}}
    \left(\iint_{\mathbb{R}^2} |K_{t, f}(w, u)|^2\, dw\, du\right) \frac{|t|}{4}\, dt.
\] -/
theorem plancherel_identity_schrodingerKernel (f : C_c(HeisenbergGroupN 1, ℂ)) :
    (∫ η : HeisenbergGroupN 1, ‖f η‖ ^ 2) =
      ∫ t : {t : ℝ // t ≠ 0}, (∫ p : ℝ × ℝ, ‖schrodingerKernel t.1 f p‖ ^ 2)
        ∂((volume.comap Subtype.val).withDensity (fun t ↦ ENNReal.ofReal (|t.1| / 4))) := by
  let w : {t : ℝ // t ≠ 0} → ℝ≥0 := fun t ↦ ⟨|t.1| / 4, by positivity⟩
  have hw_meas : Measurable w := Measurable.subtype_mk (by fun_prop)
  have hw_eq : (fun t : {t : ℝ // t ≠ 0} ↦ ENNReal.ofReal (|t.1| / 4)) = fun t ↦ (w t : ℝ≥0∞) :=
    funext fun _ ↦ ENNReal.ofReal_eq_coe_nnreal (by positivity)
  rw [hw_eq, integral_withDensity_eq_integral_smul hw_meas]
  have hsimp :
      (fun t : {t : ℝ // t ≠ 0} ↦ w t • ∫ p : ℝ × ℝ, ‖schrodingerKernel t.1 f p‖ ^ 2) =
        fun t : {t : ℝ // t ≠ 0} ↦
          (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t.1 f p.1 p.2‖ ^ 2 := by
    ext ⟨t, ht⟩
    rw [NNReal.smul_def, smul_eq_mul, integral_norm_sq_schrodingerKernel ht f]
    have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
    change (|t| / 4) * (|t|⁻¹ * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) = _
    field_simp [habs]
  rw [hsimp, measurePreserving_val_ne_zero.integral_comp measurableEmbedding_val_ne_zero
    (fun t : ℝ ↦ (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2)]
  have hof :
      ENNReal.ofReal (∫ t : ℝ, (1 / 4 : ℝ) * ∫ p : ℝ × ℝ, ‖partialCentralFourier t f p.1 p.2‖ ^ 2) =
        ENNReal.ofReal (∫ η : HeisenbergGroupN 1, ‖f η‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_partialCentralFourier_plancherel_real f)
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ sq_nonneg _)),
      lintegral_plancherel_partialCentralFourier f]
  exact ((ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hof).symm

end SchrodingerKernel

/-! ### Part 3: Gaussian Rank-One Projection and Irreducibility Helpers -/

section GaussianRankOne

private noncomputable def schrodingerGaussianFn (w : ℝ) : ℂ :=
  (((2 / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(w ^ 2)) : ℝ) : ℂ)

private theorem memLp_schrodingerGaussianFn :
    MemLp schrodingerGaussianFn 2 (volume : Measure ℝ) := by
  have hcont : Continuous schrodingerGaussianFn := by
    unfold schrodingerGaussianFn; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have heq : (fun w : ℝ ↦ ‖schrodingerGaussianFn w‖ ^ 2) =
      fun w : ℝ ↦ ((2 / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.exp (-2 * w ^ 2) := by
    ext w
    rw [schrodingerGaussianFn, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.exp_nat_mul]
    congr 2; ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq two_pos).const_mul _

/-- Normalized ground-state Gaussian vector
$\gamma(w) = (2 / \pi)^{1/4} e^{-w^2}$ in `Lp ℂ 2 (volume : Measure ℝ)`. -/
noncomputable def schrodingerGaussianVec : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_schrodingerGaussianFn.toLp schrodingerGaussianFn

/-- Almost-everywhere pointwise formula for `PaperLib.HeisenbergGroupN.schrodingerGaussianVec`. -/
theorem coeFn_schrodingerGaussianVec :
    (schrodingerGaussianVec : ℝ → ℂ) =ᵐ[volume]
      fun w : ℝ ↦ (((2 / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(w ^ 2)) : ℝ) : ℂ) :=
  memLp_schrodingerGaussianFn.coeFn_toLp

/-- The ground-state Gaussian vector `schrodingerGaussianVec` has unit `L²` norm. -/
@[simp]
theorem norm_schrodingerGaussianVec : ‖schrodingerGaussianVec‖ = 1 := by
  have hsq : ‖schrodingerGaussianVec‖ ^ 2 = 1 := by
    have hinner : ⟪schrodingerGaussianVec, schrodingerGaussianVec⟫_ℂ = (1 : ℂ) := by
      rw [L2.inner_def]
      have hae :
          (fun w : ℝ ↦ ⟪(schrodingerGaussianVec : ℝ → ℂ) w,
              (schrodingerGaussianVec : ℝ → ℂ) w⟫_ℂ) =ᵐ[volume]
            fun w : ℝ ↦ Complex.ofRealCLM (((2 / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 *
              Real.exp (-2 * w ^ 2)) := by
        filter_upwards [coeFn_schrodingerGaussianVec] with w hw
        rw [hw, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
        change Complex.ofReal _ = Complex.ofReal _
        congr 1
        rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]
        congr 2; ring
      have hint_real : Integrable
          (fun w : ℝ ↦ ((2 / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.exp (-2 * w ^ 2)) volume :=
        (integrable_exp_neg_mul_sq two_pos).const_mul _
      rw [integral_congr_ae hae, Complex.ofRealCLM.integral_comp_comm hint_real]
      change (((∫ w : ℝ, ((2 / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 * Real.exp (-2 * w ^ 2) : ℝ) : ℂ)) =
        ((1 : ℝ) : ℂ)
      congr 1
      rw [integral_const_mul, integral_gaussian (2 : ℝ)]
      have hpow : ((2 / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (2 / Real.pi) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hpow, ← Real.sqrt_mul (by positivity),
        show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
    rw [inner_self_eq_norm_sq_to_K] at hinner
    exact Complex.ofReal_injective (by simpa using hinner)
  nlinarith [norm_nonneg schrodingerGaussianVec]

/-- Gaussian phase-space weight $|t| \exp(-x^2 / 2 - (\pi t y)^2 / 2)$ producing the rank-one
projection onto `schrodingerGaussianVec`. -/
noncomputable def schrodingerGaussianWeight (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  |t| * Real.exp (-(p.1 ^ 2) / 2 - (Real.pi * t * p.2) ^ 2 / 2)

/-- Definitional formula for `PaperLib.HeisenbergGroupN.schrodingerGaussianWeight`. -/
theorem schrodingerGaussianWeight_def (t : ℝ) (p : ℝ × ℝ) :
    schrodingerGaussianWeight t p =
      |t| * Real.exp (-(p.1 ^ 2) / 2 - (Real.pi * t * p.2) ^ 2 / 2) := by
  rfl

/-- At frequency `t = 0`, the Gaussian phase-space weight vanishes identically. -/
@[simp]
theorem schrodingerGaussianWeight_zero (p : ℝ × ℝ) :
    schrodingerGaussianWeight 0 p = 0 := by
  simp [schrodingerGaussianWeight]

/-- For every `t : ℝ`, the Gaussian weight `schrodingerGaussianWeight t` is integrable on
`ℝ × ℝ`. -/
theorem integrable_schrodingerGaussianWeight (t : ℝ) :
    Integrable (schrodingerGaussianWeight t) (volume.prod volume) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : schrodingerGaussianWeight 0 = 0 := funext schrodingerGaussianWeight_zero
    rw [h0]; exact integrable_zero _ _ _
  · have heq : schrodingerGaussianWeight t = fun p : ℝ × ℝ ↦
        |t| * (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
          Real.exp (-((Real.pi * t) ^ 2 / 2) * p.2 ^ 2)) := by
      ext ⟨x, y⟩; rw [schrodingerGaussianWeight_def, ← Real.exp_add]; congr 2; ring
    rw [heq]
    have hpos : (0 : ℝ) < (Real.pi * t) ^ 2 / 2 := by
      have hpt : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
      positivity
    exact ((integrable_exp_neg_mul_sq (by positivity)).mul_prod
      (integrable_exp_neg_mul_sq hpos)).const_mul |t|

private theorem integral_gaussian_y_phase {t : ℝ} (ht : t ≠ 0) (w u : ℝ) :
    (∫ y : ℝ, (schrodingerGaussianWeight t (w - u, y) : ℂ) *
      Complex.exp (((Real.pi * t * y * (w - u) - 2 * Real.pi * t * y * w : ℝ) : ℂ) * Complex.I)) =
      schrodingerGaussianFn w * starRingEnd ℂ (schrodingerGaussianFn u) := by
  have hb_pos : (0 : ℝ) < (Real.pi * t) ^ 2 / 2 := by
    have hpt : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht; positivity
  let b : ℂ := (((Real.pi * t) ^ 2 / 2 : ℝ) : ℂ)
  let s : ℂ := ((-(Real.pi * t * (w + u)) : ℝ) : ℂ)
  have hb_re : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; exact hb_pos
  have hfactor :
      (fun y : ℝ ↦ (schrodingerGaussianWeight t (w - u, y) : ℂ) *
        Complex.exp (((Real.pi * t * y * (w - u) - 2 * Real.pi * t * y * w : ℝ) : ℂ) *
          Complex.I)) =
        fun y : ℝ ↦ ((|t| * Real.exp (-((w - u) ^ 2) / 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * s * (y : ℂ)) * Complex.exp (-b * (y : ℂ) ^ 2)) := by
    ext y
    rw [schrodingerGaussianWeight_def, sub_eq_add_neg, Real.exp_add]
    have h1 : Complex.exp (((Real.pi * t * y * (w - u) - 2 * Real.pi * t * y * w : ℝ) : ℂ) *
        Complex.I) = Complex.exp (Complex.I * s * (y : ℂ)) := by
      congr 1; dsimp only [s]; push_cast; ring
    have h2 : (Real.exp (-((Real.pi * t * y) ^ 2 / 2)) : ℂ) =
        Complex.exp (-b * (y : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, h1, h2]; ring
  rw [hfactor, integral_const_mul, fourierIntegral_gaussian hb_re s]
  have hptC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpi_b : (Real.pi : ℂ) / b = (((2 / (Real.pi * t ^ 2) : ℝ) : ℂ)) := by
    dsimp only [b]; push_cast; field_simp [hptC, htC]
  have hsqrt : ((Real.pi : ℂ) / b) ^ ((1 : ℂ) / 2) =
      (((Real.sqrt (2 / Real.pi) / |t| : ℝ) : ℂ)) := by
    rw [hpi_b, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 / (Real.pi * t ^ 2))]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq_eq_abs, ← div_div, ← Real.sqrt_div (by positivity)]
  have hexp_s : -s ^ 2 / (4 * b) = ((-((w + u) ^ 2 / 2) : ℝ) : ℂ) := by
    dsimp only [s, b]; push_cast; field_simp [hptC, htC]; ring
  rw [hsqrt, hexp_s, ← Complex.ofReal_exp, schrodingerGaussianFn, schrodingerGaussianFn,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
  have hpow : (2 / Real.pi) ^ ((1 : ℝ) / 4) * (2 / Real.pi) ^ ((1 : ℝ) / 4) =
      Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
  calc |t| * Real.exp (-((w - u) ^ 2) / 2) *
        (Real.sqrt (2 / Real.pi) / |t| * Real.exp (-((w + u) ^ 2 / 2)))
      = Real.sqrt (2 / Real.pi) *
          (Real.exp (-((w - u) ^ 2) / 2) * Real.exp (-((w + u) ^ 2 / 2))) := by field_simp [habs]
    _ = Real.sqrt (2 / Real.pi) * Real.exp (-(w ^ 2) + -(u ^ 2)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (2 / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(w ^ 2)) *
          ((2 / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(u ^ 2))) := by
        rw [Real.exp_add, ← hpow]; ring

/-- **Gaussian rank-one projection identity**: integrating the Schrödinger matrix coefficients
against `schrodingerGaussianWeight t` yields the rank-one projection
`⟪ψ, schrodingerGaussianVec⟫_ℂ * ⟪schrodingerGaussianVec, φ⟫_ℂ`. -/
theorem schrodinger_gaussian_rankOne_inner {t : ℝ} (ht : t ≠ 0)
    (ψ φ : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ p : ℝ × ℝ, (schrodingerGaussianWeight t p : ℂ) *
      ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
        (Complex.exp (((Real.pi * t * p.2 * p.1 - 2 * Real.pi * t * p.2 * w : ℝ) : ℂ) *
          Complex.I) * (φ : ℝ → ℂ) (w - p.1)) =
      ⟪ψ, schrodingerGaussianVec⟫_ℂ * ⟪schrodingerGaussianVec, φ⟫_ℂ := by
  let Ψ : (ℝ × ℝ) × ℝ → ℂ := fun q ↦
    (schrodingerGaussianWeight t q.1 : ℂ) *
      (starRingEnd ℂ ((ψ : ℝ → ℂ) q.2) *
        (Complex.exp (((Real.pi * t * q.1.2 * q.1.1 - 2 * Real.pi * t * q.1.2 * q.2 : ℝ) : ℂ) *
          Complex.I) * (φ : ℝ → ℂ) (q.2 - q.1.1)))
  have hΨ_meas : AEStronglyMeasurable Ψ (volume.prod volume) := by
    have hw_m : AEStronglyMeasurable
        (fun q : (ℝ × ℝ) × ℝ ↦ (schrodingerGaussianWeight t q.1 : ℂ)) (volume.prod volume) := by
      refine Continuous.aestronglyMeasurable ?_; unfold schrodingerGaussianWeight; fun_prop
    have hφ_m : AEStronglyMeasurable
        (fun q : (ℝ × ℝ) × ℝ ↦ (φ : ℝ → ℂ) (q.2 - q.1.1)) (volume.prod volume) := by
      have h1 : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1))
          (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
      have h2 : MeasurePreserving (fun r : ℝ × (ℝ × ℝ) ↦ ((r.1, r.2.1), r.2.2))
          (volume.prod volume) ((volume.prod volume).prod volume) := by
        rw [Measure.volume_eq_prod ℝ ℝ]
        exact (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
          (volume : Measure ℝ)).symm (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
      exact (aestronglyMeasurable_comp_sub φ).comp_fst.comp_measurePreserving (h2.comp h1)
    exact hw_m.mul ((Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ).comp_snd).mul
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hφ_m))
  have hΨ_int : Integrable Ψ (volume.prod volume) := by
    refine ⟨hΨ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hΨ_meas.eNorm]
    have hinner : ∀ p : ℝ × ℝ,
        ∫⁻ w : ℝ, ‖Ψ (p, w)‖ₑ ≤ ‖schrodingerGaussianWeight t p‖ₑ * (‖ψ‖ₑ * ‖φ‖ₑ) := fun p ↦ by
      have heq : (fun w : ℝ ↦ ‖Ψ (p, w)‖ₑ) =
          fun w : ℝ ↦ ‖schrodingerGaussianWeight t p‖ₑ *
            (‖(ψ : ℝ → ℂ) w‖ₑ * ‖(φ : ℝ → ℂ) (w - p.1)‖ₑ) := by
        ext w; dsimp only [Ψ]
        rw [eNorm_mul, eNorm_mul, eNorm_mul, eNorm_ofReal_complex, eNorm_conj_aux,
          eNorm_exp_ofReal_mul_I, one_mul]
      rw [heq, lintegral_const_mul' _ _ eNorm_ne_top]
      have hle := lintegral_enorm_mul_shift_le ψ φ p.1
      gcongr
    have hw_int : Integrable (schrodingerGaussianWeight t) volume := by
      rw [Measure.volume_eq_prod]; exact integrable_schrodingerGaussianWeight t
    calc ∫⁻ p : ℝ × ℝ, ∫⁻ w : ℝ, ‖Ψ (p, w)‖ₑ
        ≤ (∫⁻ p : ℝ × ℝ, ‖schrodingerGaussianWeight t p‖ₑ) * (‖ψ‖ₑ * ‖φ‖ₑ) := by
          rw [← lintegral_mul_const' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
          exact lintegral_mono hinner
      _ < ⊤ := ENNReal.mul_lt_top hw_int.2 (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
  have hLHS :
      (∫ p : ℝ × ℝ, (schrodingerGaussianWeight t p : ℂ) *
        ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
          (Complex.exp (((Real.pi * t * p.2 * p.1 - 2 * Real.pi * t * p.2 * w : ℝ) : ℂ) *
            Complex.I) * (φ : ℝ → ℂ) (w - p.1))) =
        ∫ w : ℝ, ∫ p : ℝ × ℝ, Ψ (p, w) := by
    have hpush :
        (fun p : ℝ × ℝ ↦ (schrodingerGaussianWeight t p : ℂ) *
          ∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) *
            (Complex.exp (((Real.pi * t * p.2 * p.1 - 2 * Real.pi * t * p.2 * w : ℝ) : ℂ) *
              Complex.I) * (φ : ℝ → ℂ) (w - p.1))) =
          fun p : ℝ × ℝ ↦ ∫ w : ℝ, Ψ (p, w) := funext fun _ ↦ (integral_const_mul _ _).symm
    rw [hpush]
    exact integral_integral_swap hΨ_int
  rw [hLHS]
  have hae_w :
      (fun w : ℝ ↦ ∫ p : ℝ × ℝ, Ψ (p, w)) =ᵐ[volume]
        fun w : ℝ ↦ (starRingEnd ℂ ((ψ : ℝ → ℂ) w) * schrodingerGaussianFn w) *
          ∫ u : ℝ, starRingEnd ℂ (schrodingerGaussianFn u) * (φ : ℝ → ℂ) u := by
    filter_upwards [hΨ_int.prod_left_ae] with w hw_int
    rw [Measure.volume_eq_prod] at hw_int ⊢
    rw [integral_prod _ hw_int]
    have hinner_x : ∀ x : ℝ,
        (∫ y : ℝ, Ψ ((x, y), w)) =
          (starRingEnd ℂ ((ψ : ℝ → ℂ) w) * schrodingerGaussianFn w) *
            (starRingEnd ℂ (schrodingerGaussianFn (w - x)) * (φ : ℝ → ℂ) (w - x)) := fun x ↦ by
      have hfac :
          (fun y : ℝ ↦ Ψ ((x, y), w)) = fun y : ℝ ↦
            (starRingEnd ℂ ((ψ : ℝ → ℂ) w) * (φ : ℝ → ℂ) (w - x)) *
              ((schrodingerGaussianWeight t (w - (w - x), y) : ℂ) *
                Complex.exp (((Real.pi * t * y * (w - (w - x)) -
                  2 * Real.pi * t * y * w : ℝ) : ℂ) * Complex.I)) := by
        ext y; simp only [Ψ, sub_sub_cancel]; ring
      rw [hfac, integral_const_mul, integral_gaussian_y_phase ht w (w - x)]; ring
    simp_rw [hinner_x]
    rw [integral_const_mul]
    congr 1
    exact integral_sub_left_eq_self
      (fun u ↦ starRingEnd ℂ (schrodingerGaussianFn u) * (φ : ℝ → ℂ) u) volume w
  rw [integral_congr_ae hae_w, integral_mul_const]
  have h1 : (∫ w : ℝ, starRingEnd ℂ ((ψ : ℝ → ℂ) w) * schrodingerGaussianFn w) =
      ⟪ψ, schrodingerGaussianVec⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schrodingerGaussianVec] with w hw
    rw [hw]; simp [schrodingerGaussianFn, RCLike.inner_apply, mul_comm]
  have h2 : (∫ u : ℝ, starRingEnd ℂ (schrodingerGaussianFn u) * (φ : ℝ → ℂ) u) =
      ⟪schrodingerGaussianVec, φ⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schrodingerGaussianVec] with u hu
    rw [hu]; simp [schrodingerGaussianFn, RCLike.inner_apply, mul_comm]
  rw [h1, h2]

/-- **Cyclicity of the ground-state Gaussian under `schrodingerRep t` (`t ≠ 0`)**: if
`h ∈ Lp ℂ 2 volume` is orthogonal to all Schrödinger phase-space translates of
`schrodingerGaussianVec`, then `h = 0`. -/
theorem eq_zero_of_orthogonal_schrodinger_gaussian {t : ℝ} (ht : t ≠ 0)
    (h : Lp ℂ 2 (volume : Measure ℝ))
    (horth : ∀ x y : ℝ,
      ∫ w : ℝ, starRingEnd ℂ ((h : ℝ → ℂ) w) *
        (Complex.exp (((Real.pi * t * y * x - 2 * Real.pi * t * y * w : ℝ) : ℂ) *
          Complex.I) * (schrodingerGaussianVec : ℝ → ℂ) (w - x)) = 0) :
    h = 0 := by
  let g : ℝ → ℂ := fun w ↦ starRingEnd ℂ ((h : ℝ → ℂ) w) * (schrodingerGaussianVec : ℝ → ℂ) w
  have hg_int : Integrable g volume := by
    have hconj : MemLp (fun w : ℝ ↦ starRingEnd ℂ ((h : ℝ → ℂ) w)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h))]
      simpa using integrable_sq_norm_of_memLp_aux (Lp.memLp h)
    exact hconj.integrable_mul (Lp.memLp schrodingerGaussianVec)
  have hg_mem : MemLp g 2 volume := by
    refine MemLp.mono' ((Lp.memLp h).norm.const_mul ((2 / Real.pi) ^ ((1 : ℝ) / 4)))
      hg_int.aestronglyMeasurable ?_
    filter_upwards [coeFn_schrodingerGaussianVec] with w hw
    rw [show g w = starRingEnd ℂ ((h : ℝ → ℂ) w) * (schrodingerGaussianVec : ℝ → ℂ) w from rfl,
      hw, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-(w ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
    calc ‖(h : ℝ → ℂ) w‖ * ((2 / Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-(w ^ 2)))
        ≤ ‖(h : ℝ → ℂ) w‖ * ((2 / Real.pi) ^ ((1 : ℝ) / 4) * 1) := by gcongr
      _ = (2 / Real.pi) ^ ((1 : ℝ) / 4) * ‖(h : ℝ → ℂ) w‖ := by ring
  have hfour_zero : ∀ ξ : ℝ, 𝓕 g ξ = 0 := fun ξ ↦ by
    rw [fourier_real_eq]
    have hrewrite :
        (fun w : ℝ ↦ g w * Complex.exp (((-2 * Real.pi * w * ξ : ℝ) : ℂ) * Complex.I)) =
          fun w : ℝ ↦ starRingEnd ℂ ((h : ℝ → ℂ) w) *
            (Complex.exp (((Real.pi * t * (ξ / t) * 0 -
              2 * Real.pi * t * (ξ / t) * w : ℝ) : ℂ) * Complex.I) *
              (schrodingerGaussianVec : ℝ → ℂ) (w - 0)) := by
      ext w
      have hphase : Real.pi * t * (ξ / t) * 0 - 2 * Real.pi * t * (ξ / t) * w =
          -2 * Real.pi * w * ξ := by field_simp [ht]; ring
      rw [hphase, sub_zero]; dsimp only [g]; ring
    rw [hrewrite]
    exact horth 0 (ξ / t)
  have hint_zero : ∫ w : ℝ, ‖g w‖ ^ 2 = 0 := by
    rw [← integral_norm_sq_fourier_eq hg_int hg_mem]; simp [hfour_zero]
  have hae_sq_zero : (fun w : ℝ ↦ ‖g w‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_sq_norm_of_memLp_aux hg_mem)).mp hint_zero
  rw [Lp.ext_iff]
  filter_upwards [hae_sq_zero, coeFn_schrodingerGaussianVec, Lp.coeFn_zero ℂ 2 volume]
    with w hw_sq hw_γ hw_zero
  rw [hw_zero, Pi.zero_apply]
  have hgw0 : g w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hw_sq))
  have hγ_ne : (schrodingerGaussianVec : ℝ → ℂ) w ≠ 0 := by
    rw [hw_γ, Complex.ofReal_ne_zero]; positivity
  exact (map_eq_zero (starRingEnd ℂ)).mp ((mul_eq_zero.mp hgw0).resolve_right hγ_ne)

end GaussianRankOne

end PaperLib.HeisenbergGroupN
