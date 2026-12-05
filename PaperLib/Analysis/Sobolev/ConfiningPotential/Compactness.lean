module

public import PaperLib.Analysis.Sobolev.ConfiningPotential.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.W1p.Exponential
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Confining Potentials: Sobolev Embeddings, Compactness, Lattice Stability, and Density

Develops whole-space `W^{1,2}(E) → L^q(E)` Sobolev embeddings (`W1p.exists_eLpNorm_value_le_top`
and `ConfinedH1.toLpExpL`), global confined Rellich--Kondrachov compactness
(`ConfinedH1.isCompactOperator_toLpL`, `ConfinedH1.isCompactOperator_toLpExpL`), the subcritical
Ehrling inequality (`ConfinedH1.exists_norm_toLpExpL_sq_le_add`), lattice stability (`posPart`,
`negPart`, `abs`), and density of `C_c^∞(E)` in `ConfinedH1 μ V` and of `ConfinedH1 μ V` in `L²`.

## Main declarations
- `TauCeti.W1p.exists_eLpNorm_value_le_top`, `ConfinedH1.exists_eLpNorm_value_le`,
  `ConfinedH1.memLp_value`, `ConfinedH1.toLpExpL`, `ConfinedH1.toLpExpL_def`,
  `ConfinedH1.toLpExpL_apply_ae`, `ConfinedH1.toLpExpL_injective`.
- `ConfinedH1.isCompactOperator_toLpL`, `ConfinedH1.isCompactOperator_toLpExpL`,
  `ConfinedH1.exists_norm_toLpExpL_sq_le_add`.
- `ConfinedH1.posPart`, `ConfinedH1.negPart`, `ConfinedH1.abs`, `ConfinedH1.norm_posPart_le`,
  `ConfinedH1.norm_negPart_le`, `ConfinedH1.norm_abs`.
- `ConfinedH1.denseRange_ofTestFunctionₗ`, `ConfinedH1.denseRange_toLpL`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

open ConfinedH1 (ae_of_restrict_top ae_restrict_top_of_ae aestronglyMeasurable_of_restrict_top
  coeFn_lpTopₗᵢ integrable_of_restrict_top lpTopₗᵢ memLp_of_restrict_top restrict_top_eq
  setIntegral_top_eq)

/-! ### Whole-space `W^{1,2}(E) → L^q(E)` Sobolev bounds and `ConfinedH1.toLpExpL` -/

section SobolevEmbeddings
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

section WholeSpaceW12
variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem eLpNorm_value_two_le (u : W1p μ ⊤ 2) :
    eLpNorm (W1p.value u : E → ℝ) 2 μ ≤ ‖u‖ₑ := by
  have h1 : eLpNorm (W1p.value u : E → ℝ) 2 μ = ‖W1p.value u‖ₑ := by
    rw [MeasureTheory.Lp.eNorm_def]
    exact congrArg (fun ν ↦ eLpNorm (W1p.value u : E → ℝ) 2 ν) (restrict_top_eq μ).symm
  rw [h1, ← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (W1p.norm_value_le u)

omit [FiniteDimensional ℝ E] in
private theorem exists_eLpNorm_value_le_of_le_endpoint {r : ℝ≥0∞} {C_r : ℝ≥0}
    (hr : ∀ u : W1p μ ⊤ 2, eLpNorm (W1p.value u : E → ℝ) r μ ≤ C_r * ‖u‖ₑ)
    {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hqr : q ≤ r) :
    ∃ C : ℝ≥0, ∀ u : W1p μ ⊤ 2, eLpNorm (W1p.value u : E → ℝ) q μ ≤ C * ‖u‖ₑ := by
  rcases hq2.eq_or_lt with rfl | hq2'
  · exact ⟨1, fun u ↦ by simpa using eLpNorm_value_two_le u⟩
  rcases hqr.eq_or_lt with rfl | hqr'
  · exact ⟨C_r, hr⟩
  obtain ⟨θ, hθ, hrel⟩ := exists_inv_eq_of_mem_Ioo (by norm_num : (2 : ℝ≥0∞) ≠ 0) ⟨hq2', hqr'⟩
  refine ⟨max 1 C_r, fun u ↦ ?_⟩
  set C : ℝ≥0∞ := ((max 1 C_r : ℝ≥0) : ℝ≥0∞)
  have hC1 : (1 : ℝ≥0∞) ≤ C := ENNReal.coe_le_coe.2 (le_max_left 1 C_r)
  have hCr : (C_r : ℝ≥0∞) ≤ C := ENNReal.coe_le_coe.2 (le_max_right 1 C_r)
  calc eLpNorm (W1p.value u : E → ℝ) q μ
      ≤ eLpNorm (W1p.value u : E → ℝ) 2 μ ^ (1 - θ) * eLpNorm (W1p.value u : E → ℝ) r μ ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ.1.le, hθ.2.le⟩ hrel
    _ ≤ (C * ‖u‖ₑ) ^ (1 - θ) * (C * ‖u‖ₑ) ^ θ := mul_le_mul'
        (ENNReal.rpow_le_rpow ((eLpNorm_value_two_le u).trans (le_mul_of_one_le_left' hC1))
          (sub_nonneg.2 hθ.2.le))
        (ENNReal.rpow_le_rpow ((hr u).trans (mul_le_mul_of_nonneg_right hCr zero_le)) hθ.1.le)
    _ = C * ‖u‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hθ.2.le) hθ.1.le, sub_add_cancel,
          ENNReal.rpow_one]

private theorem exists_eLpNorm_value_le_dim1 (hE : finrank ℝ E = 1) {q : ℝ≥0∞} (hq2 : 2 ≤ q) :
    ∃ C : ℝ≥0, ∀ u : W1p μ ⊤ 2, eLpNorm (W1p.value u : E → ℝ) q μ ≤ C * ‖u‖ₑ := by
  have hlt : (finrank ℝ E : ℝ≥0) < (2 : ℝ≥0) := by rw [hE]; norm_num
  have hfact : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  let M := W1p.morreyEmbedding (mu := μ) (p := (2 : ℝ≥0)) hlt
  refine exists_eLpNorm_value_le_of_le_endpoint (r := ∞) (C_r := ‖M‖₊) (fun u ↦ ?_) hq2 le_top
  have hae : (W1p.value u : E → ℝ) =ᵐ[μ] fun x ↦ (M u).toBoundedContinuousFunction x :=
    (W1p.value_ae_eq_morreyEmbedding hlt u).trans
      (Eventually.of_forall fun _ ↦ (HolderSpace.toBoundedContinuousFunction_apply _ _).symm)
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm ((M u).toBoundedContinuousFunction : E → ℝ) ∞ μ
      ≤ ‖(M u).toBoundedContinuousFunction‖ₑ := by
        simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, ofReal_norm] using
          eLpNorm_le_of_ae_bound (p := ∞) (μ := μ)
            (M u).toBoundedContinuousFunction.continuous.aestronglyMeasurable
            (Eventually.of_forall fun x ↦ (M u).toBoundedContinuousFunction.norm_coe_le_norm x)
    _ ≤ ‖M u‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (HolderSpace.norm_toBoundedContinuousFunction_le (M u))
    _ ≤ ‖M‖₊ * ‖u‖ₑ := M.le_opENorm u

private theorem eLpNorm_test_le_dim2_even (hE : finrank ℝ E = 2) (n : ℕ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    let G : ℝ := (lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ)
    let K : ℝ := (max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2) ^ (((2 * n + 2 : ℕ) : ℝ)⁻¹)
    eLpNorm (φ : E → ℝ) ((2 * n + 2 : ℕ) : ℝ≥0∞) μ ≤
      (Real.toNNReal K : ℝ≥0∞) * ‖W1p.ofTestFunctionₗ μ ⊤ 2 φ‖ₑ := by
  intro G K; let m : ℕ := 2 * n + 2; let Nφ : ℝ := ‖W1p.ofTestFunctionₗ μ ⊤ 2 φ‖
  have hm_pos : (0 : ℝ) < m := by positivity
  have hK_nn : 0 ≤ K := by positivity
  have hval_sq : ∫ x, (φ : E → ℝ) x ^ 2 ∂μ ≤ Nφ ^ 2 := by
    rw [← W1p.norm_value_ofTestFunctionₗ_top_sq (mu := μ) φ]
    exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le _) 2
  have hgrad_sq : ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂μ ≤ Nφ ^ 2 := by
    rw [← W1p.norm_gradient_ofTestFunctionₗ_top_sq (mu := μ) φ]
    exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le _) 2
  have hgi_nn : 0 ≤ ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hGA : G * ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂μ ≤ max G 1 * Nφ ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left G 1) hgi_nn).trans
      (mul_le_mul_of_nonneg_left hgrad_sq (le_trans zero_le_one (le_max_right G 1)))
  have hint_le : ∫ x, |(φ : E → ℝ) x| ^ (m : ℝ) ∂μ ≤ (K * Nφ) ^ (m : ℝ) := by
    have heven (x : E) : |(φ : E → ℝ) x| ^ (m : ℝ) = (φ : E → ℝ) x ^ m := by
      rw [Real.rpow_natCast, show m = 2 * (n + 1) by omega, pow_mul, sq_abs, ← pow_mul]
    simp_rw [heven]
    have hKpow : K ^ (m : ℝ) = max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2 := by
      dsimp only [K, m]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
    have hG_nn : 0 ≤ G * ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂μ :=
      mul_nonneg (NNReal.coe_nonneg _) hgi_nn
    have hval_nn : 0 ≤ ∫ x, (φ : E → ℝ) x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    calc ∫ x, (φ : E → ℝ) x ^ m ∂μ
        ≤ (G * ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂μ) ^ n *
            (Nat.factorial (n + 1) : ℝ) ^ 2 * ∫ x, (φ : E → ℝ) x ^ 2 ∂μ :=
          integral_pow_le_mul_factorial_sq_mul μ hE (φ.contDiff.of_le (by simp))
            φ.hasCompactSupport n
      _ ≤ (max G 1 * Nφ ^ 2) ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2 * Nφ ^ 2 := by gcongr
      _ = (max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2) * Nφ ^ m := by
          rw [mul_pow, ← pow_mul, show m = 2 * n + 2 by rfl]; ring
      _ = (K * Nφ) ^ (m : ℝ) := by
          rw [Real.mul_rpow hK_nn (norm_nonneg _), hKpow, Real.rpow_natCast]
  have hmem : Integrable (fun x ↦ |(φ : E → ℝ) x| ^ (m : ℝ)) μ :=
    (φ.contDiff.continuous.abs.rpow_const fun _ ↦
      Or.inr hm_pos.le).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_left (g := fun r : ℝ ↦ |r| ^ (m : ℝ))
          (by rw [abs_zero, Real.zero_rpow hm_pos.ne']))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top m) φ.aestronglyMeasurable, ENNReal.toReal_natCast, one_div]
  have hlint : ∫⁻ x, ‖(φ : E → ℝ) x‖ₑ ^ (m : ℝ) ∂μ =
      ENNReal.ofReal (∫ x, |(φ : E → ℝ) x| ^ (m : ℝ) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hmem (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_pos.le]
  rw [hlint]
  calc (ENNReal.ofReal (∫ x, |(φ : E → ℝ) x| ^ (m : ℝ) ∂μ)) ^ (m : ℝ)⁻¹
      ≤ (ENNReal.ofReal ((K * Nφ) ^ (m : ℝ))) ^ (m : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)
    _ = ENNReal.ofReal (K * Nφ) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK_nn (norm_nonneg _)) hm_pos.le,
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hm_pos.ne', ENNReal.rpow_one]
    _ = (Real.toNNReal K : ℝ≥0∞) * ‖W1p.ofTestFunctionₗ μ ⊤ 2 φ‖ₑ := by
        rw [ENNReal.ofReal_mul hK_nn, ← ofReal_norm]; rfl

private theorem exists_eLpNorm_value_le_dim2_even (hE : finrank ℝ E = 2) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ u : W1p μ ⊤ 2,
      eLpNorm (W1p.value u : E → ℝ) ((2 * n + 2 : ℕ) : ℝ≥0∞) μ ≤ C * ‖u‖ₑ := by
  let G : ℝ := (lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ)
  let m : ℕ := 2 * n + 2
  let K : ℝ := (max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2) ^ ((m : ℝ)⁻¹)
  refine ⟨Real.toNNReal K, fun u ↦ ?_⟩
  obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := 2) ENNReal.ofNat_ne_top u)
  choose φ hφ using hu_mem
  have hlim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ μ ⊤ 2 (φ k)) atTop (𝓝 u) :=
    hu_lim.congr fun k ↦ (hφ k).symm
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W1p.valueL.continuous.tendsto u).comp hlim)).exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ (φ (ns k) : E → ℝ) x) atTop (𝓝 (W1p.value u x)) := by
    filter_upwards [ae_of_restrict_top hns,
      ae_all_iff.2 fun k ↦ W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) (φ k)]
      with x hx hvx
    simpa only [Function.comp_apply, W1p.valueL_apply, hvx] using hx
  have hnorm_lim : Tendsto (fun k ↦ (Real.toNNReal K : ℝ≥0∞) *
      ‖W1p.ofTestFunctionₗ μ ⊤ 2 (φ (ns k))‖ₑ) atTop (𝓝 ((Real.toNNReal K : ℝ≥0∞) * ‖u‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto u).comp (hlim.comp hmono.tendsto_atTop))
      (Or.inr ENNReal.coe_ne_top)
  calc eLpNorm (W1p.value u : E → ℝ) (m : ℝ≥0∞) μ
      ≤ atTop.liminf (fun k ↦ eLpNorm (φ (ns k) : E → ℝ) (m : ℝ≥0∞) μ) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (φ (ns k)).aestronglyMeasurable) _
          (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable (W1p.value u))) hae
    _ ≤ atTop.liminf (fun k ↦ (Real.toNNReal K : ℝ≥0∞) * ‖W1p.ofTestFunctionₗ μ ⊤ 2 (φ (ns k))‖ₑ) :=
        liminf_le_liminf (.of_forall fun k ↦ eLpNorm_test_le_dim2_even hE n (φ (ns k)))
    _ = (Real.toNNReal K : ℝ≥0∞) * ‖u‖ₑ := hnorm_lim.liminf_eq

/-- Whole-space `W^{1,2}(E)` Sobolev inequality across all dimensions `N = finrank ℝ E ≥ 1`:
for `2 ≤ q < ∞` with `2⁻¹ ≤ q⁻¹ + N⁻¹`, there is `C` with `‖u‖_{L^q(μ)} ≤ C ‖u‖_{W^{1,2}}`. -/
theorem W1p.exists_eLpNorm_value_le_top [Nontrivial E] {q : ℝ≥0∞}
    (hq2 : 2 ≤ q) (hq : q ≠ ∞) (hsub : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : W1p μ ⊤ 2, eLpNorm (W1p.value u : E → ℝ) q μ ≤ C * ‖u‖ₑ := by
  have hN1 : 1 ≤ finrank ℝ E := finrank_pos
  rcases eq_or_ne (finrank ℝ E) 1 with h1 | hne1
  · exact exists_eLpNorm_value_le_dim1 h1 hq2
  rcases eq_or_ne (finrank ℝ E) 2 with h2 | hne2
  · obtain ⟨n, hn⟩ := exists_nat_gt (q.toReal / 2)
    have hqr : q ≤ ((2 * n + 2 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
    obtain ⟨C, hC⟩ := exists_eLpNorm_value_le_dim2_even (μ := μ) h2 n
    exact exists_eLpNorm_value_le_of_le_endpoint hC hq2 hqr
  · have hN3 : 3 ≤ finrank ℝ E := by omega
    have hN_pos : (0 : ℝ) < finrank ℝ E := by positivity
    have hN2_pos : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
      have h3 : (3 : ℝ) ≤ finrank ℝ E := Nat.cast_le.mpr hN3; linarith
    set pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 2))
    have hpstar_pos : (0 : ℝ) < 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 2) := by positivity
    have hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpstar_pos,
        ← ENNReal.ofReal_inv_of_pos hN_pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity), h2]
      congr 1; field_simp [hN_pos.ne', hN2_pos.ne']; ring
    have hqr : q ≤ pstar := by
      rw [← hexp] at hsub
      exact ENNReal.inv_le_inv.1 ((ENNReal.add_le_add_iff_right
        (ENNReal.inv_ne_top.2 (by exact_mod_cast hN_pos.ne'))).1 hsub)
    have hfact : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
    let S := W1p.sobolevEmbeddingTopL (mu := μ) (p := 2) ENNReal.ofReal_ne_top hexp
    let Cs : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ μ 2
    refine exists_eLpNorm_value_le_of_le_endpoint (r := pstar) (C_r := Cs) (fun u ↦ ?_) hq2 hqr
    rw [← eLpNorm_congr_ae (ae_of_restrict_top
      (W1p.coeFn_sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp u))]
    have heq : eLpNorm (S u : E → ℝ) pstar μ = ‖S u‖ₑ := by
      rw [MeasureTheory.Lp.eNorm_def]
      exact congrArg (fun ν ↦ eLpNorm (S u : E → ℝ) pstar ν) (restrict_top_eq μ).symm
    rw [heq, ← ofReal_norm, ← ofReal_norm]
    have hbd : ‖S u‖ ≤ (Cs : ℝ) * ‖u‖ :=
      (by simpa [Cs] using W1p.norm_sobolevEmbeddingTopL_le ENNReal.ofReal_ne_top hexp u :
        ‖S u‖ ≤ (Cs : ℝ) * ‖W1p.gradient u‖).trans
        (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) Cs.coe_nonneg)
    exact (ENNReal.ofReal_le_ofReal hbd).trans_eq
      (by rw [ENNReal.ofReal_mul Cs.coe_nonneg, ENNReal.ofReal_coe_nnreal])

end WholeSpaceW12

namespace ConfinedH1

/-- Uniform `L^q(μ)` Sobolev bound on `ConfinedH1 μ V` (`2 ≤ q < ∞`, `2⁻¹ ≤ q⁻¹ + N⁻¹`). -/
theorem exists_eLpNorm_value_le [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ}
    {a₀ : ℝ} [IsConfiningPotential μ V a₀] {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq : q ≠ ∞)
    (hsub : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : ConfinedH1 μ V, eLpNorm (W1p.value (toW1p u) : E → ℝ) q μ ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_top (μ := μ) hq2 hq hsub
  refine ⟨C * ‖toW1pL μ V‖₊, fun u ↦ ?_⟩
  calc eLpNorm (W1p.value (toW1p u) : E → ℝ) q μ
      ≤ C * ‖toW1pL μ V u‖ₑ := by rw [toW1pL_apply]; exact hC (toW1p u)
    _ ≤ C * (‖toW1pL μ V‖ₑ * ‖u‖ₑ) := mul_le_mul_right ((toW1pL μ V).le_opENorm u) _
    _ = ((C * ‖toW1pL μ V‖₊ : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ := by rw [ENNReal.coe_mul, mul_assoc]; rfl

/-- Every `u : ConfinedH1 μ V` belongs to `L^q(μ)` (`2 ≤ q < ∞`, `2⁻¹ ≤ q⁻¹ + N⁻¹`). -/
theorem memLp_value [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq : q ≠ ∞)
    (hsub : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (u : ConfinedH1 μ V) :
    MemLp (W1p.value (toW1p u) : E → ℝ) q μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_value_le (μ := μ) (V := V) hq2 hq hsub
  exact (hC u).trans_lt (by finiteness)

/-- Continuous linear Sobolev embedding `ConfinedH1 μ V →L[ℝ] Lp ℝ q μ` (`2 ≤ q < ∞`,
`2⁻¹ ≤ q⁻¹ + (finrank ℝ E)⁻¹`). -/
def toLpExpL [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq : q ≠ ∞)
    (hsub : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) : ConfinedH1 μ V →L[ℝ] Lp ℝ q μ :=
  let hbound := exists_eLpNorm_value_le (μ := μ) (V := V) hq2 hq hsub
  ({ toFun := fun u ↦ (memLp_value hq2 hq hsub u).toLp (W1p.value (toW1p u))
     map_add' := fun u v ↦ by
       rw [← MemLp.toLp_add]
       exact MemLp.toLp_congr _ _
         (by rw [toW1p_add]; exact ae_of_restrict_top (W1p.value_add_ae _ _))
     map_smul' := fun c u ↦ by
       rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
       exact MemLp.toLp_congr _ _
         (by rw [toW1p_smul]; exact ae_of_restrict_top (W1p.value_smul_ae _ _)) } :
      ConfinedH1 μ V →ₗ[ℝ] Lp ℝ q μ).mkContinuous (hbound.choose : ℝ) fun u ↦ by
    change ‖(memLp_value hq2 hq hsub u).toLp _‖ ≤ _; rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (by finiteness : (hbound.choose : ℝ≥0∞) * ‖u‖ₑ ≠ ∞) (hbound.choose_spec u)

/-- Unfolding characterization of `ConfinedH1.toLpExpL`. -/
theorem toLpExpL_def [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq : q ≠ ∞)
    (hsub : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (u : ConfinedH1 μ V) :
    toLpExpL μ V hq2 hq hsub u = (memLp_value hq2 hq hsub u).toLp (W1p.value (toW1p u)) := (rfl)

/-- Almost-everywhere identification of `ConfinedH1.toLpExpL u` with `W1p.value (toW1p u)`. -/
theorem toLpExpL_apply_ae [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq : q ≠ ∞)
    (hsub : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) (u : ConfinedH1 μ V) :
    (toLpExpL μ V hq2 hq hsub u : E → ℝ) =ᵐ[μ] W1p.value (toW1p u) :=
  (memLp_value hq2 hq hsub u).coeFn_toLp

/-- The Sobolev embedding `ConfinedH1.toLpExpL` is injective. -/
theorem toLpExpL_injective [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq : q ≠ ∞)
    (hsub : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) :
    Function.Injective (toLpExpL μ V hq2 hq hsub) := fun u v huv ↦ by
  refine ext_toW1p (W1p.ext_value (Lp.ext (ae_restrict_top_of_ae ?_)))
  filter_upwards [toLpExpL_apply_ae hq2 hq hsub u, toLpExpL_apply_ae hq2 hq hsub v] with x hu hv
  rw [← hu, ← hv, huv]

end ConfinedH1
end SobolevEmbeddings

/-! ### Compact Rellich--Kondrachov embeddings and Ehrling interpolation -/

section Compactness
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
namespace ConfinedH1

private def ballValRes (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) :
    W1p μ ⊤ 2 →L[ℝ] Lp ℝ 2 (μ.restrict (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens E)) :=
  (W1p.valueL (mu := μ) (Omega := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩) (p := 2)).comp
    (W1p.restrictL (le_top : (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens E) ≤ ⊤))

private def ballExt (μ : Measure E) (R : ℝ) :
    Lp ℝ 2 (μ.restrict (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens E)) →L[ℝ]
      Lp ℝ 2 (μ.restrict ((⊤ : Opens E) : Set E)) :=
  (extendByZeroLpₗᵢ ℝ μ Metric.isOpen_ball.nullMeasurableSet (subset_univ _)).toContinuousLinearMap

private def ballApprox (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] (R : ℝ) : ConfinedH1 μ V →L[ℝ] Lp ℝ 2 μ :=
  (lpTopₗᵢ μ 2).toContinuousLinearMap.comp
    ((ballExt μ R).comp ((ballValRes μ R).comp (toW1pL μ V)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem subcritical_interp_exponent [Nontrivial E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq2 : 2 ≤ q) (hq : q ≠ ∞) (hsub : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) :
    ∃ (s : ℝ≥0∞) (θ : ℝ), 1 ≤ s ∧ s ≠ ∞ ∧ (2 : ℝ≥0∞)⁻¹ < s⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ ∧
      0 ≤ θ ∧ θ < 1 ∧ q⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * s⁻¹ :=
  exists_inv_eq_of_inv_lt_inv_add Fact.out hq hq2 hsub

private theorem two_le_of_interp_pos {q s : ℝ≥0∞} {θ : ℝ} (hq2 : 2 ≤ q) (hθpos : 0 < θ)
    (hθ1 : θ < 1) (hrel : q⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * s⁻¹) :
    (2 : ℝ≥0∞) ≤ s := by
  refine ENNReal.inv_le_inv.1 ?_; by_contra hlt; push Not at hlt
  have h1 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hθ1.le) hθpos.le, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  exact (ENNReal.inv_le_inv.2 hq2).not_gt (by
    rw [h1, hrel]
    exact ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (by norm_num)))
      (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hθpos).ne' ENNReal.ofReal_ne_top hlt))

private theorem ehrling_weighted_amgm {θ ε M a b : ℝ} (hθpos : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε)
    (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let t : ℝ := ε / (θ * M ^ 2)
    let K : ℝ := (1 - θ) * t ^ (-(θ / (1 - θ)))
    a ^ (1 - θ) * (M ^ 2 * b) ^ θ ≤ ε * b + K * a := by
  intro t K
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
  have ht_pos : 0 < t := by positivity
  have hMb : 0 ≤ M ^ 2 * b := mul_nonneg (sq_nonneg M) hb
  have ht1 : 0 ≤ t ^ (-(θ / (1 - θ))) := Real.rpow_nonneg ht_pos.le _
  have ht_pow : (t ^ (-(θ / (1 - θ)))) ^ (1 - θ) * t ^ θ = 1 := by
    rw [← Real.rpow_mul ht_pos.le, neg_mul, div_mul_cancel₀ _ h1θ_pos.ne',
      ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  have hrescale : a ^ (1 - θ) * (M ^ 2 * b) ^ θ =
      (t ^ (-(θ / (1 - θ))) * a) ^ (1 - θ) * (t * (M ^ 2 * b)) ^ θ := by
    rw [Real.mul_rpow ht1 ha, Real.mul_rpow ht_pos.le hMb]
    calc a ^ (1 - θ) * (M ^ 2 * b) ^ θ
        = ((t ^ (-(θ / (1 - θ)))) ^ (1 - θ) * t ^ θ) * (a ^ (1 - θ) * (M ^ 2 * b) ^ θ) := by
          rw [ht_pow, one_mul]
      _ = ((t ^ (-(θ / (1 - θ)))) ^ (1 - θ) * a ^ (1 - θ)) * (t ^ θ * (M ^ 2 * b) ^ θ) := by ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1θ_pos.le hθpos.le
    (mul_nonneg ht1 ha) (mul_nonneg ht_pos.le hMb) (sub_add_cancel 1 θ)
  have hθt : θ * (t * M ^ 2) = ε := by dsimp only [t]; field_simp [hθpos.ne', hM.ne']
  have hcomb : (1 - θ) * (t ^ (-(θ / (1 - θ))) * a) + θ * (t * (M ^ 2 * b)) = ε * b + K * a := by
    dsimp only [K]
    calc (1 - θ) * (t ^ (-(θ / (1 - θ))) * a) + θ * (t * (M ^ 2 * b))
        = (θ * (t * M ^ 2)) * b + ((1 - θ) * t ^ (-(θ / (1 - θ)))) * a := by ring
      _ = ε * b + ((1 - θ) * t ^ (-(θ / (1 - θ)))) * a := by rw [hθt]
  exact (hrescale.symm ▸ hamgm).trans_eq hcomb

section CompactTheorems
variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
  [hV : IsConfiningPotential μ V a₀]
include hV

private theorem isCompactOperator_ballApprox (R : ℝ) :
    IsCompactOperator (ballApprox μ V R) := by
  let B : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hVc : IsCompact (closure ((B : Opens E) : Set E)) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have h1 : IsCompactOperator ((ballValRes μ R).comp (toW1pL μ V)) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (W1p.isCompactOperator_valueL_restrictL (mu := μ) (Omega := ⊤) (V := B) (p := 2)
      hVc (subset_univ _)).comp_clm (toW1pL μ V)
  have h2 : IsCompactOperator ((ballExt μ R).comp ((ballValRes μ R).comp (toW1pL μ V))) := by
    rw [ContinuousLinearMap.coe_comp]; exact h1.clm_comp (ballExt μ R)
  change IsCompactOperator ((lpTopₗᵢ μ 2).toContinuousLinearMap.comp
    ((ballExt μ R).comp ((ballValRes μ R).comp (toW1pL μ V))))
  rw [ContinuousLinearMap.coe_comp]; exact h2.clm_comp (lpTopₗᵢ μ 2).toContinuousLinearMap

private theorem ballApprox_apply_ae (R : ℝ) (u : ConfinedH1 μ V) :
    (ballApprox μ V R u : E → ℝ) =ᵐ[μ] (Metric.ball (0 : E) R).indicator (W1p.value (toW1p u)) := by
  let B : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hres : (ballValRes μ R (toW1p u) : E → ℝ) =ᵐ[μ.restrict B]
      (W1p.value (toW1p u) : E → ℝ) := by
    dsimp only [ballValRes]; rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    exact W1p.value_restrictL_ae (le_top : B ≤ ⊤) (toW1p u)
  have hind : (ballExt μ R (ballValRes μ R (toW1p u)) : E → ℝ) =ᵐ[μ]
      (Metric.ball (0 : E) R).indicator (W1p.value (toW1p u)) :=
    Filter.EventuallyEq.trans
      (ae_of_restrict_top (coeFn_extendByZeroLpₗᵢ ℝ Metric.isOpen_ball.nullMeasurableSet
        (subset_univ _) (ballValRes μ R (toW1p u))))
      ((ae_eq_restrict_iff_indicator_ae_eq Metric.isOpen_ball.measurableSet).1 hres)
  have heval : ballApprox μ V R u = lpTopₗᵢ μ 2 (ballExt μ R (ballValRes μ R (toW1p u))) := by
    dsimp only [ballApprox]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, toW1pL_apply]; rfl
  rw [heval]; exact (coeFn_lpTopₗᵢ _).trans hind

/-- **Confined Rellich--Kondrachov compactness in `L²`**: for any confining potential `V`, the
canonical embedding `ConfinedH1.toLpL μ V : H_V(E) →L[ℝ] L²(E, μ)` is a compact operator. -/
theorem isCompactOperator_toLpL : IsCompactOperator (toLpL μ V) := by
  choose R hR using fun n : ℕ ↦ hV.coercive ((n : ℝ) + 1)
  have hnorm_le (n : ℕ) : ‖toLpL μ V - ballApprox μ V (R n)‖ ≤ √(((n : ℝ) + 1)⁻¹) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sub_apply, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (inv_nonneg.2 hn.le)]
    have hmul : ((n : ℝ) + 1) * ‖toLpL μ V u - ballApprox μ V (R n) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hle : ((n : ℝ) + 1) * ‖toLpL μ V u - ballApprox μ V (R n) u‖ ^ 2 ≤
          ‖weightedValue u‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
          ← integral_const_mul]
        refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq.const_mul _)
          (Lp.memLp _).norm.integrable_sq ?_
        filter_upwards [Lp.coeFn_sub (toLpL μ V u) (ballApprox μ V (R n) u), toLpL_apply_ae u,
          ballApprox_apply_ae (R n) u, weightedValue_apply_ae u, hR n, hV.ae_nonneg]
          with x hsub htl hba hw hRn hVx
        rw [hsub, Pi.sub_apply, htl, hba, hw, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
          mul_pow, Real.sq_sqrt hVx]
        by_cases hx : x ∈ Metric.ball (0 : E) (R n)
        · simp only [indicator_of_mem hx, sub_self, zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg hVx (sq_nonneg _)
        · rw [indicator_of_notMem hx, sub_zero]
          exact mul_le_mul_of_nonneg_right
            (hRn (by simpa [mem_ball, dist_zero_right] using hx)) (sq_nonneg _)
      rw [norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq]
      linarith [sq_nonneg ‖W1p.gradient (toW1p u)‖]
    have hdiv := div_le_div_of_nonneg_right hmul hn.le
    rwa [mul_div_cancel_left₀ _ hn.ne', div_eq_inv_mul] at hdiv
  have htend : Tendsto (fun n ↦ ballApprox μ V (R n)) atTop (𝓝 (toLpL μ V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sub_rev (ballApprox μ V (R n)) (toLpL μ V)).le.trans (hnorm_le n)) ?_
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun n ↦ isCompactOperator_ballApprox (R n))

/-- **Subcritical confined Rellich--Kondrachov compactness**: in positive dimension
`N = finrank ℝ E ≥ 1`, for every confining potential `V` and every subcritical exponent
`2 ≤ q < ∞` satisfying `2⁻¹ < q⁻¹ + N⁻¹`, the Sobolev embedding
`ConfinedH1.toLpExpL μ V : H_V(E) →L[ℝ] L^q(E, μ)` is a compact operator. -/
theorem isCompactOperator_toLpExpL [Nontrivial E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q)
    (hq : q ≠ ∞) (hsub : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) :
    IsCompactOperator (toLpExpL μ V hq2 hq hsub.le) := by
  have hS₀ (u : ConfinedH1 μ V) :
      (toLpExpL μ V hq2 hq hsub.le u : E → ℝ) =ᵐ[μ] (toLpL μ V u : E → ℝ) :=
    (toLpExpL_apply_ae hq2 hq hsub.le u).trans (toLpL_apply_ae u).symm
  obtain ⟨s, θ, hs₁, hs, h2s, hθ0, hθ1, hrel⟩ := subcritical_interp_exponent (E := E) hq2 hq hsub
  rcases hθ0.eq_or_lt with rfl | hθpos
  · exact (isCompactOperator_toLpL (μ := μ) (V := V)).of_forall_ae_eq_of_interpolation
      (toLpL μ V) le_rfl zero_lt_one
      (by have hqeq : q⁻¹ = (2 : ℝ≥0∞)⁻¹ := by simpa using hrel
          simp [hqeq]) hS₀ hS₀
  · have hs2 : (2 : ℝ≥0∞) ≤ s := two_le_of_interp_pos hq2 hθpos hθ1 hrel
    have hfact : Fact (1 ≤ s) := ⟨hs₁⟩
    exact (isCompactOperator_toLpL (μ := μ) (V := V)).of_forall_ae_eq_of_interpolation
      (toLpExpL μ V hs2 hs h2s.le) hθpos.le hθ1 hrel hS₀ fun u ↦
        (toLpExpL_apply_ae hq2 hq hsub.le u).trans (toLpExpL_apply_ae hs2 hs h2s.le u).symm

/-- **Subcritical Ehrling / Gagliardo--Nirenberg interpolation inequality**: in positive dimension
`N = finrank ℝ E ≥ 1`, for every subcritical exponent `2 ≤ q < ∞` satisfying `2⁻¹ < q⁻¹ + N⁻¹`
and every `ε > 0`, there exists `K ≥ 0` such that
`‖toLpExpL μ V hq2 hq hsub.le u‖² ≤ ε ‖u‖² + K ‖toLpL μ V u‖²` for all `u : ConfinedH1 μ V`. -/
theorem exists_norm_toLpExpL_sq_le_add [Nontrivial E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q)
    (hq : q ≠ ∞) (hsub : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ConfinedH1 μ V,
      ‖toLpExpL μ V hq2 hq hsub.le u‖ ^ 2 ≤ ε * ‖u‖ ^ 2 + K * ‖toLpL μ V u‖ ^ 2 := by
  obtain ⟨s, θ, hs₁, hs, h2s, hθ0, hθ1, hrel⟩ := subcritical_interp_exponent (E := E) hq2 hq hsub
  rcases hθ0.eq_or_lt with rfl | hθpos
  · refine ⟨1, zero_le_one, fun u ↦ ?_⟩
    have hq2_eq : q = 2 := inv_inj.1 (by simpa using hrel)
    have hnorm : ‖toLpExpL μ V hq2 hq hsub.le u‖ = ‖toLpL μ V u‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      have h1 : eLpNorm (toLpExpL μ V hq2 hq hsub.le u : E → ℝ) q μ =
          eLpNorm (W1p.value (toW1p u) : E → ℝ) q μ :=
        eLpNorm_congr_ae (toLpExpL_apply_ae hq2 hq hsub.le u)
      have h2 : eLpNorm (toLpL μ V u : E → ℝ) 2 μ = eLpNorm (W1p.value (toW1p u) : E → ℝ) 2 μ :=
        eLpNorm_congr_ae (toLpL_apply_ae u)
      rw [h1, h2, hq2_eq]
    rw [hnorm, one_mul]; linarith [mul_nonneg hε.le (sq_nonneg ‖u‖)]
  · have hs2 : (2 : ℝ≥0∞) ≤ s := two_le_of_interp_pos hq2 hθpos hθ1 hrel
    have hfact : Fact (1 ≤ s) := ⟨hs₁⟩
    let T := toLpExpL μ V hs2 hs h2s.le; let M : ℝ := ‖T‖ + 1
    have hM_pos : 0 < M := by positivity
    have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
    let t : ℝ := ε / (θ * M ^ 2); have ht_pos : 0 < t := by positivity
    refine ⟨(1 - θ) * t ^ (-(θ / (1 - θ))), by positivity, fun u ↦ ?_⟩
    have hinterp : eLpNorm (W1p.value (toW1p u) : E → ℝ) q μ ≤
        eLpNorm (W1p.value (toW1p u) : E → ℝ) 2 μ ^ (1 - θ) *
          eLpNorm (W1p.value (toW1p u) : E → ℝ) s μ ^ θ :=
      eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθpos.le, hθ1.le⟩ hrel
    have heq : eLpNorm (W1p.value (toW1p u) : E → ℝ) q μ =
        ENNReal.ofReal ‖toLpExpL μ V hq2 hq hsub.le u‖ := by
      rw [ofReal_norm, MeasureTheory.Lp.eNorm_def]
      exact eLpNorm_congr_ae (toLpExpL_apply_ae hq2 hq hsub.le u).symm
    have he2 : eLpNorm (W1p.value (toW1p u) : E → ℝ) 2 μ = ENNReal.ofReal ‖toLpL μ V u‖ := by
      rw [ofReal_norm, MeasureTheory.Lp.eNorm_def]; exact eLpNorm_congr_ae (toLpL_apply_ae u).symm
    have hes : eLpNorm (W1p.value (toW1p u) : E → ℝ) s μ = ENNReal.ofReal ‖T u‖ := by
      rw [ofReal_norm, MeasureTheory.Lp.eNorm_def]
      exact eLpNorm_congr_ae (toLpExpL_apply_ae hs2 hs h2s.le u).symm
    rw [heq, he2, hes, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h1θ_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθpos.le,
      ← ENNReal.ofReal_mul (by positivity)] at hinterp
    have hreal : ‖toLpExpL μ V hq2 hq hsub.le u‖ ≤ ‖toLpL μ V u‖ ^ (1 - θ) * ‖T u‖ ^ θ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hinterp
    have hsq : ‖toLpExpL μ V hq2 hq hsub.le u‖ ^ 2 ≤
        (‖toLpL μ V u‖ ^ 2) ^ (1 - θ) * (‖T u‖ ^ 2) ^ θ := by
      calc ‖toLpExpL μ V hq2 hq hsub.le u‖ ^ 2
          ≤ (‖toLpL μ V u‖ ^ (1 - θ) * ‖T u‖ ^ θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hreal 2
        _ = (‖toLpL μ V u‖ ^ (1 - θ)) ^ (2 : ℝ) * (‖T u‖ ^ θ) ^ (2 : ℝ) := by
            rw [mul_pow]; simp only [Real.rpow_two]
        _ = (‖toLpL μ V u‖ ^ 2) ^ (1 - θ) * (‖T u‖ ^ 2) ^ θ := by
            rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
              mul_comm (1 - θ) 2, mul_comm θ 2, Real.rpow_mul (norm_nonneg _),
              Real.rpow_mul (norm_nonneg _), Real.rpow_two, Real.rpow_two]
    have hTu : ‖T u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
      have h1 : ‖T u‖ ≤ M * ‖u‖ :=
        (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq_M : ‖toLpExpL μ V hq2 hq hsub.le u‖ ^ 2 ≤
        (‖toLpL μ V u‖ ^ 2) ^ (1 - θ) * (M ^ 2 * ‖u‖ ^ 2) ^ θ :=
      hsq.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sq_nonneg _) hTu hθpos.le) (by positivity))
    exact hsq_M.trans (ehrling_weighted_amgm hθpos hθ1 hε hM_pos (sq_nonneg _) (sq_nonneg _))

end CompactTheorems
end ConfinedH1
end Compactness

/-! ### Lattice stability (`posPart`, `negPart`, `abs`) -/

section LatticeStability
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : E → ℝ} {a₀ : ℝ} [hV : IsConfiningPotential μ V a₀]
include hV
namespace ConfinedH1

private theorem memConfinedH1_posPart {w : W1p μ ⊤ 2} (hw : MemConfinedH1 μ V w) :
    MemConfinedH1 μ V (W1p.posPart ENNReal.ofNat_ne_top w) := by
  have hval : (W1p.value (W1p.posPart ENNReal.ofNat_ne_top w) : E → ℝ) =ᵐ[μ]
      fun x ↦ max (W1p.value w x) 0 :=
    ae_of_restrict_top (W1p.value_posPart ENNReal.ofNat_ne_top w ▸ Lp.coeFn_posPart (W1p.value w))
  refine memConfinedH1_def.2 (hw.integrable.norm.mono' (hV.aestronglyMeasurable.mul
    ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).pow 2))
    (hval.mono fun x hx ↦ ?_))
  rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg (max (W1p.value w x) 0)), abs_of_nonneg (sq_nonneg (W1p.value w x))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases h : 0 ≤ W1p.value w x
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h), zero_pow two_ne_zero]; exact sq_nonneg _

/-- Positive part `u⁺` in `ConfinedH1 μ V`. -/
def posPart (u : ConfinedH1 μ V) : ConfinedH1 μ V :=
  ofW1p (W1p.posPart ENNReal.ofNat_ne_top (toW1p u))
    (memConfinedH1_posPart (hV := hV) (toW1p_mem u))

@[simp, grind =]
theorem toW1p_posPart (u : ConfinedH1 μ V) :
    toW1p (posPart u) = W1p.posPart ENNReal.ofNat_ne_top (toW1p u) := toW1p_ofW1p _ _

/-- Almost-everywhere value of `posPart u`. -/
theorem value_posPart_ae (u : ConfinedH1 μ V) :
    (W1p.value (toW1p (posPart u)) : E → ℝ) =ᵐ[μ] fun x ↦ max (W1p.value (toW1p u) x) 0 := by
  rw [toW1p_posPart]
  exact ae_of_restrict_top
    (W1p.value_posPart ENNReal.ofNat_ne_top (toW1p u) ▸ Lp.coeFn_posPart (W1p.value (toW1p u)))

/-- Negative part `u⁻ = (-u)⁺` in `ConfinedH1 μ V`. -/
def negPart (u : ConfinedH1 μ V) : ConfinedH1 μ V := posPart (-u)

/-- Definitional formula for `ConfinedH1.negPart`. -/
theorem negPart_def (u : ConfinedH1 μ V) : negPart u = posPart (-u) := (rfl)

@[simp, grind =]
theorem toW1p_negPart (u : ConfinedH1 μ V) :
    toW1p (negPart u) = W1p.negPart ENNReal.ofNat_ne_top (toW1p u) := by
  rw [negPart_def, toW1p_posPart, toW1p_neg]; rfl

/-- Jordan decomposition `u⁺ - u⁻ = u` in `ConfinedH1 μ V`. -/
@[simp]
theorem posPart_sub_negPart (u : ConfinedH1 μ V) : posPart u - negPart u = u :=
  ext_toW1p (by rw [toW1p_sub, toW1p_posPart, toW1p_negPart]; exact W1p.posPart_sub_negPart _ _)

/-- Modulus `|u| = u⁺ + u⁻` in `ConfinedH1 μ V`. -/
def abs (u : ConfinedH1 μ V) : ConfinedH1 μ V := posPart u + negPart u

/-- Definitional formula for `ConfinedH1.abs`. -/
theorem abs_def (u : ConfinedH1 μ V) : abs u = posPart u + negPart u := (rfl)

@[simp, grind =]
theorem toW1p_abs (u : ConfinedH1 μ V) :
    toW1p (abs u) = W1p.abs ENNReal.ofNat_ne_top (toW1p u) := by
  rw [abs_def, toW1p_add, toW1p_posPart, toW1p_negPart]; rfl

/-- Almost-everywhere value of `abs u`. -/
theorem value_abs_ae (u : ConfinedH1 μ V) :
    (W1p.value (toW1p (abs u)) : E → ℝ) =ᵐ[μ] fun x ↦ |W1p.value (toW1p u) x| := by
  rw [toW1p_abs]; exact ae_of_restrict_top (W1p.value_abs_ae ENNReal.ofNat_ne_top (toW1p u))

/-- Taking the positive part does not increase the `ConfinedH1` norm. -/
theorem norm_posPart_le (u : ConfinedH1 μ V) : ‖posPart u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral, norm_sq_eq_integral]
  refine add_le_add ?_ ?_
  · refine integral_mono_ae
      (integrable_of_restrict_top ((memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.gradient (toW1p (posPart u)))).aestronglyMeasurable).1
        (Lp.memLp (W1p.gradient (toW1p (posPart u))))))
      (integrable_of_restrict_top ((memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.gradient (toW1p u))).aestronglyMeasurable).1
        (Lp.memLp (W1p.gradient (toW1p u))))) ?_
    filter_upwards [ae_of_restrict_top (W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (toW1p u))]
      with x hx
    rw [toW1p_posPart, hx]
    by_cases h : 0 < W1p.value (toW1p u) x
    · simp [Set.indicator_of_mem (show x ∈ {y | 0 < W1p.value (toW1p u) y} from h)]
    · simp [Set.indicator_of_notMem (show x ∉ {y | 0 < W1p.value (toW1p u) y} from h)]
  · refine integral_mono_ae (toW1p_mem (posPart u)).integrable (toW1p_mem u).integrable ?_
    filter_upwards [value_posPart_ae u, hV.ae_nonneg] with x hx hVx
    rw [hx]; refine mul_le_mul_of_nonneg_left ?_ hVx
    by_cases h : 0 ≤ W1p.value (toW1p u) x
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), zero_pow two_ne_zero]; exact sq_nonneg _

/-- Taking the negative part does not increase the `ConfinedH1` norm. -/
theorem norm_negPart_le (u : ConfinedH1 μ V) : ‖negPart u‖ ≤ ‖u‖ :=
  (norm_posPart_le (-u)).trans_eq (norm_neg u)

/-- Taking the modulus preserves the `ConfinedH1` norm exactly: `‖|u|‖ = ‖u‖`. -/
theorem norm_abs (u : ConfinedH1 μ V) : ‖abs u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral, norm_sq_eq_integral]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [ae_of_restrict_top (W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top (toW1p u))]
      with x hx
    rw [toW1p_abs, hx]
  · exact integral_congr_ae ((value_abs_ae u).mono fun _ hx ↦ by dsimp only; rw [hx, sq_abs])

end ConfinedH1
end LatticeStability

/-! ### Smooth density in `ConfinedH1 μ V` and `Lp ℝ 2 μ` -/

section RadialCutoff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def radialBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

private def radialCutoff (n : ℕ) (x : E) : ℝ := radialBump (E := E) (((n : ℝ) + 1)⁻¹ • x)

private theorem contDiff_radialCutoff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialCutoff (E := E) n) :=
  (radialBump (E := E)).contDiff.comp (contDiff_const_smul _)

private theorem radialCutoff_nonneg (n : ℕ) (x : E) : 0 ≤ radialCutoff n x :=
  (radialBump (E := E)).nonneg

private theorem radialCutoff_le_one (n : ℕ) (x : E) : radialCutoff n x ≤ 1 :=
  (radialBump (E := E)).le_one

private theorem radialCutoff_eq_one_of_norm_le {n : ℕ} {x : E} (hx : ‖x‖ ≤ (n : ℝ) + 1) :
    radialCutoff n x = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine (radialBump (E := E)).one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
  change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1; rwa [inv_mul_le_iff₀ hn, mul_one]

private theorem radialCutoff_eq_zero_of_le_norm {n : ℕ} {x : E} (hx : 2 * ((n : ℝ) + 1) ≤ ‖x‖) :
    radialCutoff n x = 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine (radialBump (E := E)).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
  change 2 ≤ ((n : ℝ) + 1)⁻¹ * ‖x‖; rw [le_inv_mul_iff₀ hn]; linarith

private theorem radialCutoff_eventuallyEq_one {n : ℕ} {x : E} (hx : ‖x‖ < (n : ℝ) + 1) :
    radialCutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with _ hy
  exact radialCutoff_eq_one_of_norm_le (mem_ball_zero_iff.1 hy).le

private theorem exists_norm_gradient_radialCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((radialBump (E := E)).contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      ((radialBump (E := E)).hasCompactSupport.fderiv ℝ).norm
  refine ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun n x ↦ ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_gradient_eq_norm_fderiv]
  change ‖fderiv ℝ (fun y : E ↦ radialBump (E := E) (((n : ℝ) + 1)⁻¹ • y)) x‖ ≤ C
  rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
  exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (hC ⟨_, rfl⟩)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
end RadialCutoff

section SmoothDensity
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
namespace ConfinedH1
section RadialCutoffL
variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem radialCutoff_abs_le {C : ℝ} (hC : 0 ≤ C) (n : ℕ) (x : E) :
    |radialCutoff n x| ≤ 1 + C := by
  rw [abs_of_nonneg (radialCutoff_nonneg n x)]; linarith [radialCutoff_le_one n x]

private def radialCutoffL {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C)
    (n : ℕ) : W1p μ ⊤ 2 →L[ℝ] W1p μ ⊤ 2 :=
  W1p.contDiffSMulL (radialCutoff n) (contDiff_radialCutoff n) (M := 1 + C) (by linarith)
    (fun x _ ↦ radialCutoff_abs_le hC n x) (fun x _ ↦ by linarith [hgrad n x])

private theorem value_radialCutoffL_ae {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C) (n : ℕ) (w : W1p μ ⊤ 2) :
    ∀ᵐ x ∂μ, W1p.value (radialCutoffL (μ := μ) hC hgrad n w) x =
      radialCutoff n x * W1p.value w x :=
  (ae_of_restrict_top (W1p.value_contDiffSMul_ae (contDiff_radialCutoff n) (M := 1 + C)
    (by linarith) (fun x _ ↦ radialCutoff_abs_le hC n x)
    (fun x _ ↦ by linarith [hgrad n x]) w)).mono fun _ hx ↦ by
      simpa only [radialCutoffL, W1p.contDiffSMulL_apply, smul_eq_mul] using hx

private theorem gradient_radialCutoffL_ae {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C) (n : ℕ) (w : W1p μ ⊤ 2) :
    ∀ᵐ x ∂μ, W1p.gradient (radialCutoffL (μ := μ) hC hgrad n w) x =
      radialCutoff n x • W1p.gradient w x + W1p.value w x • ∇ (radialCutoff n) x :=
  (ae_of_restrict_top (W1p.gradient_contDiffSMul_ae (contDiff_radialCutoff n) (M := 1 + C)
    (by linarith) (fun x _ ↦ radialCutoff_abs_le hC n x)
    (fun x _ ↦ by linarith [hgrad n x]) w)).mono fun _ hx ↦ by
      simpa only [radialCutoffL, W1p.contDiffSMulL_apply] using hx
end RadialCutoffL

section DensityTheorems
variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ} {a₀ : ℝ}
  [hV : IsConfiningPotential μ V a₀]
include hV

private def truncateConfined {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C)
    (n : ℕ) (u : ConfinedH1 μ V) : ConfinedH1 μ V :=
  ofW1p (radialCutoffL hC hgrad n (toW1p u)) (by
    refine memConfinedH1_def.2 ((toW1p_mem u).integrable.norm.mono' (hV.aestronglyMeasurable.mul
      ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).pow 2)) ?_)
    filter_upwards [value_radialCutoffL_ae hC hgrad n (toW1p u), hV.ae_nonneg] with x hxv hVx
    rw [hxv, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hVx, abs_of_nonneg (sq_nonneg (radialCutoff n x)),
      abs_of_nonneg (sq_nonneg (W1p.value (toW1p u) x))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [radialCutoff_nonneg n x, radialCutoff_le_one n x])) hVx)

private theorem toW1p_truncateConfined {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C) (n : ℕ) (u : ConfinedH1 μ V) :
    toW1p (truncateConfined hC hgrad n u) = radialCutoffL hC hgrad n (toW1p u) := toW1p_ofW1p _ _

private theorem tendsto_truncateConfined {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C) (u : ConfinedH1 μ V) :
    Tendsto (fun n ↦ truncateConfined hC hgrad n u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hge (n : ℕ) : ∀ᵐ x ∂μ, W1p.gradient (toW1p (truncateConfined hC hgrad n u - u)) x =
      (radialCutoff n x - 1) • W1p.gradient (toW1p u) x +
        W1p.value (toW1p u) x • ∇ (radialCutoff n) x := by
    have hsub' : W1p.gradient (toW1p (truncateConfined hC hgrad n u - u)) =
        W1p.gradient (radialCutoffL hC hgrad n (toW1p u)) - W1p.gradient (toW1p u) := by
      rw [toW1p_sub, toW1p_truncateConfined, ← W1p.gradientL_apply, map_sub]
      simp only [W1p.gradientL_apply]
    filter_upwards [ae_of_restrict_top (Lp.coeFn_sub
      (W1p.gradient (radialCutoffL hC hgrad n (toW1p u))) (W1p.gradient (toW1p u))),
      gradient_radialCutoffL_ae hC hgrad n (toW1p u)] with x hs h1
    rw [hsub', hs, Pi.sub_apply, h1, sub_smul, one_smul]; abel
  have hgrad_lim : Tendsto (fun n ↦
      ∫ x, ‖W1p.gradient (toW1p (truncateConfined hC hgrad n u - u)) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * (‖W1p.gradient (toW1p u) x‖ ^ 2 + C ^ 2 * ‖W1p.value (toW1p u) x‖ ^ 2))
      (fun n ↦ (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).norm.pow 2)
      (((integrable_of_restrict_top ((memLp_two_iff_integrable_sq_norm
          (Lp.memLp (W1p.gradient (toW1p u))).aestronglyMeasurable).1
          (Lp.memLp (W1p.gradient (toW1p u))))).add
        ((memLp_of_restrict_top (Lp.memLp (W1p.value (toW1p u)))).norm.integrable_sq.const_mul
          (C ^ 2))).const_mul 2) (fun n ↦ (hge n).mono fun x hx ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), hx]
      have hs : |radialCutoff n x - 1| ≤ 1 :=
        abs_le.2 ⟨by linarith [radialCutoff_nonneg n x], by linarith [radialCutoff_le_one n x]⟩
      have hle : ‖(radialCutoff n x - 1) • W1p.gradient (toW1p u) x +
          W1p.value (toW1p u) x • ∇ (radialCutoff n) x‖ ≤
          ‖W1p.gradient (toW1p u) x‖ + C * ‖W1p.value (toW1p u) x‖ :=
        (norm_add_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hs)
          (by rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hgrad n x) (norm_nonneg _)))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2,
        sq_nonneg (‖W1p.gradient (toW1p u) x‖ - C * ‖W1p.value (toW1p u) x‖)]
    · filter_upwards [ae_all_iff.2 hge] with x hx
      refine tendsto_const_nhds.congr'
        ((tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun n hn ↦ ?_)
      have hpsi := radialCutoff_eventuallyEq_one (E := E) (n := n) (x := x) (by linarith)
      dsimp only; rw [hx n, hpsi.eq_of_nhds, hpsi.gradient_eq.trans (gradient_fun_const _ _),
        sub_self, zero_smul, smul_zero, add_zero, norm_zero, zero_pow two_ne_zero]
  have hve (n : ℕ) : ∀ᵐ x ∂μ, W1p.value (toW1p (truncateConfined hC hgrad n u - u)) x =
      (radialCutoff n x - 1) * W1p.value (toW1p u) x := by
    have hsub' : W1p.value (toW1p (truncateConfined hC hgrad n u - u)) =
        W1p.value (radialCutoffL hC hgrad n (toW1p u)) - W1p.value (toW1p u) := by
      rw [toW1p_sub, toW1p_truncateConfined, ← W1p.valueL_apply, map_sub]
      simp only [W1p.valueL_apply]
    filter_upwards [ae_of_restrict_top (Lp.coeFn_sub
      (W1p.value (radialCutoffL hC hgrad n (toW1p u))) (W1p.value (toW1p u))),
      value_radialCutoffL_ae hC hgrad n (toW1p u)] with x hs h1
    rw [hsub', hs, Pi.sub_apply, h1]; ring
  have hwt_lim : Tendsto (fun n ↦
      ∫ x, V x * (W1p.value (toW1p (truncateConfined hC hgrad n u - u)) x) ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ V x * (W1p.value (toW1p u) x) ^ 2)
      (fun n ↦ (toW1p_mem (truncateConfined hC hgrad n u - u)).integrable.aestronglyMeasurable)
      (toW1p_mem u).integrable (fun n ↦ ?_) ?_
    · filter_upwards [hve n, hV.ae_nonneg] with x hx hVx
      rw [hx, mul_pow, Real.norm_of_nonneg (mul_nonneg hVx (by positivity))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [radialCutoff_nonneg n x, radialCutoff_le_one n x])) hVx
    · filter_upwards [ae_all_iff.2 hve] with x hx
      refine tendsto_const_nhds.congr'
        ((tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun n hn ↦ by
          dsimp only; rw [hx n, radialCutoff_eq_one_of_norm_le (by linarith), sub_self, zero_mul,
            zero_pow two_ne_zero, mul_zero])
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp ((by simpa using hgrad_lim.add hwt_lim : Tendsto (fun n ↦
      (∫ x, ‖W1p.gradient (toW1p (truncateConfined hC hgrad n u - u)) x‖ ^ 2 ∂μ) +
        ∫ x, V x * (W1p.value (toW1p (truncateConfined hC hgrad n u - u)) x) ^ 2 ∂μ)
      atTop (𝓝 0)).congr fun n ↦ (norm_sq_eq_integral _).symm)

/-- **Density of smooth compactly supported test functions in `ConfinedH1 μ V`**: every `u ∈ H_V(E)`
is the limit in the weighted energy norm of a sequence of test functions `φ_k ∈ 𝓓(⊤, ℝ)`. -/
theorem denseRange_ofTestFunctionₗ : DenseRange (ofTestFunctionₗ μ V) := by
  obtain ⟨C, hC, hgrad⟩ := exists_norm_gradient_radialCutoff_le (E := E)
  intro u; rw [mem_closure_iff_seq_limit]
  have happrox (n : ℕ) : ∃ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖ofTestFunctionₗ μ V φ - truncateConfined hC hgrad n u‖ < ((n : ℝ) + 1)⁻¹ := by
    let un := truncateConfined hC hgrad n u; let m : ℕ := 2 * n + 2
    let Lχ := radialCutoffL (μ := μ) hC hgrad m
    have hχ_un : Lχ (toW1p un) = toW1p un := by
      refine W1p.ext_value (Lp.ext (ae_restrict_top_of_ae ?_))
      filter_upwards [value_radialCutoffL_ae hC hgrad m (toW1p un),
        value_radialCutoffL_ae hC hgrad n (toW1p u)] with x h1 h2
      rw [h1]
      by_cases hx : ‖x‖ ≤ 2 * ((n : ℝ) + 1)
      · rw [radialCutoff_eq_one_of_norm_le (by dsimp only [m]; push_cast; linarith), one_mul]
      · push Not at hx
        rw [toW1p_truncateConfined, h2, radialCutoff_eq_zero_of_le_norm hx.le, zero_mul, mul_zero]
    let R_m : ℝ := 2 * ((m : ℝ) + 1); obtain ⟨CV, hCV⟩ := hV.locallyBounded R_m
    set M_V : ℝ := max CV 0
    obtain ⟨w_seq, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.1
      (W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := 2) ENNReal.ofNat_ne_top (toW1p un))
    choose ψ hψ using hw_mem
    have hLχ_lim : Tendsto (fun k ↦ Lχ (W1p.ofTestFunctionₗ μ ⊤ 2 (ψ k))) atTop (𝓝 (toW1p un)) := by
      simpa only [hχ_un, Function.comp_def] using
        (Lχ.continuous.tendsto (toW1p un)).comp (hw_lim.congr fun k ↦ (hψ k).symm)
    let Φ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
      ⟨fun x ↦ radialCutoff m x * (ψ k : E → ℝ) x, (contDiff_radialCutoff m).mul (ψ k).contDiff,
        (ψ k).hasCompactSupport.mul_left, subset_univ _⟩
    have hΦ_eq (k : ℕ) :
        W1p.ofTestFunctionₗ μ ⊤ 2 (Φ k) = Lχ (W1p.ofTestFunctionₗ μ ⊤ 2 (ψ k)) := by
      refine W1p.ext_value (Lp.ext (ae_restrict_top_of_ae ?_))
      filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) (Φ k),
        value_radialCutoffL_ae hC hgrad m (W1p.ofTestFunctionₗ μ ⊤ 2 (ψ k)),
        W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) (ψ k)] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    have hΦ_w1p : Tendsto (fun k ↦ toW1p (ofTestFunctionₗ μ V (Φ k))) atTop (𝓝 (toW1p un)) := by
      simpa only [toW1p_ofTestFunctionₗ, hΦ_eq] using hLχ_lim
    have hΦ_conf : Tendsto (fun k ↦ ofTestFunctionₗ μ V (Φ k)) atTop (𝓝 un) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound (k : ℕ) : ‖ofTestFunctionₗ μ V (Φ k) - un‖ ^ 2 ≤
          (1 + M_V) * ‖toW1p (ofTestFunctionₗ μ V (Φ k)) - toW1p un‖ ^ 2 := by
        rw [norm_sq_eq_integral, ← toW1p_sub, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          ← W1p.integral_value_sq_eq_norm_value_sq,
          ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
          setIntegral_top_eq, setIntegral_top_eq]
        have hwt : ∫ x, V x * (W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k) - un)) x) ^ 2 ∂μ ≤
            M_V * ∫ x, (W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k) - un)) x) ^ 2 ∂μ := by
          rw [← integral_const_mul]
          have hint_rhs : Integrable (fun x ↦
              M_V * (W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k) - un)) x) ^ 2) μ :=
            ((memLp_of_restrict_top (Lp.memLp
              (W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k) - un))))).norm.integrable_sq.congr
              (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])).const_mul M_V
          have hvaleq : W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k) - un)) =
              W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k))) - W1p.value (toW1p un) := by
            rw [toW1p_sub, ← W1p.valueL_apply, map_sub]; simp only [W1p.valueL_apply]
          refine integral_mono_ae
            (toW1p_mem (ofTestFunctionₗ μ V (Φ k) - un)).integrable hint_rhs ?_
          filter_upwards [hCV, ae_of_restrict_top (Lp.coeFn_sub
            (W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k)))) (W1p.value (toW1p un))),
            W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) (Φ k),
            value_radialCutoffL_ae hC hgrad n (toW1p u)] with x hCVx hsub hΦx hunx
          by_cases hx : ‖x‖ ≤ R_m
          · exact mul_le_mul_of_nonneg_right ((hCVx hx).trans (le_max_left CV 0)) (sq_nonneg _)
          · push Not at hx
            have hn0 : radialCutoff n x = 0 := radialCutoff_eq_zero_of_le_norm
              (by dsimp only [R_m, m] at hx; push_cast at hx; linarith)
            have hunx' : W1p.value (toW1p un) x = 0 := by
              rw [toW1p_truncateConfined, hunx, hn0, zero_mul]
            have hΦx' : W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k))) x = 0 := by
              rw [toW1p_ofTestFunctionₗ, hΦx]; change radialCutoff m x * (ψ k : E → ℝ) x = 0
              rw [radialCutoff_eq_zero_of_le_norm hx.le, zero_mul]
            rw [hvaleq, hsub, Pi.sub_apply, hΦx', hunx', sub_self, zero_pow two_ne_zero,
              mul_zero, mul_zero]
        nlinarith [le_max_right CV 0, integral_nonneg (μ := μ) fun x ↦
            sq_nonneg ‖W1p.gradient (toW1p (ofTestFunctionₗ μ V (Φ k) - un)) x‖,
          integral_nonneg (μ := μ) fun x ↦
            sq_nonneg (W1p.value (toW1p (ofTestFunctionₗ μ V (Φ k) - un)) x)]
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp (squeeze_zero (fun _ ↦ sq_nonneg _) hbound (by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hΦ_w1p).pow 2).const_mul (1 + M_V)))
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hΦ_conf) ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨Φ k, by simpa [dist_eq_norm] using hk k le_rfl⟩
  choose φn hφn using happrox
  refine ⟨fun n ↦ ofTestFunctionₗ μ V (φn n), fun n ↦ ⟨φn n, rfl⟩,
    tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
    simpa using h0.add (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_truncateConfined hC hgrad u)))
  calc ‖ofTestFunctionₗ μ V (φn n) - u‖
      = ‖(ofTestFunctionₗ μ V (φn n) - truncateConfined hC hgrad n u) +
          (truncateConfined hC hgrad n u - u)‖ := by abel_nf
    _ ≤ ‖ofTestFunctionₗ μ V (φn n) - truncateConfined hC hgrad n u‖ +
          ‖truncateConfined hC hgrad n u - u‖ := norm_add_le _ _
    _ ≤ ((n : ℝ) + 1)⁻¹ + ‖truncateConfined hC hgrad n u - u‖ := add_le_add (hφn n).le le_rfl

/-- The canonical embedding `ConfinedH1.toLpL μ V` has dense range in `Lp ℝ 2 μ`. -/
theorem denseRange_toLpL : DenseRange (toLpL μ V) := by
  change Dense (Set.range (toLpL μ V))
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro f hf
  have hzero : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • (f : E → ℝ) x ∂μ = 0 := fun φ hφ hφc ↦ by
    let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
    rw [← (hf _ ⟨ofTestFunctionₗ μ V ψ, rfl⟩ : ⟪toLpL μ V (ofTestFunctionₗ μ V ψ), f⟫_ℝ = 0),
      L2.inner_def]
    exact integral_congr_ae ((toLpL_ofTestFunctionₗ_ae (μ := μ) (V := V) ψ).mono fun _ hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]; rfl)
  have hae0 : (f : E → ℝ) =ᵐ[μ] 0 :=
    (isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn univ)
      fun φ hφ hφc _ ↦ by simpa only [setIntegral_univ] using hzero φ hφ hφc).mono
      fun _ hx ↦ hx (mem_univ _)
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 μ).symm)

end DensityTheorems
end ConfinedH1
end SmoothDensity
end TauCeti
end
