module

public import PaperLib.InformationTheory.Entropy.MatrixPhiEntropy.SpectralChar

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Canonical Shannon and Power Generators in `MatrixPhiClass`

This module establishes membership in `MatrixPhiClass` ($\mathscr{F}_M$) for the two fundamental
generators of non-commutative $\Phi$-entropies:

- `PaperLib.InformationTheory.mulLog_mem_matrixPhiClass`: the Shannon entropy generator
  $\Phi_1(t) = t \log t$ belongs to $\mathscr{F}_M$, proved via joint convexity of the quantum
  relative entropy $\mathrm{Re}\,\mathrm{tr}(P (\log P - \log Q))$
  (`convexOn_re_relativeEntropy_posDef`) and condition (iii) of `matrixPhiClass_tfae`.
- `PaperLib.InformationTheory.rpow_div_mem_matrixPhiClass`: for every $p \in (1, 2]$, the power
  generator $\Phi_p(t) = t^p / p$ belongs to $\mathscr{F}_M$, proved for $p = 2$ via
  `sq_div_two_mem_matrixPhiClass` and for $p \in (1, 2)$ via the integral representation
  $y^{p-2} = c_p \int_0^\infty s^{p-2} (s + y)^{-1}\,ds$, Kronecker-product block lifting, and
  joint convexity of the matrix quadratic-over-linear map
  (`Matrix.quadOverLin_one_sub_smul_add_smul_le`) together with condition (v) of
  `matrixPhiClass_tfae`.

## Main results

- `PaperLib.InformationTheory.mulLog_mem_matrixPhiClass`.
- `PaperLib.InformationTheory.rpow_div_mem_matrixPhiClass`.

## References

- R. Y. Chen and J. A. Tropp, *Subadditivity of matrix $\varphi$-entropy and concentration of
  random matrices*, Electronic Journal of Probability 19 (2014), no. 27, 1–30,
  DOI: 10.1214/EJP.v19-2964.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace PaperLib.InformationTheory

open SpectralDetail

/-- **Shannon generator membership**: $t \mapsto t \log t$ belongs to `MatrixPhiClass`
($\mathscr{F}_M$). -/
theorem mulLog_mem_matrixPhiClass :
    MatrixPhiClass (fun t : ℝ ↦ t * Real.log t) := by
  set Φ : ℝ → ℝ := fun t ↦ t * Real.log t
  have hcont : ContinuousOn Φ (Set.Ici 0) := Real.continuous_mul_log.continuousOn
  have hconv : ConvexOn ℝ (Set.Ici 0) Φ := Real.convexOn_mul_log
  have hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0) :=
    contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)
  have hnaff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b := by
    rintro ⟨a, b, h⟩
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    have h2 := h 2 (by simp)
    simp only [Φ, zero_mul, Real.log_one, mul_zero] at h0 h1 h2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  have hiii : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        {p : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × selfAdjoint (Matrix (Fin d) (Fin d) ℂ) |
          (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
          ((p.1 + p.2 : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :
            Matrix (Fin d) (Fin d) ℂ).PosDef}
        (fun p ↦ RCLike.re (cfc Φ ((p.1 + p.2 : selfAdjoint _) : Matrix _ _ ℂ) -
          cfc Φ (p.1 : Matrix _ _ ℂ) - (daleckiiKreinCLM Φ p.1 p.2 : Matrix _ _ ℂ)).trace) := by
    intro d _
    let H := selfAdjoint (Matrix (Fin d) (Fin d) ℂ)
    let L : (H × H) →ₗ[ℝ] (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ) :=
      { toFun := fun p ↦ (((p.1 + p.2 : H) : Matrix _ _ ℂ), (p.1 : Matrix _ _ ℂ))
        map_add' := fun p q ↦ by ext <;> simp [AddSubgroup.coe_add, add_add_add_comm]
        map_smul' := fun r p ↦ by
          ext <;> simp [AddSubgroup.coe_add, smul_add]
          · rfl
          · rfl }
    have hpre : L ⁻¹' ({ρ : Matrix (Fin d) (Fin d) ℂ | ρ.PosDef} ×ˢ
        {σ : Matrix (Fin d) (Fin d) ℂ | σ.PosDef}) =
        {p : H × H | (p.1 : Matrix (Fin d) (Fin d) ℂ).PosDef ∧
          ((p.1 + p.2 : H) : Matrix (Fin d) (Fin d) ℂ).PosDef} := by
      ext p
      exact and_comm
    have hrel := convexOn_re_relativeEntropy_posDef (n := Fin d) (𝕜 := ℂ).comp_linearMap L
    rw [hpre] at hrel
    let linTr : (H × H) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ -RCLike.re (p.2 : Matrix (Fin d) (Fin d) ℂ).trace
        map_add' := fun p q ↦ by simp [AddSubgroup.coe_add]; ring
        map_smul' := fun r p ↦ by
          have hcoe : ((r • p.2 : H) : Matrix (Fin d) (Fin d) ℂ) =
              r • (p.2 : Matrix (Fin d) (Fin d) ℂ) := rfl
          simp [hcoe] }
    have hsum := hrel.add (linTr.convexOn hrel.1)
    refine hsum.congr ?_
    rintro ⟨A, B⟩ ⟨hA, hAB⟩
    dsimp only [Pi.add_apply, Function.comp_apply, L, linTr, LinearMap.coe_mk, AddHom.coe_mk]
    set ρ : Matrix (Fin d) (Fin d) ℂ := ((A + B : H) : Matrix (Fin d) (Fin d) ℂ)
    set σ : Matrix (Fin d) (Fin d) ℂ := (A : Matrix (Fin d) (Fin d) ℂ)
    have hρ_cfc : cfc Φ ρ = ρ * cfc Real.log ρ := by
      have hmul : cfc (fun x : ℝ ↦ id x * Real.log x) ρ = cfc id ρ * cfc Real.log ρ :=
        cfc_mul (R := ℝ) id Real.log ρ (ρ.finite_real_spectrum.continuousOn _) fun x hx ↦
          (Real.continuousAt_log
            (ne_of_gt (spectrum_subset_Ioi_of_posDef hAB hx))).continuousWithinAt
      simpa [Φ, cfc_id' ℝ ρ hAB.isHermitian.isSelfAdjoint] using hmul
    have hσ_cfc : cfc Φ σ = σ * cfc Real.log σ := by
      have hmul : cfc (fun x : ℝ ↦ id x * Real.log x) σ = cfc id σ * cfc Real.log σ :=
        cfc_mul (R := ℝ) id Real.log σ (σ.finite_real_spectrum.continuousOn _) fun x hx ↦
          (Real.continuousAt_log
            (ne_of_gt (spectrum_subset_Ioi_of_posDef hA hx))).continuousWithinAt
      simpa [Φ, cfc_id' ℝ σ hA.isHermitian.isSelfAdjoint] using hmul
    have hd_eq : ∀ x ∈ spectrum ℝ σ, deriv Φ x = Real.log x + 1 := by
      intro x hx
      have hx_pos : 0 < x := spectrum_subset_Ioi_of_posDef hA hx
      have hd : HasDerivAt Φ (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
      simpa [Φ, mul_inv_cancel₀ hx_pos.ne'] using hd.deriv
    have hd_cfc : cfc (deriv Φ) σ = cfc Real.log σ + 1 := by
      rw [cfc_congr hd_eq, cfc_add_const (R := ℝ) (1 : ℝ) Real.log σ (fun x hx ↦
        (Real.continuousAt_log (ne_of_gt (spectrum_subset_Ioi_of_posDef hA hx))).continuousWithinAt)
        hA.isHermitian.isSelfAdjoint, map_one, add_comm]
    have hB_eq : (B : Matrix (Fin d) (Fin d) ℂ) = ρ - σ := by
      dsimp [ρ, σ]
      simp
    have htr_dk : (daleckiiKreinCLM Φ A B).trace =
        ((cfc Real.log σ + 1) * (ρ - σ)).trace := by
      rw [trace_daleckiiKreinCLM, hd_cfc, hB_eq]
    have htr_main :
        (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace - (B : Matrix (Fin d) (Fin d) ℂ).trace =
        (cfc Φ ρ - cfc Φ σ - daleckiiKreinCLM Φ A B).trace := by
      rw [trace_sub, trace_sub, hρ_cfc, hσ_cfc, htr_dk, hB_eq]
      have hcomm1 : (cfc Real.log σ * ρ).trace = (ρ * cfc Real.log σ).trace :=
        trace_mul_comm _ _
      have hcomm2 : (cfc Real.log σ * σ).trace = (σ * cfc Real.log σ).trace :=
        trace_mul_comm _ _
      simp only [mul_sub, add_mul, one_mul, trace_sub, trace_add]
      rw [hcomm1, hcomm2]
      ring
    have hre := congrArg RCLike.re htr_main
    rw [← sub_eq_add_neg]
    exact hre
  exact (matrixPhiClass_def Φ).2 ⟨hcont, hconv, hdiff, hnaff,
    ((matrixPhiClass_tfae hcont hconv hdiff hnaff).out 2 3).mpr hiii⟩

private lemma rpow_sub_two_integral_scale {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let g : ℝ → ℝ := fun u ↦ u ^ (-r) / (u + 1)
    let Ir : ℝ := ∫ u in Set.Ioi (0 : ℝ), g u
    IntegrableOn g (Set.Ioi 0) ∧ 0 < Ir ∧
      ∀ y > 0, IntegrableOn (fun s : ℝ ↦ s ^ (-r) / (s + y)) (Set.Ioi 0) ∧
        ∫ s in Set.Ioi (0 : ℝ), s ^ (-r) / (s + y) = y ^ (-r) * Ir := by
  intro g Ir
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu)).div
      (by fun_prop) fun u hu ↦ by linarith [Set.mem_Ioi.1 hu])
  have hg_ioc : IntegrableOn g (Set.Ioc 0 1) := by
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-r)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -r)).1
    refine hrpow.mono' (hg_meas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hnonneg : 0 ≤ u ^ (-r) / (u + 1) :=
      div_nonneg (Real.rpow_nonneg hu0.le (-r)) (by linarith)
    rw [Real.norm_of_nonneg hnonneg]
    exact div_le_self (Real.rpow_nonneg hu0.le (-r)) (by linarith)
  have hg_ioi : IntegrableOn g (Set.Ioi 1) := by
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-r - 1)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -r - 1 < -1) zero_lt_one
    refine hrpow.mono' (hg_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hnonneg : 0 ≤ u ^ (-r) / (u + 1) :=
      div_nonneg (Real.rpow_nonneg hu0.le (-r)) (by linarith)
    rw [Real.norm_of_nonneg hnonneg, Real.rpow_sub hu0 (-r) 1, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le (-r)) hu0 (by linarith)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hg_ioc.union hg_ioi
  have hIr_pos : 0 < Ir := by
    have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun u hu ↦ zero_lt_one.trans hu.1
    have hcont12 : ContinuousOn g (Set.Icc 1 2) :=
      (continuousOn_id.rpow_const fun u hu ↦
        Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Icc.1 hu).1))).div
        (by fun_prop) fun u hu ↦ ne_of_gt (by linarith [(Set.mem_Icc.1 hu).1])
    have hint12 : 0 < ∫ u in (1 : ℝ)..2, g u :=
      intervalIntegral.integral_pos (by norm_num) hcont12
        (fun u hu ↦ div_nonneg (Real.rpow_nonneg (by linarith [hu.1]) (-r)) (by linarith [hu.1]))
        ⟨1, ⟨le_rfl, by norm_num⟩, by positivity⟩
    rw [intervalIntegral.integral_of_le (by norm_num)] at hint12
    have hmono := setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        div_nonneg (Real.rpow_nonneg (le_of_lt hu) (-r)) (by linarith [Set.mem_Ioi.1 hu]))
      (ae_of_all volume fun u hu ↦ hsub hu)
    exact hint12.trans_le hmono
  refine ⟨hg_int, hIr_pos, fun y hy ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ s ^ (-r) / (s + y)
  have hcomp_eq :
      Set.EqOn (fun u : ℝ ↦ f (y * u)) (fun u : ℝ ↦ y ^ (-r - 1) * g u) (Set.Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := hu
    simp only [f, g]
    rw [Real.mul_rpow hy.le hu0.le, Real.rpow_sub hy (-r) 1, Real.rpow_one]
    field_simp [hy.ne']
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have hcomp_int : IntegrableOn (fun u : ℝ ↦ f (y * u)) (Set.Ioi 0) :=
      (hg_int.const_mul (y ^ (-r - 1))).congr
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu ↦ (hcomp_eq hu).symm))
    simpa [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff f 0 hy).1 hcomp_int
  have hval : ∫ s in Set.Ioi (0 : ℝ), f s = y ^ (-r) * Ir := by
    have hsub : ∫ s in Set.Ioi (0 : ℝ), f s = y * ∫ u in Set.Ioi (0 : ℝ), f (y * u) := by
      simpa [mul_zero] using (integral_comp_mul_left_Ioi' f 0 hy).symm
    rw [hsub, setIntegral_congr_fun measurableSet_Ioi hcomp_eq, integral_const_mul]
    change y * (y ^ (-r - 1) * Ir) = y ^ (-r) * Ir
    rw [← mul_assoc]
    congr 1
    rw [Real.rpow_sub hy (-r) 1, Real.rpow_one, mul_comm y, div_mul_cancel₀ _ hy.ne']
  exact ⟨hf_int, hval⟩

private lemma kronecker_unitary_mul_conj {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hUU : Uᴴ * U = 1) (hUU' : U * Uᴴ = 1) :
    (U ⊗ₖ U.map star) * (U ⊗ₖ U.map star)ᴴ = 1 ∧
      (U ⊗ₖ U.map star)ᴴ * (U ⊗ₖ U.map star) = 1 := by
  have hconj : (U ⊗ₖ U.map star)ᴴ = Uᴴ ⊗ₖ Uᵀ := by
    rw [conjTranspose_kronecker]
    congr 1
    ext i j
    simp [conjTranspose_apply]
  have hUUt : Uᵀ * U.map star = 1 := by
    have h1 : (Uᴴ * U)ᵀ = (1 : Matrix (Fin d) (Fin d) ℂ)ᵀ := congrArg transpose hUU
    rwa [transpose_mul, conjTranspose_transpose, transpose_one] at h1
  have hUtU : U.map star * Uᵀ = 1 := by
    have h1 : (U * Uᴴ)ᵀ = (1 : Matrix (Fin d) (Fin d) ℂ)ᵀ := congrArg transpose hUU'
    rwa [transpose_mul, conjTranspose_transpose, transpose_one] at h1
  refine ⟨?_, ?_⟩
  · rw [hconj, ← mul_kronecker_mul, hUU', hUtU, one_kronecker_one]
  · rw [hconj, ← mul_kronecker_mul, hUU, hUUt, one_kronecker_one]

private lemma re_quadOverLin_kronecker_eq_sum {d : ℕ}
    {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)} (hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef)
    (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) {θ s : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioi (0 : ℝ)) :
    let hAh : (A : Matrix (Fin d) (Fin d) ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
    let U : Matrix (Fin d) (Fin d) ℂ := ↑hAh.eigenvectorUnitary
    let X_B : Matrix (Fin d × Fin d) (Fin 1) ℂ :=
      Matrix.of fun p _ ↦ (B : Matrix (Fin d) (Fin d) ℂ) p.1 p.2
    let Y_A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
        (1 - θ) • ((A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) +
        θ • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (A : Matrix (Fin d) (Fin d) ℂ)ᵀ)
    RCLike.re (Matrix.quadOverLin X_B Y_A 0 0) =
      ∑ i : Fin d, ∑ j : Fin d,
        (s + (1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j)⁻¹ *
          ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 := by
  intro hAh U X_B Y_A
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  obtain ⟨hWW', hWW⟩ := kronecker_unitary_mul_conj U hUU hUU'
  set W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := U ⊗ₖ U.map star
  have hA_spec : (A : Matrix (Fin d) (Fin d) ℂ) =
      U * diagonal (fun i ↦ (hAh.eigenvalues i : ℂ)) * Uᴴ := by
    have hspec := hAh.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] at hspec
    exact hspec
  have hAt_spec : (A : Matrix (Fin d) (Fin d) ℂ)ᵀ =
      U.map star * diagonal (fun j ↦ (hAh.eigenvalues j : ℂ)) * Uᵀ := by
    have h1 := congrArg transpose hA_spec
    simpa only [transpose_mul, conjTranspose_transpose, diagonal_transpose,
      Matrix.mul_assoc] using h1
  have hUtU : U.map star * Uᵀ = 1 := by
    have h1 : (U * Uᴴ)ᵀ = (1 : Matrix (Fin d) (Fin d) ℂ)ᵀ := congrArg transpose hUU'
    rwa [transpose_mul, conjTranspose_transpose, transpose_one] at h1
  have hAkron1 : (A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) =
      W * diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.1 : ℂ)) * Wᴴ := by
    have hconj : Wᴴ = Uᴴ ⊗ₖ Uᵀ := by
      rw [conjTranspose_kronecker]; congr 1; ext i j; simp [conjTranspose_apply]
    have hdiag : diagonal (fun i ↦ (hAh.eigenvalues i : ℂ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) =
        diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.1 : ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [hi, hj]
    calc (A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
        = ((U * diagonal (fun i ↦ (hAh.eigenvalues i : ℂ))) * Uᴴ) ⊗ₖ
            ((U.map star * (1 : Matrix (Fin d) (Fin d) ℂ)) * Uᵀ) := by
          rw [← hA_spec, Matrix.mul_one, hUtU]
      _ = (W * (diagonal (fun i ↦ (hAh.eigenvalues i : ℂ)) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℂ))) * Wᴴ := by
          rw [← mul_kronecker_mul, hconj, ← mul_kronecker_mul]
      _ = W * diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.1 : ℂ)) * Wᴴ := by
          rw [hdiag]
  have h1kronAt : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (A : Matrix (Fin d) (Fin d) ℂ)ᵀ =
      W * diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.2 : ℂ)) * Wᴴ := by
    have hconj : Wᴴ = Uᴴ ⊗ₖ Uᵀ := by
      rw [conjTranspose_kronecker]; congr 1; ext i j; simp [conjTranspose_apply]
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ diagonal (fun j ↦ (hAh.eigenvalues j : ℂ)) =
        diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.2 : ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [hi, hj]
    calc (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (A : Matrix (Fin d) (Fin d) ℂ)ᵀ
        = ((U * (1 : Matrix (Fin d) (Fin d) ℂ)) * Uᴴ) ⊗ₖ
            ((U.map star * diagonal (fun j ↦ (hAh.eigenvalues j : ℂ))) * Uᵀ) := by
          rw [← hAt_spec, Matrix.mul_one, hUU']
      _ = (W * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
            diagonal (fun j ↦ (hAh.eigenvalues j : ℂ)))) * Wᴴ := by
          rw [← mul_kronecker_mul, hconj, ← mul_kronecker_mul]
      _ = W * diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.2 : ℂ)) * Wᴴ := by
          rw [hdiag]
  let μ : Fin d × Fin d → ℝ := fun p ↦ s + (1 - θ) * hAh.eigenvalues p.1 + θ * hAh.eigenvalues p.2
  have hμ_pos : ∀ p, 0 < μ p := fun p ↦ by
    have h1 : 0 < s := hs
    have h2 : 0 ≤ (1 - θ) * hAh.eigenvalues p.1 :=
      mul_nonneg (sub_nonneg.2 hθ.2.le) (hA.eigenvalues_pos p.1).le
    have h3 : 0 ≤ θ * hAh.eigenvalues p.2 :=
      mul_nonneg hθ.1.le (hA.eigenvalues_pos p.2).le
    dsimp [μ]
    linarith
  have hY_eq : Y_A = W * diagonal (fun p : Fin d × Fin d ↦ (μ p : ℂ)) * Wᴴ := by
    have hdiag_sum :
        s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
          (1 - θ) • diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.1 : ℂ)) +
          θ • diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.2 : ℂ)) =
        diagonal (fun p : Fin d × Fin d ↦ (μ p : ℂ)) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp [μ, Complex.real_smul]
      · simp [hpq]
    calc Y_A
        = s • (W * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) * Wᴴ) +
            (1 - θ) • (W * diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.1 : ℂ)) * Wᴴ) +
            θ • (W * diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.2 : ℂ)) * Wᴴ) := by
          dsimp [Y_A]
          rw [Matrix.mul_one, hWW', hAkron1, h1kronAt]
      _ = W * (s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
            (1 - θ) • diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.1 : ℂ)) +
            θ • diagonal (fun p : Fin d × Fin d ↦ (hAh.eigenvalues p.2 : ℂ))) * Wᴴ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = W * diagonal (fun p : Fin d × Fin d ↦ (μ p : ℂ)) * Wᴴ := by
          rw [hdiag_sum]
  have hY_inv : Y_A⁻¹ = W * diagonal (fun p : Fin d × Fin d ↦ ((μ p)⁻¹ : ℂ)) * Wᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hY_eq]
    calc (W * diagonal (fun p ↦ (μ p : ℂ)) * Wᴴ) *
          (W * diagonal (fun p ↦ ((μ p)⁻¹ : ℂ)) * Wᴴ)
        = W * (diagonal (fun p ↦ (μ p : ℂ)) * (Wᴴ * W) *
            diagonal (fun p ↦ ((μ p)⁻¹ : ℂ))) * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (diagonal (fun p ↦ (μ p : ℂ)) * diagonal (fun p ↦ ((μ p)⁻¹ : ℂ))) * Wᴴ := by
          rw [hWW, Matrix.mul_one]
      _ = W * 1 * Wᴴ := by
          congr 2
          ext p q
          by_cases hpq : p = q
          · subst hpq
            simp [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hμ_pos p).ne']
          · simp [hpq]
      _ = 1 := by rw [Matrix.mul_one, hWW']
  have hv : ∀ p : Fin d × Fin d,
      (Wᴴ * X_B) p 0 = (Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) p.1 p.2 := fun ⟨i, j⟩ ↦ by
    have hconj : Wᴴ = Uᴴ ⊗ₖ Uᵀ := by
      rw [conjTranspose_kronecker]; congr 1; ext r c; simp [conjTranspose_apply]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hconj, kronecker_apply, transpose_apply, X_B, Matrix.of_apply, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hv_star : ∀ p : Fin d × Fin d,
      (X_Bᴴ * W) 0 p = star ((Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) p.1 p.2) := fun p ↦ by
    have h1 : (X_Bᴴ * W) 0 p = star ((Wᴴ * X_B) p 0) := by
      have h := congr_fun₂ (conjTranspose_mul Wᴴ X_B) 0 p
      simpa [conjTranspose_conjTranspose] using h.symm
    rw [h1, hv p]
  rw [Matrix.quadOverLin_def, hY_inv]
  have hassoc : X_Bᴴ * (W * diagonal (fun p : Fin d × Fin d ↦ ((μ p)⁻¹ : ℂ)) * Wᴴ) * X_B =
      (X_Bᴴ * W) * diagonal (fun p : Fin d × Fin d ↦ ((μ p)⁻¹ : ℂ)) * (Wᴴ * X_B) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, hv_star, hv, RCLike.star_def]
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [mul_assoc, mul_left_comm, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
    ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  change Complex.re
    (↑((μ (i, j))⁻¹ * Complex.normSq ((Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j))) = _
  rw [Complex.ofReal_re]

/-- **Power generator membership**: for every $p \in (1, 2]$, the power function
$t \mapsto t^p / p$ belongs to `MatrixPhiClass` ($\mathscr{F}_M$). -/
theorem rpow_div_mem_matrixPhiClass {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    MatrixPhiClass (fun t : ℝ ↦ t ^ p / p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · simpa [Real.rpow_two] using sq_div_two_mem_matrixPhiClass
  set Φ : ℝ → ℝ := fun t ↦ t ^ p / p
  have hcont : ContinuousOn Φ (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div_const p |>.continuousOn
  have hconv : ConvexOn ℝ (Set.Ici 0) Φ := by
    have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) :=
      convexOn_rpow (by linarith)
    simpa [Φ, div_eq_inv_mul, smul_eq_mul] using h1.smul (by positivity : (0 : ℝ) ≤ p⁻¹)
  have hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0) :=
    ((contDiffOn_id.rpow_const_of_ne fun x hx ↦ ne_of_gt hx).div_const p).of_le le_top
  have hnaff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b := by
    rintro ⟨a, b, h⟩
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    have h2 := h 2 (by simp)
    have hp0 : p ≠ 0 := by linarith
    simp only [Φ, Real.zero_rpow hp0, zero_div, Real.one_rpow, mul_zero, zero_add,
      mul_one] at h0 h1 h2
    have h2p : (2 : ℝ) ^ p = 2 := by
      have hb0 : b = 0 := h0.symm
      have ha1 : a = 1 / p := by rw [hb0, add_zero] at h1; exact h1.symm
      have h2' : (2 : ℝ) ^ p / p = 2 / p := by
        rw [h2, ha1, hb0]
        ring
      exact (div_left_inj₀ hp0).1 h2'
    have h2p1 : (2 : ℝ) ^ (p - 1) = 1 := by
      rw [Real.rpow_sub two_pos p 1, Real.rpow_one, h2p, div_self (by norm_num)]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.one_lt_rpow one_lt_two (by linarith)
    linarith
  have hv_all : ∀ (d : ℕ) [NeZero d],
      ConvexOn ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ))))
        (fun p ↦ RCLike.re (traceSpectralHessianCLM Φ p.1 p.2 p.2)) := by
    intro d _
    set r : ℝ := 2 - p
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    obtain ⟨hg_int, hIr_pos, hscale⟩ := rpow_sub_two_integral_scale hr0 hr1
    set Ir : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ (-r) / (u + 1)
    have hd2_formula : ∀ x > 0, deriv (deriv Φ) x = (1 - r) * x ^ (-r) := by
      intro x hx
      have hd1 : ∀ y ∈ Set.Ioi (0 : ℝ), deriv Φ y = y ^ (p - 1) := by
        intro y hy
        have hd : HasDerivAt (fun t : ℝ ↦ t ^ p / p) ((p * y ^ (p - 1)) / p) y :=
          (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).div_const p
        rw [mul_div_cancel_left₀ _ (by linarith : p ≠ 0)] at hd
        exact hd.deriv
      have hev : deriv Φ =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ (p - 1) :=
        eventually_nhds_iff.mpr ⟨Set.Ioi 0, hd1, isOpen_Ioi, hx⟩
      rw [hev.deriv_eq]
      have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (p - 1)) ((p - 1) * x ^ ((p - 1) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.ne')
      rw [hd2.deriv]
      congr 1
      · dsimp [r]; ring
      · congr 1; dsimp [r]; ring
    let quadVal : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) →
        selfAdjoint (Matrix (Fin d) (Fin d) ℂ) → ℝ → ℝ → ℝ :=
      fun A B θ s ↦
        let X_B : Matrix (Fin d × Fin d) (Fin 1) ℂ :=
          Matrix.of fun q _ ↦ (B : Matrix (Fin d) (Fin d) ℂ) q.1 q.2
        let Y_A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
          s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
            (1 - θ) • ((A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) +
            θ • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (A : Matrix (Fin d) (Fin d) ℂ)ᵀ)
        RCLike.re (Matrix.quadOverLin X_B Y_A 0 0)
    have hinner_int : ∀ {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)}
        (hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef)
        (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1),
        IntegrableOn (fun s : ℝ ↦ s ^ (-r) * quadVal A B θ s) (Set.Ioi 0) ∧
        (∫ s in Set.Ioi (0 : ℝ), s ^ (-r) * quadVal A B θ s) =
          Ir * ∑ i : Fin d, ∑ j : Fin d,
            ‖((hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
              (B : Matrix (Fin d) (Fin d) ℂ) *
              (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 *
              ((1 - θ) * hA.isHermitian.eigenvalues i +
                θ * hA.isHermitian.eigenvalues j) ^ (-r) := by
      intro A hA B θ hθ
      set hAh : (A : Matrix (Fin d) (Fin d) ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
      set U : Matrix (Fin d) (Fin d) ℂ := ↑hAh.eigenvectorUnitary
      have heq_on : Set.EqOn (fun s : ℝ ↦ s ^ (-r) * quadVal A B θ s)
          (fun s : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
            ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
              (s ^ (-r) / (s + ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j))))
          (Set.Ioi 0) := by
        intro s hs
        dsimp only [quadVal]
        rw [re_quadOverLin_kronecker_eq_sum hA B hθ hs]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hy_pos : ∀ i j : Fin d,
          0 < (1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j := fun i j ↦
        (convex_Ioi (0 : ℝ)) (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)
          (sub_nonneg.2 hθ.2.le) hθ.1.le (by ring)
      have hint_i : ∀ i : Fin d, IntegrableOn (fun s : ℝ ↦ ∑ j : Fin d,
          ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
            (s ^ (-r) / (s + ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j))))
          (Set.Ioi 0) := fun i ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hscale _ (hy_pos i j)).1.const_mul _
      have hint_sum : IntegrableOn (fun s : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
          ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
            (s ^ (-r) / (s + ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j))))
          (Set.Ioi 0) :=
        integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
      have hint_lhs : IntegrableOn (fun s : ℝ ↦ s ^ (-r) * quadVal A B θ s) (Set.Ioi 0) :=
        hint_sum.congr_fun heq_on.symm measurableSet_Ioi
      refine ⟨hint_lhs, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi heq_on,
        integral_finsetSum Finset.univ (f := fun (i : Fin d) (s : ℝ) ↦ ∑ j : Fin d,
          ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
            (s ^ (-r) / (s + ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j))))
          fun i _ ↦ hint_i i,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun (j : Fin d) (s : ℝ) ↦
        ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
          (s ^ (-r) / (s + ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j))))
        fun j _ ↦ (hscale _ (hy_pos i j)).1.const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, (hscale _ (hy_pos i j)).2]
      ring
    have houter_int : ∀ {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)}
        (hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef)
        (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
        IntegrableOn
          (fun θ : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), s ^ (-r) * quadVal A B θ s)
          (Set.Ioo 0 1) ∧
        (1 - r) * Ir⁻¹ *
          (∫ θ in Set.Ioo (0 : ℝ) 1,
            ∫ s in Set.Ioi (0 : ℝ), s ^ (-r) * quadVal A B θ s) =
          RCLike.re (traceSpectralHessianCLM Φ A B B) := by
      intro A hA B
      set hAh : (A : Matrix (Fin d) (Fin d) ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
      set U : Matrix (Fin d) (Fin d) ℂ := ↑hAh.eigenvectorUnitary
      have heq_on : Set.EqOn
          (fun θ : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), s ^ (-r) * quadVal A B θ s)
          (fun θ : ℝ ↦ Ir * ∑ i : Fin d, ∑ j : Fin d,
            ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
              ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r))
          (Set.Ioo 0 1) := fun θ hθ ↦ (hinner_int hA B hθ).2
      have hterm_int : ∀ i j : Fin d,
          IntegrableOn
            (fun θ : ℝ ↦ ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r))
            (Set.Ioo 0 1) := by
        intro i j
        have hcont_ij : ContinuousOn
            (fun θ : ℝ ↦ ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r))
            (Set.Icc 0 1) := by
          refine ContinuousOn.rpow_const (by fun_prop) fun θ hθ ↦ Or.inl ?_
          exact ne_of_gt ((convex_Ioi (0 : ℝ)) (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)
            (sub_nonneg.2 hθ.2) hθ.1 (by ring))
        exact (hcont_ij.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hint_i : ∀ i : Fin d, IntegrableOn (fun θ : ℝ ↦ ∑ j : Fin d,
          ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
            ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r))
          (Set.Ioo 0 1) := fun i ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hterm_int i j).const_mul _
      have hint_rhs : IntegrableOn
          (fun θ : ℝ ↦ Ir * ∑ i : Fin d, ∑ j : Fin d,
            ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
              ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r))
          (Set.Ioo 0 1) :=
        Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i) Ir
      refine ⟨hint_rhs.congr_fun heq_on.symm measurableSet_Ioo, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioo heq_on, integral_const_mul,
        integral_finsetSum Finset.univ (f := fun (i : Fin d) (θ : ℝ) ↦ ∑ j : Fin d,
          ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
            ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r))
          fun i _ ↦ hint_i i,
        ← mul_assoc, mul_assoc (1 - r) Ir⁻¹ Ir, inv_mul_cancel₀ hIr_pos.ne', mul_one,
        Finset.mul_sum, re_traceSpectralHessianCLM_self_eq_sum]
      dsimp only
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun (j : Fin d) (θ : ℝ) ↦
        ‖(Uᴴ * (B : Matrix (Fin d) (Fin d) ℂ) * U) i j‖ ^ 2 *
          ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r))
        fun j _ ↦ (hterm_int i j).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      have hd1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
        hdiff.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      rw [dslope_eq_integral_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hd1
        (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)]
      have hd_congr :
          (∫ θ in (0 : ℝ)..1,
            deriv (deriv Φ) ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j)) =
          ∫ θ in (0 : ℝ)..1,
            (1 - r) * ((1 - θ) * hAh.eigenvalues i + θ * hAh.eigenvalues j) ^ (-r) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hθ
        exact hd2_formula _ ((convex_Ioi (0 : ℝ)) (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)
          (sub_nonneg.2 hθ.2) hθ.1 (by ring))
      rw [hd_congr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      ring
    have hconv_dom : Convex ℝ
        ({A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | (A : Matrix (Fin d) (Fin d) ℂ).PosDef} ×ˢ
          (Set.univ : Set (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)))) := by
      refine Convex.prod ?_ convex_univ
      intro A₁ hA₁ A₂ hA₂ a b ha hb hab
      exact TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
    refine ⟨hconv_dom, ?_⟩
    rintro ⟨A₁, B₁⟩ ⟨hA₁, -⟩ ⟨A₂, B₂⟩ ⟨hA₂, -⟩ a b ha hb hab
    dsimp only
    set A := a • A₁ + b • A₂
    set B := a • B₁ + b • B₂
    have hA : (A : Matrix (Fin d) (Fin d) ℂ).PosDef :=
      TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
    change RCLike.re (traceSpectralHessianCLM Φ A B B) ≤
      a * RCLike.re (traceSpectralHessianCLM Φ A₁ B₁ B₁) +
        b * RCLike.re (traceSpectralHessianCLM Φ A₂ B₂ B₂)
    rw [← (houter_int hA B).2, ← (houter_int hA₁ B₁).2, ← (houter_int hA₂ B₂).2]
    have hpref : 0 ≤ (1 - r) * Ir⁻¹ := mul_nonneg (by linarith) (inv_nonneg.2 hIr_pos.le)
    rw [mul_left_comm a ((1 - r) * Ir⁻¹), mul_left_comm b ((1 - r) * Ir⁻¹), ← mul_add,
      ← integral_const_mul a, ← integral_const_mul b,
      ← integral_add ((houter_int hA₁ B₁).1.const_mul a) ((houter_int hA₂ B₂).1.const_mul b)]
    refine mul_le_mul_of_nonneg_left ?_ hpref
    refine setIntegral_mono_on (houter_int hA B).1
      (((houter_int hA₁ B₁).1.const_mul a).add ((houter_int hA₂ B₂).1.const_mul b))
      measurableSet_Ioo fun θ hθ ↦ ?_
    dsimp only
    rw [← integral_const_mul a, ← integral_const_mul b,
      ← integral_add ((hinner_int hA₁ B₁ hθ).1.const_mul a) ((hinner_int hA₂ B₂ hθ).1.const_mul b)]
    refine setIntegral_mono_on (hinner_int hA B hθ).1
      (((hinner_int hA₁ B₁ hθ).1.const_mul a).add ((hinner_int hA₂ B₂ hθ).1.const_mul b))
      measurableSet_Ioi fun s hs ↦ ?_
    dsimp only
    have hsr : 0 ≤ s ^ (-r) := Real.rpow_nonneg (le_of_lt hs) (-r)
    have hquad_le : quadVal A B θ s ≤ a * quadVal A₁ B₁ θ s + b * quadVal A₂ B₂ θ s := by
      let X₁ : Matrix (Fin d × Fin d) (Fin 1) ℂ :=
        Matrix.of fun q _ ↦ (B₁ : Matrix (Fin d) (Fin d) ℂ) q.1 q.2
      let X₂ : Matrix (Fin d × Fin d) (Fin 1) ℂ :=
        Matrix.of fun q _ ↦ (B₂ : Matrix (Fin d) (Fin d) ℂ) q.1 q.2
      let Xc : Matrix (Fin d × Fin d) (Fin 1) ℂ :=
        Matrix.of fun q _ ↦ (B : Matrix (Fin d) (Fin d) ℂ) q.1 q.2
      let Y₁ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
          (1 - θ) • ((A₁ : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) +
          θ • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (A₁ : Matrix (Fin d) (Fin d) ℂ)ᵀ)
      let Y₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
          (1 - θ) • ((A₂ : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) +
          θ • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (A₂ : Matrix (Fin d) (Fin d) ℂ)ᵀ)
      let Yc : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
          (1 - θ) • ((A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) +
          θ • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (A : Matrix (Fin d) (Fin d) ℂ)ᵀ)
      have hY_pos : ∀ {M : Matrix (Fin d) (Fin d) ℂ}, M.PosDef →
          (s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
            (1 - θ) • (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) +
            θ • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Mᵀ)).PosDef := fun {M} hM ↦ by
        have h1 : (s • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).PosDef :=
          PosDef.one.smul hs
        have h2 : ((1 - θ) • (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).PosSemidef :=
          (hM.posSemidef.kronecker PosSemidef.one).smul (sub_nonneg.2 hθ.2.le)
        have h3 : (θ • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Mᵀ)).PosSemidef :=
          (PosSemidef.one.kronecker hM.transpose.posSemidef).smul hθ.1.le
        exact (h1.add_posSemidef h2).add_posSemidef h3
      have hX_comb : Xc = (1 - b) • X₁ + b • X₂ := by
        have ha_eq : a = 1 - b := by linarith
        ext q j
        simp only [Xc, X₁, X₂, B, AddSubgroup.coe_add, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply]
        have hcoe : ∀ (r : ℝ) (M : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)),
            ((r • M : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
            r • (M : Matrix (Fin d) (Fin d) ℂ) := fun _ _ ↦ rfl
        rw [hcoe, hcoe, ha_eq]
        simp [Complex.real_smul]
      have hY_comb : Yc = (1 - b) • Y₁ + b • Y₂ := by
        have ha_eq : a = 1 - b := by linarith
        have hA_coe : (A : Matrix (Fin d) (Fin d) ℂ) =
            (1 - b) • (A₁ : Matrix (Fin d) (Fin d) ℂ) + b • (A₂ : Matrix (Fin d) (Fin d) ℂ) := by
          simp [A, ha_eq]
        dsimp only [Yc, Y₁, Y₂]
        rw [hA_coe, add_kronecker, smul_kronecker, smul_kronecker, transpose_add,
          transpose_smul, transpose_smul, kronecker_add, kronecker_smul, kronecker_smul]
        module
      have hq_le := (Matrix.quadOverLin_one_sub_smul_add_smul_le X₁ X₂ (hY_pos hA₁) (hY_pos hA₂)
        ⟨hb, by linarith⟩).2
      rw [← hX_comb, ← hY_comb] at hq_le
      have hpsd : (0 : Matrix (Fin 1) (Fin 1) ℂ) ≤
          ((1 - b) • Matrix.quadOverLin X₁ Y₁ + b • Matrix.quadOverLin X₂ Y₂) -
            Matrix.quadOverLin Xc Yc :=
        sub_nonneg.2 hq_le
      have h00 : 0 ≤ RCLike.re ((((1 - b) • Matrix.quadOverLin X₁ Y₁ +
          b • Matrix.quadOverLin X₂ Y₂) - Matrix.quadOverLin Xc Yc) 0 0) := by
        have hquad :=
          (Matrix.nonneg_iff_posSemidef.1 hpsd).dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℂ))
        have hdot : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
            ((((1 - b) • Matrix.quadOverLin X₁ Y₁ + b • Matrix.quadOverLin X₂ Y₂) -
              Matrix.quadOverLin Xc Yc) *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ))) =
            (((1 - b) • Matrix.quadOverLin X₁ Y₁ + b • Matrix.quadOverLin X₂ Y₂) -
              Matrix.quadOverLin Xc Yc) 0 0 := by
          simp [dotProduct, mulVec]
        rw [hdot] at hquad
        exact (RCLike.nonneg_iff.1 hquad).1
      have ha_eq : a = 1 - b := by linarith
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_sub, map_add,
        RCLike.smul_re] at h00
      dsimp only [quadVal]
      change RCLike.re (Matrix.quadOverLin Xc Yc 0 0) ≤
        a * RCLike.re (Matrix.quadOverLin X₁ Y₁ 0 0) + b * RCLike.re (Matrix.quadOverLin X₂ Y₂ 0 0)
      rw [ha_eq]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hquad_le hsr
    linarith
  have hres : MatrixPhiClass Φ := (matrixPhiClass_def Φ).2
    ⟨hcont, hconv, hdiff, hnaff, ((matrixPhiClass_tfae hcont hconv hdiff hnaff).out 2 5).mpr hv_all⟩
  simpa [Φ] using hres

end PaperLib.InformationTheory
