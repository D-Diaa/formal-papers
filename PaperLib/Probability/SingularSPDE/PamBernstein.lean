module

public import PaperLib.Probability.SingularSPDE.PamKernelBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Periodic Derivatives, Bernstein Inequalities, Hölder Embeddings, and Bessel Inverse

Under standard Lean axioms, harmonic analysis for 2D PAM on $\mathbb{T}^2 =
(\mathbb{R}/\mathbb{Z})^2$:
* Periodic partial derivatives $\partial_m$, linearity lemmas, and modewise Besov bounds.
* Unified $L^1$ multiplier bound on the dyadic annulus $1/2 \le \|\eta\| \le 4$ via
  `SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset` ($N = 2$).
* Bernstein inequalities for $\partial_m$ and $\Delta$, MVT block Lipschitz bounds, and
  uniform Besov-to-Hölder regularity for $0 < \alpha < 1$.
* Bessel potential smoothing $(1 - \Delta)^{-1} : \mathcal{C}^\beta \to \mathcal{C}^{\beta + 2}$
  and little-Besov preservation $(1 - \Delta)^{-1} : c^\beta \to c^{\beta + 2}$.
-/

@[expose] public section

open Filter MeasureTheory Metric Topology UnitAddTorus
open scoped ContDiff FourierTransform LineDeriv RealInnerProductSpace SchwartzMap

namespace ProbabilityTheory

/-! ### Section 1: Periodic Derivatives, Linearity, and Low-Frequency Multipliers -/

section TorusOperators

/-- Periodic partial derivative $\partial_m u$ on $\mathcal{S}'(\mathbb{T}^2)$ with Fourier symbol
$2\pi i k_m$. -/
noncomputable def pamPartialDeriv (m : Fin 2) (u : TorusDistribution 2) : TorusDistribution 2 :=
  ⟨fun k ↦ (2 * Real.pi * Complex.I * (k m : ℂ)) * u.val k,
    isTemperateFourierSeq_mul
      ⟨1, 2 * Real.pi, by positivity, fun k ↦ by
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
          pow_one]
        have hkm : |(k m : ℝ)| ≤ ‖torusFreqVec k‖ := by
          simpa [torusFreqVec_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (torusFreqVec k) m
        nlinarith [Real.pi_pos, norm_nonneg (torusFreqVec k)]⟩ u.2⟩

@[simp, grind =] theorem torusPartialDeriv_val (m : Fin 2) (u : TorusDistribution 2)
    (k : Fin 2 → ℤ) :
    (pamPartialDeriv m u).val k = (2 * Real.pi * Complex.I * (k m : ℂ)) * u.val k := rfl

@[simp] theorem torusPartialDeriv_zero (m : Fin 2) :
    pamPartialDeriv m (0 : TorusDistribution 2) = 0 := by ext k; simp

theorem torusPartialDeriv_add (m : Fin 2) (u v : TorusDistribution 2) :
    pamPartialDeriv m (u + v) = pamPartialDeriv m u + pamPartialDeriv m v := by
  ext k; simp [mul_add]

theorem torusPartialDeriv_sub (m : Fin 2) (u v : TorusDistribution 2) :
    pamPartialDeriv m (u - v) = pamPartialDeriv m u - pamPartialDeriv m v := by
  ext k; simp [mul_sub]

theorem torusPartialDeriv_neg (m : Fin 2) (u : TorusDistribution 2) :
    pamPartialDeriv m (-u) = -pamPartialDeriv m u := by ext k; simp

theorem torusPartialDeriv_smul (m : Fin 2) (c : ℂ) (u : TorusDistribution 2) :
    pamPartialDeriv m (c • u) = c • pamPartialDeriv m u := by
  ext k; simp only [torusPartialDeriv_val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem torusLaplacian_add (u v : TorusDistribution 2) :
    torusLaplacian (u + v) = torusLaplacian u + torusLaplacian v := by ext k; simp [mul_add]

theorem torusLaplacian_sub (u v : TorusDistribution 2) :
    torusLaplacian (u - v) = torusLaplacian u - torusLaplacian v := by ext k; simp [mul_sub]

theorem torusLaplacian_neg (u : TorusDistribution 2) :
    torusLaplacian (-u) = -torusLaplacian u := by ext k; simp

theorem torusLaplacian_smul (c : ℂ) (u : TorusDistribution 2) :
    torusLaplacian (c • u) = c • torusLaplacian u := by
  ext k; simp only [torusLaplacian_val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem torusLaplacian_eq_sum_partialDeriv (u : TorusDistribution 2) :
    torusLaplacian u = ∑ m : Fin 2, pamPartialDeriv m (pamPartialDeriv m u) := by
  ext k
  have hsq : ‖torusFreqVec k‖ ^ 2 = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusFreqVec_apply]
  simp only [torusLaplacian_val, Fin.sum_univ_two, Submodule.coe_add, Pi.add_apply,
    torusPartialDeriv_val, hsq]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(4 * (Real.pi : ℂ) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * u.val k) * hI

theorem torusBesselInv_add (u v : TorusDistribution 2) :
    torusBesselInv (u + v) = torusBesselInv u + torusBesselInv v := by ext k; simp [mul_add]

theorem torusBesselInv_sub (u v : TorusDistribution 2) :
    torusBesselInv (u - v) = torusBesselInv u - torusBesselInv v := by ext k; simp [mul_sub]

theorem torusBesselInv_neg (u : TorusDistribution 2) :
    torusBesselInv (-u) = -torusBesselInv u := by ext k; simp

theorem torusBesselInv_smul (c : ℂ) (u : TorusDistribution 2) :
    torusBesselInv (c • u) = c • torusBesselInv u := by
  ext k; simp only [torusBesselInv_val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem isSmoothTorusDist_torusBesselInv {u : TorusDistribution 2} (hu : IsSmoothTorusDist u) :
    IsSmoothTorusDist (torusBesselInv u) := fun M ↦ by
  obtain ⟨C, hC, hbd⟩ := hu M
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [torusBesselInv_val, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hinv : (1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  calc (1 + ‖torusFreqVec k‖) ^ M *
        ((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ * ‖u.val k‖)
      ≤ (1 + ‖torusFreqVec k‖) ^ M * (1 * ‖u.val k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) (by positivity)
    _ = (1 + ‖torusFreqVec k‖) ^ M * ‖u.val k‖ := by ring
    _ ≤ C := hbd k

theorem torusHeatSemigroup_add_dist (t : ℝ) (u v : TorusDistribution 2) :
    torusHeatSemigroup t (u + v) = torusHeatSemigroup t u + torusHeatSemigroup t v := by
  ext k; simp [mul_add]

theorem torusHeatSemigroup_sub (t : ℝ) (u v : TorusDistribution 2) :
    torusHeatSemigroup t (u - v) = torusHeatSemigroup t u - torusHeatSemigroup t v := by
  ext k; simp [mul_sub]

theorem torusHeatSemigroup_neg (t : ℝ) (u : TorusDistribution 2) :
    torusHeatSemigroup t (-u) = -torusHeatSemigroup t u := by ext k; simp

theorem torusHeatSemigroup_smul (t : ℝ) (c : ℂ) (u : TorusDistribution 2) :
    torusHeatSemigroup t (c • u) = c • torusHeatSemigroup t u := by
  ext k; simp only [torusHeatSemigroup_val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem torusHeatSemigroup_torusLaplacian_comm (t : ℝ) (u : TorusDistribution 2) :
    torusHeatSemigroup t (torusLaplacian u) = torusLaplacian (torusHeatSemigroup t u) := by
  ext k; simp only [torusHeatSemigroup_val, torusLaplacian_val]; ring

theorem torusHeatSemigroup_torusBesselInv_comm (t : ℝ) (u : TorusDistribution 2) :
    torusHeatSemigroup t (torusBesselInv u) = torusBesselInv (torusHeatSemigroup t u) := by
  ext k; simp only [torusHeatSemigroup_val, torusBesselInv_val]; ring

/-- Every Fourier mode of a Littlewood–Paley block `Δ_j u` is bounded by `torusLPBlockSupNorm`. -/
theorem norm_lpSymbol_mul_val_le_supNorm {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℤ) (u : TorusDistribution 2) (k : Fin 2 → ℤ) :
    ‖(lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k‖ ≤ torusLPBlockSupNorm χ ϱ j u := by
  rw [← mFourierCoeff_torusLPBlock hLP j u k, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const (torusLPBlockSupNorm χ ϱ j u)) (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [norm_smul, norm_mFourier_two, one_mul]
        exact norm_torusLPBlock_le_supNorm χ ϱ j u x)).trans_eq (by simp)

/-- Uniform low-frequency (`j = -1`) multiplier bound: since `torusFreqCube 2 (-1)` has only
`49` lattice points, any multiplier bounded by `B` on it gives a `49 * B` block bound. -/
theorem norm_torusLPBlock_neg_one_multiplier_le {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (μ : (Fin 2 → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hμ : ∀ k ∈ torusFreqCube 2 (-1), ‖μ k‖ ≤ B) (u : TorusDistribution 2)
    (x : UnitAddTorus (Fin 2)) :
    ‖∑ k ∈ torusFreqCube 2 (-1),
        μ k * ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) * u.val k) * mFourier k x‖ ≤
      49 * B * torusLPBlockSupNorm χ ϱ (-1) u := by
  have hcard : (torusFreqCube 2 (-1)).card = 49 := by
    have hcube : torusFreqCube 2 (-1) =
        Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Icc (-3 : ℤ) 3) := by
      ext k
      simp only [mem_torusFreqCube_iff, Fintype.mem_piFinset, Finset.mem_Icc]
      norm_num
    rw [hcube, Fintype.card_piFinset, Fin.prod_univ_two]
    decide
  calc ‖∑ k ∈ torusFreqCube 2 (-1),
          μ k * ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) * u.val k) * mFourier k x‖
      ≤ ∑ k ∈ torusFreqCube 2 (-1),
          ‖μ k * ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) * u.val k) * mFourier k x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ torusFreqCube 2 (-1), B * torusLPBlockSupNorm χ ϱ (-1) u := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_mul, norm_mul, norm_mFourier_two, mul_one]
        exact mul_le_mul (hμ k hk) (norm_lpSymbol_mul_val_le_supNorm hLP (-1) u k)
          (norm_nonneg _) hB
    _ = 49 * B * torusLPBlockSupNorm χ ϱ (-1) u := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

/-- Modewise Fourier coefficient bound from Besov–Hölder regularity. -/
theorem norm_val_le_of_memTorusBesovHolder {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (β : ℝ) (k : Fin 2 → ℤ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ v : TorusDistribution 2, MemTorusBesovHolder χ ϱ β v →
      ‖v.val k‖ ≤ Ck * torusBesovNorm χ ϱ β v := by
  let S : Finset ℕ := (Finset.range (2 * Nat.ceil (‖torusFreqVec k‖) + 4)).filter
    fun n ↦ lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) ≠ 0
  have hS : ∀ n : ℕ, n ∉ S → lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) = 0 := fun n hn ↦ by
    by_contra hne
    apply hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hne⟩
    by_contra hge; push Not at hge
    have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) hne).1
    have hpow : ((n - 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by
      rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      have h1 : (n - 1 : ℕ) + 1 ≤ 2 ^ (n - 1) := Nat.lt_two_pow_self
      exact_mod_cast h1
    have hceil : ‖torusFreqVec k‖ ≤ (Nat.ceil (‖torusFreqVec k‖) : ℝ) := Nat.le_ceil _
    have hn1 : 2 * (Nat.ceil (‖torusFreqVec k‖) : ℝ) + 3 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : 2 * Nat.ceil (‖torusFreqVec k‖) + 3 ≤ n - 1 := by omega
      exact_mod_cast this
    linarith
  refine ⟨∑ n ∈ S, (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * β),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun v hv ↦ ?_⟩
  have hsum1 : ∑ n ∈ S, (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k = v.val k := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    have h1 := (hasSum_lpSymbol_shifted hLP (torusFreqVec k)).tsum_eq
    rw [tsum_eq_sum hS] at h1
    rw [h1, Complex.ofReal_one, one_mul]
  rw [← hsum1]
  calc ‖∑ n ∈ S, (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k‖
      ≤ ∑ n ∈ S, ‖(lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * β) * torusBesovNorm χ ϱ β v := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ ((n : ℤ) - 1) v).mpr
          (hv.norm_torusLPBlock_le (j := (n : ℤ) - 1) (by omega))
        exact (norm_lpSymbol_mul_val_le_supNorm hLP _ v k).trans (by linarith)
    _ = (∑ n ∈ S, (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * β)) * torusBesovNorm χ ϱ β v :=
        (Finset.sum_mul _ _ _).symm

end TorusOperators

/-! ### Section 2: Unified `j ≥ 0` Annulus Multiplier $L^1$ Kernel Bound -/

section AnnulusMultipliers

private lemma inner_basisFun_apply (η : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    @inner ℝ _ _ η (EuclideanSpace.basisFun (Fin 2) ℝ i) = η.ofLp i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem norm_sq_add_smul_basisFun (η : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (r : ℝ) :
    ‖η + r • (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 =
      ‖η‖ ^ 2 + 2 * η.ofLp i * r + r ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i, mul_one, sq_abs,
    real_inner_smul_right, inner_basisFun_apply]
  ring

private lemma hasDerivAt_schwartz_line (σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (η v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ σ (η + t • v)) ((∂_{v} σ) (η + r • v)) r := by
  have hline : HasDerivAt (fun t : ℝ ↦ η + t • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add η
  have h := (σ.differentiableAt (x := η + r • v)).hasFDerivAt.comp_hasDerivAt r hline
  simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using h

private lemma iter_two_lineDerivOp_eq_deriv_deriv (σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (η v : EuclideanSpace ℝ (Fin 2)) :
    (∂_{v})^[2] σ η = deriv (deriv (fun t : ℝ ↦ σ (η + t • v))) 0 := by
  have h1 : deriv (fun t : ℝ ↦ σ (η + t • v)) = fun t ↦ (∂_{v} σ) (η + t • v) :=
    funext fun t ↦ (hasDerivAt_schwartz_line σ η v t).deriv
  rw [h1, Function.iterate_succ_apply', Function.iterate_one]
  simpa using (hasDerivAt_schwartz_line (∂_{v} σ) η v 0).deriv.symm

private lemma exists_annulus_cutoff_deriv_bound :
    ∃ Mψ : ℝ, 0 < Mψ ∧ ∀ (i : Fin 2) (η : EuclideanSpace ℝ (Fin 2)),
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      |pamAnnulusCutoff η| ≤ Mψ ∧
      |deriv (fun r : ℝ ↦ pamAnnulusCutoff (η + r • b i)) 0| ≤ Mψ ∧
      |deriv (deriv (fun r : ℝ ↦ pamAnnulusCutoff (η + r • b i))) 0| ≤ Mψ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let ψC : EuclideanSpace ℝ (Fin 2) → ℂ := fun η ↦ (pamAnnulusCutoff η : ℂ)
  have hcd : ContDiff ℝ ∞ ψC := Complex.ofRealCLM.contDiff.comp contDiff_pamAnnulusCutoff
  have hcs : HasCompactSupport ψC :=
    hasCompactSupport_pamAnnulusCutoff.comp_left Complex.ofReal_zero
  let σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := compSuppToSchwartz hcd hcs
  have hcoe : ∀ η, σ η = (pamAnnulusCutoff η : ℂ) := compSuppToSchwartz_apply hcd hcs
  have hbd0 : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ η, ‖σ η‖ ≤ C0 := by
    obtain ⟨C, hC0, hC⟩ := σ.decay 0 0
    exact ⟨C, hC0.le, fun η ↦ by simpa [norm_iteratedFDeriv_zero] using hC η⟩
  have hbd1 : ∀ i : Fin 2, ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ η, ‖(∂_{b i} σ) η‖ ≤ C1 := fun i ↦ by
    obtain ⟨C, hC0, hC⟩ := (∂_{b i} σ).decay 0 0
    exact ⟨C, hC0.le, fun η ↦ by simpa [norm_iteratedFDeriv_zero] using hC η⟩
  have hbd2 : ∀ i : Fin 2, ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ η, ‖(∂_{b i})^[2] σ η‖ ≤ C2 := fun i ↦ by
    obtain ⟨C, hC0, hC⟩ := ((∂_{b i})^[2] σ).decay 0 0
    exact ⟨C, hC0.le, fun η ↦ by simpa [norm_iteratedFDeriv_zero] using hC η⟩
  obtain ⟨C0, hC0, h0⟩ := hbd0
  obtain ⟨C10, hC10, h10⟩ := hbd1 0
  obtain ⟨C11, hC11, h11⟩ := hbd1 1
  obtain ⟨C20, hC20, h20⟩ := hbd2 0
  obtain ⟨C21, hC21, h21⟩ := hbd2 1
  refine ⟨1 + C0 + C10 + C11 + C20 + C21, by linarith, fun i η ↦ ?_⟩
  have hline : ContDiff ℝ ∞ (fun r : ℝ ↦ pamAnnulusCutoff (η + r • b i)) :=
    contDiff_pamAnnulusCutoff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h1eq : ∀ r : ℝ,
      ((deriv (fun t : ℝ ↦ pamAnnulusCutoff (η + t • b i)) r : ℝ) : ℂ) =
        (∂_{b i} σ) (η + r • b i) := fun r ↦ by
    have hd := (hline.differentiable (by simp) r).hasDerivAt
    have hdC : HasDerivAt (fun t : ℝ ↦ σ (η + t • b i))
        ((deriv (fun t : ℝ ↦ pamAnnulusCutoff (η + t • b i)) r : ℝ) : ℂ) r := by
      simpa [Function.comp_def, Complex.ofRealCLM_apply, hcoe] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd
    exact hdC.unique (hasDerivAt_schwartz_line σ η (b i) r)
  have h2eq : ((deriv (deriv (fun t : ℝ ↦ pamAnnulusCutoff (η + t • b i))) 0 : ℝ) : ℂ) =
      (∂_{b i})^[2] σ η := by
    have hline1 : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ pamAnnulusCutoff (η + t • b i))) 0 :=
      (contDiff_infty_iff_deriv.mp hline).2.differentiable (by simp) 0
    have hd2 : HasDerivAt (fun r : ℝ ↦ (∂_{b i} σ) (η + r • b i))
        ((deriv (deriv (fun t : ℝ ↦ pamAnnulusCutoff (η + t • b i))) 0 : ℝ) : ℂ) 0 := by
      have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hline1.hasDerivAt
      simpa [Function.comp_def, Complex.ofRealCLM_apply, h1eq] using this
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hd2.unique (by simpa using hasDerivAt_schwartz_line (∂_{b i} σ) η (b i) 0)
  have h0b : |pamAnnulusCutoff η| ≤ C0 := by
    simpa [hcoe, Complex.norm_real, Real.norm_eq_abs] using h0 η
  have h1b : |deriv (fun r : ℝ ↦ pamAnnulusCutoff (η + r • b i)) 0| ≤ C10 + C11 := by
    have := h1eq 0
    rw [zero_smul, add_zero] at this
    have hnorm : |deriv (fun r : ℝ ↦ pamAnnulusCutoff (η + r • b i)) 0| = ‖(∂_{b i} σ) η‖ := by
      rw [← this, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · linarith [h10 η]
    · linarith [h11 η]
  have h2b : |deriv (deriv (fun r : ℝ ↦ pamAnnulusCutoff (η + r • b i))) 0| ≤ C20 + C21 := by
    have hnorm : |deriv (deriv (fun r : ℝ ↦ pamAnnulusCutoff (η + r • b i))) 0| =
        ‖(∂_{b i})^[2] σ η‖ := by
      rw [← h2eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · linarith [h20 η]
    · linarith [h21 η]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Unified annulus $L^1$ multiplier bound**: there is an absolute constant `C_ann > 0` such that
for ANY smooth real symbol `g` whose 0th, 1st, and 2nd coordinate derivatives are bounded by `A`
on `1/2 ≤ ‖η‖ ≤ 4`, the inverse Fourier transform of `pamAnnulusCutoff * g` has $L^1$ norm
at most `C_ann * A`. -/
theorem exists_annulus_multiplier_l1_const :
    ∃ C_ann : ℝ, 0 < C_ann ∧
      ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ∞ g →
        ∀ {A : ℝ}, 0 ≤ A →
          (∀ η : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖η‖ → ‖η‖ ≤ 4 →
            |g η| ≤ A ∧
            ∀ i : Fin 2,
              let b := EuclideanSpace.basisFun (Fin 2) ℝ
              |deriv (fun r : ℝ ↦ g (η + r • b i)) 0| ≤ A ∧
              |deriv (deriv (fun r : ℝ ↦ g (η + r • b i))) 0| ≤ A) →
          ∫ z : EuclideanSpace ℝ (Fin 2),
              ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦
                ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖ ≤ C_ann * A := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) < 2 * 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨C0, hC0, hBL⟩ :=
    SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ) b hdim
  obtain ⟨Mψ, hMψ, hψ⟩ := exists_annulus_cutoff_deriv_bound
  refine ⟨(C0 + 1) * (64 * Mψ), by positivity, fun g hg A hA hgb ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun η ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)
  have hcd : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pamAnnulusCutoff.mul hg)
  have hcs : HasCompactSupport f := by
    have hmul : HasCompactSupport (fun η ↦ pamAnnulusCutoff η * g η) :=
      hasCompactSupport_pamAnnulusCutoff.mul_right
    exact hmul.comp_left Complex.ofReal_zero
  let σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := compSuppToSchwartz hcd hcs
  have hcoe : (σ : EuclideanSpace ℝ (Fin 2) → ℂ) = f := funext (compSuppToSchwartz_apply hcd hcs)
  have hsupp : Function.support (σ : EuclideanSpace ℝ (Fin 2) → ℂ) ⊆ closedBall 0 4 := by
    intro η hη
    rw [Function.mem_support, hcoe] at hη
    have hψne : pamAnnulusCutoff η ≠ 0 := fun h0 ↦ hη (by simp [f, h0])
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (tsupport_pamAnnulusCutoff_subset (subset_tsupport _ hψne)).2
  have hbound0 : ∀ η : EuclideanSpace ℝ (Fin 2), ‖σ η‖ ≤ (64 * Mψ) * A := fun η ↦ by
    rw [hcoe]; dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    by_cases hmem : η ∈ tsupport pamAnnulusCutoff
    · have hr := tsupport_pamAnnulusCutoff_subset hmem
      have h1 := (hψ 0 η).1
      have h2 := (hgb η hr.1 hr.2).1
      calc |pamAnnulusCutoff η| * |g η| ≤ Mψ * A := mul_le_mul h1 h2 (abs_nonneg _) hMψ.le
        _ ≤ (64 * Mψ) * A := by nlinarith
    · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero, zero_mul]; positivity
  have hbound2 : ∀ (i : Fin 2) (η : EuclideanSpace ℝ (Fin 2)),
      ‖(∂_{b i})^[2] σ η‖ ≤ (64 * Mψ) * A / (4 : ℝ) ^ 2 := fun i η ↦ by
    rw [iter_two_lineDerivOp_eq_deriv_deriv]
    by_cases hmem : η ∈ tsupport pamAnnulusCutoff
    · have hr := tsupport_pamAnnulusCutoff_subset hmem
      let f₁ : ℝ → ℝ := fun r ↦ pamAnnulusCutoff (η + r • b i)
      let f₂ : ℝ → ℝ := fun r ↦ g (η + r • b i)
      have hf₁ : ContDiff ℝ ∞ f₁ :=
        contDiff_pamAnnulusCutoff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hf₂ : ContDiff ℝ ∞ f₂ :=
        hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hprod_d1 : ∀ r : ℝ,
          HasDerivAt (fun t : ℝ ↦ σ (η + t • b i))
            (((deriv f₁ r * f₂ r + f₁ r * deriv f₂ r : ℝ) : ℂ)) r := fun r ↦ by
        have hd1 := (hf₁.differentiable (by simp) r).hasDerivAt
        have hd2 := (hf₂.differentiable (by simp) r).hasDerivAt
        have hm := hd1.mul hd2
        simpa [Function.comp_def, Complex.ofRealCLM_apply, Pi.mul_apply, hcoe, f, f₁, f₂] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hm
      have hderiv1 : deriv (fun t : ℝ ↦ σ (η + t • b i)) =
          fun r ↦ ((deriv f₁ r * f₂ r + f₁ r * deriv f₂ r : ℝ) : ℂ) :=
        funext fun r ↦ (hprod_d1 r).deriv
      have hf₁' : DifferentiableAt ℝ (deriv f₁) 0 :=
        (contDiff_infty_iff_deriv.mp hf₁).2.differentiable (by simp) 0
      have hf₂' : DifferentiableAt ℝ (deriv f₂) 0 :=
        (contDiff_infty_iff_deriv.mp hf₂).2.differentiable (by simp) 0
      have hd_prod2 : HasDerivAt (fun r : ℝ ↦ deriv f₁ r * f₂ r + f₁ r * deriv f₂ r)
          ((deriv (deriv f₁) 0 * f₂ 0 + deriv f₁ 0 * deriv f₂ 0) +
            (deriv f₁ 0 * deriv f₂ 0 + f₁ 0 * deriv (deriv f₂) 0)) 0 :=
        (hf₁'.hasDerivAt.mul (hf₂.differentiable (by simp) 0).hasDerivAt).add
          ((hf₁.differentiable (by simp) 0).hasDerivAt.mul hf₂'.hasDerivAt)
      have hd2C : HasDerivAt (deriv (fun t : ℝ ↦ σ (η + t • b i)))
          (((deriv (deriv f₁) 0 * f₂ 0 + 2 * (deriv f₁ 0 * deriv f₂ 0) +
            f₁ 0 * deriv (deriv f₂) 0 : ℝ) : ℂ)) 0 := by
        rw [hderiv1]
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_prod2
        refine hcomp.congr_deriv ?_
        rw [Complex.ofRealCLM_apply]
        congr 1; ring
      rw [hd2C.deriv, Complex.norm_real, Real.norm_eq_abs]
      have hψi := hψ i η
      have hgi := hgb η hr.1 hr.2
      have h00 : |f₁ 0| ≤ Mψ := by simpa [f₁] using hψi.1
      have h01 : |deriv f₁ 0| ≤ Mψ := hψi.2.1
      have h02 : |deriv (deriv f₁) 0| ≤ Mψ := hψi.2.2
      have hg0 : |f₂ 0| ≤ A := by simpa [f₂] using hgi.1
      have hg1 : |deriv f₂ 0| ≤ A := (hgi.2 i).1
      have hg2 : |deriv (deriv f₂) 0| ≤ A := (hgi.2 i).2
      have htri : |deriv (deriv f₁) 0 * f₂ 0 + 2 * (deriv f₁ 0 * deriv f₂ 0) +
          f₁ 0 * deriv (deriv f₂) 0| ≤
          |deriv (deriv f₁) 0| * |f₂ 0| + 2 * (|deriv f₁ 0| * |deriv f₂ 0|) +
            |f₁ 0| * |deriv (deriv f₂) 0| := by
        have ha1 := abs_add_le
          (deriv (deriv f₁) 0 * f₂ 0 + 2 * (deriv f₁ 0 * deriv f₂ 0))
          (f₁ 0 * deriv (deriv f₂) 0)
        have ha2 := abs_add_le
          (deriv (deriv f₁) 0 * f₂ 0) (2 * (deriv f₁ 0 * deriv f₂ 0))
        have heq_abs : |deriv (deriv f₁) 0 * f₂ 0| + |2 * (deriv f₁ 0 * deriv f₂ 0)| +
            |f₁ 0 * deriv (deriv f₂) 0| =
            |deriv (deriv f₁) 0| * |f₂ 0| + 2 * (|deriv f₁ 0| * |deriv f₂ 0|) +
              |f₁ 0| * |deriv (deriv f₂) 0| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h4 : |deriv (deriv f₁) 0| * |f₂ 0| + 2 * (|deriv f₁ 0| * |deriv f₂ 0|) +
          |f₁ 0| * |deriv (deriv f₂) 0| ≤ 4 * Mψ * A := by
        nlinarith [mul_le_mul h02 hg0 (abs_nonneg _) hMψ.le,
          mul_le_mul h01 hg1 (abs_nonneg _) hMψ.le,
          mul_le_mul h00 hg2 (abs_nonneg _) hMψ.le]
      have heq4 : (64 * Mψ) * A / (4 : ℝ) ^ 2 = 4 * Mψ * A := by ring
      linarith
    · have hopen : IsOpen (tsupport pamAnnulusCutoff)ᶜ :=
        (isClosed_tsupport pamAnnulusCutoff).isOpen_compl
      have hcont : Continuous (fun t : ℝ ↦ η + t • b i) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : (fun t : ℝ ↦ η + t • b i) ⁻¹' (tsupport pamAnnulusCutoff)ᶜ ∈ 𝓝 (0 : ℝ) :=
        (hopen.preimage hcont).mem_nhds (by simpa using hmem)
      have hzero : (fun t : ℝ ↦ σ (η + t • b i)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [hnhds] with t ht
        rw [hcoe]; dsimp only [f]
        rw [image_eq_zero_of_notMem_tsupport ht]; simp
      have hd1 : deriv (fun t : ℝ ↦ σ (η + t • b i)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [hzero.eventuallyEq_nhds] with t ht
        simpa [deriv_const] using ht.deriv_eq
      have hd2 : deriv (deriv (fun t : ℝ ↦ σ (η + t • b i))) 0 = 0 := by
        simpa [deriv_const] using hd1.deriv_eq
      rw [hd2, norm_zero]; positivity
  have hmain := hBL σ (t := 4) (A := (64 * Mψ) * A) (by norm_num) hsupp hbound0 hbound2
  have heq : (∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ f z‖) =
      ∫ z : EuclideanSpace ℝ (Fin 2), ‖(𝓕⁻ σ) z‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [← hcoe, SchwartzMap.fourierInv_coe]
  rw [heq]
  calc ∫ z, ‖(𝓕⁻ σ) z‖ ≤ C0 * ((64 * Mψ) * A) := hmain
    _ ≤ (C0 + 1) * (64 * Mψ) * A := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 64 * Mψ) hA]

/-- Apply any smooth real annulus symbol `g` (evaluated at `2^(-j) • k`) to a `j ≥ 0`
Littlewood–Paley block `Δ_j u`. -/
theorem norm_torusLPBlock_nonneg_multiplier_le {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ ∞ g)
    {j : ℤ} (hj : 0 ≤ j) (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)) :
    ‖∑ k ∈ torusFreqCube 2 j,
        (g (((2 : ℝ) ^ (-j)) • torusFreqVec k) : ℂ) *
          ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) * mFourier k x‖ ≤
      (∫ z : EuclideanSpace ℝ (Fin 2),
        ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖) *
        torusLPBlockSupNorm χ ϱ j u := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun η ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)
  have hcd : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pamAnnulusCutoff.mul hg)
  have hcs : HasCompactSupport f :=
    (hasCompactSupport_pamAnnulusCutoff.mul_right).comp_left Complex.ofReal_zero
  have heq : ∑ k ∈ torusFreqCube 2 j,
        (g (((2 : ℝ) ^ (-j)) • torusFreqVec k) : ℂ) *
          ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) * mFourier k x =
      ∑ k ∈ torusFreqCube 2 j,
        f (((2 : ℝ) ^ (-j)) • torusFreqVec k) *
          ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hsym : lpSymbol χ ϱ j (torusFreqVec k) = 0
    · simp [hsym]
    · have hnorm := norm_mem_tsupport_lpSymbol_nonneg hLP hj hsym
      have hsc_lo : 3 / 4 ≤ ‖((2 : ℝ) ^ (-j)) • torusFreqVec k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_pos (two_pos (α := ℝ)) _).le, zpow_neg,
          le_inv_mul_iff₀ (zpow_pos (two_pos (α := ℝ)) j)]
        linarith [hnorm.1]
      have hsc_hi : ‖((2 : ℝ) ^ (-j)) • torusFreqVec k‖ ≤ 8 / 3 := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_pos (two_pos (α := ℝ)) _).le, zpow_neg,
          inv_mul_le_iff₀ (zpow_pos (two_pos (α := ℝ)) j)]
        linarith [hnorm.2]
      have h1 : pamAnnulusCutoff (((2 : ℝ) ^ (-j)) • torusFreqVec k) = 1 :=
        pamAnnulusCutoff_eq_one hsc_lo hsc_hi
      dsimp only [f]
      rw [h1, one_mul]
  rw [heq]
  exact norm_trigPoly_multiplier_comp_smul_le hcd hcs (zpow_pos (two_pos (α := ℝ)) (-j)).ne'
    (torusFreqCube 2 j) (fun k ↦ (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k)
    (fun y ↦ by
      simpa [torusLPBlock_def, mul_assoc] using norm_torusLPBlock_le_supNorm χ ϱ j u y) x

end AnnulusMultipliers

/-! ### Section 3: Bernstein Inequalities, Besov–Hölder Embedding, and Bessel Inverse -/

section BernsteinAndBessel

/-- **Bernstein inequality for `pamPartialDeriv`**: `‖Δ_j (∂_m u)‖_∞ ≤ C * 2^j * ‖Δ_j u‖_∞`. -/
theorem exists_bernstein_partialDeriv_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (m : Fin 2) {j : ℤ}, -1 ≤ j → ∀ (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)),
        ‖torusLPBlock χ ϱ j (pamPartialDeriv m u) x‖ ≤
          C * (2 : ℝ) ^ j * torusLPBlockSupNorm χ ϱ j u := by
  let I0 : ℝ := ∫ z : EuclideanSpace ℝ (Fin 2),
    ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦
      ((pamAnnulusCutoff η * (2 * Real.pi * η.ofLp 0) : ℝ) : ℂ)) z‖
  let I1 : ℝ := ∫ z : EuclideanSpace ℝ (Fin 2),
    ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦
      ((pamAnnulusCutoff η * (2 * Real.pi * η.ofLp 1) : ℝ) : ℂ)) z‖
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ norm_nonneg _
  have hI1 : 0 ≤ I1 := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨1 + 49 * (12 * Real.pi) + I0 + I1, by positivity, fun {χ ϱ} hLP m j hj u x ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hjgt
  · have hrew : torusLPBlock χ ϱ (-1) (pamPartialDeriv m u) x =
        ∑ k ∈ torusFreqCube 2 (-1),
          (2 * Real.pi * Complex.I * (k m : ℂ)) *
            ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
      rw [torusLPBlock_def]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [torusPartialDeriv_val]; ring
    rw [hrew]
    have hbd := norm_torusLPBlock_neg_one_multiplier_le hLP
      (fun k ↦ 2 * Real.pi * Complex.I * (k m : ℂ)) (B := 6 * Real.pi) (by positivity)
      (fun k hk ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
        have hkm := (mem_torusFreqCube_iff (-1) k).mp hk m
        have habs : |(k m : ℝ)| ≤ 3 := by
          have : |k m| ≤ 3 := abs_le.mpr (by norm_num at hkm; exact hkm)
          exact_mod_cast this
        nlinarith [Real.pi_pos]) u x
    have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h2]
    nlinarith [torusLPBlockSupNorm_nonneg χ ϱ (-1) u]
  · have hj0 : 0 ≤ j := by omega
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦ 2 * Real.pi * η.ofLp m
    have hg : ContDiff ℝ ∞ g :=
      contDiff_const.mul (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hrew : torusLPBlock χ ϱ j (pamPartialDeriv m u) x =
        Complex.I * (((2 : ℝ) ^ j : ℝ) : ℂ) *
          ∑ k ∈ torusFreqCube 2 j,
            (g (((2 : ℝ) ^ (-j)) • torusFreqVec k) : ℂ) *
              ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
      rw [torusLPBlock_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [torusPartialDeriv_val]
      have hcoord : (((2 : ℝ) ^ (-j)) • torusFreqVec k).ofLp m = (2 : ℝ) ^ (-j) * (k m : ℝ) := by
        simp [torusFreqVec_apply]
      dsimp only [g]
      rw [hcoord]
      have hmul : (((2 : ℝ) ^ j : ℝ) : ℂ) * (((2 : ℝ) ^ (-j) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel,
          zpow_zero, Complex.ofReal_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
      linear_combination (2 * (Real.pi : ℂ) * Complex.I * (k m : ℂ) *
        (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k * mFourier k x) * hmul.symm
    rw [hrew, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (zpow_pos (two_pos (α := ℝ)) j).le]
    have hbd := norm_torusLPBlock_nonneg_multiplier_le hLP hg hj0 u x
    have hIg : (∫ z : EuclideanSpace ℝ (Fin 2),
        ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖) ≤
        1 + 49 * (12 * Real.pi) + I0 + I1 := by
      have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hm with rfl | rfl
      · dsimp only [g, I0]; linarith [Real.pi_pos]
      · dsimp only [g, I1]; linarith [Real.pi_pos]
    have h1 := mul_le_mul_of_nonneg_left hbd (zpow_pos (two_pos (α := ℝ)) j).le
    have h2 : (2 : ℝ) ^ j * ((∫ z : EuclideanSpace ℝ (Fin 2),
        ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖) *
        torusLPBlockSupNorm χ ϱ j u) ≤
        (1 + 49 * (12 * Real.pi) + I0 + I1) * (2 : ℝ) ^ j * torusLPBlockSupNorm χ ϱ j u := by
      have hmul := mul_le_mul_of_nonneg_right hIg
        (mul_nonneg (zpow_pos (two_pos (α := ℝ)) j).le (torusLPBlockSupNorm_nonneg χ ϱ j u))
      linarith
    exact h1.trans h2

/-- Besov–Hölder boundedness of `pamPartialDeriv m : C^β → C^(β - 1)`. -/
theorem exists_memTorusBesovHolder_partialDeriv_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (m : Fin 2) (β : ℝ) {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ β u →
        MemTorusBesovHolder χ ϱ (β - 1) (pamPartialDeriv m u) ∧
        torusBesovNorm χ ϱ (β - 1) (pamPartialDeriv m u) ≤ C * torusBesovNorm χ ϱ β u := by
  obtain ⟨C, hC, hbd⟩ := exists_bernstein_partialDeriv_const
  refine ⟨C, hC, fun {χ ϱ} hLP m β u hu ↦ ?_⟩
  have hpoint : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j (pamPartialDeriv m u) x‖ ≤
        (C * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * (β - 1)) := fun j hj x ↦ by
    have h1 := hbd hLP m hj u x
    have hsup : torusLPBlockSupNorm χ ϱ j u ≤
        torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β) :=
      (torusLPBlockSupNorm_le_iff _ _ _ _).mpr (hu.norm_torusLPBlock_le hj)
    calc ‖torusLPBlock χ ϱ j (pamPartialDeriv m u) x‖
        ≤ C * (2 : ℝ) ^ j * (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
      _ = (C * torusBesovNorm χ ϱ β u) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * β)) := by
          rw [Real.rpow_intCast]; ring
      _ = (C * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * (β - 1)) := by
          rw [← Real.rpow_add two_pos]; congr 2; ring
  exact ⟨⟨C * torusBesovNorm χ ϱ β u, mul_nonneg hC.le (torusBesovNorm_nonneg _ _ _ _),
    hpoint⟩, torusBesovNorm_le_of_bound hpoint⟩

/-- Besov–Hölder boundedness of `torusLaplacian : C^β → C^(β - 2)`. -/
theorem exists_memTorusBesovHolder_laplacian_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ β u →
        MemTorusBesovHolder χ ϱ (β - 2) (torusLaplacian u) ∧
        torusBesovNorm χ ϱ (β - 2) (torusLaplacian u) ≤ C * torusBesovNorm χ ϱ β u := by
  obtain ⟨C, hC, hbd⟩ := exists_memTorusBesovHolder_partialDeriv_const
  refine ⟨2 * C ^ 2, by positivity, fun {χ ϱ} hLP β u hu ↦ ?_⟩
  rw [torusLaplacian_eq_sum_partialDeriv, Fin.sum_univ_two]
  have h01 := hbd hLP 0 β hu
  have h02 := hbd hLP 0 (β - 1) h01.1
  have h11 := hbd hLP 1 β hu
  have h12 := hbd hLP 1 (β - 1) h11.1
  have heq : β - 1 - 1 = β - 2 := by ring
  rw [heq] at h02 h12
  refine ⟨h02.1.add h12.1, ?_⟩
  have htri := torusBesovNorm_add_le (β - 2) h02.1 h12.1
  nlinarith [h01.2, h02.2, h11.2, h12.2, torusBesovNorm_nonneg χ ϱ β u]

/-- **Mean-value Lipschitz bound** on a single Littlewood–Paley block `Δ_j u`:
`‖Δ_j u (x + h) - Δ_j u (x)‖ ≤ C * 2^j * ‖h‖ * ‖Δ_j u‖_∞`. -/
theorem exists_mvt_torusLPBlock_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ {j : ℤ}, -1 ≤ j → ∀ (u : TorusDistribution 2) (x h : EuclideanSpace ℝ (Fin 2)),
        ‖torusLPBlock χ ϱ j u (torusProj (x + h)) - torusLPBlock χ ϱ j u (torusProj x)‖ ≤
          C * (2 : ℝ) ^ j * ‖h‖ * torusLPBlockSupNorm χ ϱ j u := by
  obtain ⟨C, hC, hbd⟩ := exists_bernstein_partialDeriv_const
  refine ⟨2 * C, by positivity, fun {χ ϱ} hLP j hj u x h ↦ ?_⟩
  let γ : ℝ → ℂ := fun t ↦ torusLPBlock χ ϱ j u (torusProj (x + t • h))
  have hderiv : ∀ t : ℝ, HasDerivAt γ
      (∑ m : Fin 2, (h.ofLp m : ℂ) *
        torusLPBlock χ ϱ j (pamPartialDeriv m u) (torusProj (x + t • h))) t := fun t ↦ by
    have hγ : γ = fun s ↦ ∑ k ∈ torusFreqCube 2 j,
        ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (@inner ℝ _ _ (x + s • h) (torusFreqVec k) : ℂ)) := funext fun s ↦ by
      simp only [γ, torusLPBlock_def, mFourier_torusProj, mul_assoc]
    rw [hγ]
    have hterm : ∀ k ∈ torusFreqCube 2 j,
        HasDerivAt (fun s : ℝ ↦ ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (@inner ℝ _ _ (x + s • h) (torusFreqVec k) : ℂ)))
          (((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) *
            ((2 * Real.pi * Complex.I * (@inner ℝ _ _ h (torusFreqVec k) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                (@inner ℝ _ _ (x + t • h) (torusFreqVec k) : ℂ)))) t := fun k _ ↦ by
      have hinn : ∀ s : ℝ, @inner ℝ _ _ (x + s • h) (torusFreqVec k) =
          @inner ℝ _ _ x (torusFreqVec k) + s * @inner ℝ _ _ h (torusFreqVec k) := fun s ↦ by
        rw [inner_add_left, real_inner_smul_left]
      simp_rw [hinn]
      have hd_lin : HasDerivAt (fun s : ℝ ↦
          2 * Real.pi * Complex.I *
            ((@inner ℝ _ _ x (torusFreqVec k) + s * @inner ℝ _ _ h (torusFreqVec k) : ℝ) : ℂ))
          (2 * Real.pi * Complex.I * (@inner ℝ _ _ h (torusFreqVec k) : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦
            @inner ℝ _ _ x (torusFreqVec k) + s * @inner ℝ _ _ h (torusFreqVec k))
            (@inner ℝ _ _ h (torusFreqVec k)) t := by
          have := ((hasDerivAt_id t).mul_const (@inner ℝ _ _ h (torusFreqVec k))).const_add
            (@inner ℝ _ _ x (torusFreqVec k))
          simpa [one_mul] using this
        have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
        simpa [Function.comp_def, Complex.ofRealCLM_apply] using h2.const_mul
          (2 * Real.pi * Complex.I)
      have hexp := hd_lin.cexp
      simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul
        ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k)
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    simp only [torusLPBlock_def, torusPartialDeriv_val, mFourier_torusProj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_inn : (@inner ℝ _ _ h (torusFreqVec k) : ℂ) =
        ∑ m : Fin 2, (h.ofLp m : ℂ) * (k m : ℂ) := by
      rw [PiLp.inner_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by simp [torusFreqVec_apply, mul_comm]
    rw [hk_inn, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hnorm_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ m : Fin 2, (h.ofLp m : ℂ) *
        torusLPBlock χ ϱ j (pamPartialDeriv m u) (torusProj (x + t • h))‖ ≤
        2 * C * (2 : ℝ) ^ j * ‖h‖ * torusLPBlockSupNorm χ ϱ j u := fun t _ ↦ by
    calc ‖∑ m : Fin 2, (h.ofLp m : ℂ) *
            torusLPBlock χ ϱ j (pamPartialDeriv m u) (torusProj (x + t • h))‖
        ≤ ∑ m : Fin 2, ‖(h.ofLp m : ℂ) *
            torusLPBlock χ ϱ j (pamPartialDeriv m u) (torusProj (x + t • h))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m : Fin 2, ‖h‖ * (C * (2 : ℝ) ^ j * torusLPBlockSupNorm χ ϱ j u) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (PiLp.norm_apply_le h m) (hbd hLP m hj u _) (norm_nonneg _)
            (norm_nonneg _)
      _ = 2 * C * (2 : ℝ) ^ j * ‖h‖ * torusLPBlockSupNorm χ ϱ j u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hnorm_d (convex_Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [γ] using hmvt

/-- **Uniform Besov-to-Hölder estimate on partial sums `S_N u`** ($0 < \alpha < 1$, uniform in
$N \ge 1$). Key ingredient for the (under standard Lean axioms) GIP three-term commutator bound. -/
theorem exists_besov_holder_partialSum_const {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (N : ℕ) {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α u →
        ∀ (x h : EuclideanSpace ℝ (Fin 2)),
          ‖torusLPPartialSum χ ϱ N u (torusProj (x + h)) -
            torusLPPartialSum χ ϱ N u (torusProj x)‖ ≤
            C * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
  obtain ⟨Cmvt, hCmvt, hmvt⟩ := exists_mvt_torusLPBlock_const
  have hr_hi : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have hr_lo : (2 : ℝ) ^ (-(1 - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by linarith))
  let C_hi : ℝ := 2 * ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹)
  let C_lo : ℝ := Cmvt * ((2 : ℝ) ^ (α - 1) + (2 : ℝ) ^ (1 - α) * (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) +
    2 * (1 - (2 : ℝ) ^ (-α))⁻¹
  refine ⟨max C_hi C_lo, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_hi) (le_max_left _ _),
    fun {χ ϱ} hLP N u hu x h ↦ ?_⟩
  have hnorm0 : 0 ≤ torusBesovNorm χ ϱ α u := torusBesovNorm_nonneg _ _ _ _
  have hsum_diff : torusLPPartialSum χ ϱ N u (torusProj (x + h)) -
      torusLPPartialSum χ ϱ N u (torusProj x) =
      ∑ n ∈ Finset.range N,
        (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj (x + h)) -
          torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj x)) := by
    rw [torusLPPartialSum_apply, torusLPPartialSum_apply, Finset.sum_sub_distrib]
  rw [hsum_diff]
  by_cases hh0 : ‖h‖ = 0
  · have hzero : h = 0 := norm_eq_zero.mp hh0
    subst hzero
    simp only [add_zero, sub_self, Finset.sum_const_zero, norm_zero]
    positivity
  have hhpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
  by_cases hh1 : 1 ≤ ‖h‖
  · have hpow1 : (1 : ℝ) ≤ ‖h‖ ^ α := Real.one_le_rpow hh1 hα0.le
    have htri : ‖∑ n ∈ Finset.range N,
        (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj (x + h)) -
          torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj x))‖ ≤
        ∑ n ∈ Finset.range N, 2 * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      have h1 := norm_torusLPBlock_le_supNorm χ ϱ ((n : ℤ) - 1) u (torusProj (x + h))
      have h2 := norm_torusLPBlock_le_supNorm χ ϱ ((n : ℤ) - 1) u (torusProj x)
      linarith [norm_sub_le (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj (x + h)))
        (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj x))]
    have hgeom : ∑ n ∈ Finset.range N, torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u ≤
        ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * torusBesovNorm χ ϱ α u := by
      cases N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ M =>
        rw [Finset.sum_range_succ']
        have h0 : torusLPBlockSupNorm χ ϱ ((0 : ℕ) - 1) u ≤
            torusBesovNorm χ ϱ α u * (2 : ℝ) ^ α := by
          simpa using (torusLPBlockSupNorm_le_iff _ _ (-1) _).mpr (hu.norm_torusLPBlock_le le_rfl)
        have htail : ∑ m ∈ Finset.range M, torusLPBlockSupNorm χ ϱ (((m + 1 : ℕ) : ℤ) - 1) u ≤
            torusBesovNorm χ ϱ α u * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
          calc ∑ m ∈ Finset.range M, torusLPBlockSupNorm χ ϱ (((m + 1 : ℕ) : ℤ) - 1) u
              ≤ ∑ m ∈ Finset.range M, torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ m := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                have hm := (torusLPBlockSupNorm_le_iff χ ϱ (m : ℤ) u).mpr
                  (hu.norm_torusLPBlock_le (by omega))
                simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Real.rpow_natCast,
                  ← Real.rpow_mul two_pos.le, mul_comm] using hm
            _ = torusBesovNorm χ ϱ α u * ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-α)) ^ m :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ torusBesovNorm χ ϱ α u * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
                refine mul_le_mul_of_nonneg_left ?_ hnorm0
                exact (summable_geometric_of_lt_one (by positivity) hr_hi).sum_le_tsum
                  (Finset.range M) (fun _ _ ↦ by positivity) |>.trans_eq
                    (tsum_geometric_of_lt_one (by positivity) hr_hi)
        exact (add_le_add htail h0).trans_eq (by ring)
    have hChi : C_hi * torusBesovNorm χ ϱ α u ≤
        max C_hi C_lo * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
      have h1 : C_hi ≤ max C_hi C_lo * ‖h‖ ^ α := by
        calc C_hi ≤ max C_hi C_lo := le_max_left _ _
          _ ≤ max C_hi C_lo * ‖h‖ ^ α :=
            le_mul_of_one_le_right (le_trans (by positivity) (le_max_left C_hi C_lo)) hpow1
      exact mul_le_mul_of_nonneg_right h1 hnorm0
    rw [← Finset.mul_sum] at htri
    dsimp only [C_hi] at hChi
    linarith
  · push Not at hh1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hinv_ge : 1 ≤ ‖h‖⁻¹ := one_le_inv₀ hhpos |>.mpr hh1.le
    have hlog_nonneg : 0 ≤ Real.log ‖h‖⁻¹ / Real.log 2 :=
      div_nonneg (Real.log_nonneg hinv_ge) hlog2.le
    let J : ℕ := Nat.floor (Real.log ‖h‖⁻¹ / Real.log 2)
    have hJ_le : (J : ℝ) ≤ Real.log ‖h‖⁻¹ / Real.log 2 := Nat.floor_le hlog_nonneg
    have hJ_lt : Real.log ‖h‖⁻¹ / Real.log 2 < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2J_le : (2 : ℝ) ^ J ≤ ‖h‖⁻¹ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_log (inv_pos.mpr hhpos)]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ hlog2).mp hJ_le)
    have hinv_le : ‖h‖⁻¹ ≤ (2 : ℝ) ^ (J + 1) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_log (inv_pos.mpr hhpos)]
      refine Real.exp_le_exp.mpr ?_
      rw [Nat.cast_add, Nat.cast_one, mul_comm]
      exact ((div_lt_iff₀ hlog2).mp hJ_lt).le
    have h2J_pos_le : ‖h‖ * (2 : ℝ) ^ ((J : ℝ) * (1 - α)) ≤ ‖h‖ ^ α := by
      have h1 : (2 : ℝ) ^ ((J : ℝ) * (1 - α)) ≤ ‖h‖ ^ (-(1 - α)) := by
        have := Real.rpow_le_rpow (by positivity) h2J_le (by linarith : 0 ≤ 1 - α)
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le] at this
        rw [Real.inv_rpow hhpos.le, ← Real.rpow_neg hhpos.le] at this
        exact this
      calc ‖h‖ * (2 : ℝ) ^ ((J : ℝ) * (1 - α))
          ≤ ‖h‖ * ‖h‖ ^ (-(1 - α)) := mul_le_mul_of_nonneg_left h1 hhpos.le
        _ = ‖h‖ ^ (1 : ℝ) * ‖h‖ ^ (-(1 - α)) := by rw [Real.rpow_one]
        _ = ‖h‖ ^ α := by rw [← Real.rpow_add hhpos]; congr 1; ring
    have hnorm_le : ‖∑ n ∈ Finset.range N,
        (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj (x + h)) -
          torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj x))‖ ≤
        (∑ n ∈ (Finset.range N).filter (fun n ↦ n ≤ J + 1),
          Cmvt * (2 : ℝ) ^ ((n : ℤ) - 1) * ‖h‖ * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) +
        (∑ n ∈ (Finset.range N).filter (fun n ↦ ¬ n ≤ J + 1),
          2 * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) := by
      calc ‖∑ n ∈ Finset.range N,
              (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj (x + h)) -
                torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj x))‖
          ≤ ∑ n ∈ Finset.range N,
              ‖torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj (x + h)) -
                torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj x)‖ := norm_sum_le _ _
        _ = (∑ n ∈ (Finset.range N).filter (fun n ↦ n ≤ J + 1), _) +
            (∑ n ∈ (Finset.range N).filter (fun n ↦ ¬ n ≤ J + 1), _) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ _ := add_le_add
          (Finset.sum_le_sum fun n _ ↦ hmvt hLP (by omega) u x h)
          (Finset.sum_le_sum fun n _ ↦ by
            have h1 := norm_torusLPBlock_le_supNorm χ ϱ ((n : ℤ) - 1) u (torusProj (x + h))
            have h2 := norm_torusLPBlock_le_supNorm χ ϱ ((n : ℤ) - 1) u (torusProj x)
            linarith [norm_sub_le (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj (x + h)))
              (torusLPBlock χ ϱ ((n : ℤ) - 1) u (torusProj x))])
    have hlow : (∑ n ∈ (Finset.range N).filter (fun n ↦ n ≤ J + 1),
          Cmvt * (2 : ℝ) ^ ((n : ℤ) - 1) * ‖h‖ * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) ≤
        Cmvt * ((2 : ℝ) ^ (α - 1) + (2 : ℝ) ^ (1 - α) * (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) *
          ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
      have hsub : (Finset.range N).filter (fun n ↦ n ≤ J + 1) ⊆ Finset.range (J + 2) := by
        intro n hn; rw [Finset.mem_filter] at hn; rw [Finset.mem_range]; omega
      have h1 : (∑ n ∈ (Finset.range N).filter (fun n ↦ n ≤ J + 1),
            Cmvt * (2 : ℝ) ^ ((n : ℤ) - 1) * ‖h‖ * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) ≤
          ∑ n ∈ Finset.range (J + 2),
            Cmvt * (2 : ℝ) ^ ((n : ℤ) - 1) * ‖h‖ * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg hCmvt.le (by positivity)) hhpos.le)
            (torusLPBlockSupNorm_nonneg _ _ _ _)
      rw [Finset.sum_range_succ'] at h1
      have hterm0 : Cmvt * (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) * ‖h‖ *
          torusLPBlockSupNorm χ ϱ (((0 : ℕ) : ℤ) - 1) u ≤
          Cmvt * (2 : ℝ) ^ (α - 1) * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (-1) u).mpr (hu.norm_torusLPBlock_le le_rfl)
        have hpow_h : ‖h‖ ≤ ‖h‖ ^ α := by
          calc ‖h‖ = ‖h‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ‖h‖ ^ α := Real.rpow_le_rpow_of_exponent_ge hhpos hh1.le hα1.le
        have h2eq : (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α) =
            (2 : ℝ) ^ (α - 1) := by
          rw [show (((0 : ℕ) : ℤ) - 1) = (-1 : ℤ) by omega, ← Real.rpow_intCast,
            ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        calc Cmvt * (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) * ‖h‖ *
              torusLPBlockSupNorm χ ϱ (((0 : ℕ) : ℤ) - 1) u
            ≤ Cmvt * (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) * ‖h‖ *
                (torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa using hsup
          _ = Cmvt * ((2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * α)) *
                ‖h‖ * torusBesovNorm χ ϱ α u := by ring
          _ = Cmvt * (2 : ℝ) ^ (α - 1) * ‖h‖ * torusBesovNorm χ ϱ α u := by rw [h2eq]
          _ ≤ Cmvt * (2 : ℝ) ^ (α - 1) * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
              gcongr
      have htail : ∑ m ∈ Finset.range (J + 1),
          Cmvt * (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1) * ‖h‖ *
            torusLPBlockSupNorm χ ϱ (((m + 1 : ℕ) : ℤ) - 1) u ≤
          Cmvt * ((2 : ℝ) ^ (1 - α) * (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) *
            ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
        have hterm : ∀ m ∈ Finset.range (J + 1),
            Cmvt * (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1) * ‖h‖ *
              torusLPBlockSupNorm χ ϱ (((m + 1 : ℕ) : ℤ) - 1) u ≤
            (Cmvt * ‖h‖ * (2 : ℝ) ^ ((J : ℝ) * (1 - α)) * torusBesovNorm χ ϱ α u) *
              ((2 : ℝ) ^ (-(1 - α))) ^ (J - m) := fun m hm ↦ by
          rw [Finset.mem_range] at hm
          have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (m : ℤ) u).mpr
            (hu.norm_torusLPBlock_le (by omega))
          have hmeq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
          rw [hmeq]
          calc Cmvt * (2 : ℝ) ^ (m : ℤ) * ‖h‖ * torusLPBlockSupNorm χ ϱ (m : ℤ) u
              ≤ Cmvt * (2 : ℝ) ^ (m : ℤ) * ‖h‖ *
                  (torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-((m : ℤ) : ℝ) * α)) :=
                mul_le_mul_of_nonneg_left hsup (by positivity)
            _ = (Cmvt * ‖h‖ * (2 : ℝ) ^ ((J : ℝ) * (1 - α)) * torusBesovNorm χ ϱ α u) *
                  ((2 : ℝ) ^ (-(1 - α))) ^ (J - m) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
                  show (2 : ℝ) ^ (m : ℤ) = (2 : ℝ) ^ (m : ℝ) from (Real.rpow_intCast _ _).symm]
                have hexp : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-((m : ℤ) : ℝ) * α) =
                    (2 : ℝ) ^ ((J : ℝ) * (1 - α)) * (2 : ℝ) ^ (-(1 - α) * ((J - m : ℕ) : ℝ)) := by
                  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
                  congr 1; push_cast [Nat.cast_sub (by omega : m ≤ J)]; ring
                linear_combination (Cmvt * ‖h‖ * torusBesovNorm χ ϱ α u) * hexp
        have hsum_rev : ∑ m ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(1 - α))) ^ (J - m) =
            ∑ d ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(1 - α))) ^ d := by
          refine Finset.sum_nbij (fun m ↦ J - m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_range] at ha hb
            dsimp only at hab; omega
          · intro d hd
            simp only [Finset.mem_coe, Finset.mem_range] at hd
            exact ⟨J - d, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
              by dsimp only; omega⟩
          · intro _ _; rfl
        have hgeom_lo : ∑ d ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(1 - α))) ^ d ≤
            (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹ :=
          (summable_geometric_of_lt_one (by positivity) hr_lo).sum_le_tsum (Finset.range (J + 1))
            (fun _ _ ↦ by positivity) |>.trans_eq
              (tsum_geometric_of_lt_one (by positivity) hr_lo)
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - α) :=
          Real.one_le_rpow one_le_two (by linarith)
        calc ∑ m ∈ Finset.range (J + 1),
              Cmvt * (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1) * ‖h‖ *
                torusLPBlockSupNorm χ ϱ (((m + 1 : ℕ) : ℤ) - 1) u
            ≤ (Cmvt * ‖h‖ * (2 : ℝ) ^ ((J : ℝ) * (1 - α)) * torusBesovNorm χ ϱ α u) *
                ∑ m ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-(1 - α))) ^ (J - m) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          _ ≤ (Cmvt * (‖h‖ * (2 : ℝ) ^ ((J : ℝ) * (1 - α))) * torusBesovNorm χ ϱ α u) *
                (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹ := by
              rw [hsum_rev, mul_assoc Cmvt]
              exact mul_le_mul_of_nonneg_left hgeom_lo (by positivity)
          _ ≤ (Cmvt * ‖h‖ ^ α * torusBesovNorm χ ϱ α u) * (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹ := by
              gcongr
          _ ≤ (Cmvt * ‖h‖ ^ α * torusBesovNorm χ ϱ α u) *
                ((2 : ℝ) ^ (1 - α) * (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_mul_of_one_le_left (by positivity) h1_le
          _ = Cmvt * ((2 : ℝ) ^ (1 - α) * (1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) *
                ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by ring
      linarith
    have hhigh : (∑ n ∈ (Finset.range N).filter (fun n ↦ ¬ n ≤ J + 1),
          2 * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) ≤
        2 * (1 - (2 : ℝ) ^ (-α))⁻¹ * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
      let M := N
      have hsub : (Finset.range N).filter (fun n ↦ ¬ n ≤ J + 1) ⊆
          (Finset.range M).image (fun m ↦ m + (J + 2)) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range, not_le] at hn
        exact Finset.mem_image.mpr ⟨n - (J + 2), Finset.mem_range.mpr (by omega), by omega⟩
      have h1 : (∑ n ∈ (Finset.range N).filter (fun n ↦ ¬ n ≤ J + 1),
            2 * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u) ≤
          ∑ m ∈ Finset.range M, 2 * torusLPBlockSupNorm χ ϱ (((m + (J + 2) : ℕ) : ℤ) - 1) u := by
        calc _ ≤ ∑ n ∈ (Finset.range M).image (fun m ↦ m + (J + 2)),
                  2 * torusLPBlockSupNorm χ ϱ ((n : ℤ) - 1) u :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                  mul_nonneg zero_le_two (torusLPBlockSupNorm_nonneg _ _ _ _)
          _ = _ := Finset.sum_image fun _ _ _ _ heq ↦ by omega
      have h2 : ∑ m ∈ Finset.range M,
          2 * torusLPBlockSupNorm χ ϱ (((m + (J + 2) : ℕ) : ℤ) - 1) u ≤
          (2 * (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) * torusBesovNorm χ ϱ α u) *
            ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-α)) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ (((m + (J + 2) : ℕ) : ℤ) - 1) u).mpr
          (hu.norm_torusLPBlock_le (by omega))
        calc 2 * torusLPBlockSupNorm χ ϱ (((m + (J + 2) : ℕ) : ℤ) - 1) u
            ≤ 2 * (torusBesovNorm χ ϱ α u *
                (2 : ℝ) ^ (-((((m + (J + 2) : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α)) :=
              mul_le_mul_of_nonneg_left hsup zero_le_two
          _ = (2 * (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) * torusBesovNorm χ ϱ α u) *
                ((2 : ℝ) ^ (-α)) ^ m := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
              have hexp : (2 : ℝ) ^ (-((((m + (J + 2) : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α) =
                  (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-α * (m : ℝ)) := by
                rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
              linear_combination (2 * torusBesovNorm χ ϱ α u) * hexp
      have hgeom_hi : ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-α)) ^ m ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ :=
        (summable_geometric_of_lt_one (by positivity) hr_hi).sum_le_tsum (Finset.range M)
          (fun _ _ ↦ by positivity) |>.trans_eq
            (tsum_geometric_of_lt_one (by positivity) hr_hi)
      have hpow_hi : (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) ≤ ‖h‖ ^ α := by
        have h1' : (2 : ℝ) ^ (-(J + 1 : ℕ) : ℝ) ≤ ‖h‖ := by
          rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
          exact (inv_le_comm₀ (pow_pos two_pos _) hhpos).mpr hinv_le
        simpa [← Real.rpow_mul two_pos.le] using Real.rpow_le_rpow (by positivity) h1' hα0.le
      calc _ ≤ (2 * (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * α) * torusBesovNorm χ ϱ α u) *
                (1 - (2 : ℝ) ^ (-α))⁻¹ :=
            (h1.trans h2).trans (mul_le_mul_of_nonneg_left hgeom_hi (by positivity))
        _ ≤ (2 * ‖h‖ ^ α * torusBesovNorm χ ϱ α u) * (1 - (2 : ℝ) ^ (-α))⁻¹ := by gcongr
        _ = 2 * (1 - (2 : ℝ) ^ (-α))⁻¹ * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by ring
    have hClo : C_lo * ‖h‖ ^ α * torusBesovNorm χ ϱ α u ≤
        max C_hi C_lo * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
      have := le_max_right C_hi C_lo; gcongr
    dsimp only [C_lo] at hClo
    linarith

/-- Besov-to-Hölder regularity for `torusContinuousRep χ ϱ u` ($0 < \alpha < 1$). -/
theorem exists_besov_holder_rep_const {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α u →
        ∀ (x h : EuclideanSpace ℝ (Fin 2)),
          ‖torusContinuousRep χ ϱ u (torusProj (x + h)) -
            torusContinuousRep χ ϱ u (torusProj x)‖ ≤
            C * ‖h‖ ^ α * torusBesovNorm χ ϱ α u := by
  obtain ⟨C, hC, hbd⟩ := exists_besov_holder_partialSum_const hα0 hα1
  refine ⟨C, hC, fun {χ ϱ} hLP u hu x h ↦ ?_⟩
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)
  have htend_pt : ∀ y : UnitAddTorus (Fin 2),
      Tendsto (fun N : ℕ ↦ torusLPPartialSum χ ϱ N u y) atTop
        (𝓝 (torusContinuousRep χ ϱ u y)) := fun y ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun N : ℕ ↦
        (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u)
        atTop (𝓝 0) := by
      have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp
        (tendsto_sub_atTop_nat 1)
      simpa using (hg.const_mul (1 - (2 : ℝ) ^ (-α))⁻¹).mul_const (torusBesovNorm χ ϱ α u)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht0 ε hε
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    have hlt := hN₀ N ((le_max_left _ _).trans hN)
    have hnn : 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) *
        torusBesovNorm χ ϱ α u :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hr.le)) (pow_nonneg (by positivity) _))
        (torusBesovNorm_nonneg _ _ _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    exact (norm_torusLPPartialSum_sub_rep_le hα0 hu ((le_max_right _ _).trans hN) y).trans_lt hlt
  have htend : Tendsto (fun N : ℕ ↦
      ‖torusLPPartialSum χ ϱ N u (torusProj (x + h)) -
        torusLPPartialSum χ ϱ N u (torusProj x)‖)
      atTop (𝓝 ‖torusContinuousRep χ ϱ u (torusProj (x + h)) -
        torusContinuousRep χ ϱ u (torusProj x)‖) :=
    ((htend_pt (torusProj (x + h))).sub (htend_pt (torusProj x))).norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ hbd hLP N hu x h)

/-- **Bessel potential inverse block estimate**:
`‖Δ_j ((1 - Δ)⁻¹ u) x‖ ≤ C * 2^(-2j) * ‖Δ_j u‖_∞` for all `j ≥ -1`. -/
theorem exists_besselInv_block_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ {j : ℤ}, -1 ≤ j → ∀ (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)),
        ‖torusLPBlock χ ϱ j (torusBesselInv u) x‖ ≤
          C * (2 : ℝ) ^ (-(2 * j)) * torusLPBlockSupNorm χ ϱ j u := by
  obtain ⟨C_ann, hC_ann, hAnn⟩ := exists_annulus_multiplier_l1_const
  let A_bes : ℝ := 1 + 32 / Real.pi ^ 2 + 8 / Real.pi ^ 2 + 2048 / Real.pi ^ 2
  refine ⟨max 49 (C_ann * A_bes), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun {χ ϱ} hLP j hj u x ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hjgt
  · have hrew : torusLPBlock χ ϱ (-1) (torusBesselInv u) x =
        ∑ k ∈ torusFreqCube 2 (-1),
          (((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ : ℝ) : ℂ) *
            ((lpSymbol χ ϱ (-1) (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
      rw [torusLPBlock_def]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [torusBesselInv_val]; ring
    rw [hrew]
    have hbd := norm_torusLPBlock_neg_one_multiplier_le hLP
      (fun k ↦ (((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ : ℝ) : ℂ))
      (B := 1) zero_le_one (fun k _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))) u x
    have hpow : (2 : ℝ) ^ (-(2 * (-1 : ℤ))) = 4 := by norm_num
    rw [hpow]
    have h49 : (49 : ℝ) ≤ max 49 (C_ann * A_bes) := le_max_left _ _
    nlinarith [torusLPBlockSupNorm_nonneg χ ϱ (-1) u]
  · have hj0 : 0 ≤ j := by omega
    let lam : ℝ := (2 : ℝ) ^ (-(2 * j))
    have hlam_pos : 0 < lam := zpow_pos two_pos _
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦ (lam + 4 * Real.pi ^ 2 * ‖η‖ ^ 2)⁻¹
    have hq_pos : ∀ η : EuclideanSpace ℝ (Fin 2), 0 < lam + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 :=
      fun η ↦ by positivity
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).inv fun η ↦ (hq_pos η).ne'
    have hrew : torusLPBlock χ ϱ j (torusBesselInv u) x =
        (lam : ℂ) * ∑ k ∈ torusFreqCube 2 j,
          (g (((2 : ℝ) ^ (-j)) • torusFreqVec k) : ℂ) *
            ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k) * mFourier k x := by
      rw [torusLPBlock_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [torusBesselInv_val]
      have hsc : ‖((2 : ℝ) ^ (-j)) • torusFreqVec k‖ ^ 2 = lam * ‖torusFreqVec k‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_pos (two_pos (α := ℝ)) _).le, mul_pow]
        congr 1
        rw [show lam = (2 : ℝ) ^ (-(2 * j)) from rfl, ← zpow_natCast ((2 : ℝ) ^ (-j)) 2, ← zpow_mul]
        congr 1; push_cast; ring
      have hfac : lam * g (((2 : ℝ) ^ (-j)) • torusFreqVec k) =
          (1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ := by
        dsimp only [g]; rw [hsc]
        have h1 : lam + 4 * Real.pi ^ 2 * (lam * ‖torusFreqVec k‖ ^ 2) =
            lam * (1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2) := by ring
        rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
      have hfacC : (lam : ℂ) * (g (((2 : ℝ) ^ (-j)) • torusFreqVec k) : ℂ) =
          (((1 + 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hfac]
      linear_combination ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k * mFourier k x) *
        hfacC.symm
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have hl1 : ∫ z : EuclideanSpace ℝ (Fin 2),
        ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖ ≤
        C_ann * A_bes := by
      refine hAnn g hg (by positivity) fun η hlo hhi ↦ ?_
      have hq_ge : Real.pi ^ 2 ≤ lam + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by
        have : (1 / 4 : ℝ) ≤ ‖η‖ ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos Real.pi_pos]
      have hq_inv : (lam + 4 * Real.pi ^ 2 * ‖η‖ ^ 2)⁻¹ ≤ (Real.pi ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos Real.pi_pos) hq_ge
      have hpi1 : (1 : ℝ) ≤ Real.pi ^ 2 := by
        have := Real.two_le_pi; nlinarith
      have h0 : |g η| ≤ A_bes := by
        rw [abs_of_pos (inv_pos.mpr (hq_pos η))]
        have : (Real.pi ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi1
        have : 0 ≤ 32 / Real.pi ^ 2 + 8 / Real.pi ^ 2 + 2048 / Real.pi ^ 2 := by positivity
        dsimp only [A_bes]; linarith
      refine ⟨h0, fun i ↦ ?_⟩
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      let q : ℝ → ℝ := fun r ↦ lam + 4 * Real.pi ^ 2 * (‖η‖ ^ 2 + 2 * η.ofLp i * r + r ^ 2)
      have hq_eq : ∀ r : ℝ, g (η + r • b i) = (q r)⁻¹ := fun r ↦ by
        dsimp only [g, q]; rw [norm_sq_add_smul_basisFun]
      have hq_pos' : ∀ r : ℝ, 0 < q r := fun r ↦ by
        rw [show q r = lam + 4 * Real.pi ^ 2 * ‖η + r • b i‖ ^ 2 by
          dsimp only [q]; rw [norm_sq_add_smul_basisFun]]
        exact hq_pos _
      have hqd : ∀ r : ℝ, HasDerivAt q (8 * Real.pi ^ 2 * (η.ofLp i + r)) r := fun r ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ ‖η‖ ^ 2 + 2 * η.ofLp i * t + t ^ 2)
            (2 * η.ofLp i + 2 * r) r := by
          have ha : HasDerivAt (fun t : ℝ ↦ ‖η‖ ^ 2 + 2 * η.ofLp i * t) (2 * η.ofLp i) r := by
            simpa [mul_one] using ((hasDerivAt_id r).const_mul (2 * η.ofLp i)).const_add (‖η‖ ^ 2)
          have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
            simpa using hasDerivAt_pow 2 r
          exact ha.add hb
        exact ((h1.const_mul (4 * Real.pi ^ 2)).const_add lam).congr_deriv (by ring)
      have hgd1 : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ g (η + t • b i))
          (-(8 * Real.pi ^ 2 * (η.ofLp i + r)) / (q r) ^ 2) r := fun r ↦ by
        simp_rw [hq_eq]
        exact (hqd r).inv (hq_pos' r).ne'
      have hderiv1 : deriv (fun t : ℝ ↦ g (η + t • b i)) =
          fun r ↦ -(8 * Real.pi ^ 2 * (η.ofLp i + r)) / (q r) ^ 2 :=
        funext fun r ↦ (hgd1 r).deriv
      have hgd2 : HasDerivAt (deriv (fun t : ℝ ↦ g (η + t • b i)))
          ((-8 * Real.pi ^ 2 * (q 0) ^ 2 -
            (-(8 * Real.pi ^ 2 * η.ofLp i)) * (2 * q 0 * (8 * Real.pi ^ 2 * η.ofLp i))) /
            ((q 0) ^ 2) ^ 2) 0 := by
        rw [hderiv1]
        have hnum : HasDerivAt (fun r : ℝ ↦ -(8 * Real.pi ^ 2 * (η.ofLp i + r)))
            (-8 * Real.pi ^ 2) 0 := by
          have hlin : HasDerivAt (fun r : ℝ ↦ 8 * Real.pi ^ 2 * (η.ofLp i + r))
              (8 * Real.pi ^ 2) 0 := by
            simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_add (η.ofLp i)).const_mul
              (8 * Real.pi ^ 2)
          exact hlin.fun_neg.congr_deriv (by ring)
        have hden : HasDerivAt (fun r : ℝ ↦ (q r) ^ 2)
            (2 * q 0 * (8 * Real.pi ^ 2 * η.ofLp i)) 0 :=
          ((hqd 0).fun_pow 2).congr_deriv (by simp)
        exact (hnum.fun_div hden (pow_ne_zero 2 (hq_pos' 0).ne')).congr_deriv (by simp)
      have hηi : |η.ofLp i| ≤ 4 :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i : |η.ofLp i| ≤ ‖η‖).trans hhi
      have hq0_eq : q 0 = lam + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by simp [q]
      have hq0_ge : Real.pi ^ 2 ≤ q 0 := hq0_eq.symm ▸ hq_ge
      have hq0_pos : 0 < q 0 := hq_pos' 0
      constructor
      · rw [hderiv1]; dsimp only
        rw [add_zero, abs_div, abs_neg, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2),
          abs_of_pos (sq_pos_of_pos hq0_pos)]
        have hnum_le : 8 * Real.pi ^ 2 * |η.ofLp i| ≤ 32 * Real.pi ^ 2 := by
          nlinarith [sq_pos_of_pos Real.pi_pos]
        have hden_ge : Real.pi ^ 4 ≤ (q 0) ^ 2 := by
          have : (Real.pi ^ 2) ^ 2 ≤ (q 0) ^ 2 := pow_le_pow_left₀ (by positivity) hq0_ge 2
          linarith
        have hdiv : 8 * Real.pi ^ 2 * |η.ofLp i| / (q 0) ^ 2 ≤ 32 / Real.pi ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hq0_pos) (sq_pos_of_pos Real.pi_pos)]
          nlinarith [sq_pos_of_pos Real.pi_pos]
        dsimp only [A_bes]
        have : 0 ≤ 1 + 8 / Real.pi ^ 2 + 2048 / Real.pi ^ 2 := by positivity
        linarith
      · rw [hgd2.deriv]
        have hsimp : (-8 * Real.pi ^ 2 * (q 0) ^ 2 -
              -(8 * Real.pi ^ 2 * η.ofLp i) * (2 * q 0 * (8 * Real.pi ^ 2 * η.ofLp i))) /
              ((q 0) ^ 2) ^ 2 =
            -8 * Real.pi ^ 2 / (q 0) ^ 2 +
              128 * Real.pi ^ 4 * (η.ofLp i) ^ 2 / (q 0) ^ 3 := by
          field_simp [hq0_pos.ne']; ring
        rw [hsimp]
        have h1 : |-8 * Real.pi ^ 2 / (q 0) ^ 2| ≤ 8 / Real.pi ^ 2 := by
          rw [abs_div, show (-8 * Real.pi ^ 2 : ℝ) = -(8 * Real.pi ^ 2) by ring, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2),
            abs_of_pos (sq_pos_of_pos hq0_pos),
            div_le_div_iff₀ (sq_pos_of_pos hq0_pos) (sq_pos_of_pos Real.pi_pos)]
          have : (Real.pi ^ 2) ^ 2 ≤ (q 0) ^ 2 := pow_le_pow_left₀ (by positivity) hq0_ge 2
          nlinarith [sq_pos_of_pos Real.pi_pos]
        have h2 : |128 * Real.pi ^ 4 * (η.ofLp i) ^ 2 / (q 0) ^ 3| ≤ 2048 / Real.pi ^ 2 := by
          rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos (pow_pos hq0_pos 3),
            div_le_div_iff₀ (pow_pos hq0_pos 3) (sq_pos_of_pos Real.pi_pos)]
          have hη2 : (η.ofLp i) ^ 2 ≤ 16 := by nlinarith [abs_le.mp hηi]
          have hq3 : (Real.pi ^ 2) ^ 3 ≤ (q 0) ^ 3 := pow_le_pow_left₀ (by positivity) hq0_ge 3
          nlinarith [pow_pos Real.pi_pos 4, pow_pos Real.pi_pos 6]
        have htri := abs_add_le (-8 * Real.pi ^ 2 / (q 0) ^ 2)
          (128 * Real.pi ^ 4 * (η.ofLp i) ^ 2 / (q 0) ^ 3)
        dsimp only [A_bes]
        have : 0 ≤ 1 + 32 / Real.pi ^ 2 := by positivity
        linarith
    have hbd := norm_torusLPBlock_nonneg_multiplier_le hLP hg hj0 u x
    have hleC : C_ann * A_bes ≤ max 49 (C_ann * A_bes) := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hbd hlam_pos.le
    have h2 : lam * ((∫ z : EuclideanSpace ℝ (Fin 2),
        ‖𝓕⁻ (fun η : EuclideanSpace ℝ (Fin 2) ↦ ((pamAnnulusCutoff η * g η : ℝ) : ℂ)) z‖) *
        torusLPBlockSupNorm χ ϱ j u) ≤
        max 49 (C_ann * A_bes) * lam * torusLPBlockSupNorm χ ϱ j u := by
      have hm := mul_le_mul_of_nonneg_right (hl1.trans hleC)
        (mul_nonneg hlam_pos.le (torusLPBlockSupNorm_nonneg χ ϱ j u))
      linarith
    exact h1.trans h2

/-- Bessel potential smoothing: `(1 - Δ)⁻¹ : C^β → C^(β + 2)` continuously. -/
theorem exists_memTorusBesovHolder_besselInv_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}, IsDyadicLPPartition 2 χ ϱ →
      ∀ (β : ℝ) {u : TorusDistribution 2}, MemTorusBesovHolder χ ϱ β u →
        MemTorusBesovHolder χ ϱ (β + 2) (torusBesselInv u) ∧
        torusBesovNorm χ ϱ (β + 2) (torusBesselInv u) ≤ C * torusBesovNorm χ ϱ β u := by
  obtain ⟨C, hC, hbd⟩ := exists_besselInv_block_const
  refine ⟨C, hC, fun {χ ϱ} hLP β u hu ↦ ?_⟩
  have hpoint : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j (torusBesselInv u) x‖ ≤
        (C * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * (β + 2)) := fun j hj x ↦ by
    have h1 := hbd hLP hj u x
    have hsup : torusLPBlockSupNorm χ ϱ j u ≤
        torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β) :=
      (torusLPBlockSupNorm_le_iff _ _ _ _).mpr (hu.norm_torusLPBlock_le hj)
    calc ‖torusLPBlock χ ϱ j (torusBesselInv u) x‖
        ≤ C * (2 : ℝ) ^ (-(2 * j)) * (torusBesovNorm χ ϱ β u * (2 : ℝ) ^ (-(j : ℝ) * β)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
      _ = (C * torusBesovNorm χ ϱ β u) *
            ((2 : ℝ) ^ ((-(2 * j) : ℤ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * β)) := by
          rw [Real.rpow_intCast]; ring
      _ = (C * torusBesovNorm χ ϱ β u) * (2 : ℝ) ^ (-(j : ℝ) * (β + 2)) := by
          rw [← Real.rpow_add two_pos]; congr 2; push_cast; ring
  exact ⟨⟨C * torusBesovNorm χ ϱ β u, mul_nonneg hC.le (torusBesovNorm_nonneg _ _ _ _),
    hpoint⟩, torusBesovNorm_le_of_bound hpoint⟩

/-- Little Besov–Hölder preservation for the Bessel potential inverse. -/
theorem memLittleTorusBesovHolder_torusBesselInv {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β : ℝ} {u : TorusDistribution 2}
    (hu : MemLittleTorusBesovHolder χ ϱ β u) :
    MemLittleTorusBesovHolder χ ϱ (β + 2) (torusBesselInv u) := by
  obtain ⟨C, hC, hbd⟩ := exists_besselInv_block_const
  obtain ⟨C', _, hmem⟩ := exists_memTorusBesovHolder_besselInv_const
  refine ⟨(hmem hLP β hu.1).1, fun ε hε ↦ ?_⟩
  obtain ⟨J, hJ⟩ := hu.2 (ε / C) (div_pos hε hC)
  refine ⟨J, fun j hj x ↦ ?_⟩
  have h1 := hbd hLP (j := (j : ℤ)) (by omega) u x
  have hsup : torusLPBlockSupNorm χ ϱ (j : ℤ) u ≤ (ε / C) * (2 : ℝ) ^ (-((j : ℝ) * β)) := by
    refine (torusLPBlockSupNorm_le_iff _ _ _ _).mpr fun y ↦ ?_
    have hy := hJ j hj y
    have hmul := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (2 : ℝ) ^ (-((j : ℝ) * β)))
    have hc : (2 : ℝ) ^ ((j : ℝ) * β) * (2 : ℝ) ^ (-((j : ℝ) * β)) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    linarith [show (2 : ℝ) ^ ((j : ℝ) * β) * ‖torusLPBlock χ ϱ (j : ℤ) u y‖ *
        (2 : ℝ) ^ (-((j : ℝ) * β)) = ‖torusLPBlock χ ϱ (j : ℤ) u y‖ by
      linear_combination ‖torusLPBlock χ ϱ (j : ℤ) u y‖ * hc]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * (β + 2)))
  have hexp : (2 : ℝ) ^ ((j : ℝ) * (β + 2)) * ((2 : ℝ) ^ (-(2 * (j : ℤ))) *
      (2 : ℝ) ^ (-((j : ℝ) * β))) = 1 := by
    rw [show (2 : ℝ) ^ (-(2 * (j : ℤ))) = (2 : ℝ) ^ ((-(2 * (j : ℤ)) : ℤ) : ℝ) from
        (Real.rpow_intCast _ _).symm,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    convert Real.rpow_zero (2 : ℝ); push_cast; ring
  have hCcancel : C * (ε / C) = ε := mul_div_cancel₀ ε hC.ne'
  calc (2 : ℝ) ^ ((j : ℝ) * (β + 2)) * ‖torusLPBlock χ ϱ (j : ℤ) (torusBesselInv u) x‖
      ≤ (2 : ℝ) ^ ((j : ℝ) * (β + 2)) *
          (C * (2 : ℝ) ^ (-(2 * (j : ℤ))) * ((ε / C) * (2 : ℝ) ^ (-((j : ℝ) * β)))) := h3
    _ = (C * (ε / C)) * ((2 : ℝ) ^ ((j : ℝ) * (β + 2)) *
          ((2 : ℝ) ^ (-(2 * (j : ℤ))) * (2 : ℝ) ^ (-((j : ℝ) * β)))) := by ring
    _ = ε := by rw [hCcancel, hexp, mul_one]

end BernsteinAndBessel

end ProbabilityTheory
