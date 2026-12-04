module

public import PaperLib.Analysis.Fourier.Uncertainty.OpenBakerKernel

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectral Gap for Open Quantum Baker's Maps via Discrete Cantor FUP

This module proves the spectral radius and spectral gap theorems for the quantized open baker's map
$B_{N,\chi}$ using the discrete Cantor fractal uncertainty principle (FUP) and the phase-space
localization estimates from `PaperLib.Analysis.Fourier.Uncertainty.OpenBakerKernel`, under
standard Lean axioms:

1. **Unitary DFT contraction and spectral radius bounds**: `Fourier.norm_unitaryDFT1D_le_one`,
   `Fourier.openQuantumSpectralRadius_le_norm_pow`, `Fourier.openQuantumSpectralRadius_le_one`,
   `Fourier.openQuantumLimsupRadius_nonneg`, and `Fourier.openQuantumLimsupRadius_le_one`.
2. **Cantor-neighborhood DFT estimate**: `Fourier.topCantorSet_self` and
   `Fourier.norm_topCantorNbhd_dft_le`, bounding `‖P_{N_m(Δ)} F_{M^m} P_{N_m(Δ)}‖` by
   `(2 Δ + 1)^2 r_m` via a shift partition and diagonal phase modulation.
3. **Asymptotic spectral radius and spectral gap bounds**:
   `Fourier.openQuantumLimsupRadius_le_of_asymptotic_bound`,
   `Fourier.asymptoticFUPExponent_le_openQuantumSpectralGap`,
   `Fourier.sharpFUPExponent_le_openQuantumSpectralGap`, and the main Dyatlov–Jin spectral gap
   theorem `Fourier.dyatlov_jin_openQuantumSpectralGap`.
4. **Boundary and intended-domain witnesses**: `Fourier.openQuantumSpectralGap_empty_eq_top` and
   `Fourier.intended_domain_openQuantumSpectralGap_ten_three`.
-/

public section

namespace Fourier

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Unitary DFT Contraction and Spectral Radius Bounds -/

section SpectralRadius

/-- The one-dimensional unitary DFT `Matrix.unitaryDFT1D N` has Euclidean operator norm at most
`1`. -/
theorem norm_unitaryDFT1D_le_one (N : ℕ) [NeZero N] : ‖Matrix.unitaryDFT1D N‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa only [Matrix.ofLp_toEuclideanCLM] using (Matrix.sum_norm_sq_unitaryDFT1D_mulVec N x.ofLp).le

private lemma norm_mem_spectrum_le_norm_pow {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) {T : ℕ}
    (hT : 1 ≤ T) {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) :
    ‖μ‖ ≤ ‖B ^ T‖ ^ ((1 : ℝ) / (T : ℝ)) := by
  have hnot : ¬ IsUnit (B - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    intro hu
    exact hμ (by simpa [neg_sub] using hu.neg)
  have hdet : (B - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det] at hnot
    simpa [isUnit_iff_ne_zero] using hnot
  obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hmul : B *ᵥ v = μ • v := by
    have hsub : B *ᵥ v - (μ • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hBv
    simpa [Matrix.smul_mulVec] using sub_eq_zero.mp hsub
  have hpow : ∀ k : ℕ, (B ^ k) *ᵥ v = (μ ^ k) • v := Nat.rec (by simp) fun k ih ↦ by
    nth_rw 1 [pow_succ']
    rw [← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmul, smul_smul, ← pow_succ]
  let vLp : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hvLp0 : 0 < ‖vLp‖ := norm_pos_iff.mpr fun h0 ↦ hv0 (by
    ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
  have hBvLp : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (B ^ T) vLp = (μ ^ T) • vLp := by
    ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    exact congrFun (hpow T) i
  have hle_op := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (B ^ T)).le_opNorm vLp
  rw [hBvLp, norm_smul, norm_pow, Matrix.l2_opNorm_toEuclideanCLM] at hle_op
  have hpow_le : ‖μ‖ ^ T ≤ ‖B ^ T‖ := le_of_mul_le_mul_right hle_op hvLp0
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ‖μ‖ = (‖μ‖ ^ T) ^ ((1 : ℝ) / (T : ℝ)) := by
        rw [← Real.rpow_natCast ‖μ‖ T, ← Real.rpow_mul (norm_nonneg μ), mul_one_div_cancel hTne,
          Real.rpow_one]
    _ ≤ ‖B ^ T‖ ^ ((1 : ℝ) / (T : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by positivity)

/-- For any `T ≥ 1`, the spectral radius of `openQuantumBaker M Ac χ L` is bounded by
`‖(openQuantumBaker M Ac χ L) ^ T‖ ^ (1 / T)`. -/
theorem openQuantumSpectralRadius_le_norm_pow (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ)
    (L : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    openQuantumSpectralRadius M Ac χ L ≤
      ‖(openQuantumBaker M Ac χ L) ^ T‖ ^ ((1 : ℝ) / (T : ℝ)) := by
  classical
  rw [openQuantumSpectralRadius_def]
  split_ifs with hne
  · exact csSup_le (hne.image norm) fun r ⟨μ, hμ, hr⟩ ↦
      hr ▸ norm_mem_spectrum_le_norm_pow (openQuantumBaker M Ac χ L) hT hμ
  · exact Real.rpow_nonneg (norm_nonneg _) _

/-- If `1 ≤ M`, `1 ≤ L`, and `|χ t| ≤ 1` everywhere, then `openQuantumSpectralRadius M Ac χ L ≤ 1`.
-/
theorem openQuantumSpectralRadius_le_one {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) {χ : ℝ → ℝ}
    (hχ : ∀ t, |χ t| ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    openQuantumSpectralRadius M Ac χ L ≤ 1 := by
  have h1 := openQuantumSpectralRadius_le_norm_pow M Ac χ L (T := 1) le_rfl
  rw [pow_one, Nat.cast_one, div_one, Real.rpow_one] at h1
  exact h1.trans (norm_openQuantumBaker_le_one hM Ac hχ hL)

/-- The asymptotic limiting spectral radius `openQuantumLimsupRadius M Ac χ` is always
nonnegative. -/
theorem openQuantumLimsupRadius_nonneg (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) :
    0 ≤ openQuantumLimsupRadius M Ac χ := by
  rw [openQuantumLimsupRadius_def, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨m, hm⟩ := ha.exists
  exact (openQuantumSpectralRadius_nonneg M Ac χ (M ^ m)).trans hm

private lemma limsup_le_of_forall_nonneg_of_eventually_le {u : ℕ → ℝ} (h0 : ∀ m, 0 ≤ u m)
    {c : ℝ} (hc : ∀ᶠ m in Filter.atTop, u m ≤ c) :
    Filter.limsup u Filter.atTop ≤ c :=
  Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop h0) hc

/-- If `1 ≤ M` and `|χ t| ≤ 1` everywhere, then `openQuantumLimsupRadius M Ac χ ≤ 1`. -/
theorem openQuantumLimsupRadius_le_one {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) {χ : ℝ → ℝ}
    (hχ : ∀ t, |χ t| ≤ 1) : openQuantumLimsupRadius M Ac χ ≤ 1 := by
  rw [openQuantumLimsupRadius_def]
  exact limsup_le_of_forall_nonneg_of_eventually_le
    (fun m ↦ openQuantumSpectralRadius_nonneg M Ac χ (M ^ m))
    (Filter.Eventually.of_forall fun m ↦
      openQuantumSpectralRadius_le_one hM Ac hχ (Nat.one_le_pow m M (by omega)))

end SpectralRadius

/-! ### Cantor Neighborhood DFT Bound -/

section CantorNeighborhood

/-- At full depth `t = m`, `topCantorSet M Ac m m` equals `discreteCantorSet M Ac m`. -/
@[simp]
theorem topCantorSet_self (M : ℕ) (Ac : Finset (Fin M)) (m : ℕ) :
    topCantorSet M Ac m m = discreteCantorSet M Ac m := by
  ext z
  simp [mem_topCantorSet_iff M Ac le_rfl z]

private lemma norm_topCantorNbhd_dft_piece_le {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    (m : ℕ) (s s' : ℤ) (T₁ T₂ : Finset (Fin (M ^ m)))
    (hT₁ : ∀ z ∈ T₁, ∃ u ∈ discreteCantorSet M Ac m, (z.val : ℤ) - s = (u.val : ℤ))
    (hT₂ : ∀ z' ∈ T₂, ∃ u' ∈ discreteCantorSet M Ac m, (z'.val : ℤ) - s' = (u'.val : ℤ)) :
    ‖finsetIndicatorMatrix T₁ * Matrix.unitaryDFT1D (M ^ m) * finsetIndicatorMatrix T₂‖ ≤
      discreteCantorNorm M Ac m := by
  have hN : 0 < M ^ m := pow_pos (by omega) m
  let uMap : ℤ → Fin (M ^ m) → Fin (M ^ m) := fun t z ↦
    ⟨((z.val : ℤ) - t).toNat % (M ^ m), Nat.mod_lt _ hN⟩
  have hu₁ : ∀ z ∈ T₁, uMap s z ∈ discreteCantorSet M Ac m ∧
      (z.val : ℤ) = ((uMap s z).val : ℤ) + s := fun z hz ↦ by
    obtain ⟨u, huC, huz⟩ := hT₁ z hz
    have heq : uMap s z = u := Fin.ext <| by
      simp only [uMap, huz, Int.toNat_natCast, Nat.mod_eq_of_lt u.isLt]
    exact ⟨heq ▸ huC, by rw [heq]; linarith⟩
  have hu₂ : ∀ z' ∈ T₂, uMap s' z' ∈ discreteCantorSet M Ac m ∧
      (z'.val : ℤ) = ((uMap s' z').val : ℤ) + s' := fun z' hz' ↦ by
    obtain ⟨u', hu'C, hu'z'⟩ := hT₂ z' hz'
    have heq : uMap s' z' = u' := Fin.ext <| by
      simp only [uMap, hu'z', Int.toNat_natCast, Nat.mod_eq_of_lt u'.isLt]
    exact ⟨heq ▸ hu'C, by rw [heq]; linarith⟩
  have hinj₁ : Set.InjOn (uMap s) T₁ := fun z₁ hz₁ z₂ hz₂ h ↦ by
    have h1 := (hu₁ z₁ hz₁).2
    have h2 := (hu₁ z₂ hz₂).2
    rw [h] at h1
    exact Fin.ext (by omega)
  have hinj₂ : Set.InjOn (uMap s') T₂ := fun z₁ hz₁ z₂ hz₂ h ↦ by
    have h1 := (hu₂ z₁ hz₁).2
    have h2 := (hu₂ z₂ hz₂).2
    rw [h] at h1
    exact Fin.ext (by omega)
  let φ : ℤ → ℤ → ℂ := fun a b ↦
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) / ((M ^ m : ℕ) : ℂ)))
  have hφ_norm : ∀ a b : ℤ, ‖φ a b‖ = 1 := fun a b ↦ by
    rw [show φ a b = Complex.exp
        (((-(2 * Real.pi * (a : ℝ) * (b : ℝ) / ((M ^ m : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) by
      dsimp only [φ]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hdft_split : ∀ z ∈ T₁, ∀ z' ∈ T₂, Matrix.unitaryDFT1D (M ^ m) z z' =
      φ (uMap s z).val s' * Matrix.unitaryDFT1D (M ^ m) (uMap s z) (uMap s' z') *
        φ s z'.val :=
    fun z hz z' hz' ↦ by
      have hz_eq := (hu₁ z hz).2
      have hz'_eq := (hu₂ z' hz').2
      have hmul_eq : (z.val : ℤ) * (z'.val : ℤ) =
          ((uMap s z).val : ℤ) * ((uMap s' z').val : ℤ) + ((uMap s z).val : ℤ) * s' +
            s * (z'.val : ℤ) := by
        calc (z.val : ℤ) * (z'.val : ℤ)
            = (((uMap s z).val : ℤ) + s) * (z'.val : ℤ) := by rw [hz_eq]
          _ = ((uMap s z).val : ℤ) * (z'.val : ℤ) + s * (z'.val : ℤ) := by ring
          _ = ((uMap s z).val : ℤ) * (((uMap s' z').val : ℤ) + s') + s * (z'.val : ℤ) := by
              rw [hz'_eq]
          _ = _ := by ring
      have hcast : (z.val : ℂ) * (z'.val : ℂ) =
          ((uMap s z).val : ℂ) * ((uMap s' z').val : ℂ) +
            ((uMap s z).val : ℂ) * (s' : ℂ) + (s : ℂ) * (z'.val : ℂ) := by
        exact_mod_cast hmul_eq
      simp only [Matrix.unitaryDFT1D_apply, φ]
      rw [show ∀ a b c d : ℂ, a * (b * c) * d = b * (a * c * d) from fun _ _ _ _ ↦ by ring]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      rw [mul_assoc _ (z.val : ℂ) (z'.val : ℂ), hcast]
      ring
  let A := finsetIndicatorMatrix T₁ * Matrix.unitaryDFT1D (M ^ m) * finsetIndicatorMatrix T₂
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (discreteCantorNorm_nonneg M Ac m) fun x ↦ ?_
  let y : EuclideanSpace ℂ (Fin (M ^ m)) := WithLp.toLp 2 fun u' : Fin (M ^ m) ↦
    ∑ z' ∈ T₂, if uMap s' z' = u' then φ s z'.val * x.ofLp z' else 0
  have hy_norm : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hy_coord : ∀ u' : Fin (M ^ m), ‖y.ofLp u'‖ ^ 2 =
        ∑ z' ∈ T₂, if uMap s' z' = u' then ‖x.ofLp z'‖ ^ 2 else 0 := fun u' ↦ by
      by_cases hex : ∃ z' ∈ T₂, uMap s' z' = u'
      · obtain ⟨z₀, hz₀, hz₀_eq⟩ := hex
        have huniq : ∀ z' ∈ T₂, uMap s' z' = u' → z' = z₀ := fun z' hz' h ↦
          hinj₂ hz' hz₀ (h.trans hz₀_eq.symm)
        have hsum_y : y.ofLp u' = φ s z₀.val * x.ofLp z₀ := by
          dsimp [y]
          rw [Finset.sum_eq_single z₀]
          · simp [hz₀_eq]
          · intro z' hz' hne; simp [show uMap s' z' ≠ u' from fun h ↦ hne (huniq z' hz' h)]
          · intro h; exact absurd hz₀ h
        have hsum_r : (∑ z' ∈ T₂, if uMap s' z' = u' then ‖x.ofLp z'‖ ^ 2 else 0) =
            ‖x.ofLp z₀‖ ^ 2 := by
          rw [Finset.sum_eq_single z₀]
          · simp [hz₀_eq]
          · intro z' hz' hne; simp [show uMap s' z' ≠ u' from fun h ↦ hne (huniq z' hz' h)]
          · intro h; exact absurd hz₀ h
        rw [hsum_y, hsum_r, norm_mul, hφ_norm, one_mul]
      · push Not at hex
        have hsum_y : y.ofLp u' = 0 := Finset.sum_eq_zero fun z' hz' ↦ by simp [hex z' hz']
        have hsum_r : (∑ z' ∈ T₂, if uMap s' z' = u' then ‖x.ofLp z'‖ ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun z' hz' ↦ by simp [hex z' hz']
        simp [hsum_y, hsum_r]
    simp_rw [hy_coord]
    rw [Finset.sum_comm]
    calc ∑ z' ∈ T₂, ∑ u' : Fin (M ^ m), (if uMap s' z' = u' then ‖x.ofLp z'‖ ^ 2 else 0)
        = ∑ z' ∈ T₂, ‖x.ofLp z'‖ ^ 2 := Finset.sum_congr rfl fun z' _ ↦ by simp
      _ ≤ ∑ z' : Fin (M ^ m), ‖x.ofLp z'‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hAx : ∀ z : Fin (M ^ m), (A *ᵥ x.ofLp) z = if z ∈ T₁ then
      φ (uMap s z).val s' * (discreteCantorDFT M Ac m *ᵥ y.ofLp) (uMap s z) else 0 := fun z ↦ by
    have hLHS : (A *ᵥ x.ofLp) z = ∑ z' : Fin (M ^ m),
        (if z ∈ T₁ then (1 : ℂ) else 0) *
          (Matrix.unitaryDFT1D (M ^ m) z z' * (if z' ∈ T₂ then 1 else 0)) * x.ofLp z' := by
      simp only [A, Matrix.mulVec, dotProduct, finsetIndicatorMatrix_def, Matrix.mul_assoc,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hLHS]
    by_cases hz : z ∈ T₁
    · simp only [hz, ↓reduceIte, one_mul]
      have hBu : (discreteCantorDFT M Ac m *ᵥ y.ofLp) (uMap s z) =
          ∑ z' ∈ T₂, Matrix.unitaryDFT1D (M ^ m) (uMap s z) (uMap s' z') *
            (φ s z'.val * x.ofLp z') := by
        simp only [Matrix.mulVec, dotProduct, y]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' hz' ↦ ?_
        have hu₁z := (hu₁ z hz).1
        have hu₂z' := (hu₂ z' hz').1
        have hsum : (∑ u' : Fin (M ^ m), discreteCantorDFT M Ac m (uMap s z) u' *
            if uMap s' z' = u' then φ s z'.val * x.ofLp z' else 0) =
            discreteCantorDFT M Ac m (uMap s z) (uMap s' z') * (φ s z'.val * x.ofLp z') := by
          rw [Finset.sum_eq_single (uMap s' z')]
          · simp
          · intro u' _ hu'; simp [hu'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, discreteCantorDFT_apply]
        simp [hu₁z, hu₂z']
      rw [hBu, Finset.mul_sum]
      calc (∑ z' : Fin (M ^ m),
              Matrix.unitaryDFT1D (M ^ m) z z' * (if z' ∈ T₂ then 1 else 0) * x.ofLp z')
          = ∑ z' : Fin (M ^ m),
              if z' ∈ T₂ then Matrix.unitaryDFT1D (M ^ m) z z' * x.ofLp z' else 0 := by
            refine Finset.sum_congr rfl fun z' _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ z' ∈ T₂, Matrix.unitaryDFT1D (M ^ m) z z' * x.ofLp z' := by
            simp only [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ z' ∈ T₂, φ (uMap s z).val s' *
              (Matrix.unitaryDFT1D (M ^ m) (uMap s z) (uMap s' z') *
                (φ s z'.val * x.ofLp z')) := by
            refine Finset.sum_congr rfl fun z' hz' ↦ ?_
            rw [hdft_split z hz z' hz']; ring
    · simp [hz]
  refine le_of_sq_le_sq ?_ (mul_nonneg (discreteCantorNorm_nonneg M Ac m) (norm_nonneg x))
  calc ‖Matrix.toEuclideanCLM (n := Fin (M ^ m)) (𝕜 := ℂ) A x‖ ^ 2
      = ∑ z : Fin (M ^ m), ‖(A *ᵥ x.ofLp) z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Matrix.ofLp_toEuclideanCLM]
    _ = ∑ z ∈ T₁, ‖(discreteCantorDFT M Ac m *ᵥ y.ofLp) (uMap s z)‖ ^ 2 := by
        have hterm : ∀ z : Fin (M ^ m), ‖(A *ᵥ x.ofLp) z‖ ^ 2 = if z ∈ T₁ then
            ‖(discreteCantorDFT M Ac m *ᵥ y.ofLp) (uMap s z)‖ ^ 2 else 0 := fun z ↦ by
          rw [hAx z]; split_ifs
          · rw [norm_mul, hφ_norm, one_mul]
          · simp
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ u ∈ T₁.image (uMap s), ‖(discreteCantorDFT M Ac m *ᵥ y.ofLp) u‖ ^ 2 :=
        (Finset.sum_image (f := fun u ↦ ‖(discreteCantorDFT M Ac m *ᵥ y.ofLp) u‖ ^ 2)
          fun z₁ hz₁ z₂ hz₂ h ↦ hinj₁ hz₁ hz₂ h).symm
    _ ≤ ∑ u : Fin (M ^ m), ‖(discreteCantorDFT M Ac m *ᵥ y.ofLp) u‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ‖Matrix.toEuclideanCLM (n := Fin (M ^ m)) (𝕜 := ℂ) (discreteCantorDFT M Ac m) y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Matrix.ofLp_toEuclideanCLM]
    _ ≤ (discreteCantorNorm M Ac m * ‖y‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa [Matrix.l2_opNorm_toEuclideanCLM, ← discreteCantorNorm_def] using
          (Matrix.toEuclideanCLM (n := Fin (M ^ m)) (𝕜 := ℂ) (discreteCantorDFT M Ac m)).le_opNorm y
    _ = (discreteCantorNorm M Ac m) ^ 2 * ‖y‖ ^ 2 := by ring
    _ ≤ (discreteCantorNorm M Ac m) ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hy_norm (sq_nonneg _)
    _ = (discreteCantorNorm M Ac m * ‖x‖) ^ 2 := by ring

/-- Restricting the unitary DFT `F_{M^m}` to the `Δ`-neighborhood `topCantorNbhd M Ac m m Δ` on
both sides multiplies the operator norm by at most `(2 Δ + 1)^2` relative to `discreteCantorNorm`.
-/
theorem norm_topCantorNbhd_dft_le {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (m Δ : ℕ) :
    ‖finsetIndicatorMatrix (topCantorNbhd M Ac m m Δ) * Matrix.unitaryDFT1D (M ^ m) *
      finsetIndicatorMatrix (topCantorNbhd M Ac m m Δ)‖ ≤
      (2 * (Δ : ℝ) + 1) ^ 2 * discreteCantorNorm M Ac m := by
  let S : Finset (Fin (M ^ m)) := topCantorNbhd M Ac m m Δ
  let I : Finset ℤ := Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)
  have hex_shift : ∀ z ∈ S, ∃ s ∈ I, ∃ u ∈ discreteCantorSet M Ac m,
      (z.val : ℤ) - s = (u.val : ℤ) := fun z hz ↦ by
    rw [mem_topCantorNbhd_iff, topCantorSet_self] at hz
    obtain ⟨u, huC, hzu⟩ := hz
    refine ⟨(z.val : ℤ) - (u.val : ℤ), Finset.mem_Icc.mpr ?_, u, huC, by ring⟩
    rcases Int.natAbs_eq ((z.val : ℤ) - (u.val : ℤ)) with h | h <;> omega
  classical
  let shiftOf : Fin (M ^ m) → ℤ := fun z ↦
    if hz : z ∈ S then Classical.choose (hex_shift z hz) else 0
  have hshift_mem : ∀ z, (hz : z ∈ S) → shiftOf z ∈ I := fun z hz ↦ by
    dsimp only [shiftOf]; rw [dite_eq_left hz]; exact (Classical.choose_spec (hex_shift z hz)).1
  have hshift_u : ∀ z, (hz : z ∈ S) → ∃ u ∈ discreteCantorSet M Ac m,
      (z.val : ℤ) - shiftOf z = (u.val : ℤ) := fun z hz ↦ by
    dsimp only [shiftOf]; rw [dite_eq_left hz]; exact (Classical.choose_spec (hex_shift z hz)).2
  let T : ℤ → Finset (Fin (M ^ m)) := fun s ↦ S.filter fun z ↦ shiftOf z = s
  have hP_sum : finsetIndicatorMatrix S = ∑ s ∈ I, finsetIndicatorMatrix (T s) := by
    ext i j
    simp only [Matrix.sum_apply, finsetIndicatorMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single (shiftOf i)]
        · simp only [T, Finset.mem_filter, hi, true_and, ↓reduceIte]
        · intro b _ hb
          simp only [T, Finset.mem_filter, hi, true_and, hb.symm, ↓reduceIte]
        · intro h; exact absurd (hshift_mem i hi) h
      · simp only [hi, ↓reduceIte]
        exact (Finset.sum_eq_zero fun s _ ↦ by
          simp only [T, Finset.mem_filter, hi, false_and, ↓reduceIte]).symm
    · simp [hij]
  have hmat_sum : finsetIndicatorMatrix S * Matrix.unitaryDFT1D (M ^ m) * finsetIndicatorMatrix S =
      ∑ s ∈ I, ∑ s' ∈ I, finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m) *
        finsetIndicatorMatrix (T s') := by
    rw [hP_sum]
    calc (∑ s ∈ I, finsetIndicatorMatrix (T s)) * Matrix.unitaryDFT1D (M ^ m) *
          ∑ s' ∈ I, finsetIndicatorMatrix (T s')
        = (∑ s ∈ I, finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m)) *
            ∑ s' ∈ I, finsetIndicatorMatrix (T s') := by rw [Finset.sum_mul]
      _ = ∑ s ∈ I, (finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m)) *
            ∑ s' ∈ I, finsetIndicatorMatrix (T s') := Finset.sum_mul _ _ _
      _ = ∑ s ∈ I, ∑ s' ∈ I, finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m) *
            finsetIndicatorMatrix (T s') :=
          Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
  have hterm : ∀ s ∈ I, ∀ s' ∈ I,
      ‖finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m) *
        finsetIndicatorMatrix (T s')‖ ≤ discreteCantorNorm M Ac m := fun s _ s' _ ↦
    norm_topCantorNbhd_dft_piece_le hM Ac m s s' (T s) (T s')
      (fun z hz ↦ by
        have hzs := (Finset.mem_filter.mp hz).1
        have hze := (Finset.mem_filter.mp hz).2
        simpa [hze] using hshift_u z hzs)
      (fun z' hz' ↦ by
        have hzs := (Finset.mem_filter.mp hz').1
        have hze := (Finset.mem_filter.mp hz').2
        simpa [hze] using hshift_u z' hzs)
  change ‖finsetIndicatorMatrix S * Matrix.unitaryDFT1D (M ^ m) * finsetIndicatorMatrix S‖ ≤
    (2 * (Δ : ℝ) + 1) ^ 2 * discreteCantorNorm M Ac m
  rw [hmat_sum]
  calc ‖∑ s ∈ I, ∑ s' ∈ I, finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m) *
          finsetIndicatorMatrix (T s')‖
      ≤ ∑ s ∈ I, ‖∑ s' ∈ I, finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m) *
          finsetIndicatorMatrix (T s')‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ I, ∑ s' ∈ I, ‖finsetIndicatorMatrix (T s) * Matrix.unitaryDFT1D (M ^ m) *
          finsetIndicatorMatrix (T s')‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ _s ∈ I, ∑ _s' ∈ I, discreteCantorNorm M Ac m :=
        Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun s' hs' ↦ hterm s hs s' hs'
    _ = (2 * (Δ : ℝ) + 1) ^ 2 * discreteCantorNorm M Ac m := by
        have hcard : (I.card : ℝ) = 2 * (Δ : ℝ) + 1 := by
          have : I.card = 2 * Δ + 1 := by
            dsimp only [I]; rw [Int.card_Icc]; omega
          exact_mod_cast this
        simp only [Finset.sum_const, nsmul_eq_mul, hcard]; ring

end CantorNeighborhood

/-! ### Asymptotic Spectral Radius and Spectral Gap Theorems -/

section SpectralGapTheorems

private lemma norm_sub_pow_le_of_norm_le_one {N : ℕ} (hN : 1 ≤ N)
    (X A : Matrix (Fin N) (Fin N) ℂ) (hX : ‖X‖ ≤ 1) (hA : ‖A‖ ≤ 1) {E : ℝ}
    (hXA : ‖X - A‖ ≤ E) : ∀ j : ℕ, ‖X ^ j - A ^ j‖ ≤ (j : ℝ) * E
  | 0 => by simp
  | j + 1 => by
    have hA_pow : ∀ k : ℕ, ‖A ^ k‖ ≤ 1 := Nat.rec (by
      rw [pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) fun k ih ↦ by
      rw [pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul ih hA (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
    rw [show X ^ (j + 1) - A ^ (j + 1) = (X ^ j - A ^ j) * X + A ^ j * (X - A) by
      simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub]; abel]
    have h1 : ‖(X ^ j - A ^ j) * X‖ ≤ (j : ℝ) * E := (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul (norm_sub_pow_le_of_norm_le_one hN X A hX hA hXA j) hX (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hXA))).trans_eq (mul_one _)
    have h2 : ‖A ^ j * (X - A)‖ ≤ E := (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul (hA_pow j) hXA (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
      rw [Nat.cast_add, Nat.cast_one]; ring))

private lemma proj_sandwich_pow_eq {N : ℕ} (Pξ X Px : Matrix (Fin N) (Fin N) ℂ) :
    ∀ k : ℕ, (Pξ * X * Px) ^ (k + 1) = Pξ * X * (Px * Pξ * X) ^ k * Px
  | 0 => by simp
  | k + 1 => by
    calc (Pξ * X * Px) ^ (k + 2)
        = (Pξ * X * Px) ^ (k + 1) * (Pξ * X * Px) := pow_succ _ _
      _ = (Pξ * X * (Px * Pξ * X) ^ k * Px) * (Pξ * X * Px) := by
          rw [proj_sandwich_pow_eq Pξ X Px k]
      _ = Pξ * X * ((Px * Pξ * X) ^ k * (Px * Pξ * X)) * Px := by
          simp only [Matrix.mul_assoc]
      _ = Pξ * X * (Px * Pξ * X) ^ (k + 1) * Px := by rw [← pow_succ]

private lemma norm_proj_sandwich_pow_le {N : ℕ} (Pξ X Px : Matrix (Fin N) (Fin N) ℂ)
    (hPξ : ‖Pξ‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hPx : ‖Px‖ ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    ‖(Pξ * X * Px) ^ q‖ ≤ ‖Px * Pξ‖ ^ (q - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  clear hq
  rw [Nat.succ_sub_one, proj_sandwich_pow_eq]
  have hmid : ‖Px * Pξ * X‖ ≤ ‖Px * Pξ‖ := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_left hX (norm_nonneg _)).trans_eq (mul_one _))
  have hmid_pow : ‖(Px * Pξ * X) ^ k‖ ≤ ‖Px * Pξ‖ ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ih hmid (norm_nonneg _) (pow_nonneg
        (norm_nonneg _) _))
  calc ‖Pξ * X * (Px * Pξ * X) ^ k * Px‖
      ≤ ‖Pξ * X * (Px * Pξ * X) ^ k‖ * ‖Px‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Pξ * X‖ * ‖(Px * Pξ * X) ^ k‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) hPx (norm_nonneg _) (by positivity)
    _ ≤ ((‖Pξ‖ * ‖X‖) * ‖Px * Pξ‖ ^ k) * 1 := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ ((1 * 1) * ‖Px * Pξ‖ ^ k) * 1 := by gcongr
    _ = ‖Px * Pξ‖ ^ k := by ring

private lemma l2_opNorm_reindex_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) : ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (x.ofLp ∘ e)
  have hy : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e fun j ↦ ‖x.ofLp j‖ ^ 2
  have hmul : ∀ i : ι, ((Matrix.reindex e e A) *ᵥ x.ofLp) (e i) = (A *ᵥ y.ofLp) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp e]
    simp [y]
  have hnorm : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (Matrix.reindex e e A) x‖ =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, hmul i]
  rw [hnorm, ← hy]
  exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm y

private lemma nat_succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1)
  | 0 => by norm_num
  | n + 1 => by
    have ih := nat_succ_le_two_pow n
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ']
    omega

/-- **Asymptotic spectral-radius bound from FUP decay**: if `3 ≤ M`, `χ` is an admissible open
quantum cutoff, and `discreteCantorNorm M Ac k ≤ C * (M ^ k) ^ (-β)` for all `k` with `β > 0`,
then for every `0 < β' < β`, `openQuantumLimsupRadius M Ac χ ≤ M ^ (-β')`. -/
theorem openQuantumLimsupRadius_le_of_asymptotic_bound {M : ℕ} (hM : 3 ≤ M)
    (Ac : Finset (Fin M)) {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ) {β : ℝ} (hβ : 0 < β)
    (hC : ∃ C > 0, ∀ k : ℕ, discreteCantorNorm M Ac k ≤ C * ((M ^ k : ℕ) : ℝ) ^ (-β))
    {β' : ℝ} (hβ' : 0 < β') (hlt : β' < β) :
    openQuantumLimsupRadius M Ac χ ≤ (M : ℝ) ^ (-β') := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := hC
  set α : ℝ := min (1 / 4 : ℝ) ((β - β') / 4)
  have hα_pos : 0 < α := lt_min (by norm_num) (by linarith)
  have hα_le_quarter : α ≤ 1 / 4 := min_le_left _ _
  have hα_le_diff : 2 * α ≤ (β - β') / 2 := by
    linarith [show α ≤ (β - β') / 4 from min_le_right _ _]
  have hβ2α : β' < β - 2 * α := by linarith
  have hβ2α_pos : 0 < β - 2 * α :=
    lt_of_lt_of_le (div_pos (add_pos hβ hβ') two_pos) (by linarith only [hα_le_diff])
  have hgap0 : 0 < β - 2 * α - β' := sub_pos.mpr hβ2α
  set q : ℕ := Nat.ceil ((β - 2 * α) / (β - 2 * α - β')) + 1
  have hq_ceil_pos : 1 ≤ Nat.ceil ((β - 2 * α) / (β - 2 * α - β')) :=
    Nat.ceil_pos.mpr (div_pos hβ2α_pos hgap0)
  have hq2 : 2 ≤ q := by dsimp only [q]; omega
  have hq_real : (β - 2 * α) / (β - 2 * α - β') < (q : ℝ) := by
    have hceil : (β - 2 * α) / (β - 2 * α - β') ≤ Nat.ceil ((β - 2 * α) / (β - 2 * α - β')) :=
      Nat.le_ceil _
    have hq_ge' : (Nat.ceil ((β - 2 * α) / (β - 2 * α - β')) : ℝ) + 1 ≤ (q : ℝ) := by
      dsimp only [q]; push_cast; rfl
    linarith
  have hq_exp : (q : ℝ) * β' < ((q - 1 : ℕ) : ℝ) * (β - 2 * α) := by
    have hmul : β - 2 * α < (q : ℝ) * (β - 2 * α - β') := (div_lt_iff₀ hgap0).mp hq_real
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    linarith
  set p : ℕ := max 2 (Nat.ceil ((((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1) / α) + 2)
  have hp2 : 2 ≤ p := le_max_left _ _
  have hp_exp : ((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1 < ((p - 1 : ℕ) : ℝ) * α := by
    have hceil : (((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1) / α ≤
        Nat.ceil ((((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1) / α) := Nat.le_ceil _
    have hp_ge : Nat.ceil ((((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1) / α) + 2 ≤ p := le_max_right _ _
    have hp_ge' : (Nat.ceil ((((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1) / α) : ℝ) + 1 ≤
        ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have : (Nat.ceil ((((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1) / α) : ℝ) + 2 ≤ (p : ℝ) := by
        exact_mod_cast hp_ge
      linarith
    have hlt_p : (((q - 1 : ℕ) : ℝ) * (β - 2 * α) + 1) / α < ((p - 1 : ℕ) : ℝ) := by linarith
    exact (div_lt_iff₀ hα_pos).mp hlt_p
  obtain ⟨η, hη0, hη1, C₁, hC₁, hloc⟩ := norm_openQuantumBaker_pow_sub_localized hM Ac hχ hp2
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  -- Large-m threshold for 4 ≤ M^(α m') and 2 * Δ < η * M^m
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / 4)
    (Real.rpow_lt_one_of_one_lt_of_neg hMgt1 (neg_lt_zero.mpr hα_pos))
  obtain ⟨m₂, hm₂⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < η / 2)
    (Real.rpow_lt_one_of_one_lt_of_neg hMgt1 (by norm_num : (-(1 / 2 : ℝ)) < 0))
  set ε₁ : ℝ := ((q - 1 : ℕ) : ℝ) * (β - 2 * α) - (q : ℝ) * β'
  have hε₁ : 0 < ε₁ := sub_pos.mpr hq_exp
  set K₁ : ℝ := (9 * C₀) ^ (q - 1)
  have hK₁_pos : 0 < K₁ := pow_pos (by positivity) _
  obtain ⟨m₃, hm₃⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (2 * K₁)⁻¹)
    (Real.rpow_lt_one_of_one_lt_of_neg hMgt1 (neg_lt_zero.mpr hε₁))
  set K₂ : ℝ := 2 * (q : ℝ) * C₁ * (M : ℝ) ^ (p + 1 : ℕ) + 1
  have hK₂_pos : 0 < K₂ := by positivity
  obtain ⟨m₄, hm₄⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (2 * K₂)⁻¹)
    (by norm_num : (2 / 3 : ℝ) < 1)
  set m₀ : ℕ := max (max m₁ (max m₂ 1)) (max m₃ m₄)
  have hev : ∀ᶠ m in Filter.atTop,
      openQuantumSpectralRadius M Ac χ (M ^ m) ≤ (M : ℝ) ^ (-β') := by
    refine Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩
    set m' : ℕ := m + 1
    have hm1' : 1 ≤ m' := by omega
    have hm_ge1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (hm.trans' (le_max_left _ _))
    set x : ℝ := (M : ℝ) ^ (α * (m' : ℝ))
    have hx_ge4 : 4 ≤ x := by
      have hm_m₁ : m₁ ≤ m' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (hm.trans (Nat.le_succ m))
      have hpow_le : ((M : ℝ) ^ (-α)) ^ m' ≤ ((M : ℝ) ^ (-α)) ^ m₁ :=
        pow_le_pow_of_le_one (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hMgt1.le (neg_nonpos.mpr hα_pos.le)) hm_m₁
      have hlt4 : ((M : ℝ) ^ (-α)) ^ m' < 1 / 4 := hpow_le.trans_lt hm₁
      have hinv : ((M : ℝ) ^ (-α)) ^ m' = x⁻¹ := by
        rw [← Real.rpow_natCast _ m', ← Real.rpow_mul hMpos.le, neg_mul, Real.rpow_neg hMpos.le]
      rw [hinv, one_div, inv_lt_inv₀ (by positivity) (by norm_num)] at hlt4
      exact hlt4.le
    set Δ : ℕ := Nat.floor x
    have hΔ_ge4 : 4 ≤ Δ := Nat.le_floor hx_ge4
    have hΔ2 : 2 ≤ Δ := by omega
    have hΔ_le : (Δ : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hx_sub_lt : x - 1 < (Δ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hΔ_eta : 2 * (Δ : ℝ) < η * ((M ^ (m' - 1) : ℕ) : ℝ) := by
      have hm_m₂ : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (hm.trans' (le_max_left _ _))
      have hpow_le : ((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ m ≤ ((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ m₂ :=
        pow_le_pow_of_le_one (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hMgt1.le (by norm_num)) hm_m₂
      have hlt_eta : ((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ m < η / 2 := hpow_le.trans_lt hm₂
      have hhalf : (M : ℝ) ^ (-(1 / 2 : ℝ) * (m : ℝ)) < η / 2 := by
        have h := hlt_eta
        rw [← Real.rpow_natCast ((M : ℝ) ^ (-(1 / 2 : ℝ))) m, ← Real.rpow_mul hMpos.le] at h
        exact h
      have hexp_le : α * (m' : ℝ) ≤ (m : ℝ) - (1 / 2 : ℝ) * (m : ℝ) := by
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        have hm'_r : (m' : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
        nlinarith
      have hrpow_le : x ≤ (M : ℝ) ^ ((m : ℝ) - (1 / 2 : ℝ) * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hMgt1.le hexp_le
      have hsplit : (M : ℝ) ^ ((m : ℝ) - (1 / 2 : ℝ) * (m : ℝ)) =
          ((M ^ (m' - 1) : ℕ) : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ) * (m : ℝ)) := by
        rw [show m' - 1 = m from rfl, Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) m,
          ← Real.rpow_add hMpos]
        congr 1; ring
      have h2x : 2 * x < η * ((M ^ (m' - 1) : ℕ) : ℝ) := by
        have hMm_pos : (0 : ℝ) < ((M ^ (m' - 1) : ℕ) : ℝ) := by positivity
        calc 2 * x ≤ 2 * (M : ℝ) ^ ((m : ℝ) - (1 / 2 : ℝ) * (m : ℝ)) := by linarith
          _ = 2 * ((M ^ (m' - 1) : ℕ) : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ) * (m : ℝ)) := by
              rw [hsplit]; ring
          _ < 2 * ((M ^ (m' - 1) : ℕ) : ℝ) * (η / 2) :=
              mul_lt_mul_of_pos_left hhalf (by positivity)
          _ = η * ((M ^ (m' - 1) : ℕ) : ℝ) := by ring
      linarith
    have hpow_eq : M ^ m' = M * M ^ (m' - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1']
    set e : Fin (M ^ m') ≃ Fin (M * M ^ (m' - 1)) := finCongr hpow_eq
    set S_sub : Finset (Fin (M ^ m')) := topCantorNbhd M Ac m' m' Δ
    set S : Finset (Fin (M * M ^ (m' - 1))) := S_sub.map e.toEmbedding
    set B := openQuantumBaker M Ac χ (M ^ (m' - 1))
    set F := Matrix.unitaryDFT1D (M * M ^ (m' - 1))
    set Px : Matrix (Fin (M * M ^ (m' - 1))) (Fin (M * M ^ (m' - 1))) ℂ :=
      finsetIndicatorMatrix S
    set Pξ : Matrix (Fin (M * M ^ (m' - 1))) (Fin (M * M ^ (m' - 1))) ℂ := Fᴴ * Px * F
    set E : ℝ := 2 * (m' : ℝ) * C₁ * (M : ℝ) ^ (p + 1 : ℕ) /
      ((2 * (Δ - 1) : ℕ) : ℝ) ^ (p - 1)
    have hloc_m := hloc m' hm1' m' hm1' le_rfl Δ hΔ2 hΔ_eta
    change ‖B ^ m' - Pξ * B ^ m' * Px‖ ≤ E at hloc_m
    have hNpos : 1 ≤ M * M ^ (m' - 1) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have : NeZero (M * M ^ (m' - 1)) := ⟨by omega⟩
    have hB1 : ‖B‖ ≤ 1 := norm_openQuantumBaker_le_one (by omega) Ac hχ.abs_le_one
      (Nat.one_le_pow _ _ (by omega))
    have hX1 : ‖B ^ m'‖ ≤ 1 := by
      have hB_pow : ∀ j : ℕ, ‖B ^ j‖ ≤ 1 := Nat.rec (by
        rw [pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) fun k ih ↦ by
        rw [pow_succ]
        exact (Matrix.l2_opNorm_mul _ _).trans
          ((mul_le_mul ih hB1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      exact hB_pow m'
    have hPx1 : ‖Px‖ ≤ 1 := norm_finsetIndicatorMatrix_le_one S
    have hF1 : ‖F‖ ≤ 1 := norm_unitaryDFT1D_le_one _
    have hFH1 : ‖Fᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hF1
    have hPξ1 : ‖Pξ‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hFH1 hPx1 (norm_nonneg _)
        zero_le_one).trans_eq (mul_one 1))) hF1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    set A₀ := Pξ * B ^ m' * Px
    have hA₀1 : ‖A₀‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hPξ1 hX1 (norm_nonneg _)
        zero_le_one).trans_eq (mul_one 1))) hPx1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hdiff_q : ‖B ^ (q * m') - A₀ ^ q‖ ≤ (q : ℝ) * E := by
      rw [mul_comm q m', pow_mul]
      exact norm_sub_pow_le_of_norm_le_one hNpos (B ^ m') A₀ hX1 hA₀1 hloc_m q
    have hA₀_q : ‖A₀ ^ q‖ ≤ ‖Px * Pξ‖ ^ (q - 1) :=
      norm_proj_sandwich_pow_le Pξ (B ^ m') Px hPξ1 hX1 hPx1 (by omega)
    have hPxPξ : ‖Px * Pξ‖ ≤ ‖Px * F * Px‖ := by
      have hprod : Px * Pξ = (Px * F * Px)ᴴ * F := by
        have hH : Pxᴴ = Px := finsetIndicatorMatrix_isHermitian S
        calc Px * Pξ = Px * Fᴴ * Px * F := by simp only [Pξ, Matrix.mul_assoc]
          _ = Pxᴴ * Fᴴ * Pxᴴ * F := by rw [hH]
          _ = (Px * F * Px)ᴴ * F := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hprod]
      exact (Matrix.l2_opNorm_mul _ _).trans <|
        ((mul_le_mul (by rw [Matrix.l2_opNorm_conjTranspose]) hF1 (norm_nonneg _)
          (norm_nonneg _)).trans_eq (mul_one _))
    have hPxFPx_eq : Px * F * Px = Matrix.reindex e e
        (finsetIndicatorMatrix S_sub * Matrix.unitaryDFT1D (M ^ m') *
          finsetIndicatorMatrix S_sub) := by
      ext i j
      obtain ⟨i', rfl⟩ := e.surjective i
      obtain ⟨j', rfl⟩ := e.surjective j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Px,
        finsetIndicatorMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hFi : F (e i') (e j') = Matrix.unitaryDFT1D (M ^ m') i' j' := by
        simp [F, Matrix.unitaryDFT1D_apply, e, hpow_eq]
      have hi_mem : e i' ∈ S ↔ i' ∈ S_sub := Finset.mem_map' _
      have hj_mem : e j' ∈ S ↔ j' ∈ S_sub := Finset.mem_map' _
      simp [hi_mem, hj_mem, hFi]
    have hPxPξ_le : ‖Px * Pξ‖ ≤ (2 * (Δ : ℝ) + 1) ^ 2 * discreteCantorNorm M Ac m' :=
      hPxPξ.trans <| (hPxFPx_eq ▸ l2_opNorm_reindex_le e _).trans
        (norm_topCantorNbhd_dft_le (by omega) Ac m' Δ)
    have hPxPξ_rpow : ‖Px * Pξ‖ ≤ (9 * C₀) * (M : ℝ) ^ (-(β - 2 * α) * (m' : ℝ)) := by
      have h2Δ1 : (2 * (Δ : ℝ) + 1) ^ 2 ≤ 9 * (M : ℝ) ^ (2 * α * (m' : ℝ)) := by
        have h2Δ1_le : 2 * (Δ : ℝ) + 1 ≤ 3 * x := by linarith
        calc (2 * (Δ : ℝ) + 1) ^ 2 ≤ (3 * x) ^ 2 := pow_le_pow_left₀ (by positivity) h2Δ1_le 2
          _ = 9 * x ^ 2 := by ring
          _ = 9 * (M : ℝ) ^ (2 * α * (m' : ℝ)) := by
              rw [← Real.rpow_two x, show x = (M : ℝ) ^ (α * (m' : ℝ)) from rfl,
                ← Real.rpow_mul hMpos.le]
              congr 2; ring
      have hr_le : discreteCantorNorm M Ac m' ≤ C₀ * (M : ℝ) ^ (-β * (m' : ℝ)) := by
        have h := hC₀ m'
        rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) m', ← Real.rpow_mul hMpos.le,
          mul_comm (m' : ℝ) (-β)] at h
        exact h
      calc ‖Px * Pξ‖ ≤ (2 * (Δ : ℝ) + 1) ^ 2 * discreteCantorNorm M Ac m' := hPxPξ_le
        _ ≤ (9 * (M : ℝ) ^ (2 * α * (m' : ℝ))) * (C₀ * (M : ℝ) ^ (-β * (m' : ℝ))) :=
            mul_le_mul h2Δ1 hr_le (discreteCantorNorm_nonneg _ _ _) (by positivity)
        _ = (9 * C₀) * ((M : ℝ) ^ (2 * α * (m' : ℝ)) * (M : ℝ) ^ (-β * (m' : ℝ))) := by ring
        _ = (9 * C₀) * (M : ℝ) ^ (-(β - 2 * α) * (m' : ℝ)) := by
            rw [← Real.rpow_add hMpos]; congr 2; ring
    have hA₀_q_bound : ‖A₀ ^ q‖ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) := by
      have hm_m₃ : m₃ ≤ m' :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hm.trans (Nat.le_succ m))
      have hpow_le : ((M : ℝ) ^ (-ε₁)) ^ m' ≤ ((M : ℝ) ^ (-ε₁)) ^ m₃ :=
        pow_le_pow_of_le_one (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hMgt1.le (neg_nonpos.mpr hε₁.le)) hm_m₃
      have hK₁_lt : K₁ * (M : ℝ) ^ (-ε₁ * (m' : ℝ)) ≤ 1 / 2 := by
        have hlt' : (M : ℝ) ^ (-ε₁ * (m' : ℝ)) < (2 * K₁)⁻¹ := by
          have h := hpow_le.trans_lt hm₃
          rw [← Real.rpow_natCast ((M : ℝ) ^ (-ε₁)) m', ← Real.rpow_mul hMpos.le] at h
          exact h
        have := (mul_lt_mul_iff_right₀ hK₁_pos).mpr hlt'
        calc K₁ * (M : ℝ) ^ (-ε₁ * (m' : ℝ)) ≤ K₁ * (2 * K₁)⁻¹ := by linarith
          _ = 1 / 2 := by field_simp [hK₁_pos.ne']
      calc ‖A₀ ^ q‖ ≤ ‖Px * Pξ‖ ^ (q - 1) := hA₀_q
        _ ≤ ((9 * C₀) * (M : ℝ) ^ (-(β - 2 * α) * (m' : ℝ))) ^ (q - 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hPxPξ_rpow _
        _ = K₁ * (M : ℝ) ^ (-(((q - 1 : ℕ) : ℝ) * (β - 2 * α) * (m' : ℝ))) := by
            rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (-(β - 2 * α) * (m' : ℝ))) (q - 1),
              ← Real.rpow_mul hMpos.le]
            congr 2; ring
        _ = (K₁ * (M : ℝ) ^ (-ε₁ * (m' : ℝ))) * (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) := by
            rw [mul_assoc K₁, ← Real.rpow_add hMpos]
            congr 2; simp only [ε₁]; ring
        _ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) :=
            mul_le_mul_of_nonneg_right hK₁_lt (by positivity)
    have hqE_bound : (q : ℝ) * E ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) := by
      have hden_ge : x ≤ ((2 * (Δ - 1) : ℕ) : ℝ) := by
        have : ((2 * (Δ - 1) : ℕ) : ℝ) = 2 * ((Δ : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
        linarith
      have hden_pow : (M : ℝ) ^ (((p - 1 : ℕ) : ℝ) * α * (m' : ℝ)) ≤
          ((2 * (Δ - 1) : ℕ) : ℝ) ^ (p - 1) := by
        rw [show (M : ℝ) ^ (((p - 1 : ℕ) : ℝ) * α * (m' : ℝ)) = x ^ (p - 1) by
          rw [← Real.rpow_natCast x (p - 1), show x = (M : ℝ) ^ (α * (m' : ℝ)) from rfl,
            ← Real.rpow_mul hMpos.le]
          congr 1; ring]
        exact pow_le_pow_left₀ (by positivity) hden_ge _
      have hE_le : E ≤ 2 * C₁ * (M : ℝ) ^ (p + 1 : ℕ) * (m' : ℝ) *
          (M : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) * α * (m' : ℝ))) := by
        have h1 : E ≤ 2 * (m' : ℝ) * C₁ * (M : ℝ) ^ (p + 1 : ℕ) /
            (M : ℝ) ^ (((p - 1 : ℕ) : ℝ) * α * (m' : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_pow
        refine h1.trans_eq ?_
        rw [div_eq_mul_inv, ← Real.rpow_neg hMpos.le]
        ring
      have hexp_diff : ((q : ℝ) * β' + 1) * (m' : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * α * (m' : ℝ) := by
        have hlt_q : (q : ℝ) * β' + 1 < ((p - 1 : ℕ) : ℝ) * α := by linarith
        exact mul_le_mul_of_nonneg_right hlt_q.le (by positivity)
      have hrpow_cmp : (M : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) * α * (m' : ℝ))) ≤
          (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) * (M : ℝ) ^ (-(m' : ℝ)) := by
        rw [← Real.rpow_add hMpos]
        refine Real.rpow_le_rpow_of_exponent_le hMgt1.le ?_
        linarith
      have hm'_pow : (m' : ℝ) * (M : ℝ) ^ (-(m' : ℝ)) ≤ (2 / 3 : ℝ) ^ m' := by
        have hm'_2 : (m' : ℝ) ≤ (2 : ℝ) ^ m' := by exact_mod_cast nat_succ_le_two_pow m
        have hMinv : (M : ℝ)⁻¹ ≤ 1 / 3 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) hM3
        have hMinv_pow : (M : ℝ) ^ (-(m' : ℝ)) ≤ (1 / 3 : ℝ) ^ m' := by
          rw [Real.rpow_neg hMpos.le, Real.rpow_natCast, ← inv_pow]
          exact pow_le_pow_left₀ (by positivity) hMinv _
        calc (m' : ℝ) * (M : ℝ) ^ (-(m' : ℝ))
            ≤ (2 : ℝ) ^ m' * (1 / 3 : ℝ) ^ m' :=
              mul_le_mul hm'_2 hMinv_pow (by positivity) (by positivity)
          _ = (2 / 3 : ℝ) ^ m' := by rw [← mul_pow]; norm_num
      have hm_m₄ : m₄ ≤ m' :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hm.trans (Nat.le_succ m))
      have hpow_le : (2 / 3 : ℝ) ^ m' ≤ (2 / 3 : ℝ) ^ m₄ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hm_m₄
      have hK₂_lt : K₂ * (2 / 3 : ℝ) ^ m' ≤ 1 / 2 := by
        have hlt' : (2 / 3 : ℝ) ^ m' < (2 * K₂)⁻¹ := hpow_le.trans_lt hm₄
        have := (mul_lt_mul_iff_right₀ hK₂_pos).mpr hlt'
        calc K₂ * (2 / 3 : ℝ) ^ m' ≤ K₂ * (2 * K₂)⁻¹ := by linarith
          _ = 1 / 2 := by field_simp [hK₂_pos.ne']
      calc (q : ℝ) * E ≤ (q : ℝ) * (2 * C₁ * (M : ℝ) ^ (p + 1 : ℕ) * (m' : ℝ) *
            (M : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) * α * (m' : ℝ)))) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
        _ ≤ K₂ * ((m' : ℝ) * (M : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) * α * (m' : ℝ)))) := by
            have hle_K₂ : 2 * (q : ℝ) * C₁ * (M : ℝ) ^ (p + 1 : ℕ) ≤ K₂ := by
              simp only [K₂]; linarith
            calc (q : ℝ) * (2 * C₁ * (M : ℝ) ^ (p + 1 : ℕ) * (m' : ℝ) *
                  (M : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) * α * (m' : ℝ))))
                = (2 * (q : ℝ) * C₁ * (M : ℝ) ^ (p + 1 : ℕ)) *
                    ((m' : ℝ) * (M : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) * α * (m' : ℝ)))) := by ring
              _ ≤ K₂ * ((m' : ℝ) * (M : ℝ) ^ (-(((p - 1 : ℕ) : ℝ) * α * (m' : ℝ)))) :=
                  mul_le_mul_of_nonneg_right hle_K₂ (by positivity)
        _ ≤ K₂ * ((m' : ℝ) * ((M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) *
              (M : ℝ) ^ (-(m' : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_cmp (by positivity))
              hK₂_pos.le
        _ = (K₂ * ((m' : ℝ) * (M : ℝ) ^ (-(m' : ℝ)))) *
              (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) := by ring
        _ ≤ (K₂ * (2 / 3 : ℝ) ^ m') * (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm'_pow hK₂_pos.le)
              (by positivity)
        _ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) :=
            mul_le_mul_of_nonneg_right hK₂_lt (by positivity)
    have hB_qm'_bound : ‖B ^ (q * m')‖ ≤ (M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ))) := by
      have htri : ‖B ^ (q * m')‖ ≤ ‖B ^ (q * m') - A₀ ^ q‖ + ‖A₀ ^ q‖ := by
        simpa [sub_add_cancel] using norm_add_le (B ^ (q * m') - A₀ ^ q) (A₀ ^ q)
      linarith [htri, hdiff_q, hqE_bound, hA₀_q_bound]
    have hT_pos : 1 ≤ q * m' := Nat.mul_pos (by omega) hm1'
    have hqm'_ne : ((q * m' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc openQuantumSpectralRadius M Ac χ (M ^ m)
        ≤ ‖B ^ (q * m')‖ ^ ((1 : ℝ) / ((q * m' : ℕ) : ℝ)) :=
          openQuantumSpectralRadius_le_norm_pow M Ac χ (M ^ m) hT_pos
      _ ≤ ((M : ℝ) ^ (-((q : ℝ) * β' * (m' : ℝ)))) ^ ((1 : ℝ) / ((q * m' : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) hB_qm'_bound (by positivity)
      _ = (M : ℝ) ^ (-β') := by
          rw [← Real.rpow_mul hMpos.le, Nat.cast_mul]
          congr 1; field_simp [hqm'_ne]
  rw [openQuantumLimsupRadius_def]
  exact limsup_le_of_forall_nonneg_of_eventually_le
    (fun m ↦ openQuantumSpectralRadius_nonneg M Ac χ (M ^ m)) hev

/-- The asymptotic FUP exponent is a lower bound on the open quantum spectral gap for any
`3 ≤ M` and admissible cutoff `χ`. -/
theorem asymptoticFUPExponent_le_openQuantumSpectralGap {M : ℕ} (hM : 3 ≤ M)
    (Ac : Finset (Fin M)) {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ) :
    ENNReal.ofReal (asymptoticFUPExponent M Ac) ≤ openQuantumSpectralGap M Ac χ := by
  rw [openQuantumSpectralGap_def]
  split_ifs with hρ0
  · exact le_top
  · set ρ : ℝ := openQuantumLimsupRadius M Ac χ
    have hρ_pos : 0 < ρ := lt_of_le_of_ne (openQuantumLimsupRadius_nonneg M Ac χ) (Ne.symm hρ0)
    have hρ_le1 : ρ ≤ 1 := openQuantumLimsupRadius_le_one (by omega) Ac hχ.abs_le_one
    have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hMgt1
    set γ : ℝ := -Real.log ρ / Real.log (M : ℝ)
    have hγ0 : 0 ≤ γ := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hρ_pos.le hρ_le1)) hlogM.le
    rw [max_eq_right hγ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ_eq : ρ = (M : ℝ) ^ (-γ) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < M),
        show Real.log (M : ℝ) * (-γ) = Real.log ρ by simp only [γ]; field_simp [hlogM.ne'],
        Real.exp_log hρ_pos]
    rw [asymptoticFUPExponent_def]
    refine csSup_le ⟨0, le_rfl, 1, zero_lt_one,
      fun k ↦ by simpa using discreteCantorNorm_le_one (by omega) Ac k⟩ fun β ⟨hβ, hC⟩ ↦ ?_
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · exact hγ0
    · by_contra hγ_lt
      push Not at hγ_lt
      set β' : ℝ := (max 0 γ + β) / 2
      have hβ'_pos : 0 < β' := by dsimp only [β']; linarith [le_max_left 0 γ, le_max_right 0 γ]
      have hβ'_lt : β' < β := by dsimp only [β']; linarith [le_max_left 0 γ, max_lt hβ_pos hγ_lt]
      have hγ_lt_β' : γ < β' := by dsimp only [β']; linarith [le_max_right 0 γ, hγ_lt]
      have hle := openQuantumLimsupRadius_le_of_asymptotic_bound hM Ac hχ hβ_pos hC hβ'_pos hβ'_lt
      rw [show openQuantumLimsupRadius M Ac χ = ρ from rfl, hρ_eq] at hle
      have hexp := (Real.rpow_le_rpow_left_iff hMgt1).mp hle
      linarith

/-- For a nonempty alphabet `Ac` and `3 ≤ M`, the sharp FUP exponent is a lower bound on the open
quantum spectral gap. -/
theorem sharpFUPExponent_le_openQuantumSpectralGap {M : ℕ} (hM : 3 ≤ M)
    {Ac : Finset (Fin M)} (hAc : Ac.Nonempty) {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ) :
    ENNReal.ofReal (sharpFUPExponent M Ac) ≤ openQuantumSpectralGap M Ac χ :=
  (ENNReal.ofReal_le_ofReal (sharpFUPExponent_le_asymptoticFUPExponent (by omega) hAc)).trans
    (asymptoticFUPExponent_le_openQuantumSpectralGap hM Ac hχ)

/-- **Dyatlov–Jin Spectral Gap for Open Quantum Baker's Maps**: for base `3 ≤ M` and proper
nontrivial alphabet `1 < Ac.card < M`, there exists `β > max 0 (1 / 2 - cantorDim M Ac.card)`
such that for every admissible cutoff `χ`, `openQuantumLimsupRadius M Ac χ ≤ M ^ (-β)` and
`ENNReal.ofReal β ≤ openQuantumSpectralGap M Ac χ`. -/
theorem dyatlov_jin_openQuantumSpectralGap {M : ℕ} {Ac : Finset (Fin M)} (hM : 3 ≤ M)
    (hA : 1 < Ac.card) (hAM : Ac.card < M) :
    ∃ β > max 0 (1 / 2 - cantorDim M Ac.card), ∀ {χ : ℝ → ℝ}, IsOpenQuantumCutoff χ →
      openQuantumLimsupRadius M Ac χ ≤ (M : ℝ) ^ (-β) ∧
        ENNReal.ofReal β ≤ openQuantumSpectralGap M Ac χ := by
  obtain ⟨β₀, hβ₀_gt, hC⟩ := dyatlov_jin_discrete_cantor_fup hM hA hAM
  set δ₀ : ℝ := max 0 (1 / 2 - cantorDim M Ac.card)
  set β : ℝ := (δ₀ + β₀) / 2
  have hδ₀0 : 0 ≤ δ₀ := le_max_left 0 _
  have hβ_gt_δ₀ : δ₀ < β := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := hδ₀0.trans_lt hβ_gt_δ₀
  have hβ_lt_β₀ : β < β₀ := by dsimp only [β]; linarith
  have hβ₀_pos : 0 < β₀ := hβ_pos.trans hβ_lt_β₀
  refine ⟨β, hβ_gt_δ₀, fun {χ} hχ ↦ ?_⟩
  refine ⟨openQuantumLimsupRadius_le_of_asymptotic_bound hM Ac hχ hβ₀_pos hC hβ_pos hβ_lt_β₀, ?_⟩
  have hAc_ne : Ac.Nonempty := Finset.card_pos.mp (by omega)
  have hle_asymp : β ≤ asymptoticFUPExponent M Ac :=
    hβ_lt_β₀.le.trans (le_asymptoticFUPExponent_of_exists_const (by omega) hAc_ne hβ₀_pos.le hC)
  exact (ENNReal.ofReal_le_ofReal hle_asymp).trans
    (asymptoticFUPExponent_le_openQuantumSpectralGap hM Ac hχ)

end SpectralGapTheorems

/-! ### Boundary and Intended-Domain Witnesses -/

section Witnesses

/-- Degenerate empty-alphabet boundary: `openQuantumSpectralGap M ∅ χ = ⊤` for all `1 ≤ M`. -/
theorem openQuantumSpectralGap_empty_eq_top {M : ℕ} (hM : 1 ≤ M) (χ : ℝ → ℝ) :
    openQuantumSpectralGap M ∅ χ = ⊤ := by
  have hrad : ∀ m : ℕ, openQuantumSpectralRadius M ∅ χ (M ^ m) = 0 := fun m ↦ by
    have hB0 : openQuantumBaker M ∅ χ (M ^ m) = 0 := by
      have hD0 : openQuantumBlock M ∅ χ (M ^ m) = 0 := by
        ext i j; simp [openQuantumBlock_apply]
      rw [openQuantumBaker_def, hD0, Matrix.mul_zero]
    have hne_pos : (spectrum ℂ (0 : Matrix (Fin (M * M ^ m)) (Fin (M * M ^ m)) ℂ)).Nonempty := by
      refine ⟨0, ?_⟩
      rw [spectrum.mem_iff, map_zero, sub_zero]
      rintro ⟨u, hu⟩
      have h01 : (0 : Matrix (Fin (M * M ^ m)) (Fin (M * M ^ m)) ℂ) = 1 := by
        simpa [hu] using u.mul_inv
      have hentry := congrFun (congrFun h01 ⟨0, Nat.mul_pos hM (pow_pos hM m)⟩)
        ⟨0, Nat.mul_pos hM (pow_pos hM m)⟩
      simp at hentry
    rw [openQuantumSpectralRadius_def, hB0]
    simp only [hne_pos, ↓reduceIte]
    have hspec : ∀ r ∈ norm '' spectrum ℂ (0 : Matrix (Fin (M * M ^ m)) (Fin (M * M ^ m)) ℂ),
        r = 0 := fun r ⟨μ, hμ, hr⟩ ↦ by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_zero] at hμ
      have hμ0 : μ = 0 := by
        by_contra hne0
        exact hμ ⟨⟨μ • 1, μ⁻¹ • 1,
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ hne0, one_smul, mul_one],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ hne0, one_smul, mul_one]⟩, rfl⟩
      rw [← hr, hμ0, norm_zero]
    exact le_antisymm (csSup_le (hne_pos.image norm) fun r hr ↦ (hspec r hr).le)
      (Real.sSup_nonneg fun r hr ↦ (hspec r hr).symm ▸ le_rfl)
  have hlim0 : openQuantumLimsupRadius M ∅ χ = 0 := by
    rw [openQuantumLimsupRadius_def]
    simp_rw [hrad]
    exact Filter.limsup_const 0
  simp [openQuantumSpectralGap_def, hlim0]

/-- Non-degenerate intended-domain witness for base `M = 10` and `Ac = {0, 1, 2}`: there exists
an admissible cutoff `χ` realizing the Dyatlov–Jin strict spectral-gap improvement. -/
theorem intended_domain_openQuantumSpectralGap_ten_three :
    ∃ (Ac : Finset (Fin 10)) (χ : ℝ → ℝ), Ac.card = 3 ∧ IsOpenQuantumCutoff χ ∧
      max 0 (1 / 2 - cantorDim 10 Ac.card) < asymptoticFUPExponent 10 Ac ∧
      ENNReal.ofReal (asymptoticFUPExponent 10 Ac) ≤ openQuantumSpectralGap 10 Ac χ := by
  obtain ⟨χ, hχ, _, _⟩ := exists_isOpenQuantumCutoff
  let Ac : Finset (Fin 10) := {0, 1, 2}
  have hcard : Ac.card = 3 := by decide
  refine ⟨Ac, χ, hcard, hχ,
    max_lt_asymptoticFUPExponent (M := 10) (Ac := Ac) (by norm_num) (by rw [hcard]; norm_num)
      (by rw [hcard]; norm_num),
    asymptoticFUPExponent_le_openQuantumSpectralGap (by norm_num) Ac hχ⟩

end Witnesses

end Fourier
