module

public import PaperLib.Probability.RandomMatrixUniversality.KolmogorovBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Optimal Eigenvalue Rigidity from Kolmogorov--Smirnov Distance and Spectral Edge

Pure-proof under standard Lean axioms of **Clause 5** of the Erdős--Yau--Yin isotropic local
semicircle law:
1. Exact semicircle CDF deviation bound `abs_cdf_eigenvalue_sub_classical_le`.
2. Deterministic two-sided rigidity transfer `abs_eigenvalue_sub_classical_le` combining
   `semicircleKolmogorovDist`, the sharp spectral edge bound, and negation symmetry.
3. Clause 5 (`isAsymptoticallyDominated_eigenvalue_rigidity`):
   `λ_k(H_N) - γ_{N,k} ≺ N^(-2/3) * (semicircleSymmetricRank N k)^(-1/3)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory


section DeterministicRigidity

/-- Exact semicircle CDF deviation at the `k`-th ordered eigenvalue is bounded by the
Kolmogorov--Smirnov distance `semicircleKolmogorovDist A hA`. -/
theorem abs_cdf_eigenvalue_sub_classical_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (k : Fin N) :
    |cdf (semicircleReal 0 1) (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) -
      cdf (semicircleReal 0 1) (semicircleClassicalLocation N k)| ≤
      semicircleKolmogorovDist A hA := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let k' : Fin (Fintype.card (Fin N)) := k.cast (Fintype.card_fin N).symm
  let lam : ℝ := hA.eigenvalues₀ k'
  have hcl : cdf (semicircleReal 0 1) (semicircleClassicalLocation N k) =
      (((N : ℝ) - k.val - 1 / 2) / N) := by
    rw [semicircleClassicalLocation_def]
    have hmem : (((N : ℝ) - k.val - 1 / 2) / N) ∈ Set.Ioo (0 : ℝ) 1 := by
      have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      exact ⟨div_pos (by linarith) hN_pos,
        (div_lt_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩
    exact cdf_semicircleQuantile hmem
  have hcdf_eq (x : ℝ) : cdf (A.spectralMeasure hA : Measure ℝ) x =
      ((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
        hA.eigenvalues₀ j ≤ x).card : ℝ) / N := by
    rw [cdf_eq_real, hA.spectralMeasure_real_Iic]; congr 1; exact_mod_cast Fintype.card_fin N
  -- Lower bound: `cdf_sc lam ≥ cdf_sc γ - K_d`
  have hlo : cdf (semicircleReal 0 1) (semicircleClassicalLocation N k) -
      semicircleKolmogorovDist A hA ≤ cdf (semicircleReal 0 1) lam := by
    have hsub : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ k.val ≤ j.val) ⊆
        (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ lam) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, hA.eigenvalues₀_antitone (show k' ≤ j from hj.2)⟩
    have hcard_lt : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ j.val < k.val).card =
        k.val := by
      calc (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ j.val < k.val).card
          = (Finset.univ : Finset (Fin k.val)).card :=
            Finset.card_bij
              (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k.val))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun m _ ↦ ⟨⟨m.val, by rw [Fintype.card_fin]; omega⟩, by simp [m.isLt], Fin.ext rfl⟩)
        _ = k.val := by simp
    have hcompl : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ k.val ≤ j.val).card +
        k.val = N := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin (Fintype.card (Fin N)) ↦ k.val ≤ j.val)
      simp only [not_le, Finset.card_univ, Fintype.card_fin] at h
      omega
    have hcard_ge : ((N : ℝ) - k.val) ≤
        ((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
          hA.eigenvalues₀ j ≤ lam).card : ℝ) := by
      have h1 : N - k.val ≤ (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
          hA.eigenvalues₀ j ≤ lam).card := by
        have h2 := Finset.card_le_card hsub
        omega
      have hk_le : k.val ≤ N := k.isLt.le
      have h3 : ((N - k.val : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
            hA.eigenvalues₀ j ≤ lam).card : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hk_le] at h3
    have hcdfA : ((N : ℝ) - k.val) / N ≤ cdf (A.spectralMeasure hA : Measure ℝ) lam := by
      rw [hcdf_eq]
      exact div_le_div_of_nonneg_right hcard_ge hN_pos.le
    have hkd := abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist A hA lam
    have hcl_le : cdf (semicircleReal 0 1) (semicircleClassicalLocation N k) ≤
        ((N : ℝ) - k.val) / N := by
      rw [hcl]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith [(abs_le.mp hkd).2]
  -- Upper bound: `cdf_sc lam ≤ cdf_sc γ + K_d` via left-limit sequence `lam - (n + 1)⁻¹`
  have hhi : cdf (semicircleReal 0 1) lam ≤
      cdf (semicircleReal 0 1) (semicircleClassicalLocation N k) +
        semicircleKolmogorovDist A hA := by
    let x : ℕ → ℝ := fun n ↦ lam - ((n : ℝ) + 1)⁻¹
    have hx_tendsto : Tendsto x atTop (𝓝 lam) := by
      dsimp only [x]
      simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hcard_le_k : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
        j.val ≤ k.val).card = k.val + 1 := by
      calc (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ j.val ≤ k.val).card
          = (Finset.univ : Finset (Fin (k.val + 1))).card :=
            Finset.card_bij
              (fun j hj ↦
                (⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (k.val + 1)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun m _ ↦
                ⟨⟨m.val, by rw [Fintype.card_fin]; omega⟩, by simp; omega, Fin.ext rfl⟩)
        _ = k.val + 1 := by simp
    have hcompl : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ k.val < j.val).card +
        (k.val + 1) = N := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin (Fintype.card (Fin N)) ↦ k.val < j.val)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h
      omega
    have hseq : ∀ n : ℕ, cdf (semicircleReal 0 1) (x n) ≤
        cdf (semicircleReal 0 1) (semicircleClassicalLocation N k) +
          semicircleKolmogorovDist A hA := fun n ↦ by
      have hxn_lt : x n < lam := by
        dsimp only [x]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hsub : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
            hA.eigenvalues₀ j ≤ x n) ⊆
          (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ k.val < j.val) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra hle; push Not at hle
        have hanti := hA.eigenvalues₀_antitone (show j ≤ k' from hle)
        linarith [hj.2]
      have hcard_le : ((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
            hA.eigenvalues₀ j ≤ x n).card : ℝ) ≤ (N : ℝ) - k.val - 1 := by
        have h1 : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
            hA.eigenvalues₀ j ≤ x n).card ≤ N - (k.val + 1) := by
          have h2 := Finset.card_le_card hsub
          omega
        have h3 : ((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
            hA.eigenvalues₀ j ≤ x n).card : ℝ) ≤ ((N - (k.val + 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        have hk1 : k.val + 1 ≤ N := k.isLt
        rw [Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one] at h3
        linarith
      have hcdfA : cdf (A.spectralMeasure hA : Measure ℝ) (x n) ≤
          ((N : ℝ) - k.val - 1) / N := by
        rw [hcdf_eq]
        exact div_le_div_of_nonneg_right hcard_le hN_pos.le
      have hkd := abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist A hA (x n)
      have hle_cl : ((N : ℝ) - k.val - 1) / N ≤
          cdf (semicircleReal 0 1) (semicircleClassicalLocation N k) := by
        rw [hcl]
        exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      linarith [(abs_le.mp hkd).1]
    exact le_of_tendsto ((hasDerivAt_cdf_semicircleReal_zero_one lam).continuousAt.tendsto.comp
      hx_tendsto) (Eventually.of_forall hseq)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma integral_sqrt_two_sub (a b : ℝ) :
    ∫ s in a..b, Real.sqrt (2 - s) =
      (2 / 3 : ℝ) * ((2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2)) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.sqrt (2 - s)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(2 / 3 : ℝ) * (2 - t) ^ ((3 : ℝ) / 2)) (Real.sqrt (2 - s)) s := by
    intro s _
    have h1 := ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).rpow_const (p := (3 : ℝ) / 2)
      (Or.inr (by norm_num))
    have h2 := h1.const_mul (-(2 / 3 : ℝ))
    refine h2.congr_deriv ?_
    rw [Real.sqrt_eq_rpow]
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma cdf_sub_ge_rpow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (1 / 7 : ℝ) * ((2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2)) ≤
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a := by
  have hftc : cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a =
      ∫ s in a..b, stdSemicircleDensity s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
      (continuous_stdSemicircleDensity.intervalIntegrable a b)).symm
  rw [hftc]
  have hmono : (Real.sqrt 2 / (2 * Real.pi)) * ∫ s in a..b, Real.sqrt (2 - s) ≤
      ∫ s in a..b, stdSemicircleDensity s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      ((Continuous.intervalIntegrable (by fun_prop) a b).const_mul _)
      (continuous_stdSemicircleDensity.intervalIntegrable a b) fun s hs ↦ ?_
    rw [stdSemicircleDensity_def, div_mul_eq_mul_div, ← Real.sqrt_mul zero_le_two,
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2])) (by positivity)
  rw [integral_sqrt_two_sub a b] at hmono
  have hconst : (1 / 7 : ℝ) ≤ Real.sqrt 2 / (3 * Real.pi) := by
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have hsq2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
      have : (1.41 : ℝ) ^ 2 ≤ 2 := by norm_num
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)).symm.trans_le (Real.sqrt_le_sqrt this)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos]
  have hdiff_nn : 0 ≤ (2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
  have hrew : Real.sqrt 2 / (2 * Real.pi) *
      ((2 / 3 : ℝ) * ((2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2))) =
      (Real.sqrt 2 / (3 * Real.pi)) *
        ((2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2)) := by
    have := Real.pi_ne_zero; field_simp
  rw [hrew] at hmono
  exact (mul_le_mul_of_nonneg_right hconst hdiff_nn).trans hmono

private lemma cdf_sub_le_rpow {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a ≤
      (2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2) := by
  have hftc : cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a =
      ∫ s in a..b, stdSemicircleDensity s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
      (continuous_stdSemicircleDensity.intervalIntegrable a b)).symm
  rw [hftc]
  have hmono : ∫ s in a..b, stdSemicircleDensity s ≤
      Real.pi⁻¹ * ∫ s in a..b, Real.sqrt (2 - s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      (continuous_stdSemicircleDensity.intervalIntegrable a b)
      ((Continuous.intervalIntegrable (by fun_prop) a b).const_mul _) fun s hs ↦ ?_
    rw [stdSemicircleDensity_def]
    have h4 : Real.sqrt (4 - s ^ 2) ≤ 2 * Real.sqrt (2 - s) := by
      have : 4 - s ^ 2 ≤ 2 ^ 2 * (2 - s) := by nlinarith [hs.1, hs.2]
      calc Real.sqrt (4 - s ^ 2) ≤ Real.sqrt (2 ^ 2 * (2 - s)) := Real.sqrt_le_sqrt this
        _ = 2 * Real.sqrt (2 - s) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have h1 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    have hrew : (2 * Real.pi)⁻¹ * (2 * Real.sqrt (2 - s)) = Real.pi⁻¹ * Real.sqrt (2 - s) := by
      have := Real.pi_ne_zero; field_simp
    rwa [hrew] at h1
  rw [integral_sqrt_two_sub a b] at hmono
  have hdiff_nn : 0 ≤ (2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
  have hconst : Real.pi⁻¹ * (2 / 3 : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  calc _ ≤ (Real.pi⁻¹ * (2 / 3 : ℝ)) * ((2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2)) := by
        linarith
    _ ≤ 1 * ((2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hconst hdiff_nn
    _ = _ := one_mul _

private lemma mul_sqrt_le_rpow_sub {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    (B - A) * Real.sqrt B ≤ B ^ ((3 : ℝ) / 2) - A ^ ((3 : ℝ) / 2) := by
  have hB : 0 ≤ B := hA.trans hAB
  have h32 (x : ℝ) (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Real.zero_rpow (by norm_num), zero_mul]
    · rw [Real.rpow_add hx_pos, Real.rpow_one]
  rw [h32 B hB, h32 A hA]
  have hsq : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hAB
  nlinarith

/-- Deterministic rigidity transfer on the upper half `k.val + 1 ≤ N - k.val`. -/
private lemma abs_eigenvalue_sub_classical_le_of_upper_half {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {K_d E_e : ℝ}
    (hKd_nn : 0 ≤ K_d) (hKd_le : K_d ≤ 1 / 8) (hEe_nn : 0 ≤ E_e)
    (hK : semicircleKolmogorovDist A hA ≤ K_d)
    (hedge : ∀ j : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ j| ≤ 2 + E_e)
    (k : Fin N) (hupper : k.val + 1 ≤ N - k.val) :
    |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
      (18 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) +
        E_e * (2 * (N : ℝ) * K_d) ^ ((1 : ℝ) / 3)) *
        (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let lam : ℝ := hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)
  let γ : ℝ := semicircleClassicalLocation N k
  let r : ℕ := semicircleSymmetricRank N k
  have hr_eq : r = k.val + 1 := by
    dsimp only [r]; rw [semicircleSymmetricRank_def]; exact min_eq_left hupper
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (one_le_semicircleSymmetricRank k)
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast one_le_semicircleSymmetricRank k
  have hr_leN : (r : ℝ) ≤ N := by exact_mod_cast semicircleSymmetricRank_le k
  have hγ_mem := semicircleClassicalLocation_mem_Ioo N k
  have hcdf_γ : cdf (semicircleReal 0 1) γ = 1 - ((r : ℝ) - 1 / 2) / N := by
    dsimp only [γ]
    rw [semicircleClassicalLocation_def]
    have hmem : (((N : ℝ) - k.val - 1 / 2) / N) ∈ Set.Ioo (0 : ℝ) 1 := by
      have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      exact ⟨div_pos (by linarith) hN_pos,
        (div_lt_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩
    rw [cdf_semicircleQuantile hmem, hr_eq]
    push_cast; field_simp [hN_pos.ne']; ring
  have hγ_ge0 : 0 ≤ γ := by
    have hhalf : (1 / 2 : ℝ) ≤ cdf (semicircleReal 0 1) γ := by
      rw [hcdf_γ]
      have h2r : 2 * (r : ℝ) - 1 ≤ N := by
        have hnat : 2 * (k.val + 1) ≤ N + 1 := by omega
        have hcast : ((2 * (k.val + 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [hr_eq]; push_cast at hcast ⊢; linarith
      have : ((r : ℝ) - 1 / 2) / N ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hN_pos zero_lt_two]; linarith
      linarith
    by_contra hlt; push Not at hlt
    have hst := strictMonoOn_cdf_semicircleReal_zero_one
      ⟨hγ_mem.1.le, hγ_mem.2.le⟩ ⟨by norm_num, by norm_num⟩ hlt
    rw [cdf_semicircleReal_zero_one_zero] at hst
    linarith
  have hcdf_diff : |cdf (semicircleReal 0 1) lam - cdf (semicircleReal 0 1) γ| ≤ K_d :=
    (abs_cdf_eigenvalue_sub_classical_le hA k).trans hK
  -- Bounds on `2 - γ` from `1 - F_sc(γ) = (r - 1/2) / N`
  have h1sub : 1 - cdf (semicircleReal 0 1) γ = ((r : ℝ) - 1 / 2) / N := by linarith [hcdf_γ]
  have hγ_hi : (2 - γ) ^ ((3 : ℝ) / 2) ≤ 7 * (r : ℝ) / N := by
    have h1 := cdf_sub_ge_rpow hγ_ge0 hγ_mem.2.le le_rfl
    rw [cdf_semicircleReal_zero_one_of_two_le le_rfl, sub_self,
      Real.zero_rpow (by norm_num), sub_zero, h1sub] at h1
    have h2 : ((r : ℝ) - 1 / 2) / N ≤ (r : ℝ) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have h3 : (1 / 7 : ℝ) * (2 - γ) ^ ((3 : ℝ) / 2) ≤ (r : ℝ) / N := h1.trans h2
    rw [mul_div_assoc]; linarith
  have hγ_lo : (r : ℝ) / (2 * N) ≤ (2 - γ) ^ ((3 : ℝ) / 2) := by
    have h1 := cdf_sub_le_rpow hγ_ge0 hγ_mem.2.le le_rfl
    rw [cdf_semicircleReal_zero_one_of_two_le le_rfl, sub_self,
      Real.zero_rpow (by norm_num), sub_zero, h1sub] at h1
    have h2 : (r : ℝ) / (2 * N) ≤ ((r : ℝ) - 1 / 2) / N := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
    exact h2.trans h1
  have hsqrt_γ : (1 / 2 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤
      Real.sqrt (2 - γ) := by
    have hrp := Real.rpow_le_rpow (by positivity) hγ_lo (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_mul (by linarith [hγ_mem.2]),
      show ((3 : ℝ) / 2) * ((1 : ℝ) / 3) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hrp
    have hlhs : ((r : ℝ) / (2 * N)) ^ ((1 : ℝ) / 3) =
        (2 : ℝ) ^ (-(1 : ℝ) / 3) * (r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [div_eq_mul_inv, mul_inv, Real.mul_rpow hr_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one 2,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_mul hN_pos.le]
      norm_num; ring
    rw [hlhs] at hrp
    have h2m : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2m (by positivity)) (by positivity)).trans hrp
  have hr_inv_pos : 0 < (r : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hr_pos _
  have hN13_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
  -- Helper: dividing by `Real.sqrt (2 - γ)` gives `* 2 * N^(1/3) * r^(-1/3)`
  have hdiv_sqrt (X : ℝ) (hX : 0 ≤ X) (hle : X * Real.sqrt (2 - γ) ≤ 7 * K_d) :
      X ≤ 14 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hmul : X * ((1 / 2 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 7 * K_d :=
      (mul_le_mul_of_nonneg_left hsqrt_γ hX).trans hle
    have hinv : ((r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3))⁻¹ =
        (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [mul_inv, ← Real.rpow_neg hr_pos.le, ← Real.rpow_neg hN_pos.le]
      norm_num; ring
    have hpos : 0 < (r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
    have hstep := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)
    have hcancel : X * ((1 / 2 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3)) *
        ((r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3))⁻¹ = X / 2 := by
      rw [show X * ((1 / 2 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3)) =
        (X / 2) * ((r : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3)) by ring,
        mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    rw [hcancel, hinv] at hstep
    linarith
  have hEe_nn_term : 0 ≤ E_e * (2 * (N : ℝ) * K_d) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
    positivity
  -- Split into three cases for `lam`
  by_cases hlam_hi : 2 < lam
  · -- Case 2: `2 < lam ≤ 2 + E_e`
    have hlam_le : lam ≤ 2 + E_e := (abs_le.mp (hedge _)).2
    have hcdf_lam : cdf (semicircleReal 0 1) lam = 1 :=
      cdf_semicircleReal_zero_one_of_two_le hlam_hi.le
    rw [hcdf_lam, h1sub, abs_of_pos (div_pos (by linarith) hN_pos)] at hcdf_diff
    have hr_le_2NK : (r : ℝ) ≤ 2 * (N : ℝ) * K_d := by
      have h1 : (r : ℝ) / (2 * N) ≤ ((r : ℝ) - 1 / 2) / N := by
        rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
      have h2 := h1.trans hcdf_diff
      rwa [div_le_iff₀ (by positivity), mul_comm K_d] at h2
    have h2subγ : 2 - γ ≤ 8 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hγ_mem.2]) _) hγ_hi
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
      rw [← Real.rpow_mul (by linarith [hγ_mem.2]),
        show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hrp
      have h7 : (7 : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 := by
        have h1 : (7 : ℝ) ^ (2 : ℝ) ≤ (4 : ℝ) ^ (3 : ℝ) := by norm_num
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h2
        norm_num at h2 ⊢; exact h2
      have hsplit : (7 * (r : ℝ) / N) ^ ((2 : ℝ) / 3) =
          (7 : ℝ) ^ ((2 : ℝ) / 3) * (r : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
            (r : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) hr_pos.le, ← Real.rpow_neg_one (N : ℝ),
          ← Real.rpow_mul hN_pos.le]
        have hr_eq' : (r : ℝ) ^ ((2 : ℝ) / 3) = (r : ℝ) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
          conv_rhs => arg 1; rw [← Real.rpow_one (r : ℝ)]
          rw [← Real.rpow_add hr_pos]; congr 1; norm_num
        rw [hr_eq']; norm_num; ring
      rw [hsplit] at hrp
      have hstep : (7 : ℝ) ^ ((2 : ℝ) / 3) * (r : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤
          8 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        calc (7 : ℝ) ^ ((2 : ℝ) / 3) * (r : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3)
            ≤ 4 * (2 * (N : ℝ) * K_d) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul h7 hr_le_2NK hr_pos.le (by norm_num)) (by positivity)
          _ = 8 * K_d * ((N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
          _ = 8 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) := by
              conv_lhs => rhs; arg 1; rw [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_add hN_pos]; congr 2; norm_num
      exact hrp.trans (mul_le_mul_of_nonneg_right hstep hr_inv_pos.le)
    have hlam2 : lam - 2 ≤ E_e * (2 * (N : ℝ) * K_d) ^ ((1 : ℝ) / 3) *
        (r : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h1 : (r : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * (N : ℝ) * K_d) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hr_pos.le hr_le_2NK (by norm_num)
      have hmul1 : (1 : ℝ) = (r : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_add hr_pos]; norm_num
      calc lam - 2 ≤ E_e := by linarith
        _ = E_e * ((r : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3)) := by rw [← hmul1, mul_one]
        _ ≤ E_e * ((2 * (N : ℝ) * K_d) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hr_inv_pos.le) hEe_nn
        _ = _ := by ring
    rw [abs_of_pos (by linarith [hγ_mem.2])]
    have hK_nn_term : 0 ≤ K_d * (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
    rw [add_mul]; linarith
  · push Not at hlam_hi
    by_cases hlam_lo : 0 ≤ lam
    · -- Case 1: `0 ≤ lam ≤ 2`
      let a : ℝ := min lam γ
      let b : ℝ := max lam γ
      have ha0 : 0 ≤ a := le_min hlam_lo hγ_ge0
      have hab : a ≤ b := min_le_max
      have hb2 : b ≤ 2 := max_le hlam_hi hγ_mem.2.le
      have hB_ge : 2 - γ ≤ 2 - a := by linarith [min_le_right lam γ]
      have hdiff_eq : (2 - a) - (2 - b) = |lam - γ| := by
        dsimp only [a, b]
        rcases le_total lam γ with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]; ring
      have hcdf_ab : cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a =
          |cdf (semicircleReal 0 1) lam - cdf (semicircleReal 0 1) γ| := by
        dsimp only [a, b]
        rcases le_total lam γ with h | h
        · rw [min_eq_left h, max_eq_right h,
            abs_of_nonpos (sub_nonpos.mpr (monotone_cdf _ h))]; ring
        · rw [min_eq_right h, max_eq_left h,
            abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ h))]
      have hstep : |lam - γ| * Real.sqrt (2 - γ) ≤ 7 * K_d := by
        calc |lam - γ| * Real.sqrt (2 - γ)
            ≤ ((2 - a) - (2 - b)) * Real.sqrt (2 - a) := by
              rw [hdiff_eq]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_ge) (abs_nonneg _)
          _ ≤ (2 - a) ^ ((3 : ℝ) / 2) - (2 - b) ^ ((3 : ℝ) / 2) :=
              mul_sqrt_le_rpow_sub (by linarith) (by linarith)
          _ ≤ 7 * (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a) := by
              linarith [cdf_sub_ge_rpow ha0 hab hb2]
          _ = 7 * |cdf (semicircleReal 0 1) lam - cdf (semicircleReal 0 1) γ| := by rw [hcdf_ab]
          _ ≤ 7 * K_d := mul_le_mul_of_nonneg_left hcdf_diff (by norm_num)
      have h14 := hdiv_sqrt |lam - γ| (abs_nonneg _) hstep
      have hK_nn_term : 0 ≤ K_d * (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
        positivity
      rw [add_mul]; linarith
    · -- Case 3: `lam < 0`
      push Not at hlam_lo
      -- Show `-1 ≤ lam` since `cdf_sc 0 - cdf_sc (-1) ≥ 1/4 > 1/8 ≥ K_d`
      have hdens_ge (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
          (1 / 4 : ℝ) ≤ stdSemicircleDensity s := by
        rw [stdSemicircleDensity_def]
        have h4s : 3 ≤ 4 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have hsq3 : (1.7 : ℝ) ≤ Real.sqrt 3 := by
          have : (1.7 : ℝ) ^ 2 ≤ 3 := by norm_num
          exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)).symm.trans_le (Real.sqrt_le_sqrt this)
        have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
        have hsq : (1.7 : ℝ) ≤ Real.sqrt (4 - s ^ 2) := hsq3.trans (Real.sqrt_le_sqrt h4s)
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hcdf_0 : cdf (semicircleReal 0 1) 0 - cdf (semicircleReal 0 1) lam ≤ K_d := by
        have hmono : cdf (semicircleReal 0 1) 0 ≤ cdf (semicircleReal 0 1) γ :=
          monotone_cdf _ hγ_ge0
        linarith [(abs_le.mp hcdf_diff).1]
      have hlam_ge_neg1 : -1 ≤ lam := by
        by_contra hlt; push Not at hlt
        have h1 : (1 / 4 : ℝ) ≤ cdf (semicircleReal 0 1) 0 - cdf (semicircleReal 0 1) (-1) := by
          rw [show cdf (semicircleReal 0 1) 0 - cdf (semicircleReal 0 1) (-1) =
            ∫ s in (-1 : ℝ)..0, stdSemicircleDensity s from
              (intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
                (continuous_stdSemicircleDensity.intervalIntegrable (-1) 0)).symm]
          have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
            (intervalIntegrable_const (μ := volume) (c := (1 / 4 : ℝ)))
            (continuous_stdSemicircleDensity.intervalIntegrable (-1) 0)
            fun s hs ↦ hdens_ge s hs
          simpa using h
        have hmono : cdf (semicircleReal 0 1) lam ≤ cdf (semicircleReal 0 1) (-1) :=
          monotone_cdf _ hlt.le
        linarith
      have hneg_lam : -lam ≤ 4 * K_d := by
        have h1 : (1 / 4 : ℝ) * (0 - lam) ≤
            cdf (semicircleReal 0 1) 0 - cdf (semicircleReal 0 1) lam := by
          rw [show cdf (semicircleReal 0 1) 0 - cdf (semicircleReal 0 1) lam =
            ∫ s in lam..0, stdSemicircleDensity s from
              (intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
                (continuous_stdSemicircleDensity.intervalIntegrable lam 0)).symm]
          have h := intervalIntegral.integral_mono_on hlam_lo.le
            (intervalIntegrable_const (μ := volume) (c := (1 / 4 : ℝ)))
            (continuous_stdSemicircleDensity.intervalIntegrable lam 0)
            fun s hs ↦ hdens_ge s ⟨hlam_ge_neg1.trans hs.1, hs.2⟩
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
          exact h
        linarith
      have hγ_le : γ ≤ 14 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
        refine hdiv_sqrt γ hγ_ge0 ?_
        have hcdf_γ0 : cdf (semicircleReal 0 1) γ - cdf (semicircleReal 0 1) 0 ≤ K_d := by
          have hmono : cdf (semicircleReal 0 1) lam ≤ cdf (semicircleReal 0 1) 0 :=
            monotone_cdf _ hlam_lo.le
          linarith [(abs_le.mp hcdf_diff).1]
        have hstep : γ * Real.sqrt (2 - γ) ≤ 7 * K_d := by
          calc γ * Real.sqrt (2 - γ)
              ≤ ((2 - 0) - (2 - γ)) * Real.sqrt (2 - 0) := by
                rw [show (2 : ℝ) - 0 - (2 - γ) = γ by ring]
                exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hγ_ge0
            _ ≤ (2 - 0) ^ ((3 : ℝ) / 2) - (2 - γ) ^ ((3 : ℝ) / 2) :=
                mul_sqrt_le_rpow_sub (by linarith [hγ_mem.2]) (by linarith)
            _ ≤ 7 * (cdf (semicircleReal 0 1) γ - cdf (semicircleReal 0 1) 0) := by
                linarith [cdf_sub_ge_rpow le_rfl hγ_ge0 hγ_mem.2.le]
            _ ≤ 7 * K_d := mul_le_mul_of_nonneg_left hcdf_γ0 (by norm_num)
        exact hstep
      have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
        have h1 : (r : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hr_pos.le hr_leN (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 hr_inv_pos.le
        rw [← Real.rpow_add hr_pos, show (1 : ℝ) / 3 + -(1 : ℝ) / 3 = 0 by norm_num,
          Real.rpow_zero] at h2
        exact h2
      have h4K : 4 * K_d ≤ 4 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) * (r : ℝ) ^ (-(1 : ℝ) / 3) := by
        have := mul_le_mul_of_nonneg_left hNr_ge1 (by positivity : 0 ≤ 4 * K_d)
        linarith
      rw [abs_of_neg (by linarith), add_mul]
      linarith

/-- **Full two-sided deterministic rigidity transfer**: for all `k : Fin N`, combining
`semicircleKolmogorovDist A hA ≤ K_d` (`K_d ≤ 1/8`) and `|λ_j(A)| ≤ 2 + E_e`. -/
theorem abs_eigenvalue_sub_classical_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {K_d E_e : ℝ}
    (hKd_nn : 0 ≤ K_d) (hKd_le : K_d ≤ 1 / 8) (hEe_nn : 0 ≤ E_e)
    (hK : semicircleKolmogorovDist A hA ≤ K_d)
    (hedge : ∀ j : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ j| ≤ 2 + E_e)
    (k : Fin N) :
    |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
      (18 * K_d * (N : ℝ) ^ ((1 : ℝ) / 3) +
        E_e * (2 * (N : ℝ) * K_d) ^ ((1 : ℝ) / 3)) *
        (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3) := by
  by_cases hupper : k.val + 1 ≤ N - k.val
  · exact abs_eigenvalue_sub_classical_le_of_upper_half hA hKd_nn hKd_le hEe_nn hK hedge k hupper
  · have hrev_upper : k.rev.val + 1 ≤ N - k.rev.val := by
      rw [Fin.val_rev]; have := k.isLt; omega
    have hK_neg : semicircleKolmogorovDist (-A) hA.neg ≤ K_d := by
      rwa [semicircleKolmogorovDist_neg]
    have hedge_neg : ∀ j : Fin (Fintype.card (Fin N)), |hA.neg.eigenvalues₀ j| ≤ 2 + E_e := by
      intro j
      rw [hA.eigenvalues₀_neg, abs_neg]
      exact hedge j.rev
    have hres := abs_eigenvalue_sub_classical_le_of_upper_half hA.neg hKd_nn hKd_le hEe_nn
      hK_neg hedge_neg k.rev hrev_upper
    rw [semicircleSymmetricRank_rev, semicircleClassicalLocation_rev] at hres
    have heig_eq : hA.neg.eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm) =
        -hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) := by
      rw [hA.eigenvalues₀_neg]
      congr 2
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_rev, Fintype.card_fin]
      have := k.isLt; omega
    rw [heig_eq, show -hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
      -semicircleClassicalLocation N k =
      -(hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k) by ring, abs_neg] at hres
    exact hres

end DeterministicRigidity

/-! ### Section 4: Clause 5 — Optimal eigenvalue rigidity -/

section OptimalRigidity

/-- **Clause 5 (Optimal eigenvalue rigidity)**:
`λ_k(H_N) - γ_{N,k} ≺ N^(-2/3) * (semicircleSymmetricRank N k)^(-1/3)` uniformly over all
`k : Fin N`. -/
theorem isAsymptoticallyDominated_eigenvalue_rigidity
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ) :
    IsAsymptoticallyDominated P (fun N ↦ (Set.univ : Set (Fin N)))
      (fun N k ω ↦ ((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k)
      (fun N k _ ↦
        (N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  let δ : ℝ := min (ε / 4) (1 / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_N0_kolmogorov_bound hW hmom hδ (show 0 < D + 1 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_N0_spectral_edge_bound hW hmom hδ (show 0 < D + 1 by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_mul_rpow_neg_le (C := 20) (a := ε / 2) (b := 1)
    (by positivity) zero_lt_one
  refine ⟨max 16 (max (max N₁ N₂) N₃), fun N hN k _ ↦ ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN₁_le : N₁ ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN₂_le : N₂ ≤ N :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN₃_le : N₃ ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge16 : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  let S_kd : Set (Ω N) := {ω | (N : ℝ) ^ (-1 + δ) <
    @semicircleKolmogorovDist N ⟨by omega⟩ (H N ω) ((hW N hN1).isHermitian ω)}
  let S_edge : Set (Ω N) := {ω | ∃ j : Fin (Fintype.card (Fin N)),
    2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) < |((hW N hN1).isHermitian ω).eigenvalues₀ j|}
  have hsub :
      {ω | (N : ℝ) ^ ε *
          ((N : ℝ) ^ (-(2 : ℝ) / 3) * (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) <
        ‖((hW N k.pos).isHermitian ω).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k‖} ⊆ S_kd ∪ S_edge := by
    intro ω hω
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    have hK : @semicircleKolmogorovDist N ⟨by omega⟩ (H N ω) ((hW N hN1).isHermitian ω) ≤
        (N : ℝ) ^ (-1 + δ) := by
      by_contra hlt; push Not at hlt; exact hgood.1 hlt
    have hedge : ∀ j : Fin (Fintype.card (Fin N)),
        |((hW N hN1).isHermitian ω).eigenvalues₀ j| ≤ 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) := by
      intro j; by_contra hlt; push Not at hlt; exact hgood.2 ⟨j, hlt⟩
    have hKd_le : (N : ℝ) ^ (-1 + δ) ≤ 1 / 8 := by
      have h1 : (N : ℝ) ^ (-1 + δ) ≤ (N : ℝ) ^ (-(7 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [min_le_right (ε / 4) (1 / 8 : ℝ)])
      have h2 : (N : ℝ) ^ (-(7 : ℝ) / 8) ≤ (16 : ℝ) ^ (-(7 : ℝ) / 8) := by
        rw [show -(7 : ℝ) / 8 = -((7 : ℝ) / 8) by ring, Real.rpow_neg hN_pos.le,
          Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) hN_ge16 (by norm_num))
      have h3 : (16 : ℝ) ^ (-(7 : ℝ) / 8) ≤ 1 / 8 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
          show (4 : ℝ) * (-(7 : ℝ) / 8) = -(7 : ℝ) / 2 by norm_num,
          show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h1.trans (h2.trans h3)
    have hdet := @abs_eigenvalue_sub_classical_le N ⟨by omega⟩ (H N ω) ((hW N hN1).isHermitian ω)
      (K_d := (N : ℝ) ^ (-1 + δ)) (E_e := (N : ℝ) ^ (-(2 : ℝ) / 3 + δ))
      (by positivity) hKd_le (by positivity) hK hedge k
    have ht1 : 18 * (N : ℝ) ^ (-1 + δ) * (N : ℝ) ^ ((1 : ℝ) / 3) =
        18 * (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) := by
      rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    have ht2 : (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) *
        (2 * (N : ℝ) * (N : ℝ) ^ (-1 + δ)) ^ ((1 : ℝ) / 3) ≤
        2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 2 * δ) := by
      have hprod : 2 * (N : ℝ) * (N : ℝ) ^ (-1 + δ) = 2 * (N : ℝ) ^ δ := by
        rw [mul_assoc]
        conv_lhs => rhs; arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 2; ring
      rw [hprod, Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hN_pos.le]
      have h2le : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
      have hpow_le : (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) * (N : ℝ) ^ (δ * ((1 : ℝ) / 3)) ≤
          (N : ℝ) ^ (-(2 : ℝ) / 3 + 2 * δ) := by
        rw [← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (δ * (1 / 3)))
          = (2 : ℝ) ^ ((1 : ℝ) / 3) *
              ((N : ℝ) ^ (-(2 : ℝ) / 3 + δ) * (N : ℝ) ^ (δ * (1 / 3))) := by ring
        _ ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 2 * δ) :=
            mul_le_mul h2le hpow_le (by positivity) zero_le_two
    have h20 : (20 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := by
      have h := hN₃ N hN₃_le
      rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _), one_mul] at h
      exact h
    have hsum_le :
        18 * (N : ℝ) ^ (-1 + δ) * (N : ℝ) ^ ((1 : ℝ) / 3) +
          (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) * (2 * (N : ℝ) * (N : ℝ) ^ (-1 + δ)) ^ ((1 : ℝ) / 3) ≤
          (N : ℝ) ^ ε * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      have h12 : (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + 2 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      have htot : 18 * (N : ℝ) ^ (-1 + δ) * (N : ℝ) ^ ((1 : ℝ) / 3) +
          (N : ℝ) ^ (-(2 : ℝ) / 3 + δ) * (2 * (N : ℝ) * (N : ℝ) ^ (-1 + δ)) ^ ((1 : ℝ) / 3) ≤
          20 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 2 * δ) := by linarith
      calc _ ≤ 20 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 2 * δ) := htot
        _ ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 2 * δ) :=
            mul_le_mul_of_nonneg_right h20 (by positivity)
        _ = (N : ℝ) ^ (-(2 : ℝ) / 3 + (2 * δ + ε / 2)) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [min_le_left (ε / 4) (1 / 8 : ℝ)])
        _ = (N : ℝ) ^ ε * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hfinal := hdet.trans (mul_le_mul_of_nonneg_right hsum_le (by positivity))
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [mul_assoc] at hfinal
    linarith
  have hcomb : (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    rw [show (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) = 2 * (N : ℝ) ^ (-(D + 1)) by ring,
      show -(D + 1) = -1 + -D by ring, Real.rpow_add hN_pos, ← mul_assoc]
    have h2 : 2 * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hN_pos, one_mul]; linarith
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (by rw [one_mul])
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add (hN₁ N hN₁_le hN1) (hN₂ N hN₂_le hN1)).trans hcomb)

end OptimalRigidity

end ProbabilityTheory
