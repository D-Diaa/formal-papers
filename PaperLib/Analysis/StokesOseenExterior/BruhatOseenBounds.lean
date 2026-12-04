module

public import PaperLib.Analysis.StokesOseenExterior.BruhatOseenPDE

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle

/-!
# A Priori $L^q$, Local Ball, and Mixed Bochner--Sobolev Bounds for Annular Oseen Solutions

This module establishes sharp $L^q$, velocity-gradient interpolation, local ball $L^q$, and mixed
Bochner--Sobolev a priori estimates with constants depending only on $q$ (and $R$ for local
pressure bounds) for the exact annular Oseen solutions constructed in
`PaperLib.Analysis.StokesOseenExterior.BruhatOseenSolver`.
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Filter Topology PaperLib.Analysis.StokesOseenExterior
open scoped ENNReal NNReal FourierTransform SchwartzMap LineDeriv

/-! ### Annular A Priori $L^q$, Local Ball, and Mixed Bochner--Sobolev Bounds -/

section AnnularAPrioriBounds

private lemma torusSpaceMultiplierOp_torusTrigEval_fourierInv (T : ℝ) [Fact (0 < T)]
    (m : ℤ → Euclid3 → ℂ) (F : Finset ℤ) (φ θ : ℤ → 𝓢(Euclid3, ℂ))
    (hrel : ∀ k ∈ F, ∀ ξ : Euclid3, θ k ξ = m k ξ * φ k ξ)
    (p : AddCircle T × Euclid3) :
    torusSpaceMultiplierOp T m (torusTrigEval T F (fun k ↦ 𝓕⁻ (φ k))) p =
      torusTrigEval T F (fun k ↦ 𝓕⁻ (θ k)) p := by
  rw [torusSpaceMultiplierOp_torusTrigEval, torusTrigEval_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  have hfour (ξ : Euclid3) :
      𝓕 ((𝓕⁻ (φ k) : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ) ξ = φ k ξ := by
    rw [← SchwartzMap.fourier_coe (𝓕⁻ (φ k)), FourierTransform.fourier_fourierInv_eq (φ k)]
  have hinv : (∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * θ k ξ) =
      (𝓕⁻ (θ k) : 𝓢(Euclid3, ℂ)) p.2 := by
    rw [SchwartzMap.fourierInv_coe (θ k), Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, real_inner_comm p.2 ξ]
  rw [← hinv]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [hfour ξ, hrel k hk ξ]

private lemma norm_spaceTimeOseenDispersion_lower_bound {s om lam η : ℝ}
    (ha : s + om * η ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ ξ : Euclid3, c ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ := by
  set a : ℝ := s + om * η
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  set R : ℝ := |a| / (2 * (|lam| + 1))
  have hR_pos : 0 < R := by positivity
  refine ⟨min (R ^ 2) (|a| / 2), lt_min (by positivity) (by positivity), fun ξ ↦ ?_⟩
  by_cases hξ : R ≤ ‖ξ‖
  · refine (min_le_left _ _).trans ?_
    calc R ^ 2 ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith) hξ
      _ ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
          norm_spaceTimeOseenDispersion_ge_norm_sq s om lam η ξ
  · push Not at hξ
    refine (min_le_right _ _).trans ?_
    have hlam_xi : |lam * ξ 0| ≤ |a| / 2 := by
      rw [abs_mul]
      calc |lam| * |ξ 0| ≤ |lam| * ‖ξ‖ :=
            mul_le_mul_of_nonneg_left
              (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0) (abs_nonneg _)
        _ ≤ |lam| * R := mul_le_mul_of_nonneg_left hξ.le (abs_nonneg _)
        _ = (|lam| / (|lam| + 1)) * (|a| / 2) := by dsimp [R]; field_simp
        _ ≤ 1 * (|a| / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = |a| / 2 := one_mul _
    have him : |a| / 2 ≤ |a - lam * ξ 0| := by
      have htri : |a| ≤ |a - lam * ξ 0| + |lam * ξ 0| := by
        simpa using abs_add_le (a - lam * ξ 0) (lam * ξ 0)
      linarith
    exact him.trans (norm_spaceTimeOseenDispersion_ge_abs_im s om lam η ξ)

private lemma continuous_spaceTimeOseenDispersion_smul (s om lam η : ℝ) :
    Continuous (fun ξ : Euclid3 ↦
      spaceTimeOseenDispersion s om lam η ((2 * Real.pi) • ξ)) := by
  have hre : Continuous (fun ξ : Euclid3 ↦
      ((‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_norm.comp (continuous_const_smul (2 * Real.pi))).pow 2)
  have him : Continuous (fun ξ : Euclid3 ↦
      Complex.I * ((s + om * η - lam * (((2 * Real.pi) • ξ) 0) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_const_smul (2 * Real.pi))))))
  exact (hre.add him).congr fun ξ ↦ (spaceTimeOseenDispersion_def s om lam η _).symm

private lemma spaceTimeOseenDispersion_smul_ne_zero_of_notMem (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (k : ℤ) (ξ : Euclid3) :
    spaceTimeOseenDispersion s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ) ≠ 0 :=
  norm_ne_zero_iff.mp
    (norm_spaceTimeOseenDispersion_pos_of_add_ne_zero
      ((add_mul_ne_zero_of_notMem_lattice hs).2 k) ((2 * Real.pi) • ξ)).ne'

private lemma continuous_and_bdd_oseenM0 (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (k : ℤ) :
    Continuous (fun ξ : Euclid3 ↦
        oseenMultiplierM0 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierM0 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ)‖ ≤ M := by
  refine ⟨(continuous_const.div
      (continuous_spaceTimeOseenDispersion_smul s (2 * Real.pi / T) lam (k : ℝ))
      (spaceTimeOseenDispersion_smul_ne_zero_of_notMem T lam s hs k)).congr
    fun ξ ↦ (oseenMultiplierM0_def s (2 * Real.pi / T) lam (k : ℝ)
      ((2 * Real.pi) • ξ)).symm, ?_⟩
  obtain ⟨c, hc, hlow⟩ := norm_spaceTimeOseenDispersion_lower_bound (lam := lam)
    ((add_mul_ne_zero_of_notMem_lattice hs).2 k)
  refine ⟨|s| / c, fun ξ ↦ ?_⟩
  rw [oseenMultiplierM0_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg s) hc (hlow ((2 * Real.pi) • ξ))

private lemma continuous_and_bdd_oseenM1 (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (k : ℤ) :
    Continuous (fun ξ : Euclid3 ↦
        oseenMultiplierM1 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierM1 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ)‖ ≤ M := by
  refine ⟨(continuous_const.div
      (continuous_spaceTimeOseenDispersion_smul s (2 * Real.pi / T) lam (k : ℝ))
      (spaceTimeOseenDispersion_smul_ne_zero_of_notMem T lam s hs k)).congr
    fun ξ ↦ (oseenMultiplierM1_def s (2 * Real.pi / T) lam (k : ℝ)
      ((2 * Real.pi) • ξ)).symm, ?_⟩
  obtain ⟨c, hc, hlow⟩ := norm_spaceTimeOseenDispersion_lower_bound (lam := lam)
    ((add_mul_ne_zero_of_notMem_lattice hs).2 k)
  refine ⟨|2 * Real.pi / T * (k : ℝ)| / c, fun ξ ↦ ?_⟩
  rw [oseenMultiplierM1_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc (hlow ((2 * Real.pi) • ξ))

private lemma continuous_and_bdd_oseenM2 (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (k : ℤ) :
    Continuous (fun ξ : Euclid3 ↦
        oseenMultiplierM2 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierM2 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ)‖ ≤ M := by
  have hnum : Continuous (fun ξ : Euclid3 ↦
      -(Complex.I * Complex.ofReal (lam * (((2 * Real.pi) • ξ) 0)))) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_const_smul (2 * Real.pi)))))).neg
  refine ⟨(hnum.div (continuous_spaceTimeOseenDispersion_smul s (2 * Real.pi / T) lam (k : ℝ))
      (spaceTimeOseenDispersion_smul_ne_zero_of_notMem T lam s hs k)).congr
    fun ξ ↦ (oseenMultiplierM2_def s (2 * Real.pi / T) lam (k : ℝ)
      ((2 * Real.pi) • ξ)).symm, ?_⟩
  obtain ⟨c, hc, hlow⟩ := norm_spaceTimeOseenDispersion_lower_bound (lam := lam)
    ((add_mul_ne_zero_of_notMem_lattice hs).2 k)
  refine ⟨|lam| * (1 / c + 1), fun ξ ↦ ?_⟩
  set om : ℝ := 2 * Real.pi / T
  set η : Euclid3 := (2 * Real.pi) • ξ
  rw [oseenMultiplierM2_def, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hN_pos : 0 < ‖spaceTimeOseenDispersion s om lam (k : ℝ) η‖ :=
    lt_of_lt_of_le hc (hlow η)
  have hη0 : |η 0| ≤ ‖η‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le η 0
  by_cases hη : ‖η‖ ≤ 1
  · calc |lam| * |η 0| / ‖spaceTimeOseenDispersion s om lam (k : ℝ) η‖
        ≤ |lam| * 1 / c := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hη0.trans hη) (abs_nonneg _))
            hc (hlow η)
      _ ≤ |lam| * (1 / c + 1) := by
          rw [mul_one, mul_add, mul_one_div, mul_one]; linarith [abs_nonneg lam]
  · push Not at hη
    have hle_sq : |η 0| ≤ ‖spaceTimeOseenDispersion s om lam (k : ℝ) η‖ :=
      calc |η 0| ≤ ‖η‖ := hη0
        _ ≤ ‖η‖ ^ 2 := by nlinarith
        _ ≤ ‖spaceTimeOseenDispersion s om lam (k : ℝ) η‖ :=
            norm_spaceTimeOseenDispersion_ge_norm_sq s om lam (k : ℝ) η
    calc |lam| * |η 0| / ‖spaceTimeOseenDispersion s om lam (k : ℝ) η‖
        ≤ |lam| * ‖spaceTimeOseenDispersion s om lam (k : ℝ) η‖ /
            ‖spaceTimeOseenDispersion s om lam (k : ℝ) η‖ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle_sq (abs_nonneg _)) hN_pos.le
      _ = |lam| := mul_div_cancel_right₀ _ hN_pos.ne'
      _ ≤ |lam| * (1 / c + 1) := by
          have : 0 ≤ |lam| * (1 / c) := by positivity
          linarith

private lemma continuous_and_bdd_oseenHess (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (k : ℤ) (l r : Fin 3) :
    Continuous (fun ξ : Euclid3 ↦
        oseenMultiplierHess s (2 * Real.pi / T) lam (k : ℝ) l r ((2 * Real.pi) • ξ)) ∧
      ∃ M : ℝ, ∀ ξ : Euclid3,
        ‖oseenMultiplierHess s (2 * Real.pi / T) lam (k : ℝ) l r
          ((2 * Real.pi) • ξ)‖ ≤ M := by
  have hnum : Continuous (fun ξ : Euclid3 ↦
      -Complex.ofReal ((((2 * Real.pi) • ξ) l) * (((2 * Real.pi) • ξ) r))) :=
    (Complex.continuous_ofReal.comp
      (((PiLp.continuous_apply 2 _ l).comp (continuous_const_smul (2 * Real.pi))).mul
        ((PiLp.continuous_apply 2 _ r).comp (continuous_const_smul (2 * Real.pi))))).neg
  exact ⟨(hnum.div (continuous_spaceTimeOseenDispersion_smul s (2 * Real.pi / T) lam (k : ℝ))
      (spaceTimeOseenDispersion_smul_ne_zero_of_notMem T lam s hs k)).congr
      fun ξ ↦ (oseenMultiplierHess_def s (2 * Real.pi / T) lam (k : ℝ) l r
        ((2 * Real.pi) • ξ)).symm,
    ⟨1, fun ξ ↦ norm_oseenMultiplierHess_le s (2 * Real.pi / T) lam (k : ℝ) l r
      ((2 * Real.pi) • ξ)⟩⟩

private noncomputable def annularRieszTerm {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (j m : Fin 3) : 𝓢(Euclid3, ℂ) :=
  freqDeriv j (annularMul
    (fun ξ : Euclid3 ↦ -Complex.I * (ξ m : ℂ) / (2 * Real.pi * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))
    (contDiffOn_pressureSymbol m) (ψ k m) (hψ.1 k m) (hψ.2 k m))

private lemma annularRieszTerm_apply {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (j m : Fin 3) (ξ : Euclid3) :
    annularRieszTerm hψ k j m ξ = ((ξ j * ξ m / ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ k m ξ := by
  rw [annularRieszTerm, freqDeriv_apply, annularMul_apply]
  by_cases hξ : ξ = 0
  · subst hξ
    obtain ⟨r, hr, hz⟩ := hψ.2 k m
    have hz0 : ψ k m 0 = 0 := hz 0 (by simpa using hr)
    simp [hz0]
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
    push_cast
    field_simp [hpi, hnorm]
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma annularDpHat_eq_sum_riesz {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)}
    (hψ : IsAnnularSymbol ψ) (k : ℤ) (j : Fin 3) :
    annularDpHat hψ k j = ∑ m : Fin 3, annularRieszTerm hψ k j m := by
  ext ξ
  rw [annularDpHat_apply, sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ (annularRieszTerm_apply hψ k j m ξ).symm

/-- Slicewise-integrated Calderón--Zygmund $L^q$ bounds for the annular pressure gradient
$D\mathfrak{p}$ and Helmholtz-projected forcing $\mathbb{P} g$. -/
theorem annularOseen_riesz_bounds {q : ℝ} (hq : 1 < q) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
        {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ),
        lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
          9 * C_R *
            lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
        ∀ j : Fin 3,
          lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
            (1 + 3 * C_R) *
              lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  obtain ⟨C_R0, hCR0_nn, hCR0⟩ := exists_riesz_double_bound_schwartz (E := Euclid3) (F := ℂ) hq
  let C_R : ℝ := max C_R0 1
  have hCR_pos : 0 < C_R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_R, hCR_pos, fun T _ F ψ hψ ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hdp_coord (j : Fin 3) :
      lpNorm (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
        3 * C_R *
          lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    have hslice (t : AddCircle T) :
        eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x) j) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal (3 * C_R) *
            eLpNorm (fun x : Euclid3 ↦ annularOseenForcing T F ψ (t, x))
              (ENNReal.ofReal q) volume := by
      let Φ (m : Fin 3) : 𝓢(Euclid3, ℂ) :=
        ∑ k ∈ F, (fourier k t : ℂ) • annularRieszTerm hψ k j m
      let Ψ (m : Fin 3) : 𝓢(Euclid3, ℂ) :=
        ∑ k ∈ F, (fourier k t : ℂ) • ψ k m
      have hrel (m : Fin 3) (ξ : Euclid3) (_ : ξ ≠ 0) :
          Φ m ξ = ((inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) *
            inner ℝ ξ (EuclideanSpace.single m (1 : ℝ)) / ‖ξ‖ ^ 2 : ℝ) : ℂ) • Ψ m ξ := by
        simp only [Φ, Ψ, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
          EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [annularRieszTerm_apply]; ring_nf
      have hdp_eq : (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x) j) =
          ∑ m : Fin 3, fun x : Euclid3 ↦ (𝓕⁻ (Φ m) : 𝓢(Euclid3, ℂ)) x := by
        ext x
        rw [Finset.sum_apply]
        change ∑ k ∈ F, (fourier k t : ℂ) *
          (𝓕⁻ (annularDpHat hψ k j) : 𝓢(Euclid3, ℂ)) x = _
        have h1 (m : Fin 3) : (𝓕⁻ (Φ m) : 𝓢(Euclid3, ℂ)) x =
            ∑ k ∈ F, (fourier k t : ℂ) *
              (𝓕⁻ (annularRieszTerm hψ k j m) : 𝓢(Euclid3, ℂ)) x := by
          dsimp only [Φ]
          rw [FourierTransform.fourierInv_sum, sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [annularDpHat_eq_sum_riesz hψ k j, FourierTransform.fourierInv_sum, sum_apply,
          Finset.mul_sum]
      have hpsi_eq (m : Fin 3) : (fun x : Euclid3 ↦ (𝓕⁻ (Ψ m) : 𝓢(Euclid3, ℂ)) x) =
          fun x ↦ annularOseenForcing T F ψ (t, x) m := by
        ext x
        dsimp only [Ψ]
        rw [FourierTransform.fourierInv_sum, sum_apply]
        change ∑ k ∈ F, (𝓕⁻ ((fourier k t : ℂ) • ψ k m) : 𝓢(Euclid3, ℂ)) x =
          ∑ k ∈ F, (fourier k t : ℂ) * (𝓕⁻ (ψ k m) : 𝓢(Euclid3, ℂ)) x
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]
      have hterm (m : Fin 3) :
          eLpNorm (fun x : Euclid3 ↦ (𝓕⁻ (Φ m) : 𝓢(Euclid3, ℂ)) x)
            (ENNReal.ofReal q) volume ≤
            ENNReal.ofReal C_R *
              eLpNorm (fun x : Euclid3 ↦ annularOseenForcing T F ψ (t, x))
                (ENNReal.ofReal q) volume := by
        have hej : ‖(EuclideanSpace.single j (1 : ℝ) : Euclid3)‖ ≤ 1 := by
          rw [PiLp.norm_single]; norm_num
        have hem : ‖(EuclideanSpace.single m (1 : ℝ) : Euclid3)‖ ≤ 1 := by
          rw [PiLp.norm_single]; norm_num
        refine (hCR0 (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single m (1 : ℝ))
          (Φ m) (Ψ m) hej hem (hrel m)).trans ?_
        rw [hpsi_eq m]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) ?_
        exact eLpNorm_coord_le
          ((continuous_annularOseenForcing T F ψ).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable m
      rw [hdp_eq]
      calc eLpNorm (∑ m : Fin 3, fun x : Euclid3 ↦ (𝓕⁻ (Φ m) : 𝓢(Euclid3, ℂ)) x)
              (ENNReal.ofReal q) volume
          ≤ ∑ m : Fin 3,
              eLpNorm (fun x : Euclid3 ↦ (𝓕⁻ (Φ m) : 𝓢(Euclid3, ℂ)) x)
                (ENNReal.ofReal q) volume :=
            eLpNorm_sum_le hp1
        _ ≤ ∑ _m : Fin 3, ENNReal.ofReal C_R *
              eLpNorm (fun x : Euclid3 ↦ annularOseenForcing T F ψ (t, x))
                (ENNReal.ofReal q) volume :=
            Finset.sum_le_sum fun m _ ↦ hterm m
        _ = ENNReal.ofReal (3 * C_R) *
              eLpNorm (fun x : Euclid3 ↦ annularOseenForcing T F ψ (t, x))
                (ENNReal.ofReal q) volume := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
            norm_num
    have hprod := eLpNorm_prod_le_of_slice_le (@AddCircle.haarAddCircle T _) volume volume hq0
      ((PiLp.continuous_apply 2 _ j).comp
        (continuous_annularOseenDp T F hψ)).aestronglyMeasurable
      (continuous_annularOseenForcing T F ψ).aestronglyMeasurable
      (Eventually.of_forall hslice)
    have hfin : ENNReal.ofReal (3 * C_R) *
        eLpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (memLp_annularOseenForcing T hq.le F ψ).eLpNorm_lt_top.ne
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    calc (eLpNorm (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q)
            (torusSpaceMeasure T)).toReal
        ≤ (ENNReal.ofReal (3 * C_R) *
            eLpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q)
              (torusSpaceMeasure T)).toReal := ENNReal.toReal_mono hfin hprod
      _ = 3 * C_R * (eLpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨?_, fun j ↦ ?_⟩
  · have hcoord_mem (j : Fin 3) :
        MemLp (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
      memLp_torusTrigEval T F _ (ENNReal.ofReal q)
    calc lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T)
        ≤ ∑ j : Fin 3, lpNorm (fun z ↦ annularOseenDp T F hψ z j)
            (ENNReal.ofReal q) (torusSpaceMeasure T) :=
          lpNorm_toLp_le_sum hq.le hcoord_mem
      _ ≤ ∑ _j : Fin 3, 3 * C_R *
            lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
          Finset.sum_le_sum fun j _ ↦ hdp_coord j
      _ = 9 * C_R *
            lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hpg_eq : (fun z ↦ annularOseenPg T F hψ z j) =
        (fun z ↦ annularOseenForcing T F ψ z j) - (fun z ↦ annularOseenDp T F hψ z j) := by
      ext z
      change torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j - annularDpHat hψ k j)) z =
        torusTrigEval T F (fun k ↦ 𝓕⁻ (ψ k j)) z -
          torusTrigEval T F (fun k ↦ 𝓕⁻ (annularDpHat hψ k j)) z
      rw [torusTrigEval_def, torusTrigEval_def, torusTrigEval_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_eq_add_neg, FourierTransform.fourierInv_add, FourierTransform.fourierInv_neg,
        add_apply, neg_apply, ← sub_eq_add_neg, mul_sub]
    have h1 : MemLp (fun z ↦ annularOseenForcing T F ψ z j) (ENNReal.ofReal q)
        (torusSpaceMeasure T) := memLp_torusTrigEval T F _ (ENNReal.ofReal q)
    have h2 : MemLp (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q)
        (torusSpaceMeasure T) := memLp_torusTrigEval T F _ (ENNReal.ofReal q)
    have htri : lpNorm ((fun z ↦ annularOseenForcing T F ψ z j) -
          (fun z ↦ annularOseenDp T F hψ z j)) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
        lpNorm (fun z ↦ annularOseenForcing T F ψ z j) (ENNReal.ofReal q) (torusSpaceMeasure T) +
          lpNorm (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm]
      have hfin : eLpNorm (fun z ↦ annularOseenForcing T F ψ z j) (ENNReal.ofReal q)
            (torusSpaceMeasure T) +
          eLpNorm (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q)
            (torusSpaceMeasure T) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_lt_top.ne, h2.eLpNorm_lt_top.ne⟩
      calc (eLpNorm ((fun z ↦ annularOseenForcing T F ψ z j) -
                (fun z ↦ annularOseenDp T F hψ z j))
              (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal
          ≤ (eLpNorm (fun z ↦ annularOseenForcing T F ψ z j) (ENNReal.ofReal q)
                (torusSpaceMeasure T) +
              eLpNorm (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q)
                (torusSpaceMeasure T)).toReal :=
            ENNReal.toReal_mono hfin (eLpNorm_sub_le hp1)
        _ = (eLpNorm (fun z ↦ annularOseenForcing T F ψ z j) (ENNReal.ofReal q)
                (torusSpaceMeasure T)).toReal +
              (eLpNorm (fun z ↦ annularOseenDp T F hψ z j) (ENNReal.ofReal q)
                (torusSpaceMeasure T)).toReal :=
            ENNReal.toReal_add h1.eLpNorm_lt_top.ne h2.eLpNorm_lt_top.ne
    have hcoord_f : lpNorm (fun z ↦ annularOseenForcing T F ψ z j) (ENNReal.ofReal q)
        (torusSpaceMeasure T) ≤
        lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
      lpNorm_coord_le (memLp_annularOseenForcing T hq.le F ψ) j
    rw [hpg_eq]
    linarith [hdp_coord j]

/-- Maximal $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ a priori estimate for exact
annular Oseen solutions in terms of the multiplier bound $B$. -/
theorem annularOseen_maximal_lp_bound {q : ℝ} (hq : 1 < q) :
    ∃ C_max : ℝ, 0 < C_max ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam s B : ℝ),
        0 < lam → (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) →
        HasAllOseenTorusMultipliers T lam s q B →
        ∀ (F : Finset ℤ) {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ),
          |s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lam * lpNorm (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0)
              (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
              C_max * B *
                lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  obtain ⟨C_R, hCR_pos, hCR⟩ := annularOseen_riesz_bounds hq
  refine ⟨39 + 126 * C_R, by positivity, fun T _ lam s B hlam hs hmult F ψ hψ ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨hB1, hm0, hm1, hm2, hmH⟩ := hmult
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨hDp_le, hPg_le⟩ := hCR T F hψ
  set μ := torusSpaceMeasure T
  set G := lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) μ
  have hG0 : 0 ≤ G := lpNorm_nonneg
  have hm0_s := isTorusSpaceLpMultiplier_comp_smul hq0 h2pi_pos hm0
  have hm1_s := isTorusSpaceLpMultiplier_comp_smul hq0 h2pi_pos hm1
  have hm2_s := isTorusSpaceLpMultiplier_comp_smul hq0 h2pi_pos hm2
  have hmH_s (l r : Fin 3) := isTorusSpaceLpMultiplier_comp_smul hq0 h2pi_pos (hmH l r)
  have hM0_coord (j : Fin 3) :
      |s| * lpNorm (fun z ↦ annularOseenU T lam s hs F hψ z j) (ENNReal.ofReal q) μ ≤
        B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ := by
    let θ : ℤ → 𝓢(Euclid3, ℂ) :=
      fun k ↦ (Complex.I * (s : ℂ)) • annularUhat T lam s hs hψ k j
    have hrel (k : ℤ) (_ : k ∈ F) (ξ : Euclid3) :
        θ k ξ = oseenMultiplierM0 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ) *
          annularPgHat hψ k j ξ := by
      rw [oseenMultiplierM0_def]
      change (Complex.I * (s : ℂ)) * (annularUhat T lam s hs hψ k j ξ) = _
      rw [annularUhat_apply]; ring
    have hop : torusSpaceMultiplierOp T
          (fun k ξ ↦ oseenMultiplierM0 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ))
          (torusTrigEval T F (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))) =
        fun z ↦ (Complex.I * (s : ℂ)) • annularOseenU T lam s hs F hψ z j := by
      ext z
      rw [torusSpaceMultiplierOp_torusTrigEval_fourierInv T _ F _ θ hrel z, torusTrigEval_def]
      change ∑ k ∈ F, (fourier k z.1 : ℂ) * (𝓕⁻ (θ k) : 𝓢(Euclid3, ℂ)) z.2 =
        (Complex.I * (s : ℂ)) *
          ∑ k ∈ F, (fourier k z.1 : ℂ) *
            (𝓕⁻ (annularUhat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ)) z.2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [θ]
      rw [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]; ring
    have hbdd := hm0_s.memLp_and_lpNorm_le_torusTrigEval hq.le F
      (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))
      (fun k _ ↦ (continuous_and_bdd_oseenM0 T lam s hs k).1)
      (fun k _ ↦ (continuous_and_bdd_oseenM0 T lam s hs k).2)
    have hnorm_smul :
        lpNorm (fun z ↦ (Complex.I * (s : ℂ)) • annularOseenU T lam s hs F hψ z j)
          (ENNReal.ofReal q) μ =
        |s| * lpNorm (fun z ↦ annularOseenU T lam s hs F hψ z j) (ENNReal.ofReal q) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm,
        show (fun z ↦ (Complex.I * (s : ℂ)) • annularOseenU T lam s hs F hψ z j) =
          (Complex.I * (s : ℂ)) • (fun z ↦ annularOseenU T lam s hs F hψ z j) from rfl,
        eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
        coe_nnNorm]
      congr 1
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm_smul, ← hop]
    exact hbdd.2
  have hM1_coord (j : Fin 3) :
      lpNorm (torusTrigEval T F (fun k ↦
          𝓕⁻ ((Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) •
            annularUhat T lam s hs hψ k j))) (ENNReal.ofReal q) μ ≤
        B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ := by
    let θ : ℤ → 𝓢(Euclid3, ℂ) := fun k ↦
      (Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) • annularUhat T lam s hs hψ k j
    have hrel (k : ℤ) (_ : k ∈ F) (ξ : Euclid3) :
        θ k ξ = oseenMultiplierM1 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ) *
          annularPgHat hψ k j ξ := by
      rw [oseenMultiplierM1_def]
      change (Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) *
          annularUhat T lam s hs hψ k j ξ = _
      rw [annularUhat_apply]; ring
    have hop : torusSpaceMultiplierOp T
          (fun k ξ ↦ oseenMultiplierM1 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ))
          (torusTrigEval T F (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))) =
        torusTrigEval T F (fun k ↦ 𝓕⁻ (θ k)) :=
      funext (torusSpaceMultiplierOp_torusTrigEval_fourierInv T _ F _ θ hrel)
    have hbdd := hm1_s.memLp_and_lpNorm_le_torusTrigEval hq.le F
      (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))
      (fun k _ ↦ (continuous_and_bdd_oseenM1 T lam s hs k).1)
      (fun k _ ↦ (continuous_and_bdd_oseenM1 T lam s hs k).2)
    rw [← hop]; exact hbdd.2
  have hM2_coord (j : Fin 3) :
      lam * lpNorm (fun z ↦ annularOseenDu T lam s hs F hψ z (j, 0)) (ENNReal.ofReal q) μ ≤
        B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ := by
    let θ : ℤ → 𝓢(Euclid3, ℂ) :=
      fun k ↦ (-(lam : ℂ)) • annularDuHat T lam s hs hψ k j 0
    have hrel (k : ℤ) (_ : k ∈ F) (ξ : Euclid3) :
        θ k ξ = oseenMultiplierM2 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ) *
          annularPgHat hψ k j ξ := by
      rw [oseenMultiplierM2_def]
      change (-(lam : ℂ)) * freqDeriv 0 (annularUhat T lam s hs hψ k j) ξ = _
      rw [freqDeriv_apply, annularUhat_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring
    have hop : torusSpaceMultiplierOp T
          (fun k ξ ↦ oseenMultiplierM2 s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ))
          (torusTrigEval T F (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))) =
        fun z ↦ (-(lam : ℂ)) • annularOseenDu T lam s hs F hψ z (j, 0) := by
      ext z
      rw [torusSpaceMultiplierOp_torusTrigEval_fourierInv T _ F _ θ hrel z, torusTrigEval_def]
      change ∑ k ∈ F, (fourier k z.1 : ℂ) * (𝓕⁻ (θ k) : 𝓢(Euclid3, ℂ)) z.2 =
        (-(lam : ℂ)) * ∑ k ∈ F, (fourier k z.1 : ℂ) *
          (𝓕⁻ (annularDuHat T lam s hs hψ k j 0) : 𝓢(Euclid3, ℂ)) z.2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [θ]
      rw [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]; ring
    have hbdd := hm2_s.memLp_and_lpNorm_le_torusTrigEval hq.le F
      (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))
      (fun k _ ↦ (continuous_and_bdd_oseenM2 T lam s hs k).1)
      (fun k _ ↦ (continuous_and_bdd_oseenM2 T lam s hs k).2)
    have hnorm_smul :
        lpNorm (fun z ↦ (-(lam : ℂ)) • annularOseenDu T lam s hs F hψ z (j, 0))
          (ENNReal.ofReal q) μ =
        lam * lpNorm (fun z ↦ annularOseenDu T lam s hs F hψ z (j, 0))
          (ENNReal.ofReal q) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm,
        show (fun z ↦ (-(lam : ℂ)) • annularOseenDu T lam s hs F hψ z (j, 0)) =
          (-(lam : ℂ)) • (fun z ↦ annularOseenDu T lam s hs F hψ z (j, 0)) from rfl,
        eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
        coe_nnNorm]
      congr 1
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    rw [← hnorm_smul, ← hop]
    exact hbdd.2
  have hMH_coord (j l r : Fin 3) :
      lpNorm (fun z ↦ annularOseenD2u T lam s hs F hψ z (j, l, r)) (ENNReal.ofReal q) μ ≤
        B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ := by
    have hrel (k : ℤ) (_ : k ∈ F) (ξ : Euclid3) :
        annularD2uHat T lam s hs hψ k j l r ξ =
          oseenMultiplierHess s (2 * Real.pi / T) lam (k : ℝ) l r ((2 * Real.pi) • ξ) *
            annularPgHat hψ k j ξ := by
      change freqDeriv r (freqDeriv l (annularUhat T lam s hs hψ k j)) ξ = _
      rw [oseenMultiplierHess_def, freqDeriv_apply, freqDeriv_apply,
        annularUhat_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc (2 * ↑Real.pi * Complex.I * ↑(ξ r)) *
            ((2 * ↑Real.pi * Complex.I * ↑(ξ l)) *
              ((spaceTimeOseenDispersion s (2 * Real.pi / T) lam (k : ℝ)
                ((2 * Real.pi) • ξ))⁻¹ * annularPgHat hψ k j ξ))
          = (Complex.I ^ 2 * (2 * ↑Real.pi * ↑(ξ l)) * (2 * ↑Real.pi * ↑(ξ r))) *
              ((spaceTimeOseenDispersion s (2 * Real.pi / T) lam (k : ℝ)
                ((2 * Real.pi) • ξ))⁻¹ * annularPgHat hψ k j ξ) := by ring
        _ = -(2 * ↑Real.pi * ↑(ξ l) * (2 * ↑Real.pi * ↑(ξ r))) /
              spaceTimeOseenDispersion s (2 * Real.pi / T) lam (k : ℝ) ((2 * Real.pi) • ξ) *
              annularPgHat hψ k j ξ := by rw [hI2]; ring
    have hop : torusSpaceMultiplierOp T
          (fun k ξ ↦ oseenMultiplierHess s (2 * Real.pi / T) lam (k : ℝ) l r
            ((2 * Real.pi) • ξ))
          (torusTrigEval T F (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))) =
        fun z ↦ annularOseenD2u T lam s hs F hψ z (j, l, r) :=
      funext (torusSpaceMultiplierOp_torusTrigEval_fourierInv T _ F _ _ hrel)
    have hbdd := (hmH_s l r).memLp_and_lpNorm_le_torusTrigEval hq.le F
      (fun k ↦ 𝓕⁻ (annularPgHat hψ k j))
      (fun k _ ↦ (continuous_and_bdd_oseenHess T lam s hs k l r).1)
      (fun k _ ↦ (continuous_and_bdd_oseenHess T lam s hs k l r).2)
    rw [← hop]; exact hbdd.2
  have hU_tot : |s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q) μ ≤
      3 * (1 + 3 * C_R) * B * G := by
    calc |s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q) μ
        ≤ |s| * ∑ j : Fin 3,
            lpNorm (fun z ↦ annularOseenU T lam s hs F hψ z j) (ENNReal.ofReal q) μ :=
          mul_le_mul_of_nonneg_left
            (lpNorm_toLp_le_sum hq.le fun j ↦
              memLp_torusTrigEval T F _ (ENNReal.ofReal q)) (abs_nonneg s)
      _ = ∑ j : Fin 3,
            |s| * lpNorm (fun z ↦ annularOseenU T lam s hs F hψ z j) (ENNReal.ofReal q) μ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin 3,
            B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ :=
          Finset.sum_le_sum fun j _ ↦ hM0_coord j
      _ ≤ ∑ _j : Fin 3, B * ((1 + 3 * C_R) * G) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hPg_le j) hB0
      _ = 3 * (1 + 3 * C_R) * B * G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hWt_coord (j : Fin 3) :
      lpNorm (fun z ↦ annularOseenWt T lam s hs F hψ z j) (ENNReal.ofReal q) μ ≤
        2 * B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ := by
    let f0 : AddCircle T × Euclid3 → ℂ :=
      fun z ↦ (Complex.I * (s : ℂ)) * annularOseenU T lam s hs F hψ z j
    let f1 : AddCircle T × Euclid3 → ℂ :=
      torusTrigEval T F (fun k ↦
        𝓕⁻ ((Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) •
          annularUhat T lam s hs hψ k j))
    have hsplit : (fun z ↦ annularOseenWt T lam s hs F hψ z j) = f0 + f1 := by
      ext z
      dsimp only [f0, f1, Pi.add_apply]
      change ∑ k ∈ F, (fourier k z.1 : ℂ) *
          (𝓕⁻ ((Complex.I * ((s + 2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) •
            annularUhat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ)) z.2 =
        (Complex.I * (s : ℂ)) *
          (∑ k ∈ F, (fourier k z.1 : ℂ) *
            (𝓕⁻ (annularUhat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ)) z.2) +
        ∑ k ∈ F, (fourier k z.1 : ℂ) *
          (𝓕⁻ ((Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) •
            annularUhat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ)) z.2
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]
      push_cast; ring
    have hf0_mem : MemLp f0 (ENNReal.ofReal q) μ :=
      (memLp_torusTrigEval T F _ (ENNReal.ofReal q)).const_mul _
    have hf1_mem : MemLp f1 (ENNReal.ofReal q) μ :=
      memLp_torusTrigEval T F _ (ENNReal.ofReal q)
    have hf0_norm : lpNorm f0 (ENNReal.ofReal q) μ =
        |s| * lpNorm (fun z ↦ annularOseenU T lam s hs F hψ z j) (ENNReal.ofReal q) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm,
        show f0 = (Complex.I * (s : ℂ)) •
          (fun z ↦ annularOseenU T lam s hs F hψ z j) from rfl,
        eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
        coe_nnNorm]
      congr 1
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have htri : lpNorm (f0 + f1) (ENNReal.ofReal q) μ ≤
        lpNorm f0 (ENNReal.ofReal q) μ + lpNorm f1 (ENNReal.ofReal q) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm]
      have hfin : eLpNorm f0 (ENNReal.ofReal q) μ + eLpNorm f1 (ENNReal.ofReal q) μ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hf0_mem.eLpNorm_lt_top.ne, hf1_mem.eLpNorm_lt_top.ne⟩
      calc (eLpNorm (f0 + f1) (ENNReal.ofReal q) μ).toReal
          ≤ (eLpNorm f0 (ENNReal.ofReal q) μ + eLpNorm f1 (ENNReal.ofReal q) μ).toReal :=
            ENNReal.toReal_mono hfin (eLpNorm_add_le hp1)
        _ = (eLpNorm f0 (ENNReal.ofReal q) μ).toReal +
              (eLpNorm f1 (ENNReal.ofReal q) μ).toReal :=
            ENNReal.toReal_add hf0_mem.eLpNorm_lt_top.ne hf1_mem.eLpNorm_lt_top.ne
    rw [hsplit]
    linarith [htri, hf0_norm, hM0_coord j, hM1_coord j]
  have hWt_tot : lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q) μ ≤
      6 * (1 + 3 * C_R) * B * G := by
    calc lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q) μ
        ≤ ∑ j : Fin 3,
            lpNorm (fun z ↦ annularOseenWt T lam s hs F hψ z j) (ENNReal.ofReal q) μ :=
          lpNorm_toLp_le_sum hq.le fun j ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)
      _ ≤ ∑ j : Fin 3,
            2 * B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ :=
          Finset.sum_le_sum fun j _ ↦ hWt_coord j
      _ ≤ ∑ _j : Fin 3, 2 * B * ((1 + 3 * C_R) * G) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hPg_le j) (by positivity)
      _ = 6 * (1 + 3 * C_R) * B * G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hD2u_tot : lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) μ ≤
      27 * (1 + 3 * C_R) * B * G := by
    calc lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) μ
        ≤ ∑ p : Fin 3 × Fin 3 × Fin 3,
            lpNorm (fun z ↦ annularOseenD2u T lam s hs F hψ z p) (ENNReal.ofReal q) μ :=
          lpNorm_toLp_le_sum hq.le fun p ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)
      _ ≤ ∑ p : Fin 3 × Fin 3 × Fin 3,
            B * lpNorm (fun z ↦ annularOseenPg T F hψ z p.1) (ENNReal.ofReal q) μ :=
          Finset.sum_le_sum fun p _ ↦ hMH_coord p.1 p.2.1 p.2.2
      _ ≤ ∑ _p : Fin 3 × Fin 3 × Fin 3, B * ((1 + 3 * C_R) * G) :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hPg_le p.1) hB0
      _ = 27 * (1 + 3 * C_R) * B * G := by
          rw [Finset.sum_const, Finset.card_univ]
          have hcard : Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 := by decide
          rw [hcard, nsmul_eq_mul]; ring
  have hDrift_tot : lam * lpNorm (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0)
        (ENNReal.ofReal q) μ ≤ 3 * (1 + 3 * C_R) * B * G := by
    have hgrad_eq : (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0) =
        fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦ annularOseenDu T lam s hs F hψ z (j, 0) := rfl
    rw [hgrad_eq]
    calc lam * lpNorm (fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦
              annularOseenDu T lam s hs F hψ z (j, 0)) (ENNReal.ofReal q) μ
        ≤ lam * ∑ j : Fin 3,
            lpNorm (fun z ↦ annularOseenDu T lam s hs F hψ z (j, 0)) (ENNReal.ofReal q) μ :=
          mul_le_mul_of_nonneg_left
            (lpNorm_toLp_le_sum hq.le fun j ↦
              memLp_torusTrigEval T F _ (ENNReal.ofReal q)) hlam.le
      _ = ∑ j : Fin 3,
            lam * lpNorm (fun z ↦ annularOseenDu T lam s hs F hψ z (j, 0))
              (ENNReal.ofReal q) μ := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin 3,
            B * lpNorm (fun z ↦ annularOseenPg T F hψ z j) (ENNReal.ofReal q) μ :=
          Finset.sum_le_sum fun j _ ↦ hM2_coord j
      _ ≤ ∑ _j : Fin 3, B * ((1 + 3 * C_R) * G) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hPg_le j) hB0
      _ = 3 * (1 + 3 * C_R) * B * G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hDp_B : lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) μ ≤ 9 * C_R * B * G := by
    calc lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) μ
        ≤ 9 * C_R * G := hDp_le
      _ = 9 * C_R * 1 * G := by ring
      _ ≤ 9 * C_R * B * G := by
          refine mul_le_mul_of_nonneg_right ?_ hG0
          exact mul_le_mul_of_nonneg_left hB1 (by positivity)
  linarith

/-- Interpolation $L^q$ bound on the velocity gradient $Du$ in terms of $u$ and $D^2 u$. -/
theorem annularOseen_du_lp_bound (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 < q)
    (lam s : ℝ) (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    lpNorm (annularOseenDu T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
      27 * (lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) +
        lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T)) := by
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  set μ := torusSpaceMeasure T
  set u := annularOseenU T lam s hs F hψ
  set Du := annularOseenDu T lam s hs F hψ
  set D2u := annularOseenD2u T lam s hs F hψ
  have hu_mem : MemLp u (ENNReal.ofReal q) μ := memLp_annularOseenU T hq.le lam s hs F hψ
  have hd2u_mem : MemLp D2u (ENNReal.ofReal q) μ := memLp_annularOseenD2u T hq.le lam s hs F hψ
  let majorant : AddCircle T × Euclid3 → ℝ := fun z ↦ ‖u z‖ + ‖D2u z‖
  have hmaj_meas : AEStronglyMeasurable majorant μ :=
    hu_mem.aestronglyMeasurable.norm.add hd2u_mem.aestronglyMeasurable.norm
  have hmaj_le : eLpNorm majorant (ENNReal.ofReal q) μ ≤
      eLpNorm u (ENNReal.ofReal q) μ + eLpNorm D2u (ENNReal.ofReal q) μ := by
    calc eLpNorm majorant (ENNReal.ofReal q) μ
        ≤ eLpNorm (fun z ↦ ‖u z‖) (ENNReal.ofReal q) μ +
            eLpNorm (fun z ↦ ‖D2u z‖) (ENNReal.ofReal q) μ :=
          eLpNorm_add_le hp1
      _ = eLpNorm u (ENNReal.ofReal q) μ + eLpNorm D2u (ENNReal.ofReal q) μ := by
          rw [eLpNorm_norm (hf := hu_mem.aestronglyMeasurable),
            eLpNorm_norm (hf := hd2u_mem.aestronglyMeasurable)]
  have hcoord (p : Fin 3 × Fin 3) :
      lpNorm (fun z ↦ Du z p) (ENNReal.ofReal q) μ ≤
        3 * (lpNorm u (ENNReal.ofReal q) μ + lpNorm D2u (ENNReal.ofReal q) μ) := by
    have hslice (t : AddCircle T) :
        eLpNorm (fun x : Euclid3 ↦ Du (t, x) p) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal 3 *
            eLpNorm (fun x : Euclid3 ↦ majorant (t, x)) (ENNReal.ofReal q) volume := by
      have hinterp := eLpNorm_lineDerivOp_le_schwartz volume hq
        (EuclideanSpace.single p.2 (1 : ℝ)) (sliceU T lam s hs F hψ t p.1)
      have hdu_eq : (fun x : Euclid3 ↦ Du (t, x) p) =
          fun x ↦ (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
            (sliceU T lam s hs F hψ t p.1) : 𝓢(Euclid3, ℂ)) x :=
        funext fun x ↦ (lineDerivOp_sliceU T lam s hs F hψ t p.1 p.2 x).symm
      have hu_eq : (fun x : Euclid3 ↦ (sliceU T lam s hs F hψ t p.1 : 𝓢(Euclid3, ℂ)) x) =
          fun x ↦ u (t, x) p.1 := funext (sliceU_apply T lam s hs F hψ t p.1)
      have hd2_eq : (fun x : Euclid3 ↦
            (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
              (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
                (sliceU T lam s hs F hψ t p.1)) : 𝓢(Euclid3, ℂ)) x) =
          fun x ↦ D2u (t, x) (p.1, p.2, p.2) :=
        funext (lineDerivOp_two_sliceU T lam s hs F hψ t p.1 p.2 p.2)
      rw [hdu_eq]
      rw [hu_eq, hd2_eq] at hinterp
      have hu_le : eLpNorm (fun x : Euclid3 ↦ u (t, x) p.1) (ENNReal.ofReal q) volume ≤
          eLpNorm (fun x : Euclid3 ↦ majorant (t, x)) (ENNReal.ofReal q) volume := by
        refine (eLpNorm_mono_real
          (((PiLp.continuous_apply 2 _ p.1).comp ((continuous_annularOseenU T lam s hs F hψ).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable) fun x ↦ ?_).trans_eq
          (eLpNorm_norm _ (((continuous_annularOseenU T lam s hs F hψ).comp
            (continuous_const.prodMk continuous_id)).norm.add
              ((continuous_annularOseenD2u T lam s hs F hψ).comp
                (continuous_const.prodMk continuous_id)).norm).aestronglyMeasurable)
        dsimp only [majorant]
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (PiLp.norm_apply_le (u (t, x)) p.1).trans (le_add_of_nonneg_right (norm_nonneg _))
      have hd2_le : eLpNorm (fun x : Euclid3 ↦ D2u (t, x) (p.1, p.2, p.2))
            (ENNReal.ofReal q) volume ≤
          eLpNorm (fun x : Euclid3 ↦ majorant (t, x)) (ENNReal.ofReal q) volume := by
        refine (eLpNorm_mono_real
          (((PiLp.continuous_apply 2 _ (p.1, p.2, p.2)).comp
            ((continuous_annularOseenD2u T lam s hs F hψ).comp
              (continuous_const.prodMk continuous_id))).aestronglyMeasurable) fun x ↦ ?_).trans_eq
          (eLpNorm_norm _ (((continuous_annularOseenU T lam s hs F hψ).comp
            (continuous_const.prodMk continuous_id)).norm.add
              ((continuous_annularOseenD2u T lam s hs F hψ).comp
                (continuous_const.prodMk continuous_id)).norm).aestronglyMeasurable)
        dsimp only [majorant]
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact (PiLp.norm_apply_le (D2u (t, x)) (p.1, p.2, p.2)).trans
          (le_add_of_nonneg_left (norm_nonneg _))
      calc eLpNorm (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
              (sliceU T lam s hs F hψ t p.1) : 𝓢(Euclid3, ℂ)) x) (ENNReal.ofReal q) volume
          ≤ 2 * eLpNorm (fun x ↦ u (t, x) p.1) (ENNReal.ofReal q) volume +
              eLpNorm (fun x ↦ D2u (t, x) (p.1, p.2, p.2)) (ENNReal.ofReal q) volume := hinterp
        _ ≤ 2 * eLpNorm (fun x ↦ majorant (t, x)) (ENNReal.ofReal q) volume +
              eLpNorm (fun x ↦ majorant (t, x)) (ENNReal.ofReal q) volume :=
            add_le_add (mul_le_mul_of_nonneg_left hu_le zero_le) hd2_le
        _ = ENNReal.ofReal 3 *
              eLpNorm (fun x ↦ majorant (t, x)) (ENNReal.ofReal q) volume := by
            have h3 : (2 : ℝ≥0∞) + 1 = ENNReal.ofReal 3 := by norm_num
            calc 2 * eLpNorm (fun x ↦ majorant (t, x)) (ENNReal.ofReal q) volume +
                  eLpNorm (fun x ↦ majorant (t, x)) (ENNReal.ofReal q) volume
                = (2 + 1) * eLpNorm (fun x ↦ majorant (t, x)) (ENNReal.ofReal q) volume := by
                  rw [add_mul, one_mul]
              _ = ENNReal.ofReal 3 *
                    eLpNorm (fun x ↦ majorant (t, x)) (ENNReal.ofReal q) volume := by rw [h3]
    have hprod := (eLpNorm_prod_le_of_slice_le (@AddCircle.haarAddCircle T _) volume volume hq0
      ((PiLp.continuous_apply 2 _ p).comp
        (continuous_annularOseenDu T lam s hs F hψ)).aestronglyMeasurable
      hmaj_meas (Eventually.of_forall hslice)).trans
        (mul_le_mul_of_nonneg_left hmaj_le zero_le)
    have hfin : ENNReal.ofReal 3 *
        (eLpNorm u (ENNReal.ofReal q) μ + eLpNorm D2u (ENNReal.ofReal q) μ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hu_mem.eLpNorm_lt_top.ne, hd2u_mem.eLpNorm_lt_top.ne⟩)
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm]
    calc (eLpNorm (fun z ↦ Du z p) (ENNReal.ofReal q) μ).toReal
        ≤ (ENNReal.ofReal 3 *
            (eLpNorm u (ENNReal.ofReal q) μ + eLpNorm D2u (ENNReal.ofReal q) μ)).toReal :=
          ENNReal.toReal_mono hfin hprod
      _ = 3 * ((eLpNorm u (ENNReal.ofReal q) μ).toReal +
            (eLpNorm D2u (ENNReal.ofReal q) μ).toReal) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ENNReal.toReal_add hu_mem.eLpNorm_lt_top.ne hd2u_mem.eLpNorm_lt_top.ne]
  calc lpNorm Du (ENNReal.ofReal q) μ
      ≤ ∑ p : Fin 3 × Fin 3, lpNorm (fun z ↦ Du z p) (ENNReal.ofReal q) μ :=
        lpNorm_toLp_le_sum hq.le fun p ↦ memLp_torusTrigEval T F _ (ENNReal.ofReal q)
    _ ≤ ∑ _p : Fin 3 × Fin 3,
          3 * (lpNorm u (ENNReal.ofReal q) μ + lpNorm D2u (ENNReal.ofReal q) μ) :=
        Finset.sum_le_sum fun p _ ↦ hcoord p
    _ = 27 * (lpNorm u (ENNReal.ofReal q) μ + lpNorm D2u (ENNReal.ofReal q) μ) := by
        rw [Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
        rw [hcard, nsmul_eq_mul]; ring

/-- Mixed Bochner--Sobolev estimates in $L^q(\mathbb{T}_{\mathcal{T}}; L^{q^*}(\mathbb{R}^3))$
for $Du$ and $\mathfrak{p}^{\mathrm{raw}}$ when $1 < q < 3$. -/
theorem annularOseen_mixed_du_pRaw_bound {q : ℝ} (hq : 1 < q) (hq3 : q < 3) :
    ∃ C_S1 : ℝ, 0 < C_S1 ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam s : ℝ) (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
        (F : Finset ℤ) {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ),
        MemMixedTorusSpaceLp T q (3 * q / (3 - q)) (annularOseenDu T lam s hs F hψ) ∧
        MemMixedTorusSpaceLp T q (3 * q / (3 - q)) (annularOseenPRaw T F hψ) ∧
        mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (annularOseenDu T lam s hs F hψ) ≤
          27 * C_S1 *
            lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
        mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (annularOseenPRaw T F hψ) ≤
          3 * C_S1 *
            lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  have hrank : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
  obtain ⟨C_S1, hCS1_pos, hCS1⟩ := exists_gns_schwartz (E := Euclid3) (F := ℂ)
    volume (EuclideanSpace.basisFun (Fin 3) ℝ) hq.le (by simpa [hrank] using hq3)
  simp only [hrank, Nat.cast_ofNat, EuclideanSpace.basisFun_apply] at hCS1
  refine ⟨C_S1, hCS1_pos, fun T _ lam s hs F ψ hψ ↦ ?_⟩
  set q1 : ℝ := 3 * q / (3 - q)
  have hq0 : 0 < q := by linarith
  have hq1_ge1 : 1 ≤ q1 := by
    dsimp [q1]; rw [one_le_div (by linarith)]; linarith
  have hq1_pos : 0 < q1 := by linarith
  have hdu_slice (t : AddCircle T) :
      MemLp (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x))
        (ENNReal.ofReal q1) volume ∧
      lpNorm (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x))
          (ENNReal.ofReal q1) volume ≤
        (27 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
          (ENNReal.ofReal q) volume := by
    have hcoord_mem (p : Fin 3 × Fin 3) :
        MemLp (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x) p)
          (ENNReal.ofReal q1) volume := by
      have heq : (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x) p) =
          fun x ↦ (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
            (sliceU T lam s hs F hψ t p.1) : 𝓢(Euclid3, ℂ)) x :=
        funext fun x ↦ (lineDerivOp_sliceU T lam s hs F hψ t p.1 p.2 x).symm
      rw [heq]; exact (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
        (sliceU T lam s hs F hψ t p.1) : 𝓢(Euclid3, ℂ)).memLp _ volume
    have hd2u_slice_mem :
        MemLp (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
          (ENNReal.ofReal q) volume :=
      memLp_toLp_of_coord hq.le fun p ↦ by
        have heq : (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x) p) =
            fun x ↦ (∂_{EuclideanSpace.single p.2.2 (1 : ℝ)}
              (∂_{EuclideanSpace.single p.2.1 (1 : ℝ)}
                (sliceU T lam s hs F hψ t p.1)) : 𝓢(Euclid3, ℂ)) x :=
          funext fun x ↦ (lineDerivOp_two_sliceU T lam s hs F hψ t p.1 p.2.1 p.2.2 x).symm
        change MemLp (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x) p)
          (ENNReal.ofReal q) volume
        rw [heq]; exact (∂_{EuclideanSpace.single p.2.2 (1 : ℝ)}
          (∂_{EuclideanSpace.single p.2.1 (1 : ℝ)}
            (sliceU T lam s hs F hψ t p.1)) : 𝓢(Euclid3, ℂ)).memLp _ volume
    refine ⟨memLp_toLp_of_coord hq1_ge1 hcoord_mem, ?_⟩
    have hcoord_le (p : Fin 3 × Fin 3) :
        lpNorm (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x) p)
            (ENNReal.ofReal q1) volume ≤
          3 * C_S1 * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
            (ENNReal.ofReal q) volume := by
      have hgns := hCS1 (∂_{EuclideanSpace.single p.2 (1 : ℝ)} (sliceU T lam s hs F hψ t p.1))
      have heq1 : (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x) p) =
          fun x ↦ (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
            (sliceU T lam s hs F hψ t p.1) : 𝓢(Euclid3, ℂ)) x :=
        funext fun x ↦ (lineDerivOp_sliceU T lam s hs F hψ t p.1 p.2 x).symm
      rw [heq1]
      refine hgns.trans ?_
      calc C_S1 * ∑ r : Fin 3, lpNorm (fun x : Euclid3 ↦
              (∂_{EuclideanSpace.single r (1 : ℝ)}
                (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
                  (sliceU T lam s hs F hψ t p.1)) : 𝓢(Euclid3, ℂ)) x)
              (ENNReal.ofReal q) volume
          ≤ C_S1 * ∑ _r : Fin 3,
              lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
                (ENNReal.ofReal q) volume := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hCS1_pos.le
            have heq2 : (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single r (1 : ℝ)}
                  (∂_{EuclideanSpace.single p.2 (1 : ℝ)}
                    (sliceU T lam s hs F hψ t p.1)) : 𝓢(Euclid3, ℂ)) x) =
                fun x ↦ annularOseenD2u T lam s hs F hψ (t, x) (p.1, p.2, r) :=
              funext (lineDerivOp_two_sliceU T lam s hs F hψ t p.1 p.2 r)
            rw [heq2]
            exact lpNorm_coord_le hd2u_slice_mem (p.1, p.2, r)
        _ = 3 * C_S1 * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
              (ENNReal.ofReal q) volume := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc lpNorm (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x))
            (ENNReal.ofReal q1) volume
        ≤ ∑ p : Fin 3 × Fin 3,
            lpNorm (fun x : Euclid3 ↦ annularOseenDu T lam s hs F hψ (t, x) p)
              (ENNReal.ofReal q1) volume :=
          lpNorm_toLp_le_sum hq1_ge1 hcoord_mem
      _ ≤ ∑ _p : Fin 3 × Fin 3, 3 * C_S1 *
            lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
              (ENNReal.ofReal q) volume := Finset.sum_le_sum fun p _ ↦ hcoord_le p
      _ = (27 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
            (ENNReal.ofReal q) volume := by
          rw [Finset.sum_const, Finset.card_univ]
          have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
          rw [hcard, nsmul_eq_mul]; ring
  have hp_slice (t : AddCircle T) :
      MemLp (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x)) (ENNReal.ofReal q1) volume ∧
      lpNorm (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x)) (ENNReal.ofReal q1) volume ≤
        (3 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
          (ENNReal.ofReal q) volume := by
    have hp_eq : (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x)) =
        fun x ↦ (sliceP T F hψ t : 𝓢(Euclid3, ℂ)) x :=
      funext fun x ↦ (sliceP_apply T F hψ t x).symm
    have hdp_mem :
        MemLp (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x)) (ENNReal.ofReal q) volume :=
      memLp_toLp_of_coord hq.le fun k ↦ by
        have heq : (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x) k) =
            fun x ↦ (∂_{EuclideanSpace.single k (1 : ℝ)} (sliceP T F hψ t) :
              𝓢(Euclid3, ℂ)) x :=
          funext fun x ↦ (lineDerivOp_sliceP T F hψ t k x).symm
        change MemLp (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x) k) (ENNReal.ofReal q) volume
        rw [heq]
        exact (∂_{EuclideanSpace.single k (1 : ℝ)}
          (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)).memLp _ volume
    rw [hp_eq]
    refine ⟨(sliceP T F hψ t).memLp _ volume, (hCS1 (sliceP T F hψ t)).trans ?_⟩
    calc C_S1 * ∑ k : Fin 3, lpNorm (fun x : Euclid3 ↦
            (∂_{EuclideanSpace.single k (1 : ℝ)} (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)) x)
            (ENNReal.ofReal q) volume
        ≤ C_S1 * ∑ _k : Fin 3, lpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
            (ENNReal.ofReal q) volume := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hCS1_pos.le
          have heq : (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single k (1 : ℝ)}
                (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)) x) =
              fun x ↦ annularOseenDp T F hψ (t, x) k :=
            funext (lineDerivOp_sliceP T F hψ t k)
          rw [heq]; exact lpNorm_coord_le hdp_mem k
      _ = (3 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
            (ENNReal.ofReal q) volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdu := memMixedTorusSpaceLp_and_norm_le_of_slice_le T hq0 hq1_pos (by positivity)
    (continuous_annularOseenDu T lam s hs F hψ).aestronglyMeasurable
    (memLp_annularOseenD2u T hq.le lam s hs F hψ) (Eventually.of_forall hdu_slice)
  have hp := memMixedTorusSpaceLp_and_norm_le_of_slice_le T hq0 hq1_pos (by positivity)
    (continuous_annularOseenPRaw T F hψ).aestronglyMeasurable
    (memLp_annularOseenDp T hq.le F hψ) (Eventually.of_forall hp_slice)
  exact ⟨hdu.1, hp.1, hdu.2, hp.2⟩

/-- Second-order mixed Bochner--Sobolev estimate in $L^q(\mathbb{T}_{\mathcal{T}};
L^{3q/(3-2q)}(\mathbb{R}^3))$ for $u$ when $1 < q < 3/2$. -/
theorem annularOseen_mixed_u_bound {q : ℝ} (hq : 1 < q) (hq32 : q < 3 / 2) :
    ∃ C_u : ℝ, 0 < C_u ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam s : ℝ) (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
        (F : Finset ℤ) {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ),
        MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) (annularOseenU T lam s hs F hψ) ∧
        mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) (annularOseenU T lam s hs F hψ) ≤
          C_u *
            lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  have hq3 : q < 3 := by linarith
  set q1 : ℝ := 3 * q / (3 - q)
  set q2 : ℝ := 3 * q / (3 - 2 * q)
  have hq1_ge1 : 1 ≤ q1 := by dsimp [q1]; rw [one_le_div (by linarith)]; linarith
  have hq1_lt3 : q1 < 3 := by dsimp [q1]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hq2_eq : 3 * q1 / (3 - q1) = q2 := by
    dsimp [q1, q2]
    have h1 : (3 : ℝ) - q ≠ 0 := by linarith
    have h2 : (3 : ℝ) - 2 * q ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hq2_ge1 : 1 ≤ q2 := by dsimp [q2]; rw [one_le_div (by linarith)]; linarith
  have hrank : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
  obtain ⟨C_S1, hCS1_pos, hCS1⟩ := exists_gns_schwartz (E := Euclid3) (F := ℂ)
    volume (EuclideanSpace.basisFun (Fin 3) ℝ) hq.le (by simpa [hrank] using hq3)
  obtain ⟨C_S2, hCS2_pos, hCS2⟩ := exists_gns_schwartz (E := Euclid3) (F := ℂ)
    volume (EuclideanSpace.basisFun (Fin 3) ℝ) hq1_ge1 (by simpa [hrank] using hq1_lt3)
  simp only [hrank, Nat.cast_ofNat, EuclideanSpace.basisFun_apply] at hCS1 hCS2
  refine ⟨27 * C_S2 * C_S1, by positivity, fun T _ lam s hs F ψ hψ ↦ ?_⟩
  have hu_slice (t : AddCircle T) :
      MemLp (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x))
        (ENNReal.ofReal q2) volume ∧
      lpNorm (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x))
          (ENNReal.ofReal q2) volume ≤
        (27 * C_S2 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
          (ENNReal.ofReal q) volume := by
    have hu_coord_mem (j : Fin 3) :
        MemLp (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x) j)
          (ENNReal.ofReal q2) volume := by
      have heq : (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x) j) =
          fun x ↦ (sliceU T lam s hs F hψ t j : 𝓢(Euclid3, ℂ)) x :=
        funext fun x ↦ (sliceU_apply T lam s hs F hψ t j x).symm
      rw [heq]; exact (sliceU T lam s hs F hψ t j).memLp _ volume
    have hd2u_slice_mem :
        MemLp (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
          (ENNReal.ofReal q) volume :=
      memLp_toLp_of_coord hq.le fun p ↦ by
        have heq : (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x) p) =
            fun x ↦ (∂_{EuclideanSpace.single p.2.2 (1 : ℝ)}
              (∂_{EuclideanSpace.single p.2.1 (1 : ℝ)}
                (sliceU T lam s hs F hψ t p.1)) : 𝓢(Euclid3, ℂ)) x :=
          funext fun x ↦ (lineDerivOp_two_sliceU T lam s hs F hψ t p.1 p.2.1 p.2.2 x).symm
        change MemLp (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x) p)
          (ENNReal.ofReal q) volume
        rw [heq]; exact (∂_{EuclideanSpace.single p.2.2 (1 : ℝ)}
          (∂_{EuclideanSpace.single p.2.1 (1 : ℝ)}
            (sliceU T lam s hs F hψ t p.1)) : 𝓢(Euclid3, ℂ)).memLp _ volume
    refine ⟨memLp_toLp_of_coord hq2_ge1 hu_coord_mem, ?_⟩
    have hu_coord_le (j : Fin 3) :
        lpNorm (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x) j)
            (ENNReal.ofReal q2) volume ≤
          (9 * C_S2 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
            (ENNReal.ofReal q) volume := by
      have hgns2 := hCS2 (sliceU T lam s hs F hψ t j)
      rw [hq2_eq] at hgns2
      have heq0 : (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x) j) =
          fun x ↦ (sliceU T lam s hs F hψ t j : 𝓢(Euclid3, ℂ)) x :=
        funext fun x ↦ (sliceU_apply T lam s hs F hψ t j x).symm
      rw [heq0]
      refine hgns2.trans ?_
      have hterm (l : Fin 3) :
          lpNorm (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single l (1 : ℝ)}
              (sliceU T lam s hs F hψ t j) : 𝓢(Euclid3, ℂ)) x) (ENNReal.ofReal q1) volume ≤
            3 * C_S1 * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
              (ENNReal.ofReal q) volume := by
        refine (hCS1 (∂_{EuclideanSpace.single l (1 : ℝ)}
          (sliceU T lam s hs F hψ t j))).trans ?_
        calc C_S1 * ∑ r : Fin 3, lpNorm (fun x : Euclid3 ↦
                (∂_{EuclideanSpace.single r (1 : ℝ)}
                  (∂_{EuclideanSpace.single l (1 : ℝ)}
                    (sliceU T lam s hs F hψ t j)) : 𝓢(Euclid3, ℂ)) x)
                (ENNReal.ofReal q) volume
            ≤ C_S1 * ∑ _r : Fin 3,
                lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
                  (ENNReal.ofReal q) volume := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hCS1_pos.le
              have heq2 : (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single r (1 : ℝ)}
                    (∂_{EuclideanSpace.single l (1 : ℝ)}
                      (sliceU T lam s hs F hψ t j)) : 𝓢(Euclid3, ℂ)) x) =
                  fun x ↦ annularOseenD2u T lam s hs F hψ (t, x) (j, l, r) :=
                funext (lineDerivOp_two_sliceU T lam s hs F hψ t j l r)
              rw [heq2]; exact lpNorm_coord_le hd2u_slice_mem (j, l, r)
          _ = 3 * C_S1 * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
                (ENNReal.ofReal q) volume := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc C_S2 * ∑ l : Fin 3, lpNorm (fun x : Euclid3 ↦
              (∂_{EuclideanSpace.single l (1 : ℝ)}
                (sliceU T lam s hs F hψ t j) : 𝓢(Euclid3, ℂ)) x)
              (ENNReal.ofReal q1) volume
          ≤ C_S2 * ∑ _l : Fin 3, 3 * C_S1 *
              lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
                (ENNReal.ofReal q) volume :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hterm l) hCS2_pos.le
        _ = (9 * C_S2 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
              (ENNReal.ofReal q) volume := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc lpNorm (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x))
            (ENNReal.ofReal q2) volume
        ≤ ∑ j : Fin 3, lpNorm (fun x : Euclid3 ↦ annularOseenU T lam s hs F hψ (t, x) j)
            (ENNReal.ofReal q2) volume :=
          lpNorm_toLp_le_sum hq2_ge1 hu_coord_mem
      _ ≤ ∑ _j : Fin 3, (9 * C_S2 * C_S1) *
            lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
              (ENNReal.ofReal q) volume := Finset.sum_le_sum fun j _ ↦ hu_coord_le j
      _ = (27 * C_S2 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenD2u T lam s hs F hψ (t, x))
            (ENNReal.ofReal q) volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact memMixedTorusSpaceLp_and_norm_le_of_slice_le T (by linarith) (by linarith) (by positivity)
    (continuous_annularOseenU T lam s hs F hψ).aestronglyMeasurable
    (memLp_annularOseenD2u T hq.le lam s hs F hψ) (Eventually.of_forall hu_slice)

/-- Local ball $L^q(\mathbb{T}_{\mathcal{T}} \times B_R)$ bound on `annularOseenPRaw` in terms
of $\|D\mathfrak{p}\|_{L^q}$ when $1 < q < 3$. -/
theorem annularOseen_ball_pRaw_bound {q R : ℝ} (hq : 1 < q) (hq3 : q < 3) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
        {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ),
        lpNorm (annularOseenPRaw T F hψ) (ENNReal.ofReal q)
            ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ≤
          C_B * lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  have hrank : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
  obtain ⟨C_S1, hCS1_pos, hCS1⟩ := exists_gns_schwartz (E := Euclid3) (F := ℂ)
    volume (EuclideanSpace.basisFun (Fin 3) ℝ) hq.le (by simpa [hrank] using hq3)
  simp only [hrank, Nat.cast_ofNat, EuclideanSpace.basisFun_apply] at hCS1
  set q1 : ℝ := 3 * q / (3 - q)
  have hq0 : 0 < q := by linarith
  have hq_le_q1 : q ≤ q1 := by
    dsimp [q1]; rw [le_div_iff₀ (by linarith)]; nlinarith
  have hexp_nonneg : 0 ≤ 1 / q - 1 / q1 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hq_le_q1)
  set V : ℝ := (volume (Metric.ball (0 : Euclid3) R)).toReal ^ (1 / q - 1 / q1)
  have hV_nonneg : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set C_B : ℝ := max (V * (3 * C_S1)) 1
  have hCB_pos : 0 < C_B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_B, hCB_pos, fun T _ F ψ hψ ↦ ?_⟩
  have hV_eq : (volume (Metric.ball (0 : Euclid3) R)) ^ (1 / q - 1 / q1) = ENNReal.ofReal V := by
    dsimp [V]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nonneg,
      ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Euclid3)) (r := R)).ne]
  have hslice (t : AddCircle T) :
      eLpNorm (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) R)) ≤
        ENNReal.ofReal C_B *
          eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
            (ENNReal.ofReal q) volume := by
    have hp_eq : (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x)) =
        fun x ↦ (sliceP T F hψ t : 𝓢(Euclid3, ℂ)) x :=
      funext fun x ↦ (sliceP_apply T F hψ t x).symm
    have hdp_mem :
        MemLp (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x)) (ENNReal.ofReal q) volume :=
      memLp_toLp_of_coord hq.le fun k ↦ by
        have heq : (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x) k) =
            fun x ↦ (∂_{EuclideanSpace.single k (1 : ℝ)} (sliceP T F hψ t) :
              𝓢(Euclid3, ℂ)) x :=
          funext fun x ↦ (lineDerivOp_sliceP T F hψ t k x).symm
        change MemLp (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x) k) (ENNReal.ofReal q) volume
        rw [heq]
        exact (∂_{EuclideanSpace.single k (1 : ℝ)}
          (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)).memLp _ volume
    have hholder := eLpNorm_restrict_le_of_exponent_le (μ := volume)
      hq0 hq_le_q1 (Metric.ball (0 : Euclid3) R)
      (u := fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x))
      ((continuous_annularOseenPRaw T F hψ).comp
        ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable
    have hgns_real : lpNorm (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x))
          (ENNReal.ofReal q1) volume ≤
        (3 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
          (ENNReal.ofReal q) volume := by
      rw [hp_eq]
      refine (hCS1 (sliceP T F hψ t)).trans ?_
      calc C_S1 * ∑ k : Fin 3, lpNorm (fun x : Euclid3 ↦
              (∂_{EuclideanSpace.single k (1 : ℝ)} (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)) x)
              (ENNReal.ofReal q) volume
          ≤ C_S1 * ∑ _k : Fin 3, lpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
              (ENNReal.ofReal q) volume := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hCS1_pos.le
            have heq : (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single k (1 : ℝ)}
                  (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)) x) =
                fun x ↦ annularOseenDp T F hψ (t, x) k :=
              funext (lineDerivOp_sliceP T F hψ t k)
            rw [heq]; exact lpNorm_coord_le hdp_mem k
        _ = (3 * C_S1) * lpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
              (ENNReal.ofReal q) volume := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hgns_enn : eLpNorm (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x))
          (ENNReal.ofReal q1) volume ≤
        ENNReal.ofReal (3 * C_S1) *
          eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
            (ENNReal.ofReal q) volume := by
      have hp_fin : eLpNorm (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x))
            (ENNReal.ofReal q1) volume ≠ ⊤ := by
        rw [hp_eq]; exact ((sliceP T F hψ t).memLp _ volume).eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal hp_fin, ← ENNReal.ofReal_toReal hdp_mem.eLpNorm_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [← toReal_eLpNorm] using hgns_real)
    calc eLpNorm (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x)) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball (0 : Euclid3) R))
        ≤ ENNReal.ofReal V * eLpNorm (fun x : Euclid3 ↦ annularOseenPRaw T F hψ (t, x))
            (ENNReal.ofReal q1) volume := by rw [← hV_eq]; exact hholder
      _ ≤ ENNReal.ofReal V * (ENNReal.ofReal (3 * C_S1) *
            eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
              (ENNReal.ofReal q) volume) := mul_le_mul_of_nonneg_left hgns_enn zero_le
      _ = ENNReal.ofReal (V * (3 * C_S1)) *
            eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
              (ENNReal.ofReal q) volume := by
          rw [← mul_assoc, ENNReal.ofReal_mul hV_nonneg]
      _ ≤ ENNReal.ofReal C_B *
            eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
              (ENNReal.ofReal q) volume :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le
  have hprod : eLpNorm (annularOseenPRaw T F hψ) (ENNReal.ofReal q)
        ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ≤
      ENNReal.ofReal C_B *
        eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [torusSpaceMeasure_def]
    exact eLpNorm_prod_restrict_univ_le_of_slice_le
      (@AddCircle.haarAddCircle T _) volume volume hq0 (Metric.ball (0 : Euclid3) R)
      (continuous_annularOseenPRaw T F hψ).aestronglyMeasurable.restrict
      (continuous_annularOseenDp T F hψ).aestronglyMeasurable
      (Eventually.of_forall hslice)
  have hfin : ENNReal.ofReal C_B *
      eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memLp_annularOseenDp T hq.le F hψ).eLpNorm_lt_top.ne
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  calc (eLpNorm (annularOseenPRaw T F hψ) (ENNReal.ofReal q)
          ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))).toReal
      ≤ (ENNReal.ofReal C_B *
          eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal :=
        ENNReal.toReal_mono hfin hprod
    _ = C_B * (eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q)
          (torusSpaceMeasure T)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCB_pos.le]

/-- Local ball $L^q(\mathbb{T}_{\mathcal{T}} \times B_R)$ bound on `annularOseenPSubMean` in
terms of $\|D\mathfrak{p}\|_{L^q}$ for any $q > 1$. -/
theorem annularOseen_ball_pSubMean_bound {q R : ℝ} (hq : 1 < q) (hR : 0 < R) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
        {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ),
        lpNorm (annularOseenPSubMean T F hψ) (ENNReal.ofReal q)
            ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ≤
          C_B * lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_poincare_ball_le (E := Euclid3) (F := ℂ)
    volume (EuclideanSpace.basisFun (Fin 3) ℝ) hq.le hR
  simp only [EuclideanSpace.basisFun_apply] at hCP
  refine ⟨3 * C_P, by positivity, fun T _ F ψ hψ ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hslice (t : AddCircle T) :
      eLpNorm (fun x : Euclid3 ↦ annularOseenPSubMean T F hψ (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : Euclid3) R)) ≤
        ENNReal.ofReal (3 * C_P) *
          eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
            (ENNReal.ofReal q) volume := by
    have hsub_eq : (fun x : Euclid3 ↦ annularOseenPSubMean T F hψ (t, x)) =
        fun x ↦ (sliceP T F hψ t : 𝓢(Euclid3, ℂ)) x -
          ⨍ y in Metric.ball (0 : Euclid3) 1, (sliceP T F hψ t : 𝓢(Euclid3, ℂ)) y := by
      ext x
      change annularOseenPRaw T F hψ (t, x) -
          ⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F hψ (t, y) = _
      have heq : (fun y : Euclid3 ↦ annularOseenPRaw T F hψ (t, y)) =
          fun y ↦ (sliceP T F hψ t : 𝓢(Euclid3, ℂ)) y :=
        funext fun y ↦ (sliceP_apply T F hψ t y).symm
      rw [← sliceP_apply T F hψ t x, heq]
    rw [hsub_eq]
    refine (hCP (sliceP T F hψ t)).trans ?_
    calc ENNReal.ofReal C_P * ∑ k : Fin 3, eLpNorm (fun x : Euclid3 ↦
            (∂_{EuclideanSpace.single k (1 : ℝ)} (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)) x)
            (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal C_P * ∑ _k : Fin 3,
            eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
              (ENNReal.ofReal q) volume := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) zero_le
          have heq : (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single k (1 : ℝ)}
                (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)) x) =
              fun x ↦ annularOseenDp T F hψ (t, x) k :=
            funext (lineDerivOp_sliceP T F hψ t k)
          rw [heq]
          exact eLpNorm_coord_le
            ((continuous_annularOseenDp T F hψ).comp
              (continuous_const.prodMk continuous_id)).aestronglyMeasurable k
      _ = ENNReal.ofReal (3 * C_P) *
            eLpNorm (fun x : Euclid3 ↦ annularOseenDp T F hψ (t, x))
              (ENNReal.ofReal q) volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          norm_num; ring
  have hprod : eLpNorm (annularOseenPSubMean T F hψ) (ENNReal.ofReal q)
        ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) ≤
      ENNReal.ofReal (3 * C_P) *
        eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    rw [torusSpaceMeasure_def]
    exact eLpNorm_prod_restrict_univ_le_of_slice_le
      (@AddCircle.haarAddCircle T _) volume volume hq0 (Metric.ball (0 : Euclid3) R)
      (continuous_annularOseenPSubMean T F hψ).aestronglyMeasurable.restrict
      (continuous_annularOseenDp T F hψ).aestronglyMeasurable
      (Eventually.of_forall hslice)
  have hfin : ENNReal.ofReal (3 * C_P) *
      eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memLp_annularOseenDp T hq.le F hψ).eLpNorm_lt_top.ne
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  calc (eLpNorm (annularOseenPSubMean T F hψ) (ENNReal.ofReal q)
          ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R))).toReal
      ≤ (ENNReal.ofReal (3 * C_P) *
          eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T)).toReal :=
        ENNReal.toReal_mono hfin hprod
    _ = 3 * C_P * (eLpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q)
          (torusSpaceMeasure T)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Bundled universal constant $C_{\mathrm{CZ}}(q) > 0$ controlling the maximal $L^q$ estimate
and both mixed Bochner--Sobolev estimates ($q < 3$ and $q < 3/2$) simultaneously for all exact
annular Oseen solutions. -/
theorem exists_annularOseen_apriori_const {q : ℝ} (hq : 1 < q) :
    ∃ C_CZ : ℝ, 0 < C_CZ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam s B : ℝ),
        0 < lam → (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) →
        HasAllOseenTorusMultipliers T lam s q B →
        ∀ (F : Finset ℤ) {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ),
          (|s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lam * lpNorm (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0)
              (ENNReal.ofReal q) (torusSpaceMeasure T) +
            lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
              C_CZ * B *
                lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
          (q < 3 →
            MemMixedTorusSpaceLp T q (3 * q / (3 - q)) (annularOseenDu T lam s hs F hψ) ∧
            MemMixedTorusSpaceLp T q (3 * q / (3 - q)) (annularOseenPRaw T F hψ) ∧
            mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (annularOseenDu T lam s hs F hψ) +
              mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (annularOseenPRaw T F hψ) ≤
              C_CZ * B *
                lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
          (q < 3 / 2 →
            MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) (annularOseenU T lam s hs F hψ) ∧
            mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) (annularOseenU T lam s hs F hψ) ≤
              C_CZ * B *
                lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T)) := by
  obtain ⟨C_max, hCmax_pos, hmax⟩ := annularOseen_maximal_lp_bound hq
  by_cases hq3 : q < 3
  · obtain ⟨C_S1, hCS1_pos, hmix1⟩ := annularOseen_mixed_du_pRaw_bound hq hq3
    by_cases hq32 : q < 3 / 2
    · obtain ⟨C_u, hCu_pos, hmix2⟩ := annularOseen_mixed_u_bound hq hq32
      set C_CZ : ℝ := max C_max (max (30 * C_S1 * C_max) (C_u * C_max))
      have hC_pos : 0 < C_CZ := lt_of_lt_of_le hCmax_pos (le_max_left _ _)
      refine ⟨C_CZ, hC_pos, fun T _ lam s B hlam hs hmult F ψ hψ ↦ ?_⟩
      have hB0 : 0 ≤ B := by linarith [hmult.1]
      have hG0 : 0 ≤ lpNorm (annularOseenForcing T F ψ)
          (ENNReal.ofReal q) (torusSpaceMeasure T) :=
        lpNorm_nonneg
      have hm := hmax T lam s B hlam hs hmult F hψ
      have hD2_le : lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q)
          (torusSpaceMeasure T) ≤
          C_max * B * lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := by
        have h1 : 0 ≤ |s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := mul_nonneg (abs_nonneg _) lpNorm_nonneg
        have h2 : 0 ≤ lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := lpNorm_nonneg
        have h3 : 0 ≤ lam * lpNorm (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0)
            (ENNReal.ofReal q) (torusSpaceMeasure T) := mul_nonneg hlam.le lpNorm_nonneg
        have h4 : 0 ≤ lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
          lpNorm_nonneg
        linarith
      have hDp_le : lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
          C_max * B * lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := by
        have h1 : 0 ≤ |s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := mul_nonneg (abs_nonneg _) lpNorm_nonneg
        have h2 : 0 ≤ lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := lpNorm_nonneg
        have h3 : 0 ≤ lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := lpNorm_nonneg
        have h4 : 0 ≤ lam * lpNorm (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0)
            (ENNReal.ofReal q) (torusSpaceMeasure T) := mul_nonneg hlam.le lpNorm_nonneg
        linarith
      refine ⟨hm.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0) hG0), fun _ ↦ ?_, fun _ ↦ ?_⟩
      · obtain ⟨hmDu, hmp, hDu_le, hp_le⟩ := hmix1 T lam s hs F hψ
        refine ⟨hmDu, hmp, ?_⟩
        have hsum_le : mixedTorusSpaceLpNorm T q (3 * q / (3 - q))
              (annularOseenDu T lam s hs F hψ) +
            mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (annularOseenPRaw T F hψ) ≤
            (30 * C_S1 * C_max) * B *
              lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
          nlinarith
        exact hsum_le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hB0) hG0)
      · obtain ⟨hmu, hu_le⟩ := hmix2 T lam s hs F hψ
        refine ⟨hmu, ?_⟩
        have hule : mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q))
              (annularOseenU T lam s hs F hψ) ≤
            (C_u * C_max) * B *
              lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
          nlinarith
        exact hule.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hB0) hG0)
    · set C_CZ : ℝ := max C_max (30 * C_S1 * C_max)
      have hC_pos : 0 < C_CZ := lt_of_lt_of_le hCmax_pos (le_max_left _ _)
      refine ⟨C_CZ, hC_pos, fun T _ lam s B hlam hs hmult F ψ hψ ↦ ?_⟩
      have hB0 : 0 ≤ B := by linarith [hmult.1]
      have hG0 : 0 ≤ lpNorm (annularOseenForcing T F ψ)
          (ENNReal.ofReal q) (torusSpaceMeasure T) :=
        lpNorm_nonneg
      have hm := hmax T lam s B hlam hs hmult F hψ
      have hD2_le : lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q)
          (torusSpaceMeasure T) ≤
          C_max * B * lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := by
        have h1 : 0 ≤ |s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := mul_nonneg (abs_nonneg _) lpNorm_nonneg
        have h2 : 0 ≤ lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := lpNorm_nonneg
        have h3 : 0 ≤ lam * lpNorm (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0)
            (ENNReal.ofReal q) (torusSpaceMeasure T) := mul_nonneg hlam.le lpNorm_nonneg
        have h4 : 0 ≤ lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
          lpNorm_nonneg
        linarith
      have hDp_le : lpNorm (annularOseenDp T F hψ) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
          C_max * B * lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := by
        have h1 : 0 ≤ |s| * lpNorm (annularOseenU T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := mul_nonneg (abs_nonneg _) lpNorm_nonneg
        have h2 : 0 ≤ lpNorm (annularOseenWt T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := lpNorm_nonneg
        have h3 : 0 ≤ lpNorm (annularOseenD2u T lam s hs F hψ) (ENNReal.ofReal q)
            (torusSpaceMeasure T) := lpNorm_nonneg
        have h4 : 0 ≤ lam * lpNorm (fun z ↦ gradCol (annularOseenDu T lam s hs F hψ z) 0)
            (ENNReal.ofReal q) (torusSpaceMeasure T) := mul_nonneg hlam.le lpNorm_nonneg
        linarith
      refine ⟨hm.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0) hG0), fun _ ↦ ?_,
        fun h ↦ absurd h hq32⟩
      obtain ⟨hmDu, hmp, hDu_le, hp_le⟩ := hmix1 T lam s hs F hψ
      refine ⟨hmDu, hmp, ?_⟩
      have hsum_le : mixedTorusSpaceLpNorm T q (3 * q / (3 - q))
            (annularOseenDu T lam s hs F hψ) +
          mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (annularOseenPRaw T F hψ) ≤
          (30 * C_S1 * C_max) * B *
            lpNorm (annularOseenForcing T F ψ) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
        nlinarith
      exact hsum_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0) hG0)
  · refine ⟨C_max, hCmax_pos, fun T _ lam s B hlam hs hmult F ψ hψ ↦
      ⟨hmax T lam s B hlam hs hmult F hψ, fun h ↦ absurd h hq3,
        fun h ↦ absurd (by linarith) hq3⟩⟩

end AnnularAPrioriBounds

end TauCeti.PDE
