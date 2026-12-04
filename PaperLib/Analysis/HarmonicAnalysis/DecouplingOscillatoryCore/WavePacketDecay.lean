module

public import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.WavePacketBasis

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Schrödinger Wave-Packet Coefficient Rapid Decay

This module establishes super-polynomial lattice decay of the Schrödinger wave-packet
coefficients `schrodingerWavePacketCoeff` in $v \in \mathbb{Z}^n$ via repeated 1D integration
by parts under standard Lean axioms.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` (wave-packet decay):
  `schrodingerWavePacket_coeff_rapid_decay` establishes super-polynomial decay of wave-packet
  coefficients for $C^N$ frequency-side data.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. (2)
  182 (2015), 351–389.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators
open scoped ContDiff

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

section RapidDecayAndTubeLocalization

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))


private lemma iteratedDeriv_ofReal (f : ℝ → ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv k f t : ℝ) : ℂ)
  | 0, t => by simp [iteratedDeriv_zero]
  | k + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) =
        fun s ↦ ((iteratedDeriv k f s : ℝ) : ℂ) from funext (iteratedDeriv_ofReal f k)]
    by_cases h : DifferentiableAt ℝ (iteratedDeriv k f) t
    · exact (h.hasDerivAt.ofReal_comp).deriv
    · have hnc : ¬DifferentiableAt ℝ (fun s : ℝ ↦ ((iteratedDeriv k f s : ℝ) : ℂ)) t := fun hc ↦
        h ((Complex.reCLM.differentiableAt.comp t hc).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl))
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hnc,
        Complex.ofReal_zero]

private lemma contDiff_schrodingerFreqPartition (n : ℕ) (R : ℝ) (θ : Fin n → ℤ) :
    ContDiff ℝ ∞ (schrodingerFreqPartition n R θ) := by
  rw [show schrodingerFreqPartition n R θ = fun ξ ↦ ∏ i : Fin n, schrodingerUnitBump1D
      ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R)
    from funext (schrodingerFreqPartition_apply n R θ)]
  exact contDiff_finset_prod Finset.univ fun i _ ↦ contDiff_schrodingerUnitBump1D.comp
    (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.sub contDiff_const).div_const _)

private lemma continuous_schrodingerFreqPartition (n : ℕ) (R : ℝ) (θ : Fin n → ℤ) :
    Continuous (schrodingerFreqPartition n R θ) :=
  (contDiff_schrodingerFreqPartition n R θ).continuous

private lemma prod_unitBump1D_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (Finset.prod_induction f (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by linarith)⟩) ⟨zero_le_one, le_rfl⟩
    fun i hi ↦ ⟨h0 i hi, h1 i hi⟩).2

private lemma intervalIntegral_exp_I_mul_mul_le {a b freq : ℝ} (hab : a ≤ b) (hfreq : freq ≠ 0) :
    ∀ (m : ℕ) (φ : ℝ → ℂ), ContDiff ℝ m φ → tsupport φ ⊆ Set.Ioo a b →
      ‖∫ t in a..b, φ t * Complex.exp (Complex.I * ↑(freq * t))‖ ≤
        (|freq|⁻¹ ^ m) * ∫ t in a..b, ‖iteratedDeriv m φ t‖
  | 0, φ, _, _ => by
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  | m + 1, φ, hφ, hsupp => by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hφm : ContDiff ℝ m (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    let v : ℝ → ℂ := fun t ↦ (Complex.I * (freq : ℂ))⁻¹ * Complex.exp (Complex.I * ↑(freq * t))
    let v' : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ↑(freq * t))
    have hv : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ↑(freq * s)) (Complex.I * (freq : ℂ)) t := by
        have h0 : HasDerivAt (fun s : ℝ ↦ ((freq * s : ℝ) : ℂ)) (freq : ℂ) t := by
          simpa using ((hasDerivAt_id t).const_mul freq).ofReal_comp
        simpa using h0.const_mul Complex.I
      have hne : Complex.I * (freq : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hfreq)
      convert (h1.cexp).const_mul (Complex.I * (freq : ℂ))⁻¹ using 1
      dsimp only [v']; field_simp [hne, Complex.ofReal_ne_zero.mpr hfreq]
    have ha0 : φ a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ (hsupp ha).1.ne rfl
    have hb0 : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ (hsupp hb).2.ne rfl
    have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (deriv φ t) t := fun t _ ↦
      (hφ1.differentiable (by decide) t).hasDerivAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun t _ ↦ hv t)
      ((hφ1.continuous_deriv (by decide)).intervalIntegrable a b)
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable a b)
    rw [ha0, hb0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hibp' : ∫ t in a..b, φ t * Complex.exp (Complex.I * ↑(freq * t)) =
        -(Complex.I * (freq : ℂ))⁻¹ * ∫ t in a..b,
          deriv φ t * Complex.exp (Complex.I * ↑(freq * t)) := by
      rw [hibp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [v]; ring
    have hnorm_c : ‖-(Complex.I * (freq : ℂ))⁻¹‖ = |freq|⁻¹ := by
      rw [norm_neg, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hibp', norm_mul, hnorm_c]
    calc |freq|⁻¹ * ‖∫ t in a..b, deriv φ t * Complex.exp (Complex.I * ↑(freq * t))‖
        ≤ |freq|⁻¹ * (|freq|⁻¹ ^ m * ∫ t in a..b, ‖iteratedDeriv m (deriv φ) t‖) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral_exp_I_mul_mul_le hab hfreq m (deriv φ) hφm
              (tsupport_deriv_subset.trans hsupp))
            (inv_nonneg.mpr (abs_nonneg _))
      _ = |freq|⁻¹ ^ (m + 1) * ∫ t in a..b, ‖iteratedDeriv (m + 1) φ t‖ := by
          simp_rw [← iteratedDeriv_succ']; ring

private lemma iteratedDeriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ d : E) : ∀ (m : ℕ) (f : E → ℂ), ContDiff ℝ m f →
      ∀ t : ℝ, iteratedDeriv m (fun s ↦ f (x₀ + s • d)) t =
        iteratedFDeriv ℝ m f (x₀ + t • d) (fun _ ↦ d)
  | 0, f, _, t => by simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | m + 1, f, hf, t => by
    have hderiv : (fun s : ℝ ↦ deriv (fun u ↦ f (x₀ + u • d)) s) =
        fun s ↦ fderiv ℝ f (x₀ + s • d) d := by
      ext s
      have h1 : HasDerivAt (fun u : ℝ ↦ x₀ + u • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add x₀
      have h2 := ((hf.differentiable (by norm_cast : ((m + 1 : ℕ) : WithTop ℕ∞) ≠
        0)) (x₀ + s • d)).hasFDerivAt
      exact (h2.comp_hasDerivAt s h1).deriv
    rw [iteratedDeriv_succ']
    change iteratedDeriv m (fun s ↦ deriv (fun u ↦ f (x₀ + u • d)) s) t = _
    rw [hderiv]
    have hle_m : ((m : WithTop ℕ∞) + 1) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    have hf1 : ContDiff ℝ m (fun y : E ↦ fderiv ℝ f y d) :=
      (ContinuousLinearMap.apply ℝ ℂ d).contDiff.comp (ContDiff.fderiv_right hf hle_m)
    rw [iteratedDeriv_comp_add_smul x₀ d m (fun y ↦ fderiv ℝ f y d) hf1 t]
    have hcomp := (ContinuousLinearMap.apply ℝ ℂ d).iteratedFDeriv_comp_left
      ((ContDiff.fderiv_right hf hle_m).contDiffAt (x := x₀ + t • d)) (i := m) (by simp)
    have hcomp' := congrArg (fun M : E [×m]→L[ℝ] ℂ ↦ M (fun _ ↦ d)) hcomp
    rw [iteratedFDeriv_succ_apply_right,
      show (Fin.init fun _ : Fin (m + 1) ↦ d) = fun _ ↦ d from rfl]
    exact hcomp'

private lemma norm_iteratedDeriv_comp_add_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ d : E} (hd : ‖d‖ = 1) {m : ℕ} {f : E → ℂ} (hf : ContDiff ℝ m f)
    (t : ℝ) : ‖iteratedDeriv m (fun s ↦ f (x₀ + s • d)) t‖ ≤
      ‖iteratedFDeriv ℝ m f (x₀ + t • d)‖ := by
  rw [iteratedDeriv_comp_add_smul x₀ d m f hf t]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  simp [hd]

theorem bump1D_iteratedDeriv_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {M : ℝ} (hsupp : tsupport φ ⊆ Set.Icc (-M) M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv k φ t‖ ≤ C := by
  by_cases hM : M < 0
  · refine ⟨0, le_rfl, fun t ↦ ?_⟩
    have h0 : φ = 0 := by
      ext s; by_contra hs
      have hm := hsupp (subset_tsupport φ hs)
      linarith [hm.1, hm.2]
    simp [h0]
  have hM0 : 0 ≤ M := not_lt.mp hM
  have hcont : Continuous (iteratedDeriv k φ) := hφ.continuous_iteratedDeriv k (by simp)
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMaxOn
    ⟨0, by simp [hM0]⟩ hcont.norm.continuousOn
  refine ⟨‖iteratedDeriv k φ t₀‖, norm_nonneg _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-M) M
  · exact ht₀ ht
  · have hnot : t ∉ tsupport φ := fun hm ↦ ht (hsupp hm)
    have hev : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [hev.iteratedDeriv_eq]
    have hz : iteratedDeriv k (0 : ℝ → ℝ) t = 0 := by simp
    rw [hz, norm_zero]; exact norm_nonneg _

private lemma schrodingerUnitBump1D_iteratedDeriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv k schrodingerUnitBump1D t‖ ≤ C := by
  refine bump1D_iteratedDeriv_bound contDiff_schrodingerUnitBump1D (M := 3 / 4) ?_ k
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hnot; apply ht
  refine schrodingerUnitBump1D_eq_zero_of_abs_ge ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem schrodingerEnlargedBump1D_iteratedDeriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv k schrodingerEnlargedBump1D t‖ ≤ C := by
  refine bump1D_iteratedDeriv_bound (schrodingerEnlargedBump1D.contDiff (n := (⊤ : ℕ∞)))
    (M := 7 / 8) ?_ k
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  have hm : t ∈ Function.support (schrodingerEnlargedBump1D : ℝ → ℝ) := ht
  rw [schrodingerEnlargedBump1D.support_eq, Metric.mem_ball, dist_zero_right,
    Real.norm_eq_abs] at hm
  rw [schrodingerEnlargedBump1D_rOut] at hm
  exact ⟨by linarith [abs_lt.mp hm], by linarith [abs_lt.mp hm]⟩

theorem iteratedDeriv_bump_affine_bound {k : ℕ} {φ : ℝ → ℝ} (Cφ : ℝ) (_hCφ : 0 ≤ Cφ)
    (hφ : ContDiff ℝ ∞ φ) (hbd : ∀ t : ℝ, ‖iteratedDeriv k φ t‖ ≤ Cφ)
    (c δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    ‖iteratedDeriv k (fun s : ℝ ↦ (φ ((s - c) / δ) : ℂ)) t‖ ≤ Cφ * δ⁻¹ ^ k := by
  have h1 : (fun s : ℝ ↦ (φ ((s - c) / δ) : ℂ)) =
      fun s ↦ (φ (δ⁻¹ * s + (-c / δ)) : ℂ) := by
    ext s; simp [sub_eq_add_neg, div_eq_inv_mul]; ring_nf
  rw [h1, iteratedDeriv_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hadd : (iteratedDeriv k fun s : ℝ ↦ φ (δ⁻¹ * s + (-c / δ))) =
      fun s ↦ iteratedDeriv k (fun u : ℝ ↦ φ (δ⁻¹ * u)) (s + (-c / δ) / δ⁻¹) := by
    have hshift : (fun s : ℝ ↦ φ (δ⁻¹ * s + (-c / δ))) =
        fun s ↦ (fun u : ℝ ↦ φ (δ⁻¹ * u)) (s + (-c / δ) * δ) := by
      ext s; dsimp only; rw [mul_add]; congr 2; field_simp [hδ.ne']
    rw [hshift]; ext s
    rw [iteratedDeriv_comp_add_const k (fun u : ℝ ↦ φ (δ⁻¹ * u)) (-c / δ * δ)]
    dsimp only; congr 2; field_simp [hδ.ne']
  have hmul : (iteratedDeriv k fun u : ℝ ↦ φ (δ⁻¹ * u)) =
      fun u ↦ (δ⁻¹) ^ k • iteratedDeriv k φ (δ⁻¹ * u) :=
    iteratedDeriv_comp_const_smul (hφ.of_le (by simp)) δ⁻¹
  rw [hadd, hmul]; dsimp only
  rw [smul_eq_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hδ),
    ← Real.norm_eq_abs (iteratedDeriv k φ _)]
  exact (mul_le_mul_of_nonneg_left (hbd _) (pow_nonneg (inv_pos.mpr hδ).le k)).trans_eq
    (mul_comm _ _)

/-- Rapid decay of wave-packet coefficients $c_{\theta, v}(g)$ away from the origin in
lattice coordinates $v \in \mathbb{Z}^n$ when $g \in C^N(\mathbb{R}^n)$. -/
theorem schrodingerWavePacket_coeff_rapid_decay (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℂ}, ContDiff ℝ N g →
      ∀ {B : ℝ}, 0 ≤ B →
      ∀ (θ v : Fin n → ℤ),
        (∀ k ≤ N, ∀ ξ ∈ schrodingerEnlargedCap n R θ, ‖iteratedFDeriv ℝ k g ξ‖ ≤ B) →
        ‖schrodingerWavePacketCoeff R g θ v‖ ≤
          C * B * (1 + ‖MeasureTheory.intModeToEuclid v‖) ^ (-(N : ℝ)) := by
  classical
  choose Ck hCk0 hCk_bd using fun k : Fin (N + 1) ↦ schrodingerUnitBump1D_iteratedDeriv_bound k.1
  let Bmax : ℝ := 1 + ∑ k : Fin (N + 1), Ck k
  have hBmax_pos : 0 < Bmax := by
    have : 0 ≤ ∑ k : Fin (N + 1), Ck k := Finset.sum_nonneg fun k _ ↦ hCk0 k
    linarith
  have hBmax_bd : ∀ k, k ≤ N → ∀ (t : ℝ), ‖iteratedDeriv k schrodingerUnitBump1D t‖ ≤ Bmax :=
    fun k hk t ↦ (hCk_bd ⟨k, Nat.lt_succ_of_le hk⟩ t).trans (by
      have hle : Ck ⟨k, Nat.lt_succ_of_le hk⟩ ≤ ∑ j : Fin (N + 1), Ck j :=
        Finset.single_le_sum (fun j _ ↦ hCk0 j) (Finset.mem_univ _)
      linarith)
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun {R} _hR {g} _ {B} _hB θ v hgB ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    rw [schrodingerWavePacketCoeff_def]
    simp only [pow_zero, inv_one, Complex.ofReal_one, one_mul]
    have h0mem : (0 : EuclideanSpace ℝ (Fin 0)) ∈ schrodingerEnlargedCap 0 R θ :=
      mem_schrodingerEnlargedCap_iff.mpr fun i ↦ i.elim0
    have h0bd := hgB 0 (Nat.zero_le N) 0 h0mem
    rw [norm_iteratedFDeriv_zero] at h0bd
    have hchi : ‖(schrodingerFreqPartition 0 R θ 0 : ℂ)‖ ≤ 1 := by
      simp [schrodingerFreqPartition_apply]
    have heq : ∫ ξ : EuclideanSpace ℝ (Fin 0),
        (schrodingerFreqPartition 0 R θ ξ : ℂ) * g ξ *
          Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter 0 R 0,
            ξ - schrodingerCapCenter 0 R θ⟫_ℝ) =
        (schrodingerFreqPartition 0 R θ 0 : ℂ) * g 0 := by
      have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 := by
        have h :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
            MeasurableSet.univ.nullMeasurableSet
        rw [Measure.real]
        rw [Set.preimage_univ] at h
        have hu : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1 := by
          rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) from by
              ext x; simp,
            Measure.pi_pi, Fintype.prod_empty]
        change (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ =
          (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ at h
        rw [h, hu]; norm_num
      have hsub : ∀ ξ : EuclideanSpace ℝ (Fin 0),
          (schrodingerFreqPartition 0 R θ ξ : ℂ) * g ξ *
            Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter 0 R 0,
              ξ - schrodingerCapCenter 0 R θ⟫_ℝ) =
          (schrodingerFreqPartition 0 R θ 0 : ℂ) * g 0 := fun ξ ↦ by
        have hinner0 : ⟪schrodingerSpatialCenter 0 R 0,
            (0 : EuclideanSpace ℝ (Fin 0)) - schrodingerCapCenter 0 R θ⟫_ℝ = 0 := by
          rw [Subsingleton.elim (schrodingerSpatialCenter 0 R 0) 0, inner_zero_left]
        rw [Subsingleton.elim ξ 0, hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          mul_one]
      simp_rw [hsub]
      rw [integral_const, Complex.real_smul, hvol1, Complex.ofReal_one, one_mul]
    have hint0 : MeasureTheory.intModeToEuclid (0 : Fin 0 → ℤ) = 0 := by
      ext i; exact i.elim0
    rw [heq, norm_mul, hint0, norm_zero, add_zero, Real.one_rpow, mul_one]
    calc ‖(schrodingerFreqPartition 0 R θ 0 : ℂ)‖ * ‖g 0‖
        ≤ 1 * B := mul_le_mul hchi h0bd (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  | succ m =>
    let Ksum : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * Bmax * Real.pi⁻¹ ^ i
    let C : ℝ := max 1 (Ksum * (1 + Real.sqrt (m + 1)) ^ N)
    refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun {R} hR {g} hg {B} hB θ v hgB ↦ ?_⟩
    have hR0 : 0 < R := by linarith
    have hδ := schrodingerCapScale_pos hR0
    have hL : 0 < (2 * schrodingerCapScale R) ^ (m + 1) := pow_pos (by positivity) _
    have hbase : ‖schrodingerWavePacketCoeff R g θ v‖ ≤ B := by
      rw [schrodingerWavePacketCoeff_def, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hL.le]
      let box : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
        {ξ | ∀ i, ξ i ∈ Set.Icc (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
          (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R)}
      have hbox_meas : MeasurableSet box := by
        rw [show box = ⋂ i : Fin (m + 1), (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ξ i) ⁻¹'
            Set.Icc (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
              (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R) from by
            ext ξ; simp only [Set.mem_iInter, Set.mem_preimage, box, Set.mem_ofPred_eq]]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) box =
          ENNReal.ofReal ((2 * schrodingerCapScale R) ^ (m + 1)) := by
        let e := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
        rw [show box = e ⁻¹' Set.univ.pi (fun i ↦ Set.Icc
            (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
            (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R)) from by
            ext ξ; simp only [Set.mem_preimage, Set.mem_univ_pi, box, e,
              MeasurableEquiv.toLp_symm_apply, Set.mem_ofPred_eq],
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m +
            1))).measure_preimage
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
        change (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
        have hlen : ∀ i : Fin (m + 1), (volume : Measure ℝ)
            (Set.Icc (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
              (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R)) =
            ENNReal.ofReal (2 * schrodingerCapScale R) := fun i ↦ by
          rw [Real.volume_Icc]; congr 1; ring
        simp_rw [hlen, Finset.prod_const, Finset.card_fin]
        exact (ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * schrodingerCapScale R) (m + 1)).symm
      have hsupp_box : ∀ ξ ∉ box,
          (schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
            Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
              ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ) = 0 := fun ξ hnot ↦ by
        have hnot_cap : ξ ∉ schrodingerCap (m + 1) R θ := fun hmem ↦ hnot fun i ↦ by
          have hi := abs_le.mp (mem_schrodingerCap_iff.mp hmem i); exact ⟨by linarith, by linarith⟩
        rw [schrodingerFreqPartition_eq_zero_of_notMem hR0 hnot_cap, Complex.ofReal_zero, zero_mul,
          zero_mul]
      have hpt_bd : ∀ ξ ∈ box,
          ‖(schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
            Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
              ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ)‖ ≤ B := fun ξ hξ ↦ by
        have hmem_en : ξ ∈ schrodingerEnlargedCap (m + 1) R θ :=
          mem_schrodingerEnlargedCap_iff.mpr fun i ↦ by
          rw [abs_le]; exact ⟨by linarith [(hξ i).1], by linarith [(hξ i).2]⟩
        have hg0 := hgB 0 (Nat.zero_le N) ξ hmem_en
        rw [norm_iteratedFDeriv_zero] at hg0
        rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ)]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (schrodingerFreqPartition_le_one θ ξ)).trans hg0
      have hint_eq : ∫ ξ, (schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
          Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
            ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ) =
          ∫ ξ in box, (schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
            Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
              ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ) := by
        rw [← integral_indicator hbox_meas]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        by_cases hm : ξ ∈ box
        · rw [Set.indicator_of_mem hm]
        · dsimp only; rw [Set.indicator_of_notMem hm, hsupp_box ξ hm]
      have hχ_cont : Continuous (schrodingerFreqPartition (m + 1) R θ) :=
        continuous_schrodingerFreqPartition (m + 1) R θ
      have hint_on : IntegrableOn (fun ξ ↦ (schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
          Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
            ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ)) box :=
        (((Complex.continuous_ofReal.comp hχ_cont).mul hg.continuous).mul
          (Complex.continuous_exp.comp (by fun_prop))).continuousOn.integrableOn_compact
          (by
            refine (isCompact_closedBall (schrodingerCapCenter (m + 1) R θ)
              (Real.sqrt (m + 1) * schrodingerCapScale R)).of_isClosed_subset
              (by
                rw [show box = ⋂ i : Fin (m + 1),
                    (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ξ i) ⁻¹'
                    Set.Icc (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
                      (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R) from by
                    ext ξ; simp only [Set.mem_iInter, Set.mem_preimage, box, Set.mem_ofPred_eq]]
                exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i))
              fun ξ hξ ↦ ?_
            rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) hδ.le), EuclideanSpace.norm_sq_eq, mul_pow,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
            calc ∑ i : Fin (m + 1), ‖ξ i - schrodingerCapCenter (m + 1) R θ i‖ ^ 2
                ≤ ∑ _ : Fin (m + 1), (schrodingerCapScale R) ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦ by
                    rw [Real.norm_eq_abs, sq_le_sq₀ (abs_nonneg _) hδ.le,
                      abs_le]; exact ⟨by linarith [(hξ i).1], by linarith [(hξ i).2]⟩
              _ = ((m : ℝ) + 1) * (schrodingerCapScale R) ^ 2 := by simp)
      rw [hint_eq]
      calc ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ *
            ‖∫ ξ in box, (schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
              Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
                ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ)‖
          ≤ ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ *
              ∫ ξ in box, ‖(schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
                Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
                  ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hL.le)
        _ ≤ ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ * ∫ _ in box, B := by
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_on.norm
              (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)) hbox_meas
              fun ξ hξ ↦ hpt_bd ξ hξ) (inv_nonneg.mpr hL.le)
        _ = B := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hvol,
              ENNReal.toReal_ofReal hL.le, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    by_cases hv0 : v = 0
    · subst hv0
      have hint0 : MeasureTheory.intModeToEuclid (0 : Fin (m + 1) → ℤ) = 0 := by
        ext i; simp
      rw [hint0, norm_zero, add_zero, Real.one_rpow, mul_one]
      exact hbase.trans (by simpa [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 (Ksum * (1 + Real.sqrt (m + 1)) ^ N)) hB)
    have hvi : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 ∧ ∀ j : Fin (m + 1), |v j| ≤ |v i₀| := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin (m + 1) ↦ |v i|)
        ⟨0, Finset.mem_univ _⟩
      refine ⟨i₀, fun h0 ↦ hv0 (funext fun j ↦ ?_), fun j ↦ hi₀ j (Finset.mem_univ j)⟩
      have hj := hi₀ j (Finset.mem_univ j); rw [h0, abs_zero] at hj
      exact abs_nonpos_iff.mp hj
    obtain ⟨i₀, hvi₀, hmax⟩ := hvi
    have hvi_ge1 : (1 : ℝ) ≤ |(v i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hvi₀
    have hnorm_v : ‖MeasureTheory.intModeToEuclid v‖ ≤ Real.sqrt (m + 1) * |(v i₀ : ℝ)| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
        EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
      calc ∑ i : Fin (m + 1), ‖(MeasureTheory.intModeToEuclid v) i‖ ^ 2
          ≤ ∑ _ : Fin (m + 1), |(v i₀ : ℝ)| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [MeasureTheory.intModeToEuclid_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hmax j) 2
        _ = ((m : ℝ) + 1) * |(v i₀ : ℝ)| ^ 2 := by simp
    have h1v : 1 + ‖MeasureTheory.intModeToEuclid v‖ ≤ (1 + Real.sqrt (m + 1)) * |(v i₀ : ℝ)| := by
      linarith
    let box' : Set (Fin m → ℝ) :=
      {y | ∀ j, y j ∈ Set.Icc
        (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) - schrodingerCapScale R)
        (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) + schrodingerCapScale R)}
    have hbox'_meas : MeasurableSet box' := by
      rw [show box' = ⋂ j : Fin m, (fun y : Fin m → ℝ ↦ y j) ⁻¹' Set.Icc
          (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) - schrodingerCapScale R)
          (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) + schrodingerCapScale R) from by
        ext y; simp only [Set.mem_iInter, Set.mem_preimage, box', Set.mem_ofPred_eq]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (measurable_pi_apply j)
    have hvol_box' : (volume : Measure (Fin m → ℝ)) box' =
        ENNReal.ofReal ((2 * schrodingerCapScale R) ^ m) := by
      rw [show box' = Set.univ.pi (fun j ↦ Set.Icc
          (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) - schrodingerCapScale R)
          (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) + schrodingerCapScale R)) from by
          ext y; simp only [Set.mem_univ_pi, box', Set.mem_ofPred_eq]]
      change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
      have hlen : ∀ j : Fin m, (volume : Measure ℝ)
          (Set.Icc (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) - schrodingerCapScale R)
            (schrodingerCapCenter (m + 1) R θ (i₀.succAbove j) + schrodingerCapScale R)) =
          ENNReal.ofReal (2 * schrodingerCapScale R) := fun j ↦ by
        rw [Real.volume_Icc]; congr 1; ring
      simp_rw [hlen, Finset.prod_const, Finset.card_fin]
      exact (ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * schrodingerCapScale R) m).symm
    let a := schrodingerCapCenter (m + 1) R θ i₀ - schrodingerCapScale R
    let b := schrodingerCapCenter (m + 1) R θ i₀ + schrodingerCapScale R
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hR_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR0 _
    let freq : ℝ := R ^ (1 / 2 : ℝ) * (v i₀ : ℝ)
    have hfreq : freq ≠ 0 := mul_ne_zero hR_pos.ne' (Int.cast_ne_zero.mpr hvi₀)
    have h1D_bd : ∀ y ∈ box',
        ‖∫ t in a..b, (schrodingerFreqPartition (m + 1) R θ
            (WithLp.toLp 2 (Fin.insertNth i₀ t y)) : ℂ) *
            g (WithLp.toLp 2 (Fin.insertNth i₀ t y)) *
            Complex.exp (Complex.I * ↑(freq * t))‖ ≤
          (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N := fun y hy ↦ by
      let x₀ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.insertNth i₀ 0 y)
      let d : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i₀ (1 : ℝ)
      have hd_norm : ‖d‖ = 1 := by simp [d]
      have hline : ∀ t : ℝ, WithLp.toLp 2 (Fin.insertNth i₀ t y) = x₀ + t • d := fun t ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [x₀, d]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp [x₀, d, hi]
      let φ : ℝ → ℂ := fun t ↦
        (schrodingerFreqPartition (m + 1) R θ (x₀ + t • d) : ℂ) * g (x₀ + t • d)
      have hφ_cd : ContDiff ℝ N φ := by
        have hχ : ContDiff ℝ ∞ (schrodingerFreqPartition (m + 1) R θ) :=
          contDiff_schrodingerFreqPartition (m + 1) R θ
        have hline_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ x₀ + t • d) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        exact ((Complex.ofRealCLM.contDiff.comp (hχ.comp hline_cd)).of_le (by simp)).mul
          (hg.comp (hline_cd.of_le (by simp)))
      have hφ_supp : tsupport φ ⊆ Set.Ioo a b := by
        refine Set.Subset.trans (closure_minimal (fun t ht ↦ ?_) (isClosed_Icc (a :=
          schrodingerCapCenter (m + 1) R θ i₀ - (3 / 4) * schrodingerCapScale R) (b :=
            schrodingerCapCenter (m + 1) R θ i₀ + (3 / 4) * schrodingerCapScale R)))
          (Set.Icc_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith))
        by_contra hnot; apply ht
        have h0 : schrodingerUnitBump1D ((t - schrodingerCapCenter (m + 1) R θ i₀) /
            schrodingerCapScale R) = 0 := by
          refine schrodingerUnitBump1D_eq_zero_of_abs_ge ?_
          rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hχ0 : schrodingerFreqPartition (m + 1) R θ (x₀ + t • d) = 0 := by
          rw [schrodingerFreqPartition_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hxi : (x₀ + t • d) i₀ = t := by
            rw [← hline t]; simp [Fin.insertNth_apply_same]
          rw [hxi]; exact h0
        dsimp only [φ]; rw [hχ0, Complex.ofReal_zero, zero_mul]
      -- Bound iteratedDeriv N φ t for t ∈ Icc a b
      have hφ_deriv_bd : ∀ t ∈ Set.uIcc a b, ‖iteratedDeriv N φ t‖ ≤
        Ksum * B * R ^ ((N : ℝ) / 2) := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        let fχ : ℝ → ℂ := fun s ↦ (schrodingerFreqPartition (m + 1) R θ (x₀ + s • d) : ℂ)
        let fg : ℝ → ℂ := fun s ↦ g (x₀ + s • d)
        have hχ_cd : ContDiff ℝ ∞ fχ :=
          Complex.ofRealCLM.contDiff.comp ((contDiff_schrodingerFreqPartition (m + 1) R θ).comp
            (contDiff_const.add (contDiff_id.smul contDiff_const)))
        have hg_cd : ContDiff ℝ N fg :=
          hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        have hmul_eq : φ = fχ * fg := rfl
        rw [hmul_eq, iteratedDeriv_mul (hχ_cd.of_le (by simp)).contDiffAt hg_cd.contDiffAt]
        have hfg_bd : ∀ j ≤ N, ‖iteratedDeriv j fg t‖ ≤ B := fun j hj ↦ by
          have hj_cd : ContDiff ℝ j fg := hg_cd.of_le (by exact_mod_cast hj)
          refine (norm_iteratedDeriv_comp_add_smul_le hd_norm
            (hg.of_le (by exact_mod_cast hj)) t).trans ?_
          refine hgB j hj (x₀ + t • d) (mem_schrodingerEnlargedCap_iff.mpr fun i ↦ ?_)
          rw [← hline t]
          by_cases hi : i = i₀
          · subst hi; simp only [Fin.insertNth_apply_same, abs_le]
            exact ⟨by dsimp [a] at ht; linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hi
            simp only [Fin.insertNth_apply_succAbove, abs_le]
            exact ⟨by linarith [(hy j').1], by linarith [(hy j').2]⟩
        have hfχ_bd : ∀ i ≤ N, ‖iteratedDeriv i fχ t‖ ≤
          Bmax * (Real.pi⁻¹ * R ^ (1 / 2 : ℝ)) ^ i := by
          intro i hi
          let c_rest : ℂ := ((∏ j ∈ Finset.univ.erase i₀,
              schrodingerUnitBump1D ((x₀ j - schrodingerCapCenter (m + 1) R θ j) /
                schrodingerCapScale R) : ℝ) : ℂ)
          have hfχ_eq : fχ = fun s ↦ c_rest *
              (schrodingerUnitBump1D ((s - schrodingerCapCenter (m + 1) R θ i₀) /
                schrodingerCapScale R) : ℂ) := by
            ext s
            dsimp only [fχ, c_rest]
            rw [schrodingerFreqPartition_apply,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have hs_eq : (x₀ + s • d) i₀ = s := by
              rw [← hline s]; simp [Fin.insertNth_apply_same]
            have hrest_eq : ∀ j ∈ Finset.univ.erase i₀, (x₀ + s • d) j = x₀ j := fun j hj ↦ by
              have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
              simp [d, hne]
            rw [hs_eq, Finset.prod_congr rfl fun j hj ↦ by rw [hrest_eq j hj], mul_comm,
              Complex.ofReal_mul]
          have hc_le : ‖c_rest‖ ≤ 1 := by
            dsimp only [c_rest]
            rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦
              schrodingerUnitBump1D_nonneg _)]
            exact prod_unitBump1D_le_one _ _ (fun _ _ ↦ schrodingerUnitBump1D_nonneg _)
              (fun _ _ ↦ schrodingerUnitBump1D_le_one _)
          have hbd_1d : ‖iteratedDeriv i (fun s : ℝ ↦ (schrodingerUnitBump1D
              ((s - schrodingerCapCenter (m + 1) R θ i₀) / schrodingerCapScale R) : ℂ)) t‖ ≤
              Bmax * (schrodingerCapScale R)⁻¹ ^ i :=
            iteratedDeriv_bump_affine_bound Bmax hBmax_pos.le contDiff_schrodingerUnitBump1D
              (hBmax_bd i hi) (schrodingerCapCenter (m + 1) R θ i₀) (schrodingerCapScale R) hδ t
          have h1 : iteratedDeriv i fχ t = c_rest * iteratedDeriv i (fun s : ℝ ↦
              (schrodingerUnitBump1D ((s - schrodingerCapCenter (m + 1) R θ i₀) /
                schrodingerCapScale R) : ℂ)) t := by
            have h1d_cd : ContDiff ℝ ∞ (fun s : ℝ ↦
                (schrodingerUnitBump1D ((s - schrodingerCapCenter (m + 1) R θ i₀) /
                  schrodingerCapScale R) : ℂ)) :=
              Complex.ofRealCLM.contDiff.comp (contDiff_schrodingerUnitBump1D.comp
                ((contDiff_id.sub contDiff_const).div_const _))
            rw [hfχ_eq]
            exact iteratedDeriv_const_smul (h1d_cd.of_le (by simp)).contDiffAt c_rest
          rw [h1, norm_mul]
          have hscale_eq : (schrodingerCapScale R)⁻¹ = Real.pi⁻¹ * R ^ (1 / 2 : ℝ) := by
            rw [schrodingerCapScale_apply, mul_inv, Real.rpow_neg hR0.le, inv_inv]
          calc ‖c_rest‖ * ‖iteratedDeriv i _ t‖
              ≤ 1 * (Bmax * (schrodingerCapScale R)⁻¹ ^ i) :=
                mul_le_mul hc_le hbd_1d (norm_nonneg _) zero_le_one
            _ = Bmax * (Real.pi⁻¹ * R ^ (1 / 2 : ℝ)) ^ i := by rw [one_mul, hscale_eq]
        calc ‖∑ i ∈ Finset.range (N + 1),
                (N.choose i : ℂ) * iteratedDeriv i fχ t * iteratedDeriv (N - i) fg t‖
            ≤ ∑ i ∈ Finset.range (N + 1),
                ‖(N.choose i : ℂ) * iteratedDeriv i fχ t * iteratedDeriv (N - i) fg t‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (N + 1),
                (N.choose i : ℝ) * (Bmax * (Real.pi⁻¹ * R ^ (1 / 2 : ℝ)) ^ i) * B := by
              refine Finset.sum_le_sum fun i hi_r ↦ ?_
              have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hfχ_bd i hi) (Nat.cast_nonneg _))
                (hfg_bd (N - i) (Nat.sub_le N i)) (norm_nonneg _) (by positivity)
          _ ≤ ∑ i ∈ Finset.range (N + 1),
                ((N.choose i : ℝ) * Bmax * Real.pi⁻¹ ^ i) * B * R ^ ((N : ℝ) / 2) := by
              refine Finset.sum_le_sum fun i hi_r ↦ ?_
              have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
              have hrpow_le : (R ^ (1 / 2 : ℝ)) ^ i ≤ R ^ ((N : ℝ) / 2) := by
                rw [← Real.rpow_natCast (R ^ (1 / 2 : ℝ)), ← Real.rpow_mul hR0.le]
                refine Real.rpow_le_rpow_of_exponent_le hR ?_
                have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
                linarith
              rw [mul_pow]
              calc (N.choose i : ℝ) * (Bmax * (Real.pi⁻¹ ^ i * (R ^ (1 / 2 : ℝ)) ^ i)) * B
                  = ((N.choose i : ℝ) * Bmax * Real.pi⁻¹ ^ i) * B * (R ^ (1 / 2 : ℝ)) ^ i := by
                    ring
                _ ≤ ((N.choose i : ℝ) * Bmax * Real.pi⁻¹ ^ i) * B * R ^ ((N : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ = Ksum * B * R ^ ((N : ℝ) / 2) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
      -- Apply 1D repeated IBP
      have hibp := intervalIntegral_exp_I_mul_mul_le hab hfreq N φ hφ_cd hφ_supp
      have hfreq_inv : |freq|⁻¹ ^ N = R ^ (-((N : ℝ) / 2)) * |(v i₀ : ℝ)|⁻¹ ^ N := by
        dsimp only [freq]
        rw [abs_mul, abs_of_pos hR_pos, mul_inv, mul_pow]
        congr 1
        rw [inv_pow, ← Real.rpow_natCast (R ^ (1 / 2 : ℝ)), ← Real.rpow_mul hR0.le,
          ← Real.rpow_neg hR0.le]; ring_nf
      calc ‖∫ t in a..b, schrodingerFreqPartition (m + 1) R θ
              (WithLp.toLp 2 (Fin.insertNth i₀ t y)) *
              g (WithLp.toLp 2 (Fin.insertNth i₀ t y)) *
              Complex.exp (Complex.I * ↑(freq * t))‖
          = ‖∫ t in a..b, φ t * Complex.exp (Complex.I * ↑(freq * t))‖ := by
            refine congrArg norm (intervalIntegral.integral_congr fun t _ ↦ ?_)
            simp only [φ, hline t]
        _ ≤ |freq|⁻¹ ^ N * ∫ t in a..b, ‖iteratedDeriv N φ t‖ := hibp
        _ ≤ |freq|⁻¹ ^ N * ∫ _ in a..b, Ksum * B * R ^ ((N : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab
              (((hφ_cd.continuous_iteratedDeriv N le_rfl).norm).intervalIntegrable _ _)
              intervalIntegrable_const fun t ht ↦ hφ_deriv_bd t (by rwa [Set.uIcc_of_le hab]))
              (by positivity)
        _ = (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N := by
            rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 2 * schrodingerCapScale R
              from by dsimp [a, b]; ring, hfreq_inv]
            have hrpow : R ^ (-((N : ℝ) / 2)) * R ^ ((N : ℝ) / 2) = 1 := by
              rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
            calc (R ^ (-((N : ℝ) / 2)) * |(v i₀ : ℝ)|⁻¹ ^ N) *
                  ((2 * schrodingerCapScale R) * (Ksum * B * R ^ ((N : ℝ) / 2)))
                = (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N *
                    (R ^ (-((N : ℝ) / 2)) * R ^ ((N : ℝ) / 2)) := by ring
              _ = (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N := by
                rw [hrpow, mul_one]
    -- Integrate h1D_bd over y ∈ box' via volume_preserving_piFinSuccAbove
    let F_int : EuclideanSpace ℝ (Fin (m + 1)) → ℂ := fun ξ ↦
      (schrodingerFreqPartition (m + 1) R θ ξ : ℂ) * g ξ *
        Complex.exp (Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
          ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ)
    have hF_cont : Continuous F_int :=
      ((Complex.continuous_ofReal.comp (continuous_schrodingerFreqPartition (m + 1) R θ)).mul
        hg.continuous).mul (Complex.continuous_exp.comp (by fun_prop))
    have hF_supp : HasCompactSupport F_int := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (schrodingerCapCenter (m + 1) R θ)
          (Real.sqrt (m + 1) * schrodingerCapScale R)) fun ξ hξ ↦ ?_
      have hmem : ξ ∈ schrodingerEnlargedCap (m + 1) R θ := by
        by_contra hnot; apply hξ
        have hnot_cap : ξ ∉ schrodingerCap (m + 1) R θ :=
          fun hmem ↦ hnot (mem_schrodingerEnlargedCap_iff.mpr fun i ↦
          (mem_schrodingerCap_iff.mp hmem i).trans (by linarith [schrodingerCapScale_pos hR0]))
        dsimp only [F_int]
        rw [schrodingerFreqPartition_eq_zero_of_notMem hR0 hnot_cap, Complex.ofReal_zero,
          zero_mul, zero_mul]
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hδ.le), EuclideanSpace.norm_sq_eq, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
      calc ∑ i : Fin (m + 1), ‖ξ i - schrodingerCapCenter (m + 1) R θ i‖ ^ 2
          ≤ ∑ _ : Fin (m + 1), (schrodingerCapScale R) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
                (mem_schrodingerEnlargedCap_iff.mp hmem i) 2
        _ = ((m : ℝ) + 1) * (schrodingerCapScale R) ^ 2 := by simp
    have hF_int : Integrable F_int volume := hF_cont.integrable_of_hasCompactSupport hF_supp
    have hF_fubini : ∫ ξ, F_int ξ =
        ∫ y : Fin m → ℝ, ∫ t : ℝ, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y)) := by
      rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m +
        1))).symm.integral_comp'
        (g := fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ F_int ξ)]
      dsimp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm.integral_comp'
        (g := fun x : Fin (m + 1) → ℝ ↦ F_int (WithLp.toLp 2 x))]
      have hint_e : Integrable (fun x : Fin (m + 1) → ℝ ↦ F_int (WithLp.toLp 2 x)) volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m +
          1))).symm.integrable_comp_emb
          (MeasurableEquiv.measurableEmbedding _) |>.mpr hF_int
      have hint_p : Integrable (fun z : ℝ × (Fin m → ℝ) ↦
          F_int (WithLp.toLp 2 (Fin.insertNth i₀ z.1 z.2))) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm.integrable_comp_emb
          (MeasurableEquiv.measurableEmbedding _) |>.mpr hint_e
      exact integral_prod_symm _ hint_p
    have hslice_eq : ∀ y : Fin m → ℝ,
        ‖∫ t : ℝ, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y))‖ ≤
          if y ∈ box' then (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N else 0 :=
      fun y ↦ by
        by_cases hy : y ∈ box'
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          let c_y : ℝ := ∑ j : Fin m, schrodingerSpatialCenter (m + 1) R v (i₀.succAbove j) *
            (y j - schrodingerCapCenter (m + 1) R θ (i₀.succAbove j))
          let c₀ : ℝ := -freq * schrodingerCapCenter (m + 1) R θ i₀ + c_y
          have hphase : ∀ t : ℝ, ⟪schrodingerSpatialCenter (m + 1) R v,
              WithLp.toLp 2 (Fin.insertNth i₀ t y) - schrodingerCapCenter (m + 1) R θ⟫_ℝ =
              freq * t + c₀ := fun t ↦ by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp only [star_trivial]
            rw [Fin.sum_univ_succAbove _ i₀]
            simp only [PiLp.sub_apply, Fin.insertNth_apply_same,
              Fin.insertNth_apply_succAbove, schrodingerSpatialCenter_apply]
            dsimp [freq, c₀, c_y]; simp only [schrodingerSpatialCenter_apply]
            have hsum_mul : ∑ x : Fin m, (y x -
                schrodingerCapCenter (m + 1) R θ (i₀.succAbove x)) *
                (R ^ (1 / 2 : ℝ) * (v (i₀.succAbove x) : ℝ)) =
                ∑ x : Fin m, R ^ (1 / 2 : ℝ) * (v (i₀.succAbove x) : ℝ) *
                  (y x - schrodingerCapCenter (m + 1) R θ (i₀.succAbove x)) :=
              Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
            linarith [hsum_mul]
          have hI_eq : ∫ t : ℝ, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y)) =
              Complex.exp (Complex.I * ↑c₀) * ∫ t in a..b,
                (schrodingerFreqPartition (m + 1) R θ (WithLp.toLp 2 (Fin.insertNth i₀ t y)) : ℂ) *
                  g (WithLp.toLp 2 (Fin.insertNth i₀ t y)) *
                  Complex.exp (Complex.I * ↑(freq * t)) := by
            have hvan : ∀ t ∉ Set.Ioc a b, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y)) = 0 :=
              fun t ht ↦ by
                have hnot_cap : WithLp.toLp 2 (Fin.insertNth i₀ t y) ∉
                    schrodingerCap (m + 1) R θ := fun hmem ↦ ht (by
                  have hi := abs_le.mp (mem_schrodingerCap_iff.mp hmem i₀)
                  simp only [Fin.insertNth_apply_same] at hi
                  exact ⟨by dsimp [a]; linarith [hi.1], by dsimp [b]; linarith [hi.2]⟩)
                dsimp only [F_int]
                rw [schrodingerFreqPartition_eq_zero_of_notMem hR0 hnot_cap, Complex.ofReal_zero,
                  zero_mul, zero_mul]
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
              ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            dsimp only [F_int]; rw [hphase t, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
          rw [hI_eq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact h1D_bd y hy
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
          have hzero : ∀ t : ℝ, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y)) = 0 := fun t ↦ by
            have hnot_cap : WithLp.toLp 2 (Fin.insertNth i₀ t y) ∉
                schrodingerCap (m + 1) R θ := fun hmem ↦ hy fun j ↦ by
              have hj := abs_le.mp (mem_schrodingerCap_iff.mp hmem (i₀.succAbove j))
              simp only [Fin.insertNth_apply_succAbove] at hj
              exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
            dsimp only [F_int]
            rw [schrodingerFreqPartition_eq_zero_of_notMem hR0 hnot_cap, Complex.ofReal_zero,
              zero_mul, zero_mul]
          simp [hzero]
    have hcoeff_bd : ‖schrodingerWavePacketCoeff R g θ v‖ ≤
        Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N := by
      rw [schrodingerWavePacketCoeff_def, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hL.le]
      change ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ * ‖∫ ξ, F_int ξ‖ ≤ _
      rw [hF_fubini]
      have hbox'_lt : (volume : Measure (Fin m → ℝ)) box' < ⊤ := by
        rw [hvol_box']; exact ENNReal.ofReal_lt_top
      have hint_y : Integrable (fun y : Fin m → ℝ ↦
          ∫ t : ℝ, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y))) volume := by
        have hint_e : Integrable (fun x : Fin (m + 1) → ℝ ↦ F_int (WithLp.toLp 2 x)) volume :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m +
            1))).symm.integrable_comp_emb
            (MeasurableEquiv.measurableEmbedding _) |>.mpr hF_int
        have hint_p : Integrable (fun z : ℝ × (Fin m → ℝ) ↦
            F_int (WithLp.toLp 2 (Fin.insertNth i₀ z.1 z.2))) volume :=
          (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm.integrable_comp_emb
            (MeasurableEquiv.measurableEmbedding _) |>.mpr hint_e
        exact hint_p.integral_prod_right
      have hint_ind : Integrable (fun y : Fin m → ℝ ↦
          if y ∈ box' then (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N else 0)
          volume := by
        rw [show (fun y : Fin m → ℝ ↦
            if y ∈ box' then (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N else 0) =
            box'.indicator (fun _ ↦
              (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N) from
          funext fun y ↦ by by_cases h : y ∈ box' <;> simp [h]]
        exact (integrableOn_const (C := 2 * schrodingerCapScale R * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N)
          hbox'_lt.ne).integrable_indicator hbox'_meas
      calc ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ *
            ‖∫ y : Fin m → ℝ, ∫ t : ℝ, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y))‖
          ≤ ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ *
              ∫ y : Fin m → ℝ, ‖∫ t : ℝ, F_int (WithLp.toLp 2 (Fin.insertNth i₀ t y))‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hL.le)
        _ ≤ ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ *
              ∫ y : Fin m → ℝ, if y ∈ box'
                then (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N else 0 :=
            mul_le_mul_of_nonneg_left (integral_mono hint_y.norm hint_ind hslice_eq)
              (inv_nonneg.mpr hL.le)
        _ = ((2 * schrodingerCapScale R) ^ (m + 1))⁻¹ *
              ((2 * schrodingerCapScale R) ^ m *
                ((2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N)) := by
            rw [show (fun y : Fin m → ℝ ↦ if y ∈ box'
                then (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N else 0) =
                box'.indicator (fun _ ↦
                  (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N) from
                funext fun y ↦ by by_cases h : y ∈ box' <;> simp [h],
              integral_indicator hbox'_meas,
              show ∫ y in box', (2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N =
                (volume.real box') *
                  ((2 * schrodingerCapScale R) * Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N) from by
                rw [setIntegral_const, smul_eq_mul],
              Measure.real, hvol_box', ENNReal.toReal_ofReal (by positivity)]
        _ = Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N := by
            rw [pow_succ]; field_simp [hδ.ne']
    have hrpow_v : |(v i₀ : ℝ)|⁻¹ ^ N ≤ (1 + Real.sqrt (m + 1)) ^ N *
        (1 + ‖MeasureTheory.intModeToEuclid v‖) ^ (-(N : ℝ)) := by
      have hpos1 : 0 < 1 + ‖MeasureTheory.intModeToEuclid v‖ := by positivity
      rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← inv_pow]
      calc |(v i₀ : ℝ)|⁻¹ ^ N
          = ((1 + Real.sqrt (m + 1)) * ((1 + Real.sqrt (m + 1)) * |(v i₀ : ℝ)|)⁻¹) ^ N := by
            congr 1; field_simp [(by positivity : 0 < 1 + Real.sqrt (m + 1))]
        _ ≤ ((1 + Real.sqrt (m + 1)) * (1 + ‖MeasureTheory.intModeToEuclid v‖)⁻¹) ^ N :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (inv_anti₀ hpos1 h1v) (by positivity)) N
        _ = (1 + Real.sqrt (m + 1)) ^ N * (1 + ‖MeasureTheory.intModeToEuclid v‖)⁻¹ ^ N :=
            mul_pow _ _ N
    calc ‖schrodingerWavePacketCoeff R g θ v‖
        ≤ Ksum * B * |(v i₀ : ℝ)|⁻¹ ^ N := hcoeff_bd
      _ ≤ Ksum * B * ((1 + Real.sqrt (m + 1)) ^ N *
            (1 + ‖MeasureTheory.intModeToEuclid v‖) ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_v (by positivity)
      _ = (Ksum * (1 + Real.sqrt (m + 1)) ^ N) * B *
            (1 + ‖MeasureTheory.intModeToEuclid v‖) ^ (-(N : ℝ)) := by ring
      _ ≤ C * B * (1 + ‖MeasureTheory.intModeToEuclid v‖) ^ (-(N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
            (by positivity)


end RapidDecayAndTubeLocalization

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
