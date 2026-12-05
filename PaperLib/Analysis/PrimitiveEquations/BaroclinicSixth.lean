module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPEEnergy
public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicSobolev
public import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall

/-!
# Cao–Titi Stage 2: Baroclinic `L⁶` Spectral Identity and Component Bounds

This module establishes the spectral decomposition and instantaneous spatial integral bounds
needed for the Cao–Titi Stage 2 baroclinic `L⁶` estimate on the 3D periodic box:
1. Baroclinic (`modeBaroclinic`), zero-mean barotropic (`barotropicZeroMean`), and vertical
   Reynolds-average (`reynoldsCoeff`) Fourier projections, together with their Hermitian symmetry
   and spatial evaluation identities.
2. Exact mode-by-mode spectral decomposition `peBaroclinic_mode_eq` of the baroclinic projection
   of `peModalRHS`, showing that the barotropic pressure drops out and horizontal convection
   splits into 3D divergence-free advection, barotropic stretching, and the vertical Reynolds
   average.
3. Componentwise instantaneous `L⁶` integral estimates on `periodicBox L₁ L₂ h`: viscosity
   dissipation (`l6_visc_term_le`), vanishing of 3D divergence-free advection
   (`l6_advect_term_eq_zero`), barotropic stretching (`l6_stretching_term_le`), and
   Reynolds-average bounds (`l6_reynolds_term_le`) via integration by parts, vertical Chebyshev
   `integral_Ioo_sq_mul_pow_four_le`, anisotropic `L² × L⁶` trace
   `integral_periodicRect_vertSq_mul_vertSix_le`, and `young_three_nine`, together with the
   explicit Grönwall growth-rate constant `l6GrowthRate`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.PDE

@[expose] public section

noncomputable section

section BaroclinicProjections

/-- Baroclinic (`k₂ ≠ 0`) spectral projection of a 3D Fourier coefficient field. -/
def modeBaroclinic (a : Mode3 → ℂ) : Mode3 → ℂ :=
  fun k ↦ if k 2 = 0 then 0 else a k

@[simp]
theorem modeBaroclinic_apply (a : Mode3 → ℂ) (k : Mode3) :
    modeBaroclinic a k = if k 2 = 0 then 0 else a k := rfl

theorem modeBaroclinic_zero (a : Mode3 → ℂ) :
    modeBaroclinic a 0 = 0 := by
  simp [modeBaroclinic]

/-- Zero-mean barotropic (`k₂ = 0 ∧ k ≠ 0`) spectral projection of a 3D Fourier field. -/
def barotropicZeroMean (a : Mode3 → ℂ) : Mode3 → ℂ :=
  fun k ↦ if k 2 = 0 ∧ k ≠ 0 then a k else 0

@[simp]
theorem barotropicZeroMean_apply (a : Mode3 → ℂ) (k : Mode3) :
    barotropicZeroMean a k = if k 2 = 0 ∧ k ≠ 0 then a k else 0 := rfl

theorem barotropicZeroMean_zero (a : Mode3 → ℂ) :
    barotropicZeroMean a 0 = 0 := by
  simp [barotropicZeroMean]

/-- Vertical Reynolds average Fourier coefficients: barotropic (`k₂ = 0`) projection of the
product `vt j * vt i`. -/
def reynoldsCoeff (vt : Fin 2 → Mode3 → ℂ) (j i : Fin 2) : Mode3 → ℂ :=
  fun k ↦ if k 2 = 0 then fourierConv (vt j) (vt i) k else 0

@[simp]
theorem reynoldsCoeff_apply (vt : Fin 2 → Mode3 → ℂ) (j i : Fin 2) (k : Mode3) :
    reynoldsCoeff vt j i k = if k 2 = 0 then fourierConv (vt j) (vt i) k else 0 := rfl

theorem modeBaroclinic_herm {a : Mode3 → ℂ} (ha : ∀ k, a (-k) = starRingEnd ℂ (a k)) :
    ∀ k : Mode3, modeBaroclinic a (-k) = starRingEnd ℂ (modeBaroclinic a k) := by
  intro k
  simp only [modeBaroclinic_apply, Pi.neg_apply, neg_eq_zero]
  split_ifs
  · simp
  · exact ha k

theorem barotropicZeroMean_herm {a : Mode3 → ℂ} (ha : ∀ k, a (-k) = starRingEnd ℂ (a k)) :
    ∀ k : Mode3, barotropicZeroMean a (-k) = starRingEnd ℂ (barotropicZeroMean a k) := by
  intro k
  simp only [barotropicZeroMean_apply, Pi.neg_apply, neg_eq_zero, ne_eq]
  split_ifs
  · exact ha k
  · simp

theorem modeBaroclinic_norm_le (a : Mode3 → ℂ) (k : Mode3) :
    ‖modeBaroclinic a k‖ ≤ ‖a k‖ := by
  simp only [modeBaroclinic_apply]
  split_ifs
  · simp
  · exact le_rfl

theorem barotropicZeroMean_norm_le (a : Mode3 → ℂ) (k : Mode3) :
    ‖barotropicZeroMean a k‖ ≤ ‖a k‖ := by
  simp only [barotropicZeroMean_apply]
  split_ifs
  · exact le_rfl
  · simp

theorem summable_modeWeight_modeBaroclinic {L₁ L₂ h : ℝ} {s : ℕ} {a : Mode3 → ℂ}
    (ha : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) :
    Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖modeBaroclinic a k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (modeBaroclinic_norm_le a k) 2) (modeWeight_pos s k).le) ha

theorem summable_modeWeight_barotropicZeroMean {L₁ L₂ h : ℝ} {s : ℕ} {a : Mode3 → ℂ}
    (ha : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2) :
    Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖barotropicZeroMean a k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (barotropicZeroMean_norm_le a k) 2) (modeWeight_pos s k).le)
    ha

theorem reynoldsCoeff_herm {vt : Fin 2 → Mode3 → ℂ}
    (hvt : ∀ i k, vt i (-k) = starRingEnd ℂ (vt i k)) (j i : Fin 2) :
    ∀ k : Mode3, reynoldsCoeff vt j i (-k) = starRingEnd ℂ (reynoldsCoeff vt j i k) := by
  intro k
  simp only [reynoldsCoeff_apply, Pi.neg_apply, neg_eq_zero]
  split_ifs
  · exact fourierConv_herm (hvt j) (hvt i) k
  · simp

theorem fourierDerivCoeff_barotropicZeroMean_two (L₁ L₂ h : ℝ) (a : Mode3 → ℂ) :
    fourierDerivCoeff L₁ L₂ h 2 (barotropicZeroMean a) = 0 := by
  ext k
  simp only [fourierDerivCoeff_def, barotropicZeroMean_apply, Pi.zero_apply]
  split_ifs with hk
  · rw [modeFreq_two, hk.1]; simp
  · simp

theorem fourierEval_barotropicZeroMean_slabJoin {L₁ L₂ h : ℝ} {a : Mode3 → ℂ}
    (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    fourierEval L₁ L₂ h (barotropicZeroMean a) (slabJoin y z) =
      fourierEval L₁ L₂ h (barotropicZeroMean a) (slabJoin y 0) := by
  simp only [fourierEval_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [barotropicZeroMean_apply]
  split_ifs with hk
  · congr 1
    change Complex.exp (Complex.I *
        ((∑ j : Fin 3, modeFreq L₁ L₂ h k j * (slabJoin y z) j : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
        ((∑ j : Fin 3, modeFreq L₁ L₂ h k j * (slabJoin y 0) j : ℝ) : ℂ))
    simp only [Fin.sum_univ_three, slabJoin_apply_zero, slabJoin_apply_one, slabJoin_apply_two,
      modeFreq_two, hk.1, Int.cast_zero, mul_zero, zero_div, zero_mul]
  · simp

theorem fourierEval_reynoldsCoeff_slabJoin {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {vt : Fin 2 → Mode3 → ℂ} (hvt_herm : ∀ i k, vt i (-k) = starRingEnd ℂ (vt i k))
    (hvt2 : ∀ i, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖vt i k‖ ^ 2)
    (j i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    fourierEval L₁ L₂ h (reynoldsCoeff vt j i) (slabJoin y z) =
      (2 * h)⁻¹ * ∫ z' in Ioo (-h) h,
        fourierEval L₁ L₂ h (vt j) (slabJoin y z') *
          fourierEval L₁ L₂ h (vt i) (slabJoin y z') := by
  have hvt_l1 : ∀ m, Summable fun k : Mode3 ↦ ‖vt m k‖ :=
    fun m ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hvt2 m)
  have hconv_l1 : Summable fun k : Mode3 ↦ ‖fourierConv (vt j) (vt i) k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (hvt2 j) (hvt2 i)).1
  have hbar := fourierEval_barotropic_eq_vertAvg (L₁ := L₁) (L₂ := L₂) hh hconv_l1 y z
  have heq : reynoldsCoeff vt j i = fun k ↦ if k 2 = 0 then fourierConv (vt j) (vt i) k else 0 :=
    rfl
  rw [heq, hbar]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun z' _ ↦ ?_
  exact (fourierEval_mul (hvt_herm j) (hvt_herm i) (hvt_l1 j) (hvt_l1 i) (slabJoin y z')).symm

end BaroclinicProjections

section BaroclinicIdentity

/-- Exact mode-by-mode algebraic Fourier identity for the baroclinic projection of `peModalRHS`.
The barotropic Leray pressure drops out and the horizontal convection splits into 3D divergence-free
advection, barotropic stretching, and the horizontal divergence of the vertical Reynolds average. -/
theorem peBaroclinic_mode_eq {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ} (hh : 0 < h)
    {a : Fin 2 → Mode3 → ℂ}
    (ha3 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a i k‖ ^ 2)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (i : Fin 2) (k : Mode3) :
    let vt : Fin 2 → Mode3 → ℂ := fun j ↦ modeBaroclinic (a j)
    let vb : Fin 2 → Mode3 → ℂ := fun j ↦ barotropicZeroMean (a j)
    let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
    modeBaroclinic (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i) k =
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * vt i k -
      coriolisCoeff γ vt i k -
      convect3DCoeff L₁ L₂ h a w (vt i) k -
      convect3DCoeff L₁ L₂ h vt 0 (vb i) k +
      fourierDerivCoeff L₁ L₂ h 0 (reynoldsCoeff vt 0 i) k +
      fourierDerivCoeff L₁ L₂ h 1 (reynoldsCoeff vt 1 i) k := by
  intro vt vb w
  have ha0 : ∀ j : Fin 2, Summable fun m : Mode3 ↦ ‖a j m‖ ^ 2 := fun j ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (by decide : 0 ≤ 3) (ha3 j)
  have hvt0 : ∀ j : Fin 2, Summable fun m : Mode3 ↦ ‖vt j m‖ ^ 2 := fun j ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun m ↦ pow_le_pow_left₀ (norm_nonneg _) (modeBaroclinic_norm_le _ m) 2) (ha0 j)
  have ha1 : ∀ j : Fin 2, Summable fun m : Mode3 ↦ modeFreqSq L₁ L₂ h m * ‖a j m‖ ^ 2 := fun j ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right (by rw [modeWeight_def, pow_one]; linarith)
        (sq_nonneg _))
      (summable_modeWeight_mono (by decide : 1 ≤ 3) (ha3 j))
  have hw0 : Summable fun m : Mode3 ↦ ‖w m‖ ^ 2 := (baroclinic_l2_le_freq hh ha1).1
  have hdv1 : ∀ j : Fin 3, Summable fun m : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h j (vt i) m‖ ^ 2 :=
    fun j ↦ by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (by decide : 0 ≤ 2)
          (summable_modeWeight_fourierDerivCoeff (s := 2) j
            (summable_modeWeight_modeBaroclinic (ha3 i)))
  have hdb1 : ∀ j : Fin 3, Summable fun m : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h j (vb i) m‖ ^ 2 :=
    fun j ↦ by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (by decide : 0 ≤ 2)
          (summable_modeWeight_fourierDerivCoeff (s := 2) j
            (summable_modeWeight_barotropicZeroMean (ha3 i)))
  have hprod_l1 : ∀ {f g : Mode3 → ℂ},
      (Summable fun m : Mode3 ↦ ‖f m‖ ^ 2) → (Summable fun m : Mode3 ↦ ‖g m‖ ^ 2) →
      Summable fun m : Mode3 ↦ f m * g (k - m) := fun {f g} hf hg ↦ by
    have hshift : Summable fun m : Mode3 ↦ ‖g (k - m)‖ ^ 2 := by
      have heq : (fun m : Mode3 ↦ ‖g (k - m)‖ ^ 2) =
          (fun m : Mode3 ↦ ‖g m‖ ^ 2) ∘ (Equiv.subLeft k) := rfl
      rw [heq]; exact (Equiv.subLeft k).summable_iff.mpr hg
    refine Summable.of_norm_bounded ((hf.add hshift).mul_left (1 / 2)) fun m ↦ ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖f m‖ - ‖g (k - m)‖)]
  by_cases hk : k 2 = 0
  · simp only [modeBaroclinic_apply, hk, ↓reduceIte, vt, mul_zero]
    have hcor0 : coriolisCoeff γ (fun j ↦ modeBaroclinic (a j)) i k = 0 := by
      fin_cases i
      · simp [coriolisCoeff_zero, modeBaroclinic_apply, hk]
      · simp [coriolisCoeff_one, modeBaroclinic_apply, hk]
    have hvb0 : convect3DCoeff L₁ L₂ h (fun j ↦ modeBaroclinic (a j)) 0 (vb i) k = 0 := by
      rw [convect3DCoeff_def]
      have hz0 : ∀ r : Fin 2, fourierConv (modeBaroclinic (a r))
          (fourierDerivCoeff L₁ L₂ h r.castSucc (vb i)) k = 0 := fun r ↦ by
        rw [fourierConv_def]
        have hzero : (fun m : Mode3 ↦ modeBaroclinic (a r) m *
            fourierDerivCoeff L₁ L₂ h r.castSucc (vb i) (k - m)) = fun _ ↦ 0 := by
          ext m
          simp only [modeBaroclinic_apply, fourierDerivCoeff_def, vb,
            barotropicZeroMean_apply, Pi.sub_apply]
          by_cases hm : m 2 = 0
          · simp [hm]
          · have hkm : k 2 - m 2 ≠ 0 := by omega
            simp [hkm]
        rw [hzero, tsum_zero]
      have hz2 : fourierConv (0 : Mode3 → ℂ) (fourierDerivCoeff L₁ L₂ h 2 (vb i)) k = 0 := by
        rw [fourierConv_def]; simp
      have h0 := hz0 0; have h1 := hz0 1
      simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
      rw [h0, h1, hz2]; ring
    have hconv_eq : convect3DCoeff L₁ L₂ h a w (modeBaroclinic (a i)) k =
        fourierDerivCoeff L₁ L₂ h 0 (reynoldsCoeff (fun j ↦ modeBaroclinic (a j)) 0 i) k +
        fourierDerivCoeff L₁ L₂ h 1 (reynoldsCoeff (fun j ↦ modeBaroclinic (a j)) 1 i) k := by
      rw [convect3DCoeff_def, fourierConv_def, fourierConv_def, fourierConv_def]
      have hs0 := hprod_l1 (ha0 0) (hdv1 0)
      have hs1 := hprod_l1 (ha0 1) (hdv1 1)
      have hs2 := hprod_l1 hw0 (hdv1 2)
      change (∑' m : Mode3, a 0 m * fourierDerivCoeff L₁ L₂ h 0 (vt i) (k - m)) +
          (∑' m : Mode3, a 1 m * fourierDerivCoeff L₁ L₂ h 1 (vt i) (k - m)) +
          (∑' m : Mode3, w m * fourierDerivCoeff L₁ L₂ h 2 (vt i) (k - m)) = _
      rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
      have hr0 := (hprod_l1 (hvt0 0) (hvt0 i)).mul_left (Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ))
      have hr1 := (hprod_l1 (hvt0 1) (hvt0 i)).mul_left (Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ))
      simp only [fourierDerivCoeff_def, reynoldsCoeff_apply, hk, ↓reduceIte, fourierConv_def,
        ← tsum_mul_left]
      change _ = (∑' m : Mode3, Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ) * (vt 0 m * vt i (k - m))) +
          (∑' m : Mode3, Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ) * (vt 1 m * vt i (k - m)))
      rw [← hr0.tsum_add hr1]
      refine tsum_congr fun m ↦ ?_
      have hdiv_m := baroclinic_div3D_eq_zero hh hdiv m
      have hfreq_sub : ∀ r : Fin 3,
          (modeFreq L₁ L₂ h (k - m) r : ℂ) =
            (modeFreq L₁ L₂ h k r : ℂ) - (modeFreq L₁ L₂ h m r : ℂ) := fun r ↦ by
        have h1 : modeFreq L₁ L₂ h (k - m) r = modeFreq L₁ L₂ h k r - modeFreq L₁ L₂ h m r := by
          rw [sub_eq_add_neg, modeFreq_add, modeFreq_neg, sub_eq_add_neg]
        exact_mod_cast h1
      have hξk2 : (modeFreq L₁ L₂ h k 2 : ℂ) = 0 := by rw [modeFreq_two, hk]; simp
      have halg : a 0 m * (Complex.I * (modeFreq L₁ L₂ h (k - m) 0 : ℂ) * vt i (k - m)) +
          a 1 m * (Complex.I * (modeFreq L₁ L₂ h (k - m) 1 : ℂ) * vt i (k - m)) +
          w m * (Complex.I * (modeFreq L₁ L₂ h (k - m) 2 : ℂ) * vt i (k - m)) =
          Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ) * (a 0 m * vt i (k - m)) +
          Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ) * (a 1 m * vt i (k - m)) := by
        rw [hfreq_sub 0, hfreq_sub 1, hfreq_sub 2, hξk2, zero_sub]
        have hzero : Complex.I * vt i (k - m) *
            ((modeFreq L₁ L₂ h m 0 : ℂ) * a 0 m + (modeFreq L₁ L₂ h m 1 : ℂ) * a 1 m +
              (modeFreq L₁ L₂ h m 2 : ℂ) * w m) = 0 := by
          rw [hdiv_m, mul_zero]
        linear_combination -hzero
      rw [halg]
      by_cases hm : m 2 = 0
      · have hkm : (k - m) 2 = 0 := by simp only [Pi.sub_apply]; omega
        simp [vt, modeBaroclinic_apply, hm, hkm]
      · simp [vt, modeBaroclinic_apply, hm]
    rw [hcor0, hvb0, hconv_eq]
    ring
  · simp only [modeBaroclinic_apply, hk, ↓reduceIte, peModalRHS_def, leray2D_apply,
      pePressureCoeff_of_ne_zero L₁ L₂ h hk, fourierDerivCoeff_def, reynoldsCoeff_apply,
      mul_zero, add_zero]
    have hcor_eq : coriolisCoeff γ vt i k = coriolisCoeff γ a i k := by
      fin_cases i <;> simp [coriolisCoeff_zero, coriolisCoeff_one, vt, modeBaroclinic_apply, hk]
    have hderiv_split : ∀ r : Fin 3, ∀ m : Mode3,
        fourierDerivCoeff L₁ L₂ h r (a i) m =
          fourierDerivCoeff L₁ L₂ h r (vt i) m + fourierDerivCoeff L₁ L₂ h r (vb i) m := by
      intro r m
      simp only [fourierDerivCoeff_def, vt, vb, modeBaroclinic_apply, barotropicZeroMean_apply]
      by_cases hm2 : m 2 = 0
      · by_cases hm0 : m = 0
        · subst hm0; simp [modeFreq_zero]
        · simp [hm2, hm0]
      · simp [hm2]
    have hconv_split : convect3DCoeff L₁ L₂ h a w (a i) k =
        convect3DCoeff L₁ L₂ h a w (vt i) k + convect3DCoeff L₁ L₂ h vt 0 (vb i) k := by
      rw [convect3DCoeff_def, convect3DCoeff_def, convect3DCoeff_def]
      have h0 : fourierConv (a 0) (fourierDerivCoeff L₁ L₂ h 0 (a i)) k =
          fourierConv (a 0) (fourierDerivCoeff L₁ L₂ h 0 (vt i)) k +
          fourierConv (vt 0) (fourierDerivCoeff L₁ L₂ h 0 (vb i)) k := by
        rw [fourierConv_def, fourierConv_def, fourierConv_def,
          ← (hprod_l1 (ha0 0) (hdv1 0)).tsum_add (hprod_l1 (hvt0 0) (hdb1 0))]
        refine tsum_congr fun m ↦ ?_
        rw [hderiv_split 0 (k - m), mul_add]
        congr 1
        simp only [fourierDerivCoeff_def, vb, vt, barotropicZeroMean_apply, modeBaroclinic_apply]
        by_cases hkm : (k - m) 2 = 0 ∧ k - m ≠ 0
        · have hm2 : m 2 ≠ 0 := by
            have := hkm.1; simp only [Pi.sub_apply] at this; omega
          simp [hkm, hm2]
        · simp only [hkm, ↓reduceIte, mul_zero]
      have h1 : fourierConv (a 1) (fourierDerivCoeff L₁ L₂ h 1 (a i)) k =
          fourierConv (a 1) (fourierDerivCoeff L₁ L₂ h 1 (vt i)) k +
          fourierConv (vt 1) (fourierDerivCoeff L₁ L₂ h 1 (vb i)) k := by
        rw [fourierConv_def, fourierConv_def, fourierConv_def,
          ← (hprod_l1 (ha0 1) (hdv1 1)).tsum_add (hprod_l1 (hvt0 1) (hdb1 1))]
        refine tsum_congr fun m ↦ ?_
        rw [hderiv_split 1 (k - m), mul_add]
        congr 1
        simp only [fourierDerivCoeff_def, vb, vt, barotropicZeroMean_apply, modeBaroclinic_apply]
        by_cases hkm : (k - m) 2 = 0 ∧ k - m ≠ 0
        · have hm2 : m 2 ≠ 0 := by
            have := hkm.1; simp only [Pi.sub_apply] at this; omega
          simp [hkm, hm2]
        · simp only [hkm, ↓reduceIte, mul_zero]
      have h2 : fourierConv w (fourierDerivCoeff L₁ L₂ h 2 (a i)) k =
          fourierConv w (fourierDerivCoeff L₁ L₂ h 2 (vt i)) k +
          fourierConv (0 : Mode3 → ℂ) (fourierDerivCoeff L₁ L₂ h 2 (vb i)) k := by
        rw [fourierConv_zero_left, add_zero, fourierConv_def, fourierConv_def]
        refine tsum_congr fun m ↦ ?_
        rw [hderiv_split 2 (k - m), fourierDerivCoeff_barotropicZeroMean_two, Pi.zero_apply,
          add_zero]
      rw [h0, h1, h2]; ring
    change -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a i k - coriolisCoeff γ a i k -
        convect3DCoeff L₁ L₂ h a w (a i) k = _
    rw [← hcor_eq, hconv_split]
    simp only [vt, modeBaroclinic_apply, hk, ↓reduceIte]
    ring

/-- Algebraic Young reduction used by both the barotropic stretching and Reynolds-average
estimates in Cao–Titi Stage 2. -/
private lemma l6_young_helper {L₁ L₂ P C η E₀ G₁ A B Y D I : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hP : 0 < P) (hC : 0 ≤ C) (hη : 0 < η)
    (hE₀ : 0 ≤ E₀) (hG₁ : 0 ≤ G₁) (hA : 0 ≤ A) (hAE : A ≤ E₀) (hAP : A ≤ P⁻¹ * G₁)
    (hB : 0 ≤ B) (hBG : B ≤ G₁) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hI2 : I ^ 2 ≤ C * (L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B) *
      (L₂⁻¹ * Y + 6 * Real.sqrt Y * Real.sqrt D) * D) :
    I ≤ η * D +
      (C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / (2 * η) +
        (243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (η ^ 3)) * E₀) * G₁ * Y := by
  have hL₁_nn : 0 ≤ L₁⁻¹ := inv_nonneg.mpr hL₁.le
  have hL₂_nn : 0 ≤ L₂⁻¹ := inv_nonneg.mpr hL₂.le
  have hP_nn : 0 ≤ P⁻¹ := inv_nonneg.mpr hP.le
  have hF1_nn : 0 ≤ L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B :=
    add_nonneg (mul_nonneg hL₁_nn hA)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  set F1 : ℝ := L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B
  have hF1_le1 : F1 ≤ (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * G₁ := by
    have h2 : 2 * Real.sqrt A * Real.sqrt B ≤ A + B := by
      have hsq := sq_nonneg (Real.sqrt A - Real.sqrt B)
      rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB] at hsq
      linarith
    have h1 : L₁⁻¹ * A ≤ L₁⁻¹ * (P⁻¹ * G₁) := mul_le_mul_of_nonneg_left hAP hL₁_nn
    linarith
  have hF1_sq : F1 ^ 2 ≤ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) * E₀ * G₁ := by
    have h1 : F1 ^ 2 ≤ 2 * (L₁⁻¹ * A) ^ 2 + 2 * (2 * Real.sqrt A * Real.sqrt B) ^ 2 := by
      nlinarith [sq_nonneg (L₁⁻¹ * A - 2 * Real.sqrt A * Real.sqrt B)]
    have h2 : (2 * Real.sqrt A * Real.sqrt B) ^ 2 = 4 * (A * B) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    have hA2 : A ^ 2 ≤ E₀ * (P⁻¹ * G₁) := by
      calc A ^ 2 = A * A := sq A
        _ ≤ E₀ * (P⁻¹ * G₁) := mul_le_mul hAE hAP hA hE₀
    have hAB : A * B ≤ E₀ * G₁ := mul_le_mul hAE hBG hB hE₀
    have h3 : (L₁⁻¹ * A) ^ 2 = L₁⁻¹ ^ 2 * A ^ 2 := mul_pow _ _ 2
    have h4 := mul_le_mul_of_nonneg_left hA2 (sq_nonneg L₁⁻¹)
    linarith
  have hCF1 : 0 ≤ C * F1 := mul_nonneg hC hF1_nn
  have hrad1 : 0 ≤ C * F1 * (L₂⁻¹ * Y) * D :=
    mul_nonneg (mul_nonneg hCF1 (mul_nonneg hL₂_nn hY)) hD
  have hrad2 : 0 ≤ C * F1 * (6 * Real.sqrt Y * Real.sqrt D) * D :=
    mul_nonneg (mul_nonneg hCF1
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) hD
  set T1 : ℝ := Real.sqrt (C * F1 * (L₂⁻¹ * Y) * D)
  set T2 : ℝ := Real.sqrt (C * F1 * (6 * Real.sqrt Y * Real.sqrt D) * D)
  have hT1_nn : 0 ≤ T1 := Real.sqrt_nonneg _
  have hT2_nn : 0 ≤ T2 := Real.sqrt_nonneg _
  have hI_le : I ≤ T1 + T2 := by
    have hadd : C * F1 * (L₂⁻¹ * Y + 6 * Real.sqrt Y * Real.sqrt D) * D =
        C * F1 * (L₂⁻¹ * Y) * D + C * F1 * (6 * Real.sqrt Y * Real.sqrt D) * D := by ring
    have hsq : I ^ 2 ≤ (T1 + T2) ^ 2 := by
      have h2t : 0 ≤ 2 * T1 * T2 := mul_nonneg (mul_nonneg (by norm_num) hT1_nn) hT2_nn
      calc I ^ 2 ≤ C * F1 * (L₂⁻¹ * Y) * D + C * F1 * (6 * Real.sqrt Y * Real.sqrt D) * D := by
            linarith [hI2, hadd]
        _ = T1 ^ 2 + T2 ^ 2 := by rw [Real.sq_sqrt hrad1, Real.sq_sqrt hrad2]
        _ ≤ (T1 + T2) ^ 2 := by
            linarith [show (T1 + T2) ^ 2 = T1 ^ 2 + T2 ^ 2 + 2 * T1 * T2 by ring]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hI, abs_of_nonneg (add_nonneg hT1_nn hT2_nn)] at habs
  have hT1_le : T1 ≤ (η / 2) * D + (C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / (2 * η)) * G₁ * Y := by
    set a1 : ℝ := (η / 2) * D
    set b1 : ℝ := (C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / (2 * η)) * G₁ * Y
    have ha1 : 0 ≤ a1 := mul_nonneg (div_nonneg hη.le (by norm_num)) hD
    have hb1 : 0 ≤ b1 := mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg hC (by linarith [mul_nonneg hL₁_nn hP_nn])) hL₂_nn)
        (by linarith)) hG₁) hY
    have hsq : T1 ^ 2 = C * F1 * (L₂⁻¹ * Y) * D := Real.sq_sqrt hrad1
    have h4ab : 4 * a1 * b1 = C * ((L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * G₁) * (L₂⁻¹ * Y) * D := by
      dsimp only [a1, b1]; field_simp [hη.ne']; ring
    have h1 : C * F1 * (L₂⁻¹ * Y) * D ≤ 4 * a1 * b1 := by
      rw [h4ab]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1_le1 hC)
          (mul_nonneg hL₂_nn hY)) hD
    have hT1_sq : T1 ^ 2 ≤ (a1 + b1) ^ 2 := by
      have hdiff := sq_nonneg (a1 - b1)
      have hid : (a1 + b1) ^ 2 = (a1 - b1) ^ 2 + 4 * a1 * b1 := by ring
      linarith
    have habs := sq_le_sq.mp hT1_sq
    rwa [abs_of_nonneg hT1_nn, abs_of_nonneg (add_nonneg ha1 hb1)] at habs
  have hT2_le : T2 ≤ (η / 2) * D +
      (243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (η ^ 3)) * E₀ * G₁ * Y := by
    set a2 : ℝ := (243 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (η ^ 3)) * E₀ * G₁ * Y
    set b2 : ℝ := (2 / 3) * η * D
    have hK_nn : 0 ≤ L₁⁻¹ ^ 2 * P⁻¹ + 4 := by linarith [mul_nonneg (sq_nonneg L₁⁻¹) hP_nn]
    have ha2 : 0 ≤ a2 := mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C)) hK_nn)
        (pow_nonneg hη.le 3)) hE₀) hG₁) hY
    have hb2 : 0 ≤ b2 := mul_nonneg (mul_nonneg (by norm_num) hη.le) hD
    have hT2_4 : T2 ^ 4 ≤ a2 * b2 ^ 3 := by
      have hsq : T2 ^ 2 = C * F1 * (6 * Real.sqrt Y * Real.sqrt D) * D := Real.sq_sqrt hrad2
      have h4eq : T2 ^ 4 = 36 * C ^ 2 * F1 ^ 2 * Y * D ^ 3 := by
        calc T2 ^ 4 = (T2 ^ 2) ^ 2 := by ring
          _ = (C * F1 * (6 * Real.sqrt Y * Real.sqrt D) * D) ^ 2 := by rw [hsq]
          _ = 36 * C ^ 2 * F1 ^ 2 * (Real.sqrt Y) ^ 2 * (Real.sqrt D) ^ 2 * D ^ 2 := by ring
          _ = 36 * C ^ 2 * F1 ^ 2 * Y * D ^ 3 := by
              rw [Real.sq_sqrt hY, Real.sq_sqrt hD]; ring
      have hab : a2 * b2 ^ 3 = 72 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) * E₀ * G₁ * Y * D ^ 3 := by
        dsimp only [a2, b2]; field_simp [hη.ne']; ring
      rw [h4eq, hab]
      have hmul := mul_le_mul_of_nonneg_left hF1_sq
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) (sq_nonneg C))
      have hmul2 := mul_le_mul_of_nonneg_right hmul (mul_nonneg hY (pow_nonneg hD 3))
      linarith
    have h12 : T2 ^ 12 ≤ a2 ^ 3 * b2 ^ 9 := by
      calc T2 ^ 12 = (T2 ^ 4) ^ 3 := by ring
        _ ≤ (a2 * b2 ^ 3) ^ 3 := pow_le_pow_left₀ (pow_nonneg hT2_nn 4) hT2_4 3
        _ = a2 ^ 3 * b2 ^ 9 := by ring
    have hy := young_three_nine ha2 hb2 h12
    have hrhs : (a2 + 3 * b2) / 4 =
        (η / 2) * D + (243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (η ^ 3)) * E₀ * G₁ * Y := by
      dsimp only [a2, b2]; ring
    linarith
  linarith

/-- Cauchy–Schwarz wrapper without fractional exponents: if `H x ^ 2 ≤ P x * Q x` for continuous
nonnegative `P, Q`, then `(∫ H) ^ 2 ≤ (∫ P) * (∫ Q)` on `periodicBox L₁ L₂ h`. -/
private lemma sq_integral_periodicBox_le_mul_of_sq_le (L₁ L₂ h : ℝ)
    {H P Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hH : Continuous H) (hP : Continuous P) (hQ : Continuous Q)
    (hP_nn : ∀ x, 0 ≤ P x) (hQ_nn : ∀ x, 0 ≤ Q x)
    (hle : ∀ x, H x ^ 2 ≤ P x * Q x) :
    (∫ x in periodicBox L₁ L₂ h, H x) ^ 2 ≤
      (∫ x in periodicBox L₁ L₂ h, P x) * (∫ x in periodicBox L₁ L₂ h, Q x) := by
  have h1 : |∫ x in periodicBox L₁ L₂ h, H x| ≤
      ∫ x in periodicBox L₁ L₂ h, Real.sqrt (P x) * Real.sqrt (Q x) := by
    refine abs_integral_le_integral_abs.trans (integral_mono
      (integrableOn_periodicBox_of_continuous hH.abs)
      (integrableOn_periodicBox_of_continuous (hP.sqrt.mul hQ.sqrt)) fun x ↦ ?_)
    have hsq : |H x| ^ 2 ≤ (Real.sqrt (P x) * Real.sqrt (Q x)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (hP_nn x), Real.sq_sqrt (hQ_nn x)]
      exact hle x
    have hprod_nn : 0 ≤ Real.sqrt (P x) * Real.sqrt (Q x) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [abs_nonneg (H x), hprod_nn]
  have hcs := sq_integral_mul_le (μ := volume.restrict (periodicBox L₁ L₂ h))
    (f := fun x ↦ Real.sqrt (P x)) (g := fun x ↦ Real.sqrt (Q x))
    (integrableOn_periodicBox_of_continuous (hP.sqrt.pow 2))
    (integrableOn_periodicBox_of_continuous (hQ.sqrt.pow 2))
    (integrableOn_periodicBox_of_continuous (hP.sqrt.mul hQ.sqrt))
  have hrP : (fun x ↦ Real.sqrt (P x) ^ 2) = P := by ext x; exact Real.sq_sqrt (hP_nn x)
  have hrQ : (fun x ↦ Real.sqrt (Q x) ^ 2) = Q := by ext x; exact Real.sq_sqrt (hQ_nn x)
  rw [hrP, hrQ] at hcs
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  exact h2.trans hcs

end BaroclinicIdentity

section L6Instantaneous

/-- Explicit growth-rate constant for the Cao–Titi Stage 2 baroclinic `L⁶` Grönwall estimate,
depending only on `(ν₁, ν₂, ν₃, L₁, L₂, h)`. -/
def l6GrowthRate (ν₁ ν₂ ν₃ L₁ L₂ h : ℝ) : ℝ :=
  let νmin := min ν₁ (min ν₂ ν₃)
  let P := poincareFreqSq L₁ L₂ h
  let C_st := 5760 / h
  let C_ry := 19584 / h
  let K : ℝ → ℝ := fun C ↦
    C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / νmin +
    243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (νmin / 2) ^ 3
  4 * K C_st + 4 * K C_ry

@[simp]
theorem l6GrowthRate_nonneg {ν₁ ν₂ ν₃ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    0 ≤ l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h := by
  have hν : 0 < min ν₁ (min ν₂ ν₃) := lt_min hν₁ (lt_min hν₂ hν₃)
  have hP : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  dsimp only [l6GrowthRate]
  positivity

private lemma l6_sq_le_R (a : Fin 2 → ℝ) (i : Fin 2) : a i ^ 2 ≤ a 0 ^ 2 + a 1 ^ 2 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith [sq_nonneg (a 0), sq_nonneg (a 1)]

private lemma sq_add_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma l6_isBoxPeriodic_R {L₁ L₂ h : ℝ} {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV_per : ∀ i, IsBoxPeriodic L₁ L₂ h (V i)) :
    IsBoxPeriodic L₁ L₂ h (fun x ↦ V 0 x ^ 2 + V 1 x ^ 2) :=
  ⟨fun x ↦ by simp only [(hV_per 0).1 x, (hV_per 1).1 x],
   fun x ↦ by simp only [(hV_per 0).2.1 x, (hV_per 1).2.1 x],
   fun x ↦ by simp only [(hV_per 0).2.2 x, (hV_per 1).2.2 x]⟩

/-- Viscosity dissipation term in the baroclinic `L⁶` identity via integration by parts. -/
theorem l6_visc_term_le {ν₁ ν₂ ν₃ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dV d2V : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV_c : ∀ i, Continuous (V i)) (hdV_c : ∀ i r, Continuous (dV i r))
    (hd2V_c : ∀ i r, Continuous (d2V i r))
    (hV_per : ∀ i, IsBoxPeriodic L₁ L₂ h (V i))
    (hdV_per : ∀ i r, IsBoxPeriodic L₁ L₂ h (dV i r))
    (hVd : ∀ i r x t,
      HasDerivAt (fun s ↦ V i (replaceCoord x r s)) (dV i r (replaceCoord x r t)) t)
    (hdVd : ∀ i r x t,
      HasDerivAt (fun s ↦ dV i r (replaceCoord x r s)) (d2V i r (replaceCoord x r t)) t) :
    let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ V 0 x ^ 2 + V 1 x ^ 2;
    let νr : Fin 3 → ℝ := fun r ↦ match r with | 0 => ν₁ | 1 => ν₂ | 2 => ν₃;
    6 * ∫ x in periodicBox L₁ L₂ h,
        R x ^ 2 * (∑ i : Fin 2, V i x * (∑ r : Fin 3, νr r * d2V i r x)) ≤
      -6 * min ν₁ (min ν₂ ν₃) *
        ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ i : Fin 2, ∑ r : Fin 3, dV i r x ^ 2) := by
  intro R νr
  have hR_c : Continuous R := (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  have hR_per : IsBoxPeriodic L₁ L₂ h R := l6_isBoxPeriodic_R hV_per
  have hRd : ∀ r x t, HasDerivAt (fun s ↦ R (replaceCoord x r s))
      (2 * (V 0 (replaceCoord x r t) * dV 0 r (replaceCoord x r t) +
        V 1 (replaceCoord x r t) * dV 1 r (replaceCoord x r t))) t := fun r x t ↦ by
    have h0 := (HasDerivAt.fun_pow (hVd 0 r x t) 2)
    have h1 := (HasDerivAt.fun_pow (hVd 1 r x t) 2)
    exact (h0.add h1).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hibp : ∀ (i : Fin 2) (r : Fin 3),
      ∫ x in periodicBox L₁ L₂ h, d2V i r x * (R x ^ 2 * V i x) =
        -∫ x in periodicBox L₁ L₂ h, dV i r x *
          (2 * R x * (2 * (V 0 x * dV 0 r x + V 1 x * dV 1 r x)) * V i x +
            R x ^ 2 * dV i r x) := fun i r ↦ by
    have hg_c : Continuous (fun x ↦ R x ^ 2 * V i x) := (hR_c.pow 2).mul (hV_c i)
    have hg'_c : Continuous (fun x ↦
        2 * R x * (2 * (V 0 x * dV 0 r x + V 1 x * dV 1 r x)) * V i x + R x ^ 2 * dV i r x) :=
      (((continuous_const.mul hR_c).mul (continuous_const.mul
        (((hV_c 0).mul (hdV_c 0 r)).add ((hV_c 1).mul (hdV_c 1 r))))).mul (hV_c i)).add
        ((hR_c.pow 2).mul (hdV_c i r))
    have hg_per : IsBoxPeriodic L₁ L₂ h (fun x ↦ R x ^ 2 * V i x) :=
      ⟨fun x ↦ by simp only [hR_per.1 x, (hV_per i).1 x],
       fun x ↦ by simp only [hR_per.2.1 x, (hV_per i).2.1 x],
       fun x ↦ by simp only [hR_per.2.2 x, (hV_per i).2.2 x]⟩
    have hgd : ∀ x t, HasDerivAt (fun s ↦ R (replaceCoord x r s) ^ 2 * V i (replaceCoord x r s))
        (2 * R (replaceCoord x r t) *
          (2 * (V 0 (replaceCoord x r t) * dV 0 r (replaceCoord x r t) +
            V 1 (replaceCoord x r t) * dV 1 r (replaceCoord x r t))) * V i (replaceCoord x r t) +
          R (replaceCoord x r t) ^ 2 * dV i r (replaceCoord x r t)) t := fun x t ↦ by
      have hR2 := HasDerivAt.fun_pow (hRd r x t) 2
      exact (hR2.mul (hVd i r x t)).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
    exact setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh r
      (hdV_c i r) (hd2V_c i r) hg_c hg'_c (hdV_per i r) hg_per (hdVd i r) hgd
  have hsum_r : ∀ r : Fin 3,
      ∫ x in periodicBox L₁ L₂ h,
        R x ^ 2 * (∑ i : Fin 2, V i x * d2V i r x) ≤
      -∫ x in periodicBox L₁ L₂ h,
        R x ^ 2 * (∑ i : Fin 2, dV i r x ^ 2) := fun r ↦ by
    have hsplit : (fun x ↦ R x ^ 2 * (∑ i : Fin 2, V i x * d2V i r x)) =
        fun x ↦ d2V 0 r x * (R x ^ 2 * V 0 x) + d2V 1 r x * (R x ^ 2 * V 1 x) := by
      ext x; rw [Fin.sum_univ_two]; ring
    have hc_lhs_i : ∀ i : Fin 2, IntegrableOn (fun x ↦ d2V i r x * (R x ^ 2 * V i x))
        (periodicBox L₁ L₂ h) volume := fun i ↦
      integrableOn_periodicBox_of_continuous ((hd2V_c i r).mul ((hR_c.pow 2).mul (hV_c i)))
    have hc_rhs : ∀ i : Fin 2, Continuous (fun x ↦ dV i r x *
        (2 * R x * (2 * (V 0 x * dV 0 r x + V 1 x * dV 1 r x)) * V i x +
          R x ^ 2 * dV i r x)) := fun i ↦
      (hdV_c i r).mul ((((continuous_const.mul hR_c).mul (continuous_const.mul
        (((hV_c 0).mul (hdV_c 0 r)).add ((hV_c 1).mul (hdV_c 1 r))))).mul (hV_c i)).add
        ((hR_c.pow 2).mul (hdV_c i r)))
    rw [hsplit, integral_add (hc_lhs_i 0) (hc_lhs_i 1),
      hibp 0 r, hibp 1 r, ← neg_add, ← integral_add
      (integrableOn_periodicBox_of_continuous (hc_rhs 0))
      (integrableOn_periodicBox_of_continuous (hc_rhs 1))]
    have hc_lhs : Continuous (fun x ↦ R x ^ 2 * (∑ i : Fin 2, dV i r x ^ 2)) := by
      have heq : (fun x ↦ R x ^ 2 * (∑ i : Fin 2, dV i r x ^ 2)) =
          fun x ↦ R x ^ 2 * (dV 0 r x ^ 2 + dV 1 r x ^ 2) := by
        ext x; rw [Fin.sum_univ_two]
      rw [heq]; exact (hR_c.pow 2).mul (((hdV_c 0 r).pow 2).add ((hdV_c 1 r).pow 2))
    refine neg_le_neg (integral_mono
      (integrableOn_periodicBox_of_continuous hc_lhs)
      (integrableOn_periodicBox_of_continuous ((hc_rhs 0).add (hc_rhs 1))) fun x ↦ ?_)
    rw [Fin.sum_univ_two]
    have hR_nn : 0 ≤ R x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq : 0 ≤ R x * (2 * (V 0 x * dV 0 r x + V 1 x * dV 1 r x)) ^ 2 :=
      mul_nonneg hR_nn (sq_nonneg _)
    nlinarith
  have hrewrite : (fun x ↦ R x ^ 2 * (∑ i : Fin 2, V i x * (∑ r : Fin 3, νr r * d2V i r x))) =
      fun x ↦ ν₁ * (R x ^ 2 * (∑ i : Fin 2, V i x * d2V i 0 x)) +
        ν₂ * (R x ^ 2 * (∑ i : Fin 2, V i x * d2V i 1 x)) +
        ν₃ * (R x ^ 2 * (∑ i : Fin 2, V i x * d2V i 2 x)) := by
    ext x; simp only [Fin.sum_univ_two, Fin.sum_univ_three, νr]; ring
  have hint_r : ∀ r : Fin 3, IntegrableOn
      (fun x ↦ R x ^ 2 * (∑ i : Fin 2, V i x * d2V i r x)) (periodicBox L₁ L₂ h) volume :=
    fun r ↦ by
      have heq : (fun x ↦ R x ^ 2 * (∑ i : Fin 2, V i x * d2V i r x)) =
          fun x ↦ R x ^ 2 * (V 0 x * d2V 0 r x + V 1 x * d2V 1 r x) := by
        ext x; rw [Fin.sum_univ_two]
      rw [heq]
      exact integrableOn_periodicBox_of_continuous ((hR_c.pow 2).mul
        (((hV_c 0).mul (hd2V_c 0 r)).add ((hV_c 1).mul (hd2V_c 1 r))))
  have hint01 : IntegrableOn (fun x ↦
      ν₁ * (R x ^ 2 * (∑ i : Fin 2, V i x * d2V i 0 x)) +
      ν₂ * (R x ^ 2 * (∑ i : Fin 2, V i x * d2V i 1 x))) (periodicBox L₁ L₂ h) volume :=
    ((hint_r 0).const_mul ν₁).add ((hint_r 1).const_mul ν₂)
  rw [hrewrite, integral_add hint01 ((hint_r 2).const_mul ν₃),
    integral_add ((hint_r 0).const_mul ν₁) ((hint_r 1).const_mul ν₂),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h0 := mul_le_mul_of_nonneg_left (hsum_r 0) hν₁.le
  have h1 := mul_le_mul_of_nonneg_left (hsum_r 1) hν₂.le
  have h2 := mul_le_mul_of_nonneg_left (hsum_r 2) hν₃.le
  have hν0 : min ν₁ (min ν₂ ν₃) ≤ ν₁ := min_le_left _ _
  have hν1 : min ν₁ (min ν₂ ν₃) ≤ ν₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hν2 : min ν₁ (min ν₂ ν₃) ≤ ν₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hnn_d : ∀ r : Fin 3, 0 ≤ ∫ x in periodicBox L₁ L₂ h,
      R x ^ 2 * (∑ i : Fin 2, dV i r x ^ 2) := fun r ↦
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hD_split : (∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ i : Fin 2, ∑ r : Fin 3, dV i r x ^ 2)) =
      (∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ i : Fin 2, dV i 0 x ^ 2)) +
      (∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ i : Fin 2, dV i 1 x ^ 2)) +
      (∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ i : Fin 2, dV i 2 x ^ 2)) := by
    have hid : ∀ r : Fin 3, IntegrableOn (fun x ↦ R x ^ 2 * (∑ i : Fin 2, dV i r x ^ 2))
        (periodicBox L₁ L₂ h) volume := fun r ↦ by
      have heq : (fun x ↦ R x ^ 2 * (∑ i : Fin 2, dV i r x ^ 2)) =
          fun x ↦ R x ^ 2 * (dV 0 r x ^ 2 + dV 1 r x ^ 2) := by
        ext x; rw [Fin.sum_univ_two]
      rw [heq]
      exact integrableOn_periodicBox_of_continuous ((hR_c.pow 2).mul
        (((hdV_c 0 r).pow 2).add ((hdV_c 1 r).pow 2)))
    have hid01 : IntegrableOn (fun x ↦ R x ^ 2 * (∑ i : Fin 2, dV i 0 x ^ 2) +
        R x ^ 2 * (∑ i : Fin 2, dV i 1 x ^ 2)) (periodicBox L₁ L₂ h) volume :=
      (hid 0).add (hid 1)
    rw [← integral_add (hid 0) (hid 1), ← integral_add hid01 (hid 2)]
    refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]; ring
  rw [hD_split]
  nlinarith [h0, h1, h2, hν0, hν1, hν2, hnn_d 0, hnn_d 1, hnn_d 2]

/-- Divergence-free 3D advection vanishes identically in the baroclinic `L⁶` energy balance. -/
theorem l6_advect_term_eq_zero {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u du : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu_c : ∀ r, Continuous (u r)) (hdu_c : ∀ r, Continuous (du r))
    (hu_per : ∀ r, IsBoxPeriodic L₁ L₂ h (u r))
    (hud : ∀ r x t, HasDerivAt (fun s ↦ u r (replaceCoord x r s)) (du r (replaceCoord x r t)) t)
    (hdiv : ∀ x, du 0 x + du 1 x + du 2 x = 0)
    (hV_c : ∀ i, Continuous (V i)) (hdV_c : ∀ i r, Continuous (dV i r))
    (hV_per : ∀ i, IsBoxPeriodic L₁ L₂ h (V i))
    (hVd : ∀ i r x t,
      HasDerivAt (fun s ↦ V i (replaceCoord x r s)) (dV i r (replaceCoord x r t)) t) :
    let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ V 0 x ^ 2 + V 1 x ^ 2;
    (-6) * ∫ x in periodicBox L₁ L₂ h,
        R x ^ 2 * (∑ i : Fin 2, V i x * (∑ r : Fin 3, u r x * dV i r x)) = 0 := by
  intro R
  have hR_c : Continuous R := (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  have hR_per : IsBoxPeriodic L₁ L₂ h R := l6_isBoxPeriodic_R hV_per
  have hR3d : ∀ r x t, HasDerivAt (fun s ↦ R (replaceCoord x r s) ^ 3)
      (6 * R (replaceCoord x r t) ^ 2 *
        (V 0 (replaceCoord x r t) * dV 0 r (replaceCoord x r t) +
          V 1 (replaceCoord x r t) * dV 1 r (replaceCoord x r t))) t := fun r x t ↦ by
    have h0 := HasDerivAt.fun_pow (hVd 0 r x t) 2
    have h1 := HasDerivAt.fun_pow (hVd 1 r x t) 2
    exact (HasDerivAt.fun_pow (h0.add h1) 3).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply]; ring)
  have hibp : ∀ r : Fin 3,
      ∫ x in periodicBox L₁ L₂ h,
        (6 * R x ^ 2 * (V 0 x * dV 0 r x + V 1 x * dV 1 r x)) * u r x =
      -∫ x in periodicBox L₁ L₂ h, R x ^ 3 * du r x := fun r ↦
    setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh r
      (hR_c.pow 3)
      ((continuous_const.mul (hR_c.pow 2)).mul
        (((hV_c 0).mul (hdV_c 0 r)).add ((hV_c 1).mul (hdV_c 1 r))))
      (hu_c r) (hdu_c r)
      ⟨fun x ↦ by simp only [hR_per.1 x], fun x ↦ by simp only [hR_per.2.1 x],
       fun x ↦ by simp only [hR_per.2.2 x]⟩
      (hu_per r) (hR3d r) (hud r)
  have hrew : (fun x ↦ (-6) * (R x ^ 2 * (∑ i : Fin 2, V i x * (∑ r : Fin 3, u r x * dV i r x)))) =
      fun x ↦ -((6 * R x ^ 2 * (V 0 x * dV 0 0 x + V 1 x * dV 1 0 x)) * u 0 x +
        (6 * R x ^ 2 * (V 0 x * dV 0 1 x + V 1 x * dV 1 1 x)) * u 1 x +
        (6 * R x ^ 2 * (V 0 x * dV 0 2 x + V 1 x * dV 1 2 x)) * u 2 x) := by
    ext x; simp only [Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have htr : ∀ r : Fin 3, IntegrableOn
      (fun x ↦ (6 * R x ^ 2 * (V 0 x * dV 0 r x + V 1 x * dV 1 r x)) * u r x)
      (periodicBox L₁ L₂ h) volume := fun r ↦
    integrableOn_periodicBox_of_continuous (((continuous_const.mul (hR_c.pow 2)).mul
      (((hV_c 0).mul (hdV_c 0 r)).add ((hV_c 1).mul (hdV_c 1 r)))).mul (hu_c r))
  have htr01 : IntegrableOn (fun x ↦
      (6 * R x ^ 2 * (V 0 x * dV 0 0 x + V 1 x * dV 1 0 x)) * u 0 x +
      (6 * R x ^ 2 * (V 0 x * dV 0 1 x + V 1 x * dV 1 1 x)) * u 1 x)
      (periodicBox L₁ L₂ h) volume := (htr 0).add (htr 1)
  have hru : ∀ r : Fin 3, IntegrableOn (fun x ↦ R x ^ 3 * du r x) (periodicBox L₁ L₂ h) volume :=
    fun r ↦ integrableOn_periodicBox_of_continuous ((hR_c.pow 3).mul (hdu_c r))
  rw [← integral_const_mul, hrew, integral_neg,
    integral_add htr01 (htr 2), integral_add (htr 0) (htr 1),
    hibp 0, hibp 1, hibp 2]
  have hsum : (∫ x in periodicBox L₁ L₂ h, R x ^ 3 * du 0 x) +
      (∫ x in periodicBox L₁ L₂ h, R x ^ 3 * du 1 x) +
      (∫ x in periodicBox L₁ L₂ h, R x ^ 3 * du 2 x) = 0 := by
    have hru01 : IntegrableOn (fun x ↦ R x ^ 3 * du 0 x + R x ^ 3 * du 1 x)
        (periodicBox L₁ L₂ h) volume := (hru 0).add (hru 1)
    rw [← integral_add (hru 0) (hru 1), ← integral_add hru01 (hru 2)]
    have hz : (fun x ↦ R x ^ 3 * du 0 x + R x ^ 3 * du 1 x + R x ^ 3 * du 2 x) = fun _ ↦ 0 := by
      ext x; have := hdiv x; linear_combination R x ^ 3 * this
    rw [hz, integral_zero]
  linarith

private lemma l6_R_cube_le (a b : ℝ) : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * (a ^ 6 + b ^ 6) := by
  have hdiff : 4 * (a ^ 6 + b ^ 6) - (a ^ 2 + b ^ 2) ^ 3 =
      3 * (a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) := by ring
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), add_nonneg (sq_nonneg a) (sq_nonneg b)]

private lemma l6_D6_integrand_cont {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV_c : ∀ j, Continuous (V j)) (hdV_c : ∀ j s, Continuous (dV j s)) :
    Continuous (fun x ↦ (V 0 x ^ 2 + V 1 x ^ 2) ^ 2 *
      (∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2)) := by
  have heq : (fun x ↦ (V 0 x ^ 2 + V 1 x ^ 2) ^ 2 *
      (∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2)) =
      fun x ↦ (V 0 x ^ 2 + V 1 x ^ 2) ^ 2 *
        ((dV 0 0 x ^ 2 + dV 0 1 x ^ 2 + dV 0 2 x ^ 2) +
          (dV 1 0 x ^ 2 + dV 1 1 x ^ 2 + dV 1 2 x ^ 2)) := by
    ext x; simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  rw [heq]
  have hR_c : Continuous (fun x ↦ V 0 x ^ 2 + V 1 x ^ 2) :=
    (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  have hs0 : Continuous (fun x ↦ dV 0 0 x ^ 2 + dV 0 1 x ^ 2 + dV 0 2 x ^ 2) :=
    (((hdV_c 0 0).pow 2).add ((hdV_c 0 1).pow 2)).add ((hdV_c 0 2).pow 2)
  have hs1 : Continuous (fun x ↦ dV 1 0 x ^ 2 + dV 1 1 x ^ 2 + dV 1 2 x ^ 2) :=
    (((hdV_c 1 0).pow 2).add ((hdV_c 1 1).pow 2)).add ((hdV_c 1 2).pow 2)
  exact (hR_c.pow 2).mul (hs0.add hs1)

private lemma l6_dV_slice_le_D6 {L₁ L₂ h : ℝ} {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV_c : ∀ j, Continuous (V j)) (hdV_c : ∀ j s, Continuous (dV j s)) (r : Fin 2) :
    ∫ x in periodicBox L₁ L₂ h,
        (V 0 x ^ 2 + V 1 x ^ 2) ^ 2 * (dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2) ≤
      ∫ x in periodicBox L₁ L₂ h,
        (V 0 x ^ 2 + V 1 x ^ 2) ^ 2 * (∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2) := by
  have hR_c : Continuous (fun x ↦ V 0 x ^ 2 + V 1 x ^ 2) :=
    (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  refine integral_mono
    (integrableOn_periodicBox_of_continuous ((hR_c.pow 2).mul
      (((hdV_c 0 r.castSucc).pow 2).add ((hdV_c 1 r.castSucc).pow 2))))
    (integrableOn_periodicBox_of_continuous (l6_D6_integrand_cont hV_c hdV_c)) fun x ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Fin.sum_univ_two]
  have hle : ∀ j : Fin 2, dV j r.castSucc x ^ 2 ≤ ∑ s : Fin 3, dV j s x ^ 2 := fun j ↦
    Finset.single_le_sum (f := fun s : Fin 3 ↦ dV j s x ^ 2)
      (fun s _ ↦ sq_nonneg (dV j s x)) (Finset.mem_univ r.castSucc)
  linarith [hle 0, hle 1]

private lemma l6_vertSix_le_Y6_D6 {L₁ L₂ h : ℝ} (hL₂ : 0 < L₂)
    {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV_c : ∀ j, Continuous (V j)) (hdV_c : ∀ j s, Continuous (dV j s)) (m : Fin 2) :
    let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ V 0 x ^ 2 + V 1 x ^ 2;
    let Y6 := ∫ x in periodicBox L₁ L₂ h, R x ^ 3;
    let D6 := ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2);
    L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, V m x ^ 6) +
      6 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, V m x ^ 6) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, V m x ^ 4 * dV m 1 x ^ 2) ≤
    L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6 := by
  intro R Y6 D6
  have hR_c : Continuous R := (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  have hVm6 : ∫ x in periodicBox L₁ L₂ h, V m x ^ 6 ≤ Y6 :=
    integral_mono (integrableOn_periodicBox_of_continuous ((hV_c m).pow 6))
      (integrableOn_periodicBox_of_continuous (hR_c.pow 3)) fun x ↦ by
        have hle : V m x ^ 2 ≤ R x := l6_sq_le_R (fun j ↦ V j x) m
        calc V m x ^ 6 = (V m x ^ 2) ^ 3 := by ring
          _ ≤ R x ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hle 3
  have hVm4 : ∫ x in periodicBox L₁ L₂ h, V m x ^ 4 * dV m 1 x ^ 2 ≤ D6 :=
    integral_mono
      (integrableOn_periodicBox_of_continuous (((hV_c m).pow 4).mul ((hdV_c m 1).pow 2)))
      (integrableOn_periodicBox_of_continuous (l6_D6_integrand_cont hV_c hdV_c)) fun x ↦ by
        have hle : V m x ^ 2 ≤ R x := l6_sq_le_R (fun j ↦ V j x) m
        have h4 : V m x ^ 4 ≤ R x ^ 2 := by
          calc V m x ^ 4 = (V m x ^ 2) ^ 2 := by ring
            _ ≤ R x ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
        have hd1 : dV m 1 x ^ 2 ≤ ∑ s : Fin 3, dV m s x ^ 2 :=
          Finset.single_le_sum (f := fun s : Fin 3 ↦ dV m s x ^ 2)
            (fun s _ ↦ sq_nonneg (dV m s x)) (Finset.mem_univ (1 : Fin 3))
        have hd2 : (∑ s : Fin 3, dV m s x ^ 2) ≤ ∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 2 ↦ ∑ s : Fin 3, dV j s x ^ 2)
            (fun j _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg (dV j s x)) (Finset.mem_univ m)
        exact mul_le_mul h4 (hd1.trans hd2) (sq_nonneg _) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hVm6 (by positivity : 0 ≤ L₂⁻¹)
  have h2 := mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVm6) (by norm_num : (0 : ℝ) ≤ 6))
    (Real.sqrt_le_sqrt hVm4) (Real.sqrt_nonneg _) (by positivity)
  linarith

private lemma l6_vert_R_cube_le {h : ℝ} {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV_c : ∀ j, Continuous (V j)) (y : EuclideanSpace ℝ (Fin 2)) :
    ∫ z in Ioo (-h) h, (V 0 (slabJoin y z) ^ 2 + V 1 (slabJoin y z) ^ 2) ^ 3 ≤
      4 * ((∫ z in Ioo (-h) h, V 0 (slabJoin y z) ^ 6) +
        (∫ z in Ioo (-h) h, V 1 (slabJoin y z) ^ 6)) := by
  have hR_c : Continuous (fun x ↦ V 0 x ^ 2 + V 1 x ^ 2) :=
    (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  have hv6 : ∀ m : Fin 2, IntegrableOn (fun z ↦ V m (slabJoin y z) ^ 6) (Ioo (-h) h) volume :=
    fun m ↦ (((hV_c m).pow 6).comp (slabHomeomorph.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [← integral_add (hv6 0) (hv6 1), ← integral_const_mul]
  refine integral_mono
    (((hR_c.pow 3).comp (slabHomeomorph.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
    (((hv6 0).add (hv6 1)).const_mul 4) fun z ↦ l6_R_cube_le _ _

/-- Single-component barotropic stretching bound `-6 ∫ R² Vᵢ Vᵣ ∂ᵣ V̄ᵢ` via integration by parts,
anisotropic `L² × L⁶` trace, and `l6_young_helper`. -/
theorem l6_stretching_term_le {L₁ L₂ h η E₀ G₁ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hη : 0 < η) (hE₀ : 0 ≤ E₀) (hG₁ : 0 ≤ G₁)
    {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Vb dVb0 dVbr : EuclideanSpace ℝ (Fin 3) → ℝ} (i r : Fin 2)
    (hV_c : ∀ j, Continuous (V j)) (hdV_c : ∀ j s, Continuous (dV j s))
    (hV_per : ∀ j, IsBoxPeriodic L₁ L₂ h (V j))
    (hVd : ∀ j s x t,
      HasDerivAt (fun u ↦ V j (replaceCoord x s u)) (dV j s (replaceCoord x s t)) t)
    (hVb_c : Continuous Vb) (hdVb0_c : Continuous dVb0) (hdVbr_c : Continuous dVbr)
    (hVb_per : IsBoxPeriodic L₁ L₂ h Vb)
    (hVb_z : ∀ y z, Vb (slabJoin y z) = Vb (slabJoin y 0))
    (hVb0d : ∀ x t, HasDerivAt (fun u ↦ Vb (replaceCoord x 0 u)) (dVb0 (replaceCoord x 0 t)) t)
    (hVbrd : ∀ x t,
      HasDerivAt (fun u ↦ Vb (replaceCoord x r.castSucc u)) (dVbr (replaceCoord x r.castSucc t)) t)
    (hVb_E₀ : ∫ x in periodicBox L₁ L₂ h, Vb x ^ 2 ≤ E₀)
    (hVb_P : ∫ x in periodicBox L₁ L₂ h, Vb x ^ 2 ≤ (poincareFreqSq L₁ L₂ h)⁻¹ * G₁)
    (hVb0_G₁ : ∫ x in periodicBox L₁ L₂ h, dVb0 x ^ 2 ≤ G₁) :
    let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ V 0 x ^ 2 + V 1 x ^ 2;
    let Y6 := ∫ x in periodicBox L₁ L₂ h, R x ^ 3;
    let D6 := ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2);
    let C := 5760 / h;
    let P := poincareFreqSq L₁ L₂ h;
    (-6) * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * V i x * V r x * dVbr x ≤
      η * D6 +
        (C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / (2 * η) +
          (243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (η ^ 3)) * E₀) * G₁ * Y6 := by
  intro R Y6 D6 C P
  have hP_pos : 0 < P := poincareFreqSq_pos hL₁ hL₂ hh
  have hR_c : Continuous R := (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  have hR_per : IsBoxPeriodic L₁ L₂ h R := l6_isBoxPeriodic_R hV_per
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ R x ^ 2 * V i x * V r x
  let dG : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) * V i x * V r x +
    R x ^ 2 * (dV i r.castSucc x * V r x + V i x * dV r r.castSucc x)
  have hG_c : Continuous G := ((hR_c.pow 2).mul (hV_c i)).mul (hV_c r)
  have hdG_c : Continuous dG :=
    ((((continuous_const.mul hR_c).mul (((hV_c 0).mul (hdV_c 0 r.castSucc)).add
      ((hV_c 1).mul (hdV_c 1 r.castSucc)))).mul (hV_c i)).mul (hV_c r)).add
    ((hR_c.pow 2).mul (((hdV_c i r.castSucc).mul (hV_c r)).add
      ((hV_c i).mul (hdV_c r r.castSucc))))
  have hGd : ∀ x t, HasDerivAt (fun u ↦ G (replaceCoord x r.castSucc u))
      (dG (replaceCoord x r.castSucc t)) t := fun x t ↦ by
    have hR0 := HasDerivAt.fun_pow (hVd 0 r.castSucc x t) 2
    have hR1 := HasDerivAt.fun_pow (hVd 1 r.castSucc x t) 2
    have hR2 := HasDerivAt.fun_pow (hR0.add hR1) 2
    exact ((hR2.mul (hVd i r.castSucc x t)).mul (hVd r r.castSucc x t)).congr_deriv (by
      dsimp only [dG, R]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.mul_apply]
      ring)
  have hG_per : IsBoxPeriodic L₁ L₂ h G :=
    ⟨fun x ↦ by dsimp only [G]; simp only [hR_per.1 x, (hV_per i).1 x, (hV_per r).1 x],
     fun x ↦ by dsimp only [G]; simp only [hR_per.2.1 x, (hV_per i).2.1 x, (hV_per r).2.1 x],
     fun x ↦ by dsimp only [G]; simp only [hR_per.2.2 x, (hV_per i).2.2 x, (hV_per r).2.2 x]⟩
  have hibp := setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh r.castSucc
    hVb_c hdVbr_c hG_c hdG_c hVb_per hG_per hVbrd hGd
  have hrewrite : (-6) * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * V i x * V r x * dVbr x =
      ∫ x in periodicBox L₁ L₂ h, 6 * (Vb x * dG x) := by
    have hcomm : (fun x ↦ R x ^ 2 * V i x * V r x * dVbr x) = fun x ↦ dVbr x * G x := by
      ext x; dsimp only [G]; ring
    rw [hcomm, hibp, mul_neg, neg_mul, neg_neg, ← integral_const_mul]
  let I : ℝ := |∫ x in periodicBox L₁ L₂ h, 6 * (Vb x * dG x)|
  have hI_ge : (-6) * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * V i x * V r x * dVbr x ≤ I := by
    rw [hrewrite]; exact le_abs_self _
  have hdG_sq : ∀ x, (6 * (Vb x * dG x)) ^ 2 ≤
      (1440 * (Vb x ^ 2 * R x ^ 3)) *
        (R x ^ 2 * (dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2)) := fun x ↦ by
    set S := dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2
    have hVi : V i x ^ 2 ≤ R x := l6_sq_le_R (fun j ↦ V j x) i
    have hVr : V r x ^ 2 ≤ R x := l6_sq_le_R (fun j ↦ V j x) r
    have hdVi : dV i r.castSucc x ^ 2 ≤ S := l6_sq_le_R (fun j ↦ dV j r.castSucc x) i
    have hdVr : dV r r.castSucc x ^ 2 ≤ S := l6_sq_le_R (fun j ↦ dV j r.castSucc x) r
    have hR_nn : 0 ≤ R x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hS_nn : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcs1 : (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) ^ 2 ≤ R x * S := by
      dsimp only [R, S]
      nlinarith [sq_nonneg (V 0 x * dV 1 r.castSucc x - V 1 x * dV 0 r.castSucc x)]
    have h1 : (4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) *
          V i x * V r x) ^ 2 ≤ 16 * R x ^ 5 * S := by
      have ha : 16 * R x ^ 2 * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) ^ 2 ≤
          16 * R x ^ 3 * S := by
        have h' := mul_le_mul_of_nonneg_left hcs1 (by positivity : 0 ≤ 16 * R x ^ 2)
        linarith
      have hb : V i x ^ 2 * V r x ^ 2 ≤ R x ^ 2 := by
        calc V i x ^ 2 * V r x ^ 2 ≤ R x * R x := mul_le_mul hVi hVr (sq_nonneg _) hR_nn
          _ = R x ^ 2 := by ring
      calc (4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) *
              V i x * V r x) ^ 2
          = (16 * R x ^ 2 * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) ^ 2) *
              (V i x ^ 2 * V r x ^ 2) := by ring
        _ ≤ (16 * R x ^ 3 * S) * R x ^ 2 := mul_le_mul ha hb (by positivity) (by positivity)
        _ = 16 * R x ^ 5 * S := by ring
    have h2 : (R x ^ 2 * (dV i r.castSucc x * V r x + V i x * dV r r.castSucc x)) ^ 2 ≤
        4 * R x ^ 5 * S := by
      have ha := sq_add_le_two_mul (dV i r.castSucc x * V r x) (V i x * dV r r.castSucc x)
      have hb : (dV i r.castSucc x * V r x) ^ 2 ≤ S * R x := by
        rw [mul_pow]; exact mul_le_mul hdVi hVr (sq_nonneg _) hS_nn
      have hc : (V i x * dV r r.castSucc x) ^ 2 ≤ R x * S := by
        rw [mul_pow]; exact mul_le_mul hVi hdVr (sq_nonneg _) hR_nn
      have hd := mul_le_mul_of_nonneg_left (show (dV i r.castSucc x * V r x +
          V i x * dV r r.castSucc x) ^ 2 ≤ 4 * R x * S by linarith) (sq_nonneg (R x ^ 2))
      calc (R x ^ 2 * (dV i r.castSucc x * V r x + V i x * dV r r.castSucc x)) ^ 2
          = (R x ^ 2) ^ 2 * (dV i r.castSucc x * V r x + V i x * dV r r.castSucc x) ^ 2 := by ring
        _ ≤ (R x ^ 2) ^ 2 * (4 * R x * S) := hd
        _ = 4 * R x ^ 5 * S := by ring
    have hdg : dG x ^ 2 ≤ 40 * R x ^ 5 * S := by
      have hsq := sq_add_le_two_mul
        (4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) * V i x * V r x)
        (R x ^ 2 * (dV i r.castSucc x * V r x + V i x * dV r r.castSucc x))
      dsimp only [dG]; linarith
    have hmul := mul_le_mul_of_nonneg_left hdg (by positivity : 0 ≤ 36 * Vb x ^ 2)
    calc (6 * (Vb x * dG x)) ^ 2 = 36 * Vb x ^ 2 * dG x ^ 2 := by ring
      _ ≤ 36 * Vb x ^ 2 * (40 * R x ^ 5 * S) := hmul
      _ = 1440 * (Vb x ^ 2 * R x ^ 3) * (R x ^ 2 * S) := by ring
  have hcs := sq_integral_periodicBox_le_mul_of_sq_le L₁ L₂ h
    (H := fun x ↦ 6 * (Vb x * dG x))
    (P := fun x ↦ 1440 * (Vb x ^ 2 * R x ^ 3))
    (Q := fun x ↦ R x ^ 2 * (dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2))
    (continuous_const.mul (hVb_c.mul hdG_c))
    (continuous_const.mul ((hVb_c.pow 2).mul (hR_c.pow 3)))
    ((hR_c.pow 2).mul (((hdV_c 0 r.castSucc).pow 2).add ((hdV_c 1 r.castSucc).pow 2)))
    (fun x ↦ mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (pow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) 3)))
    (fun x ↦ mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    hdG_sq
  have hQ_le : ∫ x in periodicBox L₁ L₂ h,
      R x ^ 2 * (dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2) ≤ D6 :=
    l6_dV_slice_le_D6 hV_c hdV_c r
  have hbox_prod : ∫ x in periodicBox L₁ L₂ h, Vb x ^ 2 * R x ^ 3 =
      (2 * h)⁻¹ * ∫ y in periodicRect L₁ L₂,
        (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
        (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3) := by
    have hint_box : IntegrableOn (fun x ↦ Vb x ^ 2 * R x ^ 3) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hVb_c.pow 2).mul (hR_c.pow 3))
    rw [setIntegral_periodicBox hint_box, ← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_periodicRect L₁ L₂).measurableSet fun y _ ↦ ?_
    have hz1 : ∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2 * R (slabJoin y z) ^ 3 =
        Vb (slabJoin y 0) ^ 2 * ∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3 := by
      simp_rw [hVb_z y, integral_const_mul]
    have hz2 : ∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2 = (2 * h) * Vb (slabJoin y 0) ^ 2 := by
      simp_rw [hVb_z y]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ h - -h)]
      ring
    rw [hz1, hz2, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have htrace_m : ∀ m : Fin 2,
      ∫ y in periodicRect L₁ L₂,
          (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
          (∫ z in Ioo (-h) h, V m (slabJoin y z) ^ 6) ≤
        (L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) +
          2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, dVb0 x ^ 2)) *
        (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) := fun m ↦
    (integral_periodicRect_vertSq_mul_vertSix_le (h := h) hL₁ hL₂
      hVb_c hdVb0_c (hV_c m) (hdV_c m 1) hVb0d (hVd m 1)).trans
      (mul_le_mul_of_nonneg_left (l6_vertSix_le_Y6_D6 hL₂ hV_c hdV_c m) (by positivity))
  have hP_le : ∫ x in periodicBox L₁ L₂ h, 1440 * (Vb x ^ 2 * R x ^ 3) ≤
      C * (L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, dVb0 x ^ 2)) *
        (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) := by
    rw [integral_const_mul, hbox_prod]
    have hi : ∀ m : Fin 2, IntegrableOn (fun y ↦ (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
          (∫ z in Ioo (-h) h, V m (slabJoin y z) ^ 6)) (periodicRect L₁ L₂) volume := fun m ↦
      integrableOn_periodicRect_of_continuous ((continuous_integral_Ioo_slabJoin (hVb_c.pow 2)).mul
        (continuous_integral_Ioo_slabJoin ((hV_c m).pow 6)))
    have hint_rect : ∫ y in periodicRect L₁ L₂,
          (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
          (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3) ≤
        4 * ((∫ y in periodicRect L₁ L₂,
              (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
              (∫ z in Ioo (-h) h, V 0 (slabJoin y z) ^ 6)) +
            (∫ y in periodicRect L₁ L₂,
              (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
              (∫ z in Ioo (-h) h, V 1 (slabJoin y z) ^ 6))) := by
      rw [← integral_add (hi 0) (hi 1), ← integral_const_mul]
      refine integral_mono
        (integrableOn_periodicRect_of_continuous
          ((continuous_integral_Ioo_slabJoin (hVb_c.pow 2)).mul
            (continuous_integral_Ioo_slabJoin (hR_c.pow 3))))
        (((hi 0).add (hi 1)).const_mul 4) fun y ↦ ?_
      have hVb_nn : 0 ≤ ∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left (l6_vert_R_cube_le (h := h) hV_c y) hVb_nn
      linarith
    have hsum2 : (∫ y in periodicRect L₁ L₂, (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
            (∫ z in Ioo (-h) h, V 0 (slabJoin y z) ^ 6)) +
          (∫ y in periodicRect L₁ L₂, (∫ z in Ioo (-h) h, Vb (slabJoin y z) ^ 2) *
            (∫ z in Ioo (-h) h, V 1 (slabJoin y z) ^ 6)) ≤
        2 * ((L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) +
            2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) *
              Real.sqrt (∫ x in periodicBox L₁ L₂ h, dVb0 x ^ 2)) *
          (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6)) := by
      linarith [htrace_m 0, htrace_m 1]
    have hconst : 1440 * (2 * h)⁻¹ * (4 * 2) = C := by
      dsimp only [C]; field_simp [hh.ne']; ring
    have hstep := mul_le_mul_of_nonneg_left (hint_rect.trans (mul_le_mul_of_nonneg_left hsum2
      (by norm_num : (0 : ℝ) ≤ 4))) (by positivity : 0 ≤ 1440 * (2 * h)⁻¹)
    have hrw : 1440 * (2 * h)⁻¹ * (4 * (2 * ((L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) +
          2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, dVb0 x ^ 2)) *
          (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6)))) =
        C * (L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) +
          2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, dVb0 x ^ 2)) *
          (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) := by
      rw [← hconst]; ring
    linarith
  have hY6_nn : 0 ≤ Y6 := integral_nonneg fun x ↦
    pow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) 3
  have hD6_nn : 0 ≤ D6 := integral_nonneg fun x ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hI2 : I ^ 2 ≤ C * (L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, Vb x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, dVb0 x ^ 2)) *
        (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) * D6 := by
    have hIeq : I ^ 2 = (∫ x in periodicBox L₁ L₂ h, 6 * (Vb x * dG x)) ^ 2 := sq_abs _
    rw [hIeq]
    exact hcs.trans (mul_le_mul hP_le hQ_le
      (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (by positivity))
  exact hI_ge.trans (l6_young_helper hL₁ hL₂ hP_pos (by positivity) hη hE₀ hG₁
    (integral_nonneg fun _ ↦ sq_nonneg _) hVb_E₀ hVb_P
    (integral_nonneg fun _ ↦ sq_nonneg _) hVb0_G₁ hY6_nn hD6_nn (abs_nonneg _) hI2)

/-- Single-component Reynolds-average bound `6 ∫ R² Vᵢ ∂ᵣ Rᵣᵢ` via integration by parts,
vertical Chebyshev `integral_Ioo_sq_mul_pow_four_le`, anisotropic `L² × L⁶` trace, and
`l6_young_helper`. -/
theorem l6_reynolds_term_le {L₁ L₂ h η E₀ G₁ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hη : 0 < η) (hE₀ : 0 ≤ E₀) (hG₁ : 0 ≤ G₁)
    {V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Rri dRri : EuclideanSpace ℝ (Fin 3) → ℝ} (i r : Fin 2)
    (hV_c : ∀ j, Continuous (V j)) (hdV_c : ∀ j s, Continuous (dV j s))
    (hV_per : ∀ j, IsBoxPeriodic L₁ L₂ h (V j))
    (hVd : ∀ j s x t,
      HasDerivAt (fun u ↦ V j (replaceCoord x s u)) (dV j s (replaceCoord x s t)) t)
    (hR_c : Continuous Rri) (hdR_c : Continuous dRri) (hR_per : IsBoxPeriodic L₁ L₂ h Rri)
    (hRd : ∀ x t,
      HasDerivAt (fun u ↦ Rri (replaceCoord x r.castSucc u))
        (dRri (replaceCoord x r.castSucc t)) t)
    (hR_avg : ∀ y z, Rri (slabJoin y z) =
      (2 * h)⁻¹ * ∫ z' in Ioo (-h) h, V r (slabJoin y z') * V i (slabJoin y z'))
    (hV_E₀ : ∀ j : Fin 2, ∫ x in periodicBox L₁ L₂ h, V j x ^ 2 ≤ E₀)
    (hV_P : ∀ j : Fin 2, ∫ x in periodicBox L₁ L₂ h, V j x ^ 2 ≤ (poincareFreqSq L₁ L₂ h)⁻¹ * G₁)
    (hV0_G₁ : ∀ j : Fin 2, ∫ x in periodicBox L₁ L₂ h, dV j 0 x ^ 2 ≤ G₁) :
    let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ V 0 x ^ 2 + V 1 x ^ 2;
    let Y6 := ∫ x in periodicBox L₁ L₂ h, R x ^ 3;
    let D6 := ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * (∑ j : Fin 2, ∑ s : Fin 3, dV j s x ^ 2);
    let C := 19584 / h;
    let P := poincareFreqSq L₁ L₂ h;
    6 * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * V i x * dRri x ≤
      η * D6 +
        (C * (L₁⁻¹ * P⁻¹ + P⁻¹ + 1) * L₂⁻¹ / (2 * η) +
          (243 / 4 * C ^ 2 * (L₁⁻¹ ^ 2 * P⁻¹ + 4) / (η ^ 3)) * E₀) * G₁ * Y6 := by
  intro R Y6 D6 C P
  have hP_pos : 0 < P := poincareFreqSq_pos hL₁ hL₂ hh
  have hR_cont : Continuous R := (hV_c 0).pow 2 |>.add ((hV_c 1).pow 2)
  have hR_per' : IsBoxPeriodic L₁ L₂ h R := l6_isBoxPeriodic_R hV_per
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ R x ^ 2 * V i x
  let dG : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) * V i x +
    R x ^ 2 * dV i r.castSucc x
  have hG_c : Continuous G := (hR_cont.pow 2).mul (hV_c i)
  have hdG_c : Continuous dG :=
    (((continuous_const.mul hR_cont).mul (((hV_c 0).mul (hdV_c 0 r.castSucc)).add
      ((hV_c 1).mul (hdV_c 1 r.castSucc)))).mul (hV_c i)).add
    ((hR_cont.pow 2).mul (hdV_c i r.castSucc))
  have hGd : ∀ x t, HasDerivAt (fun u ↦ G (replaceCoord x r.castSucc u))
      (dG (replaceCoord x r.castSucc t)) t := fun x t ↦ by
    have hR0 := HasDerivAt.fun_pow (hVd 0 r.castSucc x t) 2
    have hR1 := HasDerivAt.fun_pow (hVd 1 r.castSucc x t) 2
    have hR2 := HasDerivAt.fun_pow (hR0.add hR1) 2
    exact (hR2.mul (hVd i r.castSucc x t)).congr_deriv (by
      dsimp only [dG, R]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply]; ring)
  have hG_per : IsBoxPeriodic L₁ L₂ h G :=
    ⟨fun x ↦ by dsimp only [G]; simp only [hR_per'.1 x, (hV_per i).1 x],
     fun x ↦ by dsimp only [G]; simp only [hR_per'.2.1 x, (hV_per i).2.1 x],
     fun x ↦ by dsimp only [G]; simp only [hR_per'.2.2 x, (hV_per i).2.2 x]⟩
  have hibp := setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh r.castSucc
    hR_c hdR_c hG_c hdG_c hR_per hG_per hRd hGd
  have hrewrite : 6 * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * V i x * dRri x =
      ∫ x in periodicBox L₁ L₂ h, -(6 * (Rri x * dG x)) := by
    have hcomm : (fun x ↦ R x ^ 2 * V i x * dRri x) = fun x ↦ dRri x * G x := by
      ext x; dsimp only [G]; ring
    rw [hcomm, hibp, mul_neg, ← integral_const_mul, ← integral_neg]
  let I : ℝ := |∫ x in periodicBox L₁ L₂ h, -(6 * (Rri x * dG x))|
  have hI_ge : 6 * ∫ x in periodicBox L₁ L₂ h, R x ^ 2 * V i x * dRri x ≤ I := by
    rw [hrewrite]; exact le_abs_self _
  let S1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ z in Ioo (-h) h, R (slabJoin y z)
  have hS1_c : Continuous S1 := continuous_integral_Ioo_slabJoin hR_cont
  have hRri_le : ∀ x, |Rri x| ≤ (2 * h)⁻¹ * S1 (slabHoriz x) := fun x ↦ by
    have hx : x = slabJoin (slabHoriz x) (slabVert x) := (slabJoin_slabHoriz_slabVert (x := x)).symm
    conv_lhs => rw [hx, hR_avg]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * h)⁻¹)]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (integral_mono
      ((((hV_c r).mul (hV_c i)).abs.comp (slabHomeomorph.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      ((hR_cont.comp (slabHomeomorph.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) fun z' ↦ ?_)) (by positivity)
    have hpr : |V r (slabJoin (slabHoriz x) z') * V i (slabJoin (slabHoriz x) z')| ≤
        (V r (slabJoin (slabHoriz x) z') ^ 2 + V i (slabJoin (slabHoriz x) z') ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|V r (slabJoin (slabHoriz x) z')| - |V i (slabJoin (slabHoriz x) z')|),
        sq_abs (V r (slabJoin (slabHoriz x) z')), sq_abs (V i (slabJoin (slabHoriz x) z'))]
    have hvr : V r (slabJoin (slabHoriz x) z') ^ 2 ≤ R (slabJoin (slabHoriz x) z') :=
      l6_sq_le_R (fun j ↦ V j (slabJoin (slabHoriz x) z')) r
    have hvi : V i (slabJoin (slabHoriz x) z') ^ 2 ≤ R (slabJoin (slabHoriz x) z') :=
      l6_sq_le_R (fun j ↦ V j (slabJoin (slabHoriz x) z')) i
    linarith
  have hdG_sq : ∀ x, (-(6 * (Rri x * dG x))) ^ 2 ≤
      (1224 * (2 * h)⁻¹ ^ 2 * (S1 (slabHoriz x) ^ 2 * R x ^ 2)) *
        (R x ^ 2 * (dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2)) := fun x ↦ by
    set S := dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2
    have hVi : V i x ^ 2 ≤ R x := l6_sq_le_R (fun j ↦ V j x) i
    have hdVi : dV i r.castSucc x ^ 2 ≤ S := l6_sq_le_R (fun j ↦ dV j r.castSucc x) i
    have hR_nn : 0 ≤ R x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcs1 : (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) ^ 2 ≤ R x * S := by
      dsimp only [R, S]
      nlinarith [sq_nonneg (V 0 x * dV 1 r.castSucc x - V 1 x * dV 0 r.castSucc x)]
    have h1 : (4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) * V i x) ^ 2 ≤
        16 * R x ^ 4 * S := by
      have ha := mul_le_mul_of_nonneg_left hcs1 (by positivity : 0 ≤ 16 * R x ^ 2)
      have hb := mul_le_mul ha hVi (sq_nonneg _) (by positivity)
      calc (4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) * V i x) ^ 2
          = 16 * R x ^ 2 * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) ^ 2 *
              V i x ^ 2 := by ring
        _ ≤ 16 * R x ^ 2 * (R x * S) * R x := hb
        _ = 16 * R x ^ 4 * S := by ring
    have h2 : (R x ^ 2 * dV i r.castSucc x) ^ 2 ≤ R x ^ 4 * S := by
      calc (R x ^ 2 * dV i r.castSucc x) ^ 2 = R x ^ 4 * dV i r.castSucc x ^ 2 := by ring
        _ ≤ R x ^ 4 * S := mul_le_mul_of_nonneg_left hdVi (by positivity)
    have hdg : dG x ^ 2 ≤ 34 * R x ^ 4 * S := by
      have hsq := sq_add_le_two_mul
        (4 * R x * (V 0 x * dV 0 r.castSucc x + V 1 x * dV 1 r.castSucc x) * V i x)
        (R x ^ 2 * dV i r.castSucc x)
      dsimp only [dG]; linarith
    have hRri_sq : Rri x ^ 2 ≤ (2 * h)⁻¹ ^ 2 * S1 (slabHoriz x) ^ 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hRri_le x) 2
      rw [sq_abs, mul_pow] at hp; exact hp
    have hmul := mul_le_mul hRri_sq hdg (sq_nonneg _) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 36)
    calc (-(6 * (Rri x * dG x))) ^ 2 = 36 * (Rri x ^ 2 * dG x ^ 2) := by ring
      _ ≤ 36 * ((2 * h)⁻¹ ^ 2 * S1 (slabHoriz x) ^ 2 * (34 * R x ^ 4 * S)) := hmul2
      _ = 1224 * (2 * h)⁻¹ ^ 2 * (S1 (slabHoriz x) ^ 2 * R x ^ 2) * (R x ^ 2 * S) := by ring
  have hcs := sq_integral_periodicBox_le_mul_of_sq_le L₁ L₂ h
    (H := fun x ↦ -(6 * (Rri x * dG x)))
    (P := fun x ↦ 1224 * (2 * h)⁻¹ ^ 2 * (S1 (slabHoriz x) ^ 2 * R x ^ 2))
    (Q := fun x ↦ R x ^ 2 * (dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2))
    (continuous_const.mul (hR_c.mul hdG_c)).neg
    (continuous_const.mul
      (((hS1_c.comp (continuous_fst.comp slabHomeomorph.symm.continuous)).pow 2).mul
        (hR_cont.pow 2)))
    ((hR_cont.pow 2).mul (((hdV_c 0 r.castSucc).pow 2).add ((hdV_c 1 r.castSucc).pow 2)))
    (fun x ↦ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun x ↦ mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    hdG_sq
  have hQ_le : ∫ x in periodicBox L₁ L₂ h,
      R x ^ 2 * (dV 0 r.castSucc x ^ 2 + dV 1 r.castSucc x ^ 2) ≤ D6 :=
    l6_dV_slice_le_D6 hV_c hdV_c r
  have hcheb : ∀ y : EuclideanSpace ℝ (Fin 2),
      S1 y ^ 2 * (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 2) ≤
        (2 * h) * (S1 y * ∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3) := fun y ↦ by
    have hsq_cont : ContinuousOn (fun z ↦ Real.sqrt (R (slabJoin y z))) (Icc (-h) h) :=
      (hR_cont.sqrt.comp (slabHomeomorph.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn
    have hch := integral_Ioo_sq_mul_pow_four_le (by linarith : -h ≤ h) hsq_cont
    have hr2 : (fun z ↦ Real.sqrt (R (slabJoin y z)) ^ 2) = fun z ↦ R (slabJoin y z) := by
      ext z; exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hr4 : (fun z ↦ Real.sqrt (R (slabJoin y z)) ^ 4) = fun z ↦ R (slabJoin y z) ^ 2 := by
      ext z
      calc Real.sqrt (R (slabJoin y z)) ^ 4 = (Real.sqrt (R (slabJoin y z)) ^ 2) ^ 2 := by ring
        _ = R (slabJoin y z) ^ 2 := by rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hr6 : (fun z ↦ Real.sqrt (R (slabJoin y z)) ^ 6) = fun z ↦ R (slabJoin y z) ^ 3 := by
      ext z
      calc Real.sqrt (R (slabJoin y z)) ^ 6 = (Real.sqrt (R (slabJoin y z)) ^ 2) ^ 3 := by ring
        _ = R (slabJoin y z) ^ 3 := by rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [hr2, hr4, hr6] at hch
    have hS1_nn : 0 ≤ S1 y := integral_nonneg fun z ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hch hS1_nn
    dsimp only [S1] at hmul ⊢
    linarith
  have hA_max : ∀ a : Fin 2,
      L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, V a x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, V a x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, dV a 0 x ^ 2) ≤
      L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, R x) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, R x) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2 + dV 1 0 x ^ 2) := fun a ↦ by
    have hVa : ∫ x in periodicBox L₁ L₂ h, V a x ^ 2 ≤ ∫ x in periodicBox L₁ L₂ h, R x :=
      integral_mono (integrableOn_periodicBox_of_continuous ((hV_c a).pow 2))
        (integrableOn_periodicBox_of_continuous hR_cont) fun x ↦ l6_sq_le_R (fun j ↦ V j x) a
    have hdVa : ∫ x in periodicBox L₁ L₂ h, dV a 0 x ^ 2 ≤
        ∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2 + dV 1 0 x ^ 2 :=
      integral_mono (integrableOn_periodicBox_of_continuous ((hdV_c a 0).pow 2))
        (integrableOn_periodicBox_of_continuous (((hdV_c 0 0).pow 2).add ((hdV_c 1 0).pow 2)))
        fun x ↦ l6_sq_le_R (fun j ↦ dV j 0 x) a
    have h1 := mul_le_mul_of_nonneg_left hVa (by positivity : 0 ≤ L₁⁻¹)
    have h2 := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVa) (by norm_num : (0 : ℝ) ≤ 2))
      (Real.sqrt_le_sqrt hdVa) (Real.sqrt_nonneg _) (by positivity)
    linarith
  have htrace_ab : ∀ a b : Fin 2,
      ∫ y in periodicRect L₁ L₂,
          (∫ z in Ioo (-h) h, V a (slabJoin y z) ^ 2) *
          (∫ z in Ioo (-h) h, V b (slabJoin y z) ^ 6) ≤
        (L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, R x) +
          2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, R x) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2 + dV 1 0 x ^ 2)) *
        (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) := fun a b ↦
    (integral_periodicRect_vertSq_mul_vertSix_le (h := h) hL₁ hL₂
      (hV_c a) (hdV_c a 0) (hV_c b) (hdV_c b 1) (hVd a 0) (hVd b 1)).trans
      (mul_le_mul (hA_max a) (l6_vertSix_le_Y6_D6 hL₂ hV_c hdV_c b) (by positivity) (by positivity))
  have hS1S3_le : ∫ y in periodicRect L₁ L₂, S1 y * (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3) ≤
      16 * ((L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, R x) +
          2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, R x) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2 + dV 1 0 x ^ 2)) *
        (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6)) := by
    let F : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun a b y ↦
      (∫ z in Ioo (-h) h, V a (slabJoin y z) ^ 2) * (∫ z in Ioo (-h) h, V b (slabJoin y z) ^ 6)
    have hFi : ∀ a b, IntegrableOn (F a b) (periodicRect L₁ L₂) volume := fun a b ↦
      integrableOn_periodicRect_of_continuous
        ((continuous_integral_Ioo_slabJoin ((hV_c a).pow 2)).mul
          (continuous_integral_Ioo_slabJoin ((hV_c b).pow 6)))
    have hpt : ∀ y, S1 y * (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3) ≤
        4 * (F 0 0 y + F 0 1 y + F 1 0 y + F 1 1 y) := fun y ↦ by
      have hS1_eq : S1 y = (∫ z in Ioo (-h) h, V 0 (slabJoin y z) ^ 2) +
          (∫ z in Ioo (-h) h, V 1 (slabJoin y z) ^ 2) := by
        dsimp only [S1, R]
        exact integral_add
          ((((hV_c 0).pow 2).comp (slabHomeomorph.continuous.comp
            (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)
          ((((hV_c 1).pow 2).comp (slabHomeomorph.continuous.comp
            (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)
      have hS1_nn : 0 ≤ S1 y := integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (l6_vert_R_cube_le (h := h) hV_c y) hS1_nn
      dsimp only [F]
      rw [hS1_eq] at hmul ⊢
      linarith
    have hint_le : ∫ y in periodicRect L₁ L₂, S1 y * (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3) ≤
        4 * ((∫ y in periodicRect L₁ L₂, F 0 0 y) + (∫ y in periodicRect L₁ L₂, F 0 1 y) +
          (∫ y in periodicRect L₁ L₂, F 1 0 y) + (∫ y in periodicRect L₁ L₂, F 1 1 y)) := by
      have hF01 : IntegrableOn (fun y ↦ F 0 0 y + F 0 1 y) (periodicRect L₁ L₂) volume :=
        (hFi 0 0).add (hFi 0 1)
      have hF010 : IntegrableOn (fun y ↦ F 0 0 y + F 0 1 y + F 1 0 y)
          (periodicRect L₁ L₂) volume := hF01.add (hFi 1 0)
      have hFsum : IntegrableOn (fun y ↦ F 0 0 y + F 0 1 y + F 1 0 y + F 1 1 y)
          (periodicRect L₁ L₂) volume := hF010.add (hFi 1 1)
      rw [← integral_add (hFi 0 0) (hFi 0 1), ← integral_add hF01 (hFi 1 0),
        ← integral_add hF010 (hFi 1 1), ← integral_const_mul]
      refine integral_mono
        (integrableOn_periodicRect_of_continuous (hS1_c.mul
          (continuous_integral_Ioo_slabJoin (hR_cont.pow 3))))
        (hFsum.const_mul 4) hpt
    linarith [htrace_ab 0 0, htrace_ab 0 1, htrace_ab 1 0, htrace_ab 1 1]
  let A : ℝ := (∫ x in periodicBox L₁ L₂ h, R x) / 2
  let B : ℝ := (∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2 + dV 1 0 x ^ 2) / 2
  have hP_le : ∫ x in periodicBox L₁ L₂ h,
        1224 * (2 * h)⁻¹ ^ 2 * (S1 (slabHoriz x) ^ 2 * R x ^ 2) ≤
      C * (L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B) *
        (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) := by
    have hbox_eq : ∫ x in periodicBox L₁ L₂ h, S1 (slabHoriz x) ^ 2 * R x ^ 2 =
        ∫ y in periodicRect L₁ L₂, S1 y ^ 2 * (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 2) := by
      have hint_box : IntegrableOn (fun x ↦ S1 (slabHoriz x) ^ 2 * R x ^ 2)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          (((hS1_c.comp (continuous_fst.comp slabHomeomorph.symm.continuous)).pow 2).mul
            (hR_cont.pow 2))
      rw [setIntegral_periodicBox hint_box]
      refine setIntegral_congr_fun (isOpen_periodicRect L₁ L₂).measurableSet fun y _ ↦ ?_
      simp_rw [slabHoriz_slabJoin, integral_const_mul]
    rw [integral_const_mul, hbox_eq]
    have hch_int : ∫ y in periodicRect L₁ L₂, S1 y ^ 2 * (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 2) ≤
        (2 * h) * ∫ y in periodicRect L₁ L₂, S1 y * (∫ z in Ioo (-h) h, R (slabJoin y z) ^ 3) := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrableOn_periodicRect_of_continuous ((hS1_c.pow 2).mul
          (continuous_integral_Ioo_slabJoin (hR_cont.pow 2))))
        ((integrableOn_periodicRect_of_continuous (hS1_c.mul
          (continuous_integral_Ioo_slabJoin (hR_cont.pow 3)))).const_mul (2 * h)) hcheb
    have hhalf : L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, R x) +
          2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, R x) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2 + dV 1 0 x ^ 2) =
        2 * (L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B) := by
      have h1 : Real.sqrt A * Real.sqrt B =
          (Real.sqrt (∫ x in periodicBox L₁ L₂ h, R x) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2 + dV 1 0 x ^ 2)) / 2 := by
        dsimp only [A, B]
        rw [Real.sqrt_div (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)),
          Real.sqrt_div (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)),
          div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      rw [mul_assoc 2 (Real.sqrt A) (Real.sqrt B), h1]; dsimp only [A]; ring
    have hstep := mul_le_mul_of_nonneg_left
      (hch_int.trans (mul_le_mul_of_nonneg_left hS1S3_le (by positivity)))
      (by positivity : 0 ≤ 1224 * (2 * h)⁻¹ ^ 2)
    have hconst : 1224 * (2 * h)⁻¹ ^ 2 * (2 * h * 16 * 2) = C := by
      dsimp only [C]; field_simp [hh.ne']; ring
    rw [hhalf] at hstep
    have hrw : 1224 * (2 * h)⁻¹ ^ 2 *
        (2 * h * (16 * (2 * (L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B) *
          (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6)))) =
        C * (L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B) *
          (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) := by
      rw [← hconst]; ring
    linarith
  have hY6_nn : 0 ≤ Y6 := integral_nonneg fun x ↦
    pow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) 3
  have hD6_nn : 0 ≤ D6 := integral_nonneg fun x ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_eq : A = ((∫ x in periodicBox L₁ L₂ h, V 0 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, V 1 x ^ 2)) / 2 := by
    have hi0 : IntegrableOn (fun x ↦ V 0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hV_c 0).pow 2)
    have hi1 : IntegrableOn (fun x ↦ V 1 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hV_c 1).pow 2)
    dsimp only [A, R]
    rw [integral_add hi0 hi1]
  have hB_eq : B = ((∫ x in periodicBox L₁ L₂ h, dV 0 0 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, dV 1 0 x ^ 2)) / 2 := by
    have hi0 : IntegrableOn (fun x ↦ dV 0 0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hdV_c 0 0).pow 2)
    have hi1 : IntegrableOn (fun x ↦ dV 1 0 x ^ 2) (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hdV_c 1 0).pow 2)
    dsimp only [B]
    rw [integral_add hi0 hi1]
  have hA_nn : 0 ≤ A := div_nonneg (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by norm_num)
  have hB_nn : 0 ≤ B := div_nonneg (integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by norm_num)
  have hA_E₀ : A ≤ E₀ := by rw [hA_eq]; linarith [hV_E₀ 0, hV_E₀ 1]
  have hA_P : A ≤ P⁻¹ * G₁ := by rw [hA_eq]; linarith [hV_P 0, hV_P 1]
  have hB_G₁ : B ≤ G₁ := by rw [hB_eq]; linarith [hV0_G₁ 0, hV0_G₁ 1]
  have hI2 : I ^ 2 ≤ C * (L₁⁻¹ * A + 2 * Real.sqrt A * Real.sqrt B) *
        (L₂⁻¹ * Y6 + 6 * Real.sqrt Y6 * Real.sqrt D6) * D6 := by
    have hIeq : I ^ 2 = (∫ x in periodicBox L₁ L₂ h, -(6 * (Rri x * dG x))) ^ 2 := sq_abs _
    rw [hIeq]
    exact hcs.trans (mul_le_mul hP_le hQ_le
      (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (by positivity))
  exact hI_ge.trans (l6_young_helper hL₁ hL₂ hP_pos (by positivity) hη hE₀ hG₁
    hA_nn hA_E₀ hA_P hB_nn hB_G₁ hY6_nn hD6_nn (abs_nonneg _) hI2)

end L6Instantaneous

end

end

end TauCeti.PDE
