module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MomentBootstrap

import PaperLib.Analysis.NonlinearKineticDecoupling.MomentInterp

/-!
# Proof of the Bourgain–Demeter–Guth `ℓ^2` Moment-Curve Decoupling Theorem

Assembles the full proof under standard Lean axioms of
`MeasureTheory.bourgainDemeterGuth_momentCurve_decoupling`
from Plancherel `L^2` orthogonality, strong dimensional induction on the critical exponent
`k(k + 1)`, and vector-valued complex interpolation.

## Main declarations

- `MeasureTheory.hasSepDecoupling_l2`: Plancherel `L^2` decoupling for `h`-separated `λ`-dilated
  Frenet balls in any dimension `k ≥ 1` with constant `√(2λ + 1)`.
- `MeasureTheory.critical_sepDecoupling`: strong induction on dimension `k ≥ 1` combining the
  `k = 1` base case (`hasSepDecoupling_k1_l2`) with the dimension-induction bootstrap
  (`critical_sepDecoupling_step`).
- `MeasureTheory.momentCurve_decoupling_core`: upgrades `λ = 1` to `λ = 2` via
  `hasSepDecoupling_of_unit`, specializes to `momentIntervalPartition` via
  `hasSepDecoupling_to_momentIntervalPartition`, and interpolates between `p₀ = 2`
  (`hasSepDecoupling_l2`) and `p₁ = k(k + 1)` via `momentTube_decoupling_interp`.
-/

@[expose] public section

namespace MeasureTheory

open Real FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

section Assembly

/-- Plancherel `L^2` separated-center decoupling in arbitrary dimension `k ≥ 1` and dilation
`lam ≥ 0`, with explicit constant `√(2 * lam + 1)`. -/
theorem hasSepDecoupling_l2 {k : ℕ} (hk : 1 ≤ k) {lam h : ℝ} (hlam : 0 ≤ lam) (hh : 0 < h) :
    HasSepDecoupling k lam 2 h (Real.sqrt (2 * lam + 1)) := by
  intro M t f _ hsep hsupp
  let i0 : Fin k := ⟨0, hk⟩
  have hcoord : ∀ m (ξ : EuclideanSpace ℝ (Fin k)),
      ξ ∈ momentFrenetBall k lam h (t m) → |ξ i0 - t m| ≤ lam * h := fun m ξ hξ ↦ by
    rcases (mem_momentFrenetBall_iff).mp hξ with ⟨c, hc, rfl⟩
    have hpt : (EuclideanSpace.momentCurve k (t m) +
        ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) (t m)) i0 =
        t m + ∑ j : Fin k, c j * (((1 : ℕ).descFactorial (j.1 + 1) : ℝ) *
          (t m) ^ (1 - (j.1 + 1))) := by
      simp only [WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.momentCurve_apply,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        bourgainDemeterIteratedDeriv_momentCurve, i0, zero_add, pow_one]
    have hsum : ∑ j : Fin k, c j * (((1 : ℕ).descFactorial (j.1 + 1) : ℝ) *
        (t m) ^ (1 - (j.1 + 1))) = c i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro j _ hne
        have hj : 1 < j.1 + 1 := by
          have hval : j.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
          omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero, zero_mul, mul_zero]
      · intro hni; exact absurd (Finset.mem_univ i0) hni
    rw [hpt, hsum, add_sub_cancel_left]
    have hc0 := hc i0
    simpa only [i0, zero_add, pow_one] using hc0
  have hsq_eq : ∀ g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      (eLpNorm g (ENNReal.ofReal 2) volume) ^ 2 = ENNReal.ofReal (∫ ξ, ‖𝓕 g ξ‖ ^ 2) := fun g ↦ by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      g.continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    rw [← (SchwartzMap.integral_norm_sq_fourier g).symm]
    have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) volume := ((g.memLp 2 volume).norm).integrable_sq
    calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two]
      _ = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin k),
      ‖𝓕 (∑ m : Fin M, f m) ξ‖ ^ 2 ≤ (2 * lam + 1) * ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2 := fun ξ ↦ by
    have hsumF : 𝓕 (∑ m : Fin M, f m) ξ = ∑ m : Fin M, 𝓕 (f m) ξ := by
      change (SchwartzMap.fourierTransformCLM ℂ (∑ m : Fin M, f m)) ξ = _
      rw [map_sum, sum_apply]; rfl
    rw [hsumF]
    let S : Finset (Fin M) := Finset.univ.filter (fun m ↦ 𝓕 (f m) ξ ≠ 0)
    have hsumS : ∑ m : Fin M, 𝓕 (f m) ξ = ∑ m ∈ S, 𝓕 (f m) ξ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hm
    rw [hsumS]
    have h1 := norm_sum_le S (fun m ↦ 𝓕 (f m) ξ)
    have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun m ↦ ‖𝓕 (f m) ξ‖)
    have hcs : ‖∑ m ∈ S, 𝓕 (f m) ξ‖ ^ 2 ≤ (S.card : ℝ) * ∑ m ∈ S, ‖𝓕 (f m) ξ‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hcardR : (S.card : ℝ) ≤ 2 * lam + 1 := by
      let eS := S.equivFin
      have htS : ∀ idx : Fin S.card,
          t (eS.symm idx).1 ∈ Set.Icc (ξ i0 - lam * h) (ξ i0 + lam * h) := fun idx ↦ by
        have hne : 𝓕 (f (eS.symm idx).1) ξ ≠ 0 := (Finset.mem_filter.mp (eS.symm idx).2).2
        have hmem : ξ ∈ momentFrenetBall k lam h (t (eS.symm idx).1) :=
          hsupp _ (subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe]))
        have habs := hcoord _ ξ hmem
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith⟩
      have hsepS : ∀ i₁ i₂ : Fin S.card, i₁ ≠ i₂ → h ≤ |t (eS.symm i₁).1 - t (eS.symm i₂).1| :=
        fun i₁ i₂ hne ↦ hsep _ _ fun hEq ↦ hne (eS.symm.injective (Subtype.ext hEq))
      have hc := card_le_of_sep_real (a := ξ i0 - lam * h) (b := ξ i0 + lam * h)
        (by nlinarith) hh htS hsepS
      have hdiv : (ξ i0 + lam * h - (ξ i0 - lam * h)) / h = 2 * lam := by
        field_simp [hh.ne']; ring
      rwa [hdiv] at hc
    have hsub : ∑ m ∈ S, ‖𝓕 (f m) ξ‖ ^ 2 ≤ ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ ↦ sq_nonneg _)
    nlinarith [Finset.sum_nonneg (s := S) (fun m _ ↦ sq_nonneg ‖𝓕 (f m) ξ‖)]
  have hint_lhs : Integrable (fun ξ ↦ ‖𝓕 (∑ m : Fin M, f m) ξ‖ ^ 2) volume :=
    (((𝓕 (∑ m : Fin M, f m)).memLp 2 volume).norm).integrable_sq
  have hint_m : ∀ m : Fin M, Integrable (fun ξ ↦ ‖𝓕 (f m) ξ‖ ^ 2) volume :=
    fun m ↦ (((𝓕 (f m)).memLp 2 volume).norm).integrable_sq
  have hint_rhs : Integrable (fun ξ ↦ (2 * lam + 1) * ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2) volume :=
    (integrable_finsetSum Finset.univ (fun m _ ↦ hint_m m)).const_mul _
  have hint_le : ∫ ξ, ‖𝓕 (∑ m : Fin M, f m) ξ‖ ^ 2 ≤
      (2 * lam + 1) * ∑ m : Fin M, ∫ ξ, ‖𝓕 (f m) ξ‖ ^ 2 := by
    calc ∫ ξ, ‖𝓕 (∑ m : Fin M, f m) ξ‖ ^ 2
        ≤ ∫ ξ, (2 * lam + 1) * ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2 :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (2 * lam + 1) * ∫ ξ, ∑ m : Fin M, ‖𝓕 (f m) ξ‖ ^ 2 := integral_const_mul _ _
      _ = (2 * lam + 1) * ∑ m : Fin M, ∫ ξ, ‖𝓕 (f m) ξ‖ ^ 2 := by
          rw [integral_finsetSum Finset.univ (fun m _ ↦ hint_m m)]
  have hsq_bound : eLpNorm (∑ m : Fin M, (f m : EuclideanSpace ℝ (Fin k) → ℂ))
      (ENNReal.ofReal 2) volume ^ 2 ≤
      ENNReal.ofReal (2 * lam + 1) *
        ∑ m : Fin M, eLpNorm (f m) (ENNReal.ofReal 2) volume ^ 2 := by
    rw [← coe_finset_sum_schwartz, hsq_eq]
    simp_rw [hsq_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hrpow := ENNReal.rpow_le_rpow hsq_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num), ← Real.sqrt_eq_rpow] at hrpow
  exact hrpow

/-- Critical-exponent separated-center decoupling holds in every dimension `k ≥ 1` and for every
`ε > 0`, by strong induction on `k`. -/
theorem critical_sepDecoupling (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      HasSepDecoupling k 1 (k * (k + 1) : ℝ) h (C * h ^ (-ε)) := by
  induction k using Nat.strong_induction_on generalizing ε with
  | _ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hgt
    · refine ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), fun h hh ↦ ?_⟩
      have hpow_ge1 : 1 ≤ h ^ (-ε) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh.1 hh.2 (by linarith)
      have hbase : HasSepDecoupling 1 1 (((1 : ℕ) * ((1 : ℕ) + 1) : ℝ)) h (Real.sqrt 3) := by
        simpa only [Nat.cast_one, one_mul, one_add_one_eq_two] using hasSepDecoupling_k1_l2 hh.1
      refine hasSepDecoupling_mono zero_le_one le_rfl hh.1.le ?_ hbase
      exact le_mul_of_one_le_right (Real.sqrt_nonneg 3) hpow_ge1
    · exact critical_sepDecoupling_step k (by omega) (fun r hr hrk {_} hε' ↦ ih r hrk hr hε') hε

/-- Core (under standard Lean axioms) Bourgain–Demeter–Guth `ℓ^2` moment-curve decoupling theorem on
`momentIntervalPartition k δ` for all `k ≥ 2`, `2 ≤ p ≤ k(k + 1)`, `ε > 0`, and `δ ∈ (0, 1]`. -/
theorem momentCurve_decoupling_core {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpk : p ≤ (k * (k + 1) : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        (∀ I ∈ momentIntervalPartition k δ,
          tsupport (𝓕 (fTube I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
            momentCurveFrenetTube k δ I) →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk2_le : (2 : ℝ) ≤ (k * (k + 1) : ℝ) := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  obtain ⟨C_crit, hC_crit_pos, hC_crit⟩ :=
    critical_sepDecoupling k hk1 (ε := (k : ℝ) * ε) (mul_pos hk_pos hε)
  let C_crit' : ℝ := max 1 C_crit
  have hC_crit'_ge1 : 1 ≤ C_crit' := le_max_left _ _
  let C₁ : ℝ := Real.sqrt (8 * (2 : ℝ) + 2) * C_crit'
  have hC₁_pos : 0 < C₁ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  let C_K : ℝ := max 1 (eLpNorm (schwartzUnitKernel k) 1 volume).toReal
  have hC_K_pos : 0 < C_K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_le : eLpNorm (schwartzUnitKernel k) 1 volume ≤ ENNReal.ofReal C_K := by
    rw [← ENNReal.ofReal_toReal (eLpNorm_schwartzUnitKernel_one_lt_top k).ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let C : ℝ := max (Real.sqrt 5) C₁ * C_K
  have hC_pos : 0 < C :=
    mul_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (le_max_left _ _)) hC_K_pos
  refine ⟨C, hC_pos, fun δ hδ_pos hδ_le1 fTube hsupp ↦ ?_⟩
  let h : ℝ := δ ^ (1 / (k : ℝ))
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hδ_pos _
  have hδ_pow_ge1 : 1 ≤ δ ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ_pos hδ_le1 (by linarith)
  have hh_rpow_eq : h ^ (-((k : ℝ) * ε)) = δ ^ (-ε) := by
    dsimp only [h]
    rw [← Real.rpow_mul hδ_pos.le]
    congr 1
    field_simp [hk_pos.ne']
  -- Endpoint `p₀ = 2` at dilation `lam = 2`.
  have hdec0 : ∀ g : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      (∀ I ∈ momentIntervalPartition k δ,
        tsupport (𝓕 (g I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 2 δ I) →
      eLpNorm (∑ I ∈ momentIntervalPartition k δ, g I) (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal (Real.sqrt 5) *
          (∑ I ∈ momentIntervalPartition k δ,
            eLpNorm (g I) (ENNReal.ofReal 2) volume ^ 2) ^ (1 / 2 : ℝ) := by
    intro g hg
    have hl2 : HasSepDecoupling k 2 2 h (Real.sqrt 5) := by
      simpa only [show (2 : ℝ) * 2 + 1 = 5 by norm_num] using
        hasSepDecoupling_l2 (k := k) hk1 (lam := 2) (by norm_num) hh_pos
    exact hasSepDecoupling_to_momentIntervalPartition hδ_pos hl2 g hg
  -- Endpoint `p₁ = k(k + 1)` at dilation `lam = 2`.
  have hdec1_sep : HasSepDecoupling k 2 (k * (k + 1) : ℝ) h (C₁ * δ ^ (-ε)) := by
    have hD_ge1 : 1 ≤ C_crit' * δ ^ (-ε) :=
      one_le_mul_of_one_le_of_one_le hC_crit'_ge1 hδ_pow_ge1
    have hunit := hasSepDecoupling_of_unit (k := k) (p := (k * (k + 1) : ℝ)) (lam := 2)
      (h := h) (D := C_crit' * δ ^ (-ε)) (by linarith) (by norm_num) hh_pos hD_ge1 fun hle ↦ by
        have hpos : 0 < 8 * (2 : ℝ) * h := by positivity
        have hbase := hC_crit (8 * (2 : ℝ) * h) ⟨hpos, hle⟩
        refine hasSepDecoupling_mono zero_le_one le_rfl hpos.le ?_ hbase
        have hge : h ≤ 8 * (2 : ℝ) * h := by nlinarith
        have hrp : (8 * (2 : ℝ) * h) ^ (-((k : ℝ) * ε)) ≤ h ^ (-((k : ℝ) * ε)) :=
          Real.rpow_le_rpow_of_nonpos hh_pos hge (by nlinarith)
        rw [hh_rpow_eq] at hrp
        exact mul_le_mul (le_max_right 1 C_crit) hrp (by positivity) (by positivity)
    refine hasSepDecoupling_mono (by norm_num) le_rfl hh_pos.le (le_of_eq ?_) hunit
    dsimp only [C₁]; ring
  have hdec1 : ∀ g : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      (∀ I ∈ momentIntervalPartition k δ,
        tsupport (𝓕 (g I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 2 δ I) →
      eLpNorm (∑ I ∈ momentIntervalPartition k δ, g I) (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ≤
        ENNReal.ofReal (C₁ * δ ^ (-ε)) *
          (∑ I ∈ momentIntervalPartition k δ,
            eLpNorm (g I) (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ^ 2) ^ (1 / 2 : ℝ) :=
    fun g hg ↦ hasSepDecoupling_to_momentIntervalPartition hδ_pos hdec1_sep g hg
  -- Interpolate from `p₀ = 2` and `p₁ = k(k + 1)` to arbitrary `p ∈ [2, k(k + 1)]`.
  have hf_tube : ∀ I ∈ momentIntervalPartition k δ,
      tsupport (𝓕 (fTube I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 1 δ I := fun I hI ↦ by
    rw [momentTube_one_eq_frenetTube]
    exact hsupp I hI
  have hinterp := momentTube_decoupling_interp hδ_pos (momentIntervalPartition k δ)
    (by norm_num : (1 : ℝ) ≤ 2) hp₂ hpk (Real.sqrt_nonneg 5) (by positivity)
    hdec0 hdec1 fTube hf_tube
  refine hinterp.trans (mul_le_mul_of_nonneg_right ?_ bot_le)
  have hmax_le : max (Real.sqrt 5) (C₁ * δ ^ (-ε)) ≤ max (Real.sqrt 5) C₁ * δ ^ (-ε) := by
    refine max_le ?_ ?_
    · calc Real.sqrt 5 ≤ Real.sqrt 5 * δ ^ (-ε) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg 5) hδ_pow_ge1
        _ ≤ max (Real.sqrt 5) C₁ * δ ^ (-ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc ENNReal.ofReal (max (Real.sqrt 5) (C₁ * δ ^ (-ε))) * eLpNorm (schwartzUnitKernel k) 1 volume
      ≤ ENNReal.ofReal (max (Real.sqrt 5) C₁ * δ ^ (-ε)) * ENNReal.ofReal C_K :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hmax_le) hK_le
    _ = ENNReal.ofReal (C * δ ^ (-ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C]; ring

end Assembly

end MeasureTheory
