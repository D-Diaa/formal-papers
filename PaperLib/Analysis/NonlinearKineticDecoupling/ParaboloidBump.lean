module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidSlab

/-!
# Local Cube Bumps, General-Scale Upgrade, and Bourgain–Guth Term Estimates

Constructs the frequency-localized cube bump and proves the general-scale dyadic upgrade,
unified slab decoupling wrapper, and the Bourgain–Guth tail, narrow, and broad estimates.

## Main declarations

* `MeasureTheory.exists_localCubeBump`: Schwartz local cube bump on `ℝ^{m + 1}` dominating `1`
  on `unitFreqCube (m + 1)` with Fourier support in the ball of radius `1 / 2` and `prodWeight`
  decay.
* `MeasureTheory.idxCast`, `MeasureTheory.idxCast_injective`, `MeasureTheory.idxCast_cap`,
  `MeasureTheory.idxCast_center`: paraboloid grid reindexing along scale equalities.
* `MeasureTheory.enorm_add_rpow_le`, `MeasureTheory.rpow_three_sum_le`,
  `MeasureTheory.latticeCube`, `MeasureTheory.volume_latticeCube`,
  `MeasureTheory.lintegral_eq_tsum_latticeCube`, `MeasureTheory.capL2Avg`: `ℝ≥0∞` power bounds,
  axis-aligned lattice cube partition, and weighted `L²` cap averages.
* `MeasureTheory.stdParabDecoupling_dyadic_to_general`: upgrades dyadic aperture-`2` paraboloid
  decoupling to all scales `N ≥ 1` and apertures `A ≥ 1`.
* `MeasureTheory.slab_decoupling_uniform`: uniform slab decoupling wrapper across all dimensions
  `m ≥ 1` from lower-dimensional `StdParabDecoupling`.
* `MeasureTheory.tail_bernstein_and_global`, `MeasureTheory.narrow_cube_sum_bound`,
  `MeasureTheory.broad_cube_sum_bound`: the Bourgain–Guth tail, narrow, and broad lattice-cube
  estimates.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Local Cube Bump and Support Expansion -/

section LocalCubeBump

private noncomputable def bumpShiftScale {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {L : ℝ} (hL : 0 < L) (a : EuclideanSpace ℝ (Fin n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun x : EuclideanSpace ℝ (Fin n) ↦ x + (-a)) (by fun_prop)
    (isometry_add_right (-a)).antilipschitzWith
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))) ψ)

private lemma bumpShiftScale_apply {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {L : ℝ} (hL : 0 < L) (a x : EuclideanSpace ℝ (Fin n)) :
    bumpShiftScale ψ hL a x = ψ (L⁻¹ • (x - a)) := by
  change ψ (L⁻¹ • (x + -a)) = _; rw [sub_eq_add_neg]

private lemma fourier_bumpShiftScale_apply {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {L : ℝ} (hL : 0 < L) (a ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (bumpShiftScale ψ hL a) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ =
      Real.fourierChar (-⟪a, ξ⟫) • ((L ^ n : ℝ) •
        (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (L • ξ)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have hfun : (bumpShiftScale ψ hL a : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ ψ (L⁻¹ • (x - a)) := funext (bumpShiftScale_apply ψ hL a)
  rw [hfun, Real.fourier_eq]
  rw [← integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.fourierChar (-⟪x, ξ⟫) • ψ (L⁻¹ • (x - a))) a]
  have hpull : ∫ x, Real.fourierChar (-⟪x + a, ξ⟫) • ψ (L⁻¹ • (x + a - a)) =
      Real.fourierChar (-⟪a, ξ⟫) • ∫ x, Real.fourierChar (-⟪x, ξ⟫) • ψ (L⁻¹ • x) := by
    have hsm : ∀ (u : Circle) (F : EuclideanSpace ℝ (Fin n) → ℂ),
        ∫ x, u • F x = u • ∫ x, F x := fun u F ↦ integral_const_mul (u : ℂ) F
    rw [← hsm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [add_sub_cancel_right, inner_add_left, neg_add, AddChar.map_add_eq_mul,
      mul_comm (Real.fourierChar (-⟪x, ξ⟫)), mul_smul]
  rw [hpull]; congr 1
  have hdil := TauCeti.fourier_comp_smul (ψ : EuclideanSpace ℝ (Fin n) → ℂ) L⁻¹ ξ
  rw [Real.fourier_eq] at hdil
  simpa [finrank_euclideanSpace_fin, abs_of_pos hL, inv_pow] using hdil

/-- Existence of a Schwartz local cube bump `ψ` on `ℝ^{m + 1}` satisfying `1 ≤ ‖ψ z‖` on
`unitFreqCube (m + 1)`, Fourier support strictly inside the open ball of radius `1 / 2`, and
pointwise decay `‖ψ z‖ ≤ C_ψ * prodWeight 2 0 1 z` for some `C_ψ > 0`. -/
lemma exists_localCubeBump (m : ℕ) :
    ∃ (C_ψ : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      0 < C_ψ ∧ (∀ z ∈ unitFreqCube (m + 1), 1 ≤ ‖ψ z‖) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) ξ ≠ 0 → ‖ξ‖ < 1 / 2) ∧
      (∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖ψ z‖ ≤ C_ψ * prodWeight 2 0 1 z) := by
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope (m + 1) (by norm_num : (0 : ℝ) < 1 / 2)
  let Φs : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff
  let ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := 𝓕⁻ Φs
  obtain ⟨C_ψ, hC_pos, hC_le⟩ := exists_schwartz_norm_le_prodWeight ψ (E := 2) (by norm_num)
  refine ⟨C_ψ, ψ, hC_pos, fun z hz ↦ ?_, fun ξ hne ↦ ?_, hC_le⟩
  · have hcoe : (Φs : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) = Φ := rfl
    simpa [ψ, SchwartzMap.fourierInv_coe, hcoe] using hΦ.one_le_norm_fourierInv z hz
  · have hΦne : Φ ξ ≠ 0 := by simpa [ψ, Φs, FourierTransform.fourier_fourierInv_eq] using hne
    simpa [Metric.mem_ball, dist_zero_right] using hΦ.tsupport_subset_ball (subset_tsupport Φ hΦne)

private lemma support_fourier_smul_bump_subset {m M K : ℕ} (hM : 1 ≤ M) (hMK : M ^ 2 ≤ K)
    {ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hψ_supp : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) ξ ≠ 0 → ‖ξ‖ < 1 / 2)
    (a : EuclideanSpace ℝ (Fin (m + 1))) (α : ParabGridIdx m M)
    (h : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hh : Function.support ((𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m M 2 α) :
    let hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hMK)
    Function.support ((𝓕 (SchwartzMap.smulLeftCLM ℂ
        (bumpShiftScale ψ hK_pos a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) h) :
      𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
      parabGridCap m M (4 * (m : ℝ) + 3) α := by
  intro hK_pos ξ hξ
  rw [Function.mem_support, SchwartzMap.fourier_smulLeftCLM_apply] at hξ
  have hex : ∃ t : EuclideanSpace ℝ (Fin (m + 1)),
      (𝓕 (bumpShiftScale ψ hK_pos a) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) t ≠ 0 ∧
      (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) (ξ - t) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hξ
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : (𝓕 (bumpShiftScale ψ hK_pos a) : 𝓢(_, ℂ)) t = 0
    · simp [ht]
    · simp [hall t ht]
  obtain ⟨t, ht_ne, hh_ne⟩ := hex
  have htnorm : ‖t‖ < (1 / 2 : ℝ) / (K : ℝ) := by
    rw [fourier_bumpShiftScale_apply] at ht_ne
    have hne : (𝓕 ψ : 𝓢(_, ℂ)) ((K : ℝ) • t) ≠ 0 := by intro h0; simp [h0] at ht_ne
    have hlt := hψ_supp ((K : ℝ) • t) hne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hK_pos] at hlt
    exact (lt_div_iff₀' hK_pos).mpr hlt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMK_r : (M : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast hMK
  have hM_le_K : (M : ℝ) ≤ (K : ℝ) := (by nlinarith : (M : ℝ) ≤ (M : ℝ) ^ 2).trans hMK_r
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := hM_ge1.trans hM_le_K
  have ht_coord : ∀ j : Fin (m + 1), |t j| ≤ 1 / (2 * (K : ℝ)) := fun j ↦ by
    have h1 := PiLp.norm_apply_le t j
    rw [Real.norm_eq_abs] at h1
    linarith [show (1 / 2 : ℝ) / (K : ℝ) = 1 / (2 * (K : ℝ)) by ring]
  have hη : ξ - t ∈ parabGridCap m M 2 α := hh hh_ne
  rw [mem_parabGridCap_iff] at hη ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have htri := abs_add_le ((ξ - t) i.castSucc - parabGridCenter m M α i) (t i.castSucc)
    have heq : ((ξ - t) i.castSucc - parabGridCenter m M α i) + t i.castSucc =
        ξ i.castSucc - parabGridCenter m M α i := by simp; ring
    rw [heq] at htri
    have h1 : 1 / (2 * (K : ℝ)) ≤ 1 / (M : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hM_pos (by linarith)
    have h2 : 3 / (M : ℝ) ≤ (4 * (m : ℝ) + 3) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) hM_pos.le
    linarith [hη.1 i, ht_coord i.castSucc, show 2 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) by ring]
  · have hsplit : ξ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ) =
        ((ξ - t) (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj (ξ - t))) +
        t (Fin.last m) +
        (hypersurfaceStdParaboloid m (hypersurfaceHorizProj (ξ - t)) -
          hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ)) := by simp; ring
    rw [hsplit]
    have htri1 := abs_add_le
      (((ξ - t) (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj (ξ - t))) +
        t (Fin.last m))
      (hypersurfaceStdParaboloid m (hypersurfaceHorizProj (ξ - t)) -
        hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ))
    have htri2 := abs_add_le
      ((ξ - t) (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj (ξ - t)))
      (t (Fin.last m))
    have hdiff_parab :
        |hypersurfaceStdParaboloid m (hypersurfaceHorizProj (ξ - t)) -
          hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ)| ≤
          4 * (m : ℝ) / (M : ℝ) ^ 2 := by
      rw [hypersurfaceStdParaboloid_eq_sum, hypersurfaceStdParaboloid_eq_sum, ← mul_sub,
        ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsum : |∑ i : Fin m, ((hypersurfaceHorizProj (ξ - t) i) ^ 2 -
            (hypersurfaceHorizProj ξ i) ^ 2)| ≤ 8 * (m : ℝ) / (M : ℝ) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin m, |(hypersurfaceHorizProj (ξ - t) i) ^ 2 -
                (hypersurfaceHorizProj ξ i) ^ 2|
            ≤ ∑ _i : Fin m, 8 / (M : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simp only [hypersurfaceHorizProj_apply, WithLp.ofLp_sub, Pi.sub_apply]
              rw [sq_sub_sq, abs_mul]
              have hηi : |(ξ i.castSucc - t i.castSucc)| ≤ 3 := by
                have hc := abs_parabGridCenter_le_one hM α i
                have h2M : 2 / (M : ℝ) ≤ 2 := div_le_self zero_le_two hM_ge1
                have htr := abs_add_le
                  ((ξ i.castSucc - t i.castSucc) - parabGridCenter m M α i)
                  (parabGridCenter m M α i)
                rw [sub_add_cancel] at htr
                have h1 := hη.1 i
                simp only [WithLp.ofLp_sub, Pi.sub_apply] at h1
                linarith
              have hti : |t i.castSucc| ≤ 1 / (2 * (K : ℝ)) := ht_coord i.castSucc
              have hti1 : |t i.castSucc| ≤ 1 := hti.trans (by
                rw [div_le_one (by positivity)]; linarith)
              have hadd_le : |(ξ i.castSucc - t i.castSucc) + ξ i.castSucc| ≤ 7 := by
                have heq : (ξ i.castSucc - t i.castSucc) + ξ i.castSucc =
                    2 * (ξ i.castSucc - t i.castSucc) + t i.castSucc := by ring
                rw [heq]
                have htr := abs_add_le (2 * (ξ i.castSucc - t i.castSucc)) (t i.castSucc)
                have h2a : |2 * (ξ i.castSucc - t i.castSucc)| =
                    2 * |ξ i.castSucc - t i.castSucc| := by rw [abs_mul, abs_of_pos two_pos]
                linarith
              have hsub_eq : |(ξ i.castSucc - t i.castSucc) - ξ i.castSucc| = |t i.castSucc| := by
                rw [show (ξ i.castSucc - t i.castSucc) - ξ i.castSucc = -t i.castSucc by ring,
                  abs_neg]
              rw [hsub_eq]
              have hdivK : 1 / (2 * (K : ℝ)) ≤ 1 / (M : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left zero_le_one (pow_pos hM_pos 2) (by linarith)
              calc |(ξ i.castSucc - t i.castSucc) + ξ i.castSucc| * |t i.castSucc|
                  ≤ 7 * (1 / (M : ℝ) ^ 2) := mul_le_mul hadd_le (hti.trans hdivK)
                    (abs_nonneg _) (by norm_num)
                _ ≤ 8 / (M : ℝ) ^ 2 := by
                    rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
          _ = 8 * (m : ℝ) / (M : ℝ) ^ 2 := by simp; ring
      linarith [show (1 / 2 : ℝ) * (8 * (m : ℝ) / (M : ℝ) ^ 2) = 4 * (m : ℝ) / (M : ℝ) ^ 2 by ring]
    have ht_last : |t (Fin.last m)| ≤ 1 / (M : ℝ) ^ 2 :=
      (ht_coord (Fin.last m)).trans
        (div_le_div_of_nonneg_left zero_le_one (pow_pos hM_pos 2) (by linarith))
    have hsum_num : 2 / (M : ℝ) ^ 2 + 1 / (M : ℝ) ^ 2 + 4 * (m : ℝ) / (M : ℝ) ^ 2 =
        (4 * (m : ℝ) + 3) / (M : ℝ) ^ 2 := by ring
    linarith [hη.2]

end LocalCubeBump

/-! ### Section 2: General-Scale Upgrade and Unified Slab Decoupling -/

section ScaleAndSlabHelpers

/-- Reindex a paraboloid grid index along an equality of grid resolutions. -/
def idxCast {m N₁ N₂ : ℕ} (h : N₁ = N₂) (idx : ParabGridIdx m N₁) :
    ParabGridIdx m N₂ := fun i ↦ Fin.cast h (idx i)

/-- Reindexing paraboloid grid indices via `idxCast h` is injective. -/
lemma idxCast_injective {m N₁ N₂ : ℕ} (h : N₁ = N₂) :
    Function.Injective (idxCast (m := m) h) := fun a b hab ↦ by
  funext i; apply Fin.ext
  simpa [idxCast] using congrArg Fin.val (congrFun hab i)

/-- Reindexing a grid index along `h : N₁ = N₂` leaves its paraboloid grid cap unchanged. -/
@[simp]
lemma idxCast_cap {m N₁ N₂ : ℕ} (h : N₁ = N₂) (A : ℝ) (idx : ParabGridIdx m N₁) :
    parabGridCap m N₂ A (idxCast h idx) = parabGridCap m N₁ A idx := by
  subst h; rfl

/-- Reindexing a grid index along `h : N₁ = N₂` leaves its paraboloid grid center unchanged. -/
@[simp]
lemma idxCast_center {m N₁ N₂ : ℕ} (h : N₁ = N₂) (idx : ParabGridIdx m N₁) :
    parabGridCenter m N₂ (idxCast h idx) = parabGridCenter m N₁ idx := by
  subst h; rfl

private lemma stdParabDecoupling_cast {m N₁ N₂ : ℕ} (h : N₁ = N₂) {p A D : ℝ}
    (hdec : StdParabDecoupling m p A N₁ D) : StdParabDecoupling m p A N₂ D := by
  subst h; exact hdec

/-- Elementary power quasi-subadditivity in `ℝ≥0∞`: `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)`
for every `p ≥ 0`. -/
lemma enorm_add_rpow_le {a b : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ ENNReal.ofReal 2 * max a b := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, two_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  refine (ENNReal.rpow_le_rpow hmax hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg zero_le_two hp]
  refine mul_le_mul_right ?_ _
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact le_add_left le_rfl
  · rw [max_eq_left hba]; exact le_add_right le_rfl

/-- Three-term subadditivity `(a + b + c) ^ r ≤ a ^ r + b ^ r + c ^ r` in `ℝ≥0∞` for
`0 < r ≤ 1`. -/
lemma rpow_three_sum_le {a b c : ℝ≥0∞} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (a + b + c) ^ r ≤ a ^ r + b ^ r + c ^ r := by
  let v : Fin 3 → ℝ≥0∞ := ![a, b, c]
  have h := rpow_sum_le_sum_rpow_of_le_one Finset.univ v hr0 hr1
  simpa [Fin.sum_univ_three, v, add_assoc] using h

/-- The Lebesgue volume of the axis-aligned half-open cube of side length `L ≥ 0` anchored at
`L * k` equals `ENNReal.ofReal (L ^ n)`. -/
lemma volume_latticeCube {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (k : Fin n → ℤ) :
    volume {x : EuclideanSpace ℝ (Fin n) |
      ∀ i, L * (k i : ℝ) ≤ x i ∧ x i < L * ((k i : ℝ) + 1)} = ENNReal.ofReal (L ^ n) := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  let Q := {x : EuclideanSpace ℝ (Fin n) | ∀ i, L * (k i : ℝ) ≤ x i ∧ x i < L * ((k i : ℝ) + 1)}
  have hm := measurableSet_euclidIco (fun i ↦ L * (k i : ℝ)) (fun i ↦ L * ((k i : ℝ) + 1))
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' Q =
      Set.univ.pi fun i : Fin n ↦ Set.Ico (L * (k i : ℝ)) (L * ((k i : ℝ) + 1)) := by
    ext y; simp [Q]
  rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre, volume_pi_pi]
  have hlen : ∀ i : Fin n, L * ((k i : ℝ) + 1) - L * (k i : ℝ) = L := fun i ↦ by ring
  simp [hlen, ENNReal.ofReal_pow hL]

/-- Upgrades aperture-`2` dyadic-scale `StdParabDecoupling` at scales `2 ^ k` with loss
`C * (2 ^ k) ^ ε` (`ε > 0`, `2 ≤ p`, `1 ≤ m`) to arbitrary integer scales `N ≥ 1` and
arbitrary aperture `A ≥ 1`. -/
lemma stdParabDecoupling_dyadic_to_general {m : ℕ} (hm : 1 ≤ m) {ε p A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hA : 1 ≤ A)
    (hdy : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      StdParabDecoupling m p 2 (2 ^ k) (C * ((2 ^ k : ℕ) : ℝ) ^ ε)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 1 ≤ N → StdParabDecoupling m p A N (C' * (N : ℝ) ^ ε) := by
  obtain ⟨C, hC_pos, hC⟩ := hdy
  have hp1 : 1 ≤ p := by linarith
  let r_A : ℕ := Nat.clog 2 (⌈A + 1⌉₊ + 1)
  have h2rA_ge : A + 1 ≤ ((2 ^ r_A : ℕ) : ℝ) := by
    have h1 : ⌈A + 1⌉₊ + 1 ≤ 2 ^ r_A := Nat.le_pow_clog one_lt_two _
    have h2 : A + 1 ≤ (⌈A + 1⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈A + 1⌉₊ : ℝ) + 1 ≤ ((2 ^ r_A : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  let C_small : ℝ := ((2 ^ r_A : ℕ) : ℝ) ^ ((m : ℝ) / 2)
  let C_big : ℝ := ((3 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (((2 ^ r_A : ℕ) : ℝ) ^ ((m : ℝ) / 2) * C)
  refine ⟨max C_small C_big, lt_of_lt_of_le (by dsimp only [C_small]; positivity) (le_max_left _ _),
    fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let k : ℕ := Nat.log 2 N
  have hk_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  by_cases hkr : k < r_A
  · have hN_le : N ≤ 2 ^ r_A := hN_lt.le.trans (Nat.pow_le_pow_right zero_lt_two hkr)
    intro f hsupp
    refine (stdParabDecoupling_trivial hp1 A f hsupp).trans (mul_le_mul_left ?_ _)
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ ((m : ℝ) / 2) ≤ C_small :=
      Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hN_le) (by positivity)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 hε.le
    calc (N : ℝ) ^ ((m : ℝ) / 2) ≤ C_small * 1 := by linarith
      _ ≤ max C_small C_big * (N : ℝ) ^ ε :=
          mul_le_mul (le_max_left _ _) h2 zero_le_one
            (le_trans (by dsimp only [C_small]; positivity) (le_max_left _ _))
  · push Not at hkr
    have hsplit : 2 ^ (k - r_A) * 2 ^ r_A = 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hdec_2k : StdParabDecoupling m p (A + 1) (2 ^ k)
        (((2 ^ r_A : ℕ) : ℝ) ^ ((m : ℝ) / 2) * (C * ((2 ^ (k - r_A) : ℕ) : ℝ) ^ ε)) := by
      refine stdParabDecoupling_cast hsplit ?_
      exact stdParabDecoupling_aperture_boost Nat.one_le_two_pow Nat.one_le_two_pow hp1
        (by linarith) h2rA_ge (hC (k - r_A))
    let snap : ParabGridIdx m N → ParabGridIdx m (2 ^ k) := fun idx i ↦
      ⟨min (2 ^ k - 1) ⌊((parabGridCenter m N idx i + 1) * ((2 ^ k : ℕ) : ℝ)) / 2⌋₊,
        lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt Nat.one_le_two_pow zero_lt_one)⟩
    have hsnap_close : ∀ idx (i : Fin m),
        |parabGridCenter m N idx i - parabGridCenter m (2 ^ k) (snap idx) i| ≤
          (((2 ^ k : ℕ) : ℝ))⁻¹ := fun idx i ↦ by
      let y : ℝ := parabGridCenter m N idx i
      have hy_lo : -1 ≤ y := (abs_le.mp (abs_parabGridCenter_le_one hN idx i)).1
      have hy_hi : y ≤ 1 := (abs_le.mp (abs_parabGridCenter_le_one hN idx i)).2
      let t : ℝ := (y + 1) * ((2 ^ k : ℕ) : ℝ) / 2
      have ht_nn : 0 ≤ t :=
        div_nonneg (mul_nonneg (by linarith) h2k_pos.le) zero_le_two
      have ht_le : t ≤ ((2 ^ k : ℕ) : ℝ) := by dsimp only [t]; nlinarith
      have hsub_le : |t - (↑(snap idx i : ℕ) + 1 / 2)| ≤ 1 / 2 := by
        have hval : (snap idx i : ℕ) = min (2 ^ k - 1) ⌊t⌋₊ := rfl
        rw [hval]
        by_cases hfl : ⌊t⌋₊ ≤ 2 ^ k - 1
        · rw [min_eq_right hfl, abs_le]
          exact ⟨by linarith [Nat.floor_le ht_nn], by linarith [Nat.lt_floor_add_one t]⟩
        · push Not at hfl
          rw [min_eq_left hfl.le]
          have hge : ((2 ^ k - 1 : ℕ) : ℝ) + 1 ≤ t := by
            have h1 : 2 ^ k ≤ ⌊t⌋₊ := by omega
            have h2 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast h1
            have h3 : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = ((2 ^ k : ℕ) : ℝ) := by
              rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]; ring
            linarith [Nat.floor_le ht_nn]
          have hM1 : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = ((2 ^ k : ℕ) : ℝ) := by
            rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]; ring
          rw [abs_le]; constructor <;> linarith
      have heq : y - parabGridCenter m (2 ^ k) (snap idx) i =
          (2 / ((2 ^ k : ℕ) : ℝ)) * (t - ((snap idx i : ℕ) + 1 / 2)) := by
        rw [parabGridCenter_apply]; dsimp only [t]; field_simp [h2k_pos.ne']; ring
      rw [heq, abs_mul, abs_of_pos (by positivity)]
      calc (2 / ((2 ^ k : ℕ) : ℝ)) * |t - (↑(snap idx i : ℕ) + 1 / 2)|
          ≤ (2 / ((2 ^ k : ℕ) : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (((2 ^ k : ℕ) : ℝ))⁻¹ := by field_simp [h2k_pos.ne']
    let fiber : ParabGridIdx m (2 ^ k) → Finset (ParabGridIdx m N) :=
      fun a ↦ Finset.univ.filter fun idx ↦ snap idx = a
    have hfiber_card : ∀ a : ParabGridIdx m (2 ^ k), (fiber a).card ≤ 3 ^ m := fun a ↦ by
      by_cases hne : (fiber a).Nonempty
      · obtain ⟨idx₀, hidx₀⟩ := hne
        let toInt : ParabGridIdx m N → (Fin m → ℤ) := fun idx i ↦ (idx i : ℤ)
        have hinj : Set.InjOn toInt (fiber a) := fun x _ y _ hxy ↦ by
          funext i; apply Fin.ext; exact Int.ofNat.inj (congrFun hxy i)
        let box : Finset (Fin m → ℤ) :=
          Fintype.piFinset fun i : Fin m ↦ Finset.Icc ((idx₀ i : ℤ) - 1) ((idx₀ i : ℤ) + 1)
        have hmaps : ∀ idx ∈ fiber a, toInt idx ∈ box := fun idx hidx ↦ by
          rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
          have h1 := hsnap_close idx i
          have h2 := hsnap_close idx₀ i
          rw [(Finset.mem_filter.mp hidx).2] at h1
          rw [(Finset.mem_filter.mp hidx₀).2] at h2
          have hdiff : |parabGridCenter m N idx i - parabGridCenter m N idx₀ i| ≤
              2 / ((2 ^ k : ℕ) : ℝ) := by
            have htr := abs_sub_le (parabGridCenter m N idx i)
              (parabGridCenter m (2 ^ k) a i) (parabGridCenter m N idx₀ i)
            rw [abs_sub_comm (parabGridCenter m (2 ^ k) a i)] at htr
            linarith [show (((2 ^ k : ℕ) : ℝ))⁻¹ + (((2 ^ k : ℕ) : ℝ))⁻¹ =
              2 / ((2 ^ k : ℕ) : ℝ) by ring]
          have hcoord : parabGridCenter m N idx i - parabGridCenter m N idx₀ i =
              2 * (((idx i : ℤ) : ℝ) - ((idx₀ i : ℤ) : ℝ)) / (N : ℝ) := by
            rw [parabGridCenter_apply, parabGridCenter_apply]; push_cast; ring
          rw [hcoord, abs_div, abs_of_pos hN_pos, abs_mul, abs_of_pos two_pos] at hdiff
          have hN_lt_r : (N : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) := by
            have h : N < 2 * 2 ^ k := by rw [pow_succ'] at hN_lt; exact hN_lt
            exact_mod_cast h
          have hlt2 : |((idx i : ℤ) : ℝ) - ((idx₀ i : ℤ) : ℝ)| < 2 := by
            have hmul := (div_le_div_iff_of_pos_right hN_pos).mp
              (hdiff.trans_eq (by field_simp [hN_pos.ne', h2k_pos.ne'] :
                2 / ((2 ^ k : ℕ) : ℝ) = (2 * (N : ℝ) / ((2 ^ k : ℕ) : ℝ)) / (N : ℝ)))
            have hlt : (N : ℝ) / ((2 ^ k : ℕ) : ℝ) < 2 := (div_lt_iff₀ h2k_pos).mpr hN_lt_r
            linarith [show 2 * (N : ℝ) / ((2 ^ k : ℕ) : ℝ) = 2 * ((N : ℝ) / ((2 ^ k : ℕ) : ℝ))
              by ring]
          have habsZ : |(idx i : ℤ) - (idx₀ i : ℤ)| < 2 := by exact_mod_cast hlt2
          have hab := abs_lt.mp habsZ
          dsimp only [toInt]; exact ⟨by omega, by omega⟩
        calc (fiber a).card = ((fiber a).image toInt).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ box.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
          _ = 3 ^ m := by
              simp only [box, Fintype.card_piFinset, Int.card_Icc]
              have h1 : ∀ i : Fin m,
                  (((idx₀ i : ℤ) + 1 + 1 - ((idx₀ i : ℤ) - 1)).toNat) = 3 := fun _ ↦ by omega
              simp [h1]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact Nat.zero_le _
    intro f hsupp
    let G : ParabGridIdx m (2 ^ k) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      fun a ↦ ∑ idx ∈ fiber a, f idx
    have hsum_G : (∑ idx : ParabGridIdx m N, (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        ∑ a : ParabGridIdx m (2 ^ k), (G a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp only [Finset.sum_apply, G, sum_apply]
      exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := snap) (fun _ _ ↦ Finset.mem_univ _) (fun idx ↦ f idx x)).symm
    have hG_supp : IsParabGridSupported (A + 1) G := fun a ξ hξ ↦ by
      rw [Function.mem_support, show (𝓕 (G a) : 𝓢(_, ℂ)) ξ =
        ∑ idx ∈ fiber a, (𝓕 (f idx) : 𝓢(_, ℂ)) ξ by
        dsimp only [G]; rw [FourierTransform.fourier_sum, sum_apply]] at hξ
      obtain ⟨idx, hidx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
      have hcap := hsupp idx hne
      rw [mem_parabGridCap_iff] at hcap ⊢
      have h2k_le_N : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
      refine ⟨fun i ↦ ?_, ?_⟩
      · have htr := abs_add_le (ξ i.castSucc - parabGridCenter m N idx i)
          (parabGridCenter m N idx i - parabGridCenter m (2 ^ k) a i)
        rw [sub_add_sub_cancel] at htr
        have h1 : A / (N : ℝ) ≤ A / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) h2k_pos h2k_le_N
        have h2 := hsnap_close idx i
        rw [(Finset.mem_filter.mp hidx).2] at h2
        linarith [hcap.1 i, show A / ((2 ^ k : ℕ) : ℝ) + (((2 ^ k : ℕ) : ℝ))⁻¹ =
          (A + 1) / ((2 ^ k : ℕ) : ℝ) by field_simp [h2k_pos.ne']]
      · refine hcap.2.trans ?_
        have h1 : A / (N : ℝ) ^ 2 ≤ A / ((2 ^ k : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (pow_pos h2k_pos 2)
            (pow_le_pow_left₀ h2k_pos.le h2k_le_N 2)
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
    rw [hsum_G]
    refine (hdec_2k G hG_supp).trans ?_
    have hfib : (∑ a : ParabGridIdx m (2 ^ k),
          eLpNorm (G a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) ≤
        ENNReal.ofReal (((3 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
          (∑ idx : ParabGridIdx m N,
            eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have heach : ∀ a : ParabGridIdx m (2 ^ k),
          eLpNorm (G a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
          ENNReal.ofReal ((3 ^ m : ℕ) : ℝ) * ∑ idx ∈ fiber a,
            eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun a ↦ by
        have hcoe : (G a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
            ∑ idx ∈ fiber a, (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
          ext x; simp [G, Finset.sum_apply, sum_apply]
        rw [hcoe]
        have hcs := ENNReal.rpow_le_rpow
          (eLpNorm_finset_sum_le_cs (fiber a)
            (fun idx ↦ (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1) zero_le_two
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_two,
          ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          Real.rpow_one] at hcs
        exact hcs.trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hfiber_card a)) _)
      have hsum : ∑ a : ParabGridIdx m (2 ^ k),
            eLpNorm (G a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
          ENNReal.ofReal ((3 ^ m : ℕ) : ℝ) * ∑ idx : ParabGridIdx m N,
            eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
        calc _ ≤ ∑ a : ParabGridIdx m (2 ^ k), ENNReal.ofReal ((3 ^ m : ℕ) : ℝ) *
                ∑ idx ∈ fiber a, eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ) := Finset.sum_le_sum fun a _ ↦ heach a
          _ = ENNReal.ofReal ((3 ^ m : ℕ) : ℝ) * ∑ a : ParabGridIdx m (2 ^ k),
                ∑ idx ∈ fiber a, eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ) := by rw [Finset.mul_sum]
          _ = _ := by
              congr 1
              exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := snap) (fun _ _ ↦ Finset.mem_univ _) _
      refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
    refine (mul_le_mul_right hfib _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hpow_le : ((2 ^ (k - r_A) : ℕ) : ℝ) ^ ε ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le k r_A)).trans hk_le)
        hε.le
    calc ((2 ^ r_A : ℕ) : ℝ) ^ ((m : ℝ) / 2) * (C * ((2 ^ (k - r_A) : ℕ) : ℝ) ^ ε) *
            ((3 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        = C_big * ((2 ^ (k - r_A) : ℕ) : ℝ) ^ ε := by dsimp only [C_big]; ring
      _ ≤ max C_small C_big * (N : ℝ) ^ ε :=
          mul_le_mul (le_max_right _ _) hpow_le (by positivity)
            (le_trans (by dsimp only [C_small]; positivity) (le_max_left _ _))

private lemma critical_exp_anti {d : ℕ} (hd : 1 ≤ d) :
    2 * (((d + 1 : ℕ) : ℝ) + 2) / ((d + 1 : ℕ) : ℝ) ≤ 2 * ((d : ℝ) + 2) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hd1_pos hd_pos]; push_cast; nlinarith

/-- Unified slab decoupling wrapper for all `m ≥ 1` and `2 ≤ p ≤ 2(m + 2)/m`: given
lower-dimensional `StdParabDecoupling` for `1 ≤ d < m`, scale-`M` paraboloid caps whose
centers lie in a `(C_sl / M)`-slab decouple with constant `C_slab * M ^ ε₁` uniform in `M ≥ 1`
and the slab center and normal. -/
lemma slab_decoupling_uniform {m : ℕ} (hm : 1 ≤ m) {p A C_sl ε₁ : ℝ}
    (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ)) (hA : 1 ≤ A)
    (hC_sl : 0 ≤ C_sl) (hε₁ : 0 < ε₁)
    (ih : ∀ d : ℕ, 1 ≤ d → d < m →
      ∀ (p' A' ε' : ℝ), 2 ≤ p' → p' ≤ 2 * ((d : ℝ) + 2) / (d : ℝ) → 1 ≤ A' → 0 < ε' →
        ∃ C_d : ℝ, 0 < C_d ∧ ∀ M : ℕ, 1 ≤ M → StdParabDecoupling d p' A' M (C_d * (M : ℝ) ^ ε')) :
    ∃ C_slab : ℝ, 0 < C_slab ∧ ∀ M : ℕ, 1 ≤ M →
      ∀ (c₀ u : EuclideanSpace ℝ (Fin m)), ‖u‖ = 1 →
      ∀ (U : Finset (ParabGridIdx m M)),
        (∀ α ∈ U, |⟪parabGridCenter m M α - c₀, u⟫| ≤ C_sl / (M : ℝ)) →
      ∀ f : ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        (∀ α ∈ U, Function.support ((𝓕 (f α) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m M A α) →
        eLpNorm (∑ α ∈ U, (f α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C_slab * (M : ℝ) ^ ε₁) *
            (∑ α ∈ U, eLpNorm (f α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · let C_slab : ℝ := (((⌈C_sl⌉₊ + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ)
    refine ⟨C_slab, by dsimp only [C_slab]; positivity, fun M hM c₀ u hu U hslab f _ ↦ ?_⟩
    refine (slab_decoupling_dim_one hM (by linarith) hC_sl c₀ u hu U hslab
      (fun α ↦ (f α : EuclideanSpace ℝ (Fin 2) → ℂ))).trans (mul_le_mul_left ?_ _)
    refine ENNReal.ofReal_le_ofReal ?_
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ ε₁ := Real.one_le_rpow (by exact_mod_cast hM) hε₁.le
    calc C_slab = C_slab * 1 := (mul_one _).symm
      _ ≤ C_slab * (M : ℝ) ^ ε₁ :=
          mul_le_mul_of_nonneg_left hM1 (by dsimp only [C_slab]; positivity)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hd : 1 ≤ d := by omega
    have hp_d : p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ) := hp_hi.trans (critical_exp_anti hd)
    let A_d : ℝ := A + 1 + (((d + 1 : ℕ) : ℝ) * A + C_sl) ^ 2 / 2
    have hAd1 : 1 ≤ A_d := by dsimp only [A_d]; nlinarith [sq_nonneg (((d + 1 : ℕ) : ℝ) * A + C_sl)]
    obtain ⟨C_d, hCd_pos, hCd⟩ := ih d hd (Nat.lt_succ_self d) p A_d ε₁ hp2 hp_d hAd1 hε₁
    let K_fib : ℕ := ⌈((d : ℝ) * ((d + 1 : ℕ) : ℝ) + C_sl)⌉₊
    let C_slab : ℝ := C_d * (((2 * K_fib + 1) ^ (d + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
    refine ⟨C_slab, by dsimp only [C_slab]; positivity, fun M hM c₀ u hu U hslab f hsupp ↦ ?_⟩
    have h := slab_decoupling_dim_succ hd hM hp2 hA hC_sl (by positivity) (hCd M hM)
      c₀ u hu U hslab f hsupp
    refine h.trans_eq ?_
    congr 2; dsimp only [C_slab, K_fib]; ring

end ScaleAndSlabHelpers

/-! ### Section 3: Bourgain–Guth Tail, Narrow, and Broad Estimates -/

section BourgainGuthTerms

/-- Axis-aligned half-open cube of side length `L` anchored at `L * k`. -/
noncomputable def latticeCube {n : ℕ} (L : ℝ) (k : Fin n → ℤ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, L * (k i : ℝ) ≤ x i ∧ x i < L * ((k i : ℝ) + 1)}

/-- Decomposition of the Lebesgue integral over `EuclideanSpace ℝ (Fin n)` into the `tsum`
over the lattice partition `latticeCube L k` for side length `L > 0`. -/
lemma lintegral_eq_tsum_latticeCube {n : ℕ} {L : ℝ} (hL : 0 < L)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x, g x = ∑' k : Fin n → ℤ, ∫⁻ x in latticeCube L k, g x := by
  have hm : ∀ k : Fin n → ℤ, MeasurableSet (latticeCube L k) := fun k ↦
    measurableSet_euclidIco (fun i ↦ L * (k i : ℝ)) (fun i ↦ L * ((k i : ℝ) + 1))
  have hdisj : Pairwise
      (fun k₁ k₂ : Fin n → ℤ ↦ Disjoint (latticeCube L k₁) (latticeCube L k₂)) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro x h1 h2
    apply hne; funext i
    have hlt1 : k₁ i < k₂ i + 1 := by exact_mod_cast (by nlinarith [(h1 i).1, (h2 i).2] :
      (k₁ i : ℝ) < (k₂ i : ℝ) + 1)
    have hlt2 : k₂ i < k₁ i + 1 := by exact_mod_cast (by nlinarith [(h2 i).1, (h1 i).2] :
      (k₂ i : ℝ) < (k₁ i : ℝ) + 1)
    omega
  have hunion : (⋃ k : Fin n → ℤ, latticeCube L k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, latticeCube, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i ↦ ⌊x i / L⌋, fun i ↦
      ⟨(le_div_iff₀' hL).mp (Int.floor_le _), (div_lt_iff₀' hL).mp (Int.lt_floor_add_one _)⟩⟩
  rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hm hdisj]

/-- Weighted `L²` average of a Schwartz function over the cube anchored at `L * n`. -/
noncomputable def capL2Avg {m : ℕ} (E L : ℝ) (n : Fin (m + 1) → ℤ)
    (h : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : ℝ≥0∞ :=
  (ENNReal.ofReal ((L ^ (m + 1))⁻¹) *
    eLpNorm (h : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
      (prodWeightMeasure E (intPoint L n) L) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Local weighted Bernstein inequality and global lattice-supremum estimate for the
Bourgain–Guth tail term: for `2 ≤ p`, `2 ≤ E₀`, and any aperture-`2` scale-`K` family `F`,
each `‖F τ x‖ₑ` on `latticeCube K n` is bounded by `C_B1 * capL2Avg E₀ K n (F τ)` and the
`ℓ^p`-norm of the per-cube suprema is bounded by `C_glob` times the `ℓ^2(L^p)` norm. -/
lemma tail_bernstein_and_global {m : ℕ} {p E₀ : ℝ} (hp2 : 2 ≤ p) (hE₀ : 2 ≤ E₀) :
    ∃ (C_B1 C_glob : ℝ), 0 < C_B1 ∧ 0 < C_glob ∧ ∀ {K : ℕ}, 1 ≤ K →
      ∀ F : ParabGridIdx m K → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        IsParabGridSupported 2 F →
        (∀ (n : Fin (m + 1) → ℤ) (τ : ParabGridIdx m K),
          ∀ x ∈ latticeCube (K : ℝ) n,
            ‖F τ x‖ₑ ≤ ENNReal.ofReal C_B1 * capL2Avg E₀ (K : ℝ) n (F τ)) ∧
        (ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
            ∑' n : Fin (m + 1) → ℤ,
              (Finset.univ.sup fun τ : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ)) ^ p) ^
            (1 / p) ≤
          ENNReal.ofReal C_glob *
            (∑ τ : ParabGridIdx m K,
              eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hE₀_nn : 0 ≤ E₀ := by linarith
  obtain ⟨C_B, hCB_pos, hB⟩ := weighted_bernstein_lq_pointwise (m + 1) hE₀_nn one_lt_two
  let R₀ : ℝ := ((m : ℝ) + 4) * (2 : ℝ) ^ 2
  have hR₀_ge1 : 1 ≤ R₀ := by dsimp only [R₀]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  let C_B1 : ℝ := ((2 : ℝ) ^ (E₀ * ((m + 1 : ℕ) : ℝ)) * (C_B * R₀ ^ (m + 1))) ^ (1 / 2 : ℝ)
  let C_glob : ℝ := (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)
  refine ⟨C_B1, C_glob, by dsimp only [C_B1]; positivity, by dsimp only [C_glob]; positivity,
    fun {K} hK F hsupp ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  constructor
  · intro n τ x hx
    have hR_pos : 0 < R₀ / (K : ℝ) := by positivity
    have hRL : 1 ≤ (R₀ / (K : ℝ)) * (K : ℝ) := by
      rw [div_mul_cancel₀ _ hK_pos.ne']; exact hR₀_ge1
    have hball : Function.support ((𝓕 (F τ) : 𝓢(_, ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
        Metric.closedBall (parabLift (parabGridCenter m K τ)) (R₀ / (K : ℝ)) :=
      (hsupp τ).trans (parabGridCap_subset_center_ball hK τ)
    have hb := hB hR_pos hK_pos hRL (intPoint (K : ℝ) n)
      (parabLift (parabGridCenter m K τ)) (F τ) hball x
    have hclose : ∀ i : Fin (m + 1), |x i - intPoint (K : ℝ) n i| ≤ (K : ℝ) := fun i ↦ by
      rw [intPoint_apply, abs_le]; exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    have hpw := prodWeight_ge_on_cube hE₀_nn hK_pos hclose
    have hmul1 : (1 : ℝ) ≤ (2 : ℝ) ^ (E₀ * ((m + 1 : ℕ) : ℝ)) *
        prodWeight E₀ (intPoint (K : ℝ) n) (K : ℝ) x := by
      have hinv : (2 : ℝ) ^ (E₀ * ((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-E₀ * ((m + 1 : ℕ) : ℝ)) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; simp [neg_mul]
      calc (1 : ℝ) = (2 : ℝ) ^ (E₀ * ((m + 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-E₀ * ((m + 1 : ℕ) : ℝ)) := hinv.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hpw (by positivity)
    have hsq : ‖F τ x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C_B1 ^ 2) *
        (ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹) *
          eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
            (prodWeightMeasure E₀ (intPoint (K : ℝ) n) (K : ℝ)) ^ (2 : ℝ)) := by
      have h1 : ‖F τ x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (E₀ * ((m + 1 : ℕ) : ℝ))) *
          (ENNReal.ofReal (prodWeight E₀ (intPoint (K : ℝ) n) (K : ℝ) x) * ‖F τ x‖ₑ ^ (2 : ℝ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        calc ‖F τ x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal 1 * ‖F τ x‖ₑ ^ (2 : ℝ) := by simp
          _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hmul1) _
      refine h1.trans ((mul_le_mul_right hb _).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc (ENNReal.ofReal (C_B1 ^ 2)), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hC1sq : C_B1 ^ 2 = (2 : ℝ) ^ (E₀ * ((m + 1 : ℕ) : ℝ)) * (C_B * R₀ ^ (m + 1)) := by
        dsimp only [C_B1]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hC1sq, div_pow, div_eq_mul_inv]; ring
    have hrt := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.rpow_two, ← Real.rpow_mul (by dsimp only [C_B1]; positivity),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hrt
    exact hrt
  · have hsup_le : ∀ n : Fin (m + 1) → ℤ,
        (Finset.univ.sup fun τ : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ)) ^ p ≤
        ∑ τ : ParabGridIdx m K, capL2Avg E₀ (K : ℝ) n (F τ) ^ p := fun n ↦ by
      have hne : (Finset.univ : Finset (ParabGridIdx m K)).Nonempty := by
        exact ⟨fun _ ↦ ⟨0, hK⟩, Finset.mem_univ _⟩
      obtain ⟨τ₀, _, hτ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun τ : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ))
      rw [hτ₀]
      exact Finset.single_le_sum (f := fun τ ↦ capL2Avg E₀ (K : ℝ) n (F τ) ^ p)
        (fun _ _ ↦ bot_le) (Finset.mem_univ τ₀)
    have hterm : ∀ (n : Fin (m + 1) → ℤ) (τ : ParabGridIdx m K),
        ENNReal.ofReal ((K : ℝ) ^ (m + 1)) * capL2Avg E₀ (K : ℝ) n (F τ) ^ p ≤
          ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1))) *
            eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
              (prodWeightMeasure E₀ (intPoint (K : ℝ) n) (K : ℝ)) ^ p := fun n τ ↦ by
      have hle := eLpNorm_prodWeightMeasure_le_of_le hE₀ hK_pos
        (r := 2) (q := p) zero_lt_two hp2 (intPoint (K : ℝ) n) (F τ)
      have hpow := ENNReal.rpow_le_rpow hle hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
        ← Real.rpow_mul (by positivity)] at hpow
      have havg : capL2Avg E₀ (K : ℝ) n (F τ) ^ p =
          ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹ ^ (p / 2)) *
            eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
              (prodWeightMeasure E₀ (intPoint (K : ℝ) n) (K : ℝ)) ^ p := by
        rw [capL2Avg, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.rpow_mul,
          show (2 : ℝ) * (p / 2) = p by ring]
      rw [havg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul_right hpow _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hmul_p : ((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p) * p =
          ((m + 1 : ℕ) : ℝ) * (p / 2 - 1) := by field_simp [hp0.ne']
      rw [hmul_p, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (K : ℝ) (m + 1),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul hK_pos.le]
      have hK_cancel : (K : ℝ) ^ ((m + 1 : ℕ) : ℝ) *
          (K : ℝ) ^ (((m + 1 : ℕ) : ℝ) * -(p / 2)) *
          (K : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1)) = 1 := by
        rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
        have hexp : ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * -(p / 2) +
            ((m + 1 : ℕ) : ℝ) * (p / 2 - 1) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      calc (K : ℝ) ^ ((m + 1 : ℕ) : ℝ) * (K : ℝ) ^ (((m + 1 : ℕ) : ℝ) * -(p / 2)) *
            ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1)) *
              (K : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1)))
          = ((K : ℝ) ^ ((m + 1 : ℕ) : ℝ) * (K : ℝ) ^ (((m + 1 : ℕ) : ℝ) * -(p / 2)) *
              (K : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1))) *
              (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1)) := by ring
        _ = (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1)) := by rw [hK_cancel, one_mul]
    have hsum_all : ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
          ∑' n : Fin (m + 1) → ℤ,
            (Finset.univ.sup fun τ : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ)) ^ p ≤
        ENNReal.ofReal (C_glob ^ p) *
          ∑ τ : ParabGridIdx m K,
            eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ p := by
      calc ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
            ∑' n : Fin (m + 1) → ℤ,
              (Finset.univ.sup fun τ : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ)) ^ p
          ≤ ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
              ∑' n : Fin (m + 1) → ℤ, ∑ τ : ParabGridIdx m K, capL2Avg E₀ (K : ℝ) n (F τ) ^ p :=
            mul_le_mul_right (tsum_le_tsum hsup_le) _
        _ = ∑' n : Fin (m + 1) → ℤ, ∑ τ : ParabGridIdx m K,
              ENNReal.ofReal ((K : ℝ) ^ (m + 1)) * capL2Avg E₀ (K : ℝ) n (F τ) ^ p := by
            rw [← ENNReal.tsum_mul_left]; congr 1; ext n; rw [Finset.mul_sum]
        _ = ∑ τ : ParabGridIdx m K, ∑' n : Fin (m + 1) → ℤ,
              ENNReal.ofReal ((K : ℝ) ^ (m + 1)) * capL2Avg E₀ (K : ℝ) n (F τ) ^ p :=
            Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
        _ ≤ ∑ τ : ParabGridIdx m K, ∑' n : Fin (m + 1) → ℤ,
              ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1))) *
                eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
                  (prodWeightMeasure E₀ (intPoint (K : ℝ) n) (K : ℝ)) ^ p :=
            Finset.sum_le_sum fun τ _ ↦ tsum_le_tsum fun n ↦ hterm n τ
        _ = ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1))) *
              ∑ τ : ParabGridIdx m K, ∑' n : Fin (m + 1) → ℤ,
                eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p)
                  (prodWeightMeasure E₀ (intPoint (K : ℝ) n) (K : ℝ)) ^ p := by
            simp_rw [ENNReal.tsum_mul_left, Finset.mul_sum]
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (p / 2 - 1))) *
              ∑ τ : ParabGridIdx m K, ENNReal.ofReal ((4 : ℝ) ^ (m + 1)) *
                eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ p := by
            refine mul_le_mul_right (Finset.sum_le_sum fun τ _ ↦ ?_) _
            have hts := tsum_eLpNorm_prodWeightMeasure_rpow_le hE₀ hK_pos hp0 0 (F τ).continuous
            simpa only [zero_add] using hts
        _ = ENNReal.ofReal (C_glob ^ p) *
              ∑ τ : ParabGridIdx m K,
                eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ p := by
            rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            dsimp only [C_glob]
            rw [← Real.rpow_natCast (4 : ℝ) (m + 1), ← Real.rpow_add (by norm_num),
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
    refine (ENNReal.rpow_le_rpow hsum_all (one_div_nonneg.mpr hp0.le)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
      ← Real.rpow_mul (by dsimp only [C_glob]; positivity), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
    refine mul_le_mul_right ?_ _
    have h2p : (∑ τ : ParabGridIdx m K,
          eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ p) ^ (2 / p) ≤
        ∑ τ : ParabGridIdx m K,
          eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
      have h1 := rpow_sum_le_sum_rpow_of_le_one Finset.univ
        (fun τ : ParabGridIdx m K ↦
          eLpNorm (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ p)
        (by positivity : (0 : ℝ) < 2 / p) ((div_le_one hp0).mpr hp2)
      refine h1.trans_eq (Finset.sum_congr rfl fun τ _ ↦ ?_)
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
    have hhalf := ENNReal.rpow_le_rpow h2p (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 / p) * (1 / 2 : ℝ) = 1 / p by ring] at hhalf

/-- Bourgain–Guth narrow-term estimate summed over `latticeCube K n` (`M ≥ 1`, `M ^ 2 ≤ K`,
`2 ≤ p`): multiplying by a frequency-localized cube bump `ψ` and applying per-cube slab
decoupling `hslab_dec` bounds the `ℓ^p` sum over narrow cubes by
`C_sl_eff * C_ψ * 4 ^ ((m + 1) / p)` times the `ℓ^2(L^p)` norm of `G`. -/
lemma narrow_cube_sum_bound {m M K : ℕ} (hM : 1 ≤ M) (hMK : M ^ 2 ≤ K)
    {p C_sl_eff C_ψ : ℝ} (hp2 : 2 ≤ p) (hC_eff : 0 ≤ C_sl_eff) (hCψ : 0 < C_ψ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hψ_ge : ∀ z ∈ unitFreqCube (m + 1), 1 ≤ ‖ψ z‖)
    (hψ_supp : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) ξ ≠ 0 → ‖ξ‖ < 1 / 2)
    (hψ_dec : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖ψ z‖ ≤ C_ψ * prodWeight 2 0 1 z)
    (U : (Fin (m + 1) → ℤ) → Finset (ParabGridIdx m M))
    (hslab_dec : ∀ n : Fin (m + 1) → ℤ,
      ∀ h : ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        (∀ α ∈ U n, Function.support ((𝓕 (h α) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m M (4 * (m : ℝ) + 3) α) →
        eLpNorm (∑ α ∈ U n, (h α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C_sl_eff *
            (∑ α ∈ U n, eLpNorm (h α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (G : ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hG_supp : IsParabGridSupported 2 G) :
    (∑' n : Fin (m + 1) → ℤ,
        ∫⁻ x in latticeCube (K : ℝ) n,
          ‖(∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (C_sl_eff * C_ψ * (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)) *
        (∑ α : ParabGridIdx m M,
          eLpNorm (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hMK)
  let ψn : (Fin (m + 1) → ℤ) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun n ↦ bumpShiftScale ψ hK_pos (intPoint (K : ℝ) n)
  let mulG : (Fin (m + 1) → ℤ) → ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun n α ↦ SchwartzMap.smulLeftCLM ℂ (ψn n : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (G α)
  have hcube : ∀ n : Fin (m + 1) → ℤ,
      ∫⁻ x in latticeCube (K : ℝ) n,
          ‖(∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
        ENNReal.ofReal (C_sl_eff ^ p) *
          (∑ α : ParabGridIdx m M,
            eLpNorm (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2) := fun n ↦ by
    have hdom : ∫⁻ x in latticeCube (K : ℝ) n,
          ‖(∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
        eLpNorm (∑ α ∈ U n, (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
          (ENNReal.ofReal p) volume ^ p := by
      have hcont : Continuous (∑ α ∈ U n, (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
        convert continuous_finsetSum (U n) fun α _ ↦ (mulG n α).continuous using 1; ext x; simp
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hcont.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      refine (setLIntegral_mono' (measurableSet_euclidIco _ _) fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hmem : (K : ℝ)⁻¹ • (x - intPoint (K : ℝ) n) ∈ unitFreqCube (m + 1) := fun i ↦ by
        simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          intPoint_apply]
        have hlo : 0 ≤ x i - (K : ℝ) * (n i : ℝ) := by linarith [(hx i).1]
        have hhi : x i - (K : ℝ) * (n i : ℝ) ≤ (K : ℝ) := by linarith [(hx i).2]
        constructor
        · nlinarith [inv_pos.mpr hK_pos]
        · rw [← div_eq_inv_mul]; exact (div_le_one hK_pos).mpr hhi
      have hψ1 : (1 : ℝ≥0∞) ≤ ‖ψn n x‖ₑ := by
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [bumpShiftScale_apply]; exact hψ_ge _ hmem)
      have heq_sum : (∑ α ∈ U n, (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x =
          ψn n x * (∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x := by
        simp only [Finset.sum_apply, mulG,
          SchwartzMap.smulLeftCLM_apply_apply (ψn n).hasTemperateGrowth, smul_eq_mul,
          Finset.mul_sum]
      rw [heq_sum, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      calc ‖(∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p
          = 1 * ‖(∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p :=
            (one_mul _).symm
        _ ≤ ‖ψn n x‖ₑ ^ p * _ :=
            mul_le_mul_left (by simpa using ENNReal.rpow_le_rpow hψ1 hp0.le) _
    have hdec := ENNReal.rpow_le_rpow (hslab_dec n (mulG n) fun α _ ↦
      support_fourier_smul_bump_subset hM hMK hψ_supp (intPoint (K : ℝ) n) α (G α) (hG_supp α))
      hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hC_eff hp0.le,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring] at hdec
    refine hdom.trans (hdec.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by positivity)) _))
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
  have htsum_bound : ∑' n : Fin (m + 1) → ℤ,
        ∫⁻ x in latticeCube (K : ℝ) n,
          ‖(∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
      ENNReal.ofReal (C_sl_eff ^ p) *
        (∑ α : ParabGridIdx m M,
          (∑' n : Fin (m + 1) → ℤ,
            eLpNorm (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ p) ^ (2 / p)) ^ (p / 2) := by
    refine (tsum_le_tsum hcube).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    have hm1 := ENNReal.rpow_le_rpow
      (tsum_finset_sum_rpow_le Finset.univ
        (fun (α : ParabGridIdx m M) (n : Fin (m + 1) → ℤ) ↦
          eLpNorm (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ))
        (by linarith : (1 : ℝ) ≤ p / 2))
      (by positivity : (0 : ℝ) ≤ p / 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : p / 2 ≠ 0),
      ENNReal.rpow_one] at hm1
    refine hm1.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [show 1 / (p / 2) = 2 / p by field_simp [hp0.ne']]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
  have htsum_α : ∀ α : ParabGridIdx m M,
      ∑' n : Fin (m + 1) → ℤ,
        eLpNorm (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal (C_ψ ^ p * (4 : ℝ) ^ (m + 1)) *
        eLpNorm (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ p := fun α ↦ by
    have hrew : ∀ n : Fin (m + 1) → ℤ,
        eLpNorm (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ p =
          ∫⁻ x, ‖ψn n x‖ₑ ^ p * ‖G α x‖ₑ ^ p := fun n ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (mulG n α).continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← eNorm_mul]
      congr 2; simp [mulG, SchwartzMap.smulLeftCLM_apply_apply (ψn n).hasTemperateGrowth]
    simp_rw [hrew]
    rw [← lintegral_tsum (f := fun n x ↦ ‖ψn n x‖ₑ ^ p * ‖G α x‖ₑ ^ p) fun n ↦
      (((ψn n).continuous.eNorm.measurable.pow_const p).mul
        ((G α).continuous.eNorm.measurable.pow_const p)).aemeasurable]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (G α).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_left ?_ _
    have hpt : ∀ n : Fin (m + 1) → ℤ,
        ‖ψn n x‖ₑ ^ p ≤ ENNReal.ofReal (C_ψ ^ p) *
          ENNReal.ofReal (prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x) := fun n ↦ by
      have h1 : ‖ψn n x‖ ≤ C_ψ * prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x := by
        rw [bumpShiftScale_apply, zero_add, prodWeight_scale_one 2 _ hK_pos]
        exact hψ_dec _
      have hpw_le1 : prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x ≤ 1 :=
        prodWeight_le_one zero_le_two hK_pos _ _
      have hpw_rpow : prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x ^ p ≤
          prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x := by
        calc _ ≤ prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (prodWeight_pos hK_pos _ _) hpw_le1 (by linarith)
          _ = _ := Real.rpow_one _
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖ψn n x‖ ^ p ≤ (C_ψ * prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
        _ = C_ψ ^ p * prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x ^ p :=
            Real.mul_rpow hCψ.le (prodWeight_nonneg hK_pos _ _)
        _ ≤ C_ψ ^ p * prodWeight 2 (0 + intPoint (K : ℝ) n) (K : ℝ) x :=
            mul_le_mul_of_nonneg_left hpw_rpow (by positivity)
    refine (tsum_le_tsum hpt).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (tsum_prodWeight_intPoint_le le_rfl hK_pos 0 x) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hcomb : ∑' n : Fin (m + 1) → ℤ,
        ∫⁻ x in latticeCube (K : ℝ) n,
          ‖(∑ α ∈ U n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
      ENNReal.ofReal ((C_sl_eff * C_ψ * (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)) ^ p) *
        (∑ α : ParabGridIdx m M,
          eLpNorm (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2) := by
    refine htsum_bound.trans ?_
    have hinner : ∑ α : ParabGridIdx m M,
          (∑' n : Fin (m + 1) → ℤ,
            eLpNorm (mulG n α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ p) ^ (2 / p) ≤
        ENNReal.ofReal ((C_ψ ^ p * (4 : ℝ) ^ (m + 1)) ^ (2 / p)) *
          ∑ α : ParabGridIdx m M,
            eLpNorm (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      have h1 := ENNReal.rpow_le_rpow (htsum_α α) (by positivity : (0 : ℝ) ≤ 2 / p)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne'] at h1
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow hinner (by positivity)) _).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity),
      show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC_eff hCψ.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    ring
  have hrt := ENNReal.rpow_le_rpow hcomb (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← ENNReal.rpow_mul, show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp0.ne']] at hrt
  exact hrt

private lemma broad_cube_pointwise_bound {m K : ℕ} {p E₀ C_B1 ν : ℝ}
    (hK : 1 ≤ K) (hp0 : 0 < p) (hCB1 : 0 < C_B1)
    (F : ParabGridIdx m K → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hbern : ∀ (n : Fin (m + 1) → ℤ) (τ : ParabGridIdx m K),
      ∀ x ∈ latticeCube (K : ℝ) n,
        ‖F τ x‖ₑ ≤ ENNReal.ofReal C_B1 * capL2Avg E₀ (K : ℝ) n (F τ))
    (T_broad : Finset (Fin (m + 1) → ParabGridIdx m K))
    (hT_mem : ∀ τ : Fin (m + 1) → ParabGridIdx m K,
      (∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
        (∀ j i, |c j i - parabGridCenter m K (τ j) i| ≤ (K : ℝ)⁻¹) →
        ν ≤ |(paraboloidNormalMatrix c).det|) → τ ∈ T_broad)
    (n : Fin (m + 1) → ℤ) :
    let S : Finset (ParabGridIdx m K) :=
      Finset.univ.filter fun τ ↦
        ENNReal.ofReal (((K : ℝ) ^ (2 * m))⁻¹) *
          (Finset.univ.sup fun τ' : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ')) ≤
          capL2Avg E₀ (K : ℝ) n (F τ)
    let isBroad : Prop :=
      ∃ τ : Fin (m + 1) → ParabGridIdx m K, (∀ j, τ j ∈ S) ∧
        ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
          (∀ j i, |c j i - parabGridCenter m K (τ j) i| ≤ (K : ℝ)⁻¹) →
          ν ≤ |(paraboloidNormalMatrix c).det|
    (⨆ (_ : isBroad),
      ∫⁻ x in latticeCube (K : ℝ) n,
        ‖(∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ≤
    ENNReal.ofReal ((C_B1 * (K : ℝ) ^ (3 * m)) ^ p) *
      ∑ τ ∈ T_broad, ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
        (∏ j : Fin (m + 1), capL2Avg E₀ (K : ℝ) n (F (τ j))) ^ (p / ((m : ℝ) + 1)) := by
  intro S isBroad
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hbr : isBroad
  · rw [ciSup_pos hbr]
    obtain ⟨τ₀, hτ₀S, hτ₀tr⟩ := hbr
    have hτ₀T : τ₀ ∈ T_broad := hT_mem τ₀ hτ₀tr
    let c_max : ℝ≥0∞ := Finset.univ.sup fun τ' : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ')
    have hc_max_le : c_max ≤ ENNReal.ofReal ((K : ℝ) ^ (2 * m)) *
        (∏ j : Fin (m + 1), capL2Avg E₀ (K : ℝ) n (F (τ₀ j))) ^ (1 / ((m : ℝ) + 1)) := by
      have hfac : ∀ j : Fin (m + 1), c_max ≤
          ENNReal.ofReal ((K : ℝ) ^ (2 * m)) * capL2Avg E₀ (K : ℝ) n (F (τ₀ j)) := fun j ↦ by
        have hmem := (Finset.mem_filter.mp (hτ₀S j)).2
        have hmul := mul_le_mul_right hmem (ENNReal.ofReal ((K : ℝ) ^ (2 * m)))
        rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul] at hmul
      have hprod := Finset.prod_le_prod fun j (_ : j ∈ Finset.univ) ↦ hfac j
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
      have hrt := ENNReal.rpow_le_rpow hprod (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        Nat.cast_add, Nat.cast_one, mul_one_div_cancel (by positivity : (m : ℝ) + 1 ≠ 0),
        ENNReal.rpow_one, ENNReal.rpow_one] at hrt
      exact hrt
    have hpt : ∀ x ∈ latticeCube (K : ℝ) n,
        ‖(∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ≤
          ENNReal.ofReal (C_B1 * (K : ℝ) ^ (3 * m)) *
            (∏ j : Fin (m + 1), capL2Avg E₀ (K : ℝ) n (F (τ₀ j))) ^ (1 / ((m : ℝ) + 1)) :=
      fun x hx ↦ by
      have h1 : ‖(∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ≤
          ∑ τ ∈ S, ‖F τ x‖ₑ := by
        rw [Finset.sum_apply]; exact eNorm_sum_le S (fun τ ↦ F τ x)
      have h2 : ∑ τ ∈ S, ‖F τ x‖ₑ ≤ ENNReal.ofReal (C_B1 * (K : ℝ) ^ m) * c_max := by
        calc ∑ τ ∈ S, ‖F τ x‖ₑ
            ≤ ∑ τ ∈ S, ENNReal.ofReal C_B1 * capL2Avg E₀ (K : ℝ) n (F τ) :=
              Finset.sum_le_sum fun τ _ ↦ hbern n τ x hx
          _ ≤ ∑ _τ ∈ S, ENNReal.ofReal C_B1 * c_max :=
              Finset.sum_le_sum fun τ _ ↦ mul_le_mul_right
                (Finset.le_sup (f := fun τ' ↦ capL2Avg E₀ (K : ℝ) n (F τ')) (Finset.mem_univ τ)) _
          _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal C_B1 * c_max) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((K : ℝ) ^ m) * (ENNReal.ofReal C_B1 * c_max) := by
              refine mul_le_mul_left ?_ _
              have hcard : S.card ≤ K ^ m := by
                calc S.card ≤ Fintype.card (ParabGridIdx m K) := Finset.card_le_univ _
                  _ = K ^ m := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
          _ = ENNReal.ofReal (C_B1 * (K : ℝ) ^ m) * c_max := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm ((K : ℝ) ^ m)]
      refine h1.trans (h2.trans ((mul_le_mul_right hc_max_le _).trans_eq ?_))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_assoc, ← pow_add, show m + 2 * m = 3 * m by ring]
    have hint : ∫⁻ x in latticeCube (K : ℝ) n,
          ‖(∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
        ENNReal.ofReal ((C_B1 * (K : ℝ) ^ (3 * m)) ^ p) *
          (ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
            (∏ j : Fin (m + 1), capL2Avg E₀ (K : ℝ) n (F (τ₀ j))) ^ (p / ((m : ℝ) + 1))) := by
      refine (setLIntegral_mono' (measurableSet_euclidIco _ _) fun x hx ↦
        ENNReal.rpow_le_rpow (hpt x hx) hp0.le).trans_eq ?_
      rw [setLIntegral_const, volume_latticeCube hK_pos.le n,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← ENNReal.rpow_mul,
        show 1 / ((m : ℝ) + 1) * p = p / ((m : ℝ) + 1) by ring,
        mul_assoc, mul_comm _ (ENNReal.ofReal ((K : ℝ) ^ (m + 1)))]
    refine hint.trans (mul_le_mul_right ?_ _)
    exact Finset.single_le_sum
      (f := fun τ : Fin (m + 1) → ParabGridIdx m K ↦ ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
        (∏ j : Fin (m + 1), capL2Avg E₀ (K : ℝ) n (F (τ j))) ^ (p / ((m : ℝ) + 1)))
      (fun _ _ ↦ bot_le) hτ₀T
  · rw [iSup_neg hbr]; exact bot_le

/-- Bourgain–Guth broad-term estimate summed over `latticeCube K n` (`m ≥ 1`,
`2 ≤ p ≤ 2(m + 2)/m`): assuming dyadic decoupling at exponent `α ≥ α₀ > 0` and local
Bernstein bounds on the scale-`K` grouping `F` of a scale-`2 ^ (j₀ + r)` family `f`, the
broad-cube contribution satisfies an improved exponent bound `C_broad * (2 ^ r) ^ (α - δ₀)`. -/
lemma broad_cube_sum_bound {m : ℕ} (hm : 1 ≤ m) {p α₀ α C₀ C_B1 : ℝ}
    (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hα₀ : 0 < α₀) (hα : α₀ ≤ α) (hC₀ : 0 < C₀) (hCB1 : 0 < C_B1)
    (hdec : ∀ k : ℕ, StdParabDecoupling m p 2 (2 ^ k) (C₀ * ((2 ^ k : ℕ) : ℝ) ^ α))
    (k₀ : ℕ) :
    let δ₀ : ℝ := (2 : ℝ)⁻¹ ^ (⌈((m : ℝ) + 2) / α₀⌉₊ + 1)
    let E₀ : ℝ := 4 + 4 * ((m : ℝ) + 2) * (⌈((m : ℝ) + 2) / α₀⌉₊ : ℝ)
    let M : ℕ := 2 ^ k₀
    let j₀ : ℕ := (m + 1) * k₀
    let K : ℕ := 2 ^ j₀
    ∃ C_broad : ℝ, 0 < C_broad ∧ ∀ r : ℕ,
      ∀ f : ParabGridIdx m (2 ^ (j₀ + r)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        IsParabGridSupported 2 f →
        let F : ParabGridIdx m K → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
          fun τ ↦ ∑ θ : ParabGridIdx m (2 ^ r),
            f (idxCast (pow_add 2 j₀ r).symm (parabRefineIdx τ θ))
        (∀ (n : Fin (m + 1) → ℤ) (τ : ParabGridIdx m K),
          ∀ x ∈ latticeCube (K : ℝ) n,
            ‖F τ x‖ₑ ≤ ENNReal.ofReal C_B1 * capL2Avg E₀ (K : ℝ) n (F τ)) →
        let S : (Fin (m + 1) → ℤ) → Finset (ParabGridIdx m K) := fun n ↦
          Finset.univ.filter fun τ ↦
            ENNReal.ofReal (((K : ℝ) ^ (2 * m))⁻¹) *
              (Finset.univ.sup fun τ' : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ')) ≤
              capL2Avg E₀ (K : ℝ) n (F τ)
        let isBroad : (Fin (m + 1) → ℤ) → Prop := fun n ↦
          ∃ τ : Fin (m + 1) → ParabGridIdx m K, (∀ j, τ j ∈ S n) ∧
            ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
              (∀ j i, |c j i - parabGridCenter m K (τ j) i| ≤ (K : ℝ)⁻¹) →
              (1 / 2 : ℝ) * ((M : ℝ)⁻¹) ^ m ≤ |(paraboloidNormalMatrix c).det|
        (∑' n : Fin (m + 1) → ℤ,
            ⨆ (_ : isBroad n),
              ∫⁻ x in latticeCube (K : ℝ) n,
                ‖(∑ τ ∈ S n, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C_broad * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) *
            (∑ idx : ParabGridIdx m (2 ^ (j₀ + r)),
              eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  intro δ₀ E₀ M j₀ K
  have hp0 : 0 < p := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
  let ν : ℝ := (1 / 2 : ℝ) * ((M : ℝ)⁻¹) ^ m
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  let isTrans : (Fin (m + 1) → ParabGridIdx m K) → Prop := fun τ ↦
    ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
      (∀ j i, |c j i - parabGridCenter m K (τ j) i| ≤ (K : ℝ)⁻¹) →
      ν ≤ |(paraboloidNormalMatrix c).det|
  let T_broad : Finset (Fin (m + 1) → ParabGridIdx m K) :=
    Finset.univ.filter fun τ ↦ isTrans τ
  have hml_ex : ∀ τ : Fin (m + 1) → ParabGridIdx m K,
      ∃ C_τ : ℝ, 0 < C_τ ∧ (isTrans τ → ∀ r : ℕ,
        ∀ g : Fin (m + 1) → ParabGridIdx m (2 ^ r) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          (∀ j θ, Function.support ((𝓕 (g j θ) : 𝓢(_, ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
            parabGridCap m (2 ^ j₀ * 2 ^ r) 2 (parabRefineIdx (τ j) θ)) →
          parabLatticeAvg p E₀ ((2 ^ j₀ : ℕ) : ℝ) 2 (fun j ↦ {τ j})
              (fun j _ ↦ ∑ θ : ParabGridIdx m (2 ^ r), g j θ) ≤
            ENNReal.ofReal (C_τ * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) *
              (∏ j : Fin (m + 1),
                (∑ θ : ParabGridIdx m (2 ^ r),
                  eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                    (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
                (1 / ((m : ℝ) + 1))) := fun τ ↦ by
    by_cases ht : isTrans τ
    · obtain ⟨C_τ, hCτ_pos, hCτ⟩ := multilinear_parab_decoupling_latticeAvg hm hp2 hp_hi
        hα₀ hα hC₀ hν_pos hdec j₀ τ ht
      exact ⟨C_τ, hCτ_pos, fun _ ↦ hCτ⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (ht h).elim⟩
  choose C_τ hCτ_pos hCτ using hml_ex
  let C_sum : ℝ := (∑ τ ∈ T_broad, C_τ τ ^ p) ^ (1 / p) + 1
  have hCsum_pos : 0 < C_sum := by
    dsimp only [C_sum]
    linarith [Real.rpow_nonneg
      (Finset.sum_nonneg (s := T_broad) fun τ _ ↦ Real.rpow_nonneg (hCτ_pos τ).le p) (1 / p)]
  let C_broad : ℝ := C_B1 * (K : ℝ) ^ (3 * m) * C_sum
  refine ⟨C_broad, by dsimp only [C_broad]; positivity, ?_⟩
  intro r f hsupp F hbern S isBroad
  let f_ref : Fin (m + 1) → (Fin (m + 1) → ParabGridIdx m K) →
      ParabGridIdx m (2 ^ r) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun j τ θ ↦ f (idxCast (pow_add 2 j₀ r).symm (parabRefineIdx (τ j) θ))
  have hf_ref_supp : ∀ τ j θ, Function.support ((𝓕 (f_ref j τ θ) : 𝓢(_, ℂ)) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
      parabGridCap m (2 ^ j₀ * 2 ^ r) 2 (parabRefineIdx (τ j) θ) := fun τ j θ ↦ by
    have h1 := hsupp (idxCast (pow_add 2 j₀ r).symm (parabRefineIdx (τ j) θ))
    rwa [idxCast_cap] at h1
  have hcube : ∀ n : Fin (m + 1) → ℤ,
      (⨆ (_ : isBroad n),
        ∫⁻ x in latticeCube (K : ℝ) n,
          ‖(∑ τ ∈ S n, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ≤
      ENNReal.ofReal ((C_B1 * (K : ℝ) ^ (3 * m)) ^ p) *
        ∑ τ ∈ T_broad, ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
          (∏ j : Fin (m + 1), capL2Avg E₀ (K : ℝ) n (F (τ j))) ^ (p / ((m : ℝ) + 1)) := fun n ↦
    broad_cube_pointwise_bound Nat.one_le_two_pow hp0 hCB1 F hbern T_broad
      (fun τ htr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩) n
  have htsum_all : ∑' n : Fin (m + 1) → ℤ,
        (⨆ (_ : isBroad n),
          ∫⁻ x in latticeCube (K : ℝ) n,
            ‖(∑ τ ∈ S n, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ≤
      ENNReal.ofReal ((C_B1 * (K : ℝ) ^ (3 * m)) ^ p) *
        ∑ τ ∈ T_broad, parabLatticeAvg p E₀ (K : ℝ) 2 (fun j ↦ {τ j})
          (fun j _ ↦ ∑ θ : ParabGridIdx m (2 ^ r), f_ref j τ θ) ^ p := by
    refine (tsum_le_tsum hcube).trans ?_
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    refine mul_le_mul_right (Finset.sum_le_sum fun τ _ ↦ ?_) _
    rw [ENNReal.tsum_mul_left, parabLatticeAvg_rpow hp0]
    apply le_of_eq
    congr 1; refine tsum_congr fun n ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [capL2Avg, F, f_ref]
  have h2r_nn : 0 ≤ ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCτ_sum_nn : 0 ≤ ∑ τ ∈ T_broad, C_τ τ ^ p :=
    Finset.sum_nonneg fun τ _ ↦ Real.rpow_nonneg (hCτ_pos τ).le p
  have heach_τ : ∀ τ ∈ T_broad,
      parabLatticeAvg p E₀ (K : ℝ) 2 (fun j ↦ {τ j})
          (fun j _ ↦ ∑ θ : ParabGridIdx m (2 ^ r), f_ref j τ θ) ^ p ≤
        ENNReal.ofReal (C_τ τ ^ p * (((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) ^ p) *
          (∑ idx : ParabGridIdx m (2 ^ (j₀ + r)),
            eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2) := fun τ hτ ↦ by
    have htr : isTrans τ := (Finset.mem_filter.mp hτ).2
    have h1 := ENNReal.rpow_le_rpow (hCτ τ htr r (fun j ↦ f_ref j τ) (hf_ref_supp τ)) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hCτ_pos τ).le h2r_nn) hp0.le,
      Real.mul_rpow (hCτ_pos τ).le h2r_nn] at h1
    refine h1.trans (mul_le_mul_right ?_ _)
    have hfac : ∀ j : Fin (m + 1),
        (∑ θ : ParabGridIdx m (2 ^ r),
          eLpNorm (f_ref j τ θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (∑ idx : ParabGridIdx m (2 ^ (j₀ + r)),
          eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun j ↦ by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      let emb : ParabGridIdx m (2 ^ r) ↪ ParabGridIdx m (2 ^ (j₀ + r)) :=
        ⟨fun θ ↦ idxCast (pow_add 2 j₀ r).symm (parabRefineIdx (τ j) θ), fun a b hab ↦ by
          have h2 := idxCast_injective (pow_add 2 j₀ r).symm hab
          have h3 := (parabRefineEquiv m (2 ^ j₀) (2 ^ r) Nat.one_le_two_pow).injective
            (show parabRefineEquiv m (2 ^ j₀) (2 ^ r) Nat.one_le_two_pow (τ j, a) =
              parabRefineEquiv m (2 ^ j₀) (2 ^ r) Nat.one_le_two_pow (τ j, b) from h2)
          exact (Prod.mk.inj h3).2⟩
      calc ∑ θ : ParabGridIdx m (2 ^ r),
            eLpNorm (f_ref j τ θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)
          = ∑ idx ∈ Finset.univ.map emb,
              eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
            rw [Finset.sum_map]; rfl
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
    have hprod := ENNReal.rpow_le_rpow
      (ENNReal.rpow_le_rpow (Finset.prod_le_prod (s := Finset.univ) fun j _ ↦ hfac j)
        (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))) hp0.le
    refine hprod.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, Nat.cast_add, Nat.cast_one,
      show (1 / 2 : ℝ) * (((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) * p)) = p / 2 by
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]]
  have hsum_τ : ∑ τ ∈ T_broad,
        parabLatticeAvg p E₀ (K : ℝ) 2 (fun j ↦ {τ j})
          (fun j _ ↦ ∑ θ : ParabGridIdx m (2 ^ r), f_ref j τ θ) ^ p ≤
      ENNReal.ofReal ((C_sum * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) ^ p) *
        (∑ idx : ParabGridIdx m (2 ^ (j₀ + r)),
          eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (p / 2) := by
    refine (Finset.sum_le_sum heach_τ).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ ↦
        mul_nonneg (Real.rpow_nonneg (hCτ_pos τ).le p) (Real.rpow_nonneg h2r_nn p),
      ← Finset.sum_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hCsum_pos.le h2r_nn]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h2r_nn p)
    have hle : (∑ τ ∈ T_broad, C_τ τ ^ p) ^ (1 / p) ≤ C_sum := by dsimp only [C_sum]; linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hCτ_sum_nn (1 / p)) hle hp0.le
    rwa [← Real.rpow_mul hCτ_sum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  have hfinal := ENNReal.rpow_le_rpow
    (htsum_all.trans (mul_le_mul_right hsum_τ _)) (one_div_nonneg.mpr hp0.le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) p),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
    ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (by positivity) p)
        (Real.rpow_nonneg (mul_nonneg hCsum_pos.le h2r_nn) p))
      (one_div_nonneg.mpr hp0.le),
    ← Real.mul_rpow (by positivity) (mul_nonneg hCsum_pos.le h2r_nn),
    ← Real.rpow_mul (mul_nonneg (by positivity) (mul_nonneg hCsum_pos.le h2r_nn)),
    mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← ENNReal.rpow_mul, show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp0.ne']] at hfinal
  refine hfinal.trans_eq ?_
  congr 2; dsimp only [C_broad]; ring

end BourgainGuthTerms

end MeasureTheory
