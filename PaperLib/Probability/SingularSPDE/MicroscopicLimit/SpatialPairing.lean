module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.InterpBridge

/-!
# Spatial Pairing and Rescaled Filtrations

Defines the macroscopically rescaled filtration (`rescaledFiltration`) and establishes
deterministic bounds for smooth compactly supported test functions together with cell-integral
comparisons between continuous spatial pairings of `spatialLinearInterp` and rescaled discrete
lattice sums.

## Main definitions

* `rescaledFiltration`: the macroscopically rescaled filtration `s ↦ ℱ (N^2 * s)`.

## Main results

* `exists_bounds_of_contDiff_hasCompactSupport`, `exists_exp_bounds_of_contDiff_hasCompactSupport`:
  uniform, Lipschitz, and exponential decay bounds for smooth compactly supported test functions.
* `abs_second_diff_sub_deriv2_le`: third-order symmetric second-difference estimate.
* `abs_lineSpatialPairing_spatialLinearInterp_sub_le`: linear spatial-pairing comparison between
  `spatialLinearInterp` and the rescaled lattice sum.
* `abs_lineSpatialPairing_spatialLinearInterp_sq_sub_le`: quadratic spatial-pairing comparison.
* `abs_lineSpatialPairing_deriv2_sub_discreteLaplacian_le`: comparison between pairings with `φ''`
  and the rescaled discrete Laplacian sum.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ContDiff ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section InterpPairingBridge

/-- Macroscopically rescaled filtration `s ↦ ℱ (N^2 * s)`. -/
def rescaledFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (N : ℕ)
    (ℱ : Filtration ℝ mΩ) : Filtration ℝ mΩ where
  seq s := ℱ ((N : ℝ) ^ 2 * s)
  mono' _ _ hst := ℱ.mono (mul_le_mul_of_nonneg_left hst (sq_nonneg _))
  le' s := ℱ.le ((N : ℝ) ^ 2 * s)

/-- Definitional evaluation of `rescaledFiltration`. -/
@[simp] lemma rescaledFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (N : ℕ)
    (ℱ : Filtration ℝ mΩ) (s : ℝ) :
    rescaledFiltration N ℱ s = ℱ ((N : ℝ) ^ 2 * s) := rfl

/-- Compact-support smooth test-function bounds: support radius `K₀ ≥ 1`, uniform bounds
`C₀, C₁, C₂, C₃` on `φ, φ', φ'', φ'''`, and global Lipschitz bounds on `φ, φ''`. -/
lemma exists_bounds_of_contDiff_hasCompactSupport {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    ∃ (K₀ C₀ C₁ C₂ C₃ : ℝ),
      1 ≤ K₀ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      (∀ z : ℝ, K₀ ≤ |z| → φ z = 0 ∧ deriv φ z = 0 ∧
        deriv (deriv φ) z = 0 ∧ deriv (deriv (deriv φ)) z = 0) ∧
      (∀ z : ℝ, HasDerivAt φ (deriv φ z) z ∧
        HasDerivAt (deriv φ) (deriv (deriv φ) z) z ∧
        HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) z) z) ∧
      (∀ z : ℝ, |φ z| ≤ C₀ ∧ |deriv φ z| ≤ C₁ ∧ |deriv (deriv φ) z| ≤ C₂ ∧
        |deriv (deriv (deriv φ)) z| ≤ C₃) ∧
      (∀ z₁ z₂ : ℝ, |φ z₁ - φ z₂| ≤ C₁ * |z₁ - z₂|) ∧
      (∀ z₁ z₂ : ℝ,
        |deriv (deriv φ) z₁ - deriv (deriv φ) z₂| ≤ C₃ * |z₁ - z₂|) := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have h3 : ContDiff ℝ ∞ (deriv (deriv (deriv φ))) := (contDiff_infty_iff_deriv.mp h2).2
  have hda : ∀ z : ℝ, HasDerivAt φ (deriv φ z) z ∧
      HasDerivAt (deriv φ) (deriv (deriv φ) z) z ∧
      HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) z) z := fun z ↦
    ⟨(hφ.differentiable (by simp)).differentiableAt.hasDerivAt,
     (h1.differentiable (by simp)).differentiableAt.hasDerivAt,
     (h2.differentiable (by simp)).differentiableAt.hasDerivAt⟩
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : ℝ)
  let R₀ : ℝ := max R 0
  let K₀ : ℝ := R₀ + 1
  have hK₀ : 1 ≤ K₀ := by dsimp only [K₀, R₀]; linarith [le_max_right R (0 : ℝ)]
  have hφ_out0 : ∀ z : ℝ, R₀ ≤ |z| → φ z = 0 := fun z hz ↦ by
    by_contra hnz
    have hmem : z ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hnz)
    have hlt := mem_ball_zero_iff.mp (hR hmem)
    rw [Real.norm_eq_abs] at hlt
    linarith [le_max_left R (0 : ℝ)]
  have hzero_deriv : ∀ {f : ℝ → ℝ} (c : ℝ),
      (∀ z : ℝ, c ≤ |z| → f z = 0) →
      ∀ z : ℝ, c + 1 / 4 ≤ |z| → deriv f z = 0 := by
    intro f c hf z hz
    have hloc : f =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
      rw [Metric.mem_ball, Real.dist_eq] at hw
      refine hf w ?_
      have htri : |z| ≤ |w| + |z - w| := by
        simpa [sub_add_cancel] using abs_add_le (z - w) w |>.trans_eq (add_comm _ _)
      linarith [abs_sub_comm z w]
    exact hloc.deriv_eq.trans (by simp)
  have h1_out : ∀ z : ℝ, R₀ + 1 / 4 ≤ |z| → deriv φ z = 0 := hzero_deriv R₀ hφ_out0
  have h2_out : ∀ z : ℝ, R₀ + 2 / 4 ≤ |z| → deriv (deriv φ) z = 0 := by
    refine fun z hz ↦ hzero_deriv (R₀ + 1 / 4) h1_out z (by linarith)
  have h3_out : ∀ z : ℝ, R₀ + 3 / 4 ≤ |z| → deriv (deriv (deriv φ)) z = 0 := by
    refine fun z hz ↦ hzero_deriv (R₀ + 2 / 4) h2_out z (by linarith)
  have h_out : ∀ z : ℝ, K₀ ≤ |z| →
      φ z = 0 ∧ deriv φ z = 0 ∧ deriv (deriv φ) z = 0 ∧ deriv (deriv (deriv φ)) z = 0 :=
    fun z hz ↦ ⟨hφ_out0 z (by linarith), h1_out z (by linarith), h2_out z (by linarith),
      h3_out z (by linarith)⟩
  have hbox_bd : ∀ {f : ℝ → ℝ}, Continuous f → (∀ z : ℝ, K₀ ≤ |z| → f z = 0) →
      ∃ C ≥ (0 : ℝ), ∀ z : ℝ, |f z| ≤ C := fun {f} hfc hfout ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hfc.abs.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : |z| ≤ K₀
    · exact (hM ⟨z, abs_le.mp hz, rfl⟩).trans (le_max_left _ _)
    · rw [hfout z (le_of_not_ge hz), abs_zero]; exact le_max_right _ _
  obtain ⟨C₀, hC₀, hb₀⟩ := hbox_bd hφ.continuous fun z hz ↦ (h_out z hz).1
  obtain ⟨C₁, hC₁, hb₁⟩ := hbox_bd h1.continuous fun z hz ↦ (h_out z hz).2.1
  obtain ⟨C₂, hC₂, hb₂⟩ := hbox_bd h2.continuous fun z hz ↦ (h_out z hz).2.2.1
  obtain ⟨C₃, hC₃, hb₃⟩ := hbox_bd h3.continuous fun z hz ↦ (h_out z hz).2.2.2
  have hlip : ∀ {f f' : ℝ → ℝ} {C : ℝ}, 0 ≤ C →
      (∀ z, HasDerivAt f (f' z) z) → (∀ z, |f' z| ≤ C) →
      ∀ z₁ z₂ : ℝ, |f z₁ - f z₂| ≤ C * |z₁ - z₂| :=
    fun {f f' C} hC hda' hbd' z₁ z₂ ↦ by
    rcases lt_trichotomy z₁ z₂ with hlt | heq | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun z _ ↦ (hda' z).continuousAt.continuousWithinAt) (fun z _ ↦ hda' z)
      have hne : z₂ - z₁ ≠ 0 := (sub_pos.mpr hlt).ne'
      have hdiff : f z₂ - f z₁ = f' c * (z₂ - z₁) := by rw [hc, div_mul_cancel₀ _ hne]
      rw [abs_sub_comm z₁ z₂, abs_sub_comm (f z₁) (f z₂), hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbd' c) (abs_nonneg _)
    · subst heq; simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hgt
        (fun z _ ↦ (hda' z).continuousAt.continuousWithinAt) (fun z _ ↦ hda' z)
      have hne : z₁ - z₂ ≠ 0 := (sub_pos.mpr hgt).ne'
      have hdiff : f z₁ - f z₂ = f' c * (z₁ - z₂) := by rw [hc, div_mul_cancel₀ _ hne]
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbd' c) (abs_nonneg _)
  exact ⟨K₀, C₀, C₁, C₂, C₃, hK₀, hC₀, hC₁, hC₂, hC₃, h_out, hda,
    fun z ↦ ⟨hb₀ z, hb₁ z, hb₂ z, hb₃ z⟩,
    hlip hC₁ (fun z ↦ (hda z).1) hb₁, hlip hC₃ (fun z ↦ (hda z).2.2) hb₃⟩

/-- Exponential upper bound for a compactly supported `ContDiff ℝ ∞` test function and its
second derivative for any decay rate `β ≥ 0`. -/
lemma exists_exp_bounds_of_contDiff_hasCompactSupport {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C_φ ≥ (0 : ℝ),
      (∀ z : ℝ, |φ z| ≤ C_φ * Real.exp (-β * |z|)) ∧
      (∀ z : ℝ, |deriv (deriv φ) z| ≤ C_φ * Real.exp (-β * |z|)) := by
  obtain ⟨K₀, C₀, _, C₂, _, hK₀, hC₀, _, hC₂, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  refine ⟨max C₀ C₂ * Real.exp (β * K₀), by positivity, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : K₀ ≤ |z|
    · rw [(hout z hz).1, abs_zero]; positivity
    · have hz_lt : |z| ≤ K₀ := le_of_not_ge hz
      calc |φ z| ≤ C₀ := (hbd z).1
        _ ≤ max C₀ C₂ := le_max_left _ _
        _ = max C₀ C₂ * (Real.exp (β * K₀) * Real.exp (-β * K₀)) := by
            rw [← Real.exp_add, show β * K₀ + -β * K₀ = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ max C₀ C₂ * (Real.exp (β * K₀) * Real.exp (-β * |z|)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le) (by positivity)
        _ = _ := by ring
  · by_cases hz : K₀ ≤ |z|
    · rw [(hout z hz).2.2.1, abs_zero]; positivity
    · have hz_lt : |z| ≤ K₀ := le_of_not_ge hz
      calc |deriv (deriv φ) z| ≤ C₂ := (hbd z).2.2.1
        _ ≤ max C₀ C₂ := le_max_right _ _
        _ = max C₀ C₂ * (Real.exp (β * K₀) * Real.exp (-β * K₀)) := by
            rw [← Real.exp_add, show β * K₀ + -β * K₀ = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ max C₀ C₂ * (Real.exp (β * K₀) * Real.exp (-β * |z|)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le) (by positivity)
        _ = _ := by ring

/-- Third-order symmetric second-difference accuracy
`|φ (z + h) + φ (z - h) - 2 * φ z - h^2 * φ'' z| ≤ C₃ * h^3` via double Cauchy MVT. -/
lemma abs_second_diff_sub_deriv2_le {φ φ' φ'' : ℝ → ℝ} {C₃ h : ℝ}
    (hh : 0 < h) (hC₃ : 0 ≤ C₃)
    (hφ' : ∀ z, HasDerivAt φ (φ' z) z) (hφ'' : ∀ z, HasDerivAt φ' (φ'' z) z)
    (hφ''_lip : ∀ z₁ z₂, |φ'' z₁ - φ'' z₂| ≤ C₃ * |z₁ - z₂|) (z : ℝ) :
    |φ (z + h) + φ (z - h) - 2 * φ z - h ^ 2 * φ'' z| ≤ C₃ * h ^ 3 := by
  let g : ℝ → ℝ := fun s ↦ φ (z + s) + φ (z - s) - 2 * φ z - s ^ 2 * φ'' z
  let g' : ℝ → ℝ := fun s ↦ φ' (z + s) - φ' (z - s) - 2 * s * φ'' z
  let k : ℝ → ℝ := fun s ↦ s ^ 3
  let k' : ℝ → ℝ := fun s ↦ 3 * s ^ 2
  have hadd : ∀ s, HasDerivAt (fun t : ℝ ↦ z + t) 1 s := fun s ↦
    (hasDerivAt_id s).const_add z
  have hsub : ∀ s, HasDerivAt (fun t : ℝ ↦ z - t) (-1) s := fun s ↦ by
    simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add z
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have ha1 := (hφ' (z + s)).comp s (hadd s)
    have ha2 := (hφ' (z - s)).comp s (hsub s)
    have ha3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * φ'' z) (2 * s * φ'' z) s := by
      simpa using (hasDerivAt_pow 2 s).mul_const (φ'' z)
    exact (((ha1.add ha2).sub (hasDerivAt_const s (2 * φ z))).sub ha3).congr_deriv (by
      dsimp only [g']; ring)
  have hk : ∀ s : ℝ, HasDerivAt k (k' s) s := fun s ↦ by
    simpa [k'] using hasDerivAt_pow 3 s
  have hg' : ∀ s : ℝ, HasDerivAt g' (φ'' (z + s) + φ'' (z - s) - 2 * φ'' z) s := fun s ↦ by
    have hb1 := (hφ'' (z + s)).comp s (hadd s)
    have hb2 := (hφ'' (z - s)).comp s (hsub s)
    have hb3 : HasDerivAt (fun t : ℝ ↦ 2 * t * φ'' z) (2 * φ'' z) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).mul_const (φ'' z)
    exact ((hb1.sub hb2).sub hb3).congr_deriv (by ring)
  have hk' : ∀ s : ℝ, HasDerivAt k' (6 * s) s := fun s ↦ by
    exact ((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by ring)
  obtain ⟨c₁, hc₁, hratio1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hh
    (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s) k k'
    (fun s _ ↦ (hk s).continuousAt.continuousWithinAt) (fun s _ ↦ hk s)
  obtain ⟨c₂, hc₂, hratio2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g'
    (fun s ↦ φ'' (z + s) + φ'' (z - s) - 2 * φ'' z) hc₁.1
    (fun s _ ↦ (hg' s).continuousAt.continuousWithinAt) (fun s _ ↦ hg' s) k' (fun s ↦ 6 * s)
    (fun s _ ↦ (hk' s).continuousAt.continuousWithinAt) (fun s _ ↦ hk' s)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hk0 : k 0 = 0 := by simp [k]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hk'0 : k' 0 = 0 := by simp [k']
  rw [hg0, hk0, sub_zero, sub_zero] at hratio1
  rw [hg'0, hk'0, sub_zero, sub_zero] at hratio2
  have hk'_pos : k' c₁ ≠ 0 := by dsimp only [k']; positivity [hc₁.1]
  have hk2_pos : 6 * c₂ ≠ 0 := by linarith [hc₂.1]
  have hg_eq : g h = h ^ 3 * (g' c₁ / k' c₁) := by
    have hkh : k h = h ^ 3 := rfl
    have hkc : k h ≠ 0 := by rw [hkh]; positivity
    have hdiv : g h / k h = g' c₁ / k' c₁ := by
      rw [div_eq_div_iff hkc hk'_pos]; linarith [hratio1]
    rw [hkh] at hdiv
    calc g h = (g h / h ^ 3) * h ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero 3 hh.ne')).symm
      _ = h ^ 3 * (g' c₁ / k' c₁) := by rw [hdiv, mul_comm]
  have hg'_ratio : g' c₁ / k' c₁ =
      (φ'' (z + c₂) + φ'' (z - c₂) - 2 * φ'' z) / (6 * c₂) := by
    rw [div_eq_div_iff hk'_pos hk2_pos]; linarith [hratio2]
  have hc2_pos : 0 < c₂ := hc₂.1
  have hdiff_bd : |φ'' (z + c₂) + φ'' (z - c₂) - 2 * φ'' z| ≤ 2 * C₃ * c₂ := by
    have ha := hφ''_lip (z + c₂) z
    have hb := hφ''_lip (z - c₂) z
    rw [add_sub_cancel_left] at ha
    rw [sub_sub_cancel_left, abs_neg] at hb
    rw [abs_of_pos hc2_pos] at ha hb
    calc |φ'' (z + c₂) + φ'' (z - c₂) - 2 * φ'' z|
        = |(φ'' (z + c₂) - φ'' z) + (φ'' (z - c₂) - φ'' z)| := by ring_nf
      _ ≤ |φ'' (z + c₂) - φ'' z| + |φ'' (z - c₂) - φ'' z| := abs_add_le _ _
      _ ≤ C₃ * c₂ + C₃ * c₂ := add_le_add ha hb
      _ = 2 * C₃ * c₂ := by ring
  rw [show φ (z + h) + φ (z - h) - 2 * φ z - h ^ 2 * φ'' z = g h from rfl, hg_eq, hg'_ratio,
    abs_mul, abs_of_pos (pow_pos hh 3), abs_div, abs_of_pos (by linarith : 0 < 6 * c₂)]
  calc h ^ 3 * (|φ'' (z + c₂) + φ'' (z - c₂) - 2 * φ'' z| / (6 * c₂))
      ≤ h ^ 3 * ((2 * C₃ * c₂) / (6 * c₂)) := by gcongr
    _ = (C₃ / 3) * h ^ 3 := by field_simp [hc2_pos.ne']; ring
    _ ≤ C₃ * h ^ 3 := by gcongr; linarith

/-- Lattice-cell decomposition of `lineSpatialPairing f φ` for compactly supported `φ`. -/
private lemma lineSpatialPairing_eq_sum_latticeCells {f φ : ℝ → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) {N : ℕ} (hN : 1 ≤ N) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    lineSpatialPairing f φ =
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)), f y * φ y := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_ge : K₀ * (N : ℝ) + 2 ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil (K₀ * (N : ℝ))]
  have hLN : K₀ < (L : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos]; linarith
  have hLN_pos : (0 : ℝ) < (L : ℝ) / (N : ℝ) := by positivity
  have hneg_div : -(L : ℝ) / (N : ℝ) = -((L : ℝ) / (N : ℝ)) := neg_div _ _
  have heq_Icc : lineSpatialPairing f φ =
      ∫ y in (-(L : ℝ) / (N : ℝ))..((L : ℝ) / (N : ℝ)), f y * φ y := by
    rw [lineSpatialPairing_def, intervalIntegral.integral_of_le
      (by linarith [hneg_div, hLN_pos]),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hK : K₀ ≤ |y| := by
      rcases not_and_or.mp (mt mem_Icc.mpr hy) with h | h
      · have hlt : y < -(L : ℝ) / (N : ℝ) := not_le.mp h
        have hy_neg : y < 0 := by linarith [hneg_div, hLN_pos]
        rw [abs_of_neg hy_neg]
        linarith [hneg_div]
      · have hgt : (L : ℝ) / (N : ℝ) < y := not_le.mp h
        have hy_pos : 0 < y := by linarith [hLN_pos]
        rw [abs_of_pos hy_pos]
        linarith
    rw [hsupp y hK, mul_zero]
  rw [heq_Icc]
  let pts : ℕ → ℝ := fun k ↦ ((-(L : ℤ) + (k : ℤ) : ℤ) : ℝ) / (N : ℝ)
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := pts) (n := 2 * L) (f := fun y ↦ f y * φ y)
    fun k _ ↦ (hf.mul hφ).intervalIntegrable (pts k) (pts (k + 1))
  have hpts0 : pts 0 = -(L : ℝ) / (N : ℝ) := by simp [pts]
  have hpts2L : pts (2 * L) = (L : ℝ) / (N : ℝ) := by
    dsimp only [pts]; push_cast; ring
  rw [hpts0, hpts2L] at hsum_adj
  rw [← hsum_adj]
  refine Finset.sum_bij (fun k _ ↦ -(L : ℤ) + (k : ℤ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun x hx ↦ ⟨(x + (L : ℤ)).toNat, Finset.mem_range.mpr (by
      simp only [Finset.mem_Icc] at hx; omega), by
      simp only [Finset.mem_Icc] at hx; omega⟩)
    (fun k _ ↦ by
      dsimp only [pts]
      exact congr_arg₂ (fun a b ↦ ∫ y in a..b, f y * φ y)
        (by push_cast; ring) (by push_cast; ring))

/-- Exact first-moment cell integrals on `[x / N, (x + 1) / N]` for linear interpolation weights. -/
private lemma integral_linear_weights_cell {N : ℕ} (hN : 1 ≤ N) (x : ℤ) :
    (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
        (1 - ((N : ℝ) * y - (x : ℝ))) = (2 * (N : ℝ))⁻¹) ∧
    (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
        ((N : ℝ) * y - (x : ℝ)) = (2 * (N : ℝ))⁻¹) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h1 : ∀ y : ℝ, HasDerivAt
      (fun t : ℝ ↦ -(2 * (N : ℝ))⁻¹ * (1 - ((N : ℝ) * t - (x : ℝ))) ^ 2)
      (1 - ((N : ℝ) * y - (x : ℝ))) y := fun y ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - ((N : ℝ) * t - (x : ℝ))) (-(N : ℝ)) y := by
      have hsub : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t - (x : ℝ)) (N : ℝ) y :=
        (((hasDerivAt_id y).const_mul (N : ℝ)).sub
          (hasDerivAt_const y (x : ℝ))).congr_deriv (by ring)
      exact ((hasDerivAt_const y (1 : ℝ)).sub hsub).congr_deriv (by ring)
    exact ((hd.pow 2).const_mul (-(2 * (N : ℝ))⁻¹)).congr_deriv (by field_simp [hN_ne]; ring)
  have h2 : ∀ y : ℝ, HasDerivAt
      (fun t : ℝ ↦ (2 * (N : ℝ))⁻¹ * ((N : ℝ) * t - (x : ℝ)) ^ 2)
      ((N : ℝ) * y - (x : ℝ)) y := fun y ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t - (x : ℝ)) (N : ℝ) y :=
      (((hasDerivAt_id y).const_mul (N : ℝ)).sub (hasDerivAt_const y (x : ℝ))).congr_deriv
        (by ring)
    exact ((hd.pow 2).const_mul (2 * (N : ℝ))⁻¹).congr_deriv (by field_simp [hN_ne]; ring)
  have hi1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ h1 y)
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 - ((N : ℝ) * t - (x : ℝ))).intervalIntegrable
      ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)))
  have hi2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ h2 y)
    ((by fun_prop : Continuous fun t : ℝ ↦ (N : ℝ) * t - (x : ℝ)).intervalIntegrable
      ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)))
  constructor
  · rw [hi1]
    have hl : (N : ℝ) * (((x + 1 : ℤ) : ℝ) / (N : ℝ)) - (x : ℝ) = 1 := by
      push_cast; field_simp [hN_ne]; ring
    have hr : (N : ℝ) * ((x : ℝ) / (N : ℝ)) - (x : ℝ) = 0 := by field_simp [hN_ne]; ring
    rw [hl, hr]; ring
  · rw [hi2]
    have hl : (N : ℝ) * (((x + 1 : ℤ) : ℝ) / (N : ℝ)) - (x : ℝ) = 1 := by
      push_cast; field_simp [hN_ne]; ring
    have hr : (N : ℝ) * ((x : ℝ) / (N : ℝ)) - (x : ℝ) = 0 := by field_simp [hN_ne]; ring
    rw [hl, hr]; ring

/-- Deterministic comparison between continuous spatial pairing of `spatialLinearInterp N u` and
the rescaled lattice sum on `latticeBox (Nat.ceil (K₀ * N) + 2)`. -/
lemma abs_lineSpatialPairing_spatialLinearInterp_sub_le {φ : ℝ → ℝ}
    {K₀ C₁ : ℝ} (hK₀ : 1 ≤ K₀) (hC₁ : 0 ≤ C₁) (hφ_cont : Continuous φ)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C₁ * |z₁ - z₂|)
    {N : ℕ} (hN : 1 ≤ N) (u : ℤ → ℝ) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    |lineSpatialPairing (spatialLinearInterp N u) φ -
        (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x| ≤
      2 * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hL_ge : K₀ * (N : ℝ) + 2 ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil (K₀ * (N : ℝ))]
  have hφ_negL : φ (((-(L : ℤ) : ℤ) : ℝ) / (N : ℝ)) = 0 := by
    refine hsupp _ ?_
    push_cast
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < L), abs_of_pos hN_pos]
    exact (le_div_iff₀ hN_pos).mpr (by linarith)
  have hφ_posL : φ (((L : ℤ) : ℝ) / (N : ℝ)) = 0 := by
    refine hsupp _ ?_
    push_cast
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < L), abs_of_pos hN_pos]
    exact (le_div_iff₀ hN_pos).mpr (by linarith)
  rw [lineSpatialPairing_eq_sum_latticeCells (spatialLinearInterp N u).continuous hφ_cont
    hK₀ hsupp hN]
  have hcell_eq : ∀ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
      (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          spatialLinearInterp N u y * φ y) =
        u x * (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          (1 - ((N : ℝ) * y - (x : ℝ))) * φ y) +
        u (x + 1) * (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          ((N : ℝ) * y - (x : ℝ)) * φ y) := fun x _ ↦ by
    have hle : (x : ℝ) / (N : ℝ) ≤ ((x + 1 : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have hae : ∀ᵐ y ∂volume.restrict
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))),
        spatialLinearInterp N u y * φ y =
          u x * ((1 - ((N : ℝ) * y - (x : ℝ))) * φ y) +
          u (x + 1) * (((N : ℝ) * y - (x : ℝ)) * φ y) := by
      have hne_end : volume ({((x + 1 : ℤ) : ℝ) / (N : ℝ)} : Set ℝ) = 0 :=
        Real.volume_singleton
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hne_end)] with y hy hy_ne
      have hy_lt : y < ((x + 1 : ℤ) : ℝ) / (N : ℝ) :=
        lt_of_le_of_ne hy.2 fun h ↦ hy_ne (by simpa using h)
      have hNy1 : (x : ℝ) < (N : ℝ) * y := (div_lt_iff₀' hN_pos).mp hy.1
      have hNy2 : (N : ℝ) * y < (x : ℝ) + 1 := by
        have := (lt_div_iff₀' hN_pos).mp hy_lt
        push_cast at this; linarith
      have hfl : ⌊(N : ℝ) * y⌋ = x := Int.floor_eq_iff.mpr ⟨hNy1.le, hNy2⟩
      have hfr : Int.fract ((N : ℝ) * y) = (N : ℝ) * y - (x : ℝ) := by
        rw [Int.fract, hfl]
      rw [spatialLinearInterp_apply_of_ne_zero (by omega), hfl, hfr]
      ring
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle, integral_congr_ae hae]
    have hi1 : IntegrableOn (fun y : ℝ ↦ (1 - ((N : ℝ) * y - (x : ℝ))) * φ y)
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))) :=
      ((by fun_prop : Continuous fun y ↦
        (1 - ((N : ℝ) * y - (x : ℝ))) * φ y).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
    have hi2 : IntegrableOn (fun y : ℝ ↦ ((N : ℝ) * y - (x : ℝ)) * φ y)
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))) :=
      ((by fun_prop : Continuous fun y ↦
        ((N : ℝ) * y - (x : ℝ)) * φ y).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_add (hi1.const_mul _) (hi2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hmain_sum :
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x =
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        (u x * ((2 * (N : ℝ))⁻¹ * φ ((x : ℝ) / (N : ℝ))) +
          u (x + 1) * ((2 * (N : ℝ))⁻¹ * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ)))) := by
    have hsplit1 : ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        u x * ((2 * (N : ℝ))⁻¹ * φ ((x : ℝ) / (N : ℝ))) =
        (2 * (N : ℝ))⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x := by
      have hbox : DiscreteHeat.latticeBox L =
          insert (L : ℤ) (Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)) := by
        ext x; simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem : (L : ℤ) ∉ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hbox, Finset.sum_insert hmem, hφ_posL, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hsplit2 : ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        u (x + 1) * ((2 * (N : ℝ))⁻¹ * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))) =
        (2 * (N : ℝ))⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) * u x := by
      have hbox : DiscreteHeat.latticeBox L =
          insert (-(L : ℤ)) (Finset.Icc (-(L : ℤ) + 1) (L : ℤ)) := by
        ext x; simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem : -(L : ℤ) ∉ Finset.Icc (-(L : ℤ) + 1) (L : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hbox, Finset.sum_insert hmem, hφ_negL, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr (by simp at hx; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun y hy ↦ ⟨y - 1, Finset.mem_Icc.mpr (by simp at hy; omega), by ring⟩)
        (fun x _ ↦ by ring)
    rw [Finset.sum_add_distrib, hsplit1, hsplit2]
    ring
  rw [Finset.sum_congr rfl hcell_eq, hmain_sum, ← Finset.sum_sub_distrib]
  have herr_cell : ∀ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
      |u x * (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          (1 - ((N : ℝ) * y - (x : ℝ))) * φ y) +
        u (x + 1) * (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          ((N : ℝ) * y - (x : ℝ)) * φ y) -
        (u x * ((2 * (N : ℝ))⁻¹ * φ ((x : ℝ) / (N : ℝ))) +
          u (x + 1) * ((2 * (N : ℝ))⁻¹ * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))))| ≤
        C₁ * ((N : ℝ) ^ 2)⁻¹ * (|u x| + |u (x + 1)|) := fun x _ ↦ by
    have hle : (x : ℝ) / (N : ℝ) ≤ ((x + 1 : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    obtain ⟨hw1, hw2⟩ := integral_linear_weights_cell hN x
    have hsub1 : |(∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
        (1 - ((N : ℝ) * y - (x : ℝ))) * φ y) -
        (2 * (N : ℝ))⁻¹ * φ ((x : ℝ) / (N : ℝ))| ≤ C₁ * ((N : ℝ) ^ 2)⁻¹ := by
      have hid : (2 * (N : ℝ))⁻¹ * φ ((x : ℝ) / (N : ℝ)) =
          ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
            (1 - ((N : ℝ) * y - (x : ℝ))) * φ ((x : ℝ) / (N : ℝ)) := by
        rw [intervalIntegral.integral_mul_const, hw1, mul_comm]
      rw [hid, ← intervalIntegral.integral_sub
        ((by fun_prop :
          Continuous fun y ↦ (1 - ((N : ℝ) * y - (x : ℝ))) * φ y).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y ↦
          (1 - ((N : ℝ) * y - (x : ℝ))) * φ ((x : ℝ) / (N : ℝ))).intervalIntegrable _ _),
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      have hpt : ∀ y ∈ Icc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          ‖(1 - ((N : ℝ) * y - (x : ℝ))) * φ y -
            (1 - ((N : ℝ) * y - (x : ℝ))) * φ ((x : ℝ) / (N : ℝ))‖ ≤
            (C₁ * (N : ℝ)⁻¹) * (1 - ((N : ℝ) * y - (x : ℝ))) := fun y hy ↦ by
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have hw_nn : 0 ≤ 1 - ((N : ℝ) * y - (x : ℝ)) := by
          have := (le_div_iff₀' hN_pos).mp hy.2; push_cast at this; linarith
        have hy_dist : |y - (x : ℝ) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
          have hy1 : (x : ℝ) / (N : ℝ) ≤ y := hy.1
          have hy2 : y ≤ (x : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
            have := hy.2; push_cast at this
            have hdiv : ((x : ℝ) + 1) / (N : ℝ) = (x : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
              ring
            linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hy1)]; linarith
        rw [abs_of_nonneg hw_nn]
        calc (1 - ((N : ℝ) * y - (x : ℝ))) * |φ y - φ ((x : ℝ) / (N : ℝ))|
            ≤ (1 - ((N : ℝ) * y - (x : ℝ))) * (C₁ * |y - (x : ℝ) / (N : ℝ)|) :=
              mul_le_mul_of_nonneg_left (hφ_lip _ _) hw_nn
          _ ≤ (1 - ((N : ℝ) * y - (x : ℝ))) * (C₁ * (N : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_dist hC₁) hw_nn
          _ = _ := by ring
      calc ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
            ‖(1 - ((N : ℝ) * y - (x : ℝ))) * φ y -
              (1 - ((N : ℝ) * y - (x : ℝ))) * φ ((x : ℝ) / (N : ℝ))‖
          ≤ ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
              (C₁ * (N : ℝ)⁻¹) * (1 - ((N : ℝ) * y - (x : ℝ))) :=
            intervalIntegral.integral_mono_on hle
              ((by fun_prop : Continuous _).norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) hpt
        _ = (C₁ * (N : ℝ)⁻¹) * (2 * (N : ℝ))⁻¹ := by
            rw [intervalIntegral.integral_const_mul, hw1]
        _ ≤ C₁ * ((N : ℝ) ^ 2)⁻¹ := by
            have hdiv : (C₁ * (N : ℝ)⁻¹) * (2 * (N : ℝ))⁻¹ =
                (C₁ * ((N : ℝ) ^ 2)⁻¹) / 2 := by
              ring
            rw [hdiv]
            linarith [show 0 ≤ C₁ * ((N : ℝ) ^ 2)⁻¹ by positivity]
    have hsub2 : |(∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
        ((N : ℝ) * y - (x : ℝ)) * φ y) -
        (2 * (N : ℝ))⁻¹ * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))| ≤
        C₁ * ((N : ℝ) ^ 2)⁻¹ := by
      have hid : (2 * (N : ℝ))⁻¹ * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ)) =
          ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
            ((N : ℝ) * y - (x : ℝ)) * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ)) := by
        rw [intervalIntegral.integral_mul_const, hw2, mul_comm]
      rw [hid, ← intervalIntegral.integral_sub
        ((by fun_prop :
          Continuous fun y ↦ ((N : ℝ) * y - (x : ℝ)) * φ y).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y ↦
          ((N : ℝ) * y - (x : ℝ)) *
            φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))).intervalIntegrable _ _),
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      have hpt : ∀ y ∈ Icc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          ‖((N : ℝ) * y - (x : ℝ)) * φ y -
            ((N : ℝ) * y - (x : ℝ)) * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))‖ ≤
            (C₁ * (N : ℝ)⁻¹) * ((N : ℝ) * y - (x : ℝ)) := fun y hy ↦ by
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have hw_nn : 0 ≤ (N : ℝ) * y - (x : ℝ) := by
          have := (div_le_iff₀' hN_pos).mp hy.1; linarith
        have hy_dist : |y - ((x + 1 : ℤ) : ℝ) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
          have hy1 : ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (N : ℝ)⁻¹ ≤ y := by
            push_cast; have := hy.1
            have hdiv : ((x : ℝ) + 1) / (N : ℝ) - (N : ℝ)⁻¹ = (x : ℝ) / (N : ℝ) := by
              ring
            linarith
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith
        rw [abs_of_nonneg hw_nn]
        calc ((N : ℝ) * y - (x : ℝ)) * |φ y - φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))|
            ≤ ((N : ℝ) * y - (x : ℝ)) * (C₁ * |y - ((x + 1 : ℤ) : ℝ) / (N : ℝ)|) :=
              mul_le_mul_of_nonneg_left (hφ_lip _ _) hw_nn
          _ ≤ ((N : ℝ) * y - (x : ℝ)) * (C₁ * (N : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_dist hC₁) hw_nn
          _ = _ := by ring
      calc ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
            ‖((N : ℝ) * y - (x : ℝ)) * φ y -
              ((N : ℝ) * y - (x : ℝ)) * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))‖
          ≤ ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
              (C₁ * (N : ℝ)⁻¹) * ((N : ℝ) * y - (x : ℝ)) :=
            intervalIntegral.integral_mono_on hle
              ((by fun_prop : Continuous _).norm.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) hpt
        _ = (C₁ * (N : ℝ)⁻¹) * (2 * (N : ℝ))⁻¹ := by
            rw [intervalIntegral.integral_const_mul, hw2]
        _ ≤ C₁ * ((N : ℝ) ^ 2)⁻¹ := by
            have hdiv : (C₁ * (N : ℝ)⁻¹) * (2 * (N : ℝ))⁻¹ =
                (C₁ * ((N : ℝ) ^ 2)⁻¹) / 2 := by
              ring
            rw [hdiv]
            linarith [show 0 ≤ C₁ * ((N : ℝ) ^ 2)⁻¹ by positivity]
    have hsplit_eq : u x * (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          (1 - ((N : ℝ) * y - (x : ℝ))) * φ y) +
        u (x + 1) * (∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          ((N : ℝ) * y - (x : ℝ)) * φ y) -
        (u x * ((2 * (N : ℝ))⁻¹ * φ ((x : ℝ) / (N : ℝ))) +
          u (x + 1) * ((2 * (N : ℝ))⁻¹ * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ)))) =
        u x * ((∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
            (1 - ((N : ℝ) * y - (x : ℝ))) * φ y) -
            (2 * (N : ℝ))⁻¹ * φ ((x : ℝ) / (N : ℝ))) +
        u (x + 1) * ((∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          ((N : ℝ) * y - (x : ℝ)) * φ y) -
          (2 * (N : ℝ))⁻¹ * φ (((x + 1 : ℤ) : ℝ) / (N : ℝ))) := by ring
    rw [hsplit_eq]
    calc |u x * _ + u (x + 1) * _|
        ≤ |u x * _| + |u (x + 1) * _| := abs_add_le _ _
      _ = |u x| * |_| + |u (x + 1)| * |_| := by rw [abs_mul, abs_mul]
      _ ≤ |u x| * (C₁ * ((N : ℝ) ^ 2)⁻¹) + |u (x + 1)| * (C₁ * ((N : ℝ) ^ 2)⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left hsub1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hsub2 (abs_nonneg _))
      _ = C₁ * ((N : ℝ) ^ 2)⁻¹ * (|u x| + |u (x + 1)|) := by ring
  have hsub_box : Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) ⊆ DiscreteHeat.latticeBox L := by
    intro x hx; simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx ⊢; omega
  calc |∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), (_ - _)|
      ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
          C₁ * ((N : ℝ) ^ 2)⁻¹ * (|u x| + |u (x + 1)|) := Finset.sum_le_sum herr_cell
    _ = C₁ * ((N : ℝ) ^ 2)⁻¹ *
          ((∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), |u x|) +
            ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), |u (x + 1)|) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ C₁ * ((N : ℝ) ^ 2)⁻¹ *
          ((∑ x ∈ DiscreteHeat.latticeBox L, |u x|) +
            ∑ x ∈ DiscreteHeat.latticeBox L, |u x|) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_box (fun x _ _ ↦ abs_nonneg (u x))) ?_)
            (by positivity)
          have heq : ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), |u (x + 1)| =
              ∑ y ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), |u y| :=
            Finset.sum_bij (fun x _ ↦ x + 1)
              (fun x hx ↦ Finset.mem_Icc.mpr (by simp at hx; omega))
              (fun _ _ _ _ h ↦ by omega)
              (fun y hy ↦ ⟨y - 1, Finset.mem_Icc.mpr (by simp at hy; omega), by ring⟩)
              (fun _ _ ↦ rfl)
          rw [heq]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ abs_nonneg (u x))
          intro x hx; simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx ⊢; omega
    _ = 2 * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by ring

/-- Deterministic comparison between the quadratic pairing
`⟨(I_N u)^2, φ^2⟩` and the discrete rescaled sum `N⁻¹ ∑ φ(x/N)^2 u(x)^2`. -/
lemma abs_lineSpatialPairing_spatialLinearInterp_sq_sub_le {φ : ℝ → ℝ}
    {K₀ C₀ C₁ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ_cont : Continuous φ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_bd : ∀ z, |φ z| ≤ C₀)
    (hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C₁ * |z₁ - z₂|)
    {N : ℕ} (hN : 1 ≤ N) (u : ℤ → ℝ) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    |lineSpatialPairing (fun y ↦ spatialLinearInterp N u y ^ 2) (fun y ↦ φ y ^ 2) -
        (N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) ^ 2 * u x ^ 2| ≤
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
          |u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|) +
        2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, u x ^ 2 := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hL_ge : K₀ * (N : ℝ) + 2 ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil (K₀ * (N : ℝ))]
  have hφ_posL : φ (((L : ℤ) : ℝ) / (N : ℝ)) = 0 := by
    refine hsupp _ ?_
    push_cast
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < L), abs_of_pos hN_pos]
    exact (le_div_iff₀ hN_pos).mpr (by linarith)
  have hcells := lineSpatialPairing_eq_sum_latticeCells
    (f := fun y ↦ spatialLinearInterp N u y ^ 2) (φ := fun y ↦ φ y ^ 2)
    ((spatialLinearInterp N u).continuous.pow 2) (hφ_cont.pow 2) hK₀
    (fun z hz ↦ by rw [hsupp z hz, zero_pow two_ne_zero]) hN
  rw [hcells]
  have hmain_sum :
      (N : ℝ)⁻¹ *
          ∑ x ∈ DiscreteHeat.latticeBox L, φ ((x : ℝ) / (N : ℝ)) ^ 2 * u x ^ 2 =
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        (N : ℝ)⁻¹ * (u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2) := by
    have hbox : DiscreteHeat.latticeBox L =
        insert (L : ℤ) (Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)) := by
      ext x; simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : (L : ℤ) ∉ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hbox, Finset.sum_insert hmem, hφ_posL, zero_pow two_ne_zero, zero_mul, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hmain_sum, ← Finset.sum_sub_distrib]
  have herr_cell : ∀ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
      |(∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          spatialLinearInterp N u y ^ 2 * φ y ^ 2) -
        (N : ℝ)⁻¹ * (u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2)| ≤
        C₀ ^ 2 * (N : ℝ)⁻¹ * (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) +
          2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ * u x ^ 2 := fun x _ ↦ by
    have hle : (x : ℝ) / (N : ℝ) ≤ ((x + 1 : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have hid : (N : ℝ)⁻¹ * (u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2) =
        ∫ _ in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (x : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
        push_cast; ring
      rw [hdiff]
    have hi_sq : IntervalIntegrable (fun y : ℝ ↦ spatialLinearInterp N u y ^ 2 * φ y ^ 2)
        volume ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)) :=
      ((by fun_prop :
        Continuous fun y : ℝ ↦ spatialLinearInterp N u y ^ 2 * φ y ^ 2).intervalIntegrable
        ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)))
    rw [hid, ← intervalIntegral.integral_sub hi_sq intervalIntegrable_const, ← Real.norm_eq_abs]
    have hae : ∀ᵐ y ∂volume.restrict
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))),
        |spatialLinearInterp N u y ^ 2 * φ y ^ 2 - u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2| ≤
          C₀ ^ 2 * (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) +
            2 * C₀ * C₁ * (N : ℝ)⁻¹ * u x ^ 2 := by
      have hne_end : volume ({((x + 1 : ℤ) : ℝ) / (N : ℝ)} : Set ℝ) = 0 :=
        Real.volume_singleton
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hne_end)] with y hy hy_ne
      have hy_lt : y < ((x + 1 : ℤ) : ℝ) / (N : ℝ) :=
        lt_of_le_of_ne hy.2 fun h ↦ hy_ne (by simpa using h)
      have hNy1 : (x : ℝ) < (N : ℝ) * y := (div_lt_iff₀' hN_pos).mp hy.1
      have hNy2 : (N : ℝ) * y < (x : ℝ) + 1 := by
        have := (lt_div_iff₀' hN_pos).mp hy_lt; push_cast at this; linarith
      have hfl : ⌊(N : ℝ) * y⌋ = x := Int.floor_eq_iff.mpr ⟨hNy1.le, hNy2⟩
      have hfr : Int.fract ((N : ℝ) * y) = (N : ℝ) * y - (x : ℝ) := by rw [Int.fract, hfl]
      set θ : ℝ := (N : ℝ) * y - (x : ℝ)
      have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
      have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
      have hI : spatialLinearInterp N u y = u x + θ * (u (x + 1) - u x) := by
        rw [spatialLinearInterp_apply_of_ne_zero (by omega), hfl, hfr]
        ring
      have hIu_sub : |spatialLinearInterp N u y - u x| ≤ |u (x + 1) - u x| := by
        rw [hI, add_sub_cancel_left, abs_mul, abs_of_nonneg hθ0]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ1
      have hIu_add : |spatialLinearInterp N u y + u x| ≤ 2 * |u x| + |u (x + 1)| := by
        rw [hI]
        calc |u x + θ * (u (x + 1) - u x) + u x|
            = |(2 - θ) * u x + θ * u (x + 1)| := by ring_nf
          _ ≤ |(2 - θ) * u x| + |θ * u (x + 1)| := abs_add_le _ _
          _ = (2 - θ) * |u x| + θ * |u (x + 1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
          _ ≤ 2 * |u x| + 1 * |u (x + 1)| :=
              add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _))
          _ = 2 * |u x| + |u (x + 1)| := by ring
      have hsq_u : |spatialLinearInterp N u y ^ 2 - u x ^ 2| ≤
          |u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|) := by
        rw [show spatialLinearInterp N u y ^ 2 - u x ^ 2 =
            (spatialLinearInterp N u y - u x) * (spatialLinearInterp N u y + u x) by ring, abs_mul]
        exact mul_le_mul hIu_sub hIu_add (abs_nonneg _) (abs_nonneg _)
      have hy_dist : |y - (x : ℝ) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
        have hy1 : (x : ℝ) / (N : ℝ) ≤ y := hy.1.le
        have hy2 : y ≤ (x : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
          have := hy_lt.le; push_cast at this
          have hdiv : ((x : ℝ) + 1) / (N : ℝ) = (x : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
            ring
          linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hy1)]; linarith
      have hsq_φ : |φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2| ≤
          2 * C₀ * C₁ * (N : ℝ)⁻¹ := by
        rw [show φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2 =
            (φ y - φ ((x : ℝ) / (N : ℝ))) *
              (φ y + φ ((x : ℝ) / (N : ℝ))) by ring, abs_mul]
        have h1 : |φ y - φ ((x : ℝ) / (N : ℝ))| ≤ C₁ * (N : ℝ)⁻¹ :=
          (hφ_lip _ _).trans (mul_le_mul_of_nonneg_left hy_dist hC₁)
        have h2 : |φ y + φ ((x : ℝ) / (N : ℝ))| ≤ 2 * C₀ :=
          (abs_add_le _ _).trans (by linarith [hφ_bd y, hφ_bd ((x : ℝ) / (N : ℝ))])
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htri :
          |spatialLinearInterp N u y ^ 2 * φ y ^ 2 - u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2| ≤
          |spatialLinearInterp N u y ^ 2 - u x ^ 2| * φ y ^ 2 +
            u x ^ 2 * |φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2| := by
        have hid2 :
            spatialLinearInterp N u y ^ 2 * φ y ^ 2 - u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2 =
            (spatialLinearInterp N u y ^ 2 - u x ^ 2) * φ y ^ 2 +
              u x ^ 2 * (φ y ^ 2 - φ ((x : ℝ) / (N : ℝ)) ^ 2) := by ring
        rw [hid2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (φ y)), abs_of_nonneg (sq_nonneg (u x))]
      have hφ_sq_bd : φ y ^ 2 ≤ C₀ ^ 2 := by
        rw [← sq_abs (φ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y) 2
      calc |spatialLinearInterp N u y ^ 2 * φ y ^ 2 - u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2|
          ≤ |spatialLinearInterp N u y ^ 2 - u x ^ 2| * C₀ ^ 2 +
              u x ^ 2 * (2 * C₀ * C₁ * (N : ℝ)⁻¹) :=
            htri.trans (add_le_add (mul_le_mul_of_nonneg_left hφ_sq_bd (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hsq_φ (sq_nonneg _)))
        _ ≤ (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) * C₀ ^ 2 +
              u x ^ 2 * (2 * C₀ * C₁ * (N : ℝ)⁻¹) :=
            add_le_add (mul_le_mul_of_nonneg_right hsq_u (sq_nonneg C₀)) le_rfl
        _ = C₀ ^ 2 * (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) +
              2 * C₀ * C₁ * (N : ℝ)⁻¹ * u x ^ 2 := by ring
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    rw [intervalIntegral.integral_of_le hle]
    have hi_lhs : IntegrableOn (fun y ↦
        ‖spatialLinearInterp N u y ^ 2 * φ y ^ 2 - u x ^ 2 * φ ((x : ℝ) / (N : ℝ)) ^ 2‖)
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))) :=
      (((spatialLinearInterp N u).continuous.pow 2).mul (hφ_cont.pow 2) |>.sub
        continuous_const).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (setIntegral_mono_ae_restrict hi_lhs
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae).trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
    have hdiff : ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (x : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
      push_cast; ring
    rw [hdiff]
    exact le_of_eq (by ring)
  have hsub_box : Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1) ⊆ DiscreteHeat.latticeBox L := by
    intro x hx; simp only [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx ⊢; omega
  calc |∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), (_ - _)|
      ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
          (C₀ ^ 2 * (N : ℝ)⁻¹ * (|u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|)) +
            2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ * u x ^ 2) := Finset.sum_le_sum herr_cell
    _ = C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
            |u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|) +
          2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ *
            ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), u x ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
            |u (x + 1) - u x| * (2 * |u x| + |u (x + 1)|) +
          2 * C₀ * C₁ * ((N : ℝ) ^ 2)⁻¹ *
            ∑ x ∈ DiscreteHeat.latticeBox L, u x ^ 2 := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_box (fun x _ _ ↦ sq_nonneg (u x))

/-- Deterministic comparison between `⟨I_N u, φ''⟩` and the rescaled discrete Laplacian sum
`N⁻¹ ∑ (N^2 Δ_disc(φ(·/N)))(x) u(x)` for `ContDiff ℝ ∞ φ` with compact support. -/
lemma abs_lineSpatialPairing_deriv2_sub_discreteLaplacian_le {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ (K₀ C₃ : ℝ), 1 ≤ K₀ ∧ 0 ≤ C₃ ∧
      (∀ z : ℝ, K₀ ≤ |z| → φ z = 0 ∧ deriv (deriv φ) z = 0) ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ u : ℤ → ℝ,
        let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
        |lineSpatialPairing (spatialLinearInterp N u) (deriv (deriv φ)) -
            (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
              ((N : ℝ) ^ 2 *
                DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
                u x| ≤
          3 * C₃ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by
  obtain ⟨K₀, _, _, C₂, C₃, hK₀, _, _, _, hC₃, hout, hda, _, _, h2lip⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  refine ⟨K₀, C₃, hK₀, hC₃,
    fun z hz ↦ ⟨(hout z hz).1, (hout z hz).2.2.1⟩, fun {N} hN u ↦ ?_⟩
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  have hlin := abs_lineSpatialPairing_spatialLinearInterp_sub_le hK₀ hC₃ h2.continuous
    (fun z hz ↦ (hout z hz).2.2.1) h2lip hN u
  have hlap : ∀ x : ℤ,
      |(N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x -
        deriv (deriv φ) ((x : ℝ) / (N : ℝ))| ≤ C₃ * (N : ℝ)⁻¹ := fun x ↦ by
    have hsd := abs_second_diff_sub_deriv2_le (inv_pos.mpr hN_pos) hC₃
      (fun z ↦ (hda z).1) (fun z ↦ (hda z).2.1) h2lip ((x : ℝ) / (N : ℝ))
    have h_eq :
        (N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x -
          deriv (deriv φ) ((x : ℝ) / (N : ℝ)) =
        (N : ℝ) ^ 2 * (φ ((x : ℝ) / (N : ℝ) + (N : ℝ)⁻¹) +
          φ ((x : ℝ) / (N : ℝ) - (N : ℝ)⁻¹) - 2 * φ ((x : ℝ) / (N : ℝ)) -
          ((N : ℝ)⁻¹) ^ 2 * deriv (deriv φ) ((x : ℝ) / (N : ℝ))) := by
      rw [DiscreteHeat.discreteLaplacian_def]
      have ha : ((x + 1 : ℤ) : ℝ) / (N : ℝ) = (x : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
        push_cast; ring
      have hb : ((x - 1 : ℤ) : ℝ) / (N : ℝ) = (x : ℝ) / (N : ℝ) - (N : ℝ)⁻¹ := by
        push_cast; ring
      rw [ha, hb]; field_simp [hN_ne]
    rw [h_eq, abs_mul, abs_of_pos (sq_pos_of_pos hN_pos)]
    calc (N : ℝ) ^ 2 * |_| ≤ (N : ℝ) ^ 2 * (C₃ * ((N : ℝ)⁻¹) ^ 3) := by gcongr
      _ = C₃ * (N : ℝ)⁻¹ := by field_simp [hN_ne]
  have hdiff_sum : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        deriv (deriv φ) ((x : ℝ) / (N : ℝ)) * u x -
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
          u x| ≤
      C₃ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ * |∑ x ∈ DiscreteHeat.latticeBox L, _|
        ≤ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            |deriv (deriv φ) ((x : ℝ) / (N : ℝ)) * u x -
              ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian
                (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) * u x| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            (C₃ * (N : ℝ)⁻¹ * |u x|) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ ↦ ?_) (inv_nonneg.mpr hN_pos.le)
          rw [← sub_mul, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hlap x) (abs_nonneg _)
      _ = C₃ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by
          rw [← Finset.mul_sum]; ring
  calc |lineSpatialPairing (spatialLinearInterp N u) (deriv (deriv φ)) -
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian
              (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) * u x|
      ≤ |lineSpatialPairing (spatialLinearInterp N u) (deriv (deriv φ)) -
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            deriv (deriv φ) ((x : ℝ) / (N : ℝ)) * u x| +
        |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            deriv (deriv φ) ((x : ℝ) / (N : ℝ)) * u x -
          (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            ((N : ℝ) ^ 2 * DiscreteHeat.discreteLaplacian
              (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) * u x| := abs_sub_le _ _ _
    _ ≤ 2 * C₃ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| +
          C₃ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| :=
        add_le_add hlin hdiff_sum
    _ = 3 * C₃ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by ring

end InterpPairingBridge

end ProbabilityTheory.MicroscopicLimit
