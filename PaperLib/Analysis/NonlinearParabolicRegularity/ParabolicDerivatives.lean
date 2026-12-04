module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Parabolic Directional Derivatives and Leibniz Rules

Provides the gradient time-Hölder bound from `C^{2,α}` estimates, the directional space-time
derivative calculus (`qbPDeriv`), Schwarz permutation symmetry, `iteratedFDeriv` norm bounds,
hyperplane vanishing for tangential/time derivatives, and Leibniz product expansions:
* `grad_time_holder_of_c2alpha`: time `((1+α)/2)`-Hölder bound on `∇u` from `C^{2,α}` bounds.
* `dirVec`, `parDeriv1`, `qbPDeriv`, `qbPWeight`, `normCount`: space-time derivative calculus.
* `norm_iteratedFDeriv_le_of_parDeriv_bound`: controls `‖iteratedFDeriv ℝ m (uncurry u) z‖`.
* `leibnizSplits`, `leibnizRem`, `parDeriv_mul_eq`, `parDeriv_mul_rem`: Leibniz expansion.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

variable {n : ℕ}

/-! ### Gradient time-Hölder regularity from `C^{2,α}` bounds -/

section GradTimeHolder

private lemma hasDerivAt_eval_line {x v w : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hg : HasFDerivAt g Dg (x + s • w)) :
    HasDerivAt (fun τ : ℝ ↦ g (x + τ • w) v) (Dg w v) s := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x + s • w) hg
  exact hcomp.comp_hasDerivAt s hline

/-- **Time `((1+α)/2)`-Hölder bound for spatial gradients** deduced from `C^{2,α}` bounds via
double spatial/time mean-value interpolation along rays inside a half-space or full-space cone
`K`. -/
theorem grad_time_holder_of_c2alpha {K S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {t_lo t_hi t₁ t₂ δ α B : ℝ}
    (hK_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ K ∨ -v ∈ K)
    (hδ : 0 < δ) (hα₀ : 0 ≤ α) (hB : 0 ≤ B)
    (ht₁ : t₁ ∈ Icc t_lo t_hi) (ht₂ : t₂ ∈ Icc t_lo t_hi)
    (hray : ∀ v ∈ K, ‖v‖ ≤ 1 → ∀ s ∈ Icc (0 : ℝ) δ, x + s • v ∈ S)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ y ∈ S, ∀ t ∈ Icc t_lo t_hi, ContDiffAt ℝ 3 (uncurry u) (y, t))
    (hDu_bd₁ : ‖fderiv ℝ (fun y ↦ u y t₁) x‖ ≤ B)
    (hDu_bd₂ : ‖fderiv ℝ (fun y ↦ u y t₂) x‖ ≤ B)
    (hD2_h : ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ u z t₁)) y -
        fderiv ℝ (fderiv ℝ (fun z ↦ u z t₂)) y‖ ≤
        B * parabolicDist (y, t₁) (y, t₂) ^ α)
    (hdt_h : ∀ y ∈ S, ∀ t ∈ Icc t_lo t_hi,
      |deriv (u y) t - deriv (u x) t| ≤ B * parabolicDist (y, t) (x, t) ^ α) :
    ‖fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x‖ ≤
      (2 + 2 / δ ^ (1 + α)) * B * |t₁ - t₂| ^ ((1 + α) / 2) := by
  let C_est := (2 + 2 / δ ^ (1 + α)) * B * |t₁ - t₂| ^ ((1 + α) / 2)
  have hC_nn : 0 ≤ C_est := by dsimp only [C_est]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun v ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  suffices hdir : ∀ w ∈ K, ‖w‖ ≤ 1 →
      |(fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x) w| ≤ C_est by
    let u_vec : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hnu : ‖u_vec‖ = 1 := by
      dsimp only [u_vec]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv_pos.le)]
      exact inv_mul_cancel₀ hnv_pos.ne'
    have huv : |(fderiv ℝ (fun y ↦ u y t₁) x -
        fderiv ℝ (fun y ↦ u y t₂) x) u_vec| ≤ C_est := by
      rcases hK_half u_vec with hmem | hmem
      · exact hdir u_vec hmem hnu.le
      · have := hdir (-u_vec) hmem (by rw [norm_neg]; exact hnu.le)
        rwa [map_neg, abs_neg] at this
    have heq : (fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x) v =
        ‖v‖ * (fderiv ℝ (fun y ↦ u y t₁) x -
          fderiv ℝ (fun y ↦ u y t₂) x) u_vec := by
      dsimp only [u_vec]
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnv_pos.ne', one_mul]
    rw [heq, abs_mul, abs_of_nonneg hnv_pos.le, mul_comm C_est ‖v‖]
    exact mul_le_mul_of_nonneg_left huv hnv_pos.le
  intro w hwK hw
  let L := Real.sqrt |t₁ - t₂|
  have hL_pow : L ^ (1 + α) = |t₁ - t₂| ^ ((1 + α) / 2) := by
    dsimp only [L]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
  by_cases hL0 : L = 0
  · have ht_eq : t₁ = t₂ :=
      sub_eq_zero.mp (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp hL0))
    subst ht_eq; simp [hC_nn]
  have hL_pos : 0 < L := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hL0)
  by_cases hfar : δ ≤ L
  · have hpow : δ ^ (1 + α) ≤ |t₁ - t₂| ^ ((1 + α) / 2) := by
      rw [← hL_pow]; exact Real.rpow_le_rpow hδ.le hfar (by linarith)
    have h1 :
        |(fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x) w| ≤ 2 * B := by
      calc _ ≤ ‖fderiv ℝ (fun y ↦ u y t₁) x -
              fderiv ℝ (fun y ↦ u y t₂) x‖ * ‖w‖ := by
            simpa only [Real.norm_eq_abs] using
              ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x) w
        _ ≤ (B + B) * 1 := mul_le_mul ((norm_sub_le _ _).trans (add_le_add hDu_bd₁ hDu_bd₂))
            hw (norm_nonneg w) (by linarith)
        _ = 2 * B := by ring
    have hδp : 0 < δ ^ (1 + α) := Real.rpow_pos_of_pos hδ _
    have h2 : 2 * B ≤ (2 / δ ^ (1 + α)) * B * |t₁ - t₂| ^ ((1 + α) / 2) := by
      calc 2 * B = (2 / δ ^ (1 + α)) * B * δ ^ (1 + α) := by field_simp [hδp.ne']
        _ ≤ (2 / δ ^ (1 + α)) * B * |t₁ - t₂| ^ ((1 + α) / 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : 0 ≤ 2 * B * |t₁ - t₂| ^ ((1 + α) / 2) := by positivity
    dsimp only [C_est]; linarith
  push Not at hfar
  let g : ℝ → ℝ := fun s ↦ u (x + s • w) t₁ - u (x + s • w) t₂
  let g' : ℝ → ℝ := fun s ↦
    fderiv ℝ (fun y ↦ u y t₁) (x + s • w) w -
      fderiv ℝ (fun y ↦ u y t₂) (x + s • w) w
  have hg_d : ∀ s ∈ Icc (0 : ℝ) L, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hmem : x + s • w ∈ S := hray w hwK hw s ⟨hs.1, hs.2.trans hfar.le⟩
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := ((contDiffAt_space_of_uncurry (hu_cd _ hmem t₁ ht₁)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt s hline
    have h2 := ((contDiffAt_space_of_uncurry (hu_cd _ hmem t₂ ht₂)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt s hline
    exact h1.sub h2
  have hg'_d : ∀ s ∈ Icc (0 : ℝ) L, HasDerivAt g'
      (fderiv ℝ (fderiv ℝ (fun y ↦ u y t₁)) (x + s • w) w w -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y t₂)) (x + s • w) w w) s := fun s hs ↦ by
    have hmem : x + s • w ∈ S := hray w hwK hw s ⟨hs.1, hs.2.trans hfar.le⟩
    have hfd1 := (((contDiffAt_space_of_uncurry (hu_cd _ hmem t₁ ht₁)).fderiv_right (m := 2)
      (by decide)).differentiableAt (by decide)).hasFDerivAt
    have hfd2 := (((contDiffAt_space_of_uncurry (hu_cd _ hmem t₂ ht₂)).fderiv_right (m := 2)
      (by decide)).differentiableAt (by decide)).hasFDerivAt
    exact (hasDerivAt_eval_line hfd1).sub (hasDerivAt_eval_line hfd2)
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := exists_hasDerivAt_eq_slope g g' hL_pos
    (fun s hs ↦ (hg_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg_d s (Ioo_subset_Icc_self hs))
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := exists_hasDerivAt_eq_slope g'
    (fun s ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u y t₁)) (x + s • w) w w -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y t₂)) (x + s • w) w w)
    hs₁.1
    (fun s hs ↦ (hg'_d s ⟨hs.1, hs.2.trans hs₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg'_d s ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩)
  have hdiff_g' : |g' s₁ - g' 0| ≤ B * L ^ (1 + α) := by
    have hmem : x + s₂ • w ∈ S :=
      hray w hwK hw s₂ ⟨hs₂.1.le, (hs₂.2.trans hs₁.2).le.trans hfar.le⟩
    have heq : g' s₁ - g' 0 =
        s₁ * (fderiv ℝ (fderiv ℝ (fun y ↦ u y t₁)) (x + s₂ • w) w w -
          fderiv ℝ (fderiv ℝ (fun y ↦ u y t₂)) (x + s₂ • w) w w) := by
      rw [hs₂_eq, sub_zero]; field_simp [hs₁.1.ne']
    rw [heq, abs_mul, abs_of_nonneg hs₁.1.le]
    let D := fderiv ℝ (fderiv ℝ (fun y ↦ u y t₁)) (x + s₂ • w) -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y t₂)) (x + s₂ • w)
    have hD_ev : |D w w| ≤ ‖D‖ := by
      have h1 : |D w w| ≤ ‖D w‖ * ‖w‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (D w) w
      have h2 : ‖D w‖ ≤ ‖D‖ * ‖w‖ := ContinuousLinearMap.le_opNorm D w
      have h3 : ‖D w‖ * ‖w‖ ≤ ‖D‖ * 1 * 1 :=
        mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) hw (norm_nonneg w)
          (by positivity)
      linarith
    have hpd : parabolicDist (x + s₂ • w, t₁) (x + s₂ • w, t₂) = L := by
      rw [parabolicDist_def, sub_self, norm_zero, zero_add]
    have hD_bd : |D w w| ≤ B * L ^ α := by
      rw [← hpd]; exact hD_ev.trans (hD2_h _ hmem)
    calc s₁ * |D w w| ≤ L * (B * L ^ α) := mul_le_mul hs₁.2.le hD_bd (abs_nonneg _) hL_pos.le
      _ = B * (L * L ^ α) := by ring
      _ = B * L ^ (1 + α) := by rw [Real.rpow_add hL_pos, Real.rpow_one]
  have ht_ne : t₁ ≠ t₂ := fun heq ↦
    hL0 (by dsimp only [L]; rw [heq, sub_self, abs_zero, Real.sqrt_zero])
  let t_a := min t₁ t₂
  let t_b := max t₁ t₂
  have htab : t_a < t_b := lt_of_le_of_ne min_le_max fun h ↦ ht_ne (by
    dsimp only [t_a, t_b] at h
    have h1 := min_le_left t₁ t₂; have h2 := min_le_right t₁ t₂
    have h3 := le_max_left t₁ t₂; have h4 := le_max_right t₁ t₂
    linarith)
  have htab_sub : Icc t_a t_b ⊆ Icc t_lo t_hi := fun τ hτ ↦
    ⟨(le_min ht₁.1 ht₂.1).trans hτ.1, hτ.2.trans (max_le ht₁.2 ht₂.2)⟩
  have hmem_L : x + L • w ∈ S := hray w hwK hw L ⟨hL_pos.le, hfar.le⟩
  have hmem_0 : x ∈ S := by simpa using hray w hwK hw 0 ⟨le_rfl, hδ.le⟩
  let h_t : ℝ → ℝ := fun τ ↦ u (x + L • w) τ - u x τ
  have hht_d : ∀ τ ∈ Icc t_a t_b,
      HasDerivAt h_t (deriv (u (x + L • w)) τ - deriv (u x) τ) τ := fun τ hτ ↦
    ((contDiffAt_time_of_uncurry (hu_cd _ hmem_L τ (htab_sub hτ))).differentiableAt
      (by decide)).hasDerivAt.sub
    ((contDiffAt_time_of_uncurry (hu_cd _ hmem_0 τ (htab_sub hτ))).differentiableAt
      (by decide)).hasDerivAt
  obtain ⟨τ, hτ, hτ_eq⟩ := exists_hasDerivAt_eq_slope h_t
    (fun τ ↦ deriv (u (x + L • w)) τ - deriv (u x) τ) htab
    (fun τ hτ ↦ (hht_d τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hht_d τ (Ioo_subset_Icc_self hτ))
  have hgs₁_bd : |g' s₁| ≤ B * L ^ (1 + α) := by
    have hdiff_ab : |h_t t_b - h_t t_a| = |g L - g 0| := by
      dsimp only [h_t, g, t_a, t_b]; rw [zero_smul, add_zero]
      rcases le_total t₁ t₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_sub_comm]; congr 1; ring
      · rw [min_eq_right hle, max_eq_left hle]; congr 1; ring
    have htb_sub_ta : t_b - t_a = L ^ 2 := by
      dsimp only [t_a, t_b, L]
      rw [Real.sq_sqrt (abs_nonneg _)]
      rcases le_total t₁ t₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hg_diff : |g L - g 0| = L ^ 2 * |deriv (u (x + L • w)) τ - deriv (u x) τ| := by
      rw [← hdiff_ab]
      have h1 : h_t t_b - h_t t_a =
          (t_b - t_a) * (deriv (u (x + L • w)) τ - deriv (u x) τ) := by
        rw [hτ_eq]; field_simp [(sub_pos.mpr htab).ne']
      rw [h1, htb_sub_ta, abs_mul, abs_of_nonneg (sq_nonneg L)]
    have hpd_L : parabolicDist (x + L • w, τ) (x, τ) ≤ L := by
      rw [parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hL_pos.le]
      exact mul_le_of_le_one_right hL_pos.le hw
    have hdt_τ : |deriv (u (x + L • w)) τ - deriv (u x) τ| ≤ B * L ^ α :=
      (hdt_h _ hmem_L τ (htab_sub (Ioo_subset_Icc_self hτ))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hpd_L hα₀) hB)
    rw [hs₁_eq, sub_zero, abs_div, abs_of_nonneg hL_pos.le, hg_diff]
    have hsq : L ^ 2 * |deriv (u (x + L • w)) τ - deriv (u x) τ| / L =
        L * |deriv (u (x + L • w)) τ - deriv (u x) τ| := by field_simp [hL_pos.ne']
    rw [hsq]
    calc L * |deriv (u (x + L • w)) τ - deriv (u x) τ| ≤ L * (B * L ^ α) :=
          mul_le_mul_of_nonneg_left hdt_τ hL_pos.le
      _ = B * (L * L ^ α) := by ring
      _ = B * L ^ (1 + α) := by rw [Real.rpow_add hL_pos, Real.rpow_one]
  have hg0_eq :
      |(fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x) w| = |g' 0| := by
    dsimp only [g']; rw [zero_smul, add_zero]; rfl
  rw [hg0_eq]
  have htri : |g' 0| ≤ |g' s₁ - g' 0| + |g' s₁| := by
    have := abs_sub_le (g' 0) (g' s₁) 0
    rw [sub_zero, sub_zero, abs_sub_comm (g' 0) (g' s₁)] at this
    exact this
  have h2B : 2 * B * |t₁ - t₂| ^ ((1 + α) / 2) ≤ C_est := by
    dsimp only [C_est]
    have hnn : 0 ≤ (2 / δ ^ (1 + α)) * B * |t₁ - t₂| ^ ((1 + α) / 2) := by positivity
    linarith
  rw [← hL_pow] at h2B
  linarith

end GradTimeHolder

/-! ### Directional parabolic derivatives and `iteratedFDeriv` bounds -/

section ParabolicDerivatives

/-- Standard basis direction in space-time `EuclideanSpace ℝ (Fin n) × ℝ`:
`none` is the unit time vector `(0, 1)` and `some i` is the `i`-th spatial unit vector. -/
@[expose] def dirVec : Option (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ
  | none => (0, 1)
  | some i => (EuclideanSpace.single i 1, 0)

/-- Coordinate projection dual to `dirVec`. -/
@[expose] def dirCoeff (v : EuclideanSpace ℝ (Fin n) × ℝ) : Option (Fin n) → ℝ
  | none => v.2
  | some i => v.1 i

lemma dirVec_sum_decomp (v : EuclideanSpace ℝ (Fin n) × ℝ) :
    v = ∑ d : Option (Fin n), dirCoeff v d • dirVec d := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · ext i
    simp [dirCoeff, dirVec, Prod.fst_sum, Pi.single_apply]
  · simp [dirCoeff, dirVec, Prod.snd_sum]

lemma abs_dirCoeff_le_norm (v : EuclideanSpace ℝ (Fin n) × ℝ) (d : Option (Fin n)) :
    |dirCoeff v d| ≤ ‖v‖ := by
  cases d with
  | none =>
    simpa [dirCoeff, Real.norm_eq_abs] using norm_snd_le v
  | some i =>
    have h1 : |v.1 i| ≤ ‖v.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v.1 i
    exact h1.trans (norm_fst_le v)

/-- Single directional space-time derivative of `u` along `dirVec d`. -/
@[expose] def parDeriv1 (d : Option (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
  fun x t ↦ fderiv ℝ (uncurry u) (x, t) (dirVec d)

/-- Iterated directional space-time derivative along a list of directions `L`. -/
@[expose] def qbPDeriv : List (Option (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
    EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | [], u => u
  | d :: L, u => parDeriv1 d (qbPDeriv L u)

/-- Parabolic weight of a direction list: `2` per time derivative (`none`) and `1` per spatial
derivative (`some i`). -/
@[expose] def qbPWeight : List (Option (Fin n)) → ℕ
  | [] => 0
  | none :: L => 2 + qbPWeight L
  | some _ :: L => 1 + qbPWeight L

/-- Number of occurrences of a distinguished normal direction `some i_last` in `L`. -/
@[expose] def normCount (i_last : Fin n) : List (Option (Fin n)) → ℕ
  | [] => 0
  | d :: L => (if d = some i_last then 1 else 0) + normCount i_last L

@[simp] lemma dirVec_none : dirVec (n := n) none = (0, 1) := rfl

@[simp] lemma dirVec_some (i : Fin n) :
    dirVec (some i) = (EuclideanSpace.single i (1 : ℝ), 0) := rfl

lemma parDeriv1_def (d : Option (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    parDeriv1 d u x t = fderiv ℝ (uncurry u) (x, t) (dirVec d) := rfl

@[simp] lemma qbPWeight_nil : qbPWeight (n := n) [] = 0 := rfl

@[simp] lemma parWeight_cons_none (L : List (Option (Fin n))) :
    qbPWeight (none :: L) = 2 + qbPWeight L := rfl

@[simp] lemma parWeight_cons_some (i : Fin n) (L : List (Option (Fin n))) :
    qbPWeight (some i :: L) = 1 + qbPWeight L := rfl

@[simp] lemma qbPDeriv_nil (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    qbPDeriv [] u = u := rfl

@[simp] lemma parDeriv_cons (d : Option (Fin n)) (L : List (Option (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    qbPDeriv (d :: L) u = parDeriv1 d (qbPDeriv L u) := rfl

lemma parDeriv_append (L₁ L₂ : List (Option (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    qbPDeriv (L₁ ++ L₂) u = qbPDeriv L₁ (qbPDeriv L₂ u) := by
  induction L₁ with
  | nil => rfl
  | cons d L₁ ih => simp [parDeriv_cons, ih]

lemma parWeight_append (L₁ L₂ : List (Option (Fin n))) :
    qbPWeight (L₁ ++ L₂) = qbPWeight L₁ + qbPWeight L₂ := by
  induction L₁ with
  | nil => simp [qbPWeight]
  | cons d L₁ ih => cases d <;> simp [qbPWeight, ih, Nat.add_assoc]

lemma qbPWeight_perm {L₁ L₂ : List (Option (Fin n))} (h : L₁.Perm L₂) :
    qbPWeight L₁ = qbPWeight L₂ := by
  induction h with
  | nil => rfl
  | cons d _ ih => cases d <;> simp [qbPWeight, ih]
  | swap d₁ d₂ L => cases d₁ <;> cases d₂ <;> simp [qbPWeight] <;> omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma length_le_parWeight (L : List (Option (Fin n))) : L.length ≤ qbPWeight L := by
  induction L with
  | nil => simp [qbPWeight]
  | cons d L ih => cases d <;> simp [qbPWeight] <;> omega

lemma parWeight_le_two_mul_length (L : List (Option (Fin n))) :
    qbPWeight L ≤ 2 * L.length := by
  induction L with
  | nil => simp [qbPWeight]
  | cons d L ih => cases d <;> simp [qbPWeight] <;> omega

lemma parWeight_pos_of_ne_nil {L : List (Option (Fin n))} (h : L ≠ []) : 0 < qbPWeight L := by
  cases L with
  | nil => exact (h rfl).elim
  | cons d L => cases d <;> simp [qbPWeight]

lemma parWeight_replicate_none (m : ℕ) :
    qbPWeight (List.replicate m (none : Option (Fin n))) = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]; omega

lemma normCount_append (i_last : Fin n) (L₁ L₂ : List (Option (Fin n))) :
    normCount i_last (L₁ ++ L₂) = normCount i_last L₁ + normCount i_last L₂ := by
  induction L₁ with
  | nil => simp [normCount]
  | cons d L₁ ih => simp [normCount, ih, Nat.add_assoc]

lemma normCount_perm (i_last : Fin n) {L₁ L₂ : List (Option (Fin n))} (h : L₁.Perm L₂) :
    normCount i_last L₁ = normCount i_last L₂ := by
  induction h with
  | nil => rfl
  | cons d _ ih => simp [normCount, ih]
  | swap d₁ d₂ L => simp [normCount]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma normCount_replicate_none (i_last : Fin n) (m : ℕ) :
    normCount i_last (List.replicate m (none : Option (Fin n))) = 0 := by
  induction m with
  | zero => simp [normCount]
  | succ m ih => simp [List.replicate_succ, normCount, ih]

lemma contDiffAt_top_of_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) : ContDiffAt ℝ k f x :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

lemma contDiffAt_parDeriv1 {k : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ (k + 1) (uncurry u) z)
    (d : Option (Fin n)) :
    ContDiffAt ℝ k (uncurry (parDeriv1 d u)) z := by
  have heq : uncurry (parDeriv1 d u) =
      (ContinuousLinearMap.apply ℝ ℝ (dirVec d)) ∘ fderiv ℝ (uncurry u) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (dirVec d)).contDiff.contDiffAt).comp z
    (hu.fderiv_right le_rfl)

lemma contDiffAt_parDeriv_top {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ ∞ (uncurry u) z)
    (L : List (Option (Fin n))) :
    ContDiffAt ℝ ∞ (uncurry (qbPDeriv L u)) z := by
  induction L with
  | nil => exact hu
  | cons d L ih => exact contDiffAt_parDeriv1 ih d

lemma contDiffAt_parDeriv_nat {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (L : List (Option (Fin n)))
    (hu : ContDiffAt ℝ (k + L.length : ℕ) (uncurry u) z) :
    ContDiffAt ℝ k (uncurry (qbPDeriv L u)) z := by
  induction L generalizing k with
  | nil => simpa using hu
  | cons d L ih =>
    have heq : ((k + 1 + L.length : ℕ) : WithTop ℕ∞) =
        ((k + (d :: L).length : ℕ) : WithTop ℕ∞) := by
      congr 1; simp; omega
    have h1 : ContDiffAt ℝ (k + 1 : ℕ) (uncurry (qbPDeriv L u)) z := ih (heq ▸ hu)
    have hadd : ((k : WithTop ℕ∞) + 1) = ((k + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact contDiffAt_parDeriv1 (k := (k : WithTop ℕ∞)) (hadd.symm ▸ h1) d

lemma parDeriv1_congr_eventually {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (h : uncurry u =ᶠ[𝓝 z] uncurry v)
    (d : Option (Fin n)) :
    parDeriv1 d u z.1 z.2 = parDeriv1 d v z.1 z.2 := by
  unfold parDeriv1
  rw [h.fderiv_eq]

lemma parDeriv_congr_eventually {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (h : uncurry u =ᶠ[𝓝 z] uncurry v)
    (L : List (Option (Fin n))) :
    uncurry (qbPDeriv L u) =ᶠ[𝓝 z] uncurry (qbPDeriv L v) := by
  induction L with
  | nil => exact h
  | cons d L ih =>
    filter_upwards [ih.eventually_nhds] with w hw
    exact parDeriv1_congr_eventually hw d

lemma parDeriv1_none_eq_deriv {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : DifferentiableAt ℝ (uncurry u) (x, t)) :
    parDeriv1 none u x t = deriv (u x) t := by
  have hpath : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (dirVec (n := n) none) t := by
    simpa [dirVec] using ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt
  exact (hu.hasFDerivAt.comp_hasDerivAt t hpath).deriv.symm

lemma parDeriv1_some_eq_fderiv {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : DifferentiableAt ℝ (uncurry u) (x, t))
    (i : Fin n) :
    parDeriv1 (some i) u x t = fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) := by
  have hpath : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hcomp := hu.hasFDerivAt.comp x hpath
  have heq : fderiv ℝ (fun y ↦ u y t) x =
      (fderiv ℝ (uncurry u) (x, t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := hcomp.fderiv
  rw [heq]
  rfl

lemma parDeriv_some_some_eq_hessian {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ContDiffAt ℝ 2 (uncurry u) (x, t))
    (i j : Fin n) :
    qbPDeriv [some i, some j] u x t = hessianMatrix (fun y ↦ u y t) x i j := by
  have hev : ∀ᶠ z in 𝓝 (x, t), DifferentiableAt ℝ (uncurry u) z :=
    (hu.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
  have hev_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (uncurry u) (y, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hev
  have hfun : (fun y ↦ parDeriv1 (some j) u y t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single j 1) :=
    hev_x.mono fun y hy ↦ parDeriv1_some_eq_fderiv hy j
  have hu11 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) (uncurry u) (x, t) :=
    (by decide : ((1 : WithTop ℕ∞) + 1) = 2).symm ▸ hu
  have hcd1 : ContDiffAt ℝ 1 (uncurry (parDeriv1 (some j) u)) (x, t) :=
    contDiffAt_parDeriv1 hu11 (some j)
  rw [parDeriv_cons, parDeriv_cons, qbPDeriv_nil,
    parDeriv1_some_eq_fderiv (hcd1.differentiableAt one_ne_zero) i, hfun.fderiv_eq]
  have hcd_x : ContDiffAt ℝ 2 (fun y ↦ u y t) x :=
    hu.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y t)) x :=
    (hcd_x.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hfd (differentiableAt_const _)]
  simp [hessianMatrix_apply]

lemma parDeriv1_swap {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ 2 (uncurry u) z)
    (d₁ d₂ : Option (Fin n)) :
    parDeriv1 d₁ (parDeriv1 d₂ u) z.1 z.2 = parDeriv1 d₂ (parDeriv1 d₁ u) z.1 z.2 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) z :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h1 : parDeriv1 d₁ (parDeriv1 d₂ u) z.1 z.2 =
      fderiv ℝ (fderiv ℝ (uncurry u)) z (dirVec d₁) (dirVec d₂) := by
    unfold parDeriv1
    change fderiv ℝ (fun w ↦ fderiv ℝ (uncurry u) w (dirVec d₂)) z (dirVec d₁) = _
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have h2 : parDeriv1 d₂ (parDeriv1 d₁ u) z.1 z.2 =
      fderiv ℝ (fderiv ℝ (uncurry u)) z (dirVec d₂) (dirVec d₁) := by
    unfold parDeriv1
    change fderiv ℝ (fun w ↦ fderiv ℝ (uncurry u) w (dirVec d₁)) z (dirVec d₂) = _
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact hu.isSymmSndFDerivAt (by simp) (dirVec d₁) (dirVec d₂)

lemma parDeriv_perm_eventually {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} {L₁ L₂ : List (Option (Fin n))}
    (hP : L₁.Perm L₂)
    (hu : ContDiffAt ℝ (L₁.length : ℕ) (uncurry u) z) :
    uncurry (qbPDeriv L₁ u) =ᶠ[𝓝 z] uncurry (qbPDeriv L₂ u) := by
  induction hP with
  | nil => exact EventuallyEq.rfl
  | cons d hP ih =>
    have hu' : ContDiffAt ℝ (_ : ℕ) (uncurry u) z :=
      hu.of_le (by exact_mod_cast Nat.le_succ _)
    have h1 := ih hu'
    filter_upwards [h1.eventually_nhds] with w hw
    exact parDeriv1_congr_eventually hw d
  | swap d₁ d₂ L =>
    have hcd : ContDiffAt ℝ (2 : ℕ) (uncurry (qbPDeriv L u)) z := by
      have heq : ((2 + L.length : ℕ) : WithTop ℕ∞) =
          (((d₂ :: d₁ :: L).length : ℕ) : WithTop ℕ∞) := by congr 1; simp; omega
      exact contDiffAt_parDeriv_nat L (heq ▸ hu)
    filter_upwards [hcd.eventually (by decide)] with w hw
    exact parDeriv1_swap hw d₂ d₁
  | trans hP₁ hP₂ ih₁ ih₂ =>
    have hlen : _ = _ := hP₁.length_eq
    exact (ih₁ hu).trans (ih₂ (hlen ▸ hu))

lemma qbPDeriv_perm {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} {L₁ L₂ : List (Option (Fin n))}
    (hP : L₁.Perm L₂)
    (hu : ContDiffAt ℝ (L₁.length : ℕ) (uncurry u) z) :
    qbPDeriv L₁ u z.1 z.2 = qbPDeriv L₂ u z.1 z.2 :=
  (parDeriv_perm_eventually hP hu).self_of_nhds

lemma iteratedFDeriv_dirVec_eq_parDeriv {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ m (uncurry u) z)
    (σ : Fin m → Option (Fin n)) :
    iteratedFDeriv ℝ m (uncurry u) z (fun k ↦ dirVec (σ k)) =
      qbPDeriv (List.ofFn σ) u z.1 z.2 := by
  induction m generalizing z with
  | zero =>
    simp [List.ofFn_zero, iteratedFDeriv_zero_apply, uncurry]
  | succ m ih =>
    have hle : ((1 : WithTop ℕ∞) + m) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
      have : ((1 : WithTop ℕ∞) + m) = ((m + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      exact this.le
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m (uncurry u)) z :=
      (hu.iteratedFDeriv_right (m := 1) (i := m) hle).differentiableAt one_ne_zero
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ m (uncurry u) w :=
      (hu.eventually (by simp)).mono fun w hw ↦
        hw.of_le (by exact_mod_cast Nat.le_succ m)
    have hcongr : (fun w ↦ iteratedFDeriv ℝ m (uncurry u) w
        (Fin.tail (fun k ↦ dirVec (σ k))))
        =ᶠ[𝓝 z] uncurry (qbPDeriv (List.ofFn (fun k ↦ σ k.succ)) u) :=
      hev.mono fun w hw ↦ ih hw (fun k ↦ σ k.succ)
    rw [hcongr.fderiv_eq, List.ofFn_succ, parDeriv_cons]
    rfl

/-- Pointwise bound on `‖iteratedFDeriv ℝ m (uncurry u) z‖` from uniform bounds on all
`m`-fold directional `qbPDeriv` derivatives at `z`. -/
theorem norm_iteratedFDeriv_le_of_parDeriv_bound {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffAt ℝ m (uncurry u) z)
    (hbd : ∀ L : List (Option (Fin n)), L.length = m → |qbPDeriv L u z.1 z.2| ≤ B) :
    ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ (n + 1 : ℝ) ^ m * B := by
  have hnn : 0 ≤ (n + 1 : ℝ) ^ m * B := by positivity
  refine ContinuousMultilinearMap.opNorm_le_bound hnn fun v ↦ ?_
  rw [Real.norm_eq_abs]
  have hv_eq : v = fun k ↦ ∑ d : Option (Fin n), dirCoeff (v k) d • dirVec d := by
    funext k; exact dirVec_sum_decomp (v k)
  conv_lhs => rw [hv_eq]
  rw [ContinuousMultilinearMap.map_sum]
  calc |∑ σ : Fin m → Option (Fin n),
        iteratedFDeriv ℝ m (uncurry u) z (fun k ↦ dirCoeff (v k) (σ k) • dirVec (σ k))|
      ≤ ∑ σ : Fin m → Option (Fin n),
          |iteratedFDeriv ℝ m (uncurry u) z
            (fun k ↦ dirCoeff (v k) (σ k) • dirVec (σ k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Fin m → Option (Fin n), B * ∏ k, ‖v k‖ := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul,
          iteratedFDeriv_dirVec_eq_parDeriv hu σ]
        have hprod : |∏ k : Fin m, dirCoeff (v k) (σ k)| ≤ ∏ k : Fin m, ‖v k‖ := by
          rw [Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            (fun k _ ↦ abs_dirCoeff_le_norm (v k) (σ k))
        have hval : |qbPDeriv (List.ofFn σ) u z.1 z.2| ≤ B :=
          hbd (List.ofFn σ) List.length_ofFn
        rw [mul_comm B]
        exact mul_le_mul hprod hval (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = (n + 1 : ℝ) ^ m * B * ∏ k, ‖v k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_option,
          Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Tangential and time derivatives vanish on `{x | x i_last = 0}` whenever `u` does. -/
lemma parDeriv_zero_on_hyperplane {i_last : Fin n}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {L : List (Option (Fin n))} (hnorm : normCount i_last L = 0)
    (hu_cd : ContDiffAt ℝ (L.length : ℕ) (uncurry u) (x₀, t₀))
    (hu_zero : ∀ᶠ z in 𝓝 (x₀, t₀), z.1 i_last = 0 → u z.1 z.2 = 0) :
    ∀ᶠ z in 𝓝 (x₀, t₀), z.1 i_last = 0 → qbPDeriv L u z.1 z.2 = 0 := by
  induction L with
  | nil => exact hu_zero
  | cons d L ih =>
    have hd_ne : d ≠ some i_last := by
      intro h; simp [normCount, h] at hnorm
    have hnormL : normCount i_last L = 0 := by
      simpa [normCount, hd_ne] using hnorm
    have huL_cd : ContDiffAt ℝ (L.length : ℕ) (uncurry u) (x₀, t₀) :=
      hu_cd.of_le (by exact_mod_cast Nat.le_succ _)
    have hL_zero := ih hnormL huL_cd
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L u)) (x₀, t₀) := by
      have heq : ((1 + L.length : ℕ) : WithTop ℕ∞) =
          (((d :: L).length : ℕ) : WithTop ℕ∞) := by congr 1; simp; omega
      exact contDiffAt_parDeriv_nat L (heq ▸ hu_cd)
    filter_upwards [hL_zero.eventually_nhds, hcd1.eventually (by decide)] with z hz_nhds hz_cd hz0
    have hdiff : DifferentiableAt ℝ (uncurry (qbPDeriv L u)) z :=
      hz_cd.differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • dirVec d) (dirVec d) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dirVec d)).const_add z
    have hdiff0 : HasFDerivAt (uncurry (qbPDeriv L u))
        (fderiv ℝ (uncurry (qbPDeriv L u)) z) (z + (0 : ℝ) • dirVec d) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ uncurry (qbPDeriv L u) (z + s • dirVec d))
        (fderiv ℝ (uncurry (qbPDeriv L u)) z (dirVec d)) 0 := by
      simpa [Function.comp_def] using hdiff0.comp_hasDerivAt 0 hline
    have hdir0 : (dirVec d).1 i_last = 0 := by
      cases d with
      | none => simp [dirVec]
      | some j =>
        have hj : j ≠ i_last := fun h ↦ hd_ne (congrArg some h)
        simp [dirVec, EuclideanSpace.single, hj]
    have hcont_line : ContinuousAt (fun s : ℝ ↦ z + s • dirVec d) 0 :=
      hline.continuousAt
    have hev0 :
        (fun s : ℝ ↦ uncurry (qbPDeriv L u) (z + s • dirVec d)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have h0 : z + (0 : ℝ) • dirVec d = z := by simp
      have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ),
          (z + s • dirVec d).1 i_last = 0 →
            qbPDeriv L u (z + s • dirVec d).1 (z + s • dirVec d).2 = 0 :=
        hcont_line.eventually (h0.symm ▸ hz_nhds)
      refine hnhds.mono fun s hs ↦ hs ?_
      change z.1 i_last + s * (dirVec d).1 i_last = 0
      rw [hz0, hdir0]; ring
    have hd0 : deriv (fun s : ℝ ↦ uncurry (qbPDeriv L u) (z + s • dirVec d)) 0 = 0 := by
      rw [hev0.deriv_eq]; exact deriv_const 0 (0 : ℝ)
    simpa [parDeriv_cons, parDeriv1] using hcomp.deriv.symm.trans hd0

end ParabolicDerivatives

/-! ### Linearity and Leibniz product rules for `qbPDeriv` -/

section LeibnizRules

lemma parDeriv1_add {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : DifferentiableAt ℝ (uncurry u) z) (hv : DifferentiableAt ℝ (uncurry v) z)
    (d : Option (Fin n)) :
    parDeriv1 d (fun x t ↦ u x t + v x t) z.1 z.2 =
      parDeriv1 d u z.1 z.2 + parDeriv1 d v z.1 z.2 := by
  unfold parDeriv1
  have heq : uncurry (fun x t ↦ u x t + v x t) = uncurry u + uncurry v := rfl
  rw [heq, fderiv_add hu hv, add_apply]

lemma parDeriv1_sub {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : DifferentiableAt ℝ (uncurry u) z) (hv : DifferentiableAt ℝ (uncurry v) z)
    (d : Option (Fin n)) :
    parDeriv1 d (fun x t ↦ u x t - v x t) z.1 z.2 =
      parDeriv1 d u z.1 z.2 - parDeriv1 d v z.1 z.2 := by
  unfold parDeriv1
  have heq : uncurry (fun x t ↦ u x t - v x t) = uncurry u - uncurry v := rfl
  rw [heq, fderiv_sub hu hv, sub_apply]

lemma parDeriv1_mul {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : DifferentiableAt ℝ (uncurry u) z) (hv : DifferentiableAt ℝ (uncurry v) z)
    (d : Option (Fin n)) :
    parDeriv1 d (fun x t ↦ u x t * v x t) z.1 z.2 =
      parDeriv1 d u z.1 z.2 * v z.1 z.2 + u z.1 z.2 * parDeriv1 d v z.1 z.2 := by
  unfold parDeriv1
  have heq : uncurry (fun x t ↦ u x t * v x t) = uncurry u * uncurry v := rfl
  rw [heq, (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, uncurry]
  ring

lemma parDeriv_add {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (L : List (Option (Fin n)))
    (hu : ContDiffAt ℝ (L.length : ℕ) (uncurry u) z)
    (hv : ContDiffAt ℝ (L.length : ℕ) (uncurry v) z) :
    qbPDeriv L (fun x t ↦ u x t + v x t) z.1 z.2 =
      qbPDeriv L u z.1 z.2 + qbPDeriv L v z.1 z.2 := by
  suffices h : uncurry (qbPDeriv L (fun x t ↦ u x t + v x t)) =ᶠ[𝓝 z]
      uncurry (fun x t ↦ qbPDeriv L u x t + qbPDeriv L v x t) from h.self_of_nhds
  induction L with
  | nil => exact EventuallyEq.rfl
  | cons d L ih =>
    have huL : ContDiffAt ℝ (L.length : ℕ) (uncurry u) z :=
      hu.of_le (by exact_mod_cast Nat.le_succ _)
    have hvL : ContDiffAt ℝ (L.length : ℕ) (uncurry v) z :=
      hv.of_le (by exact_mod_cast Nat.le_succ _)
    have heq : ((1 + L.length : ℕ) : WithTop ℕ∞) =
        (((d :: L).length : ℕ) : WithTop ℕ∞) := by congr 1; simp; omega
    have hcu : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L u)) z :=
      contDiffAt_parDeriv_nat L (heq ▸ hu)
    have hcv : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L v)) z :=
      contDiffAt_parDeriv_nat L (heq ▸ hv)
    filter_upwards [(ih huL hvL).eventually_nhds, hcu.eventually (by decide),
      hcv.eventually (by decide)] with w hw hwu hwv
    rw [parDeriv_cons, parDeriv_cons, parDeriv_cons]
    change parDeriv1 d (qbPDeriv L (fun x t ↦ u x t + v x t)) w.1 w.2 = _
    rw [parDeriv1_congr_eventually hw d]
    exact parDeriv1_add (hwu.differentiableAt one_ne_zero)
      (hwv.differentiableAt one_ne_zero) d

lemma parDeriv_sub {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (L : List (Option (Fin n)))
    (hu : ContDiffAt ℝ (L.length : ℕ) (uncurry u) z)
    (hv : ContDiffAt ℝ (L.length : ℕ) (uncurry v) z) :
    qbPDeriv L (fun x t ↦ u x t - v x t) z.1 z.2 =
      qbPDeriv L u z.1 z.2 - qbPDeriv L v z.1 z.2 := by
  suffices h : uncurry (qbPDeriv L (fun x t ↦ u x t - v x t)) =ᶠ[𝓝 z]
      uncurry (fun x t ↦ qbPDeriv L u x t - qbPDeriv L v x t) from h.self_of_nhds
  induction L with
  | nil => exact EventuallyEq.rfl
  | cons d L ih =>
    have huL : ContDiffAt ℝ (L.length : ℕ) (uncurry u) z :=
      hu.of_le (by exact_mod_cast Nat.le_succ _)
    have hvL : ContDiffAt ℝ (L.length : ℕ) (uncurry v) z :=
      hv.of_le (by exact_mod_cast Nat.le_succ _)
    have heq : ((1 + L.length : ℕ) : WithTop ℕ∞) =
        (((d :: L).length : ℕ) : WithTop ℕ∞) := by congr 1; simp; omega
    have hcu : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L u)) z :=
      contDiffAt_parDeriv_nat L (heq ▸ hu)
    have hcv : ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv L v)) z :=
      contDiffAt_parDeriv_nat L (heq ▸ hv)
    filter_upwards [(ih huL hvL).eventually_nhds, hcu.eventually (by decide),
      hcv.eventually (by decide)] with w hw hwu hwv
    rw [parDeriv_cons, parDeriv_cons, parDeriv_cons]
    change parDeriv1 d (qbPDeriv L (fun x t ↦ u x t - v x t)) w.1 w.2 = _
    rw [parDeriv1_congr_eventually hw d]
    exact parDeriv1_sub (hwu.differentiableAt one_ne_zero)
      (hwv.differentiableAt one_ne_zero) d

lemma parDeriv_zero (L : List (Option (Fin n))) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    qbPDeriv L (fun _ _ ↦ (0 : ℝ)) z.1 z.2 = 0 := by
  induction L generalizing z with
  | nil => rfl
  | cons d L ih =>
    have h0 : uncurry (qbPDeriv L (fun _ _ ↦ (0 : ℝ))) =ᶠ[𝓝 z]
        uncurry (fun _ _ ↦ (0 : ℝ)) :=
      Filter.Eventually.of_forall fun w ↦ ih w
    rw [parDeriv_cons, parDeriv1_congr_eventually h0 d]
    have hc : uncurry (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) ↦ (0 : ℝ)) =
        fun _ ↦ 0 := rfl
    simp [parDeriv1, hc]

lemma parDeriv_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (L : List (Option (Fin n)))
    (hf : ∀ i ∈ s, ContDiffAt ℝ (L.length : ℕ) (uncurry (f i)) z) :
    qbPDeriv L (fun x t ↦ ∑ i ∈ s, f i x t) z.1 z.2 =
      ∑ i ∈ s, qbPDeriv L (f i) z.1 z.2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact parDeriv_zero L z
  | insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ (L.length : ℕ) (uncurry (f a)) z :=
      hf a (Finset.mem_insert_self a s)
    have hs_cd : ContDiffAt ℝ (L.length : ℕ) (uncurry (fun x t ↦ ∑ i ∈ s, f i x t)) z :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x t ↦ ∑ i ∈ insert a s, f i x t) =
        fun x t ↦ f a x t + ∑ i ∈ s, f i x t := by
      ext x t; exact Finset.sum_insert ha
    rw [hsum, parDeriv_add L ha_cd hs_cd, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- All Leibniz partitions of a direction list `L` (with multiplicity). -/
@[expose] def leibnizSplits : List (Option (Fin n)) →
    List (List (Option (Fin n)) × List (Option (Fin n)))
  | [] => [([], [])]
  | d :: L =>
    (leibnizSplits L).map (fun p ↦ (d :: p.1, p.2)) ++
    (leibnizSplits L).map (fun p ↦ (p.1, d :: p.2))

/-- Leibniz remainder partitions excluding the leading `([], L)` term. -/
@[expose] def leibnizRem : List (Option (Fin n)) →
    List (List (Option (Fin n)) × List (Option (Fin n)))
  | [] => []
  | d :: L =>
    (leibnizSplits L).map (fun p ↦ (d :: p.1, p.2)) ++
    (leibnizRem L).map (fun p ↦ (p.1, d :: p.2))

lemma leibnizSplits_perm_cons_rem (L : List (Option (Fin n))) :
    (leibnizSplits L).Perm (([], L) :: leibnizRem L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons d L ih =>
    simp only [leibnizSplits, leibnizRem]
    have hmap : ((leibnizSplits L).map (fun p ↦ (p.1, d :: p.2))).Perm
        (([], d :: L) :: (leibnizRem L).map (fun p ↦ (p.1, d :: p.2))) :=
      ih.map _
    exact ((List.Perm.refl _).append hmap).trans List.perm_middle

lemma leibnizSplits_mem_props {L L₁ L₂ : List (Option (Fin n))}
    (h : (L₁, L₂) ∈ leibnizSplits L) :
    L₁.length + L₂.length = L.length ∧
    qbPWeight L₁ + qbPWeight L₂ = qbPWeight L ∧
    (∀ i_last, normCount i_last L₁ + normCount i_last L₂ = normCount i_last L) ∧
    ((∀ d ∈ L, d = none) → (∀ d ∈ L₁, d = none) ∧ (∀ d ∈ L₂, d = none)) := by
  induction L generalizing L₁ L₂ with
  | nil =>
    simp only [leibnizSplits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [qbPWeight, normCount]
  | cons d L ih =>
    simp only [leibnizSplits, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] at h
    rcases h with ⟨a, b, hmem, rfl, rfl⟩ | ⟨a, b, hmem, rfl, rfl⟩
    · obtain ⟨hlen, hw, hn, hall⟩ := ih hmem
      refine ⟨by simp; omega, ?_, fun i_last ↦ ?_, fun hnone ↦ ?_⟩
      · cases d <;> simp [qbPWeight] <;> omega
      · have := hn i_last; simp [normCount]; omega
      · have hd := hnone d List.mem_cons_self
        have ⟨h1, h2⟩ := hall (fun e he ↦ hnone e (List.mem_cons_of_mem d he))
        exact ⟨fun e he ↦ by
          rcases List.mem_cons.mp he with rfl | he'
          · exact hd
          · exact h1 e he', h2⟩
    · obtain ⟨hlen, hw, hn, hall⟩ := ih hmem
      refine ⟨by simp; omega, ?_, fun i_last ↦ ?_, fun hnone ↦ ?_⟩
      · cases d <;> simp [qbPWeight] <;> omega
      · have := hn i_last; simp [normCount]; omega
      · have hd := hnone d List.mem_cons_self
        have ⟨h1, h2⟩ := hall (fun e he ↦ hnone e (List.mem_cons_of_mem d he))
        exact ⟨h1, fun e he ↦ by
          rcases List.mem_cons.mp he with rfl | he'
          · exact hd
          · exact h2 e he'⟩

private lemma leibnizRem_fst_ne_nil {L L₁ L₂ : List (Option (Fin n))}
    (h : (L₁, L₂) ∈ leibnizRem L) : L₁ ≠ [] := by
  induction L generalizing L₁ L₂ with
  | nil => simp [leibnizRem] at h
  | cons d L ih =>
    simp only [leibnizRem, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] at h
    rcases h with ⟨a, b, _, rfl, rfl⟩ | ⟨a, b, hmem', rfl, rfl⟩
    · simp
    · exact ih hmem'

lemma leibnizRem_mem_props {L L₁ L₂ : List (Option (Fin n))}
    (h : (L₁, L₂) ∈ leibnizRem L) :
    L₁ ≠ [] ∧
    L₁.length + L₂.length = L.length ∧
    qbPWeight L₁ + qbPWeight L₂ = qbPWeight L ∧
    (∀ i_last, normCount i_last L₁ + normCount i_last L₂ = normCount i_last L) ∧
    ((∀ d ∈ L, d = none) → (∀ d ∈ L₁, d = none) ∧ (∀ d ∈ L₂, d = none)) :=
  ⟨leibnizRem_fst_ne_nil h, leibnizSplits_mem_props
    ((leibnizSplits_perm_cons_rem L).mem_iff.mpr (List.mem_cons_of_mem _ h))⟩

private lemma list_map_sum_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a ↦ f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

private lemma contDiffAt_list_sum {α : Type*} {k : WithTop ℕ∞} (l : List α)
    {f : α → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hf : ∀ a ∈ l, ContDiffAt ℝ k (uncurry (f a)) z) :
    ContDiffAt ℝ k (uncurry (fun x t ↦ (l.map (fun a ↦ f a x t)).sum)) z := by
  induction l with
  | nil =>
    have heq : uncurry (fun x t ↦ (([] : List α).map (fun a ↦ f a x t)).sum) =
        fun _ ↦ (0 : ℝ) := rfl
    rw [heq]; exact contDiffAt_const
  | cons a l ih =>
    have heq : uncurry (fun x t ↦ ((a :: l).map (fun b ↦ f b x t)).sum) =
        fun w ↦ uncurry (f a) w + uncurry (fun x t ↦ (l.map (fun b ↦ f b x t)).sum) w := rfl
    rw [heq]
    exact (hf a List.mem_cons_self).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

lemma parDeriv_list_sum {α : Type*} (l : List α)
    {f : α → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (L : List (Option (Fin n)))
    (hf : ∀ a ∈ l, ContDiffAt ℝ (L.length : ℕ) (uncurry (f a)) z) :
    qbPDeriv L (fun x t ↦ (l.map (fun a ↦ f a x t)).sum) z.1 z.2 =
      (l.map (fun a ↦ qbPDeriv L (f a) z.1 z.2)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact parDeriv_zero L z
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : ContDiffAt ℝ (L.length : ℕ) (uncurry (f a)) z := hf a List.mem_cons_self
    have hl : ContDiffAt ℝ (L.length : ℕ)
        (uncurry (fun x t ↦ (l.map (fun b ↦ f b x t)).sum)) z :=
      contDiffAt_list_sum l (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
    rw [parDeriv_add L ha hl, ih (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))]

lemma parDeriv_mul_eq {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (L : List (Option (Fin n)))
    (hf : ContDiffAt ℝ (L.length : ℕ) (uncurry f) z)
    (hg : ContDiffAt ℝ (L.length : ℕ) (uncurry g) z) :
    qbPDeriv L (fun x t ↦ f x t * g x t) z.1 z.2 =
      ((leibnizSplits L).map
        (fun p ↦ qbPDeriv p.1 f z.1 z.2 * qbPDeriv p.2 g z.1 z.2)).sum := by
  suffices h : uncurry (qbPDeriv L (fun x t ↦ f x t * g x t)) =ᶠ[𝓝 z]
      uncurry (fun x t ↦ ((leibnizSplits L).map
        (fun p ↦ qbPDeriv p.1 f x t * qbPDeriv p.2 g x t)).sum) from h.self_of_nhds
  induction L with
  | nil => simp [leibnizSplits]
  | cons d L ih =>
    have hfL : ContDiffAt ℝ (L.length : ℕ) (uncurry f) z :=
      hf.of_le (by exact_mod_cast Nat.le_succ _)
    have hgL : ContDiffAt ℝ (L.length : ℕ) (uncurry g) z :=
      hg.of_le (by exact_mod_cast Nat.le_succ _)
    filter_upwards [(ih hfL hgL).eventually_nhds, hf.eventually (by simp),
      hg.eventually (by simp)] with w hw hwf hwg
    rw [parDeriv_cons]
    change parDeriv1 d (qbPDeriv L (fun x t ↦ f x t * g x t)) w.1 w.2 = _
    rw [parDeriv1_congr_eventually hw d]
    have hcd_p : ∀ p ∈ leibnizSplits L,
        ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv p.1 f)) w ∧
        ContDiffAt ℝ (1 : ℕ) (uncurry (qbPDeriv p.2 g)) w := fun p hp ↦ by
      have hlen := (leibnizSplits_mem_props hp).1
      have h1 : ((1 + p.1.length : ℕ) : WithTop ℕ∞) ≤
          (((d :: L).length : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show 1 + p.1.length ≤ (d :: L).length by simp; omega)
      have h2 : ((1 + p.2.length : ℕ) : WithTop ℕ∞) ≤
          (((d :: L).length : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show 1 + p.2.length ≤ (d :: L).length by simp; omega)
      exact ⟨contDiffAt_parDeriv_nat p.1 (hwf.of_le h1),
        contDiffAt_parDeriv_nat p.2 (hwg.of_le h2)⟩
    have hterm_cd : ∀ p ∈ leibnizSplits L,
        ContDiffAt ℝ ([d].length : ℕ)
          (uncurry (fun x t ↦ qbPDeriv p.1 f x t * qbPDeriv p.2 g x t)) w := fun p hp ↦
      (hcd_p p hp).1.mul (hcd_p p hp).2
    have hsum := parDeriv_list_sum (leibnizSplits L) (f := fun p x t ↦
      qbPDeriv p.1 f x t * qbPDeriv p.2 g x t) [d] hterm_cd
    simp only [parDeriv_cons, qbPDeriv_nil] at hsum
    rw [hsum]
    have hstep : ((leibnizSplits L).map (fun p ↦
        parDeriv1 d (fun x t ↦ qbPDeriv p.1 f x t * qbPDeriv p.2 g x t) w.1 w.2)).sum =
      ((leibnizSplits L).map (fun p ↦
        qbPDeriv (d :: p.1) f w.1 w.2 * qbPDeriv p.2 g w.1 w.2 +
        qbPDeriv p.1 f w.1 w.2 * qbPDeriv (d :: p.2) g w.1 w.2)).sum := by
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      exact parDeriv1_mul ((hcd_p p hp).1.differentiableAt one_ne_zero)
        ((hcd_p p hp).2.differentiableAt one_ne_zero) d
    rw [hstep, list_map_sum_add]
    simp [leibnizSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      uncurry]

lemma parDeriv_mul_rem {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (L : List (Option (Fin n)))
    (hf : ContDiffAt ℝ (L.length : ℕ) (uncurry f) z)
    (hg : ContDiffAt ℝ (L.length : ℕ) (uncurry g) z) :
    qbPDeriv L (fun x t ↦ f x t * g x t) z.1 z.2 =
      f z.1 z.2 * qbPDeriv L g z.1 z.2 +
      ((leibnizRem L).map
        (fun p ↦ qbPDeriv p.1 f z.1 z.2 * qbPDeriv p.2 g z.1 z.2)).sum := by
  rw [parDeriv_mul_eq L hf hg]
  have hperm := ((leibnizSplits_perm_cons_rem L).map
    (fun p ↦ qbPDeriv p.1 f z.1 z.2 * qbPDeriv p.2 g z.1 z.2)).sum_eq
  simpa [List.map_cons, List.sum_cons] using hperm

end LeibnizRules

end TauCeti.PDE

end
