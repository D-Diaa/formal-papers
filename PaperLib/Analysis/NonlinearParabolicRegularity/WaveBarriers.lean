module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylComparison
public import PaperLib.Analysis.NonlinearParabolicRegularity.WaveDecay

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Axial Wave Calculus and Forward Fife–McLeod Cylindrical Barriers

Under standard Lean axioms, axial traveling-wave calculus helpers and forward Fife–McLeod
exponential sub- and
super-barriers on smooth connected cylinders `D(Ω) = ℝ × Ω` with localized drift `k`.

## Main declarations

* `TauCeti.PDE.contDiff_axialWave`, `TauCeti.PDE.gradient_axialWave`,
  `TauCeti.PDE.inner_grad_cylLiftNormal_axialWave`, `TauCeti.PDE.laplacian_axialWave`, and
  `TauCeti.PDE.stationaryDriftOp_axialWave`: spatial `C²` regularity, gradient, lateral Neumann
  orthogonality, Laplacian, and `stationaryDriftOp` action on axially shifted wave profiles
  `φ(x₁ + z₀) + c₀`.
* `TauCeti.PDE.wave_sub_ge_mul_of_deriv_ge` and `TauCeti.PDE.wave_sub_le_mul_of_deriv_le`:
  mean-value lower and upper difference bounds for a differentiable profile `φ` on `[a, b]`.
* `TauCeti.PDE.exists_fifeMcLeod_barriers`: produces quantitative reaction, wave-decay, and
  Fife–McLeod barrier constants depending only on `(f, θ, φ, c)` such that both forward
  Fife–McLeod exponential subsolution and supersolution barriers hold uniformly over all
  dimensions `n ≥ 2`, smooth connected cross-sections `Ω`, localized drifts `k`, and
  `[0, 1]`-valued entire cylindrical solutions `u`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Set

/-! ### Elementary axial-wave calculus helpers -/

section AxialWaveCalculus

variable {n : ℕ}

/-- Spatial `C²` regularity of an axially shifted wave profile `φ(x₁ + z₀) + c₀`. -/
theorem contDiff_axialWave (hn_pos : 0 < n) {φ : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (z₀ c₀ : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (axialCoord x + z₀) + c₀) := by
  let L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn_pos⟩
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (axialCoord x + z₀) + c₀) =
      fun x ↦ φ (L0 x + z₀) + c₀ := funext fun x ↦ by simp [L0, hn_pos]
  rw [heq]
  exact (hφ_c2.comp (L0.contDiff.add contDiff_const)).add contDiff_const

private lemma deriv_shift_add {φ : ℝ → ℝ} (hφd : Differentiable ℝ φ) (z₀ c₀ r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (s + z₀) + c₀) (deriv φ (r + z₀)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + z₀) 1 r := by
    simpa using (hasDerivAt_id r).add_const z₀
  simpa using ((hφd (r + z₀)).hasDerivAt.comp r h1).add_const c₀

/-- Gradient of an axially shifted wave profile `φ(x₁ + z₀) + c₀`. -/
theorem gradient_axialWave (hn_pos : 0 < n) {φ : ℝ → ℝ} (hφd : Differentiable ℝ φ)
    (z₀ c₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ φ (axialCoord y + z₀) + c₀) x =
      deriv φ (axialCoord x + z₀) • EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ) := by
  have h := gradient_comp_axialCoord hn_pos (g := fun s : ℝ ↦ φ (s + z₀) + c₀) (x := x)
    (deriv_shift_add hφd z₀ c₀ (axialCoord x)).differentiableAt
  rwa [(deriv_shift_add hφd z₀ c₀ (axialCoord x)).deriv] at h

/-- Every lifted lateral normal is orthogonal to the gradient of an axial wave profile. -/
theorem inner_grad_cylLiftNormal_axialWave (hn_pos : 0 < n) {φ : ℝ → ℝ}
    (hφd : Differentiable ℝ φ) (z₀ c₀ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ (gradient (fun y ↦ φ (axialCoord y + z₀) + c₀) x) (cylLiftNormal ν') = 0 :=
  inner_grad_cylLiftNormal_comp_axialCoord hn_pos (g := fun s : ℝ ↦ φ (s + z₀) + c₀)
    (deriv_shift_add hφd z₀ c₀ (axialCoord x)).differentiableAt ν'

/-- Laplacian of an axially shifted `C²` wave profile `φ(x₁ + z₀) + c₀`. -/
theorem laplacian_axialWave (hn_pos : 0 < n) {φ : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hdφd : Differentiable ℝ (deriv φ)) (z₀ c₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y ↦ φ (axialCoord y + z₀) + c₀) x =
      deriv (deriv φ) (axialCoord x + z₀) := by
  have hφd : Differentiable ℝ φ := hφ_c2.differentiable (by decide)
  have hg_c2 : ContDiff ℝ 2 (fun s : ℝ ↦ φ (s + z₀) + c₀) :=
    (hφ_c2.comp (contDiff_id.add contDiff_const)).add contDiff_const
  rw [laplacian_comp_axialCoord hn_pos hg_c2 x]
  have hd1 : deriv (fun s : ℝ ↦ φ (s + z₀) + c₀) = fun s ↦ deriv φ (s + z₀) :=
    funext fun s ↦ (deriv_shift_add hφd z₀ c₀ s).deriv
  rw [hd1]
  have h1 : HasDerivAt (fun s : ℝ ↦ s + z₀) 1 (axialCoord x) := by
    simpa using (hasDerivAt_id (axialCoord x)).add_const z₀
  have hd2 := ((hdφd (axialCoord x + z₀)).hasDerivAt.comp (axialCoord x) h1).deriv
  dsimp only [Function.comp_def] at hd2
  simpa using hd2

/-- Action of `stationaryDriftOp k` on an axially shifted wave profile `φ(x₁ + z₀) + c₀`. -/
theorem stationaryDriftOp_axialWave (hn_pos : 0 < n)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hdφd : Differentiable ℝ (deriv φ))
    (z₀ c₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stationaryDriftOp k (fun y ↦ φ (axialCoord y + z₀) + c₀) x =
      -deriv (deriv φ) (axialCoord x + z₀) +
        axialCoord (k x) * deriv φ (axialCoord x + z₀) := by
  have hφd : Differentiable ℝ φ := hφ_c2.differentiable (by decide)
  rw [stationaryDriftOp_apply, laplacian_axialWave hn_pos hφ_c2 hdφd z₀ c₀ x,
    gradient_axialWave hn_pos hφd z₀ c₀ x, inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp [hn_pos, mul_comm]

private lemma abs_axialCoord_le_norm (hn_pos : 0 < n) (v : EuclideanSpace ℝ (Fin n)) :
    |axialCoord v| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  have hsq := norm_cylCoordInsert_sq hn_pos (cylCrossProj v) (axialCoord v)
  rw [cylCoordInsert_cylCrossProj_axialCoord hn_pos] at hsq
  nlinarith [sq_nonneg ‖cylCrossProj v‖]

/-- Mean-value lower bound `m * (z₂ - z₁) ≤ φ z₂ - φ z₁` on `[a, b]`. -/
theorem wave_sub_ge_mul_of_deriv_ge {φ : ℝ → ℝ} (hφd : Differentiable ℝ φ)
    {a b m : ℝ} (hderiv : ∀ z ∈ Icc a b, m ≤ deriv φ z)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc a b) (hle : z₁ ≤ z₂) :
    m * (z₂ - z₁) ≤ φ z₂ - φ z₁ := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope φ hlt
      hφd.continuous.continuousOn (fun r _ ↦ (hφd r).differentiableWithinAt)
    have hz_mem : z ∈ Icc a b := ⟨hz₁.1.trans hz.1.le, hz.2.le.trans hz₂.2⟩
    have hm : m ≤ (φ z₂ - φ z₁) / (z₂ - z₁) := by rw [← hslope]; exact hderiv z hz_mem
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hm

/-- Mean-value upper bound `φ z₂ - φ z₁ ≤ M * (z₂ - z₁)` on `[a, b]`. -/
theorem wave_sub_le_mul_of_deriv_le {φ : ℝ → ℝ} (hφd : Differentiable ℝ φ)
    {a b M : ℝ} (hderiv : ∀ z ∈ Icc a b, deriv φ z ≤ M)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc a b) (hle : z₁ ≤ z₂) :
    φ z₂ - φ z₁ ≤ M * (z₂ - z₁) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope φ hlt
      hφd.continuous.continuousOn (fun r _ ↦ (hφd r).differentiableWithinAt)
    have hz_mem : z ∈ Icc a b := ⟨hz₁.1.trans hz.1.le, hz.2.le.trans hz₂.2⟩
    have hM : (φ z₂ - φ z₁) / (z₂ - z₁) ≤ M := by rw [← hslope]; exact hderiv z hz_mem
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hM

end AxialWaveCalculus

/-! ### Forward Fife–McLeod cylindrical barriers -/

section FifeMcLeodBarriers

private structure WaveEnv (n : ℕ) where
  hn : 2 ≤ n
  Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))
  hΩ : IsSmoothConnectedDomain Ω
  f : ℝ → ℝ
  θ : ℝ
  φ : ℝ → ℝ
  c : ℝ
  hf : IsAdmissibleInvadingBistable f θ
  hφ : IsPosInvadingBistableWave f φ c
  k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  x₀ : ℝ
  hk : HasLocalizedCylDrift Ω k x₀
  u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  hu : IsEntireCylSol Ω k f u
  hb_u : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1
  lipF : ℝ
  γ : ℝ
  η₀ : ℝ
  bφ : ℝ
  αφ : ℝ
  cφ : ℝ
  bk : ℝ
  zMid : ℝ
  mφ : ℝ
  βfm : ℝ
  kfm : ℝ
  zTail : ℝ
  hL_pos : 0 < lipF
  hγ_pos : 0 < γ
  hη₀_pos : 0 < η₀
  hη₀_lt : η₀ < 1 / 4
  hlip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |f a - f b| ≤ lipF * |a - b|
  hneg0 : ∀ a ∈ Icc (0 : ℝ) (2 * η₀), ∀ b ∈ Icc (0 : ℝ) (2 * η₀), a ≤ b →
    f b - f a ≤ -(2 * γ) * (b - a)
  hneg1 : ∀ a ∈ Icc (1 - 2 * η₀) 1, ∀ b ∈ Icc (1 - 2 * η₀) 1, a ≤ b →
    f b - f a ≤ -(2 * γ) * (b - a)
  hφ_c2 : ContDiff ℝ 2 φ
  hM_φ_pos : 0 < bφ
  hM_φ_deriv : ∀ z : ℝ, deriv φ z ≤ bφ
  hM_φ_lip : ∀ z₁ z₂ : ℝ, |φ z₁ - φ z₂| ≤ bφ * |z₁ - z₂|
  hα_pos : 0 < αφ
  hC_φ_pos : 0 < cφ
  hα_decay : ∀ z : ℝ, 0 ≤ z → deriv φ z ≤ cφ * Real.exp (-αφ * z)
  hM_k_nonneg : 0 ≤ bk
  hk_norm : ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ bk
  hZ_mid_pos : 0 < zMid
  hZ_mid_bot : ∀ z : ℝ, z ≤ -zMid → φ z ≤ η₀
  hZ_mid_top : ∀ z : ℝ, zMid ≤ z → 1 - η₀ ≤ φ z
  hm_φ_pos : 0 < mφ
  hm_φ_bound : ∀ z ∈ Icc (-zMid) zMid, mφ ≤ deriv φ z
  hβ_pos : 0 < βfm
  hβ_le_γ : βfm ≤ γ
  hβ_le_αc : βfm ≤ αφ * c
  hK_pos : 0 < kfm
  hK_eq : kfm * mφ = lipF + βfm
  hZ_tail_pos : 0 < zTail
  hZ_tail_bound : ∀ z : ℝ, zTail ≤ |z| → deriv φ z ≤ βfm / (4 * kfm)

private lemma fifeMcLeod_lower_res {n : ℕ} (E : WaveEnv n) {T ξ₀ q₀ t z v_val : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (ht_ge : T ≤ t) (hx_cl : x ∈ closure (cylDomain E.Ω))
    (hq₀_pos : 0 < q₀) (hq₀_le : q₀ ≤ E.η₀)
    (hclear : E.zMid < -E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀)
    (hdrift : E.bk * E.cφ *
      Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀)) ≤ E.γ * q₀)
    (hξ_ge : E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀ + E.c * (t - T) ≤ z - axialCoord x)
    (hv_mem : v_val ∈ Icc (0 : ℝ) 1)
    (hv_eq : v_val = E.φ z - q₀ * Real.exp (-E.βfm * (t - T))) :
    (E.f (E.φ z) - E.f v_val) +
      (-E.kfm * deriv E.φ z + E.βfm) * (q₀ * Real.exp (-E.βfm * (t - T))) +
      axialCoord (E.k x) * deriv E.φ z ≤ 0 := by
  have hn_pos : 0 < n := by have := E.hn; omega
  obtain ⟨hc_pos, _, _, _, hφ_mem, hφ'_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  obtain ⟨_, _, hk_supp⟩ := hasLocalizedCylDrift_iff.mp E.hk
  set qt : ℝ := q₀ * Real.exp (-E.βfm * (t - T))
  have hq_pos_t : 0 < qt := mul_pos hq₀_pos (Real.exp_pos _)
  have hexp_le1 : Real.exp (-E.βfm * (t - T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr E.hβ_pos.le) (sub_nonneg.mpr ht_ge))
  have hq_le_q₀ : qt ≤ q₀ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le1 hq₀_pos.le
  have hq_le_η₀ : qt ≤ E.η₀ := hq_le_q₀.trans hq₀_le
  have hc_nn : 0 ≤ E.c * (t - T) := mul_nonneg hc_pos.le (sub_nonneg.mpr ht_ge)
  by_cases hz_lo : z ≤ -E.zMid
  · have hx_lt : axialCoord x < -E.x₀ := by linarith [E.hZ_mid_pos]
    have hkx0 : axialCoord (E.k x) = 0 := by
      rw [hk_supp x hx_cl (Or.inl hx_lt), axialCoord_zero]
    have hφ_le_η : E.φ z ≤ E.η₀ := E.hZ_mid_bot z hz_lo
    have hneg := E.hneg0 v_val ⟨hv_mem.1, by linarith⟩
      (E.φ z) ⟨(hφ_mem z).1.le, by linarith⟩ (by linarith)
    rw [show E.φ z - v_val = qt by linarith] at hneg
    rw [hkx0, zero_mul, add_zero]
    have hK_nn : 0 ≤ E.kfm * deriv E.φ z := mul_nonneg E.hK_pos.le (hφ'_pos z).le
    have hterm : (-E.kfm * deriv E.φ z + E.βfm) * qt ≤ E.γ * qt :=
      mul_le_mul_of_nonneg_right (by linarith [E.hβ_le_γ]) hq_pos_t.le
    linarith [mul_pos E.hγ_pos hq_pos_t]
  · push Not at hz_lo
    by_cases hz_hi : z ≤ E.zMid
    · have hx_lt : axialCoord x < -E.x₀ := by linarith
      have hkx0 : axialCoord (E.k x) = 0 := by
        rw [hk_supp x hx_cl (Or.inl hx_lt), axialCoord_zero]
      have hd_ge : E.mφ ≤ deriv E.φ z := E.hm_φ_bound z ⟨hz_lo.le, hz_hi⟩
      have hlip_q : E.f (E.φ z) - E.f v_val ≤ E.lipF * qt := by
        have h1 := E.hlip (E.φ z) ⟨(hφ_mem z).1.le, (hφ_mem z).2.le⟩ v_val hv_mem
        have h2 : |E.φ z - v_val| = qt := by
          rw [show E.φ z - v_val = qt by linarith, abs_of_pos hq_pos_t]
        rw [h2] at h1
        exact (le_abs_self _).trans h1
      rw [hkx0, zero_mul, add_zero]
      have hKm : E.kfm * E.mφ ≤ E.kfm * deriv E.φ z :=
        mul_le_mul_of_nonneg_left hd_ge E.hK_pos.le
      have hterm : (-E.kfm * deriv E.φ z + E.βfm) * qt ≤ -E.lipF * qt :=
        mul_le_mul_of_nonneg_right (by linarith [E.hK_eq]) hq_pos_t.le
      linarith
    · push Not at hz_hi
      have hφ_ge : 1 - E.η₀ ≤ E.φ z := E.hZ_mid_top z hz_hi.le
      have hneg := E.hneg1 v_val ⟨by linarith, hv_mem.2⟩
        (E.φ z) ⟨by linarith, (hφ_mem z).2.le⟩ (by linarith)
      rw [show E.φ z - v_val = qt by linarith] at hneg
      have hdrift_le : axialCoord (E.k x) * deriv E.φ z ≤ E.γ * qt := by
        by_cases hout : axialCoord x < -E.x₀ ∨ 0 < axialCoord x
        · rw [hk_supp x hx_cl hout, axialCoord_zero, zero_mul]
          exact mul_nonneg E.hγ_pos.le hq_pos_t.le
        · push Not at hout
          have hz_ge : -E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀ +
              E.c * (t - T) ≤ z := by linarith [hout.1]
          have hz_nn : 0 ≤ z := by linarith [E.hZ_mid_pos]
          have hkx_le : |axialCoord (E.k x)| ≤ E.bk :=
            (abs_axialCoord_le_norm hn_pos (E.k x)).trans (E.hk_norm x hx_cl)
          have hφ'_le : deriv E.φ z ≤ E.cφ * Real.exp (-E.αφ * z) := E.hα_decay z hz_nn
          have hexp_split : Real.exp (-E.αφ * z) ≤
              Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀)) *
                Real.exp (-E.βfm * (t - T)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h1 := mul_le_mul_of_nonneg_left hz_ge E.hα_pos.le
            have h2 := mul_le_mul_of_nonneg_right E.hβ_le_αc (sub_nonneg.mpr ht_ge)
            linarith
          calc axialCoord (E.k x) * deriv E.φ z
              ≤ |axialCoord (E.k x)| * deriv E.φ z :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (hφ'_pos z).le
            _ ≤ E.bk * (E.cφ * Real.exp (-E.αφ * z)) :=
                mul_le_mul hkx_le hφ'_le (hφ'_pos z).le E.hM_k_nonneg
            _ ≤ E.bk * (E.cφ *
                  (Real.exp (-E.αφ *
                    (-E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀)) *
                    Real.exp (-E.βfm * (t - T)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_split E.hC_φ_pos.le) E.hM_k_nonneg
            _ = (E.bk * E.cφ *
                  Real.exp (-E.αφ *
                    (-E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀))) *
                  Real.exp (-E.βfm * (t - T)) := by ring
            _ ≤ (E.γ * q₀) * Real.exp (-E.βfm * (t - T)) :=
                mul_le_mul_of_nonneg_right hdrift (Real.exp_pos _).le
            _ = E.γ * qt := by dsimp only [qt]; ring
      have hK_nn : 0 ≤ E.kfm * deriv E.φ z := mul_nonneg E.hK_pos.le (hφ'_pos z).le
      have hterm : (-E.kfm * deriv E.φ z + E.βfm) * qt ≤ E.γ * qt :=
        mul_le_mul_of_nonneg_right (by linarith [E.hβ_le_γ]) hq_pos_t.le
      linarith

private lemma fifeMcLeod_lower_barrier_aux {n : ℕ} (E : WaveEnv n) {T ξ₀ q₀ : ℝ}
    (hq₀_pos : 0 < q₀) (hq₀_le : q₀ ≤ E.η₀)
    (hinit : ∀ x ∈ closure (cylDomain E.Ω),
      E.φ (axialCoord x + E.c * T + ξ₀) - q₀ ≤ E.u T x)
    (hclear : E.zMid < -E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀)
    (hdrift : E.bk * E.cφ *
      Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀)) ≤ E.γ * q₀) :
    ∀ t ≥ T, ∀ x ∈ closure (cylDomain E.Ω),
      E.φ (axialCoord x + E.c * t + (ξ₀ - (E.kfm / E.βfm) * q₀)) -
        q₀ * Real.exp (-E.βfm * (t - T)) ≤ E.u t x := by
  have hn_pos : 0 < n := by have := E.hn; omega
  obtain ⟨hc_pos, hφd, hdφd, hode, hφ_mem, hφ'_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  obtain ⟨hu_cont, hu_dt, hu_c1, hu_c2, hu_pde, hu_bc⟩ := isEntireCylSol_iff.mp E.hu
  have hφ_mono : Monotone E.φ := (strictMono_of_deriv_pos hφ'_pos).monotone
  let q : ℝ → ℝ := fun t ↦ q₀ * Real.exp (-E.βfm * (t - T))
  let ξ_sub : ℝ → ℝ := fun t ↦
    E.c * t + ξ₀ - (E.kfm / E.βfm) * q₀ * (1 - Real.exp (-E.βfm * (t - T)))
  let v_sub : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ E.φ (axialCoord x + ξ_sub t) - q t
  let v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ v_sub t x - E.u t x
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (-E.βfm * q t) t := fun t ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ -E.βfm * (s - T)) (-E.βfm) t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul (-E.βfm)
    exact ((hin.exp).const_mul q₀).congr_deriv (by dsimp [q]; ring)
  have hξ_deriv : ∀ t : ℝ, HasDerivAt ξ_sub (E.c - E.kfm * q t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ E.c * s + ξ₀) E.c t := by
      simpa using ((hasDerivAt_id t).const_mul E.c).add_const ξ₀
    have hin : HasDerivAt (fun s : ℝ ↦ -E.βfm * (s - T)) (-E.βfm) t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul (-E.βfm)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-E.βfm * (s - T)))
        (E.βfm * Real.exp (-E.βfm * (t - T))) t :=
      (hin.exp.const_sub 1).congr_deriv (by ring)
    have h3 := h2.const_mul ((E.kfm / E.βfm) * q₀)
    refine (h1.sub h3).congr_deriv ?_
    dsimp only [q]
    have hβne : E.βfm ≠ 0 := E.hβ_pos.ne'
    field_simp [hβne]
  have hv_sub_dt : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun s ↦ v_sub s x)
        (deriv E.φ (axialCoord x + ξ_sub t) * (E.c - E.kfm * q t) + E.βfm * q t) t :=
    fun t x ↦ by
      have harg : HasDerivAt (fun s ↦ axialCoord x + ξ_sub s) (E.c - E.kfm * q t) t := by
        simpa using (hξ_deriv t).const_add (axialCoord x)
      have hcomp := (hφd (axialCoord x + ξ_sub t)).hasDerivAt.comp t harg
      exact (hcomp.sub (hq_deriv t)).congr_deriv (by ring)
  have hcomp_range : ∀ T₂ : ℝ, T ≤ T₂ →
      ∀ t ∈ Icc T T₂, ∀ x ∈ closure (cylDomain E.Ω), v t x ≤ 0 := fun T₂ hT₂ ↦ by
    refine cyl_unbounded_comparison E.hn E.hΩ E.hk hT₂ E.hL_pos.le (M := 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have hv_sub_cont : Continuous (Function.uncurry v_sub) := by
        have hexp_c : Continuous (fun t : ℝ ↦ Real.exp (-E.βfm * (t - T))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
        have hξ_cont : Continuous ξ_sub :=
          ((continuous_const.mul continuous_id).add continuous_const).sub
            (continuous_const.mul (continuous_const.sub hexp_c))
        have hq_cont : Continuous q := continuous_const.mul hexp_c
        exact (E.hφ_c2.continuous.comp ((continuous_axialCoord.comp continuous_snd).add
          (hξ_cont.comp continuous_fst))).sub (hq_cont.comp continuous_fst)
      exact hv_sub_cont.continuousOn.sub (hu_cont.mono (prod_mono (subset_univ _) Subset.rfl))
    · intro t _ x hx
      exact (hv_sub_dt t x).differentiableAt.sub (hu_dt t x hx)
    · intro t _ x hx
      have hc2_sub : ContDiff ℝ 2 (v_sub t) := by
        have heq : v_sub t = fun y ↦ E.φ (axialCoord y + ξ_sub t) + (-q t) :=
          funext fun y ↦ sub_eq_add_neg _ _
        rw [heq]; exact contDiff_axialWave hn_pos E.hφ_c2 (ξ_sub t) (-q t)
      have hx_cl : x ∈ closure (cylDomain E.Ω) := by
        rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
      exact ((hc2_sub.of_le one_le_two).contDiffAt).sub (hu_c1 t x hx_cl)
    · intro t _ x hx
      have hc2_sub : ContDiff ℝ 2 (v_sub t) := by
        have heq : v_sub t = fun y ↦ E.φ (axialCoord y + ξ_sub t) + (-q t) :=
          funext fun y ↦ sub_eq_add_neg _ _
        rw [heq]; exact contDiff_axialWave hn_pos E.hφ_c2 (ξ_sub t) (-q t)
      exact hc2_sub.contDiffAt.sub (hu_c2 t x hx)
    · intro t _ x hx
      have hq_nn : 0 ≤ q t := by dsimp [q]; positivity
      have hu_nn : 0 ≤ E.u t x := (E.hb_u t x hx).1
      have hφ_le1 : E.φ (axialCoord x + ξ_sub t) ≤ 1 := (hφ_mem _).2.le
      dsimp only [v, v_sub]; linarith
    · intro x hx
      have hqT : q T = q₀ := by simp [q]
      have hξT : ξ_sub T = E.c * T + ξ₀ := by simp [ξ_sub]
      dsimp only [v, v_sub]; rw [hqT, hξT, ← add_assoc]; linarith [hinit x hx]
    · intro t ht x hx hpos
      have ht_ge : T ≤ t := ht.1.le
      have hx_cl : x ∈ closure (cylDomain E.Ω) := subset_closure hx
      have heq_sub : v_sub t = fun y ↦ E.φ (axialCoord y + ξ_sub t) + (-q t) :=
        funext fun y ↦ sub_eq_add_neg _ _
      have hc2_sub : ContDiffAt ℝ 2 (v_sub t) x := by
        rw [heq_sub]; exact (contDiff_axialWave hn_pos E.hφ_c2 (ξ_sub t) (-q t)).contDiffAt
      have hd1_sub : DifferentiableAt ℝ (v_sub t) x := hc2_sub.differentiableAt (by decide)
      have hd1_u : DifferentiableAt ℝ (E.u t) x := (hu_c2 t x hx).differentiableAt (by decide)
      have hdt_v : deriv (fun s ↦ v s x) t =
          deriv (fun s ↦ v_sub s x) t - deriv (fun s ↦ E.u s x) t :=
        deriv_fun_sub (hv_sub_dt t x).differentiableAt (hu_dt t x hx_cl)
      have hlap_v : Laplacian.laplacian (v t) x =
          Laplacian.laplacian (v_sub t) x - Laplacian.laplacian (E.u t) x := by
        have heq : v t = v_sub t - E.u t := rfl
        rw [heq]; exact hc2_sub.laplacian_sub (hu_c2 t x hx)
      have hgrad_v : gradient (v t) x = gradient (v_sub t) x - gradient (E.u t) x :=
        TauCeti.gradient_sub hd1_sub hd1_u
      have hop_v : deriv (fun s ↦ v s x) t + stationaryDriftOp E.k (v t) x =
          (deriv (fun s ↦ v_sub s x) t + stationaryDriftOp E.k (v_sub t) x) -
            (deriv (fun s ↦ E.u s x) t + stationaryDriftOp E.k (E.u t) x) := by
        rw [hdt_v, stationaryDriftOp_apply, stationaryDriftOp_apply, stationaryDriftOp_apply,
          hlap_v, hgrad_v, inner_sub_right]
        ring
      set z : ℝ := axialCoord x + ξ_sub t
      have hop_sub : deriv (fun s ↦ v_sub s x) t + stationaryDriftOp E.k (v_sub t) x =
          E.f (E.φ z) + (-E.kfm * deriv E.φ z + E.βfm) * q t +
            axialCoord (E.k x) * deriv E.φ z := by
        rw [(hv_sub_dt t x).deriv, heq_sub,
          stationaryDriftOp_axialWave hn_pos E.hφ_c2 hdφd (ξ_sub t) (-q t) x]
        have hode_z := hode z
        dsimp only [z] at hode_z ⊢
        linarith
      have hq_pos_t : 0 < q t := by dsimp [q]; positivity
      have hv_sub_mem : v_sub t x ∈ Icc (0 : ℝ) 1 := by
        have hu_mem := E.hb_u t x hx_cl
        dsimp only [v] at hpos
        exact ⟨by linarith [hu_mem.1], by dsimp [v_sub]; linarith [(hφ_mem z).2]⟩
      have hlip_vu : E.f (v_sub t x) - E.f (E.u t x) ≤ E.lipF * v t x := by
        have h1 := E.hlip (v_sub t x) hv_sub_mem (E.u t x) (E.hb_u t x hx_cl)
        have h2 : |v_sub t x - E.u t x| = v t x := abs_of_pos hpos
        rw [h2] at h1
        exact (le_abs_self _).trans h1
      have hξ_ge : E.c * T + ξ₀ - (E.kfm / E.βfm) * E.η₀ + E.c * (t - T) ≤
          z - axialCoord x := by
        have hfac_nn : 0 ≤ E.kfm / E.βfm := div_nonneg E.hK_pos.le E.hβ_pos.le
        have h1m : 1 - Real.exp (-E.βfm * (t - T)) ≤ 1 := by
          linarith [Real.exp_pos (-E.βfm * (t - T))]
        have h1 : (E.kfm / E.βfm) * q₀ * (1 - Real.exp (-E.βfm * (t - T))) ≤
            (E.kfm / E.βfm) * E.η₀ :=
          calc (E.kfm / E.βfm) * q₀ * (1 - Real.exp (-E.βfm * (t - T)))
              ≤ (E.kfm / E.βfm) * q₀ * 1 := mul_le_mul_of_nonneg_left h1m (by positivity)
            _ = (E.kfm / E.βfm) * q₀ := mul_one _
            _ ≤ (E.kfm / E.βfm) * E.η₀ := mul_le_mul_of_nonneg_left hq₀_le hfac_nn
        dsimp only [z, ξ_sub]; linarith
      have hres_nonpos := fifeMcLeod_lower_res E ht_ge hx_cl hq₀_pos hq₀_le hclear hdrift
        hξ_ge hv_sub_mem rfl
      rw [hop_v, hop_sub, hu_pde t x hx]
      dsimp only [q] at hres_nonpos ⊢
      linarith
    · intro t _ x hx _ ν' hν'
      have hx_cl : x ∈ closure (cylDomain E.Ω) := by
        rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
      have heq_sub : v_sub t = fun y ↦ E.φ (axialCoord y + ξ_sub t) + (-q t) :=
        funext fun y ↦ sub_eq_add_neg _ _
      have hd1_sub : DifferentiableAt ℝ (v_sub t) x := by
        rw [heq_sub]
        exact (contDiff_axialWave hn_pos E.hφ_c2 (ξ_sub t) (-q t)).differentiable (by decide) x
      have hd1_u : DifferentiableAt ℝ (E.u t) x := (hu_c1 t x hx_cl).differentiableAt one_ne_zero
      have hv_eq : v t = v_sub t - E.u t := rfl
      rw [hv_eq, TauCeti.gradient_sub hd1_sub hd1_u, inner_sub_left, heq_sub,
        inner_grad_cylLiftNormal_axialWave hn_pos hφd (ξ_sub t) (-q t) x ν',
        hu_bc t x hx ν' hν', sub_zero]
  intro t ht x hx
  have hv_le : v t x ≤ 0 := hcomp_range (max t (T + 1)) (by linarith [le_max_right t (T + 1)])
    t ⟨ht, le_max_left t (T + 1)⟩ x hx
  have hξ_shift : E.c * t + (ξ₀ - (E.kfm / E.βfm) * q₀) ≤ ξ_sub t := by
    dsimp only [ξ_sub]
    have hfac_nn : 0 ≤ (E.kfm / E.βfm) * q₀ :=
      mul_nonneg (div_nonneg E.hK_pos.le E.hβ_pos.le) hq₀_pos.le
    have hmul : 0 ≤ (E.kfm / E.βfm) * q₀ * Real.exp (-E.βfm * (t - T)) :=
      mul_nonneg hfac_nn (Real.exp_pos _).le
    linarith
  have hφ_le : E.φ (axialCoord x + E.c * t + (ξ₀ - (E.kfm / E.βfm) * q₀)) ≤
      E.φ (axialCoord x + ξ_sub t) := hφ_mono (by linarith)
  dsimp only [v, v_sub, q] at hv_le
  linarith

private lemma fifeMcLeod_upper_res {n : ℕ} (E : WaveEnv n) {T ξ₀ q₀ t z v_val : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (ht_ge : T ≤ t) (hx_cl : x ∈ closure (cylDomain E.Ω))
    (hq₀_pos : 0 < q₀) (hq₀_le : q₀ ≤ E.η₀)
    (hclear : E.zMid < -E.x₀ + E.c * T + ξ₀)
    (hdrift : E.bk * E.cφ * Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀)) ≤ E.γ * q₀)
    (hξ_ge : E.c * T + ξ₀ + E.c * (t - T) ≤ z - axialCoord x)
    (hv_mem : v_val ∈ Icc (0 : ℝ) 1)
    (hv_eq : v_val = E.φ z + q₀ * Real.exp (-E.βfm * (t - T))) :
    (E.f v_val - E.f (E.φ z)) +
      (-E.kfm * deriv E.φ z + E.βfm) * (q₀ * Real.exp (-E.βfm * (t - T))) -
      axialCoord (E.k x) * deriv E.φ z ≤ 0 := by
  have hn_pos : 0 < n := by have := E.hn; omega
  obtain ⟨hc_pos, _, _, _, hφ_mem, hφ'_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  obtain ⟨_, _, hk_supp⟩ := hasLocalizedCylDrift_iff.mp E.hk
  set qt : ℝ := q₀ * Real.exp (-E.βfm * (t - T))
  have hq_pos_t : 0 < qt := mul_pos hq₀_pos (Real.exp_pos _)
  have hexp_le1 : Real.exp (-E.βfm * (t - T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr E.hβ_pos.le) (sub_nonneg.mpr ht_ge))
  have hq_le_q₀ : qt ≤ q₀ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le1 hq₀_pos.le
  have hq_le_η₀ : qt ≤ E.η₀ := hq_le_q₀.trans hq₀_le
  have hc_nn : 0 ≤ E.c * (t - T) := mul_nonneg hc_pos.le (sub_nonneg.mpr ht_ge)
  by_cases hz_lo : z ≤ -E.zMid
  · have hx_lt : axialCoord x < -E.x₀ := by linarith [E.hZ_mid_pos]
    have hkx0 : axialCoord (E.k x) = 0 := by
      rw [hk_supp x hx_cl (Or.inl hx_lt), axialCoord_zero]
    have hφ_le_η : E.φ z ≤ E.η₀ := E.hZ_mid_bot z hz_lo
    have hneg := E.hneg0 (E.φ z) ⟨(hφ_mem z).1.le, by linarith⟩
      v_val ⟨hv_mem.1, by linarith⟩ (by linarith)
    rw [show v_val - E.φ z = qt by linarith] at hneg
    rw [hkx0, zero_mul, sub_zero]
    have hK_nn : 0 ≤ E.kfm * deriv E.φ z := mul_nonneg E.hK_pos.le (hφ'_pos z).le
    have hterm : (-E.kfm * deriv E.φ z + E.βfm) * qt ≤ E.γ * qt :=
      mul_le_mul_of_nonneg_right (by linarith [E.hβ_le_γ]) hq_pos_t.le
    linarith [mul_pos E.hγ_pos hq_pos_t]
  · push Not at hz_lo
    by_cases hz_hi : z ≤ E.zMid
    · have hx_lt : axialCoord x < -E.x₀ := by linarith
      have hkx0 : axialCoord (E.k x) = 0 := by
        rw [hk_supp x hx_cl (Or.inl hx_lt), axialCoord_zero]
      have hd_ge : E.mφ ≤ deriv E.φ z := E.hm_φ_bound z ⟨hz_lo.le, hz_hi⟩
      have hlip_q : E.f v_val - E.f (E.φ z) ≤ E.lipF * qt := by
        have h1 := E.hlip v_val hv_mem (E.φ z) ⟨(hφ_mem z).1.le, (hφ_mem z).2.le⟩
        have h2 : |v_val - E.φ z| = qt := by
          rw [show v_val - E.φ z = qt by linarith, abs_of_pos hq_pos_t]
        rw [h2] at h1
        exact (le_abs_self _).trans h1
      rw [hkx0, zero_mul, sub_zero]
      have hKm : E.kfm * E.mφ ≤ E.kfm * deriv E.φ z :=
        mul_le_mul_of_nonneg_left hd_ge E.hK_pos.le
      have hterm : (-E.kfm * deriv E.φ z + E.βfm) * qt ≤ -E.lipF * qt :=
        mul_le_mul_of_nonneg_right (by linarith [E.hK_eq]) hq_pos_t.le
      linarith
    · push Not at hz_hi
      have hφ_ge : 1 - E.η₀ ≤ E.φ z := E.hZ_mid_top z hz_hi.le
      have hneg := E.hneg1 (E.φ z) ⟨by linarith, (hφ_mem z).2.le⟩
        v_val ⟨by linarith, hv_mem.2⟩ (by linarith)
      rw [show v_val - E.φ z = qt by linarith] at hneg
      have hdrift_le : -axialCoord (E.k x) * deriv E.φ z ≤ E.γ * qt := by
        by_cases hout : axialCoord x < -E.x₀ ∨ 0 < axialCoord x
        · rw [hk_supp x hx_cl hout, axialCoord_zero, neg_zero, zero_mul]
          exact mul_nonneg E.hγ_pos.le hq_pos_t.le
        · push Not at hout
          have hz_ge : -E.x₀ + E.c * T + ξ₀ + E.c * (t - T) ≤ z := by linarith [hout.1]
          have hz_nn : 0 ≤ z := by linarith [E.hZ_mid_pos]
          have hkx_le : |axialCoord (E.k x)| ≤ E.bk :=
            (abs_axialCoord_le_norm hn_pos (E.k x)).trans (E.hk_norm x hx_cl)
          have hφ'_le : deriv E.φ z ≤ E.cφ * Real.exp (-E.αφ * z) := E.hα_decay z hz_nn
          have hexp_split : Real.exp (-E.αφ * z) ≤
              Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀)) * Real.exp (-E.βfm * (t - T)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h1 := mul_le_mul_of_nonneg_left hz_ge E.hα_pos.le
            have h2 := mul_le_mul_of_nonneg_right E.hβ_le_αc (sub_nonneg.mpr ht_ge)
            linarith
          calc -axialCoord (E.k x) * deriv E.φ z
              ≤ |axialCoord (E.k x)| * deriv E.φ z :=
                mul_le_mul_of_nonneg_right (neg_le_abs _) (hφ'_pos z).le
            _ ≤ E.bk * (E.cφ * Real.exp (-E.αφ * z)) :=
                mul_le_mul hkx_le hφ'_le (hφ'_pos z).le E.hM_k_nonneg
            _ ≤ E.bk * (E.cφ *
                  (Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀)) *
                    Real.exp (-E.βfm * (t - T)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_split E.hC_φ_pos.le) E.hM_k_nonneg
            _ = (E.bk * E.cφ * Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀))) *
                  Real.exp (-E.βfm * (t - T)) := by ring
            _ ≤ (E.γ * q₀) * Real.exp (-E.βfm * (t - T)) :=
                mul_le_mul_of_nonneg_right hdrift (Real.exp_pos _).le
            _ = E.γ * qt := by dsimp only [qt]; ring
      have hK_nn : 0 ≤ E.kfm * deriv E.φ z := mul_nonneg E.hK_pos.le (hφ'_pos z).le
      have hterm : (-E.kfm * deriv E.φ z + E.βfm) * qt ≤ E.γ * qt :=
        mul_le_mul_of_nonneg_right (by linarith [E.hβ_le_γ]) hq_pos_t.le
      linarith

private lemma fifeMcLeod_upper_barrier_aux {n : ℕ} (E : WaveEnv n) {T ξ₀ q₀ : ℝ}
    (hq₀_pos : 0 < q₀) (hq₀_le : q₀ ≤ E.η₀)
    (hinit : ∀ x ∈ closure (cylDomain E.Ω),
      E.u T x ≤ E.φ (axialCoord x + E.c * T + ξ₀) + q₀)
    (hclear : E.zMid < -E.x₀ + E.c * T + ξ₀)
    (hdrift : E.bk * E.cφ * Real.exp (-E.αφ * (-E.x₀ + E.c * T + ξ₀)) ≤ E.γ * q₀) :
    ∀ t ≥ T, ∀ x ∈ closure (cylDomain E.Ω),
      E.u t x ≤ E.φ (axialCoord x + E.c * t + (ξ₀ + (E.kfm / E.βfm) * q₀)) +
        q₀ * Real.exp (-E.βfm * (t - T)) := by
  have hn_pos : 0 < n := by have := E.hn; omega
  obtain ⟨hc_pos, hφd, hdφd, hode, hφ_mem, hφ'_pos, _, _⟩ := isPosInvadingBistableWave_iff.mp E.hφ
  obtain ⟨hu_cont, hu_dt, hu_c1, hu_c2, hu_pde, hu_bc⟩ := isEntireCylSol_iff.mp E.hu
  have hφ_mono : Monotone E.φ := (strictMono_of_deriv_pos hφ'_pos).monotone
  let q : ℝ → ℝ := fun t ↦ q₀ * Real.exp (-E.βfm * (t - T))
  let ξ_sup : ℝ → ℝ := fun t ↦
    E.c * t + ξ₀ + (E.kfm / E.βfm) * q₀ * (1 - Real.exp (-E.βfm * (t - T)))
  let v_sup : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ E.φ (axialCoord x + ξ_sup t) + q t
  let v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ E.u t x - v_sup t x
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (-E.βfm * q t) t := fun t ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ -E.βfm * (s - T)) (-E.βfm) t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul (-E.βfm)
    exact ((hin.exp).const_mul q₀).congr_deriv (by dsimp [q]; ring)
  have hξ_deriv : ∀ t : ℝ, HasDerivAt ξ_sup (E.c + E.kfm * q t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ E.c * s + ξ₀) E.c t := by
      simpa using ((hasDerivAt_id t).const_mul E.c).add_const ξ₀
    have hin : HasDerivAt (fun s : ℝ ↦ -E.βfm * (s - T)) (-E.βfm) t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul (-E.βfm)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-E.βfm * (s - T)))
        (E.βfm * Real.exp (-E.βfm * (t - T))) t :=
      (hin.exp.const_sub 1).congr_deriv (by ring)
    have h3 := h2.const_mul ((E.kfm / E.βfm) * q₀)
    refine (h1.add h3).congr_deriv ?_
    dsimp only [q]
    have hβne : E.βfm ≠ 0 := E.hβ_pos.ne'
    field_simp [hβne]
  have hv_sup_dt : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun s ↦ v_sup s x)
        (deriv E.φ (axialCoord x + ξ_sup t) * (E.c + E.kfm * q t) - E.βfm * q t) t :=
    fun t x ↦ by
      have harg : HasDerivAt (fun s ↦ axialCoord x + ξ_sup s) (E.c + E.kfm * q t) t := by
        simpa using (hξ_deriv t).const_add (axialCoord x)
      have hcomp := (hφd (axialCoord x + ξ_sup t)).hasDerivAt.comp t harg
      exact (hcomp.add (hq_deriv t)).congr_deriv (by ring)
  have hcomp_range : ∀ T₂ : ℝ, T ≤ T₂ →
      ∀ t ∈ Icc T T₂, ∀ x ∈ closure (cylDomain E.Ω), v t x ≤ 0 := fun T₂ hT₂ ↦ by
    refine cyl_unbounded_comparison E.hn E.hΩ E.hk hT₂ E.hL_pos.le (M := 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have hv_sup_cont : Continuous (Function.uncurry v_sup) := by
        have hexp_c : Continuous (fun t : ℝ ↦ Real.exp (-E.βfm * (t - T))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
        have hξ_cont : Continuous ξ_sup :=
          ((continuous_const.mul continuous_id).add continuous_const).add
            (continuous_const.mul (continuous_const.sub hexp_c))
        have hq_cont : Continuous q := continuous_const.mul hexp_c
        exact (E.hφ_c2.continuous.comp ((continuous_axialCoord.comp continuous_snd).add
          (hξ_cont.comp continuous_fst))).add (hq_cont.comp continuous_fst)
      exact (hu_cont.mono (prod_mono (subset_univ _) Subset.rfl)).sub hv_sup_cont.continuousOn
    · intro t _ x hx
      exact (hu_dt t x hx).sub (hv_sup_dt t x).differentiableAt
    · intro t _ x hx
      have hc2_sup : ContDiff ℝ 2 (v_sup t) := contDiff_axialWave hn_pos E.hφ_c2 (ξ_sup t) (q t)
      have hx_cl : x ∈ closure (cylDomain E.Ω) := by
        rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
      exact (hu_c1 t x hx_cl).sub (hc2_sup.of_le one_le_two).contDiffAt
    · intro t _ x hx
      have hc2_sup : ContDiff ℝ 2 (v_sup t) := contDiff_axialWave hn_pos E.hφ_c2 (ξ_sup t) (q t)
      exact (hu_c2 t x hx).sub hc2_sup.contDiffAt
    · intro t _ x hx
      have hq_nn : 0 ≤ q t := by dsimp [q]; positivity
      have hu_le1 : E.u t x ≤ 1 := (E.hb_u t x hx).2
      have hφ_nn : 0 ≤ E.φ (axialCoord x + ξ_sup t) := (hφ_mem _).1.le
      dsimp only [v, v_sup]; linarith
    · intro x hx
      have hqT : q T = q₀ := by simp [q]
      have hξT : ξ_sup T = E.c * T + ξ₀ := by simp [ξ_sup]
      dsimp only [v, v_sup]; rw [hqT, hξT, ← add_assoc]; linarith [hinit x hx]
    · intro t ht x hx hpos
      have ht_ge : T ≤ t := ht.1.le
      have hx_cl : x ∈ closure (cylDomain E.Ω) := subset_closure hx
      have hc2_sup : ContDiffAt ℝ 2 (v_sup t) x :=
        (contDiff_axialWave hn_pos E.hφ_c2 (ξ_sup t) (q t)).contDiffAt
      have hd1_sup : DifferentiableAt ℝ (v_sup t) x := hc2_sup.differentiableAt (by decide)
      have hd1_u : DifferentiableAt ℝ (E.u t) x := (hu_c2 t x hx).differentiableAt (by decide)
      have hdt_v : deriv (fun s ↦ v s x) t =
          deriv (fun s ↦ E.u s x) t - deriv (fun s ↦ v_sup s x) t :=
        deriv_fun_sub (hu_dt t x hx_cl) (hv_sup_dt t x).differentiableAt
      have hlap_v : Laplacian.laplacian (v t) x =
          Laplacian.laplacian (E.u t) x - Laplacian.laplacian (v_sup t) x := by
        have heq : v t = E.u t - v_sup t := rfl
        rw [heq]; exact (hu_c2 t x hx).laplacian_sub hc2_sup
      have hgrad_v : gradient (v t) x = gradient (E.u t) x - gradient (v_sup t) x :=
        TauCeti.gradient_sub hd1_u hd1_sup
      have hop_v : deriv (fun s ↦ v s x) t + stationaryDriftOp E.k (v t) x =
          (deriv (fun s ↦ E.u s x) t + stationaryDriftOp E.k (E.u t) x) -
            (deriv (fun s ↦ v_sup s x) t + stationaryDriftOp E.k (v_sup t) x) := by
        rw [hdt_v, stationaryDriftOp_apply, stationaryDriftOp_apply, stationaryDriftOp_apply,
          hlap_v, hgrad_v, inner_sub_right]
        ring
      set z : ℝ := axialCoord x + ξ_sup t
      have hop_sup : deriv (fun s ↦ v_sup s x) t + stationaryDriftOp E.k (v_sup t) x =
          E.f (E.φ z) + (E.kfm * deriv E.φ z - E.βfm) * q t +
            axialCoord (E.k x) * deriv E.φ z := by
        rw [(hv_sup_dt t x).deriv,
          stationaryDriftOp_axialWave hn_pos E.hφ_c2 hdφd (ξ_sup t) (q t) x]
        have hode_z := hode z
        dsimp only [z] at hode_z ⊢
        linarith
      have hq_pos_t : 0 < q t := by dsimp [q]; positivity
      have hv_sup_mem : v_sup t x ∈ Icc (0 : ℝ) 1 := by
        have hu_mem := E.hb_u t x hx_cl
        dsimp only [v] at hpos
        exact ⟨by dsimp [v_sup]; linarith [(hφ_mem z).1], by linarith [hu_mem.2]⟩
      have hlip_uv : E.f (E.u t x) - E.f (v_sup t x) ≤ E.lipF * v t x := by
        have h1 := E.hlip (E.u t x) (E.hb_u t x hx_cl) (v_sup t x) hv_sup_mem
        have h2 : |E.u t x - v_sup t x| = v t x := abs_of_pos hpos
        rw [h2] at h1
        exact (le_abs_self _).trans h1
      have hξ_ge : E.c * T + ξ₀ + E.c * (t - T) ≤ z - axialCoord x := by
        have hfac_nn : 0 ≤ (E.kfm / E.βfm) * q₀ :=
          mul_nonneg (div_nonneg E.hK_pos.le E.hβ_pos.le) hq₀_pos.le
        have hexp_le1 : Real.exp (-E.βfm * (t - T)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr E.hβ_pos.le) (sub_nonneg.mpr ht_ge))
        have hmul := mul_nonneg hfac_nn (sub_nonneg.mpr hexp_le1)
        dsimp only [z, ξ_sup]; linarith
      have hres_nonpos := fifeMcLeod_upper_res E ht_ge hx_cl hq₀_pos hq₀_le hclear hdrift
        hξ_ge hv_sup_mem rfl
      rw [hop_v, hop_sup, hu_pde t x hx]
      dsimp only [q] at hres_nonpos ⊢
      linarith
    · intro t _ x hx _ ν' hν'
      have hx_cl : x ∈ closure (cylDomain E.Ω) := by
        rw [← frontier_cylDomain] at hx; exact frontier_subset_closure hx
      have hd1_sup : DifferentiableAt ℝ (v_sup t) x :=
        (contDiff_axialWave hn_pos E.hφ_c2 (ξ_sup t) (q t)).differentiable (by decide) x
      have hd1_u : DifferentiableAt ℝ (E.u t) x := (hu_c1 t x hx_cl).differentiableAt one_ne_zero
      have hv_eq : v t = E.u t - v_sup t := rfl
      rw [hv_eq, TauCeti.gradient_sub hd1_u hd1_sup, inner_sub_left, hu_bc t x hx ν' hν',
        inner_grad_cylLiftNormal_axialWave hn_pos hφd (ξ_sup t) (q t) x ν', sub_zero]
  intro t ht x hx
  have hv_le : v t x ≤ 0 := hcomp_range (max t (T + 1)) (by linarith [le_max_right t (T + 1)])
    t ⟨ht, le_max_left t (T + 1)⟩ x hx
  have hξ_shift : ξ_sup t ≤ E.c * t + (ξ₀ + (E.kfm / E.βfm) * q₀) := by
    dsimp only [ξ_sup]
    have hfac_nn : 0 ≤ (E.kfm / E.βfm) * q₀ :=
      mul_nonneg (div_nonneg E.hK_pos.le E.hβ_pos.le) hq₀_pos.le
    have hmul : 0 ≤ (E.kfm / E.βfm) * q₀ * Real.exp (-E.βfm * (t - T)) :=
      mul_nonneg hfac_nn (Real.exp_pos _).le
    linarith
  have hφ_le : E.φ (axialCoord x + ξ_sup t) ≤
      E.φ (axialCoord x + E.c * t + (ξ₀ + (E.kfm / E.βfm) * q₀)) := hφ_mono (by linarith)
  dsimp only [v, v_sup, q] at hv_le
  linarith

/-- **Forward Fife–McLeod cylindrical barriers**: given an admissible invading bistable reaction
`(f, θ)` and positive invading traveling wave `(φ, c)`, there exist positive quantitative
reaction, wave-decay, and Fife–McLeod barrier constants `(lipF, γ, η₀, bφ, αφ, cφ, zMid, mφ,
βfm, kfm, zTail)` depending only on `(f, θ, φ, c)` such that for every dimension `n ≥ 2`, smooth
connected cross-section `Ω ⊆ ℝ^{n - 1}`, localized `C¹` drift `k` bounded by `bk ≥ 0` on
`closure (cylDomain Ω)`, and `[0, 1]`-valued entire cylindrical solution `u`, both the forward
Fife–McLeod exponential subsolution barrier and supersolution barrier hold on `[T, ∞)`. -/
theorem exists_fifeMcLeod_barriers {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    ∃ (lipF γ η₀ bφ αφ cφ zMid mφ βfm kfm zTail : ℝ),
      0 < lipF ∧ 0 < γ ∧ 0 < η₀ ∧ η₀ < 1 / 4 ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |f a - f b| ≤ lipF * |a - b|) ∧
      (∀ a ∈ Icc (0 : ℝ) (2 * η₀), ∀ b ∈ Icc (0 : ℝ) (2 * η₀), a ≤ b →
        f b - f a ≤ -(2 * γ) * (b - a)) ∧
      (∀ a ∈ Icc (1 - 2 * η₀) 1, ∀ b ∈ Icc (1 - 2 * η₀) 1, a ≤ b →
        f b - f a ≤ -(2 * γ) * (b - a)) ∧
      ContDiff ℝ 2 φ ∧ 0 < bφ ∧ (∀ z : ℝ, deriv φ z ≤ bφ) ∧
      (∀ z₁ z₂ : ℝ, |φ z₁ - φ z₂| ≤ bφ * |z₁ - z₂|) ∧
      0 < αφ ∧ 0 < cφ ∧ (∀ z : ℝ, 0 ≤ z → deriv φ z ≤ cφ * Real.exp (-αφ * z)) ∧
      0 < zMid ∧ (∀ z : ℝ, z ≤ -zMid → φ z ≤ η₀) ∧ (∀ z : ℝ, zMid ≤ z → 1 - η₀ ≤ φ z) ∧
      0 < mφ ∧ (∀ z ∈ Icc (-zMid) zMid, mφ ≤ deriv φ z) ∧
      0 < βfm ∧ βfm ≤ γ ∧ βfm ≤ αφ * c ∧ 0 < kfm ∧ kfm * mφ = lipF + βfm ∧
      0 < zTail ∧ (∀ z : ℝ, zTail ≤ |z| → deriv φ z ≤ βfm / (4 * kfm)) ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))},
        IsSmoothConnectedDomain Ω →
        ∀ {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ bk : ℝ},
        HasLocalizedCylDrift Ω k x₀ → 0 ≤ bk →
        (∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ bk) →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, IsEntireCylSol Ω k f u →
        (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc 0 1) →
        (∀ {T ξ₀ q₀ : ℝ}, 0 < q₀ → q₀ ≤ η₀ →
          (∀ x ∈ closure (cylDomain Ω), φ (axialCoord x + c * T + ξ₀) - q₀ ≤ u T x) →
          zMid < -x₀ + c * T + ξ₀ - (kfm / βfm) * η₀ →
          bk * cφ * Real.exp (-αφ * (-x₀ + c * T + ξ₀ - (kfm / βfm) * η₀)) ≤ γ * q₀ →
          ∀ t ≥ T, ∀ x ∈ closure (cylDomain Ω),
            φ (axialCoord x + c * t + (ξ₀ - (kfm / βfm) * q₀)) -
              q₀ * Real.exp (-βfm * (t - T)) ≤ u t x) ∧
        (∀ {T ξ₀ q₀ : ℝ}, 0 < q₀ → q₀ ≤ η₀ →
          (∀ x ∈ closure (cylDomain Ω), u T x ≤ φ (axialCoord x + c * T + ξ₀) + q₀) →
          zMid < -x₀ + c * T + ξ₀ →
          bk * cφ * Real.exp (-αφ * (-x₀ + c * T + ξ₀)) ≤ γ * q₀ →
          ∀ t ≥ T, ∀ x ∈ closure (cylDomain Ω),
            u t x ≤ φ (axialCoord x + c * t + (ξ₀ + (kfm / βfm) * q₀)) +
              q₀ * Real.exp (-βfm * (t - T))) := by
  obtain ⟨lipF, γ, η₀, hL_pos, hγ_pos, hη₀_pos, hη₀_lt, hlip, hneg0, hneg1⟩ :=
    exists_lipschitz_and_endpoint_neg_slope hf
  obtain ⟨hc_pos, _, _, _, _, _, hφ_bot, hφ_top⟩ := isPosInvadingBistableWave_iff.mp hφ
  have hφ_c2 : ContDiff ℝ 2 φ := wave_contDiff_two hf hφ
  obtain ⟨bφ, hM_φ_pos, hM_φ_deriv, hM_φ_lip⟩ := exists_wave_deriv_bound hf hφ
  obtain ⟨αφ, cφ, hα_pos, hC_φ_pos, hα_decay⟩ := exists_exp_decay_wave_deriv hf hφ
  obtain ⟨Z₁, hZ₁⟩ := eventually_atBot.mp (hφ_bot.eventually (gt_mem_nhds hη₀_pos))
  obtain ⟨Z₂, hZ₂⟩ := eventually_atTop.mp
    (hφ_top.eventually (lt_mem_nhds (by linarith : 1 - η₀ < 1)))
  let zMid : ℝ := max (max (-Z₁) Z₂) 1
  have hZ_mid_pos : 0 < zMid := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hZ_mid_bot : ∀ z : ℝ, z ≤ -zMid → φ z ≤ η₀ := fun z hz ↦ by
    have hle : z ≤ Z₁ := by
      have : -Z₁ ≤ zMid := (le_max_left (-Z₁) Z₂).trans (le_max_left _ _)
      linarith
    exact (hZ₁ z hle).le
  have hZ_mid_top : ∀ z : ℝ, zMid ≤ z → 1 - η₀ ≤ φ z := fun z hz ↦ by
    have hge : Z₂ ≤ z := ((le_max_right (-Z₁) Z₂).trans (le_max_left _ _)).trans hz
    exact (hZ₂ z hge).le
  obtain ⟨mφ, hm_φ_pos, hm_φ_bound⟩ :=
    exists_pos_lower_bound_deriv_wave hφ (by linarith : -zMid ≤ zMid)
  let βfm : ℝ := min γ (αφ * c / 2)
  have hβ_pos : 0 < βfm := lt_min hγ_pos (by positivity)
  have hβ_le_γ : βfm ≤ γ := min_le_left _ _
  have hβ_le_αc : βfm ≤ αφ * c := by
    have h1 : βfm ≤ αφ * c / 2 := min_le_right _ _
    have h2 : 0 < αφ * c := mul_pos hα_pos hc_pos
    linarith
  let kfm : ℝ := (lipF + βfm) / mφ
  have hK_pos : 0 < kfm := div_pos (by linarith) hm_φ_pos
  have hK_eq : kfm * mφ = lipF + βfm := div_mul_cancel₀ _ hm_φ_pos.ne'
  have htol_pos : 0 < βfm / (4 * kfm) := by positivity
  obtain ⟨Z_t1, hZ_t1⟩ := eventually_atTop.mp
    ((tendsto_deriv_wave_atTop hf hφ).eventually (gt_mem_nhds htol_pos))
  obtain ⟨Z_t2, hZ_t2⟩ := eventually_atBot.mp
    ((tendsto_deriv_wave_atBot hf hφ).eventually (gt_mem_nhds htol_pos))
  let zTail : ℝ := max (max Z_t1 (-Z_t2)) 1
  have hZ_tail_pos : 0 < zTail := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hZ_tail_bound : ∀ z : ℝ, zTail ≤ |z| → deriv φ z ≤ βfm / (4 * kfm) := fun z hz ↦ by
    rcases le_or_gt 0 z with hnn | hneg
    · rw [abs_of_nonneg hnn] at hz
      have hge : Z_t1 ≤ z := ((le_max_left Z_t1 (-Z_t2)).trans (le_max_left _ _)).trans hz
      exact (hZ_t1 z hge).le
    · rw [abs_of_neg hneg] at hz
      have hle : z ≤ Z_t2 := by
        have : -Z_t2 ≤ zTail := (le_max_right Z_t1 (-Z_t2)).trans (le_max_left _ _)
        linarith
      exact (hZ_t2 z hle).le
  refine ⟨lipF, γ, η₀, bφ, αφ, cφ, zMid, mφ, βfm, kfm, zTail,
    hL_pos, hγ_pos, hη₀_pos, hη₀_lt, hlip, hneg0, hneg1, hφ_c2,
    hM_φ_pos, hM_φ_deriv, hM_φ_lip, hα_pos, hC_φ_pos, hα_decay,
    hZ_mid_pos, hZ_mid_bot, hZ_mid_top, hm_φ_pos, hm_φ_bound,
    hβ_pos, hβ_le_γ, hβ_le_αc, hK_pos, hK_eq, hZ_tail_pos, hZ_tail_bound, ?_⟩
  intro n hn Ω hΩ k x₀ bk hk hbk hk_norm u hu hb_u
  let E : WaveEnv n :=
    ⟨hn, Ω, hΩ, f, θ, φ, c, hf, hφ, k, x₀, hk, u, hu, hb_u,
      lipF, γ, η₀, bφ, αφ, cφ, bk, zMid, mφ, βfm, kfm, zTail,
      hL_pos, hγ_pos, hη₀_pos, hη₀_lt, hlip, hneg0, hneg1, hφ_c2,
      hM_φ_pos, hM_φ_deriv, hM_φ_lip, hα_pos, hC_φ_pos, hα_decay,
      hbk, hk_norm, hZ_mid_pos, hZ_mid_bot, hZ_mid_top,
      hm_φ_pos, hm_φ_bound, hβ_pos, hβ_le_γ, hβ_le_αc, hK_pos, hK_eq,
      hZ_tail_pos, hZ_tail_bound⟩
  exact ⟨fun hq0 hqle hinit hclear hdrift ↦
      fifeMcLeod_lower_barrier_aux E hq0 hqle hinit hclear hdrift,
    fun hq0 hqle hinit hclear hdrift ↦
      fifeMcLeod_upper_barrier_aux E hq0 hqle hinit hclear hdrift⟩

end FifeMcLeodBarriers

end TauCeti.PDE

end
