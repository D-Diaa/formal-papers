module

public import PaperLib.Analysis.Interpolation.Reiteration

import TauCeti.Analysis.Normed.Interpolation.Exponent

/-!
# Bramble--Scott Regularizing Decompositions and Intermediate Error Bounds

For a compatible couple `(X₀, X₁)` over `𝕜`, we develop abstract Bramble--Scott regularizing
decompositions from Peetre's `K`-functional:
1. Near-optimal extraction `u = r₀ + u₁` (`‖r₀‖ + ε ‖u₁‖ ≤ c ε^θ ‖u‖_{θ, ∞}`).
2. Unconditional `(θ, ∞)` diagonal stability of `r₀` and `u₁`.
3. Multiplicative log-convexity `‖r₀‖_{α, q} ≤ C ‖r₀‖^{1 - α/θ} ‖r₀‖_{θ, ∞}^{α/θ}`,
   reiteration `fstKMethodCouple`, and `𝒞_J(α)` bounds `‖u - u_ε‖_Y ≤ C ε^{θ - α} ‖u‖`.
4. Ordered-couple (`X₁ ↪ X₀`) logarithmic bounds `‖u₁‖_{θ, q} ≤ C_q (1 + |log ε|)^{1/q} ‖u‖`
   for `1 ≤ q < ∞` (`q = 1` and Hilbertian `θ = 1/2, q = 2`).
5. Sharpness and `[Nontrivial]` witnesses on `refl ℝ ℝ` and `weightedLp ℝ ℝ 2 2 0 1`.

## Source correspondence

- `subsec:interpolation-regularizing`, `def:interpolation-bramble-scott-decomposition`:
  `exists_kFunctional_decomposition_add`, `exists_kFunctional_decomposition_of_ne_zero`,
  `exists_kFunctional_decomposition`, `exists_kFunctional_decomposition_two_mul`,
  `exists_fstToSum_eq_of_ordered`, `norm_fstToSum_preimage_le_of_ordered`.
- `prop:interpolation-diagonal-stability`: `ofReal_rpow_neg_mul_kFunctional_le_kMethodENorm_top`,
  `KMethodSpace.kFunctional_toSum_le`, `KMethodSpace.kFunctional_toSum_top_le`,
  `KMethodSpace.exists_decomposition_top_add`, `KMethodSpace.exists_decomposition_top`,
  `KMethodSpace.exists_decomposition_top_two_mul`, `kMethodENorm_top_le_of_forall`,
  `rpow_neg_mul_kFunctional_sndToSum_le`, `rpow_neg_mul_kFunctional_fstToSum_le`,
  `kMethodENorm_sndToSum_top_le`, `kMethodENorm_fstToSum_top_le`,
  `KMethodSpace.sndToSum_mem_kMethod_top`, `KMethodSpace.fstToSum_mem_kMethod_top`,
  `KMethodSpace.norm_sndToSum_mk_top_le`, `KMethodSpace.norm_fstToSum_mk_top_le`,
  `KMethodSpace.exists_brambleScott_decomposition_top`,
  `KMethodSpace.exists_brambleScott_decomposition_top_two_mul`.
- `thm:interpolation-intermediate-regularizing-error`, `rem:interpolation-reiteration-regularizing`:
  `kMethodENorm_le_of_fstToSum_eq_split`, `kMethodENorm_le_rpow_mul_rpow_of_fstToSum_eq`,
  `KMethodSpace.norm_kMethod_le_rpow_mul_rpow_of_fstToSum_eq`, `fstKMethodCouple`,
  `fstKMethodCouple_def`, `fstKMethodCouple_embed₀`, `fstKMethodCouple_embed₁`,
  `kMethodReiterateFstEquiv`, `toSumₗ_kMethodReiterateFstEquiv`,
  `sumSpaceEmbed_toSumₗ_kMethodReiterateFstEquiv_symm`,
  `exists_intermediate_norm_sub_le_of_isClassCJ`,
  `KMethodSpace.exists_brambleScott_intermediate_norm_le`.
- `thm:interpolation-ordered-logarithmic-regularizing`: `kMethodENorm_sndToSum_ordered_le`,
  `KMethodSpace.norm_sndToSum_ordered_le`, `KMethodSpace.norm_sndToSum_ordered_one_le`,
  `KMethodSpace.norm_sndToSum_ordered_two_le`, `KMethodSpace.norm_sndToSum_ordered_half_two_le`,
  `KMethodSpace.norm_sndToSum_ordered_clm_one_le`,
  `KMethodSpace.norm_sndToSum_ordered_clm_half_two_le`.
- `ex:interpolation-regularizing-sharpness`: `not_kMethod_one_le_mul_abs_log_refl`,
  `exists_nontrivial_regularizing_witness`,
  `not_uniform_kMethod_one_le_mul_kMethod_top_weightedLp`.
-/

public noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal
namespace TauCeti.CompatibleCouple

/-! ### 1. Optimal `K`-Functional Near-Minimizer Extraction -/
section KFunctionalDecomp
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] {C : CompatibleCouple 𝕜 X₀ X₁ V}

/-- Additive-slack near-optimal `K`-functional decomposition `u = r₀ + u₁` at `t ≥ 0`. -/
theorem exists_kFunctional_decomposition_add {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η)
    (u : C.SumSpace) : ∃ (r₀ : X₀) (u₁ : X₁), C.fstToSum r₀ + C.sndToSum u₁ = u ∧
      ‖r₀‖ + t * ‖u₁‖ < C.kFunctional t u + η :=
  (kFunctional_lt_iff ht).1 (lt_add_of_pos_right _ hη)

/-- Pointwise `(θ, ∞)` domination `t ^ (-θ) K(t, u) ≤ ‖u‖_{θ, ∞}` without `T₁`. -/
theorem ofReal_rpow_neg_mul_kFunctional_le_kMethodENorm_top {θ t : ℝ} (hθ : θ ∈ Icc 0 1)
    (ht : 0 < t) (u : C.SumSpace) :
    ENNReal.ofReal (t ^ (-θ) * C.kFunctional t u) ≤ C.kMethodENorm θ ∞ u := by
  simpa [kMethodConst_top hθ] using
    kMethodConst_mul_ofReal_rpow_kFunctional_le (θ := θ) (p := ∞) ht u

section T1Decomp
variable [T1Space V]
/-- Strict multiplicative near-optimal `K`-functional decomposition for nonzero `u`. -/
theorem exists_kFunctional_decomposition_of_ne_zero {t c : ℝ} (ht : 0 < t) (hc : 1 < c)
    {u : C.SumSpace} (hu : u ≠ 0) : ∃ (r₀ : X₀) (u₁ : X₁), C.fstToSum r₀ + C.sndToSum u₁ = u ∧
      ‖r₀‖ + t * ‖u₁‖ < c * C.kFunctional t u :=
  (kFunctional_lt_iff ht.le).1 <| lt_mul_of_one_lt_left (lt_of_le_of_ne
    (kFunctional_nonneg ht.le) fun h ↦ hu ((kFunctional_eq_zero_iff ht).1 h.symm)) hc

/-- Multiplicative near-optimal `K`-functional decomposition (`t > 0`, `c > 1`). -/
theorem exists_kFunctional_decomposition {t c : ℝ} (ht : 0 < t) (hc : 1 < c) (u : C.SumSpace) :
    ∃ (r₀ : X₀) (u₁ : X₁), C.fstToSum r₀ + C.sndToSum u₁ = u ∧
      ‖r₀‖ + t * ‖u₁‖ ≤ c * C.kFunctional t u := by
  by_cases hu : u = 0
  · exact ⟨0, 0, by simp [hu], by simp [hu, kFunctional_zero ht.le]⟩
  · exact let ⟨r₀, u₁, hs, hl⟩ := exists_kFunctional_decomposition_of_ne_zero ht hc hu
      ⟨r₀, u₁, hs, hl.le⟩

/-- Factor-`2` near-optimal `K`-functional decomposition `‖r₀‖ + t ‖u₁‖ ≤ 2 K(t, u)`. -/
theorem exists_kFunctional_decomposition_two_mul {t : ℝ} (ht : 0 < t) (u : C.SumSpace) :
    ∃ (r₀ : X₀) (u₁ : X₁), C.fstToSum r₀ + C.sndToSum u₁ = u ∧
      ‖r₀‖ + t * ‖u₁‖ ≤ 2 * C.kFunctional t u :=
  exists_kFunctional_decomposition ht one_lt_two u

namespace KMethodSpace
/-- Pointwise `K`-functional bound `K(t, u) ≤ c_{θ, q}⁻¹ t^θ ‖u‖_{θ, q}` for `t > 0`. -/
theorem kFunctional_toSum_le {θ t : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (ht : 0 < t)
    (u : C.KMethodSpace θ q) :
    C.kFunctional t (toSum u) ≤ (kMethodConst θ q).toReal⁻¹ * t ^ θ * ‖u‖ := by
  have h := mul_le_mul_of_nonneg_left (rpow_mul_kFunctional_le_norm u ht)
    (Real.rpow_nonneg ht.le θ)
  rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul] at h
  rw [toSum_apply]; exact h.trans_eq (by ring)

/-- Pointwise `K`-functional bound `K(t, u) ≤ t^θ ‖u‖_{θ, ∞}` for `θ ∈ [0, 1]`, `t > 0`. -/
theorem kFunctional_toSum_top_le {θ t : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    (u : C.KMethodSpace θ ∞) : C.kFunctional t (toSum u) ≤ t ^ θ * ‖u‖ := by
  simpa [kMethodConst_top hθ] using kFunctional_toSum_le ht u

private theorem rpow_neg_kFunctional_top_le {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (u : C.KMethodSpace θ ∞) {r : ℝ} (hr : 0 < r) :
    r ^ (-θ) * C.kFunctional r (toSum u) ≤ ‖u‖ := by
  simpa [kMethodConst_top hθ] using rpow_mul_kFunctional_le_norm u hr

/-- Additive-slack Bramble--Scott decomposition in `(X₀, X₁)_{θ, ∞}` (`θ ∈ [0, 1]`). -/
theorem exists_decomposition_top_add {θ t η : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t) (hη : 0 < η)
    (u : C.KMethodSpace θ ∞) : ∃ (r₀ : X₀) (u₁ : X₁),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ + t * ‖u₁‖ < t ^ θ * ‖u‖ + η :=
  have ⟨r₀, u₁, hs, hl⟩ := exists_kFunctional_decomposition_add ht.le hη (toSum u)
  ⟨r₀, u₁, hs, hl.trans_le (by gcongr; exact kFunctional_toSum_top_le hθ ht u)⟩

/-- Optimal multiplicative Bramble--Scott decomposition in `(X₀, X₁)_{θ, ∞}`. -/
theorem exists_decomposition_top {θ t c : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t) (hc : 1 < c)
    (u : C.KMethodSpace θ ∞) : ∃ (r₀ : X₀) (u₁ : X₁),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ + t * ‖u₁‖ ≤ c * t ^ θ * ‖u‖ ∧
        ‖r₀‖ ≤ c * t ^ θ * ‖u‖ ∧ ‖u₁‖ ≤ c * t ^ (θ - 1) * ‖u‖ := by
  obtain ⟨r₀, u₁, hsum, hK⟩ := exists_kFunctional_decomposition ht hc (toSum u)
  have hc' : ‖r₀‖ + t * ‖u₁‖ ≤ c * t ^ θ * ‖u‖ := hK.trans <| (mul_le_mul_of_nonneg_left
    (kFunctional_toSum_top_le hθ ht u) (zero_le_one.trans hc.le)).trans_eq (by ring)
  exact ⟨r₀, u₁, hsum, hc', (le_add_of_nonneg_right (by positivity)).trans hc',
    (inv_mul_cancel_left₀ ht.ne' _).symm.trans_le <| (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (norm_nonneg r₀)).trans hc') (inv_nonneg.2 ht.le)).trans_eq
      (by rw [Real.rpow_sub_one ht.ne']; ring)⟩

/-- Factor-`2` Bramble--Scott decomposition in `(X₀, X₁)_{θ, ∞}` (`θ ∈ [0, 1]`, `t > 0`). -/
theorem exists_decomposition_top_two_mul {θ t : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    (u : C.KMethodSpace θ ∞) : ∃ (r₀ : X₀) (u₁ : X₁),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ + t * ‖u₁‖ ≤ 2 * t ^ θ * ‖u‖ ∧
        ‖r₀‖ ≤ 2 * t ^ θ * ‖u‖ ∧ ‖u₁‖ ≤ 2 * t ^ (θ - 1) * ‖u‖ :=
  exists_decomposition_top hθ ht one_lt_two u
end KMethodSpace
end T1Decomp
end KFunctionalDecomp

/-! ### 2. Bramble--Scott `(θ, ∞)` Diagonal Stability -/
section DiagonalStability
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] {C : CompatibleCouple 𝕜 X₀ X₁ V}

private theorem nonneg_of_forall_kFunctional_le {θ U : ℝ} {u : C.SumSpace}
    (hU : ∀ r > 0, r ^ (-θ) * C.kFunctional r u ≤ U) : 0 ≤ U :=
  (mul_nonneg (Real.rpow_nonneg zero_le_one _) (kFunctional_nonneg zero_le_one)).trans
    (hU 1 one_pos)

private theorem kFunctional_sndToSum_le_add_norm {s : ℝ} (hs : 0 ≤ s) {r₀ : X₀} {u₁ : X₁}
    {u : C.SumSpace} (hsum : C.fstToSum r₀ + C.sndToSum u₁ = u) :
    C.kFunctional s (C.sndToSum u₁) ≤ C.kFunctional s u + ‖r₀‖ := by
  rw [show C.sndToSum u₁ = u + C.fstToSum (-r₀) by rw [← hsum, map_neg]; abel]
  refine (kFunctional_add_le hs u _).trans ?_; gcongr
  simpa using C.kFunctional_fstToSum_le hs (-r₀)

/-- Converting a uniform pointwise `s ^ (-θ) K(s, w) ≤ B` bound into `kMethodENorm θ ∞`. -/
theorem kMethodENorm_top_le_of_forall (θ : ℝ) {w : C.SumSpace} {B : ℝ}
    (h : ∀ s > 0, s ^ (-θ) * C.kFunctional s w ≤ B) :
    C.kMethodENorm θ ∞ w ≤ ENNReal.ofReal B := by
  rw [kMethodENorm_def, eLpNorm_exponent_top (aestronglyMeasurable_rpow_neg_mul_kFunctional θ w)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_; filter_upwards [ae_pos_multHaar] with s hs
  rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (kFunctional_nonneg hs.le))]
  exact ENNReal.ofReal_le_ofReal (h s hs)

/-- Pointwise `(θ, ∞)` stability for the regular component `u₁` (`θ ∈ [0, 1]`). -/
theorem rpow_neg_mul_kFunctional_sndToSum_le {θ t s M₀ M₁ U : ℝ} (hθ : θ ∈ Icc 0 1)
    (ht : 0 < t) (hs : 0 < s) {r₀ : X₀} {u₁ : X₁} {u : C.SumSpace}
    (hsum : C.fstToSum r₀ + C.sndToSum u₁ = u)
    (hU : ∀ r > 0, r ^ (-θ) * C.kFunctional r u ≤ U) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) :
    s ^ (-θ) * C.kFunctional s (C.sndToSum u₁) ≤ max M₁ (U + M₀) := by
  rcases le_or_gt s t with hst | hts
  · have := Real.rpow_le_rpow hs.le hst (sub_nonneg.2 hθ.2)
    refine le_trans ?_ (le_max_left _ _)
    calc s ^ (-θ) * C.kFunctional s (C.sndToSum u₁)
        ≤ s ^ (1 - θ) * ‖u₁‖ := (mul_le_mul_of_nonneg_left (C.kFunctional_sndToSum_le hs.le u₁)
          (by positivity)).trans_eq
            (by rw [← mul_assoc, ← Real.rpow_add_one hs.ne', sub_eq_neg_add])
      _ ≤ t ^ (1 - θ) * (M₁ * t ^ (θ - 1)) := by gcongr
      _ = M₁ := by rw [mul_left_comm, ← Real.rpow_add ht,
          show 1 - θ + (θ - 1) = 0 by ring, Real.rpow_zero, mul_one]
  · have hk := kFunctional_sndToSum_le_add_norm hs.le hsum
    have := Real.rpow_le_rpow_of_nonpos ht hts.le (neg_nonpos.2 hθ.1)
    refine le_trans ?_ (le_max_right _ _)
    calc s ^ (-θ) * C.kFunctional s (C.sndToSum u₁)
        ≤ s ^ (-θ) * C.kFunctional s u + s ^ (-θ) * ‖r₀‖ :=
          (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (mul_add _ _ _)
      _ ≤ U + t ^ (-θ) * (M₀ * t ^ θ) := by gcongr; exact hU s hs
      _ = U + M₀ := by rw [mul_left_comm, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
          mul_one]

/-- Pointwise `(θ, ∞)` stability for the residual component `r₀` (`θ ∈ [0, 1]`). -/
theorem rpow_neg_mul_kFunctional_fstToSum_le {θ t s M₀ M₁ U : ℝ} (hθ : θ ∈ Icc 0 1)
    (ht : 0 < t) (hs : 0 < s) {r₀ : X₀} {u₁ : X₁} {u : C.SumSpace}
    (hsum : C.fstToSum r₀ + C.sndToSum u₁ = u)
    (hU : ∀ r > 0, r ^ (-θ) * C.kFunctional r u ≤ U) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) :
    s ^ (-θ) * C.kFunctional s (C.fstToSum r₀) ≤ max (U + M₁) M₀ := by
  have hsym := rpow_neg_mul_kFunctional_sndToSum_le (C := C.symm)
    ⟨sub_nonneg.2 hθ.2, sub_le_self 1 hθ.1⟩ (inv_pos.2 ht) (inv_pos.2 hs)
    (show C.symm.fstToSum u₁ + C.symm.sndToSum r₀ = C.sumSpaceSymm u by
      rw [← hsum, map_add, sumSpaceSymm_fstToSum, sumSpaceSymm_sndToSum, add_comm])
    (fun r hr ↦ by
      have hke := C.kFunctional_eq_mul_symm (inv_pos.2 hr) u; rw [inv_inv] at hke
      rw [show r ^ (-(1 - θ)) = (r⁻¹) ^ (-θ) * r⁻¹ by
        rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg, ← div_eq_mul_inv,
          ← Real.rpow_sub_one hr.ne', show θ - 1 = -(1 - θ) by ring], mul_assoc, ← hke]
      exact hU r⁻¹ (inv_pos.2 hr))
    (hu₁.trans_eq (by rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; ring_nf))
    (hr₀.trans_eq (by rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; ring_nf))
  have hkr := C.kFunctional_eq_mul_symm hs (C.fstToSum r₀); rw [sumSpaceSymm_fstToSum] at hkr
  rw [hkr, ← mul_assoc, show s ^ (-θ) * s = (s⁻¹) ^ (-(1 - θ)) by
    rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_neg, ← Real.rpow_add_one hs.ne',
      sub_eq_neg_add], max_comm]
  exact hsym

/-- Extended `(θ, ∞)` stability of the regularizing component `C.sndToSum u₁`. -/
theorem kMethodENorm_sndToSum_top_le {θ t M₀ M₁ U : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    {r₀ : X₀} {u₁ : X₁} {u : C.SumSpace} (hsum : C.fstToSum r₀ + C.sndToSum u₁ = u)
    (hU : ∀ r > 0, r ^ (-θ) * C.kFunctional r u ≤ U) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) :
    C.kMethodENorm θ ∞ (C.sndToSum u₁) ≤ ENNReal.ofReal (max M₁ (U + M₀)) :=
  kMethodENorm_top_le_of_forall θ fun _ hs ↦
    rpow_neg_mul_kFunctional_sndToSum_le hθ ht hs hsum hU hr₀ hu₁

/-- Extended `(θ, ∞)` stability of the residual component `C.fstToSum r₀`. -/
theorem kMethodENorm_fstToSum_top_le {θ t M₀ M₁ U : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    {r₀ : X₀} {u₁ : X₁} {u : C.SumSpace} (hsum : C.fstToSum r₀ + C.sndToSum u₁ = u)
    (hU : ∀ r > 0, r ^ (-θ) * C.kFunctional r u ≤ U) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) :
    C.kMethodENorm θ ∞ (C.fstToSum r₀) ≤ ENNReal.ofReal (max (U + M₁) M₀) :=
  kMethodENorm_top_le_of_forall θ fun _ hs ↦
    rpow_neg_mul_kFunctional_fstToSum_le hθ ht hs hsum hU hr₀ hu₁

namespace KMethodSpace
variable [T1Space V]
/-- Regularizing component `C.sndToSum u₁` lies in `(X₀, X₁)_{θ, ∞}`. -/
theorem sndToSum_mem_kMethod_top {θ t M₀ M₁ : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    {r₀ : X₀} {u₁ : X₁} {u : C.KMethodSpace θ ∞}
    (hsum : C.fstToSum r₀ + C.sndToSum u₁ = toSum u) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) : C.sndToSum u₁ ∈ C.kMethod θ ∞ :=
  mem_kMethod_iff.2 <| (kMethodENorm_sndToSum_top_le hθ ht hsum
    (fun _ hr ↦ rpow_neg_kFunctional_top_le hθ u hr) hr₀ hu₁).trans_lt ENNReal.ofReal_lt_top

/-- Residual component `C.fstToSum r₀` lies in `(X₀, X₁)_{θ, ∞}`. -/
theorem fstToSum_mem_kMethod_top {θ t M₀ M₁ : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    {r₀ : X₀} {u₁ : X₁} {u : C.KMethodSpace θ ∞}
    (hsum : C.fstToSum r₀ + C.sndToSum u₁ = toSum u) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) : C.fstToSum r₀ ∈ C.kMethod θ ∞ :=
  mem_kMethod_iff.2 <| (kMethodENorm_fstToSum_top_le hθ ht hsum
    (fun _ hr ↦ rpow_neg_kFunctional_top_le hθ u hr) hr₀ hu₁).trans_lt ENNReal.ofReal_lt_top

/-- Norm stability `‖u₁‖_{(X₀, X₁)_{θ, ∞}} ≤ max M₁ (‖u‖ + M₀)`. -/
theorem norm_sndToSum_mk_top_le {θ t M₀ M₁ : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    {r₀ : X₀} {u₁ : X₁} {u : C.KMethodSpace θ ∞}
    (hsum : C.fstToSum r₀ + C.sndToSum u₁ = toSum u) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) (hmem : C.sndToSum u₁ ∈ C.kMethod θ ∞ :=
      sndToSum_mem_kMethod_top hθ ht hsum hr₀ hu₁) :
    ‖mk (C.sndToSum u₁) hmem‖ ≤ max M₁ (‖u‖ + M₀) := by
  have h (s : ℝ) (hs : 0 < s) := rpow_neg_mul_kFunctional_sndToSum_le hθ ht hs hsum
    (fun _ hr ↦ rpow_neg_kFunctional_top_le hθ u hr) hr₀ hu₁
  rw [norm_mk]; exact ENNReal.toReal_le_of_le_ofReal (nonneg_of_forall_kFunctional_le h)
    (kMethodENorm_top_le_of_forall θ h)

/-- Residual norm stability `‖r₀‖_{(X₀, X₁)_{θ, ∞}} ≤ max (‖u‖ + M₁) M₀`. -/
theorem norm_fstToSum_mk_top_le {θ t M₀ M₁ : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    {r₀ : X₀} {u₁ : X₁} {u : C.KMethodSpace θ ∞}
    (hsum : C.fstToSum r₀ + C.sndToSum u₁ = toSum u) (hr₀ : ‖r₀‖ ≤ M₀ * t ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * t ^ (θ - 1)) (hmem : C.fstToSum r₀ ∈ C.kMethod θ ∞ :=
      fstToSum_mem_kMethod_top hθ ht hsum hr₀ hu₁) :
    ‖mk (C.fstToSum r₀) hmem‖ ≤ max (‖u‖ + M₁) M₀ := by
  have h (s : ℝ) (hs : 0 < s) := rpow_neg_mul_kFunctional_fstToSum_le hθ ht hs hsum
    (fun _ hr ↦ rpow_neg_kFunctional_top_le hθ u hr) hr₀ hu₁
  rw [norm_mk]; exact ENNReal.toReal_le_of_le_ofReal (nonneg_of_forall_kFunctional_le h)
    (kMethodENorm_top_le_of_forall θ h)

/-- Full Bramble--Scott decomposition in `(X₀, X₁)_{θ, ∞}` with `(1 + c) ‖u‖` stability. -/
theorem exists_brambleScott_decomposition_top {θ t c : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    (hc : 1 < c) (u : C.KMethodSpace θ ∞) : ∃ (r₀ : X₀) (u₁ : X₁)
      (hr₀_mem : C.fstToSum r₀ ∈ C.kMethod θ ∞) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod θ ∞),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ c * t ^ θ * ‖u‖ ∧
        ‖u₁‖ ≤ c * t ^ (θ - 1) * ‖u‖ ∧ ‖mk (C.fstToSum r₀) hr₀_mem‖ ≤ (1 + c) * ‖u‖ ∧
        ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤ (1 + c) * ‖u‖ := by
  obtain ⟨r₀, u₁, hsum, _, hr₀, hu₁⟩ := exists_decomposition_top hθ ht hc u
  have hr₀' : ‖r₀‖ ≤ (c * ‖u‖) * t ^ θ := hr₀.trans_eq (by ring)
  have hu₁' : ‖u₁‖ ≤ (c * ‖u‖) * t ^ (θ - 1) := hu₁.trans_eq (by ring)
  have hmax : max (c * ‖u‖) (‖u‖ + c * ‖u‖) ≤ (1 + c) * ‖u‖ :=
    max_le (by linarith [norm_nonneg u]) (le_of_eq (by ring))
  exact ⟨r₀, u₁, fstToSum_mem_kMethod_top hθ ht hsum hr₀' hu₁',
    sndToSum_mem_kMethod_top hθ ht hsum hr₀' hu₁', hsum, hr₀, hu₁,
    (norm_fstToSum_mk_top_le hθ ht hsum hr₀' hu₁').trans (by rw [max_comm]; exact hmax),
    (norm_sndToSum_mk_top_le hθ ht hsum hr₀' hu₁').trans hmax⟩

/-- Factor-`2` Bramble--Scott stable decomposition with `3 ‖u‖_{θ, ∞}` stability. -/
theorem exists_brambleScott_decomposition_top_two_mul {θ t : ℝ} (hθ : θ ∈ Icc 0 1) (ht : 0 < t)
    (u : C.KMethodSpace θ ∞) : ∃ (r₀ : X₀) (u₁ : X₁)
      (hr₀_mem : C.fstToSum r₀ ∈ C.kMethod θ ∞) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod θ ∞),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ 2 * t ^ θ * ‖u‖ ∧
        ‖u₁‖ ≤ 2 * t ^ (θ - 1) * ‖u‖ ∧ ‖mk (C.fstToSum r₀) hr₀_mem‖ ≤ 3 * ‖u‖ ∧
        ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤ 3 * ‖u‖ := by
  simpa [show (1 : ℝ) + 2 = 3 by norm_num] using
    exists_brambleScott_decomposition_top hθ ht one_lt_two u
end KMethodSpace
end DiagonalStability

/-! ### 3. Multiplicative Log-Convexity and Intermediate Error Estimates -/
section IntermediateError
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] {C : CompatibleCouple 𝕜 X₀ X₁ V}

private theorem aesm_rpow_ind {S : Set ℝ} (hS : MeasurableSet S) (μ : ℝ) :
    AEStronglyMeasurable (S.indicator fun s : ℝ ↦ s ^ μ) multHaar :=
  ((continuousOn_id.rpow_const fun _ hs ↦ Or.inl (ne_of_gt hs)).aestronglyMeasurable_multHaar
    ).indicator hS

private theorem eLpNorm_rpow_Ioc_le {μ : ℝ} (hμ : 0 < μ) {q : ℝ≥0∞} (hq0 : q ≠ 0) {t : ℝ}
    (ht : 0 < t) : eLpNorm (fun s : ℝ ↦ s ^ μ) q (multHaar.restrict (Ioc 0 t)) ≤
      ENNReal.ofReal ((μ * q.toReal) ^ (-q.toReal⁻¹) * t ^ μ) := by
  have h1 : eLpNorm ((Ioc (0 : ℝ) 1).indicator (fun s : ℝ ↦ s ^ μ)) q multHaar ≤
      ENNReal.ofReal ((μ * q.toReal) ^ (-q.toReal⁻¹)) := by
    have hpre : Real.exp ⁻¹' Ioc 0 1 = Iic 0 := by ext x; simp [Real.exp_pos]
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ s ^ μ)
        (Measure.map Real.exp (volume.restrict (Iic 0))) := by
      rw [← hpre, ← Measure.restrict_map Real.measurable_exp measurableSet_Ioc, map_volume_exp]
      exact ((continuousOn_id.rpow_const fun _ hs ↦
        Or.inl (ne_of_gt hs)).aestronglyMeasurable_multHaar).restrict
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
      ← map_volume_exp, Measure.restrict_map Real.measurable_exp measurableSet_Ioc, hpre,
      eLpNorm_map_measure hm Real.measurable_exp.aemeasurable]
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [ENNReal.toReal_top, mul_zero, inv_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
        eLpNorm_exponent_top (hm.comp_aemeasurable Real.measurable_exp.aemeasurable)]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Function.comp_apply, Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
      exact Real.rpow_le_one (Real.exp_pos x).le (Real.exp_le_one_iff.2 hx) hμ.le
    · have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (hm.comp_aemeasurable Real.measurable_exp.aemeasurable),
        show (fun x : ℝ ↦ ‖((fun s : ℝ ↦ s ^ μ) ∘ Real.exp) x‖ₑ ^ q.toReal) =
          fun x ↦ ENNReal.ofReal (Real.exp ((μ * q.toReal) * x)) by
            ext x; rw [Function.comp_apply, Real.eNorm_of_nonneg (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← Real.exp_mul, ← Real.exp_mul]
            congr 2; ring,
        lintegral_Iic_ofReal_exp_mul (mul_pos hμ hr), ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), one_div]
  have hind : (Ioc 0 t).indicator (fun s : ℝ ↦ s ^ μ) =
      (t ^ μ) • (((Ioc (0 : ℝ) 1).indicator (fun s : ℝ ↦ s ^ μ)) ∘ (t⁻¹ * ·)) := by
    ext s; simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs, indicator_of_mem (show t⁻¹ * s ∈ Ioc 0 1 from
        ⟨mul_pos (inv_pos.2 ht) hs.1, (inv_mul_le_iff₀ ht).2 (by simpa using hs.2)⟩),
        Real.mul_rpow (inv_nonneg.2 ht.le) hs.1.le, Real.inv_rpow ht.le, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    · rw [indicator_of_notMem hs, indicator_of_notMem (show t⁻¹ * s ∉ Ioc 0 1 from fun h ↦ hs
        ⟨pos_of_mul_pos_right h.1 (inv_nonneg.2 ht.le),
          ((inv_mul_le_iff₀ ht).1 h.2).trans_eq (mul_one t)⟩), mul_zero]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet, hind,
    eLpNorm_const_smul, eLpNorm_comp_measurePreserving (aesm_rpow_ind measurableSet_Ioc μ)
      ⟨measurable_const_mul t⁻¹, map_multHaar_mul_left (inv_pos.2 ht)⟩,
    Real.eNorm_of_nonneg (by positivity)]
  exact (mul_le_mul_right h1 _).trans_eq (by rw [mul_comm, ENNReal.ofReal_mul (by positivity)])

private theorem eLpNorm_smul_ind_Ioc_le {c μ T : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) (hT : 0 < T)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    eLpNorm ((Ioc 0 T).indicator fun s : ℝ ↦ c * s ^ μ) q multHaar ≤
      ENNReal.ofReal (((μ * q.toReal) ^ (-q.toReal⁻¹) * T ^ μ) * c) := by
  rw [show ((Ioc 0 T).indicator fun s : ℝ ↦ c * s ^ μ) =
      c • (Ioc 0 T).indicator fun s : ℝ ↦ s ^ μ by ext s; by_cases hs : s ∈ Ioc 0 T <;> simp [hs],
    eLpNorm_const_smul, Real.eNorm_of_nonneg hc,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
  exact (mul_le_mul_right (eLpNorm_rpow_Ioc_le hμ hq0 hT) _).trans_eq
    (by rw [← ENNReal.ofReal_mul hc, mul_comm])

private theorem eLpNorm_smul_ind_neg_le {S : Set ℝ} (hS : MeasurableSet S) {t c μ : ℝ}
    (ht : 0 < t) (hSt : S ⊆ Ici t) (hc : 0 ≤ c) (hμ : 0 < μ) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    eLpNorm (S.indicator fun s : ℝ ↦ c * s ^ (-μ)) q multHaar ≤
      ENNReal.ofReal (((μ * q.toReal) ^ (-q.toReal⁻¹) * t ^ (-μ)) * c) := by
  have hind : (Ici t).indicator (fun s : ℝ ↦ s ^ (-μ)) =
      ((Ioc 0 t⁻¹).indicator (fun s : ℝ ↦ s ^ μ)) ∘ Inv.inv := by
    ext s; by_cases hs : s ∈ Ici t
    · rw [indicator_of_mem hs, Function.comp_apply, indicator_of_mem
        (show s⁻¹ ∈ Ioc 0 t⁻¹ from ⟨inv_pos.2 (ht.trans_le hs), inv_anti₀ ht hs⟩),
        Real.inv_rpow (ht.trans_le hs).le, Real.rpow_neg (ht.trans_le hs).le]
    · rw [indicator_of_notMem hs, Function.comp_apply, indicator_of_notMem
        (show s⁻¹ ∉ Ioc 0 t⁻¹ from fun h ↦ hs (mem_Ici.2 ((inv_le_inv₀ (inv_pos.1 h.1) ht).1 h.2)))]
  rw [show (S.indicator fun s : ℝ ↦ c * s ^ (-μ)) = c • S.indicator fun s : ℝ ↦ s ^ (-μ) by
      ext s; by_cases hs : s ∈ S <;> simp [hs], eLpNorm_const_smul, Real.eNorm_of_nonneg hc,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  refine (mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono hSt le_rfl
    (μ := multHaar))).trans ?_) _).trans_eq (by rw [← ENNReal.ofReal_mul hc, mul_comm])
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet, hind,
    eLpNorm_comp_measurePreserving (aesm_rpow_ind measurableSet_Ioc μ)
      ⟨measurable_inv, map_multHaar_inv⟩,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
  exact (eLpNorm_rpow_Ioc_le hμ hq0 (inv_pos.2 ht)).trans_eq
    (by rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le])

/-- Cutoff split estimate (`0 < α < θ`, `1 ≤ q`, `T > 0`) for `u = C.fstToSum r₀`. -/
theorem kMethodENorm_le_of_fstToSum_eq_split {α θ T M₀ M₁ : ℝ} {q : ℝ≥0∞}
    (hα : 0 < α) (hαθ : α < θ) (hq : 1 ≤ q) (hT : 0 < T) {r₀ : X₀} {u : C.SumSpace}
    (hu_eq : C.fstToSum r₀ = u) (hM₀ : ‖r₀‖ ≤ M₀)
    (hM₁ : ∀ s > 0, s ^ (-θ) * C.kFunctional s u ≤ M₁) :
    C.kMethodENorm α q u ≤ ENNReal.ofReal
      (((θ - α) * q.toReal) ^ (-q.toReal⁻¹) * T ^ (θ - α) * M₁ +
        (α * q.toReal) ^ (-q.toReal⁻¹) * T ^ (-α) * M₀) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg r₀).trans hM₀
  have hM₁_nn : 0 ≤ M₁ := nonneg_of_forall_kFunctional_le hM₁
  set g₁ : ℝ → ℝ := (Ioc 0 T).indicator fun s ↦ M₁ * s ^ (θ - α)
  set g₂ : ℝ → ℝ := (Ioi T).indicator fun s ↦ M₀ * s ^ (-α)
  have hmono : C.kMethodENorm α q u ≤ eLpNorm (g₁ + g₂) q multHaar := by
    rw [kMethodENorm_def]
    refine eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_neg_mul_kFunctional α u) ?_
    filter_upwards [ae_pos_multHaar] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (kFunctional_nonneg hs.le)),
      Pi.add_apply]
    have hg1 : 0 ≤ g₁ s := indicator_nonneg (s := Ioc 0 T)
      (fun _ hx ↦ mul_nonneg hM₁_nn (Real.rpow_nonneg hx.1.le _)) s
    have hg2 : 0 ≤ g₂ s := indicator_nonneg (s := Ioi T)
      (fun _ hx ↦ mul_nonneg hM₀_nn (Real.rpow_nonneg (hT.trans hx).le _)) s
    rcases le_or_gt s T with hsT | hTs
    · have h1 : s ^ (-α) * C.kFunctional s u ≤ M₁ * s ^ (θ - α) := by
        rw [show s ^ (-α) = s ^ (θ - α) * s ^ (-θ) by rw [← Real.rpow_add hs]; ring_nf,
          mul_assoc, mul_comm M₁]; gcongr; exact hM₁ s hs
      have hg : g₁ s = M₁ * s ^ (θ - α) := by
        dsimp [g₁]; rw [indicator_of_mem (mem_Ioc.2 ⟨hs, hsT⟩)]
      linarith
    · have h2 := (mul_le_mul_of_nonneg_left (hu_eq ▸ (C.kFunctional_fstToSum_le hs.le r₀).trans
        hM₀) (Real.rpow_nonneg hs.le (-α))).trans_eq (mul_comm _ _)
      have hg : g₂ s = M₀ * s ^ (-α) := by dsimp [g₂]; rw [indicator_of_mem (mem_Ioi.2 hTs)]
      linarith
  exact hmono.trans ((eLpNorm_add_le hq).trans <| (add_le_add
    (eLpNorm_smul_ind_Ioc_le hM₁_nn (sub_pos.2 hαθ) hT hq0 (q := q))
    (eLpNorm_smul_ind_neg_le measurableSet_Ioi hT Ioi_subset_Ici_self hM₀_nn hα hq0 (q := q))
    ).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]))

private theorem kMethodENorm_eq_zero_of_forall_kFunctional {α : ℝ} {q : ℝ≥0∞} {u : C.SumSpace}
    (h : ∀ s > 0, C.kFunctional s u = 0) : C.kMethodENorm α q u ≤ 0 := by
  rw [kMethodENorm_def]
  refine (eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_neg_mul_kFunctional α u) (g := 0)
    ?_).trans_eq eLpNorm_zero
  filter_upwards [ae_pos_multHaar] with s hs; simp [h s hs]

/-- **Multiplicative log-convexity inequality** (`0 < α < θ`, `1 ≤ q ≤ ∞`) for
`u = C.fstToSum r₀`. -/
theorem kMethodENorm_le_rpow_mul_rpow_of_fstToSum_eq {α θ M₀ M₁ : ℝ} {q : ℝ≥0∞}
    (hα : 0 < α) (hαθ : α < θ) (hq : 1 ≤ q) {r₀ : X₀} {u : C.SumSpace}
    (hu_eq : C.fstToSum r₀ = u) (hM₀ : ‖r₀‖ ≤ M₀)
    (hM₁ : ∀ s > 0, s ^ (-θ) * C.kFunctional s u ≤ M₁) :
    C.kMethodENorm α q u ≤ ENNReal.ofReal
      ((((θ - α) * q.toReal) ^ (-q.toReal⁻¹) + (α * q.toReal) ^ (-q.toReal⁻¹)) *
        M₀ ^ (1 - α / θ) * M₁ ^ (α / θ)) := by
  have hθ : 0 < θ := hα.trans hαθ
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg r₀).trans hM₀
  have hM₁_nn : 0 ≤ M₁ := nonneg_of_forall_kFunctional_le hM₁
  rcases eq_or_lt_of_le hM₀_nn with rfl | hM₀_pos
  · exact (kMethodENorm_eq_zero_of_forall_kFunctional fun s hs ↦ le_antisymm
      (hu_eq ▸ (C.kFunctional_fstToSum_le hs.le r₀).trans
        (le_antisymm hM₀ (norm_nonneg r₀)).le) (kFunctional_nonneg hs.le)).trans bot_le
  rcases eq_or_lt_of_le hM₁_nn with rfl | hM₁_pos
  · exact (kMethodENorm_eq_zero_of_forall_kFunctional fun s hs ↦ (mul_eq_zero.1 (le_antisymm
      (hM₁ s hs) (mul_nonneg (Real.rpow_nonneg hs.le _) (kFunctional_nonneg hs.le)))).resolve_left
      (Real.rpow_pos_of_pos hs (-θ)).ne').trans bot_le
  set T : ℝ := (M₀ / M₁) ^ θ⁻¹; have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hM₀_pos hM₁_pos) _
  have h1 : T ^ (θ - α) * M₁ = M₀ ^ (1 - α / θ) * M₁ ^ (α / θ) := by
    rw [show T ^ (θ - α) = (M₀ / M₁) ^ (1 - α / θ) by
        rw [← Real.rpow_mul (div_pos hM₀_pos hM₁_pos).le]; congr 1; field_simp,
      Real.div_rpow hM₀_nn hM₁_nn, div_eq_mul_inv, ← Real.rpow_neg hM₁_nn, mul_assoc]
    conv_lhs => rhs; rhs; rw [← Real.rpow_one M₁]
    rw [← Real.rpow_add hM₁_pos]; congr 2; ring
  have h2 : T ^ (-α) * M₀ = M₀ ^ (1 - α / θ) * M₁ ^ (α / θ) := by
    rw [show T ^ (-α) = (M₀ / M₁) ^ (-(α / θ)) by
        rw [← Real.rpow_mul (div_pos hM₀_pos hM₁_pos).le]; congr 1; ring,
      Real.div_rpow hM₀_nn hM₁_nn, div_eq_mul_inv, ← Real.rpow_neg hM₁_nn, neg_neg,
      mul_right_comm _ (M₁ ^ (α / θ))]
    conv_lhs => lhs; rhs; rw [← Real.rpow_one M₀]
    rw [← Real.rpow_add hM₀_pos]; congr 2; ring
  refine (kMethodENorm_le_of_fstToSum_eq_split hα hαθ hq hT hu_eq hM₀ hM₁).trans_eq ?_
  rw [mul_assoc _ (T ^ (θ - α)), h1, mul_assoc _ (T ^ (-α)), h2]; congr 1; ring

section ReiterationCouple
variable (C)
/-- Endpoint-to-interpolation compatible couple `(X₀, (X₀, X₁)_{θ, q₁})` inside `X₀ + X₁`. -/
def fstKMethodCouple (θ : ℝ) (q₁ : ℝ≥0∞) [T1Space V] [Fact (1 ≤ q₁)] :
    CompatibleCouple 𝕜 X₀ (C.KMethodSpace θ q₁) C.SumSpace :=
  ⟨C.fstToSum, KMethodSpace.toSum, C.fstToSum_injective, KMethodSpace.toSum_injective⟩

/-- Definitional unfolding of `fstKMethodCouple`. -/
theorem fstKMethodCouple_def (θ : ℝ) (q₁ : ℝ≥0∞) [T1Space V] [Fact (1 ≤ q₁)] :
    C.fstKMethodCouple θ q₁ =
      ⟨C.fstToSum, KMethodSpace.toSum, C.fstToSum_injective, KMethodSpace.toSum_injective⟩ :=
  (rfl)

@[simp, grind =] theorem fstKMethodCouple_embed₀ (θ : ℝ) (q₁ : ℝ≥0∞) [T1Space V]
    [Fact (1 ≤ q₁)] : (C.fstKMethodCouple θ q₁).embed₀ = C.fstToSum := (rfl)

@[simp, grind =] theorem fstKMethodCouple_embed₁ (θ : ℝ) (q₁ : ℝ≥0∞) [T1Space V]
    [Fact (1 ≤ q₁)] : (C.fstKMethodCouple θ q₁).embed₁ = KMethodSpace.toSum := (rfl)

private def KMethodSpace.reparamEquiv {θ₁ θ₂ : ℝ} (h : θ₁ = θ₂) (q : ℝ≥0∞) [T1Space V]
    [Fact (1 ≤ q)] : C.KMethodSpace θ₁ q ≃L[𝕜] C.KMethodSpace θ₂ q where
  toFun u := KMethodSpace.mk (KMethodSpace.toSumₗ u) (h ▸ KMethodSpace.toSumₗ_mem u)
  invFun u := KMethodSpace.mk (KMethodSpace.toSumₗ u) (h.symm ▸ KMethodSpace.toSumₗ_mem u)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  continuous_toFun := by subst h; convert continuous_id; ext; simp
  continuous_invFun := by subst h; convert continuous_id; ext; simp

@[simp] private theorem toSumₗ_reparamEquiv {θ₁ θ₂ : ℝ} (h : θ₁ = θ₂) (q : ℝ≥0∞) [T1Space V]
    [Fact (1 ≤ q)] (u : C.KMethodSpace θ₁ q) :
    KMethodSpace.toSumₗ (KMethodSpace.reparamEquiv C h q u) = KMethodSpace.toSumₗ u := by
  dsimp [KMethodSpace.reparamEquiv]; exact KMethodSpace.toSumₗ_mk _ _

/-- **Reiteration isomorphism `(X₀, (X₀, X₁)_{θ, q₁})_{η, q} ≃L[𝕜] (X₀, X₁)_{η θ, q}`** for
Banach couples (`0 < θ < 1`, `0 < η < 1`, `1 ≤ q₁, q ≤ ∞`). -/
def kMethodReiterateFstEquiv [T1Space V] [CompleteSpace X₀] [CompleteSpace X₁] {θ η : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) (q₁ q : ℝ≥0∞) [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    (C.fstKMethodCouple θ q₁).KMethodSpace η q ≃L[𝕜] C.KMethodSpace (η * θ) q :=
  (reiterateEquivOfClassC C (C.fstKMethodCouple θ q₁)
    ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hθ) hθ.1.ne hη
    ((C.fstKMethodCouple_embed₀ θ q₁).symm ▸ C.isClassC_fstToSum)
    ((C.fstKMethodCouple_embed₁ θ q₁).symm ▸ KMethodSpace.isClassC hθ)).trans
      (KMethodSpace.reparamEquiv C (by ring) q)

/-- `toSumₗ` compatibility of `kMethodReiterateFstEquiv`. -/
@[simp, grind =] theorem toSumₗ_kMethodReiterateFstEquiv [T1Space V] [CompleteSpace X₀]
    [CompleteSpace X₁] {θ η : ℝ} (hθ : θ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) (q₁ q : ℝ≥0∞)
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] (w : (C.fstKMethodCouple θ q₁).KMethodSpace η q) :
    KMethodSpace.toSumₗ (C.kMethodReiterateFstEquiv hθ hη q₁ q w) =
      (C.fstKMethodCouple θ q₁).sumSpaceEmbed (KMethodSpace.toSumₗ w) := by
  rw [kMethodReiterateFstEquiv, ContinuousLinearEquiv.trans_apply, toSumₗ_reparamEquiv]
  exact toSumₗ_reiterateEquivOfClassC C (C.fstKMethodCouple θ q₁)
    ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hθ) hθ.1.ne hη _ _ w

/-- `toSumₗ` compatibility of `(kMethodReiterateFstEquiv).symm`. -/
@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_kMethodReiterateFstEquiv_symm [T1Space V]
    [CompleteSpace X₀] [CompleteSpace X₁] {θ η : ℝ} (hθ : θ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1)
    (q₁ q : ℝ≥0∞) [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] (u : C.KMethodSpace (η * θ) q) :
    (C.fstKMethodCouple θ q₁).sumSpaceEmbed
      (KMethodSpace.toSumₗ ((C.kMethodReiterateFstEquiv hθ hη q₁ q).symm u)) =
      KMethodSpace.toSumₗ u := by
  rw [← toSumₗ_kMethodReiterateFstEquiv (C := C) hθ hη q₁ q,
    ContinuousLinearEquiv.apply_symm_apply]
end ReiterationCouple

/-- Multiplicative log-convexity in `C.KMethodSpace α q` for `u = C.fstToSum r₀`. -/
theorem KMethodSpace.norm_kMethod_le_rpow_mul_rpow_of_fstToSum_eq [T1Space V] {α θ : ℝ}
    {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hα : 0 < α) (hαθ : α < θ) (hθ : θ ≤ 1) {r₀ : X₀}
    {u : C.KMethodSpace θ ∞} (hu_eq : C.fstToSum r₀ = toSum u) :
    C.fstToSum r₀ ∈ C.kMethod α q ∧ ∀ hmem : C.fstToSum r₀ ∈ C.kMethod α q,
      ‖mk (C.fstToSum r₀) hmem‖ ≤
        (((θ - α) * q.toReal) ^ (-q.toReal⁻¹) + (α * q.toReal) ^ (-q.toReal⁻¹)) *
          ‖r₀‖ ^ (1 - α / θ) * ‖u‖ ^ (α / θ) := by
  have hbound := kMethodENorm_le_rpow_mul_rpow_of_fstToSum_eq hα hαθ hq.out rfl le_rfl
    fun _ hs ↦ hu_eq ▸ rpow_neg_kFunctional_top_le ⟨(hα.trans hαθ).le, hθ⟩ u hs
  refine ⟨mem_kMethod_iff.2 (hbound.trans_lt ENNReal.ofReal_lt_top), fun _ ↦ ?_⟩
  rw [norm_mk]; have := sub_nonneg.2 ((div_le_one (hα.trans hαθ)).2 hαθ.le)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
end IntermediateError

section ClassCJError
variable {𝕜 X₀ X₁ V Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X₀]
  [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] [ContinuousAdd V] [T1Space V] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [CompleteSpace Y] {C : CompatibleCouple 𝕜 X₀ X₁ V}

/-- **Intermediate-norm error estimate via class `𝒞_J(α)`** (`0 < α < θ ≤ 1`). -/
theorem exists_intermediate_norm_sub_le_of_isClassCJ {α θ : ℝ} {ιY : Y →L[𝕜] C.SumSpace}
    (hα : α ∈ Ioo 0 1) (hαθ : α < θ) (hθ : θ ≤ 1) (hY : C.IsClassCJ α ιY) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r₀ : X₀) (e : C.KMethodSpace θ ∞),
      C.fstToSum r₀ = KMethodSpace.toSum e → ∃ y : Y, ιY y = C.fstToSum r₀ ∧
        ‖y‖ ≤ K * ‖r₀‖ ^ (1 - α / θ) * ‖e‖ ^ (α / θ) := by
  obtain ⟨_, Φ, hΦ⟩ := (isClassCJ_iff_exists_ofKMethodSpaceOne hα).1 hY
  set c_α : ℝ := (θ - α)⁻¹ + α⁻¹
  refine ⟨‖Φ‖ * c_α, mul_nonneg (norm_nonneg Φ) (add_nonneg (inv_nonneg.2 (sub_pos.2 hαθ).le)
    (inv_nonneg.2 hα.1.le)), fun r₀ e he ↦ ?_⟩
  obtain ⟨hmem, hnorm⟩ :=
    KMethodSpace.norm_kMethod_le_rpow_mul_rpow_of_fstToSum_eq (q := 1) hα.1 hαθ hθ he
  set w : C.KMethodSpace α 1 := KMethodSpace.mk (C.fstToSum r₀) hmem
  have hw_le : ‖w‖ ≤ c_α * ‖r₀‖ ^ (1 - α / θ) * ‖e‖ ^ (α / θ) := by
    simpa [w, c_α, ENNReal.toReal_one, Real.rpow_neg_one] using hnorm hmem
  exact ⟨Φ w, by simpa [w] using hΦ w, (Φ.le_opNorm w).trans
    ((mul_le_mul_of_nonneg_left hw_le (norm_nonneg Φ)).trans_eq (by ring))⟩

/-- **Bramble--Scott intermediate-norm error estimate.** For any Banach space `(Y, ιY)` of
class `𝒞_J(α)` (`0 < α < θ ≤ 1`) and `ε > 0`, `c > 1`, `‖u - u₁‖_Y ≤ K_Y ε^{θ - α} ‖u‖`. -/
theorem KMethodSpace.exists_brambleScott_intermediate_norm_le {α θ c : ℝ}
    {ιY : Y →L[𝕜] C.SumSpace} (hα : α ∈ Ioo 0 1) (hαθ : α < θ) (hθ : θ ≤ 1) (hc : 1 < c)
    (hY : C.IsClassCJ α ιY) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ (u : C.KMethodSpace θ ∞), ∃ (r₀ : X₀) (u₁ : X₁) (y : Y)
        (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod θ ∞),
        C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ιY y = toSum u - C.sndToSum u₁ ∧
          ‖y‖ ≤ K * ε ^ (θ - α) * ‖u‖ ∧ ‖r₀‖ ≤ c * ε ^ θ * ‖u‖ ∧
          ‖u₁‖ ≤ c * ε ^ (θ - 1) * ‖u‖ ∧ ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤ (1 + c) * ‖u‖ := by
  obtain ⟨K₀, hK₀, hlift⟩ := exists_intermediate_norm_sub_le_of_isClassCJ hα hαθ hθ hY
  have hθ0 : 0 < θ := hα.1.trans hαθ
  have hc0 : 0 ≤ c := zero_le_one.trans hc.le; have h1c : 0 ≤ 1 + c := by linarith
  refine ⟨K₀ * c ^ (1 - α / θ) * (1 + c) ^ (α / θ), by positivity, fun {ε} hε u ↦ ?_⟩
  obtain ⟨r₀, u₁, hr₀_mem, hu₁_mem, hsum, hr₀, hu₁, hstab₀, hstab₁⟩ :=
    exists_brambleScott_decomposition_top ⟨hθ0.le, hθ⟩ hε hc u
  obtain ⟨y, hy_eq, hy_norm⟩ := hlift r₀ (mk (C.fstToSum r₀) hr₀_mem) (by simp)
  have hdiv : 0 ≤ 1 - α / θ := sub_nonneg.2 ((div_le_one hθ0).2 hαθ.le)
  have hdiv2 : 0 ≤ α / θ := div_nonneg hα.1.le hθ0.le
  have hε_pow : (ε ^ θ) ^ (1 - α / θ) = ε ^ (θ - α) := by
    rw [← Real.rpow_mul hε.le]; congr 1; field_simp
  have hu_pow : ‖u‖ ^ (1 - α / θ) * ‖u‖ ^ (α / θ) = ‖u‖ := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow (sub_pos.2 ((div_lt_one hθ0).2 hαθ)).ne', zero_mul]
    · rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
  refine ⟨r₀, u₁, y, hu₁_mem, hsum, by rw [hy_eq, ← hsum, add_sub_cancel_right], ?_, hr₀, hu₁,
    hstab₁⟩
  calc ‖y‖ ≤ K₀ * ‖r₀‖ ^ (1 - α / θ) * ‖mk (C.fstToSum r₀) hr₀_mem‖ ^ (α / θ) := hy_norm
    _ ≤ K₀ * (c * ε ^ θ * ‖u‖) ^ (1 - α / θ) * ((1 + c) * ‖u‖) ^ (α / θ) := by gcongr
    _ = K₀ * c ^ (1 - α / θ) * (1 + c) ^ (α / θ) * ε ^ (θ - α) * ‖u‖ := by
        rw [Real.mul_rpow (by positivity) (norm_nonneg u),
          Real.mul_rpow hc0 (Real.rpow_nonneg hε.le θ), Real.mul_rpow h1c (norm_nonneg u)]
        linear_combination K₀ * c ^ (1 - α / θ) * (1 + c) ^ (α / θ) *
          (hε_pow * ‖u‖ + (ε ^ θ) ^ (1 - α / θ) * hu_pow)
end ClassCJError

/-! ### 4. Ordered-Couple `(θ, q)`, `(θ, 1)`, and `(1/2, 2)` Logarithmic Bounds -/
section OrderedLogarithmic
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] {C : CompatibleCouple 𝕜 X₀ X₁ V}

/-- When `X₁ ↪ X₀` via `ι₁₀`, every `u ∈ X₀ + X₁` has a unique preimage `u₀ ∈ X₀`. -/
theorem exists_fstToSum_eq_of_ordered (ι₁₀ : X₁ → X₀)
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x)) (u : C.SumSpace) :
    ∃! u₀ : X₀, C.fstToSum u₀ = u := by
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  exact ⟨x₀ + ι₁₀ x₁, by dsimp; rw [map_add, hι],
    fun y hy ↦ C.fstToSum_injective (hy.trans (by rw [map_add, hι]))⟩

/-- Norm control `‖u₀‖ ≤ max 1 M ‖u‖_{X₀ + X₁}` on the `X₀`-preimage in `X₁ ↪ X₀`. -/
theorem norm_fstToSum_preimage_le_of_ordered {ι₁₀ : X₁ → X₀} {M : ℝ}
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x))
    (hM : ∀ x : X₁, ‖ι₁₀ x‖ ≤ M * ‖x‖) {u₀ : X₀} {u : C.SumSpace} (hu : C.fstToSum u₀ = u) :
    ‖u₀‖ ≤ max 1 M * ‖u‖ := by
  have hpos : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨x₀, x₁, hsum, hx_lt⟩ :=
    C.norm_sumSpace_lt_iff.1 ((lt_div_iff₀ hpos).2 (by simpa [mul_comm] using hr))
  have hu₀ : u₀ = x₀ + ι₁₀ x₁ := C.fstToSum_injective <| by rw [hu, ← hsum, map_add, hι]
  calc ‖u₀‖ ≤ ‖x₀‖ + ‖ι₁₀ x₁‖ := hu₀ ▸ norm_add_le x₀ (ι₁₀ x₁)
    _ ≤ max 1 M * ‖x₀‖ + max 1 M * ‖x₁‖ := add_le_add
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
        ((hM x₁).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    _ < max 1 M * (r / max 1 M) := by rw [← mul_add]; exact mul_lt_mul_of_pos_left hx_lt hpos
    _ = r := mul_div_cancel₀ _ hpos.ne'

/-- **General `(θ, q)` logarithmic regularizing bound** on an ordered couple `X₁ ↪ X₀`
(`0 < θ < 1`, `1 ≤ q < ∞`, `0 < ε ≤ 1`). -/
theorem kMethodENorm_sndToSum_ordered_le {ι₁₀ : X₁ → X₀} {θ ε M M₀ M₁ U : ℝ} {q : ℝ≥0∞}
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x))
    (hM : ∀ x : X₁, ‖ι₁₀ x‖ ≤ M * ‖x‖) (hθ : θ ∈ Ioo 0 1) (hq : 1 ≤ q) (hqtop : q ≠ ∞)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {r₀ : X₀} {u₁ : X₁} {u : C.SumSpace}
    (hsum : C.fstToSum r₀ + C.sndToSum u₁ = u)
    (hU : ∀ r > 0, r ^ (-θ) * C.kFunctional r u ≤ U) (hr₀ : ‖r₀‖ ≤ M₀ * ε ^ θ)
    (hu₁ : ‖u₁‖ ≤ M₁ * ε ^ (θ - 1)) :
    C.kMethodENorm θ q (C.sndToSum u₁) ≤ ENNReal.ofReal
      ((U + ((1 - θ) * q.toReal) ^ (-q.toReal⁻¹) * M₁ +
          (θ * q.toReal) ^ (-q.toReal⁻¹) * (max 1 M * U + 2 * M₀)) *
        (1 + |Real.log ε|) ^ q.toReal⁻¹) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqr_nn : 0 ≤ q.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hU_nn : 0 ≤ U := nonneg_of_forall_kFunctional_le hU
  have hM₀_nn : 0 ≤ M₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg r₀).trans hr₀) (Real.rpow_pos_of_pos hε θ)
  have hM₁_nn : 0 ≤ M₁ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg u₁).trans hu₁) (Real.rpow_pos_of_pos hε (θ - 1))
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2.le; have hθ0 : 0 ≤ θ := hθ.1.le
  obtain ⟨u₀, hu₀_eq, -⟩ := exists_fstToSum_eq_of_ordered ι₁₀ hι u
  have hιu₁ : ‖ι₁₀ u₁‖ ≤ max 1 M * U + M₀ := by
    have hu₀ : ‖u₀‖ ≤ max 1 M * U := (norm_fstToSum_preimage_le_of_ordered hι hM hu₀_eq).trans <|
      by gcongr; rw [← kFunctional_one]; simpa using hU 1 one_pos
    rw [show ι₁₀ u₁ = u₀ - r₀ from C.fstToSum_injective <| by
      rw [map_sub, hu₀_eq, ← hι u₁, ← hsum]; abel]
    exact (norm_sub_le u₀ r₀).trans (add_le_add hu₀ (hr₀.trans <|
      mul_le_of_le_one_right hM₀_nn (Real.rpow_le_one hε.le hε1 hθ0)))
  set g₁ : ℝ → ℝ := (Ioc 0 ε).indicator fun s ↦ ‖u₁‖ * s ^ (1 - θ)
  set g₂ : ℝ → ℝ := (Ioc ε 1).indicator fun _ ↦ U
  set g₃ : ℝ → ℝ := (Ioc ε 1).indicator fun s ↦ ‖r₀‖ * s ^ (-θ)
  set g₄ : ℝ → ℝ := (Ioi 1).indicator fun s ↦ ‖ι₁₀ u₁‖ * s ^ (-θ)
  have hmono : C.kMethodENorm θ q (C.sndToSum u₁) ≤
      eLpNorm (g₁ + g₂ + g₃ + g₄) q multHaar := by
    rw [kMethodENorm_def]
    refine eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_neg_mul_kFunctional θ _) ?_
    filter_upwards [ae_pos_multHaar] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (kFunctional_nonneg hs.le))]
    simp only [Pi.add_apply]
    have hg1 : 0 ≤ g₁ s := indicator_nonneg (s := Ioc 0 ε)
      (fun _ hx ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.1.le _)) s
    have hg2 : 0 ≤ g₂ s := indicator_nonneg (s := Ioc ε 1) (fun _ _ ↦ hU_nn) s
    have hg3 : 0 ≤ g₃ s := indicator_nonneg (s := Ioc ε 1)
      (fun _ hx ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hε.trans hx.1).le _)) s
    have hg4 : 0 ≤ g₄ s := indicator_nonneg (s := Ioi 1)
      (fun _ hx ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (one_pos.trans hx).le _)) s
    rcases le_or_gt s ε with hsε | hεs
    · have : s ^ (-θ) * C.kFunctional s (C.sndToSum u₁) ≤ ‖u₁‖ * s ^ (1 - θ) :=
        (mul_le_mul_of_nonneg_left (C.kFunctional_sndToSum_le hs.le u₁)
          (Real.rpow_nonneg hs.le (-θ))).trans_eq
          (by rw [← mul_assoc, ← Real.rpow_add_one hs.ne', sub_eq_neg_add, mul_comm])
      have : g₁ s = ‖u₁‖ * s ^ (1 - θ) := by dsimp [g₁]; rw [indicator_of_mem (mem_Ioc.2 ⟨hs, hsε⟩)]
      linarith
    · rcases le_or_gt s 1 with hs1 | h1s
      · have : s ^ (-θ) * C.kFunctional s (C.sndToSum u₁) ≤ U + ‖r₀‖ * s ^ (-θ) :=
          ((mul_le_mul_of_nonneg_left (kFunctional_sndToSum_le_add_norm hs.le hsum)
            (by positivity)).trans_eq (mul_add _ _ _)).trans
            (by rw [mul_comm ‖r₀‖]; gcongr; exact hU s hs)
        have : g₂ s + g₃ s = U + ‖r₀‖ * s ^ (-θ) := by
          dsimp [g₂, g₃]; simp [mem_Ioc.2 ⟨hεs, hs1⟩]
        linarith
      · have := (mul_le_mul_of_nonneg_left (hι u₁ ▸ C.kFunctional_fstToSum_le hs.le (ι₁₀ u₁))
          (Real.rpow_nonneg hs.le (-θ))).trans_eq (mul_comm _ _)
        have : g₄ s = ‖ι₁₀ u₁‖ * s ^ (-θ) := by dsimp [g₄]; rw [indicator_of_mem (mem_Ioi.2 h1s)]
        linarith
  have hb₁ : eLpNorm g₁ q multHaar ≤
      ENNReal.ofReal (((1 - θ) * q.toReal) ^ (-q.toReal⁻¹) * M₁) :=
    (eLpNorm_smul_ind_Ioc_le (norm_nonneg u₁) (sub_pos.2 hθ.2) hε hq0).trans <|
      ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left hu₁ (by positivity)).trans_eq <| by
        have hε11 : ε ^ (θ - 1) * ε ^ (1 - θ) = 1 := by
          rw [← Real.rpow_add hε, show θ - 1 + (1 - θ) = 0 by ring, Real.rpow_zero]
        linear_combination ((1 - θ) * q.toReal) ^ (-q.toReal⁻¹) * M₁ * hε11
  have hb₂ : eLpNorm g₂ q multHaar ≤ ENNReal.ofReal (U * |Real.log ε| ^ q.toReal⁻¹) := by
    rw [eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet hq0 hqtop,
      Real.eNorm_of_nonneg hU_nn, one_div]
    have hm : multHaar (Ioc ε 1) ≤ ENNReal.ofReal |Real.log ε| :=
      (measure_mono Ioc_subset_Icc_self).trans_eq <| by
        rw [multHaar_Icc hε hε1, Real.log_one, zero_sub,
          abs_of_nonpos (Real.log_nonpos hε.le hε1)]
    exact (mul_le_mul_right (ENNReal.rpow_le_rpow hm hqr_nn) _).trans_eq <| by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqr_nn, ← ENNReal.ofReal_mul hU_nn]
  have hb₃ : eLpNorm g₃ q multHaar ≤ ENNReal.ofReal ((θ * q.toReal) ^ (-q.toReal⁻¹) * M₀) :=
    (eLpNorm_smul_ind_neg_le measurableSet_Ioc hε (fun _ hx ↦ hx.1.le) (norm_nonneg r₀) hθ.1
      hq0).trans <| ENNReal.ofReal_le_ofReal <|
      (mul_le_mul_of_nonneg_left hr₀ (by positivity)).trans_eq <| by
        have hε0 : ε ^ θ * ε ^ (-θ) = 1 := by
          rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
        linear_combination (θ * q.toReal) ^ (-q.toReal⁻¹) * M₀ * hε0
  have hb₄ : eLpNorm g₄ q multHaar ≤
      ENNReal.ofReal ((θ * q.toReal) ^ (-q.toReal⁻¹) * (max 1 M * U + M₀)) :=
    (eLpNorm_smul_ind_neg_le measurableSet_Ioi one_pos Ioi_subset_Ici_self (norm_nonneg (ι₁₀ u₁))
      hθ.1 hq0).trans <| ENNReal.ofReal_le_ofReal (by rw [Real.one_rpow, mul_one]; gcongr)
  refine (hmono.trans ((eLpNorm_add_le hq).trans (add_le_add
    ((eLpNorm_add_le hq).trans (add_le_add (eLpNorm_add_le hq) le_rfl)) le_rfl))).trans
    ((add_le_add (add_le_add (add_le_add hb₁ hb₂) hb₃) hb₄).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set A : ℝ := ((1 - θ) * q.toReal) ^ (-q.toReal⁻¹) * M₁ +
    (θ * q.toReal) ^ (-q.toReal⁻¹) * (max 1 M * U + 2 * M₀)
  have := le_mul_of_one_le_right (show 0 ≤ A by positivity)
    (Real.one_le_rpow (show 1 ≤ 1 + |Real.log ε| by linarith [abs_nonneg (Real.log ε)]) hqr_nn)
  have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg (Real.log ε))
    (show |Real.log ε| ≤ 1 + |Real.log ε| by linarith) hqr_nn) hU_nn
  dsimp [A] at *; linarith

namespace KMethodSpace
variable [T1Space V]
/-- Ordered-couple `(θ, q)` logarithmic regularizing bound (`0 < θ < 1`, `1 ≤ q < ∞`). -/
theorem norm_sndToSum_ordered_le {ι₁₀ : X₁ → X₀} {M θ ε c : ℝ} {q : ℝ≥0∞}
    [hq : Fact (1 ≤ q)] (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x))
    (hM : ∀ x : X₁, ‖ι₁₀ x‖ ≤ M * ‖x‖) (hθ : θ ∈ Ioo 0 1) (hqtop : q ≠ ∞) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hc : 1 < c) (u : C.KMethodSpace θ ∞) :
    ∃ (r₀ : X₀) (u₁ : X₁) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod θ q),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ c * ε ^ θ * ‖u‖ ∧
        ‖u₁‖ ≤ c * ε ^ (θ - 1) * ‖u‖ ∧ ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤
          (1 + c * ((1 - θ) * q.toReal) ^ (-q.toReal⁻¹) +
            (max 1 M + 2 * c) * (θ * q.toReal) ^ (-q.toReal⁻¹)) *
          (1 + |Real.log ε|) ^ q.toReal⁻¹ * ‖u‖ := by
  have hθ_icc : θ ∈ Icc 0 1 := Ioo_subset_Icc_self hθ
  obtain ⟨r₀, u₁, hsum, _, hr₀, hu₁⟩ := exists_decomposition_top hθ_icc hε hc u
  have hE := kMethodENorm_sndToSum_ordered_le hι hM hθ hq.out hqtop hε hε1 hsum
    (fun _ hr ↦ rpow_neg_kFunctional_top_le hθ_icc u hr)
    (hr₀.trans_eq (mul_right_comm c (ε ^ θ) ‖u‖))
    (hu₁.trans_eq (mul_right_comm c (ε ^ (θ - 1)) ‖u‖))
  refine ⟨r₀, u₁, mem_kMethod_iff.2 (hE.trans_lt ENNReal.ofReal_lt_top), hsum, hr₀, hu₁, ?_⟩
  rw [norm_mk]; have := sub_nonneg.2 hθ.2.le; have := hθ.1.le; have := zero_le_one.trans hc.le
  rw [show (‖u‖ + ((1 - θ) * q.toReal) ^ (-q.toReal⁻¹) * (c * ‖u‖) +
      (θ * q.toReal) ^ (-q.toReal⁻¹) * (max 1 M * ‖u‖ + 2 * (c * ‖u‖))) *
      (1 + |Real.log ε|) ^ q.toReal⁻¹ =
      (1 + c * ((1 - θ) * q.toReal) ^ (-q.toReal⁻¹) +
        (max 1 M + 2 * c) * (θ * q.toReal) ^ (-q.toReal⁻¹)) *
      (1 + |Real.log ε|) ^ q.toReal⁻¹ * ‖u‖ by ring] at hE
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE

/-- Ordered-couple `(θ, 1)` logarithmic regularizing bound (`0 < θ < 1`, `0 < ε ≤ 1`). -/
theorem norm_sndToSum_ordered_one_le {ι₁₀ : X₁ → X₀} {M θ ε c : ℝ}
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x))
    (hM : ∀ x : X₁, ‖ι₁₀ x‖ ≤ M * ‖x‖) (hθ : θ ∈ Ioo 0 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 1 < c) (u : C.KMethodSpace θ ∞) :
    ∃ (r₀ : X₀) (u₁ : X₁) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod θ 1),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ c * ε ^ θ * ‖u‖ ∧
        ‖u₁‖ ≤ c * ε ^ (θ - 1) * ‖u‖ ∧ ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤
          (1 + c * (1 - θ)⁻¹ + (max 1 M + 2 * c) * θ⁻¹) * (1 + |Real.log ε|) * ‖u‖ := by
  simpa [ENNReal.toReal_one, Real.rpow_neg_one, Real.rpow_one] using
    norm_sndToSum_ordered_le (q := 1) hι hM hθ ENNReal.one_ne_top hε hε1 hc u

/-- Ordered-couple Hilbertian `(θ, 2)` square-root-logarithmic regularizing bound. -/
theorem norm_sndToSum_ordered_two_le {ι₁₀ : X₁ → X₀} {M θ ε c : ℝ}
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x))
    (hM : ∀ x : X₁, ‖ι₁₀ x‖ ≤ M * ‖x‖) (hθ : θ ∈ Ioo 0 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 1 < c) (u : C.KMethodSpace θ ∞) :
    ∃ (r₀ : X₀) (u₁ : X₁) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod θ 2),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ c * ε ^ θ * ‖u‖ ∧
        ‖u₁‖ ≤ c * ε ^ (θ - 1) * ‖u‖ ∧ ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤
          (1 + c * ((1 - θ) * 2) ^ (-(1 / 2 : ℝ)) +
            (max 1 M + 2 * c) * (θ * 2) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (1 + |Real.log ε|) * ‖u‖ := by
  simpa [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow] using
    norm_sndToSum_ordered_le (q := 2) hι hM hθ ENNReal.ofNat_ne_top hε hε1 hc u

/-- Ordered-couple `(1/2, 2)` square-root-logarithmic regularizing bound (`0 < ε ≤ 1`). -/
theorem norm_sndToSum_ordered_half_two_le {ι₁₀ : X₁ → X₀} {M ε c : ℝ}
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x))
    (hM : ∀ x : X₁, ‖ι₁₀ x‖ ≤ M * ‖x‖) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 1 < c)
    (u : C.KMethodSpace (1 / 2) ∞) :
    ∃ (r₀ : X₀) (u₁ : X₁) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod (1 / 2) 2),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ c * ε ^ (1 / 2 : ℝ) * ‖u‖ ∧
        ‖u₁‖ ≤ c * ε ^ (-(1 / 2 : ℝ)) * ‖u‖ ∧ ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤
          (1 + max 1 M + 3 * c) * Real.sqrt (1 + |Real.log ε|) * ‖u‖ := by
  obtain ⟨r₀, u₁, hmem, hsum, hr₀, hu₁, hstab⟩ :=
    norm_sndToSum_ordered_two_le hι hM (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ hε hε1 hc u
  refine ⟨r₀, u₁, hmem, hsum, hr₀, hu₁.trans_eq (by norm_num), ?_⟩
  rw [show (1 - (1 / 2 : ℝ)) * 2 = 1 by norm_num, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    Real.one_rpow, show 1 + c * 1 + (max 1 M + 2 * c) * 1 = 1 + max 1 M + 3 * c by ring] at hstab
  exact hstab
end KMethodSpace
end OrderedLogarithmic

section OrderedCLM
variable {𝕜 X₀ X₁ V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X₀]
  [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] [ContinuousAdd V] [T1Space V] {C : CompatibleCouple 𝕜 X₀ X₁ V}
/-- CLM specialization of `norm_sndToSum_ordered_one_le` (`c = 2`, `M = ‖ι₁₀‖`). -/
theorem KMethodSpace.norm_sndToSum_ordered_clm_one_le (ι₁₀ : X₁ →L[𝕜] X₀)
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x)) {θ ε : ℝ} (hθ : θ ∈ Ioo 0 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (u : C.KMethodSpace θ ∞) :
    ∃ (r₀ : X₀) (u₁ : X₁) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod θ 1),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ 2 * ε ^ θ * ‖u‖ ∧
        ‖u₁‖ ≤ 2 * ε ^ (θ - 1) * ‖u‖ ∧ ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤
          (1 + 2 * (1 - θ)⁻¹ + (max 1 ‖ι₁₀‖ + 4) * θ⁻¹) * (1 + |Real.log ε|) * ‖u‖ := by
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
    KMethodSpace.norm_sndToSum_ordered_one_le hι (fun x ↦ ι₁₀.le_opNorm x) hθ hε hε1 one_lt_two u

/-- CLM specialization of `norm_sndToSum_ordered_half_two_le` (`c = 2`, `M = ‖ι₁₀‖`). -/
theorem KMethodSpace.norm_sndToSum_ordered_clm_half_two_le (ι₁₀ : X₁ →L[𝕜] X₀)
    (hι : ∀ x : X₁, C.sndToSum x = C.fstToSum (ι₁₀ x)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (u : C.KMethodSpace (1 / 2) ∞) :
    ∃ (r₀ : X₀) (u₁ : X₁) (hu₁_mem : C.sndToSum u₁ ∈ C.kMethod (1 / 2) 2),
      C.fstToSum r₀ + C.sndToSum u₁ = toSum u ∧ ‖r₀‖ ≤ 2 * ε ^ (1 / 2 : ℝ) * ‖u‖ ∧
        ‖u₁‖ ≤ 2 * ε ^ (-(1 / 2 : ℝ)) * ‖u‖ ∧ ‖mk (C.sndToSum u₁) hu₁_mem‖ ≤
          (7 + max 1 ‖ι₁₀‖) * Real.sqrt (1 + |Real.log ε|) * ‖u‖ := by
  simpa [show (1 : ℝ) + max 1 ‖ι₁₀‖ + 3 * 2 = 7 + max 1 ‖ι₁₀‖ by ring] using
    KMethodSpace.norm_sndToSum_ordered_half_two_le hι (fun x ↦ ι₁₀.le_opNorm x) hε hε1 one_lt_two u
end OrderedCLM

/-! ### 5. Sharpness and `[Nontrivial]` Witnesses -/
section Witnesses
/-- At `ε = 1`, `1 + |log ε|` cannot be tightened to `|log ε|`, even on `refl ℝ ℝ`. -/
theorem not_kMethod_one_le_mul_abs_log_refl :
    ¬ ∃ C_reg : ℝ, ∀ (u : (refl ℝ ℝ).KMethodSpace (1 / 2) ∞) (r₀ u₁ : ℝ),
      (refl ℝ ℝ).fstToSum r₀ + (refl ℝ ℝ).sndToSum u₁ = KMethodSpace.toSum u →
        ‖r₀‖ ≤ 2 * (1 : ℝ) ^ (1 / 2 : ℝ) * ‖u‖ →
        ‖u₁‖ ≤ 2 * (1 : ℝ) ^ ((1 / 2 : ℝ) - 1) * ‖u‖ →
        (refl ℝ ℝ).kMethodENorm (1 / 2) 1 ((refl ℝ ℝ).sndToSum u₁) ≤
          ENNReal.ofReal (C_reg * |Real.log 1| * ‖u‖) := by
  rintro ⟨C_reg, hC⟩
  set u : (refl ℝ ℝ).KMethodSpace (1 / 2) ∞ := KMethodSpace.mk ((refl ℝ ℝ).fstToSum 1) (by
    rw [kMethod_refl_eq_top (by norm_num)]; exact Submodule.mem_top)
  have hu_norm : ‖u‖ = 1 := by
    rw [KMethodSpace.norm_refl, KMethodSpace.toSumₗ_mk,
      kMethodConst_top (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1), ENNReal.toReal_one, one_mul,
      ← norm_refl_sumSpaceEmbed, sumSpaceEmbed_fstToSum, refl_embed₀,
      ContinuousLinearMap.id_apply, norm_one]
  have hbound := hC u 0 1 ((refl ℝ ℝ).sumSpace_ext (by simp [u])) (by simp [hu_norm])
    (by simp [hu_norm])
  have hpos : 0 < (refl ℝ ℝ).kMethodENorm (1 / 2) 1 ((refl ℝ ℝ).sndToSum (1 : ℝ)) := by
    rw [kMethodENorm_refl, ← ofReal_norm, ← norm_refl_sumSpaceEmbed, sumSpaceEmbed_sndToSum,
      refl_embed₁, ContinuousLinearMap.id_apply, norm_one, ENNReal.ofReal_one, mul_one]
    exact pos_iff_ne_zero.2 (kMethodConst_ne_zero (1 / 2) one_ne_zero)
  simp only [Real.log_one, abs_zero, mul_zero, zero_mul, ENNReal.ofReal_zero] at hbound
  exact (hbound.trans_lt hpos).false

/-- Active `[Nontrivial]` ordered-couple regularizing witness on `weightedLp ℝ ℝ 2 2 0 1`. -/
theorem exists_nontrivial_regularizing_witness :
    ∃ (u : (weightedLp ℝ ℝ 2 2 0 1).KMethodSpace (1 / 2) ∞) (r₀ u₁ : lp (fun _ : ℕ ↦ ℝ) 2)
      (hu₁_mem : (weightedLp ℝ ℝ 2 2 0 1).sndToSum u₁ ∈
        (weightedLp ℝ ℝ 2 2 0 1).kMethod (1 / 2) 1),
      0 < ‖u‖ ∧ (weightedLp ℝ ℝ 2 2 0 1).fstToSum r₀ + (weightedLp ℝ ℝ 2 2 0 1).sndToSum u₁ =
          KMethodSpace.toSum u ∧ ‖r₀‖ ≤ 2 * ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) * ‖u‖ ∧
        ‖u₁‖ ≤ 2 * ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) * ‖u‖ ∧
        ‖KMethodSpace.mk ((weightedLp ℝ ℝ 2 2 0 1).sndToSum u₁) hu₁_mem‖ ≤
          15 * (1 + |Real.log (1 / 4)|) * ‖u‖ := by
  set W := weightedLp ℝ ℝ 2 2 0 1
  have hscale (j : ℕ) (z : ℝ) : ‖((2 : ℝ) ^ (j : ℝ))⁻¹ * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two (Nat.cast_nonneg j)))
  set ι₁₀ : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun x ↦ ⟨fun j ↦ ((2 : ℝ) ^ (j : ℝ))⁻¹ * x j, x.2.mono' fun j ↦ hscale j (x j)⟩
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set u : W.KMethodSpace (1 / 2) ∞ := KMethodSpace.mk (W.fstToSum e₀) <| by
    rw [mem_kMethod_weightedLp_iff (𝕜 := ℝ) (A := ℝ) zero_ne_one ⟨by norm_num, by norm_num⟩ le_top]
    exact (Memℓp.of_exponent_ge e₀.2 le_top).mono' fun j ↦ by
      by_cases hj : j = 0 <;> simp [e₀, W, hj]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 fun h ↦ zero_ne_one <|
    (show W.sumSpaceEmbed (KMethodSpace.toSum u) 0 = 0 by simp [h]).symm.trans (by simp [u, e₀, W])
  obtain ⟨r₀, u₁, hu₁_mem, hsum, hr₀, hu₁, hstab⟩ := KMethodSpace.norm_sndToSum_ordered_one_le
    (ι₁₀ := ι₁₀) (M := 1) (fun x ↦ W.sumSpace_ext <| funext fun j ↦ by simp [ι₁₀, W, one_mul])
    (fun x ↦ by rw [one_mul]; exact lp.norm_mono (by norm_num) fun j ↦ hscale j (x j))
    (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ (ε := 1 / 4) (by norm_num) (by norm_num) one_lt_two u
  exact ⟨u, r₀, u₁, hu₁_mem, hu_pos, hsum, hr₀, hu₁.trans_eq (by norm_num),
    hstab.trans_eq (by norm_num)⟩

/-- **Asymptotic logarithmic blowup witness** on `weightedLp ℝ ℝ 2 2 0 1`: no `ε`-independent
constant `C_reg` bounds `‖sndToSum u₁‖_{(1/2, 1)} ≤ C_reg ‖u‖_{(1/2, ∞)}` uniformly over
`ε ∈ (0, 1]`. -/
theorem not_uniform_kMethod_one_le_mul_kMethod_top_weightedLp :
    ¬ ∃ C_reg : ℝ, ∀ (u : (weightedLp ℝ ℝ 2 2 0 1).KMethodSpace (1 / 2) ∞)
      (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (r₀ u₁ : lp (fun _ : ℕ ↦ ℝ) 2),
        (weightedLp ℝ ℝ 2 2 0 1).fstToSum r₀ + (weightedLp ℝ ℝ 2 2 0 1).sndToSum u₁ =
            KMethodSpace.toSum u → ‖r₀‖ ≤ 2 * ε ^ (1 / 2 : ℝ) * ‖u‖ →
          (weightedLp ℝ ℝ 2 2 0 1).kMethodENorm (1 / 2) 1
            ((weightedLp ℝ ℝ 2 2 0 1).sndToSum u₁) ≤ ENNReal.ofReal (C_reg * ‖u‖) := by
  set W := weightedLp ℝ ℝ 2 2 0 1; set θ : ℝ := 1 / 2
  have hθ : θ ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  set a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-((1 / 2 : ℝ) * j))
  have ha_w (j : ℕ) : (2 : ℝ) ^ (((1 - θ) * 0 + θ * 1) * j) • a j = 1 := by
    simp only [θ, smul_eq_mul, a, ← Real.rpow_add two_pos]
    rw [show ((1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 1) * (j : ℝ) + -((1 / 2 : ℝ) * (j : ℝ)) = 0
      by ring, Real.rpow_zero]
  have ha_eLp : eLpNorm (fun j : ℕ ↦ (2 : ℝ) ^ (((1 - θ) * 0 + θ * 1) * j) • a j)
      ∞ Measure.count ≤ 1 := by
    rw [eLpNorm_exponent_top .of_discrete]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun j ↦ by rw [ha_w j, eNorm_one])
  obtain ⟨u₀, hu₀⟩ := mem_range_sumSpaceEmbed_weightedLp (𝕜 := ℝ) (A := ℝ) (q₀ := 2) (q₁ := 2)
    zero_ne_one hθ ENNReal.top_ne_zero (ha_eLp.trans_lt ENNReal.one_lt_top)
  set u : W.KMethodSpace θ ∞ := KMethodSpace.mk u₀ <| by
    rw [mem_kMethod_weightedLp_iff (𝕜 := ℝ) (A := ℝ) zero_ne_one hθ le_top, hu₀]
    exact memℓp_infty_iff.2 ⟨1, by rintro _ ⟨j, rfl⟩; dsimp only; rw [RCLike.ofReal_real_eq_id,
      id_eq, ha_w j, norm_one]⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 fun h ↦ zero_ne_one <|
    (show W.sumSpaceEmbed (KMethodSpace.toSum u) 0 = 0 by simp [h]).symm.trans
      (by rw [KMethodSpace.toSum_apply, KMethodSpace.toSumₗ_mk, hu₀]; simp [a])
  rintro ⟨C_reg, hC⟩
  set c_lo : ℝ := (|(1 : ℝ) - 0| * Real.log 2) ^ (1 : ℝ≥0∞).toReal⁻¹ *
    (2 : ℝ) ^ (-(θ * |(1 : ℝ) - 0|))
  have hc_lo_pos : 0 < c_lo :=
    mul_pos (Real.rpow_pos_of_pos (by simp [Real.log_pos one_lt_two]) _) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max 0 (C_reg * ‖u‖) / c_lo)
  set m : ℝ := min 1 (4 * (2 : ℝ) ^ ((1 / 2 : ℝ) * N) * ‖u‖)⁻¹; set ε : ℝ := m ^ 2
  have hm_pos : 0 < m := lt_min one_pos (inv_pos.2 (by positivity))
  have hε_le1 : ε ≤ 1 := (sq_le_one_iff_abs_le_one _).2 ((abs_of_pos hm_pos).symm ▸ min_le_left _ _)
  have hε_sqrt : ε ^ (1 / 2 : ℝ) = m := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hm_pos.le]
  obtain ⟨r₀, u₁, hsum, _, hr₀, -⟩ :=
    KMethodSpace.exists_decomposition_top (Ioo_subset_Icc_self hθ) (sq_pos_of_pos hm_pos)
      one_lt_two u
  have hbound := hC u ε (sq_pos_of_pos hm_pos) hε_le1 r₀ u₁ hsum hr₀
  have hlo := ofReal_mul_eLpNorm_le_kMethodENorm_weightedLp (𝕜 := ℝ) (A := ℝ) (q₀ := 2)
    (q₁ := 2) (s₀ := 0) (s₁ := 1) (θ := θ) (q := 1) zero_ne_one hθ.1.le (W.sndToSum u₁)
  have hsum_le : ENNReal.ofReal ((N : ℝ) * (1 / 2)) ≤
      eLpNorm (fun j : ℕ ↦ (2 : ℝ) ^ (((1 - θ) * 0 + θ * 1) * j) •
        W.sumSpaceEmbed (W.sndToSum u₁) j) 1 Measure.count := by
    rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count, show ENNReal.ofReal
      ((N : ℝ) * (1 / 2)) = ∑ _ ∈ Finset.range N, ENNReal.ofReal (1 / 2) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_le_tsum (Finset.range N))
    have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Finset.mem_range.1 hj).le
    have hcoord : W.sumSpaceEmbed (W.sndToSum u₁) j = a j - r₀ j := by
      have heq := congr_fun (congrArg W.sumSpaceEmbed hsum) j; dsimp only [W, u] at heq
      rw [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, Pi.add_apply,
        weightedLp_embed₀_apply, KMethodSpace.toSum_apply, KMethodSpace.toSumₗ_mk] at heq
      simp only [zero_mul, Real.rpow_zero, RCLike.ofReal_one, inv_one, one_smul] at heq
      rw [congr_fun hu₀ j, ← sumSpaceEmbed_sndToSum] at heq; exact eq_sub_of_add_eq' heq
    have hr₀j : |r₀ j| ≤ 2 * m * ‖u‖ :=
      hε_sqrt ▸ (lp.norm_apply_le_norm (p := 2) (by norm_num) r₀ j).trans hr₀
    have h2j : (2 : ℝ) ^ ((1 / 2 : ℝ) * j) * |r₀ j| ≤ 1 / 2 := calc
      (2 : ℝ) ^ ((1 / 2 : ℝ) * j) * |r₀ j| ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * N) * |r₀ j| :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
            (abs_nonneg _)
      _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * N) * (2 * m * ‖u‖) := by gcongr
      _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * N) *
            (2 * (4 * (2 : ℝ) ^ ((1 / 2 : ℝ) * N) * ‖u‖)⁻¹ * ‖u‖) := by
          gcongr; exact min_le_right _ _
      _ = 1 / 2 := by
          have hpos2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * N) ≠ 0 := by positivity
          field_simp [hu_pos.ne', hpos2]; norm_num
    have hsub : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * j) * |a j - r₀ j| := by
      have htri := abs_sub_abs_le_abs_sub (a j) (r₀ j)
      rw [abs_of_pos (by positivity : 0 < a j)] at htri
      have ha_eq : (2 : ℝ) ^ ((1 / 2 : ℝ) * j) * a j = 1 := by simpa [θ] using ha_w j
      exact (show (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * j) * (a j - |r₀ j|) by
        rw [mul_sub]; linarith).trans (by gcongr)
    rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal (hsub.trans_eq ?_)
    rw [hcoord, smul_eq_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
    congr 2; simp [θ]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (le_max_left _ _)).1 <|
    (ENNReal.ofReal_mul hc_lo_pos.le).trans_le <| (mul_le_mul_right hsum_le _).trans <|
      hlo.trans <| hbound.trans <| ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hN_lt := (div_lt_iff₀' hc_lo_pos).1 hN; linarith
end Witnesses
end TauCeti.CompatibleCouple
