module

public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Weighted Radial Schrödinger Ground-State Energy

Formalizes the 1D weighted radial Schrödinger quadratic form
`H_d = -∂_t^2 - t^{-1} ∂_t + d^2 / (4 t^2) + t^d` on `L^2((0, ∞), t dt)` (`d ≥ 1`), its
ground-state energy `e_d`, logarithmic cutoff density of `C_c^1((0, ∞))`, ground-state
factorization, exact values `e_1 = Real.airyAiNegZero 1` and `e_2 = 4`, and equivalence with
`-Δ + |x|^d` on `L^2(ℝ^{d+2})`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real ContDiff

namespace LiebThirring

/-! ### Section 1: Weighted radial form domain and integration by parts -/

/-- The weighted `C^1` form domain for `H_d = -∂_t^2 - t^{-1} ∂_t + d^2 / (4 t^2) + t^d`
on `L^2((0, ∞), t dt)`. Although `d : ℕ` is left unbundled, the canonical operator `H_d` assumes
`d ≥ 1` (for `d = 0`, the `η^2 / t` integrability condition is strictly stronger than the
centrifugal-free form domain). -/
def InRadialFormDomain (d : ℕ) (η : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 η (Set.Ioi 0) ∧ IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0) ∧
    IntegrableOn (fun t ↦ η t ^ 2 * t) (Set.Ioi 0) ∧
    IntegrableOn (fun t ↦ η t ^ 2 * t ^ (d + 1)) (Set.Ioi 0) ∧
    IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)

/-- Definitional characterization of `InRadialFormDomain`. -/
theorem InRadialFormDomain_def (d : ℕ) (η : ℝ → ℝ) :
    InRadialFormDomain d η ↔ ContDiffOn ℝ 1 η (Set.Ioi 0) ∧
      IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0) ∧
      IntegrableOn (fun t ↦ η t ^ 2 * t) (Set.Ioi 0) ∧
      IntegrableOn (fun t ↦ η t ^ 2 * t ^ (d + 1)) (Set.Ioi 0) ∧
      IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0) := by rfl

/-- The zero function belongs to `InRadialFormDomain d` for every `d`. -/
@[simp]
theorem inRadialFormDomain_zero (d : ℕ) : InRadialFormDomain d 0 := by
  refine ⟨contDiffOn_const, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma continuousOn_deriv_Ioi {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Set.Ioi 0)) :
    ContinuousOn (deriv η) (Set.Ioi 0) :=
  ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
    (by simpa using hη : ContDiffOn ℝ ((0 : ℕ) + 1) η (Set.Ioi 0))).2.2.continuousOn

private lemma differentiableAt_Ioi {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ η t :=
  (hη.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero

private lemma differentiableAt_deriv_Ioi2 {u₀ : ℝ → ℝ} (hu₀ : ContDiffOn ℝ 2 u₀ (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (deriv u₀) t :=
  differentiableAt_Ioi ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
    (hu₀ : ContDiffOn ℝ ((1 : ℕ∞) + 1) u₀ (Set.Ioi 0))).2.2 ht

private lemma intervalIntegral_tendsto_Ioc_left {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Set.Ioc 0 b)) :
    Tendsto (fun a ↦ ∫ x in a..b, f x) (𝓝[>] 0) (𝓝 (∫ x in Set.Ioc 0 b, f x)) := by
  refine ((aecover_Ioc_of_Ioc (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    tendsto_const_nhds : AECover (volume.restrict (Set.Ioc (0 : ℝ) b)) (𝓝[>] 0)
    (fun a ↦ Set.Ioc a b)).integral_tendsto_of_countably_generated hf).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with a ha
  rw [intervalIntegral.integral_of_le ha.2.le, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc, max_eq_left ha.1.le, min_self]

private lemma intervalIntegral_half_sq {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hmul : IntegrableOn (fun t ↦ η t * deriv η t) (Set.Ioc a b)) :
    ∫ t in a..b, η t * deriv η t = η b ^ 2 / 2 - η a ^ 2 / 2 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ η s ^ 2 / 2) (fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ ht).1
      convert ((differentiableAt_Ioi hη ht0).hasDerivAt.pow 2).div_const 2 using 1; ring)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hmul)

private lemma integral_Ioi_zero_of_hasDerivAt_of_tendsto {F f : ℝ → ℝ} {m₀ m₁ : ℝ}
    (hderiv : ∀ t > 0, HasDerivAt F (f t) t) (hf : IntegrableOn f (Set.Ioi 0))
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 m₀)) (hinf : Tendsto F atTop (𝓝 m₁)) :
    ∫ t in Set.Ioi (0 : ℝ), f t = m₁ - m₀ := by
  have hf_Ioc : IntegrableOn f (Set.Ioc (0 : ℝ) 1) := hf.mono_set Set.Ioc_subset_Ioi_self
  have hIoc : ∫ t in Set.Ioc (0 : ℝ) 1, f t = F 1 - m₀ := by
    refine tendsto_nhds_unique (intervalIntegral_tendsto_Ioc_left zero_lt_one hf_Ioc)
      ((h0.const_sub (F 1)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
      (fun t ht ↦ hderiv t (lt_of_lt_of_le ha.1 (Set.uIcc_of_le ha.2.le ▸ ht).1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).mpr
        (hf_Ioc.mono_set (Set.Ioc_subset_Ioc_left ha.1.le)))).symm
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi hf_Ioc (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)), hIoc,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht ↦ hderiv t (lt_of_lt_of_le zero_lt_one ht))
      (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hinf]; ring

/-- If `η` is `C^1` on `(0, ∞)` with `η^2 / t` and `(η')^2 * t` integrable on `(0, ∞)`,
then `η * η'` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_deriv_of_sq_div_and_deriv_sq_mul {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Ioi 0)) (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ η t * deriv η t) (Set.Ioi 0) := by
  refine ((h1.add h2).div_const 2).mono'
    ((hη.continuousOn.mul (continuousOn_deriv_Ioi hη)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
  rw [Real.norm_eq_abs, abs_mul]
  have hEq : (η t ^ 2 / t + deriv η t ^ 2 * t) * t = η t ^ 2 + deriv η t ^ 2 * t ^ 2 := by
    field_simp [ht0.ne']
  exact le_of_mul_le_mul_right (show |η t| * |deriv η t| * t ≤
      ((fun t ↦ η t ^ 2 / t) + fun t ↦ deriv η t ^ 2 * t) t / 2 * t by
    change |η t| * |deriv η t| * t ≤ (η t ^ 2 / t + deriv η t ^ 2 * t) / 2 * t
    nlinarith [sq_nonneg (|η t| - t * |deriv η t|), sq_abs (η t), sq_abs (deriv η t)]) ht0

private lemma sq_div_log_contradiction {η : ℝ → ℝ}
    (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0)) {L a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hge : ∀ t ∈ Set.Icc a b, L ≤ η t ^ 2)
    (hlog : max (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 / t) 0 + 1 ≤ L * Real.log (b / a)) : False := by
  have hle := intervalIntegral.integral_mono_on hab
    ((continuousOn_const.div continuousOn_id fun _ (hx : _ ∈ Set.Icc a b) ↦
      (lt_of_lt_of_le ha hx.1).ne').intervalIntegrable_of_Icc hab :
      IntervalIntegrable (fun t ↦ L / t) volume a b)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (h1.mono_set fun _ ht ↦ lt_trans ha ht.1))
    fun t ht ↦ div_le_div_of_nonneg_right (hge t ht) (lt_of_lt_of_le ha ht.1).le
  rw [show ∫ t in a..b, L / t = L * Real.log (b / a) by
        rw [show (fun t : ℝ ↦ L / t) = fun t ↦ L * t⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
          intervalIntegral.integral_const_mul, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)],
      intervalIntegral.integral_of_le hab] at hle
  have hsub := setIntegral_mono_set h1
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      div_nonneg (sq_nonneg _) (Set.mem_Ioi.mp ht).le)
    (Eventually.of_forall fun _ (ht : _ ∈ Set.Ioc a b) ↦ lt_trans ha ht.1)
  linarith [le_max_left (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 / t) 0]

private lemma tendsto_sq_limit_zero {η : ℝ → ℝ} {L : ℝ} {f : Filter ℝ} [f.NeBot]
    (hlim : Tendsto (fun t ↦ η t ^ 2 / 2) f (𝓝 L))
    (hcontra : ∀ L > 0, (∀ᶠ t in f, L / 2 < η t ^ 2 / 2) → False) : L = 0 := by
  by_contra hne
  exact hcontra L (lt_of_le_of_ne (ge_of_tendsto' hlim fun _ ↦ by positivity) (Ne.symm hne))
    (hlim.eventually (Ioi_mem_nhds (half_lt_self
      (lt_of_le_of_ne (ge_of_tendsto' hlim fun _ ↦ by positivity) (Ne.symm hne)))))

private lemma tendsto_sq_atTop_of_sq_div_and_deriv_sq_mul {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Ioi 0)) (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) :
    Tendsto (fun t ↦ η t ^ 2) atTop (𝓝 0) := by
  have hmul1 := (integrableOn_mul_deriv_of_sq_div_and_deriv_sq_mul hη h1 h2).mono_set
    (Set.Ioi_subset_Ioi zero_le_one)
  have hlim : Tendsto (fun b ↦ η b ^ 2 / 2) atTop
      (𝓝 (η 1 ^ 2 / 2 + ∫ t in Set.Ioi (1 : ℝ), η t * deriv η t)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hmul1 tendsto_id).const_add _).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb; dsimp only [id_eq]
    linarith [intervalIntegral_half_sq hη zero_lt_one hb (hmul1.mono_set Set.Ioc_subset_Ioi_self)]
  have hL0 := tendsto_sq_limit_zero hlim fun L hL_pos hev ↦ by
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    set R₀ := max R 1; set K := max (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 / t) 0 + 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine sq_div_log_contradiction h1 (L := L) (a := R₀) (b := R₀ * Real.exp (K / L)) hR₀_pos
      (by nlinarith [Real.one_le_exp (show 0 ≤ K / L by positivity)])
      (fun t (ht : t ∈ Set.Icc R₀ _) ↦ by linarith [hR t ((le_max_left R 1).trans ht.1)]) ?_
    rw [mul_div_cancel_left₀ _ hR₀_pos.ne', Real.log_exp, mul_div_cancel₀ _ hL_pos.ne']
  simpa [hL0] using (hlim.const_mul 2).congr fun t ↦ by ring

private lemma tendsto_sq_nhdsGT_zero_of_sq_div_and_deriv_sq_mul {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Ioi 0)) (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) :
    Tendsto (fun t ↦ η t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hmul_Ioc : IntegrableOn (fun t ↦ η t * deriv η t) (Set.Ioc 0 1) :=
    (integrableOn_mul_deriv_of_sq_div_and_deriv_sq_mul hη h1 h2).mono_set Set.Ioc_subset_Ioi_self
  have hlim : Tendsto (fun a ↦ η a ^ 2 / 2) (𝓝[>] 0)
      (𝓝 (η 1 ^ 2 / 2 - ∫ t in Set.Ioc (0 : ℝ) 1, η t * deriv η t)) := by
    refine ((intervalIntegral_tendsto_Ioc_left zero_lt_one hmul_Ioc).const_sub _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    linarith [intervalIntegral_half_sq hη ha.1 ha.2.le
      (hmul_Ioc.mono_set (Set.Ioc_subset_Ioc_left ha.1.le))]
  have hL0 := tendsto_sq_limit_zero hlim fun L hL_pos hev ↦ by
    obtain ⟨δ, (hδ_pos : 0 < δ), hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
    set K := max (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 / t) 0 + 1; set ε := δ * Real.exp (-(K / L))
    refine sq_div_log_contradiction h1 (L := L) (a := ε) (b := δ) (by positivity)
      (by nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ K / L by positivity))])
      (fun t (ht : t ∈ Set.Icc ε δ) ↦ by
        have hlt : L / 2 < η t ^ 2 / 2 := hδ ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2⟩
        linarith) ?_
    rw [show δ / ε = Real.exp (K / L) by
          dsimp only [ε]; rw [div_mul_eq_div_div, div_self hδ_pos.ne', one_div, ← Real.exp_neg,
            neg_neg], Real.log_exp, mul_div_cancel₀ _ hL_pos.ne']
  simpa [hL0] using (hlim.const_mul 2).congr fun t ↦ by ring

private lemma tendsto_zero_of_tendsto_sq_zero {η : ℝ → ℝ} {f : Filter ℝ}
    (h : Tendsto (fun t ↦ η t ^ 2) f (𝓝 0)) : Tendsto η f (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ 2) (by positivity)] with t ht
  rw [Real.dist_eq, sub_zero] at ht ⊢
  rw [abs_of_nonneg (sq_nonneg (η t))] at ht
  nlinarith [sq_abs (η t), abs_nonneg (η t)]

/-- Boundary vanishing at `+∞`: if `η` is `C^1` on `(0, ∞)` with `η^2 / t` and `(η')^2 * t`
integrable on `(0, ∞)`, then `η(t) → 0` as `t → +∞`. -/
theorem tendsto_atTop_zero_of_sq_div_and_deriv_sq_mul {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Ioi 0)) (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) :
    Tendsto η atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_sq_zero (tendsto_sq_atTop_of_sq_div_and_deriv_sq_mul hη h1 h2)

/-- Boundary vanishing at `0⁺`: if `η` is `C^1` on `(0, ∞)` with `η^2 / t` and `(η')^2 * t`
integrable on `(0, ∞)`, then `η(t) → 0` as `t → 0⁺`. -/
theorem tendsto_nhdsGT_zero_of_sq_div_and_deriv_sq_mul {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Set.Ioi 0)) (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) :
    Tendsto η (𝓝[>] 0) (𝓝 0) :=
  tendsto_zero_of_tendsto_sq_zero (tendsto_sq_nhdsGT_zero_of_sq_div_and_deriv_sq_mul hη h1 h2)

/-- Integration by parts on `(0, ∞)`: if `η` is `C^1` on `(0, ∞)` with `η^2 / t` and
`(η')^2 * t` integrable on `(0, ∞)`, then `∫_{(0, ∞)} η(t) η'(t) dt = 0`. -/
theorem integral_mul_deriv_eq_zero {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Set.Ioi 0))
    (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) :
    (∫ t in Set.Ioi (0 : ℝ), η t * deriv η t) = 0 := by
  linarith [integral_Ioi_zero_of_hasDerivAt_of_tendsto (fun _ ht ↦ by
      convert ((differentiableAt_Ioi hη ht).hasDerivAt.pow 2).div_const 2 using 1; ring)
    (integrableOn_mul_deriv_of_sq_div_and_deriv_sq_mul hη h1 h2)
    (by simpa using (tendsto_sq_nhdsGT_zero_of_sq_div_and_deriv_sq_mul hη h1 h2).div_const 2)
    (by simpa using (tendsto_sq_atTop_of_sq_div_and_deriv_sq_mul hη h1 h2).div_const 2)]

/-- Pointwise quantitative bound on `(0, ∞)`: if `η` is `C^1` on `(0, ∞)` with `η^2 / t` and
`(η')^2 * t` integrable on `(0, ∞)`, then `η(t)^2 ≤ 2 ∫_{(0, ∞)} |η(s) η'(s)| ds` for all
`t > 0`. -/
theorem sq_le_two_mul_integral_abs_mul_deriv {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Set.Ioi 0))
    (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    η t ^ 2 ≤ 2 * ∫ s in Set.Ioi (0 : ℝ), |η s * deriv η s| := by
  have hmul := integrableOn_mul_deriv_of_sq_div_and_deriv_sq_mul hη h1 h2
  have h0 : Tendsto (fun s ↦ η s ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_sq_nhdsGT_zero_of_sq_div_and_deriv_sq_mul hη h1 h2).div_const 2
  have hmul_Ioc := hmul.mono_set (Set.Ioc_subset_Ioi_self (a := t))
  have hftc_lim : η t ^ 2 / 2 = ∫ s in Set.Ioc (0 : ℝ) t, η s * deriv η s := by
    refine tendsto_nhds_unique (by simpa using h0.const_sub (η t ^ 2 / 2))
      ((intervalIntegral_tendsto_Ioc_left ht hmul_Ioc).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha
    exact intervalIntegral_half_sq hη ha.1 ha.2.le
      (hmul_Ioc.mono_set (Set.Ioc_subset_Ioc_left ha.1.le))
  linarith [setIntegral_mono_on hmul_Ioc hmul_Ioc.abs measurableSet_Ioc fun _ _ ↦ le_abs_self _,
    setIntegral_mono_set hmul.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Set.Ioc_subset_Ioi_self (a := t)))]

/-- Uniform boundedness on `(0, ∞)`: if `η` is `C^1` on `(0, ∞)` with `η^2 / t` and
`(η')^2 * t` integrable on `(0, ∞)`, then `η` is uniformly bounded on `(0, ∞)`. -/
theorem exists_norm_le_of_sq_div_and_deriv_sq_mul {η : ℝ → ℝ} (hη : ContDiffOn ℝ 1 η (Set.Ioi 0))
    (h1 : IntegrableOn (fun t ↦ η t ^ 2 / t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t ↦ deriv η t ^ 2 * t) (Set.Ioi 0)) :
    ∃ M : ℝ, ∀ t > 0, ‖η t‖ ≤ M :=
  ⟨Real.sqrt (2 * ∫ s in Set.Ioi (0 : ℝ), |η s * deriv η s|), fun t ht ↦ by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_le_two_mul_integral_abs_mul_deriv hη h1 h2 ht)⟩

/-! ### Section 2: Logarithmic cutoff density -/

private def logCutoffBump (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x) * Real.smoothTransition (2 + x)

private lemma contDiff_logCutoffBump : ContDiff ℝ (⊤ : ℕ∞) logCutoffBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private lemma logCutoffBump_sq_le_one (x : ℝ) : logCutoffBump x ^ 2 ≤ 1 := by
  have h0 : 0 ≤ logCutoffBump x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : logCutoffBump x ≤ 1 := by
    simpa only [logCutoffBump, mul_one] using mul_le_mul (Real.smoothTransition.le_one (2 - x))
      (Real.smoothTransition.le_one (2 + x)) (Real.smoothTransition.nonneg _) zero_le_one
  nlinarith

private lemma logCutoffBump_eq_one {x : ℝ} (hx : |x| ≤ 1) : logCutoffBump x = 1 := by
  rw [abs_le] at hx; dsimp only [logCutoffBump]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private lemma logCutoffBump_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : logCutoffBump x = 0 := by
  dsimp only [logCutoffBump]; rcases le_abs.mp hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - x) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 + x) (by linarith), mul_zero]

private lemma exists_bound_deriv_logCutoffBump :
    ∃ C ≥ 0, ∀ x : ℝ, |deriv logCutoffBump x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_logCutoffBump.continuous_deriv (by simp)).continuousOn (s := Set.Icc (-3 : ℝ) 3))
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)
  · have hgt : 2 < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      exact lt_abs.mpr (hx.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)))
    rw [(EventuallyEq.deriv_eq <| (continuous_abs.continuousAt.eventually (Ioi_mem_nhds hgt)).mono
      fun _ hy ↦ logCutoffBump_eq_zero hy.le), deriv_const, abs_zero]
    exact le_max_right _ _

/-- **Logarithmic cutoff density**: every `η` in `InRadialFormDomain d` can be approximated in all
four weighted `L^2` norms by a sequence of functions in `InRadialFormDomain d` supported in compact
subintervals `[a, b] ⊂ (0, ∞)`. -/
theorem exists_compactSupport_approx_radialFormDomain {d : ℕ} {η : ℝ → ℝ}
    (hη : InRadialFormDomain d η) :
    ∃ ηk : ℕ → ℝ → ℝ, (∀ k, InRadialFormDomain d (ηk k)) ∧
      (∀ k, ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t, t ∉ Set.Icc a b → ηk k t = 0) ∧
      Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), ηk k t ^ 2 / t) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 / t)) ∧
      Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), ηk k t ^ 2 * t) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t)) ∧
      Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), ηk k t ^ 2 * t ^ (d + 1)) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t ^ (d + 1))) ∧
      Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), deriv (ηk k) t ^ 2 * t) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), deriv η t ^ 2 * t)) := by
  rcases hη with ⟨hη_c1, h_div, h_mul, h_pow, h_deriv⟩
  let χ : ℕ → ℝ → ℝ := fun k t ↦ logCutoffBump (Real.log t / ((k : ℝ) + 1))
  let ηk : ℕ → ℝ → ℝ := fun k t ↦ if 0 < t then χ k t * η t else 0
  have hχ_c1 : ∀ k, ContDiffOn ℝ 1 (χ k) (Set.Ioi 0) := fun k ↦
    (contDiff_logCutoffBump.of_le (by simp)).comp_contDiffOn
      ((ContDiffOn.log contDiffOn_id fun _ (ht : 0 < _) ↦ ht.ne').div_const _)
  have hηk_c1 : ∀ k, ContDiffOn ℝ 1 (ηk k) (Set.Ioi 0) := fun k ↦
    ((hχ_c1 k).mul hη_c1).congr fun _ (ht : 0 < _) ↦ by simp [ηk, ht]
  have hηk_deriv : ∀ k, ∀ t > 0, deriv (ηk k) t =
      (deriv logCutoffBump (Real.log t / ((k : ℝ) + 1)) / (((k : ℝ) + 1) * t)) * η t +
        χ k t * deriv η t := fun k t ht ↦ by
    have hev : ηk k =ᶠ[𝓝 t] fun s ↦ χ k s * η s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s); simp [ηk, hs]
    have hχd : HasDerivAt (χ k) (deriv logCutoffBump (Real.log t / ((k : ℝ) + 1)) *
        (1 / (((k : ℝ) + 1) * t))) t :=
      (contDiff_logCutoffBump.differentiable (by simp) _).hasDerivAt.comp t <|
        ((Real.hasDerivAt_log ht.ne').div_const ((k : ℝ) + 1)).congr_deriv (by
          field_simp [ht.ne', Nat.cast_add_one_ne_zero k])
    rw [hev.deriv_eq]; change deriv (χ k * η) t = _
    rw [(hχd.mul (differentiableAt_Ioi hη_c1 ht).hasDerivAt).deriv]; ring
  have hlim_log : ∀ t : ℝ, Tendsto (fun k : ℕ ↦ Real.log t / ((k : ℝ) + 1)) atTop (𝓝 0) := fun _ ↦
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hχ_ev_one : ∀ t > 0, ∀ᶠ k : ℕ in atTop, χ k t = 1 := fun t _ ↦
    ((hlim_log t).eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun k hk ↦
      logCutoffBump_eq_one (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hk.le)
  have hχ_deriv_ev_zero : ∀ t > 0, ∀ᶠ k : ℕ in atTop,
      deriv logCutoffBump (Real.log t / ((k : ℝ) + 1)) = 0 := fun t _ ↦
    ((hlim_log t).eventually (Metric.ball_mem_nhds 0 (half_pos zero_lt_one))).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk
      rw [(show logCutoffBump =ᶠ[𝓝 (Real.log t / ((k : ℝ) + 1))] (fun _ ↦ (1 : ℝ)) by
        filter_upwards [Metric.ball_mem_nhds _ (half_pos zero_lt_one)] with y hy
        rw [Metric.mem_ball, Real.dist_eq] at hy
        exact logCutoffBump_eq_one (by
          linarith [abs_sub_abs_le_abs_sub y (Real.log t / ((k : ℝ) + 1))])).deriv_eq, deriv_const]
  have hweight : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Ioi 0) → (∀ t > 0, 0 ≤ w t) →
      IntegrableOn (fun t ↦ η t ^ 2 * w t) (Set.Ioi 0) →
      (∀ k, IntegrableOn (fun t ↦ ηk k t ^ 2 * w t) (Set.Ioi 0)) ∧
      Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), ηk k t ^ 2 * w t) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * w t)) := fun {w} hw_c hw_nn hw_int ↦ by
    have hmeas : ∀ k, AEStronglyMeasurable (fun t ↦ ηk k t ^ 2 * w t)
        (volume.restrict (Set.Ioi 0)) := fun k ↦
      (((hηk_c1 k).continuousOn.pow 2).mul hw_c).aestronglyMeasurable measurableSet_Ioi
    have hbound : ∀ k, ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        ‖ηk k t ^ 2 * w t‖ ≤ η t ^ 2 * w t := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn t ht0))]
      simp only [ηk, ht0, ↓reduceIte, mul_pow]
      nlinarith [logCutoffBump_sq_le_one (Real.log t / ((k : ℝ) + 1)),
        mul_nonneg (sq_nonneg (η t)) (hw_nn t ht0)]
    refine ⟨fun k ↦ hw_int.mono' (hmeas k) (hbound k),
      tendsto_integral_of_dominated_convergence (fun t ↦ η t ^ 2 * w t) hmeas hw_int hbound <|
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ tendsto_const_nhds.congr' <|
          (hχ_ev_one t ht).mono fun k hk ↦ by simp [ηk, Set.mem_Ioi.mp ht, hk]⟩
  have hdiv_res := hweight (w := fun t ↦ t⁻¹) (continuousOn_inv₀.mono fun _ (ht : 0 < _) ↦ ht.ne')
    (fun _ ht ↦ inv_nonneg.mpr ht.le) (by simpa only [div_eq_mul_inv] using h_div)
  have hmul_res := hweight (w := fun t ↦ t) continuousOn_id (fun _ ht ↦ ht.le) h_mul
  have hpow_res := hweight (w := fun t ↦ t ^ (d + 1)) (continuousOn_id.pow _)
    (fun _ ht ↦ pow_nonneg ht.le _) h_pow
  obtain ⟨C, _, hC⟩ := exists_bound_deriv_logCutoffBump
  let dom : ℝ → ℝ := fun t ↦ 2 * C ^ 2 * (η t ^ 2 / t) + 2 * (deriv η t ^ 2 * t)
  have hdom_int := (h_div.const_mul (2 * C ^ 2)).add (h_deriv.const_mul 2)
  have hmeas_d : ∀ k, AEStronglyMeasurable (fun t ↦ deriv (ηk k) t ^ 2 * t)
      (volume.restrict (Set.Ioi 0)) := fun k ↦
    (((continuousOn_deriv_Ioi (hηk_c1 k)).pow 2).mul continuousOn_id).aestronglyMeasurable
      measurableSet_Ioi
  have hbound_d : ∀ k, ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ‖deriv (ηk k) t ^ 2 * t‖ ≤ dom t := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) ht0.le), hηk_deriv k t ht0]
    set x := Real.log t / ((k : ℝ) + 1)
    set u := deriv logCutoffBump x / (((k : ℝ) + 1) * t) * η t; set v := χ k t * deriv η t
    have hu_le : u ^ 2 * t ≤ C ^ 2 * (η t ^ 2 / t) := by
      have hCd : deriv logCutoffBump x ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (deriv logCutoffBump x)]) (hC x)
      rw [show u ^ 2 * t = (deriv logCutoffBump x ^ 2 / ((k : ℝ) + 1) ^ 2) * (η t ^ 2 / t) by
        dsimp only [u]; field_simp [ht0.ne', Nat.cast_add_one_ne_zero k]]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr <| hCd.trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) k])
          (sq_nonneg C)) (by positivity)
    have hv_le : v ^ 2 * t ≤ deriv η t ^ 2 * t := by
      rw [show v ^ 2 = χ k t ^ 2 * deriv η t ^ 2 from mul_pow _ _ _]
      nlinarith [logCutoffBump_sq_le_one x, mul_nonneg (sq_nonneg (deriv η t)) ht0.le]
    dsimp only [dom]; nlinarith [sq_nonneg (u - v)]
  refine ⟨ηk, fun k ↦ ⟨hηk_c1 k, by simpa only [div_eq_mul_inv] using hdiv_res.1 k,
      hmul_res.1 k, hpow_res.1 k, hdom_int.mono' (hmeas_d k) (hbound_d k)⟩,
    fun k ↦ ⟨Real.exp (-2 * ((k : ℝ) + 1)), Real.exp (2 * ((k : ℝ) + 1)), Real.exp_pos _,
      Real.exp_lt_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]), fun t ht ↦ ?_⟩,
    by simpa only [div_eq_mul_inv] using hdiv_res.2, hmul_res.2, hpow_res.2,
    tendsto_integral_of_dominated_convergence dom hmeas_d hdom_int hbound_d ?_⟩
  · dsimp only [ηk]; split_ifs with ht0
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hge : 2 ≤ |Real.log t / ((k : ℝ) + 1)| := by
        rcases ht with h | h
        · have hlt := (div_lt_iff₀ hkpos).mpr
            (by simpa only [Real.log_exp] using Real.log_lt_log ht0 h)
          exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl ((lt_div_iff₀ hkpos).mpr
            (by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h)).le)
      dsimp only [χ]; rw [logCutoffBump_eq_zero hge, zero_mul]
    · rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ_ev_one t ht, hχ_deriv_ev_zero t ht] with k hk1 hk0
    rw [hηk_deriv k t ht, hk0, hk1]; simp

/-! ### Section 3: Radial quadratic form and ground-state energy -/

/-- Parametric weighted radial quadratic form
`Q_{d, λ}(η) = ∫_0^∞ (d^2 / (4 t^2) η(t)^2 + λ t^d η(t)^2 + η'(t)^2) t dt`. -/
def radialQuadFormParam (d : ℕ) (lam : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + lam * t ^ d * η t ^ 2 + deriv η t ^ 2) * t

/-- Definitional unfolding of `radialQuadFormParam`. -/
theorem radialQuadFormParam_def (d : ℕ) (lam : ℝ) (η : ℝ → ℝ) :
    radialQuadFormParam d lam η = ∫ t in Set.Ioi (0 : ℝ),
      ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + lam * t ^ d * η t ^ 2 + deriv η t ^ 2) * t := by rfl

/-- The parametric quadratic form vanishes on `0`. -/
@[simp]
theorem radialQuadFormParam_zero (d : ℕ) (lam : ℝ) : radialQuadFormParam d lam 0 = 0 := by
  simp [radialQuadFormParam_def]

/-- Unit-coupling (`λ = 1`) weighted radial quadratic form `Q_d(η) = Q_{d, 1}(η)`. -/
def radialQuadForm (d : ℕ) (η : ℝ → ℝ) : ℝ := radialQuadFormParam d 1 η

/-- Definitional unfolding of `radialQuadForm`. -/
theorem radialQuadForm_def (d : ℕ) (η : ℝ → ℝ) :
    radialQuadForm d η = radialQuadFormParam d 1 η := by rfl

/-- The unit-coupling quadratic form vanishes on `0`. -/
@[simp]
theorem radialQuadForm_zero (d : ℕ) : radialQuadForm d 0 = 0 := by simp [radialQuadForm_def]

/-- Ground-state energy `e_d` of the weighted radial Schrödinger operator `H_d` on
`L^2((0, ∞), t dt)`. -/
def radialGroundStateEnergy (d : ℕ) : ℝ :=
  sInf {q : ℝ | ∃ η, InRadialFormDomain d η ∧
    (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) = 1 ∧ q = radialQuadForm d η}

/-- Definitional unfolding of `radialGroundStateEnergy`. -/
theorem radialGroundStateEnergy_def (d : ℕ) :
    radialGroundStateEnergy d =
      sInf {q : ℝ | ∃ η, InRadialFormDomain d η ∧
        (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) = 1 ∧ q = radialQuadForm d η} := by rfl

private lemma integrableOn_radialQuadFormParam_integrand {d : ℕ} {lam : ℝ} {η : ℝ → ℝ}
    (hη : InRadialFormDomain d η) :
    IntegrableOn (fun t ↦
      ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + lam * t ^ d * η t ^ 2 + deriv η t ^ 2) * t)
      (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (((hη.2.1.const_mul ((d : ℝ) ^ 2 / 4)).add (hη.2.2.2.1.const_mul lam)).add hη.2.2.2.2)
    (fun t ht ↦ by
      simp only [Pi.add_apply]; field_simp [(Set.mem_Ioi.mp ht).ne']; rw [pow_succ]; ring)
    measurableSet_Ioi

/-- Decomposition of `radialQuadFormParam d lam η` into the three weighted `L^2` integrals. -/
theorem radialQuadFormParam_eq_sum {d : ℕ} {lam : ℝ} {η : ℝ → ℝ} (hη : InRadialFormDomain d η) :
    radialQuadFormParam d lam η =
      (d : ℝ) ^ 2 / 4 * (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 / t) +
        lam * (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t ^ (d + 1)) +
        ∫ t in Set.Ioi (0 : ℝ), deriv η t ^ 2 * t := by
  rcases hη with ⟨_, h_div, _, h_pow, h_deriv⟩; rw [radialQuadFormParam_def]
  have h1 := h_div.const_mul ((d : ℝ) ^ 2 / 4); have h2 := h_pow.const_mul lam
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        (by field_simp [(Set.mem_Ioi.mp ht).ne']; rw [pow_succ]; ring :
          ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + lam * t ^ d * η t ^ 2 + deriv η t ^ 2) * t =
          ((d : ℝ) ^ 2 / 4 * (η t ^ 2 / t) + lam * (η t ^ 2 * t ^ (d + 1))) + deriv η t ^ 2 * t),
    integral_add (f := fun t ↦ (d : ℝ) ^ 2 / 4 * (η t ^ 2 / t) + lam * (η t ^ 2 * t ^ (d + 1)))
      (h1.add h2) h_deriv, integral_add h1 h2, integral_const_mul, integral_const_mul]

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-c * t)) (Set.Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := c)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one hc).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_one, neg_mul]) measurableSet_Ioi

private lemma integral_pos_of_continuousOn_Ioi_pos {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ t > 0, 0 < f t) : 0 < ∫ t in Set.Ioi (0 : ℝ), f t :=
  lt_of_lt_of_le (intervalIntegral.integral_pos (a := (1 : ℝ)) (b := 2) (by norm_num)
      (hf_cont.mono fun _ ht ↦ lt_of_lt_of_le zero_lt_one ht.1)
      (fun _ ht ↦ (hf_pos _ (lt_trans zero_lt_one ht.1)).le)
      ⟨1, ⟨le_rfl, by norm_num⟩, hf_pos 1 zero_lt_one⟩) <| by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set hf_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hf_pos t ht).le)
      (Eventually.of_forall fun _ ht ↦ lt_trans zero_lt_one ht.1)

private lemma radialQuadFormParam_nonneg {d : ℕ} {lam : ℝ} {η : ℝ → ℝ} (hlam : 0 ≤ lam) :
    0 ≤ radialQuadFormParam d lam η :=
  radialQuadFormParam_def d lam η ▸
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by have ht0 : 0 < t := ht; positivity

private lemma inRadialFormDomain_const_mul {d : ℕ} {η : ℝ → ℝ} (c : ℝ)
    (hη : InRadialFormDomain d η) : InRadialFormDomain d (fun t ↦ c * η t) :=
  ⟨contDiffOn_const.mul hη.1,
    IntegrableOn.congr_fun (hη.2.1.const_mul (c ^ 2)) (fun _ _ ↦ by ring) measurableSet_Ioi,
    IntegrableOn.congr_fun (hη.2.2.1.const_mul (c ^ 2)) (fun _ _ ↦ by ring) measurableSet_Ioi,
    IntegrableOn.congr_fun (hη.2.2.2.1.const_mul (c ^ 2)) (fun _ _ ↦ by ring) measurableSet_Ioi,
    IntegrableOn.congr_fun (hη.2.2.2.2.const_mul (c ^ 2)) (fun t ht ↦ by
      rw [deriv_const_mul _ (differentiableAt_Ioi hη.1 ht)]; ring) measurableSet_Ioi⟩

private lemma normalized_inv_sqrt_sq {η : ℝ → ℝ} {I : ℝ}
    (hI_eq : I = ∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) (hI_pos : 0 < I) :
    (∫ t in Set.Ioi (0 : ℝ), ((Real.sqrt I)⁻¹ * η t) ^ 2 * t) = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        (by ring : ((Real.sqrt I)⁻¹ * η t) ^ 2 * t = (Real.sqrt I)⁻¹ ^ 2 * (η t ^ 2 * t)),
    integral_const_mul, ← hI_eq, inv_pow, Real.sq_sqrt hI_pos.le, inv_mul_cancel₀ hI_pos.ne']

private lemma exists_normalized_inRadialFormDomain (d : ℕ) :
    ∃ η, InRadialFormDomain d η ∧ (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) = 1 := by
  let η₀ : ℝ → ℝ := fun t ↦ t * Real.exp (-t)
  have hη₀_c1 : ContDiffOn ℝ 1 η₀ (Set.Ioi 0) :=
    (contDiff_id.mul (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  have hη₀_deriv : ∀ t : ℝ, deriv η₀ t = (1 - t) * Real.exp (-t) := fun t ↦
    (((hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).congr_deriv
      (by simp; ring) : HasDerivAt η₀ ((1 - t) * Real.exp (-t)) t).deriv
  have hip : ∀ n, IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t) ^ 2) (Set.Ioi 0) := fun n ↦
    (integrableOn_pow_mul_exp_neg_Ioi n zero_lt_two).congr_fun
      (fun _ _ ↦ by dsimp only; rw [← Real.exp_nat_mul]; congr 2; ring) measurableSet_Ioi
  have hη₀_dom : InRadialFormDomain d η₀ := ⟨hη₀_c1,
    (hip 1).congr_fun (fun t ht ↦ by dsimp only [η₀]; field_simp [(Set.mem_Ioi.mp ht).ne'])
      measurableSet_Ioi,
    (hip 3).congr_fun (fun _ _ ↦ by dsimp only [η₀]; ring) measurableSet_Ioi,
    (hip (d + 3)).congr_fun (fun _ _ ↦ by dsimp only [η₀]; ring_nf) measurableSet_Ioi,
    IntegrableOn.congr_fun (((hip 1).sub ((hip 2).const_mul 2)).add (hip 3))
      (fun t _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; rw [hη₀_deriv t]; ring)
      measurableSet_Ioi⟩
  exact ⟨_, inRadialFormDomain_const_mul _ hη₀_dom, normalized_inv_sqrt_sq rfl <|
    integral_pos_of_continuousOn_Ioi_pos hη₀_dom.2.2.1
      ((hη₀_c1.continuousOn.pow 2).mul continuousOn_id) fun t ht ↦ by dsimp only [η₀]; positivity⟩

/-- Non-vacuity witness: for every `d : ℕ`, `InRadialFormDomain d` is nonempty. -/
theorem exists_inRadialFormDomain (d : ℕ) : ∃ η : ℝ → ℝ, InRadialFormDomain d η :=
  let ⟨η, hη, _⟩ := exists_normalized_inRadialFormDomain d; ⟨η, hη⟩

/-- Non-tautology witness: for every `d : ℕ`, `1 ∉ InRadialFormDomain d`. -/
theorem exists_not_inRadialFormDomain (d : ℕ) : ∃ η : ℝ → ℝ, ¬ InRadialFormDomain d η := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have h1 : IntegrableOn (fun t : ℝ ↦ t) (Set.Ioi 1) := by
    simpa only [one_pow, one_mul] using h.2.2.1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  set M := ∫ t in Set.Ioi (1 : ℝ), t; set B := max (2 * max M 0 + 2) 1
  have hle : ∫ t in (1 : ℝ)..B, t ≤ M := by
    rw [intervalIntegral.integral_of_le (le_max_right _ _)]
    exact setIntegral_mono_set h1 ((ae_restrict_mem measurableSet_Ioi).mono
      fun t (ht : 1 < t) ↦ by change (0 : ℝ) ≤ t; linarith)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  simp only [integral_id, one_pow] at hle
  nlinarith [le_max_left (2 * max M 0 + 2) 1, le_max_left M 0, le_max_right M 0]

private lemma bddBelow_radialQuadFormParam_set (d : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow {q : ℝ | ∃ η, InRadialFormDomain d η ∧
      (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) = 1 ∧ q = radialQuadFormParam d lam η} :=
  ⟨0, fun _ ⟨_, _, _, hq⟩ ↦ hq ▸ radialQuadFormParam_nonneg hlam⟩

/-- Upper bound for `radialGroundStateEnergy d` from any normalized function in the form domain. -/
theorem radialGroundStateEnergy_le {d : ℕ} {η : ℝ → ℝ} (hη : InRadialFormDomain d η)
    (hnorm : (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) = 1) :
    radialGroundStateEnergy d ≤ radialQuadForm d η :=
  csInf_le (bddBelow_radialQuadFormParam_set d zero_le_one) ⟨η, hη, hnorm, rfl⟩

/-- Unnormalized variational inequality: `e_d * ∫ η^2 t ≤ Q_d(η)` for every `η` in the radial
form domain. -/
theorem radialGroundStateEnergy_mul_le_radialQuadForm {d : ℕ} {η : ℝ → ℝ}
    (hη : InRadialFormDomain d η) :
    radialGroundStateEnergy d * (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) ≤ radialQuadForm d η := by
  set I := ∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t
  have hI_nn : 0 ≤ I :=
    setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ mul_nonneg (sq_nonneg _) ht.out.le
  rcases hI_nn.eq_or_lt with hI0 | hIpos
  · rw [← hI0, mul_zero]; exact radialQuadFormParam_nonneg zero_le_one
  · have hq : radialQuadForm d (fun t ↦ (Real.sqrt I)⁻¹ * η t) = I⁻¹ * radialQuadForm d η := by
      rw [radialQuadForm_def, radialQuadFormParam_def, radialQuadForm_def,
        radialQuadFormParam_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [deriv_const_mul _ (differentiableAt_Ioi hη.1 ht)]
      linear_combination (((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 +
        1 * t ^ d * η t ^ 2 + deriv η t ^ 2) * t) *
        (by rw [inv_pow, Real.sq_sqrt hIpos.le] : (Real.sqrt I)⁻¹ ^ 2 = I⁻¹)
    have hmul := mul_le_mul_of_nonneg_right (hq ▸ radialGroundStateEnergy_le
      (inRadialFormDomain_const_mul _ hη) (normalized_inv_sqrt_sq rfl hIpos)) hIpos.le
    rwa [mul_comm I⁻¹, mul_assoc, inv_mul_cancel₀ hIpos.ne', mul_one] at hmul

/-- Strict positivity of the radial ground-state energy: `0 < e_d` for every `d ≥ 1`. -/
theorem radialGroundStateEnergy_pos {d : ℕ} (hd : 1 ≤ d) : 0 < radialGroundStateEnergy d := by
  obtain ⟨η₀, hη₀, hnorm₀⟩ := exists_normalized_inRadialFormDomain d
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ?_
  rw [radialGroundStateEnergy_def]
  refine le_csInf ⟨_, η₀, hη₀, hnorm₀, rfl⟩ fun q ⟨η, hη, hnorm, hq⟩ ↦ ?_
  rw [hq, radialQuadForm_def, radialQuadFormParam_def]
  have hle : ∫ t in Set.Ioi (0 : ℝ), (1 / 4 : ℝ) * (η t ^ 2 * t) ≤ ∫ t in Set.Ioi (0 : ℝ),
      ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + 1 * t ^ d * η t ^ 2 + deriv η t ^ 2) * t :=
    setIntegral_mono_on (hη.2.2.1.const_mul _)
      (integrableOn_radialQuadFormParam_integrand hη) measurableSet_Ioi fun t (ht0 : 0 < t) ↦ by
        have hpot : (1 / 4 : ℝ) ≤ (d : ℝ) ^ 2 / (4 * t ^ 2) + t ^ d := by
          rcases le_or_gt t 1 with ht1 | ht1
          · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            linarith [(div_le_div_iff₀ (by norm_num) (by positivity)).mpr
              (by nlinarith : 1 * (4 * t ^ 2) ≤ (d : ℝ) ^ 2 * 4), pow_nonneg ht0.le d]
          · linarith [one_le_pow₀ (n := d) ht1.le,
              show (0 : ℝ) ≤ (d : ℝ) ^ 2 / (4 * t ^ 2) by positivity]
        nlinarith [mul_nonneg (sq_nonneg (η t)) ht0.le, mul_nonneg (sq_nonneg (deriv η t)) ht0.le]
  rwa [integral_const_mul, hnorm, mul_one] at hle

private lemma integrableOn_comp_mul_left_Ioi_iff {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t ↦ f (a * t)) (Set.Ioi 0) ↔ IntegrableOn f (Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    show (Set.Ioi (0 : ℝ)).indicator (fun t ↦ f (a * t)) =
      fun t ↦ (Set.Ioi (0 : ℝ)).indicator f (a * t) from funext fun t ↦ by
        by_cases ht : 0 < t
        · simp [ht, mul_pos ha ht]
        · simp [ht, show ¬ (0 < a * t) from fun h ↦ ht (pos_of_mul_pos_right h ha.le)]]
  exact integrable_comp_mul_left_iff ((Set.Ioi (0 : ℝ)).indicator f) ha.ne'

private lemma deriv_scale_Ioi {η : ℝ → ℝ} (hc1 : ContDiffOn ℝ 1 η (Set.Ioi 0)) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) : deriv (fun s ↦ a * η (a * s)) t = a ^ 2 * deriv η (a * t) :=
  ((((differentiableAt_Ioi hc1 (mul_pos ha ht)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id t).const_mul a)).const_mul a).congr_deriv (by ring) :
    HasDerivAt (fun s ↦ a * η (a * s)) (a ^ 2 * deriv η (a * t)) t).deriv

private lemma inRadialFormDomain_scale {d : ℕ} {η : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hη : InRadialFormDomain d η) : InRadialFormDomain d (fun t ↦ a * η (a * t)) :=
  have hcomp : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioi 0) →
      IntegrableOn (fun t ↦ f (a * t)) (Set.Ioi 0) := (integrableOn_comp_mul_left_Ioi_iff ha).mpr
  ⟨contDiffOn_const.mul (hη.1.comp (contDiffOn_const.mul contDiffOn_id) fun _ ht ↦ mul_pos ha ht),
    IntegrableOn.congr_fun ((hcomp hη.2.1).const_mul (a ^ 3))
      (fun t ht ↦ by field_simp [ha.ne', (Set.mem_Ioi.mp ht).ne']) measurableSet_Ioi,
    IntegrableOn.congr_fun ((hcomp hη.2.2.1).const_mul a)
      (fun _ _ ↦ by field_simp [ha.ne']) measurableSet_Ioi,
    IntegrableOn.congr_fun ((hcomp hη.2.2.2.1).const_mul (a ^ 2 / a ^ (d + 1)))
      (fun _ _ ↦ by rw [mul_pow, mul_pow]; field_simp [ha.ne']) measurableSet_Ioi,
    IntegrableOn.congr_fun ((hcomp hη.2.2.2.2).const_mul (a ^ 3))
      (fun t ht ↦ by rw [deriv_scale_Ioi hη.1 ha ht]; ring) measurableSet_Ioi⟩

/-- Scaling law for the parametric radial ground-state energy: for `d : ℕ` and `λ > 0`, the
infimum of `radialQuadFormParam d λ` over normalized functions in `InRadialFormDomain d` equals
`λ ^ (2 / (d + 2)) * radialGroundStateEnergy d`. -/
theorem sInf_radialQuadFormParam_eq {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    sInf {q : ℝ | ∃ η, InRadialFormDomain d η ∧
      (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) = 1 ∧ q = radialQuadFormParam d lam η} =
      lam ^ (2 / ((d : ℝ) + 2)) * radialGroundStateEnergy d := by
  set a := lam ^ (1 / ((d : ℝ) + 2)); have ha : 0 < a := Real.rpow_pos_of_pos hlam _
  have ha_pow : a ^ (d + 2) = lam := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
      show 1 / ((d : ℝ) + 2) * ((d + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]
  have hscale_norm : ∀ {c : ℝ}, 0 < c → ∀ η : ℝ → ℝ,
      ∫ t in Set.Ioi (0 : ℝ), (c * η (c * t)) ^ 2 * t =
        ∫ u in Set.Ioi (0 : ℝ), η u ^ 2 * u := fun {c} hc η ↦ by
    rw [show ∫ t in Set.Ioi (0 : ℝ), (c * η (c * t)) ^ 2 * t =
          c * ∫ t in Set.Ioi (0 : ℝ), (η (c * t) ^ 2 * (c * t)) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      integral_comp_mul_left_Ioi (fun u ↦ η u ^ 2 * u) 0 hc, mul_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hscale_quad : ∀ η, InRadialFormDomain d η →
      radialQuadFormParam d lam (fun t ↦ a * η (a * t)) = a ^ 2 * radialQuadForm d η :=
    fun η hη ↦ by
      rw [radialQuadFormParam_def, radialQuadForm_def, radialQuadFormParam_def,
        show ∫ t in Set.Ioi (0 : ℝ),
            ((d : ℝ) ^ 2 / (4 * t ^ 2) * (a * η (a * t)) ^ 2 +
              lam * t ^ d * (a * η (a * t)) ^ 2 + deriv (fun s ↦ a * η (a * s)) t ^ 2) * t =
            a ^ 3 * ∫ t in Set.Ioi (0 : ℝ),
              ((d : ℝ) ^ 2 / (4 * (a * t) ^ 2) * η (a * t) ^ 2 +
                1 * (a * t) ^ d * η (a * t) ^ 2 + deriv η (a * t) ^ 2) * (a * t) by
          rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [deriv_scale_Ioi hη.1 ha ht, ← ha_pow, pow_succ, pow_succ, mul_pow]
          field_simp [ha.ne', (Set.mem_Ioi.mp ht).ne']; ring,
        integral_comp_mul_left_Ioi (fun u ↦ ((d : ℝ) ^ 2 / (4 * u ^ 2) * η u ^ 2 +
          1 * u ^ d * η u ^ 2 + deriv η u ^ 2) * u) 0 ha, mul_zero, smul_eq_mul]
      field_simp [ha.ne']
  obtain ⟨η₀, hη₀, hnorm₀⟩ := exists_normalized_inRadialFormDomain d
  rw [show lam ^ (2 / ((d : ℝ) + 2)) = a ^ 2 by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; congr 1; push_cast; ring,
    radialGroundStateEnergy_def]
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' (by positivity : 0 < a ^ 2)]
    refine le_csInf ⟨_, η₀, hη₀, hnorm₀, rfl⟩ fun q ⟨η, hη, hnorm, hq⟩ ↦ ?_
    rw [div_le_iff₀' (by positivity : 0 < a ^ 2), hq, ← hscale_quad η hη]
    exact csInf_le (bddBelow_radialQuadFormParam_set d hlam.le)
      ⟨_, inRadialFormDomain_scale ha hη, by rw [hscale_norm ha η, hnorm], rfl⟩
  · refine le_csInf ⟨_, η₀, hη₀, hnorm₀, rfl⟩ fun q ⟨ζ, hζ, hnorm, hq⟩ ↦ ?_
    let η : ℝ → ℝ := fun u ↦ a⁻¹ * ζ (a⁻¹ * u)
    have hη_dom := inRadialFormDomain_scale (inv_pos.mpr ha) hζ
    rw [hq, show ζ = fun t ↦ a * η (a * t) from funext fun t ↦ by dsimp only [η]; simp [ha.ne'],
      hscale_quad η hη_dom]
    exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_radialQuadFormParam_set d zero_le_one)
      ⟨η, hη_dom, by rw [hscale_norm (inv_pos.mpr ha) ζ, hnorm], rfl⟩) (sq_nonneg a)

private lemma radialQuadForm_tendsto_of_approx {d : ℕ} {η : ℝ → ℝ} {ηk : ℕ → ℝ → ℝ}
    (hη : InRadialFormDomain d η) (hηk : ∀ k, InRadialFormDomain d (ηk k))
    (hdiv : Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), ηk k t ^ 2 / t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 / t)))
    (hpow : Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), ηk k t ^ 2 * t ^ (d + 1)) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t ^ (d + 1))))
    (hder : Tendsto (fun k ↦ ∫ t in Set.Ioi (0 : ℝ), deriv (ηk k) t ^ 2 * t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), deriv η t ^ 2 * t))) :
    Tendsto (fun k ↦ radialQuadForm d (ηk k)) atTop (𝓝 (radialQuadForm d η)) := by
  have hlim := ((hdiv.const_mul ((d : ℝ) ^ 2 / 4)).add (hpow.const_mul 1)).add hder
  rw [← radialQuadFormParam_eq_sum hη, ← radialQuadForm_def] at hlim
  exact hlim.congr fun k ↦ by rw [radialQuadForm_def, radialQuadFormParam_eq_sum (hηk k)]

/-! ### Section 4: Ground-state factorization theorem -/

private lemma hasDerivAt_flux_eigenfunction {d : ℕ} {E₀ t : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_smooth : ContDiffOn ℝ 2 u₀ (Set.Ioi 0)) (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Set.Ioi 0))
    (ht : 0 < t) (hu₀_eig : -deriv (deriv u₀) t - t⁻¹ * deriv u₀ t +
      ((d : ℝ) ^ 2 / (4 * t ^ 2) + t ^ d) * u₀ t = E₀ * u₀ t) :
    HasDerivAt (fun s ↦ s * u₀ s * deriv u₀ s)
      (u₀ t * deriv u₀ t + t * deriv u₀ t ^ 2 + t * u₀ t * deriv (deriv u₀) t) t ∧
    t * u₀ t * deriv (deriv u₀) t + u₀ t * deriv u₀ t =
      ((d : ℝ) ^ 2 / (4 * t ^ 2) + t ^ d) * u₀ t ^ 2 * t - E₀ * (u₀ t ^ 2 * t) := by
  refine ⟨(((hasDerivAt_id t).mul (differentiableAt_Ioi hu₀_c1 ht).hasDerivAt).mul
      (differentiableAt_deriv_Ioi2 hu₀_smooth ht).hasDerivAt).congr_deriv (by simp; ring), ?_⟩
  linarith [congrArg (fun x ↦ t * u₀ t * x) hu₀_eig,
    show t * u₀ t * (t⁻¹ * deriv u₀ t) = u₀ t * deriv u₀ t by field_simp [ht.ne']]

private lemma radialQuadForm_ge_of_compactSupport_eigenfunction {d : ℕ} {E₀ : ℝ}
    {u₀ η : ℝ → ℝ} (hu₀_smooth : ContDiffOn ℝ 2 u₀ (Set.Ioi 0))
    (hu₀_pos : ∀ t > 0, 0 < u₀ t) (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Set.Ioi 0))
    (hu₀_eig : ∀ t > 0, -deriv (deriv u₀) t - t⁻¹ * deriv u₀ t +
      ((d : ℝ) ^ 2 / (4 * t ^ 2) + t ^ d) * u₀ t = E₀ * u₀ t)
    (hη : InRadialFormDomain d η)
    (hsupp : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t, t ∉ Set.Icc a b → η t = 0) :
    E₀ * (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) ≤ radialQuadForm d η := by
  obtain ⟨a, b, ha, _, hsupp⟩ := hsupp
  let φ : ℝ → ℝ := fun t ↦ η t / u₀ t; let H : ℝ → ℝ := fun t ↦ t * φ t ^ 2 * u₀ t * deriv u₀ t
  have hφ_deriv : ∀ t > 0, HasDerivAt φ ((deriv η t * u₀ t - η t * deriv u₀ t) / u₀ t ^ 2) t :=
    fun t ht ↦ (differentiableAt_Ioi hη.1 ht).hasDerivAt.div
      (differentiableAt_Ioi hu₀_c1 ht).hasDerivAt (hu₀_pos t ht).ne'
  have hH_deriv : ∀ t > 0, HasDerivAt H
      ((((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + 1 * t ^ d * η t ^ 2 + deriv η t ^ 2) * t -
        E₀ * (η t ^ 2 * t)) - t * (deriv φ t * u₀ t) ^ 2) t := fun t ht ↦ by
    have hu_ne := (hu₀_pos t ht).ne'; have hφ' := (hφ_deriv t ht).deriv
    obtain ⟨h1, hmul_eig⟩ := hasDerivAt_flux_eigenfunction hu₀_smooth hu₀_c1 ht (hu₀_eig t ht)
    have h2 : HasDerivAt (fun s ↦ φ s ^ 2) (2 * φ t * deriv φ t) t := by
      convert ((hφ_deriv t ht).congr_deriv hφ'.symm).pow 2 using 1; ring
    rw [show H = fun s ↦ φ s ^ 2 * (s * u₀ s * deriv u₀ s) from funext fun _ ↦ by
      dsimp only [H]; ring]
    refine (h2.mul h1).congr_deriv ?_
    have hφ'_def : deriv φ t * u₀ t = deriv η t - φ t * deriv u₀ t := by
      rw [hφ']; dsimp only [φ]; field_simp [hu_ne]
    linear_combination
      (by rw [hmul_eig]; linear_combination (((d : ℝ) ^ 2 / (4 * t ^ 2) + t ^ d) * t - E₀ * t) *
        (by rw [← mul_pow, div_mul_cancel₀ _ hu_ne] : φ t ^ 2 * u₀ t ^ 2 = η t ^ 2) :
        φ t ^ 2 * (t * u₀ t * deriv (deriv u₀) t + u₀ t * deriv u₀ t) =
        ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + 1 * t ^ d * η t ^ 2) * t - E₀ * (η t ^ 2 * t)) +
      (by rw [hφ'_def]; ring : 2 * φ t * (deriv φ t * u₀ t) * (t * deriv u₀ t) +
        φ t ^ 2 * (t * deriv u₀ t ^ 2) + t * (deriv φ t * u₀ t) ^ 2 = deriv η t ^ 2 * t)
  have hQ_int := integrableOn_radialQuadFormParam_integrand (lam := 1) hη
  have hrem_int : IntegrableOn (fun t ↦ t * (deriv φ t * u₀ t) ^ 2) (Set.Ioi 0) := by
    have hφ_c : ContinuousOn (deriv φ) (Set.Ioi 0) :=
      (((continuousOn_deriv_Ioi hη.1 |>.mul hu₀_c1.continuousOn).sub
        (hη.1.continuousOn.mul (continuousOn_deriv_Ioi hu₀_c1))).div
        (hu₀_c1.continuousOn.pow 2) fun t ht ↦ pow_ne_zero 2 (hu₀_pos t ht).ne').congr
        fun t ht ↦ (hφ_deriv t ht).deriv
    refine ((integrable_indicator_iff measurableSet_Icc).mpr
      (((continuousOn_id.mul ((hφ_c.mul hu₀_c1.continuousOn).pow 2)) :
        ContinuousOn (fun t ↦ t * (deriv φ t * u₀ t) ^ 2) (Set.Ioi 0)).mono
        fun _ (ht : _ ∈ Set.Icc a b) ↦ lt_of_lt_of_le ha ht.1).integrableOn_Icc).integrableOn
      |>.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    by_cases hmem : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hmem]; rfl
    · rw [Set.indicator_of_notMem hmem, (show φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hmem] with s hs
        dsimp only [φ]; rw [hsupp s hs, zero_div]).deriv_eq, deriv_const]; ring
  have hE_int : IntegrableOn (fun t ↦ E₀ * (η t ^ 2 * t)) (Set.Ioi 0) := hη.2.2.1.const_mul E₀
  have hQE_int : IntegrableOn (fun t ↦
      ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + 1 * t ^ d * η t ^ 2 + deriv η t ^ 2) * t -
      E₀ * (η t ^ 2 * t)) (Set.Ioi 0) := hQ_int.sub hE_int
  have htot := integral_Ioi_zero_of_hasDerivAt_of_tendsto hH_deriv (hQE_int.sub hrem_int)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' <| by
      filter_upwards [Ioo_mem_nhdsGT ha] with t ht
      dsimp only [H, φ]; rw [hsupp t fun h ↦ absurd ht.2 h.1.not_gt]; simp)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' <| by
      filter_upwards [Ioi_mem_atTop b] with t ht
      dsimp only [H, φ]; rw [hsupp t fun h ↦ absurd ht h.2.not_gt]; simp)
  rw [sub_self, integral_sub hQE_int hrem_int, integral_sub hQ_int hE_int,
    integral_const_mul] at htot
  rw [radialQuadForm_def, radialQuadFormParam_def]
  linarith [setIntegral_nonneg (μ := volume) measurableSet_Ioi fun t (ht : 0 < t) ↦
    mul_nonneg ht.le (sq_nonneg (deriv φ t * u₀ t))]

/-- **Ground-state factorization theorem**: if `u₀` is a strictly positive `C^2` eigenfunction of
`H_d` on `(0, ∞)` with eigenvalue `E₀`, belonging to `InRadialFormDomain d` with positive
weighted `L^2` norm and vanishing boundary flux `t u₀(t) u₀'(t) → 0` at `0⁺` and `+∞`, then
`radialGroundStateEnergy d = E₀`. -/
theorem radialGroundStateEnergy_eq_of_positive_eigenfunction {d : ℕ} {E₀ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_smooth : ContDiffOn ℝ 2 u₀ (Set.Ioi 0))
    (hu₀_pos : ∀ t > 0, 0 < u₀ t) (hu₀_dom : InRadialFormDomain d u₀)
    (hu₀_norm_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), u₀ t ^ 2 * t)
    (hu₀_eig : ∀ t > 0, -deriv (deriv u₀) t - t⁻¹ * deriv u₀ t +
      ((d : ℝ) ^ 2 / (4 * t ^ 2) + t ^ d) * u₀ t = E₀ * u₀ t)
    (hu₀_bdry0 : Tendsto (fun t ↦ t * u₀ t * deriv u₀ t) (𝓝[>] 0) (𝓝 0))
    (hu₀_bdryInf : Tendsto (fun t ↦ t * u₀ t * deriv u₀ t) atTop (𝓝 0)) :
    radialGroundStateEnergy d = E₀ := by
  refine le_antisymm ?_ ?_
  · have hQ_int := integrableOn_radialQuadFormParam_integrand (lam := 1) hu₀_dom
    have hE_int : IntegrableOn (fun t ↦ E₀ * (u₀ t ^ 2 * t)) (Set.Ioi 0) :=
      hu₀_dom.2.2.1.const_mul E₀
    have hzero := integral_Ioi_zero_of_hasDerivAt_of_tendsto
      (f := fun t ↦
        ((d : ℝ) ^ 2 / (4 * t ^ 2) * u₀ t ^ 2 + 1 * t ^ d * u₀ t ^ 2 + deriv u₀ t ^ 2) * t -
        E₀ * (u₀ t ^ 2 * t))
      (fun t ht ↦ let ⟨h1, hmul_eig⟩ :=
        hasDerivAt_flux_eigenfunction hu₀_smooth hu₀_dom.1 ht (hu₀_eig t ht); h1.congr_deriv (by
          linarith))
      (hQ_int.sub hE_int) hu₀_bdry0 hu₀_bdryInf
    rw [sub_self, integral_sub hQ_int hE_int, integral_const_mul] at hzero
    exact le_of_mul_le_mul_right ((show radialQuadForm d u₀ =
        E₀ * ∫ t in Set.Ioi (0 : ℝ), u₀ t ^ 2 * t by
      rw [radialQuadForm_def, radialQuadFormParam_def]; linarith) ▸
      radialGroundStateEnergy_mul_le_radialQuadForm hu₀_dom) hu₀_norm_pos
  · obtain ⟨η₀, hη₀, hnorm₀⟩ := exists_normalized_inRadialFormDomain d
    rw [radialGroundStateEnergy_def]
    refine le_csInf ⟨_, η₀, hη₀, hnorm₀, rfl⟩ fun q ⟨η, hη, hnorm, hq⟩ ↦ ?_
    obtain ⟨ηk, hηk_dom, hηk_supp, hdiv_t, hmul_t, hpow_t, hder_t⟩ :=
      exists_compactSupport_approx_radialFormDomain hη
    rw [hq]; exact le_of_tendsto_of_tendsto (by simpa [hnorm] using hmul_t.const_mul E₀)
      (radialQuadForm_tendsto_of_approx hη hηk_dom hdiv_t hpow_t hder_t)
      (Eventually.of_forall fun k ↦ radialQuadForm_ge_of_compactSupport_eigenfunction
        hu₀_smooth hu₀_pos hu₀_dom.1 hu₀_eig (hηk_dom k) (hηk_supp k))

/-! ### Section 5: Exact ground-state energies `e_1 = Real.airyAiNegZero 1` and `e_2 = 4` -/

/-- `-Real.airyAiNegZero 1` is the greatest real zero of `Real.airyAi`. -/
theorem isGreatest_airyAi_zeros :
    IsGreatest {x : ℝ | Real.airyAi x = 0} (-Real.airyAiNegZero 1) := by
  refine ⟨Real.airyAi_neg_airyAiNegZero le_rfl, fun x hx ↦ ?_⟩
  obtain ⟨m, hm, _⟩ := (Real.airyAi_neg_eq_zero_iff (-x)).mp (by simpa using hx)
  linarith [Real.strictMono_airyAiNegZero.monotone hm]

/-- `Real.airyAi` is strictly positive strictly to the right of its greatest zero
`-Real.airyAiNegZero 1`. -/
theorem airyAi_pos_of_gt_neg_airyAiNegZero {x : ℝ} (hx : -Real.airyAiNegZero 1 < x) :
    0 < Real.airyAi x := by
  by_cases hx0 : 0 ≤ x
  · exact Real.airyAi_pos_of_nonneg hx0
  · push Not at hx0; by_contra hle; push Not at hle
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx0.le Real.continuous_airyAi.continuousOn
      ⟨hle, (Real.airyAi_pos_of_nonneg le_rfl).le⟩
    exact absurd (isGreatest_airyAi_zeros.2 hc0) (not_le.mpr (hx.trans_le hc.1))

private lemma integrableOn_Ioi_of_const_and_exp {f : ℝ → ℝ} {R c₁ c₂ : ℝ} {n : ℕ}
    (hR : 0 < R) (hcont : ContinuousOn f (Set.Ioi 0)) (hsmall : ∀ t ∈ Set.Ioc 0 R, |f t| ≤ c₁)
    (hlarge : ∀ t > R, |f t| ≤ c₂ * (t ^ n * Real.exp (-2 * t))) :
    IntegrableOn f (Set.Ioi 0) :=
  (Set.Ioc_union_Ioi_eq_Ioi hR.le) ▸ IntegrableOn.union
    ((integrableOn_const (C := c₁) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        (Real.norm_eq_abs _).trans_le (hsmall t ht)))
    (((integrableOn_pow_mul_exp_neg_Ioi n zero_lt_two).mono_set
        (Set.Ioi_subset_Ioi hR.le) |>.const_mul c₂).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi hR.le)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        (Real.norm_eq_abs _).trans_le (hlarge t ht)))

private lemma sq_le_sq_of_abs_le {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) h

private lemma abs_neg_half_add_le {a b B₁ B₂ : ℝ} (h1 : |a| ≤ B₁) (h2 : |b| ≤ B₂) :
    |-(1 / 2) * a + b| ≤ 1 / 2 * B₁ + B₂ := by
  have := abs_add_le (-(1 / 2) * a) b
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith

private lemma rpow_neg_half_div {t : ℝ} (ht : 0 < t) : t ^ (-3 / 2 : ℝ) = t ^ (-1 / 2 : ℝ) / t := by
  rw [show (-3 / 2 : ℝ) = -1 / 2 + -1 by norm_num, Real.rpow_add ht, Real.rpow_neg_one,
    ← div_eq_mul_inv]

private lemma airyDeriv_differentiable : Differentiable ℝ (deriv Real.airyAi) := by
  simpa only [iteratedDeriv_one] using Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

private lemma airy_ground_state_derivs (a₁ : ℝ) :
    let u₀ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) * Real.airyAi (t - a₁)
    (∀ t > 0, HasDerivAt u₀
      (-(1 / 2) * t ^ (-3 / 2 : ℝ) * Real.airyAi (t - a₁) +
        t ^ (-1 / 2 : ℝ) * deriv Real.airyAi (t - a₁)) t) ∧
    (∀ t > 0, HasDerivAt (deriv u₀)
      ((3 / 4) * t ^ (-5 / 2 : ℝ) * Real.airyAi (t - a₁) -
        t ^ (-3 / 2 : ℝ) * deriv Real.airyAi (t - a₁) +
        t ^ (-1 / 2 : ℝ) * ((t - a₁) * Real.airyAi (t - a₁))) t) := by
  intro u₀
  have hA : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.airyAi (s - a₁)) (deriv Real.airyAi (t - a₁)) t :=
    fun t ↦ ((Real.differentiable_airyAi (t - a₁)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const a₁)).congr_deriv (mul_one _)
  have hd1 : ∀ t > 0, HasDerivAt u₀ (-(1 / 2) * t ^ (-3 / 2 : ℝ) * Real.airyAi (t - a₁) +
      t ^ (-1 / 2 : ℝ) * deriv Real.airyAi (t - a₁)) t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')).mul (hA t)).congr_deriv
      (by rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]; ring)
  refine ⟨hd1, fun t ht ↦ ?_⟩
  have hA' : HasDerivAt (fun s ↦ deriv Real.airyAi (s - a₁))
      ((t - a₁) * Real.airyAi (t - a₁)) t := by
    have h := (airyDeriv_differentiable (t - a₁)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const a₁)
    rwa [Real.deriv_deriv_airyAi, mul_one] at h
  refine ((((Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl ht.ne')).const_mul
      (-(1 / 2))).mul (hA t) |>.add ((Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ))
      (Or.inl ht.ne')).mul hA')).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact (hd1 s hs).deriv)).congr_deriv ?_
  rw [show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num, show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]; ring

private lemma airy_ground_state_bounds :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (Real.airyAiNegZero 1 + 1),
        |deriv Real.airyAi (t - Real.airyAiNegZero 1)| ≤ M) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (Real.airyAiNegZero 1 + 1),
        |Real.airyAi (t - Real.airyAiNegZero 1)| ≤ M * t) ∧
      (∀ t ≥ Real.airyAiNegZero 1 + 1,
        |Real.airyAi (t - Real.airyAiNegZero 1)| ≤ K * Real.exp (-t)) ∧
      (∀ t ≥ Real.airyAiNegZero 1 + 1,
        |deriv Real.airyAi (t - Real.airyAiNegZero 1)| ≤ K * Real.exp (-t)) := by
  set a₁ := Real.airyAiNegZero 1; set R := a₁ + 1
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((airyDeriv_differentiable.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (s := Set.Icc 0 R))
  set M := max M₁ 0
  have hAi'_small : ∀ t ∈ Set.Icc (0 : ℝ) R, |deriv Real.airyAi (t - a₁)| ≤ M :=
    fun t ht ↦ (Real.norm_eq_abs _ ▸ hM₁ t ht).trans (le_max_left _ _)
  obtain ⟨C₁, _, hC₁⟩ := Real.exists_abs_airyAi_le_exp_neg 1 zero_lt_one
  obtain ⟨C₂, _, hC₂⟩ := Real.exists_abs_deriv_airyAi_le_exp_neg 1 zero_lt_one
  set K := max (C₁ * Real.exp a₁) (C₂ * Real.exp a₁)
  have hexp_shift : ∀ t : ℝ, Real.exp (-1 * (t - a₁)) = Real.exp a₁ * Real.exp (-t) :=
    fun t ↦ by rw [← Real.exp_add]; congr 1; ring
  refine ⟨M, K, le_max_right _ _, le_trans (by positivity) (le_max_left _ _), hAi'_small,
    fun t ht ↦ ?_,
    (fun t ht ↦ (hC₁ (t - a₁) (by linarith)).trans <| by
      rw [hexp_shift, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
    (fun t ht ↦ (hC₂ (t - a₁) (by linarith)).trans <| by
      rw [hexp_shift, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Real.airyAi (x - a₁))
    (fun s ↦ deriv Real.airyAi (s - a₁)) ht.1
    (Real.continuous_airyAi.comp (continuous_id.sub continuous_const)).continuousOn
    fun s _ ↦ ((Real.differentiable_airyAi (s - a₁)).hasDerivAt.comp s
      ((hasDerivAt_id s).sub_const a₁)).congr_deriv (mul_one _)
  rw [show Real.airyAi (0 - a₁) = 0 by rw [zero_sub]; exact Real.airyAi_neg_airyAiNegZero le_rfl,
    sub_zero, sub_zero, eq_div_iff ht.1.ne'] at hslope
  rw [← hslope, abs_mul, abs_of_pos ht.1]
  exact mul_le_mul_of_nonneg_right (hAi'_small c ⟨hc.1.le, hc.2.le.trans ht.2⟩) ht.1.le

private lemma rpow_neg_half_sq_mul {t : ℝ} (ht : 0 < t) : (t ^ (-1 / 2 : ℝ)) ^ 2 * t = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
    Real.rpow_neg_one, inv_mul_cancel₀ ht.ne']

private lemma airy_ground_state_inRadialFormDomain : InRadialFormDomain 1
    (fun t ↦ t ^ (-1 / 2 : ℝ) * Real.airyAi (t - Real.airyAiNegZero 1)) := by
  set a₁ := Real.airyAiNegZero 1; set R := a₁ + 1
  have ha₁ : 0 < a₁ := Real.airyAiNegZero_pos le_rfl; have hR : 0 < R := by positivity
  let u₀ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) * Real.airyAi (t - a₁)
  have hu₀_c1 : ContDiffOn ℝ 1 u₀ (Set.Ioi 0) :=
    (ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ ht ↦ (Set.mem_Ioi.mp ht).ne').mul
      ((Real.contDiff_airyAi.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffOn
  obtain ⟨hd1, _⟩ := airy_ground_state_derivs a₁
  obtain ⟨M, K, hM0, _, hAi'_small, hAi_small, hAi_large, hAi'_large⟩ := airy_ground_state_bounds
  have hexp2 : ∀ t : ℝ, (K * Real.exp (-t)) ^ 2 = K ^ 2 * Real.exp (-2 * t) :=
    fun t ↦ by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hAi2_large : ∀ t ≥ R, Real.airyAi (t - a₁) ^ 2 ≤ K ^ 2 * Real.exp (-2 * t) :=
    fun t ht ↦ hexp2 t ▸ sq_le_sq_of_abs_le (hAi_large t ht)
  have hAi_div_small : ∀ t ∈ Set.Ioc (0 : ℝ) R, |Real.airyAi (t - a₁) / t| ≤ M := fun t ht ↦ by
    rw [abs_div, abs_of_pos ht.1]; exact (div_le_iff₀ ht.1).mpr (hAi_small t ht)
  have hAi2_small : ∀ t ∈ Set.Ioc (0 : ℝ) R, Real.airyAi (t - a₁) ^ 2 ≤ (M * R) ^ 2 := fun t ht ↦
    sq_le_sq_of_abs_le ((hAi_small t ht).trans (mul_le_mul_of_nonneg_left ht.2 hM0))
  have hu₀_sq : ∀ t > 0, u₀ t ^ 2 * t = Real.airyAi (t - a₁) ^ 2 := fun t ht ↦ by
    dsimp only [u₀]; rw [mul_pow, mul_right_comm, rpow_neg_half_sq_mul ht, one_mul]
  have hu₀_div : ∀ t > 0, u₀ t ^ 2 / t = (Real.airyAi (t - a₁) / t) ^ 2 := fun t ht ↦ by
    have h := hu₀_sq t ht; field_simp [ht.ne'] at h ⊢; linarith
  have hu₀_pow : ∀ t > 0, u₀ t ^ 2 * t ^ (1 + 1) = t * Real.airyAi (t - a₁) ^ 2 := fun t ht ↦ by
    linear_combination t * hu₀_sq t ht
  have hder_sq : ∀ t > 0, deriv u₀ t ^ 2 * t =
      (-(1 / 2) * (Real.airyAi (t - a₁) / t) + deriv Real.airyAi (t - a₁)) ^ 2 := fun t ht ↦ by
    rw [(hd1 t ht).deriv, rpow_neg_half_div ht,
      show -(1 / 2) * (t ^ (-1 / 2 : ℝ) / t) * Real.airyAi (t - a₁) +
        t ^ (-1 / 2 : ℝ) * deriv Real.airyAi (t - a₁) = t ^ (-1 / 2 : ℝ) *
        (-(1 / 2) * (Real.airyAi (t - a₁) / t) + deriv Real.airyAi (t - a₁)) by ring,
      mul_pow, mul_right_comm, rpow_neg_half_sq_mul ht, one_mul]
  refine ⟨hu₀_c1,
    integrableOn_Ioi_of_const_and_exp hR (n := 0) (c₁ := M ^ 2) (c₂ := K ^ 2)
      ((hu₀_c1.continuousOn.pow 2).div continuousOn_id fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
      (fun t ht ↦ by rw [hu₀_div t ht.1, abs_of_nonneg (sq_nonneg _)]
                     exact sq_le_sq_of_abs_le (hAi_div_small t ht))
      (fun t ht ↦ by
        rw [hu₀_div t (by linarith), abs_of_nonneg (sq_nonneg _), div_pow, pow_zero, one_mul]
        exact (div_le_self (sq_nonneg _) (by nlinarith : 1 ≤ t ^ 2)).trans (hAi2_large t ht.le)),
    integrableOn_Ioi_of_const_and_exp hR (n := 0) (c₁ := (M * R) ^ 2) (c₂ := K ^ 2)
      ((hu₀_c1.continuousOn.pow 2).mul continuousOn_id)
      (fun t ht ↦ by rw [hu₀_sq t ht.1, abs_of_nonneg (sq_nonneg _)]; exact hAi2_small t ht)
      (fun t ht ↦ by rw [hu₀_sq t (by linarith), abs_of_nonneg (sq_nonneg _), pow_zero, one_mul]
                     exact hAi2_large t ht.le),
    integrableOn_Ioi_of_const_and_exp hR (n := 1) (c₁ := R * (M * R) ^ 2) (c₂ := K ^ 2)
      ((hu₀_c1.continuousOn.pow 2).mul (continuousOn_id.pow 2))
      (fun t ht ↦ by rw [hu₀_pow t ht.1, abs_of_nonneg (mul_nonneg ht.1.le (sq_nonneg _))]
                     nlinarith [ht.2, hAi2_small t ht, sq_nonneg (Real.airyAi (t - a₁))])
      (fun t ht ↦ by rw [hu₀_pow t (by linarith),
                       abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _)), pow_one]
                     nlinarith [hAi2_large t ht.le]),
    integrableOn_Ioi_of_const_and_exp hR (n := 0) (c₁ := (3 / 2 * M) ^ 2) (c₂ := (3 / 2 * K) ^ 2)
      (((continuousOn_deriv_Ioi hu₀_c1).pow 2).mul continuousOn_id)
      (fun t ht ↦ by
        rw [hder_sq t ht.1, abs_of_nonneg (sq_nonneg _),
          show (3 / 2 * M) ^ 2 = (1 / 2 * M + M) ^ 2 by ring]
        exact sq_le_sq_of_abs_le
          (abs_neg_half_add_le (hAi_div_small t ht) (hAi'_small t ⟨ht.1.le, ht.2⟩)))
      (fun t ht ↦ by
        have ht0 : 0 < t := by linarith
        rw [hder_sq t ht0, abs_of_nonneg (sq_nonneg _), pow_zero, one_mul]
        have hle := sq_le_sq_of_abs_le (abs_neg_half_add_le
          (a := Real.airyAi (t - a₁) / t) (B₁ := K * Real.exp (-t))
          (by rw [abs_div, abs_of_pos ht0]
              exact (div_le_self (abs_nonneg _) (by linarith)).trans (hAi_large t ht.le))
          (hAi'_large t ht.le))
        rwa [show 1 / 2 * (K * Real.exp (-t)) + K * Real.exp (-t) =
          3 / 2 * (K * Real.exp (-t)) by ring, mul_pow, hexp2, ← mul_assoc, ← mul_pow] at hle)⟩

/-- Exact ground-state energy for `d = 1`: `radialGroundStateEnergy 1 = Real.airyAiNegZero 1`. -/
theorem radialGroundStateEnergy_one : radialGroundStateEnergy 1 = Real.airyAiNegZero 1 := by
  set a₁ := Real.airyAiNegZero 1; set R := a₁ + 1
  have ha₁ : 0 < a₁ := Real.airyAiNegZero_pos le_rfl; have hR : 0 < R := by positivity
  let u₀ : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ) * Real.airyAi (t - a₁)
  have hu₀_c2 : ContDiffOn ℝ 2 u₀ (Set.Ioi 0) :=
    (ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ ht ↦ (Set.mem_Ioi.mp ht).ne').mul
      ((Real.contDiff_airyAi.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hu₀_pos : ∀ t > 0, 0 < u₀ t := fun t ht ↦
    mul_pos (Real.rpow_pos_of_pos ht _) (airyAi_pos_of_gt_neg_airyAiNegZero (by linarith))
  obtain ⟨hd1, hd2⟩ := airy_ground_state_derivs a₁
  obtain ⟨M, K, _, _, hAi'_small, hAi_small, hAi_large, hAi'_large⟩ := airy_ground_state_bounds
  have hflux : ∀ t > 0, t * u₀ t * deriv u₀ t = -(1 / 2) * (Real.airyAi (t - a₁) ^ 2 / t) +
      Real.airyAi (t - a₁) * deriv Real.airyAi (t - a₁) := fun t ht ↦ by
    rw [(hd1 t ht).deriv, rpow_neg_half_div ht]; dsimp only [u₀]
    linear_combination (-(1 / 2) * (Real.airyAi (t - a₁) ^ 2 / t) +
      Real.airyAi (t - a₁) * deriv Real.airyAi (t - a₁)) *
      (by rw [← sq, mul_comm, rpow_neg_half_sq_mul ht] :
        t * (t ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) = 1)
  have hdom : InRadialFormDomain 1 u₀ := airy_ground_state_inRadialFormDomain
  refine radialGroundStateEnergy_eq_of_positive_eigenfunction hu₀_c2 hu₀_pos hdom
    (integral_pos_of_continuousOn_Ioi_pos hdom.2.2.1
      ((hdom.1.continuousOn.pow 2).mul continuousOn_id)
      fun t ht ↦ mul_pos (sq_pos_of_pos (hu₀_pos t ht)) ht)
    (fun t ht ↦ by
      rw [(hd2 t ht).deriv, (hd1 t ht).deriv]
      have h1 : t⁻¹ * t ^ (-3 / 2 : ℝ) = t ^ (-5 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
      have h2 : t⁻¹ * t ^ (-1 / 2 : ℝ) = t ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
      have h3 : t ^ (-1 / 2 : ℝ) / t ^ 2 = t ^ (-5 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
        norm_num
      dsimp only [u₀]; push_cast; rw [one_pow, pow_one, add_mul,
        show (1 : ℝ) / (4 * t ^ 2) * (t ^ (-1 / 2 : ℝ) * Real.airyAi (t - a₁)) =
          (1 / 4) * (t ^ (-1 / 2 : ℝ) / t ^ 2) * Real.airyAi (t - a₁) by ring, h3]
      linear_combination (1 / 2 * Real.airyAi (t - a₁)) * h1 - deriv Real.airyAi (t - a₁) * h2)
    ?_ ?_
  · refine squeeze_zero_norm' ?_ (by simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul (3 / 2 * M ^ 2)))
    filter_upwards [Ioc_mem_nhdsGT hR] with t ht
    rw [Real.norm_eq_abs, hflux t ht.1]
    refine (abs_neg_half_add_le (B₁ := M ^ 2 * t) (B₂ := M ^ 2 * t) ?_ ?_).trans_eq (by ring)
    · rw [abs_div, abs_of_pos ht.1, abs_pow, div_le_iff₀ ht.1]
      have hsq := sq_le_sq_of_abs_le (hAi_small t ht)
      rw [mul_pow, ← sq_abs] at hsq; nlinarith [ht.1]
    · rw [abs_mul]; nlinarith [hAi_small t ht, hAi'_small t ⟨ht.1.le, ht.2⟩,
        abs_nonneg (Real.airyAi (t - a₁)), abs_nonneg (deriv Real.airyAi (t - a₁)), ht.1]
  · refine squeeze_zero_norm' (a := fun t ↦ (3 / 2 * K ^ 2) * Real.exp (-2 * t)) ?_ (by
      simpa [Function.comp_def, neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop zero_lt_two)).const_mul (3 / 2 * K ^ 2))
    filter_upwards [eventually_ge_atTop R] with t ht
    have ht0 : 0 < t := by linarith
    have hexp2 : (K * Real.exp (-t)) ^ 2 = K ^ 2 * Real.exp (-2 * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [Real.norm_eq_abs, hflux t ht0]
    refine (abs_neg_half_add_le (B₁ := K ^ 2 * Real.exp (-2 * t)) (B₂ := K ^ 2 * Real.exp (-2 * t))
      ?_ ?_).trans_eq (by ring)
    · rw [abs_div, abs_of_pos ht0, abs_of_nonneg (sq_nonneg _)]
      exact (div_le_self (sq_nonneg _) (by linarith)).trans
        (hexp2 ▸ sq_le_sq_of_abs_le (hAi_large t ht))
    · rw [abs_mul, ← hexp2, sq]
      exact mul_le_mul (hAi_large t ht) (hAi'_large t ht) (abs_nonneg _) (by positivity)

/-- Exact ground-state energy for `d = 2`: `radialGroundStateEnergy 2 = 4`. -/
theorem radialGroundStateEnergy_two : radialGroundStateEnergy 2 = 4 := by
  let u₀ : ℝ → ℝ := fun t ↦ t * Real.exp (-t ^ 2 / 2)
  have hu₀_c2 : ContDiffOn ℝ 2 u₀ (Set.Ioi 0) :=
    (contDiff_id.mul (Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2))).contDiffOn
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
      (Real.exp (-t ^ 2 / 2) * (-t)) t := fun t ↦ (Real.hasDerivAt_exp _).comp t
    ((((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring))
  have hd1 : ∀ t : ℝ, HasDerivAt u₀ ((1 - t ^ 2) * Real.exp (-t ^ 2 / 2)) t := fun t ↦
    ((hasDerivAt_id t).mul (hexp_d t)).congr_deriv (by dsimp only [id_eq]; ring)
  have hexp_sq : ∀ t : ℝ, Real.exp (-t ^ 2 / 2) ^ 2 = Real.exp (-t ^ 2) := fun t ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hgauss : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2 / 2) ^ 2) (Set.Ioi 0) :=
    fun n ↦ (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
      (fun t _ ↦ by dsimp only; rw [Real.rpow_natCast, neg_one_mul, hexp_sq t]) measurableSet_Ioi
  have hdom : InRadialFormDomain 2 u₀ := ⟨hu₀_c2.of_le (by norm_num),
    (hgauss 1).congr_fun (fun t ht ↦ by dsimp only [u₀]; field_simp [(Set.mem_Ioi.mp ht).ne'])
      measurableSet_Ioi,
    (hgauss 3).congr_fun (fun _ _ ↦ by dsimp only [u₀]; ring) measurableSet_Ioi,
    (hgauss 5).congr_fun (fun _ _ ↦ by dsimp only [u₀]; ring) measurableSet_Ioi,
    IntegrableOn.congr_fun (((hgauss 1).sub ((hgauss 3).const_mul 2)).add (hgauss 5))
      (fun t _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; rw [(hd1 t).deriv]; ring)
      measurableSet_Ioi⟩
  have hflux : ∀ t : ℝ, t * u₀ t * deriv u₀ t = t ^ 2 * (1 - t ^ 2) * Real.exp (-t ^ 2) :=
    fun t ↦ by rw [(hd1 t).deriv]; dsimp only [u₀]; rw [← hexp_sq t]; ring
  refine radialGroundStateEnergy_eq_of_positive_eigenfunction hu₀_c2
    (fun t ht ↦ by dsimp only [u₀]; positivity) hdom
    (integral_pos_of_continuousOn_Ioi_pos hdom.2.2.1
      ((hu₀_c2.continuousOn.pow 2).mul continuousOn_id)
      fun t ht ↦ mul_pos (sq_pos_of_pos (by dsimp only [u₀]; positivity)) ht)
    (fun t ht ↦ by
      have hd2 : HasDerivAt (deriv u₀) ((t ^ 3 - 3 * t) * Real.exp (-t ^ 2 / 2)) t := by
        rw [show deriv u₀ = fun s ↦ (1 - s ^ 2) * Real.exp (-s ^ 2 / 2) from
          funext fun s ↦ (hd1 s).deriv]
        exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).mul (hexp_d t)).congr_deriv
          (by simp; ring)
      rw [hd2.deriv, (hd1 t).deriv]; dsimp only [u₀]; push_cast; field_simp [ht.ne']; ring)
    ((tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        t ^ 2 * (1 - t ^ 2) * Real.exp (-t ^ 2)).continuousAt (x := (0 : ℝ))).tendsto).congr
      fun t ↦ (hflux t).symm) ?_
  refine squeeze_zero_norm' (a := fun t ↦ t ^ 4 * Real.exp (-t)) ?_
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs, hflux t, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
    abs_of_pos (Real.exp_pos _), abs_of_nonpos (by nlinarith : 1 - t ^ 2 ≤ 0)]
  exact mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by nlinarith))
    (Real.exp_pos _).le (by positivity)

/-! ### Section 6: Equivalence with `-Δ + |x|^d` on `L^2(ℝ^{d+2})` -/

/-- Ground-state Rayleigh infimum of `-Δ + |x|^d` over compactly supported `C^1` functions on
`ℝ^{d+2}`. -/
def schrodingerRayleighInf (d : ℕ) : ℝ :=
  sInf {q : ℝ | ∃ ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ,
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∫ x, ψ x ^ 2) = 1 ∧
    q = ∫ x, (‖fderiv ℝ ψ x‖ ^ 2 + ‖x‖ ^ d * ψ x ^ 2)}

/-- Definitional unfolding of `schrodingerRayleighInf`. -/
theorem schrodingerRayleighInf_def (d : ℕ) :
    schrodingerRayleighInf d =
      sInf {q : ℝ | ∃ ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ,
        ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∫ x, ψ x ^ 2) = 1 ∧
        q = ∫ x, (‖fderiv ℝ ψ x‖ ^ 2 + ‖x‖ ^ d * ψ x ^ 2)} := by rfl

private lemma norm_fderiv_radial {d : ℕ} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (d + 2))}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f ‖x‖) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦ f ‖y‖) x‖ = |deriv f ‖x‖| := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖x‖)) (‖x‖ ^ 2) := by
    simpa [Real.sqrt_sq hxpos.le] using Real.hasDerivAt_sqrt (pow_ne_zero 2 hxpos.ne')
  have hnorm : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hcomp := hsqrt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [show (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦ ‖y‖ ^ 2) = norm from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hxpos.ne']
  change ‖fderiv ℝ (f ∘ norm) x‖ = _
  rw [(hf.hasDerivAt.comp_hasFDerivAt x hnorm).fderiv, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), innerSL_apply_norm,
    inv_mul_cancel₀ hxpos.ne', mul_one]

private lemma rpow_half_sq {r : ℝ} {d : ℕ} (hr : 0 < r) : (r ^ ((d : ℝ) / 2)) ^ 2 = r ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
    show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma radialQuadForm_eq_radial_energy {d : ℕ} {η g : ℝ → ℝ}
    (hη : InRadialFormDomain d η) (hg : ContDiffOn ℝ 1 g (Set.Ioi 0))
    (heq : ∀ r > 0, η r = r ^ ((d : ℝ) / 2) * g r) :
    radialQuadForm d η =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * (deriv g r ^ 2 + r ^ d * g r ^ 2) := by
  rw [radialQuadForm_def, radialQuadFormParam_def,
    show ∫ t in Set.Ioi (0 : ℝ),
        ((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + 1 * t ^ d * η t ^ 2 + deriv η t ^ 2) * t =
        ∫ t in Set.Ioi (0 : ℝ), (((d : ℝ) ^ 2 / (4 * t ^ 2) * η t ^ 2 + 1 * t ^ d * η t ^ 2 +
          deriv η t ^ 2) * t - (d : ℝ) * (η t * deriv η t)) by
      rw [integral_sub (integrableOn_radialQuadFormParam_integrand (lam := 1) hη)
          ((integrableOn_mul_deriv_of_sq_div_and_deriv_sq_mul hη.1 hη.2.1 hη.2.2.2.2).const_mul _),
        integral_const_mul, integral_mul_deriv_eq_zero hη.1 hη.2.1 hη.2.2.2.2, mul_zero, sub_zero]]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
  have hev : η =ᶠ[𝓝 r] fun s ↦ s ^ ((d : ℝ) / 2) * g s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr0] with s hs; exact heq s hs
  have hη' : deriv η r = ((d : ℝ) / 2) * r ^ ((d : ℝ) / 2 - 1) * g r +
      r ^ ((d : ℝ) / 2) * deriv g r := by
    rw [hev.deriv_eq]; exact ((Real.hasDerivAt_rpow_const (p := (d : ℝ) / 2) (Or.inl hr0.ne')).mul
      (differentiableAt_Ioi hg hr0).hasDerivAt).deriv
  have hdiff : deriv η r - (d : ℝ) / (2 * r) * η r = r ^ ((d : ℝ) / 2) * deriv g r := by
    rw [hη', heq r hr0, Real.rpow_sub hr0, Real.rpow_one]; field_simp [hr0.ne']; ring
  linarith [
    show ((d : ℝ) ^ 2 / (4 * r ^ 2) * η r ^ 2 + deriv η r ^ 2) * r -
        (d : ℝ) * (η r * deriv η r) = r * (deriv η r - (d : ℝ) / (2 * r) * η r) ^ 2 by
      field_simp [hr0.ne']; ring,
    show 1 * r ^ d * η r ^ 2 * r = r ^ (d + 1) * (r ^ d * g r ^ 2) by
      rw [heq r hr0, mul_pow, rpow_half_sq hr0, pow_succ]; ring,
    show r * (deriv η r - (d : ℝ) / (2 * r) * η r) ^ 2 = r ^ (d + 1) * deriv g r ^ 2 by
      rw [hdiff, mul_pow, rpow_half_sq hr0, pow_succ]; ring]

private lemma polar_slice_integrable_and_integral {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hF : Integrable F) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * F (r • θ.1)) volume.toSphere ∧
    ∫ x, F x = ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * F (r • θ.1)) ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin (d + 2))
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E) (volume.comap Subtype.val)
      (volume.toSphere.prod (Measure.volumeIoiPow (d + 1))) := by
    simpa [show Module.finrank ℝ E - 1 = d + 1 by simp [E]] using
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  let g : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → ℝ := fun p ↦ F (p.2.1 • p.1.1)
  have hg_comp : ∀ x : ({(0 : E)}ᶜ : Set E), g (homeomorphUnitSphereProd E x) = F x.1 := fun x ↦ by
    dsimp only [g]; rw [homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  have hF_prod : Integrable g (volume.toSphere.prod (Measure.volumeIoiPow (d + 1))) :=
    (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp <|
      ((integrableOn_iff_comap_subtypeVal (s := ({(0 : E)}ᶜ : Set E))
        (measurableSet_singleton (0 : E)).compl).mp hF.integrableOn).congr
        (Eventually.of_forall fun x ↦ (hg_comp x).symm)
  have hslice_eq : ∀ θ : Metric.sphere (0 : E) 1,
      (∫ r : Set.Ioi (0 : ℝ), F (r.1 • θ.1) ∂Measure.volumeIoiPow (d + 1)) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * F (r • θ.1) := fun θ ↦ by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        (fun a : ℝ ↦ Real.toNNReal (a ^ (d + 1)) • F (a • θ.1))]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
  refine ⟨hF_prod.integral_prod_left.congr (Eventually.of_forall hslice_eq), ?_⟩
  conv_lhs => rw [← restrict_compl_singleton (μ := volume) (0 : E)]
  rw [← integral_subtype_comap (measurableSet_singleton (0 : E)).compl F,
    integral_congr_ae (Eventually.of_forall fun x ↦ (hg_comp x).symm),
    hmp.integral_comp (Homeomorph.measurableEmbedding _) g, integral_prod g hF_prod]
  exact integral_congr_ae (Eventually.of_forall hslice_eq)

private lemma fderiv_eq_zero_of_ball_zero {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {R₀ : ℝ} (hψ_zero : ∀ x, R₀ < ‖x‖ → ψ x = 0)
    {x : EuclideanSpace ℝ (Fin (d + 2))} (hx : R₀ < ‖x‖) : fderiv ℝ ψ x = 0 := by
  rw [(show ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hψ_zero y (by linarith [norm_sub_norm_le x y, norm_sub_rev x y])).fderiv_eq]
  exact fderiv_const_apply 0

private lemma radial_mem_schrodingerRayleigh_set {d : ℕ} {η : ℝ → ℝ}
    (hη : InRadialFormDomain d η)
    (hsupp : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t, t ∉ Set.Icc a b → η t = 0)
    (hI_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) :
    radialQuadForm d η / (∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t) ∈
      {q : ℝ | ∃ ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ,
        ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∫ x, ψ x ^ 2) = 1 ∧
        q = ∫ x, (‖fderiv ℝ ψ x‖ ^ 2 + ‖x‖ ^ d * ψ x ^ 2)} := by
  let E := EuclideanSpace ℝ (Fin (d + 2))
  set volS : ℝ := (d + 2 : ℝ) * (volume : Measure E).real (Metric.ball 0 1)
  have hvolS_pos : 0 < volS := mul_pos (by positivity)
    (ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos _ ⟨0, by simp⟩).ne' measure_ball_lt_top.ne)
  obtain ⟨a, b, ha, _, hsupp⟩ := hsupp
  set I := ∫ t in Set.Ioi (0 : ℝ), η t ^ 2 * t; set c := (Real.sqrt (volS * I))⁻¹
  let f : ℝ → ℝ := fun r ↦ if 0 < r then r ^ (-(d : ℝ) / 2) * η r else 0
  let ψ : E → ℝ := fun x ↦ c * f ‖x‖
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0) :=
    ((ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ ht ↦ (Set.mem_Ioi.mp ht).ne').mul
      hη.1).congr fun r hr ↦ by dsimp only [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
  have hψ_ev0 : ψ =ᶠ[𝓝 (0 : E)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) ha] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy; dsimp only [ψ, f]; split_ifs with h0
    · rw [hsupp ‖y‖ fun h ↦ absurd hy h.1.not_gt, mul_zero, mul_zero]
    · exact mul_zero _
  have hrad_int : ∀ g : ℝ → ℝ,
      ∫ x : E, g ‖x‖ = volS * ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * g r := fun g ↦ by
    have h := integral_fun_norm_addHaar (μ := (volume : Measure E)) g
    have hfin : Module.finrank ℝ E = d + 2 := by simp [E]
    simp only [hfin, show d + 2 - 1 = d + 1 by omega, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_add, Nat.cast_ofNat] at h; rw [h, mul_assoc]
  have hc_sq : c ^ 2 = (volS * I)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt (mul_pos hvolS_pos hI_pos).le]
  refine ⟨ψ, contDiff_iff_contDiffAt.mpr fun x ↦ by
      by_cases hx : x = 0
      · exact hx ▸ contDiffAt_const.congr_of_eventuallyEq hψ_ev0
      · exact contDiffAt_const.mul ((hf_c1.contDiffAt
          (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx))).comp x (contDiffAt_norm ℝ hx)),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) b) fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
      apply hx; dsimp only [ψ, f]; split_ifs with h0
      · rw [hsupp ‖x‖ fun h ↦ absurd hgt h.2.not_gt, mul_zero, mul_zero]
      · exact mul_zero _, ?_, ?_⟩
  · rw [show ∫ x : E, ψ x ^ 2 = ∫ x : E, (fun r ↦ c ^ 2 * f r ^ 2) ‖x‖ from
        integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [ψ]; ring),
      hrad_int (fun r ↦ c ^ 2 * f r ^ 2),
      show ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * (c ^ 2 * f r ^ 2) = c ^ 2 * I by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
        simp only [f, hr0, ↓reduceIte, mul_pow]
        have hrp : (r ^ (-(d : ℝ) / 2)) ^ 2 = (r ^ d)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
            show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
            Real.rpow_neg hr0.le, Real.rpow_natCast]
        rw [hrp, pow_succ]; field_simp [hr0.ne'], hc_sq]
    field_simp [hvolS_pos.ne', hI_pos.ne']
  · have hpt : ∫ x : E, (‖fderiv ℝ ψ x‖ ^ 2 + ‖x‖ ^ d * ψ x ^ 2) =
        ∫ x : E, (fun r ↦ c ^ 2 * (deriv f r ^ 2 + r ^ d * f r ^ 2)) ‖x‖ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); by_cases hx : x = 0
      · subst hx
        have hev_f : f =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with r hr
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr; dsimp only [f]; split_ifs with h0
          · rw [hsupp r fun h ↦ absurd (abs_of_pos h0 ▸ hr) h.1.not_gt, mul_zero]
          · rfl
        dsimp only; rw [hψ_ev0.fderiv_eq, fderiv_const_apply 0, norm_zero]
        simp [ψ, f, hev_f.deriv_eq]
      · have hf_diff := differentiableAt_Ioi hf_c1 (norm_pos_iff.mpr hx)
        change ‖fderiv ℝ (fun y : E ↦ c * f ‖y‖) x‖ ^ 2 + ‖x‖ ^ d * (c * f ‖x‖) ^ 2 = _
        rw [norm_fderiv_radial (f := fun r ↦ c * f r) hx (hf_diff.const_mul c), sq_abs,
          deriv_const_mul _ hf_diff]; ring
    rw [hpt, hrad_int (fun r ↦ c ^ 2 * (deriv f r ^ 2 + r ^ d * f r ^ 2)),
      show ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * (c ^ 2 * (deriv f r ^ 2 + r ^ d * f r ^ 2)) =
          c ^ 2 * ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * (deriv f r ^ 2 + r ^ d * f r ^ 2) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      ← radialQuadForm_eq_radial_energy hη hf_c1 fun r hr ↦ by
        simp only [f, hr, ↓reduceIte, ← mul_assoc, ← Real.rpow_add hr]
        rw [show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul], hc_sq]
    field_simp [hvolS_pos.ne', hI_pos.ne']

private lemma integrableOn_Ioi_of_tail_zero {F : ℝ → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hFc : ContinuousOn F (Set.Icc 0 R₀)) (hF0 : ∀ r > R₀, F r = 0) :
    IntegrableOn F (Set.Ioi 0) :=
  (Set.Ioc_union_Ioi_eq_Ioi hR₀.le) ▸
    IntegrableOn.union (hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi R₀)).congr_fun
        (fun r hr ↦ (hF0 r hr).symm) measurableSet_Ioi)

private lemma radialGroundStateEnergy_mul_le_slice {d : ℕ} (hd : 1 ≤ d)
    {ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_zero : ∀ x, R₀ < ‖x‖ → ψ x = 0)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    radialGroundStateEnergy d * (∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * ψ (r • θ.1) ^ 2) ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) *
        (‖fderiv ℝ ψ (r • θ.1)‖ ^ 2 + ‖r • θ.1‖ ^ d * ψ (r • θ.1) ^ 2) := by
  have hθ_norm : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hnorm_smul : ∀ r > 0, ‖r • θ.1‖ = r := fun r hr ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ_norm, mul_one]
  let g : ℝ → ℝ := fun r ↦ ψ (r • θ.1); let η : ℝ → ℝ := fun r ↦ r ^ ((d : ℝ) / 2) * g r
  have hg_c1 : ContDiff ℝ 1 g := hψ_c1.comp (contDiff_id.smul contDiff_const)
  have hg'_cont : Continuous (deriv g) := hg_c1.continuous_deriv le_rfl
  have hg_zero : ∀ r > R₀, g r = 0 := fun r hr ↦
    hψ_zero (r • θ.1) (by rwa [hnorm_smul r (lt_trans hR₀ hr)])
  have hg_deriv0 : ∀ r > R₀, deriv g r = 0 := fun r hr ↦ by
    rw [(show g =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs; exact hg_zero s hs).deriv_eq, deriv_const]
  have hpow_pred : ∀ r : ℝ, 0 < r → r ^ d / r = r ^ (d - 1) := fun r hr ↦ by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    exact mul_div_cancel_right₀ _ hr.ne'
  have htail_g : ∀ k : ℕ, IntegrableOn (fun r ↦ r ^ k * g r ^ 2) (Set.Ioi 0) := fun k ↦
    integrableOn_Ioi_of_tail_zero hR₀ (by have := hg_c1.continuous; fun_prop)
      fun r hr ↦ by rw [hg_zero r hr]; ring
  have hη_dom : InRadialFormDomain d η := ⟨
    (ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ hr ↦ (Set.mem_Ioi.mp hr).ne').mul
      hg_c1.contDiffOn,
    (htail_g (d - 1)).congr_fun (fun r hr ↦ by
      dsimp only [η]; rw [mul_pow, rpow_half_sq hr, mul_div_right_comm, hpow_pred r hr])
      measurableSet_Ioi,
    (htail_g (d + 1)).congr_fun (fun r hr ↦ by
      dsimp only [η]; rw [mul_pow, rpow_half_sq hr, pow_succ]; ring) measurableSet_Ioi,
    (htail_g (2 * d + 1)).congr_fun (fun r hr ↦ by
      dsimp only [η]; rw [mul_pow, rpow_half_sq hr,
        show 2 * d + 1 = d + (d + 1) by omega, pow_add]; ring) measurableSet_Ioi,
    (integrableOn_Ioi_of_tail_zero (F := fun r ↦ (d : ℝ) ^ 2 / 4 * r ^ (d - 1) * g r ^ 2 +
        (d : ℝ) * r ^ d * g r * deriv g r + r ^ (d + 1) * deriv g r ^ 2) hR₀
      (by have := hg_c1.continuous; fun_prop)
      fun r hr ↦ by rw [hg_zero r hr, hg_deriv0 r hr]; ring).congr_fun (fun r (hr0 : 0 < r) ↦ by
        have hη' : deriv η r = ((d : ℝ) / 2) * r ^ ((d : ℝ) / 2 - 1) * g r +
            r ^ ((d : ℝ) / 2) * deriv g r :=
          ((Real.hasDerivAt_rpow_const (p := (d : ℝ) / 2) (Or.inl hr0.ne')).mul
            (hg_c1.differentiable one_ne_zero r).hasDerivAt).deriv
        rw [hη', Real.rpow_sub hr0, Real.rpow_one]
        have hstep : (((d : ℝ) / 2) * (r ^ ((d : ℝ) / 2) / r) * g r +
            r ^ ((d : ℝ) / 2) * deriv g r) ^ 2 * r = (r ^ ((d : ℝ) / 2)) ^ 2 *
            ((d : ℝ) ^ 2 / 4 * (g r ^ 2 / r) + (d : ℝ) * g r * deriv g r +
              r * deriv g r ^ 2) := by field_simp [hr0.ne']; ring
        rw [hstep, rpow_half_sq hr0]; dsimp only
        rw [← hpow_pred r hr0, pow_succ]; field_simp [hr0.ne']; ring) measurableSet_Ioi⟩
  have hvar := radialGroundStateEnergy_mul_le_radialQuadForm hη_dom
  have hnorm_eq : ∫ r in Set.Ioi (0 : ℝ), η r ^ 2 * r =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 1) * ψ (r • θ.1) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      dsimp only [η, g]; rw [mul_pow, rpow_half_sq hr, pow_succ]; ring
  rw [hnorm_eq, radialQuadForm_eq_radial_energy hη_dom hg_c1.contDiffOn fun _ _ ↦ rfl] at hvar
  refine hvar.trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_)
  · exact integrableOn_Ioi_of_tail_zero hR₀ (by have := hg_c1.continuous; fun_prop)
      fun r hr ↦ by rw [hg_zero r hr, hg_deriv0 r hr]; ring
  · refine integrableOn_Ioi_of_tail_zero hR₀
      (by have := hψ_c1.continuous; have := hψ_c1.continuous_fderiv one_ne_zero; fun_prop)
      fun r hr ↦ ?_
    have hf0 := fderiv_eq_zero_of_ball_zero hψ_zero (by rwa [hnorm_smul r (lt_trans hR₀ hr)])
    change r ^ (d + 1) * (‖fderiv ℝ ψ (r • θ.1)‖ ^ 2 + ‖r • θ.1‖ ^ d * g r ^ 2) = 0
    rw [hf0, norm_zero, zero_pow two_ne_zero, hg_zero r hr]; ring
  · have hgd : deriv g r = fderiv ℝ ψ (r • θ.1) θ.1 :=
      ((hψ_c1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        (by simpa using (hasDerivAt_id r).smul_const θ.1)).deriv
    have hder_le : deriv g r ^ 2 ≤ ‖fderiv ℝ ψ (r • θ.1)‖ ^ 2 := by
      rw [hgd]; exact sq_le_sq_of_abs_le <| by
        simpa [hθ_norm, Real.norm_eq_abs] using (fderiv ℝ ψ (r • θ.1)).le_opNorm θ.1
    rw [hnorm_smul r hr0]; exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0.le _)

/-- **Equivalence with `-Δ + |x|^d` on `L^2(ℝ^{d+2})`**: for every `d ≥ 1`, the 1D weighted
radial ground-state energy `radialGroundStateEnergy d` equals the Rayleigh infimum of `-Δ + |x|^d`
over compactly supported `C^1` functions on `ℝ^{d+2}`. -/
theorem radialGroundStateEnergy_eq_schrodingerRayleighInf {d : ℕ} (hd : 1 ≤ d) :
    radialGroundStateEnergy d = schrodingerRayleighInf d := by
  let E := EuclideanSpace ℝ (Fin (d + 2))
  set S_R := {q : ℝ | ∃ ψ : E → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
    (∫ x, ψ x ^ 2) = 1 ∧ q = ∫ x, (‖fderiv ℝ ψ x‖ ^ 2 + ‖x‖ ^ d * ψ x ^ 2)}
  have hS_R_bdd : BddBelow S_R :=
    ⟨0, fun _ ⟨_, _, _, _, hq⟩ ↦ hq ▸ integral_nonneg fun _ ↦ by positivity⟩
  obtain ⟨η₀, hη₀, hnorm₀⟩ := exists_normalized_inRadialFormDomain d
  refine le_antisymm ?_ ?_
  · rw [schrodingerRayleighInf_def]
    refine le_csInf (by
      obtain ⟨ηk, hηk_dom, hηk_supp, _, hmul_t, _, _⟩ :=
        exists_compactSupport_approx_radialFormDomain hη₀
      obtain ⟨k, hk⟩ :=
        (hmul_t.eventually (Ioi_mem_nhds (by rw [hnorm₀]; exact zero_lt_one))).exists
      exact ⟨_, radial_mem_schrodingerRayleigh_set (hηk_dom k) (hηk_supp k) hk⟩)
      fun q ⟨ψ, hψ_c1, hψ_supp, hψ_norm, hq⟩ ↦ ?_
    obtain ⟨R, hR_sub⟩ := hψ_supp.isCompact.isBounded.subset_closedBall (0 : E)
    set R₀ := max R 1; have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hψ_zero : ∀ x : E, R₀ < ‖x‖ → ψ x = 0 := fun x hx ↦ by
      by_contra hne; have hmem := hR_sub (subset_tsupport ψ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith [le_max_left R 1]
    have hsupp_ball : ∀ {F : E → ℝ}, (∀ x : E, R₀ < ‖x‖ → F x = 0) → HasCompactSupport F :=
      fun hF0 ↦ HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R₀)
        fun x hx ↦ by rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
                      exact hx (hF0 x (not_le.mp hgt))
    obtain ⟨hI1_int, hpol1⟩ := polar_slice_integrable_and_integral <|
      (by have := hψ_c1.continuous; fun_prop : Continuous fun x : E ↦ ψ x ^ 2)
        |>.integrable_of_hasCompactSupport
        (hsupp_ball fun x hx ↦ by rw [hψ_zero x hx, zero_pow two_ne_zero])
    obtain ⟨hI2_int, hpol2⟩ := polar_slice_integrable_and_integral <|
      (by have := hψ_c1.continuous; have := hψ_c1.continuous_fderiv one_ne_zero; fun_prop :
          Continuous fun x : E ↦ ‖fderiv ℝ ψ x‖ ^ 2 + ‖x‖ ^ d * ψ x ^ 2)
        |>.integrable_of_hasCompactSupport
        (hsupp_ball fun x hx ↦ by rw [hψ_zero x hx, fderiv_eq_zero_of_ball_zero hψ_zero hx]; simp)
    have hmono := integral_mono (hI1_int.const_mul (radialGroundStateEnergy d)) hI2_int
      (radialGroundStateEnergy_mul_le_slice hd hR₀ hψ_c1 hψ_zero)
    rwa [integral_const_mul, ← hpol1, hψ_norm, mul_one, ← hpol2, ← hq] at hmono
  · rw [radialGroundStateEnergy_def]
    refine le_csInf ⟨_, η₀, hη₀, hnorm₀, rfl⟩ fun q ⟨η, hη, hnorm, hq⟩ ↦ ?_
    obtain ⟨ηk, hηk_dom, hηk_supp, hdiv_t, hmul_t, hpow_t, hder_t⟩ :=
      exists_compactSupport_approx_radialFormDomain hη
    have hdiv := (radialQuadForm_tendsto_of_approx hη hηk_dom hdiv_t hpow_t hder_t).div hmul_t
      (by rw [hnorm]; exact one_ne_zero)
    rw [hnorm, div_one] at hdiv; rw [hq, schrodingerRayleighInf_def]
    refine ge_of_tendsto hdiv ?_
    filter_upwards [hmul_t.eventually (Ioi_mem_nhds (by rw [hnorm]; exact zero_lt_one))] with k hk
    exact csInf_le hS_R_bdd (radial_mem_schrodingerRayleigh_set (hηk_dom k) (hηk_supp k) hk)

end LiebThirring

end
