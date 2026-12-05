module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.MultivariateExtremeValue.AngularMeasure

/-!
# Pickands Dependence Functions, Extreme-Value Copulas, and Guillem's Theorem

Bivariate (`d = 2`) theory of Pickands dependence functions, extreme-value copulas, regular
conditional CDF kernels, Guillem's conditional monotonicity theorem, and the Sklar copula bridge.

## Main declarations

`pickandsDepFun`, `convexOn_pickandsDepFun`, `max_le_pickandsDepFun`, `pickandsDepFun_le_one`,
`exponentMeasure_finTwo_eq_pickandsDepFun`, `angularMeasureOfPickands`,
`pickandsDepFun_angularMeasureOfPickands`, `pickandsDepFun_angularMeasureOfPickands_quad`,
`evCopulaFun`, `evCopulaKernel`, `hasDerivWithinAt_evCopulaFun_Iio`,
`hasDerivWithinAt_evCopulaFun_Ioi`, `not_hasDerivWithinAt_evCopulaFun_Ioi_perfectDep`,
`integral_evCopulaKernel_eq`, `extremeValueCopula`, `extremeValueCopula_rpow`,
`extremeValueCopula_indep`, `extremeValueCopula_perfectDep`, `isCopulaKernel_evCopulaKernel`,
`evCondCdf`, `evCondCdf_of_pos`, `evCondCdf_of_density`, `antitoneOn_evCondCdf_right`,
`evCondQuantile`, `monotoneOn_evCondQuantile`, `evCondCdf_evCondQuantile_eq`, `bivariateMevMeasure`,
`jointCdf_bivariateMevMeasure`, `fst_bivariateMevMeasure`, `snd_bivariateMevMeasure`,
`sklarCopula_bivariateMevMeasure` (all in `ProbabilityTheory`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Pickands Dependence Function and C² Density Reconstruction -/

/-- The **Pickands dependence function** `A_H(t) = 2 ∫ max(t w₀, (1 - t) w₁) dH(w)`. -/
def pickandsDepFun (H : AngularMeasure 2) (t : ℝ) : ℝ :=
  2 * ∫ w, max (t * w 0) ((1 - t) * w 1) ∂H.measure

/-- Definitional unfolding of `ProbabilityTheory.pickandsDepFun`. -/
theorem pickandsDepFun_def (H : AngularMeasure 2) (t : ℝ) :
    pickandsDepFun H t = 2 * ∫ w, max (t * w 0) ((1 - t) * w 1) ∂H.measure := (rfl)

private lemma integrable_max_linear (H : AngularMeasure 2) (s r : ℝ) :
    Integrable (fun w : Fin 2 → ℝ ↦ max (s * w 0) (r * w 1)) H.measure := by
  refine Integrable.of_bound (by fun_prop : Continuous fun w : Fin 2 → ℝ ↦
    max (s * w 0) (r * w 1)).aestronglyMeasurable (max |s| |r|) (H.ae_mem_simplexSet.mono
      fun w hw ↦ ?_)
  have h0 := mem_Icc_of_mem_simplexSet hw 0; have h1 := mem_Icc_of_mem_simplexSet hw 1
  rw [Real.norm_eq_abs]; rcases le_total (s * w 0) (r * w 1) with h | h
  · rw [max_eq_right h, abs_mul, abs_of_nonneg h1.1]
    exact (mul_le_of_le_one_right (abs_nonneg r) h1.2).trans (le_max_right _ _)
  · rw [max_eq_left h, abs_mul, abs_of_nonneg h0.1]
    exact (mul_le_of_le_one_right (abs_nonneg s) h0.2).trans (le_max_left _ _)

/-- Value of `pickandsDepFun` at `0`: `A_H(0) = 1`. -/
@[simp] theorem pickandsDepFun_zero (H : AngularMeasure 2) : pickandsDepFun H 0 = 1 := by
  have hae : (fun w : Fin 2 → ℝ ↦ max ((0 : ℝ) * w 0) ((1 - 0) * w 1)) =ᵐ[H.measure]
      fun w ↦ w 1 := (IsAngularMeasure.ae_nonneg (H := H.measure) 1).mono fun w hw ↦ by
    dsimp only; rw [zero_mul, sub_zero, one_mul, max_eq_right hw]
  rw [pickandsDepFun_def, integral_congr_ae hae, H.integral_coord_eq 1]; norm_num

/-- Value of `pickandsDepFun` at `1`: `A_H(1) = 1`. -/
@[simp] theorem pickandsDepFun_one (H : AngularMeasure 2) : pickandsDepFun H 1 = 1 := by
  have hae : (fun w : Fin 2 → ℝ ↦ max ((1 : ℝ) * w 0) ((1 - 1) * w 1)) =ᵐ[H.measure]
      fun w ↦ w 0 := (IsAngularMeasure.ae_nonneg (H := H.measure) 0).mono fun w hw ↦ by
    dsimp only; rw [one_mul, sub_self, zero_mul, max_eq_left hw]
  rw [pickandsDepFun_def, integral_congr_ae hae, H.integral_coord_eq 0]; norm_num

/-- Convexity of the Pickands dependence function on `[0, 1]`. -/
theorem convexOn_pickandsDepFun (H : AngularMeasure 2) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (pickandsDepFun H) := by
  refine ⟨convex_Icc 0 1, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [pickandsDepFun_def, smul_eq_mul]
  have h1 := integrable_max_linear H t₁ (1 - t₁); have h2 := integrable_max_linear H t₂ (1 - t₂)
  have hle : ∫ w, max ((a * t₁ + b * t₂) * w 0) ((1 - (a * t₁ + b * t₂)) * w 1) ∂H.measure ≤
      ∫ w, (a * max (t₁ * w 0) ((1 - t₁) * w 1) +
        b * max (t₂ * w 0) ((1 - t₂) * w 1)) ∂H.measure :=
    integral_mono (integrable_max_linear H _ _) ((h1.const_mul a).add (h2.const_mul b)) fun w ↦ by
      rw [show (a * t₁ + b * t₂) * w 0 = a * (t₁ * w 0) + b * (t₂ * w 0) by ring,
        show (1 - (a * t₁ + b * t₂)) * w 1 = a * ((1 - t₁) * w 1) + b * ((1 - t₂) * w 1) by
          calc _ = ((a + b) - (a * t₁ + b * t₂)) * w 1 := by rw [hab]
            _ = _ := by ring]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul] at hle
  linarith

/-- Lower Pickands bound: `max t (1 - t) ≤ pickandsDepFun H t`. -/
theorem max_le_pickandsDepFun (H : AngularMeasure 2) (t : ℝ) :
    max t (1 - t) ≤ pickandsDepFun H t := by
  rw [pickandsDepFun_def]; have hint := integrable_max_linear H t (1 - t)
  have h0 := integral_mono ((H.integrable_coord 0).const_mul t) hint
    fun w ↦ le_max_left (t * w 0) ((1 - t) * w 1)
  have h1 := integral_mono ((H.integrable_coord 1).const_mul (1 - t)) hint
    fun w ↦ le_max_right (t * w 0) ((1 - t) * w 1)
  rw [integral_const_mul, H.integral_coord_eq 0] at h0
  rw [integral_const_mul, H.integral_coord_eq 1] at h1; exact max_le (by linarith) (by linarith)

/-- Upper Pickands bound: `pickandsDepFun H t ≤ 1` for all `t ∈ [0, 1]`. -/
theorem pickandsDepFun_le_one (H : AngularMeasure 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pickandsDepFun H t ≤ 1 := by
  rw [pickandsDepFun_def]
  have hsum : ∫ w, (t * w 0 + (1 - t) * w 1) ∂H.measure = 1 / 2 := by
    rw [integral_add ((H.integrable_coord 0).const_mul t)
      ((H.integrable_coord 1).const_mul (1 - t)), integral_const_mul, integral_const_mul,
      H.integral_coord_eq 0, H.integral_coord_eq 1]; ring
  have hm : ∫ w, max (t * w 0) ((1 - t) * w 1) ∂H.measure ≤
      ∫ w, (t * w 0 + (1 - t) * w 1) ∂H.measure :=
    integral_mono_ae (integrable_max_linear H t (1 - t))
      (((H.integrable_coord 0).const_mul t).add ((H.integrable_coord 1).const_mul (1 - t)))
      (H.ae_mem_simplexSet.mono fun w hw ↦ max_le
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.2) ((mem_simplexSet_iff.mp hw).1 1)))
        (le_add_of_nonneg_left (mul_nonneg ht.1 ((mem_simplexSet_iff.mp hw).1 0))))
  linarith

private lemma finTwo_sup_div (w : Fin 2 → ℝ) (x y : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ w i / ![x, y] i) =
      max (w 0 / x) (w 1 / y) := le_antisymm
  (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
  (max_le (Finset.le_sup' (fun i : Fin 2 ↦ w i / ![x, y] i) (Finset.mem_univ 0))
    (Finset.le_sup' (fun i : Fin 2 ↦ w i / ![x, y] i) (Finset.mem_univ 1)))

/-- Exponent-measure representation via the Pickands dependence function for `x, y > 0`. -/
theorem exponentMeasure_finTwo_eq_pickandsDepFun (H : AngularMeasure 2) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    exponentMeasure H ![x, y] = (x⁻¹ + y⁻¹) * pickandsDepFun H (y / (x + y)) := by
  rw [exponentMeasure_of_pos H two_pos, pickandsDepFun_def]
  have hxy := add_pos hx hy; have hc := add_pos (inv_pos.mpr hx) (inv_pos.mpr hy)
  have hc0 : (x⁻¹ + y⁻¹) * (y / (x + y)) = x⁻¹ := by field_simp [hx.ne', hy.ne', hxy.ne']; ring
  have hc1 : (x⁻¹ + y⁻¹) * (1 - y / (x + y)) = y⁻¹ := by field_simp [hx.ne', hy.ne', hxy.ne']; ring
  rw [show (fun w : Fin 2 → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / ![x, y] i)) =
      fun w ↦ (x⁻¹ + y⁻¹) * max (y / (x + y) * w 0) ((1 - y / (x + y)) * w 1) from by
    ext w; rw [finTwo_sup_div, mul_max_of_nonneg _ _ hc.le, ← mul_assoc, hc0, ← mul_assoc, hc1,
      div_eq_mul_inv, div_eq_mul_inv, mul_comm (w 0), mul_comm (w 1)], integral_const_mul]; ring

private lemma integrableOn_Ioo_secondDeriv {A' A'' : ℝ → ℝ}
    (hA'' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A' (A'' t) t)
    (hA''_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ A'' t)
    (hA'_zero : Tendsto A' (𝓝[>] 0) (𝓝 (-1)))
    (hA'_one : Tendsto A' (𝓝[<] 1) (𝓝 1)) : IntegrableOn A'' (Set.Ioo (0 : ℝ) 1) := by
  have hmono : MonotoneOn A' (Set.Ioo (0 : ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    (fun t ht ↦ (hA'' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hA'' t ((interior_Ioo (a := (0 : ℝ)) (b := 1)).symm ▸
      ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Ioo (a := (0 : ℝ)) (b := 1)] at ht; rw [(hA'' t ht).deriv]
                   exact hA''_nonneg t ht)
  have hbd {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : -1 ≤ A' t ∧ A' t ≤ 1 :=
    ⟨le_of_tendsto hA'_zero (eventually_of_mem (Ioo_mem_nhdsGT ht.1) fun _ hs ↦
        hmono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le),
      ge_of_tendsto hA'_one (eventually_of_mem (Ioo_mem_nhdsLT ht.2) fun _ hs ↦
        hmono ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le)⟩
  refine ⟨(measurable_deriv A').aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hA'' t ht).deriv), ?_⟩
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3); let S : ℕ → Set ℝ := fun n ↦ Set.Ioc (ε n) (1 - ε n)
  have hε_lt (n : ℕ) : ε n < 1 - ε n := by
    have : ε n ≤ 1 / 3 := by dsimp [ε]; gcongr; linarith
    linarith
  have hS_sub (n : ℕ) : Set.Icc (ε n) (1 - ε n) ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
    ⟨lt_of_lt_of_le (by positivity) hx.1, hx.2.trans_lt (sub_lt_self 1 (by positivity))⟩
  have hS_union : (⋃ n : ℕ, S n) = Set.Ioo (0 : ℝ) 1 := Set.Subset.antisymm
    (Set.iUnion_subset fun n ↦ Ioc_subset_Icc_self.trans (hS_sub n)) fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.mpr hx.2))
      have hεn : ε n < 1 / ((n : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact Set.mem_iUnion.mpr ⟨n, ⟨(hεn.trans hn).trans_le (min_le_left _ _),
        by linarith [hεn.trans (hn.trans_le (min_le_right _ _))]⟩⟩
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (S n).indicator (fun t ↦ ENNReal.ofReal (deriv A' t))
  have hlint (n : ℕ) : ∫⁻ t, f n t ∂volume ≤ ENNReal.ofReal 2 := by
    rw [lintegral_indicator measurableSet_Ioc]
    have hcont : ContinuousOn A' (Set.Icc (ε n) (1 - ε n)) :=
      fun t ht ↦ (hA'' t (hS_sub n ht)).continuousAt.continuousWithinAt
    have hint_n := intervalIntegral.integrableOn_deriv_of_nonneg hcont
      (fun t ht ↦ hA'' t (hS_sub n (Ioo_subset_Icc_self ht)))
      (fun t ht ↦ hA''_nonneg t (hS_sub n (Ioo_subset_Icc_self ht)))
    have hcongr : (fun t ↦ ENNReal.ofReal (deriv A' t)) =ᵐ[volume.restrict (S n)]
        fun t ↦ ENNReal.ofReal (A'' t) := (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      dsimp only; rw [(hA'' t (hS_sub n (Ioc_subset_Icc_self ht))).deriv]
    rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_n
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        hA''_nonneg t (hS_sub n (Ioc_subset_Icc_self ht))),
      ← intervalIntegral.integral_of_le (hε_lt n).le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hε_lt n).le hcont
        (fun t ht ↦ hA'' t (hS_sub n (Ioo_subset_Icc_self ht)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt n).le).mpr hint_n)]
    have h1 := hbd (hS_sub n (left_mem_Icc.mpr (hε_lt n).le))
    have h2 := hbd (hS_sub n (right_mem_Icc.mpr (hε_lt n).le))
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsup_eq : (fun t ↦ ⨆ n, f n t) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ ENNReal.ofReal (deriv A' t)) := by
    ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]; obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (hS_union.symm ▸ ht)
      exact le_antisymm (iSup_le fun n ↦ by by_cases hn : t ∈ S n <;> simp [f, hn])
        (le_iSup_of_le n₀ (by simp [f, hn₀]))
    · have hnot : ∀ n, t ∉ S n := fun n h ↦ ht (hS_union ▸ Set.mem_iUnion.mpr ⟨n, h⟩)
      simp [f, ht, hnot]
  have henorm : (fun t ↦ ‖A'' t‖ₑ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ ENNReal.ofReal (deriv A' t) := (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hA''_nonneg t ht), (hA'' t ht).deriv]
  change (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖A'' t‖ₑ ∂volume) < ⊤
  rw [lintegral_congr_ae henorm, ← lintegral_indicator measurableSet_Ioo, ← hsup_eq, lintegral_iSup
    (fun _ ↦ ((measurable_deriv A').ennreal_ofReal).indicator measurableSet_Ioc) fun m n hmn t ↦ by
      have hS_mono : S m ⊆ S n := fun _ hx ↦ ⟨(by dsimp [ε]; gcongr : ε n ≤ ε m).trans_lt hx.1,
        hx.2.trans (sub_le_sub_left (by dsimp [ε]; gcongr) 1)⟩
      dsimp only [f]; by_cases hm : t ∈ S m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hS_mono hm)]
      · rw [Set.indicator_of_notMem hm]; exact bot_le]
  exact (iSup_le hlint).trans_lt ENNReal.ofReal_lt_top

private lemma integral_Ioo_affine_mul_secondDeriv {A A' A'' : ℝ → ℝ}
    (hA' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' t) t)
    (hA'' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A' (A'' t) t)
    (hint : IntegrableOn A'' (Set.Ioo (0 : ℝ) 1))
    {a b fa fb ga' gb' c d : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hAa : Tendsto A (𝓝[>] a) (𝓝 fa)) (hAb : Tendsto A (𝓝[<] b) (𝓝 fb))
    (hA'a : Tendsto A' (𝓝[>] a) (𝓝 ga')) (hA'b : Tendsto A' (𝓝[<] b) (𝓝 gb')) :
    ∫ u in Set.Ioo a b, (c * u + d) * A'' u =
      (c * b + d) * gb' - (c * a + d) * ga' - c * (fb - fa) := by
  let δ : ℝ := (b - a) / 3; have hδ : 0 < δ := by dsimp [δ]; linarith
  let aₙ : ℕ → ℝ := fun n ↦ a + δ / ((n : ℝ) + 1); let bₙ : ℕ → ℝ := fun n ↦ b - δ / ((n : ℝ) + 1)
  have han_gt (n : ℕ) : a < aₙ n := lt_add_of_pos_right a (div_pos hδ (by positivity))
  have hbn_lt (n : ℕ) : bₙ n < b := sub_lt_self b (div_pos hδ (by positivity))
  have habn_lt (n : ℕ) : aₙ n < bₙ n := by
    have : δ / ((n : ℝ) + 1) ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [aₙ, bₙ, δ] at *; linarith
  have hIcc_sub (n : ℕ) : Set.Icc (aₙ n) (bₙ n) ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hu ↦
    ⟨ha0.trans_lt (lt_of_lt_of_le (han_gt n) hu.1), (hu.2.trans_lt (hbn_lt n)).trans_le hb1⟩
  have hIoc_sub (n : ℕ) : Set.Ioc (aₙ n) (bₙ n) ⊆ Set.Ioo a b := fun _ hu ↦
    ⟨lt_trans (han_gt n) hu.1, hu.2.trans_lt (hbn_lt n)⟩
  have hibp (n : ℕ) : ∫ u in (aₙ n)..(bₙ n), (c * u + d) * A'' u =
      (c * bₙ n + d) * A' (bₙ n) - (c * aₙ n + d) * A' (aₙ n) - c * (A (bₙ n) - A (aₙ n)) := by
    have hcont_A' : ContinuousOn A' (uIcc (aₙ n) (bₙ n)) := by
      rw [uIcc_of_le (habn_lt n).le]
      exact fun u hu ↦ (hA'' u (hIcc_sub n hu)).continuousAt.continuousWithinAt
    have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun x ↦ c * x + d) (u' := fun _ ↦ c) (v := A') (v' := A'')
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn hcont_A'
      (fun u _ ↦ (((hasDerivAt_id u).const_mul c).add_const d).congr_deriv (by ring))
      (fun u hu ↦ hA'' u (hIcc_sub n (Ioo_subset_Icc_self
        (by rwa [min_eq_left (habn_lt n).le, max_eq_right (habn_lt n).le] at hu))))
      intervalIntegrable_const ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (habn_lt n).le).mpr (hint.mono_set ((hIoc_sub n).trans (Ioo_subset_Ioo ha0 hb1))))
    rw [show ∫ u in (aₙ n)..(bₙ n), c * A' u = c * (A (bₙ n) - A (aₙ n)) from by
      rw [intervalIntegral.integral_const_mul]; congr 1
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hA' u
        (hIcc_sub n (uIcc_of_le (habn_lt n).le ▸ hu))) hcont_A'.intervalIntegrable] at hmul
    exact hmul
  let F : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioc (aₙ n) (bₙ n)).indicator (fun u ↦ (c * u + d) * A'' u)
  have hint_ab : IntegrableOn A'' (Set.Ioo a b) := hint.mono_set (Ioo_subset_Ioo ha0 hb1)
  have hLHS : Tendsto (fun n ↦ ∫ u in (aₙ n)..(bₙ n), (c * u + d) * A'' u) atTop
      (𝓝 (∫ u in Set.Ioo a b, (c * u + d) * A'' u)) := by
    rw [show (fun n ↦ ∫ u in (aₙ n)..(bₙ n), (c * u + d) * A'' u) =
        fun n ↦ ∫ u in Set.Ioo a b, F n u from funext fun n ↦ by
      rw [intervalIntegral.integral_of_le (habn_lt n).le, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioo]; congr 1; ext u; dsimp [F]
      by_cases hmem : u ∈ Set.Ioc (aₙ n) (bₙ n)
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hIoc_sub n hmem),
          Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_apply_eq_zero.mpr]; intro _
        exact Set.indicator_of_notMem hmem _]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ (|c| + |d|) * ‖A'' u‖)
      (fun n ↦ (((by fun_prop : Continuous fun u ↦ c * u + d).aestronglyMeasurable.mul
        hint_ab.aestronglyMeasurable).indicator measurableSet_Ioc)) (hint_ab.norm.const_mul _)
      (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        have hu01 := Ioo_subset_Ioo ha0 hb1 hu
        have hcd : |c * u + d| ≤ |c| + |d| := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_nonneg hu01.1.le]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg c) hu01.2.le) le_rfl)
        dsimp only [F]; by_cases hmem : u ∈ Set.Ioc (aₙ n) (bₙ n)
        · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right hcd (abs_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (add_nonneg (abs_nonneg c) (abs_nonneg d)) (norm_nonneg _))
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt
          (div_pos (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)) hδ)
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
        have h1 : δ / ((n : ℝ) + 1) < min (u - a) (b - u) := by
          have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
          simpa only [mul_one_div] using (lt_div_iff₀' hδ).mp (hle.trans_lt hN)
        exact (Set.indicator_of_mem (⟨by dsimp [aₙ]; linarith [h1.trans_le (min_le_left _ _)],
          by dsimp [bₙ]; linarith [h1.trans_le (min_le_right _ _)]⟩ :
          u ∈ Set.Ioc (aₙ n) (bₙ n)) (fun x ↦ (c * x + d) * A'' x)).symm)
  have han_lim : Tendsto aₙ atTop (𝓝[>] a) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [aₙ, div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))), Eventually.of_forall han_gt⟩
  have hbn_lim : Tendsto bₙ atTop (𝓝[<] b) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [bₙ, div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))), Eventually.of_forall hbn_lt⟩
  simp_rw [hibp] at hLHS; exact tendsto_nhds_unique hLHS
    (((((tendsto_const_nhds.mul (hbn_lim.mono_right nhdsWithin_le_nhds)).add
        tendsto_const_nhds).mul (hA'b.comp hbn_lim)).sub
      (((tendsto_const_nhds.mul (han_lim.mono_right nhdsWithin_le_nhds)).add
        tendsto_const_nhds).mul (hA'a.comp han_lim))).sub (tendsto_const_nhds.mul
      ((hAb.comp hbn_lim).sub (hAa.comp han_lim))))

/-- Density `w ↦ (1 / 2) * A'' (1 - w)` on `(0, 1)` (extended by `0` outside `(0, 1)`). -/
def pickandsDensity (A'' : ℝ → ℝ) (w : ℝ) : ℝ :=
  if w ∈ Set.Ioo (0 : ℝ) 1 then (1 / 2) * A'' (1 - w) else 0

/-- Definitional unfolding of `ProbabilityTheory.pickandsDensity`. -/
theorem pickandsDensity_def (A'' : ℝ → ℝ) (w : ℝ) :
    pickandsDensity A'' w = if w ∈ Set.Ioo (0 : ℝ) 1 then (1 / 2) * A'' (1 - w) else 0 := (rfl)

private lemma tendsto_nhds_endpoint {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Set.Icc 0 1)) :
    Tendsto A (𝓝[>] 0) (𝓝 (A 0)) ∧ Tendsto A (𝓝[<] 1) (𝓝 (A 1)) :=
  ⟨(hA_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one,
        fun _ ⟨h1, h0⟩ ↦ ⟨h0.le, h1.le⟩⟩))),
   (hA_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one,
        fun _ ⟨h0, h1⟩ ↦ ⟨h0.le, h1.le⟩⟩)))⟩

private lemma pickandsDensity_integral_affine {A A' A'' : ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Icc 0 1))
    (hA' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' t) t)
    (hA'' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A' (A'' t) t)
    (hA''_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ A'' t) (hA0 : A 0 = 1) (hA1 : A 1 = 1)
    (hA'_zero : Tendsto A' (𝓝[>] 0) (𝓝 (-1))) (hA'_one : Tendsto A' (𝓝[<] 1) (𝓝 1)) (c d : ℝ) :
    ∫ w in Set.Icc 0 1, (c * (1 - w) + d) * pickandsDensity A'' w = (c + 2 * d) / 2 := by
  have hint := integrableOn_Ioo_secondDeriv hA'' hA''_nonneg hA'_zero hA'_one
  have hend := tendsto_nhds_endpoint hA_cont
  have hI := integral_Ioo_affine_mul_secondDeriv hA' hA'' hint (c := c) (d := d)
    le_rfl zero_lt_one le_rfl (hA0 ▸ hend.1) (hA1 ▸ hend.2) hA'_zero hA'_one
  have hsub : ∫ x in (0 : ℝ)..1, (c * x + d) * pickandsDensity A'' (1 - x) =
      ∫ x in (0 : ℝ)..1, (c * (1 - x) + d) * pickandsDensity A'' x := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun w ↦ (c * (1 - w) + d) * pickandsDensity A'' w) 1 (a := 0) (b := 1)
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one,
    ← hsub, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : Set.EqOn (fun u ↦ (c * u + d) * pickandsDensity A'' (1 - u))
      (fun u ↦ (1 / 2) * ((c * u + d) * A'' u)) (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
    dsimp only [pickandsDensity]
    rw [ite_eq_left ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩, sub_sub_cancel]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hI]; ring

/-- **Reconstruction of a bivariate angular measure from a C² Pickands function**: constructs the
`AngularMeasure 2` with density `w ↦ (1 / 2) * A'' (1 - w)` on `(0, 1)`. -/
def angularMeasureOfPickands (A A' A'' : ℝ → ℝ) (hA_cont : ContinuousOn A (Set.Icc 0 1))
    (hA' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' t) t)
    (hA'' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A' (A'' t) t)
    (hA''_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ A'' t) (hA0 : A 0 = 1) (hA1 : A 1 = 1)
    (hA'_zero : Tendsto A' (𝓝[>] 0) (𝓝 (-1)))
    (hA'_one : Tendsto A' (𝓝[<] 1) (𝓝 1)) : AngularMeasure 2 :=
  ofBivariateDensityAngularMeasure (pickandsDensity A'')
    (by
      have heq : pickandsDensity A'' =
          fun w ↦ if w ∈ Set.Ioo (0 : ℝ) 1 then (1 / 2) * deriv A' (1 - w) else 0 := by
        ext w; dsimp only [pickandsDensity]; split_ifs with hw
        · rw [(hA'' (1 - w) ⟨sub_pos.mpr hw.2, sub_lt_self 1 hw.1⟩).deriv]
        · rfl
      rw [heq]; exact Measurable.ite measurableSet_Ioo
        (measurable_const.mul ((measurable_deriv A').comp (measurable_const.sub measurable_id)))
        measurable_const)
    (fun w _ ↦ by
      dsimp only [pickandsDensity]; split_ifs with hw
      · exact mul_nonneg (by norm_num) (hA''_nonneg (1 - w) ⟨sub_pos.mpr hw.2, sub_lt_self 1 hw.1⟩)
      · exact le_rfl)
    (by
      have h := pickandsDensity_integral_affine hA_cont hA' hA'' hA''_nonneg
        hA0 hA1 hA'_zero hA'_one 0 1; norm_num at h; exact h)
    (by
      have h := pickandsDensity_integral_affine hA_cont hA' hA'' hA''_nonneg
        hA0 hA1 hA'_zero hA'_one (-1) 1; norm_num at h
      simpa [show ∀ w : ℝ, (-1 * (1 - w) + 1) = w from fun w ↦ by ring] using h)

/-- **Pickands dependence reconstruction theorem**: `pickandsDepFun (angularMeasureOfPickands ...)
t = A t` for all `t ∈ [0, 1]`. -/
theorem pickandsDepFun_angularMeasureOfPickands (A A' A'' : ℝ → ℝ)
    (hA_cont : ContinuousOn A (Set.Icc 0 1))
    (hA' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' t) t)
    (hA'' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A' (A'' t) t)
    (hA''_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ A'' t)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1)
    (hA'_zero : Tendsto A' (𝓝[>] 0) (𝓝 (-1)))
    (hA'_one : Tendsto A' (𝓝[<] 1) (𝓝 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pickandsDepFun (angularMeasureOfPickands A A' A'' hA_cont hA' hA'' hA''_nonneg hA0 hA1
      hA'_zero hA'_one) t = A t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · rw [pickandsDepFun_zero, hA0]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · rw [pickandsDepFun_one, hA1]
  rw [pickandsDepFun_def]; dsimp only [angularMeasureOfPickands]
  have hf_bd : ∀ v ∈ simplexSet 2, |max (t * v 0) ((1 - t) * v 1)| ≤ 1 := fun v hv ↦ by
    have h0 := mem_Icc_of_mem_simplexSet hv 0; have h1 := mem_Icc_of_mem_simplexSet hv 1
    rw [abs_of_nonneg (le_max_of_le_left (mul_nonneg ht.1 h0.1))]
    exact max_le ((mul_le_of_le_one_right ht.1 h0.2).trans ht.2)
      ((mul_le_of_le_one_right (sub_nonneg.mpr ht.2) h1.2).trans (sub_le_self 1 ht.1))
  rw [integral_ofBivariateDensityAngularMeasure _ _ _ _
    (by fun_prop : Continuous fun v : Fin 2 → ℝ ↦ max (t * v 0) ((1 - t) * v 1)).measurable hf_bd]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← show ∫ x in (0 : ℝ)..1, max (t * (1 - x)) ((1 - t) * x) * pickandsDensity A'' (1 - x) =
      ∫ x in (0 : ℝ)..1, max (t * x) ((1 - t) * (1 - x)) * pickandsDensity A'' x from by
    simpa using intervalIntegral.integral_comp_sub_left (fun w ↦
      max (t * w) ((1 - t) * (1 - w)) * pickandsDensity A'' w) 1 (a := 0) (b := 1),
    intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hint := integrableOn_Ioo_secondDeriv hA'' hA''_nonneg hA'_zero hA'_one
  have hend := tendsto_nhds_endpoint hA_cont
  have hI1 := integral_Ioo_affine_mul_secondDeriv hA' hA'' hint (c := -t) (d := t)
    le_rfl ht0 ht1.le (hA0 ▸ hend.1)
    ((hA' t ⟨ht0, ht1⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hA'_zero
    ((hA'' t ⟨ht0, ht1⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hI2 := integral_Ioo_affine_mul_secondDeriv hA' hA'' hint (c := 1 - t) (d := 0)
    ht0.le ht1 le_rfl ((hA' t ⟨ht0, ht1⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hA1 ▸ hend.2) ((hA'' t ⟨ht0, ht1⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hA'_one
  let g : ℝ → ℝ := fun u ↦ max (t * (1 - u)) ((1 - t) * u) * pickandsDensity A'' (1 - u)
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) := by
    have hg_congr : Set.EqOn g (fun u ↦ (1 / 2) * (max (t * (1 - u)) ((1 - t) * u) * A'' u))
        (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
      dsimp only [g, pickandsDensity]
      rw [ite_eq_left ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩, sub_sub_cancel]; ring
    exact IntegrableOn.congr_fun ((hint.mono' ((by fun_prop : Continuous fun u ↦
        max (t * (1 - u)) ((1 - t) * u)).aestronglyMeasurable.mul hint.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        have hbd : |max (t * (1 - u)) ((1 - t) * u)| ≤ 1 := by
          rw [abs_of_nonneg (le_max_of_le_left (mul_nonneg ht.1 (sub_pos.mpr hu.2).le))]
          exact max_le ((mul_le_of_le_one_right ht.1 (sub_le_self 1 hu.1.le)).trans ht.2)
            ((mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hu.2.le).trans (sub_le_self 1 ht.1))
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hA''_nonneg u hu)]
        exact mul_le_of_le_one_left (hA''_nonneg u hu) hbd)).const_mul (1 / 2))
      hg_congr.symm measurableSet_Ioo
  have hsplit : (Set.Ioo (0 : ℝ) 1) = Set.Ioo 0 t ∪ Set.Ico t 1 := by
    ext u; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
    · intro ⟨h0, h1⟩; exact (lt_or_ge u t).imp (fun hut ↦ ⟨h0, hut⟩) fun htu ↦ ⟨htu, h1⟩
    · rintro (⟨h0, hut⟩ | ⟨htu, h1⟩)
      · exact ⟨h0, hut.trans ht1⟩
      · exact ⟨ht0.trans_le htu, h1⟩
  have hI_l : ∫ u in Set.Ioo (0 : ℝ) t, g u = (1 / 2) *
      (((-t) * t + t) * A' t - ((-t) * 0 + t) * (-1) - (-t) * (A t - 1)) := by
    have hcongr : Set.EqOn g (fun u ↦ (1 / 2) * (((-t) * u + t) * A'' u))
        (Set.Ioo (0 : ℝ) t) := fun u hu ↦ by
      dsimp only [g, pickandsDensity]
      rw [max_eq_left (by linarith [hu.2] : (1 - t) * u ≤ t * (1 - u)),
        ite_eq_left ⟨sub_pos.mpr (hu.2.trans ht1), sub_lt_self 1 hu.1⟩, sub_sub_cancel]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hI1]
  have hI_r : ∫ u in Set.Ioo t 1, g u = (1 / 2) *
      (((1 - t) * 1 + 0) * 1 - ((1 - t) * t + 0) * A' t - (1 - t) * (1 - A t)) := by
    have hcongr : Set.EqOn g (fun u ↦ (1 / 2) * (((1 - t) * u + 0) * A'' u))
        (Set.Ioo t 1) := fun u hu ↦ by
      dsimp only [g, pickandsDensity]
      rw [max_eq_right (by linarith [hu.1] : t * (1 - u) ≤ (1 - t) * u),
        ite_eq_left ⟨sub_pos.mpr hu.2, sub_lt_self 1 (ht0.trans hu.1)⟩, sub_sub_cancel]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hI2]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) t) (Set.Ico t 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  change 2 * ∫ u in Set.Ioo (0 : ℝ) 1, g u = A t
  rw [hsplit, setIntegral_union hdisj measurableSet_Ico
    (hg_int.mono_set (by rw [hsplit]; exact subset_union_left))
    (hg_int.mono_set (by rw [hsplit]; exact subset_union_right)),
    setIntegral_congr_set Ioo_ae_eq_Ico.symm, hI_l, hI_r]; ring

/-- Non-vacuity witness for `angularMeasureOfPickands`: `A(t) = t^2 - t + 1` on `[0, 1]`. -/
theorem pickandsDepFun_angularMeasureOfPickands_quad {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pickandsDepFun (angularMeasureOfPickands (fun s ↦ s ^ 2 - s + 1) (fun s ↦ 2 * s - 1)
      (fun _ ↦ 2) (by fun_prop)
      (fun s _ ↦ by simpa using ((hasDerivAt_pow 2 s).sub (hasDerivAt_id s)).add_const 1)
      (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1)
      (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num)
      (by simpa using ((by fun_prop : Continuous fun s : ℝ ↦ 2 * s - 1).continuousAt (x := 0)
        |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))))
      (by convert ((by fun_prop : Continuous fun s : ℝ ↦ 2 * s - 1).continuousAt (x := 1)
        |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))); norm_num))
    t = t ^ 2 - t + 1 :=
  pickandsDepFun_angularMeasureOfPickands _ _ _ _ _ _ _ _ _ _ _ ht

/-! ### 2. Extreme-Value Copula and Regular Conditional CDF Kernel -/

/-- The **extreme-value copula kernel function** `C_H(u, v)` on `ℝ × ℝ`. -/
def evCopulaFun (H : AngularMeasure 2) (u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then
    Real.exp (-2 * ∫ w, max (-w 0 * Real.log u) (-w 1 * Real.log v) ∂H.measure) else 0

/-- Definitional unfolding of `ProbabilityTheory.evCopulaFun`. -/
theorem evCopulaFun_def (H : AngularMeasure 2) (u v : ℝ) : evCopulaFun H u v =
    if 0 < u ∧ 0 < v then
      Real.exp (-2 * ∫ w, max (-w 0 * Real.log u) (-w 1 * Real.log v) ∂H.measure) else 0 := (rfl)

/-- The **regular conditional CDF kernel** `K_H(u, v)` of `extremeValueCopula H`. -/
def evCopulaKernel (H : AngularMeasure 2) (u v : ℝ) : ℝ :=
  if v < 0 then 0 else if 1 ≤ v then 1 else if u ≤ 0 then 0 else (evCopulaFun H u v / u) *
    (2 * ∫ w, (if (-Real.log v) * w 1 ≤ (-Real.log u) * w 0 then w 0 else 0) ∂H.measure)

/-- Definitional unfolding of `ProbabilityTheory.evCopulaKernel`. -/
theorem evCopulaKernel_def (H : AngularMeasure 2) (u v : ℝ) : evCopulaKernel H u v =
    if v < 0 then 0 else if 1 ≤ v then 1 else if u ≤ 0 then 0 else (evCopulaFun H u v / u) *
      (2 * ∫ w, (if (-Real.log v) * w 1 ≤ (-Real.log u) * w 0 then w 0 else 0) ∂H.measure) := (rfl)

private def evMaxInt (H : AngularMeasure 2) (r s : ℝ) : ℝ :=
  2 * ∫ w, max (s * w 0) (r * w 1) ∂H.measure

private def evSlopeRight (H : AngularMeasure 2) (r s : ℝ) : ℝ :=
  2 * ∫ w, (if r * w 1 ≤ s * w 0 then w 0 else 0) ∂H.measure

private def evSlopeLeft (H : AngularMeasure 2) (r s : ℝ) : ℝ :=
  2 * ∫ w, (if r * w 1 < s * w 0 then w 0 else 0) ∂H.measure

private lemma abs_max_sub_max_left (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total a c with hac | hac <;> rcases le_total b c with hbc | hbc
  · simp [hac, hbc]
  · rw [max_eq_right hac, max_eq_left hbc, abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonpos (sub_nonpos.mpr (hac.trans hbc))]; linarith
  · rw [max_eq_left hac, max_eq_right hbc, abs_of_nonneg (sub_nonneg.mpr hac),
      abs_of_nonneg (sub_nonneg.mpr (hbc.trans hac))]; linarith
  · simp [hac, hbc]

private lemma evCopulaFun_eq_exp_evMaxInt (H : AngularMeasure 2) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    evCopulaFun H u v = Real.exp (-evMaxInt H (-Real.log v) (-Real.log u)) := by
  rw [evCopulaFun_def, ite_eq_left ⟨hu, hv⟩, evMaxInt, neg_mul,
    show (fun w : Fin 2 → ℝ ↦ max (-w 0 * Real.log u) (-w 1 * Real.log v)) =
      fun w ↦ max ((-Real.log u) * w 0) ((-Real.log v) * w 1) from by ext w; ring_nf]

private lemma exponentMeasure_finTwo_eq_evMaxInt (H : AngularMeasure 2) (x y : ℝ) :
    exponentMeasure H ![x, y] = evMaxInt H y⁻¹ x⁻¹ := by
  rw [exponentMeasure_of_pos H two_pos, evMaxInt]
  exact congrArg (2 * ·) (integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [finTwo_sup_div, div_eq_mul_inv, div_eq_mul_inv, mul_comm (w 0),
      mul_comm (w 1)]))

private lemma evCopulaFun_one_right (H : AngularMeasure 2) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    evCopulaFun H u 1 = u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu; · simp [evCopulaFun_def]
  have hae : (fun w : Fin 2 → ℝ ↦ max ((-Real.log u) * w 0) ((-Real.log 1) * w 1)) =ᵐ[H.measure]
      fun w ↦ (-Real.log u) * w 0 := (IsAngularMeasure.ae_nonneg (H := H.measure) 0).mono
    fun w hw ↦ by dsimp only; rw [Real.log_one, neg_zero, zero_mul, max_eq_left
      (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.le hu1)) hw)]
  rw [evCopulaFun_eq_exp_evMaxInt H hu zero_lt_one, evMaxInt, integral_congr_ae hae,
    integral_const_mul, H.integral_coord_eq 0]
  convert Real.exp_log hu using 2; norm_num; ring

private lemma evCopulaFun_one_left (H : AngularMeasure 2) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    evCopulaFun H 1 v = v := by
  rcases eq_or_lt_of_le hv0 with rfl | hv; · simp [evCopulaFun_def]
  have hae : (fun w : Fin 2 → ℝ ↦ max ((-Real.log 1) * w 0) ((-Real.log v) * w 1)) =ᵐ[H.measure]
      fun w ↦ (-Real.log v) * w 1 := (IsAngularMeasure.ae_nonneg (H := H.measure) 1).mono
    fun w hw ↦ by dsimp only; rw [Real.log_one, neg_zero, zero_mul, max_eq_right
      (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hv.le hv1)) hw)]
  rw [evCopulaFun_eq_exp_evMaxInt H zero_lt_one hv, evMaxInt, integral_congr_ae hae,
    integral_const_mul, H.integral_coord_eq 1]
  convert Real.exp_log hv using 2; norm_num; ring

private lemma evMaxInt_sub_le (H : AngularMeasure 2) (r : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    evMaxInt H r s₂ - evMaxInt H r s₁ ≤ s₂ - s₁ := by
  have hle : ∫ w, (max (s₂ * w 0) (r * w 1) - max (s₁ * w 0) (r * w 1)) ∂H.measure ≤
      ∫ w, (s₂ - s₁) * w 0 ∂H.measure :=
    integral_mono_ae ((integrable_max_linear H s₂ r).sub (integrable_max_linear H s₁ r))
      ((H.integrable_coord 0).const_mul (s₂ - s₁)) (H.ae_mem_simplexSet.mono fun w hw ↦ by
        have hw0 := (mem_simplexSet_iff.mp hw).1 0
        have h1 : s₁ * w 0 ≤ s₂ * w 0 := mul_le_mul_of_nonneg_right hs hw0
        dsimp only; rcases le_total (r * w 1) (s₁ * w 0) with h1r | h1r
        · rw [max_eq_left (h1r.trans h1), max_eq_left h1r]; linarith
        · rcases le_total (r * w 1) (s₂ * w 0) with h2r | h2r
          · rw [max_eq_left h2r, max_eq_right h1r]; linarith
          · rw [max_eq_right h2r, max_eq_right h1r, sub_self]
            exact mul_nonneg (sub_nonneg.mpr hs) hw0)
  rw [integral_sub (integrable_max_linear H s₂ r) (integrable_max_linear H s₁ r),
    integral_const_mul, H.integral_coord_eq 0] at hle; dsimp only [evMaxInt]; linarith

private lemma continuous_evMaxInt_uncurry (H : AngularMeasure 2) :
    Continuous (fun p : ℝ × ℝ ↦ evMaxInt H p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / 4, by positivity, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
  have hbound : ∫ w : Fin 2 → ℝ,
      ‖max (p.2 * w 0) (p.1 * w 1) - max (p₀.2 * w 0) (p₀.1 * w 1)‖ ∂H.measure ≤
      |p.1 - p₀.1| + |p.2 - p₀.2| := by
    refine (integral_mono_ae ((integrable_max_linear H p.2 p.1).sub
        (integrable_max_linear H p₀.2 p₀.1)).norm (integrable_const (|p.1 - p₀.1| + |p.2 - p₀.2|))
      (H.ae_mem_simplexSet.mono fun w hw ↦ ?_)).trans_eq (by simp)
    have h0 := mem_Icc_of_mem_simplexSet hw 0; have h1 := mem_Icc_of_mem_simplexSet hw 1
    have hA : |max (p.2 * w 0) (p.1 * w 1) - max (p₀.2 * w 0) (p.1 * w 1)| ≤ |p.2 - p₀.2| := by
      refine (abs_max_sub_max_left _ _ _).trans ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg h0.1]; exact mul_le_of_le_one_right (abs_nonneg _) h0.2
    have hB : |max (p₀.2 * w 0) (p.1 * w 1) - max (p₀.2 * w 0) (p₀.1 * w 1)| ≤ |p.1 - p₀.1| := by
      rw [max_comm (p₀.2 * w 0), max_comm (p₀.2 * w 0)]
      refine (abs_max_sub_max_left _ _ _).trans ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg h1.1]; exact mul_le_of_le_one_right (abs_nonneg _) h1.2
    exact (abs_sub_le _ _ _).trans (by linarith)
  have hle : |evMaxInt H p.1 p.2 - evMaxInt H p₀.1 p₀.2| ≤ 2 * (|p.1 - p₀.1| + |p.2 - p₀.2|) := by
    dsimp only [evMaxInt]; rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← integral_sub (integrable_max_linear H p.2 p.1) (integrable_max_linear H p₀.2 p₀.1)]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hbound) (by norm_num)
  rw [Real.dist_eq]; linarith [hp.1, hp.2]

private lemma evCopulaFun_le_coord (H : AngularMeasure 2) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    evCopulaFun H u v ≤ u ∧ evCopulaFun H u v ≤ v := by
  rw [evCopulaFun_eq_exp_evMaxInt H hu hv]
  have hm0 := integral_mono ((H.integrable_coord 0).const_mul (-Real.log u))
    (integrable_max_linear H (-Real.log u) (-Real.log v))
    fun w ↦ le_max_left ((-Real.log u) * w 0) ((-Real.log v) * w 1)
  have hm1 := integral_mono ((H.integrable_coord 1).const_mul (-Real.log v))
    (integrable_max_linear H (-Real.log u) (-Real.log v))
    fun w ↦ le_max_right ((-Real.log u) * w 0) ((-Real.log v) * w 1)
  rw [integral_const_mul, H.integral_coord_eq 0] at hm0
  rw [integral_const_mul, H.integral_coord_eq 1] at hm1
  exact ⟨(Real.exp_le_exp.mpr (by dsimp only [evMaxInt]; linarith)).trans_eq (Real.exp_log hu),
    (Real.exp_le_exp.mpr (by dsimp only [evMaxInt]; linarith)).trans_eq (Real.exp_log hv)⟩

private lemma continuousOn_evCopulaFun_left (H : AngularMeasure 2) (v : ℝ) :
    ContinuousOn (fun t ↦ evCopulaFun H t v) (Set.Ici (0 : ℝ)) := by
  by_cases hv : 0 < v
  · intro t ht; rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht0
    · rw [Metric.continuousWithinAt_iff]; refine fun ε hε ↦ ⟨ε, hε, fun s hs hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs] at hdist
      rw [Real.dist_eq, show evCopulaFun H 0 v = 0 by simp [evCopulaFun_def], sub_zero]
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs0; · simp [evCopulaFun_def, hε]
      rw [abs_of_nonneg (by rw [evCopulaFun_def, ite_eq_left ⟨hs0, hv⟩]; positivity)]
      exact (evCopulaFun_le_coord H hs0 hv).1.trans_lt hdist
    · have hcont : ContinuousAt (fun x ↦ Real.exp (-evMaxInt H (-Real.log v) (-Real.log x))) t :=
        Real.continuous_exp.continuousAt.comp (((continuous_evMaxInt_uncurry H).comp
          (continuous_const.prodMk continuous_id)).continuousAt.comp
          (Real.continuousAt_log ht0.ne').neg).neg
      exact (hcont.congr (eventually_of_mem (Ioi_mem_nhds ht0) fun x hx ↦
        (evCopulaFun_eq_exp_evMaxInt H hx hv).symm)).continuousWithinAt
  · simp_rw [show ∀ t, evCopulaFun H t v = 0 from fun t ↦ by
      rw [evCopulaFun_def, ite_eq_right]; exact fun h ↦ hv h.2]; exact continuousOn_const

private lemma integrable_evSlope (H : AngularMeasure 2) (r s : ℝ) :
    Integrable (fun w : Fin 2 → ℝ ↦ if r * w 1 ≤ s * w 0 then w 0 else 0) H.measure := by
  have hmeas : MeasurableSet {w : Fin 2 → ℝ | r * w 1 ≤ s * w 0} :=
    measurableSet_le (measurable_const.mul (measurable_pi_apply 1))
      (measurable_const.mul (measurable_pi_apply 0))
  refine Integrable.of_bound (((H.integrable_coord 0).aestronglyMeasurable.indicator hmeas).congr
    (Eventually.of_forall fun w ↦ by
      rw [Set.indicator_apply]; split_ifs with h1 <;> simp_all [Set.mem_ofPred_eq])) 1
    (H.ae_mem_simplexSet.mono fun w hw ↦ by
      have h0 := mem_Icc_of_mem_simplexSet hw 0
      rw [Real.norm_eq_abs]; split_ifs <;> [exact (abs_of_nonneg h0.1).symm ▸ h0.2; simp])

private lemma evSlopeRight_mem_Icc (H : AngularMeasure 2) (r s : ℝ) :
    evSlopeRight H r s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (by norm_num) (integral_nonneg_of_ae (H.ae_mem_simplexSet.mono fun w hw ↦ by
    dsimp only; split_ifs <;> [exact (mem_simplexSet_iff.mp hw).1 0; exact le_rfl])), ?_⟩
  have hle := integral_mono_ae (integrable_evSlope H r s) (H.integrable_coord 0)
    (H.ae_mem_simplexSet.mono fun w hw ↦ by
      dsimp only; split_ifs <;> [exact le_rfl; exact (mem_simplexSet_iff.mp hw).1 0])
  rw [H.integral_coord_eq 0] at hle; dsimp only [evSlopeRight]; linarith

private lemma evSlopeRight_mono_s (H : AngularMeasure 2) (r : ℝ) : Monotone (evSlopeRight H r) :=
  fun _ _ hs ↦ mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_evSlope H r _) (integrable_evSlope H r _) (H.ae_mem_simplexSet.mono fun _ hw ↦ by
      have hw0 := (mem_simplexSet_iff.mp hw).1 0; dsimp only; split_ifs with h1 h2
      <;> [exact le_rfl; exact absurd (h1.trans (mul_le_mul_of_nonneg_right hs hw0)) h2;
        exact hw0; exact le_rfl])) (by norm_num)

private lemma evSlopeRight_antitone_r (H : AngularMeasure 2) (s : ℝ) :
    Antitone (fun r ↦ evSlopeRight H r s) :=
  fun _ _ hr ↦ mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_evSlope H _ s) (integrable_evSlope H _ s) (H.ae_mem_simplexSet.mono fun _ hw ↦ by
      have hw0 := (mem_simplexSet_iff.mp hw).1 0; have hw1 := (mem_simplexSet_iff.mp hw).1 1
      dsimp only; split_ifs with h2 h1 <;> [exact le_rfl;
        exact absurd ((mul_le_mul_of_nonneg_right hr hw1).trans h2) h1; exact hw0; exact le_rfl]))
    (by norm_num)

private lemma tendsto_evMaxInt_slope (H : AngularMeasure 2) (r s₀ : ℝ) (l : Filter ℝ)
    [l.IsCountablyGenerated] (hl : ∀ᶠ s in l, s ≠ s₀) (lim : (Fin 2 → ℝ) → ℝ)
    (hlim : ∀ᵐ w ∂H.measure, Tendsto (fun s ↦
      (max (s * w 0) (r * w 1) - max (s₀ * w 0) (r * w 1)) / (s - s₀)) l (𝓝 (lim w))) :
    Tendsto (slope (evMaxInt H r) s₀) l (𝓝 (2 * ∫ w, lim w ∂H.measure)) := by
  rw [show slope (evMaxInt H r) s₀ = fun s ↦ 2 * ∫ w,
      (max (s * w 0) (r * w 1) - max (s₀ * w 0) (r * w 1)) / (s - s₀) ∂H.measure from
    funext fun s ↦ by rw [slope_def_field, evMaxInt, evMaxInt, ← mul_sub, ← integral_sub
      (integrable_max_linear H s r) (integrable_max_linear H s₀ r), mul_div_assoc, ← integral_div]]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun s ↦ (by fun_prop : Continuous fun w : Fin 2 → ℝ ↦
      (max (s * w 0) (r * w 1) - max (s₀ * w 0) (r * w 1)) / (s - s₀)).aestronglyMeasurable)
    (hl.mono fun s hs ↦ H.ae_mem_simplexSet.mono fun w hw ↦ ?_)
    (integrable_const 1) hlim).const_mul 2
  have h0 := mem_Icc_of_mem_simplexSet hw 0
  rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hs))]
  refine (abs_max_sub_max_left (s * w 0) (s₀ * w 0) (r * w 1)).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg h0.1]; exact mul_le_of_le_one_right (abs_nonneg _) h0.2

private lemma hasDerivWithinAt_evMaxInt_Ioi (H : AngularMeasure 2) (r s₀ : ℝ) :
    HasDerivWithinAt (evMaxInt H r) (evSlopeRight H r s₀) (Set.Ioi s₀) s₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)]
  refine tendsto_evMaxInt_slope H r s₀ (𝓝[>] s₀)
    (eventually_nhdsWithin_of_forall fun _ h ↦ (mem_Ioi.mp h).ne') _
    (H.ae_mem_simplexSet.mono fun w hw ↦ ?_)
  have hw0 := (mem_simplexSet_iff.mp hw).1 0; by_cases hle : r * w 1 ≤ s₀ * w 0
  · rw [ite_eq_left hle]; refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun s hs ↦ ?_)
    have h1 : r * w 1 ≤ s * w 0 := hle.trans (mul_le_mul_of_nonneg_right (mem_Ioi.mp hs).le hw0)
    dsimp only; rw [max_eq_left h1, max_eq_left hle]
    field_simp [sub_ne_zero.mpr (mem_Ioi.mp hs).ne']
  · push Not at hle; rw [ite_eq_right hle.not_ge]; rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
    · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [← hw0_eq])
    · refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT
        ((lt_div_iff₀ hw0_pos).mpr hle)) fun s hs ↦ ?_)
      dsimp only
      rw [max_eq_right ((lt_div_iff₀ hw0_pos).mp hs.2).le, max_eq_right hle.le, sub_self, zero_div]

private lemma hasDerivWithinAt_evMaxInt_Iio (H : AngularMeasure 2) (r s₀ : ℝ) :
    HasDerivWithinAt (evMaxInt H r) (evSlopeLeft H r s₀) (Set.Iio s₀) s₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)]
  refine tendsto_evMaxInt_slope H r s₀ (𝓝[<] s₀)
    (eventually_nhdsWithin_of_forall fun _ h ↦ (mem_Iio.mp h).ne) _
    (H.ae_mem_simplexSet.mono fun w hw ↦ ?_)
  have hw0 := (mem_simplexSet_iff.mp hw).1 0; by_cases hlt : r * w 1 < s₀ * w 0
  · rw [ite_eq_left hlt]; rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
    · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [← hw0_eq])
    · refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT
        ((div_lt_iff₀ hw0_pos).mpr hlt)) fun s hs ↦ ?_)
      dsimp only; rw [max_eq_left ((div_lt_iff₀ hw0_pos).mp hs.1).le, max_eq_left hlt.le]
      field_simp [sub_ne_zero.mpr hs.2.ne]
  · push Not at hlt; rw [ite_eq_right hlt.not_gt]
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have h1 : s * w 0 ≤ r * w 1 := (mul_le_mul_of_nonneg_right (mem_Iio.mp hs).le hw0).trans hlt
    dsimp only; rw [max_eq_right h1, max_eq_right hlt, sub_self, zero_div]

private lemma evSlopeRight_one_left (H : AngularMeasure 2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    evSlopeRight H (-Real.log 1) (-Real.log u) = 1 := by
  have hae : (fun w : Fin 2 → ℝ ↦
        if (-Real.log 1) * w 1 ≤ (-Real.log u) * w 0 then w 0 else 0) =ᵐ[H.measure]
      fun w ↦ w 0 := (IsAngularMeasure.ae_nonneg (H := H.measure) 0).mono fun w hw ↦ by
    dsimp only; rw [Real.log_one, neg_zero, zero_mul, ite_eq_left
      (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) hw)]
  rw [evSlopeRight, integral_congr_ae hae, H.integral_coord_eq 0]; norm_num

/-- **Left partial derivative of `evCopulaFun`**: for `v ∈ (0, 1]` and `u ∈ (0, 1)`,
`t ↦ evCopulaFun H t v` has left derivative `evCopulaKernel H u v` within `Set.Iio u` at `u`. -/
theorem hasDerivWithinAt_evCopulaFun_Iio (H : AngularMeasure 2) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ evCopulaFun H t v) (evCopulaKernel H u v) (Set.Iio u) u := by
  have hlog : HasDerivWithinAt (fun t : ℝ ↦ -Real.log t) (-u⁻¹) (Set.Ioo 0 u) u :=
    (Real.hasDerivAt_log hu.1.ne').neg.hasDerivWithinAt
  have hcomp := ((hasDerivWithinAt_evMaxInt_Ioi H (-Real.log v) (-Real.log u)).comp
    u hlog fun _ ht ↦ neg_lt_neg (Real.log_lt_log ht.1 ht.2)).neg.exp
  have hnhds : Set.Ioo 0 u ∈ 𝓝[Set.Iio u] u := Ioo_mem_nhdsLT hu.1
  have hderiv : HasDerivWithinAt (fun t ↦ evCopulaFun H t v)
      ((evCopulaFun H u v / u) * evSlopeRight H (-Real.log v) (-Real.log u)) (Set.Iio u) u := by
    refine ((hcomp.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      (eventually_of_mem hnhds fun t ht ↦ evCopulaFun_eq_exp_evMaxInt H ht.1 hv.1)
      (evCopulaFun_eq_exp_evMaxInt H hu.1 hv.1)).congr_deriv ?_
    change Real.exp (-evMaxInt H (-Real.log v) (-Real.log u)) *
      -(evSlopeRight H (-Real.log v) (-Real.log u) * -u⁻¹) = _
    rw [← evCopulaFun_eq_exp_evMaxInt H hu.1 hv.1]; ring
  refine hderiv.congr_deriv ?_; rw [evCopulaKernel_def, ite_eq_right hv.1.not_gt]
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [ite_eq_left le_rfl, evCopulaFun_one_right H hu.1.le hu.2.le,
      evSlopeRight_one_left H hu, div_self hu.1.ne', mul_one]
  · rw [ite_eq_right hv1.not_ge, ite_eq_right hu.1.not_ge]; rfl

/-- **Right partial derivative of `evCopulaFun`**: for `v ∈ (0, 1]` and `u ∈ (0, 1)`, the right
derivative within `Set.Ioi u` replaces `≤` by strict `<` in the angular indicator. -/
theorem hasDerivWithinAt_evCopulaFun_Ioi (H : AngularMeasure 2) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ evCopulaFun H t v)
      ((evCopulaFun H u v / u) *
        (2 * ∫ w, (if (-Real.log v) * w 1 < (-Real.log u) * w 0 then w 0 else 0) ∂H.measure))
      (Set.Ioi u) u := by
  have hlog : HasDerivWithinAt (fun t : ℝ ↦ -Real.log t) (-u⁻¹) (Set.Ioo u 1) u :=
    (Real.hasDerivAt_log hu.1.ne').neg.hasDerivWithinAt
  have hcomp := ((hasDerivWithinAt_evMaxInt_Iio H (-Real.log v) (-Real.log u)).comp
    u hlog fun _ ht ↦ neg_lt_neg (Real.log_lt_log hu.1 ht.1)).neg.exp
  have hnhds : Set.Ioo u 1 ∈ 𝓝[Set.Ioi u] u := Ioo_mem_nhdsGT hu.2
  refine ((hcomp.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
    (eventually_of_mem hnhds fun t ht ↦ evCopulaFun_eq_exp_evMaxInt H (hu.1.trans ht.1) hv.1)
    (evCopulaFun_eq_exp_evMaxInt H hu.1 hv.1)).congr_deriv ?_
  change Real.exp (-evMaxInt H (-Real.log v) (-Real.log u)) *
    -(evSlopeLeft H (-Real.log v) (-Real.log u) * -u⁻¹) = _
  rw [← evCopulaFun_eq_exp_evMaxInt H hu.1 hv.1]; dsimp only [evSlopeLeft]; ring

/-- Two-sided differentiability at `u ∈ (0, 1)` when `H.measure` assigns zero mass to the tie ray
`(-Real.log v) * w 1 = (-Real.log u) * w 0 ∧ 0 < w 0`. -/
theorem hasDerivAt_evCopulaFun_of_measure_eq_zero (H : AngularMeasure 2) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1)
    (hnull : H.measure {w : Fin 2 → ℝ | (-Real.log v) * w 1 = (-Real.log u) * w 0 ∧ 0 < w 0} = 0) :
    HasDerivAt (fun t ↦ evCopulaFun H t v) (evCopulaKernel H u v) u := by
  have hl := hasDerivWithinAt_evCopulaFun_Iio H hu hv
  have hr := hasDerivWithinAt_evCopulaFun_Ioi H hu hv
  have hae : (fun w : Fin 2 → ℝ ↦
        if (-Real.log v) * w 1 < (-Real.log u) * w 0 then w 0 else 0) =ᵐ[H.measure]
      fun w ↦ if (-Real.log v) * w 1 ≤ (-Real.log u) * w 0 then w 0 else 0 := by
    have hnot : ∀ᵐ w ∂H.measure, ¬ ((-Real.log v) * w 1 = (-Real.log u) * w 0 ∧ 0 < w 0) :=
      ae_iff.mpr (by simpa using hnull)
    filter_upwards [IsAngularMeasure.ae_nonneg (H := H.measure) 0, hnot] with w hw0 hne
    rcases lt_trichotomy ((-Real.log v) * w 1) ((-Real.log u) * w 0) with h | h | h
    · rw [ite_eq_left h, ite_eq_left h.le]
    · rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
      · simp [h, ← hw0_eq]
      · exact absurd ⟨h, hw0_pos⟩ hne
    · rw [ite_eq_right h.not_gt, ite_eq_right h.not_ge]
  have heq : (evCopulaFun H u v / u) *
      (2 * ∫ w, (if (-Real.log v) * w 1 < (-Real.log u) * w 0 then w 0 else 0) ∂H.measure) =
      evCopulaKernel H u v := by
    rw [integral_congr_ae hae]
    rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · rw [evCopulaKernel_def, ite_eq_right zero_lt_one.not_gt, ite_eq_left le_rfl,
        evCopulaFun_one_right H hu.1.le hu.2.le, div_self hu.1.ne', one_mul]
      exact evSlopeRight_one_left H hu
    · rw [evCopulaKernel_def, ite_eq_right hv.1.not_gt, ite_eq_right hv1.not_ge,
        ite_eq_right hu.1.not_ge]
  rw [heq] at hr; exact hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp hl,
     (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hr⟩

/-- Counterexample witnessing the erratum in `\label{prop:mev-pickands-props}`(c): for
`perfectDepAngularMeasure 2` at `u = v = 1 / 2`, the right derivative is `0` while
`evCopulaKernel` equals `1`. -/
theorem not_hasDerivWithinAt_evCopulaFun_Ioi_perfectDep :
    ¬ HasDerivWithinAt (fun t ↦ evCopulaFun (perfectDepAngularMeasure 2) t (1 / 2))
      (evCopulaKernel (perfectDepAngularMeasure 2) (1 / 2) (1 / 2)) (Set.Ioi (1 / 2)) (1 / 2) := by
  have hconst : Set.EqOn (fun t ↦ evCopulaFun (perfectDepAngularMeasure 2) t (1 / 2))
      (fun _ ↦ (1 / 2 : ℝ)) (Set.Ici (1 / 2)) := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht; dsimp only
    rw [evCopulaFun_def, ite_eq_left ⟨ht0, by norm_num⟩, measure_perfectDepAngularMeasure,
      integral_dirac]
    have hlog : -2 * max (-(2 : ℝ)⁻¹ * Real.log t) (-(2 : ℝ)⁻¹ * Real.log (1 / 2)) =
        Real.log (1 / 2) := by
      rw [max_eq_right (mul_le_mul_of_nonpos_left (Real.log_le_log (by norm_num) ht)
        (by norm_num))]; ring
    simpa only [Nat.cast_ofNat] using (congrArg Real.exp hlog).trans (Real.exp_log (by norm_num))
  have hd0 : HasDerivWithinAt (fun t ↦ evCopulaFun (perfectDepAngularMeasure 2) t (1 / 2))
      0 (Set.Ioi (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const (c := (1 / 2 : ℝ)) (s := Set.Ioi (1 / 2)) (x := 1 / 2)).congr
      (fun _ ht ↦ hconst (Set.Ioi_subset_Ici_self ht)) (hconst le_rfl)
  have hk1 : evCopulaKernel (perfectDepAngularMeasure 2) (1 / 2) (1 / 2) = 1 := by
    rw [evCopulaKernel_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), show evCopulaFun (perfectDepAngularMeasure 2) (1 / 2) (1 / 2) =
        1 / 2 from hconst le_rfl, measure_perfectDepAngularMeasure, integral_dirac]; simp
  intro hderiv; have heq := (uniqueDiffWithinAt_Ioi (1 / 2 : ℝ)).eq_deriv _ hderiv hd0
  rw [hk1] at heq; norm_num at heq

/-- Every value of `evCopulaKernel H u v` lies in `[0, 1]`. -/
theorem evCopulaKernel_mem_Icc (H : AngularMeasure 2) (u v : ℝ) :
    evCopulaKernel H u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [evCopulaKernel_def]; split_ifs with hv0 hv1 hu0
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hu : 0 < u := lt_of_not_ge hu0
    rcases eq_or_lt_of_le (le_of_not_gt hv0) with rfl | hv_pos
    · rw [evCopulaFun_def, ite_eq_right (by simp), zero_div, zero_mul]; exact ⟨le_rfl, zero_le_one⟩
    · have h1 : evCopulaFun H u v / u ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by rw [evCopulaFun_def, ite_eq_left ⟨hu, hv_pos⟩]; positivity) hu.le,
         (div_le_one hu).mpr (evCopulaFun_le_coord H hu hv_pos).1⟩
      have h2 := evSlopeRight_mem_Icc H (-Real.log v) (-Real.log u); dsimp only [evSlopeRight] at h2
      exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_right h1.1 h2.2).trans h1.2⟩

/-- For every `u : ℝ`, `v ↦ evCopulaKernel H u v` is monotone nondecreasing on `ℝ`. -/
theorem monotone_evCopulaKernel_right (H : AngularMeasure 2) (u : ℝ) :
    Monotone (evCopulaKernel H u) := by
  intro v₁ v₂ h12
  rcases lt_or_ge v₁ 0 with hv1 | hv1
  · rw [evCopulaKernel_def, ite_eq_left hv1]; exact (evCopulaKernel_mem_Icc H u v₂).1
  rcases le_or_gt 1 v₂ with hv2 | hv2
  · rw [evCopulaKernel_def (u := u) (v := v₂), ite_eq_right (by linarith), ite_eq_left hv2]
    exact (evCopulaKernel_mem_Icc H u v₁).2
  by_cases hu0 : u ≤ 0
  · rw [evCopulaKernel_def, ite_eq_right (not_lt.mpr hv1), ite_eq_right (h12.trans_lt hv2).not_ge,
      ite_eq_left hu0, evCopulaKernel_def, ite_eq_right (not_lt.mpr (hv1.trans h12)),
      ite_eq_right hv2.not_ge, ite_eq_left hu0]
  have hu : 0 < u := lt_of_not_ge hu0
  rcases eq_or_lt_of_le hv1 with rfl | hv1_pos
  · rw [evCopulaKernel_def, ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right zero_lt_one.not_ge,
      ite_eq_right hu0, evCopulaFun_def, ite_eq_right (by simp), zero_div, zero_mul]
    exact (evCopulaKernel_mem_Icc H u v₂).1
  have hv2_pos : 0 < v₂ := hv1_pos.trans_le h12
  rw [evCopulaKernel_def, ite_eq_right hv1_pos.not_gt, ite_eq_right (h12.trans_lt hv2).not_ge,
    ite_eq_right hu0, evCopulaKernel_def, ite_eq_right hv2_pos.not_gt, ite_eq_right hv2.not_ge,
    ite_eq_right hu0]
  have hC_le : evCopulaFun H u v₁ / u ≤ evCopulaFun H u v₂ / u := by
    gcongr; rw [evCopulaFun_eq_exp_evMaxInt H hu hv1_pos,
      evCopulaFun_eq_exp_evMaxInt H hu hv2_pos, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_max_linear H _ _)
      (integrable_max_linear H _ _) (H.ae_mem_simplexSet.mono fun _ hw ↦ max_le_max_left _
        (mul_le_mul_of_nonneg_right (neg_le_neg (Real.log_le_log hv1_pos h12))
          ((mem_simplexSet_iff.mp hw).1 1)))) (by norm_num)
  have hS_le := evSlopeRight_antitone_r H (-Real.log u) (neg_le_neg (Real.log_le_log hv1_pos h12))
  dsimp only [evSlopeRight] at hS_le
  exact mul_le_mul hC_le hS_le (evSlopeRight_mem_Icc H (-Real.log v₁) (-Real.log u)).1
    ((div_nonneg (by rw [evCopulaFun_def, ite_eq_left ⟨hu, hv1_pos⟩]; positivity) hu.le).trans
      hC_le)

/-- For every `u : ℝ`, the kernel slice `evCopulaKernel H u` satisfies `IsUnitCdf`. -/
theorem isUnitCdf_evCopulaKernel (H : AngularMeasure 2) (u : ℝ) :
    IsUnitCdf (evCopulaKernel H u) := by
  rw [isUnitCdf_iff]
  refine ⟨monotone_evCopulaKernel_right H u, fun v ↦ ?_,
    fun _ hv ↦ by rw [evCopulaKernel_def, ite_eq_left hv],
    fun _ hv ↦ by rw [evCopulaKernel_def, ite_eq_right (by linarith), ite_eq_left hv]⟩
  rcases lt_or_ge v 0 with hv0 | hv0
  · exact ((continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem (Iio_mem_nhds hv0)
      fun y hy ↦ by
        dsimp only; rw [evCopulaKernel_def, ite_eq_left (mem_Iio.mp hy)])).continuousWithinAt
  rcases le_or_gt 1 v with hv1 | hv1
  · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun y hy ↦ by rw [evCopulaKernel_def, ite_eq_right (not_lt.mpr (hv0.trans hy)),
        ite_eq_left (hv1.trans hy)])
      (by rw [evCopulaKernel_def, ite_eq_right (not_lt.mpr hv0), ite_eq_left hv1])
  by_cases hu0 : u ≤ 0
  · exact ((continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem (Iio_mem_nhds hv1)
      fun y hy ↦ by
        dsimp only; by_cases hy0 : y < 0
        · rw [evCopulaKernel_def, ite_eq_left hy0]
        · rw [evCopulaKernel_def, ite_eq_right hy0, ite_eq_right (mem_Iio.mp hy).not_ge,
            ite_eq_left hu0])).continuousWithinAt
  have hu : 0 < u := lt_of_not_ge hu0
  rw [← Set.insert_Ioi (a := v), continuousWithinAt_insert_self]
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · rw [ContinuousWithinAt, show evCopulaKernel H u 0 = 0 by
      simp [evCopulaKernel_def, hu0, evCopulaFun_def]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).div_const u)
      (Eventually.of_forall fun y ↦ (evCopulaKernel_mem_Icc H u y).1)
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun y hy ↦ ?_)
    rw [evCopulaKernel_def, ite_eq_right hy.1.not_gt, ite_eq_right hy.2.not_ge, ite_eq_right hu0]
    have h2 := evSlopeRight_mem_Icc H (-Real.log y) (-Real.log u); dsimp only [evSlopeRight] at h2
    exact (mul_le_of_le_one_right (div_nonneg (by
      rw [evCopulaFun_def, ite_eq_left ⟨hu, hy.1⟩]; positivity) hu.le) h2.2).trans
      (div_le_div_of_nonneg_right (evCopulaFun_le_coord H hu hy.1).2 hu.le)
  let g : ℝ → (Fin 2 → ℝ) → ℝ := fun y w ↦
    if (-Real.log y) * w 1 ≤ (-Real.log u) * w 0 then w 0 else 0
  have hg_lim : ∀ᵐ w ∂H.measure, Tendsto (fun y ↦ g y w) (𝓝[>] v) (𝓝 (g v w)) :=
    H.ae_mem_simplexSet.mono fun w hw ↦ by
      have hw1 := (mem_simplexSet_iff.mp hw).1 1
      by_cases hle : (-Real.log v) * w 1 ≤ (-Real.log u) * w 0
      · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
        have hy' : (-Real.log y) * w 1 ≤ (-Real.log u) * w 0 := (mul_le_mul_of_nonneg_right
          (neg_le_neg (Real.log_le_log hv_pos (mem_Ioi.mp hy).le)) hw1).trans hle
        dsimp only [g]; rw [ite_eq_left hle, ite_eq_left hy']
      · push Not at hle
        have hev : ∀ᶠ y in 𝓝[>] v, (-Real.log u) * w 0 < (-Real.log y) * w 1 :=
          (((Real.continuousAt_log hv_pos.ne').neg.mul continuousAt_const).tendsto.mono_left
            nhdsWithin_le_nhds).eventually (lt_mem_nhds hle)
        refine tendsto_const_nhds.congr' (hev.mono fun y hy ↦ ?_)
        dsimp only [g]; rw [ite_eq_right hle.not_ge, ite_eq_right hy.not_ge]
  have hg_int := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun y ↦
      (integrable_evSlope H (-Real.log y) (-Real.log u)).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ H.ae_mem_simplexSet.mono fun w hw ↦ by
      have h0 := mem_Icc_of_mem_simplexSet hw 0
      rw [Real.norm_eq_abs]; split_ifs <;> [exact (abs_of_nonneg h0.1).symm ▸ h0.2; simp])
    (integrable_const 1) hg_lim
  have hC_lim : Tendsto (fun y ↦ evCopulaFun H u y / u) (𝓝[>] v) (𝓝 (evCopulaFun H u v / u)) := by
    have hC_cont :
        ContinuousAt (fun y ↦ Real.exp (-evMaxInt H (-Real.log y) (-Real.log u)) / u) v :=
      (Real.continuous_exp.continuousAt.comp (((continuous_evMaxInt_uncurry H).comp
        (continuous_id.prodMk continuous_const)).continuousAt.comp
        (Real.continuousAt_log hv_pos.ne').neg).neg).div_const u
    rw [evCopulaFun_eq_exp_evMaxInt H hu hv_pos]
    exact (hC_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hv1) fun y hy ↦ by
        dsimp only; rw [evCopulaFun_eq_exp_evMaxInt H hu (hv_pos.trans hy.1)])
  rw [ContinuousWithinAt, evCopulaKernel_def, ite_eq_right hv_pos.not_gt,
    ite_eq_right hv1.not_ge, ite_eq_right hu0]
  exact (hC_lim.mul (hg_int.const_mul 2)).congr'
    (eventually_of_mem (Ioo_mem_nhdsGT hv1) fun y hy ↦ by
      rw [evCopulaKernel_def, ite_eq_right (hv_pos.trans hy.1).not_gt,
        ite_eq_right hy.2.not_ge, ite_eq_right hu0])

/-- For every `v : ℝ`, the section `u ↦ evCopulaKernel H u v` is Borel measurable. -/
theorem measurable_evCopulaKernel_left (H : AngularMeasure 2) (v : ℝ) :
    Measurable (fun u ↦ evCopulaKernel H u v) := by
  by_cases hv0 : v < 0; · simp [evCopulaKernel_def, hv0]
  by_cases hv1 : 1 ≤ v; · simp [evCopulaKernel_def, hv0, hv1]
  rcases eq_or_lt_of_le (le_of_not_gt hv0) with rfl | hv_pos
  · rw [show (fun u ↦ evCopulaKernel H u 0) = fun _ ↦ 0 from funext fun u ↦ by
      rw [evCopulaKernel_def]; split_ifs <;> simp [evCopulaFun_def]]; exact measurable_const
  let ψ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 1 else evSlopeRight H (-Real.log v) (-Real.log u)
  have hψ_anti : Antitone ψ := fun u₁ u₂ h12 ↦ by
    dsimp only [ψ]; split_ifs with hu2 hu1 hu1
    · exact le_rfl
    · exact absurd (h12.trans hu2) hu1
    · exact (evSlopeRight_mem_Icc H (-Real.log v) (-Real.log u₂)).2
    · exact evSlopeRight_mono_s H (-Real.log v)
        (neg_le_neg (Real.log_le_log (lt_of_not_ge hu1) h12))
  have hC_meas : Measurable (fun u ↦ evCopulaFun H u v / u) := by
    rw [show (fun u ↦ evCopulaFun H u v / u) = fun u ↦
        if u ≤ 0 then 0 else Real.exp (-evMaxInt H (-Real.log v) (-Real.log u)) / u from funext
      fun u ↦ by by_cases hu : u ≤ 0 <;>
        [simp [hu, evCopulaFun_def, hu.not_gt];
         simp [hu, evCopulaFun_eq_exp_evMaxInt H (lt_of_not_ge hu) hv_pos]]]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      ((Real.continuous_exp.measurable.comp (((continuous_evMaxInt_uncurry H).measurable.comp
        (measurable_const.prodMk (Real.measurable_log.neg))).neg)).div measurable_id)
  rw [show (fun u ↦ evCopulaKernel H u v) = fun u ↦ if u ≤ 0 then 0 else
      (evCopulaFun H u v / u) * ψ u from funext fun u ↦ by
    rw [evCopulaKernel_def, ite_eq_right hv0, ite_eq_right hv1]
    by_cases hu : u ≤ 0 <;> simp [hu, ψ, evSlopeRight]]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (hC_meas.mul hψ_anti.measurable)

private lemma intervalIntegrable_evCopulaKernel (H : AngularMeasure 2) (v : ℝ) {a b : ℝ}
    (hb : a ≤ b) : IntervalIntegrable (fun t ↦ evCopulaKernel H t v) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
  exact Integrable.of_bound (measurable_evCopulaKernel_left H v).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (evCopulaKernel_mem_Icc H t v).1]
      exact (evCopulaKernel_mem_Icc H t v).2)

private lemma integral_eq_sub_of_hasDeriv_left_of_le {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt f (f' x) (Set.Iio x) x)
    (hf' : IntervalIntegrable f' volume a b) : ∫ y in a..b, f' y = f b - f a := by
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hmaps : ∀ t, Set.MapsTo (fun x : ℝ ↦ -x) (Set.Ioi t) (Set.Iio (-t)) :=
    fun _ _ hx ↦ neg_lt_neg (mem_Ioi.mp hx)
  have hint_g : IntervalIntegrable (fun t ↦ -f' (-t)) volume (-b) (-a) := by
    convert (hf'.symm.comp_sub_left 0).neg using 1 <;> [ext t; skip; skip] <;> simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (neg_le_neg hab)
    (hcont.comp continuous_neg.continuousOn fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ by
      simpa [g, Function.comp_def] using (hderiv (-t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t).hasDerivWithinAt
        (hmaps t)) hint_g
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg] at hftc
  simp only [Function.comp_def, neg_neg] at hftc; linarith

/-- **Integral recovery of `evCopulaFun` from `evCopulaKernel`**: for all `u, v ∈ [0, 1]`,
`∫ t in (0 : ℝ)..u, evCopulaKernel H t v = evCopulaFun H u v`. -/
theorem integral_evCopulaKernel_eq (H : AngularMeasure 2) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..u, evCopulaKernel H t v = evCopulaFun H u v := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0; · simp [evCopulaFun_def]
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · have hzero : EqOn (fun t ↦ evCopulaKernel H t 0) (fun _ ↦ 0) (Set.uIcc 0 u) := fun t _ ↦ by
      dsimp only; rw [evCopulaKernel_def, ite_eq_right (lt_irrefl (0 : ℝ)),
        ite_eq_right zero_lt_one.not_ge]; split_ifs <;> simp [evCopulaFun_def]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, evCopulaFun_def,
      ite_eq_right (by simp)]
  rw [integral_eq_sub_of_hasDeriv_left_of_le hu.1
      ((continuousOn_evCopulaFun_left H v).mono Icc_subset_Ici_self)
      (fun t ht ↦ hasDerivWithinAt_evCopulaFun_Iio H ⟨ht.1, ht.2.trans_le hu.2⟩ ⟨hv0, hv.2⟩)
      (intervalIntegrable_evCopulaKernel H v hu.1),
    show evCopulaFun H 0 v = 0 by simp [evCopulaFun_def], sub_zero]

/-- The **bivariate extreme-value copula** `C_H : Copula` generated by `H : AngularMeasure 2`. -/
def extremeValueCopula (H : AngularMeasure 2) : Copula where
  toFun u v := evCopulaFun H u v
  zero_right' u := by rw [evCopulaFun_def, ite_eq_right (by simp)]
  zero_left' v := by rw [evCopulaFun_def, ite_eq_right (by simp)]
  one_right' u := evCopulaFun_one_right H (unitInterval.nonneg u) (unitInterval.le_one u)
  one_left' v := evCopulaFun_one_left H (unitInterval.nonneg v) (unitInterval.le_one v)
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hs₁ := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_evCopulaKernel H v₁ (unitInterval.nonneg u₁))
      (intervalIntegrable_evCopulaKernel H v₁ hu)
    have hs₂ := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_evCopulaKernel H v₂ (unitInterval.nonneg u₁))
      (intervalIntegrable_evCopulaKernel H v₂ hu)
    rw [integral_evCopulaKernel_eq H u₁.2 v₁.2, integral_evCopulaKernel_eq H u₂.2 v₁.2] at hs₁
    rw [integral_evCopulaKernel_eq H u₁.2 v₂.2, integral_evCopulaKernel_eq H u₂.2 v₂.2] at hs₂
    rw [show evCopulaFun H u₂ v₂ - evCopulaFun H u₂ v₁ - evCopulaFun H u₁ v₂ +
        evCopulaFun H u₁ v₁ =
        ∫ t in (u₁ : ℝ)..u₂, (evCopulaKernel H t v₂ - evCopulaKernel H t v₁) from by
      rw [intervalIntegral.integral_sub (intervalIntegrable_evCopulaKernel H v₂ hu)
        (intervalIntegrable_evCopulaKernel H v₁ hu)]; linarith]
    exact intervalIntegral.integral_nonneg hu fun t _ ↦
      sub_nonneg.mpr (monotone_evCopulaKernel_right H t hv)

/-- Pointwise evaluation of `ProbabilityTheory.extremeValueCopula`. -/
@[simp, grind =] theorem extremeValueCopula_apply (H : AngularMeasure 2) (u v : unitInterval) :
    extremeValueCopula H u v = evCopulaFun H u v := by rw [← Copula.toFun_eq_coe]; rfl

/-- **Max-stability of `extremeValueCopula`**: `C_H(u^r, v^r) = C_H(u, v)^r` for `r > 0`. -/
theorem extremeValueCopula_rpow (H : AngularMeasure 2) {r : ℝ} (hr : 0 < r) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (extremeValueCopula H).cdf (u ^ r) (v ^ r) = (extremeValueCopula H).cdf u v ^ r := by
  rw [(extremeValueCopula H).cdf_of_mem_Icc ⟨Real.rpow_nonneg hu.1 r,
      Real.rpow_le_one hu.1 hu.2 hr.le⟩ ⟨Real.rpow_nonneg hv.1 r, Real.rpow_le_one hv.1 hv.2 hr.le⟩,
    (extremeValueCopula H).cdf_of_mem_Icc hu hv, extremeValueCopula_apply, extremeValueCopula_apply]
  rcases eq_or_lt_of_le hu.1 with rfl | hu0; · simp [Real.zero_rpow hr.ne', evCopulaFun_def]
  rcases eq_or_lt_of_le hv.1 with rfl | hv0; · simp [Real.zero_rpow hr.ne', evCopulaFun_def]
  rw [evCopulaFun_def, ite_eq_left ⟨Real.rpow_pos_of_pos hu0 r, Real.rpow_pos_of_pos hv0 r⟩,
    evCopulaFun_def, ite_eq_left ⟨hu0, hv0⟩, Real.log_rpow hu0, Real.log_rpow hv0,
    show (fun w : Fin 2 → ℝ ↦ max (-w 0 * (r * Real.log u)) (-w 1 * (r * Real.log v))) =
      fun w ↦ r * max (-w 0 * Real.log u) (-w 1 * Real.log v) from by
        ext w; rw [mul_max_of_nonneg _ _ hr.le]; congr 1 <;> ring,
    integral_const_mul, show -2 * (r * ∫ w, max (-w 0 * Real.log u)
      (-w 1 * Real.log v) ∂H.measure) =
      (-2 * ∫ w, max (-w 0 * Real.log u) (-w 1 * Real.log v) ∂H.measure) * r by ring,
    Real.exp_mul]

/-- The independence angular measure generates `Copula.indep`. -/
@[simp] theorem extremeValueCopula_indep :
    extremeValueCopula (indepAngularMeasure 2) = Copula.indep := by
  ext u v; rw [extremeValueCopula_apply, Copula.indep_apply]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu0
  · rw [← hu0, evCopulaFun_def, ite_eq_right (by simp), zero_mul]
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv0
  · rw [← hv0, evCopulaFun_def, ite_eq_right (by simp), mul_zero]
  rw [evCopulaFun_def, ite_eq_left ⟨hu0, hv0⟩, measure_indepAngularMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp)), Fin.sum_univ_two,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, neg_nonneg.mpr (Real.log_nonpos hu0.le (unitInterval.le_one u)),
    neg_nonneg.mpr (Real.log_nonpos hv0.le (unitInterval.le_one v)), Real.exp_add,
    Real.exp_log hu0, Real.exp_log hv0, mul_comm (v : ℝ) (u : ℝ)]

/-- The perfect-dependence angular measure generates `Copula.frechetUpper`. -/
@[simp] theorem extremeValueCopula_perfectDep :
    extremeValueCopula (perfectDepAngularMeasure 2) = Copula.frechetUpper := by
  ext u v; rw [extremeValueCopula_apply, Copula.frechetUpper_apply]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu0
  · rw [← hu0, evCopulaFun_def, ite_eq_right (by simp), min_eq_left (unitInterval.nonneg v)]
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv0
  · rw [← hv0, evCopulaFun_def, ite_eq_right (by simp), min_eq_right (unitInterval.nonneg u)]
  rw [evCopulaFun_def, ite_eq_left ⟨hu0, hv0⟩, measure_perfectDepAngularMeasure, integral_dirac]
  have hmin : -2 * max (-(2 : ℝ)⁻¹ * Real.log u) (-(2 : ℝ)⁻¹ * Real.log v) =
      min (Real.log u) (Real.log v) := by
    rcases le_total (u : ℝ) v with huv | hvu
    · have hl := Real.log_le_log hu0 huv
      rw [max_eq_left (mul_le_mul_of_nonpos_left hl (by norm_num)), min_eq_left hl]; ring
    · have hl := Real.log_le_log hv0 hvu
      rw [max_eq_right (mul_le_mul_of_nonpos_left hl (by norm_num)), min_eq_right hl]; ring
  simpa only [Nat.cast_ofNat] using
    (congrArg Real.exp hmin).trans (by rcases le_total (u : ℝ) v with h | h <;>
      [rw [min_eq_left (Real.log_le_log hu0 h), Real.exp_log hu0, min_eq_left h];
       rw [min_eq_right (Real.log_le_log hv0 h), Real.exp_log hv0, min_eq_right h]])

/-- `evCopulaKernel H` is a regular conditional CDF kernel for `extremeValueCopula H`. -/
theorem isCopulaKernel_evCopulaKernel (H : AngularMeasure 2) :
    IsCopulaKernel (extremeValueCopula H) (evCopulaKernel H) := by
  rw [isCopulaKernel_iff]
  refine ⟨fun u _ ↦ isUnitCdf_evCopulaKernel H u, measurable_evCopulaKernel_left H,
    fun u hu v hv ↦ ?_⟩
  rw [(extremeValueCopula H).cdf_of_mem_Icc hu hv, extremeValueCopula_apply,
    integral_evCopulaKernel_eq H hu hv]

/-! ### 3. Bivariate Conditional MEV CDF, Guillem's Theorem 1, and Conditional Quantiles -/

/-- The **bivariate conditional MEV CDF** `G_{Y ∣ X}^H(y ∣ x) = K_H(e^{-1/x}, e^{-1/y})`. -/
def evCondCdf (H : AngularMeasure 2) (y x : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then evCopulaKernel H (Real.exp (-x⁻¹)) (Real.exp (-y⁻¹)) else 0

/-- Definitional unfolding of `ProbabilityTheory.evCondCdf`. -/
theorem evCondCdf_def (H : AngularMeasure 2) (y x : ℝ) :
    evCondCdf H y x =
      if 0 < x ∧ 0 < y then evCopulaKernel H (Real.exp (-x⁻¹)) (Real.exp (-y⁻¹)) else 0 := (rfl)

/-- Closed-form expression for `evCondCdf H y x` when `0 < x` and `0 < y`. -/
theorem evCondCdf_of_pos (H : AngularMeasure 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    evCondCdf H y x = Real.exp (x⁻¹ - exponentMeasure H ![x, y]) *
      (2 * ∫ w, (if x⁻¹ * w 0 ≥ y⁻¹ * w 1 then w 0 else 0) ∂H.measure) := by
  rw [evCondCdf_def, ite_eq_left ⟨hx, hy⟩, evCopulaKernel_def,
    ite_eq_right (Real.exp_pos _).not_gt,
    ite_eq_right (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hy))).not_ge,
    ite_eq_right (Real.exp_pos _).not_ge,
    evCopulaFun_eq_exp_evMaxInt H (Real.exp_pos _) (Real.exp_pos _), Real.log_exp, Real.log_exp,
    neg_neg, neg_neg, ← Real.exp_sub, exponentMeasure_finTwo_eq_evMaxInt]
  congr 2; ring

/-- Specialization of `evCondCdf` to an angular measure defined by a density `h` on `[0, 1]`. -/
theorem evCondCdf_of_density {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ w ∈ Set.Icc 0 1, 0 ≤ h w) (h1 : ∫ w in Set.Icc 0 1, h w = 1)
    (hmom : ∫ w in Set.Icc 0 1, w * h w = 1 / 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    evCondCdf (ofBivariateDensityAngularMeasure h hm h0 h1 hmom) y x =
      2 * Real.exp (-2 * (∫ w in (0 : ℝ)..1, max (w / x) ((1 - w) / y) * h w) + x⁻¹) *
        ∫ w in (x / (x + y))..1, w * h w := by
  rw [evCondCdf_of_pos _ hx hy]
  have hint_h : IntegrableOn h (Set.Icc 0 1) :=
    by_contra fun hn ↦ one_ne_zero (h1 ▸ integral_undef hn)
  have hexp : exponentMeasure (ofBivariateDensityAngularMeasure h hm h0 h1 hmom) ![x, y] =
      2 * ∫ w in (0 : ℝ)..1, max (w / x) ((1 - w) / y) * h w := by
    rw [exponentMeasure_of_pos _ two_pos, integral_ofBivariateDensityAngularMeasure hm h0 h1 hmom
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).measurable
      (fun v hv ↦ by
        have hv0 := mem_Icc_of_mem_simplexSet hv 0; have hv1 := mem_Icc_of_mem_simplexSet hv 1
        rw [finTwo_sup_div, abs_of_nonneg (le_max_of_le_left (div_nonneg hv0.1 hx.le)),
          div_eq_mul_inv, div_eq_mul_inv]
        exact max_le ((mul_le_of_le_one_left (inv_nonneg.mpr hx.le) hv0.2).trans (le_max_left _ _))
          ((mul_le_of_le_one_left (inv_nonneg.mpr hy.le) hv1.2).trans (le_max_right _ _)))]
    exact congrArg (2 * ·) (intervalIntegral.integral_congr fun w _ ↦ by rw [finTwo_sup_div]; rfl)
  have hint_ind : ∫ v, (if x⁻¹ * v 0 ≥ y⁻¹ * v 1 then v 0 else 0)
      ∂(ofBivariateDensityAngularMeasure h hm h0 h1 hmom).measure =
      ∫ w in (x / (x + y))..1, w * h w := by
    have hm2 : Measurable (fun v : Fin 2 → ℝ ↦ if x⁻¹ * v 0 ≥ y⁻¹ * v 1 then v 0 else 0) :=
      Measurable.ite (measurableSet_le (measurable_const.mul (measurable_pi_apply 1))
        (measurable_const.mul (measurable_pi_apply 0))) (measurable_pi_apply 0) measurable_const
    rw [integral_ofBivariateDensityAngularMeasure hm h0 h1 hmom hm2 (fun v hv ↦ by
      have hv0 := mem_Icc_of_mem_simplexSet hv 0
      split_ifs <;> [exact (abs_of_nonneg hv0.1).symm ▸ hv0.2; simp])]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    let c : ℝ := x / (x + y); have hc0 : 0 < c := div_pos hx (add_pos hx hy)
    have hc1 : c < 1 := (div_lt_one (add_pos hx hy)).mpr (lt_add_of_pos_right x hy)
    have hiff (w : ℝ) : x⁻¹ * w ≥ y⁻¹ * (1 - w) ↔ c ≤ w := by
      have hxy := add_pos hx hy; change y⁻¹ * (1 - w) ≤ x⁻¹ * w ↔ x / (x + y) ≤ w
      rw [div_le_iff₀ hxy]; constructor <;> intro h
      · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hx.le) hy.le
        field_simp [hx.ne', hy.ne'] at this; linarith
      · have h1 : x * (1 - w) ≤ y * w := by linarith
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hx).le)
          (inv_pos.mpr hy).le
        field_simp [hx.ne', hy.ne'] at this ⊢; linarith
    have hint_full : IntegrableOn (fun w ↦ (if c ≤ w then w else 0) * h w) (Set.Icc 0 1) :=
      hint_h.mono' ((Measurable.ite (measurableSet_le measurable_const measurable_id)
          measurable_id measurable_const).mul hm).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun w hw ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 w hw)]
          exact mul_le_of_le_one_left (h0 w hw)
            (by split_ifs <;> [exact (abs_of_nonneg hw.1).symm ▸ hw.2; simp]))
    have hz : ∫ w in (0 : ℝ)..c, (if c ≤ w then w else 0) * h w = 0 := by
      rw [intervalIntegral.integral_of_le hc0.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by
        rw [ite_eq_right hw.2.not_ge, zero_mul]
    have hr : ∫ w in c..1, (if c ≤ w then w else 0) * h w = ∫ w in c..1, w * h w := by
      rw [intervalIntegral.integral_of_le hc1.le, intervalIntegral.integral_of_le hc1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by rw [ite_eq_left hw.1.le]
    simp_rw [hiff]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).mpr
        (hint_full.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hc1.le))))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc1.le).mpr
        (hint_full.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hc0.le le_rfl)))),
      hz, zero_add, hr]
  rw [hexp, hint_ind, show x⁻¹ - 2 * ∫ w in (0 : ℝ)..1, max (w / x) ((1 - w) / y) * h w =
    -2 * (∫ w in (0 : ℝ)..1, max (w / x) ((1 - w) / y) * h w) + x⁻¹ by ring]; ring

/-- For fixed `x > 0`, `y ↦ evCondCdf H y x` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_evCondCdf_left (H : AngularMeasure 2) {x : ℝ} (hx : 0 < x) :
    MonotoneOn (fun y ↦ evCondCdf H y x) (Set.Ioi 0) := fun y₁ hy1 y₂ hy2 h12 ↦ by
  dsimp only; rw [evCondCdf_def, ite_eq_left ⟨hx, hy1⟩, evCondCdf_def, ite_eq_left ⟨hx, hy2⟩]
  exact monotone_evCopulaKernel_right H _ (Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ hy1 h12)))

/-- For fixed `x > 0`, `evCondCdf H y x → 1` as `y → ∞`. -/
theorem tendsto_evCondCdf_atTop (H : AngularMeasure 2) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y ↦ evCondCdf H y x) atTop (𝓝 1) := by
  have htop_lim : Tendsto (fun y : ℝ ↦ x⁻¹ + 2 * y⁻¹) atTop (𝓝 x⁻¹) := by
    simpa using (tendsto_const_nhds (x := x⁻¹)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero)
  have ht : Tendsto (fun y ↦ exponentMeasure H ![x, y]) atTop (𝓝 x⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y _; rw [exponentMeasure_of_pos H two_pos]
      have hm := integral_mono ((H.integrable_coord 0).div_const x)
        (integrable_sup_div H two_pos ![x, y]) fun w ↦
          Finset.le_sup' (fun i : Fin 2 ↦ w i / ![x, y] i) (Finset.mem_univ 0)
      rw [integral_div, H.integral_coord_eq 0] at hm
      have h2 : (2 : ℝ) * ((2 : ℝ)⁻¹ / x) = x⁻¹ := by norm_num; ring
      norm_num at hm h2 ⊢; linarith
    · filter_upwards [eventually_gt_atTop 0] with y hy; rw [exponentMeasure_of_pos H two_pos]
      have hm : ∫ w, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ w i / ![x, y] i)
          ∂H.measure ≤ ∫ w, (w 0 / x + y⁻¹) ∂H.measure :=
        integral_mono_ae (integrable_sup_div H two_pos ![x, y])
          (((H.integrable_coord 0).div_const x).add (integrable_const y⁻¹))
          (H.ae_mem_simplexSet.mono fun w hw ↦ Finset.sup'_le _ _ fun i _ ↦ by
            fin_cases i
            · exact le_add_of_nonneg_right (inv_nonneg.mpr hy.le)
            · exact le_add_of_nonneg_of_le (div_nonneg (mem_Icc_of_mem_simplexSet hw 0).1 hx.le)
                (div_eq_mul_inv (w 1) y ▸ mul_le_of_le_one_left (inv_nonneg.mpr hy.le)
                  (mem_Icc_of_mem_simplexSet hw 1).2))
      rw [integral_add ((H.integrable_coord 0).div_const x) (integrable_const y⁻¹),
        integral_div, H.integral_coord_eq 0, integral_const, smul_eq_mul, probReal_univ,
        one_mul] at hm
      have h2 : (2 : ℝ) * ((2 : ℝ)⁻¹ / x + y⁻¹) = x⁻¹ + 2 * y⁻¹ := by norm_num; ring
      norm_num at hm h2 ⊢; linarith
  have hexp_lim : Tendsto (fun y ↦ Real.exp (x⁻¹ - exponentMeasure H ![x, y])) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := x⁻¹)).sub ht)
  have hind_lim : Tendsto (fun y ↦
      2 * ∫ w, (if x⁻¹ * w 0 ≥ y⁻¹ * w 1 then w 0 else 0) ∂H.measure) atTop (𝓝 1) := by
    have hlim_pt : ∀ᵐ w ∂H.measure, Tendsto
        (fun y : ℝ ↦ if x⁻¹ * w 0 ≥ y⁻¹ * w 1 then w 0 else 0) atTop (𝓝 (w 0)) := by
      filter_upwards [H.ae_mem_simplexSet] with w hw
      have hw0 := (mem_simplexSet_iff.mp hw).1 0
      rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
      · exact tendsto_const_nhds.congr fun y ↦ by simp [← hw0_eq]
      · have hzero : Tendsto (fun y : ℝ ↦ y⁻¹ * w 1) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.mul_const (w 1)
        exact tendsto_const_nhds.congr'
          ((hzero.eventually (gt_mem_nhds (mul_pos (inv_pos.mpr hx) hw0_pos))).mono
            fun y hy ↦ by simp [hy.le])
    have hint := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun y ↦ (integrable_evSlope H y⁻¹ x⁻¹).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ H.ae_mem_simplexSet.mono fun w hw ↦ by
        have h0 := mem_Icc_of_mem_simplexSet hw 0
        rw [Real.norm_eq_abs]; split_ifs <;> [exact (abs_of_nonneg h0.1).symm ▸ h0.2; simp])
      (integrable_const 1) hlim_pt
    simpa [H.integral_coord_eq 0] using hint.const_mul 2
  simpa using (hexp_lim.mul hind_lim).congr'
    ((eventually_gt_atTop 0).mono fun y hy ↦ (evCondCdf_of_pos H hx hy).symm)

/-- For fixed `x > 0`, `evCondCdf H y x → 0` as `y → 0⁺`. -/
theorem tendsto_evCondCdf_nhdsGT_zero (H : AngularMeasure 2) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y ↦ evCondCdf H y x) (𝓝[>] 0) (𝓝 0) := by
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-y⁻¹) / Real.exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
      tendsto_inv_nhdsGT_zero)).div_const (Real.exp (-x⁻¹))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun y ↦ by
      by_cases hy : 0 < y
      · rw [evCondCdf_def, ite_eq_left ⟨hx, hy⟩]; exact (evCopulaKernel_mem_Icc H _ _).1
      · rw [evCondCdf_def, ite_eq_right (fun h ↦ hy h.2)])
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have hy0 : 0 < y := mem_Ioi.mp hy
  rw [evCondCdf_def, ite_eq_left ⟨hx, hy0⟩, evCopulaKernel_def,
    ite_eq_right (Real.exp_pos _).not_gt,
    ite_eq_right (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hy0))).not_ge,
    ite_eq_right (Real.exp_pos _).not_ge]
  have h2 := evSlopeRight_mem_Icc H (-Real.log (Real.exp (-y⁻¹))) (-Real.log (Real.exp (-x⁻¹)))
  dsimp only [evSlopeRight] at h2
  exact (mul_le_of_le_one_right (div_nonneg (by rw [evCopulaFun_def,
    ite_eq_left ⟨Real.exp_pos _, Real.exp_pos _⟩]; positivity) (Real.exp_pos _).le) h2.2).trans
    (div_le_div_of_nonneg_right (evCopulaFun_le_coord H (Real.exp_pos _) (Real.exp_pos _)).2
      (Real.exp_pos _).le)

/-- **Guillem's Monotonicity Theorem (Theorem 1)**: for fixed `y > 0`, `x ↦ evCondCdf H y x` is
antitone (nonincreasing) on `(0, ∞)`. -/
theorem antitoneOn_evCondCdf_right (H : AngularMeasure 2) {y : ℝ} (hy : 0 < y) :
    AntitoneOn (fun x ↦ evCondCdf H y x) (Set.Ioi 0) := fun x₁ hx1 x₂ hx2 h12 ↦ by
  dsimp only; rw [evCondCdf_of_pos H hx1 hy, evCondCdf_of_pos H hx2 hy]
  have hs : x₂⁻¹ ≤ x₁⁻¹ := inv_anti₀ hx1 h12
  have h1 : Real.exp (x₂⁻¹ - exponentMeasure H ![x₂, y]) ≤
      Real.exp (x₁⁻¹ - exponentMeasure H ![x₁, y]) := by
    rw [exponentMeasure_finTwo_eq_evMaxInt, exponentMeasure_finTwo_eq_evMaxInt, Real.exp_le_exp]
    linarith [evMaxInt_sub_le H y⁻¹ hs]
  have h2 := evSlopeRight_mono_s H y⁻¹ hs; dsimp only [evSlopeRight] at h2
  exact mul_le_mul h1 h2 (evSlopeRight_mem_Icc H y⁻¹ x₂⁻¹).1 (Real.exp_pos _).le

/-- The **bivariate MEV conditional quantile** `inf {y > 0 : q ≤ G_{Y ∣ X}^H(y ∣ x)}`. -/
def evCondQuantile (H : AngularMeasure 2) (q x : ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ q ≤ evCondCdf H y x}

/-- Definitional unfolding of `ProbabilityTheory.evCondQuantile`. -/
theorem evCondQuantile_def (H : AngularMeasure 2) (q x : ℝ) :
    evCondQuantile H q x = sInf {y : ℝ | 0 < y ∧ q ≤ evCondCdf H y x} := (rfl)

/-- Nonemptiness of the conditional quantile sublevel set for `q < 1` and `0 < x`. -/
theorem evCondQuantile_nonempty (H : AngularMeasure 2) {q x : ℝ} (hq : q < 1) (hx : 0 < x) :
    {y : ℝ | 0 < y ∧ q ≤ evCondCdf H y x}.Nonempty := by
  obtain ⟨y, hy⟩ := ((tendsto_evCondCdf_atTop H hx).eventually (lt_mem_nhds hq) |>.and
    (eventually_gt_atTop 0)).exists
  exact ⟨y, hy.2, hy.1.le⟩

/-- Nonnegativity of `evCondQuantile H q x`. -/
theorem evCondQuantile_nonneg (H : AngularMeasure 2) (q x : ℝ) : 0 ≤ evCondQuantile H q x :=
  Real.sInf_nonneg fun _ hy ↦ hy.1.le

/-- **Conditional quantile monotonicity** (Guillem's Theorem 1 corollary): for every `q < 1`,
`x ↦ evCondQuantile H q x` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_evCondQuantile (H : AngularMeasure 2) {q : ℝ} (hq : q < 1) :
    MonotoneOn (evCondQuantile H q) (Set.Ioi 0) := fun _ hx1 _ hx2 h12 ↦ by
  rw [evCondQuantile_def, evCondQuantile_def]
  exact csInf_le_csInf ⟨0, fun _ hy ↦ hy.1.le⟩ (evCondQuantile_nonempty H hq hx2)
    fun _ hy ↦ ⟨hy.1, hy.2.trans (antitoneOn_evCondCdf_right H hy.1 hx1 hx2 h12)⟩

/-- Exact inverse recovery `evCondCdf H (evCondQuantile H q x) x = q` for continuous slices. -/
theorem evCondCdf_evCondQuantile_eq (H : AngularMeasure 2) {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) (hcont : ContinuousOn (fun y ↦ evCondCdf H y x) (Set.Ioi 0)) :
    evCondCdf H (evCondQuantile H q x) x = q := by
  let S : Set ℝ := {y : ℝ | 0 < y ∧ q ≤ evCondCdf H y x}
  have hne : S.Nonempty := evCondQuantile_nonempty H hq1 hx
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_evCondCdf_nhdsGT_zero H hx).eventually (gt_mem_nhds hq0))
  have hy0_pos : 0 < evCondQuantile H q x := (half_pos hδ_pos).trans_le (le_csInf hne fun y hy ↦ by
    by_contra hlt; push Not at hlt
    exact (hδ_lt ⟨by simpa [Real.dist_eq, abs_of_pos hy.1] using hlt.trans (half_lt_self hδ_pos),
      hy.1⟩).not_ge hy.2)
  have hb : BddBelow S := ⟨0, fun _ hy ↦ hy.1.le⟩
  have hcont_at := hcont.continuousAt (Ioi_mem_nhds hy0_pos)
  have hge : q ≤ evCondCdf H (evCondQuantile H q x) x := by
    have hz_ex : ∀ n : ℕ, ∃ z ∈ S,
        evCondQuantile H q x ≤ z ∧ z < evCondQuantile H q x + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨z, hz, hlt⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨z, hz, csInf_le hb hz, hlt⟩
    choose z hzS hz_ge hz_lt using hz_ex
    have htop_lim : Tendsto (fun n : ℕ ↦ evCondQuantile H q x + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (evCondQuantile H q x)) := by
      simpa using (tendsto_const_nhds (x := evCondQuantile H q x)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto (hcont_at.tendsto.comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds htop_lim hz_ge fun n ↦ (hz_lt n).le))
      (Eventually.of_forall fun n ↦ (hzS n).2)
  have hle : evCondCdf H (evCondQuantile H q x) x ≤ q := by
    let w : ℕ → ℝ := fun n ↦ evCondQuantile H q x - (evCondQuantile H q x / 2) / ((n : ℝ) + 1)
    have hw_pos (n : ℕ) : 0 < w n := by
      have : (evCondQuantile H q x / 2) / ((n : ℝ) + 1) ≤ evCondQuantile H q x / 2 :=
        div_le_self (half_pos hy0_pos).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [w]; linarith
    have hw_lim : Tendsto w atTop (𝓝 (evCondQuantile H q x)) := by
      simpa [w, div_eq_mul_inv] using (tendsto_const_nhds (x := evCondQuantile H q x)).sub
        ((tendsto_const_nhds (x := evCondQuantile H q x / 2)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    refine le_of_tendsto (hcont_at.tendsto.comp hw_lim) (Eventually.of_forall fun n ↦ ?_)
    by_contra hgt; push Not at hgt
    exact (sub_lt_self _ (div_pos (half_pos hy0_pos) (by positivity))).not_ge
      (csInf_le hb ⟨hw_pos n, hgt.le⟩)
  exact le_antisymm hle hge

/-! ### 4. Canonical Bivariate MEV Measure and Sklar Copula Bridge -/

/-- The canonical **bivariate MEV probability measure** on `ℝ × ℝ` induced by `H`. -/
def bivariateMevMeasure (H : AngularMeasure 2) : Measure (ℝ × ℝ) :=
  (mevMeasure H).map (fun z : Fin 2 → ℝ ↦ (z 0, z 1))

/-- Definitional unfolding of `ProbabilityTheory.bivariateMevMeasure`. -/
theorem bivariateMevMeasure_def (H : AngularMeasure 2) :
    bivariateMevMeasure H = (mevMeasure H).map (fun z : Fin 2 → ℝ ↦ (z 0, z 1)) := (rfl)

private lemma measurable_projFinTwo : Measurable (fun z : Fin 2 → ℝ ↦ (z 0, z 1)) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

/-- `bivariateMevMeasure H` is a Borel probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_bivariateMevMeasure (H : AngularMeasure 2) :
    IsProbabilityMeasure (bivariateMevMeasure H) :=
  (Measure.isProbabilityMeasure_map_iff measurable_projFinTwo.aemeasurable).mpr inferInstance

/-- Typeclass instance witnessing that `bivariateMevMeasure H` is a probability measure. -/
instance instIsProbabilityMeasureBivariateMevMeasure (H : AngularMeasure 2) :
    IsProbabilityMeasure (bivariateMevMeasure H) := isProbabilityMeasure_bivariateMevMeasure H

/-- The joint CDF of `bivariateMevMeasure H` equals `mevJointCdf H ![x, y]`. -/
@[simp] theorem jointCdf_bivariateMevMeasure (H : AngularMeasure 2) (x y : ℝ) :
    jointCdf (bivariateMevMeasure H) x y = mevJointCdf H ![x, y] := by
  rw [jointCdf_def, bivariateMevMeasure_def,
    map_measureReal_apply measurable_projFinTwo (measurableSet_Iic.prod measurableSet_Iic),
    show (fun z : Fin 2 → ℝ ↦ (z 0, z 1)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
      {z : Fin 2 → ℝ | ∀ i : Fin 2, z i ≤ ![x, y] i} from by ext z; simp [Fin.forall_fin_two],
    measureReal_mevMeasure_sublevel]

/-- The first marginal of `bivariateMevMeasure H` is `frechetMeasure 1`. -/
@[simp] theorem fst_bivariateMevMeasure (H : AngularMeasure 2) :
    (bivariateMevMeasure H).fst = frechetMeasure 1 :=
  (Measure.map_map measurable_fst measurable_projFinTwo).trans
    (map_eval_mevMeasure_eq_frechetMeasure H 0)

/-- The second marginal of `bivariateMevMeasure H` is `frechetMeasure 1`. -/
@[simp] theorem snd_bivariateMevMeasure (H : AngularMeasure 2) :
    (bivariateMevMeasure H).snd = frechetMeasure 1 :=
  (Measure.map_map measurable_snd measurable_projFinTwo).trans
    (map_eval_mevMeasure_eq_frechetMeasure H 1)

private lemma nullSingletonClass_frechetMeasure_one : NullSingletonClass (frechetMeasure 1) := by
  have : IsProbabilityMeasure (frechetMeasure 1) := isProbabilityMeasure_frechetMeasure one_pos
  refine ⟨fun x ↦ ?_⟩; rw [← ofReal_measureReal, ENNReal.ofReal_eq_zero]
  have hlim : Tendsto (fun n : ℕ ↦
      cdf (frechetMeasure 1) x - cdf (frechetMeasure 1) (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (tendsto_const_nhds (x := cdf (frechetMeasure 1) x)).sub
      ((continuous_cdf_frechetMeasure one_pos).continuousAt.tendsto.comp ht)
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  calc (frechetMeasure 1).real {x}
      ≤ (frechetMeasure 1).real (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) :=
        measureReal_mono fun _ hx ↦ ⟨by rw [hx]; linarith [hpos n], hx.le⟩
    _ = cdf (frechetMeasure 1) x - cdf (frechetMeasure 1) (x - 1 / ((n : ℝ) + 1)) := by
        rw [show Set.Ioc (x - 1 / ((n : ℝ) + 1)) x =
          Set.Iic x \ Set.Iic (x - 1 / ((n : ℝ) + 1)) from by
            ext t; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]; exact and_comm,
          measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith [hpos n])) measurableSet_Iic,
          cdf_eq_real, cdf_eq_real]

/-- The first marginal of `bivariateMevMeasure H` has null singletons. -/
instance instNullSingletonClassFstBivariateMevMeasure (H : AngularMeasure 2) :
    NullSingletonClass (bivariateMevMeasure H).fst := by
  rw [fst_bivariateMevMeasure]; exact nullSingletonClass_frechetMeasure_one

/-- The second marginal of `bivariateMevMeasure H` has null singletons. -/
instance instNullSingletonClassSndBivariateMevMeasure (H : AngularMeasure 2) :
    NullSingletonClass (bivariateMevMeasure H).snd := by
  rw [snd_bivariateMevMeasure]; exact nullSingletonClass_frechetMeasure_one

/-- **Sklar copula of the bivariate MEV measure**:
`sklarCopula (bivariateMevMeasure H) = extremeValueCopula H`. -/
@[simp] theorem sklarCopula_bivariateMevMeasure (H : AngularMeasure 2) :
    sklarCopula (bivariateMevMeasure H) = extremeValueCopula H := by
  refine (eq_sklarCopula_of_jointCdf_eq (bivariateMevMeasure H) fun x y ↦ ?_).symm
  rw [jointCdf_bivariateMevMeasure, fst_bivariateMevMeasure, snd_bivariateMevMeasure,
    extremeValueCopula_apply, coe_cdfUnit, coe_cdfUnit, cdf_frechetMeasure_one,
    cdf_frechetMeasure_one]
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · rw [ite_eq_left hx, ite_eq_left hy,
      mevJointCdf_of_pos H (fun i ↦ by fin_cases i <;> assumption),
      evCopulaFun_eq_exp_evMaxInt H (Real.exp_pos _) (Real.exp_pos _), Real.log_exp,
      Real.log_exp, neg_neg, neg_neg, exponentMeasure_finTwo_eq_evMaxInt]
  · rw [ite_eq_right hy, mevJointCdf_of_not_pos H (fun h ↦ hy (h 1)), evCopulaFun_def,
      ite_eq_right (by simp)]
  · rw [ite_eq_right hx, mevJointCdf_of_not_pos H (fun h ↦ hx (h 0)), evCopulaFun_def,
      ite_eq_right (by simp)]
  · rw [ite_eq_right hx, mevJointCdf_of_not_pos H (fun h ↦ hx (h 0)), evCopulaFun_def,
      ite_eq_right (by simp)]

end ProbabilityTheory
