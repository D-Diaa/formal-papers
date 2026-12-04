module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BesovRescaleForward
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BesovSubharmonic
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.CarlesonContourCauchy
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.CarlesonKernelBesov
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.DiskSubharmonic

/-!
# Verbitskiĭ–Jevtić–Girela–González–Jevtić Inner-Function Besov Rescaling Theorem

Proves the Verbitskiĭ–Jevtić–Girela–González–Jevtić rescaling theorem for inner functions in
analytic Besov spaces under standard Lean axioms: for $0 < p, q < \infty$, $1 \le \alpha < t$,
$1 / p - 1 < \alpha$, and any inner function $\Theta$ on $\mathbb{D}$,
$$\Theta \in B_\alpha^{p, q}(\mathbb{D}) \iff \Theta \in B_{\alpha / t}^{p t, q t}(\mathbb{D}).$$

The proof combines:
1. Forward rescaling for bounded holomorphic functions (`BesovRescaleForward`),
2. The continuous radial boundary-defect bound (`BesovRescaleForward`),
3. Supercritical resolution $\alpha p \ge 1$ via finite Blaschke regularity
   (`BesovRescaleForward`, `FiniteBlaschkeRegularity`),
4. Subcritical resolution $\alpha p < 1$ via strong induction on the derivative order $m \ge 1$,
   splitting $\mathbb{D}$ into $\{\|\Theta\| \le 3 / 4\}$ (controlled by the defect integral) and
   $\{\|\Theta\| > 3 / 4\}$ (controlled by Leibniz's rule on $\Theta \cdot \Theta^{-1} = 1$,
   Garnett–Cohn Carleson contour Cauchy bounds for $(\Theta^{-1})^{(j)}$ in `CarlesonContourCauchy`,
   Carleson Cauchy kernel Besov bounds in `CarlesonKernelBesov`, and double Hölder's inequality).

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.ggj_memAnalyticBesovSpace_inner_rescale_iff`

## References

- I. È. Verbitskiĭ, *Inner functions, Besov spaces, and multipliers*, Dokl. Akad. Nauk SSSR 276
  (1984), no. 1, 11–14.
- M. Jevtić, *On the Carleson measure characterization of BMO functions on the unit sphere*,
  Proc. Amer. Math. Soc. 110 (1990), no. 3, 665–672.
- D. Girela, C. González, and M. Jevtić, *Inner functions in Lipschitz, Besov, and Sobolev spaces*,
  Abstr. Appl. Anal. 2011, Art. ID 626254, Lemma 3.4 & Corollary 3.6.
  DOI: `10.1155/2011/626254`.
- J. Mashreghi, *Derivatives of Inner Functions*, Fields Institute Monographs 31, Springer, 2013.
  DOI: `10.1007/978-1-4614-5611-7`.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

private noncomputable abbrev ray (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_ray {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖ray r θ‖ = r := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ray_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ray r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ray hr0]; exact hr1

/-! ### 1. Pointwise Cauchy and Leibniz Bounds -/

/-- Cauchy bound for the `m`-th derivative of an inner function on `𝔻`. -/
private lemma norm_iteratedDeriv_inner_le {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ)
    (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv m Θ z‖ ≤ (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (1 - ‖z‖) ^ (-(m : ℝ)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  let ρ : ℝ := (1 - ‖z‖) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hsub : Metric.closedBall z ρ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - z) z
    dsimp [ρ] at hw; linarith
  have hcauchy := norm_iteratedDeriv_le_of_sphere_bound (n := m) (hΘ.differentiableOn.mono hsub) hρ
    (M := 1) fun w hw ↦ hΘ.norm_le_one (hsub (Metric.sphere_subset_closedBall hw))
  have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hfac] at hcauchy
  calc ‖iteratedDeriv m Θ z‖
      ≤ 1 / ρ ^ m * (Nat.factorial m : ℝ) := hcauchy
    _ = (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (1 - ‖z‖) ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg h1z.le, Real.rpow_natCast]
        dsimp [ρ]; rw [div_pow]; field_simp [h1z.ne']

/-- Leibniz identity on the region `3 / 4 < ‖Θ z‖`: expresses `‖Θ^{(m)}(z)‖` in terms of
products `‖Θ^{(m - j)}(z)‖ * ‖(Θ⁻¹)^{(j)}(z)‖` for `1 ≤ j ≤ m`. -/
private lemma norm_iteratedDeriv_le_leibniz_sum {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ)
    {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hgt : 3 / 4 < ‖Θ z‖) :
    ‖iteratedDeriv m Θ z‖ ≤
      ∑ j ∈ Finset.Icc 1 m,
        (Nat.choose m j : ℝ) * ‖iteratedDeriv (m - j) Θ z‖ *
          ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z‖ := by
  have hΘz_ne : Θ z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcd_Θ : ContDiffAt ℂ m Θ z :=
    (hΘ.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hcd_inv : ContDiffAt ℂ m (fun w ↦ (Θ w)⁻¹) z := hcd_Θ.inv hΘz_ne
  have hev : (fun w ↦ Θ w * (Θ w)⁻¹) =ᶠ[𝓝 z] (fun _ ↦ (1 : ℂ)) := by
    have hcont : ContinuousAt Θ z := hcd_Θ.continuousAt
    filter_upwards [hcont.eventually_ne hΘz_ne] with w hw
    exact mul_inv_cancel₀ hw
  have hzero : iteratedDeriv m (fun w ↦ Θ w * (Θ w)⁻¹) z = 0 := by
    rw [hev.iteratedDeriv_eq m]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm) with ⟨n, rfl⟩
    simp [iteratedDeriv_succ']
  have hleib := iteratedDeriv_fun_mul hcd_Θ hcd_inv
  rw [hzero] at hleib
  -- Reindex `i ↦ m - i` so `j = m - i` ranges over `0..m`.
  have hsum_eq : ∑ i ∈ Finset.range (m + 1),
      (Nat.choose m i : ℂ) * iteratedDeriv i Θ z * iteratedDeriv (m - i) (fun w ↦ (Θ w)⁻¹) z =
      iteratedDeriv m Θ z * (Θ z)⁻¹ +
        ∑ j ∈ Finset.Icc 1 m,
          (Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
            iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      iteratedDeriv_zero, add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]; omega
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.sub_sub_self (le_of_lt hi), Nat.choose_symm (le_of_lt hi)]
  rw [hsum_eq] at hleib
  have hmul : iteratedDeriv m Θ z =
      -(Θ z * ∑ j ∈ Finset.Icc 1 m,
        (Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
          iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z) := by
    have h1 : iteratedDeriv m Θ z * (Θ z)⁻¹ =
        -(∑ j ∈ Finset.Icc 1 m,
          (Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
            iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z) := by
      linear_combination -hleib
    calc iteratedDeriv m Θ z
        = Θ z * (iteratedDeriv m Θ z * (Θ z)⁻¹) := by field_simp [hΘz_ne]
      _ = -(Θ z * ∑ j ∈ Finset.Icc 1 m,
            (Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
              iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z) := by rw [h1]; ring
  calc ‖iteratedDeriv m Θ z‖
      = ‖Θ z‖ * ‖∑ j ∈ Finset.Icc 1 m,
          (Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
            iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z‖ := by rw [hmul, norm_neg, norm_mul]
    _ ≤ 1 * ‖∑ j ∈ Finset.Icc 1 m,
          (Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
            iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z‖ :=
        mul_le_mul_of_nonneg_right (hΘ.norm_le_one hz) (norm_nonneg _)
    _ = ‖∑ j ∈ Finset.Icc 1 m,
          (Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
            iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z‖ := one_mul _
    _ ≤ ∑ j ∈ Finset.Icc 1 m,
          ‖(Nat.choose m j : ℂ) * iteratedDeriv (m - j) Θ z *
            iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.Icc 1 m,
          (Nat.choose m j : ℝ) * ‖iteratedDeriv (m - j) Θ z‖ *
            ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) z‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]

/-! ### 2. `ENNReal` Sum-Power and Double-Hölder Helpers -/

/-- Power of a finite sum in `ℝ≥0∞`: `(∑ i ∈ s, a i) ^ r ≤ (#s) ^ r * ∑ i ∈ s, (a i) ^ r`. -/
private lemma ennreal_finset_sum_rpow_le_card {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ s, a i) ^ r ≤ ((s.card : ℝ≥0∞) ^ r) * ∑ i ∈ s, (a i) ^ r := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image a hs
    have hsum_le : ∑ i ∈ s, a i ≤ (s.card : ℝ≥0∞) * a i₀ := by
      calc ∑ i ∈ s, a i ≤ ∑ _i ∈ s, a i₀ := Finset.sum_le_sum fun i hi ↦ hmax i hi
        _ = (s.card : ℝ≥0∞) * a i₀ := by simp [nsmul_eq_mul]
    calc (∑ i ∈ s, a i) ^ r
        ≤ ((s.card : ℝ≥0∞) * a i₀) ^ r := ENNReal.rpow_le_rpow hsum_le hr.le
      _ = ((s.card : ℝ≥0∞) ^ r) * (a i₀) ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr.le
      _ ≤ ((s.card : ℝ≥0∞) ^ r) * ∑ i ∈ s, (a i) ^ r :=
          mul_le_mul_right (Finset.single_le_sum (f := fun i ↦ (a i) ^ r) (fun _ _ ↦ bot_le) hi₀) _
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs; simp [hr]

private lemma lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Power of a binary sum in `ℝ≥0∞`: `(x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r)` for `r > 0`. -/
private lemma ennreal_add_rpow_le_two {r : ℝ} (hr : 0 < r) (x y : ℝ≥0∞) :
    (x + y) ^ r ≤ (2 : ℝ≥0∞) ^ r * (x ^ r + y ^ r) := by
  have hmax : x + y ≤ 2 * max x y := by
    rw [two_mul]; exact add_le_add (le_max_left x y) (le_max_right x y)
  calc (x + y) ^ r ≤ (2 * max x y) ^ r := ENNReal.rpow_le_rpow hmax hr.le
    _ = (2 : ℝ≥0∞) ^ r * (max x y) ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr.le
    _ ≤ (2 : ℝ≥0∞) ^ r * (x ^ r + y ^ r) := by
        refine mul_le_mul_right ?_ _
        rcases le_total x y with h | h
        · rw [max_eq_right h]; exact le_add_left le_rfl
        · rw [max_eq_left h]; exact le_add_right le_rfl

/-- Double Hölder bound for a product of two nonnegative functions on `𝔻` with conjugate splitting
`(m / k, m / j)` (`k + j = m`, `1 ≤ k, j`). -/
private lemma besov_product_holder_lt_top
    {A B : ℝ → ℝ → ℝ≥0∞}
    {m k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hkj : k + j = m)
    {p' q' α' : ℝ} (hp' : 0 < p') (hq' : 0 < q')
    (hA_meas : ∀ r, AEMeasurable (A r) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))))
    (hB_meas : ∀ r, AEMeasurable (B r) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))))
    (hA_rad : AEMeasurable
      (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ ((m : ℝ) / (k : ℝ) * p')) ^ (q' / p') *
        ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - (k : ℝ) / (m : ℝ) * α') *
          ((m : ℝ) / (k : ℝ) * q') - 1)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hB_rad : AEMeasurable
      (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ ((m : ℝ) / (j : ℝ) * p')) ^ (q' / p') *
        ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - (j : ℝ) / (m : ℝ) * α') *
          ((m : ℝ) / (j : ℝ) * q') - 1)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hA_lt : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ ((m : ℝ) / (k : ℝ) * p')) ^ (q' / p') *
        ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - (k : ℝ) / (m : ℝ) * α') *
          ((m : ℝ) / (k : ℝ) * q') - 1))) < ⊤)
    (hB_lt : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ ((m : ℝ) / (j : ℝ) * p')) ^ (q' / p') *
        ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - (j : ℝ) / (m : ℝ) * α') *
          ((m : ℝ) / (j : ℝ) * q') - 1))) < ⊤) :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p') ^ (q' / p') *
        ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) < ⊤ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : (m : ℝ) = (k : ℝ) + (j : ℝ) := by exact_mod_cast hkj.symm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let s : ℝ := (m : ℝ) / (k : ℝ)
  let s' : ℝ := (m : ℝ) / (j : ℝ)
  have hs : 1 < s := by dsimp [s]; rw [one_lt_div hk_pos]; linarith
  have hinv_sum : 1 / s + 1 / s' = 1 := by
    dsimp [s, s']; field_simp [hm_pos.ne', hk_pos.ne', hj_pos.ne']; linarith
  have hconj : Real.HolderConjugate s s' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hs, ?_⟩
    simpa [one_div] using hinv_sum
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs'_pos : 0 < s' := zero_lt_one.trans hconj.symm.lt
  have hqp' : 0 < q' / p' := div_pos hq' hp'
  let F : ℝ → ℝ≥0∞ := fun r ↦
    (ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (q' / p') *
      ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - (k : ℝ) / (m : ℝ) * α') * (s * q') - 1))
  let G : ℝ → ℝ≥0∞ := fun r ↦
    (ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (q' / p') *
      ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - (j : ℝ) / (m : ℝ) * α') * (s' * q') - 1))
  have hpt_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p') ^ (q' / p') *
        ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) ≤
      (F r) ^ (1 / s) * (G r) ^ (1 / s') := by
    intro r hr
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    -- Inner Hölder in `θ` with exponents `(s, s')`.
    have htheta : (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p') ≤
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (1 / s) *
          (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (1 / s') := by
      have hmul_eq : (fun θ ↦ (A r θ * B r θ) ^ p') = fun θ ↦ (A r θ) ^ p' * (B r θ) ^ p' :=
        funext fun θ ↦ ENNReal.mul_rpow_of_nonneg _ _ hp'.le
      rw [hmul_eq]
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) hconj
        ((hA_meas r).pow_const p') ((hB_meas r).pow_const p')
      refine hh.trans_eq ?_
      congr 2
      · refine lintegral_congr fun θ ↦ ?_
        rw [← ENNReal.rpow_mul, mul_comm p' s]
      · refine lintegral_congr fun θ ↦ ?_
        rw [← ENNReal.rpow_mul, mul_comm p' s']
    have h2pi_split : ENNReal.ofReal (2 * Real.pi)⁻¹ =
        (ENNReal.ofReal (2 * Real.pi)⁻¹) ^ (1 / s) *
          (ENNReal.ofReal (2 * Real.pi)⁻¹) ^ (1 / s') := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
        hinv_sum, ENNReal.rpow_one]
    have hmean : ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p' ≤
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (1 / s) *
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (1 / s') := by
      calc ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p'
          ≤ ((ENNReal.ofReal (2 * Real.pi)⁻¹) ^ (1 / s) *
                (ENNReal.ofReal (2 * Real.pi)⁻¹) ^ (1 / s')) *
              ((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (1 / s) *
                (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (1 / s')) := by
            rw [← h2pi_split]; exact mul_le_mul_right htheta _
        _ = ((ENNReal.ofReal (2 * Real.pi)⁻¹) ^ (1 / s) *
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (1 / s)) *
            ((ENNReal.ofReal (2 * Real.pi)⁻¹) ^ (1 / s') *
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (1 / s')) := by ring
        _ = (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (1 / s) *
            (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (1 / s') := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hwt_split : ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) =
        (ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - (k : ℝ) / (m : ℝ) * α') * (s * q') - 1))) ^ (1 / s) *
        (ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - (j : ℝ) / (m : ℝ) * α') * (s' * q') - 1))) ^
          (1 / s') := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul h1r.le, ← Real.rpow_mul h1r.le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h1r]
      congr 2
      dsimp [s, s']
      field_simp [hm_pos.ne', hk_pos.ne', hj_pos.ne']
      rw [hm_eq]; ring
    have hmean_qp : (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p') ^ (q' / p') ≤
        ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (q' / p')) ^ (1 / s) *
          ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (q' / p')) ^
              (1 / s') := by
      calc (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p') ^ (q' / p')
          ≤ ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (1 / s) *
              (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (1 / s')) ^
                (q' / p') :=
            ENNReal.rpow_le_rpow hmean hqp'.le
        _ = ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (1 / s)) ^ (q' / p') *
            ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (1 / s')) ^
                (q' / p') :=
            ENNReal.mul_rpow_of_nonneg _ _ hqp'.le
        _ = ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (q' / p')) ^ (1 / s) *
            ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (q' / p')) ^
                (1 / s') := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (1 / s), mul_comm (1 / s'),
              ENNReal.rpow_mul, ENNReal.rpow_mul]
    calc (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ * B r θ) ^ p') ^ (q' / p') *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))
        ≤ (((ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (q' / p')) ^ (1 / s) *
            ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (q' / p')) ^ (1 / s')) *
            ((ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - (k : ℝ) / (m : ℝ) * α') * (s * q') - 1))) ^
                (1 / s) *
              (ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - (j : ℝ) / (m : ℝ) * α') * (s' * q') - 1))) ^
                (1 / s')) := by
          rw [← hwt_split]; exact mul_le_mul_left hmean_qp _
      _ = (((ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ (s * p')) ^ (q' / p')) ^ (1 / s) *
            (ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - (k : ℝ) / (m : ℝ) * α') * (s * q') - 1))) ^
              (1 / s)) *
          (((ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ (s' * p')) ^ (q' / p')) ^ (1 / s') *
            (ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - (j : ℝ) / (m : ℝ) * α') * (s' * q') - 1))) ^
              (1 / s')) := by ring
      _ = (F r) ^ (1 / s) * (G r) ^ (1 / s') := by
          dsimp [F, G]
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  -- Outer Hölder in `r ∈ Ioo 0 1` with exponents `(s, s')`.
  have houter := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hconj
    (hA_rad.pow_const (1 / s)) (hB_rad.pow_const (1 / s'))
  have hF_simp : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ((F r) ^ (1 / s)) ^ s =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, F r :=
    lintegral_congr fun r ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
  have hG_simp : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ((G r) ^ (1 / s')) ^ s' =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, G r :=
    lintegral_congr fun r ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hs'_pos.ne', ENNReal.rpow_one]
  rw [hF_simp, hG_simp] at houter
  refine (setLIntegral_mono' measurableSet_Ioo hpt_r).trans_lt ?_
  refine houter.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_lt.ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_lt.ne

/-! ### 3. Measurability Helpers for Besov Integrals -/

private lemma measurable_carlesonKernelSum_ray {ι : Type*} [Countable ι]
    (z : ι → ℂ) (j : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ carlesonKernelSum z j (ray p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ carlesonKernelSum z j (ray p.1 p.2)) =
      fun p : ℝ × ℝ ↦ ⨆ s : Finset ι,
        ∑ n ∈ s, ENNReal.ofReal ((1 - ‖z n‖) / ‖1 - star (z n) * ray p.1 p.2‖ ^ (j + 1)) := by
    funext p
    rw [carlesonKernelSum_def, tsum_eq_iSup_sum]
  rw [heq]
  refine Measurable.iSup fun s ↦ Finset.measurable_sum s fun n _ ↦ ?_
  refine ENNReal.continuous_ofReal.measurable.comp ?_
  exact measurable_const.div (by fun_prop)

private lemma aemeasurable_besov_radial_of_measurable {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (p' q' a : ℝ) :
    AEMeasurable
      (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (g r θ) ^ p') ^ (q' / p') *
        ENNReal.ofReal ((1 - r) ^ a))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have h1 : Measurable fun r : ℝ ↦
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (g r θ) ^ p' :=
    (hg.pow_const p').lintegral_prod_right'
  have h2 : Measurable fun r : ℝ ↦ ENNReal.ofReal ((1 - r) ^ a) :=
    ENNReal.continuous_ofReal.measurable.comp ((measurable_const.sub measurable_id).pow_const a)
  exact (((measurable_const.mul h1).pow_const (q' / p')).mul h2).aemeasurable

private lemma differentiableOn_iteratedDeriv_ball {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k Θ) (Metric.ball (0 : ℂ) 1) := by
  have hcd : ContDiffOn ℂ ⊤ Θ (Metric.ball (0 : ℂ) 1) := hΘ.contDiffOn Metric.isOpen_ball
  have hdw : DifferentiableOn ℂ (iteratedDerivWithin k Θ (Metric.ball (0 : ℂ) 1))
      (Metric.ball (0 : ℂ) 1) :=
    hcd.differentiableOn_iteratedDerivWithin (by simp) Metric.isOpen_ball.uniqueDiffOn
  exact hdw.congr fun z hz ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hz).symm

private lemma measurable_iteratedDeriv_ray_indicator {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    Measurable fun p : ℝ × ℝ ↦
      if p.1 ∈ Set.Ioo (0 : ℝ) 1 then ENNReal.ofReal ‖iteratedDeriv k Θ (ray p.1 p.2)‖ else 0 := by
  have hdiff := differentiableOn_iteratedDeriv_ball hΘ k
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal ‖iteratedDeriv k Θ (ray p.1 p.2)‖)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (continuous_norm.comp_continuousOn ?_)
    exact hdiff.continuousOn.comp
      (((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn)
      fun p hp ↦ ray_mem_ball hp.1.1.le hp.1.2 p.2
  have hmeas_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hp : (fun p : ℝ × ℝ ↦
      if p.1 ∈ Set.Ioo (0 : ℝ) 1 then ENNReal.ofReal ‖iteratedDeriv k Θ (ray p.1 p.2)‖ else 0) =
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)).piecewise
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal ‖iteratedDeriv k Θ (ray p.1 p.2)‖) (fun _ ↦ 0) := by
    funext p; by_cases hp : p.1 ∈ Set.Ioo (0 : ℝ) 1 <;> simp [Set.piecewise, hp]
  rw [hp]
  exact hcont.measurable_piecewise continuousOn_const hmeas_set

/-! ### 4. Subcritical Strong Induction and Main Rescaling Theorem -/

/-- Strong induction on the derivative order `m ≥ 1` in the subcritical regime `α * p < 1`:
using the finite defect integral `D < ⊤` and the finite dyadic shell count sum `S < ⊤` of the
Garnett–Cohn contour midpoints, every iterated-derivative Besov functional
`besovIteratedDerivNormRpow Θ m α' p' q'` with `0 < α' < m`, `1 / p' - 1 < α'`,
`α' * p' = α * p`, and `q' / p' = q / p` is finite. -/
private lemma subcritical_besovIteratedDeriv_lt_top {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ)
    {p q α t : ℝ} (hp : 0 < p) (hq : 0 < q) (hα : 0 < α) (ht : 0 < t)
    (hdef : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ (-α * q - 1))) < ⊤) :
    ∀ m : ℕ, 1 ≤ m →
      ∀ {p' q' α' : ℝ}, 0 < p' → 0 < q' → 0 < α' → α' < (m : ℝ) →
        1 / p' - 1 < α' → α' * p' = α * p → q' / p' = q / p →
        besovIteratedDerivNormRpow Θ m α' p' q' < ⊤ := by
  obtain ⟨_, hball, hlt, hsep, C_carl, hC_carl, hcarl⟩ := fineContourHalf_properties hΘ
  let zMid : FineContourHalfEdge Θ → ℂ := fineContourHalfMidpoint (Θ := Θ)
  have hsum : (∑' k : ℕ,
      (dyadicShellCount zMid k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α * p))) ^ (q / p)) < ⊤ :=
    dyadicShellCount_sum_lt_top_of_defect_lt_top hΘ hsep hlt hp hq hα ht hdef
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm p' q' α' hp' hq' hα' hα'm hα'p' hmul_eq hdiv_eq
    have hqp' : 0 < q' / p' := div_pos hq' hp'
    have hα'q' : α' * q' = α * q := by
      have h1 : q' = (q / p) * p' := (div_eq_iff hp'.ne').mp hdiv_eq
      rw [h1]; calc α' * ((q / p) * p') = (α' * p') * (q / p) := by ring
        _ = (α * p) * (q / p) := by rw [hmul_eq]
        _ = α * q := by field_simp [hp.ne']
    -- Region A bound (`‖Θ (ray r θ)‖ ≤ 3 / 4`): bounded directly by the defect integral `hdef`.
    let C_cauchy : ℝ := (Nat.factorial m : ℝ) * (2 : ℝ) ^ m
    have hCc_pos : 0 < C_cauchy := by dsimp [C_cauchy]; positivity
    let fA : ℝ → ℝ → ℝ≥0∞ := fun r θ ↦
      if ‖Θ (ray r θ)‖ ≤ 3 / 4 then ENNReal.ofReal (‖iteratedDeriv m Θ (ray r θ)‖ ^ p') else 0
    let fB : ℝ → ℝ → ℝ≥0∞ := fun r θ ↦
      if 3 / 4 < ‖Θ (ray r θ)‖ then ENNReal.ofReal (‖iteratedDeriv m Θ (ray r θ)‖ ^ p') else 0
    have hsplit_pt : ∀ (r θ : ℝ),
        ENNReal.ofReal (‖iteratedDeriv m Θ (ray r θ)‖ ^ p') = fA r θ + fB r θ := fun r θ ↦ by
      dsimp [fA, fB]
      by_cases hle : ‖Θ (ray r θ)‖ ≤ 3 / 4
      · simp [hle, not_lt.mpr hle]
      · have hgt : 3 / 4 < ‖Θ (ray r θ)‖ := not_le.mp hle
        simp [hle, hgt]
    have hA_meas : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        AEMeasurable (fA r) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := fun r hr ↦ by
      have hset : MeasurableSet {θ : ℝ | ‖Θ (ray r θ)‖ ≤ 3 / 4} := by
        have hcont : Continuous (fun θ : ℝ ↦ ‖Θ (ray r θ)‖) :=
          continuous_norm.comp <| hΘ.differentiableOn.continuousOn.comp_continuous (by fun_prop)
            fun θ ↦ ray_mem_ball hr.1.le hr.2 θ
        exact measurableSet_le hcont.measurable measurable_const
      have hcont_m : Continuous (fun θ : ℝ ↦
          ENNReal.ofReal (‖iteratedDeriv m Θ (ray r θ)‖ ^ p')) := by
        have hdiff_m := differentiableOn_iteratedDeriv_ball hΘ.differentiableOn m
        exact ENNReal.continuous_ofReal.comp <|
          (continuous_norm.comp <| hdiff_m.continuousOn.comp_continuous (by fun_prop)
            fun θ ↦ ray_mem_ball hr.1.le hr.2 θ).rpow_const fun _ ↦ Or.inr hp'.le
      exact (Measurable.ite hset hcont_m.measurable measurable_const).aemeasurable
    have hB_meas : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        AEMeasurable (fB r) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := fun r hr ↦ by
      have hset : MeasurableSet {θ : ℝ | 3 / 4 < ‖Θ (ray r θ)‖} := by
        have hcont : Continuous (fun θ : ℝ ↦ ‖Θ (ray r θ)‖) :=
          continuous_norm.comp <| hΘ.differentiableOn.continuousOn.comp_continuous (by fun_prop)
            fun θ ↦ ray_mem_ball hr.1.le hr.2 θ
        exact measurableSet_lt measurable_const hcont.measurable
      have hcont_m : Continuous (fun θ : ℝ ↦
          ENNReal.ofReal (‖iteratedDeriv m Θ (ray r θ)‖ ^ p')) := by
        have hdiff_m := differentiableOn_iteratedDeriv_ball hΘ.differentiableOn m
        exact ENNReal.continuous_ofReal.comp <|
          (continuous_norm.comp <| hdiff_m.continuousOn.comp_continuous (by fun_prop)
            fun θ ↦ ray_mem_ball hr.1.le hr.2 θ).rpow_const fun _ ↦ Or.inr hp'.le
      exact (Measurable.ite hset hcont_m.measurable measurable_const).aemeasurable
    -- Step A: Region A integral is finite via `hdef`.
    have hRegionA : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) ^ (q' / p') *
          ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) < ⊤ := by
      let C_A : ℝ := ((2 * Real.pi)⁻¹ * C_cauchy ^ p' * (4 : ℝ) ^ (p * t)) ^ (q' / p')
      have hCA_pos : 0 < C_A := by dsimp [C_A]; positivity
      have hle_A : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) ^ (q' / p') *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) ≤
          ENNReal.ofReal C_A *
            ∫⁻ r in Set.Ioo (0 : ℝ) 1,
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
                ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        have h1r : 0 < 1 - r := sub_pos.mpr hr.2
        have hpt_θ : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
            fA r θ ≤ ENNReal.ofReal (C_cauchy ^ p' * (4 : ℝ) ^ (p * t) *
              (1 - r) ^ (-(m : ℝ) * p')) *
              ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) := fun θ _ ↦ by
          dsimp [fA]; split_ifs with hle
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hcauchy : ‖iteratedDeriv m Θ (ray r θ)‖ ≤ C_cauchy * (1 - r) ^ (-(m : ℝ)) := by
              have h1 := norm_iteratedDeriv_inner_le hΘ m (ray_mem_ball hr.1.le hr.2 θ)
              rwa [norm_ray hr.1.le] at h1
            have hrpow : ‖iteratedDeriv m Θ (ray r θ)‖ ^ p' ≤
                C_cauchy ^ p' * (1 - r) ^ (-(m : ℝ) * p') := by
              calc ‖iteratedDeriv m Θ (ray r θ)‖ ^ p'
                  ≤ (C_cauchy * (1 - r) ^ (-(m : ℝ))) ^ p' :=
                    Real.rpow_le_rpow (norm_nonneg _) hcauchy hp'.le
                _ = C_cauchy ^ p' * (1 - r) ^ (-(m : ℝ) * p') := by
                    rw [Real.mul_rpow hCc_pos.le (Real.rpow_nonneg h1r.le _),
                      ← Real.rpow_mul h1r.le]
            have hdef_ge : (1 : ℝ) ≤ (4 : ℝ) ^ (p * t) * (1 - ‖Θ (ray r θ)‖) ^ (p * t) := by
              have h4 : (1 / 4 : ℝ) ≤ 1 - ‖Θ (ray r θ)‖ := by linarith
              calc (1 : ℝ) = (4 * (1 / 4 : ℝ)) ^ (p * t) := by norm_num
                _ = (4 : ℝ) ^ (p * t) * (1 / 4 : ℝ) ^ (p * t) :=
                    Real.mul_rpow (by norm_num) (by norm_num)
                _ ≤ (4 : ℝ) ^ (p * t) * (1 - ‖Θ (ray r θ)‖) ^ (p * t) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (by norm_num) h4 (by positivity)) (by positivity)
            calc ‖iteratedDeriv m Θ (ray r θ)‖ ^ p'
                = ‖iteratedDeriv m Θ (ray r θ)‖ ^ p' * 1 := (mul_one _).symm
              _ ≤ (C_cauchy ^ p' * (1 - r) ^ (-(m : ℝ) * p')) *
                    ((4 : ℝ) ^ (p * t) * (1 - ‖Θ (ray r θ)‖) ^ (p * t)) :=
                  mul_le_mul hrpow hdef_ge zero_le_one (by positivity)
              _ = C_cauchy ^ p' * (4 : ℝ) ^ (p * t) * (1 - r) ^ (-(m : ℝ) * p') *
                    (1 - ‖Θ (ray r θ)‖) ^ (p * t) := by ring
          · exact bot_le
        have hint_θ : ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ ≤
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * C_cauchy ^ p' * (4 : ℝ) ^ (p * t) *
              (1 - r) ^ (-(m : ℝ) * p')) *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t)) := by
          have h1 := setLIntegral_mono' (μ := volume) measurableSet_Ioc hpt_θ
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
          refine (mul_le_mul_right h1 _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        have hrpow_r : (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) ^ (q' / p') ≤
            ENNReal.ofReal C_A * ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * q')) *
              (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q' / p') := by
          refine (ENNReal.rpow_le_rpow hint_θ hqp'.le).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqp'.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp'.le,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg h1r.le _),
            ← Real.rpow_mul h1r.le,
            show -(m : ℝ) * p' * (q' / p') = -(m : ℝ) * q' by field_simp [hp'.ne'],
            ENNReal.ofReal_mul (by positivity)]
        have hwt_eq : ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * q')) *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) =
            ENNReal.ofReal ((1 - r) ^ (-α * q - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h1r]
          congr 2; linarith [hα'q']
        calc (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) ^ (q' / p') *
                ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))
            ≤ (ENNReal.ofReal C_A * ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * q')) *
                (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                  ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q' / p')) *
                ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) :=
              mul_le_mul_left hrpow_r _
          _ = ENNReal.ofReal C_A *
                ((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                    ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
                  (ENNReal.ofReal ((1 - r) ^ (-(m : ℝ) * q')) *
                    ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)))) := by
              rw [hdiv_eq]; ring
          _ = ENNReal.ofReal C_A *
                ((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                    ENNReal.ofReal ((1 - ‖Θ (ray r θ)‖) ^ (p * t))) ^ (q / p) *
                  ENNReal.ofReal ((1 - r) ^ (-α * q - 1))) := by rw [hwt_eq]
      exact hle_A.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdef)
    -- Step B: Region B integral is finite via Leibniz rule + Carleson contour + strong IH.
    have hterm_B_lt : ∀ j ∈ Finset.Icc 1 m,
        ∃ C_j > (0 : ℝ),
          (∀ (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → ∀ θ : ℝ, 3 / 4 < ‖Θ (ray r θ)‖ →
            ENNReal.ofReal ((Nat.choose m j : ℝ) * ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
              ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) (ray r θ)‖) ≤
            ENNReal.ofReal C_j *
              (if j = m then carlesonKernelSum zMid m (ray r θ)
               else ENNReal.ofReal ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                 carlesonKernelSum zMid j (ray r θ))) ∧
          (∫⁻ r in Set.Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                (if j = m then carlesonKernelSum zMid m (ray r θ)
                 else ENNReal.ofReal ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                   carlesonKernelSum zMid j (ray r θ)) ^ p') ^ (q' / p') *
              ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) < ⊤ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨K_j, hK_j, hkern_j⟩ := norm_iteratedDeriv_inv_inner_le_carlesonKernel hΘ hj.1
      let C_j : ℝ := max 1 ((Nat.choose m j : ℝ) * K_j)
      have hCj_pos : 0 < C_j := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hCj_ge : (Nat.choose m j : ℝ) * K_j ≤ C_j := le_max_right _ _
      refine ⟨C_j, hCj_pos, ?_, ?_⟩
      · intro r hr θ hgt
        have hmem := ray_mem_ball hr.1.le hr.2 θ
        have hinv_le : ENNReal.ofReal ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) (ray r θ)‖ ≤
            ENNReal.ofReal K_j * carlesonKernelSum zMid j (ray r θ) := by
          have hreal := hkern_j (ray r θ) hmem hgt
          have htsum_le : ENNReal.ofReal (∑' e : FineContourHalfEdge Θ,
              (1 - ‖zMid e‖) / ‖1 - star (zMid e) * ray r θ‖ ^ (j + 1)) ≤
              carlesonKernelSum zMid j (ray r θ) := by
            rw [carlesonKernelSum_def]
            by_cases hsum_e : Summable fun e : FineContourHalfEdge Θ ↦
                (1 - ‖zMid e‖) / ‖1 - star (zMid e) * ray r θ‖ ^ (j + 1)
            · rw [ENNReal.ofReal_tsum_of_nonneg (fun e ↦ ?_) hsum_e]
              exact div_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp (hball e)).le) (by positivity)
            · rw [tsum_eq_zero_of_not_summable hsum_e, ENNReal.ofReal_zero]; exact bot_le
          calc ENNReal.ofReal ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) (ray r θ)‖
              ≤ ENNReal.ofReal (K_j * ∑' e : FineContourHalfEdge Θ,
                  (1 - ‖zMid e‖) / ‖1 - star (zMid e) * ray r θ‖ ^ (j + 1)) :=
                ENNReal.ofReal_le_ofReal hreal
            _ = ENNReal.ofReal K_j * ENNReal.ofReal (∑' e : FineContourHalfEdge Θ,
                  (1 - ‖zMid e‖) / ‖1 - star (zMid e) * ray r θ‖ ^ (j + 1)) :=
                ENNReal.ofReal_mul hK_j.le
            _ ≤ ENNReal.ofReal K_j * carlesonKernelSum zMid j (ray r θ) :=
                mul_le_mul_right htsum_le _
        rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        split_ifs with hjm
        · subst hjm
          rw [Nat.sub_self, iteratedDeriv_zero]
          have hΘ1 : ENNReal.ofReal ‖Θ (ray r θ)‖ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hΘ.norm_le_one hmem)
          calc ENNReal.ofReal (Nat.choose j j : ℝ) * ENNReal.ofReal ‖Θ (ray r θ)‖ *
                  ENNReal.ofReal ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) (ray r θ)‖
              ≤ ENNReal.ofReal (Nat.choose j j : ℝ) * 1 *
                  (ENNReal.ofReal K_j * carlesonKernelSum zMid j (ray r θ)) :=
                mul_le_mul' (mul_le_mul_right hΘ1 _) hinv_le
            _ = ENNReal.ofReal ((Nat.choose j j : ℝ) * K_j) *
                  carlesonKernelSum zMid j (ray r θ) := by
                rw [mul_one, ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ ≤ ENNReal.ofReal C_j * carlesonKernelSum zMid j (ray r θ) :=
                mul_le_mul_left (ENNReal.ofReal_le_ofReal hCj_ge) _
        · calc ENNReal.ofReal (Nat.choose m j : ℝ) *
                  ENNReal.ofReal ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                  ENNReal.ofReal ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) (ray r θ)‖
              ≤ ENNReal.ofReal (Nat.choose m j : ℝ) *
                  ENNReal.ofReal ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                  (ENNReal.ofReal K_j * carlesonKernelSum zMid j (ray r θ)) :=
                mul_le_mul_right hinv_le _
            _ = ENNReal.ofReal ((Nat.choose m j : ℝ) * K_j) *
                  (ENNReal.ofReal ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                    carlesonKernelSum zMid j (ray r θ)) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; ring
            _ ≤ ENNReal.ofReal C_j *
                  (ENNReal.ofReal ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                    carlesonKernelSum zMid j (ray r θ)) :=
                mul_le_mul_left (ENNReal.ofReal_le_ofReal hCj_ge) _
      · by_cases hjm : j = m
        · subst hjm
          simp only [↓reduceIte]
          have hsum' : (∑' k : ℕ,
              (dyadicShellCount zMid k * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (1 - α' * p'))) ^
                (q' / p')) < ⊤ := by
            rwa [hmul_eq, hdiv_eq]
          exact carlesonKernelSum_besov_lt_top hC_carl hcarl hm hp' hq' hα' hα'm hα'p' hsum'
        · simp only [hjm, ↓reduceIte]
          let k : ℕ := m - j
          have hk1 : 1 ≤ k := by dsimp [k]; omega
          have hkm : k < m := by dsimp [k]; omega
          have hkj : k + j = m := by dsimp [k]; omega
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          let α₁ : ℝ := (k : ℝ) / (m : ℝ) * α'
          let p₁ : ℝ := (m : ℝ) / (k : ℝ) * p'
          let q₁ : ℝ := (m : ℝ) / (k : ℝ) * q'
          let α₂ : ℝ := (j : ℝ) / (m : ℝ) * α'
          let p₂ : ℝ := (m : ℝ) / (j : ℝ) * p'
          let q₂ : ℝ := (m : ℝ) / (j : ℝ) * q'
          have hp₁ : 0 < p₁ := by dsimp [p₁]; positivity
          have hq₁ : 0 < q₁ := by dsimp [q₁]; positivity
          have hα₁ : 0 < α₁ := by dsimp [α₁]; positivity
          have hα₁k : α₁ < (k : ℝ) := by
            dsimp [α₁]
            calc (k : ℝ) / (m : ℝ) * α' < (k : ℝ) / (m : ℝ) * (m : ℝ) :=
                  mul_lt_mul_of_pos_left hα'm (div_pos hk_pos hm_pos)
              _ = (k : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
          have hα₁p₁ : 1 / p₁ - 1 < α₁ := by
            have hkm_lt : (k : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hkm)
            have h1p₁ : 1 / p₁ = (k : ℝ) / (m : ℝ) * (1 / p') := by
              dsimp [p₁]; field_simp [hm_pos.ne', hk_pos.ne', hp'.ne']
            rw [h1p₁]
            have hmul : (k : ℝ) / (m : ℝ) * (1 / p') < (k : ℝ) / (m : ℝ) * (α' + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hk_pos hm_pos)
            dsimp [α₁]; linarith
          have hmul₁ : α₁ * p₁ = α * p := by
            dsimp [α₁, p₁]; rw [← hmul_eq]; field_simp [hm_pos.ne', hk_pos.ne']
          have hdiv₁ : q₁ / p₁ = q / p := by
            dsimp [q₁, p₁]; rw [← hdiv_eq]; field_simp [hm_pos.ne', hk_pos.ne', hp'.ne']
          have hp₂ : 0 < p₂ := by dsimp [p₂]; positivity
          have hq₂ : 0 < q₂ := by dsimp [q₂]; positivity
          have hα₂ : 0 < α₂ := by dsimp [α₂]; positivity
          have hα₂j : α₂ < (j : ℝ) := by
            dsimp [α₂]
            calc (j : ℝ) / (m : ℝ) * α' < (j : ℝ) / (m : ℝ) * (m : ℝ) :=
                  mul_lt_mul_of_pos_left hα'm (div_pos hj_pos hm_pos)
              _ = (j : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
          have hjm_lt : j < m := by omega
          have hα₂p₂ : 1 / p₂ - 1 < α₂ := by
            have hjm_div : (j : ℝ) / (m : ℝ) < 1 :=
              (div_lt_one hm_pos).mpr (by exact_mod_cast hjm_lt)
            have h1p₂ : 1 / p₂ = (j : ℝ) / (m : ℝ) * (1 / p') := by
              dsimp [p₂]; field_simp [hm_pos.ne', hj_pos.ne', hp'.ne']
            rw [h1p₂]
            have hmul : (j : ℝ) / (m : ℝ) * (1 / p') < (j : ℝ) / (m : ℝ) * (α' + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hj_pos hm_pos)
            dsimp [α₂]; linarith
          have hmul₂ : α₂ * p₂ = α * p := by
            dsimp [α₂, p₂]; rw [← hmul_eq]; field_simp [hm_pos.ne', hj_pos.ne']
          have hdiv₂ : q₂ / p₂ = q / p := by
            dsimp [q₂, p₂]; rw [← hdiv_eq]; field_simp [hm_pos.ne', hj_pos.ne', hp'.ne']
          -- Strong IH gives finiteness for `Θ^{(k)}` at `(α₁, p₁, q₁)`.
          have hIH_k : besovIteratedDerivNormRpow Θ k α₁ p₁ q₁ < ⊤ :=
            ih k hkm hk1 hp₁ hq₁ hα₁ hα₁k hα₁p₁ hmul₁ hdiv₁
          -- `carlesonKernelSum_besov_lt_top` gives finiteness for `carlesonKernelSum zMid j`.
          have hKern_j : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
              (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                  (carlesonKernelSum zMid j (ray r θ)) ^ p₂) ^ (q₂ / p₂) *
                ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - α₂) * q₂ - 1))) < ⊤ := by
            have hsum₂ : (∑' n : ℕ,
                (dyadicShellCount zMid n * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (1 - α₂ * p₂))) ^
                  (q₂ / p₂)) < ⊤ := by rwa [hmul₂, hdiv₂]
            exact carlesonKernelSum_besov_lt_top hC_carl hcarl hj.1 hp₂ hq₂ hα₂ hα₂j hα₂p₂ hsum₂
          -- Assemble via `besov_product_holder_lt_top`.
          let A : ℝ → ℝ → ℝ≥0∞ := fun r θ ↦
            if r ∈ Set.Ioo (0 : ℝ) 1 then ENNReal.ofReal ‖iteratedDeriv k Θ (ray r θ)‖ else 0
          let B : ℝ → ℝ → ℝ≥0∞ := fun r θ ↦ carlesonKernelSum zMid j (ray r θ)
          have hA_un : Measurable (Function.uncurry A) :=
            measurable_iteratedDeriv_ray_indicator hΘ.differentiableOn k
          have hB_un : Measurable (Function.uncurry B) :=
            measurable_carlesonKernelSum_ray zMid j
          have hA_lt : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
              (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ p₁) ^ (q' / p') *
                ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - α₁) * q₁ - 1))) < ⊤ := by
            have heq : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
                (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                  ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (A r θ) ^ p₁) ^ (q' / p') *
                  ENNReal.ofReal ((1 - r) ^ (((k : ℝ) - α₁) * q₁ - 1))) =
                besovIteratedDerivNormRpow Θ k α₁ p₁ q₁ := by
              rw [besovIteratedDerivNormRpow_def]
              refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
              have hq1p1 : q₁ / p₁ = q' / p' := by rw [hdiv₁, hdiv_eq]
              rw [hq1p1, Complex.diskCircleMeanRpow_def]
              congr 3
              refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
              simp only [A, hr, ↓reduceIte, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₁.le]
            rw [heq]; exact hIH_k
          have hB_lt : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
              (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (B r θ) ^ p₂) ^ (q' / p') *
                ENNReal.ofReal ((1 - r) ^ (((j : ℝ) - α₂) * q₂ - 1))) < ⊤ := by
            have hq2p2 : q₂ / p₂ = q' / p' := by rw [hdiv₂, hdiv_eq]
            rwa [hq2p2] at hKern_j
          have hprod := besov_product_holder_lt_top
            (A := A) (B := B) hk1 hj.1 hkj hp' hq'
            (fun r ↦ (hA_un.comp (measurable_const.prodMk measurable_id)).aemeasurable)
            (fun r ↦ (hB_un.comp (measurable_const.prodMk measurable_id)).aemeasurable)
            (by
              have h1 := aemeasurable_besov_radial_of_measurable hA_un p₁ q₁
                (((k : ℝ) - α₁) * q₁ - 1)
              rwa [show q₁ / p₁ = q' / p' by rw [hdiv₁, hdiv_eq]] at h1)
            (by
              have h1 := aemeasurable_besov_radial_of_measurable hB_un p₂ q₂
                (((j : ℝ) - α₂) * q₂ - 1)
              rwa [show q₂ / p₂ = q' / p' by rw [hdiv₂, hdiv_eq]] at h1)
            hA_lt hB_lt
          refine (le_of_eq ?_).trans_lt hprod
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          congr 3
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          simp only [A, B, hr, ↓reduceIte, k]
    -- Combine the `m` Leibniz terms on Region B.
    choose C_j hCj_pos hCj_pt hCj_lt using fun (j : Finset.Icc 1 m) ↦ hterm_B_lt j.1 j.2
    let C_max : ℝ := Finset.univ.sup' ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩, Finset.mem_univ _⟩
      fun j : Finset.Icc 1 m ↦ C_j j
    have hCmax_pos : 0 < C_max :=
      lt_of_lt_of_le (hCj_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩)
        (Finset.le_sup' (fun j : Finset.Icc 1 m ↦ C_j j) (Finset.mem_univ _))
    let G_j : Finset.Icc 1 m → ℝ → ℝ → ℝ≥0∞ := fun j r θ ↦
      if j.1 = m then carlesonKernelSum zMid m (ray r θ)
      else ENNReal.ofReal ‖iteratedDeriv (m - j.1) Θ (ray r θ)‖ *
        carlesonKernelSum zMid j.1 (ray r θ)
    have hRegionB : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fB r θ) ^ (q' / p') *
          ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) < ⊤ := by
      let s : Finset (Finset.Icc 1 m) := Finset.univ
      have hcard_pos : (0 : ℝ≥0∞) < (s.card : ℝ≥0∞) := by
        have hne : s.Nonempty := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩, Finset.mem_univ _⟩
        exact Nat.cast_pos.mpr hne.card_pos
      have hpt_B : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
          fB r θ ≤ ((s.card : ℝ≥0∞) ^ p' * ENNReal.ofReal (C_max ^ p')) *
            ∑ j ∈ s, (G_j j r θ) ^ p' := by
        intro r hr θ
        dsimp [fB]; split_ifs with hgt
        · have hleib := norm_iteratedDeriv_le_leibniz_sum hΘ hm (ray_mem_ball hr.1.le hr.2 θ) hgt
          have h1 : ENNReal.ofReal ‖iteratedDeriv m Θ (ray r θ)‖ ≤
              ∑ j ∈ s, ENNReal.ofReal C_max * G_j j r θ := by
            calc ENNReal.ofReal ‖iteratedDeriv m Θ (ray r θ)‖
                ≤ ENNReal.ofReal (∑ j ∈ Finset.Icc 1 m,
                    (Nat.choose m j : ℝ) * ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                      ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) (ray r θ)‖) :=
                  ENNReal.ofReal_le_ofReal hleib
              _ = ∑ j ∈ Finset.Icc 1 m,
                    ENNReal.ofReal ((Nat.choose m j : ℝ) * ‖iteratedDeriv (m - j) Θ (ray r θ)‖ *
                      ‖iteratedDeriv j (fun w ↦ (Θ w)⁻¹) (ray r θ)‖) :=
                  ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
              _ = ∑ j ∈ s,
                    ENNReal.ofReal ((Nat.choose m j.1 : ℝ) *
                      ‖iteratedDeriv (m - j.1) Θ (ray r θ)‖ *
                      ‖iteratedDeriv j.1 (fun w ↦ (Θ w)⁻¹) (ray r θ)‖) :=
                  (Finset.sum_attach (Finset.Icc 1 m) _).symm
              _ ≤ ∑ j ∈ s, ENNReal.ofReal C_max * G_j j r θ := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  refine (hCj_pt j r hr θ hgt).trans (mul_le_mul_left ?_ _)
                  exact ENNReal.ofReal_le_ofReal
                    (Finset.le_sup' (fun i : Finset.Icc 1 m ↦ C_j i) (Finset.mem_univ j))
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le]
          calc (ENNReal.ofReal ‖iteratedDeriv m Θ (ray r θ)‖) ^ p'
              ≤ (∑ j ∈ s, ENNReal.ofReal C_max * G_j j r θ) ^ p' :=
                ENNReal.rpow_le_rpow h1 hp'.le
            _ ≤ ((s.card : ℝ≥0∞) ^ p') * ∑ j ∈ s, (ENNReal.ofReal C_max * G_j j r θ) ^ p' :=
                ennreal_finset_sum_rpow_le_card s _ hp'
            _ = ((s.card : ℝ≥0∞) ^ p' * ENNReal.ofReal (C_max ^ p')) *
                  ∑ j ∈ s, (G_j j r θ) ^ p' := by
                rw [mul_assoc]; congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
                  ENNReal.ofReal_rpow_of_nonneg hCmax_pos.le hp'.le]
        · exact bot_le
      have hG_meas : ∀ j ∈ s, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          AEMeasurable (fun θ ↦ (G_j j r θ) ^ p')
            (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := fun j _ r hr ↦ by
        dsimp [G_j]; split_ifs with hjm
        · exact (((measurable_carlesonKernelSum_ray zMid m).comp
            (measurable_const.prodMk measurable_id)).pow_const p').aemeasurable
        · have h1 := (measurable_iteratedDeriv_ray_indicator hΘ.differentiableOn (m - j.1)).comp
            (measurable_const (a := r).prodMk measurable_id)
          have h2 := (measurable_carlesonKernelSum_ray zMid j.1).comp
            (measurable_const (a := r).prodMk measurable_id)
          have heq : (fun θ : ℝ ↦ (ENNReal.ofReal ‖iteratedDeriv (m - j.1) Θ (ray r θ)‖ *
              carlesonKernelSum zMid j.1 (ray r θ)) ^ p') =
              fun θ : ℝ ↦ ((if r ∈ Set.Ioo (0 : ℝ) 1 then
                ENNReal.ofReal ‖iteratedDeriv (m - j.1) Θ (ray r θ)‖ else 0) *
                carlesonKernelSum zMid j.1 (ray r θ)) ^ p' := by
            funext θ; simp [hr]
          rw [heq]; exact ((h1.mul h2).pow_const p').aemeasurable
      let K_const : ℝ≥0∞ :=
        ((s.card : ℝ≥0∞) ^ p' * ENNReal.ofReal (C_max ^ p')) ^ (q' / p') *
          (s.card : ℝ≥0∞) ^ (q' / p')
      have hK_ne_top : K_const ≠ ⊤ := by
        dsimp [K_const]
        refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hqp'.le ?_)
          (ENNReal.rpow_ne_top_of_nonneg hqp'.le (ENNReal.natCast_ne_top _))
        exact ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hp'.le (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
      have hrad_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fB r θ) ^ (q' / p') *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) ≤
          K_const * ∑ j ∈ s,
            (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p') ^ (q' / p') *
              ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) := by
        intro r hr
        have hint_B : ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fB r θ ≤
            ((s.card : ℝ≥0∞) ^ p' * ENNReal.ofReal (C_max ^ p')) *
              ∑ j ∈ s, ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p' := by
          have h1 := setLIntegral_mono' (μ := volume) (s := Set.Ioc (0 : ℝ) (2 * Real.pi))
            measurableSet_Ioc fun θ _ ↦ hpt_B r hr θ
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg hp'.le (ENNReal.natCast_ne_top _))
              ENNReal.ofReal_ne_top),
            lintegral_finset_sum_ae _ fun j hj ↦ hG_meas j hj r hr] at h1
          refine (mul_le_mul_right h1 _).trans_eq ?_
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (2 * Real.pi)⁻¹), mul_assoc, Finset.mul_sum]
        have hrpow := (ENNReal.rpow_le_rpow hint_B hqp'.le).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ hqp'.le)
        have hsum_rpow := ennreal_finset_sum_rpow_le_card s
          (fun j ↦ ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p') hqp'
        calc (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fB r θ) ^ (q' / p') *
                ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))
            ≤ (((s.card : ℝ≥0∞) ^ p' * ENNReal.ofReal (C_max ^ p')) ^ (q' / p') *
                ((s.card : ℝ≥0∞) ^ (q' / p') *
                  ∑ j ∈ s, (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p') ^ (q' / p'))) *
                ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) :=
              mul_le_mul_left (hrpow.trans (mul_le_mul_right hsum_rpow _)) _
          _ = K_const * ∑ j ∈ s,
                (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                  ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p') ^ (q' / p') *
                  ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) := by
              dsimp [K_const]
              rw [mul_assoc _ ((s.card : ℝ≥0∞) ^ (q' / p') * _), mul_assoc, Finset.sum_mul,
                ← mul_assoc]
      have hG_rad_meas : ∀ j ∈ s, AEMeasurable
          (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p') ^ (q' / p') *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)))
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun j _ ↦ by
        by_cases hjm : j.1 = m
        · have heq : (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p') ^ (q' / p') *
              ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) =
              fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                  (carlesonKernelSum zMid m (ray r θ)) ^ p') ^ (q' / p') *
                ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) := by
            funext r; simp [G_j, hjm]
          rw [heq]
          exact aemeasurable_besov_radial_of_measurable
            (g := fun r θ ↦ carlesonKernelSum zMid m (ray r θ))
            (measurable_carlesonKernelSum_ray zMid m) p' q' (((m : ℝ) - α') * q' - 1)
        · have heq : (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ((if r ∈ Set.Ioo (0 : ℝ) 1 then
                    ENNReal.ofReal ‖iteratedDeriv (m - j.1) Θ (ray r θ)‖ else 0) *
                  carlesonKernelSum zMid j.1 (ray r θ)) ^ p') ^ (q' / p') *
              ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) =ᵐ[volume.restrict
                (Set.Ioo (0 : ℝ) 1)]
              fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (G_j j r θ) ^ p') ^ (q' / p') *
                ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            simp only [G_j, hjm, ↓reduceIte, hr]
          exact (aemeasurable_besov_radial_of_measurable
            (g := fun r θ ↦ (if r ∈ Set.Ioo (0 : ℝ) 1 then
                ENNReal.ofReal ‖iteratedDeriv (m - j.1) Θ (ray r θ)‖ else 0) *
              carlesonKernelSum zMid j.1 (ray r θ))
            ((measurable_iteratedDeriv_ray_indicator hΘ.differentiableOn (m - j.1)).mul
              (measurable_carlesonKernelSum_ray zMid j.1)) p' q'
            (((m : ℝ) - α') * q' - 1)).congr heq
      refine (setLIntegral_mono' measurableSet_Ioo hrad_le).trans_lt ?_
      rw [lintegral_const_mul' _ _ hK_ne_top, lintegral_finset_sum_ae _ hG_rad_meas]
      refine ENNReal.mul_lt_top hK_ne_top.lt_top (ENNReal.sum_lt_top.mpr fun j _ ↦ hCj_lt j)
    -- Step C: Combine Region A and Region B.
    rw [besovIteratedDerivNormRpow_def]
    have hcomb : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (Complex.diskCircleMeanRpow p' r (iteratedDeriv m Θ)) ^ (q' / p') *
          ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) ≤
        (2 : ℝ≥0∞) ^ (q' / p') *
          ((ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) ^ (q' / p') *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) +
          (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fB r θ) ^ (q' / p') *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) := by
      intro r hr
      have hmean_split : Complex.diskCircleMeanRpow p' r (iteratedDeriv m Θ) =
          (ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) +
          (ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fB r θ) := by
        rw [Complex.diskCircleMeanRpow_def, ← mul_add]
        congr 1
        rw [← lintegral_add_left' (hA_meas r hr)]
        exact setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hsplit_pt r θ
      rw [hmean_split]
      have hadd := ennreal_add_rpow_le_two hqp'
        (ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ)
        (ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fB r θ)
      refine (mul_le_mul_left hadd _).trans_eq ?_
      ring
    have h2_ne_top : (2 : ℝ≥0∞) ^ (q' / p') ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hqp'.le ENNReal.ofNat_ne_top
    refine (setLIntegral_mono' measurableSet_Ioo hcomb).trans_lt ?_
    rw [lintegral_const_mul' _ _ h2_ne_top]
    have hA_rad_meas : AEMeasurable
        (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) ^ (q' / p') *
          ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      let fA' : ℝ → ℝ → ℝ≥0∞ := fun r θ ↦
        if r ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖Θ (ray r θ)‖ ≤ 3 / 4 then
          ENNReal.ofReal (‖iteratedDeriv m Θ (ray r θ)‖ ^ p') else 0
      have hmeas_un : Measurable (Function.uncurry fA') := by
        have hΘ_ind := measurable_iteratedDeriv_ray_indicator hΘ.differentiableOn 0
        have hΘm_ind := measurable_iteratedDeriv_ray_indicator hΘ.differentiableOn m
        have hset : MeasurableSet
            {x : ℝ × ℝ | x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖Θ (ray x.1 x.2)‖ ≤ 3 / 4} := by
          have heq : {x : ℝ × ℝ | x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖Θ (ray x.1 x.2)‖ ≤ 3 / 4} =
              (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) ∩
                {x : ℝ × ℝ | (if x.1 ∈ Set.Ioo (0 : ℝ) 1 then
                  ENNReal.ofReal ‖iteratedDeriv 0 Θ (ray x.1 x.2)‖ else 0) ≤
                  ENNReal.ofReal (3 / 4)} := by
            ext ⟨r, θ⟩; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
              and_true, iteratedDeriv_zero]
            by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
            · simp only [hr, true_and, ↓reduceIte,
                ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3 / 4)]
            · simp only [hr, false_and, ↓reduceIte]
          rw [heq]
          exact (measurableSet_Ioo.prod MeasurableSet.univ).inter
            (measurableSet_le hΘ_ind measurable_const)
        have hfn : Function.uncurry fA' = fun x : ℝ × ℝ ↦
            if x ∈ {x : ℝ × ℝ | x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖Θ (ray x.1 x.2)‖ ≤ 3 / 4} then
              (if x.1 ∈ Set.Ioo (0 : ℝ) 1 then
                ENNReal.ofReal ‖iteratedDeriv m Θ (ray x.1 x.2)‖ else 0) ^ p' else 0 := by
          funext ⟨r, θ⟩; dsimp [fA']
          by_cases h : r ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖Θ (ray r θ)‖ ≤ 3 / 4
          · simp only [h, ↓reduceIte, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le]
          · simp only [h, ↓reduceIte]
        rw [hfn]
        exact Measurable.ite hset (hΘm_ind.pow_const p') measurable_const
      have h1 : Measurable fun r : ℝ ↦ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA' r θ :=
        hmeas_un.lintegral_prod_right'
      have h2 : Measurable fun r : ℝ ↦ ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((measurable_const.sub measurable_id).pow_const _)
      have hae : (fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA' r θ) ^ (q' / p') *
          ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1))) =ᵐ[volume.restrict (Set.Ioo 0 1)]
          fun r : ℝ ↦ (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), fA r θ) ^ (q' / p') *
            ENNReal.ofReal ((1 - r) ^ (((m : ℝ) - α') * q' - 1)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        congr 3
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
        simp only [fA, fA', hr, true_and]
      exact (((measurable_const.mul h1).pow_const (q' / p')).mul h2).aemeasurable.congr hae
    rw [lintegral_add_left' hA_rad_meas]
    exact ENNReal.mul_lt_top h2_ne_top.lt_top (ENNReal.add_lt_top.mpr ⟨hRegionA, hRegionB⟩)

/-- **Verbitskiĭ–Jevtić–Girela–González–Jevtić Inner Besov Rescaling Theorem**:
for $0 < p, q < \infty$, $1 \le \alpha < t$, $1 / p - 1 < \alpha$, and any inner function $\Theta$
on the open unit disc $\mathbb{D}$,
$$\Theta \in B_\alpha^{p, q}(\mathbb{D}) \iff \Theta \in B_{\alpha / t}^{p t, q t}(\mathbb{D}).$$ -/
theorem ggj_memAnalyticBesovSpace_inner_rescale_iff {p q α t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα : 1 ≤ α) (ht : α < t) (hαp : 1 / p - 1 < α)
    {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ) :
    Complex.MemAnalyticBesovSpace Θ α p q ↔
      Complex.MemAnalyticBesovSpace Θ (α / t) (p * t) (q * t) := by
  have hα0 : 0 < α := by linarith
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  constructor
  · exact memAnalyticBesovSpace_rescale_of_bounded hΘ.differentiableOn
      (fun z hz ↦ hΘ.norm_le_one hz) hp hq hα0 ht1
  · intro hmem
    have hdef := defect_integral_lt_top_of_memAnalyticBesovSpace_inner hΘ hp hq hα0 ht hmem
    by_cases hsuper : 1 ≤ α * p
    · exact memAnalyticBesovSpace_of_defect_lt_top_of_one_le_mul hΘ hp hq hα0 ht0 hsuper hdef
    · let m : ℕ := Nat.floor α + 1
      have hm1 : 1 ≤ m := Nat.succ_pos _
      have hmα : α < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one α
      have hbesov_m : besovIteratedDerivNormRpow Θ m α p q < ⊤ :=
        subcritical_besovIteratedDeriv_lt_top hΘ hp hq hα0 ht0 hdef m hm1 hp hq hα0 hmα hαp
          rfl rfl
      rw [Complex.memAnalyticBesovSpace_iff]
      refine ⟨hΘ.differentiableOn, hα0.le, hp, hq, ?_⟩
      exact (analyticBesovNormRpow_lt_top_iff_besovIteratedDerivNormRpow_lt_top
        hΘ.differentiableOn hα0.le hp hq hmα).mpr hbesov_m

end PaperLib.Analysis.InnerFunctionRegularity
