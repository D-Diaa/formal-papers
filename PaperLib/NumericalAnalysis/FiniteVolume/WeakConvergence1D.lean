module

public import PaperLib.NumericalAnalysis.FiniteVolume.GridReconstruction

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Lax–Wendroff Weak Convergence for Conservative Finite-Volume Schemes

Establishes the global 1D Lax–Wendroff weak convergence theorem
(`tendsto_isWeakConservationSolution1D_of_conservativeFV`) directly on canonical `ℝ`, `ℤ → ℝ`, and
`ℕ → ℤ → ℝ` carriers via `PaperLib.NumericalAnalysis.FiniteVolume.GridReconstruction`: given
a.e. bounded convergence of $U_m = \mathrm{fvTimeSpaceApprox}(\Delta t_m, \Delta x_m, u_m)$ to $u$,
initial convergence $U_m(0, \cdot) \to u_0$, and a local flux consistency/oscillation modulus
$|F_m^n(j) - f(u_m^n(j))| \le \mathrm{err}_m(n, j)$ vanishing in $L^1_{\mathrm{loc}}$, proves
`IsWeakConservationSolution1D f u₀ u`.

## Main declarations

- `NumericalAnalysis.FiniteVolume.tendsto_isWeakConservationSolution1D_of_conservativeFV`
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NumericalAnalysis.FiniteVolume

section WeakConvergence1D

private lemma sum_range_time_ibp (u ψ : ℕ → ℝ) (N : ℕ) :
    u 0 * ψ 0 + ∑ n ∈ Finset.range N, u n * (ψ (n + 1) - ψ n) =
      u N * ψ N - ∑ n ∈ Finset.range N, (u (n + 1) - u n) * ψ (n + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
    ring

private lemma sum_Icc_flux_ibp (F ψ : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b)
    (ha : ψ a = 0) (hb : ψ b = 0) (hb1 : ψ (b + 1) = 0) :
    ∑ j ∈ Finset.Icc a b, (F j - F (j - 1)) * ψ j =
      - ∑ j ∈ Finset.Icc a b, F j * (ψ (j + 1) - ψ j) := by
  have h1 : ∑ j ∈ Finset.Icc a b, (F j - F (j - 1)) * ψ j =
      (∑ j ∈ Finset.Icc a b, F j * ψ j) - ∑ j ∈ Finset.Icc a b, F (j - 1) * ψ j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hshift : ∑ j ∈ Finset.Icc a b, F (j - 1) * ψ j =
      (∑ j ∈ Finset.Icc a (b - 1), F j * ψ (j + 1)) + F (a - 1) * ψ a := by
    have hbij : ∑ j ∈ Finset.Icc a b, F (j - 1) * ψ j =
        ∑ k ∈ Finset.Icc (a - 1) (b - 1), F k * ψ (k + 1) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro x _ y _ hxy; omega
      · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j _; rw [sub_add_cancel]
    have hsplit : Finset.Icc (a - 1) (b - 1) = insert (a - 1) (Finset.Icc a (b - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a - 1 ∉ Finset.Icc a (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hbij, hsplit, Finset.sum_insert hnot]
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1, add_comm]
  have hleft : ∑ j ∈ Finset.Icc a b, F j * ψ j =
      (∑ j ∈ Finset.Icc a (b - 1), F j * ψ j) + F b * ψ b := by
    have hsplit : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : b ∉ Finset.Icc a (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, add_comm]
  have hright : ∑ j ∈ Finset.Icc a b, F j * (ψ (j + 1) - ψ j) =
      (∑ j ∈ Finset.Icc a (b - 1), F j * (ψ (j + 1) - ψ j)) + F b * (ψ (b + 1) - ψ b) := by
    have hsplit : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : b ∉ Finset.Icc a (b - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, add_comm]
  rw [h1, hleft, hshift, ha, hb, mul_zero, mul_zero, add_zero, add_zero, hright, hb, hb1,
    sub_zero, mul_zero, add_zero, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_sub_add_sub_dx_mul_deriv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {x dx δ : ℝ} (hdx : 0 < dx)
    (hosc : ∀ y ∈ Set.Icc x (x + dx), |deriv ψ y - deriv ψ x| ≤ δ) :
    |(ψ (x + dx) - ψ x) - dx * deriv ψ x| ≤ dx * δ := by
  have hftc : ψ (x + dx) - ψ x = ∫ y in x..(x + dx), deriv ψ y :=
    (intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ hψ.differentiable one_ne_zero y)
      ((hψ.continuous_deriv le_rfl).intervalIntegrable _ _)).symm
  have hconst : dx * deriv ψ x = ∫ _ in x..(x + dx), deriv ψ x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hftc, hconst, ← intervalIntegral.integral_sub
    ((hψ.continuous_deriv le_rfl).intervalIntegrable _ _) intervalIntegrable_const]
  have hnorm : |∫ y in x..(x + dx), (deriv ψ y - deriv ψ x)| ≤
      ∫ y in x..(x + dx), |deriv ψ y - deriv ψ x| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun y ↦ deriv ψ y - deriv ψ x)
        (a := x) (b := x + dx) (by linarith)
  have hmono : ∫ y in x..(x + dx), |deriv ψ y - deriv ψ x| ≤ ∫ _ in x..(x + dx), δ := by
    have hcont : Continuous fun y ↦ |deriv ψ y - deriv ψ x| :=
      ((hψ.continuous_deriv le_rfl).sub continuous_const).abs
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun y hy ↦ hosc y hy
  have hc : ∫ _ in x..(x + dx), δ = dx * δ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact hnorm.trans (hmono.trans_eq hc)

private lemma integral_Ico_add_right (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ x in Set.Ico (a + c) (b + c), f x = ∫ x in Set.Ico a b, f (x + c) := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_add_right]

private lemma setIntegral_finset_sum_Icc (s : Finset ℤ) (g : ℤ → ℝ → ℝ) (S : Set ℝ)
    (hg : ∀ j ∈ s, IntegrableOn (g j) S volume) :
    ∫ t in S, ∑ j ∈ s, g j t = ∑ j ∈ s, ∫ t in S, g j t := by
  have hsum_int : ∀ t : Finset ℤ, (∀ j ∈ t, IntegrableOn (g j) S volume) →
      IntegrableOn (fun x ↦ ∑ j ∈ t, g j x) S volume := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      have h1 := ht a (Finset.mem_insert_self a t)
      have h2 := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
      have h12 : IntegrableOn (fun x ↦ g a x + ∑ j ∈ t, g j x) S volume := h1.add h2
      simp_rw [Finset.sum_insert ha]
      exact h12
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (hsum_int s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- **1D Lax–Wendroff Weak Convergence Theorem**:
Let $f : \mathbb{R} \to \mathbb{R}$ be continuous, let $u_m^{n+1}(j) =
\mathrm{conservativeUpdate}(\Delta t_m, \Delta x_m, u_m^n, F_m^n, j)$ with $\Delta t_m,
\Delta x_m \to 0^+$ and uniform $L^\infty$ bound $|u_m^n(j)| \le M_u$. Suppose the
piecewise-constant reconstructions $U_m = \mathrm{fvTimeSpaceApprox}(\Delta t_m, \Delta x_m, u_m)$
converge a.e. to $u$ on $(0, \infty) \times \mathbb{R}$, $U_m(0, \cdot) \to u_0$ a.e. on
$\mathbb{R}$, and the flux-consistency error $|F_m^n(j) - f(u_m^n(j))| \le \mathrm{err}_m(n, j)$
satisfies
$$\forall R > 0,\quad \sum_{n\,\Delta t_m \le R} \Delta t_m \sum_{|j|\,\Delta x_m \le R}
  \Delta x_m \, \mathrm{err}_m(n, j) \longrightarrow 0 \quad (m \to \infty).$$
Then `u` is a weak solution (`IsWeakConservationSolution1D f u₀ u`) of
$\partial_t u + \partial_x(f(u)) = 0$ with initial datum `u₀`. -/
theorem tendsto_isWeakConservationSolution1D_of_conservativeFV
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    {dt dx : ℕ → ℝ} (hdt_pos : ∀ m, 0 < dt m) (hdx_pos : ∀ m, 0 < dx m)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    {M_u : ℝ}
    {u F : ℕ → ℕ → ℤ → ℝ}
    (hupd : ∀ m n j, u m (n + 1) j = conservativeUpdate (dt m) (dx m) (u m n) (F m n) j)
    (hu_bdd : ∀ m n j, |u m n j| ≤ M_u)
    {err : ℕ → ℕ → ℤ → ℝ} (herr_nonneg : ∀ m n j, 0 ≤ err m n j)
    (hF_cons : ∀ m n j, |F m n j - f (u m n j)| ≤ err m n j)
    (herr_tendsto : ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∑ n ∈ Finset.range (Nat.ceil (R / dt m) + 1), dt m *
        ∑ j ∈ Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2), dx m * err m n j)
        atTop (𝓝 0))
    {u₀ : ℝ → ℝ} {u_lim : ℝ → ℝ → ℝ}
    (hu₀_tendsto : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun m ↦ fvSpaceApprox (dx m) (u m 0) x) atTop (𝓝 (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) atTop
        (𝓝 (u_lim p.1 p.2))) :
    IsWeakConservationSolution1D f u₀ u_lim := by
  let μ_prod : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  have hu₀_meas : AEStronglyMeasurable u₀ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ aestronglyMeasurable_fvSpaceApprox (dx m) (u m 0)) hu₀_tendsto
  have hu₀_bdd : ∀ᵐ x : ℝ ∂volume, |u₀ x| ≤ M_u := by
    filter_upwards [hu₀_tendsto] with x hx
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hx)
      (Eventually.of_forall fun m ↦ abs_fvSpaceApprox_le _ (hu_bdd m 0) x)
  have hu_meas : AEStronglyMeasurable (Function.uncurry u_lim) μ_prod :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (aestronglyMeasurable_fvTimeSpaceApprox (dt m) (dx m) (u m)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl))
      hu_tendsto
  have hu_bdd_lim : ∀ᵐ p : ℝ × ℝ ∂μ_prod, |u_lim p.1 p.2| ≤ M_u := by
    filter_upwards [hu_tendsto] with p hp
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hp)
      (Eventually.of_forall fun m ↦ abs_fvTimeSpaceApprox_le _ (hu_bdd m) p.1 p.2)
  obtain ⟨M_f, hMf_nonneg, hf_bdd⟩ : ∃ M_f ≥ 0, ∀ s, |s| ≤ M_u → |f s| ≤ M_f := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -M_u) (b := M_u)).exists_bound_of_continuousOn
      hf_cont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun s hs ↦
      (hM s (abs_le.mp hs)).trans (le_max_left _ _)⟩
  have hu₀_loc : LocallyIntegrable u₀ volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    refine IntegrableOn.of_bound hK.measure_lt_top hu₀_meas.restrict M_u ?_
    filter_upwards [ae_restrict_of_ae hu₀_bdd] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hu_loc : LocallyIntegrable (Function.uncurry u_lim) μ_prod := by
    rw [locallyIntegrable_iff]
    intro K hK
    refine IntegrableOn.of_bound hK.measure_lt_top hu_meas.restrict M_u ?_
    filter_upwards [ae_restrict_of_ae hu_bdd_lim] with p hp
    simpa [Real.norm_eq_abs, Function.uncurry] using hp
  have hf_loc : LocallyIntegrable (fun p : ℝ × ℝ ↦ f (u_lim p.1 p.2)) μ_prod := by
    rw [locallyIntegrable_iff]
    intro K hK
    refine IntegrableOn.of_bound hK.measure_lt_top
      (hf_cont.comp_aestronglyMeasurable hu_meas).restrict M_f ?_
    filter_upwards [ae_restrict_of_ae hu_bdd_lim] with p hp
    simpa [Real.norm_eq_abs] using hf_bdd _ hp
  refine isWeakConservationSolution1D_iff.mpr ⟨hu₀_loc, hu_loc, hf_loc, fun φ hφ hφ_supp ↦ ?_⟩
  set L_weak : ℝ := (∫ x : ℝ, u₀ x * φ 0 x) +
    ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      (u_lim t x * deriv (fun s ↦ φ s x) t + f (u_lim t x) * deriv (fun y ↦ φ t y) x)
  suffices hzero : ∀ ε > 0, |L_weak| ≤ ε by
    by_contra hne
    have hpos : 0 < |L_weak| := abs_pos.mpr hne
    linarith [hzero (|L_weak| / 2) (half_pos hpos)]
  intro ε hε
  -- Support radius `R_p > 0` of `φ`:
  obtain ⟨R_p, hRp_pos, hRp⟩ := hφ_supp.isBounded.exists_pos_norm_lt
  have hφ_zero : ∀ t x, R_p ≤ max |t| |x| → φ t x = 0 := fun t x htx ↦ by
    change Function.uncurry φ (t, x) = 0
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hlt : ‖(t, x)‖ < R_p := hRp (t, x) hm
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hlt
      linarith
  have hφ_dt_zero : ∀ t x, R_p ≤ max |t| |x| → deriv (fun s ↦ φ s x) t = 0 := fun t x htx ↦ by
    by_contra hne
    have hmem : (t, x) ∈ tsupport (Function.uncurry φ) := by
      by_contra hnot
      have hf0 : fderiv ℝ (Function.uncurry φ) (t, x) = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hdt0 : deriv (fun s ↦ φ s x) t = fderiv ℝ (Function.uncurry φ) (t, x) (1, 0) := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
        exact ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv
      rw [hdt0, hf0] at hne
      simp at hne
    have hlt := hRp (t, x) hmem
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hlt
    linarith
  have hφ_dx_zero : ∀ t x, R_p ≤ max |t| |x| → deriv (fun y ↦ φ t y) x = 0 := fun t x htx ↦ by
    by_contra hne
    have hmem : (t, x) ∈ tsupport (Function.uncurry φ) := by
      by_contra hnot
      have hf0 : fderiv ℝ (Function.uncurry φ) (t, x) = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hdx0 : deriv (fun y ↦ φ t y) x = fderiv ℝ (Function.uncurry φ) (t, x) (0, 1) := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), 1) x :=
          (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
        exact ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv
      rw [hdx0, hf0] at hne
      simp at hne
    have hlt := hRp (t, x) hmem
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hlt
    linarith
  have hφ0_cont : Continuous (φ 0) := (hφ.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hφ0_supp : HasCompactSupport (φ 0) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hφ_supp.image continuous_snd) fun x hx ↦ ?_
    exact ⟨(0, x), subset_tsupport _ hx, rfl⟩
  have hdt_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv
    rw [heq]; exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ p.1 y) p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ p.1 y) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv
    rw [heq]; exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdt_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun ⟨t, x⟩ hne ↦ by
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hle : R_p ≤ max |t| |x| := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using hnot.le
      exact hne (hφ_dt_zero t x hle)
  have hdx_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ p.1 y) p.2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun ⟨t, x⟩ hne ↦ by
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hle : R_p ≤ max |t| |x| := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using hnot.le
      exact hne (hφ_dx_zero t x hle)
  let bound : ℝ × ℝ → ℝ := fun p ↦
    M_u * |deriv (fun s ↦ φ s p.2) p.1| + M_f * |deriv (fun y ↦ φ p.1 y) p.2|
  have hbound_int : Integrable bound μ_prod :=
    ((((continuous_abs.comp hdt_cont).integrable_of_hasCompactSupport
        hdt_supp.norm).const_mul M_u).add
      (((continuous_abs.comp hdx_cont).integrable_of_hasCompactSupport
        hdx_supp.norm).const_mul M_f)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hF_meas : ∀ m, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
        f (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ φ p.1 y) p.2)
      μ_prod := fun m ↦ by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) μ_prod :=
      (aestronglyMeasurable_fvTimeSpaceApprox (dt m) (dx m) (u m)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact (hm.mul hdt_cont.aestronglyMeasurable).add
      ((hf_cont.comp_aestronglyMeasurable hm).mul hdx_cont.aestronglyMeasurable)
  have hF_bd : ∀ m, ∀ᵐ p : ℝ × ℝ ∂μ_prod,
      ‖fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
        f (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ φ p.1 y) p.2‖ ≤
        bound p := fun m ↦ Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_fvTimeSpaceApprox_le _ (hu_bdd m) p.1 p.2)
        (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hf_bdd _ (abs_fvTimeSpaceApprox_le _ (hu_bdd m) p.1 p.2)) (abs_nonneg _)
  -- Step 1: Dominated convergence for the weak residual of `U_m` vs `L_weak`:
  let res_m : ℕ → ℝ := fun m ↦
    (∫ x : ℝ, fvSpaceApprox (dx m) (u m 0) x * φ 0 x) +
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        (fvTimeSpaceApprox (dt m) (dx m) (u m) t x * deriv (fun s ↦ φ s x) t +
          f (fvTimeSpaceApprox (dt m) (dx m) (u m) t x) * deriv (fun y ↦ φ t y) x)
  have hres_tendsto : Tendsto res_m atTop (𝓝 L_weak) := by
    have hinit_lim : Tendsto (fun m ↦ ∫ x : ℝ, fvSpaceApprox (dx m) (u m 0) x * φ 0 x) atTop
        (𝓝 (∫ x : ℝ, u₀ x * φ 0 x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ M_u * |φ 0 x|)
        (fun m ↦ (aestronglyMeasurable_fvSpaceApprox (dx m) (u m 0)).mul
          hφ0_cont.aestronglyMeasurable)
        (((continuous_abs.comp hφ0_cont).integrable_of_hasCompactSupport
          hφ0_supp.norm).const_mul M_u)
        (fun m ↦ Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_fvSpaceApprox_le _ (hu_bdd m 0) x)
            (abs_nonneg _)) ?_
      filter_upwards [hu₀_tendsto] with x hx
      exact hx.mul tendsto_const_nhds
    have hU_int : Integrable (fun p : ℝ × ℝ ↦
        u_lim p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
          f (u_lim p.1 p.2) * deriv (fun y ↦ φ p.1 y) p.2) μ_prod := by
      refine hbound_int.mono'
        ((hu_meas.mul hdt_cont.aestronglyMeasurable).add
          ((hf_cont.comp_aestronglyMeasurable hu_meas).mul hdx_cont.aestronglyMeasurable)) ?_
      filter_upwards [hu_bdd_lim] with p hp
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_bdd _ hp) (abs_nonneg _)
    have hprod_lim : Tendsto (fun m ↦ ∫ p : ℝ × ℝ,
        (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
          f (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ φ p.1 y) p.2) ∂μ_prod)
        atTop (𝓝 (∫ p : ℝ × ℝ,
          (u_lim p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
            f (u_lim p.1 p.2) * deriv (fun y ↦ φ p.1 y) p.2) ∂μ_prod)) := by
      refine tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd ?_
      filter_upwards [hu_tendsto] with p hp
      have hcont : Continuous fun r : ℝ ↦
          r * deriv (fun s ↦ φ s p.2) p.1 + f r * deriv (fun y ↦ φ p.1 y) p.2 :=
        (continuous_id.mul continuous_const).add (hf_cont.mul continuous_const)
      exact hcont.continuousAt.tendsto.comp hp
    have hrew_m : ∀ m, ∫ p : ℝ × ℝ,
        (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
          f (fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) * deriv (fun y ↦ φ p.1 y) p.2) ∂μ_prod =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          (fvTimeSpaceApprox (dt m) (dx m) (u m) t x * deriv (fun s ↦ φ s x) t +
            f (fvTimeSpaceApprox (dt m) (dx m) (u m) t x) * deriv (fun y ↦ φ t y) x) :=
      fun m ↦ integral_prod _ (hbound_int.mono' (hF_meas m) (hF_bd m))
    have hrew_u : ∫ p : ℝ × ℝ,
        (u_lim p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
          f (u_lim p.1 p.2) * deriv (fun y ↦ φ p.1 y) p.2) ∂μ_prod =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          (u_lim t x * deriv (fun s ↦ φ s x) t + f (u_lim t x) * deriv (fun y ↦ φ t y) x) :=
      integral_prod _ hU_int
    exact hinit_lim.add (by simpa only [hrew_m, hrew_u] using hprod_lim)
  -- Step 2: Uniform gradient & modulus estimates on `ℝ × ℝ`:
  have hdf_cont : Continuous (fderiv ℝ (Function.uncurry φ)) :=
    hφ.continuous_fderiv one_ne_zero
  have hsupp_fderiv : HasCompactSupport (fderiv ℝ (Function.uncurry φ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun p hne ↦ by
      by_contra hnot
      have hev : Function.uncurry φ =ᶠ[𝓝 p] (0 : ℝ × ℝ → ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with q hq
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, not_le] at hq
        exact hφ_zero q.1 q.2 hq.le
      exact hne (by rw [hev.fderiv_eq, fderiv_zero]; rfl)
  obtain ⟨M_grad, hM_grad_pos, hφ_grad⟩ : ∃ M_grad > 0,
      ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad := by
    obtain ⟨M, hM⟩ := hsupp_fderiv.exists_bound_of_continuous hdf_cont
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t x ↦
      (hM (t, x)).trans (le_max_left _ _)⟩
  have hφ_uc : UniformContinuous (fderiv ℝ (Function.uncurry φ)) :=
    hsupp_fderiv.uniformContinuous_of_continuous hdf_cont
  have hdx_uc : UniformContinuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ p.1 y) p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ p.1 y) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv
    rw [heq]
    have huc := hφ_uc
    rw [Metric.uniformContinuous_iff] at huc ⊢
    intro δ hδ
    obtain ⟨ρ, hρ_pos, hρ⟩ := huc δ hδ
    refine ⟨ρ, hρ_pos, fun {p q} hpq ↦ ?_⟩
    calc dist (fderiv ℝ (Function.uncurry φ) p (0, 1)) (fderiv ℝ (Function.uncurry φ) q (0, 1))
        = ‖(fderiv ℝ (Function.uncurry φ) p - fderiv ℝ (Function.uncurry φ) q) (0, 1)‖ := rfl
      _ ≤ ‖fderiv ℝ (Function.uncurry φ) p - fderiv ℝ (Function.uncurry φ) q‖ *
          ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = dist (fderiv ℝ (Function.uncurry φ) p) (fderiv ℝ (Function.uncurry φ) q) * 1 := by
          rw [dist_eq_norm, Prod.norm_def]; simp
      _ < δ := by simpa using hρ hpq
  have hφ_lip : ∀ t₁ t₂ x₁ x₂, |φ t₁ x₁ - φ t₂ x₂| ≤ M_grad * max |t₁ - t₂| |x₁ - x₂| :=
    fun t₁ t₂ x₁ x₂ ↦ by
      simpa [Real.norm_eq_abs, Prod.norm_def] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ ↦ hφ.differentiable one_ne_zero p)
        (fun p _ ↦ hφ_grad p.1 p.2) convex_univ (Set.mem_univ (t₂, x₂)) (Set.mem_univ (t₁, x₁))
  -- Step 3: Direct discrete IBP bound on `|res_m m|`:
  have hres_small : ∀ᶠ m in atTop, |res_m m| ≤ 2 * ε / 3 := by
    let area_bd : ℝ := (R_p + 2) * (2 * R_p + 7)
    have harea_pos : 0 < area_bd := by positivity
    let δ_x : ℝ := ε / (6 * (M_f + 1) * area_bd)
    have hδx_pos : 0 < δ_x := by positivity
    obtain ⟨ρ_x, hρx_pos, hρx⟩ := Metric.uniformContinuous_iff.mp hdx_uc δ_x hδx_pos
    have hdt_lt1 : ∀ᶠ m in atTop, dt m < 1 := (tendsto_order.mp hdt_lim).2 1 zero_lt_one
    have hdx_lt1 : ∀ᶠ m in atTop, dx m < 1 := (tendsto_order.mp hdx_lim).2 1 zero_lt_one
    have hdt_ltρ : ∀ᶠ m in atTop, dt m < ρ_x := (tendsto_order.mp hdt_lim).2 ρ_x hρx_pos
    have hdx_ltρ : ∀ᶠ m in atTop, dx m < ρ_x := (tendsto_order.mp hdx_lim).2 ρ_x hρx_pos
    have herr_lt : ∀ᶠ m in atTop,
        ∑ n ∈ Finset.range (Nat.ceil (R_p / dt m) + 1), dt m *
          ∑ j ∈ Finset.Icc (-⌈R_p / dx m⌉ - 2) (⌈R_p / dx m⌉ + 2), dx m * err m n j <
        ε / (3 * M_grad) :=
      (tendsto_order.mp (herr_tendsto R_p hRp_pos)).2 (ε / (3 * M_grad)) (by positivity)
    filter_upwards [hdt_lt1, hdx_lt1, hdt_ltρ, hdx_ltρ, herr_lt] with m hdt1 hdx1 hdtρ hdxρ herrm
    have hdtm : 0 < dt m := hdt_pos m
    have hdxm : 0 < dx m := hdx_pos m
    let N_t : ℕ := Nat.ceil (R_p / dt m) + 1
    let N_x : ℤ := ⌈R_p / dx m⌉ + 2
    have hNx_pos : 1 ≤ N_x := by
      have : (0 : ℤ) ≤ ⌈R_p / dx m⌉ := Int.ceil_nonneg (div_nonneg hRp_pos.le hdxm.le)
      omega
    have hNt_ge : R_p < (N_t : ℝ) * dt m := by
      have hceil : R_p / dt m ≤ (Nat.ceil (R_p / dt m) : ℝ) := Nat.le_ceil _
      calc R_p = (R_p / dt m) * dt m := (div_mul_cancel₀ R_p hdtm.ne').symm
        _ < ((Nat.ceil (R_p / dt m) : ℝ) + 1) * dt m :=
            mul_lt_mul_of_pos_right (by linarith) hdtm
        _ = (N_t : ℝ) * dt m := by dsimp [N_t]; push_cast; ring
    have hleft_le : cellLeftEdge (dx m) (-N_x) ≤ -R_p := by
      rw [cellLeftEdge_def, Int.cast_neg]
      have hceil : R_p / dx m ≤ (⌈R_p / dx m⌉ : ℝ) := Int.le_ceil _
      calc (- (N_x : ℝ) - 1 / 2) * dx m
          ≤ (- (R_p / dx m + 2) - 1 / 2) * dx m :=
            mul_le_mul_of_nonneg_right (by dsimp [N_x]; push_cast; linarith) hdxm.le
        _ ≤ (- (R_p / dx m)) * dx m :=
            mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        _ = -R_p := by field_simp [hdxm.ne']
    have hright_ge : R_p ≤ cellRightEdge (dx m) N_x := by
      rw [cellRightEdge_def]
      have hceil : R_p / dx m ≤ (⌈R_p / dx m⌉ : ℝ) := Int.le_ceil _
      calc R_p = (R_p / dx m) * dx m := (div_mul_cancel₀ R_p hdxm.ne').symm
        _ ≤ ((N_x : ℝ) + 1 / 2) * dx m :=
            mul_le_mul_of_nonneg_right (by dsimp [N_x]; push_cast; linarith) hdxm.le
    have hright_negNx : cellRightEdge (dx m) (-N_x) < -R_p := by
      rw [cellRightEdge_def, Int.cast_neg]
      have hceil : R_p / dx m ≤ (⌈R_p / dx m⌉ : ℝ) := Int.le_ceil _
      calc (- (N_x : ℝ) + 1 / 2) * dx m
          ≤ (- (R_p / dx m + 2) + 1 / 2) * dx m :=
            mul_le_mul_of_nonneg_right (by dsimp [N_x]; push_cast; linarith) hdxm.le
        _ = -R_p - (3 / 2) * dx m := by field_simp [hdxm.ne']; ring
        _ < -R_p := by linarith
    have hleft_Nx : R_p < cellLeftEdge (dx m) N_x := by
      rw [cellLeftEdge_def]
      have hceil : R_p / dx m ≤ (⌈R_p / dx m⌉ : ℝ) := Int.le_ceil _
      calc R_p = (R_p / dx m) * dx m := (div_mul_cancel₀ R_p hdxm.ne').symm
        _ < (R_p / dx m + 3 / 2) * dx m := by
            nlinarith [div_mul_cancel₀ R_p hdxm.ne']
        _ ≤ ((N_x : ℝ) - 1 / 2) * dx m :=
            mul_le_mul_of_nonneg_right (by dsimp [N_x]; push_cast; linarith) hdxm.le
    let φBar : ℕ → ℤ → ℝ := fun n j ↦
      (dx m)⁻¹ * ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
        φ ((n : ℝ) * dt m) x
    have hφBar_Nt : ∀ j : ℤ, φBar N_t j = 0 := fun j ↦ by
      dsimp only [φBar]
      have hzero : ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
          φ ((N_t : ℝ) * dt m) x = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ hφ_zero _ x ?_
        exact le_trans hNt_ge.le (le_trans (le_abs_self _) (le_max_left _ _))
      rw [hzero, mul_zero]
    have hφBar_left : ∀ n : ℕ, φBar n (-N_x) = 0 := fun n ↦ by
      dsimp only [φBar]
      have hzero : ∫ x in Set.Ico (cellLeftEdge (dx m) (-N_x)) (cellRightEdge (dx m) (-N_x)),
          φ ((n : ℝ) * dt m) x = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hφ_zero _ x ?_
        have hlt : x < -R_p := hx.2.trans hright_negNx
        have habs : R_p ≤ |x| := by rw [abs_of_neg (lt_of_lt_of_le hlt (by linarith))]; linarith
        exact habs.trans (le_max_right _ _)
      rw [hzero, mul_zero]
    have hφBar_right : ∀ n : ℕ, ∀ j ≥ N_x, φBar n j = 0 := fun n j hj ↦ by
      dsimp only [φBar]
      have hzero : ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
          φ ((n : ℝ) * dt m) x = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hφ_zero _ x ?_
        have hle_j : cellLeftEdge (dx m) N_x ≤ cellLeftEdge (dx m) j := by
          rw [cellLeftEdge_def, cellLeftEdge_def]
          have : (N_x : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          exact mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        have hgt : R_p < x := hleft_Nx.trans_le (hle_j.trans hx.1)
        exact hgt.le.trans ((le_abs_self x).trans (le_max_right _ _))
      rw [hzero, mul_zero]
    have hcell_union : (⋃ j ∈ Finset.Icc (-N_x) N_x,
        Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) =
        Set.Ico (cellLeftEdge (dx m) (-N_x)) (cellRightEdge (dx m) N_x) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, Set.mem_Ico]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, hx1, hx2⟩
        have h1 : cellLeftEdge (dx m) (-N_x) ≤ cellLeftEdge (dx m) j := by
          rw [cellLeftEdge_def, cellLeftEdge_def]
          have : ((-N_x : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          exact mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        have h2 : cellRightEdge (dx m) j ≤ cellRightEdge (dx m) N_x := by
          rw [cellRightEdge_def, cellRightEdge_def]
          have : (j : ℝ) ≤ (N_x : ℝ) := by exact_mod_cast hj2
          exact mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        exact ⟨h1.trans hx1, hx2.trans_le h2⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨cellIndex (dx m) x, ⟨?_, ?_⟩, isCellIndex_cellIndex hdxm x⟩
        · by_contra hlt; push Not at hlt
          have hci := isCellIndex_cellIndex hdxm x
          have hle : cellRightEdge (dx m) (cellIndex (dx m) x) ≤ cellLeftEdge (dx m) (-N_x) := by
            rw [cellRightEdge_def, cellLeftEdge_def]
            have h1 : cellIndex (dx m) x + 1 ≤ -N_x := by omega
            have h2 : (cellIndex (dx m) x : ℝ) + 1 ≤ -(N_x : ℝ) := by exact_mod_cast h1
            exact mul_le_mul_of_nonneg_right (by simpa [Int.cast_neg] using by linarith) hdxm.le
          linarith [hci.2]
        · by_contra hgt; push Not at hgt
          have hci := isCellIndex_cellIndex hdxm x
          have hle : cellRightEdge (dx m) N_x ≤ cellLeftEdge (dx m) (cellIndex (dx m) x) := by
            rw [cellRightEdge_def, cellLeftEdge_def]
            have h1 : N_x + 1 ≤ cellIndex (dx m) x := by omega
            have h2 : (N_x : ℝ) + 1 ≤ (cellIndex (dx m) x : ℝ) := by exact_mod_cast h1
            exact mul_le_mul_of_nonneg_right (by linarith) hdxm.le
          linarith [hci.1]
    have hcell_disj : Pairwise fun j k : ℤ ↦
        Disjoint (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j))
          (Set.Ico (cellLeftEdge (dx m) k) (cellRightEdge (dx m) k)) := by
      intro j k hne
      rw [Set.disjoint_left]
      intro x hj hk
      exact hne ((eq_cellIndex_of_isCellIndex hdxm hj).trans
        (eq_cellIndex_of_isCellIndex hdxm hk).symm)
    have htime_union : (⋃ n ∈ Finset.range N_t,
        Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)) =
        Set.Ico (0 : ℝ) ((N_t : ℝ) * dt m) := by
      ext t
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ico]
      constructor
      · rintro ⟨n, hn, ht1, ht2⟩
        refine ⟨(mul_nonneg (Nat.cast_nonneg n) hdtm.le).trans ht1, ?_⟩
        have hle : ((n + 1 : ℕ) : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast hn
        exact ht2.trans_le (mul_le_mul_of_nonneg_right hle hdtm.le)
      · rintro ⟨ht1, ht2⟩
        refine ⟨Nat.floor (t / dt m), ?_, ?_, ?_⟩
        · exact (Nat.floor_lt (div_nonneg ht1 hdtm.le)).mpr ((div_lt_iff₀ hdtm).mpr ht2)
        · exact (le_div_iff₀ hdtm).mp (Nat.floor_le (div_nonneg ht1 hdtm.le))
        · simpa [Nat.cast_add] using (div_lt_iff₀ hdtm).mp (Nat.lt_floor_add_one (t / dt m))
    have htime_disj : Pairwise fun a b : ℕ ↦
        Disjoint (Set.Ico ((a : ℝ) * dt m) (((a + 1 : ℕ) : ℝ) * dt m))
          (Set.Ico ((b : ℝ) * dt m) (((b + 1 : ℕ) : ℝ) * dt m)) := by
      intro a b hne
      rw [Set.disjoint_left]
      intro t ha hb
      have hfa : Nat.floor (t / dt m) = a := (Nat.floor_eq_iff
        (div_nonneg ((mul_nonneg (Nat.cast_nonneg a) hdtm.le).trans ha.1) hdtm.le)).mpr
        ⟨(le_div_iff₀ hdtm).mpr ha.1, (div_lt_iff₀ hdtm).mpr (by simpa [Nat.cast_add] using ha.2)⟩
      have hfb : Nat.floor (t / dt m) = b := (Nat.floor_eq_iff
        (div_nonneg ((mul_nonneg (Nat.cast_nonneg b) hdtm.le).trans hb.1) hdtm.le)).mpr
        ⟨(le_div_iff₀ hdtm).mpr hb.1, (div_lt_iff₀ hdtm).mpr (by simpa [Nat.cast_add] using hb.2)⟩
      exact hne (hfa.symm.trans hfb)
    -- Rewrite initial integral in `res_m m`:
    have hinit_eq : (∫ x : ℝ, fvSpaceApprox (dx m) (u m 0) x * φ 0 x) =
        ∑ j ∈ Finset.Icc (-N_x) N_x, dx m * u m 0 j * φBar 0 j := by
      have hint0 : Integrable (fun x : ℝ ↦ fvSpaceApprox (dx m) (u m 0) x * φ 0 x) volume := by
        refine (((continuous_abs.comp hφ0_cont).integrable_of_hasCompactSupport
          hφ0_supp.norm).const_mul M_u).mono'
          ((aestronglyMeasurable_fvSpaceApprox (dx m) (u m 0)).mul
            hφ0_cont.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_fvSpaceApprox_le _ (hu_bdd m 0) x) (abs_nonneg _)
      have hcomp0 : ∀ x ∉ Set.Ico (cellLeftEdge (dx m) (-N_x)) (cellRightEdge (dx m) N_x),
          fvSpaceApprox (dx m) (u m 0) x * φ 0 x = 0 := fun x hx ↦ by
        rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
        have h0 : φ 0 x = 0 := hφ_zero 0 x (by
          rcases hx with hx1 | hx2
          · exact (by rw [abs_of_nonpos (by linarith)]; linarith : R_p ≤ |x|).trans
              (le_max_right _ _)
          · exact (by linarith : R_p ≤ x).trans ((le_abs_self x).trans (le_max_right _ _)))
        rw [h0, mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp0, ← hcell_union]
      rw [integral_biUnion_finset (Finset.Icc (-N_x) N_x) (fun _ _ ↦ measurableSet_Ico)
        (fun _ _ _ _ hne ↦ hcell_disj hne) (fun _ _ ↦ hint0.integrableOn)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr : ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            fvSpaceApprox (dx m) (u m 0) x * φ 0 x =
          ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            u m 0 j * φ 0 x :=
        setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
          rw [fvSpaceApprox_eq_of_mem_Ico hdxm _ hx]
      rw [hcongr, integral_const_mul]
      dsimp only [φBar]
      rw [Nat.cast_zero, zero_mul]
      field_simp [hdxm.ne']
    -- Rewrite space-time integral in `res_m m`:
    let G_st : ℝ → ℝ → ℝ := fun t x ↦
      fvTimeSpaceApprox (dt m) (dx m) (u m) t x * deriv (fun s ↦ φ s x) t +
        f (fvTimeSpaceApprox (dt m) (dx m) (u m) t x) * deriv (fun y ↦ φ t y) x
    have hGst_prod : Integrable (Function.uncurry G_st) μ_prod :=
      hbound_int.mono' (hF_meas m) (hF_bd m)
    have hGst_slice : ∀ t : ℝ, Integrable (G_st t) volume := fun t ↦ by
      have hmU : AEStronglyMeasurable (fun x : ℝ ↦ fvTimeSpaceApprox (dt m) (dx m) (u m) t x)
          volume := aestronglyMeasurable_fvSpaceApprox (dx m) (u m ⌊t / dt m⌋₊)
      have hm : AEStronglyMeasurable (G_st t) volume := (hmU.mul
        (hdt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).add
        ((hf_cont.comp_aestronglyMeasurable hmU).mul
          (hdx_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      have hsupp_dt : HasCompactSupport fun x : ℝ ↦ deriv (fun s ↦ φ s x) t :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun x hne ↦ by
          by_contra hnot
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
          exact hne (hφ_dt_zero t x (hnot.le.trans (le_max_right _ _)))
      have hsupp_dx : HasCompactSupport fun x : ℝ ↦ deriv (fun y ↦ φ t y) x :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun x hne ↦ by
          by_contra hnot
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
          exact hne (hφ_dx_zero t x (hnot.le.trans (le_max_right _ _)))
      have hbd_slice : Integrable (fun x : ℝ ↦ bound (t, x)) volume :=
        ((((continuous_abs.comp (hdt_cont.comp
            (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
            hsupp_dt.norm).const_mul M_u).add
          (((continuous_abs.comp (hdx_cont.comp
            (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
            hsupp_dx.norm).const_mul M_f))
      refine hbd_slice.mono' hm (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_fvTimeSpaceApprox_le _ (hu_bdd m) t x)
          (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hf_bdd _ (abs_fvTimeSpaceApprox_le _ (hu_bdd m) t x)) (abs_nonneg _)
    have htime_outer : Integrable (fun t : ℝ ↦ ∫ x : ℝ, G_st t x) (volume.restrict (Ioi 0)) :=
      hGst_prod.integral_prod_left
    have hst_eq : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, G_st t x) =
        ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
          (dx m * u m n j * (φBar (n + 1) j - φBar n j) +
            f (u m n j) * ∫ t in Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m),
              ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
                deriv (fun y ↦ φ t y) x) := by
      have hae_ind : (Ioi (0 : ℝ)).indicator (fun t ↦ ∫ x : ℝ, G_st t x) =ᵐ[volume]
          (Set.Ico (0 : ℝ) ((N_t : ℝ) * dt m)).indicator (fun t ↦ ∫ x : ℝ, G_st t x) := by
        have hnot0 : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hnot0] with t ht0
        by_cases ht_pos : 0 < t
        · by_cases ht_lt : t < (N_t : ℝ) * dt m
          · have hm_ico : t ∈ Set.Ico 0 ((N_t : ℝ) * dt m) := ⟨ht_pos.le, ht_lt⟩
            rw [Set.indicator_of_mem ht_pos, Set.indicator_of_mem hm_ico]
          · have hnm_ico : t ∉ Set.Ico 0 ((N_t : ℝ) * dt m) := fun h ↦ ht_lt h.2
            rw [Set.indicator_of_mem ht_pos, Set.indicator_of_notMem hnm_ico]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun x : ℝ ↦ ?_)
            have hle : R_p ≤ max |t| |x| :=
              hNt_ge.le.trans ((not_lt.mp ht_lt).trans ((le_abs_self t).trans (le_max_left _ _)))
            dsimp only [G_st]
            rw [hφ_dt_zero t x hle, hφ_dx_zero t x hle, mul_zero, mul_zero]
            exact add_zero (0 : ℝ)
        · have hnm_ico : t ∉ Set.Ico 0 ((N_t : ℝ) * dt m) :=
            fun h ↦ ht_pos (lt_of_le_of_ne h.1 ht0.symm)
          rw [Set.indicator_of_notMem ht_pos, Set.indicator_of_notMem hnm_ico]
      have hIco_int : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, G_st t x)
          (Set.Ico (0 : ℝ) ((N_t : ℝ) * dt m)) volume := by
        have hind : Integrable
            ((Set.Ico (0 : ℝ) ((N_t : ℝ) * dt m)).indicator (fun t ↦ ∫ x : ℝ, G_st t x)) volume :=
          (integrable_indicator_iff measurableSet_Ioi |>.mpr htime_outer).congr hae_ind
        exact (integrable_indicator_iff measurableSet_Ico).mp hind
      have hsplit_t : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, G_st t x) =
          ∑ n ∈ Finset.range N_t,
            ∫ t in Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m), ∫ x : ℝ, G_st t x := by
        rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hae_ind,
          integral_indicator measurableSet_Ico, ← htime_union]
        exact integral_biUnion_finset (Finset.range N_t) (fun _ _ ↦ measurableSet_Ico)
          (fun _ _ _ _ hne ↦ htime_disj hne)
          (fun n hn ↦ hIco_int.mono_set (by
            rw [← htime_union]
            exact Set.subset_biUnion_of_mem
              (u := fun k : ℕ ↦ Set.Ico ((k : ℝ) * dt m) (((k + 1 : ℕ) : ℝ) * dt m))
              (Finset.mem_coe.mpr hn)))
      rw [hsplit_t]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      let I_n := Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)
      have hslice_eq : ∀ t : ℝ, (∫ x : ℝ, G_st t x) =
          ∑ j ∈ Finset.Icc (-N_x) N_x,
            ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j), G_st t x := fun t ↦ by
        have hcomp : ∀ x ∉ Set.Ico (cellLeftEdge (dx m) (-N_x)) (cellRightEdge (dx m) N_x),
            G_st t x = 0 := fun x hx ↦ by
          rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
          have hle : R_p ≤ max |t| |x| := by
            rcases hx with hx1 | hx2
            · exact (by rw [abs_of_nonpos (by linarith)]; linarith : R_p ≤ |x|).trans
                (le_max_right _ _)
            · exact (by linarith : R_p ≤ x).trans ((le_abs_self x).trans (le_max_right _ _))
          dsimp only [G_st]
          rw [hφ_dt_zero t x hle, hφ_dx_zero t x hle, mul_zero, mul_zero, add_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, ← hcell_union]
        exact integral_biUnion_finset (Finset.Icc (-N_x) N_x) (fun _ _ ↦ measurableSet_Ico)
          (fun _ _ _ _ hne ↦ hcell_disj hne) (fun _ _ ↦ (hGst_slice t).integrableOn)
      simp_rw [hslice_eq]
      have hint_j : ∀ j ∈ Finset.Icc (-N_x) N_x,
          IntegrableOn (fun t : ℝ ↦
            ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j), G_st t x) I_n :=
        fun j _ ↦ by
          let J_j := Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)
          have hbox_int : Integrable (fun p : ℝ × ℝ ↦ G_st p.1 p.2)
              ((volume.restrict I_n).prod (volume.restrict J_j)) := by
            have hsub : Integrable (fun p : ℝ × ℝ ↦
                u m n j * deriv (fun s ↦ φ s p.2) p.1 +
                  f (u m n j) * deriv (fun y ↦ φ p.1 y) p.2)
                ((volume.restrict I_n).prod (volume.restrict J_j)) := by
              have hcont : Continuous fun p : ℝ × ℝ ↦
                  u m n j * deriv (fun s ↦ φ s p.2) p.1 +
                    f (u m n j) * deriv (fun y ↦ φ p.1 y) p.2 :=
                (continuous_const.mul hdt_cont).add (continuous_const.mul hdx_cont)
              rw [Measure.prod_restrict]
              exact (hcont.continuousOn.integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
            refine hsub.congr ?_
            have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict I_n).prod (volume.restrict J_j)),
                p ∈ I_n ×ˢ J_j := by
              rw [Measure.prod_restrict]
              exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
            filter_upwards [hprod_ae] with ⟨t, x⟩ ⟨ht, hx⟩
            dsimp only [G_st]
            rw [fvTimeSpaceApprox_eq_of_mem_Ico hdtm hdxm _ ht hx]
          exact hbox_int.integral_prod_left
      rw [setIntegral_finset_sum_Icc _ _ _ hint_j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let J_j := Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)
      have hconst_box : ∫ t in I_n, ∫ x in J_j, G_st t x =
          ∫ t in I_n, ∫ x in J_j,
            (u m n j * deriv (fun s ↦ φ s x) t + f (u m n j) * deriv (fun y ↦ φ t y) x) := by
        refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
        dsimp only [G_st]
        rw [fvTimeSpaceApprox_eq_of_mem_Ico hdtm hdxm _ ht hx]
      rw [hconst_box]
      have h1_int : Integrable (fun p : ℝ × ℝ ↦ u m n j * deriv (fun s ↦ φ s p.2) p.1)
          ((volume.restrict I_n).prod (volume.restrict J_j)) := by
        have hc : Continuous fun p : ℝ × ℝ ↦ u m n j * deriv (fun s ↦ φ s p.2) p.1 :=
          continuous_const.mul hdt_cont
        rw [Measure.prod_restrict]
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      have h2_int : Integrable (fun p : ℝ × ℝ ↦ f (u m n j) * deriv (fun y ↦ φ p.1 y) p.2)
          ((volume.restrict I_n).prod (volume.restrict J_j)) := by
        have hc : Continuous fun p : ℝ × ℝ ↦ f (u m n j) * deriv (fun y ↦ φ p.1 y) p.2 :=
          continuous_const.mul hdx_cont
        rw [Measure.prod_restrict]
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      have hsplit_inner : ∀ t : ℝ,
          (∫ x in J_j, (u m n j * deriv (fun s ↦ φ s x) t +
            f (u m n j) * deriv (fun y ↦ φ t y) x)) =
          (∫ x in J_j, u m n j * deriv (fun s ↦ φ s x) t) +
            (∫ x in J_j, f (u m n j) * deriv (fun y ↦ φ t y) x) := fun t ↦ by
        have hi1 : IntegrableOn (fun x ↦ u m n j * deriv (fun s ↦ φ s x) t) J_j :=
          ((continuous_const.mul (hdt_cont.comp (continuous_const.prodMk
            continuous_id))).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        have hi2 : IntegrableOn (fun x ↦ f (u m n j) * deriv (fun y ↦ φ t y) x) J_j :=
          ((continuous_const.mul (hdx_cont.comp (continuous_const.prodMk
            continuous_id))).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        exact integral_add hi1 hi2
      simp_rw [hsplit_inner]
      rw [integral_add h1_int.integral_prod_left h2_int.integral_prod_left]
      congr 1
      · rw [integral_integral_swap h1_int]
        have hftc : ∀ x : ℝ, (∫ t in I_n, u m n j * deriv (fun s ↦ φ s x) t) =
            u m n j * (φ (((n + 1 : ℕ) : ℝ) * dt m) x - φ ((n : ℝ) * dt m) x) := fun x ↦ by
          have hφx : ContDiff ℝ 1 (fun s ↦ φ s x) :=
            hφ.comp (contDiff_id.prodMk contDiff_const)
          rw [integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by
              have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
              exact mul_le_mul_of_nonneg_right this hdtm.le),
            intervalIntegral.integral_deriv_eq_sub
              (fun s _ ↦ hφx.differentiable one_ne_zero s)
              ((hφx.continuous_deriv le_rfl).intervalIntegrable _ _)]
        simp_rw [hftc, integral_const_mul]
        have hφ_slice : ContDiff ℝ 1 (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) x) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have hφ_slice0 : ContDiff ℝ 1 (fun x ↦ φ ((n : ℝ) * dt m) x) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have h1 : IntegrableOn (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) x) J_j :=
          (hφ_slice.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        have h2 : IntegrableOn (fun x ↦ φ ((n : ℝ) * dt m) x) J_j :=
          (hφ_slice0.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        rw [integral_sub h1 h2]
        dsimp only [φBar, J_j]
        field_simp [hdxm.ne']
      · simp_rw [integral_const_mul]
        rfl
    -- Combine initial + time terms via discrete IBP, then spatial IBP:
    let I_disc : ℕ → ℤ → ℝ := fun n j ↦ dt m * (φBar (n + 1) (j + 1) - φBar (n + 1) j)
    let I_cont : ℕ → ℤ → ℝ := fun n j ↦
      ∫ t in Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m),
        ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
          deriv (fun y ↦ φ t y) x
    have hres_ibp : res_m m = ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
        ((f (u m n j) - F m n j) * I_disc n j + f (u m n j) * (I_cont n j - I_disc n j)) := by
      change (∫ x : ℝ, fvSpaceApprox (dx m) (u m 0) x * φ 0 x) +
        (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, G_st t x) = _
      rw [hinit_eq, hst_eq]
      simp_rw [Finset.sum_add_distrib]
      have hswap : (∑ j ∈ Finset.Icc (-N_x) N_x, dx m * u m 0 j * φBar 0 j) +
          ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            dx m * u m n j * (φBar (n + 1) j - φBar n j) =
          ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            dt m * ((F m n j - F m n (j - 1)) * φBar (n + 1) j) := by
        rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        have hper_j : ∑ j ∈ Finset.Icc (-N_x) N_x,
            (dx m * u m 0 j * φBar 0 j + ∑ n ∈ Finset.range N_t,
              dx m * u m n j * (φBar (n + 1) j - φBar n j)) =
            ∑ j ∈ Finset.Icc (-N_x) N_x, ∑ n ∈ Finset.range N_t,
              dt m * ((F m n j - F m n (j - 1)) * φBar (n + 1) j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hteles : (dx m * u m 0 j) * φBar 0 j +
              ∑ n ∈ Finset.range N_t, (dx m * u m n j) * (φBar (n + 1) j - φBar n j) =
              (dx m * u m N_t j) * φBar N_t j -
                ∑ n ∈ Finset.range N_t, (dx m * u m (n + 1) j - dx m * u m n j) *
                  φBar (n + 1) j :=
            sum_range_time_ibp (fun n ↦ dx m * u m n j) (fun n ↦ φBar n j) N_t
          rw [hteles, hφBar_Nt j, mul_zero, zero_sub, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hu1 := hupd m n j
          rw [conservativeUpdate_def, smul_eq_mul] at hu1
          rw [hu1]
          field_simp [hdxm.ne']
          ring
        rw [hper_j, Finset.sum_comm]
      have hflux_ibp : ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
          dt m * ((F m n j - F m n (j - 1)) * φBar (n + 1) j) =
          ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x, (- F m n j * I_disc n j) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.mul_sum,
          sum_Icc_flux_ibp (F m n) (φBar (n + 1)) (by omega)
            (hφBar_left (n + 1)) (hφBar_right (n + 1) N_x le_rfl)
            (hφBar_right (n + 1) (N_x + 1) (by omega)),
          mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [I_disc]
        ring
      have hadd_all : ((∑ j ∈ Finset.Icc (-N_x) N_x, dx m * u m 0 j * φBar 0 j) +
            ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
              dx m * u m n j * (φBar (n + 1) j - φBar n j)) +
          ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x, f (u m n j) * I_cont n j =
          ∑ n ∈ Finset.range N_t, ∑ j ∈ Finset.Icc (-N_x) N_x,
            ((f (u m n j) - F m n j) * I_disc n j +
              f (u m n j) * (I_cont n j - I_disc n j)) := by
        rw [hswap, hflux_ibp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simpa only [add_assoc, Finset.sum_add_distrib] using hadd_all
    -- Bound `|I_disc n j| ≤ M_grad * dt m * dx m` and
    -- `|I_cont n j - I_disc n j| ≤ 2 * δ_x * dt m * dx m`:
    have hIdisc_bd : ∀ n j, |I_disc n j| ≤ M_grad * dt m * dx m := fun n j ↦ by
      dsimp only [I_disc, φBar]
      have hshift : ∫ x in Set.Ico (cellLeftEdge (dx m) (j + 1)) (cellRightEdge (dx m) (j + 1)),
            φ (((n + 1 : ℕ) : ℝ) * dt m) x =
          ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) := by
        have hl : cellLeftEdge (dx m) (j + 1) = cellLeftEdge (dx m) j + dx m := by
          rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]; ring
        have hr : cellRightEdge (dx m) (j + 1) = cellRightEdge (dx m) j + dx m := by
          rw [cellRightEdge_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
        rw [hl, hr]
        exact integral_Ico_add_right _ (cellLeftEdge_lt_cellRightEdge hdxm j).le (dx m)
      have hφ_slice : ContDiff ℝ 1 (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) x) :=
        hφ.comp (contDiff_const.prodMk contDiff_id)
      have h1 : IntegrableOn (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m))
          (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) :=
        ((hφ_slice.continuous.comp
          (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ico_subset_Icc_self
      have h2 : IntegrableOn (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) x)
          (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)) :=
        (hφ_slice.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self
      have hrew : ((dx m)⁻¹ * ∫ x in Set.Ico (cellLeftEdge (dx m) (j + 1))
              (cellRightEdge (dx m) (j + 1)), φ (((n + 1 : ℕ) : ℝ) * dt m) x) -
            ((dx m)⁻¹ * ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
              φ (((n + 1 : ℕ) : ℝ) * dt m) x) =
          (dx m)⁻¹ * ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
              φ (((n + 1 : ℕ) : ℝ) * dt m) x) := by
        rw [hshift, ← mul_sub (dx m)⁻¹, ← integral_sub h1 h2]
      rw [hrew, abs_mul, abs_mul, abs_of_pos hdtm, abs_of_pos (inv_pos.mpr hdxm)]
      have hint_abs : |∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
              φ (((n + 1 : ℕ) : ℝ) * dt m) x)| ≤ dx m * (M_grad * dx m) := by
        have hle := norm_integral_le_integral_norm
          (f := fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
            φ (((n + 1 : ℕ) : ℝ) * dt m) x)
          (μ := volume.restrict (Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)))
        have hmono : ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            |φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
              φ (((n + 1 : ℕ) : ℝ) * dt m) x| ≤
            ∫ _ in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
              M_grad * dx m := by
          refine setIntegral_mono_on (h1.sub h2).abs
            (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico fun x _ ↦ ?_
          have hlip := hφ_lip (((n + 1 : ℕ) : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) x
          simpa [abs_of_pos hdxm, max_eq_right hdxm.le] using hlip
        have hc : ∫ _ in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
              M_grad * dx m = dx m * (M_grad * dx m) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
            (cellLeftEdge_lt_cellRightEdge hdxm j).le, cellRightEdge_sub_cellLeftEdge]
        have hle' : |∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
              (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                φ (((n + 1 : ℕ) : ℝ) * dt m) x)| ≤
            ∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
              |φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                φ (((n + 1 : ℕ) : ℝ) * dt m) x| := by
          simpa [Real.norm_eq_abs] using hle
        exact hle'.trans (hmono.trans_eq hc)
      calc dt m * ((dx m)⁻¹ * |∫ x in Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j),
            (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
              φ (((n + 1 : ℕ) : ℝ) * dt m) x)|)
          ≤ dt m * ((dx m)⁻¹ * (dx m * (M_grad * dx m))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hdxm.le))
              hdtm.le
        _ = M_grad * dt m * dx m := by field_simp [hdxm.ne']
    have hIdiff_bd : ∀ n j, |I_cont n j - I_disc n j| ≤ 2 * δ_x * dt m * dx m := fun n j ↦ by
      let I_n := Set.Ico ((n : ℝ) * dt m) (((n + 1 : ℕ) : ℝ) * dt m)
      let J_j := Set.Ico (cellLeftEdge (dx m) j) (cellRightEdge (dx m) j)
      let I_mid : ℝ := dt m * ∫ x in J_j,
        deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x
      have hmid_eq : I_mid = ∫ _ in I_n, ∫ x in J_j,
          deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by
          have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          exact mul_le_mul_of_nonneg_right this hdtm.le)]
        dsimp only [I_mid]; push_cast; ring
      have htri : |I_cont n j - I_disc n j| ≤ |I_cont n j - I_mid| + |I_mid - I_disc n j| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_sub_le (I_cont n j) I_mid (I_disc n j)
      have hpart1 : |I_cont n j - I_mid| ≤ δ_x * dt m * dx m := by
        rw [hmid_eq]
        have hi1 : IntegrableOn (fun t ↦ ∫ x in J_j, deriv (fun y ↦ φ t y) x) I_n := by
          have hp : Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ p.1 y) p.2)
              ((volume.restrict I_n).prod (volume.restrict J_j)) := by
            rw [Measure.prod_restrict]
            exact (hdx_cont.continuousOn.integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
          exact hp.integral_prod_left
        have hi2 : IntegrableOn
            (fun _ : ℝ ↦ ∫ x in J_j, deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) I_n :=
          integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        rw [← integral_sub hi1 hi2]
        have hle1 : |∫ t in I_n, ((∫ x in J_j, deriv (fun y ↦ φ t y) x) -
              (∫ x in J_j, deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x))| ≤
            ∫ t in I_n, |(∫ x in J_j, deriv (fun y ↦ φ t y) x) -
              (∫ x in J_j, deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun t ↦ (∫ x in J_j, deriv (fun y ↦ φ t y) x) -
              (∫ x in J_j, deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x))
            (μ := volume.restrict I_n)
        have hinner : ∀ t ∈ I_n, |(∫ x in J_j, deriv (fun y ↦ φ t y) x) -
              (∫ x in J_j, deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x)| ≤
            dx m * δ_x := fun t ht ↦ by
          have hj1 : IntegrableOn (fun x ↦ deriv (fun y ↦ φ t y) x) J_j :=
            ((hdx_cont.comp (continuous_const.prodMk
              continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ico_subset_Icc_self
          have hj2 : IntegrableOn
              (fun x ↦ deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) J_j :=
            ((hdx_cont.comp (continuous_const.prodMk
              continuous_id)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ico_subset_Icc_self
          rw [← integral_sub hj1 hj2]
          have hle2 : |∫ x in J_j, (deriv (fun y ↦ φ t y) x -
                deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x)| ≤
              ∫ x in J_j, |deriv (fun y ↦ φ t y) x -
                deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun x ↦ deriv (fun y ↦ φ t y) x -
                deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x)
              (μ := volume.restrict J_j)
          have hmono : ∫ x in J_j, |deriv (fun y ↦ φ t y) x -
                deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x| ≤
              ∫ _ in J_j, δ_x := by
            refine setIntegral_mono_on (hj1.sub hj2).abs
              (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ico fun x _ ↦ ?_
            have hdist : dist (t, x) ((((n + 1 : ℕ) : ℝ) * dt m), x) < ρ_x := by
              rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
              have h1 : t < ((n + 1 : ℕ) : ℝ) * dt m := ht.2
              have h2 : ((n + 1 : ℕ) : ℝ) * dt m - t ≤ dt m := by
                have := ht.1; push_cast; linarith
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)]
              exact h2.trans_lt hdtρ
            exact (hρx hdist).le
          have hc : ∫ _ in J_j, δ_x = dx m * δ_x := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
              (cellLeftEdge_lt_cellRightEdge hdxm j).le, cellRightEdge_sub_cellLeftEdge]
          exact hle2.trans (hmono.trans_eq hc)
        have hmono_t : ∫ t in I_n, |(∫ x in J_j, deriv (fun y ↦ φ t y) x) -
              (∫ x in J_j, deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x)| ≤
            ∫ _ in I_n, (dx m * δ_x) :=
          setIntegral_mono_on (hi1.sub hi2).abs
            (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ico hinner
        have hct : ∫ _ in I_n, (dx m * δ_x) = dt m * (dx m * δ_x) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by
            have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            exact mul_le_mul_of_nonneg_right this hdtm.le)]
          push_cast; ring
        exact hle1.trans (hmono_t.trans_eq (by rw [hct]; ring))
      have hpart2 : |I_mid - I_disc n j| ≤ δ_x * dt m * dx m := by
        have hshift : ∫ x in Set.Ico (cellLeftEdge (dx m) (j + 1)) (cellRightEdge (dx m) (j + 1)),
              φ (((n + 1 : ℕ) : ℝ) * dt m) x =
            ∫ x in J_j, φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) := by
          have hl : cellLeftEdge (dx m) (j + 1) = cellLeftEdge (dx m) j + dx m := by
            rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]; ring
          have hr : cellRightEdge (dx m) (j + 1) = cellRightEdge (dx m) j + dx m := by
            rw [cellRightEdge_def, cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
          rw [hl, hr]
          exact integral_Ico_add_right _ (cellLeftEdge_lt_cellRightEdge hdxm j).le (dx m)
        have hφ_slice : ContDiff ℝ 1 (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) x) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have h1 : IntegrableOn (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m)) J_j :=
          ((hφ_slice.continuous.comp
            (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Set.Ico_subset_Icc_self
        have h2 : IntegrableOn (fun x ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) x) J_j :=
          (hφ_slice.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        have h3 : IntegrableOn
            (fun x ↦ dx m * deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) J_j :=
          ((continuous_const.mul (hdx_cont.comp (continuous_const.prodMk
            continuous_id))).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ico_subset_Icc_self
        have hrew : I_mid - I_disc n j = dt m * (dx m)⁻¹ *
            ∫ x in J_j, ((dx m * deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) -
              (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                φ (((n + 1 : ℕ) : ℝ) * dt m) x)) := by
          have h12 : IntegrableOn (fun x ↦
              φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                φ (((n + 1 : ℕ) : ℝ) * dt m) x) J_j := h1.sub h2
          dsimp only [I_mid, I_disc, φBar]
          rw [hshift, integral_sub h3 h12, integral_const_mul]
          field_simp [hdxm.ne']
          dsimp only [J_j]
          congr 1
          simp_rw [mul_comm (dt m) (((n + 1 : ℕ) : ℝ))]
          exact (integral_sub h1 h2).symm
        rw [hrew, abs_mul, abs_mul, abs_of_pos hdtm, abs_of_pos (inv_pos.mpr hdxm)]
        have hle_j : |∫ x in J_j, ((dx m * deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) -
              (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                φ (((n + 1 : ℕ) : ℝ) * dt m) x))| ≤
            dx m * (dx m * δ_x) := by
          have hle2 : |∫ x in J_j, ((dx m * deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) -
                (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                  φ (((n + 1 : ℕ) : ℝ) * dt m) x))| ≤
              ∫ x in J_j, |(dx m * deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) -
                (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                  φ (((n + 1 : ℕ) : ℝ) * dt m) x)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun x ↦ dx m * deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x -
                (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                  φ (((n + 1 : ℕ) : ℝ) * dt m) x))
              (μ := volume.restrict J_j)
          have hmono : ∫ x in J_j, |(dx m * deriv (fun y ↦ φ (((n + 1 : ℕ) : ℝ) * dt m) y) x) -
                (φ (((n + 1 : ℕ) : ℝ) * dt m) (x + dx m) -
                  φ (((n + 1 : ℕ) : ℝ) * dt m) x)| ≤
              ∫ _ in J_j, (dx m * δ_x) := by
            refine setIntegral_mono_on (h3.sub (h1.sub h2)).abs
              (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ico fun x _ ↦ ?_
            rw [abs_sub_comm]
            refine abs_sub_add_sub_dx_mul_deriv_le
              (hφ.comp (contDiff_const.prodMk contDiff_id)) hdxm fun y hy ↦ ?_
            have hdist : dist ((((n + 1 : ℕ) : ℝ) * dt m), y)
                ((((n + 1 : ℕ) : ℝ) * dt m), x) < ρ_x := by
              simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
                abs_of_nonneg (sub_nonneg.mpr hy.1), max_eq_right (sub_nonneg.mpr hy.1)]
              exact (show y - x ≤ dx m by linarith [hy.2]).trans_lt hdxρ
            exact (hρx hdist).le
          have hc : ∫ _ in J_j, (dx m * δ_x) = dx m * (dx m * δ_x) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
              (cellLeftEdge_lt_cellRightEdge hdxm j).le, cellRightEdge_sub_cellLeftEdge]
          exact hle2.trans (hmono.trans_eq hc)
        calc dt m * (dx m)⁻¹ * |∫ x in J_j, _|
            ≤ dt m * (dx m)⁻¹ * (dx m * (dx m * δ_x)) :=
              mul_le_mul_of_nonneg_left hle_j (mul_nonneg hdtm.le (inv_nonneg.mpr hdxm.le))
          _ = δ_x * dt m * dx m := by field_simp [hdxm.ne']
      calc |I_cont n j - I_disc n j|
          ≤ |I_cont n j - I_mid| + |I_mid - I_disc n j| := htri
        _ ≤ δ_x * dt m * dx m + δ_x * dt m * dx m := add_le_add hpart1 hpart2
        _ = 2 * δ_x * dt m * dx m := by ring
    -- Bound the grid area `(N_t * dt m) * ((2 * N_x + 1) * dx m) ≤ area_bd`:
    have hNt_area : (N_t : ℝ) * dt m ≤ R_p + 2 := by
      have hceil : (Nat.ceil (R_p / dt m) : ℝ) < R_p / dt m + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hRp_pos.le hdtm.le)
      calc (N_t : ℝ) * dt m
          = ((Nat.ceil (R_p / dt m) : ℝ) + 1) * dt m := by dsimp [N_t]; push_cast; ring
        _ ≤ (R_p / dt m + 2) * dt m := mul_le_mul_of_nonneg_right (by linarith) hdtm.le
        _ = R_p + 2 * dt m := by field_simp [hdtm.ne']
        _ ≤ R_p + 2 := by linarith
    have hNx_area : ((Finset.Icc (-N_x) N_x).card : ℝ) * dx m ≤ 2 * R_p + 7 := by
      have hcard_z : ((Finset.Icc (-N_x) N_x).card : ℤ) = 2 * N_x + 1 := by
        rw [Int.card_Icc]; omega
      have hcard : ((Finset.Icc (-N_x) N_x).card : ℝ) = 2 * (N_x : ℝ) + 1 := by
        exact_mod_cast hcard_z
      have hceil : (⌈R_p / dx m⌉ : ℝ) < R_p / dx m + 1 := Int.ceil_lt_add_one _
      calc ((Finset.Icc (-N_x) N_x).card : ℝ) * dx m
          = (2 * ((⌈R_p / dx m⌉ : ℝ) + 2) + 1) * dx m := by
            rw [hcard]; dsimp [N_x]; push_cast; ring
        _ ≤ (2 * (R_p / dx m + 3) + 1) * dx m := mul_le_mul_of_nonneg_right (by linarith) hdxm.le
        _ = 2 * R_p + 7 * dx m := by field_simp [hdxm.ne']; ring
        _ ≤ 2 * R_p + 7 := by linarith
    have harea_sum : ∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m ≤
        area_bd := by
      simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (N_t : ℝ) * (((Finset.Icc (-N_x) N_x).card : ℝ) * (dt m * dx m))
          = ((N_t : ℝ) * dt m) * (((Finset.Icc (-N_x) N_x).card : ℝ) * dx m) := by ring
        _ ≤ (R_p + 2) * (2 * R_p + 7) :=
            mul_le_mul hNt_area hNx_area (by positivity) (by positivity)
    -- Final bound on `|res_m m|`:
    have hterm_bd : |res_m m| ≤
        M_grad * (∑ n ∈ Finset.range N_t, dt m *
          ∑ j ∈ Finset.Icc (-N_x) N_x, dx m * err m n j) +
        (2 * M_f * δ_x) * (∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m) := by
      rw [hres_ibp]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ n, |∑ j ∈ Finset.Icc (-N_x) N_x,
            ((f (u m n j) - F m n j) * I_disc n j + f (u m n j) * (I_cont n j - I_disc n j))| ≤
          M_grad * (dt m * ∑ j ∈ Finset.Icc (-N_x) N_x, dx m * err m n j) +
            (2 * M_f * δ_x) * ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m := fun n ↦ by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h2 : ∀ j, |(f (u m n j) - F m n j) * I_disc n j +
              f (u m n j) * (I_cont n j - I_disc n j)| ≤
            M_grad * (dt m * (dx m * err m n j)) + (2 * M_f * δ_x) * (dt m * dx m) := fun j ↦ by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_sub_comm]
            have hfc := hF_cons m n j
            have hid := hIdisc_bd n j
            calc |F m n j - f (u m n j)| * |I_disc n j|
                ≤ err m n j * (M_grad * dt m * dx m) :=
                  mul_le_mul hfc hid (abs_nonneg _) (herr_nonneg m n j)
              _ = M_grad * (dt m * (dx m * err m n j)) := by ring
          · rw [abs_mul]
            have hfb := hf_bdd _ (hu_bdd m n j)
            have hid := hIdiff_bd n j
            calc |f (u m n j)| * |I_cont n j - I_disc n j|
                ≤ M_f * (2 * δ_x * dt m * dx m) :=
                  mul_le_mul hfb hid (abs_nonneg _) hMf_nonneg
              _ = (2 * M_f * δ_x) * (dt m * dx m) := by ring
        calc ∑ j ∈ Finset.Icc (-N_x) N_x, |(f (u m n j) - F m n j) * I_disc n j +
                f (u m n j) * (I_cont n j - I_disc n j)|
            ≤ ∑ j ∈ Finset.Icc (-N_x) N_x,
                (M_grad * (dt m * (dx m * err m n j)) + (2 * M_f * δ_x) * (dt m * dx m)) :=
              Finset.sum_le_sum fun j _ ↦ h2 j
          _ = M_grad * (dt m * ∑ j ∈ Finset.Icc (-N_x) N_x, dx m * err m n j) +
                (2 * M_f * δ_x) * ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc ∑ n ∈ Finset.range N_t, |∑ j ∈ Finset.Icc (-N_x) N_x, _|
          ≤ ∑ n ∈ Finset.range N_t,
              (M_grad * (dt m * ∑ j ∈ Finset.Icc (-N_x) N_x, dx m * err m n j) +
                (2 * M_f * δ_x) * ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m) :=
            Finset.sum_le_sum fun n _ ↦ h1 n
        _ = M_grad * (∑ n ∈ Finset.range N_t, dt m *
              ∑ j ∈ Finset.Icc (-N_x) N_x, dx m * err m n j) +
            (2 * M_f * δ_x) *
              (∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpart_err : M_grad * (∑ n ∈ Finset.range N_t, dt m *
        ∑ j ∈ Finset.Icc (-N_x) N_x, dx m * err m n j) ≤ ε / 3 := by
      have h1 : M_grad * (∑ n ∈ Finset.range (Nat.ceil (R_p / dt m) + 1), dt m *
          ∑ j ∈ Finset.Icc (-⌈R_p / dx m⌉ - 2) (⌈R_p / dx m⌉ + 2), dx m * err m n j) ≤
          M_grad * (ε / (3 * M_grad)) := mul_le_mul_of_nonneg_left herrm.le hM_grad_pos.le
      have h2 : M_grad * (ε / (3 * M_grad)) = ε / 3 := by field_simp [hM_grad_pos.ne']
      have hNx_eq : (-⌈R_p / dx m⌉ - 2 : ℤ) = -N_x := by dsimp [N_x]; omega
      simpa only [N_t, N_x, hNx_eq, h2] using h1
    have harea_nonneg : 0 ≤ ∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg hdtm.le hdxm.le
    have hpart_area : (2 * M_f * δ_x) *
        (∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m) ≤ ε / 3 := by
      calc (2 * M_f * δ_x) *
            (∑ n ∈ Finset.range N_t, ∑ _ ∈ Finset.Icc (-N_x) N_x, dt m * dx m)
          ≤ (2 * (M_f + 1) * δ_x) * area_bd :=
            mul_le_mul (by nlinarith [hδx_pos]) harea_sum harea_nonneg (by positivity)
        _ = ε / 3 := by
            dsimp only [δ_x]
            field_simp [(by positivity : M_f + 1 ≠ 0)]
            norm_num
    linarith [hterm_bd, hpart_err, hpart_area]
  have hres_eps := Metric.tendsto_nhds.mp hres_tendsto (ε / 3) (by positivity)
  obtain ⟨m, hm1, hm2⟩ := (hres_small.and hres_eps).exists
  rw [Real.dist_eq] at hm2
  have htri : |L_weak| ≤ |L_weak - res_m m| + |res_m m| := by
    simpa [abs_sub_comm L_weak (res_m m)] using abs_add_le (L_weak - res_m m) (res_m m)
  rw [abs_sub_comm L_weak] at htri
  linarith [hm1, hm2]

end WeakConvergence1D

end NumericalAnalysis.FiniteVolume
