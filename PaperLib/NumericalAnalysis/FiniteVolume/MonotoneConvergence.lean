module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import PaperLib.NumericalAnalysis.FiniteVolume.CrandallTartarFlux
public import PaperLib.NumericalAnalysis.FiniteVolume.GridReconstruction

import PaperLib.NumericalAnalysis.FiniteVolume.EntropyResidual1D
import PaperLib.NumericalAnalysis.FiniteVolume.WeakConvergence1D

/-!
# Crandall–Majda Convergence of Monotone Finite-Volume Schemes

Using the discrete Crandall–Tartar Kružkov entropy inequality
(`discrete_crandall_tartar_entropy_ineq` from
`PaperLib.NumericalAnalysis.FiniteVolume.CrandallTartarFlux`) and the discrete-to-continuous
entropy residual inequality (`entropy_residual_nonneg` from
`PaperLib.NumericalAnalysis.FiniteVolume.EntropyResidual1D`), this module establishes
Crandall–Majda convergence of monotone, consistent, locally Lipschitz, bounded-TV three-point
finite-volume schemes to 1D Kružkov entropy solutions (`TauCeti.PDE.IsKruzkovEntropySolution1D`).

## Main declarations

- `NumericalAnalysis.FiniteVolume.tendsto_isKruzkovEntropySolution1D_of_monotoneFV`:
  Crandall–Majda convergence of bounded-TV monotone finite-volume schemes to
  `TauCeti.PDE.IsKruzkovEntropySolution1D`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NumericalAnalysis.FiniteVolume

private lemma kruzkovFlux_continuous (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) :
    Continuous (TauCeti.PDE.kruzkovFlux f k) := by
  have heq : TauCeti.PDE.kruzkovFlux f k = fun s ↦ f (max s k) - f (min s k) := by
    ext s
    rw [TauCeti.PDE.kruzkovFlux_apply]
    rcases lt_or_ge s k with hlt | hge
    · rw [max_eq_right hlt.le, min_eq_left hlt.le, ite_eq_right (not_le.mpr hlt)]
    · rw [max_eq_left hge, min_eq_right hge, ite_eq_left hge]
  rw [heq]
  exact (hf.comp (continuous_id.max continuous_const)).sub
    (hf.comp (continuous_id.min continuous_const))

/-- **1D Crandall–Majda Monotone Finite-Volume Convergence Theorem**:
Let $f : \mathbb{R} \to \mathbb{R}$ be continuous and let
$u_m^{n+1}(j) = u_m^n(j) - \frac{\Delta t_m}{\Delta x_m}(F_m(u_m^n(j), u_m^n(j+1)) -
F_m(u_m^n(j-1), u_m^n(j)))$ be a monotone, consistent, locally Lipschitz, bounded-TV conservative
finite-volume scheme on $[-M_u, M_u]$ with $\Delta t_m, \Delta x_m \to 0^+$.
If the piecewise-constant reconstructions $U_m = \mathrm{fvTimeSpaceApprox}(\Delta t_m, \Delta x_m,
u_m)$ converge a.e. on $(0, \infty) \times \mathbb{R}$ to a limit $u \in L^\infty((0, \infty) \times
\mathbb{R}) \cap C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ with $u(0, \cdot) = u_0$ a.e.,
then $u$ is a 1D Kružkov entropy solution (`TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u`). -/
theorem tendsto_isKruzkovEntropySolution1D_of_monotoneFV
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    {dt dx : ℕ → ℝ} (hdt_pos : ∀ m, 0 < dt m) (hdx_pos : ∀ m, 0 < dx m)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    {M_u M_TV L_F : ℝ} (hMTV : 0 ≤ M_TV) (hLF : 0 ≤ L_F)
    {u : ℕ → ℕ → ℤ → ℝ} {F : ℕ → ℝ → ℝ → ℝ}
    (hupd : ∀ m n j, u m (n + 1) j =
      conservativeUpdate (dt m) (dx m) (u m n) (fun i ↦ F m (u m n i) (u m n (i + 1))) j)
    (hu_bdd : ∀ m n j, |u m n j| ≤ M_u)
    (hu_tv : ∀ m n, HasBoundedDiscreteTV (u m n) ∧ discreteTotalVariation (u m n) ≤ M_TV)
    (hF_diag : ∀ m x, |x| ≤ M_u → F m x x = f x)
    (hF_lip : ∀ m x₁ y₁ x₂ y₂, |x₁| ≤ M_u → |y₁| ≤ M_u → |x₂| ≤ M_u → |y₂| ≤ M_u →
      |F m x₁ y₁ - F m x₂ y₂| ≤ L_F * (|x₁ - x₂| + |y₁ - y₂|))
    (hF_mono : ∀ m, IsMonotoneThreePointOn
      (fun uL uC uR ↦ uC - (dt m / dx m) * (F m uC uR - F m uL uC)) (-M_u) M_u)
    {u₀ : ℝ → ℝ} {u_lim : ℝ → ℝ → ℝ}
    (hu_memLp : MemLp (Function.uncurry u_lim) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)))
    (hu_loc : ∀ t ≥ 0, LocallyIntegrable (u_lim t) volume)
    (hu_init : u_lim 0 =ᵐ[volume] u₀)
    (hu_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u_lim t x - u_lim t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0))
    (hu₀_tendsto : ∀ᵐ x, Tendsto (fun m ↦ fvSpaceApprox (dx m) (u m 0) x) atTop (𝓝 (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume,
      Tendsto (fun m ↦ fvTimeSpaceApprox (dt m) (dx m) (u m) p.1 p.2) atTop
        (𝓝 (u_lim p.1 p.2))) :
    TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u_lim := by
  let μ_prod : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod volume
  have hprod_eq : volume.restrict (Ioi (0 : ℝ) ×ˢ univ) = μ_prod := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hu_bdd_lim : ∀ᵐ p : ℝ × ℝ ∂μ_prod, |u_lim p.1 p.2| ≤ M_u := by
    filter_upwards [hu_tendsto] with p hp
    exact isClosed_le continuous_abs continuous_const |>.mem_of_tendsto hp
      (Eventually.of_forall fun m ↦ abs_fvTimeSpaceApprox_le (u m) (hu_bdd m) p.1 p.2)
  have hweak : IsWeakConservationSolution1D f u₀ u_lim := by
    refine tendsto_isWeakConservationSolution1D_of_conservativeFV hf_cont hdt_pos hdx_pos
      hdt_lim hdx_lim hupd hu_bdd
      (err := fun m n j ↦ L_F * |u m n (j + 1) - u m n j|)
      (fun m n j ↦ mul_nonneg hLF (abs_nonneg _))
      (fun m n j ↦ ?_) (fun R hR ↦ ?_) hu₀_tendsto hu_tendsto
    · have h1 := hF_lip m (u m n j) (u m n (j + 1)) (u m n j) (u m n j)
        (hu_bdd m n j) (hu_bdd m n (j + 1)) (hu_bdd m n j) (hu_bdd m n j)
      rw [hF_diag m (u m n j) (hu_bdd m n j), sub_self, abs_zero, zero_add] at h1
      exact h1
    · have hdom : ∀ m,
          ∑ n ∈ Finset.range (Nat.ceil (R / dt m) + 1),
            dt m * ∑ j ∈ Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2),
              dx m * (L_F * |u m n (j + 1) - u m n j|) ≤
            (R + 2 * dt m) * L_F * M_TV * dx m := fun m ↦ by
        have hdtm := hdt_pos m
        have hdxm := hdx_pos m
        have hinner : ∀ n,
            ∑ j ∈ Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2),
              dx m * (L_F * |u m n (j + 1) - u m n j|) ≤ dx m * L_F * M_TV := fun n ↦ by
          have hrew : ∑ j ∈ Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2),
              dx m * (L_F * |u m n (j + 1) - u m n j|) =
              dx m * L_F * ∑ j ∈ Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2),
                |u m n (j + 1) - u m n j| := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hdxm.le hLF)
          have hsum_le : ∑ j ∈ Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2),
              |u m n (j + 1) - u m n j| ≤ discreteTotalVariation (u m n) :=
            Summable.sum_le_tsum (Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2))
              (fun _ _ ↦ abs_nonneg _) (hu_tv m n).1
          exact hsum_le.trans (hu_tv m n).2
        have hceil : (Nat.ceil (R / dt m) : ℝ) < R / dt m + 1 := Nat.ceil_lt_add_one (by positivity)
        calc ∑ n ∈ Finset.range (Nat.ceil (R / dt m) + 1),
              dt m * ∑ j ∈ Finset.Icc (-⌈R / dx m⌉ - 2) (⌈R / dx m⌉ + 2),
                dx m * (L_F * |u m n (j + 1) - u m n j|)
            ≤ ∑ _ ∈ Finset.range (Nat.ceil (R / dt m) + 1),
                dt m * (dx m * L_F * M_TV) :=
              Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hinner n) hdtm.le
          _ = (((Nat.ceil (R / dt m) : ℝ) + 1) * dt m) * L_F * M_TV * dx m := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ (R + 2 * dt m) * L_F * M_TV * dx m := by
              have hNt : ((Nat.ceil (R / dt m) : ℝ) + 1) * dt m ≤ R + 2 * dt m := by
                calc ((Nat.ceil (R / dt m) : ℝ) + 1) * dt m
                    ≤ (R / dt m + 2) * dt m := mul_le_mul_of_nonneg_right (by linarith) hdtm.le
                  _ = R + 2 * dt m := by field_simp [hdtm.ne']
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hNt hLF) hMTV) hdxm.le
      have hlim_zero : Tendsto (fun m ↦ (R + 2 * dt m) * L_F * M_TV * dx m) atTop (𝓝 0) := by
        have h : Tendsto (fun m ↦ (R + 2 * dt m) * L_F * M_TV * dx m) atTop
            (𝓝 ((R + 2 * 0) * L_F * M_TV * 0)) :=
          (((tendsto_const_nhds.add (tendsto_const_nhds.mul hdt_lim)).mul
            tendsto_const_nhds).mul tendsto_const_nhds).mul hdx_lim
        simpa using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_zero
        (fun m ↦ Finset.sum_nonneg fun n _ ↦ mul_nonneg (hdt_pos m).le
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hdx_pos m).le
            (mul_nonneg hLF (abs_nonneg _)))) hdom
  refine ⟨hu_memLp, hu_loc, hu_init, hu_cont, ?_⟩
  have hloc_u : LocallyIntegrableOn (Function.uncurry u_lim) (Ioi (0 : ℝ) ×ˢ univ) volume := by
    intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.prod isOpen_univ) p hp
    let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
    have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hres : (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)).restrict K = volume.restrict K :=
      Measure.restrict_restrict_of_subset hK_sub
    have hmemK : MemLp (Function.uncurry u_lim) ∞ (volume.restrict K) := by
      rw [← hres]; exact hu_memLp.restrict K
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall p (r / 2)).measure_lt_top⟩
    exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
      hmemK.integrable le_top⟩
  have hloc_fu : LocallyIntegrableOn (f ∘ Function.uncurry u_lim) (Ioi (0 : ℝ) ×ˢ univ) volume := by
    intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.prod isOpen_univ) p hp
    let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
    have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    obtain ⟨M_f, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
    have haesm : AEStronglyMeasurable (f ∘ Function.uncurry u_lim) (volume.restrict K) :=
      hf_cont.comp_aestronglyMeasurable
        (hloc_u.aestronglyMeasurable.mono_measure (Measure.restrict_mono hK_sub le_rfl))
    have hae_bd : ∀ᵐ q ∂volume.restrict K, ‖(f ∘ Function.uncurry u_lim) q‖ ≤ max M_f 0 := by
      have hae_K : ∀ᵐ q ∂volume.restrict K, |u_lim q.1 q.2| ≤ M_u := by
        have h1 : ∀ᵐ q ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u_lim q.1 q.2| ≤ M_u := by
          rwa [hprod_eq]
        exact (ae_restrict_iff' measurableSet_closedBall).mpr
          ((ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).mp h1 |>.mono
            fun q hq hqK ↦ hq (hK_sub hqK))
      filter_upwards [hae_K] with q hq
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact (hMf (u_lim q.1 q.2) (abs_le.mp hq)).trans (le_max_left _ _)
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall p (r / 2)).measure_lt_top⟩
    exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
      Integrable.of_bound haesm (max M_f 0) hae_bd⟩
  refine ⟨hloc_u, hloc_fu, fun k φ hφ ↦ ?_⟩
  let ψ : ℝ → ℝ → ℝ := Function.curry φ
  have hψ_c1 : ContDiff ℝ 1 φ := hφ.1.1.of_le (by exact_mod_cast le_top)
  have hψ_supp : HasCompactSupport (Function.uncurry ψ) := hφ.1.2.1
  have hψ0 : ∀ x, ψ 0 x = 0 := fun x ↦ test_zero_on_boundary_of_isNonnegSmoothCompactTestOn hφ x
  have hdt_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
        fun p ↦ fderiv ℝ φ p (1, 0) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hψ_c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv
    rw [heq]
    exact (hψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) =
        fun p ↦ fderiv ℝ φ p (0, 1) := funext fun ⟨t, x⟩ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ (t, w)) ((0 : ℝ), 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact ((hψ_c1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv
    rw [heq]
    exact (hψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨R_p, hRp_pos, hRp⟩ : ∃ R_p > 0, ∀ p ∈ tsupport φ, ‖p‖ < R_p := by
    obtain ⟨R, hR⟩ := hφ.1.2.1.isBounded.subset_ball (0 : ℝ × ℝ)
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun p hp ↦ ?_⟩
    have hp' := hR hp
    rw [Metric.mem_ball, dist_zero_right] at hp'
    exact hp'.trans_le (le_max_left _ _)
  have hdt_supp : HasCompactSupport fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1 :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun p hne ↦ by
      by_contra hnot
      have hev : (fun s ↦ φ (s, p.2)) =ᶠ[𝓝 p.1] (0 : ℝ → ℝ) := by
        have hopen : IsOpen {s : ℝ | (s, p.2) ∉ Metric.closedBall (0 : ℝ × ℝ) R_p} :=
          Metric.isClosed_closedBall.isOpen_compl.preimage
            (show Continuous fun s : ℝ ↦ (s, p.2) from continuous_id.prodMk continuous_const)
        filter_upwards [hopen.mem_nhds hnot] with s hs
        by_contra hφne
        have hlt := hRp (s, p.2) (subset_tsupport _ (Function.mem_support.mpr hφne))
        exact hs (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hlt.le))
      exact hne (hev.deriv_eq.trans (deriv_const p.1 0))
  have hdx_supp : HasCompactSupport fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2 :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_p) fun p hne ↦ by
      by_contra hnot
      have hev : (fun w ↦ φ (p.1, w)) =ᶠ[𝓝 p.2] (0 : ℝ → ℝ) := by
        have hopen : IsOpen {w : ℝ | (p.1, w) ∉ Metric.closedBall (0 : ℝ × ℝ) R_p} :=
          Metric.isClosed_closedBall.isOpen_compl.preimage
            (show Continuous fun w : ℝ ↦ (p.1, w) from continuous_const.prodMk continuous_id)
        filter_upwards [hopen.mem_nhds hnot] with w hw
        by_contra hφne
        have hlt := hRp (p.1, w) (subset_tsupport _ (Function.mem_support.mpr hφne))
        exact hw (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hlt.le))
      exact hne (hev.deriv_eq.trans (deriv_const p.2 0))
  have hdt_int : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (hdt_cont.integrable_of_hasCompactSupport hdt_supp).integrableOn
  have hdx_int : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (hdx_cont.integrable_of_hasCompactSupport hdx_supp).integrableOn
  obtain ⟨M_f, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  have hint1 : IntegrableOn (fun p : ℝ × ℝ ↦
      u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
    have hae_u : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ‖u_lim p.1 p.2‖ ≤ M_u := by
      rw [hprod_eq]; simpa [Real.norm_eq_abs] using hu_bdd_lim
    have hae_fu : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
        ‖f (u_lim p.1 p.2)‖ ≤ max M_f 0 := by
      filter_upwards [hae_u] with p hp
      rw [Real.norm_eq_abs] at hp ⊢
      exact (hMf (u_lim p.1 p.2) (abs_le.mp hp)).trans (le_max_left _ _)
    exact (hdt_int.bdd_mul hloc_u.aestronglyMeasurable hae_u).add
      (hdx_int.bdd_mul hloc_fu.aestronglyMeasurable hae_fu)
  have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦
      k * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f k * deriv (fun w ↦ φ (p.1, w)) p.2) (Ioi (0 : ℝ) ×ˢ univ) :=
    (hdt_int.const_mul k).add (hdx_int.const_mul (f k))
  have hint1_prod : Integrable (fun p : ℝ × ℝ ↦
      u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) μ_prod := by
    simpa [IntegrableOn, ← hprod_eq] using hint1
  have hint2_prod : Integrable (fun p : ℝ × ℝ ↦
      k * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f k * deriv (fun w ↦ φ (p.1, w)) p.2) μ_prod := by
    simpa [IntegrableOn, ← hprod_eq] using hint2
  have hweak_prod_u : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) = 0 := by
    rw [hprod_eq, integral_prod _ hint1_prod]
    have h0 := hweak.2.2.2 ψ hψ_c1 hψ_supp
    simp only [hψ0, mul_zero, integral_zero, zero_add] at h0
    exact h0
  have hweak_prod_k : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (k * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f k * deriv (fun w ↦ φ (p.1, w)) p.2) = 0 := by
    rw [hprod_eq, integral_prod _ hint2_prod]
    have h0 := (isWeakConservationSolution1D_const f k).2.2.2 ψ hψ_c1 hψ_supp
    simp only [hψ0, mul_zero, integral_zero, zero_add] at h0
    exact h0
  by_cases hk_in : k ∈ Set.Icc (-M_u) M_u
  · refine entropy_residual_nonneg (η := fun s ↦ |s - k|) (q := TauCeti.PDE.kruzkovFlux f k)
      (G := fun m n j ↦ crandallTartarFlux (F m) k (u m n j) (u m n (j + 1)))
      ((continuous_id.sub continuous_const).abs)
      (kruzkovFlux_continuous f hf_cont k) hdt_pos hdx_pos hdt_lim hdx_lim hMTV
      (mul_nonneg zero_le_two hLF) hu_bdd hu_tv (fun m n j ↦ ?_) (fun m n j ↦ ?_)
      hu_memLp hu_tendsto hφ
    · exact abs_crandallTartarFlux_sub_kruzkovFlux_le (hF_diag m) (hF_lip m)
        (abs_le.mpr hk_in) (hu_bdd m n j) (hu_bdd m n (j + 1))
    · have h1 := discrete_crandall_tartar_entropy_ineq (hF_mono m) hk_in
        (abs_le.mp (hu_bdd m n (j - 1))) (abs_le.mp (hu_bdd m n j))
        (abs_le.mp (hu_bdd m n (j + 1)))
      have hu_eq : u m (n + 1) j = u m n j - (dt m / dx m) *
          (F m (u m n j) (u m n (j + 1)) - F m (u m n (j - 1)) (u m n j)) := by
        simpa [conservativeUpdate_def] using hupd m n j
      rw [← hu_eq] at h1
      simpa only [sub_add_cancel] using h1
  · have hMu : 0 ≤ M_u := (abs_nonneg (u 0 0 0)).trans (hu_bdd 0 0 0)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hk_in
    have hae_eq : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
        (|Function.uncurry u_lim p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux f k (Function.uncurry u_lim p) * deriv (fun w ↦ φ (p.1, w)) p.2) =
        if k < -M_u then
          (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) -
          (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2)
        else
          (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2) -
          (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) := by
      have h1 : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), |u_lim p.1 p.2| ≤ M_u := by
        rwa [hprod_eq]
      filter_upwards [h1] with p hp
      have hb := abs_le.mp hp
      dsimp only [Function.uncurry]
      rcases hk_in with hlt | hgt
      · rw [ite_eq_left hlt]
        have hle : k ≤ u_lim p.1 p.2 := by linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hle), TauCeti.PDE.kruzkovFlux_apply, ite_eq_left hle]
        ring
      · have hnlt : ¬ k < -M_u := not_lt.mpr (by linarith)
        rw [ite_eq_right hnlt]
        have hlt' : u_lim p.1 p.2 < k := by linarith
        rw [abs_of_nonpos (sub_nonpos.mpr hlt'.le), TauCeti.PDE.kruzkovFlux_apply,
          ite_eq_right (not_le.mpr hlt')]
        ring
    rw [integral_congr_ae hae_eq]
    rcases hk_in with hlt | hgt
    · have heq_fn : (fun p : ℝ × ℝ ↦
          if k < -M_u then
            (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
              f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) -
            (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2)
          else
            (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2) -
            (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
              f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2)) =
        fun p : ℝ × ℝ ↦
          (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) -
          (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2) :=
        funext fun _ ↦ ite_eq_left hlt
      rw [heq_fn, integral_sub hint1 hint2, hweak_prod_u, hweak_prod_k, sub_zero]
    · have hnlt : ¬ k < -M_u := not_lt.mpr (by linarith)
      have heq_fn : (fun p : ℝ × ℝ ↦
          if k < -M_u then
            (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
              f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) -
            (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2)
          else
            (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2) -
            (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
              f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2)) =
        fun p : ℝ × ℝ ↦
          (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun w ↦ φ (p.1, w)) p.2) -
          (u_lim p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            f (u_lim p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) :=
        funext fun _ ↦ ite_eq_right hnlt
      rw [heq_fn, integral_sub hint2 hint1, hweak_prod_k, hweak_prod_u, sub_zero]

end NumericalAnalysis.FiniteVolume
