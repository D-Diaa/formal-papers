module

public import PaperLib.Analysis.ODE.WeightedRadialRobin.Sturm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First and Second Robin Eigenvalues for Singular Weighted Radial Sturm–Liouville Equations

This module establishes existence, uniqueness, monotonicity, and Picone variational
characterizations for the lowest Robin eigenvalues of the singular weighted radial Sturm–Liouville
problem on $(0, R]$:
$$w''(r) + \left(\frac{m - 1}{r} + h'(r)\right) w'(r)
  + \left(\lambda - \frac{\ell(\ell + m - 2)}{r^2}\right) w(r) = 0, \qquad
  w'(R) + \alpha w(R) = 0,$$
for integer dimension $m \ge 1$, radius $R > 0$, spherical harmonic degree $\ell \in \mathbb{N}$,
Robin boundary parameter $\alpha \in \mathbb{R}$, and radial weight $h \in C^1([0, R])$.

## Main declarations

* `ODE.weightedRadialRobinFirstEig`, `ODE.weightedRadialRobinFirstEig_lt_dirichlet`,
  `ODE.weightedRadialRobinFirstEig_spec`, `ODE.weightedRadialRobinFirstEig_unique`:
  canonical first Robin eigenvalue $\mu_1(\ell) < \lambda_D(\ell)$ and uniqueness of positive
  regular Robin eigenfunctions.
* `ODE.weightedRadialRobin_rayleigh_le_of_first`, `ODE.weightedRadialRobin_first_eig_strictMono`,
  `ODE.exists_first_weightedRadialRobin_sol`: Picone variational characterization on $(0, R]$,
  strict monotonicity $\ell_1 < \ell_2 \implies \mu_1(\ell_1) < \mu_1(\ell_2)$ for all $m \ge 1$,
  and bundled existence of the ground-state eigenpair $(\mu_1, w)$.
* `ODE.exists_second_radial_robin_sol`: existence of the second $\ell = 0$ Robin eigenpair
  $(\tau_2, f)$ with $\tau_1 < \tau_2$, unique interior node $a \in (0, R)$, spectral gap
  $(\tau_1, \tau_2)$ free of $\ell = 0$ eigenvalues, and nodal-domain Picone inequality on
  $w_1^\perp$.
* `ODE.weightedRadialRobin_unit_interval_witnesses`, `ODE.not_isWeightedRadialSol_const_one`:
  concrete `[Nontrivial]` positive and negative witnesses on $[0, 1]$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace ODE

private lemma integral_pos_of_nonneg_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ r ∈ Icc a b, 0 ≤ g r)
    (x : ℝ) (hx : x ∈ Icc a b) (hx_pos : 0 < g x) :
    0 < ∫ r in a..b, g r := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hg_cont x hx).eventually (Ioi_mem_nhds (half_lt_self hx_pos))))
  let c : ℝ := max a (x - ε / 2)
  let d : ℝ := min b (x + ε / 2)
  have hcd : c < d := by
    dsimp only [c, d]
    exact max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hc_ge : a ≤ c := le_max_left _ _
  have hd_le : d ≤ b := min_le_left _ _
  have hsub_ge : ∀ s ∈ Icc c d, g x / 2 ≤ g s := fun s hs ↦ by
    have hdist : dist s x < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, le_max_right a (x - ε / 2)],
        by linarith [hs.2, min_le_right b (x + ε / 2)]⟩
    exact (hε hdist ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩).le
  have hi1 : IntervalIntegrable g volume a c :=
    (hg_cont.mono (Icc_subset_Icc_right (hcd.le.trans hd_le))).intervalIntegrable_of_Icc hc_ge
  have hi2 : IntervalIntegrable g volume c d :=
    (hg_cont.mono (Icc_subset_Icc hc_ge hd_le)).intervalIntegrable_of_Icc hcd.le
  have hi3 : IntervalIntegrable g volume d b :=
    (hg_cont.mono (Icc_subset_Icc_left (hc_ge.trans hcd.le))).intervalIntegrable_of_Icc hd_le
  have hpos_cd : 0 < ∫ s in c..d, g s := by
    have hle := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hi2 hsub_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_pos (sub_pos.2 hcd) (half_pos hx_pos)).trans_le hle
  have hnn1 : 0 ≤ ∫ s in a..c, g s :=
    intervalIntegral.integral_nonneg hc_ge fun s hs ↦
      hg_nn s ⟨hs.1, hs.2.trans (hcd.le.trans hd_le)⟩
  have hnn3 : 0 ≤ ∫ s in d..b, g s :=
    intervalIntegral.integral_nonneg hd_le fun s hs ↦
      hg_nn s ⟨(hc_ge.trans hcd.le).trans hs.1, hs.2⟩
  have hsum : (∫ s in a..c, g s) + (∫ s in c..d, g s) + ∫ s in d..b, g s = ∫ s in a..b, g s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  linarith

/-! ### First Weighted Radial Robin Eigenvalue `μ₁(ℓ)` -/

section FirstRobinEigenvalue

private def weightedRadialRobinSubSet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) : Set ℝ :=
  {lam : ℝ | lam < weightedRadialDirichletFirstEig m ℓ hm hR hh ∧
    0 ≤ deriv (weightedRadialShoot m ℓ hm hR hh lam) R +
      α * weightedRadialShoot m ℓ hm hR hh lam R}

private lemma weightedRadialRobinSubSet_nonempty (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) :
    (weightedRadialRobinSubSet m ℓ hm hR hh α).Nonempty := by
  obtain ⟨lam₀, hlam₀_le, hlam₀⟩ := weightedRadialShoot_robin_pos_of_ll m ℓ hm hR hh α
  have hlamD := weightedRadialDirichletFirstEig_pos m ℓ hm hR hh
  exact ⟨lam₀, hlam₀_le.trans_lt hlamD, (hlam₀ lam₀ le_rfl).2.le⟩

private lemma weightedRadialRobinSubSet_bdd_lt_dirichlet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) :
    ∃ M < weightedRadialDirichletFirstEig m ℓ hm hR hh,
      ∀ lam ∈ weightedRadialRobinSubSet m ℓ hm hR hh α, lam ≤ M := by
  set lamD := weightedRadialDirichletFirstEig m ℓ hm hR hh
  have htend := tendsto_weightedRadialShoot_ratio_dirichlet_nhdsLT m ℓ hm hR hh
  have hev : ∀ᶠ lam in 𝓝[<] lamD,
      deriv (weightedRadialShoot m ℓ hm hR hh lam) R /
        weightedRadialShoot m ℓ hm hR hh lam R < -α :=
    htend (Iio_mem_atBot (-α))
  obtain ⟨a, ha_lt, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt lamD)).1 hev
  refine ⟨a, ha_lt, fun lam hlam ↦ ?_⟩
  by_contra hlt
  have hmem : lam ∈ Ioo a lamD := ⟨not_le.1 hlt, hlam.1⟩
  have hratio : deriv (weightedRadialShoot m ℓ hm hR hh lam) R /
      weightedRadialShoot m ℓ hm hR hh lam R < -α := ha hmem
  have hw_pos := (weightedRadialShoot_pos_of_lt_dirichlet m ℓ hm hR hh hlam.1).2 R ⟨hR, le_rfl⟩
  have hneg : deriv (weightedRadialShoot m ℓ hm hR hh lam) R +
      α * weightedRadialShoot m ℓ hm hR hh lam R < 0 := by
    have h1 := (div_lt_iff₀ hw_pos).1 hratio
    linarith
  linarith [hlam.2]

/-- **First weighted radial Robin eigenvalue** `μ₁(m, ℓ, h, R, α)`, characterized as the unique
parameter in `(-∞, λ_D(m, ℓ, h, R))` where the canonical regular shooting solution satisfies
`w'(R) + α w(R) = 0`. -/
noncomputable def weightedRadialRobinFirstEig (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) : ℝ :=
  sSup (weightedRadialRobinSubSet m ℓ hm hR hh α)

/-- Strict bound `μ₁ < λ_D` placing the first Robin eigenvalue below the first Dirichlet
eigenvalue. -/
theorem weightedRadialRobinFirstEig_lt_dirichlet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) :
    weightedRadialRobinFirstEig m ℓ hm hR hh α <
      weightedRadialDirichletFirstEig m ℓ hm hR hh := by
  obtain ⟨M, hM_lt, hM_bdd⟩ := weightedRadialRobinSubSet_bdd_lt_dirichlet m ℓ hm hR hh α
  exact (csSup_le (weightedRadialRobinSubSet_nonempty m ℓ hm hR hh α) hM_bdd).trans_lt hM_lt

/-- Positivity and Robin boundary equation satisfied by the canonical ground-state shooting
solution at `μ₁`. -/
theorem weightedRadialRobinFirstEig_spec (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) :
    let μ₁ := weightedRadialRobinFirstEig m ℓ hm hR hh α
    (∀ r ∈ Icc 0 R, 0 < weightedRadialShootFactor m ℓ hm hR hh μ₁ r) ∧
    (∀ r ∈ Ioc 0 R, 0 < weightedRadialShoot m ℓ hm hR hh μ₁ r) ∧
    deriv (weightedRadialShoot m ℓ hm hR hh μ₁) R +
      α * weightedRadialShoot m ℓ hm hR hh μ₁ R = 0 := by
  set μ₁ := weightedRadialRobinFirstEig m ℓ hm hR hh α
  set lamD := weightedRadialDirichletFirstEig m ℓ hm hR hh
  have hμ₁_lt : μ₁ < lamD := weightedRadialRobinFirstEig_lt_dirichlet m ℓ hm hR hh α
  have hpos := weightedRadialShoot_pos_of_lt_dirichlet m ℓ hm hR hh hμ₁_lt
  refine ⟨hpos.1, hpos.2, ?_⟩
  let g : ℝ → ℝ := fun lam ↦
    deriv (weightedRadialShoot m ℓ hm hR hh lam) R + α * weightedRadialShoot m ℓ hm hR hh lam R
  have hg_cont : Continuous g :=
    (continuous_deriv_weightedRadialShoot_right m ℓ hm hR hh).add
      (continuous_const.mul ((continuous_weightedRadialShoot_uncurry m ℓ hm hR hh).comp
        (continuous_id.prodMk continuous_const)))
  have hS_ne := weightedRadialRobinSubSet_nonempty m ℓ hm hR hh α
  obtain ⟨M, _, hM_bdd⟩ := weightedRadialRobinSubSet_bdd_lt_dirichlet m ℓ hm hR hh α
  have hS_bdd : BddAbove (weightedRadialRobinSubSet m ℓ hm hR hh α) := ⟨M, hM_bdd⟩
  have hg_ge : 0 ≤ g μ₁ := by
    have hcl : μ₁ ∈ closure (weightedRadialRobinSubSet m ℓ hm hR hh α) :=
      csSup_mem_closure hS_ne hS_bdd
    rw [mem_closure_iff_nhdsWithin_neBot] at hcl
    exact ge_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun lam
          (hlam : lam ∈ weightedRadialRobinSubSet m ℓ hm hR hh α) ↦ hlam.2)
  have hg_le : g μ₁ ≤ 0 := by
    have hgt : ∀ lam ∈ Ioo μ₁ lamD, g lam < 0 := fun lam hlam ↦ by
      by_contra hge
      have hmem : lam ∈ weightedRadialRobinSubSet m ℓ hm hR hh α := ⟨hlam.2, not_lt.1 hge⟩
      have hle := le_csSup hS_bdd hmem
      exact hlam.1.not_ge hle
    have hneBot : (𝓝[Ioo μ₁ lamD] μ₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo hμ₁_lt.ne]; exact left_mem_Icc.2 hμ₁_lt.le
    exact le_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun lam hlam ↦ (hgt lam hlam).le)
  exact le_antisymm hg_le hg_ge

/-- **Uniqueness of the first Robin eigenvalue**: any parameter `lam` admitting a strictly
positive regular solution `u` on `(0, R]` satisfying the regularity conditions at `0` and the Robin
boundary condition `deriv u R + α * u R = 0` must equal `μ₁`. -/
theorem weightedRadialRobinFirstEig_unique (m ℓ : ℕ) {h u : ℝ → ℝ} {lam R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ)
    (hu : IsWeightedRadialSol m ℓ h lam R u) (hu_pos : ∀ r ∈ Ioc 0 R, 0 < u r)
    (hu0_zero : ℓ = 0 → m = 1 → deriv u 0 = 0) (hu0_pos : 1 ≤ ℓ → u 0 = 0)
    (hrobin : deriv u R + α * u R = 0) :
    lam = weightedRadialRobinFirstEig m ℓ hm hR hh α := by
  have hc_pos : ∃ c > 0, ∀ r ∈ Icc 0 R, u r = c * weightedRadialShoot m ℓ hm hR hh lam r := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ r ∈ Icc 0 R,
        u r = c * weightedRadialShoot m ℓ hm hR hh lam r := by
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · exact ⟨u 0, eq_mul_weightedRadialShoot_zero m hm hR hh hu (hu0_zero rfl)⟩
      · exact exists_eq_mul_weightedRadialShoot_of_pos m (Nat.pos_of_ne_zero hℓ) hm hR hh hu
          (hu0_pos (Nat.pos_of_ne_zero hℓ))
    obtain ⟨δ, hδ, _, hw_δ⟩ := exists_pos_near_zero_weightedRadialShoot m ℓ hm hR hh lam
    have hδ_pos := hu_pos δ hδ
    have hw_pos := hw_δ δ ⟨hδ.1, le_rfl⟩
    rw [hc δ (Ioc_subset_Icc_self hδ)] at hδ_pos
    exact ⟨c, pos_of_mul_pos_left hδ_pos hw_pos.le, hc⟩
  obtain ⟨c, hc_pos, hc⟩ := hc_pos
  have hw_pos : ∀ r ∈ Ioc 0 R, 0 < weightedRadialShoot m ℓ hm hR hh lam r := fun r hr ↦ by
    have hur := hu_pos r hr
    rw [hc r (Ioc_subset_Icc_self hr)] at hur
    exact pos_of_mul_pos_right hur hc_pos.le
  have hw_robin : deriv (weightedRadialShoot m ℓ hm hR hh lam) R +
      α * weightedRadialShoot m ℓ hm hR hh lam R = 0 := by
    have h1 : deriv u R = c * deriv (weightedRadialShoot m ℓ hm hR hh lam) R := by
      have hdu := (hu.hasDerivWithinAt_left hR ⟨hR.le, le_rfl⟩).derivWithin
        (uniqueDiffOn_Icc hR R ⟨hR.le, le_rfl⟩)
      have hdw := (((isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam).hasDerivWithinAt_left
        hR ⟨hR.le, le_rfl⟩).const_mul c).congr (fun r hr ↦ hc r hr)
        (hc R ⟨hR.le, le_rfl⟩) |>.derivWithin (uniqueDiffOn_Icc hR R ⟨hR.le, le_rfl⟩)
      exact hdu.symm.trans hdw
    rw [h1, hc R ⟨hR.le, le_rfl⟩] at hrobin
    have hmul : c * (deriv (weightedRadialShoot m ℓ hm hR hh lam) R +
        α * weightedRadialShoot m ℓ hm hR hh lam R) = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left hc_pos.ne'
  set lamD := weightedRadialDirichletFirstEig m ℓ hm hR hh
  set μ₁ := weightedRadialRobinFirstEig m ℓ hm hR hh α
  have hlam_lt : lam < lamD := by
    obtain ⟨_, hwD_R, _⟩ := weightedRadialShoot_dirichlet_eq_zero m ℓ hm hR hh
    rcases lt_trichotomy lam lamD with hlt | rfl | hgt
    · exact hlt
    · exfalso; exact (hw_pos R ⟨hR, le_rfl⟩).ne' hwD_R
    · exfalso
      have hwD_pos := weightedRadialShoot_pos_of_le m ℓ hm hR hh hgt.le le_rfl hw_pos
      exact (hwD_pos R ⟨hR, le_rfl⟩).ne' hwD_R
  have hμ₁_lt : μ₁ < lamD := weightedRadialRobinFirstEig_lt_dirichlet m ℓ hm hR hh α
  have hμ₁_spec := weightedRadialRobinFirstEig_spec m ℓ hm hR hh α
  have hratio_lam : deriv (weightedRadialShoot m ℓ hm hR hh lam) R /
      weightedRadialShoot m ℓ hm hR hh lam R = -α := by
    rw [div_eq_iff (hw_pos R ⟨hR, le_rfl⟩).ne']; linarith
  have hratio_μ₁ : deriv (weightedRadialShoot m ℓ hm hR hh μ₁) R /
      weightedRadialShoot m ℓ hm hR hh μ₁ R = -α := by
    rw [div_eq_iff (hμ₁_spec.2.1 R ⟨hR, le_rfl⟩).ne']; linarith [hμ₁_spec.2.2]
  have hanti := weightedRadialShoot_ratio_strictAntiOn_Iio_dirichlet m ℓ hm hR hh
  rcases lt_trichotomy lam μ₁ with hlt | rfl | hgt
  · exfalso; linarith [hanti hlam_lt hμ₁_lt hlt]
  · rfl
  · exfalso; linarith [hanti hμ₁_lt hlam_lt hgt]

/-- **Picone variational inequality** for the first weighted radial Robin eigenvalue `μ₁`. -/
theorem weightedRadialRobin_rayleigh_le_of_first (m ℓ : ℕ) {h v : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ)
    (hv : ContDiffOn ℝ 1 v (Icc 0 R)) (hv0 : 1 ≤ ℓ → v 0 = 0) :
    weightedRadialRobinFirstEig m ℓ hm hR hh α *
        ∫ r in (0 : ℝ)..R, v r ^ 2 * r ^ (m - 1) * Real.exp (h r) ≤
      (∫ r in (0 : ℝ)..R,
        (derivWithin v (Icc 0 R) r ^ 2 +
          (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
          r ^ (m - 1) * Real.exp (h r)) +
        α * v R ^ 2 * R ^ (m - 1) * Real.exp (h R) := by
  set μ₁ := weightedRadialRobinFirstEig m ℓ hm hR hh α
  have hspec := weightedRadialRobinFirstEig_spec m ℓ hm hR hh α
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh μ₁
  have hy := contDiffOn_one_weightedRadialShootFactor m ℓ hm hR hh μ₁
  exact hw.rayleigh_le_of_pos hm hR hh hspec.2.1 hy (hspec.1 0 ⟨le_rfl, hR.le⟩)
    (fun r _ ↦ weightedRadialShoot_apply m ℓ hm hR hh μ₁ r)
    (fun _ hℓ ↦ by subst hℓ; exact deriv_weightedRadialShoot_zero_of_zero m hm hR hh μ₁)
    hspec.2.2 hv hv0

/-- **Strict monotonicity in spherical harmonic degree `ℓ`**: `ℓ₁ < ℓ₂` implies
`μ₁(ℓ₁) < μ₁(ℓ₂)` for every dimension `m ≥ 1`. -/
theorem weightedRadialRobin_first_eig_strictMono (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂) :
    weightedRadialRobinFirstEig m ℓ₁ hm hR hh α <
      weightedRadialRobinFirstEig m ℓ₂ hm hR hh α := by
  set μ₁ := weightedRadialRobinFirstEig m ℓ₁ hm hR hh α
  set μ₂ := weightedRadialRobinFirstEig m ℓ₂ hm hR hh α
  set w₂ := weightedRadialShoot m ℓ₂ hm hR hh μ₂
  set y₂ := weightedRadialShootFactor m ℓ₂ hm hR hh μ₂
  have hspec₁ := weightedRadialRobinFirstEig_spec m ℓ₁ hm hR hh α
  have hspec₂ := weightedRadialRobinFirstEig_spec m ℓ₂ hm hR hh α
  have hw₂ := isWeightedRadialSol_weightedRadialShoot m ℓ₂ hm hR hh μ₂
  have hy₂ := contDiffOn_one_weightedRadialShootFactor m ℓ₂ hm hR hh μ₂
  have hℓ₂_pos : 1 ≤ ℓ₂ := by omega
  have hray := weightedRadialRobin_rayleigh_le_of_first m ℓ₁ hm hR hh α
    (hw₂.contDiffOn_one hR) (fun _ ↦ weightedRadialShoot_zero_of_pos m hℓ₂_pos hm hR hh μ₂)
  have hen₂ := hw₂.energy_eq hm hR hh hy₂.continuousOn
    (fun r _ ↦ weightedRadialShoot_apply m ℓ₂ hm hR hh μ₂ r)
    (fun hℓ0 _ ↦ by omega) hspec₂.2.2
  have hdw₂_eq : ∀ r ∈ Icc 0 R, deriv w₂ r = derivWithin w₂ (Icc 0 R) r := fun r hr ↦ by
    dsimp only [w₂]; exact (hw₂.derivWithin_eq_deriv hR hr).symm
  have hcongr_l2 : ∫ r in (0 : ℝ)..R,
      (deriv w₂ r ^ 2 + (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w₂ r ^ 2) *
        r ^ (m - 1) * Real.exp (h r) =
      ∫ r in (0 : ℝ)..R,
        (derivWithin w₂ (Icc 0 R) r ^ 2 +
          (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w₂ r ^ 2) *
          r ^ (m - 1) * Real.exp (h r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR.le] at hr
    rw [hdw₂_eq r hr]
  rw [hcongr_l2] at hen₂
  let I_w2 : ℝ := ∫ r in (0 : ℝ)..R, w₂ r ^ 2 * r ^ (m - 1) * Real.exp (h r)
  have hI_w2_pos : 0 < I_w2 := by
    have hcont : ContinuousOn (fun r ↦ w₂ r ^ 2 * r ^ (m - 1) * Real.exp (h r)) (Icc 0 R) :=
      ((hw₂.continuousOn.pow 2).mul (continuous_pow (m - 1)).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn)
    have hnn : ∀ r ∈ Icc 0 R, 0 ≤ w₂ r ^ 2 * r ^ (m - 1) * Real.exp (h r) := fun r hr ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (Real.exp_pos _).le
    have hposR : 0 < w₂ R ^ 2 * R ^ (m - 1) * Real.exp (h R) :=
      mul_pos (mul_pos (sq_pos_of_pos (hspec₂.2.1 R ⟨hR, le_rfl⟩)) (pow_pos hR _))
        (Real.exp_pos _)
    exact integral_pos_of_nonneg_continuousOn hR hcont hnn R ⟨hR.le, le_rfl⟩ hposR
  have hi_l1 := intervalIntegrable_weightedRadialRayleigh m ℓ₁ hR hh (hw₂.contDiffOn_one hR)
    (fun _ ↦ weightedRadialShoot_zero_of_pos m hℓ₂_pos hm hR hh μ₂)
  have hi_l2 := intervalIntegrable_weightedRadialRayleigh m ℓ₂ hR hh (hw₂.contDiffOn_one hR)
    (fun _ ↦ weightedRadialShoot_zero_of_pos m hℓ₂_pos hm hR hh μ₂)
  have hsub_int : (∫ r in (0 : ℝ)..R,
        (derivWithin w₂ (Icc 0 R) r ^ 2 +
          (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w₂ r ^ 2) *
          r ^ (m - 1) * Real.exp (h r)) -
      (∫ r in (0 : ℝ)..R,
        (derivWithin w₂ (Icc 0 R) r ^ 2 +
          (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w₂ r ^ 2) *
          r ^ (m - 1) * Real.exp (h r)) =
      ((ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) - (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2)) *
        ∫ r in (0 : ℝ)..R, r ^ (m + 2 * ℓ₂ - 3) * y₂ r ^ 2 * Real.exp (h r) := by
    have hcont_cent : ContinuousOn
        (fun r ↦ r ^ (m + 2 * ℓ₂ - 3) * y₂ r ^ 2 * Real.exp (h r)) (Icc 0 R) :=
      ((continuous_pow (m + 2 * ℓ₂ - 3)).continuousOn.mul (hy₂.continuousOn.pow 2)).mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn)
    have hi_cent : IntervalIntegrable
        (fun r ↦ r ^ (m + 2 * ℓ₂ - 3) * y₂ r ^ 2 * Real.exp (h r)) volume 0 R :=
      hcont_cent.intervalIntegrable_of_Icc hR.le
    rw [← intervalIntegral.integral_sub hi_l2 hi_l1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hR.le] at hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hpow : (r ^ ℓ₂) ^ 2 / r ^ 2 * r ^ (m - 1) = r ^ (m + 2 * ℓ₂ - 3) := by
      have h2 : m + 2 * ℓ₂ - 3 + 2 = 2 * ℓ₂ + (m - 1) := by omega
      rw [← pow_mul, mul_comm ℓ₂ 2, div_mul_eq_mul_div, ← pow_add,
        div_eq_iff (pow_ne_zero 2 hr0), ← pow_add, h2]
    dsimp only [w₂, y₂]
    rw [weightedRadialShoot_apply]
    calc ((derivWithin (weightedRadialShoot m ℓ₂ hm hR hh μ₂) (Icc 0 R) r ^ 2 +
            (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (r ^ ℓ₂ * y₂ r) ^ 2) *
            r ^ (m - 1) * Real.exp (h r) -
          (derivWithin (weightedRadialShoot m ℓ₂ hm hR hh μ₂) (Icc 0 R) r ^ 2 +
            (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (r ^ ℓ₂ * y₂ r) ^ 2) *
            r ^ (m - 1) * Real.exp (h r))
        = ((ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) - (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2)) *
            ((r ^ ℓ₂) ^ 2 / r ^ 2 * r ^ (m - 1)) * y₂ r ^ 2 * Real.exp (h r) := by ring
      _ = ((ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) - (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2)) *
            (r ^ (m + 2 * ℓ₂ - 3) * y₂ r ^ 2 * Real.exp (h r)) := by rw [hpow]; ring
  have hcent_pos_int : 0 < ∫ r in (0 : ℝ)..R, r ^ (m + 2 * ℓ₂ - 3) * y₂ r ^ 2 * Real.exp (h r) := by
    have hcont : ContinuousOn
        (fun r ↦ r ^ (m + 2 * ℓ₂ - 3) * y₂ r ^ 2 * Real.exp (h r)) (Icc 0 R) :=
      ((continuous_pow (m + 2 * ℓ₂ - 3)).continuousOn.mul (hy₂.continuousOn.pow 2)).mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn)
    have hnn : ∀ r ∈ Icc 0 R, 0 ≤ r ^ (m + 2 * ℓ₂ - 3) * y₂ r ^ 2 * Real.exp (h r) := fun r hr ↦
      mul_nonneg (mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _)) (Real.exp_pos _).le
    have hposR : 0 < R ^ (m + 2 * ℓ₂ - 3) * y₂ R ^ 2 * Real.exp (h R) :=
      mul_pos (mul_pos (pow_pos hR _) (sq_pos_of_pos (hspec₂.1 R ⟨hR.le, le_rfl⟩)))
        (Real.exp_pos _)
    exact integral_pos_of_nonneg_continuousOn hR hcont hnn R ⟨hR.le, le_rfl⟩ hposR
  have hcoeff_nn :
      0 ≤ (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) - (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2) := by
    have h1 : (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) - (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2) =
        ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * ((ℓ₂ : ℝ) + (ℓ₁ : ℝ) + (m : ℝ) - 2) := by ring
    rw [h1]
    have hℓ_lt : (ℓ₁ : ℝ) < ℓ₂ := by exact_mod_cast hℓ
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hℓ₂1 : (1 : ℝ) ≤ ℓ₂ := by exact_mod_cast hℓ₂_pos
    exact mul_nonneg (sub_nonneg.2 hℓ_lt.le) (by linarith [(Nat.cast_nonneg ℓ₁ : (0 : ℝ) ≤ ℓ₁)])
  have hμ_le : μ₁ ≤ μ₂ := by
    have hdiff_nn : 0 ≤ (μ₂ - μ₁) * I_w2 := by
      have hnonneg := mul_nonneg hcoeff_nn hcent_pos_int.le
      linarith
    have hsub : 0 ≤ μ₂ - μ₁ := nonneg_of_mul_nonneg_left hdiff_nn hI_w2_pos
    linarith
  rcases eq_or_lt_of_le hμ_le with hμ_eq | hμ_lt
  · exfalso
    by_cases hspecial : m = 1 ∧ ℓ₁ = 0 ∧ ℓ₂ = 1
    · rcases hspecial with ⟨rfl, rfl, rfl⟩
      set w₁ := weightedRadialShoot 1 0 hm hR hh μ₁
      have hw₁ := isWeightedRadialSol_weightedRadialShoot 1 0 hm hR hh μ₁
      have hw₂_0 : IsWeightedRadialSol 1 0 h μ₁ R w₂ := by
        refine ⟨hw₂.contDiffOn_two, hw₂.continuousOn, hw₂.continuousOn_deriv, fun r hr ↦ ?_⟩
        have hode := hw₂.ode_eq hr
        dsimp only [w₂] at hode ⊢
        simp only [Nat.cast_one, Nat.cast_zero] at hode ⊢
        have hmul_eq : (μ₂ - 1 * (1 + 1 - 2) / r ^ 2) * weightedRadialShoot 1 1 hm hR hh μ₂ r =
            (μ₁ - 0 * (0 + 1 - 2) / r ^ 2) * weightedRadialShoot 1 1 hm hR hh μ₂ r := by
          rw [hμ_eq]; ring
        linarith
      have hwr := weightedRadial_wronskian_integral hm hh le_rfl hR.le le_rfl hw₁ hw₂_0
      have hWR : R ^ (1 - 1) * Real.exp (h R) * (deriv w₁ R * w₂ R - w₁ R * deriv w₂ R) = 0 := by
        have hd1 : deriv w₁ R = -(α * w₁ R) := by linarith [hspec₁.2.2]
        have hd2 : deriv w₂ R = -(α * w₂ R) := by linarith [hspec₂.2.2]
        rw [hd1, hd2]; ring
      have hW0 : (0 : ℝ) ^ (1 - 1) * Real.exp (h 0) * (deriv w₁ 0 * w₂ 0 - w₁ 0 * deriv w₂ 0) =
          -Real.exp (h 0) := by
        have hw1_0 : w₁ 0 = 1 := weightedRadialShoot_zero_of_zero 1 hm hR hh μ₁
        have hdw1_0 : deriv w₁ 0 = 0 := deriv_weightedRadialShoot_zero_of_zero 1 hm hR hh μ₁
        have hw2_0' : w₂ 0 = 0 := weightedRadialShoot_zero_of_one 1 hm hR hh μ₂
        have hdw2_0 : deriv w₂ 0 = 1 := deriv_weightedRadialShoot_zero_of_one 1 hm hR hh μ₂
        rw [hw1_0, hdw1_0, hw2_0', hdw2_0]
        simp
      rw [hWR, hW0, sub_neg_eq_add, zero_add] at hwr
      have hrhs0 : ∫ r in (0 : ℝ)..R, (μ₁ - μ₁) * r ^ (1 - 1) * Real.exp (h r) *
          weightedRadialShoot 1 0 hm hR hh μ₁ r * w₂ r = 0 := by simp
      rw [hrhs0] at hwr
      exact (Real.exp_pos (h 0)).ne' hwr
    · have hcoeff_pos :
          0 < (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) - (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2) := by
        have h1 : (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + (m : ℝ) - 2) - (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + (m : ℝ) - 2) =
            ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * ((ℓ₂ : ℝ) + (ℓ₁ : ℝ) + (m : ℝ) - 2) := by ring
        rw [h1]
        have hℓ_lt : (ℓ₁ : ℝ) < ℓ₂ := by exact_mod_cast hℓ
        have hsum_pos : (0 : ℝ) < (ℓ₂ : ℝ) + (ℓ₁ : ℝ) + (m : ℝ) - 2 := by
          have hnat : 3 ≤ ℓ₂ + ℓ₁ + m := by omega
          have : (3 : ℝ) ≤ (ℓ₂ : ℝ) + (ℓ₁ : ℝ) + (m : ℝ) := by exact_mod_cast hnat
          linarith
        exact mul_pos (sub_pos.2 hℓ_lt) hsum_pos
      have hpos_prod := mul_pos hcoeff_pos hcent_pos_int
      have hmul_eq : μ₁ * I_w2 = μ₂ * I_w2 := by rw [hμ_eq]
      dsimp only [μ₁, μ₂, w₂, I_w2] at hray hen₂ hsub_int hmul_eq
      linarith
  · exact hμ_lt

/-- **Existence of the first weighted radial Robin eigenpair** `(μ₁, w)` for arbitrary
dimension `1 ≤ m`, radius `0 < R`, angular degree `ℓ : ℕ`, boundary parameter `α : ℝ`, and
weight `h ∈ C¹([0, R])`, together with positivity on `(0, R]`, exact regularity conditions at `0`,
Robin boundary condition at `R`, and the Picone variational inequality. -/
theorem exists_first_weightedRadialRobin_sol (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) :
    ∃ μ₁ : ℝ, ∃ w : ℝ → ℝ,
      μ₁ = weightedRadialRobinFirstEig m ℓ hm hR hh α ∧
      w = weightedRadialShoot m ℓ hm hR hh μ₁ ∧
      IsWeightedRadialSol m ℓ h μ₁ R w ∧
      (∀ r ∈ Ioc 0 R, 0 < w r) ∧
      (ℓ = 0 → w 0 = 1 ∧ deriv w 0 = 0) ∧
      (1 ≤ ℓ → w 0 = 0) ∧
      (ℓ = 1 → deriv w 0 = 1) ∧
      deriv w R + α * w R = 0 ∧
      (∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc 0 R) → (1 ≤ ℓ → v 0 = 0) →
        μ₁ * ∫ r in (0 : ℝ)..R, v r ^ 2 * r ^ (m - 1) * Real.exp (h r) ≤
          (∫ r in (0 : ℝ)..R,
            (derivWithin v (Icc 0 R) r ^ 2 +
              (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * v r ^ 2) *
              r ^ (m - 1) * Real.exp (h r)) +
            α * v R ^ 2 * R ^ (m - 1) * Real.exp (h R)) := by
  set μ₁ := weightedRadialRobinFirstEig m ℓ hm hR hh α
  set w := weightedRadialShoot m ℓ hm hR hh μ₁
  have hspec := weightedRadialRobinFirstEig_spec m ℓ hm hR hh α
  refine ⟨μ₁, w, rfl, rfl, isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh μ₁, hspec.2.1,
    ?_, ?_, ?_, hspec.2.2,
    fun v hv hv0 ↦ weightedRadialRobin_rayleigh_le_of_first m ℓ hm hR hh α hv hv0⟩
  · rintro rfl
    exact ⟨weightedRadialShoot_zero_of_zero m hm hR hh μ₁,
      deriv_weightedRadialShoot_zero_of_zero m hm hR hh μ₁⟩
  · intro hℓ
    exact weightedRadialShoot_zero_of_pos m hℓ hm hR hh μ₁
  · rintro rfl
    exact deriv_weightedRadialShoot_zero_of_one m hm hR hh μ₁

end FirstRobinEigenvalue

/-! ### Second `ℓ = 0` Weighted Radial Robin Eigenvalue `τ₂ > τ₁` -/

section SecondZeroMode

private noncomputable def weightedRadialFirstNode (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) : ℝ :=
  sInf {r ∈ Ioc 0 R | weightedRadialShoot m 0 hm hR hh lam r ≤ 0}

private lemma weightedRadialFirstNode_spec (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam : ℝ}
    (hlam : weightedRadialDirichletFirstEig m 0 hm hR hh < lam) :
    let a := weightedRadialFirstNode m hm hR hh lam
    a ∈ Ioo 0 R ∧
    (∀ r ∈ Ico 0 a, 0 < weightedRadialShoot m 0 hm hR hh lam r) ∧
    weightedRadialShoot m 0 hm hR hh lam a = 0 ∧
    deriv (weightedRadialShoot m 0 hm hR hh lam) a < 0 := by
  obtain ⟨hwD_pos, hwD_R, _⟩ := weightedRadialShoot_dirichlet_eq_zero m 0 hm hR hh
  obtain ⟨z, hz, hwz⟩ := exists_zero_weightedRadialShoot_between m 0 hm hR hh hlam
    ⟨hR, le_rfl⟩ hwD_pos hwD_R
  obtain ⟨a₀, ha₀_mem, ha₀_ioo, hwa₀, hdwa₀⟩ := exists_first_zero_weightedRadialShoot m 0 hm hR hh
    lam ⟨z, Ioo_subset_Ioc_self hz, hwz.le⟩
  have ha₀_eq : weightedRadialFirstNode m hm hR hh lam = a₀ := by
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩ ⟨ha₀_mem, hwa₀.le⟩
    · refine le_csInf ⟨z, Ioo_subset_Ioc_self hz, hwz.le⟩ fun r hr ↦ ?_
      by_contra hlt
      exact (ha₀_ioo r ⟨hr.1.1, not_le.1 hlt⟩).not_ge hr.2
  have ha₀_lt_R : a₀ < R := by
    have ha₀_le_z : a₀ ≤ z := by
      by_contra hlt
      exact (ha₀_ioo z ⟨hz.1, not_le.1 hlt⟩).ne' hwz
    exact ha₀_le_z.trans_lt hz.2
  rw [ha₀_eq]
  refine ⟨⟨ha₀_mem.1, ha₀_lt_R⟩, fun r hr ↦ ?_, hwa₀, hdwa₀⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  · exact ha₀_ioo r ⟨hr0, hr.2⟩

private lemma weightedRadialFirstNode_strictAnti (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam₁ lam₂ : ℝ}
    (h₁ : weightedRadialDirichletFirstEig m 0 hm hR hh < lam₁) (h₁₂ : lam₁ < lam₂) :
    weightedRadialFirstNode m hm hR hh lam₂ < weightedRadialFirstNode m hm hR hh lam₁ := by
  have hspec₁ := weightedRadialFirstNode_spec m hm hR hh h₁
  obtain ⟨z, hz, hwz⟩ := exists_zero_weightedRadialShoot_between m 0 hm hR hh h₁₂
    (Ioo_subset_Ioc_self hspec₁.1) (fun r hr ↦ hspec₁.2.1 r ⟨hr.1.le, hr.2⟩) hspec₁.2.2.1
  have ha₂_le : weightedRadialFirstNode m hm hR hh lam₂ ≤ z :=
    csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩
      ⟨⟨hz.1, hz.2.le.trans hspec₁.1.2.le⟩, hwz.le⟩
  exact ha₂_le.trans_lt hz.2

private def weightedRadialSecondPosSet (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) : Set ℝ :=
  {lam : ℝ | weightedRadialDirichletFirstEig m 0 hm hR hh < lam ∧
    ∀ r ∈ Ioc (weightedRadialFirstNode m hm hR hh lam) R,
      weightedRadialShoot m 0 hm hR hh lam r < 0}

private lemma weightedRadialSecondPosSet_nonempty (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    (weightedRadialSecondPosSet m hm hR hh).Nonempty := by
  set lamD := weightedRadialDirichletFirstEig m 0 hm hR hh
  set w := weightedRadialShoot m 0 hm hR hh
  obtain ⟨hwD_pos, hwD_R, hdwD_R⟩ := weightedRadialShoot_dirichlet_eq_zero m 0 hm hR hh
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.1
    ((continuous_deriv_weightedRadialShoot_uncurry m 0 hm hR hh).continuousAt (x := (lamD, R)))
    ((-deriv (w lamD) R) / 2) (half_pos (neg_pos.2 hdwD_R))
  let η : ℝ := min (R / 2) (ε₁ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hR) (half_pos hε₁_pos)
  have hR_sub_pos : 0 < R - η := by linarith [min_le_left (R / 2) (ε₁ / 2)]
  have hwD_pos_Icc : ∀ r ∈ Icc 0 (R - η), 0 < w lamD r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp [w]
    · exact hwD_pos r ⟨hr0, by linarith [hr.2]⟩
  obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR_sub_pos.le⟩
    ((isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lamD).continuousOn.mono
      (Icc_subset_Icc_right (by linarith)))
  set c : ℝ := w lamD r₀
  have hc_pos : 0 < c := hwD_pos_Icc r₀ hr₀
  let K : Set (ℝ × ℝ) := Icc (lamD - 1) (lamD + 1) ×ˢ Icc 0 (R - η)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_weightedRadialShoot_uncurry m 0 hm hR hh).continuousOn
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.1 huc (c / 2) (half_pos hc_pos)
  let δ : ℝ := min (min (ε₁ / 2) (δ₂ / 2)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε₁_pos) (half_pos hδ₂_pos)) (by positivity)
  let lam : ℝ := lamD + δ
  have hlam_gt : lamD < lam := by linarith
  have hw_pos_left : ∀ r ∈ Icc 0 (R - η), 0 < w lam r := fun r hr ↦ by
    have hlam_mem : lam ∈ Icc (lamD - 1) (lamD + 1) :=
      ⟨by linarith, by linarith [min_le_right (min (ε₁ / 2) (δ₂ / 2)) (1 / 2)]⟩
    have hdist : dist (lam, r) (lamD, r) < δ₂ := by
      have hlt : δ < δ₂ :=
        (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
      simpa [Prod.dist_eq, Real.dist_eq, lam, abs_of_pos hδ_pos] using ⟨hlt, hδ₂_pos⟩
    have hdiff := hδ₂ (lam, r) ⟨hlam_mem, hr⟩ (lamD, r) ⟨⟨by linarith, by linarith⟩, hr⟩ hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    dsimp only at hdiff
    have hc_le : c ≤ w lamD r := hr₀_min hr
    linarith
  have hspec := weightedRadialFirstNode_spec m hm hR hh hlam_gt
  set a := weightedRadialFirstNode m hm hR hh lam
  have ha_gt : R - η < a := by
    by_contra hle
    exact (hw_pos_left a ⟨hspec.1.1.le, not_lt.1 hle⟩).ne' hspec.2.2.1
  have hderiv_neg : ∀ r ∈ Icc a R, deriv (w lam) r < 0 := fun r hr ↦ by
    have hdist : dist (lam, r) (lamD, R) < ε₁ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨?_, ?_⟩
      · have hlt : δ < ε₁ :=
          (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁_pos))
        simpa [lam, abs_of_pos hδ_pos] using hlt
      · have h1 : |r - R| ≤ η := by
          rw [abs_le]
          refine ⟨by linarith [hr.1, ha_gt], by linarith [hr.2]⟩
        exact h1.trans_lt ((min_le_right (R / 2) (ε₁ / 2)).trans_lt (half_lt_self hε₁_pos))
    have hdiff := hε₁ hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith
  refine ⟨lam, hlam_gt, fun r hr ↦ ?_⟩
  have hmvt := exists_hasDerivAt_eq_slope (w lam) (deriv (w lam)) hr.1
    ((isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam).continuousOn.mono
      (Icc_subset_Icc hspec.1.1.le hr.2))
    (fun s hs ↦ (isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam).hasDerivAt_left
      ⟨hspec.1.1.trans hs.1, hs.2.trans_le hr.2⟩)
  obtain ⟨s, hs, hsl⟩ := hmvt
  have hneg_s : deriv (w lam) s < 0 := hderiv_neg s ⟨hs.1.le, hs.2.le.trans hr.2⟩
  have hsub_pos : 0 < r - a := sub_pos.2 hr.1
  dsimp only [w, a] at hsl
  rw [eq_div_iff hsub_pos.ne', hspec.2.2.1, sub_zero] at hsl
  rw [← hsl]
  exact mul_neg_of_neg_of_pos hneg_s hsub_pos

private lemma weightedRadialSecondPosSet_bddAbove (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    BddAbove (weightedRadialSecondPosSet m hm hR hh) := by
  obtain ⟨lam₁, hlam₁⟩ := exists_zero_weightedRadialShoot_of_gg m 0 hm hR hh
    (by positivity : 0 < R / 6) (by linarith) (by linarith : R / 3 ≤ R)
  obtain ⟨lam₂, hlam₂⟩ := exists_zero_weightedRadialShoot_of_gg m 0 hm hR hh
    (by positivity : 0 < R / 3) (by linarith) (by linarith : 2 * R / 3 ≤ R)
  refine ⟨max lam₁ lam₂, fun lam hlam ↦ ?_⟩
  by_contra hlt
  have hge := (not_le.1 hlt).le
  obtain ⟨r₁, hr₁, hzr₁⟩ := hlam₁ lam ((le_max_left _ _).trans hge)
  obtain ⟨r₂, hr₂, hzr₂⟩ := hlam₂ lam ((le_max_right _ _).trans hge)
  have ha_le : weightedRadialFirstNode m hm hR hh lam ≤ r₁ :=
    csInf_le ⟨0, fun _ hr ↦ hr.1.1.le⟩
      ⟨⟨(by linarith : 0 < R / 6).trans hr₁.1, hr₁.2.le.trans (by linarith)⟩, hzr₁.le⟩
  have hr₂_mem : r₂ ∈ Ioc (weightedRadialFirstNode m hm hR hh lam) R :=
    ⟨ha_le.trans_lt (hr₁.2.trans hr₂.1), hr₂.2.le.trans (by linarith)⟩
  exact (hlam.2 r₂ hr₂_mem).ne hzr₂

private lemma weightedRadialSecondPosSet_downward (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam₁ lam₂ : ℝ}
    (hlam₁ : weightedRadialDirichletFirstEig m 0 hm hR hh < lam₁) (h₁₂ : lam₁ < lam₂)
    (h₂ : lam₂ ∈ weightedRadialSecondPosSet m hm hR hh) :
    lam₁ ∈ weightedRadialSecondPosSet m hm hR hh := by
  refine ⟨hlam₁, fun r₀ hr₀ ↦ ?_⟩
  by_contra hnot
  set w₁ := weightedRadialShoot m 0 hm hR hh lam₁
  set w₂ := weightedRadialShoot m 0 hm hR hh lam₂
  have hspec₁ := weightedRadialFirstNode_spec m hm hR hh hlam₁
  set a₁ := weightedRadialFirstNode m hm hR hh lam₁
  have ha₂_lt : weightedRadialFirstNode m hm hR hh lam₂ < a₁ :=
    weightedRadialFirstNode_strictAnti m hm hR hh hlam₁ h₁₂
  let Z : Set ℝ := {r ∈ Ioc a₁ R | 0 ≤ w₁ r}
  have hZ_ne : Z.Nonempty := ⟨r₀, hr₀, not_lt.1 hnot⟩
  let b : ℝ := sInf Z
  have hw₁_sol := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam₁
  have hw₂_sol := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam₂
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, a₁ + δ ≤ r₀ ∧ ∀ s ∈ Ioc a₁ (a₁ + δ), w₁ s < 0 := by
    have hderiv := hw₁_sol.hasDerivAt_left hspec₁.1
    have htend := hasDerivAt_iff_tendsto_slope.1 hderiv
    have hev : ∀ᶠ s in 𝓝[≠] a₁, slope w₁ a₁ s < 0 := htend (Iio_mem_nhds hspec₁.2.2.2)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    let δ : ℝ := min (ε / 2) ((r₀ - a₁) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.2 hr₀.1))
    refine ⟨δ, hδ_pos, by linarith [min_le_right (ε / 2) ((r₀ - a₁) / 2)], fun s hs ↦ ?_⟩
    have hdist : dist s a₁ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
      exact (sub_le_sub_right hs.2 a₁).trans_lt
        (by linarith [min_le_left (ε / 2) ((r₀ - a₁) / 2)])
    have hsl : slope w₁ a₁ s < 0 := hε hdist hs.1.ne'
    dsimp only [w₁] at hsl
    rw [slope_def_field, hspec₁.2.2.1, sub_zero] at hsl
    have hs_pos : 0 < s - a₁ := sub_pos.2 hs.1
    have := (div_lt_iff₀ hs_pos).1 hsl
    linarith
  have ha₁_lt_b : a₁ < b := by
    have hle : a₁ + δ ≤ b := le_csInf hZ_ne fun r hr ↦ by
      by_contra hlt
      exact (hδ.2 r ⟨hr.1.1, (not_le.1 hlt).le⟩).not_ge hr.2
    linarith
  have hb_le_r₀ : b ≤ r₀ := csInf_le ⟨a₁, fun _ hr ↦ hr.1.1.le⟩ ⟨hr₀, not_lt.1 hnot⟩
  have hb_mem : b ∈ Ioc a₁ R := ⟨ha₁_lt_b, hb_le_r₀.trans hr₀.2⟩
  have hw₁_neg_ioo : ∀ r ∈ Ioo a₁ b, w₁ r < 0 := fun r hr ↦ by
    by_contra hge
    exact (csInf_le ⟨a₁, fun _ (hr' : _ ∈ Z) ↦ hr'.1.1.le⟩
      ⟨⟨hr.1, hr.2.le.trans hb_mem.2⟩, not_lt.1 hge⟩).not_gt hr.2
  have hw₁b : w₁ b = 0 := by
    have hge : 0 ≤ w₁ b := by
      have hcl : b ∈ closure Z := csInf_mem_closure hZ_ne ⟨a₁, fun _ hr ↦ hr.1.1.le⟩
      rw [mem_closure_iff_nhdsWithin_neBot] at hcl
      have hsub : Z ⊆ Icc 0 R := fun _ hr ↦ ⟨hspec₁.1.1.le.trans hr.1.1.le, hr.1.2⟩
      exact ge_of_tendsto ((hw₁_sol.continuousOn b
        ⟨hspec₁.1.1.le.trans hb_mem.1.le, hb_mem.2⟩).mono_left (nhdsWithin_mono b hsub))
        (eventually_nhdsWithin_of_forall fun _ hr ↦ hr.2)
    have hle : w₁ b ≤ 0 := by
      have hneBot : (𝓝[Ioo a₁ b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
        rw [closure_Ioo ha₁_lt_b.ne]; exact right_mem_Icc.2 ha₁_lt_b.le
      exact le_of_tendsto ((hw₁_sol.continuousOn b
        ⟨hspec₁.1.1.le.trans hb_mem.1.le, hb_mem.2⟩).mono_left
        (nhdsWithin_mono b (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc hspec₁.1.1.le hb_mem.2))))
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hw₁_neg_ioo r hr).le)
    exact le_antisymm hle hge
  have hdw₁b_pos : 0 < deriv w₁ b := by
    have hne := deriv_ne_zero_of_weightedRadialShoot_eq_zero m 0 hm hR hh lam₁
      ⟨hspec₁.1.1.trans hb_mem.1, hb_mem.2⟩ hw₁b
    refine lt_of_le_of_ne ?_ hne.symm
    have hnot_b : b ∉ Ioo a₁ b := fun h0 ↦ lt_irrefl b h0.2
    have hsl : Tendsto (fun r ↦ slope w₁ b r) (𝓝[Ioo a₁ b] b) (𝓝 (deriv w₁ b)) :=
      (hasDerivWithinAt_iff_tendsto_slope' hnot_b).1
        ((hw₁_sol.hasDerivWithinAt_left hR
          ⟨hspec₁.1.1.le.trans hb_mem.1.le, hb_mem.2⟩).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc hspec₁.1.1.le hb_mem.2)))
    have hneBot : (𝓝[Ioo a₁ b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo ha₁_lt_b.ne]; exact right_mem_Icc.2 ha₁_lt_b.le
    refine ge_of_tendsto hsl (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    rw [slope_def_field, hw₁b, sub_zero]
    exact div_nonneg_of_nonpos (hw₁_neg_ioo r hr).le (sub_nonpos.2 hr.2.le)
  have hwr := weightedRadial_wronskian_integral hm hh hspec₁.1.1.le hb_mem.1.le hb_mem.2
    hw₁_sol hw₂_sol
  have hw₂_a₁ : w₂ a₁ < 0 := h₂.2 a₁ ⟨ha₂_lt, hspec₁.1.2.le⟩
  have hw₂_b : w₂ b < 0 := h₂.2 b ⟨ha₂_lt.trans hb_mem.1, hb_mem.2⟩
  have hlhs_neg : b ^ (m - 1) * Real.exp (h b) * (deriv w₁ b * w₂ b - w₁ b * deriv w₂ b) -
      a₁ ^ (m - 1) * Real.exp (h a₁) * (deriv w₁ a₁ * w₂ a₁ - w₁ a₁ * deriv w₂ a₁) < 0 := by
    dsimp only [w₁] at hw₁b ⊢
    rw [hw₁b, hspec₁.2.2.1, zero_mul, sub_zero, zero_mul, sub_zero]
    have ht1 : b ^ (m - 1) * Real.exp (h b) * (deriv w₁ b * w₂ b) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (pow_pos (hspec₁.1.1.trans hb_mem.1) _) (Real.exp_pos _))
        (mul_neg_of_pos_of_neg hdw₁b_pos hw₂_b)
    have ht2 : 0 < a₁ ^ (m - 1) * Real.exp (h a₁) * (deriv w₁ a₁ * w₂ a₁) :=
      mul_pos (mul_pos (pow_pos hspec₁.1.1 _) (Real.exp_pos _))
        (mul_pos_of_neg_of_neg hspec₁.2.2.2 hw₂_a₁)
    linarith
  have hwr_eq : ∫ r in a₁..b, (lam₂ - lam₁) * r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r =
      (lam₂ - lam₁) * ∫ r in a₁..b, r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  have hrhs_pos : 0 < (lam₂ - lam₁) * ∫ r in a₁..b,
      r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := by
    have hcont : ContinuousOn (fun r ↦ r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r)
        (Icc a₁ b) :=
      (((continuous_pow (m - 1)).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono
          (Icc_subset_Icc hspec₁.1.1.le hb_mem.2)))).mul
        (hw₁_sol.continuousOn.mono (Icc_subset_Icc hspec₁.1.1.le hb_mem.2))).mul
        (hw₂_sol.continuousOn.mono (Icc_subset_Icc hspec₁.1.1.le hb_mem.2))
    have hnn : ∀ r ∈ Icc a₁ b, 0 ≤ r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := fun r hr ↦ by
      have hw₁_le : w₁ r ≤ 0 := by
        rcases eq_or_lt_of_le hr.1 with rfl | h1
        · exact hspec₁.2.2.1.le
        · rcases lt_or_eq_of_le hr.2 with h2 | rfl
          · exact (hw₁_neg_ioo r ⟨h1, h2⟩).le
          · exact hw₁b.le
      have hw₂_le : w₂ r < 0 := by
        rcases eq_or_lt_of_le hr.1 with rfl | h1
        · exact hw₂_a₁
        · exact h₂.2 r ⟨ha₂_lt.trans h1, hr.2.trans hb_mem.2⟩
      have hwt_pos : 0 < r ^ (m - 1) * Real.exp (h r) :=
        mul_pos (pow_pos (hspec₁.1.1.trans_le hr.1) _) (Real.exp_pos _)
      have hprod_nn : 0 ≤ w₁ r * w₂ r := mul_nonneg_of_nonpos_of_nonpos hw₁_le hw₂_le.le
      calc 0 ≤ (r ^ (m - 1) * Real.exp (h r)) * (w₁ r * w₂ r) := mul_nonneg hwt_pos.le hprod_nn
        _ = r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := by ring
    have hmid : (a₁ + b) / 2 ∈ Ioo a₁ b := ⟨by linarith, by linarith⟩
    have hw₂_mid : w₂ ((a₁ + b) / 2) < 0 :=
      h₂.2 _ ⟨ha₂_lt.trans hmid.1, hmid.2.le.trans hb_mem.2⟩
    have hpos_mid : 0 < ((a₁ + b) / 2) ^ (m - 1) * Real.exp (h ((a₁ + b) / 2)) *
        w₁ ((a₁ + b) / 2) * w₂ ((a₁ + b) / 2) := by
      have h1 : 0 < ((a₁ + b) / 2) ^ (m - 1) * Real.exp (h ((a₁ + b) / 2)) :=
        mul_pos (pow_pos (hspec₁.1.1.trans hmid.1) _) (Real.exp_pos _)
      have h2 : 0 < w₁ ((a₁ + b) / 2) * w₂ ((a₁ + b) / 2) :=
        mul_pos_of_neg_of_neg (hw₁_neg_ioo _ hmid) hw₂_mid
      calc 0 < (((a₁ + b) / 2) ^ (m - 1) * Real.exp (h ((a₁ + b) / 2))) *
            (w₁ ((a₁ + b) / 2) * w₂ ((a₁ + b) / 2)) := mul_pos h1 h2
        _ = _ := by ring
    exact mul_pos (sub_pos.2 h₁₂)
      (integral_pos_of_nonneg_continuousOn hb_mem.1 hcont hnn _ (Ioo_subset_Icc_self hmid)
        hpos_mid)
  dsimp only [w₁, w₂] at hwr_eq
  linarith

private lemma weightedRadialShoot_ratio_strictAntiOn_second (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam₁ lam₂ : ℝ}
    (h₁ : weightedRadialDirichletFirstEig m 0 hm hR hh < lam₁) (h₁₂ : lam₁ < lam₂)
    (h₂ : lam₂ ∈ weightedRadialSecondPosSet m hm hR hh) :
    deriv (weightedRadialShoot m 0 hm hR hh lam₂) R /
        weightedRadialShoot m 0 hm hR hh lam₂ R <
      deriv (weightedRadialShoot m 0 hm hR hh lam₁) R /
        weightedRadialShoot m 0 hm hR hh lam₁ R := by
  have h₁_mem := weightedRadialSecondPosSet_downward m hm hR hh h₁ h₁₂ h₂
  have hspec₁ := weightedRadialFirstNode_spec m hm hR hh h₁
  set a₁ := weightedRadialFirstNode m hm hR hh lam₁
  have ha₂_lt := weightedRadialFirstNode_strictAnti m hm hR hh h₁ h₁₂
  set w₁ := weightedRadialShoot m 0 hm hR hh lam₁
  set w₂ := weightedRadialShoot m 0 hm hR hh lam₂
  have hw₁_sol := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam₁
  have hw₂_sol := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam₂
  have hwr := weightedRadial_wronskian_integral hm hh hspec₁.1.1.le hspec₁.1.2.le le_rfl
    hw₁_sol hw₂_sol
  have hw₂_a₁ : w₂ a₁ < 0 := h₂.2 a₁ ⟨ha₂_lt, hspec₁.1.2.le⟩
  have hw₁_R : w₁ R < 0 := h₁_mem.2 R ⟨hspec₁.1.2, le_rfl⟩
  have hw₂_R : w₂ R < 0 := h₂.2 R ⟨ha₂_lt.trans hspec₁.1.2, le_rfl⟩
  have hWa₁_pos : 0 < a₁ ^ (m - 1) * Real.exp (h a₁) *
      (deriv w₁ a₁ * w₂ a₁ - w₁ a₁ * deriv w₂ a₁) := by
    rw [hspec₁.2.2.1, zero_mul, sub_zero]
    exact mul_pos (mul_pos (pow_pos hspec₁.1.1 _) (Real.exp_pos _))
      (mul_pos_of_neg_of_neg hspec₁.2.2.2 hw₂_a₁)
  have hwr_eq : ∫ r in a₁..R, (lam₂ - lam₁) * r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r =
      (lam₂ - lam₁) * ∫ r in a₁..R, r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  have hrhs_pos : 0 < (lam₂ - lam₁) * ∫ r in a₁..R,
      r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := by
    have hcont : ContinuousOn (fun r ↦ r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r) (Icc a₁ R) :=
      (((continuous_pow (m - 1)).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono
          (Icc_subset_Icc hspec₁.1.1.le le_rfl)))).mul
        (hw₁_sol.continuousOn.mono (Icc_subset_Icc hspec₁.1.1.le le_rfl))).mul
        (hw₂_sol.continuousOn.mono (Icc_subset_Icc hspec₁.1.1.le le_rfl))
    have hnn : ∀ r ∈ Icc a₁ R, 0 ≤ r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r := fun r hr ↦ by
      have hw₁_le : w₁ r ≤ 0 := by
        rcases eq_or_lt_of_le hr.1 with rfl | h1
        · exact hspec₁.2.2.1.le
        · exact (h₁_mem.2 r ⟨h1, hr.2⟩).le
      have hw₂_le : w₂ r < 0 := by
        rcases eq_or_lt_of_le hr.1 with rfl | h1
        · exact hw₂_a₁
        · exact h₂.2 r ⟨ha₂_lt.trans h1, hr.2⟩
      have hwt_pos : 0 < r ^ (m - 1) * Real.exp (h r) :=
        mul_pos (pow_pos (hspec₁.1.1.trans_le hr.1) _) (Real.exp_pos _)
      calc 0 ≤ (r ^ (m - 1) * Real.exp (h r)) * (w₁ r * w₂ r) :=
            mul_nonneg hwt_pos.le (mul_nonneg_of_nonpos_of_nonpos hw₁_le hw₂_le.le)
        _ = _ := by ring
    have hposR : 0 < R ^ (m - 1) * Real.exp (h R) * w₁ R * w₂ R := by
      have h1 : 0 < R ^ (m - 1) * Real.exp (h R) := mul_pos (pow_pos hR _) (Real.exp_pos _)
      have h2 : 0 < w₁ R * w₂ R := mul_pos_of_neg_of_neg hw₁_R hw₂_R
      calc 0 < (R ^ (m - 1) * Real.exp (h R)) * (w₁ R * w₂ R) := mul_pos h1 h2
        _ = _ := by ring
    exact mul_pos (sub_pos.2 h₁₂)
      (integral_pos_of_nonneg_continuousOn hspec₁.1.2 hcont hnn R ⟨hspec₁.1.2.le, le_rfl⟩ hposR)
  have hWR_pos : 0 < R ^ (m - 1) * Real.exp (h R) * (deriv w₁ R * w₂ R - w₁ R * deriv w₂ R) := by
    dsimp only [w₁, w₂] at hwr_eq
    linarith
  have hdiff_pos : 0 < deriv w₁ R * w₂ R - w₁ R * deriv w₂ R :=
    pos_of_mul_pos_right hWR_pos (mul_pos (pow_pos hR _) (Real.exp_pos _)).le
  rw [sub_pos] at hdiff_pos
  rw [← neg_div_neg_eq (deriv w₂ R) (w₂ R), ← neg_div_neg_eq (deriv w₁ R) (w₁ R),
    div_lt_div_iff₀ (neg_pos.2 hw₂_R) (neg_pos.2 hw₁_R)]
  nlinarith

/-- **Existence of the second `ℓ = 0` weighted radial Robin eigenpair** `(τ₂, f)` with
`τ₁ < τ₂`, unique interior node `a ∈ (0, R)`, spectral gap `(τ₁, τ₂)` free of nontrivial `ℓ = 0`
Robin eigenfunctions, and nodal-domain Picone variational characterization on `w₁^⊥`. -/
theorem exists_second_radial_robin_sol (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) :
    let τ₁ := weightedRadialRobinFirstEig m 0 hm hR hh α
    let w₁ := weightedRadialShoot m 0 hm hR hh τ₁
    ∃ τ₂ : ℝ, ∃ f : ℝ → ℝ, ∃ a : ℝ,
      τ₁ < τ₂ ∧
      a ∈ Ioo 0 R ∧
      IsWeightedRadialSol m 0 h τ₂ R f ∧
      f 0 = 1 ∧
      deriv f 0 = 0 ∧
      deriv f R + α * f R = 0 ∧
      (∀ r ∈ Ico 0 a, 0 < f r) ∧
      f a = 0 ∧
      (∀ r ∈ Ioc a R, f r < 0) ∧
      deriv f a < 0 ∧
      (∀ lam ∈ Ioo τ₁ τ₂, ∀ u : ℝ → ℝ,
        IsWeightedRadialSol m 0 h lam R u → (m = 1 → deriv u 0 = 0) →
        deriv u R + α * u R = 0 → ∀ r ∈ Icc 0 R, u r = 0) ∧
      (∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc 0 R) →
        (∫ r in (0 : ℝ)..R, v r * w₁ r * r ^ (m - 1) * Real.exp (h r) = 0) →
        τ₂ * ∫ r in (0 : ℝ)..R, v r ^ 2 * r ^ (m - 1) * Real.exp (h r) ≤
          (∫ r in (0 : ℝ)..R, derivWithin v (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (h r)) +
            α * v R ^ 2 * R ^ (m - 1) * Real.exp (h R)) := by
  set τ₁ := weightedRadialRobinFirstEig m 0 hm hR hh α
  set w₁ := weightedRadialShoot m 0 hm hR hh τ₁
  set lamD := weightedRadialDirichletFirstEig m 0 hm hR hh
  set lam2D := sSup (weightedRadialSecondPosSet m hm hR hh)
  have hS₂_ne := weightedRadialSecondPosSet_nonempty m hm hR hh
  have hS₂_bdd := weightedRadialSecondPosSet_bddAbove m hm hR hh
  have hlamD_lt_2D : lamD < lam2D := by
    obtain ⟨lam₀, hlam₀⟩ := hS₂_ne
    exact hlam₀.1.trans_le (le_csSup hS₂_bdd hlam₀)
  have hIoo_sub : Ioo lamD lam2D ⊆ weightedRadialSecondPosSet m hm hR hh := by
    intro lam hlam
    obtain ⟨lam', hlam', hlt⟩ := exists_lt_of_lt_csSup hS₂_ne hlam.2
    exact weightedRadialSecondPosSet_downward m hm hR hh hlam.1 hlt hlam'
  have h2D_spec := weightedRadialFirstNode_spec m hm hR hh hlamD_lt_2D
  set a2D := weightedRadialFirstNode m hm hR hh lam2D
  set w := weightedRadialShoot m 0 hm hR hh
  have hw2D_le : ∀ r ∈ Ioc a2D R, w lam2D r ≤ 0 := fun r hr ↦ by
    have hsol2D := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam2D
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, a2D + δ < r ∧ w lam2D (a2D + δ) < 0 := by
      have htend := hasDerivAt_iff_tendsto_slope.1 (hsol2D.hasDerivAt_left h2D_spec.1)
      have hev : ∀ᶠ s in 𝓝[≠] a2D, slope (w lam2D) a2D s < 0 :=
        htend (Iio_mem_nhds h2D_spec.2.2.2)
      obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
      let δ : ℝ := min (ε / 2) ((r - a2D) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.2 hr.1))
      refine ⟨δ, hδ_pos, by linarith [min_le_right (ε / 2) ((r - a2D) / 2), hr.1], ?_⟩
      have hdist : dist (a2D + δ) a2D < ε := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
      have hsl : slope (w lam2D) a2D (a2D + δ) < 0 := hε hdist (by simpa using hδ_pos.ne')
      rw [slope_def_field, h2D_spec.2.2.1, sub_zero, add_sub_cancel_left] at hsl
      have := (div_lt_iff₀ hδ_pos).1 hsl
      linarith
    have hw_cont_s : Continuous (fun lam ↦ w lam (a2D + δ)) :=
      (continuous_weightedRadialShoot_uncurry m 0 hm hR hh).comp
        (continuous_id.prodMk continuous_const)
    have hev : ∀ᶠ lam in 𝓝[<] lam2D, w lam (a2D + δ) < 0 :=
      (hw_cont_s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hδ.2)
    obtain ⟨c, hc_lt, hc⟩ :=
      (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt lam2D)).1 hev
    have hneg_tail : ∀ lam ∈ Ioo (max lamD c) lam2D, w lam r < 0 := fun lam hlam ↦ by
      have hlam_mem : lam ∈ Ioo lamD lam2D :=
        ⟨(le_max_left _ _).trans_lt hlam.1, hlam.2⟩
      have hlam_s2 := hIoo_sub hlam_mem
      have ha_le : weightedRadialFirstNode m hm hR hh lam ≤ a2D + δ :=
        csInf_le ⟨0, fun _ hr' ↦ hr'.1.1.le⟩
          ⟨⟨h2D_spec.1.1.trans (by linarith), hδ.1.le.trans hr.2⟩,
            (hc ⟨(le_max_right _ _).trans_lt hlam.1, hlam.2⟩).le⟩
      exact hlam_s2.2 r ⟨ha_le.trans_lt hδ.1, hr.2⟩
    have hw_cont_r : Continuous (fun lam ↦ w lam r) :=
      (continuous_weightedRadialShoot_uncurry m 0 hm hR hh).comp
        (continuous_id.prodMk continuous_const)
    have hm_lt : max lamD c < lam2D := max_lt hlamD_lt_2D hc_lt
    have hneBot : (𝓝[Ioo (max lamD c) lam2D] lam2D).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 <| by
        rw [closure_Ioo hm_lt.ne]; exact right_mem_Icc.2 hm_lt.le
    exact le_of_tendsto (hw_cont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun lam hlam ↦ (hneg_tail lam hlam).le)
  have hw2D_neg_ioo : ∀ r ∈ Ioo a2D R, w lam2D r < 0 := fun r hr ↦ by
    refine lt_of_le_of_ne (hw2D_le r (Ioo_subset_Ioc_self hr)) fun h0 ↦ ?_
    have hloc : IsLocalMax (w lam2D) r := by
      refine Filter.eventually_iff_exists_mem.2 ⟨Ioo a2D R, isOpen_Ioo.mem_nhds hr, fun s hs ↦ ?_⟩
      rw [h0]; exact hw2D_le s (Ioo_subset_Ioc_self hs)
    exact deriv_ne_zero_of_weightedRadialShoot_eq_zero m 0 hm hR hh lam2D
      ⟨h2D_spec.1.1.trans hr.1, hr.2.le⟩ h0 hloc.deriv_eq_zero
  have hw2D_R : w lam2D R = 0 := by
    refine le_antisymm (hw2D_le R ⟨h2D_spec.1.2, le_rfl⟩) ?_
    by_contra hneg
    have hnot : lam2D ∈ weightedRadialSecondPosSet m hm hR hh := ⟨hlamD_lt_2D, fun r hr ↦ by
      rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
      · exact hw2D_neg_ioo r ⟨hr.1, hr_lt⟩
      · exact not_le.1 hneg⟩
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.1
      ((continuous_deriv_weightedRadialShoot_uncurry m 0 hm hR hh).continuousAt (x := (lam2D, a2D)))
      ((-deriv (w lam2D) a2D) / 2) (half_pos (neg_pos.2 h2D_spec.2.2.2))
    let η : ℝ := min (min (a2D / 2) ((R - a2D) / 2)) (ε₁ / 2)
    have hη_pos : 0 < η :=
      lt_min (lt_min (half_pos h2D_spec.1.1) (half_pos (sub_pos.2 h2D_spec.1.2)))
        (half_pos hε₁_pos)
    have ha_sub_pos : 0 < a2D - η := by
      have h1 : η ≤ min (a2D / 2) ((R - a2D) / 2) := min_le_left _ _
      have h2 : min (a2D / 2) ((R - a2D) / 2) ≤ a2D / 2 := min_le_left _ _
      linarith
    have ha_add_lt : a2D + η < R := by
      have h1 : η ≤ min (a2D / 2) ((R - a2D) / 2) := min_le_left _ _
      have h2 : min (a2D / 2) ((R - a2D) / 2) ≤ (R - a2D) / 2 := min_le_right _ _
      linarith
    obtain ⟨r₁, hr₁, hr₁_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 ha_sub_pos.le⟩
      ((isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam2D).continuousOn.mono
        (Icc_subset_Icc_right (by linarith [ha_add_lt])))
    set c₁ : ℝ := w lam2D r₁
    have hc₁_pos : 0 < c₁ := h2D_spec.2.1 r₁ ⟨hr₁.1, by linarith [hr₁.2]⟩
    obtain ⟨r₂, hr₂, hr₂_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨R, right_mem_Icc.2 ha_add_lt.le⟩
      ((isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam2D).continuousOn.mono
        (Icc_subset_Icc (by linarith [ha_sub_pos]) le_rfl))
    set c₂ : ℝ := w lam2D r₂
    have hc₂_neg : c₂ < 0 := hnot.2 r₂ ⟨by linarith [hr₂.1], hr₂.2⟩
    let K₁ : Set (ℝ × ℝ) := Icc (lam2D - 1) (lam2D + 1) ×ˢ Icc 0 (a2D - η)
    let K₂ : Set (ℝ × ℝ) := Icc (lam2D - 1) (lam2D + 1) ×ˢ Icc (a2D + η) R
    have huc₁ : UniformContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) K₁ :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuous_weightedRadialShoot_uncurry m 0 hm hR hh).continuousOn
    have huc₂ : UniformContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) K₂ :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuous_weightedRadialShoot_uncurry m 0 hm hR hh).continuousOn
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.1 huc₁ (c₁ / 2) (half_pos hc₁_pos)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.1 huc₂ (-c₂ / 2)
      (half_pos (neg_pos.2 hc₂_neg))
    let δ : ℝ := min (min (ε₁ / 2) (δ₁ / 2)) (min (δ₂ / 2) (1 / 2))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min (half_pos hε₁_pos) (half_pos hδ₁_pos))
        (lt_min (half_pos hδ₂_pos) (by positivity))
    have hδ_le1 : δ ≤ 1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
    let lam : ℝ := lam2D + δ
    have hlam_gt : lam2D < lam := by linarith
    have hw_pos_l : ∀ r ∈ Icc 0 (a2D - η), 0 < w lam r := fun r hr ↦ by
      have hlam_mem : lam ∈ Icc (lam2D - 1) (lam2D + 1) := ⟨by linarith, by linarith⟩
      have hdist : dist (lam, r) (lam2D, r) < δ₁ := by
        have hlt : δ < δ₁ :=
          (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos))
        simpa [Prod.dist_eq, Real.dist_eq, lam, abs_of_pos hδ_pos] using ⟨hlt, hδ₁_pos⟩
      have hdiff := hδ₁ (lam, r) ⟨hlam_mem, hr⟩ (lam2D, r) ⟨⟨by linarith, by linarith⟩, hr⟩ hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      dsimp only at hdiff
      have hc_le : c₁ ≤ w lam2D r := hr₁_min hr
      linarith
    have hw_neg_r : ∀ r ∈ Icc (a2D + η) R, w lam r < 0 := fun r hr ↦ by
      have hlam_mem : lam ∈ Icc (lam2D - 1) (lam2D + 1) := ⟨by linarith, by linarith⟩
      have hdist : dist (lam, r) (lam2D, r) < δ₂ := by
        have hlt : δ < δ₂ :=
          (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₂_pos))
        simpa [Prod.dist_eq, Real.dist_eq, lam, abs_of_pos hδ_pos] using ⟨hlt, hδ₂_pos⟩
      have hdiff := hδ₂ (lam, r) ⟨hlam_mem, hr⟩ (lam2D, r) ⟨⟨by linarith, by linarith⟩, hr⟩ hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      dsimp only at hdiff
      have hc_le : w lam2D r ≤ c₂ := hr₂_max hr
      linarith
    have hspec_lam := weightedRadialFirstNode_spec m hm hR hh (hlamD_lt_2D.trans hlam_gt)
    set a := weightedRadialFirstNode m hm hR hh lam
    have ha_gt : a2D - η < a := by
      by_contra hle
      exact (hw_pos_l a ⟨hspec_lam.1.1.le, not_lt.1 hle⟩).ne' hspec_lam.2.2.1
    have hderiv_neg : ∀ r ∈ Icc a (a2D + η), deriv (w lam) r < 0 := fun r hr ↦ by
      have hdist : dist (lam, r) (lam2D, a2D) < ε₁ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨?_, ?_⟩
        · have hlt : δ < ε₁ :=
            (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁_pos))
          simpa [lam, abs_of_pos hδ_pos] using hlt
        · have h1 : |r - a2D| ≤ η := by
            rw [abs_le]; refine ⟨by linarith [hr.1, ha_gt], by linarith [hr.2]⟩
          exact h1.trans_lt ((min_le_right _ (ε₁ / 2)).trans_lt (half_lt_self hε₁_pos))
      have hdiff := hε₁ hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    have hmem : lam ∈ weightedRadialSecondPosSet m hm hR hh := by
      refine ⟨hlamD_lt_2D.trans hlam_gt, fun r hr ↦ ?_⟩
      rcases lt_or_ge r (a2D + η) with hr_lt | hr_ge
      · have hmvt := exists_hasDerivAt_eq_slope (w lam) (deriv (w lam)) hr.1
          ((isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam).continuousOn.mono
            (Icc_subset_Icc hspec_lam.1.1.le (hr_lt.le.trans ha_add_lt.le)))
          (fun s hs ↦ (isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam).hasDerivAt_left
            ⟨hspec_lam.1.1.trans hs.1, hs.2.trans_le (hr_lt.le.trans ha_add_lt.le)⟩)
        obtain ⟨s, hs, hsl⟩ := hmvt
        have hneg_s : deriv (w lam) s < 0 := hderiv_neg s ⟨hs.1.le, hs.2.le.trans hr_lt.le⟩
        have hsub_pos : 0 < r - a := sub_pos.2 hr.1
        dsimp only [w] at hsl
        rw [eq_div_iff hsub_pos.ne', hspec_lam.2.2.1, sub_zero] at hsl
        rw [← hsl]; exact mul_neg_of_neg_of_pos hneg_s hsub_pos
      · exact hw_neg_r r ⟨hr_ge, hr.2⟩
    have hle := le_csSup hS₂_bdd hmem
    linarith
  have hdw2D_R : 0 < deriv (w lam2D) R := by
    have hne := deriv_ne_zero_of_weightedRadialShoot_eq_zero m 0 hm hR hh lam2D
      ⟨hR, le_rfl⟩ hw2D_R
    refine lt_of_le_of_ne ?_ hne.symm
    have hnot_R : R ∉ Ioo a2D R := fun h0 ↦ lt_irrefl R h0.2
    have hsl : Tendsto (fun r ↦ slope (w lam2D) R r) (𝓝[Ioo a2D R] R) (𝓝 (deriv (w lam2D) R)) :=
      (hasDerivWithinAt_iff_tendsto_slope' hnot_R).1
        (((isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam2D).hasDerivWithinAt_left hR
          ⟨hR.le, le_rfl⟩).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc h2D_spec.1.1.le le_rfl)))
    have hneBot : (𝓝[Ioo a2D R] R).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo h2D_spec.1.2.ne]; exact right_mem_Icc.2 h2D_spec.1.2.le
    refine ge_of_tendsto hsl (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    rw [slope_def_field, hw2D_R, sub_zero]
    exact div_nonneg_of_nonpos (hw2D_neg_ioo r hr).le (sub_nonpos.2 hr.2.le)
  let q : ℝ → ℝ := fun lam ↦ deriv (w lam) R / w lam R
  have hq_cont : ContinuousOn q (Ioo lamD lam2D) :=
    (continuous_deriv_weightedRadialShoot_right m 0 hm hR hh).continuousOn.div
      ((continuous_weightedRadialShoot_uncurry m 0 hm hR hh).comp
        (continuous_id.prodMk continuous_const)).continuousOn
      fun lam hlam ↦ (hIoo_sub hlam |>.2 R ⟨(weightedRadialFirstNode_spec m hm hR hh hlam.1).1.2,
        le_rfl⟩).ne
  obtain ⟨_, hwD_R, hdwD_R⟩ := weightedRadialShoot_dirichlet_eq_zero m 0 hm hR hh
  have hw_contR : Continuous (fun lam ↦ w lam R) :=
    (continuous_weightedRadialShoot_uncurry m 0 hm hR hh).comp
      (continuous_id.prodMk continuous_const)
  have hq_top : Tendsto q (𝓝[>] lamD) atTop := by
    have hdw_lim : Tendsto (fun lam ↦ -deriv (w lam) R) (𝓝[>] lamD)
        (𝓝 (-deriv (w lamD) R)) :=
      ((continuous_deriv_weightedRadialShoot_right m 0 hm hR hh).neg.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hw_tend0 : Tendsto (fun lam ↦ -w lam R) (𝓝[>] lamD) (𝓝 0) := by
      have h1 : Tendsto (fun lam ↦ -w lam R) (𝓝[>] lamD) (𝓝 (-w lamD R)) :=
        (hw_contR.continuousAt (x := lamD)).tendsto.neg.mono_left nhdsWithin_le_nhds
      dsimp only [w, lamD] at h1
      rwa [hwD_R, neg_zero] at h1
    have hev_neg : ∀ᶠ lam in 𝓝[>] lamD, 0 < -w lam R := by
      filter_upwards [Ioo_mem_nhdsGT hlamD_lt_2D] with lam hlam
      exact neg_pos.2 ((hIoo_sub hlam).2 R ⟨(weightedRadialFirstNode_spec m hm hR hh hlam.1).1.2,
        le_rfl⟩)
    have hinv_top : Tendsto (fun lam ↦ (-w lam R)⁻¹) (𝓝[>] lamD) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hw_tend0, hev_neg⟩)
    have hprod_top : Tendsto (fun lam ↦ (-deriv (w lam) R) * (-w lam R)⁻¹) (𝓝[>] lamD) atTop :=
      hdw_lim.pos_mul_atTop (neg_pos.2 hdwD_R) hinv_top
    refine hprod_top.congr fun lam ↦ ?_
    rw [← div_eq_mul_inv, neg_div_neg_eq]
  have hq_bot : Tendsto q (𝓝[<] lam2D) atBot := by
    have hdw_lim : Tendsto (fun lam ↦ deriv (w lam) R) (𝓝[<] lam2D) (𝓝 (deriv (w lam2D) R)) :=
      (continuous_deriv_weightedRadialShoot_right m 0 hm hR hh).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hw_tend0 : Tendsto (fun lam ↦ -w lam R) (𝓝[<] lam2D) (𝓝 0) := by
      have h1 : Tendsto (fun lam ↦ -w lam R) (𝓝[<] lam2D) (𝓝 (-w lam2D R)) :=
        (hw_contR.continuousAt (x := lam2D)).tendsto.neg.mono_left nhdsWithin_le_nhds
      rwa [hw2D_R, neg_zero] at h1
    have hev_neg : ∀ᶠ lam in 𝓝[<] lam2D, 0 < -w lam R := by
      filter_upwards [Ioo_mem_nhdsLT hlamD_lt_2D] with lam hlam
      exact neg_pos.2 ((hIoo_sub hlam).2 R ⟨(weightedRadialFirstNode_spec m hm hR hh hlam.1).1.2,
        le_rfl⟩)
    have hinv_top : Tendsto (fun lam ↦ (-w lam R)⁻¹) (𝓝[<] lam2D) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hw_tend0, hev_neg⟩)
    have hprod_top : Tendsto (fun lam ↦ deriv (w lam) R * (-w lam R)⁻¹) (𝓝[<] lam2D) atTop :=
      hdw_lim.pos_mul_atTop hdw2D_R hinv_top
    refine tendsto_neg_atTop_iff.1 (hprod_top.congr fun lam ↦ ?_)
    dsimp only [q]; rw [← div_eq_mul_inv, div_neg]
  obtain ⟨lam_hi, hq_hi, hlam_hi_mem⟩ :=
    ((hq_top.eventually (eventually_gt_atTop (-α))).and (Ioo_mem_nhdsGT hlamD_lt_2D)).exists
  obtain ⟨lam_lo, hq_lo, hlam_lo_mem⟩ :=
    ((hq_bot.eventually (eventually_lt_atBot (-α))).and (Ioo_mem_nhdsLT hlamD_lt_2D)).exists
  have hle_lohi : lam_hi ≤ lam_lo := by
    by_contra hgt
    have hanti := weightedRadialShoot_ratio_strictAntiOn_second m hm hR hh hlam_lo_mem.1
      (not_le.1 hgt) (hIoo_sub hlam_hi_mem)
    change q lam_hi < q lam_lo at hanti
    linarith
  have hsub_lohi : Icc lam_hi lam_lo ⊆ Ioo lamD lam2D :=
    Icc_subset_Ioo hlam_hi_mem.1 hlam_lo_mem.2
  have hivt : -α ∈ Set.Icc (q lam_lo) (q lam_hi) := ⟨hq_lo.le, hq_hi.le⟩
  obtain ⟨τ₂, hτ₂_mem, hτ₂_eq⟩ := intermediate_value_Icc' hle_lohi (hq_cont.mono hsub_lohi) hivt
  have hτ₂_ioo : τ₂ ∈ Ioo lamD lam2D := hsub_lohi hτ₂_mem
  have hτ₁_lt_D : τ₁ < lamD := weightedRadialRobinFirstEig_lt_dirichlet m 0 hm hR hh α
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := hτ₁_lt_D.trans hτ₂_ioo.1
  have hspec_τ₂ := weightedRadialFirstNode_spec m hm hR hh hτ₂_ioo.1
  set a := weightedRadialFirstNode m hm hR hh τ₂
  set f := w τ₂
  have hf_sol := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh τ₂
  have hf_s2 := hIoo_sub hτ₂_ioo
  have hf_robin : deriv f R + α * f R = 0 := by
    have hfR_ne : f R ≠ 0 := (hf_s2.2 R ⟨hspec_τ₂.1.2, le_rfl⟩).ne
    have hτ₂_eq' := hτ₂_eq
    dsimp only [q] at hτ₂_eq'
    have := (div_eq_iff hfR_ne).1 hτ₂_eq'
    linarith
  refine ⟨τ₂, f, a, hτ₁_lt_τ₂, hspec_τ₂.1, hf_sol,
    weightedRadialShoot_zero_of_zero m hm hR hh τ₂,
    deriv_weightedRadialShoot_zero_of_zero m hm hR hh τ₂, hf_robin,
    hspec_τ₂.2.1, hspec_τ₂.2.2.1, hf_s2.2, hspec_τ₂.2.2.2, ?_, ?_⟩
  · intro lam hlam u hu hu0 hurobin r hr
    have hu_eq := eq_mul_weightedRadialShoot_zero m hm hR hh hu hu0
    suffices h0 : u 0 = 0 by rw [hu_eq r hr, h0, zero_mul]
    by_contra hu0_ne
    have hw_robin : deriv (w lam) R + α * w lam R = 0 := by
      have hdu : deriv u R = u 0 * deriv (w lam) R := by
        have hdu' := (hu.hasDerivWithinAt_left hR ⟨hR.le, le_rfl⟩).derivWithin
          (uniqueDiffOn_Icc hR R ⟨hR.le, le_rfl⟩)
        have hdw' :=
          (((isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam).hasDerivWithinAt_left
            hR ⟨hR.le, le_rfl⟩).const_mul (u 0)).congr hu_eq (hu_eq R ⟨hR.le, le_rfl⟩)
            |>.derivWithin (uniqueDiffOn_Icc hR R ⟨hR.le, le_rfl⟩)
        exact hdu'.symm.trans hdw'
      rw [hdu, hu_eq R ⟨hR.le, le_rfl⟩] at hurobin
      have hmul : u 0 * (deriv (w lam) R + α * w lam R) = 0 := by linarith
      exact (mul_eq_zero.1 hmul).resolve_left hu0_ne
    rcases lt_trichotomy lam lamD with hlt | rfl | hgt
    · have hanti := weightedRadialShoot_ratio_strictAntiOn_Iio_dirichlet m 0 hm hR hh
      have hw_pos_R : 0 < w lam R :=
        (weightedRadialShoot_pos_of_lt_dirichlet m 0 hm hR hh hlt).2 R ⟨hR, le_rfl⟩
      have hw₁_pos_R : 0 < w₁ R :=
        (weightedRadialRobinFirstEig_spec m 0 hm hR hh α).2.1 R ⟨hR, le_rfl⟩
      have hq_lam : q lam = -α := by rw [div_eq_iff hw_pos_R.ne']; linarith
      have hq_τ₁ : q τ₁ = -α := by
        rw [div_eq_iff hw₁_pos_R.ne']
        linarith [(weightedRadialRobinFirstEig_spec m 0 hm hR hh α).2.2]
      have h1 : q lam < q τ₁ := hanti hτ₁_lt_D hlt hlam.1
      linarith
    · dsimp only [w, lamD] at hw_robin
      rw [hwD_R, mul_zero, add_zero] at hw_robin
      exact hdwD_R.ne hw_robin
    · have hlam_s2 := hIoo_sub ⟨hgt, hlam.2.trans hτ₂_ioo.2⟩
      have hw_neg_R : w lam R < 0 :=
        hlam_s2.2 R ⟨(weightedRadialFirstNode_spec m hm hR hh hgt).1.2, le_rfl⟩
      have hq_lam : q lam = -α := by rw [div_eq_iff hw_neg_R.ne]; linarith
      have hanti := weightedRadialShoot_ratio_strictAntiOn_second m hm hR hh hgt hlam.2 hf_s2
      change q τ₂ < q lam at hanti
      linarith
  · intro v hv horth
    have hτ₁_spec := weightedRadialRobinFirstEig_spec m 0 hm hR hh α
    have hw₁_sol := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh τ₁
    exact hw₁_sol.rayleigh_le_of_one_node_orth hm hR hh
      (fun _ ↦ deriv_weightedRadialShoot_zero_of_zero m hm hR hh τ₁)
      hτ₁_spec.2.2 (hτ₁_spec.2.1 a (Ioo_subset_Ioc_self hspec_τ₂.1)).ne'
      hf_sol hτ₁_lt_τ₂.le hspec_τ₂.1 hspec_τ₂.2.1 hspec_τ₂.2.2.1 hf_s2.2
      (fun _ ↦ deriv_weightedRadialShoot_zero_of_zero m hm hR hh τ₂) hf_robin hv horth

end SecondZeroMode

/-! ### Concrete Positive and Negative Witnesses on `[0, 1]` -/

section Witnesses

/-- **Concrete `[Nontrivial]` unit-interval Robin witnesses** (`m = 1`, `R = 1`, `h = 0`, `α = 0`):
the constant `1` solves `ℓ = 0, λ = 0`, `sin (π r / 2)` solves `ℓ = 1, λ = (π / 2)^2`, and
`cos (π r)` solves `ℓ = 0, λ = π^2`. -/
theorem weightedRadialRobin_unit_interval_witnesses :
    IsWeightedRadialSol 1 0 (fun _ ↦ 0) 0 1 (fun _ ↦ 1) ∧
    deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 ∧
    deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 + 0 * (1 : ℝ) = 0 ∧
    IsWeightedRadialSol 1 1 (fun _ ↦ 0) ((Real.pi / 2) ^ 2) 1
      (fun r ↦ Real.sin (Real.pi / 2 * r)) ∧
    Real.sin (Real.pi / 2 * 0) = 0 ∧
    deriv (fun r ↦ Real.sin (Real.pi / 2 * r)) 1 + 0 * Real.sin (Real.pi / 2 * 1) = 0 ∧
    IsWeightedRadialSol 1 0 (fun _ ↦ 0) (Real.pi ^ 2) 1 (fun r ↦ Real.cos (Real.pi * r)) ∧
    deriv (fun r ↦ Real.cos (Real.pi * r)) 0 = 0 ∧
    deriv (fun r ↦ Real.cos (Real.pi * r)) 1 + 0 * Real.cos (Real.pi * 1) = 0 := by
  have h1 : IsWeightedRadialSol 1 0 (fun _ ↦ 0) 0 1 (fun _ ↦ 1) := by
    refine ⟨contDiffOn_const, continuousOn_const, ?_, fun r _ ↦ by simp⟩
    simp [continuousOn_const]
  have hs_der : ∀ r : ℝ, deriv (fun s ↦ Real.sin (Real.pi / 2 * s)) r =
      Real.pi / 2 * Real.cos (Real.pi / 2 * r) := fun r ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi / 2 * s))
        (Real.pi / 2 * Real.cos (Real.pi / 2 * r)) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 * s) (Real.pi / 2) r := by
        simpa using (hasDerivAt_id' r).const_mul (Real.pi / 2)
      have hs := (Real.hasDerivAt_sin (Real.pi / 2 * r)).comp r hlin
      refine hs.congr_deriv ?_
      ring
    exact hd.deriv
  have hs_dder : ∀ r : ℝ, deriv (deriv (fun s ↦ Real.sin (Real.pi / 2 * s))) r =
      -((Real.pi / 2) ^ 2 * Real.sin (Real.pi / 2 * r)) := fun r ↦ by
    have heq : deriv (fun s ↦ Real.sin (Real.pi / 2 * s)) =
        fun s ↦ Real.pi / 2 * Real.cos (Real.pi / 2 * s) := funext hs_der
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 * Real.cos (Real.pi / 2 * s))
        (-((Real.pi / 2) ^ 2 * Real.sin (Real.pi / 2 * r))) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 * s) (Real.pi / 2) r := by
        simpa using (hasDerivAt_id' r).const_mul (Real.pi / 2)
      have hc := ((Real.hasDerivAt_cos (Real.pi / 2 * r)).comp r hlin).const_mul (Real.pi / 2)
      refine hc.congr_deriv ?_
      ring
    exact hd.deriv
  have hs_sol : IsWeightedRadialSol 1 1 (fun _ ↦ 0) ((Real.pi / 2) ^ 2) 1
      (fun r ↦ Real.sin (Real.pi / 2 * r)) := by
    refine ⟨?_, ?_, ?_, fun r _ ↦ ?_⟩
    · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    · have heq : deriv (fun r ↦ Real.sin (Real.pi / 2 * r)) =
          fun r ↦ Real.pi / 2 * Real.cos (Real.pi / 2 * r) := funext hs_der
      rw [heq]
      exact (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousOn
    · rw [hs_dder r]
      simp; ring
  have hc_der : ∀ r : ℝ, deriv (fun s ↦ Real.cos (Real.pi * s)) r =
      -(Real.pi * Real.sin (Real.pi * r)) := fun r ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
        (-(Real.pi * Real.sin (Real.pi * r))) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi r := by
        simpa using (hasDerivAt_id' r).const_mul Real.pi
      have hc := (Real.hasDerivAt_cos (Real.pi * r)).comp r hlin
      refine hc.congr_deriv ?_
      ring
    exact hd.deriv
  have hc_dder : ∀ r : ℝ, deriv (deriv (fun s ↦ Real.cos (Real.pi * s))) r =
      -(Real.pi ^ 2 * Real.cos (Real.pi * r)) := fun r ↦ by
    have heq : deriv (fun s ↦ Real.cos (Real.pi * s)) =
        fun s ↦ -(Real.pi * Real.sin (Real.pi * s)) := funext hc_der
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ -(Real.pi * Real.sin (Real.pi * s)))
        (-(Real.pi ^ 2 * Real.cos (Real.pi * r))) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi r := by
        simpa using (hasDerivAt_id' r).const_mul Real.pi
      have hs := (((Real.hasDerivAt_sin (Real.pi * r)).comp r hlin).const_mul Real.pi).neg
      refine hs.congr_deriv ?_
      ring
    exact hd.deriv
  have hc_sol : IsWeightedRadialSol 1 0 (fun _ ↦ 0) (Real.pi ^ 2) 1
      (fun r ↦ Real.cos (Real.pi * r)) := by
    refine ⟨?_, ?_, ?_, fun r _ ↦ ?_⟩
    · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    · have heq : deriv (fun r ↦ Real.cos (Real.pi * r)) =
          fun r ↦ -(Real.pi * Real.sin (Real.pi * r)) := funext hc_der
      rw [heq]
      exact (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).neg.continuousOn
    · rw [hc_dder r]
      simp
  refine ⟨h1, by simp, by simp, hs_sol, by simp, ?_, hc_sol, ?_, ?_⟩
  · rw [hs_der]; simp
  · rw [hc_der]; simp
  · rw [hc_der]; simp

/-- **Negative witness**: the constant function `1` is not a solution of `ODE.IsWeightedRadialSol`
at eigenvalue parameter `lam = 1` on `[0, 1]`. -/
theorem not_isWeightedRadialSol_const_one :
    ¬ IsWeightedRadialSol 1 0 (fun _ ↦ 0) 1 1 (fun _ ↦ 1) := by
  intro hsol
  have hode := hsol.ode_eq (r := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  simp at hode

end Witnesses

end ODE

end
