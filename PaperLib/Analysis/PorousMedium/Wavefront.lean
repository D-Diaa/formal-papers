module

public import PaperLib.Analysis.PorousMedium.Pressure

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Free Boundaries, Critical Wavefronts, Newman–Aronson Profiles, and Blocking Barriers

Reusable one-dimensional and radial free-boundary analysis for the porous medium equation with
Fisher–KPP reaction `u_t = Δ(u^m) + u (1 - u)` (`m > 1`): radial and one-dimensional interfaces,
Darcy's free-boundary law, critical traveling wavefronts, the exact `m = 2` Newman–Aronson
convection wavefront family, and self-similar Barenblatt blocking supersolutions.

## Main declarations

- Interfaces & Darcy's law: `radialInterface`, `rightInterface`, `IsDarcyFreeBoundary`,
  `lipschitzOnWith_of_isDarcyFreeBoundary`, `abs_interface_sub_le_of_isDarcyFreeBoundary`
- Critical wavefronts: `IsCriticalWavefrontProfile`, `IsCriticalWavefront`,
  `IsCriticalWavefront.isCriticalWavefrontProfile`, `IsCriticalWavefrontProfile.uniformContinuous`,
  `IsCriticalWavefront.tendsto_deriv_rpow_nhdsLT_zero`, `IsCriticalWavefront.continuous_deriv_rpow`
- `m = 2` Newman–Aronson family: `newmanAronsonLambda`, `newmanAronsonSpeed`,
  `newmanAronsonWavefront`, `newmanAronsonPressure`, `contDiff_newmanAronsonSpeed`,
  `hasDerivAt_newmanAronsonSpeed`, `lipschitzWith_newmanAronsonSpeed`,
  `convectionPMEOperator_newmanAronsonPressure_eq_zero`,
  `isCriticalWavefront_newmanAronsonWavefront_zero`
- Blocking barriers: `blockingInterface`, `blockingSupersolution`, `shiftedBlockingInterface`,
  `shiftedBlockingSupersolution`, `blockingSupersolution_malthusian_pde`,
  `radialPMEOperator_blockingSupersolution_nonneg`,
  `radialPMEOperator_shiftedBlockingSupersolution_nonneg`, `blockingSupersolution_calibration`
-/

@[expose] public section

open Filter Real Set
open scoped ContDiff NNReal Topology

noncomputable section

namespace PorousMedium

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t :=
  (((hasDerivAt_id t).const_mul a).congr_deriv (mul_one a)).exp.congr_deriv (mul_comm _ _)

/-! ### 1. Free-Boundary Interfaces and Darcy's Law -/

section FreeBoundary

/-- Radial free-boundary interface `h_u(t) = inf {r ≥ 0 | u(r, t) = 0}`. -/
def radialInterface (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := sInf {r : ℝ | 0 ≤ r ∧ u r t = 0}

theorem radialInterface_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    radialInterface u t = sInf {r : ℝ | 0 ≤ r ∧ u r t = 0} := rfl

private lemma bddBelow_radialZeroSet (u : ℝ → ℝ → ℝ) (t : ℝ) :
    BddBelow {r : ℝ | 0 ≤ r ∧ u r t = 0} := ⟨0, fun _ hr ↦ hr.1⟩

/-- Nonnegativity of `radialInterface` when the nonnegative zero set is nonempty. -/
theorem radialInterface_nonneg {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hne : {r : ℝ | 0 ≤ r ∧ u r t = 0}.Nonempty) : 0 ≤ radialInterface u t :=
  le_csInf hne fun _ hr ↦ hr.1

/-- Any nonnegative zero of `u(·, t)` is an upper bound for `radialInterface u t`. -/
theorem radialInterface_le {u : ℝ → ℝ → ℝ} {t r : ℝ} (hr : 0 ≤ r) (hu : u r t = 0) :
    radialInterface u t ≤ r := csInf_le (bddBelow_radialZeroSet u t) ⟨hr, hu⟩

/-- Comparison monotonicity for radial free-boundary interfaces. -/
theorem radialInterface_mono {u₁ u₂ : ℝ → ℝ → ℝ} {t : ℝ} (h₁ : ∀ r ≥ 0, 0 ≤ u₁ r t)
    (hle : ∀ r ≥ 0, u₁ r t ≤ u₂ r t) (hne : {r : ℝ | 0 ≤ r ∧ u₂ r t = 0}.Nonempty) :
    radialInterface u₁ t ≤ radialInterface u₂ t :=
  csInf_le_csInf (bddBelow_radialZeroSet u₁ t) hne fun r ⟨hr, hu₂⟩ ↦
    ⟨hr, le_antisymm (hu₂ ▸ hle r hr) (h₁ r hr)⟩

/-- A continuous profile on `[0, ∞)` with nonempty zero set vanishes at `radialInterface`. -/
theorem apply_radialInterface_eq_zero {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hc : ContinuousOn (fun r ↦ u r t) (Set.Ici 0))
    (hne : {r : ℝ | 0 ≤ r ∧ u r t = 0}.Nonempty) : u (radialInterface u t) t = 0 :=
  ((hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton).csInf_mem hne
    (bddBelow_radialZeroSet u t)).2

/-- A nonnegative profile on `[0, ∞)` is strictly positive strictly left of `radialInterface`. -/
theorem pos_of_lt_radialInterface {u : ℝ → ℝ → ℝ} {t r : ℝ}
    (hnn : ∀ x ≥ 0, 0 ≤ u x t) (hr₀ : 0 ≤ r) (hr : r < radialInterface u t) : 0 < u r t :=
  (hnn r hr₀).lt_of_ne' fun h0 ↦ hr.not_ge (radialInterface_le hr₀ h0)

/-- One-dimensional right free-boundary interface `ξ_+(w) = sup {x ∈ ℝ | w(x) > 0}`. -/
def rightInterface (w : ℝ → ℝ) : ℝ := sSup {x : ℝ | 0 < w x}

theorem rightInterface_def (w : ℝ → ℝ) : rightInterface w = sSup {x : ℝ | 0 < w x} := rfl

/-- Every positivity point of `w` lies at or to the left of `rightInterface w`. -/
theorem le_rightInterface {w : ℝ → ℝ} {x : ℝ} (hbdd : BddAbove {y : ℝ | 0 < w y})
    (hx : 0 < w x) : x ≤ rightInterface w := le_csSup hbdd hx

/-- An upper bound on the positivity set of `w` bounds `rightInterface w` above. -/
theorem rightInterface_le {w : ℝ → ℝ} {b : ℝ} (hne : {x : ℝ | 0 < w x}.Nonempty)
    (hb : ∀ x, 0 < w x → x ≤ b) : rightInterface w ≤ b := csSup_le hne hb

/-- If the positivity set of `w` is `(-∞, a)`, then `rightInterface w = a`. -/
theorem rightInterface_eq_of_Iio {w : ℝ → ℝ} {a : ℝ} (hpos : ∀ x, 0 < w x ↔ x < a) :
    rightInterface w = a := by
  rw [rightInterface_def, show {x : ℝ | 0 < w x} = Set.Iio a from Set.ext hpos, csSup_Iio]

/-- Comparison monotonicity for one-dimensional right interfaces. -/
theorem rightInterface_mono {w₁ w₂ : ℝ → ℝ} (hle : ∀ x, w₁ x ≤ w₂ x)
    (hne : {x : ℝ | 0 < w₁ x}.Nonempty) (hbdd : BddAbove {x : ℝ | 0 < w₂ x}) :
    rightInterface w₁ ≤ rightInterface w₂ :=
  csSup_le_csSup hbdd hne fun x hx ↦ hx.trans_le (hle x)

/-- Translation equivariance of `rightInterface` under right shifts `x ↦ w (x - a)`. -/
theorem rightInterface_translate {w : ℝ → ℝ} (a : ℝ) (hne : {x : ℝ | 0 < w x}.Nonempty)
    (hbdd : BddAbove {x : ℝ | 0 < w x}) :
    rightInterface (fun x ↦ w (x - a)) = rightInterface w + a := by
  have heq : {x : ℝ | 0 < w (x - a)} = (· + a) '' {y : ℝ | 0 < w y} := Set.ext fun x ↦
    ⟨fun hx ↦ ⟨x - a, hx, sub_add_cancel x a⟩,
      fun ⟨y, hy, h⟩ ↦ h ▸ by simpa only [Set.mem_ofPred_eq, add_sub_cancel_right] using hy⟩
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddAbove ((· + a) '' {y : ℝ | 0 < w y}) :=
    ⟨M + a, by rintro _ ⟨y, hy, rfl⟩; linarith [hM hy]⟩
  rw [rightInterface_def, rightInterface_def, heq]
  exact le_antisymm
    (csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; linarith [le_csSup ⟨M, hM⟩ hy]))
    (le_sub_iff_add_le.mp (csSup_le hne fun y hy ↦
      le_sub_iff_add_le.mpr (le_csSup hbdd' ⟨y, hy, rfl⟩)))

/-- A continuous nonnegative function vanishes at and to the right of its right interface. -/
theorem eq_zero_of_ge_rightInterface {w : ℝ → ℝ} (hnn : ∀ x, 0 ≤ w x) (hc : Continuous w)
    (hbdd : BddAbove {x : ℝ | 0 < w x}) {x : ℝ} (hx : rightInterface w ≤ x) : w x = 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact le_antisymm (le_of_not_gt fun hpos ↦ hlt.not_ge (le_rightInterface hbdd hpos)) (hnn x)
  · by_contra hne
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hc.continuousAt (w (rightInterface w)) ((hnn _).lt_of_ne' hne)
    have hd := hball (x := rightInterface w + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    rw [Real.dist_eq] at hd
    have hpt : 0 < w (rightInterface w + δ / 2) := by linarith [(abs_lt.mp hd).1]
    linarith [le_rightInterface hbdd hpt]

/-- Darcy's free-boundary law on `I`: `h > 0` is differentiable on `I`, `v(·, t)` is continuous on
`[0, h(t)]`, differentiable on `(0, h(t))`, positive on `[0, h(t))`, vanishes at `h(t)`, and
satisfies `lim_{r → h(t)⁻} v_r(r, t) = -h'(t)`. -/
def IsDarcyFreeBoundary (I : Set ℝ) (h : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, 0 < h t) ∧ (∀ t ∈ I, DifferentiableAt ℝ h t) ∧
    (∀ t ∈ I, ContinuousOn (fun r ↦ v r t) (Set.Icc 0 (h t))) ∧
    (∀ t ∈ I, ∀ r ∈ Set.Ioo 0 (h t), DifferentiableAt ℝ (fun x ↦ v x t) r) ∧
    (∀ t ∈ I, ∀ r ∈ Set.Ico 0 (h t), 0 < v r t) ∧ (∀ t ∈ I, v (h t) t = 0) ∧
    (∀ t ∈ I, Tendsto (fun r ↦ deriv (fun x ↦ v x t) r) (𝓝[<] h t) (𝓝 (-deriv h t)))

theorem isDarcyFreeBoundary_def (I : Set ℝ) (h : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    IsDarcyFreeBoundary I h v = ((∀ t ∈ I, 0 < h t) ∧ (∀ t ∈ I, DifferentiableAt ℝ h t) ∧
      (∀ t ∈ I, ContinuousOn (fun r ↦ v r t) (Set.Icc 0 (h t))) ∧
      (∀ t ∈ I, ∀ r ∈ Set.Ioo 0 (h t), DifferentiableAt ℝ (fun x ↦ v x t) r) ∧
      (∀ t ∈ I, ∀ r ∈ Set.Ico 0 (h t), 0 < v r t) ∧ (∀ t ∈ I, v (h t) t = 0) ∧
      (∀ t ∈ I, Tendsto (fun r ↦ deriv (fun x ↦ v x t) r) (𝓝[<] h t) (𝓝 (-deriv h t)))) := rfl

theorem isDarcyFreeBoundary_iff {I : Set ℝ} {h : ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    IsDarcyFreeBoundary I h v ↔ (∀ t ∈ I, 0 < h t) ∧ (∀ t ∈ I, DifferentiableAt ℝ h t) ∧
      (∀ t ∈ I, ContinuousOn (fun r ↦ v r t) (Set.Icc 0 (h t))) ∧
      (∀ t ∈ I, ∀ r ∈ Set.Ioo 0 (h t), DifferentiableAt ℝ (fun x ↦ v x t) r) ∧
      (∀ t ∈ I, ∀ r ∈ Set.Ico 0 (h t), 0 < v r t) ∧ (∀ t ∈ I, v (h t) t = 0) ∧
      (∀ t ∈ I, Tendsto (fun r ↦ deriv (fun x ↦ v x t) r) (𝓝[<] h t) (𝓝 (-deriv h t))) := Iff.rfl

section DarcyProps
variable {I : Set ℝ} {h : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

/-- Under Darcy's free-boundary law, `h'(t) ≥ 0` (equivalently `v_r(h(t)⁻, t) ≤ 0`) on `I`. -/
theorem IsDarcyFreeBoundary.deriv_nonneg (hD : IsDarcyFreeBoundary I h v) {t : ℝ} (ht : t ∈ I) :
    0 ≤ deriv h t := by
  by_contra hneg; push Not at hneg
  obtain ⟨δ, hδ, hpos⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hD.2.2.2.2.2.2 t ht) (-deriv h t) (neg_pos.mpr hneg)
  set r := max (h t / 2) (h t - δ / 2)
  have hr₀ : 0 < r := lt_of_lt_of_le (half_pos (hD.1 t ht)) (le_max_left _ _)
  have hrh : r < h t := max_lt (half_lt_self (hD.1 t ht)) (by linarith)
  obtain ⟨ρ, hρ, hslope⟩ := exists_deriv_eq_slope (fun x ↦ v x t) hrh
    ((hD.2.2.1 t ht).mono (Set.Icc_subset_Icc hr₀.le le_rfl))
    fun x hx ↦ (hD.2.2.2.1 t ht x ⟨hr₀.trans hx.1, hx.2⟩).differentiableWithinAt
  have hρ_neg : deriv (fun x ↦ v x t) ρ < 0 := by
    rw [hslope, hD.2.2.2.2.2.1 t ht, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hD.2.2.2.2.1 t ht r ⟨hr₀.le, hrh⟩))
      (sub_pos.mpr hrh)
  have hd := hpos hρ.2 (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
    linarith [le_max_right (h t / 2) (h t - δ / 2), hρ.1])
  rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]

/-- Under Darcy's free-boundary law on a convex interval `I`, the interface `h` is nondecreasing. -/
theorem IsDarcyFreeBoundary.monotoneOn (hI : Convex ℝ I) (hD : IsDarcyFreeBoundary I h v) :
    MonotoneOn h I :=
  monotoneOn_of_deriv_nonneg hI (fun _ ht ↦ (hD.2.1 _ ht).continuousAt.continuousWithinAt)
    (fun _ ht ↦ (hD.2.1 _ (interior_subset ht)).differentiableWithinAt)
    fun _ ht ↦ hD.deriv_nonneg (interior_subset ht)

/-- Quantitative growth bound `0 ≤ h(t₂) - h(t₁) ≤ M (t₂ - t₁)` under Darcy's law with `h' ≤ M`. -/
theorem IsDarcyFreeBoundary.sub_le_mul {M : ℝ} (hI : Convex ℝ I) (hD : IsDarcyFreeBoundary I h v)
    (hM : ∀ t ∈ I, deriv h t ≤ M) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hle : t₁ ≤ t₂) :
    0 ≤ h t₂ - h t₁ ∧ h t₂ - h t₁ ≤ M * (t₂ - t₁) := by
  refine ⟨sub_nonneg.mpr (hD.monotoneOn hI ht₁ ht₂ hle), hle.eq_or_lt.elim (fun e ↦ by simp [e])
    fun hlt ↦ ?_⟩
  have hsub : Set.Icc t₁ t₂ ⊆ I := hI.ordConnected.out ht₁ ht₂
  obtain ⟨τ, hτ, hslope⟩ := exists_deriv_eq_slope h hlt
    (fun _ ht ↦ (hD.2.1 _ (hsub ht)).continuousAt.continuousWithinAt)
    fun _ ht ↦ (hD.2.1 _ (hsub (Set.Ioo_subset_Icc_self ht))).differentiableWithinAt
  have hτM := hM τ (hsub (Set.Ioo_subset_Icc_self hτ))
  rwa [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hτM

/-- Symmetric Lipschitz difference bound `|h(t₂) - h(t₁)| ≤ M |t₂ - t₁|` under Darcy's law. -/
theorem abs_interface_sub_le_of_isDarcyFreeBoundary {M : ℝ} (hI : Convex ℝ I)
    (hD : IsDarcyFreeBoundary I h v) (hM : ∀ t ∈ I, deriv h t ≤ M) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : |h t₂ - h t₁| ≤ M * |t₂ - t₁| := by
  rcases le_total t₁ t₂ with hle | hle
  · obtain ⟨h0, h1⟩ := hD.sub_le_mul hI hM ht₁ ht₂ hle
    rwa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]
  · obtain ⟨h0, h1⟩ := hD.sub_le_mul hI hM ht₂ ht₁ hle
    rwa [abs_sub_comm, abs_sub_comm t₂ t₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Under Darcy's law with `h' ≤ M` on a convex set `I`, the interface `h` is `M`-Lipschitz on `I`.
-/
theorem lipschitzOnWith_of_isDarcyFreeBoundary {M : ℝ≥0} (hI : Convex ℝ I)
    (hD : IsDarcyFreeBoundary I h v) (hM : ∀ t ∈ I, deriv h t ≤ (M : ℝ)) :
    LipschitzOnWith M h I :=
  LipschitzOnWith.of_dist_le_mul fun _ ht₁ _ ht₂ ↦ by
    simpa only [Real.dist_eq, abs_sub_comm] using
      abs_interface_sub_le_of_isDarcyFreeBoundary hI hD hM ht₂ ht₁
end DarcyProps

/-- The identically zero interface does not satisfy `IsDarcyFreeBoundary` on `(0, ∞)`. -/
theorem not_isDarcyFreeBoundary_zero :
    ¬ IsDarcyFreeBoundary (Set.Ioi (0 : ℝ)) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.1 1 one_pos)

end FreeBoundary

/-! ### 2. Critical Porous-Medium Fisher–KPP Wavefronts -/

section CriticalWavefront

/-- Lightweight profile predicate for a normalized critical wavefront: continuous on `ℝ`, strictly
decreasing on `(-∞, 0]`, vanishing on `[0, ∞)`, and tending to `1` as `ξ → -∞`. -/
def IsCriticalWavefrontProfile (Φ : ℝ → ℝ) : Prop :=
  Continuous Φ ∧ StrictAntiOn Φ (Set.Iic 0) ∧ (∀ ξ ≥ 0, Φ ξ = 0) ∧ Tendsto Φ atBot (𝓝 1)

theorem isCriticalWavefrontProfile_def (Φ : ℝ → ℝ) : IsCriticalWavefrontProfile Φ =
    (Continuous Φ ∧ StrictAntiOn Φ (Set.Iic 0) ∧ (∀ ξ ≥ 0, Φ ξ = 0) ∧ Tendsto Φ atBot (𝓝 1)) := rfl

theorem isCriticalWavefrontProfile_iff {Φ : ℝ → ℝ} :
    IsCriticalWavefrontProfile Φ ↔
      Continuous Φ ∧ StrictAntiOn Φ (Set.Iic 0) ∧ (∀ ξ ≥ 0, Φ ξ = 0) ∧ Tendsto Φ atBot (𝓝 1) :=
  Iff.rfl

/-- Critical porous-medium Fisher–KPP wavefront `(c, Φ)` for `m > 1` with free boundary at `0`:
`c > 0`, `Φ ∈ C(ℝ) ∩ C^∞((-∞, 0))` with `0 < Φ < 1`, `Φ' < 0` on `(-∞, 0)`, `Φ = 0` on `[0, ∞)`,
`lim_{ξ → -∞} Φ ξ = 1`, solving `(Φ^m)'' + c Φ' + Φ(1 - Φ) = 0` on `(-∞, 0)`, and Darcy slope
`lim_{ξ → 0⁻} (P_m ∘ Φ)' ξ = -c`. -/
def IsCriticalWavefront (m c : ℝ) (Φ : ℝ → ℝ) : Prop :=
  1 < m ∧ 0 < c ∧ Continuous Φ ∧ ContDiffOn ℝ ∞ Φ (Set.Iio 0) ∧
    (∀ ξ < 0, 0 < Φ ξ ∧ Φ ξ < 1 ∧ deriv Φ ξ < 0) ∧ (∀ ξ ≥ 0, Φ ξ = 0) ∧ Tendsto Φ atBot (𝓝 1) ∧
    (∀ ξ < 0, deriv (deriv (fun y ↦ (Φ y) ^ m)) ξ + c * deriv Φ ξ + Φ ξ * (1 - Φ ξ) = 0) ∧
    Tendsto (deriv (fun y ↦ pmePressure m (Φ y))) (𝓝[<] 0) (𝓝 (-c))

theorem isCriticalWavefront_def (m c : ℝ) (Φ : ℝ → ℝ) : IsCriticalWavefront m c Φ =
    (1 < m ∧ 0 < c ∧ Continuous Φ ∧ ContDiffOn ℝ ∞ Φ (Set.Iio 0) ∧
      (∀ ξ < 0, 0 < Φ ξ ∧ Φ ξ < 1 ∧ deriv Φ ξ < 0) ∧ (∀ ξ ≥ 0, Φ ξ = 0) ∧ Tendsto Φ atBot (𝓝 1) ∧
      (∀ ξ < 0, deriv (deriv (fun y ↦ (Φ y) ^ m)) ξ + c * deriv Φ ξ + Φ ξ * (1 - Φ ξ) = 0) ∧
      Tendsto (deriv (fun y ↦ pmePressure m (Φ y))) (𝓝[<] 0) (𝓝 (-c))) := rfl

theorem isCriticalWavefront_iff {m c : ℝ} {Φ : ℝ → ℝ} :
    IsCriticalWavefront m c Φ ↔ 1 < m ∧ 0 < c ∧ Continuous Φ ∧ ContDiffOn ℝ ∞ Φ (Set.Iio 0) ∧
      (∀ ξ < 0, 0 < Φ ξ ∧ Φ ξ < 1 ∧ deriv Φ ξ < 0) ∧ (∀ ξ ≥ 0, Φ ξ = 0) ∧ Tendsto Φ atBot (𝓝 1) ∧
      (∀ ξ < 0, deriv (deriv (fun y ↦ (Φ y) ^ m)) ξ + c * deriv Φ ξ + Φ ξ * (1 - Φ ξ) = 0) ∧
      Tendsto (deriv (fun y ↦ pmePressure m (Φ y))) (𝓝[<] 0) (𝓝 (-c)) := Iff.rfl

variable {m c : ℝ} {Φ : ℝ → ℝ}

/-- Every critical wavefront satisfies the lightweight profile predicate. -/
theorem IsCriticalWavefront.isCriticalWavefrontProfile (h : IsCriticalWavefront m c Φ) :
    IsCriticalWavefrontProfile Φ := by
  refine ⟨h.2.2.1, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have hanti := strictAntiOn_of_deriv_neg (convex_Iio 0) h.2.2.1.continuousOn
    fun ξ hξ ↦ (h.2.2.2.2.1 ξ (by rwa [interior_Iio] at hξ)).2.2
  intro ξ₁ _ ξ₂ hξ₂ hlt
  rcases hξ₂.lt_or_eq with h₂ | rfl
  · exact hanti (hlt.trans h₂) h₂ hlt
  · rw [h.2.2.2.2.2.1 0 le_rfl]; exact (h.2.2.2.2.1 ξ₁ hlt).1

/-- Every critical wavefront profile is antitone on `ℝ`. -/
theorem IsCriticalWavefrontProfile.antitone (h : IsCriticalWavefrontProfile Φ) : Antitone Φ := by
  intro ξ₁ ξ₂ hle
  by_cases h₂ : ξ₂ ≤ 0
  · exact h.2.1.antitoneOn (hle.trans h₂) h₂ hle
  · rw [h.2.2.1 ξ₂ (le_of_not_ge h₂)]
    by_cases h₁ : ξ₁ ≤ 0
    · rw [← h.2.2.1 0 le_rfl]; exact h.2.1.antitoneOn h₁ le_rfl h₁
    · rw [h.2.2.1 ξ₁ (le_of_not_ge h₁)]

/-- A critical wavefront profile is positive at `ξ` iff `ξ < 0`. -/
theorem IsCriticalWavefrontProfile.pos_iff (h : IsCriticalWavefrontProfile Φ) (ξ : ℝ) :
    0 < Φ ξ ↔ ξ < 0 :=
  ⟨fun hpos ↦ by by_contra hge; linarith [h.2.2.1 ξ (le_of_not_gt hge)],
    fun hlt ↦ by rw [← h.2.2.1 0 le_rfl]; exact h.2.1 hlt.le le_rfl hlt⟩

/-- Every critical wavefront profile is everywhere nonnegative. -/
theorem IsCriticalWavefrontProfile.nonneg (h : IsCriticalWavefrontProfile Φ) (ξ : ℝ) : 0 ≤ Φ ξ :=
  (lt_or_ge ξ 0).elim (fun hξ ↦ ((h.pos_iff ξ).mpr hξ).le) fun hξ ↦ (h.2.2.1 ξ hξ).ge

/-- Every critical wavefront profile takes values strictly below `1`. -/
theorem IsCriticalWavefrontProfile.lt_one (h : IsCriticalWavefrontProfile Φ) (ξ : ℝ) : Φ ξ < 1 := by
  by_cases hξ : ξ ≤ 0
  · exact (h.2.1 (show ξ - 1 ≤ 0 by linarith) hξ (by linarith)).trans_le
      (ge_of_tendsto h.2.2.2 (eventually_atBot.mpr ⟨ξ - 1, fun _ hη ↦ h.antitone hη⟩))
  · rw [h.2.2.1 ξ (le_of_not_ge hξ)]; exact zero_lt_one

/-- Every critical wavefront profile has normalized right interface `0`. -/
theorem IsCriticalWavefrontProfile.rightInterface_eq_zero (h : IsCriticalWavefrontProfile Φ) :
    rightInterface Φ = 0 := rightInterface_eq_of_Iio h.pos_iff

/-- Every critical wavefront profile is uniformly continuous on `ℝ`. -/
theorem IsCriticalWavefrontProfile.uniformContinuous (h : IsCriticalWavefrontProfile Φ) :
    UniformContinuous Φ := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp h.2.2.2 (ε / 2) (half_pos hε))
  set R := max (-R₀) 1
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -R - 1) (b := 1)).uniformContinuousOn_of_continuous h.1.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun ξ η hdist ↦ ?_⟩
  wlog hle : ξ ≤ η generalizing ξ η
  · rw [dist_comm]; exact this η ξ (by rwa [dist_comm]) (le_of_not_ge hle)
  by_cases hηR : η ≤ -R
  · have h1 := hR₀ ξ (by linarith [le_max_left (-R₀) 1])
    have h2 := hR₀ η (by linarith [le_max_left (-R₀) 1])
    rw [Real.dist_eq] at h1 h2 ⊢
    have hsub := abs_sub (Φ ξ - 1) (Φ η - 1)
    rw [show (Φ ξ - 1) - (Φ η - 1) = Φ ξ - Φ η by ring] at hsub; linarith
  · by_cases hξ0 : 0 ≤ ξ
    · rw [h.2.2.1 ξ hξ0, h.2.2.1 η (hξ0.trans hle), dist_self]; exact hε
    · push Not at hηR hξ0
      have hdiff : η - ξ < 1 := by
        linarith [(abs_lt.mp ((Real.dist_eq ξ η ▸ hdist).trans_le (min_le_right _ _))).1]
      exact hδ₀_prop ξ ⟨by linarith, by linarith⟩ η ⟨by linarith, by linarith⟩
        (hdist.trans_le (min_le_left _ _))

/-- Shifted critical wavefront profiles `ξ ↦ Φ (ξ - ξ₀)` are antitone. -/
theorem IsCriticalWavefrontProfile.antitone_shift (h : IsCriticalWavefrontProfile Φ) (ξ₀ : ℝ) :
    Antitone (fun ξ ↦ Φ (ξ - ξ₀)) := fun _ _ hle ↦ h.antitone (sub_le_sub_right hle ξ₀)

/-- Shifted critical wavefront profiles `ξ ↦ Φ (ξ - ξ₀)` are uniformly continuous. -/
theorem IsCriticalWavefrontProfile.uniformContinuous_shift (h : IsCriticalWavefrontProfile Φ)
    (ξ₀ : ℝ) : UniformContinuous (fun ξ ↦ Φ (ξ - ξ₀)) :=
  h.uniformContinuous.comp (uniformContinuous_id.sub uniformContinuous_const)

/-- The shifted critical wavefront profile `ξ ↦ Φ (ξ - ξ₀)` has right interface `ξ₀`. -/
theorem IsCriticalWavefrontProfile.rightInterface_shift (h : IsCriticalWavefrontProfile Φ)
    (ξ₀ : ℝ) : rightInterface (fun ξ ↦ Φ (ξ - ξ₀)) = ξ₀ :=
  rightInterface_eq_of_Iio fun ξ ↦ by rw [h.pos_iff, sub_lt_zero]

/-- Monotonicity of a critical wavefront profile in the shift parameter. -/
theorem IsCriticalWavefrontProfile.shift_le_shift (h : IsCriticalWavefrontProfile Φ)
    {ξ₁ ξ₂ : ℝ} (hle : ξ₁ ≤ ξ₂) (ξ : ℝ) : Φ (ξ - ξ₁) ≤ Φ (ξ - ξ₂) :=
  h.antitone (sub_le_sub_left hle ξ)

/-- Strict monotonicity of a critical wavefront profile in the shift parameter on `(-∞, ξ₂)`. -/
theorem IsCriticalWavefrontProfile.shift_lt_shift (h : IsCriticalWavefrontProfile Φ)
    {ξ₁ ξ₂ ξ : ℝ} (hlt : ξ₁ < ξ₂) (hξ : ξ < ξ₂) : Φ (ξ - ξ₁) < Φ (ξ - ξ₂) := by
  by_cases h1 : ξ - ξ₁ ≤ 0
  · exact h.2.1 (sub_lt_zero.mpr hξ).le h1 (by linarith)
  · rw [h.2.2.1 _ (le_of_not_ge h1)]; exact (h.pos_iff _).mpr (sub_lt_zero.mpr hξ)

/-- The pressure profile `P_m ∘ Φ` of a critical wavefront is continuous on `ℝ`. -/
theorem IsCriticalWavefront.continuous_pressure (h : IsCriticalWavefront m c Φ) :
    Continuous (fun ξ ↦ pmePressure m (Φ ξ)) := by
  simp_rw [pmePressure_def]
  exact continuous_const.mul (h.2.2.1.rpow_const fun _ ↦ Or.inr (sub_pos.mpr h.1).le)

/-- The pressure profile `P_m ∘ Φ` of a critical wavefront is smooth on `(-∞, 0)`. -/
theorem IsCriticalWavefront.contDiffOn_pressure (h : IsCriticalWavefront m c Φ) :
    ContDiffOn ℝ ∞ (fun ξ ↦ pmePressure m (Φ ξ)) (Set.Iio 0) := by
  simp_rw [pmePressure_def]
  exact contDiffOn_const.mul (h.2.2.2.1.rpow_const_of_ne fun ξ hξ ↦ (h.2.2.2.2.1 ξ hξ).1.ne')

/-- The pressure profile `P_m ∘ Φ` of a critical wavefront is strictly decreasing on `(-∞, 0]`. -/
theorem IsCriticalWavefront.strictAntiOn_pressure (h : IsCriticalWavefront m c Φ) :
    StrictAntiOn (fun ξ ↦ pmePressure m (Φ ξ)) (Set.Iic 0) :=
  let hp := h.isCriticalWavefrontProfile
  fun _ hξ₁ _ hξ₂ hlt ↦
    (pmePressure_lt_pmePressure h.1 (hp.nonneg _) (hp.nonneg _)).mpr (hp.2.1 hξ₁ hξ₂ hlt)

/-- The pressure profile `P_m ∘ Φ` tends to `pmePressureEquilibrium m` as `ξ → -∞`. -/
theorem IsCriticalWavefront.tendsto_pressure_atBot (h : IsCriticalWavefront m c Φ) :
    Tendsto (fun ξ ↦ pmePressure m (Φ ξ)) atBot (𝓝 (pmePressureEquilibrium m)) := by
  have hc : ContinuousAt (pmePressure m) 1 := by
    rw [show pmePressure m = fun u ↦ (m / (m - 1)) * u ^ (m - 1) from funext (pmePressure_def m)]
    exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))
  have ht := hc.tendsto.comp h.2.2.2.2.2.2.1; rwa [pmePressure_one] at ht

/-- On `(-∞, 0)`, the pressure profile `P_m ∘ Φ` solves the zero-convection pressure ODE. -/
theorem IsCriticalWavefront.convectionPMEOperator_pressure_eq_zero (h : IsCriticalWavefront m c Φ)
    {ξ : ℝ} (hξ : ξ < 0) : convectionPMEOperator m c 0 (fun y ↦ pmePressure m (Φ y)) ξ = 0 := by
  have hdΦ := Filter.eventually_of_mem (Iio_mem_nhds hξ) fun _ hy ↦
    (h.2.2.2.1.contDiffAt (Iio_mem_nhds hy)).differentiableAt (by simp)
  have hdd := (((h.contDiffOn_pressure.of_le (by simp : ((1 : ℕ) + 1 : WithTop ℕ∞) ≤ ∞))
    |>.deriv_of_isOpen isOpen_Iio (by simp)).contDiffAt (Iio_mem_nhds hξ)).differentiableAt
    one_ne_zero
  rw [convectionPMEOperator_pmePressure_eq_zero_iff h.1 (h.2.2.2.2.1 ξ hξ).1 hdΦ hdd, zero_mul,
    add_zero]
  exact h.2.2.2.2.2.2.2.1 ξ hξ

/-- The Darcy flux `(Φ^m)'(ξ)` vanishes in the left limit as `ξ → 0⁻`. -/
theorem IsCriticalWavefront.tendsto_deriv_rpow_nhdsLT_zero (h : IsCriticalWavefront m c Φ) :
    Tendsto (deriv (fun y ↦ (Φ y) ^ m)) (𝓝[<] 0) (𝓝 0) := by
  have hΦ0 : Tendsto Φ (𝓝[<] 0) (𝓝 0) := by
    simpa only [h.2.2.2.2.2.1 0 le_rfl] using
      (h.2.2.1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul] using (hΦ0.mul h.2.2.2.2.2.2.2.2).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
      (deriv_rpow_eq_mul_deriv_pmePressure h.1 (h.2.2.2.2.1 y hy).1
        ((h.2.2.2.1.contDiffAt (Iio_mem_nhds hy)).differentiableAt (by simp))).symm)

/-- The power profile `Φ^m` is differentiable at `0` with derivative `0`. -/
theorem IsCriticalWavefront.hasDerivAt_rpow_zero (h : IsCriticalWavefront m c Φ) :
    HasDerivAt (fun y ↦ (Φ y) ^ m) 0 0 := by
  have hm0 : m ≠ 0 := by linarith [h.1]
  have hright : HasDerivWithinAt (fun y ↦ (Φ y) ^ m) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr
      (fun y hy ↦ by rw [h.2.2.2.2.2.1 y hy, Real.zero_rpow hm0])
      (by rw [h.2.2.2.2.2.1 0 le_rfl, Real.zero_rpow hm0])
  have hleft : HasDerivWithinAt (fun y ↦ (Φ y) ^ m) 0 (Set.Iic 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp h.tendsto_deriv_rpow_nhdsLT_zero ε hε
    refine ⟨δ, hδ, fun y ⟨hy_le, hy_ne⟩ hdist ↦ ?_⟩
    have hy_lt : y < 0 := lt_of_le_of_ne hy_le hy_ne
    obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope (fun z ↦ (Φ z) ^ m) hy_lt
      (h.2.2.1.rpow_const fun _ ↦ Or.inr (by linarith [h.1])).continuousOn
      fun z hz ↦ (((h.2.2.2.1.contDiffAt (Iio_mem_nhds hz.2)).differentiableAt
        (by simp)).hasDerivAt.rpow_const
          (Or.inl (h.2.2.2.2.1 z hz.2).1.ne')).differentiableAt.differentiableWithinAt
    rw [slope_def_field, show ((Φ y) ^ m - (Φ 0) ^ m) / (y - 0) = deriv (fun z ↦ (Φ z) ^ m) η by
      rw [hslope]; field_simp [hy_lt.ne]; ring]
    exact hδ_prop hη.2 (by
      rw [Real.dist_eq, sub_zero, abs_of_neg hη.2]
      rw [Real.dist_eq, sub_zero, abs_of_neg hy_lt] at hdist; linarith [hη.1])
  have hu := hleft.union hright; rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- The Darcy flux `(Φ^m)'(ξ)` vanishes identically for `ξ ≥ 0`. -/
theorem IsCriticalWavefront.deriv_rpow_eq_zero_of_nonneg (h : IsCriticalWavefront m c Φ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) : deriv (fun y ↦ (Φ y) ^ m) ξ = 0 := by
  rcases hξ.eq_or_lt with rfl | hpos
  · exact h.hasDerivAt_rpow_zero.deriv
  · have hev : (fun y ↦ (Φ y) ^ m) =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ by
        dsimp only; rw [h.2.2.2.2.2.1 y hy.le, Real.zero_rpow (by linarith [h.1])]
    simpa only [deriv_const] using hev.deriv_eq

/-- The Darcy flux `ξ ↦ (Φ^m)'(ξ)` of a critical wavefront is globally continuous on `ℝ`. -/
theorem IsCriticalWavefront.continuous_deriv_rpow (h : IsCriticalWavefront m c Φ) :
    Continuous (deriv (fun y ↦ (Φ y) ^ m)) := by
  rw [continuous_iff_continuousAt]; intro ξ
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · have hc : ContDiffOn ℝ ∞ (fun y ↦ (Φ y) ^ m) (Set.Iio 0) :=
      h.2.2.2.1.rpow_const_of_ne fun y hy ↦ (h.2.2.2.2.1 y hy).1.ne'
    exact (((hc.of_le (by simp : ((0 : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv_of_isOpen (m := (0 : ℕ))
      isOpen_Iio (by simp)).continuousOn).continuousAt (Iio_mem_nhds hlt)
  · rw [ContinuousAt, h.deriv_rpow_eq_zero_of_nonneg le_rfl]
    have hnhds : 𝓝 (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[≥] 0 := by
      rw [← nhdsWithin_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), nhdsWithin_union]
    exact (Filter.tendsto_sup.mpr ⟨h.tendsto_deriv_rpow_nhdsLT_zero, tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦
        (h.deriv_rpow_eq_zero_of_nonneg hy).symm)⟩).mono_left hnhds.le
  · exact continuousAt_const.congr (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦
      (h.deriv_rpow_eq_zero_of_nonneg hy.le).symm)

/-- The traveling wave `Φ(x - c t - ξ₀)` solves `radialPMEOperator m 1 = 0` on `{x < c t + ξ₀}`. -/
theorem IsCriticalWavefront.radialPMEOperator_travelingWave_eq_zero (h : IsCriticalWavefront m c Φ)
    (ξ₀ x t : ℝ) (hx : x < c * t + ξ₀) :
    radialPMEOperator m 1 (fun y s ↦ Φ (y - c * s - ξ₀)) x t = 0 := by
  set ξ := x - c * t - ξ₀; have hξ : ξ < 0 := by linarith
  have hdt : deriv (fun s ↦ Φ (x - c * s - ξ₀)) t = -c * deriv Φ ξ := by
    have hΦd := ((h.2.2.2.1.contDiffAt (Iio_mem_nhds hξ)).differentiableAt (by simp)).hasDerivAt
    have harg : HasDerivAt (fun s ↦ x - c * s - ξ₀) (-c) t :=
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).sub
        (hasDerivAt_const t ξ₀)).congr_deriv (by ring)
    simpa only [Function.comp_def, mul_comm] using (hΦd.comp t harg).deriv
  have hdxx : deriv (deriv (fun y ↦ (Φ (y - c * t - ξ₀)) ^ m)) x =
      deriv (deriv (fun y ↦ (Φ y) ^ m)) ξ := by
    rw [show deriv (fun y ↦ (Φ (y - c * t - ξ₀)) ^ m) =
        fun y ↦ deriv (fun z ↦ (Φ z) ^ m) (y - (c * t + ξ₀)) from funext fun y ↦ by
      simpa only [sub_sub] using deriv_comp_sub_const (f := fun z ↦ (Φ z) ^ m) (c * t + ξ₀) y,
      show ξ = x - (c * t + ξ₀) by ring]
    exact deriv_comp_sub_const (f := deriv (fun z ↦ (Φ z) ^ m)) (c * t + ξ₀) x
  rw [radialPMEOperator_def, radialLaplacian_one, hdt, hdxx]; linarith [h.2.2.2.2.2.2.2.1 ξ hξ]

/-- The traveling wave `x ↦ Φ (x - c * t - ξ₀)` has right interface `c * t + ξ₀`. -/
theorem IsCriticalWavefront.rightInterface_travelingWave (h : IsCriticalWavefront m c Φ)
    (ξ₀ t : ℝ) : rightInterface (fun x ↦ Φ (x - c * t - ξ₀)) = c * t + ξ₀ := by
  simpa only [sub_sub] using h.isCriticalWavefrontProfile.rightInterface_shift (c * t + ξ₀)

/-- The identically zero profile is not a critical wavefront profile. -/
theorem not_isCriticalWavefrontProfile_zero : ¬ IsCriticalWavefrontProfile (fun _ ↦ 0) :=
  fun h ↦ zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h.2.2.2)

/-- The identically zero profile is not a critical wavefront. -/
theorem not_isCriticalWavefront_zero (m c : ℝ) : ¬ IsCriticalWavefront m c (fun _ ↦ 0) :=
  fun h ↦ not_isCriticalWavefrontProfile_zero h.isCriticalWavefrontProfile

end CriticalWavefront

/-! ### 3. Quadratic (`m = 2`) Newman–Aronson Convection Wavefront Family -/

section NewmanAronson

/-- Decay exponent `λ(α) = (-α + √(α² + 4)) / 4` of the `m = 2` Newman–Aronson wavefront. -/
def newmanAronsonLambda (α : ℝ) : ℝ := (-α + Real.sqrt (α ^ 2 + 4)) / 4

theorem newmanAronsonLambda_def (α : ℝ) :
    newmanAronsonLambda α = (-α + Real.sqrt (α ^ 2 + 4)) / 4 := rfl

/-- Critical wave speed `c(α) = (-α + √(α² + 4)) / 2` of the `m = 2` Newman–Aronson wavefront. -/
def newmanAronsonSpeed (α : ℝ) : ℝ := (-α + Real.sqrt (α ^ 2 + 4)) / 2

theorem newmanAronsonSpeed_def (α : ℝ) :
    newmanAronsonSpeed α = (-α + Real.sqrt (α ^ 2 + 4)) / 2 := rfl

/-- Explicit `m = 2` Newman–Aronson density profile `Φ(ξ; α) = (1 - exp(λ(α) ξ))_+`. -/
def newmanAronsonWavefront (α ξ : ℝ) : ℝ := max (1 - Real.exp (newmanAronsonLambda α * ξ)) 0

theorem newmanAronsonWavefront_def (α ξ : ℝ) :
    newmanAronsonWavefront α ξ = max (1 - Real.exp (newmanAronsonLambda α * ξ)) 0 := rfl

/-- Explicit `m = 2` Newman–Aronson pressure profile `φ(ξ; α) = 2 Φ(ξ; α)`. -/
def newmanAronsonPressure (α ξ : ℝ) : ℝ := 2 * newmanAronsonWavefront α ξ

theorem newmanAronsonPressure_def (α ξ : ℝ) :
    newmanAronsonPressure α ξ = 2 * newmanAronsonWavefront α ξ := rfl

private lemma abs_lt_sqrt_sq_add_four (α : ℝ) : |α| < Real.sqrt (α ^ 2 + 4) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith)

private lemma hasDerivAt_sqrt_sq_add_four (α : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 4)) (α / Real.sqrt (α ^ 2 + 4)) α := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4) (2 * α) α :=
    ((hasDerivAt_pow 2 α).add_const (4 : ℝ)).congr_deriv (by norm_num)
  exact (hsq.sqrt (by positivity)).congr_deriv (by field_simp)

/-- Speed-exponent relation `c(α) = 2 λ(α)` for the Newman–Aronson wavefront. -/
theorem newmanAronsonSpeed_eq_two_mul_lambda (α : ℝ) :
    newmanAronsonSpeed α = 2 * newmanAronsonLambda α := by
  rw [newmanAronsonSpeed_def, newmanAronsonLambda_def]; ring

/-- Strict positivity of the Newman–Aronson decay exponent `λ(α)`. -/
theorem newmanAronsonLambda_pos (α : ℝ) : 0 < newmanAronsonLambda α := by
  rw [newmanAronsonLambda_def]; linarith [abs_lt_sqrt_sq_add_four α, le_abs_self α]

/-- Strict positivity of the Newman–Aronson wave speed `c(α)`. -/
theorem newmanAronsonSpeed_pos (α : ℝ) : 0 < newmanAronsonSpeed α := by
  rw [newmanAronsonSpeed_eq_two_mul_lambda]; linarith [newmanAronsonLambda_pos α]

/-- Characteristic quadratic equation `c(α)² + α c(α) - 1 = 0` for `newmanAronsonSpeed`. -/
theorem newmanAronsonSpeed_sq_eq (α : ℝ) :
    newmanAronsonSpeed α ^ 2 + α * newmanAronsonSpeed α - 1 = 0 := by
  rw [newmanAronsonSpeed_def]
  have hsq : Real.sqrt (α ^ 2 + 4) ^ 2 = α ^ 2 + 4 := Real.sq_sqrt (by positivity); nlinarith

/-- Characteristic quadratic equation `4 λ(α)² + 2 α λ(α) - 1 = 0` for `newmanAronsonLambda`. -/
theorem newmanAronsonLambda_sq_eq (α : ℝ) :
    4 * newmanAronsonLambda α ^ 2 + 2 * α * newmanAronsonLambda α - 1 = 0 := by
  have hc := newmanAronsonSpeed_sq_eq α; rw [newmanAronsonSpeed_eq_two_mul_lambda] at hc; linarith

/-- Rationalized representation `c(α) = 2 / (α + √(α² + 4))`. -/
theorem newmanAronsonSpeed_eq_two_div (α : ℝ) :
    newmanAronsonSpeed α = 2 / (α + Real.sqrt (α ^ 2 + 4)) := by
  have hden : 0 < α + Real.sqrt (α ^ 2 + 4) := by linarith [abs_lt_sqrt_sq_add_four α, neg_le_abs α]
  rw [newmanAronsonSpeed_def, eq_div_iff hden.ne']
  have hsq : Real.sqrt (α ^ 2 + 4) ^ 2 = α ^ 2 + 4 := Real.sq_sqrt (by positivity); nlinarith

/-- Reciprocal reflection symmetry `c(-α) = c(α)⁻¹` of `newmanAronsonSpeed`. -/
theorem newmanAronsonSpeed_neg (α : ℝ) : newmanAronsonSpeed (-α) = (newmanAronsonSpeed α)⁻¹ := by
  rw [newmanAronsonSpeed_eq_two_div α, inv_div, newmanAronsonSpeed_def]; simp only [neg_neg, neg_sq]

@[simp] theorem newmanAronsonLambda_zero : newmanAronsonLambda 0 = 1 / 2 := by
  rw [newmanAronsonLambda_def, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

@[simp] theorem newmanAronsonSpeed_zero : newmanAronsonSpeed 0 = 1 := by
  rw [newmanAronsonSpeed_eq_two_mul_lambda, newmanAronsonLambda_zero]; norm_num

/-- Explicit formula for the zero-convection Newman–Aronson wavefront `(1 - exp(ξ / 2))_+`. -/
theorem newmanAronsonWavefront_zero (ξ : ℝ) :
    newmanAronsonWavefront 0 ξ = max (1 - Real.exp (ξ / 2)) 0 := by
  rw [newmanAronsonWavefront_def, newmanAronsonLambda_zero]; ring_nf

/-- The `m = 2` pressure of `newmanAronsonWavefront α` equals `newmanAronsonPressure α`. -/
theorem pmePressure_two_newmanAronsonWavefront (α ξ : ℝ) :
    pmePressure 2 (newmanAronsonWavefront α ξ) = newmanAronsonPressure α ξ := by
  rw [pmePressure_def, newmanAronsonPressure_def]; norm_num

/-- Smoothness (`C^∞`) of the Newman–Aronson wave speed `c(α)`. -/
theorem contDiff_newmanAronsonSpeed : ContDiff ℝ ∞ newmanAronsonSpeed :=
  ((contDiff_id.neg.add (((contDiff_id.pow 2).add contDiff_const).sqrt
    fun _ ↦ by positivity)).div_const 2)

/-- First derivative of `newmanAronsonSpeed` at `α`. -/
theorem hasDerivAt_newmanAronsonSpeed (α : ℝ) :
    HasDerivAt newmanAronsonSpeed ((-1 + α / Real.sqrt (α ^ 2 + 4)) / 2) α :=
  ((hasDerivAt_id α).neg.add (hasDerivAt_sqrt_sq_add_four α)).div_const 2

/-- Explicit formula for `deriv newmanAronsonSpeed α`. -/
theorem deriv_newmanAronsonSpeed (α : ℝ) :
    deriv newmanAronsonSpeed α = (-1 + α / Real.sqrt (α ^ 2 + 4)) / 2 :=
  (hasDerivAt_newmanAronsonSpeed α).deriv

/-- Ratio form `c'(α) = -c(α) / √(α² + 4)` for the Newman–Aronson speed derivative. -/
theorem deriv_newmanAronsonSpeed_eq_neg_div (α : ℝ) :
    deriv newmanAronsonSpeed α = -(newmanAronsonSpeed α / Real.sqrt (α ^ 2 + 4)) := by
  rw [deriv_newmanAronsonSpeed, newmanAronsonSpeed_def]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < α ^ 2 + 4)).ne']; ring

/-- Strict lower bound `-1 < c'(α)` on the derivative of `newmanAronsonSpeed`. -/
theorem neg_one_lt_deriv_newmanAronsonSpeed (α : ℝ) : -1 < deriv newmanAronsonSpeed α := by
  rw [deriv_newmanAronsonSpeed]
  have hlt : -1 < α / Real.sqrt (α ^ 2 + 4) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith [abs_lt_sqrt_sq_add_four α, neg_le_abs α]
  linarith

/-- Strict negativity `c'(α) < 0` of the derivative of `newmanAronsonSpeed`. -/
theorem deriv_newmanAronsonSpeed_neg (α : ℝ) : deriv newmanAronsonSpeed α < 0 := by
  rw [deriv_newmanAronsonSpeed_eq_neg_div]
  exact neg_lt_zero.mpr (div_pos (newmanAronsonSpeed_pos α) (Real.sqrt_pos.mpr (by positivity)))

@[simp] theorem deriv_newmanAronsonSpeed_zero : deriv newmanAronsonSpeed 0 = -1 / 2 := by
  rw [deriv_newmanAronsonSpeed]; norm_num

/-- Second derivative `c''(α) = 2 / (α² + 4)^(3/2)` of `newmanAronsonSpeed`. -/
theorem hasDerivAt_deriv_newmanAronsonSpeed (α : ℝ) :
    HasDerivAt (deriv newmanAronsonSpeed) (2 / (α ^ 2 + 4) ^ ((3 : ℝ) / 2)) α := by
  rw [show deriv newmanAronsonSpeed = fun x ↦ (-1 + x / Real.sqrt (x ^ 2 + 4)) / 2 from
    funext deriv_newmanAronsonSpeed]
  have hpos : 0 < α ^ 2 + 4 := by positivity
  have hr : 0 < Real.sqrt (α ^ 2 + 4) := Real.sqrt_pos.mpr hpos
  refine (((hasDerivAt_const α (-1 : ℝ)).add
    ((hasDerivAt_id α).div (hasDerivAt_sqrt_sq_add_four α) hr.ne')).div_const 2).congr_deriv ?_
  have hpow : (α ^ 2 + 4) ^ ((3 : ℝ) / 2) = (α ^ 2 + 4) * Real.sqrt (α ^ 2 + 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
  have hsq : Real.sqrt (α ^ 2 + 4) ^ 2 = α ^ 2 + 4 := Real.sq_sqrt hpos.le
  rw [hpow]; simp only [id_eq]; field_simp [hr.ne', hpos.ne']; nlinarith

/-- Strict positivity of the second derivative `c''(α)` of `newmanAronsonSpeed`. -/
theorem deriv_deriv_newmanAronsonSpeed_pos (α : ℝ) : 0 < deriv (deriv newmanAronsonSpeed) α := by
  rw [(hasDerivAt_deriv_newmanAronsonSpeed α).deriv]
  exact div_pos two_pos (Real.rpow_pos_of_pos (by positivity) _)

/-- The Newman–Aronson wave speed `c(α)` is strictly decreasing in `α`. -/
theorem strictAnti_newmanAronsonSpeed : StrictAnti newmanAronsonSpeed :=
  strictAnti_of_deriv_neg deriv_newmanAronsonSpeed_neg

/-- The Newman–Aronson wave speed `c(α)` is strictly convex on `ℝ`. -/
theorem strictConvexOn_newmanAronsonSpeed : StrictConvexOn ℝ Set.univ newmanAronsonSpeed :=
  strictConvexOn_of_deriv2_pos convex_univ contDiff_newmanAronsonSpeed.continuous.continuousOn
    fun α _ ↦ deriv_deriv_newmanAronsonSpeed_pos α

/-- The Newman–Aronson wave speed `c(α)` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_newmanAronsonSpeed : LipschitzWith 1 newmanAronsonSpeed :=
  lipschitzWith_of_nnNorm_deriv_le (fun α ↦ (hasDerivAt_newmanAronsonSpeed α).differentiableAt)
    fun α ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_le]
      exact ⟨(neg_one_lt_deriv_newmanAronsonSpeed α).le,
        (deriv_newmanAronsonSpeed_neg α).le.trans zero_le_one⟩

/-- On `(-∞, 0)`, `newmanAronsonWavefront α ξ = 1 - exp(λ(α) ξ)`. -/
theorem newmanAronsonWavefront_of_neg {α ξ : ℝ} (hξ : ξ < 0) :
    newmanAronsonWavefront α ξ = 1 - Real.exp (newmanAronsonLambda α * ξ) :=
  max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (newmanAronsonLambda_pos α).le hξ.le)))

/-- On `[0, ∞)`, `newmanAronsonWavefront α ξ = 0`. -/
theorem newmanAronsonWavefront_of_nonneg {α ξ : ℝ} (hξ : 0 ≤ ξ) :
    newmanAronsonWavefront α ξ = 0 :=
  max_eq_right (sub_nonpos.mpr (Real.one_le_exp (mul_nonneg (newmanAronsonLambda_pos α).le hξ)))

/-- Nonnegativity of `newmanAronsonWavefront α`. -/
theorem newmanAronsonWavefront_nonneg (α ξ : ℝ) : 0 ≤ newmanAronsonWavefront α ξ := le_max_right _ _

/-- Strict positivity of `newmanAronsonWavefront α` on `(-∞, 0)`. -/
theorem newmanAronsonWavefront_pos_of_neg {α ξ : ℝ} (hξ : ξ < 0) :
    0 < newmanAronsonWavefront α ξ := by
  rw [newmanAronsonWavefront_of_neg hξ]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (newmanAronsonLambda_pos α) hξ))

/-- Upper bound `newmanAronsonWavefront α ξ < 1`. -/
theorem newmanAronsonWavefront_lt_one (α ξ : ℝ) : newmanAronsonWavefront α ξ < 1 :=
  max_lt (by linarith [Real.exp_pos (newmanAronsonLambda α * ξ)]) zero_lt_one

/-- Global continuity of `newmanAronsonWavefront α`. -/
theorem continuous_newmanAronsonWavefront (α : ℝ) : Continuous (newmanAronsonWavefront α) :=
  ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).max
    continuous_const)

/-- Smoothness (`C^∞`) of `newmanAronsonWavefront α` on `(-∞, 0)`. -/
theorem contDiffOn_newmanAronsonWavefront (α : ℝ) :
    ContDiffOn ℝ ∞ (newmanAronsonWavefront α) (Set.Iio 0) :=
  (contDiffOn_const.sub ((contDiffOn_const.mul contDiffOn_id).exp)).congr fun _ hξ ↦
    newmanAronsonWavefront_of_neg hξ

/-- Derivative of `newmanAronsonWavefront α` at `ξ < 0`. -/
theorem hasDerivAt_newmanAronsonWavefront_of_neg {α ξ : ℝ} (hξ : ξ < 0) :
    HasDerivAt (newmanAronsonWavefront α)
      (-newmanAronsonLambda α * Real.exp (newmanAronsonLambda α * ξ)) ξ :=
  (((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_exp_mul (newmanAronsonLambda α) ξ)).congr_deriv
    (by ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hξ) fun _ hy ↦ newmanAronsonWavefront_of_neg hy)

/-- Strict negativity of the derivative of `newmanAronsonWavefront α` on `(-∞, 0)`. -/
theorem deriv_newmanAronsonWavefront_neg_of_neg {α ξ : ℝ} (hξ : ξ < 0) :
    deriv (newmanAronsonWavefront α) ξ < 0 := by
  rw [(hasDerivAt_newmanAronsonWavefront_of_neg hξ).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (newmanAronsonLambda_pos α)) (Real.exp_pos _)

/-- Far-field limit `lim_{ξ → -∞} newmanAronsonWavefront α ξ = 1`. -/
theorem tendsto_newmanAronsonWavefront_atBot (α : ℝ) :
    Tendsto (newmanAronsonWavefront α) atBot (𝓝 1) := by
  have hev : newmanAronsonWavefront α =ᶠ[atBot]
      fun ξ ↦ 1 - Real.exp (newmanAronsonLambda α * ξ) :=
    eventually_atBot.mpr ⟨-1, fun _ hξ ↦ newmanAronsonWavefront_of_neg (by linarith)⟩
  simpa only [sub_zero] using (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atBot (newmanAronsonLambda_pos α) tendsto_id))).congr' hev.symm

/-- Derivative of `newmanAronsonPressure α` at `ξ < 0`. -/
theorem hasDerivAt_newmanAronsonPressure_of_neg {α ξ : ℝ} (hξ : ξ < 0) :
    HasDerivAt (newmanAronsonPressure α)
      (-newmanAronsonSpeed α * Real.exp (newmanAronsonLambda α * ξ)) ξ := by
  rw [show newmanAronsonPressure α = fun y ↦ 2 * newmanAronsonWavefront α y from
    funext (newmanAronsonPressure_def α)]
  refine ((hasDerivAt_newmanAronsonWavefront_of_neg hξ).const_mul 2).congr_deriv ?_
  rw [newmanAronsonSpeed_eq_two_mul_lambda]; ring

/-- Free-boundary Darcy slope `lim_{ξ → 0⁻} (newmanAronsonPressure α)'(ξ) = -c(α)`. -/
theorem tendsto_deriv_newmanAronsonPressure_nhdsLT_zero (α : ℝ) :
    Tendsto (deriv (newmanAronsonPressure α)) (𝓝[<] 0) (𝓝 (-newmanAronsonSpeed α)) := by
  have hc : ContinuousAt
      (fun ξ ↦ -newmanAronsonSpeed α * Real.exp (newmanAronsonLambda α * ξ)) 0 :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul continuousAt_id))
  simpa only [mul_zero, Real.exp_zero, mul_one] using
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (Filter.eventually_of_mem self_mem_nhdsWithin
      fun _ hξ ↦ (hasDerivAt_newmanAronsonPressure_of_neg hξ).deriv.symm)

/-- Exact `m = 2` convection density wavefront ODE satisfied by `newmanAronsonWavefront α`. -/
theorem newmanAronsonWavefront_convection_ode (α : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    deriv (deriv (fun y ↦ (newmanAronsonWavefront α y) ^ (2 : ℝ))) ξ +
      newmanAronsonSpeed α * deriv (newmanAronsonWavefront α) ξ +
      α * deriv (fun y ↦ (newmanAronsonWavefront α y) ^ (2 : ℝ)) ξ +
      newmanAronsonWavefront α ξ * (1 - newmanAronsonWavefront α ξ) = 0 := by
  set lam := newmanAronsonLambda α; set E := Real.exp (lam * ξ)
  have hd1 (y : ℝ) (hy : y < 0) :
      deriv (fun z ↦ (newmanAronsonWavefront α z) ^ (2 : ℝ)) y =
        -2 * lam * Real.exp (lam * y) + 2 * lam * Real.exp (lam * y) ^ 2 := by
    rw [show (fun z ↦ (newmanAronsonWavefront α z) ^ (2 : ℝ)) =
      newmanAronsonWavefront α ^ (2 : ℕ) from funext fun _ ↦ Real.rpow_two _,
      ((hasDerivAt_newmanAronsonWavefront_of_neg (α := α) hy).pow 2).deriv,
      newmanAronsonWavefront_of_neg hy]; ring
  have hexp := hasDerivAt_exp_mul lam ξ
  have hsum : HasDerivAt
      (fun y ↦ -2 * lam * Real.exp (lam * y) + 2 * lam * Real.exp (lam * y) ^ 2)
      (-2 * lam ^ 2 * E + 4 * lam ^ 2 * E ^ 2) ξ :=
    ((hexp.const_mul (-2 * lam)).add ((hexp.pow 2).const_mul (2 * lam))).congr_deriv (by ring)
  rw [(hsum.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hξ) fun _ hy ↦ hd1 _ hy)).deriv,
    hd1 ξ hξ, (hasDerivAt_newmanAronsonWavefront_of_neg hξ).deriv,
    newmanAronsonWavefront_of_neg hξ, newmanAronsonSpeed_eq_two_mul_lambda]
  linear_combination (E ^ 2 - E) * newmanAronsonLambda_sq_eq α

/-- Exact `m = 2` convection pressure ODE satisfied by `newmanAronsonPressure α` on `(-∞, 0)`. -/
theorem convectionPMEOperator_newmanAronsonPressure_eq_zero (α : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    convectionPMEOperator 2 (newmanAronsonSpeed α) α (newmanAronsonPressure α) ξ = 0 := by
  have heq : newmanAronsonPressure α = fun y ↦ pmePressure 2 (newmanAronsonWavefront α y) :=
    funext fun y ↦ (pmePressure_two_newmanAronsonWavefront α y).symm
  rw [heq]
  have hdΦ : ∀ᶠ y in 𝓝 ξ, DifferentiableAt ℝ (newmanAronsonWavefront α) y :=
    Filter.eventually_of_mem (Iio_mem_nhds hξ) fun _ hy ↦
      (hasDerivAt_newmanAronsonWavefront_of_neg (α := α) hy).differentiableAt
  have hdd : DifferentiableAt ℝ (deriv (fun y ↦ pmePressure 2 (newmanAronsonWavefront α y))) ξ :=
    (((differentiableAt_id.const_mul (newmanAronsonLambda α)).exp).const_mul
      (-newmanAronsonSpeed α)).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hξ)
        fun y hy ↦ by rw [← heq]; exact (hasDerivAt_newmanAronsonPressure_of_neg hy).deriv)
  rw [convectionPMEOperator_pmePressure_eq_zero_iff (by norm_num)
    (newmanAronsonWavefront_pos_of_neg hξ) hdΦ hdd]
  exact newmanAronsonWavefront_convection_ode α hξ

/-- For `m = 2`, `(1, newmanAronsonWavefront 0)` is a critical wavefront. -/
theorem isCriticalWavefront_newmanAronsonWavefront_zero :
    IsCriticalWavefront 2 1 (newmanAronsonWavefront 0) := by
  refine ⟨by norm_num, one_pos, continuous_newmanAronsonWavefront 0,
    contDiffOn_newmanAronsonWavefront 0,
    fun ξ hξ ↦ ⟨newmanAronsonWavefront_pos_of_neg hξ, newmanAronsonWavefront_lt_one 0 ξ,
      deriv_newmanAronsonWavefront_neg_of_neg hξ⟩,
    fun _ hξ ↦ newmanAronsonWavefront_of_nonneg hξ,
    tendsto_newmanAronsonWavefront_atBot 0, fun ξ hξ ↦ ?_, ?_⟩
  · simpa only [newmanAronsonSpeed_zero, zero_mul, add_zero] using
      newmanAronsonWavefront_convection_ode 0 hξ
  · rw [show (fun y ↦ pmePressure 2 (newmanAronsonWavefront 0 y)) = newmanAronsonPressure 0 from
      funext (pmePressure_two_newmanAronsonWavefront 0)]
    simpa only [newmanAronsonSpeed_zero] using tendsto_deriv_newmanAronsonPressure_nhdsLT_zero 0

/-- `newmanAronsonWavefront 0` satisfies `IsCriticalWavefrontProfile`. -/
theorem isCriticalWavefrontProfile_newmanAronsonWavefront_zero :
    IsCriticalWavefrontProfile (newmanAronsonWavefront 0) :=
  isCriticalWavefront_newmanAronsonWavefront_zero.isCriticalWavefrontProfile

end NewmanAronson

/-! ### 4. Self-Similar Barenblatt Blocking Supersolutions -/

section BlockingBarrier

/-- Blocking free-boundary curve `bar_h(t) = ε (exp((m - 1) t) - 1) / (m - 1)`. -/
def blockingInterface (m ε t : ℝ) : ℝ := ε * ((Real.exp ((m - 1) * t) - 1) / (m - 1))

theorem blockingInterface_def (m ε t : ℝ) :
    blockingInterface m ε t = ε * ((Real.exp ((m - 1) * t) - 1) / (m - 1)) := rfl

/-- Self-similar Barenblatt blocking supersolution `bar_u(r, t)` for `m > 1`. -/
def blockingSupersolution (m ε r t : ℝ) : ℝ :=
  ((m - 1) / m) ^ (1 / (m - 1)) * Real.exp t *
    (max (ε * (blockingInterface m ε t - r)) 0) ^ (1 / (m - 1))

theorem blockingSupersolution_def (m ε r t : ℝ) :
    blockingSupersolution m ε r t = ((m - 1) / m) ^ (1 / (m - 1)) * Real.exp t *
      (max (ε * (blockingInterface m ε t - r)) 0) ^ (1 / (m - 1)) := rfl

/-- Space-time shifted blocking free-boundary curve `hat_h(t) = bar_h(t - t₀) + r₀`. -/
def shiftedBlockingInterface (m ε r₀ t₀ t : ℝ) : ℝ := blockingInterface m ε (t - t₀) + r₀

theorem shiftedBlockingInterface_def (m ε r₀ t₀ t : ℝ) :
    shiftedBlockingInterface m ε r₀ t₀ t = blockingInterface m ε (t - t₀) + r₀ := rfl

/-- Space-time shifted Barenblatt blocking supersolution `hat_u(r, t) = bar_u(r - r₀, t - t₀)`. -/
def shiftedBlockingSupersolution (m ε r₀ t₀ r t : ℝ) : ℝ :=
  blockingSupersolution m ε (r - r₀) (t - t₀)

theorem shiftedBlockingSupersolution_def (m ε r₀ t₀ r t : ℝ) :
    shiftedBlockingSupersolution m ε r₀ t₀ r t = blockingSupersolution m ε (r - r₀) (t - t₀) := rfl

@[simp] theorem blockingInterface_zero (m ε : ℝ) : blockingInterface m ε 0 = 0 := by
  rw [blockingInterface_def]; simp

/-- Smoothness (`C^∞`) of the blocking interface `bar_h`. -/
theorem contDiff_blockingInterface (m ε : ℝ) : ContDiff ℝ ∞ (blockingInterface m ε) := by
  rw [show blockingInterface m ε = fun t ↦ ε * ((Real.exp ((m - 1) * t) - 1) / (m - 1)) from
    funext (blockingInterface_def m ε)]
  exact contDiff_const.mul ((((contDiff_const.mul contDiff_id).exp).sub contDiff_const).div_const _)

/-- Time derivative `bar_h'(t) = ε exp((m - 1) t)` of the blocking interface for `m > 1`. -/
theorem hasDerivAt_blockingInterface {m : ℝ} (hm : 1 < m) (ε t : ℝ) :
    HasDerivAt (blockingInterface m ε) (ε * Real.exp ((m - 1) * t)) t := by
  rw [show blockingInterface m ε = fun s ↦ ε * ((Real.exp ((m - 1) * s) - 1) / (m - 1)) from
    funext (blockingInterface_def m ε)]
  exact ((((hasDerivAt_exp_mul (m - 1) t).sub_const (1 : ℝ)).div_const (m - 1)).const_mul
    ε).congr_deriv (by field_simp [(sub_pos.mpr hm).ne'])

section BlockingProps
variable {m ε : ℝ}

private lemma blockingCoeff_pos (hm : 1 < m) : 0 < ((m - 1) / m) ^ (1 / (m - 1)) :=
  Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hm) (by linarith)) _

/-- Strict positivity of the time derivative `bar_h'(t)` for `m > 1` and `ε > 0`. -/
theorem deriv_blockingInterface_pos (hm : 1 < m) (hε : 0 < ε) (t : ℝ) :
    0 < deriv (blockingInterface m ε) t := by
  rw [(hasDerivAt_blockingInterface hm ε t).deriv]; exact mul_pos hε (Real.exp_pos _)

/-- Strict monotonicity of the blocking interface `bar_h` for `m > 1` and `ε > 0`. -/
theorem strictMono_blockingInterface (hm : 1 < m) (hε : 0 < ε) :
    StrictMono (blockingInterface m ε) :=
  strictMono_of_deriv_pos (deriv_blockingInterface_pos hm hε)

/-- Nonnegativity of the Barenblatt blocking supersolution `bar_u` for `m > 1`. -/
theorem blockingSupersolution_nonneg (hm : 1 < m) (r t : ℝ) : 0 ≤ blockingSupersolution m ε r t :=
  mul_nonneg (mul_nonneg (blockingCoeff_pos hm).le (Real.exp_pos t).le)
    (Real.rpow_nonneg (le_max_right _ _) _)

/-- Positivity equivalence `0 < bar_u(r, t) ↔ r < bar_h(t)` for `m > 1` and `ε > 0`. -/
theorem blockingSupersolution_pos_iff (hm : 1 < m) (hε : 0 < ε) (r t : ℝ) :
    0 < blockingSupersolution m ε r t ↔ r < blockingInterface m ε t := by
  rw [blockingSupersolution_def,
    mul_pos_iff_of_pos_left (mul_pos (blockingCoeff_pos hm) (Real.exp_pos t))]
  refine ⟨fun hpos ↦ ?_, fun hlt ↦
    Real.rpow_pos_of_pos (lt_of_lt_of_le (mul_pos hε (sub_pos.mpr hlt)) (le_max_left _ _)) _⟩
  by_contra hge
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr (le_of_not_gt hge))),
    Real.zero_rpow (one_div_ne_zero (sub_pos.mpr hm).ne')] at hpos
  exact lt_irrefl 0 hpos

/-- Vanishing equivalence `bar_u(r, t) = 0 ↔ bar_h(t) ≤ r` for `m > 1` and `ε > 0`. -/
theorem blockingSupersolution_eq_zero_iff (hm : 1 < m) (hε : 0 < ε) (r t : ℝ) :
    blockingSupersolution m ε r t = 0 ↔ blockingInterface m ε t ≤ r := by
  rw [← not_lt, ← blockingSupersolution_pos_iff hm hε r t]
  exact ⟨fun h0 hlt ↦ hlt.ne' h0,
    fun hnot ↦ le_antisymm (le_of_not_gt hnot) (blockingSupersolution_nonneg hm r t)⟩

/-- Right free-boundary interface of `bar_u(·, t)` equals `bar_h(t)`. -/
theorem rightInterface_blockingSupersolution (hm : 1 < m) (hε : 0 < ε) (t : ℝ) :
    rightInterface (fun r ↦ blockingSupersolution m ε r t) = blockingInterface m ε t :=
  rightInterface_eq_of_Iio fun r ↦ blockingSupersolution_pos_iff hm hε r t

/-- Spatial antitonicity of `bar_u(·, t)` on `ℝ`. -/
theorem antitone_blockingSupersolution_space (hm : 1 < m) (hε : 0 < ε) (t : ℝ) :
    Antitone (fun r ↦ blockingSupersolution m ε r t) := fun _ _ hle ↦
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) hε.le))
    (one_div_pos.mpr (sub_pos.mpr hm)).le) (mul_pos (blockingCoeff_pos hm) (Real.exp_pos t)).le

/-- Strict spatial decrease of `bar_u(·, t)` on `(-∞, bar_h(t))`. -/
theorem strictAntiOn_blockingSupersolution_space (hm : 1 < m) (hε : 0 < ε) (t : ℝ) :
    StrictAntiOn (fun r ↦ blockingSupersolution m ε r t) (Set.Iio (blockingInterface m ε t)) :=
  fun _ hr₁ _ hr₂ hlt ↦ by
    dsimp only; rw [blockingSupersolution_def, blockingSupersolution_def]
    have h2 : 0 < ε * (blockingInterface m ε t - _) := mul_pos hε (sub_pos.mpr hr₂)
    rw [max_eq_left (mul_pos hε (sub_pos.mpr hr₁)).le, max_eq_left h2.le]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h2.le
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hlt _) hε) (one_div_pos.mpr (sub_pos.mpr hm)))
      (mul_pos (blockingCoeff_pos hm) (Real.exp_pos t))

/-- Temporal monotonicity of `bar_u(r, ·)` on `ℝ`. -/
theorem monotone_blockingSupersolution_time (hm : 1 < m) (hε : 0 < ε) (r : ℝ) :
    Monotone (fun t ↦ blockingSupersolution m ε r t) := fun _ t₂ hle ↦
  mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (blockingCoeff_pos hm).le)
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ((strictMono_blockingInterface hm hε).monotone hle) r) hε.le))
      (one_div_pos.mpr (sub_pos.mpr hm)).le)
    (Real.rpow_nonneg (le_max_right _ _) _) (mul_pos (blockingCoeff_pos hm) (Real.exp_pos t₂)).le

/-- Strict temporal increase of `bar_u(r, ·)` on `{t | r < bar_h(t)}`. -/
theorem strictMonoOn_blockingSupersolution_time (hm : 1 < m) (hε : 0 < ε) (r : ℝ) :
    StrictMonoOn (fun t ↦ blockingSupersolution m ε r t) {t : ℝ | r < blockingInterface m ε t} :=
  fun _ ht₁ t₂ ht₂ hlt ↦ by
    dsimp only; rw [blockingSupersolution_def, blockingSupersolution_def]
    have h1 : 0 < ε * (blockingInterface m ε _ - r) := mul_pos hε (sub_pos.mpr ht₁)
    rw [max_eq_left h1.le, max_eq_left (mul_pos hε (sub_pos.mpr ht₂)).le]
    exact mul_lt_mul (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) (blockingCoeff_pos hm))
      (Real.rpow_lt_rpow h1.le (mul_lt_mul_of_pos_left
        (sub_lt_sub_right (strictMono_blockingInterface hm hε hlt) r) hε)
        (one_div_pos.mpr (sub_pos.mpr hm))).le
      (Real.rpow_pos_of_pos h1 _) (mul_pos (blockingCoeff_pos hm) (Real.exp_pos t₂)).le

/-- On `{r < bar_h(t)}`, `P_m(bar_u(r, t)) = ε exp((m - 1) t) (bar_h(t) - r)`. -/
theorem pmePressure_blockingSupersolution_of_lt {r t : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hr : r < blockingInterface m ε t) :
    pmePressure m (blockingSupersolution m ε r t) =
      ε * Real.exp ((m - 1) * t) * (blockingInterface m ε t - r) := by
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hc0 : 0 ≤ (m - 1) / m := div_nonneg (sub_pos.mpr hm).le (by linarith)
  have hA : 0 < ε * (blockingInterface m ε t - r) := mul_pos hε (sub_pos.mpr hr)
  rw [pmePressure_def, blockingSupersolution_def, max_eq_left hA.le,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hc0 _) (Real.exp_pos t).le)
      (Real.rpow_nonneg hA.le _),
    Real.mul_rpow (Real.rpow_nonneg hc0 _) (Real.exp_pos t).le,
    ← Real.rpow_mul hc0, ← Real.rpow_mul hA.le, one_div_mul_cancel hm1, Real.rpow_one,
    Real.rpow_one, ← Real.exp_mul, mul_comm t (m - 1)]
  field_simp [(by linarith : m ≠ 0), hm1]

/-- Spatial derivative of `P_m(bar_u(·, t))` on `{r < bar_h(t)}`. -/
theorem hasDerivAt_pmePressure_blockingSupersolution_space {r t : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hr : r < blockingInterface m ε t) :
    HasDerivAt (fun x ↦ pmePressure m (blockingSupersolution m ε x t))
      (-(ε * Real.exp ((m - 1) * t))) r :=
  ((((hasDerivAt_const r (blockingInterface m ε t)).sub (hasDerivAt_id r)).const_mul
    (ε * Real.exp ((m - 1) * t))).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hr) fun _ hx ↦
        pmePressure_blockingSupersolution_of_lt hm hε hx)

/-- Second spatial derivative of `P_m(bar_u(·, t))` vanishes on `{r < bar_h(t)}`. -/
theorem hasDerivAt_deriv_pmePressure_blockingSupersolution_space {r t : ℝ} (hm : 1 < m)
    (hε : 0 < ε) (hr : r < blockingInterface m ε t) :
    HasDerivAt (deriv (fun x ↦ pmePressure m (blockingSupersolution m ε x t))) 0 r :=
  (hasDerivAt_const r (-(ε * Real.exp ((m - 1) * t)))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Iio_mem_nhds hr) fun _ hx ↦
      (hasDerivAt_pmePressure_blockingSupersolution_space hm hε hx).deriv)

/-- Time derivative of `P_m(bar_u(r, ·))` on `{r < bar_h(t)}`. -/
theorem hasDerivAt_pmePressure_blockingSupersolution_time {r t : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hr : r < blockingInterface m ε t) :
    HasDerivAt (fun s ↦ pmePressure m (blockingSupersolution m ε r s))
      ((m - 1) * pmePressure m (blockingSupersolution m ε r t) +
        (ε * Real.exp ((m - 1) * t)) ^ 2) t := by
  have hev := Filter.eventually_of_mem
    ((contDiff_blockingInterface m ε).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr))
    fun _ hs ↦ pmePressure_blockingSupersolution_of_lt hm hε hs
  refine ((((hasDerivAt_exp_mul (m - 1) t).const_mul ε).mul
    ((hasDerivAt_blockingInterface hm ε t).sub_const r)).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [pmePressure_blockingSupersolution_of_lt hm hε hr]; ring

private lemma differentiableAt_of_pmePressure {f : ℝ → ℝ} {a : ℝ} (hm : 1 < m)
    (hnn : ∀ x, 0 ≤ f x) (hpos : 0 < f a)
    (hd : DifferentiableAt ℝ (fun x ↦ pmePressure m (f x)) a) : DifferentiableAt ℝ f a :=
  (((hasDerivAt_pmeDensity hm (pmePressure_pos hm hpos)).comp a hd.hasDerivAt).differentiableAt)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      change f x = (pmeDensity m ∘ fun y ↦ pmePressure m (f y)) x
      exact (pmeDensity_pmePressure hm (hnn x)).symm)

/-- Exact Malthusian PDE `bar_u_t - (bar_u^m)_{rr} = bar_u` on `{r < bar_h(t)}`. -/
theorem blockingSupersolution_malthusian_pde {r t : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hr : r < blockingInterface m ε t) :
    deriv (fun s ↦ blockingSupersolution m ε r s) t -
      deriv (deriv (fun x ↦ (blockingSupersolution m ε x t) ^ m)) r =
      blockingSupersolution m ε r t := by
  have hu : 0 < blockingSupersolution m ε r t := (blockingSupersolution_pos_iff hm hε r t).mpr hr
  have hdt := differentiableAt_of_pmePressure hm (fun s ↦ blockingSupersolution_nonneg hm r s) hu
    (hasDerivAt_pmePressure_blockingSupersolution_time hm hε hr).differentiableAt
  have hdr := Filter.eventually_of_mem (Iio_mem_nhds hr) fun x hx ↦
    differentiableAt_of_pmePressure hm (fun y ↦ blockingSupersolution_nonneg hm y t)
      ((blockingSupersolution_pos_iff hm hε x t).mpr hx)
      (hasDerivAt_pmePressure_blockingSupersolution_space hm hε hx).differentiableAt
  have heq := radialPressureOperator_eq_mul_radialPMEOperator (N := 1) hm hu hdt hdr
    (hasDerivAt_deriv_pmePressure_blockingSupersolution_space hm hε hr).differentiableAt
  rw [radialPressureOperator_def, radialLaplacian_one,
    (hasDerivAt_pmePressure_blockingSupersolution_time hm hε hr).deriv,
    (hasDerivAt_deriv_pmePressure_blockingSupersolution_space hm hε hr).deriv,
    (hasDerivAt_pmePressure_blockingSupersolution_space hm hε hr).deriv,
    pmePressureReaction_pmePressure hm hu.le, mul_pmePressure hm] at heq
  have hpow : (blockingSupersolution m ε r t) ^ (m - 1) =
      (blockingSupersolution m ε r t) ^ (m - 2) * blockingSupersolution m ε r t := by
    rw [← Real.rpow_add_one hu.ne', show m - 2 + 1 = m - 1 by ring]
  have hOp : radialPMEOperator m 1 (blockingSupersolution m ε) r t =
      (blockingSupersolution m ε r t) ^ 2 := by
    apply mul_left_cancel₀ (mul_pos (by linarith : (0 : ℝ) < m) (Real.rpow_pos_of_pos hu _)).ne'
    rw [← heq, hpow]; ring
  rw [radialPMEOperator_def, radialLaplacian_one] at hOp; linarith

/-- Strict negativity of the Darcy flux `(bar_u^m)_r` on `{r < bar_h(t)}`. -/
theorem deriv_rpow_blockingSupersolution_neg {r t : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hr : r < blockingInterface m ε t) :
    deriv (fun x ↦ (blockingSupersolution m ε x t) ^ m) r < 0 := by
  have hu : 0 < blockingSupersolution m ε r t := (blockingSupersolution_pos_iff hm hε r t).mpr hr
  have hdr := differentiableAt_of_pmePressure hm (fun x ↦ blockingSupersolution_nonneg hm x t) hu
    (hasDerivAt_pmePressure_blockingSupersolution_space hm hε hr).differentiableAt
  rw [deriv_rpow_eq_mul_deriv_pmePressure (u := fun x ↦ blockingSupersolution m ε x t) hm hu hdr,
    (hasDerivAt_pmePressure_blockingSupersolution_space hm hε hr).deriv]
  exact mul_neg_of_pos_of_neg hu (neg_lt_zero.mpr (mul_pos hε (Real.exp_pos _)))

private lemma radialPMEOperator_nonneg_of_malthusian {u : ℝ → ℝ → ℝ} {r t : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hr₀ : 0 < r)
    (hpde : deriv (fun s ↦ u r s) t - deriv (deriv (fun x ↦ (u x t) ^ m)) r = u r t)
    (hflux : deriv (fun x ↦ (u x t) ^ m) r < 0) : 0 ≤ radialPMEOperator m N u r t := by
  rw [radialPMEOperator_def, radialLaplacian_def]
  have hterm : ((N : ℝ) - 1) / r * deriv (fun x ↦ (u x t) ^ m) r ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) hr₀.le)
      hflux.le
  have hsq : 0 ≤ (u r t) ^ 2 := sq_nonneg _; linarith

/-- Radial Fisher–KPP supersolution inequality `radialPMEOperator m N bar_u ≥ 0` for `N ≥ 1`. -/
theorem radialPMEOperator_blockingSupersolution_nonneg {r t : ℝ} {N : ℕ}
    (hm : 1 < m) (hε : 0 < ε) (hN : 1 ≤ N) (hr₀ : 0 < r) (hr : r < blockingInterface m ε t) :
    0 ≤ radialPMEOperator m N (blockingSupersolution m ε) r t :=
  radialPMEOperator_nonneg_of_malthusian hN hr₀
    (blockingSupersolution_malthusian_pde hm hε hr) (deriv_rpow_blockingSupersolution_neg hm hε hr)

/-- Positive witness: `bar_h` and `P_m(bar_u)` satisfy `IsDarcyFreeBoundary` on `(0, ∞)`. -/
theorem isDarcyFreeBoundary_blocking (hm : 1 < m) (hε : 0 < ε) :
    IsDarcyFreeBoundary (Set.Ioi (0 : ℝ)) (blockingInterface m ε)
      (fun r t ↦ pmePressure m (blockingSupersolution m ε r t)) := by
  refine ⟨fun t ht ↦ by
      rw [← blockingInterface_zero m ε]; exact strictMono_blockingInterface hm hε ht,
    fun t _ ↦ (hasDerivAt_blockingInterface hm ε t).differentiableAt, fun t _ ↦ ?_,
    fun _ _ _ hr ↦ (hasDerivAt_pmePressure_blockingSupersolution_space hm hε hr.2).differentiableAt,
    fun _ _ _ hr ↦ pmePressure_pos hm ((blockingSupersolution_pos_iff hm hε _ _).mpr hr.2),
    fun t _ ↦ by
      dsimp only
      rw [(blockingSupersolution_eq_zero_iff hm hε _ t).mpr le_rfl, pmePressure_zero hm],
    fun t _ ↦ ?_⟩
  · have hc : Continuous (fun r ↦ blockingSupersolution m ε r t) := by
      simp_rw [blockingSupersolution_def]
      exact continuous_const.mul ((((continuous_const.mul
        (continuous_const.sub continuous_id)).max continuous_const)).rpow_const
        fun _ ↦ Or.inr (one_div_pos.mpr (sub_pos.mpr hm)).le)
    simp_rw [pmePressure_def]
    exact (continuous_const.mul (hc.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hm).le)).continuousOn
  · rw [(hasDerivAt_blockingInterface hm ε t).deriv]
    exact tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hr ↦
      (hasDerivAt_pmePressure_blockingSupersolution_space hm hε hr).deriv.symm)

/-- Positivity equivalence `0 < hat_u(r, t) ↔ r < hat_h(t)` for the shifted blocking family. -/
theorem shiftedBlockingSupersolution_pos_iff (hm : 1 < m) (hε : 0 < ε) (r₀ t₀ r t : ℝ) :
    0 < shiftedBlockingSupersolution m ε r₀ t₀ r t ↔ r < shiftedBlockingInterface m ε r₀ t₀ t := by
  rw [shiftedBlockingSupersolution_def, shiftedBlockingInterface_def,
    blockingSupersolution_pos_iff hm hε, sub_lt_iff_lt_add]

/-- Vanishing equivalence `hat_u(r, t) = 0 ↔ hat_h(t) ≤ r` for the shifted blocking family. -/
theorem shiftedBlockingSupersolution_eq_zero_iff (hm : 1 < m) (hε : 0 < ε) (r₀ t₀ r t : ℝ) :
    shiftedBlockingSupersolution m ε r₀ t₀ r t = 0 ↔ shiftedBlockingInterface m ε r₀ t₀ t ≤ r := by
  rw [shiftedBlockingSupersolution_def, shiftedBlockingInterface_def,
    blockingSupersolution_eq_zero_iff hm hε, le_sub_iff_add_le]

/-- Right free-boundary interface of `hat_u(·, t)` equals `hat_h(t)`. -/
theorem rightInterface_shiftedBlockingSupersolution (hm : 1 < m) (hε : 0 < ε) (r₀ t₀ t : ℝ) :
    rightInterface (fun r ↦ shiftedBlockingSupersolution m ε r₀ t₀ r t) =
      shiftedBlockingInterface m ε r₀ t₀ t :=
  rightInterface_eq_of_Iio fun r ↦ shiftedBlockingSupersolution_pos_iff hm hε r₀ t₀ r t

/-- Spatial antitonicity of the shifted blocking supersolution `hat_u(·, t)`. -/
theorem antitone_shiftedBlockingSupersolution_space (hm : 1 < m) (hε : 0 < ε) (r₀ t₀ t : ℝ) :
    Antitone (fun r ↦ shiftedBlockingSupersolution m ε r₀ t₀ r t) :=
  fun _ _ hle ↦ antitone_blockingSupersolution_space hm hε (t - t₀) (sub_le_sub_right hle r₀)

/-- Temporal monotonicity of the shifted blocking supersolution `hat_u(r, ·)`. -/
theorem monotone_shiftedBlockingSupersolution_time (hm : 1 < m) (hε : 0 < ε) (r₀ t₀ r : ℝ) :
    Monotone (fun t ↦ shiftedBlockingSupersolution m ε r₀ t₀ r t) :=
  fun _ _ hle ↦ monotone_blockingSupersolution_time hm hε (r - r₀) (sub_le_sub_right hle t₀)

private lemma deriv_rpow_shiftedBlockingSupersolution (r₀ t₀ r t : ℝ) :
    deriv (fun x ↦ (shiftedBlockingSupersolution m ε r₀ t₀ x t) ^ m) r =
      deriv (fun y ↦ (blockingSupersolution m ε y (t - t₀)) ^ m) (r - r₀) := by
  simp_rw [shiftedBlockingSupersolution_def]
  exact deriv_comp_sub_const (f := fun y ↦ (blockingSupersolution m ε y (t - t₀)) ^ m) r₀ r

/-- Exact Malthusian PDE `hat_u_t - (hat_u^m)_{rr} = hat_u` on `{r < hat_h(t)}`. -/
theorem shiftedBlockingSupersolution_malthusian_pde {r₀ t₀ r t : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hr : r < shiftedBlockingInterface m ε r₀ t₀ t) :
    deriv (fun s ↦ shiftedBlockingSupersolution m ε r₀ t₀ r s) t -
      deriv (deriv (fun x ↦ (shiftedBlockingSupersolution m ε r₀ t₀ x t) ^ m)) r =
      shiftedBlockingSupersolution m ε r₀ t₀ r t := by
  rw [show deriv (fun s ↦ shiftedBlockingSupersolution m ε r₀ t₀ r s) t =
      deriv (fun s ↦ blockingSupersolution m ε (r - r₀) s) (t - t₀) from by
      simp_rw [shiftedBlockingSupersolution_def]
      exact deriv_comp_sub_const (f := fun s ↦ blockingSupersolution m ε (r - r₀) s) t₀ t,
    show deriv (fun x ↦ (shiftedBlockingSupersolution m ε r₀ t₀ x t) ^ m) =
      fun x ↦ deriv (fun y ↦ (blockingSupersolution m ε y (t - t₀)) ^ m) (x - r₀) from
      funext fun x ↦ deriv_rpow_shiftedBlockingSupersolution r₀ t₀ x t,
    deriv_comp_sub_const (f := deriv (fun y ↦ (blockingSupersolution m ε y (t - t₀)) ^ m)) r₀ r,
    shiftedBlockingSupersolution_def]
  exact blockingSupersolution_malthusian_pde hm hε
    (by rw [shiftedBlockingInterface_def] at hr; linarith)

/-- Radial Fisher–KPP supersolution inequality `radialPMEOperator m N hat_u ≥ 0` for `N ≥ 1`. -/
theorem radialPMEOperator_shiftedBlockingSupersolution_nonneg {r₀ t₀ r t : ℝ} {N : ℕ}
    (hm : 1 < m) (hε : 0 < ε) (hN : 1 ≤ N) (hr₀ : 0 < r)
    (hr : r < shiftedBlockingInterface m ε r₀ t₀ t) :
    0 ≤ radialPMEOperator m N (shiftedBlockingSupersolution m ε r₀ t₀) r t :=
  radialPMEOperator_nonneg_of_malthusian hN hr₀
    (shiftedBlockingSupersolution_malthusian_pde hm hε hr)
    (by rw [deriv_rpow_shiftedBlockingSupersolution]
        exact deriv_rpow_blockingSupersolution_neg hm hε
          (by rw [shiftedBlockingInterface_def] at hr; linarith))

/-- Small-`ε` blocking-barrier calibration: for sufficiently small `ε > 0`, `bar_h(1) < δ` while
`0 < bar_u(-2δ, 0) ≤ bar_u(-2δ, t) ≤ bar_u(-2δ, 1) < 1` for all `t ∈ [0, 1]`. -/
theorem blockingSupersolution_calibration {δ : ℝ} (hm : 1 < m) (hδ : 0 < δ) (hε₀ : 0 < ε)
    (hε : ε < min ((m - 1) * δ / (Real.exp (m - 1) - 1))
      (m / (3 * (m - 1) * δ * Real.exp (m - 1)))) :
    blockingInterface m ε 1 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < blockingSupersolution m ε (-2 * δ) 0 ∧
      blockingSupersolution m ε (-2 * δ) 0 ≤ blockingSupersolution m ε (-2 * δ) t ∧
      blockingSupersolution m ε (-2 * δ) t ≤ blockingSupersolution m ε (-2 * δ) 1 ∧
      blockingSupersolution m ε (-2 * δ) 1 < 1 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hε1 := (lt_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hm1))).mp
    (hε.trans_le (min_le_left _ _))
  have hε2 := (lt_div_iff₀ (by positivity)).mp (hε.trans_le (min_le_right _ _))
  have hh1 : blockingInterface m ε 1 < δ := by
    rw [blockingInterface_def, mul_one, mul_div_assoc', div_lt_iff₀ hm1]; linarith
  have hu0_pos : 0 < blockingSupersolution m ε (-2 * δ) 0 :=
    (blockingSupersolution_pos_iff hm hε₀ _ _).mpr (by rw [blockingInterface_zero]; linarith)
  have hu1_lt : blockingSupersolution m ε (-2 * δ) 1 < 1 := by
    have hlt1 : -2 * δ < blockingInterface m ε 1 := by
      have h01 := strictMono_blockingInterface hm hε₀ one_pos
      rw [blockingInterface_zero] at h01; linarith
    rw [← pmePressure_lt_pmePressure hm (blockingSupersolution_nonneg hm _ _) zero_le_one,
      pmePressure_one, pmePressureEquilibrium_def,
      pmePressure_blockingSupersolution_of_lt hm hε₀ hlt1, mul_one, lt_div_iff₀ hm1]
    nlinarith [mul_pos hε₀ (Real.exp_pos (m - 1))]
  exact ⟨hh1, fun _ ht ↦ ⟨hu0_pos, monotone_blockingSupersolution_time hm hε₀ (-2 * δ) ht.1,
    monotone_blockingSupersolution_time hm hε₀ (-2 * δ) ht.2, hu1_lt⟩⟩

end BlockingProps

/-- Existence of a calibrated blocking parameter `ε > 0` for every `m > 1` and `δ > 0`. -/
theorem exists_blockingSupersolution_calibration {m δ : ℝ} (hm : 1 < m) (hδ : 0 < δ) :
    ∃ ε > 0, blockingInterface m ε 1 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < blockingSupersolution m ε (-2 * δ) 0 ∧
      blockingSupersolution m ε (-2 * δ) 0 ≤ blockingSupersolution m ε (-2 * δ) t ∧
      blockingSupersolution m ε (-2 * δ) t ≤ blockingSupersolution m ε (-2 * δ) 1 ∧
      blockingSupersolution m ε (-2 * δ) 1 < 1 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hexp1 : 0 < Real.exp (m - 1) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hm1)
  set B := min ((m - 1) * δ / (Real.exp (m - 1) - 1)) (m / (3 * (m - 1) * δ * Real.exp (m - 1)))
  have hB : 0 < B := lt_min (div_pos (mul_pos hm1 hδ) hexp1) (div_pos (by linarith) (by positivity))
  exact ⟨B / 2, half_pos hB,
    blockingSupersolution_calibration hm hδ (half_pos hB) (half_lt_self hB)⟩

end BlockingBarrier

end PorousMedium
