module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.Analysis.PDE.LionsPlanarSandwich

import PaperLib.Analysis.Harmonic.KelvinTransform
import PaperLib.Analysis.PDE.PlanarDiskPohozaev
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Superlevel-Set Disk Identification for Planar Semilinear Poisson Solutions

Establishes the superlevel-set disk identification step of P.-L. Lions' (1981) and J. Serra's
(2013, `p = n = 2`) radial symmetry method on planar Euclidean disks for nonnegative weak Dirichlet
solutions `u ∈ C¹(B(a, R)) ∩ C(B̄(a, R))` of `-Δu = G(u)` with a Borel measurable, nonnegative,
locally bounded nonlinearity `G : ℝ → ℝ`:

1. Elementary Euclidean disk inclusion, center/radius uniqueness, and monotone union/intersection
   limit lemmas (`norm_sub_add_le_of_ball_subset_ball`, `eq_center_radius_of_ball_eq_ball`,
   `eq_center_radius_of_closedBall_eq_closedBall`, `iUnion_ball_eq_ball_of_tendsto`,
   `iInter_closedBall_eq_closedBall_of_tendsto`).
2. Restriction of `IsWeakPoissonDisk` to interior constant-level subdisks
   (`isWeakPoissonDisk_sub_const_of_subball`) and strict positivity of the source integral for
   nontrivial solutions (`setIntegral_pos_of_isWeakPoissonDisk_of_exists_pos`).
3. Upgrading zero Fraenkel asymmetry of positive-source superlevel sets to exact open disks and
   propagating disk shape across intervals where `G = 0` via planar Kelvin inversion and
   inner-sphere harmonic Cauchy-data unique continuation
   (`forall_superlevel_is_ball_of_isWeakPoissonDisk`).

All results are proved under standard Lean axioms.

## Main declarations

* `PlanarPDE.norm_sub_add_le_of_ball_subset_ball`
* `PlanarPDE.eq_center_radius_of_ball_eq_ball`
* `PlanarPDE.eq_center_radius_of_closedBall_eq_closedBall`
* `PlanarPDE.iUnion_ball_eq_ball_of_tendsto`
* `PlanarPDE.iInter_closedBall_eq_closedBall_of_tendsto`
* `PlanarPDE.isWeakPoissonDisk_sub_const_of_subball`
* `PlanarPDE.setIntegral_pos_of_isWeakPoissonDisk_of_exists_pos`
* `PlanarPDE.forall_superlevel_is_ball_of_isWeakPoissonDisk`
-/

public section

noncomputable section

namespace PlanarPDE

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Ball Geometry, Weak Harmonicity, and Inner-Sphere Unique Continuation -/

section GeometryAndHarmonicContinuation

/-- If `Metric.ball c₂ r₂ ⊆ Metric.ball c₁ r₁` with `0 < r₂`, then `‖c₂ - c₁‖ + r₂ ≤ r₁`. -/
theorem norm_sub_add_le_of_ball_subset_ball
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hsub : Metric.ball c₂ r₂ ⊆ Metric.ball c₁ r₁) :
    ‖c₂ - c₁‖ + r₂ ≤ r₁ := by
  by_cases hc : c₂ = c₁
  · subst hc; rw [sub_self, norm_zero, zero_add]
    by_contra hlt; push Not at hlt
    have hr₁ : 0 < r₁ := by
      have := hsub (mem_ball_self hr₂); simpa [mem_ball] using this
    have hmem : c₂ + ((r₁ + r₂) / 2) • InnerProductSpace.polarUnitVec 0 ∈ Metric.ball c₂ r₂ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
        InnerProductSpace.norm_polarUnitVec, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hmem1 := mem_ball_iff_norm.1 (hsub hmem)
    rw [add_sub_cancel_left, norm_smul, InnerProductSpace.norm_polarUnitVec, mul_one,
      Real.norm_of_nonneg (by linarith)] at hmem1
    linarith
  · have hd_pos : 0 < ‖c₂ - c₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
    let d : ℝ := ‖c₂ - c₁‖
    let e : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (c₂ - c₁)
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    have hce : c₂ - c₁ = d • e := by
      dsimp only [d, e]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ρ : ℝ := max (r₂ - ε) (r₂ / 2)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (half_pos hr₂) (le_max_right _ _)
    have hρ_lt : ρ < r₂ := max_lt (by linarith) (half_lt_self hr₂)
    have hmem : c₂ + ρ • e ∈ Metric.ball c₂ r₂ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        he_norm, mul_one]; exact hρ_lt
    have hmem1 := mem_ball_iff_norm.1 (hsub hmem)
    have hdiff : c₂ + ρ • e - c₁ = (d + ρ) • e := by
      calc c₂ + ρ • e - c₁ = (c₂ - c₁) + ρ • e := by abel
        _ = d • e + ρ • e := by rw [hce]
        _ = (d + ρ) • e := (add_smul d ρ e).symm
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), he_norm, mul_one] at hmem1
    have hρ_ge : r₂ - ε ≤ ρ := le_max_left _ _
    linarith

/-- If two positive-radius open balls in `ℝ²` are equal, their centers and radii coincide. -/
theorem eq_center_radius_of_ball_eq_ball
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heq : Metric.ball c₁ r₁ = Metric.ball c₂ r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  have h12 := norm_sub_add_le_of_ball_subset_ball hr₁ heq.subset
  have h21 := norm_sub_add_le_of_ball_subset_ball hr₂ heq.symm.subset
  rw [norm_sub_rev] at h21
  have hnorm0 : ‖c₁ - c₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 hnorm0), by linarith⟩

/-- If two positive-radius closed balls in `ℝ²` are equal, their centers and radii coincide. -/
theorem eq_center_radius_of_closedBall_eq_closedBall
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heq : Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  have hint := congrArg interior heq
  rw [interior_closedBall c₁ hr₁.ne', interior_closedBall c₂ hr₂.ne'] at hint
  exact eq_center_radius_of_ball_eq_ball hr₁ hr₂ hint

/-- Union of an increasing sequence of open balls with converging centers and radii equals the
limit open ball. -/
theorem iUnion_ball_eq_ball_of_tendsto
    {c : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℕ → ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    (hmono : ∀ n, Metric.ball (c n) (r n) ⊆ Metric.ball (c (n + 1)) (r (n + 1)))
    (hc : Tendsto c atTop (𝓝 c₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (hr_pos : ∀ n, 0 < r n) :
    (⋃ n, Metric.ball (c n) (r n)) = Metric.ball c₀ r₀ := by
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → Metric.ball (c m) (r m) ⊆ Metric.ball (c n) (r n) := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (hmono k)
  ext x; constructor
  · rintro ⟨_, ⟨n, rfl⟩, hxn⟩
    have hxn' : ‖x - c n‖ < r n := mem_ball_iff_norm.1 hxn
    have hle : ∀ k ≥ n, ‖c n - c k‖ + r n ≤ r k := fun k hk ↦
      norm_sub_add_le_of_ball_subset_ball (hr_pos n) (hmono_le hk)
    have hlim : ‖c n - c₀‖ + r n ≤ r₀ :=
      le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hc).norm.add tendsto_const_nhds) hr
        (eventually_atTop.2 ⟨n, hle⟩)
    rw [mem_ball_iff_norm]
    calc ‖x - c₀‖ = ‖(x - c n) + (c n - c₀)‖ := by abel_nf
      _ ≤ ‖x - c n‖ + ‖c n - c₀‖ := norm_add_le _ _
      _ < r n + ‖c n - c₀‖ := by linarith
      _ ≤ r₀ := by linarith
  · intro hx
    obtain ⟨n, hn⟩ := (Tendsto.eventually_lt ((tendsto_const_nhds.sub hc).norm) hr
      (mem_ball_iff_norm.1 hx)).exists
    exact mem_iUnion.2 ⟨n, mem_ball_iff_norm.2 hn⟩

/-- Intersection of a decreasing sequence of closed balls with converging centers and radii equals
the limit closed ball. -/
theorem iInter_closedBall_eq_closedBall_of_tendsto
    {c : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℕ → ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    (hanti : ∀ n, Metric.closedBall (c (n + 1)) (r (n + 1)) ⊆ Metric.closedBall (c n) (r n))
    (hc : Tendsto c atTop (𝓝 c₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (hr_pos : ∀ n, 0 < r n) :
    (⋂ n, Metric.closedBall (c n) (r n)) = Metric.closedBall c₀ r₀ := by
  have hanti_le : ∀ {m n : ℕ}, m ≤ n →
      Metric.closedBall (c n) (r n) ⊆ Metric.closedBall (c m) (r m) := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hanti k).trans ih
  ext x; simp only [mem_iInter, mem_closedBall_iff_norm]; constructor
  · intro hx
    exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hc).norm) hr
      (Filter.Eventually.of_forall hx)
  · intro hx m
    have hball_sub : ∀ k ≥ m, Metric.ball (c k) (r k) ⊆ Metric.ball (c m) (r m) := fun k hk ↦ by
      rw [← interior_closedBall (c k) (hr_pos k).ne', ← interior_closedBall (c m) (hr_pos m).ne']
      exact interior_mono (hanti_le hk)
    have hle : ∀ k ≥ m, ‖c k - c m‖ + r k ≤ r m := fun k hk ↦
      norm_sub_add_le_of_ball_subset_ball (hr_pos k) (hball_sub k hk)
    have hlim : ‖c₀ - c m‖ + r₀ ≤ r m :=
      le_of_tendsto_of_tendsto ((hc.sub tendsto_const_nhds).norm.add hr) tendsto_const_nhds
        (eventually_atTop.2 ⟨m, hle⟩)
    calc ‖x - c m‖ = ‖(x - c₀) + (c₀ - c m)‖ := by abel_nf
      _ ≤ ‖x - c₀‖ + ‖c₀ - c m‖ := norm_add_le _ _
      _ ≤ r₀ + ‖c₀ - c m‖ := by linarith
      _ ≤ r m := by linarith

/-- Compact thickening of a closed ball inside an open set contains a strictly larger open ball. -/
private lemma exists_ball_add_subset_of_closedBall_subset_open
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω)
    (hcl : Metric.closedBall c r ⊆ Ω) :
    ∃ ε > 0, Metric.ball c (r + ε) ⊆ Ω := by
  obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hΩ_open hcl
  refine ⟨ε, hε, fun x hx ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  by_cases hx1 : ‖x - c‖ ≤ r
  · exact ⟨x, mem_closedBall_iff_norm.2 hx1, by simpa using hε⟩
  · push Not at hx1
    have hxn : 0 < ‖x - c‖ := hr.trans hx1
    let y : EuclideanSpace ℝ (Fin 2) := c + (r / ‖x - c‖) • (x - c)
    refine ⟨y, mem_closedBall_iff_norm.2 ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hxn.ne']; exact le_rfl
    · rw [dist_eq_norm, show x - y = (1 - r / ‖x - c‖) • (x - c) by
        simp only [y]; rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hxn).2 hx1.le))]
      have h1 : (1 - r / ‖x - c‖) * ‖x - c‖ = ‖x - c‖ - r := by field_simp [hxn.ne']
      rw [h1]; linarith [mem_ball_iff_norm.1 hx]

/-- Restricting a weak solution `u` of `-Δu = G(u)` on `Metric.ball a R` to an interior open subdisk
`Metric.ball c r ⊆ Metric.ball a R` on whose boundary `u = t` yields a weak solution `u - t` of
`-Δ(u - t) = G((u - t) + t)` on `Metric.ball c r`. -/
theorem isWeakPoissonDisk_sub_const_of_subball
    {a c : EuclideanSpace ℝ (Fin 2)} {R r t : ℝ} {G : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsWeakPoissonDisk a R u (G ∘ u))
    (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ Metric.ball a R)
    (hsphere : ∀ x ∈ Metric.sphere c r, u x = t) :
    IsWeakPoissonDisk c r (fun x ↦ u x - t) ((fun s ↦ G (s + t)) ∘ fun x ↦ u x - t) := by
  obtain ⟨-, hu_c1, -, -, hf_meas, ⟨M, hf_bdd⟩, hweak⟩ :=
    (isWeakPoissonDisk_iff a R u (G ∘ u)).1 h
  have hball_sub : Metric.ball c r ⊆ Metric.ball a R := ball_subset_closedBall.trans hsub
  have hcomp_eq : ((fun s ↦ G (s + t)) ∘ fun x ↦ u x - t) = G ∘ u := by
    ext x; simp [Function.comp_apply]
  rw [isWeakPoissonDisk_iff, hcomp_eq]
  refine ⟨hr, (hu_c1.mono hball_sub).sub contDiffOn_const,
    ((hu_c1.mono hsub).continuousOn).sub continuousOn_const,
    fun x hx ↦ sub_eq_zero.2 (hsphere x hx), hf_meas, ⟨M, fun x hx ↦ hf_bdd x (hball_sub hx)⟩,
    fun φ ↦ ?_⟩
  let φB : 𝓓(⟨Metric.ball a R, Metric.isOpen_ball⟩, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hball_sub⟩
  have hgrad_eq : ∀ x, gradient (fun y ↦ u y - t) x = gradient u x := fun x ↦ by
    change gradient (fun y ↦ u y + (-t)) x = gradient u x
    simp [gradient, fderiv_add_const]
  have hL : ∫ x in Metric.ball c r,
        ⟪gradient (fun y ↦ u y - t) x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      ∫ x in Metric.ball a R,
        ⟪gradient u x, gradient (φB : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
    simp_rw [hgrad_eq]
    have h1 := TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := volume)
      φ (gradient u) φ.tsupport_subset
    have h2 := TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := volume)
      φB (gradient u) φB.tsupport_subset
    exact h1.trans h2.symm
  have hR : ∫ x in Metric.ball a R, (G ∘ u) x * φB x =
      ∫ x in Metric.ball c r, (G ∘ u) x * φ x := by
    have h1 : ∫ x in Metric.ball a R, (G ∘ u) x * φB x = ∫ x, (G ∘ u) x * φB x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [φB.zero_on_compl hx, Pi.zero_apply, mul_zero]
    have h2 : ∫ x in Metric.ball c r, (G ∘ u) x * φ x = ∫ x, (G ∘ u) x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [φ.zero_on_compl hx, Pi.zero_apply, mul_zero]
    rw [h1, h2]; rfl
  rw [hL, hweak φB, hR]

/-- If `u` solves `-Δu = f` weakly on `Metric.ball a R` and `f = 0` almost everywhere on an open
subset `W ⊆ Metric.ball a R`, then `u` is harmonic on `W`. -/
private lemma harmonicOnNhd_of_isWeakPoissonDisk_of_ae_zero
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW_open : IsOpen W) (hW_sub : W ⊆ Metric.ball a R)
    (hf0 : ∀ᵐ x ∂volume.restrict W, f x = 0) :
    HarmonicOnNhd u W := by
  obtain ⟨-, hu_c1, -, -, -, -, hweak⟩ := (isWeakPoissonDisk_iff a R u f).1 h
  let Wo : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨W, hW_open⟩
  have hu_c1W : ContDiffOn ℝ 1 u Wo := hu_c1.mono hW_sub
  change HarmonicOnNhd u Wo
  rw [TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := Wo) hu_c1W.continuousOn,
    TauCeti.weaklyHarmonicOn_iff]
  refine ⟨hu_c1W.continuousOn.locallyIntegrableOn hW_open.measurableSet, fun φ ↦ ?_⟩
  have hwfd := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Wo) hu_c1W
  rw [hwfd.integral_laplacian_smul_eq_neg_integral_inner φ]
  let φB : 𝓓(⟨Metric.ball a R, Metric.isOpen_ball⟩, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hW_sub⟩
  have h1 : ∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x, gradient u x⟫_ℝ =
      ∫ x in Metric.ball a R,
        ⟪gradient u x, gradient (φB : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
    calc ∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x, gradient u x⟫_ℝ
        = ∫ x, ⟪gradient u x, gradient (φB : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
      _ = ∫ x in Metric.ball a R,
            ⟪gradient u x, gradient (φB : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ :=
          (TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient (μ := volume)
            φB (gradient u) φB.tsupport_subset).symm
  have h2 : ∫ x in Metric.ball a R, f x * φB x = ∫ x in W, f x * φ x := by
    have ha : ∫ x in Metric.ball a R, f x * φB x = ∫ x, f x * φB x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [φB.zero_on_compl hx, Pi.zero_apply, mul_zero]
    have hb : ∫ x in W, f x * φ x = ∫ x, f x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [φ.zero_on_compl hx, Pi.zero_apply, mul_zero]
    rw [ha, hb]; rfl
  have h3 : ∫ x in W, f x * φ x = 0 :=
    integral_eq_zero_of_ae (hf0.mono fun x hx ↦ by simp [hx])
  rw [h1, hweak φB, h2, h3, neg_zero]

/-- **Inner-sphere harmonic Cauchy-data unique continuation** in `ℝ²`: if `u` is `C¹` on an open
neighborhood `U` of the inner circle `Metric.sphere c r₁`, harmonic on the open annulus
`Metric.ball c r₂ \ Metric.closedBall c r₁` (`0 < r₁ < r₂`), and satisfies constant Cauchy data
`u = c₀` and `⟪∇u, r₁⁻¹ • (y - c)⟫ = c₁` on `Metric.sphere c r₁`, then
`u x = c₀ + c₁ * r₁ * log (‖x - c‖ / r₁)` throughout `Metric.ball c r₂ \ Metric.closedBall c r₁`. -/
private lemma harmonic_eq_log_of_constant_cauchy_data_on_inner_sphere
    {c : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ c₀ c₁ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hS_sub : Metric.sphere c r₁ ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 u U)
    (hu_harm : HarmonicOnNhd u (Metric.ball c r₂ \ Metric.closedBall c r₁))
    (hu_val : ∀ y ∈ Metric.sphere c r₁, u y = c₀)
    (hu_grad : ∀ y ∈ Metric.sphere c r₁, ⟪gradient u y, r₁⁻¹ • (y - c)⟫_ℝ = c₁) :
    ∀ x ∈ Metric.ball c r₂ \ Metric.closedBall c r₁,
      u x = c₀ + c₁ * r₁ * Real.log (‖x - c‖ / r₁) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  let u₀ : E2 → ℝ := fun z ↦ u (c + r₁ • z)
  let w : E2 → ℝ := InnerProductSpace.kelvinTransform u₀
  have hfin : (2 - (Module.finrank ℝ E2 : ℝ)) = 0 := by simp [E2]
  have hw_eq : ∀ z : E2, z ≠ 0 → w z = u₀ (EuclideanGeometry.inversion (0 : E2) 1 z) :=
    fun z hz ↦ by
      dsimp only [w]
      rw [InnerProductSpace.kelvinTransform_of_ne_zero u₀ hz, hfin, Real.rpow_zero, one_smul]
  let ρ : ℝ := r₁ / r₂
  have hρ_pos : 0 < ρ := div_pos hr₁ hr₂
  have hρ_lt : ρ < 1 := (div_lt_one hr₂).2 hr₁₂
  let U₀ : Set E2 := {z | z ≠ 0 ∧ c + r₁ • EuclideanGeometry.inversion (0 : E2) 1 z ∈ U}
  have hinv_cont : ContinuousOn (fun z : E2 ↦ c + r₁ • EuclideanGeometry.inversion (0 : E2) 1 z)
      ({0}ᶜ : Set E2) :=
    continuousOn_const.add
      ((continuousOn_const.inversion continuousOn_const continuousOn_id
        (fun z hz ↦ hz)).const_smul r₁)
  have hU₀_open : IsOpen U₀ :=
    hinv_cont.isOpen_inter_preimage isOpen_ne hU_open
  have hS₀_sub : Metric.sphere (0 : E2) 1 ⊆ U₀ := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hzn : z ≠ 0 := fun h ↦ by simp [h] at hz1
    have hinv_z : EuclideanGeometry.inversion (0 : E2) 1 z = z :=
      EuclideanGeometry.inversion_of_mem_sphere hz
    refine ⟨hzn, hS_sub ?_⟩
    rw [hinv_z, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le,
      hz1, mul_one]
  have hw_c1 : ContDiffOn ℝ 1 w U₀ := fun z hz ↦ ContDiffAt.contDiffWithinAt <| by
    have hinv_at : ContDiffAt ℝ 1 u₀ (EuclideanGeometry.inversion (0 : E2) 1 z) := by
      have haff : ContDiffAt ℝ 1 (fun y : E2 ↦ c + r₁ • y)
          (EuclideanGeometry.inversion (0 : E2) 1 z) :=
        contDiffAt_const.add (contDiffAt_id.const_smul r₁)
      have hu_at : ContDiffAt ℝ 1 u (c + r₁ • EuclideanGeometry.inversion (0 : E2) 1 z) :=
        hu_c1.contDiffAt (hU_open.mem_nhds hz.2)
      exact hu_at.comp (EuclideanGeometry.inversion (0 : E2) 1 z) haff
    exact hinv_at.kelvinTransform hz.1
  have hw_harm : HarmonicOnNhd w (Metric.ball (0 : E2) 1 \ Metric.closedBall (0 : E2) ρ) := by
    have hsub0 : Metric.ball (0 : E2) 1 \ Metric.closedBall (0 : E2) ρ ⊆ ({0}ᶜ : Set E2) :=
      fun z hz h0 ↦ hz.2 (by rw [h0]; exact mem_closedBall_self hρ_pos.le)
    rw [InnerProductSpace.harmonicOnNhd_kelvinTransform_iff_image hsub0]
    rintro _ ⟨z, hz, rfl⟩
    have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz.1
    have hρ_lt_z : ρ < ‖z‖ := by
      have h2 := hz.2; simp only [mem_closedBall_zero_iff, not_le] at h2; exact h2
    have hinv_norm : ‖EuclideanGeometry.inversion (0 : E2) 1 z‖ = ‖z‖⁻¹ := by
      simpa [dist_zero_right] using EuclideanGeometry.dist_inversion_center (0 : E2) z 1
    have hinv_pos : 1 < ‖EuclideanGeometry.inversion (0 : E2) 1 z‖ := by
      rw [hinv_norm]; exact (one_lt_inv₀ (hρ_pos.trans hρ_lt_z)).2 hz_lt
    have hinv_lt : ‖EuclideanGeometry.inversion (0 : E2) 1 z‖ < r₂ / r₁ := by
      rw [hinv_norm, inv_lt_comm₀ (hρ_pos.trans hρ_lt_z) (div_pos hr₂ hr₁), inv_div]
      exact hρ_lt_z
    rw [TauCeti.harmonicAt_comp_const_add_smul_iff c hr₁.ne']
    refine hu_harm _ ⟨mem_ball_iff_norm.2 ?_, fun hcl ↦ ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le]
      exact (mul_lt_mul_of_pos_left hinv_lt hr₁).trans_eq (mul_div_cancel₀ r₂ hr₁.ne')
    · have hle := mem_closedBall_iff_norm.1 hcl
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le] at hle
      nlinarith
  have hw_val : ∀ z ∈ Metric.sphere (0 : E2) 1, w z = c₀ := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    dsimp only [w]
    rw [InnerProductSpace.kelvinTransform_of_norm_eq_one u₀ hz1]
    exact hu_val (c + r₁ • z) (by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le,
        hz1, mul_one])
  have hw_grad : ∀ z ∈ Metric.sphere (0 : E2) 1,
      ⟪gradient w z, (1 : ℝ)⁻¹ • (z - 0)⟫_ℝ = -(c₁ * r₁) := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz1
    have hy_mem : c + r₁ • z ∈ Metric.sphere c r₁ := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le,
        hz1, mul_one]
    let γ : ℝ → E2 := fun t ↦ (1 + t) • z
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_d : HasDerivAt γ z 0 := by
      simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const z
    have hw_d : HasFDerivAt w (innerSL ℝ (gradient w z)) z :=
      ((hw_c1.contDiffAt (hU₀_open.mem_nhds (hS₀_sub hz))).differentiableAt
        one_ne_zero).hasFDerivAt.congr_fderiv (by
          ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])
    have hL : HasDerivAt (w ∘ γ) ⟪gradient w z, z⟫_ℝ 0 := by
      have h1 := (show HasFDerivAt w (innerSL ℝ (gradient w z)) (γ 0) by
        rwa [hγ0]).comp_hasDerivAt 0 hγ_d
      rwa [innerSL_apply_apply] at h1
    let ψ : ℝ → E2 := fun t ↦ c + (r₁ * (1 + t)⁻¹) • z
    have hψ0 : ψ 0 = c + r₁ • z := by simp [ψ]
    have hψ_d : HasDerivAt ψ ((-r₁) • z) 0 := by
      have hinv_d : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-1) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
        have h2 := HasDerivAt.inv h1 (by norm_num : (1 : ℝ) + 0 ≠ 0)
        exact h2.congr_deriv (by norm_num)
      have h1 := ((hinv_d.const_mul r₁).smul_const z).const_add c
      simpa [ψ] using h1
    have hu_d : HasFDerivAt u (innerSL ℝ (gradient u (c + r₁ • z))) (c + r₁ • z) :=
      ((hu_c1.contDiffAt (hU_open.mem_nhds (hS_sub hy_mem))).differentiableAt
        one_ne_zero).hasFDerivAt.congr_fderiv (by
          ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])
    have hR : HasDerivAt (u ∘ ψ) (-(c₁ * r₁)) 0 := by
      have h1 := (show HasFDerivAt u (innerSL ℝ (gradient u (c + r₁ • z))) (ψ 0) by
        rwa [hψ0]).comp_hasDerivAt 0 hψ_d
      rw [innerSL_apply_apply, real_inner_smul_right] at h1
      have hgz := hu_grad (c + r₁ • z) hy_mem
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr₁.ne', one_smul] at hgz
      rw [hgz, neg_mul, mul_comm r₁ c₁] at h1
      exact h1
    have hev : w ∘ γ =ᶠ[𝓝 (0 : ℝ)] u ∘ ψ := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t (ht : -1 < t)
      have ht1 : 0 < 1 + t := by linarith
      have hγt0 : γ t ≠ 0 := smul_ne_zero ht1.ne' hz0
      have hγtn : ‖γ t‖ = 1 + t := by
        rw [norm_smul, Real.norm_of_nonneg ht1.le, hz1, mul_one]
      have hinv_γ : EuclideanGeometry.inversion (0 : E2) 1 (γ t) = (1 + t)⁻¹ • z := by
        rw [EuclideanGeometry.inversion_def]
        simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, hγtn, γ,
          one_div, inv_pow, smul_smul]
        congr 1; field_simp [ht1.ne']
      simp only [Function.comp_apply, hw_eq (γ t) hγt0, u₀, hinv_γ, ψ, smul_smul]
    simpa [inv_one, one_smul, sub_zero] using (hL.congr_of_eventuallyEq hev.symm).unique hR
  have hmain := harmonic_eq_log_of_constant_cauchy_data_on_sphere hρ_pos.le hρ_lt
    hU₀_open hS₀_sub hw_c1 hw_harm hw_val hw_grad
  intro x hx
  have hx_lt : ‖x - c‖ < r₂ := mem_ball_iff_norm.1 hx.1
  have hr₁_lt : r₁ < ‖x - c‖ := not_le.1 (mt mem_closedBall_iff_norm.2 hx.2)
  have hx_pos : 0 < ‖x - c‖ := hr₁.trans hr₁_lt
  let z : E2 := (r₁ / ‖x - c‖ ^ 2) • (x - c)
  have hz_norm : ‖z‖ = r₁ / ‖x - c‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hx_pos.ne']
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz_norm]; positivity)
  have hz_mem : z ∈ Metric.ball (0 : E2) 1 \ Metric.closedBall (0 : E2) ρ := by
    refine ⟨by rw [mem_ball_zero_iff, hz_norm]; exact (div_lt_one hx_pos).2 hr₁_lt, ?_⟩
    rw [mem_closedBall_zero_iff, hz_norm, not_le]
    exact div_lt_div_of_pos_left hr₁ hx_pos hx_lt
  have hinv_z : c + r₁ • EuclideanGeometry.inversion (0 : E2) 1 z = x := by
    rw [EuclideanGeometry.inversion_def]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, hz_norm, z, smul_smul]
    have hcoeff : r₁ * ((1 / (r₁ / ‖x - c‖)) ^ 2 * (r₁ / ‖x - c‖ ^ 2)) = 1 := by
      field_simp [hr₁.ne', hx_pos.ne']
    rw [hcoeff, one_smul, add_sub_cancel]
  have hwx := hmain z hz_mem
  rw [hw_eq z hz0, show u₀ (EuclideanGeometry.inversion (0 : E2) 1 z) = u x by
      simp [u₀, hinv_z], sub_zero, hz_norm, div_one,
    show Real.log (r₁ / ‖x - c‖) = -Real.log (‖x - c‖ / r₁) by
      rw [← Real.log_inv, inv_div]] at hwx
  linarith

end GeometryAndHarmonicContinuation

/-! ### 2. Superlevel-Set Disk Identification -/

section SuperlevelDiskIdentification

/-- If `u` solves `-Δu = G(u)` weakly on `Metric.ball a R` (`G ≥ 0`) and `0 < t` has nonempty
superlevel set `{x ∈ Metric.ball a R | t < u x}` with zero Fraenkel asymmetry, then
`{x ∈ Metric.ball a R | t < u x}` is an exact open disk `Metric.ball c r` with `0 < r` and
`Metric.closedBall c r ⊆ Metric.ball a R`. -/
private lemma exists_ball_eq_superlevel_of_fraenkelAsymmetry_zero
    {a : EuclideanSpace ℝ (Fin 2)} {R t : ℝ} {G : ℝ → ℝ}
    (hG_nn : ∀ s, 0 ≤ G s) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u (G ∘ u)) (ht : 0 < t)
    (hne : ({x ∈ Metric.ball a R | t < u x}).Nonempty)
    (hasym : PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume
      {x ∈ Metric.ball a R | t < u x} = 0) :
    ∃ c r, 0 < r ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball c r ∧
      Metric.closedBall c r ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere c r, u x = t := by
  obtain ⟨-, -, -, hu_zero, -⟩ := (isWeakPoissonDisk_iff a R u (G ∘ u)).1 h
  obtain ⟨uExt, huExt_eq, huExt_c1, -⟩ := exists_kelvinExtension_of_isWeakPoissonDisk h
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ Metric.ball a R | t < u x}
  have hΩ_eq : Ω = Metric.ball a R ∩ {x | t < uExt x} := by
    ext x; simp only [Ω, mem_ofPred_eq, mem_inter_iff]
    exact and_congr_right fun hx ↦ by rw [huExt_eq x (ball_subset_closedBall hx)]
  have hΩ_open : IsOpen Ω := by
    rw [hΩ_eq]; exact isOpen_ball.inter (isOpen_lt continuous_const huExt_c1.continuous)
  have hΩ_pos : 0 < volume Ω := hΩ_open.measure_pos volume hne
  have hΩ_fin : volume Ω ≠ ∞ := ((measure_mono (sep_subset _ _)).trans_lt measure_ball_lt_top).ne
  have hcl_ge : closure Ω ⊆ {z | t ≤ uExt z} :=
    closure_minimal (fun z hz ↦ by
      change t ≤ uExt z
      rw [huExt_eq z (ball_subset_closedBall hz.1)]; exact hz.2.le)
      (isClosed_le continuous_const huExt_c1.continuous)
  have hcl_sub : closure Ω ⊆ Metric.ball a R := by
    intro x hx
    have hx_cl : x ∈ Metric.closedBall a R :=
      closure_minimal ((sep_subset _ _).trans ball_subset_closedBall) isClosed_closedBall hx
    have hux_ge : t ≤ uExt x := hcl_ge hx
    by_contra hnb
    have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2
      (le_antisymm (mem_closedBall_iff_norm.1 hx_cl) (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
    rw [huExt_eq x hx_cl, hu_zero x hxs] at hux_ge
    linarith
  obtain ⟨c, hae⟩ := (PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_eq_zero_iff volume
    hΩ_open.measurableSet.nullMeasurableSet hΩ_pos hΩ_fin).1 hasym
  let r : ℝ := TauCeti.symmetrizedRadius volume Ω
  have hr_pos : 0 < r := TauCeti.symmetrizedRadius_pos volume hΩ_pos hΩ_fin
  have hsd : volume (symmDiff Ω (Metric.ball c r)) = 0 := measure_symmDiff_eq_zero_iff.2 hae
  have hvol_diff1 : volume (Ω \ Metric.ball c r) = 0 :=
    measure_mono_null (subset_union_left (t := Metric.ball c r \ Ω)) hsd
  have hvol_diff2 : volume (Metric.ball c r \ Ω) = 0 :=
    measure_mono_null (subset_union_right (s := Ω \ Metric.ball c r)) hsd
  have hΩ_sub_ball : Ω ⊆ Metric.ball c r := by
    have hΩ_sub_cl : Ω ⊆ Metric.closedBall c r := by
      intro x hx; by_contra hnc
      have hopen : IsOpen (Ω ∩ (Metric.closedBall c r)ᶜ) :=
        hΩ_open.inter isClosed_closedBall.isOpen_compl
      have hsub1 : Ω ∩ (Metric.closedBall c r)ᶜ ⊆ Ω \ Metric.ball c r :=
        fun z hz ↦ ⟨hz.1, fun hb ↦ hz.2 (ball_subset_closedBall hb)⟩
      exact (hopen.measure_pos volume ⟨x, hx, hnc⟩).ne' (measure_mono_null hsub1 hvol_diff1)
    rw [← interior_closedBall c hr_pos.ne']
    exact interior_maximal hΩ_sub_cl hΩ_open
  have hball_sub_clΩ : Metric.ball c r ⊆ closure Ω := by
    intro x hx; by_contra hnc
    have hopen : IsOpen (Metric.ball c r ∩ (closure Ω)ᶜ) :=
      isOpen_ball.inter isClosed_closure.isOpen_compl
    have hsub2 : Metric.ball c r ∩ (closure Ω)ᶜ ⊆ Metric.ball c r \ Ω :=
      fun z hz ↦ ⟨hz.1, fun hΩz ↦ hz.2 (subset_closure hΩz)⟩
    exact (hopen.measure_pos volume ⟨x, hx, hnc⟩).ne' (measure_mono_null hsub2 hvol_diff2)
  have hcl_ball_sub : Metric.closedBall c r ⊆ Metric.ball a R := by
    rw [← closure_ball c hr_pos.ne']
    exact (closure_minimal hball_sub_clΩ isClosed_closure).trans hcl_sub
  have hu_ge_ball : ∀ x ∈ Metric.ball c r, t ≤ u x := fun x hx ↦ by
    have hux : t ≤ uExt x := hcl_ge (hball_sub_clΩ hx)
    rwa [huExt_eq x (ball_subset_closedBall (hcl_ball_sub (ball_subset_closedBall hx)))] at hux
  have hΩ_eq_ball : Ω = Metric.ball c r := by
    refine Subset.antisymm hΩ_sub_ball fun x hx ↦ ?_
    refine ⟨hcl_ball_sub (ball_subset_closedBall hx), lt_of_le_of_ne (hu_ge_ball x hx) fun hEq ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have hconst := eq_const_on_of_isWeakPoissonDisk_of_eq_min h (fun z _ ↦ hG_nn (u z))
      isOpen_ball (convex_ball c r).isPreconnected (ball_subset_closedBall.trans hcl_ball_sub)
      hu_ge_ball hx hEq.symm x₀ (hΩ_sub_ball hx₀)
    linarith [hx₀.2]
  have hsphere : ∀ x ∈ Metric.sphere c r, u x = t := fun x hx ↦ by
    have hxB : x ∈ Metric.ball a R := hcl_ball_sub (sphere_subset_closedBall hx)
    have hle : u x ≤ t := by
      by_contra hgt; push Not at hgt
      have : x ∈ Ω := ⟨hxB, hgt⟩
      rw [hΩ_eq_ball, mem_ball_iff_norm] at this
      linarith [mem_sphere_iff_norm.1 hx]
    have hge : t ≤ u x := by
      have hxcl : x ∈ closure Ω := by
        rw [hΩ_eq_ball, closure_ball c hr_pos.ne']; exact sphere_subset_closedBall hx
      have hux : t ≤ uExt x := hcl_ge hxcl
      rwa [huExt_eq x (ball_subset_closedBall hxB)] at hux
    exact le_antisymm hle hge
  exact ⟨c, r, hr_pos, hΩ_eq_ball, hcl_ball_sub, hsphere⟩

/-- If `u` solves `-Δu = G(u)` weakly on `Metric.ball c r` with `u > 0` at some point of
`Metric.ball c r`, then `0 < ∫ x in Metric.ball c r, G (u x)`. -/
theorem setIntegral_pos_of_isWeakPoissonDisk_of_exists_pos
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {G : ℝ → ℝ}
    (hG_nn : ∀ s, 0 ≤ G s) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk c r u (G ∘ u))
    (hex : ∃ x₀ ∈ Metric.ball c r, 0 < u x₀) :
    0 < ∫ x in Metric.ball c r, G (u x) := by
  obtain ⟨-, -, hu_cont, hu_zero, hf_meas, ⟨M, hf_bdd⟩, -⟩ :=
    (isWeakPoissonDisk_iff c r u (G ∘ u)).1 h
  have hint : IntegrableOn (G ∘ u) (Metric.ball c r) volume :=
    (integrableOn_const (C := max M 0) (hs := measure_ball_lt_top.ne)).mono'
      hf_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact (hf_bdd x hx).trans (le_max_left _ _))
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ hG_nn (u x)) fun h0 ↦ ?_
  have hae0 : ∀ᵐ x ∂volume.restrict (Metric.ball c r), G (u x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ hG_nn (u x)) hint).1 h0.symm
  have hharm : HarmonicOnNhd u (Metric.ball c r) :=
    harmonicOnNhd_of_isWeakPoissonDisk_of_ae_zero h isOpen_ball Subset.rfl hae0
  have hle0 := hharm.subharmonicOn.le_of_le_sphere hu_cont (harmonicOnNhd_const (0 : ℝ))
    continuousOn_const fun x hx ↦ (hu_zero x hx).le
  obtain ⟨x₀, hx₀, hx₀_pos⟩ := hex
  linarith [hle0 x₀ (ball_subset_closedBall hx₀)]

/-- **All superlevel sets of a positive weak planar semilinear disk solution are open disks.** -/
theorem forall_superlevel_is_ball_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M' > 0, ∃ C, ∀ s ∈ Set.Icc 0 M', G s ≤ C)
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt)
    (hM_le : ∀ x ∈ Metric.closedBall a R, u x ≤ M)
    (hM_att : ∃ x_max ∈ Metric.ball a R, u x_max = M) :
    ∀ t ∈ Ico (0 : ℝ) M, ∃ c r, 0 < r ∧ {x ∈ Metric.ball a R | t < u x} = Metric.ball c r ∧
      Metric.ball c r ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere c r, u x = t := by
  obtain ⟨hR, -, hu_cont, hu_zero, -⟩ := (isWeakPoissonDisk_iff a R u (G ∘ u)).1 h
  obtain ⟨x_max, hx_max_mem, hx_max_eq⟩ := hM_att
  let Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ {x ∈ Metric.ball a R | t < u x}
  let D : Set ℝ := {t ∈ Ico (0 : ℝ) M | ∃ c r, 0 < r ∧ Ω t = Metric.ball c r ∧
    Metric.ball c r ⊆ Metric.ball a R ∧ ∀ x ∈ Metric.sphere c r, u x = t}
  have hΩ_open : ∀ t, IsOpen (Ω t) := fun t ↦ by
    have : Ω t = Metric.ball a R ∩ {x | t < uExt x} := by
      ext x; simp only [Ω, mem_ofPred_eq, mem_inter_iff]
      exact and_congr_right fun hx ↦ by rw [huExt_eq x (ball_subset_closedBall hx)]
    rw [this]; exact isOpen_ball.inter (isOpen_lt continuous_const huExt_c1.continuous)
  -- Case A: right-closure of `D` in `[0, M)`.
  have hD_right_closed : ∀ t0 ∈ Ico (0 : ℝ) M,
      (∀ ε > 0, ∃ t ∈ D, t0 < t ∧ t < t0 + ε) → t0 ∈ D := fun t0 ht0 happrox ↦ by
    have hex_next : ∀ t > t0, ∃ t' ∈ D, t0 < t' ∧ t' < min t (t0 + (t - t0) / 2) := fun t ht ↦ by
      obtain ⟨t', ht'D, ht'gt, ht'lt⟩ := happrox ((t - t0) / 2) (by linarith)
      exact ⟨t', ht'D, ht'gt, lt_min (by linarith) ht'lt⟩
    let step : {t : ℝ // t ∈ D ∧ t0 < t} → {t : ℝ // t ∈ D ∧ t0 < t} := fun p ↦
      ⟨Classical.choose (hex_next p.1 p.2.2),
        (Classical.choose_spec (hex_next p.1 p.2.2)).1,
        (Classical.choose_spec (hex_next p.1 p.2.2)).2.1⟩
    have hinit_ex := happrox 1 one_pos
    let p₀ : {t : ℝ // t ∈ D ∧ t0 < t} :=
      ⟨Classical.choose hinit_ex, (Classical.choose_spec hinit_ex).1,
        (Classical.choose_spec hinit_ex).2.1⟩
    let pSeq : ℕ → {t : ℝ // t ∈ D ∧ t0 < t} := Nat.rec p₀ fun _ p ↦ step p
    let s : ℕ → ℝ := fun n ↦ (pSeq n).1
    have hs_D : ∀ n, s n ∈ D := fun n ↦ (pSeq n).2.1
    have hs_gt : ∀ n, t0 < s n := fun n ↦ (pSeq n).2.2
    have hs_half : ∀ n, s (n + 1) - t0 < (s n - t0) / 2 := fun n ↦ by
      have hlt := (Classical.choose_spec (hex_next (pSeq n).1 (pSeq n).2.2)).2.2
      have := (lt_min_iff.1 hlt).2; change s (n + 1) < t0 + (s n - t0) / 2 at this; linarith
    have hs_anti : ∀ n, s (n + 1) ≤ s n := fun n ↦ by linarith [hs_half n, hs_gt n]
    have hs_pow : ∀ n, s n - t0 ≤ (s 0 - t0) * (1 / 2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        calc s (k + 1) - t0 ≤ (s k - t0) / 2 := (hs_half k).le
          _ ≤ ((s 0 - t0) * (1 / 2 : ℝ) ^ k) / 2 := by linarith
          _ = (s 0 - t0) * (1 / 2 : ℝ) ^ (k + 1) := by ring
    have hs_lim : Tendsto s atTop (𝓝 t0) := by
      have h0 : Tendsto (fun n ↦ s n - t0) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ sub_nonneg.2 (hs_gt n).le) hs_pow
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (s 0 - t0))
      simpa using h0.add_const t0
    choose cSeq rSeq hrSeq_pos hΩSeq hsubSeq hsphSeq using fun n ↦ (hs_D n).2
    have hball_mono : ∀ n, Metric.ball (cSeq n) (rSeq n) ⊆
        Metric.ball (cSeq (n + 1)) (rSeq (n + 1)) := fun n x hx ↦ by
      rw [← hΩSeq n] at hx; rw [← hΩSeq (n + 1)]
      exact ⟨hx.1, lt_of_le_of_lt (hs_anti n) hx.2⟩
    have hc_mem : ∀ n, cSeq n ∈ Metric.closedBall a R := fun n ↦
      ball_subset_closedBall (hsubSeq n (mem_ball_self (hrSeq_pos n)))
    have hr_mem : ∀ n, rSeq n ∈ Icc (0 : ℝ) R := fun n ↦ by
      refine ⟨(hrSeq_pos n).le, ?_⟩
      have := norm_sub_add_le_of_ball_subset_ball (hrSeq_pos n) (hsubSeq n)
      linarith [norm_nonneg (cSeq n - a)]
    have hcomp : IsCompact (Metric.closedBall a R ×ˢ Icc (0 : ℝ) R) :=
      (isCompact_closedBall a R).prod isCompact_Icc
    obtain ⟨⟨c₀, r₀⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (x := fun n ↦ (cSeq n, rSeq n)) fun n ↦ ⟨hc_mem n, hr_mem n⟩
    have hc_lim : Tendsto (cSeq ∘ φ) atTop (𝓝 c₀) :=
      (continuous_fst.tendsto (c₀, r₀)).comp hφ_lim
    have hr_lim : Tendsto (rSeq ∘ φ) atTop (𝓝 r₀) :=
      (continuous_snd.tendsto (c₀, r₀)).comp hφ_lim
    have hball_mono_φ : ∀ n, Metric.ball (cSeq (φ n)) (rSeq (φ n)) ⊆
        Metric.ball (cSeq (φ (n + 1))) (rSeq (φ (n + 1))) := fun n x hx ↦ by
      have haux : ∀ {m k : ℕ}, m ≤ k →
          Metric.ball (cSeq m) (rSeq m) ⊆ Metric.ball (cSeq k) (rSeq k) := by
        intro m k hmk
        induction hmk with
        | refl => exact Subset.rfl
        | @step j _ ih => exact ih.trans (hball_mono j)
      exact haux (hφ_mono (Nat.lt_succ_self n)).le hx
    have hΩ_union : Ω t0 = ⋃ n, Metric.ball (cSeq (φ n)) (rSeq (φ n)) := by
      ext x; simp only [mem_iUnion, ← hΩSeq, Ω, mem_ofPred_eq]; constructor
      · intro ⟨hxB, hxu⟩
        obtain ⟨n, hn⟩ :=
          ((hs_lim.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hxu)).exists
        exact ⟨n, hxB, hn⟩
      · rintro ⟨n, hxB, hxu⟩; exact ⟨hxB, (hs_gt (φ n)).trans hxu⟩
    have hΩ_eq : Ω t0 = Metric.ball c₀ r₀ :=
      hΩ_union.trans (iUnion_ball_eq_ball_of_tendsto hball_mono_φ hc_lim hr_lim
        fun n ↦ hrSeq_pos (φ n))
    have hr₀_pos : 0 < r₀ := by
      have hle : ∀ n, rSeq (φ 0) ≤ rSeq (φ n) := fun n ↦ by
        have h0n : Metric.ball (cSeq (φ 0)) (rSeq (φ 0)) ⊆
            Metric.ball (cSeq (φ n)) (rSeq (φ n)) := by
          induction n with
          | zero => exact Subset.rfl
          | succ k ih => exact ih.trans (hball_mono_φ k)
        linarith [norm_sub_add_le_of_ball_subset_ball (hrSeq_pos (φ 0)) h0n,
          norm_nonneg (cSeq (φ 0) - cSeq (φ n))]
      exact (hrSeq_pos (φ 0)).trans_le (ge_of_tendsto hr_lim (Filter.Eventually.of_forall hle))
    have hsub₀ : Metric.ball c₀ r₀ ⊆ Metric.ball a R := by
      rw [← hΩ_eq]; exact sep_subset _ _
    have hsph₀ : ∀ x ∈ Metric.sphere c₀ r₀, u x = t0 := fun x hx ↦ by
      have hx_cl : x ∈ Metric.closedBall a R :=
        closure_minimal (hsub₀.trans ball_subset_closedBall) isClosed_closedBall
          (by rw [closure_ball c₀ hr₀_pos.ne']; exact sphere_subset_closedBall hx)
      have hge : t0 ≤ u x := by
        have hcl_ge : closure (Ω t0) ⊆ {z | t0 ≤ uExt z} :=
          closure_minimal (fun z hz ↦ by
            change t0 ≤ uExt z
            rw [huExt_eq z (ball_subset_closedBall hz.1)]; exact hz.2.le)
            (isClosed_le continuous_const huExt_c1.continuous)
        have hmem_cl : x ∈ closure (Ω t0) := by
          rw [hΩ_eq, closure_ball c₀ hr₀_pos.ne']; exact sphere_subset_closedBall hx
        have hux : t0 ≤ uExt x := hcl_ge hmem_cl
        rwa [huExt_eq x hx_cl] at hux
      have hle : u x ≤ t0 := by
        by_contra hgt; push Not at hgt
        by_cases hxB : x ∈ Metric.ball a R
        · have : x ∈ Metric.ball c₀ r₀ := by rw [← hΩ_eq]; exact ⟨hxB, hgt⟩
          linarith [mem_ball_iff_norm.1 this, mem_sphere_iff_norm.1 hx]
        · have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2
            (le_antisymm (mem_closedBall_iff_norm.1 hx_cl) (not_lt.1 (mem_ball_iff_norm.not.1 hxB)))
          rw [hu_zero x hxs] at hgt; linarith [ht0.1]
      exact le_antisymm hle hge
    exact ⟨ht0, c₀, r₀, hr₀_pos, hΩ_eq, hsub₀, hsph₀⟩
  -- Almost every `t ∈ (0, M)` with `0 < G t` belongs to `D`.
  have hae_D : ∀ᵐ t ∂volume.restrict (Ioo 0 M), 0 < G t → t ∈ D := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
        (ae_fraenkelAsymmetry_zero_of_isWeakPoissonDisk hG_meas hG_nn hG_bdd hu_nn h),
      ae_restrict_mem measurableSet_Ioo] with t hasym ht hGt
    obtain ⟨c, r, hr, hΩt, hcl, hsph⟩ := exists_ball_eq_superlevel_of_fraenkelAsymmetry_zero
      hG_nn h ht.1 ⟨x_max, hx_max_mem, by rw [hx_max_eq]; exact ht.2⟩ (hasym hGt)
    exact ⟨⟨ht.1.le, ht.2⟩, c, r, hr, hΩt, ball_subset_closedBall.trans hcl, hsph⟩
  have hex_D_of_pos_meas : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ M →
      volume {s ∈ Ioo t₁ t₂ | 0 < G s} ≠ 0 → ∃ t ∈ D, t₁ < t ∧ t < t₂ :=
    fun {t₁ t₂} ht₁ ht₁₂ ht₂M hpos ↦ by
      let S := {s ∈ Ioo t₁ t₂ | 0 < G s}
      have hS_sub : S ⊆ Ioo 0 M := fun s hs ↦ ⟨ht₁.trans_lt hs.1.1, hs.1.2.trans_le ht₂M⟩
      have hS_meas : MeasurableSet S :=
        measurableSet_Ioo.inter (measurableSet_lt measurable_const hG_meas)
      have : NeBot (ae (volume.restrict S)) := ae_restrict_neBot.2 hpos
      have hmem : ∀ᵐ s ∂volume.restrict S, s ∈ D ∧ t₁ < s ∧ s < t₂ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub hae_D,
          ae_restrict_mem hS_meas] with s hD hs
        exact ⟨hD hs.2, hs.1.1, hs.1.2⟩
      obtain ⟨s, hsD, hs1, hs2⟩ := hmem.exists
      exact ⟨s, hsD, hs1, hs2⟩
  intro t0 ht0
  by_cases hgap : ∀ ε > 0, volume {s ∈ Ioo t0 (min M (t0 + ε)) | 0 < G s} ≠ 0
  · exact (hD_right_closed t0 ht0 fun ε hε ↦ by
      obtain ⟨t, htD, ht1, ht2⟩ := hex_D_of_pos_meas ht0.1 (lt_min ht0.2 (by linarith))
        (min_le_left _ _) (hgap ε hε)
      exact ⟨t, htD, ht1, lt_of_lt_of_le ht2 (min_le_right _ _)⟩).2
  · push Not at hgap
    obtain ⟨δ, hδ_pos, hδ_null⟩ := hgap
    let Tset : Set ℝ := {t ∈ Icc t0 M | volume {s ∈ Ioo t0 t | 0 < G s} = 0}
    let t₁ : ℝ := sSup Tset
    have hT_bdd : BddAbove Tset := ⟨M, fun _ ht ↦ ht.1.2⟩
    have hT_ne : Tset.Nonempty := ⟨min M (t0 + δ),
      ⟨le_min ht0.2.le (by linarith), min_le_left _ _⟩, hδ_null⟩
    have ht₁_gt : t0 < t₁ :=
      (lt_min ht0.2 (by linarith)).trans_le (le_csSup hT_bdd ⟨⟨le_min ht0.2.le (by linarith),
        min_le_left _ _⟩, hδ_null⟩)
    have ht₁_le_M : t₁ ≤ M := csSup_le hT_ne fun _ ht ↦ ht.1.2
    have hnull_Ioo : volume {s ∈ Ioo t0 t₁ | 0 < G s} = 0 := by
      have hex_k : ∀ k : ℕ, ∃ t ∈ Tset, t₁ - ((k : ℝ) + 1)⁻¹ < t := fun k ↦
        exists_lt_of_lt_csSup hT_ne (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
      choose tk htk_T htk_gt using hex_k
      have hsub : {s ∈ Ioo t0 t₁ | 0 < G s} ⊆ ⋃ k : ℕ, {s ∈ Ioo t0 (tk k) | 0 < G s} := by
        intro s ⟨⟨hs1, hs2⟩, hGs⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hs2)
        refine mem_iUnion.2 ⟨k, ⟨hs1, ?_⟩, hGs⟩
        have hk' : ((k : ℝ) + 1)⁻¹ < t₁ - s := by simpa [one_div] using hk
        linarith [htk_gt k]
      exact measure_mono_null hsub (measure_iUnion_null fun k ↦ (htk_T k).2)
    have hnull_Ioc : volume {s ∈ Ioc t0 t₁ | 0 < G s} = 0 := by
      have hsub : {s ∈ Ioc t0 t₁ | 0 < G s} ⊆ {s ∈ Ioo t0 t₁ | 0 < G s} ∪ {t₁} := by
        rintro s ⟨⟨hs1, hs2⟩, hGs⟩
        rcases eq_or_lt_of_le hs2 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨⟨hs1, hlt⟩, hGs⟩
      exact measure_mono_null hsub (measure_union_null hnull_Ioo Real.volume_singleton)
    rcases eq_or_lt_of_le ht₁_le_M with ht₁_eq_M | ht₁_lt_M
    · -- Subcase B2 (`t₁ = M`): contradiction via harmonic maximum principle on `Ω t0`.
      exfalso
      have hG0_ae : ∀ᵐ x ∂volume.restrict (Ω t0), G (u x) = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (sep_subset _ _)
            (ae_source_zero_of_mem_null_set h hnull_Ioc),
          ae_restrict_mem (hΩ_open t0).measurableSet] with x hx_null hxΩ
        by_cases h0 : G (u x) = 0
        · exact h0
        · refine hx_null ⟨⟨hxΩ.2, ?_⟩, lt_of_le_of_ne (hG_nn _) (Ne.symm h0)⟩
          rw [ht₁_eq_M]; exact hM_le x (ball_subset_closedBall hxΩ.1)
      have hharm : HarmonicOnNhd u (Ω t0) :=
        harmonicOnNhd_of_isWeakPoissonDisk_of_ae_zero h (hΩ_open t0) (sep_subset _ _) hG0_ae
      have hcl_sub : closure (Ω t0) ⊆ Metric.closedBall a R :=
        closure_minimal ((sep_subset _ _).trans ball_subset_closedBall) isClosed_closedBall
      have hfr_le : ∀ z ∈ frontier (Ω t0), u z ≤ t0 := fun z hz ↦ by
        have hz_cl : z ∈ Metric.closedBall a R := hcl_sub hz.1
        by_cases hzB : z ∈ Metric.ball a R
        · by_contra hgt; push Not at hgt
          have hzΩ : z ∈ Ω t0 := ⟨hzB, hgt⟩
          exact hz.2 (by rwa [(hΩ_open t0).interior_eq])
        · have hzs : z ∈ Metric.sphere a R := mem_sphere_iff_norm.2
            (le_antisymm (mem_closedBall_iff_norm.1 hz_cl) (not_lt.1 (mem_ball_iff_norm.not.1 hzB)))
          rw [hu_zero z hzs]; exact ht0.1
      have hle_t := hharm.subharmonicOn.le_of_le_frontier (hΩ_open t0)
        (Metric.isBounded_ball.subset (sep_subset _ _)) (hu_cont.mono hcl_sub)
        (harmonicOnNhd_const t0) continuousOn_const hfr_le
      have hmax_mem : x_max ∈ closure (Ω t0) :=
        subset_closure ⟨hx_max_mem, by rw [hx_max_eq]; exact ht0.2⟩
      have := hle_t x_max hmax_mem
      rw [hx_max_eq] at this; linarith [ht0.2]
    · -- Subcase B1 (`t₁ < M`): `t₁ ∈ D`, and unique continuation identifies `Ω t0 = ball c₁ r_*`.
      have ht₁_D : t₁ ∈ D := hD_right_closed t₁ ⟨ht0.1.trans ht₁_gt.le, ht₁_lt_M⟩ fun ε hε ↦ by
        have hpos : volume {s ∈ Ioo t₁ (min M (t₁ + ε)) | 0 < G s} ≠ 0 := fun h0 ↦ by
          have hsub : {s ∈ Ioo t0 (min M (t₁ + ε)) | 0 < G s} ⊆
              {s ∈ Ioc t0 t₁ | 0 < G s} ∪ {s ∈ Ioo t₁ (min M (t₁ + ε)) | 0 < G s} := by
            rintro s ⟨⟨hs1, hs2⟩, hGs⟩
            rcases le_or_gt s t₁ with hle | hgt
            · exact Or.inl ⟨⟨hs1, hle⟩, hGs⟩
            · exact Or.inr ⟨⟨hgt, hs2⟩, hGs⟩
          have hmemT : min M (t₁ + ε) ∈ Tset :=
            ⟨⟨le_min ht0.2.le (by linarith), min_le_left _ _⟩,
              measure_mono_null hsub (measure_union_null hnull_Ioc h0)⟩
          linarith [le_csSup hT_bdd hmemT, lt_min ht₁_lt_M (by linarith : t₁ < t₁ + ε)]
        obtain ⟨t, htD, ht1, ht2⟩ := hex_D_of_pos_meas (ht0.1.trans ht₁_gt.le)
          (lt_min ht₁_lt_M (by linarith)) (min_le_left _ _) hpos
        exact ⟨t, htD, ht1, lt_of_lt_of_le ht2 (min_le_right _ _)⟩
      obtain ⟨-, c₁, r₁, hr₁_pos, hΩ₁_eq, hsub₁, hsph₁⟩ := ht₁_D
      have hcl₁_sub : Metric.closedBall c₁ r₁ ⊆ Metric.ball a R := fun x hx ↦ by
        rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hEq | hlt
        · have hx_cl : x ∈ Metric.closedBall a R :=
            closure_minimal (hsub₁.trans ball_subset_closedBall) isClosed_closedBall
              (by rw [closure_ball c₁ hr₁_pos.ne']; exact hx)
          by_contra hnb
          have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2
            (le_antisymm (mem_closedBall_iff_norm.1 hx_cl) (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
          have h1 := hsph₁ x (mem_sphere_iff_norm.2 hEq)
          rw [hu_zero x hxs] at h1; linarith [ht0.1, ht₁_gt]
        · exact hsub₁ (mem_ball_iff_norm.2 hlt)
      have hsub_pde : IsWeakPoissonDisk c₁ r₁ (fun x ↦ u x - t₁)
          ((fun s ↦ G (s + t₁)) ∘ fun x ↦ u x - t₁) :=
        isWeakPoissonDisk_sub_const_of_subball h hr₁_pos hcl₁_sub hsph₁
      have hsub_nn : ∀ x ∈ Metric.ball c₁ r₁, 0 ≤ u x - t₁ := fun x hx ↦ by
        rw [← hΩ₁_eq] at hx; linarith [hx.2]
      have hG₁_meas : Measurable (fun s ↦ G (s + t₁)) :=
        hG_meas.comp (measurable_id.add measurable_const)
      have hG₁_bdd : ∀ M' > 0, ∃ C, ∀ s ∈ Icc 0 M', G (s + t₁) ≤ C := fun M' hM' ↦ by
        obtain ⟨C, hC⟩ := hG_bdd (M' + t₁) (by linarith [ht0.1, ht₁_gt])
        exact ⟨C, fun s hs ↦ hC (s + t₁) ⟨by linarith [hs.1, ht0.1, ht₁_gt], by linarith [hs.2]⟩⟩
      obtain ⟨γ₁, hγ₁_nn, hγ₁_flux, hγ₁_grad⟩ :=
        norm_gradient_eq_const_on_sphere_of_isWeakPoissonDisk hG₁_meas (fun s ↦ hG_nn (s + t₁))
          hG₁_bdd hsub_nn hsub_pde (uExt := fun x ↦ uExt x - t₁)
          (fun x hx ↦ by rw [huExt_eq x (ball_subset_closedBall (hcl₁_sub hx))])
          (huExt_c1.sub contDiff_const)
      have hγ₁_pos : 0 < γ₁ := by
        have hpos_int : 0 < ∫ x in Metric.ball c₁ r₁, G ((u x - t₁) + t₁) :=
          setIntegral_pos_of_isWeakPoissonDisk_of_exists_pos (fun s ↦ hG_nn (s + t₁)) hsub_pde
            ⟨x_max, by rw [← hΩ₁_eq]; exact ⟨hx_max_mem, by rw [hx_max_eq]; exact ht₁_lt_M⟩,
              by rw [hx_max_eq]; linarith⟩
        have hpi_pos : 0 < 2 * Real.pi * r₁ := by positivity
        nlinarith [hγ₁_flux, hpos_int]
      have hgrad_uExt₁ : ∀ y ∈ Metric.sphere c₁ r₁,
          ⟪gradient uExt y, r₁⁻¹ • (y - c₁)⟫_ℝ = -γ₁ := fun y hy ↦ by
        have hg := hγ₁_grad y hy
        have hgsub : gradient (fun x ↦ uExt x - t₁) y = gradient uExt y := by
          change gradient (fun x ↦ uExt x + (-t₁)) y = gradient uExt y
          simp [gradient, fderiv_add_const]
        rw [hgsub] at hg; rw [hg, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hr₁_pos.le), mem_sphere_iff_norm.1 hy,
          inv_mul_cancel₀ hr₁_pos.ne', one_pow, mul_one]
      let A : Set (EuclideanSpace ℝ (Fin 2)) := Ω t0 \ Metric.closedBall c₁ r₁
      have hA_open : IsOpen A := (hΩ_open t0).sdiff isClosed_closedBall
      have hA_sub : A ⊆ Metric.ball a R := fun x hx ↦ hx.1.1
      have hA_harm : HarmonicOnNhd u A := by
        refine harmonicOnNhd_of_isWeakPoissonDisk_of_ae_zero h hA_open hA_sub ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hA_sub
            (ae_source_zero_of_mem_null_set h hnull_Ioc),
          ae_restrict_mem hA_open.measurableSet] with x hx_null hxA
        by_cases h0 : G (u x) = 0
        · exact h0
        · refine hx_null ⟨⟨hxA.1.2, ?_⟩, lt_of_le_of_ne (hG_nn _) (Ne.symm h0)⟩
          by_contra hgt; push Not at hgt
          have : x ∈ Metric.ball c₁ r₁ := by rw [← hΩ₁_eq]; exact ⟨hxA.1.1, hgt⟩
          exact hxA.2 (ball_subset_closedBall this)
      let Rset : Set ℝ := {r | r₁ ≤ r ∧ Metric.ball c₁ r ⊆ Ω t0}
      have hball₁_sub : Metric.ball c₁ r₁ ⊆ Ω t0 := by
        rw [← hΩ₁_eq]; exact fun x hx ↦ ⟨hx.1, ht₁_gt.trans hx.2⟩
      have hRset_ne : Rset.Nonempty := ⟨r₁, le_rfl, hball₁_sub⟩
      have hRset_bdd : BddAbove Rset := ⟨R, fun r ⟨hr1, hsub⟩ ↦ by
        have hle := norm_sub_add_le_of_ball_subset_ball (hr₁_pos.trans_le hr1)
          (hsub.trans (sep_subset _ _))
        linarith [norm_nonneg (c₁ - a)]⟩
      let r_max : ℝ := sSup Rset
      have hmax_ball_sub : Metric.ball c₁ r_max ⊆ Ω t0 := fun x hx ↦ by
        obtain ⟨r, hrR, hlt⟩ := exists_lt_of_lt_csSup hRset_ne (mem_ball_iff_norm.1 hx)
        exact hrR.2 (mem_ball_iff_norm.2 hlt)
      have hcl₁_sub_Ω : Metric.closedBall c₁ r₁ ⊆ Ω t0 := fun x hx ↦ by
        rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hEq | hlt
        · exact ⟨hcl₁_sub hx, by rw [hsph₁ x (mem_sphere_iff_norm.2 hEq)]; exact ht₁_gt⟩
        · exact hball₁_sub (mem_ball_iff_norm.2 hlt)
      have hr₁_lt_max : r₁ < r_max := by
        obtain ⟨ε, hε, hsub⟩ := exists_ball_add_subset_of_closedBall_subset_open hr₁_pos
          (hΩ_open t0) hcl₁_sub_Ω
        exact (lt_add_of_pos_right r₁ hε).trans_le (le_csSup hRset_bdd ⟨by linarith, hsub⟩)
      have hA_harm_ext : HarmonicOnNhd uExt (Metric.ball c₁ r_max \ Metric.closedBall c₁ r₁) := by
        intro x hx
        have hxA : x ∈ A := ⟨hmax_ball_sub hx.1, hx.2⟩
        refine (harmonicAt_congr_nhds ?_).1 (hA_harm x hxA)
        filter_upwards [isOpen_ball.mem_nhds (hA_sub hxA)] with y hy
        exact (huExt_eq y (ball_subset_closedBall hy)).symm
      have hlog_eq : ∀ x ∈ Metric.ball c₁ r_max \ Metric.closedBall c₁ r₁,
          u x = t₁ - γ₁ * r₁ * Real.log (‖x - c₁‖ / r₁) := by
        have hcont := harmonic_eq_log_of_constant_cauchy_data_on_inner_sphere hr₁_pos hr₁_lt_max
          (u := uExt) (U := univ) isOpen_univ (subset_univ _) huExt_c1.contDiffOn hA_harm_ext
          (fun y hy ↦ by
            rw [huExt_eq y (ball_subset_closedBall (hcl₁_sub (sphere_subset_closedBall hy)))]
            exact hsph₁ y hy)
          hgrad_uExt₁
        intro x hx
        have := hcont x hx
        rw [huExt_eq x (ball_subset_closedBall (hmax_ball_sub hx.1).1)] at this
        linarith
      let r_star : ℝ := r₁ * Real.exp ((t₁ - t0) / (γ₁ * r₁))
      have hr_star_gt : r₁ < r_star := by
        have harg : 0 < (t₁ - t0) / (γ₁ * r₁) :=
          div_pos (sub_pos.2 ht₁_gt) (mul_pos hγ₁_pos hr₁_pos)
        calc r₁ = r₁ * 1 := (mul_one r₁).symm
          _ < r₁ * Real.exp ((t₁ - t0) / (γ₁ * r₁)) :=
            mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.2 harg) hr₁_pos
      have hu_sph_max : ∀ y ∈ Metric.sphere c₁ r_max,
          u y = t₁ - γ₁ * r₁ * Real.log (r_max / r₁) := fun y hy ↦ by
        have hr_max_pos : 0 < r_max := hr₁_pos.trans hr₁_lt_max
        have hy_cl : y ∈ Metric.closedBall a R :=
          closure_minimal ((hmax_ball_sub.trans (sep_subset _ _)).trans ball_subset_closedBall)
            isClosed_closedBall
            (by rw [closure_ball c₁ hr_max_pos.ne']; exact sphere_subset_closedBall hy)
        let yn : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
          c₁ + (1 - ((n : ℝ) + 2)⁻¹) • (y - c₁)
        have h1_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hyn_lim : Tendsto yn atTop (𝓝 y) := by
          simpa [yn] using (h1_lim.smul_const (y - c₁)).const_add c₁
        have hyn_mem : ∀ᶠ n in atTop, yn n ∈ Metric.ball c₁ r_max \ Metric.closedBall c₁ r₁ := by
          have hrm_lim : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * r_max) atTop (𝓝 r_max) := by
            simpa using h1_lim.mul_const r_max
          filter_upwards [hrm_lim.eventually (Ioi_mem_nhds hr₁_lt_max)] with n hn
          have hcoeff_pos : 0 < 1 - ((n : ℝ) + 2)⁻¹ :=
            sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))
          have hnorm : ‖yn n - c₁‖ = (1 - ((n : ℝ) + 2)⁻¹) * r_max := by
            rw [show yn n - c₁ = (1 - ((n : ℝ) + 2)⁻¹) • (y - c₁) by simp [yn],
              norm_smul, Real.norm_of_nonneg hcoeff_pos.le, mem_sphere_iff_norm.1 hy]
          refine ⟨mem_ball_iff_norm.2 ?_, fun hcl ↦ ?_⟩
          · rw [hnorm]; nlinarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity, hr_max_pos]
          · linarith [mem_closedBall_iff_norm.1 hcl, hnorm, mem_Ioi.1 hn]
        have hL : Tendsto (fun n ↦ uExt (yn n)) atTop (𝓝 (u y)) := by
          rw [← huExt_eq y hy_cl]
          exact (huExt_c1.continuous.tendsto y).comp hyn_lim
        have hR : Tendsto (fun n ↦ t₁ - γ₁ * r₁ * Real.log (‖yn n - c₁‖ / r₁)) atTop
            (𝓝 (t₁ - γ₁ * r₁ * Real.log (r_max / r₁))) := by
          have hdiv : Tendsto (fun n ↦ ‖yn n - c₁‖ / r₁) atTop (𝓝 (r_max / r₁)) := by
            rw [← mem_sphere_iff_norm.1 hy]
            exact ((hyn_lim.sub tendsto_const_nhds).norm).div_const r₁
          exact tendsto_const_nhds.sub
            ((Real.continuousAt_log (div_pos hr_max_pos hr₁_pos).ne').tendsto.comp hdiv
              |>.const_mul (γ₁ * r₁))
        exact tendsto_nhds_unique hL (hR.congr' (hyn_mem.mono fun n hn ↦
          (hlog_eq (yn n) hn).symm.trans
            (huExt_eq (yn n) (ball_subset_closedBall (hmax_ball_sub hn.1).1)).symm))
      have hr_max_eq : r_max = r_star := by
        rcases lt_trichotomy r_max r_star with hlt | heq | hgt
        · exfalso
          have hr_max_pos : 0 < r_max := hr₁_pos.trans hr₁_lt_max
          have hval_gt : t0 < t₁ - γ₁ * r₁ * Real.log (r_max / r₁) := by
            have hlog_lt : Real.log (r_max / r₁) < (t₁ - t0) / (γ₁ * r₁) := by
              rw [Real.log_lt_iff_lt_exp (div_pos hr_max_pos hr₁_pos), div_lt_iff₀ hr₁_pos]
              simpa [r_star, mul_comm] using hlt
            have hmul := mul_lt_mul_of_pos_left hlog_lt (mul_pos hγ₁_pos hr₁_pos)
            rw [mul_div_cancel₀ _ (mul_pos hγ₁_pos hr₁_pos).ne'] at hmul
            linarith
          have hcl_sub_Ω : Metric.closedBall c₁ r_max ⊆ Ω t0 := fun x hx ↦ by
            rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hEq | hlt'
            · have hx_cl : x ∈ Metric.closedBall a R :=
                closure_minimal
                  ((hmax_ball_sub.trans (sep_subset _ _)).trans ball_subset_closedBall)
                  isClosed_closedBall (by rw [closure_ball c₁ hr_max_pos.ne']; exact hx)
              have hux := hu_sph_max x (mem_sphere_iff_norm.2 hEq)
              have hxB : x ∈ Metric.ball a R := by
                by_contra hnb
                have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2
                  (le_antisymm (mem_closedBall_iff_norm.1 hx_cl)
                    (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
                rw [hu_zero x hxs] at hux; linarith [ht0.1, hval_gt]
              exact ⟨hxB, by rw [hux]; exact hval_gt⟩
            · exact hmax_ball_sub (mem_ball_iff_norm.2 hlt')
          obtain ⟨ε, hε, hsub_ext⟩ := exists_ball_add_subset_of_closedBall_subset_open hr_max_pos
            (hΩ_open t0) hcl_sub_Ω
          linarith [le_csSup hRset_bdd ⟨by linarith, hsub_ext⟩]
        · exact heq
        · exfalso
          let r_mid : ℝ := (r_star + r_max) / 2
          let x_mid : EuclideanSpace ℝ (Fin 2) := c₁ + r_mid • InnerProductSpace.polarUnitVec 0
          have hr_mid_gt : r_star < r_mid := by dsimp only [r_mid]; linarith
          have hr_mid_lt : r_mid < r_max := by dsimp only [r_mid]; linarith
          have hr_mid_pos : 0 < r_mid := hr₁_pos.trans (hr_star_gt.trans hr_mid_gt)
          have hx_norm : ‖x_mid - c₁‖ = r_mid := by
            dsimp only [x_mid]
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_mid_pos.le,
              InnerProductSpace.norm_polarUnitVec, mul_one]
          have hx_ann : x_mid ∈ Metric.ball c₁ r_max \ Metric.closedBall c₁ r₁ :=
            ⟨mem_ball_iff_norm.2 (by rw [hx_norm]; exact hr_mid_lt),
              fun hcl ↦ by linarith [mem_closedBall_iff_norm.1 hcl, hx_norm, hr_star_gt, hr_mid_gt]⟩
          have hux := hlog_eq x_mid hx_ann
          have hlog_gt : (t₁ - t0) / (γ₁ * r₁) < Real.log (r_mid / r₁) := by
            rw [Real.lt_log_iff_exp_lt (div_pos hr_mid_pos hr₁_pos), lt_div_iff₀ hr₁_pos]
            simpa [r_star, mul_comm] using hr_mid_gt
          have hmul := mul_lt_mul_of_pos_left hlog_gt (mul_pos hγ₁_pos hr₁_pos)
          rw [mul_div_cancel₀ _ (mul_pos hγ₁_pos hr₁_pos).ne'] at hmul
          have hx_gt := (hmax_ball_sub hx_ann.1).2
          rw [hx_norm] at hux; linarith
      have hsph_star : ∀ y ∈ Metric.sphere c₁ r_star, u y = t0 := fun y hy ↦ by
        rw [← hr_max_eq] at hy
        have h1 := hu_sph_max y hy
        rw [hr_max_eq] at h1
        have hlog : Real.log (r_star / r₁) = (t₁ - t0) / (γ₁ * r₁) := by
          dsimp only [r_star]; rw [mul_div_cancel_left₀ _ hr₁_pos.ne', Real.log_exp]
        rw [hlog, mul_div_cancel₀ _ (mul_pos hγ₁_pos hr₁_pos).ne'] at h1
        linarith
      let W : Set (EuclideanSpace ℝ (Fin 2)) := Ω t0 \ Metric.closedBall c₁ r_star
      have hW_open : IsOpen W := (hΩ_open t0).sdiff isClosed_closedBall
      have hW_sub_A : W ⊆ A := fun x hx ↦
        ⟨hx.1, fun h1 ↦ hx.2 (closedBall_subset_closedBall hr_star_gt.le h1)⟩
      have hW_harm : HarmonicOnNhd u W := hA_harm.mono hW_sub_A
      have hW_cl_sub : closure W ⊆ Metric.closedBall a R :=
        closure_minimal ((hW_sub_A.trans hA_sub).trans ball_subset_closedBall) isClosed_closedBall
      have hW_fr_le : ∀ z ∈ frontier W, u z ≤ t0 := fun z hz ↦ by
        have hz_cl : z ∈ Metric.closedBall a R := hW_cl_sub hz.1
        by_cases hz_cl_ball : z ∈ Metric.closedBall c₁ r_star
        · have hge_r : r_star ≤ ‖z - c₁‖ := by
            have hcl_ge : closure W ⊆ {w | r_star ≤ ‖w - c₁‖} :=
              closure_minimal (fun w hw ↦ le_of_lt (not_le.1 (mt mem_closedBall_iff_norm.2 hw.2)))
                (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
            exact hcl_ge hz.1
          have hz_sph : z ∈ Metric.sphere c₁ r_star :=
            mem_sphere_iff_norm.2 (le_antisymm (mem_closedBall_iff_norm.1 hz_cl_ball) hge_r)
          exact (hsph_star z hz_sph).le
        · by_cases hzB : z ∈ Metric.ball a R
          · by_contra hgt; push Not at hgt
            have hzW : z ∈ W := ⟨⟨hzB, hgt⟩, hz_cl_ball⟩
            exact hz.2 (by rwa [hW_open.interior_eq])
          · have hzs : z ∈ Metric.sphere a R := mem_sphere_iff_norm.2
              (le_antisymm (mem_closedBall_iff_norm.1 hz_cl)
                (not_lt.1 (mem_ball_iff_norm.not.1 hzB)))
            rw [hu_zero z hzs]; exact ht0.1
      have hW_le := hW_harm.subharmonicOn.le_of_le_frontier hW_open
        (Metric.isBounded_ball.subset (hW_sub_A.trans hA_sub)) (hu_cont.mono hW_cl_sub)
        (harmonicOnNhd_const t0) continuousOn_const hW_fr_le
      have hΩ_star_eq : Ω t0 = Metric.ball c₁ r_star := by
        refine Subset.antisymm (fun x hx ↦ ?_) (hr_max_eq ▸ hmax_ball_sub)
        by_cases hcl : x ∈ Metric.closedBall c₁ r_star
        · rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hcl) with hEq | hlt
          · exfalso; linarith [hx.2, hsph_star x (mem_sphere_iff_norm.2 hEq)]
          · exact mem_ball_iff_norm.2 hlt
        · exfalso; linarith [hx.2, hW_le x (subset_closure ⟨hx, hcl⟩)]
      exact ⟨c₁, r_star, hr₁_pos.trans hr_star_gt, hΩ_star_eq,
        (hr_max_eq ▸ hmax_ball_sub).trans (sep_subset _ _), hsph_star⟩

end SuperlevelDiskIdentification

end PlanarPDE
