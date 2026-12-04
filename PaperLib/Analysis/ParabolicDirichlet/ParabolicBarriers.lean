module

public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

/-!
# Backward Parabolic Comparison Principles and Barrier Functions

Canonical comparison principles and smooth barrier estimates under standard Lean axioms for
non-autonomous backward parabolic operators
`∂_t + (1 / 2) Δ_x + ⟨b(t, x), ∇_x⟩ - V(t, x)` on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`:

1. **Compact-open backward parabolic comparison principle**:
   `TauCeti.PDE.le_of_backwardSubsolution_on_boundedOpen` (and its zero-potential companion
   `TauCeti.PDE.le_of_backwardSubsolution_zero_pot_on_boundedOpen`) establishes that a classical
   subsolution `D` on `[t, u) × U` for a bounded open space-time domain `U` with `0 ≤ V` is
   bounded above on `([t, u] × univ) ∩ closure U` by any nonnegative upper bound `ε` satisfied on
   the terminal slice `{u} × closure U` and on the parabolic-complement boundary `closure U \ U`.
2. **Exponential killing barrier under large zeroth-order potential**:
   `TauCeti.PDE.killingSpatialExp`, `TauCeti.PDE.killingBarrierBound`, and
   `TauCeti.PDE.le_killing_barrier_of_pot_ge` construct an explicit smooth radial-temporal
   supersolution bounding subsolutions on `[t₀, t₁] × closedBall x₀ δ` whenever `V ≥ μ_pot > 0`
   and `‖b‖ ≤ M`, with monotonicity in height `K₀`, antitonicity in duration `t₁ - t₀`, and
   exponential decay to `0` as `μ_pot = m * c₀ → ∞`
   (`TauCeti.PDE.tendsto_killingBarrierBound_atTop`).
3. **Thin-annulus exterior-cylinder lateral boundary barrier**:
   `TauCeti.PDE.thinAnnulusSet`, `TauCeti.PDE.thinAnnulusOpen`, `TauCeti.PDE.thinAnnulusRadiusMax`,
   `TauCeti.PDE.thinAnnulusDecayRate`, `TauCeti.PDE.thinAnnulusBarrier`,
   `TauCeti.PDE.le_thin_annulus_barrier`,
   `TauCeti.PDE.le_thin_annulus_barrier_of_exterior_cylinder`, and
   `TauCeti.PDE.exists_thin_annulus_exterior_barrier` provide a smooth thin-annulus supersolution
   controlling subsolutions near any regular lateral boundary point admitting an exterior spatial
   cylinder.
4. **Interior quadratic sub-barrier for Dirac mass concentration**:
   `TauCeti.PDE.ge_quadratic_subbarrier_of_terminal_one` proves a quantitative quadratic lower
   bound on `[u - δ, u] × closedBall x₀ R` for nonnegative backward supersolutions satisfying
   `v(u, ·) ≥ 1` on `closedBall x₀ R`.

## Main declarations

* `TauCeti.PDE.le_of_backwardSubsolution_on_boundedOpen`,
  `TauCeti.PDE.le_of_backwardSubsolution_zero_pot_on_boundedOpen`.
* `TauCeti.PDE.killingSpatialExp`, `TauCeti.PDE.killingBarrierBound`,
  `TauCeti.PDE.killingBarrierBound_zero`, `TauCeti.PDE.killingBarrierBound_mono_height`,
  `TauCeti.PDE.killingBarrierBound_antitone_time`,
  `TauCeti.PDE.tendsto_killingBarrierBound_atTop`, `TauCeti.PDE.le_killing_barrier_of_pot_ge`.
* `TauCeti.PDE.thinAnnulusSet`, `TauCeti.PDE.thinAnnulusOpen`,
  `TauCeti.PDE.thinAnnulusRadiusMax`, `TauCeti.PDE.thinAnnulusDecayRate`,
  `TauCeti.PDE.thinAnnulusBarrier`, `TauCeti.PDE.thinAnnulusBarrier_zero_height`,
  `TauCeti.PDE.le_thin_annulus_barrier`,
  `TauCeti.PDE.le_thin_annulus_barrier_of_exterior_cylinder`,
  `TauCeti.PDE.exists_thin_annulus_exterior_barrier`.
* `TauCeti.PDE.ge_quadratic_subbarrier_of_terminal_one`.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964,
  Chapter 2 and Chapter 3.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  Section 7.1.4.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasilinear Equations
  of Parabolic Type*, American Mathematical Society, 1968, Chapters III–IV.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian Metric RealInnerProductSpace Set Topology
open scoped ContDiff

namespace TauCeti.PDE

/-! ### 1. Shared Interior Extremum & Shifted-Radial Calculus Helpers -/

section PrivateHelpers

/-- Local extremum contradiction at an interior point `(s_star, x_star)` where `D s_star` has a
spatial local maximum, `τ ↦ D τ x_star - ν * (u - τ)` has a right-hand local maximum on
`Ici s_star`, and the zeroth-order coupling satisfies `0 ≤ V_val * D s_star x_star`. -/
private lemma false_of_isLocalMax_and_isLocalMaxOn_Ici {ι : Type*} [Fintype ι]
    {D : ℝ → EuclideanSpace ℝ ι → ℝ} {s_star u ν d_s V_val : ℝ}
    {x_star b_val : EuclideanSpace ℝ ι}
    (hν : 0 < ν)
    (hVD : 0 ≤ V_val * D s_star x_star)
    (hlocmax : IsLocalMax (D s_star) x_star)
    (hright : IsLocalMaxOn (fun τ ↦ D τ x_star - ν * (u - τ)) (Ici s_star) s_star)
    (hd_s : HasDerivAt (fun τ ↦ D τ x_star) d_s s_star)
    (hcd : ContDiffAt ℝ 2 (D s_star) x_star)
    (hpde : 0 ≤ d_s + (1 / 2 : ℝ) * Δ (D s_star) x_star +
      fderiv ℝ (D s_star) x_star b_val - V_val * D s_star x_star) :
    False := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ ν * (u - τ)) (-ν) s_star := by
    have hsub_u : HasDerivAt (fun τ : ℝ ↦ u - τ) (-1 : ℝ) s_star := by
      simpa using (hasDerivAt_id s_star).const_sub u
    simpa [mul_neg, mul_one] using hsub_u.const_mul ν
  have hw_deriv : HasDerivAt (fun τ ↦ D τ x_star - ν * (u - τ)) (d_s - (-ν)) s_star :=
    hd_s.sub hlin
  have hd_le : d_s - (-ν) ≤ 0 := hright.hasDerivWithinAt_Ici_nonpos hw_deriv.hasDerivWithinAt
  have hlap_le : Δ (D s_star) x_star ≤ 0 := TauCeti.laplacian_nonpos_of_isLocalMax hcd hlocmax
  have hgrad_zero : fderiv ℝ (D s_star) x_star b_val = 0 := by
    rw [hlocmax.fderiv_eq_zero]
    rfl
  linarith

/-- Backward parabolic comparison principle on a compact cylinder `Icc a b ×ˢ K` with open spatial
subset `O ⊆ K`, assuming the PDE subsolution inequality only on the open time interval `Ioo a b`. -/
private lemma le_of_backwardSubsolution_on_compact_cylinder {ι : Type*} [Fintype ι]
    {K O : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    {a b ε : ℝ} (hab : a < b)
    {drift : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V D : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hVD : ∀ s ∈ Ioo a b, ∀ x ∈ O, ε < D s x → 0 ≤ V s x * D s x)
    (hcont : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ K))
    (hterm : ∀ x ∈ K, D b x ≤ ε)
    (hlat : ∀ s ∈ Icc a b, ∀ x ∈ K, x ∉ O → D s x ≤ ε)
    (hsub : ∀ s ∈ Ioo a b, ∀ x ∈ O, ∃ d_s : ℝ, HasDerivAt (fun τ ↦ D τ x) d_s s ∧
      ContDiffAt ℝ 2 (D s) x ∧
      0 ≤ d_s + (1 / 2 : ℝ) * Δ (D s) x + fderiv ℝ (D s) x (drift s x) - V s x * D s x) :
    ∀ s ∈ Icc a b, ∀ x ∈ K, D s x ≤ ε := by
  have hinterior : ∀ s₁ ∈ Ioo a b, ∀ x₀ ∈ K, D s₁ x₀ ≤ ε := by
    intro s₁ hs₁ x₀ hx₀
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hbs₁ : 0 < b - s₁ := sub_pos.mpr hs₁.2
    set ν : ℝ := δ / (b - s₁)
    have hν : 0 < ν := div_pos hδ hbs₁
    suffices hle : D s₁ x₀ - ν * (b - s₁) ≤ ε by
      have hν_cancel : ν * (b - s₁) = δ := div_mul_cancel₀ δ hbs₁.ne'
      linarith
    set w : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦ Function.uncurry D p - ν * (b - p.1)
    have hcyl_sub : Icc s₁ b ×ˢ K ⊆ Icc a b ×ˢ K :=
      prod_mono (Icc_subset_Icc_left hs₁.1.le) Subset.rfl
    have hw_cont : ContinuousOn w (Icc s₁ b ×ˢ K) :=
      (hcont.mono hcyl_sub).sub
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))
    obtain ⟨⟨s_star, x_star⟩, hmem, hmax⟩ :=
      (isCompact_Icc.prod hK).exists_isMaxOn ⟨(s₁, x₀), ⟨le_rfl, hs₁.2.le⟩, hx₀⟩ hw_cont
    have hs_star : s_star ∈ Icc s₁ b := hmem.1
    have hx_star : x_star ∈ K := hmem.2
    have hmax_pt : ∀ s ∈ Icc s₁ b, ∀ y ∈ K,
        D s y - ν * (b - s) ≤ D s_star x_star - ν * (b - s_star) :=
      fun s hs y hy ↦ isMaxOn_iff.mp hmax (s, y) ⟨hs, hy⟩
    have hs₁_le : D s₁ x₀ - ν * (b - s₁) ≤ D s_star x_star - ν * (b - s_star) :=
      hmax_pt s₁ ⟨le_rfl, hs₁.2.le⟩ x₀ hx₀
    refine hs₁_le.trans ?_
    by_contra hgt
    rw [not_le] at hgt
    have hpen_nonneg : 0 ≤ ν * (b - s_star) := mul_nonneg hν.le (sub_nonneg.mpr hs_star.2)
    have hD_gt : ε < D s_star x_star := by linarith
    have hs_lt_b : s_star < b := by
      rcases hs_star.2.eq_or_lt with rfl | hlt
      · linarith [hterm x_star hx_star]
      · exact hlt
    have hs_Ioo : s_star ∈ Ioo a b := ⟨hs₁.1.trans_le hs_star.1, hs_lt_b⟩
    have hx_in_O : x_star ∈ O := by
      by_contra hx_not_O
      exact (hlat s_star ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩ x_star hx_star hx_not_O).not_gt hD_gt
    have hlocmax : IsLocalMax (D s_star) x_star :=
      Filter.eventually_of_mem (hO.mem_nhds hx_in_O) fun y hy ↦ by
        linarith [hmax_pt s_star hs_star y (hOK hy)]
    have hright : IsLocalMaxOn (fun τ ↦ D τ x_star - ν * (b - τ)) (Ici s_star) s_star :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hs_lt_b) fun τ hτ ↦
        hmax_pt τ ⟨hs_star.1.trans hτ.1, hτ.2⟩ x_star hx_star
    obtain ⟨d_s, hd_s, hcd, hpde⟩ := hsub s_star hs_Ioo x_star hx_in_O
    exact false_of_isLocalMax_and_isLocalMaxOn_Ici hν (hVD s_star hs_Ioo x_star hx_in_O hD_gt)
      hlocmax hright hd_s hcd hpde
  intro s hs x hx
  rcases hs.2.eq_or_lt with rfl | hs_lt_b
  · exact hterm x hx
  · rcases hs.1.lt_or_eq with ha_lt_s | hs_eq
    · exact hinterior s ⟨ha_lt_s, hs_lt_b⟩ x hx
    · have hcw : ContinuousWithinAt (fun τ ↦ D τ x) (Ioo s b) s :=
        ((hcont.comp (continuousOn_id.prodMk continuousOn_const)
          fun τ hτ ↦ ⟨hτ, hx⟩) s hs).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
      refine hcw.closure_le ?_ continuousWithinAt_const fun τ hτ ↦
        hinterior τ ⟨hs_eq.trans_lt hτ.1, hτ.2⟩ x hx
      rw [closure_Ioo (hs_eq ▸ hab).ne]
      exact ⟨le_rfl, hs.2⟩

/-- Smoothness of the shifted squared Euclidean norm `y ↦ ‖y - z‖ ^ 2`. -/
private lemma contDiff_norm_sub_sq {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι ↦ ‖y - z‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

/-- Fréchet derivative of the shifted squared Euclidean norm `y ↦ ‖y - z‖ ^ 2`. -/
private lemma hasFDerivAt_norm_sub_sq {ι : Type*} [Fintype ι]
    (z x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ‖y - z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - z)) x := by
  have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := by
    simpa using (hasFDerivAt_id x).sub_const z
  refine (((hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt).comp x hshift).congr_fderiv ?_
  ext v
  simp

/-- Laplacian of the shifted squared Euclidean norm `y ↦ ‖y - z‖ ^ 2`. -/
private lemma laplacian_norm_sub_sq {ι : Type*} [Fintype ι]
    (z x : EuclideanSpace ℝ ι) :
    Δ (fun y : EuclideanSpace ℝ ι ↦ ‖y - z‖ ^ 2) x = 2 * (Fintype.card ι : ℝ) := by
  have hfun : (fun y : EuclideanSpace ℝ ι ↦ ‖y - z‖ ^ 2) =
      fun y : EuclideanSpace ℝ ι ↦ (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 2) (y + (-z)) := by
    funext y
    simp [sub_eq_add_neg]
  have hshift := congrFun
    (TauCeti.laplacian_comp_add_right (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 2) (-z)) x
  rw [hfun, hshift, TauCeti.laplacian_norm_sq, finrank_euclideanSpace]

/-- Smoothness of the radial Gaussian-type profile `y ↦ Real.exp (α * (‖y - z‖ ^ 2 - c))`. -/
private lemma contDiff_exp_mul_norm_sub_sq {ι : Type*} [Fintype ι]
    (α c : ℝ) (z : EuclideanSpace ℝ ι) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι ↦ Real.exp (α * (‖y - z‖ ^ 2 - c))) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_norm_sub_sq z).sub contDiff_const))

/-- Directional derivative of `y ↦ Real.exp (α * (‖y - z‖ ^ 2 - c))`. -/
private lemma fderiv_exp_mul_norm_sub_sq_apply {ι : Type*} [Fintype ι]
    (α c : ℝ) (z x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ Real.exp (α * (‖y - z‖ ^ 2 - c))) x v =
      2 * α * ⟪x - z, v⟫ * Real.exp (α * (‖x - z‖ ^ 2 - c)) := by
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ α * (‖y - z‖ ^ 2 - c))
      (α • ((2 : ℝ) • innerSL ℝ (x - z))) x :=
    ((hasFDerivAt_norm_sub_sq z x).sub_const c).const_mul α
  rw [hinner.exp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Laplacian of `y ↦ Real.exp (α * (‖y - z‖ ^ 2 - c))` on `EuclideanSpace ℝ ι`. -/
private lemma laplacian_exp_mul_norm_sub_sq {ι : Type*} [Fintype ι]
    (α c : ℝ) (z x : EuclideanSpace ℝ ι) :
    Δ (fun y : EuclideanSpace ℝ ι ↦ Real.exp (α * (‖y - z‖ ^ 2 - c))) x =
      (4 * α ^ 2 * ‖x - z‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * α) *
        Real.exp (α * (‖x - z‖ ^ 2 - c)) := by
  let ρ : ℝ → ℝ := fun r ↦ Real.exp (α * (r - c))
  have hρ_cd : ContDiff ℝ 2 ρ :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).of_le
      (by norm_cast)
  have hρ_deriv1 : ∀ r : ℝ, HasDerivAt ρ (α * ρ r) r := fun r ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ α * (s - c)) α r := by
      simpa using ((hasDerivAt_id r).sub_const c).const_mul α
    dsimp only [ρ]
    convert hlin.exp using 1
    ring
  have hρ_d1_eq : deriv ρ = fun r ↦ α * ρ r := funext fun r ↦ (hρ_deriv1 r).deriv
  have hρ_deriv2 : ∀ r : ℝ, deriv (deriv ρ) r = α ^ 2 * ρ r := fun r ↦ by
    rw [hρ_d1_eq]
    have hd := ((hρ_deriv1 r).const_mul α).deriv
    simpa [sq, mul_assoc] using hd
  have hfun : (fun y : EuclideanSpace ℝ ι ↦ Real.exp (α * (‖y - z‖ ^ 2 - c))) =
      fun y : EuclideanSpace ℝ ι ↦ (fun u : EuclideanSpace ℝ ι ↦ ρ (‖u‖ ^ 2)) (y + (-z)) := by
    funext y
    simp [ρ, sub_eq_add_neg]
  have hshift := congrFun
    (TauCeti.laplacian_comp_add_right (fun u : EuclideanSpace ℝ ι ↦ ρ (‖u‖ ^ 2)) (-z)) x
  rw [hfun, hshift, hρ_cd.laplacian_comp_norm_sq, finrank_euclideanSpace, ← sub_eq_add_neg,
    hρ_deriv2, hρ_d1_eq]
  dsimp only [ρ]
  ring

/-- Derivative of `τ ↦ Real.exp (-(a * (t₁ - τ)))`. -/
private lemma hasDerivAt_exp_neg_mul_sub (a t₁ s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-(a * (t₁ - τ))))
      (a * Real.exp (-(a * (t₁ - s)))) s := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ a * τ - a * t₁) a s := by
    simpa using ((hasDerivAt_id s).const_mul a).sub_const (a * t₁)
  have hlin' : HasDerivAt (fun τ : ℝ ↦ -(a * (t₁ - τ))) a s :=
    hlin.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun τ ↦ by ring))
  convert hlin'.exp using 1
  ring

/-- Laplacian of an affine-scaled spatial profile `y ↦ c + k * q y`. -/
private lemma laplacian_const_add_mul {ι : Type*} [Fintype ι]
    (c k : ℝ) {q : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hq : ContDiffAt ℝ 2 q x) :
    Δ (fun y ↦ c + k * q y) x = k * Δ q x := by
  have hkq : ContDiffAt ℝ 2 (k • q) x := hq.const_smul k
  have hfun : (fun y ↦ c + k * q y) = (fun _ ↦ c) + k • q := by
    funext y
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, contDiffAt_const.laplacian_add hkq, laplacian_const,
    Pi.zero_apply, zero_add, laplacian_smul k hq, smul_eq_mul]

/-- Directional derivative of an affine-scaled spatial profile `y ↦ c + k * q y`. -/
private lemma fderiv_const_add_mul_apply {ι : Type*} [Fintype ι]
    (c k : ℝ) {q : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hq : ContDiffAt ℝ 2 q x) (v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ c + k * q y) x v = k * fderiv ℝ q x v := by
  have hqd : DifferentiableAt ℝ q x := hq.differentiableAt (by norm_num)
  have hfun : (fun y ↦ c + k * q y) = (fun _ ↦ c) + k • q := by
    funext y
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, fderiv_add (differentiableAt_const c) (hqd.const_smul k),
    fderiv_const_apply c, fderiv_const_smul hqd k]
  simp only [zero_add, smul_apply, smul_eq_mul]

/-- Pointwise subtraction rule for `Δ (fun y ↦ f y - g y)`. -/
private lemma laplacian_fun_sub_apply {ι : Type*} [Fintype ι]
    {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y - g y) x = Δ f x - Δ g x := by
  have hfun : (fun y ↦ f y - g y) = f - g := rfl
  rw [hfun]
  exact hf.laplacian_sub hg

/-- Pointwise subtraction rule for `fderiv ℝ (fun y ↦ f y - g y)`. -/
private lemma fderiv_fun_sub_apply {ι : Type*} [Fintype ι]
    {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hfun : (fun y ↦ f y - g y) = f - g := rfl
  rw [hfun, fderiv_sub hfd hgd, sub_apply]

end PrivateHelpers

/-! ### 2. Compact-Open Backward Parabolic Comparison Principle -/

section BoundedOpenComparison

/-- **Compact-open backward parabolic comparison principle**: if `U ⊆ ℝ × EuclideanSpace ℝ ι` is
bounded and open, `t < u`, `0 ≤ ε`, and `D : ℝ → EuclideanSpace ℝ ι → ℝ` is continuous on the
compact set `(Icc t u ×ˢ univ) ∩ closure U`, bounded above by `ε` on the terminal slice
`{u} × closure U` and on the complement boundary `closure U \ U` over `[t, u]`, and satisfies
`0 ≤ ∂_s D + (1 / 2) Δ_x D + ⟨b, ∇_x D⟩ - V D` with `0 ≤ V` at every point `(s, x) ∈ U` with
`s ∈ [t, u)`, then `D s x ≤ ε` throughout `([t, u] × univ) ∩ closure U`. -/
theorem le_of_backwardSubsolution_on_boundedOpen {ι : Type*} [Fintype ι]
    {U : Set (ℝ × EuclideanSpace ℝ ι)} (hU : IsBoundedOpenSpaceTime U)
    {t u ε : ℝ} (htu : t < u) (hε : 0 ≤ ε)
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V D : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry D) ((Icc t u ×ˢ Set.univ) ∩ closure U))
    (hterm : ∀ x, (u, x) ∈ closure U → D u x ≤ ε)
    (hlat : ∀ s ∈ Icc t u, ∀ x, (s, x) ∈ closure U \ U → D s x ≤ ε)
    (hV : ∀ s ∈ Ico t u, ∀ x, (s, x) ∈ U → 0 ≤ V s x)
    (hsub : ∀ s ∈ Ico t u, ∀ x, (s, x) ∈ U → ∃ d_s : ℝ, HasDerivAt (fun τ ↦ D τ x) d_s s ∧
      ContDiffAt ℝ 2 (D s) x ∧
      0 ≤ d_s + (1 / 2 : ℝ) * Δ (D s) x + fderiv ℝ (D s) x (b s x) - V s x * D s x) :
    ∀ s ∈ Icc t u, ∀ x, (s, x) ∈ closure U → D s x ≤ ε := by
  intro s₀ hs₀ x₀ hx₀
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hut : 0 < u - t := sub_pos.mpr htu
  set ν : ℝ := δ / (u - t)
  have hν : 0 < ν := div_pos hδ hut
  have hpen_s₀ : ν * (u - s₀) ≤ δ := by
    have hus₀ : u - s₀ ≤ u - t := sub_le_sub_left hs₀.1 u
    calc ν * (u - s₀) ≤ ν * (u - t) := mul_le_mul_of_nonneg_left hus₀ hν.le
      _ = δ := div_mul_cancel₀ δ hut.ne'
  suffices hle : D s₀ x₀ - ν * (u - s₀) ≤ ε by linarith
  set K : Set (ℝ × EuclideanSpace ℝ ι) := (Icc t u ×ˢ Set.univ) ∩ closure U
  have hK_compact : IsCompact K := by
    have hcl_compact : IsCompact (closure U) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hU.isBounded.closure
    exact hcl_compact.of_isClosed_subset
      ((isClosed_Icc.prod isClosed_univ).inter isClosed_closure) inter_subset_right
  set w : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦ Function.uncurry D p - ν * (u - p.1)
  have hw_cont : ContinuousOn w K :=
    hcont.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))
  have hs₀x₀ : (s₀, x₀) ∈ K := ⟨⟨hs₀, mem_univ x₀⟩, hx₀⟩
  obtain ⟨⟨s_star, x_star⟩, hmem, hmax⟩ :=
    hK_compact.exists_isMaxOn ⟨(s₀, x₀), hs₀x₀⟩ hw_cont
  have hs_star : s_star ∈ Icc t u := hmem.1.1
  have hx_star_cl : (s_star, x_star) ∈ closure U := hmem.2
  have hmax_pt : ∀ p ∈ K, w p ≤ w (s_star, x_star) :=
    fun p hp ↦ isMaxOn_iff.mp hmax p hp
  refine (hmax_pt (s₀, x₀) hs₀x₀).trans ?_
  by_contra hgt
  rw [not_le] at hgt
  have hpen_nonneg : 0 ≤ ν * (u - s_star) := mul_nonneg hν.le (sub_nonneg.mpr hs_star.2)
  have hD_gt : ε < D s_star x_star := by
    dsimp only [w, Function.uncurry] at hgt
    linarith
  have hs_lt_u : s_star < u := by
    rcases hs_star.2.eq_or_lt with rfl | hlt
    · have hterm_le := hterm x_star hx_star_cl
      dsimp only [w, Function.uncurry] at hgt
      linarith
    · exact hlt
  have hs_Ico : s_star ∈ Ico t u := ⟨hs_star.1, hs_lt_u⟩
  have hx_in_U : (s_star, x_star) ∈ U := by
    by_contra hx_not_U
    exact (hlat s_star hs_star x_star ⟨hx_star_cl, hx_not_U⟩).not_gt hD_gt
  have hslice_open : IsOpen {y : EuclideanSpace ℝ ι | (s_star, y) ∈ U} :=
    hU.isOpen.preimage (continuous_const.prodMk continuous_id)
  have hlocmax : IsLocalMax (D s_star) x_star :=
    Filter.eventually_of_mem (hslice_open.mem_nhds hx_in_U) fun y hy ↦ by
      have hyK : (s_star, y) ∈ K := ⟨⟨hs_star, mem_univ y⟩, subset_closure hy⟩
      have hwy := hmax_pt (s_star, y) hyK
      dsimp only [w, Function.uncurry] at hwy
      linarith
  have htime_open : IsOpen {τ : ℝ | (τ, x_star) ∈ U} :=
    hU.isOpen.preimage (continuous_id.prodMk continuous_const)
  have htime_nhds : {τ : ℝ | (τ, x_star) ∈ U} ∈ 𝓝[≥] s_star :=
    mem_nhdsWithin_of_mem_nhds (htime_open.mem_nhds hx_in_U)
  have hright : IsLocalMaxOn (fun τ ↦ D τ x_star - ν * (u - τ)) (Ici s_star) s_star := by
    filter_upwards [Ico_mem_nhdsGE hs_lt_u, htime_nhds] with τ hτ_Ico hτ_U
    have hτK : (τ, x_star) ∈ K :=
      ⟨⟨⟨hs_star.1.trans hτ_Ico.1, hτ_Ico.2.le⟩, mem_univ x_star⟩, subset_closure hτ_U⟩
    exact hmax_pt (τ, x_star) hτK
  obtain ⟨d_s, hd_s, hcd, hpde⟩ := hsub s_star hs_Ico x_star hx_in_U
  have hVD : 0 ≤ V s_star x_star * D s_star x_star :=
    mul_nonneg (hV s_star hs_Ico x_star hx_in_U) (hε.trans hD_gt.le)
  exact false_of_isLocalMax_and_isLocalMaxOn_Ici hν hVD hlocmax hright hd_s hcd hpde

/-- Zero-potential specialization of `le_of_backwardSubsolution_on_boundedOpen` (valid for any
real threshold `ε : ℝ`, without requiring `0 ≤ ε`). -/
theorem le_of_backwardSubsolution_zero_pot_on_boundedOpen {ι : Type*} [Fintype ι]
    {U : Set (ℝ × EuclideanSpace ℝ ι)} (hU : IsBoundedOpenSpaceTime U)
    {t u ε : ℝ} (htu : t < u)
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {D : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry D) ((Icc t u ×ˢ Set.univ) ∩ closure U))
    (hterm : ∀ x, (u, x) ∈ closure U → D u x ≤ ε)
    (hlat : ∀ s ∈ Icc t u, ∀ x, (s, x) ∈ closure U \ U → D s x ≤ ε)
    (hsub : ∀ s ∈ Ico t u, ∀ x, (s, x) ∈ U → ∃ d_s : ℝ, HasDerivAt (fun τ ↦ D τ x) d_s s ∧
      ContDiffAt ℝ 2 (D s) x ∧
      0 ≤ d_s + (1 / 2 : ℝ) * Δ (D s) x + fderiv ℝ (D s) x (b s x)) :
    ∀ s ∈ Icc t u, ∀ x, (s, x) ∈ closure U → D s x ≤ ε := by
  intro s hs x hx
  have hshift := le_of_backwardSubsolution_on_boundedOpen (V := 0)
    (D := fun τ y ↦ D τ y - ε) (ε := 0) hU htu le_rfl
    (hcont.sub continuousOn_const)
    (fun y hy ↦ sub_nonpos.mpr (hterm y hy))
    (fun τ hτ y hy ↦ sub_nonpos.mpr (hlat τ hτ y hy))
    (fun _ _ _ _ ↦ le_rfl)
    (fun τ hτ y hy ↦ by
      obtain ⟨d_s, hd_s, hcd, hpde⟩ := hsub τ hτ y hy
      refine ⟨d_s, hd_s.sub_const ε, hcd.sub contDiffAt_const, ?_⟩
      rw [laplacian_fun_sub_apply hcd contDiffAt_const,
        fderiv_fun_sub_apply hcd contDiffAt_const (b τ y),
        laplacian_const, fderiv_const_apply]
      simp only [Pi.zero_apply, zero_apply, sub_zero, zero_mul]
      exact hpde)
    s hs x hx
  exact sub_nonpos.mp hshift

end BoundedOpenComparison

/-! ### 3. Exponential Killing Barrier Under Large Potential -/

section KillingBarrier

/-- Spatial Gaussian exponent
`min (√(μ_pot / (4 * δ ^ 2))) (μ_pot / (2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1)))`
balancing second-order diffusion, first-order drift `‖b‖ ≤ M`, and zeroth-order killing
`V ≥ μ_pot` on `closedBall x₀ δ`. -/
def killingSpatialExp (ι : Type*) [Fintype ι] (M δ μ_pot : ℝ) : ℝ :=
  min (Real.sqrt (μ_pot / (4 * δ ^ 2)))
    (μ_pot / (2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1)))

/-- Definitional unfolding of `killingSpatialExp`. -/
theorem killingSpatialExp_def (ι : Type*) [Fintype ι] (M δ μ_pot : ℝ) :
    killingSpatialExp ι M δ μ_pot =
      min (Real.sqrt (μ_pot / (4 * δ ^ 2)))
        (μ_pot / (2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1))) := rfl

/-- At zero potential `μ_pot = 0`, `killingSpatialExp` vanishes. -/
@[simp]
theorem killingSpatialExp_zero_pot (ι : Type*) [Fintype ι] (M δ : ℝ) :
    killingSpatialExp ι M δ 0 = 0 := by simp [killingSpatialExp]

/-- Strict positivity of `killingSpatialExp` whenever `0 ≤ M`, `0 < δ`, and `0 < μ_pot`. -/
theorem killingSpatialExp_pos {ι : Type*} [Fintype ι] {M δ μ_pot : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hμ : 0 < μ_pot) :
    0 < killingSpatialExp ι M δ μ_pot := by
  rw [killingSpatialExp_def, lt_min_iff]
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
  have hden : 0 < 2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1) := by positivity
  exact div_pos hμ hden

/-- Explicit upper bound `K₀ * (exp (-μ_pot * τ) + exp (-killingSpatialExp ι M δ μ_pot * δ ^ 2))`
at the cylinder center `(t₀, x₀)` (with `τ = t₁ - t₀`) under killing potential `V ≥ μ_pot`. -/
def killingBarrierBound (ι : Type*) [Fintype ι] (M K₀ δ τ μ_pot : ℝ) : ℝ :=
  K₀ * (Real.exp (-(μ_pot * τ)) + Real.exp (-(killingSpatialExp ι M δ μ_pot * δ ^ 2)))

/-- Definitional unfolding of `killingBarrierBound`. -/
theorem killingBarrierBound_def (ι : Type*) [Fintype ι] (M K₀ δ τ μ_pot : ℝ) :
    killingBarrierBound ι M K₀ δ τ μ_pot =
      K₀ * (Real.exp (-(μ_pot * τ)) + Real.exp (-(killingSpatialExp ι M δ μ_pot * δ ^ 2))) := rfl

/-- At zero amplitude `K₀ = 0`, `killingBarrierBound` vanishes identically. -/
@[simp]
theorem killingBarrierBound_zero (ι : Type*) [Fintype ι] (M δ τ μ_pot : ℝ) :
    killingBarrierBound ι M 0 δ τ μ_pot = 0 := by simp [killingBarrierBound]

/-- Nonnegativity of `killingBarrierBound` for `0 ≤ K₀`. -/
theorem killingBarrierBound_nonneg {ι : Type*} [Fintype ι] {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (M δ τ μ_pot : ℝ) :
    0 ≤ killingBarrierBound ι M K₀ δ τ μ_pot := by
  rw [killingBarrierBound_def]
  positivity

/-- Monotonicity of `killingBarrierBound` in the boundary amplitude `K₀`. -/
theorem killingBarrierBound_mono_height {ι : Type*} [Fintype ι]
    (M : ℝ) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (δ τ μ_pot : ℝ) :
    killingBarrierBound ι M K₁ δ τ μ_pot ≤ killingBarrierBound ι M K₂ δ τ μ_pot := by
  rw [killingBarrierBound_def, killingBarrierBound_def]
  exact mul_le_mul_of_nonneg_right hK (by positivity)

/-- Antitonicity of `killingBarrierBound` in the time horizon `τ = t₁ - t₀` when `0 ≤ K₀` and
`0 ≤ μ_pot`. -/
theorem killingBarrierBound_antitone_time {ι : Type*} [Fintype ι]
    (M : ℝ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (δ : ℝ) {μ_pot : ℝ} (hμ : 0 ≤ μ_pot)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    killingBarrierBound ι M K₀ δ τ₂ μ_pot ≤ killingBarrierBound ι M K₀ δ τ₁ μ_pot := by
  rw [killingBarrierBound_def, killingBarrierBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hK₀
  have hexp : Real.exp (-(μ_pot * τ₂)) ≤ Real.exp (-(μ_pot * τ₁)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hτ hμ))
  linarith

/-- As the penalization index `m : ℕ` tends to `∞`, `killingBarrierBound ι M K₀ δ τ_min (m * c₀)`
converges to `0` for every fixed `M ≥ 0`, `K₀ : ℝ`, `δ > 0`, `τ_min > 0`, and `c₀ > 0`. -/
theorem tendsto_killingBarrierBound_atTop {ι : Type*} [Fintype ι]
    {M : ℝ} (hM : 0 ≤ M) (K₀ : ℝ) {δ τ_min c₀ : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ_min) (hc₀ : 0 < c₀) :
    Tendsto (fun m : ℕ ↦ killingBarrierBound ι M K₀ δ τ_min ((m : ℝ) * c₀)) atTop (𝓝 0) := by
  have hμ_top : Tendsto (fun m : ℕ ↦ (m : ℝ) * c₀) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc₀
  have hterm1 : Tendsto (fun m : ℕ ↦ Real.exp (-(((m : ℝ) * c₀) * τ_min))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hμ_top.atTop_mul_const hτ))
  have hc1_pos : 0 < (4 * δ ^ 2)⁻¹ := by positivity
  have hc2_pos : 0 < (2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1))⁻¹ := by positivity
  have hbranch1 : Tendsto (fun m : ℕ ↦ Real.sqrt (((m : ℝ) * c₀) / (4 * δ ^ 2))) atTop atTop := by
    have hdiv : Tendsto (fun m : ℕ ↦ ((m : ℝ) * c₀) * (4 * δ ^ 2)⁻¹) atTop atTop :=
      hμ_top.atTop_mul_const hc1_pos
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have hcomp := hsqrt_top.comp hdiv
    exact hcomp.congr fun m ↦ by simp [div_eq_mul_inv]
  have hbranch2 : Tendsto
      (fun m : ℕ ↦ ((m : ℝ) * c₀) / (2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1)))
      atTop atTop := by
    simpa [div_eq_mul_inv] using hμ_top.atTop_mul_const hc2_pos
  have hγ_top : Tendsto (fun m : ℕ ↦ killingSpatialExp ι M δ ((m : ℝ) * c₀)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.tendsto_atTop.mp hbranch1 b,
      Filter.tendsto_atTop.mp hbranch2 b] with m hm1 hm2
    exact le_min hm1 hm2
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hterm2 : Tendsto
      (fun m : ℕ ↦ Real.exp (-(killingSpatialExp ι M δ ((m : ℝ) * c₀) * δ ^ 2)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hγ_top.atTop_mul_const hδ2))
  have hsum : Tendsto (fun m : ℕ ↦
      K₀ * (Real.exp (-(((m : ℝ) * c₀) * τ_min)) +
        Real.exp (-(killingSpatialExp ι M δ ((m : ℝ) * c₀) * δ ^ 2))))
      atTop (𝓝 (K₀ * (0 + 0))) :=
    (hterm1.add hterm2).const_mul K₀
  simpa [killingBarrierBound_def] using hsum

/-- **Exponential killing barrier estimate**: if `v` is continuous and bounded above by `K₀ ≥ 0` on
`[t₀, t₁] × closedBall x₀ δ` (`t₀ < t₁`, `0 < δ`) and satisfies
`0 ≤ ∂_s v + (1 / 2) Δ_x v + ⟨b, ∇_x v⟩ - V v` on `(t₀, t₁) × ball x₀ δ` with `‖b‖ ≤ M` and
`V ≥ μ_pot > 0`, then `v t₀ x₀ ≤ killingBarrierBound ι M K₀ δ (t₁ - t₀) μ_pot`. -/
theorem le_killing_barrier_of_pot_ge {ι : Type*} [Fintype ι]
    {t₀ t₁ δ K₀ M μ_pot : ℝ} (ht : t₀ < t₁) (hδ : 0 < δ)
    (hK₀ : 0 ≤ K₀) (hM : 0 ≤ M) (hμ : 0 < μ_pot)
    {x₀ : EuclideanSpace ℝ ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Icc t₀ t₁ ×ˢ Metric.closedBall x₀ δ))
    (hbound : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Metric.closedBall x₀ δ, v s x ≤ K₀)
    (hb : ∀ s ∈ Ioo t₀ t₁, ∀ x ∈ Metric.ball x₀ δ, ‖b s x‖ ≤ M)
    (hV : ∀ s ∈ Ioo t₀ t₁, ∀ x ∈ Metric.ball x₀ δ, μ_pot ≤ V s x)
    (hsub : ∀ s ∈ Ioo t₀ t₁, ∀ x ∈ Metric.ball x₀ δ, ∃ v_s : ℝ,
      HasDerivAt (fun τ ↦ v τ x) v_s s ∧ ContDiffAt ℝ 2 (v s) x ∧
      0 ≤ v_s + (1 / 2 : ℝ) * Δ (v s) x + fderiv ℝ (v s) x (b s x) - V s x * v s x) :
    v t₀ x₀ ≤ killingBarrierBound ι M K₀ δ (t₁ - t₀) μ_pot := by
  set γ : ℝ := killingSpatialExp ι M δ μ_pot
  have hγ_pos : 0 < γ := killingSpatialExp_pos hM hδ hμ
  let g₁ : ℝ → ℝ := fun s ↦ K₀ * Real.exp (-(μ_pot * (t₁ - s)))
  let g₂ : EuclideanSpace ℝ ι → ℝ := fun x ↦ K₀ * Real.exp (γ * (‖x - x₀‖ ^ 2 - δ ^ 2))
  let Ψ : ℝ → EuclideanSpace ℝ ι → ℝ := fun s x ↦ g₁ s + g₂ x
  have hg₁_nonneg : ∀ s, 0 ≤ g₁ s := fun _ ↦ mul_nonneg hK₀ (Real.exp_pos _).le
  have hg₂_nonneg : ∀ x, 0 ≤ g₂ x := fun _ ↦ mul_nonneg hK₀ (Real.exp_pos _).le
  have hΨ_cont : Continuous (Function.uncurry Ψ) := by
    have hg₁_c : Continuous g₁ :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    have hg₂_c : Continuous g₂ :=
      continuous_const.mul (contDiff_exp_mul_norm_sub_sq γ (δ ^ 2) x₀).continuous
    exact (hg₁_c.comp continuous_fst).add (hg₂_c.comp continuous_snd)
  have hγ_quad : 2 * γ ^ 2 * δ ^ 2 ≤ μ_pot / 2 := by
    have hγ_le_sqrt : γ ≤ Real.sqrt (μ_pot / (4 * δ ^ 2)) := min_le_left _ _
    have hγ_sq : γ ^ 2 ≤ μ_pot / (4 * δ ^ 2) := by
      calc γ ^ 2 ≤ (Real.sqrt (μ_pot / (4 * δ ^ 2))) ^ 2 :=
            pow_le_pow_left₀ hγ_pos.le hγ_le_sqrt 2
        _ = μ_pot / (4 * δ ^ 2) := Real.sq_sqrt (by positivity)
    have hδ2_pos : (0 : ℝ) < 2 * δ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hγ_sq hδ2_pos.le
    have hsimp : 2 * δ ^ 2 * (μ_pot / (4 * δ ^ 2)) = μ_pot / 2 := by
      have hne : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
      field_simp [hne]
      ring
    linarith
  have hγ_lin : ((Fintype.card ι : ℝ) + 2 * M * δ) * γ ≤ μ_pot / 2 := by
    have hden_pos : 0 < 2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1) := by positivity
    have hγ_le_lin : γ ≤ μ_pot / (2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1)) := min_le_right _ _
    calc ((Fintype.card ι : ℝ) + 2 * M * δ) * γ
        ≤ ((Fintype.card ι : ℝ) + 2 * M * δ + 1) * γ := by nlinarith [hγ_pos]
      _ ≤ ((Fintype.card ι : ℝ) + 2 * M * δ + 1) *
            (μ_pot / (2 * ((Fintype.card ι : ℝ) + 2 * M * δ + 1))) :=
          mul_le_mul_of_nonneg_left hγ_le_lin (by positivity)
      _ = μ_pot / 2 := by
          have hne : (Fintype.card ι : ℝ) + 2 * M * δ + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hcomp := le_of_backwardSubsolution_on_compact_cylinder
    (K := Metric.closedBall x₀ δ) (O := Metric.ball x₀ δ)
    (isCompact_closedBall x₀ δ) isOpen_ball Metric.ball_subset_closedBall
    (ε := 0) ht
    (drift := b) (V := V) (D := fun s x ↦ v s x - Ψ s x)
    (fun s hs x hx hpos ↦ mul_nonneg (hμ.le.trans (hV s hs x hx)) hpos.le)
    (hcont.sub hΨ_cont.continuousOn)
    (fun x hx ↦ by
      have hv_le := hbound t₁ ⟨ht.le, le_rfl⟩ x hx
      have hg₁_t₁ : g₁ t₁ = K₀ := by simp [g₁]
      dsimp only [Ψ]
      linarith [hg₂_nonneg x])
    (fun s hs x hx_cl hx_not_ball ↦ by
      have hdist_eq : ‖x - x₀‖ = δ := by
        rw [← dist_eq_norm]
        exact le_antisymm (Metric.mem_closedBall.mp hx_cl)
          (not_lt.mp fun hlt ↦ hx_not_ball (Metric.mem_ball.mpr hlt))
      have hv_le := hbound s hs x hx_cl
      have hg₂_bdry : g₂ x = K₀ := by simp [g₂, hdist_eq]
      dsimp only [Ψ]
      linarith [hg₁_nonneg s])
    (fun s hs x hx ↦ ?_)
    t₀ ⟨le_rfl, ht.le⟩ x₀ (Metric.mem_closedBall_self hδ.le)
  · have hΨ0 : Ψ t₀ x₀ = killingBarrierBound ι M K₀ δ (t₁ - t₀) μ_pot := by
      simp only [Ψ, g₁, g₂, killingBarrierBound_def, γ, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, mul_neg]
      ring
    linarith
  · obtain ⟨v_s, hv_s, hv_cd, hv_pde⟩ := hsub s hs x hx
    have hg₁_deriv : HasDerivAt g₁ (μ_pot * g₁ s) s := by
      have hexp := (hasDerivAt_exp_neg_mul_sub μ_pot t₁ s).const_mul K₀
      dsimp only [g₁]
      convert hexp using 1
      ring
    have hΨ_deriv : HasDerivAt (fun τ ↦ Ψ τ x) (μ_pot * g₁ s) s := by
      simpa [Ψ] using hg₁_deriv.add_const (g₂ x)
    let q : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp (γ * (‖y - x₀‖ ^ 2 - δ ^ 2))
    have hq_cd : ContDiffAt ℝ 2 q x :=
      ((contDiff_exp_mul_norm_sub_sq γ (δ ^ 2) x₀).of_le (by norm_cast)).contDiffAt
    have hΨ_cd : ContDiffAt ℝ 2 (Ψ s) x :=
      contDiffAt_const.add (hq_cd.const_smul K₀)
    have hΨ_lap : Δ (Ψ s) x =
        K₀ * ((4 * γ ^ 2 * ‖x - x₀‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * γ) * q x) := by
      change Δ (fun y ↦ g₁ s + K₀ * q y) x = _
      rw [laplacian_const_add_mul (g₁ s) K₀ hq_cd,
        laplacian_exp_mul_norm_sub_sq γ (δ ^ 2) x₀ x]
    have hΨ_fderiv : fderiv ℝ (Ψ s) x (b s x) =
        K₀ * (2 * γ * ⟪x - x₀, b s x⟫ * q x) := by
      change fderiv ℝ (fun y ↦ g₁ s + K₀ * q y) x (b s x) = _
      rw [fderiv_const_add_mul_apply (g₁ s) K₀ hq_cd (b s x),
        fderiv_exp_mul_norm_sub_sq_apply γ (δ ^ 2) x₀ x (b s x)]
    have hnorm_lt : ‖x - x₀‖ ≤ δ := (Metric.mem_ball.mp hx).le
    have hinner_le : ⟪x - x₀, b s x⟫ ≤ M * δ := by
      calc ⟪x - x₀, b s x⟫ ≤ ‖x - x₀‖ * ‖b s x‖ := real_inner_le_norm _ _
        _ ≤ δ * M := mul_le_mul hnorm_lt (hb s hs x hx) (norm_nonneg _) hδ.le
        _ = M * δ := mul_comm _ _
    have hnorm_sq_le : ‖x - x₀‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_lt 2
    have hq_pos : 0 < q x := Real.exp_pos _
    have hΨ_super :
        μ_pot * g₁ s + (1 / 2 : ℝ) * Δ (Ψ s) x + fderiv ℝ (Ψ s) x (b s x) - V s x * Ψ s x ≤ 0 := by
      have hV_g₁ : (μ_pot - V s x) * g₁ s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hV s hs x hx)) (hg₁_nonneg s)
      have hV_g₂ : -V s x * g₂ x ≤ -μ_pot * g₂ x := by
        nlinarith [hV s hs x hx, hg₂_nonneg x]
      have hg₂_op :
          (1 / 2 : ℝ) * Δ (Ψ s) x + fderiv ℝ (Ψ s) x (b s x) - μ_pot * g₂ x ≤ 0 := by
        rw [hΨ_lap, hΨ_fderiv]
        have hg₂_val : g₂ x = K₀ * q x := rfl
        rw [hg₂_val]
        have hK₀q : 0 ≤ K₀ * q x := mul_nonneg hK₀ hq_pos.le
        have hbrack : 2 * γ ^ 2 * ‖x - x₀‖ ^ 2 + (Fintype.card ι : ℝ) * γ +
            2 * γ * ⟪x - x₀, b s x⟫ - μ_pot ≤ 0 := by
          have h1 : 2 * γ ^ 2 * ‖x - x₀‖ ^ 2 ≤ 2 * γ ^ 2 * δ ^ 2 := by
            nlinarith [sq_nonneg γ]
          have h2 : 2 * γ * ⟪x - x₀, b s x⟫ ≤ 2 * M * δ * γ := by
            nlinarith [hγ_pos]
          linarith [hγ_quad, hγ_lin]
        have hrew : (1 / 2 : ℝ) *
              (K₀ * ((4 * γ ^ 2 * ‖x - x₀‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * γ) * q x)) +
            K₀ * (2 * γ * ⟪x - x₀, b s x⟫ * q x) - μ_pot * (K₀ * q x) =
            (K₀ * q x) * (2 * γ ^ 2 * ‖x - x₀‖ ^ 2 + (Fintype.card ι : ℝ) * γ +
              2 * γ * ⟪x - x₀, b s x⟫ - μ_pot) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos hK₀q hbrack
      dsimp only [Ψ]
      linarith
    refine ⟨v_s - μ_pot * g₁ s, hv_s.sub hΨ_deriv, hv_cd.sub hΨ_cd, ?_⟩
    rw [laplacian_fun_sub_apply hv_cd hΨ_cd, fderiv_fun_sub_apply hv_cd hΨ_cd (b s x)]
    linarith

end KillingBarrier

/-! ### 4. Thin-Annulus Exterior-Cylinder Lateral Boundary Barrier -/

section ThinAnnulusBarrier

/-- Closed thin spherical annulus `{w : E | r ≤ dist w z ∧ dist w z ≤ √(r ^ 2 + ρ ^ 2)}` around
center `z`. -/
def thinAnnulusSet {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) (r ρ : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {w : EuclideanSpace ℝ ι | r ≤ dist w z ∧ dist w z ≤ Real.sqrt (r ^ 2 + ρ ^ 2)}

/-- Definitional unfolding of `thinAnnulusSet`. -/
theorem thinAnnulusSet_def {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) (r ρ : ℝ) :
    thinAnnulusSet z r ρ =
      {w : EuclideanSpace ℝ ι | r ≤ dist w z ∧ dist w z ≤ Real.sqrt (r ^ 2 + ρ ^ 2)} := rfl

/-- Membership characterization for `thinAnnulusSet`. -/
@[simp]
theorem mem_thinAnnulusSet {ι : Type*} [Fintype ι]
    {z w : EuclideanSpace ℝ ι} {r ρ : ℝ} :
    w ∈ thinAnnulusSet z r ρ ↔ r ≤ dist w z ∧ dist w z ≤ Real.sqrt (r ^ 2 + ρ ^ 2) := Iff.rfl

/-- `thinAnnulusSet z r ρ` is compact in finite-dimensional `EuclideanSpace ℝ ι`. -/
theorem isCompact_thinAnnulusSet {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) (r ρ : ℝ) :
    IsCompact (thinAnnulusSet z r ρ) := by
  have hclosed : IsClosed (thinAnnulusSet z r ρ) :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hsub : thinAnnulusSet z r ρ ⊆ Metric.closedBall z (Real.sqrt (r ^ 2 + ρ ^ 2)) :=
    fun _ hw ↦ Metric.mem_closedBall.mpr hw.2
  exact (isCompact_closedBall z (Real.sqrt (r ^ 2 + ρ ^ 2))).of_isClosed_subset hclosed hsub

/-- Open thin spherical annulus `{w : E | r < dist w z ∧ dist w z < √(r ^ 2 + ρ ^ 2)}` around
center `z`. -/
def thinAnnulusOpen {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) (r ρ : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {w : EuclideanSpace ℝ ι | r < dist w z ∧ dist w z < Real.sqrt (r ^ 2 + ρ ^ 2)}

/-- Definitional unfolding of `thinAnnulusOpen`. -/
theorem thinAnnulusOpen_def {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) (r ρ : ℝ) :
    thinAnnulusOpen z r ρ =
      {w : EuclideanSpace ℝ ι | r < dist w z ∧ dist w z < Real.sqrt (r ^ 2 + ρ ^ 2)} := rfl

/-- Membership characterization for `thinAnnulusOpen`. -/
@[simp]
theorem mem_thinAnnulusOpen {ι : Type*} [Fintype ι]
    {z w : EuclideanSpace ℝ ι} {r ρ : ℝ} :
    w ∈ thinAnnulusOpen z r ρ ↔ r < dist w z ∧ dist w z < Real.sqrt (r ^ 2 + ρ ^ 2) := Iff.rfl

/-- `thinAnnulusOpen z r ρ` is open in `EuclideanSpace ℝ ι`. -/
theorem isOpen_thinAnnulusOpen {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι) (r ρ : ℝ) :
    IsOpen (thinAnnulusOpen z r ρ) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

/-- Maximum admissible annulus thickness parameter
`r / √((Fintype.card ι : ℝ) + 4 * M * r + 1)` ensuring negative radial elliptic drift-diffusion on
`thinAnnulusOpen z r ρ`. -/
def thinAnnulusRadiusMax (ι : Type*) [Fintype ι] (M r : ℝ) : ℝ :=
  r / Real.sqrt ((Fintype.card ι : ℝ) + 4 * M * r + 1)

/-- Definitional unfolding of `thinAnnulusRadiusMax`. -/
theorem thinAnnulusRadiusMax_def (ι : Type*) [Fintype ι] (M r : ℝ) :
    thinAnnulusRadiusMax ι M r =
      r / Real.sqrt ((Fintype.card ι : ℝ) + 4 * M * r + 1) := rfl

/-- At zero inner radius `r = 0`, `thinAnnulusRadiusMax` vanishes. -/
@[simp]
theorem thinAnnulusRadiusMax_zero_radius (ι : Type*) [Fintype ι] (M : ℝ) :
    thinAnnulusRadiusMax ι M 0 = 0 := by simp [thinAnnulusRadiusMax]

/-- Strict positivity of `thinAnnulusRadiusMax ι M r` whenever `0 ≤ M` and `0 < r`. -/
theorem thinAnnulusRadiusMax_pos {ι : Type*} [Fintype ι] {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) :
    0 < thinAnnulusRadiusMax ι M r := by
  rw [thinAnnulusRadiusMax_def]
  exact div_pos hr (Real.sqrt_pos.mpr (by positivity))

/-- `thinAnnulusRadiusMax ι M r ≤ r` whenever `0 ≤ M` and `0 ≤ r`. -/
theorem thinAnnulusRadiusMax_le {ι : Type*} [Fintype ι] {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) :
    thinAnnulusRadiusMax ι M r ≤ r := by
  rw [thinAnnulusRadiusMax_def]
  refine div_le_self hr ?_
  have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 4 * M * r + 1 := by
    have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    have hMr : 0 ≤ 4 * M * r := by positivity
    linarith
  simpa using Real.sqrt_le_sqrt h1

/-- Quartic temporal decay rate `(exp (-1) / (1 - exp (-1))) * r ^ 2 / ρ ^ 4` of the thin-annulus
supersolution. -/
def thinAnnulusDecayRate (r ρ : ℝ) : ℝ :=
  (Real.exp (-1) / (1 - Real.exp (-1))) * r ^ 2 / ρ ^ 4

/-- Definitional unfolding of `thinAnnulusDecayRate`. -/
theorem thinAnnulusDecayRate_def (r ρ : ℝ) :
    thinAnnulusDecayRate r ρ =
      (Real.exp (-1) / (1 - Real.exp (-1))) * r ^ 2 / ρ ^ 4 := rfl

/-- Strict positivity of `thinAnnulusDecayRate r ρ` whenever `0 < r` and `0 < ρ`. -/
theorem thinAnnulusDecayRate_pos {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    0 < thinAnnulusDecayRate r ρ := by
  rw [thinAnnulusDecayRate_def]
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsub_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt
  exact div_pos (mul_pos (div_pos (Real.exp_pos _) hsub_pos) (sq_pos_of_pos hr)) (pow_pos hρ 4)

/-- Smooth thin-annulus supersolution
`K_max * ((1 - exp (-(ρ ^ (-2 : ℤ)) * (‖w - z‖ ^ 2 - r ^ 2))) / (1 - exp (-1)) +`
`exp (-γ_ρ * (t₁ - s)))` on `[t_start, t₁] × thinAnnulusSet z r ρ`. -/
def thinAnnulusBarrier {ι : Type*} [Fintype ι]
    (K_max t₁ r ρ : ℝ) (z : EuclideanSpace ℝ ι) (s : ℝ) (w : EuclideanSpace ℝ ι) : ℝ :=
  K_max * ((1 - Real.exp (-(ρ ^ (-2 : ℤ)) * (‖w - z‖ ^ 2 - r ^ 2))) / (1 - Real.exp (-1)) +
    Real.exp (-thinAnnulusDecayRate r ρ * (t₁ - s)))

/-- Definitional unfolding of `thinAnnulusBarrier`. -/
theorem thinAnnulusBarrier_def {ι : Type*} [Fintype ι]
    (K_max t₁ r ρ : ℝ) (z : EuclideanSpace ℝ ι) (s : ℝ) (w : EuclideanSpace ℝ ι) :
    thinAnnulusBarrier K_max t₁ r ρ z s w =
      K_max * ((1 - Real.exp (-(ρ ^ (-2 : ℤ)) * (‖w - z‖ ^ 2 - r ^ 2))) / (1 - Real.exp (-1)) +
        Real.exp (-thinAnnulusDecayRate r ρ * (t₁ - s))) := rfl

/-- At zero amplitude `K_max = 0`, `thinAnnulusBarrier` vanishes identically. -/
@[simp]
theorem thinAnnulusBarrier_zero_height {ι : Type*} [Fintype ι]
    (t₁ r ρ : ℝ) (z : EuclideanSpace ℝ ι) (s : ℝ) (w : EuclideanSpace ℝ ι) :
    thinAnnulusBarrier 0 t₁ r ρ z s w = 0 := by simp [thinAnnulusBarrier]

/-- Nonnegativity of `thinAnnulusBarrier` throughout `thinAnnulusSet z r ρ` when `0 ≤ K_max` and
`0 ≤ r`. -/
theorem thinAnnulusBarrier_nonneg {ι : Type*} [Fintype ι]
    {K_max r : ℝ} (hK : 0 ≤ K_max) (hr : 0 ≤ r) (t₁ ρ : ℝ)
    {z w : EuclideanSpace ℝ ι} (hw : w ∈ thinAnnulusSet z r ρ) (s : ℝ) :
    0 ≤ thinAnnulusBarrier K_max t₁ r ρ z s w := by
  rw [thinAnnulusBarrier_def]
  refine mul_nonneg hK ?_
  have hr_norm : r ≤ ‖w - z‖ := by simpa [dist_eq_norm] using hw.1
  have hsq_nonneg : 0 ≤ ‖w - z‖ ^ 2 - r ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hr hr_norm 2)
  have hzpow_nonneg : 0 ≤ ρ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two]
    exact inv_nonneg.mpr (mul_self_nonneg ρ)
  have hexp_le_one : Real.exp (-(ρ ^ (-2 : ℤ)) * (‖w - z‖ ^ 2 - r ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hden_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hdiv_nonneg :
      0 ≤ (1 - Real.exp (-(ρ ^ (-2 : ℤ)) * (‖w - z‖ ^ 2 - r ^ 2))) / (1 - Real.exp (-1)) :=
    div_nonneg (sub_nonneg.mpr hexp_le_one) hden_pos.le
  have hexp_t : 0 ≤ Real.exp (-thinAnnulusDecayRate r ρ * (t₁ - s)) := (Real.exp_pos _).le
  linarith

/-- **Thin-annulus backward parabolic comparison**: if `t_start < t₁`, `0 < r`,
`0 < ρ ≤ thinAnnulusRadiusMax ι M r`, `0 ≤ M`, `0 ≤ K_max`, `0 ≤ η`, and `v` is continuous and
bounded above by `K_max` on `Icc t_start t₁ ×ˢ thinAnnulusSet z r ρ`, satisfies `v s w ≤ η` on the
inner sphere `dist w z = r`, and satisfies `0 ≤ ∂_s v + (1 / 2) Δ_w v + ⟨b, ∇_w v⟩` with
`‖b‖ ≤ M` on `Ioo t_start t₁ ×ˢ thinAnnulusOpen z r ρ`, then
`v s w ≤ η + thinAnnulusBarrier K_max t₁ r ρ z s w` throughout
`Icc t_start t₁ ×ˢ thinAnnulusSet z r ρ`. -/
theorem le_thin_annulus_barrier {ι : Type*} [Fintype ι]
    {t_start t₁ r ρ M K_max η : ℝ} (ht : t_start < t₁) (hr : 0 < r)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ thinAnnulusRadiusMax ι M r)
    (hM : 0 ≤ M) (hK : 0 ≤ K_max) (hη : 0 ≤ η)
    {z : EuclideanSpace ℝ ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Icc t_start t₁ ×ˢ thinAnnulusSet z r ρ))
    (hbound : ∀ s ∈ Icc t_start t₁, ∀ w ∈ thinAnnulusSet z r ρ, v s w ≤ K_max)
    (hinner : ∀ s ∈ Icc t_start t₁, ∀ w : EuclideanSpace ℝ ι, dist w z = r → v s w ≤ η)
    (hb : ∀ s ∈ Ioo t_start t₁, ∀ w ∈ thinAnnulusOpen z r ρ, ‖b s w‖ ≤ M)
    (hsub : ∀ s ∈ Ioo t_start t₁, ∀ w ∈ thinAnnulusOpen z r ρ, ∃ v_s : ℝ,
      HasDerivAt (fun τ ↦ v τ w) v_s s ∧ ContDiffAt ℝ 2 (v s) w ∧
      0 ≤ v_s + (1 / 2 : ℝ) * Δ (v s) w + fderiv ℝ (v s) w (b s w)) :
    ∀ s ∈ Icc t_start t₁, ∀ w ∈ thinAnnulusSet z r ρ,
      v s w ≤ η + thinAnnulusBarrier K_max t₁ r ρ z s w := by
  have hden_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set c_e : ℝ := (1 - Real.exp (-1))⁻¹
  have hc_e_pos : 0 < c_e := inv_pos.mpr hden_pos
  set α : ℝ := -(ρ ^ (-2 : ℤ))
  have hα_eq : α = -(ρ ^ 2)⁻¹ := by simp [α, zpow_neg]
  set γ_ρ : ℝ := thinAnnulusDecayRate r ρ
  have hγ_ρ_pos : 0 < γ_ρ := thinAnnulusDecayRate_pos hr hρ_pos
  let q : EuclideanSpace ℝ ι → ℝ := fun w ↦ Real.exp (α * (‖w - z‖ ^ 2 - r ^ 2))
  let B : ℝ → EuclideanSpace ℝ ι → ℝ := fun s w ↦ η + thinAnnulusBarrier K_max t₁ r ρ z s w
  have hB_cont : Continuous (Function.uncurry B) := by
    have hq_c : Continuous q := (contDiff_exp_mul_norm_sub_sq α (r ^ 2) z).continuous
    have hspat_c : Continuous (fun w : EuclideanSpace ℝ ι ↦ (1 - q w) / (1 - Real.exp (-1))) :=
      (continuous_const.sub hq_c).div_const _
    have htemp_c : Continuous (fun s : ℝ ↦ Real.exp (-γ_ρ * (t₁ - s))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    exact continuous_const.add (continuous_const.mul
      ((hspat_c.comp continuous_snd).add (htemp_c.comp continuous_fst)))
  have hρ_le_r : ρ ≤ r := hρ_le.trans (thinAnnulusRadiusMax_le hM hr.le)
  have hρ_drift_sq : ((Fintype.card ι : ℝ) + 4 * M * r) * ρ ^ 2 ≤ r ^ 2 := by
    have hrad_pos : 0 < (Fintype.card ι : ℝ) + 4 * M * r + 1 := by positivity
    have hmul_sqrt : ρ * Real.sqrt ((Fintype.card ι : ℝ) + 4 * M * r + 1) ≤ r :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hrad_pos)).mp hρ_le
    have hsq := pow_le_pow_left₀ (by positivity) hmul_sqrt 2
    rw [mul_pow, Real.sq_sqrt hrad_pos.le] at hsq
    nlinarith [sq_nonneg ρ]
  have hcomp := le_of_backwardSubsolution_on_compact_cylinder
    (K := thinAnnulusSet z r ρ) (O := thinAnnulusOpen z r ρ)
    (isCompact_thinAnnulusSet z r ρ) (isOpen_thinAnnulusOpen z r ρ)
    (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩)
    (ε := 0) ht (drift := b) (V := 0) (D := fun s w ↦ v s w - B s w)
    (fun _ _ _ _ _ ↦ by simp)
    (hcont.sub hB_cont.continuousOn)
    (fun w hw ↦ by
      have hv_le := hbound t₁ ⟨ht.le, le_rfl⟩ w hw
      have hsq_nonneg : 0 ≤ ‖w - z‖ ^ 2 - r ^ 2 := by
        have hr_norm : r ≤ ‖w - z‖ := by simpa [dist_eq_norm] using hw.1
        exact sub_nonneg.mpr (pow_le_pow_left₀ hr.le hr_norm 2)
      have hq_le_one : q w ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        rw [hα_eq]
        have hinv_nonneg : 0 ≤ (ρ ^ 2)⁻¹ := by positivity
        nlinarith
      have hdiv_nonneg : 0 ≤ (1 - q w) / (1 - Real.exp (-1)) :=
        div_nonneg (sub_nonneg.mpr hq_le_one) hden_pos.le
      have hB_t₁ : K_max ≤ B t₁ w := by
        dsimp only [B, thinAnnulusBarrier, q, α, γ_ρ]
        rw [sub_self, mul_zero, Real.exp_zero]
        nlinarith
      linarith)
    (fun s hs w hw_cl hw_not_open ↦ by
      rcases hw_cl.1.eq_or_lt with hr_eq | hr_lt
      · have hv_le := hinner s hs w hr_eq.symm
        have hB_ge : η ≤ B s w := by
          have hnonneg := thinAnnulusBarrier_nonneg hK hr.le t₁ ρ hw_cl s
          dsimp only [B]
          linarith
        linarith
      · have hw_outer : dist w z = Real.sqrt (r ^ 2 + ρ ^ 2) := by
          rcases hw_cl.2.lt_or_eq with hlt_out | heq_out
          · exact False.elim (hw_not_open ⟨hr_lt, hlt_out⟩)
          · exact heq_out
        have hnorm_sq : ‖w - z‖ ^ 2 - r ^ 2 = ρ ^ 2 := by
          rw [← dist_eq_norm, hw_outer, Real.sq_sqrt (by positivity)]
          ring
        have hq_outer : q w = Real.exp (-1) := by
          dsimp only [q]
          rw [hα_eq, hnorm_sq, neg_mul, inv_mul_cancel₀ (sq_pos_of_pos hρ_pos).ne']
        have hdiv_one : (1 - q w) / (1 - Real.exp (-1)) = 1 := by
          rw [hq_outer, div_self hden_pos.ne']
        have hv_le := hbound s hs w hw_cl
        have hexp_pos : 0 < Real.exp (-γ_ρ * (t₁ - s)) := Real.exp_pos _
        dsimp only [B, thinAnnulusBarrier]
        change v s w - (η + K_max * ((1 - q w) / (1 - Real.exp (-1)) +
          Real.exp (-γ_ρ * (t₁ - s)))) ≤ 0
        rw [hdiv_one]
        nlinarith)
    (fun s hs w hw ↦ ?_)
  · intro s hs w hw
    exact sub_nonpos.mp (hcomp s hs w hw)
  · obtain ⟨v_s, hv_s, hv_cd, hv_pde⟩ := hsub s hs w hw
    have hB_deriv : HasDerivAt (fun τ ↦ B τ w)
        (K_max * γ_ρ * Real.exp (-γ_ρ * (t₁ - s))) s := by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-γ_ρ * (t₁ - τ)))
          (γ_ρ * Real.exp (-γ_ρ * (t₁ - s))) s := by
        simpa [neg_mul] using hasDerivAt_exp_neg_mul_sub γ_ρ t₁ s
      have hmul := (hexp.const_add ((1 - q w) / (1 - Real.exp (-1)))).const_mul K_max
      refine (hmul.const_add η).congr_deriv ?_
      ring
    have hq_cd : ContDiffAt ℝ 2 q w :=
      ((contDiff_exp_mul_norm_sub_sq α (r ^ 2) z).of_le (by norm_cast)).contDiffAt
    have hB_slice : B s =
        fun u ↦ (η + K_max * (c_e + Real.exp (-γ_ρ * (t₁ - s)))) + (-(K_max * c_e)) * q u := by
      funext u
      simp only [B, thinAnnulusBarrier, q, α, γ_ρ, c_e, div_eq_mul_inv]
      ring
    have hB_cd : ContDiffAt ℝ 2 (B s) w := by
      rw [hB_slice]
      exact contDiffAt_const.add (contDiffAt_const.mul hq_cd)
    have hB_lap : Δ (B s) w =
        -(K_max * c_e) *
          ((4 * α ^ 2 * ‖w - z‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * α) * q w) := by
      rw [hB_slice, laplacian_const_add_mul _ (-(K_max * c_e)) hq_cd,
        laplacian_exp_mul_norm_sub_sq α (r ^ 2) z w]
    have hB_fderiv : fderiv ℝ (B s) w (b s w) =
        -(K_max * c_e) * (2 * α * ⟪w - z, b s w⟫ * q w) := by
      rw [hB_slice, fderiv_const_add_mul_apply _ (-(K_max * c_e)) hq_cd (b s w),
        fderiv_exp_mul_norm_sub_sq_apply α (r ^ 2) z w (b s w)]
    have hnorm_gt_r : r < ‖w - z‖ := by simpa [dist_eq_norm] using hw.1
    have hnorm_lt_out : ‖w - z‖ < Real.sqrt (r ^ 2 + ρ ^ 2) := by
      simpa [dist_eq_norm] using hw.2
    have hnorm_le_2r : ‖w - z‖ ≤ 2 * r := by
      have hsq_le : r ^ 2 + ρ ^ 2 ≤ (2 * r) ^ 2 := by
        have hρ2 : ρ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_le_r 2
        nlinarith
      calc ‖w - z‖ ≤ Real.sqrt (r ^ 2 + ρ ^ 2) := hnorm_lt_out.le
        _ ≤ Real.sqrt ((2 * r) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 2 * r := Real.sqrt_sq (by positivity)
    have hinner_le : ⟪w - z, b s w⟫ ≤ 2 * M * r := by
      calc ⟪w - z, b s w⟫ ≤ ‖w - z‖ * ‖b s w‖ := real_inner_le_norm _ _
        _ ≤ (2 * r) * M := mul_le_mul hnorm_le_2r (hb s hs w hw) (norm_nonneg _) (by positivity)
        _ = 2 * M * r := by ring
    have hq_ge_e : Real.exp (-1) ≤ q w := by
      refine Real.exp_le_exp.mpr ?_
      have hsq_le_ρ : ‖w - z‖ ^ 2 - r ^ 2 ≤ ρ ^ 2 := by
        have h1 : ‖w - z‖ ^ 2 ≤ r ^ 2 + ρ ^ 2 := by
          calc ‖w - z‖ ^ 2 ≤ (Real.sqrt (r ^ 2 + ρ ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_lt_out.le 2
            _ = r ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
        linarith
      rw [hα_eq]
      have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
      have hdiv := (div_le_one hρ2_pos).mpr hsq_le_ρ
      linarith [show -(ρ ^ 2)⁻¹ * (‖w - z‖ ^ 2 - r ^ 2) = -((‖w - z‖ ^ 2 - r ^ 2) / ρ ^ 2) by ring]
    have htemp_le : K_max * γ_ρ * Real.exp (-γ_ρ * (t₁ - s)) ≤ K_max * γ_ρ := by
      have hexp1 : Real.exp (-γ_ρ * (t₁ - s)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hts : 0 ≤ t₁ - s := sub_nonneg.mpr hs.2.le
        nlinarith
      nlinarith [mul_nonneg hK hγ_ρ_pos.le]
    have hspat_le :
        (1 / 2 : ℝ) * Δ (B s) w + fderiv ℝ (B s) w (b s w) ≤ -(K_max * γ_ρ) := by
      rw [hB_lap, hB_fderiv, hα_eq]
      have hρ2_ne : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ_pos).ne'
      have hrew :
          (1 / 2 : ℝ) *
              (-(K_max * c_e) *
                ((4 * (-(ρ ^ 2)⁻¹) ^ 2 * ‖w - z‖ ^ 2 +
                  2 * (Fintype.card ι : ℝ) * (-(ρ ^ 2)⁻¹)) * q w)) +
            -(K_max * c_e) * (2 * (-(ρ ^ 2)⁻¹) * ⟪w - z, b s w⟫ * q w) =
          (K_max * c_e * q w / ρ ^ 4) *
            (((Fintype.card ι : ℝ) + 2 * ⟪w - z, b s w⟫) * ρ ^ 2 - 2 * ‖w - z‖ ^ 2) := by
        field_simp [hρ2_ne]
        ring
      rw [hrew]
      have hr2_lt : r ^ 2 < ‖w - z‖ ^ 2 := pow_lt_pow_left₀ hnorm_gt_r hr.le two_ne_zero
      have hnum_le :
          ((Fintype.card ι : ℝ) + 2 * ⟪w - z, b s w⟫) * ρ ^ 2 - 2 * ‖w - z‖ ^ 2 ≤ -(r ^ 2) := by
        have h1 : ((Fintype.card ι : ℝ) + 2 * ⟪w - z, b s w⟫) * ρ ^ 2 ≤
            ((Fintype.card ι : ℝ) + 4 * M * r) * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
        linarith
      have hpref_nonneg : 0 ≤ K_max * c_e * q w / ρ ^ 4 := by
        have hq_pos : 0 < q w := Real.exp_pos _
        positivity
      have hstep1 :
          (K_max * c_e * q w / ρ ^ 4) *
            (((Fintype.card ι : ℝ) + 2 * ⟪w - z, b s w⟫) * ρ ^ 2 - 2 * ‖w - z‖ ^ 2) ≤
          (K_max * c_e * q w / ρ ^ 4) * (-(r ^ 2)) :=
        mul_le_mul_of_nonneg_left hnum_le hpref_nonneg
      have hstep2 :
          (K_max * c_e * q w / ρ ^ 4) * (-(r ^ 2)) ≤
          (K_max * c_e * Real.exp (-1) / ρ ^ 4) * (-(r ^ 2)) := by
        have hKc : 0 ≤ K_max * c_e * r ^ 2 / ρ ^ 4 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hq_ge_e hKc
        linarith [show (K_max * c_e * q w / ρ ^ 4) * (-(r ^ 2)) =
            -(K_max * c_e * r ^ 2 / ρ ^ 4 * q w) by ring,
          show (K_max * c_e * Real.exp (-1) / ρ ^ 4) * (-(r ^ 2)) =
            -(K_max * c_e * r ^ 2 / ρ ^ 4 * Real.exp (-1)) by ring]
      have hγ_id : (K_max * c_e * Real.exp (-1) / ρ ^ 4) * (-(r ^ 2)) = -(K_max * γ_ρ) := by
        dsimp only [γ_ρ, thinAnnulusDecayRate, c_e]
        ring
      exact hstep1.trans (hstep2.trans_eq hγ_id)
    refine ⟨v_s - K_max * γ_ρ * Real.exp (-γ_ρ * (t₁ - s)), hv_s.sub hB_deriv, hv_cd.sub hB_cd, ?_⟩
    rw [laplacian_fun_sub_apply hv_cd hB_cd, fderiv_fun_sub_apply hv_cd hB_cd (b s w)]
    simp only [Pi.zero_apply, zero_mul, sub_zero]
    linarith

/-- Exterior-cylinder specialization of `le_thin_annulus_barrier` on the symmetric time window
`[t₀ - δ₁, t₀ + δ₁]` with `δ₁ = min (δ / 2) ((u - t₀) / 2)`. -/
theorem le_thin_annulus_barrier_of_exterior_cylinder {ι : Type*} [Fintype ι]
    {t₀ u δ r ρ M K_max η : ℝ} (hδ : 0 < δ) (hr : 0 < r) (htu : t₀ < u)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ thinAnnulusRadiusMax ι M r)
    (hM : 0 ≤ M) (hK : 0 ≤ K_max) (hη : 0 ≤ η)
    {z : EuclideanSpace ℝ ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v)
      (Icc (t₀ - min (δ / 2) ((u - t₀) / 2)) (t₀ + min (δ / 2) ((u - t₀) / 2)) ×ˢ
        thinAnnulusSet z r ρ))
    (hbound : ∀ s ∈ Icc (t₀ - min (δ / 2) ((u - t₀) / 2)) (t₀ + min (δ / 2) ((u - t₀) / 2)),
      ∀ w ∈ thinAnnulusSet z r ρ, v s w ≤ K_max)
    (hinner : ∀ s ∈ Icc (t₀ - min (δ / 2) ((u - t₀) / 2)) (t₀ + min (δ / 2) ((u - t₀) / 2)),
      ∀ w : EuclideanSpace ℝ ι, dist w z = r → v s w ≤ η)
    (hb : ∀ s ∈ Ioo (t₀ - min (δ / 2) ((u - t₀) / 2)) (t₀ + min (δ / 2) ((u - t₀) / 2)),
      ∀ w ∈ thinAnnulusOpen z r ρ, ‖b s w‖ ≤ M)
    (hsub : ∀ s ∈ Ioo (t₀ - min (δ / 2) ((u - t₀) / 2)) (t₀ + min (δ / 2) ((u - t₀) / 2)),
      ∀ w ∈ thinAnnulusOpen z r ρ, ∃ v_s : ℝ,
        HasDerivAt (fun τ ↦ v τ w) v_s s ∧ ContDiffAt ℝ 2 (v s) w ∧
        0 ≤ v_s + (1 / 2 : ℝ) * Δ (v s) w + fderiv ℝ (v s) w (b s w)) :
    ∀ s ∈ Icc (t₀ - min (δ / 2) ((u - t₀) / 2)) (t₀ + min (δ / 2) ((u - t₀) / 2)),
      ∀ w ∈ thinAnnulusSet z r ρ,
        v s w ≤ η + thinAnnulusBarrier K_max (t₀ + min (δ / 2) ((u - t₀) / 2)) r ρ z s w := by
  have hδ₁ : 0 < min (δ / 2) ((u - t₀) / 2) :=
    lt_min (half_pos hδ) (half_pos (sub_pos.mpr htu))
  exact le_thin_annulus_barrier (by linarith) hr hρ_pos hρ_le hM hK hη hcont hbound hinner hb hsub

/-- **Vanishing of `thinAnnulusBarrier` at an exterior-cylinder boundary point `(t₀, x₀)`**:
if `(t₀ - δ, t₀ + δ) × ball z r` is disjoint from `Q` and `dist x₀ z = r > 0`, then for every
`ε > 0` there exist `ρ ∈ Ioo 0 (min r (thinAnnulusRadiusMax ι M r))` and `r_nhd > 0` such that
every `(t, x) ∈ Q` with `t < u` and `dist (t, x) (t₀, x₀) < r_nhd` satisfies
`t ∈ Icc (t₀ - δ₁) (t₀ + δ₁)`, `x ∈ thinAnnulusSet z r ρ`, and
`thinAnnulusBarrier K_max (t₀ + δ₁) r ρ z t x < ε` (where `δ₁ = min (δ / 2) ((u - t₀) / 2)`). -/
theorem exists_thin_annulus_exterior_barrier {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {t₀ : ℝ} (u : ℝ) {δ r M K_max : ℝ} (hδ : 0 < δ) (hr : 0 < r) (htu : t₀ < u)
    (hM : 0 ≤ M) (hK : 0 ≤ K_max)
    {x₀ z : EuclideanSpace ℝ ι} (hxz : dist x₀ z = r)
    (hQ_ext : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ w ∈ Metric.ball z r, (s, w) ∉ Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo 0 (min r (thinAnnulusRadiusMax ι M r)), ∃ r_nhd > 0,
      ∀ ⦃t : ℝ⦄ ⦃x : EuclideanSpace ℝ ι⦄,
        (t, x) ∈ Q → t < u → dist (t, x) (t₀, x₀) < r_nhd →
          t ∈ Icc (t₀ - min (δ / 2) ((u - t₀) / 2)) (t₀ + min (δ / 2) ((u - t₀) / 2)) ∧
          x ∈ thinAnnulusSet z r ρ ∧
          thinAnnulusBarrier K_max (t₀ + min (δ / 2) ((u - t₀) / 2)) r ρ z t x < ε := by
  set δ₁ : ℝ := min (δ / 2) ((u - t₀) / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htu))
  have hδ₁_le_half : δ₁ ≤ δ / 2 := min_le_left _ _
  set t₁ : ℝ := t₀ + δ₁
  set ρ_lim : ℝ := min r (thinAnnulusRadiusMax ι M r)
  have hρ_lim_pos : 0 < ρ_lim := lt_min hr (thinAnnulusRadiusMax_pos hM hr)
  have hden_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hK1_pos : 0 < K_max + 1 := by linarith
  set A : ℝ := (Real.exp (-1) / (1 - Real.exp (-1))) * r ^ 2 * (δ₁ / 2)
  have hA_pos : 0 < A := by positivity
  set ρ : ℝ := min (ρ_lim / 2) (min 1 (A * ε / (4 * (K_max + 1))))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_lim : ρ < ρ_lim := (min_le_left _ _).trans_lt (half_lt_self hρ_lim_pos)
  have hρ_le_one : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le_A : ρ ≤ A * ε / (4 * (K_max + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hρ4_le_ρ : ρ ^ 4 ≤ ρ := by
    have hρ2 : ρ * ρ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ_le_one hρ_pos.le
    have hρ3 : ρ * ρ * ρ ≤ ρ * 1 := by nlinarith
    have hρ4 : ρ ^ 4 = ρ * ρ * ρ * ρ := by ring
    nlinarith
  have hη_ann_pos : 0 < Real.sqrt (r ^ 2 + ρ ^ 2) - r := by
    refine sub_pos.mpr ?_
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
      _ < Real.sqrt (r ^ 2 + ρ ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith [sq_pos_of_pos hρ_pos])
  set r_spat : ℝ := ε * (1 - Real.exp (-1)) * ρ ^ 2 / (8 * r * (K_max + 1))
  have hr_spat_pos : 0 < r_spat := by positivity
  set r_nhd : ℝ := min (min (δ₁ / 2) r) (min (Real.sqrt (r ^ 2 + ρ ^ 2) - r) r_spat)
  have hr_nhd_pos : 0 < r_nhd := by positivity
  refine ⟨ρ, ⟨hρ_pos, hρ_lt_lim⟩, r_nhd, hr_nhd_pos, fun t x htx_Q _ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨ht_dist, hx_dist⟩ := hdist
  have ht_abs : |t - t₀| < δ₁ / 2 :=
    (Real.dist_eq t t₀ ▸ ht_dist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht_bounds := abs_lt.mp ht_abs
  have ht_Icc : t ∈ Icc (t₀ - δ₁) t₁ := ⟨by linarith, by linarith⟩
  have ht_Ioo_δ : t ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hx_ge_r : r ≤ dist x z := by
    by_contra hx_lt_r
    rw [not_le] at hx_lt_r
    exact hQ_ext t ht_Ioo_δ x (Metric.mem_ball.mpr hx_lt_r) htx_Q
  have hx_lt_ann : dist x x₀ < Real.sqrt (r ^ 2 + ρ ^ 2) - r :=
    hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx_le_outer : dist x z ≤ Real.sqrt (r ^ 2 + ρ ^ 2) := by
    have htri : dist x z ≤ dist x x₀ + dist x₀ z := dist_triangle x x₀ z
    linarith [hxz]
  have hx_mem : x ∈ thinAnnulusSet z r ρ := ⟨hx_ge_r, hx_le_outer⟩
  refine ⟨ht_Icc, hx_mem, ?_⟩
  -- Temporal part `< ε / 2` via `exp (-y) ≤ (1 + y)⁻¹` for `y = γ_ρ * (t₁ - t)`.
  have ht_gap : δ₁ / 2 ≤ t₁ - t := by
    dsimp only [t₁]
    linarith
  set y_temp : ℝ := thinAnnulusDecayRate r ρ * (t₁ - t)
  have hy_ge : A / ρ ^ 4 ≤ y_temp := by
    have hrate_pos := thinAnnulusDecayRate_pos hr hρ_pos
    calc A / ρ ^ 4 = thinAnnulusDecayRate r ρ * (δ₁ / 2) := by
          dsimp only [A, thinAnnulusDecayRate]
          ring
      _ ≤ thinAnnulusDecayRate r ρ * (t₁ - t) :=
          mul_le_mul_of_nonneg_left ht_gap hrate_pos.le
  have hy_ge_inv_ρ : A / ρ ≤ y_temp := by
    have hρ4_pos : 0 < ρ ^ 4 := pow_pos hρ_pos 4
    have hdiv_le : A / ρ ≤ A / ρ ^ 4 :=
      div_le_div_of_nonneg_left hA_pos.le hρ4_pos hρ4_le_ρ
    exact hdiv_le.trans hy_ge
  have hy_pos : 0 < y_temp := (div_pos hA_pos hρ_pos).trans_le hy_ge_inv_ρ
  have hexp_temp_le : Real.exp (-y_temp) < ρ / A := by
    have h1y : y_temp < Real.exp y_temp := by
      linarith [Real.add_one_le_exp y_temp]
    have hinv1 : Real.exp (-y_temp) < y_temp⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ hy_pos h1y
    have hinv2 : y_temp⁻¹ ≤ (A / ρ)⁻¹ :=
      inv_anti₀ (div_pos hA_pos hρ_pos) hy_ge_inv_ρ
    simpa [inv_div] using hinv1.trans_le hinv2
  have htemp_lt : K_max * Real.exp (-y_temp) < ε / 2 := by
    calc K_max * Real.exp (-y_temp)
        ≤ (K_max + 1) * Real.exp (-y_temp) := by nlinarith [Real.exp_pos (-y_temp)]
      _ < (K_max + 1) * (ρ / A) := mul_lt_mul_of_pos_left hexp_temp_le hK1_pos
      _ ≤ (K_max + 1) * ((A * ε / (4 * (K_max + 1))) / A) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ_le_A hA_pos.le) hK1_pos.le
      _ = ε / 4 := by field_simp [hA_pos.ne', hK1_pos.ne']
      _ < ε / 2 := by linarith
  -- Spatial part `< ε / 2` via `1 - exp (-u) ≤ u` with `u = (‖x - z‖ ^ 2 - r ^ 2) / ρ ^ 2`.
  have hx_lt_r : dist x x₀ < r :=
    hx_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx_lt_r_spat : dist x x₀ < r_spat :=
    hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnorm_xz_le : ‖x - z‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    have htri : dist x z ≤ dist x x₀ + dist x₀ z := dist_triangle x x₀ z
    linarith [hxz]
  have hnorm_diff_le : ‖x - z‖ - r ≤ dist x x₀ := by
    rw [← dist_eq_norm]
    have htri : dist x z ≤ dist x x₀ + dist x₀ z := dist_triangle x x₀ z
    linarith [hxz]
  have hsq_diff_lt : ‖x - z‖ ^ 2 - r ^ 2 < 3 * r * r_spat := by
    have hnonneg_diff : 0 ≤ ‖x - z‖ - r := by
      rw [← dist_eq_norm]
      linarith [hx_ge_r]
    calc ‖x - z‖ ^ 2 - r ^ 2 = (‖x - z‖ - r) * (‖x - z‖ + r) := by ring
      _ ≤ dist x x₀ * (3 * r) :=
          mul_le_mul hnorm_diff_le (by linarith) (by positivity) dist_nonneg
      _ < r_spat * (3 * r) := mul_lt_mul_of_pos_right hx_lt_r_spat (by positivity)
      _ = 3 * r * r_spat := by ring
  set u_spat : ℝ := ρ ^ (-2 : ℤ) * (‖x - z‖ ^ 2 - r ^ 2)
  have hone_sub_exp_le : 1 - Real.exp (-u_spat) ≤ u_spat := by
    linarith [Real.add_one_le_exp (-u_spat)]
  have hu_spat_lt : u_spat < 3 * r * r_spat / ρ ^ 2 := by
    have hzpow : ρ ^ (-2 : ℤ) = (ρ ^ 2)⁻¹ := by simp [zpow_neg]
    dsimp only [u_spat]
    rw [hzpow, inv_mul_eq_div]
    exact div_lt_div_of_pos_right hsq_diff_lt (sq_pos_of_pos hρ_pos)
  have hdiv_spat_lt :
      (1 - Real.exp (-u_spat)) / (1 - Real.exp (-1)) < ε / (2 * (K_max + 1)) := by
    have hlt1 : (1 - Real.exp (-u_spat)) / (1 - Real.exp (-1)) <
        (3 * r * r_spat / ρ ^ 2) / (1 - Real.exp (-1)) :=
      div_lt_div_of_pos_right (hone_sub_exp_le.trans_lt hu_spat_lt) hden_pos
    have hr_spat_eval :
        (3 * r * r_spat / ρ ^ 2) / (1 - Real.exp (-1)) = 3 * ε / (8 * (K_max + 1)) := by
      dsimp only [r_spat]
      have hρ2_ne : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ_pos).ne'
      field_simp [hρ2_ne, hr.ne', hden_pos.ne', hK1_pos.ne']
    rw [hr_spat_eval] at hlt1
    refine hlt1.trans ?_
    have hnum_lt : 3 * ε < 4 * ε := by linarith
    calc 3 * ε / (8 * (K_max + 1)) < 4 * ε / (8 * (K_max + 1)) :=
          div_lt_div_of_pos_right hnum_lt (by positivity)
      _ = ε / (2 * (K_max + 1)) := by
          field_simp [hK1_pos.ne']
          ring
  have hspat_lt :
      K_max * ((1 - Real.exp (-u_spat)) / (1 - Real.exp (-1))) < ε / 2 := by
    have hdiv_nonneg : 0 ≤ (1 - Real.exp (-u_spat)) / (1 - Real.exp (-1)) := by
      have hu_nonneg : 0 ≤ u_spat := by
        dsimp only [u_spat]
        have hzpow : 0 ≤ ρ ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_two]
          exact inv_nonneg.mpr (mul_self_nonneg ρ)
        have hsq : 0 ≤ ‖x - z‖ ^ 2 - r ^ 2 := by
          have hr_norm : r ≤ ‖x - z‖ := by simpa [dist_eq_norm] using hx_ge_r
          exact sub_nonneg.mpr (pow_le_pow_left₀ hr.le hr_norm 2)
        exact mul_nonneg hzpow hsq
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hden_pos.le
    calc K_max * ((1 - Real.exp (-u_spat)) / (1 - Real.exp (-1)))
        ≤ (K_max + 1) * ((1 - Real.exp (-u_spat)) / (1 - Real.exp (-1))) := by nlinarith
      _ < (K_max + 1) * (ε / (2 * (K_max + 1))) := mul_lt_mul_of_pos_left hdiv_spat_lt hK1_pos
      _ = ε / 2 := by field_simp [hK1_pos.ne']
  have hB_eq : thinAnnulusBarrier K_max t₁ r ρ z t x =
      K_max * ((1 - Real.exp (-u_spat)) / (1 - Real.exp (-1))) +
        K_max * Real.exp (-y_temp) := by
    have hu_eq : -(ρ ^ (-2 : ℤ)) * (‖x - z‖ ^ 2 - r ^ 2) = -u_spat := by
      dsimp only [u_spat]
      ring
    have hy_eq : -thinAnnulusDecayRate r ρ * (t₁ - t) = -y_temp := by
      dsimp only [y_temp]
      ring
    dsimp only [thinAnnulusBarrier]
    rw [hu_eq, hy_eq, mul_add]
  rw [hB_eq]
  linarith

end ThinAnnulusBarrier

/-! ### 5. Interior Quadratic Sub-Barrier for Dirac Mass Concentration -/

section QuadraticSubBarrier

/-- **Interior quadratic sub-barrier for terminal mass concentration**: if `0 < δ`, `0 < R`,
`0 ≤ M`, and `v : ℝ → EuclideanSpace ℝ ι → ℝ` is continuous and nonnegative on
`Icc (u - δ) u ×ˢ closedBall x₀ R`, satisfies `1 ≤ v u x` on `closedBall x₀ R`, and satisfies
`∂_s v + (1 / 2) Δ_x v + ⟨b, ∇_x v⟩ ≤ 0` with `‖b‖ ≤ M` on `Ioo (u - δ) u ×ˢ ball x₀ R`, then
`1 - ‖x - x₀‖ ^ 2 / R ^ 2 - ((Fintype.card ι : ℝ) + 2 * M * R) / R ^ 2 * (u - s) ≤ v s x`
for all `s ∈ Icc (u - δ) u` and `x ∈ closedBall x₀ R`. -/
theorem ge_quadratic_subbarrier_of_terminal_one {ι : Type*} [Fintype ι]
    {u δ R M : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hM : 0 ≤ M)
    {x₀ : EuclideanSpace ℝ ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Icc (u - δ) u ×ˢ Metric.closedBall x₀ R))
    (hnonneg : ∀ s ∈ Icc (u - δ) u, ∀ x ∈ Metric.closedBall x₀ R, 0 ≤ v s x)
    (hterm : ∀ x ∈ Metric.closedBall x₀ R, 1 ≤ v u x)
    (hb : ∀ s ∈ Ioo (u - δ) u, ∀ x ∈ Metric.ball x₀ R, ‖b s x‖ ≤ M)
    (hsuper : ∀ s ∈ Ioo (u - δ) u, ∀ x ∈ Metric.ball x₀ R, ∃ v_s : ℝ,
      HasDerivAt (fun τ ↦ v τ x) v_s s ∧ ContDiffAt ℝ 2 (v s) x ∧
      v_s + (1 / 2 : ℝ) * Δ (v s) x + fderiv ℝ (v s) x (b s x) ≤ 0) :
    ∀ s ∈ Icc (u - δ) u, ∀ x ∈ Metric.closedBall x₀ R,
      1 - ‖x - x₀‖ ^ 2 / R ^ 2 -
        ((Fintype.card ι : ℝ) + 2 * M * R) / R ^ 2 * (u - s) ≤ v s x := by
  set C_rate : ℝ := ((Fintype.card ι : ℝ) + 2 * M * R) / R ^ 2
  have hC_nonneg : 0 ≤ C_rate := by positivity
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  let Φ : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun s x ↦ 1 - ‖x - x₀‖ ^ 2 / R ^ 2 - C_rate * (u - s)
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have hnorm_c : Continuous (fun x : EuclideanSpace ℝ ι ↦ ‖x - x₀‖ ^ 2 / R ^ 2) :=
      (contDiff_norm_sub_sq x₀).continuous.div_const (R ^ 2)
    have htime_c : Continuous (fun s : ℝ ↦ C_rate * (u - s)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    exact (continuous_const.sub (hnorm_c.comp continuous_snd)).sub
      (htime_c.comp continuous_fst)
  have hcomp := le_of_backwardSubsolution_on_compact_cylinder
    (K := Metric.closedBall x₀ R) (O := Metric.ball x₀ R)
    (isCompact_closedBall x₀ R) isOpen_ball Metric.ball_subset_closedBall
    (a := u - δ) (b := u) (ε := 0) (by linarith)
    (drift := b) (V := 0) (D := fun s x ↦ Φ s x - v s x)
    (fun _ _ _ _ _ ↦ by simp)
    (hΦ_cont.continuousOn.sub hcont)
    (fun x hx ↦ by
      have hv_ge := hterm x hx
      have hsq_nonneg : 0 ≤ ‖x - x₀‖ ^ 2 / R ^ 2 := by positivity
      dsimp only [Φ]
      rw [sub_self, mul_zero, sub_zero]
      linarith)
    (fun s hs x hx_cl hx_not_ball ↦ by
      have hnorm_eq : ‖x - x₀‖ = R := by
        rw [← dist_eq_norm]
        exact le_antisymm (Metric.mem_closedBall.mp hx_cl)
          (not_lt.mp fun hlt ↦ hx_not_ball (Metric.mem_ball.mpr hlt))
      have hv_nonneg := hnonneg s hs x hx_cl
      have hts_nonneg : 0 ≤ C_rate * (u - s) := mul_nonneg hC_nonneg (sub_nonneg.mpr hs.2)
      dsimp only [Φ]
      rw [hnorm_eq, div_self hR2_pos.ne', sub_self, zero_sub]
      linarith)
    (fun s hs x hx ↦ ?_)
  · intro s hs x hx
    exact sub_nonpos.mp (hcomp s hs x hx)
  · obtain ⟨v_s, hv_s, hv_cd, hv_pde⟩ := hsuper s hs x hx
    have hΦ_deriv : HasDerivAt (fun τ ↦ Φ τ x) C_rate s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ u - τ) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_sub u
      have h2 : HasDerivAt (fun τ : ℝ ↦ C_rate * (u - τ)) (-C_rate) s := by
        simpa [mul_neg, mul_one] using h1.const_mul C_rate
      simpa [Φ, sub_neg_eq_add] using h2.const_sub (1 - ‖x - x₀‖ ^ 2 / R ^ 2)
    let q : EuclideanSpace ℝ ι → ℝ := fun y ↦ ‖y - x₀‖ ^ 2
    have hq_cd : ContDiffAt ℝ 2 q x :=
      ((contDiff_norm_sub_sq x₀).of_le (by norm_cast)).contDiffAt
    have hΦ_slice : Φ s = fun y ↦ (1 - C_rate * (u - s)) + (-(R ^ 2)⁻¹) * q y := by
      funext y
      simp only [Φ, q, div_eq_mul_inv]
      ring
    have hΦ_cd : ContDiffAt ℝ 2 (Φ s) x := by
      rw [hΦ_slice]
      exact contDiffAt_const.add (contDiffAt_const.mul hq_cd)
    have hΦ_lap : Δ (Φ s) x = -(2 * (Fintype.card ι : ℝ)) / R ^ 2 := by
      rw [hΦ_slice, laplacian_const_add_mul _ (-(R ^ 2)⁻¹) hq_cd]
      dsimp only [q]
      rw [laplacian_norm_sub_sq x₀ x]
      ring
    have hΦ_fderiv : fderiv ℝ (Φ s) x (b s x) = -(2 * ⟪x - x₀, b s x⟫) / R ^ 2 := by
      rw [hΦ_slice, fderiv_const_add_mul_apply _ (-(R ^ 2)⁻¹) hq_cd (b s x)]
      dsimp only [q]
      rw [(hasFDerivAt_norm_sub_sq x₀ x).fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hinner_le : ⟪x - x₀, b s x⟫ ≤ M * R := by
      have hnorm_lt : ‖x - x₀‖ ≤ R := (Metric.mem_ball.mp hx).le
      calc ⟪x - x₀, b s x⟫ ≤ ‖x - x₀‖ * ‖b s x‖ := real_inner_le_norm _ _
        _ ≤ R * M := mul_le_mul hnorm_lt (hb s hs x hx) (norm_nonneg _) hR.le
        _ = M * R := mul_comm _ _
    have hΦ_sub_op : 0 ≤ C_rate + (1 / 2 : ℝ) * Δ (Φ s) x + fderiv ℝ (Φ s) x (b s x) := by
      rw [hΦ_lap, hΦ_fderiv]
      dsimp only [C_rate]
      have hnum : 0 ≤ ((Fintype.card ι : ℝ) + 2 * M * R) - (Fintype.card ι : ℝ) -
          2 * ⟪x - x₀, b s x⟫ := by linarith
      have hdiv_nonneg : 0 ≤ (((Fintype.card ι : ℝ) + 2 * M * R) - (Fintype.card ι : ℝ) -
          2 * ⟪x - x₀, b s x⟫) / R ^ 2 := div_nonneg hnum hR2_pos.le
      linarith [show ((Fintype.card ι : ℝ) + 2 * M * R) / R ^ 2 +
          (1 / 2 : ℝ) * (-(2 * (Fintype.card ι : ℝ)) / R ^ 2) +
          -(2 * ⟪x - x₀, b s x⟫) / R ^ 2 =
          (((Fintype.card ι : ℝ) + 2 * M * R) - (Fintype.card ι : ℝ) -
            2 * ⟪x - x₀, b s x⟫) / R ^ 2 by ring]
    refine ⟨C_rate - v_s, hΦ_deriv.sub hv_s, hΦ_cd.sub hv_cd, ?_⟩
    rw [laplacian_fun_sub_apply hΦ_cd hv_cd, fderiv_fun_sub_apply hΦ_cd hv_cd (b s x)]
    simp only [Pi.zero_apply, zero_mul, sub_zero]
    linarith

end QuadraticSubBarrier

end TauCeti.PDE
