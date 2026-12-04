/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.Wave.PuncturedSphericalMean
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Exterior Superharmonic Comparison and Planar Punctured Liouville Rigidity

This module develops maximum-principle comparison on exterior domains `{x : E | R ≤ ‖x‖}`
(`0 < R`) in finite-dimensional real inner product spaces `E`, together with radial power barriers,
exterior Newtonian decay bounds in dimension `d ≥ 3`, and the two-dimensional Liouville theorem for
punctured superharmonic functions bounded from below. All results are proved unconditionally under
standard Lean axioms.

1. **General exterior comparison principle
   (`PaperLib.InnerProductSpace.le_of_exterior_laplacian_le`)**: on a nontrivial
   finite-dimensional real inner product space, if `u` and `v` are continuous on `{x | R ≤ ‖x‖}`
   and `C²` on `{x | R < ‖x‖}` with `Δ u ≤ Δ v` on `{x | R < ‖x‖}`, `v ≤ u` on the inner sphere
   `{‖x‖ = R}`, and `∀ ε > 0, ∃ ρ₀ > R, ∀ x, ρ₀ ≤ ‖x‖ → v x - ε ≤ u x`, then `v ≤ u` on the entire
   exterior `{x | R ≤ ‖x‖}` by exhausting with compact annuli `{x | R ≤ ‖x‖ ∧ ‖x‖ ≤ ρ}` and
   applying `TauCeti.ge_of_laplacian_nonpos_ge_frontier`.
2. **Exterior radial power barriers
   (`PaperLib.InnerProductSpace.rpow_le_of_exterior_laplacian_nonpos` and
   `PaperLib.InnerProductSpace.rpow_le_of_exterior_laplacian_nonpos_of_nonneg`)**: for
   `2 ≤ dim_ℝ E`, `0 < α`, `dim_ℝ E ≤ α + 2`, and `0 ≤ c`, the radial barrier `c * ‖x‖ ^ (-α)` is
   subharmonic away from zero and decays to `0` at infinity, forcing `c * ‖x‖ ^ (-α) ≤ u x` for
   any exterior superharmonic `u` dominating `c * R ^ (-α)` on `‖x‖ = R` and asymptotically
   nonnegative at infinity. When `0 ≤ u` everywhere on `{R ≤ ‖x‖}`, `c * (R / ‖x‖) ^ α ≤ u x`
   holds for any `c : ℝ`.
3. **Exterior connectedness and Newtonian decay
   (`PaperLib.InnerProductSpace.isPreconnected_exterior_ball`,
   `PaperLib.InnerProductSpace.exists_pos_newtonian_le_of_exterior_laplacian_nonpos`)**: for
   `2 ≤ dim_ℝ E`, exterior open regions `{x : E | R < ‖x‖}` are preconnected; for `3 ≤ dim_ℝ E`,
   any nonnegative exterior superharmonic function strictly positive at one exterior point is
   strictly positive everywhere on `{R < ‖x‖}` by the strong minimum principle and therefore
   bounded below on `{R₁ ≤ ‖x‖}` (`R < R₁`) by a positive multiple `δ * ‖x‖ ^ (2 - dim_ℝ E)` of the
   Newtonian kernel.
4. **Two-dimensional punctured and entire superharmonic Liouville theorems
   (`PaperLib.InnerProductSpace.eq_const_of_finrank_two_of_laplacian_nonpos_compl`,
   `PaperLib.InnerProductSpace.eq_const_of_finrank_two_of_laplacian_nonpos`)**: when `dim_ℝ E = 2`,
   every continuous bounded-below function `u` that is `C²` and superharmonic on `{0}ᶜ` is
   constant. Exterior comparison against logarithmic barriers `u 0 - δ - ε * log (‖x‖ / r)` yields
   `u 0 ≤ u x` everywhere, while `InnerProductSpace.sphericalMean_le_of_laplacian_nonpos_compl`
   forces the spherical mean over each sphere to be at most `u 0`, pinning `u` to `u 0` everywhere.
5. **Sharpness counterexamples**: the 2D bounded-below non-constant exterior superharmonic function
   `1 - ‖x‖ ^ (-1 : ℝ)` on `{1 ≤ ‖x‖}` (showing punctured `ℝ² \ {0}` cannot be weakened to
   `{1 < ‖x‖}`) and the 3D signed-coefficient counterexample `-‖x‖ ^ (-1 : ℝ)` (showing `0 ≤ c`
   cannot be omitted in `PaperLib.InnerProductSpace.rpow_le_of_exterior_laplacian_nonpos`).

## Main results

* `PaperLib.InnerProductSpace.le_of_exterior_laplacian_le`
* `PaperLib.InnerProductSpace.rpow_le_of_exterior_laplacian_nonpos`,
  `PaperLib.InnerProductSpace.rpow_le_of_exterior_laplacian_nonpos_of_nonneg`
* `PaperLib.InnerProductSpace.isPreconnected_exterior_ball`,
  `PaperLib.InnerProductSpace.exists_pos_newtonian_le_of_exterior_laplacian_nonpos`
* `PaperLib.InnerProductSpace.eq_const_of_finrank_two_of_laplacian_nonpos_compl`,
  `PaperLib.InnerProductSpace.eq_const_of_finrank_two_of_laplacian_nonpos`
* `PaperLib.InnerProductSpace.exterior_superharmonic_nonconst_counterexample_fin2`,
  `PaperLib.InnerProductSpace.rpow_neg_coeff_counterexample_fin3`

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, London, 2001, `doi:10.1007/978-1-4471-0233-5`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, `doi:10.1007/978-3-642-61798-0`.
* Q. Han and F. Lin, *Elliptic Partial Differential Equations*, Courant Lecture Notes **1**,
  American Mathematical Society, Providence, RI, 2000, `doi:10.1090/cln/001`.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**,
  American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/014`.

## Tags

superharmonic, exterior comparison, maximum principle, Newtonian decay, Liouville theorem
-/

public section

noncomputable section

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TauCeti
open scoped ContDiff

/-! ### General exterior comparison principle -/

section ExteriorComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **General exterior comparison principle.** Let `E` be a nontrivial finite-dimensional real inner
product space and `0 < R`. If `u, v : E → ℝ` are continuous on `{x | R ≤ ‖x‖}`, `C²` on
`{x | R < ‖x‖}`, satisfy `Δ u x ≤ Δ v x` on `{x | R < ‖x‖}`, `v x ≤ u x` on the sphere `‖x‖ = R`,
and `∀ ε > 0, ∃ ρ₀ > R, ∀ x, ρ₀ ≤ ‖x‖ → v x - ε ≤ u x`, then `v x ≤ u x` for all `x` with
`R ≤ ‖x‖`. -/
theorem le_of_exterior_laplacian_le [Nontrivial E] {R : ℝ} (hR : 0 < R) {u v : E → ℝ}
    (hu_cont : ContinuousOn u {x : E | R ≤ ‖x‖})
    (hv_cont : ContinuousOn v {x : E | R ≤ ‖x‖})
    (hu_cd : ContDiffOn ℝ 2 u {x : E | R < ‖x‖})
    (hv_cd : ContDiffOn ℝ 2 v {x : E | R < ‖x‖})
    (hΔ : ∀ x : E, R < ‖x‖ → Δ u x ≤ Δ v x)
    (hbdry : ∀ x : E, ‖x‖ = R → v x ≤ u x)
    (hinf : ∀ ε > 0, ∃ ρ₀ > R, ∀ x : E, ρ₀ ≤ ‖x‖ → v x - ε ≤ u x) :
    ∀ x : E, R ≤ ‖x‖ → v x ≤ u x := by
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ρ₀, hRρ₀, hρ₀⟩ := hinf ε hε
  set ρ : ℝ := max ρ₀ ‖x‖
  set K : Set E := closedBall (0 : E) ρ \ ball (0 : E) R
  have hK : IsCompact K := (isCompact_closedBall (0 : E) ρ).diff isOpen_ball
  have hKsub : K ⊆ {y : E | R ≤ ‖y‖} := fun y hy ↦ by
    simpa [K, Set.mem_sdiff, mem_ball, dist_zero_right] using hy.2
  have hint : ∀ ⦃y : E⦄, y ∈ interior K → R < ‖y‖ := fun y hy ↦ by
    rw [show K = closedBall (0 : E) ρ ∩ (ball (0 : E) R)ᶜ from sdiff_eq,
      interior_inter, interior_compl, closure_ball (0 : E) hR.ne'] at hy
    simpa [mem_closedBall, dist_zero_right] using hy.2
  have hopen : IsOpen {y : E | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hxK : x ∈ K := ⟨mem_closedBall_zero_iff.mpr (le_max_right _ _), by
    simpa [mem_ball, dist_zero_right] using hx⟩
  have hge := ge_of_laplacian_nonpos_ge_frontier (E := E) hK (m := -ε)
    ((hu_cont.sub hv_cont).mono hKsub)
    (fun y hy ↦ (hu_cd.contDiffAt (hopen.mem_nhds (hint hy))).sub
      (hv_cd.contDiffAt (hopen.mem_nhds (hint hy))))
    (fun y hy ↦ by
      have hu_y := hu_cd.contDiffAt (hopen.mem_nhds (hint hy))
      have hv_y := hv_cd.contDiffAt (hopen.mem_nhds (hint hy))
      rw [hu_y.laplacian_sub hv_y]
      exact sub_nonpos.mpr (hΔ y (hint hy)))
    (fun y hy ↦ by
      rcases frontier_closedBall_sdiff_ball_subset (0 : E) R ρ hy with hyρ | hyR
      · rw [mem_sphere_zero_iff_norm] at hyρ
        have hle := hρ₀ y (hyρ ▸ le_max_left _ _)
        change -ε ≤ (u - v) y
        rw [Pi.sub_apply]
        linarith
      · rw [mem_sphere_zero_iff_norm] at hyR
        have hle := hbdry y hyR
        change -ε ≤ (u - v) y
        rw [Pi.sub_apply]
        linarith)
    hxK
  rw [Pi.sub_apply] at hge
  linarith

end ExteriorComparison

/-! ### Exterior comparison against radial power barriers -/

section RadialPowerComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exterior superharmonic lower bound against radial powers.** When `2 ≤ dim_ℝ E`, `0 < R`,
`0 < α`, `dim_ℝ E ≤ α + 2`, and `0 ≤ c`, any function `u : E → ℝ` continuous on `{x | R ≤ ‖x‖}`,
`C²` and superharmonic (`Δ u ≤ 0`) on `{x | R < ‖x‖}`, satisfying `c * R ^ (-α) ≤ u x` on
`‖x‖ = R` and `∀ ε > 0, ∃ ρ₀ > R, ∀ x, ρ₀ ≤ ‖x‖ → -ε ≤ u x`, obeys `c * ‖x‖ ^ (-α) ≤ u x` on
`{x | R ≤ ‖x‖}`. -/
theorem rpow_le_of_exterior_laplacian_nonpos (hd : 2 ≤ Module.finrank ℝ E)
    {R α c : ℝ} (hR : 0 < R) (hα : 0 < α) (hdα : (Module.finrank ℝ E : ℝ) ≤ α + 2)
    (hc : 0 ≤ c) {u : E → ℝ}
    (hu_cont : ContinuousOn u {x : E | R ≤ ‖x‖})
    (hu_cd : ContDiffOn ℝ 2 u {x : E | R < ‖x‖})
    (hΔ : ∀ x : E, R < ‖x‖ → Δ u x ≤ 0)
    (hbdry : ∀ x : E, ‖x‖ = R → c * R ^ (-α) ≤ u x)
    (hinf : ∀ ε > 0, ∃ ρ₀ > R, ∀ x : E, ρ₀ ≤ ‖x‖ → -ε ≤ u x) :
    ∀ x : E, R ≤ ‖x‖ → c * ‖x‖ ^ (-α) ≤ u x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  let v : E → ℝ := fun y ↦ c * ‖y‖ ^ (-α)
  have hv_cont : ContinuousOn v {x : E | R ≤ ‖x‖} := fun y hy ↦ by
    have hny : ‖y‖ ≠ 0 := (hR.trans_le hy).ne'
    exact (continuousAt_const.mul
      (continuous_norm.continuousAt.rpow_const (Or.inl hny))).continuousWithinAt
  have hv_cd : ContDiffOn ℝ 2 v {x : E | R < ‖x‖} := fun y hy ↦ by
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hR.trans hy)
    exact (((contDiffAt_norm ℝ hy0).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hy0)).const_smul c).contDiffWithinAt
  have hv_Δ : ∀ y : E, R < ‖y‖ → Δ u y ≤ Δ v y := fun y hy ↦ by
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hR.trans hy)
    have hcd_pow : ContDiffAt ℝ 2 (fun z : E ↦ ‖z‖ ^ (-α)) y :=
      (contDiffAt_norm ℝ hy0).rpow_const_of_ne (norm_ne_zero_iff.mpr hy0)
    have hΔv : Δ v y = c * ((-α) * (-α + Module.finrank ℝ E - 2) * ‖y‖ ^ (-α - 2)) := by
      change Δ (c • fun z : E ↦ ‖z‖ ^ (-α)) y = _
      rw [laplacian_smul c hcd_pow, laplacian_norm_rpow_of_ne (-α) hy0, smul_eq_mul]
    have hΔv_nn : 0 ≤ Δ v y := by
      rw [hΔv, show (-α) * (-α + Module.finrank ℝ E - 2) = α * (α + 2 - Module.finrank ℝ E) by
        ring]
      have hdiff : 0 ≤ α + 2 - (Module.finrank ℝ E : ℝ) := sub_nonneg.mpr hdα
      have hpow_nn : 0 ≤ ‖y‖ ^ (-α - 2) := Real.rpow_nonneg (norm_nonneg y) _
      positivity
    exact (hΔ y hy).trans hΔv_nn
  have hv_inf : ∀ ε > 0, ∃ ρ₀ > R, ∀ y : E, ρ₀ ≤ ‖y‖ → v y - ε ≤ u y := fun ε hε ↦ by
    obtain ⟨ρ₁, hRρ₁, hρ₁⟩ := hinf (ε / 2) (half_pos hε)
    have hlim : Tendsto (fun r : ℝ ↦ c * r ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα).const_mul c
    obtain ⟨ρ₂, hρ₂⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds (half_pos hε)))
    refine ⟨max ρ₁ (max ρ₂ (R + 1)), lt_of_lt_of_le hRρ₁ (le_max_left _ _), fun y hy ↦ ?_⟩
    have hy1 : ρ₁ ≤ ‖y‖ := (le_max_left _ _).trans hy
    have hy2 : ρ₂ ≤ ‖y‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
    have hvy : v y ≤ ε / 2 := hρ₂ ‖y‖ hy2
    have huy : -(ε / 2) ≤ u y := hρ₁ y hy1
    dsimp [v] at hvy ⊢
    linarith
  exact le_of_exterior_laplacian_le hR hu_cont hv_cont hu_cd hv_cd hv_Δ
    (fun y hy ↦ by simpa [v, hy] using hbdry y hy) hv_inf

/-- **Exterior superharmonic lower bound for nonnegative functions.** When `2 ≤ dim_ℝ E`, `0 < R`,
`0 < α`, and `dim_ℝ E ≤ α + 2`, any nonnegative function `u : E → ℝ` on `{x | R ≤ ‖x‖}` that is
continuous on `{x | R ≤ ‖x‖}`, `C²` and superharmonic on `{x | R < ‖x‖}`, and satisfies `c ≤ u x`
on `‖x‖ = R` obeys `c * (R / ‖x‖) ^ α ≤ u x` on `{x | R ≤ ‖x‖}`. -/
theorem rpow_le_of_exterior_laplacian_nonpos_of_nonneg (hd : 2 ≤ Module.finrank ℝ E)
    {R α c : ℝ} (hR : 0 < R) (hα : 0 < α) (hdα : (Module.finrank ℝ E : ℝ) ≤ α + 2)
    {u : E → ℝ}
    (hu_cont : ContinuousOn u {x : E | R ≤ ‖x‖})
    (hu_cd : ContDiffOn ℝ 2 u {x : E | R < ‖x‖})
    (hΔ : ∀ x : E, R < ‖x‖ → Δ u x ≤ 0)
    (hu_nn : ∀ x : E, R ≤ ‖x‖ → 0 ≤ u x)
    (hbdry : ∀ x : E, ‖x‖ = R → c ≤ u x) :
    ∀ x : E, R ≤ ‖x‖ → c * (R / ‖x‖) ^ α ≤ u x := by
  intro x hx
  rcases le_or_gt 0 c with hc | hc
  · have hcx : 0 ≤ c * R ^ α := mul_nonneg hc (Real.rpow_nonneg hR.le _)
    have hbdry' : ∀ y : E, ‖y‖ = R → (c * R ^ α) * R ^ (-α) ≤ u y := fun y hy ↦ by
      have hpow : R ^ α * R ^ (-α) = 1 := by
        rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
      rw [mul_assoc, hpow, mul_one]
      exact hbdry y hy
    have hinf : ∀ ε > 0, ∃ ρ₀ > R, ∀ y : E, ρ₀ ≤ ‖y‖ → -ε ≤ u y := fun ε hε ↦
      ⟨R + 1, lt_add_one R, fun y hy ↦ by linarith [hu_nn y (by linarith)]⟩
    have hres := rpow_le_of_exterior_laplacian_nonpos hd hR hα hdα hcx hu_cont hu_cd hΔ hbdry' hinf
      x hx
    have heq : (c * R ^ α) * ‖x‖ ^ (-α) = c * (R / ‖x‖) ^ α := by
      rw [Real.div_rpow hR.le (norm_nonneg x), div_eq_mul_inv, Real.rpow_neg (norm_nonneg x),
        mul_assoc]
    rwa [← heq]
  · have hpow_nn : 0 ≤ (R / ‖x‖) ^ α := Real.rpow_nonneg (div_nonneg hR.le (norm_nonneg x)) _
    exact (mul_nonpos_of_nonpos_of_nonneg hc.le hpow_nn).trans (hu_nn x hx)

end RadialPowerComparison

/-! ### Exterior connectedness and Newtonian decay lower bound (`dim_ℝ E ≥ 3`) -/

section ExteriorNewtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Connectedness of exterior open balls.** In dimension `2 ≤ dim_ℝ E`, the open exterior
`{x : E | R < ‖x‖}` is preconnected for every `R : ℝ`. -/
theorem isPreconnected_exterior_ball (hd : 2 ≤ Module.finrank ℝ E) (R : ℝ) :
    IsPreconnected {x : E | R < ‖x‖} := by
  rcases lt_or_ge R 0 with hR | hR
  · have huniv : {x : E | R < ‖x‖} = univ := by
      ext x
      simp [hR.trans_le (norm_nonneg x)]
    rw [huniv]
    exact isPreconnected_univ
  · have hrank : 1 < Module.rank ℝ E := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    have hprod : IsPreconnected (Ioi R ×ˢ sphere (0 : E) 1) :=
      (convex_Ioi R).isPreconnected.prod (isPreconnected_sphere hrank 0 1)
    have himg : (fun p : ℝ × E ↦ p.1 • p.2) '' (Ioi R ×ˢ sphere (0 : E) 1) =
        {x : E | R < ‖x‖} := by
      ext x
      constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩
        have ht0 : 0 ≤ t := hR.trans ht.le
        rw [mem_sphere_zero_iff_norm] at hθ
        simpa [norm_smul, Real.norm_of_nonneg ht0, hθ] using ht
      · intro hx
        have hx0 : 0 < ‖x‖ := hR.trans_lt hx
        refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
        · dsimp only
          rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    rw [← himg]
    exact hprod.image _ continuous_smul.continuousOn

/-- **Positive exterior Newtonian decay lower bound (`dim_ℝ E ≥ 3`).** If `3 ≤ dim_ℝ E`, `0 < R`,
`R < R₁`, `w : E → ℝ` is continuous on `{x | R ≤ ‖x‖}`, `C²` and superharmonic (`Δ w ≤ 0`) on
`{x | R < ‖x‖}`, nonnegative on `{x | R ≤ ‖x‖}`, and strictly positive at some point
`x₀` with `R < ‖x₀‖`, then there exists `δ > 0` such that
`δ * ‖x‖ ^ (2 - (dim_ℝ E : ℝ)) ≤ w x` for all `x` with `R₁ ≤ ‖x‖`. -/
theorem exists_pos_newtonian_le_of_exterior_laplacian_nonpos (hd : 3 ≤ Module.finrank ℝ E)
    {R R₁ : ℝ} (hR : 0 < R) (hRR₁ : R < R₁) {w : E → ℝ}
    (hw_cont : ContinuousOn w {x : E | R ≤ ‖x‖})
    (hw_cd : ContDiffOn ℝ 2 w {x : E | R < ‖x‖})
    (hΔ : ∀ x : E, R < ‖x‖ → Δ w x ≤ 0)
    (hw_nn : ∀ x : E, R ≤ ‖x‖ → 0 ≤ w x)
    (hx₀ : ∃ x₀ : E, R < ‖x₀‖ ∧ 0 < w x₀) :
    ∃ δ > 0, ∀ x : E, R₁ ≤ ‖x‖ → δ * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) ≤ w x := by
  have hd2 : 2 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hUopen : IsOpen {x : E | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hUconn : IsPreconnected {x : E | R < ‖x‖} := isPreconnected_exterior_ball hd2 R
  obtain ⟨x₀, hx₀R, hx₀pos⟩ := hx₀
  have hw_pos : ∀ x : E, R < ‖x‖ → 0 < w x := by
    intro x hx
    by_contra! hle
    have hwx0 : w x = 0 := le_antisymm hle (hw_nn x hx.le)
    have hmin : IsMinOn w {y : E | R < ‖y‖} x := fun y hy ↦ by
      rw [mem_ofPred_eq, hwx0]
      exact hw_nn y hy.le
    have heq := eqOn_const_of_laplacian_nonpos_of_isMinOn hUopen hx hUconn
      (fun y hy ↦ hw_cd.contDiffAt (hUopen.mem_nhds hy)) hΔ hmin
    have hx₀_eq := heq hx₀R
    rw [Function.const_apply, hwx0] at hx₀_eq
    linarith
  have hR₁ : 0 < R₁ := hR.trans hRR₁
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hne_sph : (sphere (0 : E) R₁).Nonempty := by
    refine ⟨(R₁ / ‖e‖) • e, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR₁.le (norm_nonneg e)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
  have hsph_sub : sphere (0 : E) R₁ ⊆ {x : E | R ≤ ‖x‖} := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm] at hx
    rw [mem_ofPred_eq, hx]
    exact hRR₁.le
  obtain ⟨x₁, hx₁_sph, hx₁_min⟩ :=
    (isCompact_sphere (0 : E) R₁).exists_isMinOn hne_sph (hw_cont.mono hsph_sub)
  have hx₁_norm : ‖x₁‖ = R₁ := mem_sphere_zero_iff_norm.mp hx₁_sph
  have hw_x₁_pos : 0 < w x₁ := hw_pos x₁ (hx₁_norm ▸ hRR₁)
  let α : ℝ := (Module.finrank ℝ E : ℝ) - 2
  have hα : 0 < α := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    dsimp [α]
    linarith
  have hdα : (Module.finrank ℝ E : ℝ) ≤ α + 2 := by
    dsimp [α]
    linarith
  refine ⟨w x₁ * R₁ ^ α, mul_pos hw_x₁_pos (Real.rpow_pos_of_pos hR₁ _), ?_⟩
  have hsub₁ : {x : E | R₁ ≤ ‖x‖} ⊆ {x : E | R ≤ ‖x‖} := fun x hx ↦ hRR₁.le.trans hx
  have hsub₂ : {x : E | R₁ < ‖x‖} ⊆ {x : E | R < ‖x‖} := fun x hx ↦ hRR₁.trans hx
  have hres := rpow_le_of_exterior_laplacian_nonpos hd2 hR₁ hα hdα
    (mul_pos hw_x₁_pos (Real.rpow_pos_of_pos hR₁ _)).le
    (hw_cont.mono hsub₁) (hw_cd.mono hsub₂)
    (fun x hx ↦ hΔ x (hsub₂ hx))
    (fun x hx ↦ by
      have hpow : R₁ ^ α * R₁ ^ (-α) = 1 := by
        rw [← Real.rpow_add hR₁, add_neg_cancel, Real.rpow_zero]
      rw [mul_assoc, hpow, mul_one]
      exact hx₁_min (mem_sphere_zero_iff_norm.mpr hx))
    (fun ε hε ↦ ⟨R₁ + 1, lt_add_one R₁, fun x hx ↦ by
      linarith [hw_nn x (hRR₁.le.trans (by linarith))]⟩)
  intro x hx
  simpa [α, show -((Module.finrank ℝ E : ℝ) - 2) = 2 - (Module.finrank ℝ E : ℝ) by ring] using
    hres x hx

end ExteriorNewtonian

/-! ### Two-dimensional punctured and entire superharmonic Liouville theorems -/

section PlanarLiouville

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Two-dimensional punctured superharmonic Liouville theorem.** If `dim_ℝ E = 2` and `u : E → ℝ`
is continuous on `E`, `C²` and superharmonic (`Δ u ≤ 0`) on `{0}ᶜ`, and bounded below on `E`,
then `u` is constant (`u x = u 0` for all `x`). -/
theorem eq_const_of_finrank_two_of_laplacian_nonpos_compl
    [MeasurableSpace E] [BorelSpace E] (hd : Module.finrank ℝ E = 2) {u : E → ℝ}
    (hu_cont : Continuous u) (hu_cd : ContDiffOn ℝ 2 u ({0}ᶜ : Set E))
    (hΔ : ∀ x : E, x ≠ 0 → Δ u x ≤ 0) (hbdd : BddBelow (range u)) :
    ∀ x : E, u x = u 0 := by
  have hd2 : 2 ≤ Module.finrank ℝ E := hd.ge
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ y : E, M ≤ u y := fun y ↦ hM (mem_range_self y)
  have hu_ge : ∀ x : E, u 0 ≤ u x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact le_rfl
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp
      ((Metric.tendsto_nhds.mp (hu_cont.continuousAt (x := 0))) δ hδ)
    set r : ℝ := min (r₁ / 2) (‖x‖ / 2)
    have hr : 0 < r := lt_min (half_pos hr₁) (half_pos (norm_pos_iff.mpr hx0))
    have hrx : r < ‖x‖ := (min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hx0))
    have hrr₁ : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
    have hlog_comp : ∀ ε > 0, (u 0 - δ) - ε * Real.log (‖x‖ / r) ≤ u x := by
      intro ε hε
      let v : E → ℝ := fun y ↦ (u 0 - δ) - ε * Real.log (‖y‖ / r)
      have hv_cont : ContinuousOn v {y : E | r ≤ ‖y‖} := fun y hy ↦ by
        have hny : ‖y‖ / r ≠ 0 := (div_pos (hr.trans_le hy) hr).ne'
        exact (continuousAt_const.sub (continuousAt_const.mul
          ((continuous_norm.continuousAt.div_const r).log hny))).continuousWithinAt
      have hv_cd : ContDiffOn ℝ 2 v {y : E | r < ‖y‖} := fun y hy ↦ by
        have hy0 : y ≠ 0 := norm_pos_iff.mp (hr.trans hy)
        have hny : ‖y‖ / r ≠ 0 := (div_pos (hr.trans hy) hr).ne'
        exact (contDiffAt_const.sub (contDiffAt_const.mul
          ((Real.contDiffAt_log.mpr hny).comp y
            ((contDiffAt_norm ℝ hy0).div_const r)))).contDiffWithinAt
      have hΔv : ∀ y : E, r < ‖y‖ → Δ u y ≤ Δ v y := fun y hy ↦ by
        have hy0 : y ≠ 0 := norm_pos_iff.mp (hr.trans hy)
        let w : E → ℝ :=
          (fun _ : E ↦ u 0 - δ + ε * Real.log r) + fun z : E ↦ (-ε) • Real.log ‖z‖
        have hw_eq : v =ᶠ[𝓝 y] w := by
          filter_upwards [eventually_ne_nhds hy0] with z hz
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          simp only [v, w, Pi.add_apply, smul_eq_mul, Real.log_div hz_pos.ne' hr.ne']
          ring
        have hcd_log : ContDiffAt ℝ 2 (fun z : E ↦ Real.log ‖z‖) y :=
          (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hy0)).comp y (contDiffAt_norm ℝ hy0)
        have hΔw : Δ w y = 0 := by
          dsimp only [w]
          have hsmul : Δ (fun z : E ↦ (-ε) • Real.log ‖z‖) y =
              (-ε) • Δ (fun z : E ↦ Real.log ‖z‖) y :=
            laplacian_smul (-ε) hcd_log
          rw [contDiffAt_const.laplacian_add (hcd_log.const_smul (-ε)), laplacian_const,
            Pi.zero_apply, zero_add, hsmul, laplacian_log_norm_of_ne hy0, hd]
          simp
        rw [(laplacian_congr_nhds hw_eq).eq_of_nhds, hΔw]
        exact hΔ y hy0
      have hv_bdry : ∀ y : E, ‖y‖ = r → v y ≤ u y := fun y hy ↦ by
        have hy_ball : y ∈ ball (0 : E) r₁ := mem_ball_zero_iff.mpr (hy ▸ hrr₁)
        have hdist : dist (u y) (u 0) < δ := hball hy_ball
        rw [Real.dist_eq] at hdist
        have huy : u 0 - δ ≤ u y := by linarith [(abs_lt.mp hdist).1]
        simpa [v, hy, div_self hr.ne', Real.log_one] using huy
      have hv_inf : ∀ η > 0, ∃ ρ₀ > r, ∀ y : E, ρ₀ ≤ ‖y‖ → v y - η ≤ u y := fun η _ ↦ by
        let ρ₀ : ℝ := max (r + 1) (r * Real.exp ((u 0 - δ - η - M) / ε))
        refine ⟨ρ₀, (lt_add_one r).trans_le (le_max_left _ _), fun y hy ↦ ?_⟩
        have hy_exp : r * Real.exp ((u 0 - δ - η - M) / ε) ≤ ‖y‖ := (le_max_right _ _).trans hy
        have hdiv : Real.exp ((u 0 - δ - η - M) / ε) ≤ ‖y‖ / r :=
          (le_div_iff₀ hr).mpr (by linarith)
        have hlog : (u 0 - δ - η - M) / ε ≤ Real.log (‖y‖ / r) := by
          rw [← Real.log_exp ((u 0 - δ - η - M) / ε)]
          exact Real.log_le_log (Real.exp_pos _) hdiv
        have hmul : u 0 - δ - η - M ≤ ε * Real.log (‖y‖ / r) :=
          (div_le_iff₀' hε).mp hlog
        have hMy : M ≤ u y := hM' y
        dsimp [v]
        linarith
      exact le_of_exterior_laplacian_le hr hu_cont.continuousOn hv_cont
        (hu_cd.mono fun y hy ↦ norm_pos_iff.mp (hr.trans hy)) hv_cd hΔv hv_bdry hv_inf x hrx.le
    have hlim : Tendsto (fun ε : ℝ ↦ (u 0 - δ) - ε * Real.log (‖x‖ / r)) (𝓝[>] 0)
        (𝓝 (u 0 - δ)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε * Real.log (‖x‖ / r)) (𝓝 0) (𝓝 0) := by
        simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const (Real.log (‖x‖ / r)))
      simpa using (tendsto_const_nhds.sub (h0.mono_left nhdsWithin_le_nhds))
    have hle_lim : u 0 - δ ≤ u x :=
      le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (.of_forall fun ε hε ↦ hlog_comp ε hε))
    linarith
  intro x
  have hmean : sphericalMean u ‖x‖ 0 ≤ u 0 :=
    sphericalMean_le_of_laplacian_nonpos_compl hd2 hu_cd hu_cont.continuousAt
      (fun y hy ↦ hΔ y hy) (norm_nonneg x)
  let g : sphere (0 : E) 1 → ℝ := fun θ ↦ u (0 + ‖x‖ • (θ : E)) - u 0
  have hg_cont : Continuous g :=
    (hu_cont.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).sub
      continuous_const
  have hg_nn : ∀ θ : sphere (0 : E) 1, 0 ≤ g θ := fun θ ↦ sub_nonneg.mpr (hu_ge _)
  have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
  have hint_u : Integrable (fun θ : sphere (0 : E) 1 ↦ u (0 + ‖x‖ • (θ : E)))
      (volume : Measure E).toSphere :=
    (hu_cont.comp (continuous_const.add (continuous_const.smul
      continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg_int : Integrable g (volume : Measure E).toSphere :=
    hint_u.sub (integrable_const (u 0))
  have havg_le : ⨍ θ : sphere (0 : E) 1, g θ ∂(volume : Measure E).toSphere ≤ 0 := by
    have hsub : ⨍ θ : sphere (0 : E) 1, g θ ∂(volume : Measure E).toSphere =
        sphericalMean u ‖x‖ 0 - u 0 := by
      rw [← sphericalMean_const (E := E) (u 0) ‖x‖ 0, sphericalMean_def, sphericalMean_def,
        ← average_fun_sub hint_u (integrable_const _)]
    rw [hsub]
    linarith
  have hvol_pos : 0 < (volume : Measure E).toSphere.real univ := measureReal_univ_pos
  have hint_le : ∫ θ : sphere (0 : E) 1, g θ ∂(volume : Measure E).toSphere ≤ 0 := by
    rw [average_eq, smul_eq_mul] at havg_le
    exact nonpos_of_mul_nonpos_right havg_le (inv_pos.mpr hvol_pos)
  have hint_zero : ∫ θ : sphere (0 : E) 1, g θ ∂(volume : Measure E).toSphere = 0 :=
    le_antisymm hint_le (integral_nonneg hg_nn)
  have hg_ae : g =ᵐ[(volume : Measure E).toSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hint_zero
  have hg_eq : g = 0 :=
    ((hg_cont.ae_eq_iff_eq (volume : Measure E).toSphere continuous_const).mp hg_ae)
  rcases eq_or_ne x 0 with rfl | hx0
  · rfl
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let θ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']⟩
  have hθ0 : g θ = 0 := congrFun hg_eq θ
  dsimp [g, θ] at hθ0
  rw [zero_add, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul] at hθ0
  linarith

/-- **Two-dimensional entire superharmonic Liouville theorem.** If `dim_ℝ E = 2` and `u : E → ℝ`
is globally `C²`, superharmonic (`Δ u ≤ 0`) everywhere, and bounded below on `E`, then `u` is
constant (`u x = u 0` for all `x`). -/
theorem eq_const_of_finrank_two_of_laplacian_nonpos
    (hd : Module.finrank ℝ E = 2) {u : E → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (hΔ : ∀ x : E, Δ u x ≤ 0) (hbdd : BddBelow (range u)) :
    ∀ x : E, u x = u 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact eq_const_of_finrank_two_of_laplacian_nonpos_compl hd hu_cd.continuous
    hu_cd.contDiffOn (fun x _ ↦ hΔ x) hbdd

end PlanarLiouville

/-! ### Concrete `[Nontrivial]` witnesses and sharpness counterexamples -/

section Witnesses

/-- **Three-dimensional exterior Newtonian non-vacuity witness.** On `EuclideanSpace ℝ (Fin 3)`
with `R = 1 < 2 = R₁`, `u x = ‖x‖ ^ (-1 : ℝ)` is continuous on `{1 ≤ ‖x‖}`, `C²` and harmonic on
`{1 < ‖x‖}`, nonnegative on `{1 ≤ ‖x‖}`, strictly positive at `x₀ = EuclideanSpace.single 0 2`,
and satisfies the positive exterior Newtonian decay lower bound given by
`PaperLib.InnerProductSpace.exists_pos_newtonian_le_of_exterior_laplacian_nonpos`. -/
private theorem newtonian_exterior_witness_fin3 :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ (-1 : ℝ)
    ContinuousOn u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) ≤ ‖x‖} ∧
      ContDiffOn ℝ 2 u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) < ‖x‖} ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), (1 : ℝ) < ‖x‖ → Δ u x ≤ 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), (1 : ℝ) ≤ ‖x‖ → 0 ≤ u x) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 3), (1 : ℝ) < ‖x₀‖ ∧ 0 < u x₀) ∧
      ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 3), (2 : ℝ) ≤ ‖x‖ →
        δ * ‖x‖ ^ (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) ≤ u x := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ (-1 : ℝ)
  have hcont : ContinuousOn u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) ≤ ‖x‖} := fun x hx ↦
    (continuous_norm.continuousAt.rpow_const
      (Or.inl (by change (1 : ℝ) ≤ ‖x‖ at hx; linarith))).continuousWithinAt
  have hcd : ContDiffOn ℝ 2 u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) < ‖x‖} := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by change (1 : ℝ) < ‖x‖ at hx; linarith)
    exact ((contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)).contDiffWithinAt
  have hΔu : ∀ x : EuclideanSpace ℝ (Fin 3), (1 : ℝ) < ‖x‖ → Δ u x ≤ 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show u = fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ) from rfl,
      laplacian_norm_rpow_of_ne (-1) hx0, finrank_euclideanSpace_fin]
    norm_num
  have hnn : ∀ x : EuclideanSpace ℝ (Fin 3), (1 : ℝ) ≤ ‖x‖ → 0 ≤ u x := fun x _ ↦
    Real.rpow_nonneg (norm_nonneg x) _
  have hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin 3), (1 : ℝ) < ‖x₀‖ ∧ 0 < u x₀ := by
    refine ⟨EuclideanSpace.single 0 2, ?_, ?_⟩
    · simp [PiLp.norm_single]
    · simp [u, PiLp.norm_single, Real.rpow_neg_one]
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
  exact ⟨hcont, hcd, hΔu, hnn, hx₀,
    exists_pos_newtonian_le_of_exterior_laplacian_nonpos hdim zero_lt_one one_lt_two
      hcont hcd hΔu hnn hx₀⟩

/-- **Planar exterior non-constant superharmonic counterexample.** On `EuclideanSpace ℝ (Fin 2)`,
`u x = 1 - ‖x‖ ^ (-1 : ℝ)` is continuous on `{1 ≤ ‖x‖}`, `C²` and strictly superharmonic
(`Δ u x = -‖x‖ ^ (-3 : ℝ) < 0`) on `{1 < ‖x‖}`, bounded below by `0` on `{1 ≤ ‖x‖}`, and
non-constant on `{1 < ‖x‖}`. Thus the punctured-plane hypothesis on `{0}ᶜ` in
`PaperLib.InnerProductSpace.eq_const_of_finrank_two_of_laplacian_nonpos_compl` cannot be weakened
to an exterior domain `{1 < ‖x‖}`. -/
theorem exterior_superharmonic_nonconst_counterexample_fin2 :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ (-1 : ℝ)
    ContinuousOn u {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≤ ‖x‖} ∧
      ContDiffOn ℝ 2 u {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) < ‖x‖} ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), (1 : ℝ) < ‖x‖ → Δ u x < 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ≤ ‖x‖ → 0 ≤ u x) ∧
      BddBelow (u '' {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≤ ‖x‖}) ∧
      ∃ x y : EuclideanSpace ℝ (Fin 2), (1 : ℝ) < ‖x‖ ∧ (1 : ℝ) < ‖y‖ ∧ u x ≠ u y := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ (-1 : ℝ)
  have hcont : ContinuousOn u {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≤ ‖x‖} := fun x hx ↦
    (continuousAt_const.sub (continuous_norm.continuousAt.rpow_const
      (Or.inl (by change (1 : ℝ) ≤ ‖x‖ at hx; linarith)))).continuousWithinAt
  have hcd : ContDiffOn ℝ 2 u {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) < ‖x‖} := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by change (1 : ℝ) < ‖x‖ at hx; linarith)
    exact (contDiffAt_const.sub ((contDiffAt_norm ℝ hx0).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hx0))).contDiffWithinAt
  have hΔ : ∀ x : EuclideanSpace ℝ (Fin 2), (1 : ℝ) < ‖x‖ → Δ u x < 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hpow : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ (-1 : ℝ)) x :=
      (contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)
    have hsub : Δ u x = Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x -
        Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ (-1 : ℝ)) x :=
      contDiffAt_const.laplacian_sub hpow
    rw [hsub, laplacian_const, Pi.zero_apply, zero_sub, laplacian_norm_rpow_of_ne (-1) hx0,
      finrank_euclideanSpace_fin]
    norm_num
    exact pow_pos (by linarith) 3
  have hnn : ∀ x : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ≤ ‖x‖ → 0 ≤ u x := fun x hx ↦ by
    have hle : ‖x‖ ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ hx
    dsimp [u]
    linarith
  refine ⟨hcont, hcd, hΔ, hnn, ⟨0, fun _ ⟨x, hx, hux⟩ ↦ hux ▸ hnn x hx⟩,
    EuclideanSpace.single 0 2, EuclideanSpace.single 0 4, ?_, ?_, ?_⟩
  · simp [PiLp.norm_single]
  · simp [PiLp.norm_single]
  · simp [PiLp.norm_single, Real.rpow_neg_one]

/-- **Sharpness of `0 ≤ c` in `PaperLib.InnerProductSpace.rpow_le_of_exterior_laplacian_nonpos`.**
On `EuclideanSpace ℝ (Fin 3)` with `R = 1`, `α = 2` (`3 ≤ 2 + 2`), and `c = -1 < 0`, the function
`u x = -‖x‖ ^ (-1 : ℝ)` satisfies every hypothesis of
`PaperLib.InnerProductSpace.rpow_le_of_exterior_laplacian_nonpos` except `0 ≤ c`, yet fails
`c * ‖x‖ ^ (-α) ≤ u x` at `x = EuclideanSpace.single 0 2` (where
`u x = -1 / 2 < -1 / 4 = c * ‖x‖ ^ (-2)`). -/
theorem rpow_neg_coeff_counterexample_fin3 :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(‖x‖ ^ (-1 : ℝ))
    ContinuousOn u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) ≤ ‖x‖} ∧
      ContDiffOn ℝ 2 u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) < ‖x‖} ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), (1 : ℝ) < ‖x‖ → Δ u x ≤ 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → (-1 : ℝ) * (1 : ℝ) ^ (-2 : ℝ) ≤ u x) ∧
      (∀ ε > 0, ∃ ρ₀ > (1 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 3), ρ₀ ≤ ‖x‖ → -ε ≤ u x) ∧
      ∃ x : EuclideanSpace ℝ (Fin 3), (1 : ℝ) ≤ ‖x‖ ∧ u x < (-1 : ℝ) * ‖x‖ ^ (-2 : ℝ) := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(‖x‖ ^ (-1 : ℝ))
  have hcont : ContinuousOn u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) ≤ ‖x‖} := fun x hx ↦
    (continuous_norm.continuousAt.rpow_const
      (Or.inl (by change (1 : ℝ) ≤ ‖x‖ at hx; linarith))).neg.continuousWithinAt
  have hcd : ContDiffOn ℝ 2 u {x : EuclideanSpace ℝ (Fin 3) | (1 : ℝ) < ‖x‖} := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by change (1 : ℝ) < ‖x‖ at hx; linarith)
    exact ((contDiffAt_norm ℝ hx0).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hx0)).neg.contDiffWithinAt
  have hΔ : ∀ x : EuclideanSpace ℝ (Fin 3), (1 : ℝ) < ‖x‖ → Δ u x ≤ 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show u = -(fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ)) from rfl,
      laplacian_neg, Pi.neg_apply, laplacian_norm_rpow_of_ne (-1) hx0, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨hcont, hcd, hΔ, ?_, ?_, EuclideanSpace.single 0 2, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro ε hε
    refine ⟨max 2 (1 / ε), by linarith [le_max_left 2 (1 / ε)], fun x hx ↦ ?_⟩
    have hxε : 1 / ε ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hx0 : 0 < ‖x‖ := by linarith [(le_max_left 2 (1 / ε)).trans hx]
    have hinv : ‖x‖⁻¹ ≤ ε := by
      rw [inv_le_comm₀ hx0 hε, ← one_div]
      exact hxε
    dsimp [u]
    rw [Real.rpow_neg_one]
    linarith
  · simp [PiLp.norm_single]
  · simp [PiLp.norm_single, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg zero_le_two]
    norm_num

end Witnesses

end PaperLib.InnerProductSpace

end
