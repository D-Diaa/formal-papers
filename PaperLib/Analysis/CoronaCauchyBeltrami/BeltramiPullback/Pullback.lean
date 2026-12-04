module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus

import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Beltrami Pullback Calculus and Open-Cover Gluing

This module develops the pointwise Beltrami pullback operator `Complex.beltramiPullback` (`F^* μ`),
its sharp Möbius disk contraction bounds via `TauCeti.pseudoHyperbolicExpr`, the division-free
almost-everywhere Beltrami intertwining predicate `Complex.SatisfiesBeltramiPullback`, and
countable open-cover piecewise gluing modulo planar Lebesgue-null sets.

## Main declarations

- `Complex.beltramiPullback`, `Complex.beltramiPullback_of_differentiableAt`,
  `Complex.norm_beltramiPullback_of_differentiableAt`,
  `Complex.wirtingerDeriv_add_mul_conj_ne_zero_of_complexJacobian_pos`,
  `Complex.norm_beltramiPullback_lt_one_of_complexJacobian_pos`,
  `Complex.norm_beltramiPullback_le_of_complexJacobian_pos`: pointwise Beltrami pullback `F^* μ`,
  holomorphic specialization, nonvanishing denominator under `J_F > 0`, and sharp Möbius disk
  contraction.
- `Complex.SatisfiesBeltramiPullback`, `Complex.beltramiPullback_intertwining_iff_of_ne_zero`,
  `Complex.satisfiesBeltramiPullback_iff_ae_eq_beltramiPullback`,
  `Complex.wirtingerDerivBar_comp_eq_mul_of_intertwining`,
  `Complex.satisfiesBeltramiPullback_piecewise_of_isOpen_cover`: division-free almost-everywhere
  Beltrami intertwining, chain-rule compatibility, positive and negative witnesses, and countable
  open-cover piecewise gluing modulo Lebesgue-null sets.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory
open scoped ComplexConjugate Topology

section BeltramiPullbackOperator

/-- Pointwise Beltrami pullback `(F^* μ)(z)` for arbitrary maps `μ, F : ℂ → ℂ` at `z ∈ ℂ`,
defined by `(∂_{\bar z} F(z) + μ(F(z)) * conj(∂_z F(z))) / (∂_z F(z) + μ(F(z)) *
conj(∂_{\bar z} F(z)))` and evaluating to `0` when the denominator vanishes. -/
noncomputable def beltramiPullback (μ F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (planarWirtingerDerivBar F z + μ (F z) * conj (planarWirtingerDeriv F z)) /
    (planarWirtingerDeriv F z + μ (F z) * conj (planarWirtingerDerivBar F z))

/-- Pointwise evaluation formula for `Complex.beltramiPullback`. -/
@[grind =]
lemma beltramiPullback_apply (μ F : ℂ → ℂ) (z : ℂ) :
    beltramiPullback μ F z =
      (planarWirtingerDerivBar F z + μ (F z) * conj (planarWirtingerDeriv F z)) /
        (planarWirtingerDeriv F z + μ (F z) * conj (planarWirtingerDerivBar F z)) := rfl

/-- Explicit function-level formula for `Complex.beltramiPullback`. -/
lemma beltramiPullback_def (μ F : ℂ → ℂ) :
    beltramiPullback μ F = fun z ↦
      (planarWirtingerDerivBar F z + μ (F z) * conj (planarWirtingerDeriv F z)) /
        (planarWirtingerDeriv F z + μ (F z) * conj (planarWirtingerDerivBar F z)) := rfl

/-- Whenever `μ (F z) = 0`, `(F^* μ)(z)` reduces to the Beltrami coefficient `beltramiCoeff F z`. -/
theorem beltramiPullback_of_apply_eq_zero {μ F : ℂ → ℂ} {z : ℂ} (hμ : μ (F z) = 0) :
    beltramiPullback μ F z = beltramiCoeff F z := by
  rw [beltramiPullback_apply, hμ, zero_mul, zero_mul, add_zero, add_zero, beltramiCoeff_apply]

/-- Pulling back the zero dilatation along `F` yields `beltramiCoeff F`. -/
@[simp]
theorem beltramiPullback_zero_left (F : ℂ → ℂ) (z : ℂ) :
    beltramiPullback 0 F z = beltramiCoeff F z :=
  beltramiPullback_of_apply_eq_zero rfl

/-- Pulling back `μ` along the identity map `w ↦ w` returns `μ`. -/
@[simp]
theorem beltramiPullback_id_right (μ : ℂ → ℂ) (z : ℂ) :
    beltramiPullback μ (fun w : ℂ ↦ w) z = μ z := by
  simp [beltramiPullback_apply]

/-- At a complex-differentiable point `z` of `F`, the Beltrami pullback simplifies to
`(F^* μ)(z) = μ(F(z)) * (conj (deriv F z) / deriv F z)`. -/
theorem beltramiPullback_of_differentiableAt {μ F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) :
    beltramiPullback μ F z = μ (F z) * (conj (deriv F z) / deriv F z) := by
  rw [beltramiPullback_apply, planarWirtingerDeriv_of_differentiableAt hF,
    planarWirtingerDerivBar_of_differentiableAt hF, map_zero, mul_zero, zero_add, add_zero,
    mul_div_assoc]

/-- At a conformal point `z` where `F` is complex-differentiable with `deriv F z ≠ 0`, the
Beltrami pullback preserves the modulus of `μ (F z)`: `‖(F^* μ)(z)‖ = ‖μ (F z)‖`. -/
theorem norm_beltramiPullback_of_differentiableAt {μ F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (hd : deriv F z ≠ 0) :
    ‖beltramiPullback μ F z‖ = ‖μ (F z)‖ := by
  rw [beltramiPullback_of_differentiableAt hF, norm_mul, norm_div, norm_conj,
    div_self (norm_pos_iff.mpr hd).ne', mul_one]

private lemma mobius_disk_contraction_aux {ζ u : ℂ} {k₁ k₂ : ℝ} (hζ_lt : ‖ζ‖ < 1)
    (hu_le : ‖u‖ ≤ k₂) (hk₂ : k₂ < 1) (hζ_le : ‖ζ‖ ≤ k₁) (hk₁ : k₁ < 1) :
    ‖(ζ + u) / (1 + u * conj ζ)‖ ≤ (k₁ + k₂) / (1 + k₁ * k₂) := by
  have ha0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hb0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hk₁0 : 0 ≤ k₁ := ha0.trans hζ_le
  have hk₂0 : 0 ≤ k₂ := hb0.trans hu_le
  have hu_lt : ‖u‖ < 1 := hu_le.trans_lt hk₂
  have h1 : ‖(ζ + u) / (1 + u * conj ζ)‖ ≤ (‖ζ‖ + ‖u‖) / (1 + ‖ζ‖ * ‖u‖) := by
    have htri := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul_of_norm_lt_one hu_lt
      (by simpa using hζ_lt : ‖-ζ‖ < 1)
    rw [TauCeti.pseudoHyperbolicExpr_def, sub_neg_eq_add, map_neg, neg_mul, sub_neg_eq_add,
      add_comm u ζ, mul_comm (conj ζ) u, norm_neg, add_comm ‖u‖ ‖ζ‖, mul_comm ‖u‖ ‖ζ‖] at htri
    exact htri
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmono : (k₁ + k₂) * (1 + ‖ζ‖ * ‖u‖) - (‖ζ‖ + ‖u‖) * (1 + k₁ * k₂) =
      (k₁ - ‖ζ‖) * (1 - k₂ * ‖u‖) + (k₂ - ‖u‖) * (1 - k₁ * ‖ζ‖) := by ring
  have hp1 : 0 ≤ (k₁ - ‖ζ‖) * (1 - k₂ * ‖u‖) := mul_nonneg (by linarith) (by nlinarith)
  have hp2 : 0 ≤ (k₂ - ‖u‖) * (1 - k₁ * ‖ζ‖) := mul_nonneg (by linarith) (by nlinarith)
  linarith

/-- If `‖μ (F z)‖ < 1` and `0 < complexJacobian F z`, then the denominator
`∂_z F(z) + μ(F z) * conj(∂_{\bar z} F(z))` of `beltramiPullback` is nonzero. -/
theorem wirtingerDeriv_add_mul_conj_ne_zero_of_complexJacobian_pos {μ F : ℂ → ℂ} {z : ℂ}
    (hμ : ‖μ (F z)‖ < 1) (hJ : 0 < complexJacobian F z) :
    planarWirtingerDeriv F z + μ (F z) * conj (planarWirtingerDerivBar F z) ≠ 0 := fun h0 ↦ by
  rw [complexJacobian_apply] at hJ
  have hp_pos : 0 < ‖planarWirtingerDeriv F z‖ := by
    nlinarith [sq_nonneg ‖planarWirtingerDerivBar F z‖, norm_nonneg (planarWirtingerDeriv F z)]
  have hq_lt : ‖planarWirtingerDerivBar F z‖ < ‖planarWirtingerDeriv F z‖ := by
    nlinarith [norm_nonneg (planarWirtingerDerivBar F z), norm_nonneg (planarWirtingerDeriv F z)]
  have heq : planarWirtingerDeriv F z = -(μ (F z) * conj (planarWirtingerDerivBar F z)) :=
    eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖planarWirtingerDeriv F z‖ = ‖μ (F z)‖ * ‖planarWirtingerDerivBar F z‖ := by
    rw [heq, norm_neg, norm_mul, norm_conj]
  nlinarith [norm_nonneg (planarWirtingerDerivBar F z), norm_nonneg (μ (F z))]

private lemma beltramiPullback_eq_mobius_of_planarWirtingerDeriv_ne_zero {μ F : ℂ → ℂ} {z : ℂ}
    (hp : planarWirtingerDeriv F z ≠ 0) :
    beltramiPullback μ F z =
      (beltramiCoeff F z +
        μ (F z) * (conj (planarWirtingerDeriv F z) / planarWirtingerDeriv F z)) /
        (1 + (μ (F z) * (conj (planarWirtingerDeriv F z) / planarWirtingerDeriv F z)) *
          conj (beltramiCoeff F z)) := by
  have hpc : conj (planarWirtingerDeriv F z) ≠ 0 := map_ne_zero_iff _ conjCLE.injective |>.mpr hp
  rw [beltramiPullback_apply, beltramiCoeff_apply, map_div₀]
  field_simp [hp, hpc]

/-- If `‖μ (F z)‖ < 1` and `0 < complexJacobian F z`, then `‖(F^* μ)(z)‖ < 1`. -/
theorem norm_beltramiPullback_lt_one_of_complexJacobian_pos {μ F : ℂ → ℂ} {z : ℂ}
    (hμ : ‖μ (F z)‖ < 1) (hJ : 0 < complexJacobian F z) : ‖beltramiPullback μ F z‖ < 1 := by
  have hJ' := hJ
  rw [complexJacobian_apply] at hJ'
  have hp_pos : 0 < ‖planarWirtingerDeriv F z‖ := by
    nlinarith [sq_nonneg ‖planarWirtingerDerivBar F z‖, norm_nonneg (planarWirtingerDeriv F z)]
  rw [beltramiPullback_eq_mobius_of_planarWirtingerDeriv_ne_zero (norm_pos_iff.mp hp_pos)]
  let ζ := beltramiCoeff F z
  let u := μ (F z) * (conj (planarWirtingerDeriv F z) / planarWirtingerDeriv F z)
  have hζ_lt : ‖ζ‖ < 1 := by
    change ‖beltramiCoeff F z‖ < 1
    rw [beltramiCoeff_apply, norm_div, div_lt_one hp_pos]
    nlinarith [norm_nonneg (planarWirtingerDerivBar F z)]
  have hu_lt : ‖u‖ < 1 := by
    dsimp [u]
    rw [norm_mul, norm_div, norm_conj, div_self hp_pos.ne', mul_one]
    exact hμ
  have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hu_lt
    (by simpa using hζ_lt : ‖-ζ‖ < 1)
  rw [TauCeti.pseudoHyperbolicExpr_def, sub_neg_eq_add, map_neg, neg_mul, sub_neg_eq_add,
    add_comm u ζ, mul_comm (conj ζ) u] at hlt
  exact hlt

/-- Sharp Möbius disk contraction bound for `beltramiPullback`: if `‖μ (F z)‖ ≤ k₂ < 1`,
`‖∂_{\bar z} F(z)‖ ≤ k₁ * ‖∂_z F(z)‖` with `k₁ < 1`, and `0 < complexJacobian F z`, then
`‖(F^* μ)(z)‖ ≤ (k₁ + k₂) / (1 + k₁ * k₂) < 1`. -/
theorem norm_beltramiPullback_le_of_complexJacobian_pos {μ F : ℂ → ℂ} {z : ℂ} {k₁ k₂ : ℝ}
    (hμ : ‖μ (F z)‖ ≤ k₂) (hk₂ : k₂ < 1)
    (hF : ‖planarWirtingerDerivBar F z‖ ≤ k₁ * ‖planarWirtingerDeriv F z‖) (hk₁ : k₁ < 1)
    (hJ : 0 < complexJacobian F z) :
    ‖beltramiPullback μ F z‖ ≤ (k₁ + k₂) / (1 + k₁ * k₂) := by
  have hJ' := hJ
  rw [complexJacobian_apply] at hJ'
  have hp_pos : 0 < ‖planarWirtingerDeriv F z‖ := by
    nlinarith [sq_nonneg ‖planarWirtingerDerivBar F z‖, norm_nonneg (planarWirtingerDeriv F z)]
  rw [beltramiPullback_eq_mobius_of_planarWirtingerDeriv_ne_zero (norm_pos_iff.mp hp_pos)]
  refine mobius_disk_contraction_aux ?_ ?_ hk₂ ?_ hk₁
  · rw [beltramiCoeff_apply, norm_div, div_lt_one hp_pos]
    nlinarith [norm_nonneg (planarWirtingerDerivBar F z)]
  · simpa [norm_div, div_self hp_pos.ne'] using hμ
  · rwa [beltramiCoeff_apply, norm_div, div_le_iff₀ hp_pos]

end BeltramiPullbackOperator

section BeltramiPullbackGluing

/-- Division-free almost-everywhere Beltrami pullback intertwining predicate on `U ⊆ ℂ` for
arbitrary maps `μ₁, μ₂, F : ℂ → ℂ`: for almost every `z ∈ U` with respect to planar Lebesgue
measure, `∂_{\bar z} F(z) + μ₂(F(z)) * conj(∂_z F(z)) =
μ₁(z) * (∂_z F(z) + μ₂(F(z)) * conj(∂_{\bar z} F(z)))`. -/
def SatisfiesBeltramiPullback (μ₁ μ₂ F : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ᵐ z : ℂ ∂volume.restrict U,
    planarWirtingerDerivBar F z + μ₂ (F z) * conj (planarWirtingerDeriv F z) =
      μ₁ z * (planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z))

/-- Definitional characterization of `Complex.SatisfiesBeltramiPullback`. -/
@[simp, grind =]
lemma satisfiesBeltramiPullback_iff {μ₁ μ₂ F : ℂ → ℂ} {U : Set ℂ} :
    SatisfiesBeltramiPullback μ₁ μ₂ F U ↔
      ∀ᵐ z : ℂ ∂volume.restrict U,
        planarWirtingerDerivBar F z + μ₂ (F z) * conj (planarWirtingerDeriv F z) =
          μ₁ z * (planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z)) :=
  Iff.rfl

/-- Pointwise equivalence between the division-free Beltrami pullback equation and
`μ₁ z = beltramiPullback μ₂ F z` when `∂_z F(z) + μ₂(F z) * conj(∂_{\bar z} F(z)) ≠ 0`. -/
theorem beltramiPullback_intertwining_iff_of_ne_zero {μ₁ μ₂ F : ℂ → ℂ} {z : ℂ}
    (hne : planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z) ≠ 0) :
    planarWirtingerDerivBar F z + μ₂ (F z) * conj (planarWirtingerDeriv F z) =
      μ₁ z * (planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z)) ↔
      μ₁ z = beltramiPullback μ₂ F z := by
  rw [beltramiPullback_apply, eq_div_iff hne, eq_comm]

/-- Equivalence between `SatisfiesBeltramiPullback` and `μ₁ z = beltramiPullback μ₂ F z` a.e. on
`U` whenever the pullback denominator is nonzero a.e. on `U`. -/
theorem satisfiesBeltramiPullback_iff_ae_eq_beltramiPullback {μ₁ μ₂ F : ℂ → ℂ} {U : Set ℂ}
    (hne : ∀ᵐ z : ℂ ∂volume.restrict U,
      planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z) ≠ 0) :
    SatisfiesBeltramiPullback μ₁ μ₂ F U ↔
      ∀ᵐ z : ℂ ∂volume.restrict U, μ₁ z = beltramiPullback μ₂ F z := by
  rw [satisfiesBeltramiPullback_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hne] with z hz hzne using
      (beltramiPullback_intertwining_iff_of_ne_zero hzne).mp hz
  · filter_upwards [h, hne] with z hz hzne using
      (beltramiPullback_intertwining_iff_of_ne_zero hzne).mpr hz

/-- Whenever the pullback denominator is nonzero a.e. on `U`, `beltramiPullback μ₂ F` satisfies
`SatisfiesBeltramiPullback` on `U`. -/
theorem satisfiesBeltramiPullback_beltramiPullback_of_ae_ne_zero {μ₂ F : ℂ → ℂ} {U : Set ℂ}
    (hne : ∀ᵐ z : ℂ ∂volume.restrict U,
      planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z) ≠ 0) :
    SatisfiesBeltramiPullback (beltramiPullback μ₂ F) μ₂ F U :=
  (satisfiesBeltramiPullback_iff_ae_eq_beltramiPullback hne).mpr (Eventually.of_forall fun _ ↦ rfl)

/-- Equivalence between `SatisfiesBeltramiPullback` and `μ₁ = F^* μ₂` a.e. on `U` whenever
`‖μ₂ (F z)‖ < 1` and `0 < complexJacobian F z` a.e. on `U`. -/
theorem satisfiesBeltramiPullback_iff_ae_eq_of_complexJacobian_pos {μ₁ μ₂ F : ℂ → ℂ} {U : Set ℂ}
    (hμ₂ : ∀ᵐ z : ℂ ∂volume.restrict U, ‖μ₂ (F z)‖ < 1)
    (hJ : ∀ᵐ z : ℂ ∂volume.restrict U, 0 < complexJacobian F z) :
    SatisfiesBeltramiPullback μ₁ μ₂ F U ↔
      ∀ᵐ z : ℂ ∂volume.restrict U, μ₁ z = beltramiPullback μ₂ F z := by
  refine satisfiesBeltramiPullback_iff_ae_eq_beltramiPullback ?_
  filter_upwards [hμ₂, hJ] with z hzμ hzJ using
    wirtingerDeriv_add_mul_conj_ne_zero_of_complexJacobian_pos hzμ hzJ

/-- Pointwise Wirtinger chain-rule identity for Beltrami pullback intertwining: if `F` is
`ℝ`-differentiable at `z`, `g` is `ℝ`-differentiable at `F z` with
`∂_{\bar w} g(F z) = μ₂(F z) * ∂_w g(F z)`, and the division-free Beltrami intertwining equation
holds at `z`, then `∂_{\bar z}(g ∘ F)(z) = μ₁(z) * ∂_z(g ∘ F)(z)`. -/
theorem wirtingerDerivBar_comp_eq_mul_of_intertwining {μ₁ μ₂ F g : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (hg : DifferentiableAt ℝ g (F z))
    (hg_bel : planarWirtingerDerivBar g (F z) = μ₂ (F z) * planarWirtingerDeriv g (F z))
    (hpb : planarWirtingerDerivBar F z + μ₂ (F z) * conj (planarWirtingerDeriv F z) =
      μ₁ z * (planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z))) :
    planarWirtingerDerivBar (g ∘ F) z = μ₁ z * planarWirtingerDeriv (g ∘ F) z := by
  rw [planarWirtingerDerivBar_comp hg hF, planarWirtingerDeriv_comp hg hF, hg_bel]
  calc planarWirtingerDeriv g (F z) * planarWirtingerDerivBar F z +
        μ₂ (F z) * planarWirtingerDeriv g (F z) * conj (planarWirtingerDeriv F z)
      = planarWirtingerDeriv g (F z) *
          (planarWirtingerDerivBar F z + μ₂ (F z) * conj (planarWirtingerDeriv F z)) := by ring
    _ = planarWirtingerDeriv g (F z) *
          (μ₁ z * (planarWirtingerDeriv F z + μ₂ (F z) * conj (planarWirtingerDerivBar F z))) := by
        rw [hpb]
    _ = μ₁ z * (planarWirtingerDeriv g (F z) * planarWirtingerDeriv F z +
          μ₂ (F z) * planarWirtingerDeriv g (F z) * conj (planarWirtingerDerivBar F z)) := by ring

/-- Positive nontrivial witness (branched holomorphic covering): the quadratic map `F(z) = z^2`
satisfies `SatisfiesBeltramiPullback` on any `U ⊆ ℂ` for arbitrary `μ₂` with
`μ₁(z) = μ₂(z^2) * (conj z / z)`. -/
theorem satisfiesBeltramiPullback_sq (μ₂ : ℂ → ℂ) (U : Set ℂ) :
    SatisfiesBeltramiPullback (fun z : ℂ ↦ μ₂ (z ^ 2) * (conj z / z)) μ₂
      (fun z : ℂ ↦ z ^ 2) U := by
  rw [satisfiesBeltramiPullback_iff]
  refine Eventually.of_forall fun z ↦ ?_
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  rw [planarWirtingerDeriv_of_hasDerivAt hd, planarWirtingerDerivBar_of_hasDerivAt hd, map_zero,
    mul_zero, zero_add, add_zero, map_mul, map_ofNat]
  by_cases hz : z = 0 <;> [simp [hz]; field_simp [hz]]

/-- Positive nontrivial witness (non-holomorphic quasiconformal mapping when `c ≠ 0`): for
`‖c‖ < 1`, `affineBeltramiHomeomorph c hc` satisfies `SatisfiesBeltramiPullback (fun _ ↦ c) 0` on
any `U ⊆ ℂ`. -/
theorem satisfiesBeltramiPullback_affineBeltramiHomeomorph {c : ℂ} (hc : ‖c‖ < 1) (U : Set ℂ) :
    SatisfiesBeltramiPullback (fun _ ↦ c) 0 (affineBeltramiHomeomorph c hc) U := by
  have hcoe : (⇑(affineBeltramiHomeomorph c hc) : ℂ → ℂ) = affineBeltramiMap c :=
    funext (affineBeltramiHomeomorph_apply c hc)
  rw [hcoe, satisfiesBeltramiPullback_iff]
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact planarWirtingerDerivBar_affineBeltramiMap_eq_mul c z

/-- Positive nontrivial witness: `affineBeltramiMap c` satisfies
`SatisfiesBeltramiPullback (fun _ ↦ c) 0` on any `U ⊆ ℂ`. -/
theorem satisfiesBeltramiPullback_affineBeltramiMap (c : ℂ) (U : Set ℂ) :
    SatisfiesBeltramiPullback (fun _ ↦ c) 0 (affineBeltramiMap c) U := by
  rw [satisfiesBeltramiPullback_iff]
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact planarWirtingerDerivBar_affineBeltramiMap_eq_mul c z

/-- Negative witness: complex conjugation `z ↦ \bar z` fails
`SatisfiesBeltramiPullback 0 0 conj Set.univ`. -/
theorem not_satisfiesBeltramiPullback_zero_conj_univ :
    ¬ SatisfiesBeltramiPullback 0 0 conj Set.univ := by
  rw [satisfiesBeltramiPullback_iff, Measure.restrict_univ]
  intro h
  have hfalse : ∀ᵐ _ : ℂ ∂volume, False := by
    filter_upwards [h] with z hz
    simp only [planarWirtingerDerivBar_conj, planarWirtingerDeriv_conj, Pi.zero_apply, zero_mul,
      add_zero, one_ne_zero] at hz
  exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne'
    (measure_mono_null (Set.subset_univ _) (by simpa using ae_iff.mp hfalse))

/-- Negative witness: for `c ≠ 0`, the identity map fails
`SatisfiesBeltramiPullback (fun _ ↦ c) 0 (fun z ↦ z) Set.univ`. -/
theorem not_satisfiesBeltramiPullback_const_id_univ {c : ℂ} (hc : c ≠ 0) :
    ¬ SatisfiesBeltramiPullback (fun _ ↦ c) 0 (fun z : ℂ ↦ z) Set.univ := by
  rw [satisfiesBeltramiPullback_iff, Measure.restrict_univ]
  intro h
  have hfalse : ∀ᵐ _ : ℂ ∂volume, False := by
    filter_upwards [h] with z hz
    simp only [planarWirtingerDerivBar_id, planarWirtingerDeriv_id, Pi.zero_apply, zero_mul,
      add_zero, mul_one] at hz
    exact hc hz.symm
  exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne'
    (measure_mono_null (Set.subset_univ _) (by simpa using ae_iff.mp hfalse))

/-- Subset monotonicity of `SatisfiesBeltramiPullback`. -/
theorem SatisfiesBeltramiPullback.mono {μ₁ μ₂ F : ℂ → ℂ} {U₁ U₂ : Set ℂ} (hsub : U₁ ⊆ U₂)
    (h : SatisfiesBeltramiPullback μ₁ μ₂ F U₂) : SatisfiesBeltramiPullback μ₁ μ₂ F U₁ :=
  ae_mono (Measure.restrict_mono hsub le_rfl) h

/-- `SatisfiesBeltramiPullback` holds on any Lebesgue-null set `N ⊆ ℂ`. -/
theorem satisfiesBeltramiPullback_of_measure_zero (μ₁ μ₂ F : ℂ → ℂ) {N : Set ℂ}
    (hN : volume N = 0) : SatisfiesBeltramiPullback μ₁ μ₂ F N := by
  simp [satisfiesBeltramiPullback_iff, Measure.restrict_eq_zero.mpr hN]

/-- Binary union closure for `SatisfiesBeltramiPullback`. -/
theorem SatisfiesBeltramiPullback.union {μ₁ μ₂ F : ℂ → ℂ} {U₁ U₂ : Set ℂ}
    (h₁ : SatisfiesBeltramiPullback μ₁ μ₂ F U₁) (h₂ : SatisfiesBeltramiPullback μ₁ μ₂ F U₂) :
    SatisfiesBeltramiPullback μ₁ μ₂ F (U₁ ∪ U₂) := by
  rw [satisfiesBeltramiPullback_iff, ae_restrict_union_iff]
  exact ⟨h₁, h₂⟩

/-- Countable union closure for `SatisfiesBeltramiPullback`. -/
theorem satisfiesBeltramiPullback_iUnion {ι : Type*} [Countable ι] {μ₁ μ₂ F : ℂ → ℂ}
    {V : ι → Set ℂ} (h : ∀ i : ι, SatisfiesBeltramiPullback μ₁ μ₂ F (V i)) :
    SatisfiesBeltramiPullback μ₁ μ₂ F (⋃ i, V i) := by
  rwa [satisfiesBeltramiPullback_iff, ae_restrict_iUnion_iff]

/-- Gluing `SatisfiesBeltramiPullback` across a countable cover modulo a Lebesgue-null boundary
set `N`: if `U ⊆ N ∪ ⋃ i, V i` with `volume N = 0` and `SatisfiesBeltramiPullback` holds on each
`V i`, then it holds on `U`. -/
theorem satisfiesBeltramiPullback_of_iUnion_ae_cover {ι : Type*} [Countable ι]
    {μ₁ μ₂ F : ℂ → ℂ} {U N : Set ℂ} {V : ι → Set ℂ} (hN : volume N = 0)
    (hcov : U ⊆ N ∪ ⋃ i, V i) (hV : ∀ i : ι, SatisfiesBeltramiPullback μ₁ μ₂ F (V i)) :
    SatisfiesBeltramiPullback μ₁ μ₂ F U :=
  ((satisfiesBeltramiPullback_of_measure_zero μ₁ μ₂ F hN).union
    (satisfiesBeltramiPullback_iUnion hV)).mono hcov

/-- Piecewise branch gluing for `SatisfiesBeltramiPullback` across a countable open cover modulo a
Lebesgue-null set `N`: if `U ⊆ N ∪ ⋃ i, V i` with `volume N = 0`, each `V i` is open, `F` agrees
on `V i` with `G i`, `μ₁ = ν i` a.e. on `V i`, and `SatisfiesBeltramiPullback (ν i) μ₂ (G i) (V i)`
holds for every `i`, then `SatisfiesBeltramiPullback μ₁ μ₂ F U` holds. -/
theorem satisfiesBeltramiPullback_piecewise_of_isOpen_cover {ι : Type*} [Countable ι]
    {μ₁ μ₂ F : ℂ → ℂ} {U N : Set ℂ} {V : ι → Set ℂ} {ν G : ι → ℂ → ℂ}
    (hN : volume N = 0) (hcov : U ⊆ N ∪ ⋃ i, V i) (hopen : ∀ i : ι, IsOpen (V i))
    (hFG : ∀ i : ι, Set.EqOn F (G i) (V i))
    (hμν : ∀ i : ι, ∀ᵐ z : ℂ ∂volume.restrict (V i), μ₁ z = ν i z)
    (hV : ∀ i : ι, SatisfiesBeltramiPullback (ν i) μ₂ (G i) (V i)) :
    SatisfiesBeltramiPullback μ₁ μ₂ F U := by
  refine satisfiesBeltramiPullback_of_iUnion_ae_cover hN hcov fun i ↦ ?_
  rw [satisfiesBeltramiPullback_iff, ae_restrict_iff' (hopen i).measurableSet]
  have hVi := (ae_restrict_iff' (hopen i).measurableSet).mp (hV i)
  have hμi := (ae_restrict_iff' (hopen i).measurableSet).mp (hμν i)
  filter_upwards [hVi, hμi] with z hzV hzμ hz_mem
  have hev : F =ᶠ[𝓝 z] G i :=
    Filter.eventually_of_mem ((hopen i).mem_nhds hz_mem) (hFG i)
  rw [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar, hFG i hz_mem, hzμ hz_mem]
  exact hzV hz_mem

end BeltramiPullbackGluing

end Complex
