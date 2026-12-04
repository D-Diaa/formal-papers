module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper-Half-Plane Dirichlet Green Kernel, Wick Moments, and Cumulant Convergence

This module develops the Dirichlet Green kernel on the Poincaré upper half-plane `UpperHalfPlane`
(`ℍ`), the combinatorial Isserlis–Wick moments of the Dirichlet Gaussian free field on `ℍ`, and the
multivariate cumulant-to-Wick-moment convergence reduction under standard Lean axioms:

1. **Dirichlet Green kernel on `ℍ`**: defines `PaperLib.ProbabilityTheory.uhpDirichletGreen` by
   `Real.log (‖(z : ℂ) - star (w : ℂ)‖ / ‖(z : ℂ) - (w : ℂ)‖) / (2 * Real.pi)`, proves diagonal
   vanishing (`uhpDirichletGreen_self`), symmetry (`uhpDirichletGreen_symm`), strict positivity off
   the diagonal (`uhpDirichletGreen_pos`), the logarithmic cross-ratio identity
   (`neg_log_norm_div_eq_uhpDirichletGreen`), and conformal invariance under real translations,
   positive dilations, and `-1 / z` inversion on `ℍ`.
2. **Upper-half-plane GFF Wick moments**: defines `PaperLib.ProbabilityTheory.uhpGFFWickMoment`
   over pair partitions `Finpartition.IsPairing` weighted by `ProbabilityTheory.pairBlockWeight`,
   proves odd-order vanishing (`uhpGFFWickMoment_of_odd`), exact `0`-, `2`-, and `4`-point
   evaluations, and an explicit positive witness at `(i, 2i) ∈ ℍ × ℍ`.
3. **Multivariate cumulant-to-Wick-moment reduction**: proves
   `PaperLib.ProbabilityTheory.tendsto_pi_pow_mul_jointMoment_uhpGFFWickMoment_of_cumulants`,
   showing that if a sequence of random vectors has asymptotically vanishing first cumulants
   (`|B| = 1`), second cumulants converging to `π⁻¹ * uhpDirichletGreen (w i) (w j)` (`|B| = 2`),
   and vanishing cumulants of order `|B| ≥ 3`, then its `π ^ (k / 2)`-rescaled joint moment
   converges to `uhpGFFWickMoment w`.

## Main declarations

- `PaperLib.ProbabilityTheory.uhpDirichletGreen`,
  `PaperLib.ProbabilityTheory.uhpDirichletGreen_symm`,
  `PaperLib.ProbabilityTheory.uhpDirichletGreen_pos`,
  `PaperLib.ProbabilityTheory.neg_log_norm_div_eq_uhpDirichletGreen`,
  `PaperLib.ProbabilityTheory.uhpDirichletGreen_vadd`,
  `PaperLib.ProbabilityTheory.uhpDirichletGreen_pos_real_smul`,
  `PaperLib.ProbabilityTheory.uhpDirichletGreen_inv_neg`: upper-half-plane Dirichlet Green kernel,
  positivity, cross-ratio bridge, and Möbius generator invariance.
- `PaperLib.ProbabilityTheory.uhpGFFWickMoment`,
  `PaperLib.ProbabilityTheory.uhpGFFWickMoment_of_odd`,
  `PaperLib.ProbabilityTheory.uhpGFFWickMoment_two`,
  `PaperLib.ProbabilityTheory.uhpGFFWickMoment_four`,
  `PaperLib.ProbabilityTheory.uhpDirichletGreen_I_two_I`: Wick moment functional, explicit
  small-order evaluations, and concrete numerical witness.
- `PaperLib.ProbabilityTheory.tendsto_pi_pow_mul_jointMoment_uhpGFFWickMoment_of_cumulants`:
  multivariate Möbius-inversion reduction from cumulant asymptotics to rescaled GFF Wick moments.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Topology UpperHalfPlane
open scoped BigOperators UpperHalfPlane

namespace PaperLib.ProbabilityTheory

/-! ### 1. Dirichlet Green Kernel on the Upper Half-Plane -/

/-- The **Dirichlet Green kernel** on the upper half-plane `ℍ`:
`G(z, w) = (2π)⁻¹ log (‖z - star w‖ / ‖z - w‖)`, totalized cleanly to `0` on the diagonal `z = w`
via `Real.log 0 = 0`. -/
noncomputable def uhpDirichletGreen (z w : ℍ) : ℝ :=
  Real.log (‖(z : ℂ) - star (w : ℂ)‖ / ‖(z : ℂ) - (w : ℂ)‖) / (2 * Real.pi)

/-- Definitional unfolding of `uhpDirichletGreen`. -/
theorem uhpDirichletGreen_def (z w : ℍ) :
    uhpDirichletGreen z w =
      Real.log (‖(z : ℂ) - star (w : ℂ)‖ / ‖(z : ℂ) - (w : ℂ)‖) / (2 * Real.pi) := by rfl

@[simp, grind =]
theorem uhpDirichletGreen_self (z : ℍ) : uhpDirichletGreen z z = 0 := by
  simp [uhpDirichletGreen_def]

private lemma sub_star_ne_zero (z w : ℍ) : (z : ℂ) - star (w : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
    Complex.zero_im, UpperHalfPlane.coe_im] at him
  linarith [z.im_pos, w.im_pos]

private lemma norm_sub_star_pos (z w : ℍ) : 0 < ‖(z : ℂ) - star (w : ℂ)‖ :=
  norm_pos_iff.mpr (sub_star_ne_zero z w)

private lemma sq_norm_sub_star_sub_sq_norm_sub (z w : ℍ) :
    ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 - ‖(z : ℂ) - (w : ℂ)‖ ^ 2 = 4 * z.im * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- Symmetry of the upper-half-plane Dirichlet Green kernel: `G(z, w) = G(w, z)`. -/
theorem uhpDirichletGreen_symm (z w : ℍ) :
    uhpDirichletGreen z w = uhpDirichletGreen w z := by
  rw [uhpDirichletGreen_def, uhpDirichletGreen_def, norm_sub_rev (z : ℂ) (w : ℂ)]
  have hstar : ‖(z : ℂ) - star (w : ℂ)‖ = ‖(w : ℂ) - star (z : ℂ)‖ := by
    calc ‖(z : ℂ) - star (w : ℂ)‖
        = ‖star ((z : ℂ) - star (w : ℂ))‖ := (norm_star _).symm
      _ = ‖star (z : ℂ) - (w : ℂ)‖ := by rw [star_sub, star_star]
      _ = ‖(w : ℂ) - star (z : ℂ)‖ := norm_sub_rev _ _
  rw [hstar]

/-- Strict positivity of `uhpDirichletGreen z w` for distinct points `z ≠ w` in `ℍ`. -/
theorem uhpDirichletGreen_pos {z w : ℍ} (hzw : z ≠ w) : 0 < uhpDirichletGreen z w := by
  rw [uhpDirichletGreen_def]
  have hne : (z : ℂ) - (w : ℂ) ≠ 0 := sub_ne_zero.mpr (UpperHalfPlane.coe_inj.not.mpr hzw)
  have hden : 0 < ‖(z : ℂ) - (w : ℂ)‖ := norm_pos_iff.mpr hne
  have hsq : ‖(z : ℂ) - (w : ℂ)‖ ^ 2 < ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 := by
    have hdiff := sq_norm_sub_star_sub_sq_norm_sub z w
    have hpos : 0 < 4 * z.im * w.im := by positivity [z.im_pos, w.im_pos]
    linarith
  have hlt : ‖(z : ℂ) - (w : ℂ)‖ < ‖(z : ℂ) - star (w : ℂ)‖ := by
    nlinarith [norm_nonneg ((z : ℂ) - star (w : ℂ)), hden]
  have hgt1 : 1 < ‖(z : ℂ) - star (w : ℂ)‖ / ‖(z : ℂ) - (w : ℂ)‖ :=
    (one_lt_div hden).mpr hlt
  exact div_pos (Real.log_pos hgt1) (by positivity)

/-- Nonnegativity of `uhpDirichletGreen` across all pairs `(z, w) ∈ ℍ × ℍ`. -/
theorem uhpDirichletGreen_nonneg (z w : ℍ) : 0 ≤ uhpDirichletGreen z w := by
  by_cases hzw : z = w
  · rw [hzw, uhpDirichletGreen_self]
  · exact (uhpDirichletGreen_pos hzw).le

/-- Logarithmic cross-ratio identity for distinct `z ≠ w` in `ℍ`:
`-(2 * π ^ 2)⁻¹ * log (‖z - w‖ / ‖z - star w‖) = π⁻¹ * uhpDirichletGreen z w`. -/
theorem neg_log_norm_div_eq_uhpDirichletGreen {z w : ℍ} (hzw : z ≠ w) :
    -(1 / (2 * Real.pi ^ 2)) * Real.log (‖(z : ℂ) - (w : ℂ)‖ / ‖(z : ℂ) - star (w : ℂ)‖) =
      (Real.pi)⁻¹ * uhpDirichletGreen z w := by
  have hnum : 0 < ‖(z : ℂ) - (w : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (UpperHalfPlane.coe_inj.not.mpr hzw))
  have hden : 0 < ‖(z : ℂ) - star (w : ℂ)‖ := norm_sub_star_pos z w
  rw [uhpDirichletGreen_def, Real.log_div hnum.ne' hden.ne', Real.log_div hden.ne' hnum.ne']
  field_simp [Real.pi_pos.ne']
  ring

/-- Invariance of `uhpDirichletGreen` under real horizontal translations `x +ᵥ ·` on `ℍ`. -/
@[simp, grind =]
theorem uhpDirichletGreen_vadd (x : ℝ) (z w : ℍ) :
    uhpDirichletGreen (x +ᵥ z) (x +ᵥ w) = uhpDirichletGreen z w := by
  rw [uhpDirichletGreen_def, uhpDirichletGreen_def]
  have h1 : ((x +ᵥ z : ℍ) : ℂ) - star ((x +ᵥ w : ℍ) : ℂ) = (z : ℂ) - star (w : ℂ) := by
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd, star_add]
    have hx : star (x : ℂ) = (x : ℂ) := by simp
    rw [hx]; ring
  have h2 : ((x +ᵥ z : ℍ) : ℂ) - ((x +ᵥ w : ℍ) : ℂ) = (z : ℂ) - (w : ℂ) := by
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]; ring
  rw [h1, h2]

/-- Invariance of `uhpDirichletGreen` under positive real dilations `c • ·` on `ℍ`. -/
@[simp, grind =]
theorem uhpDirichletGreen_pos_real_smul (c : {x : ℝ // 0 < x}) (z w : ℍ) :
    uhpDirichletGreen (c • z) (c • w) = uhpDirichletGreen z w := by
  rw [uhpDirichletGreen_def, uhpDirichletGreen_def]
  have hc0 : (c : ℝ) ≠ 0 := c.2.ne'
  have h1 : ‖((c • z : ℍ) : ℂ) - star ((c • w : ℍ) : ℂ)‖ =
      (c : ℝ) * ‖(z : ℂ) - star (w : ℂ)‖ := by
    rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_pos_real_smul,
      Complex.real_smul, Complex.real_smul, star_mul']
    have hc_star : star ((c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by simp
    rw [hc_star, ← mul_sub, norm_mul, Complex.norm_of_nonneg c.2.le]
  have h2 : ‖((c • z : ℍ) : ℂ) - ((c • w : ℍ) : ℂ)‖ =
      (c : ℝ) * ‖(z : ℂ) - (w : ℂ)‖ := by
    rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_pos_real_smul,
      Complex.real_smul, Complex.real_smul, ← mul_sub, norm_mul,
      Complex.norm_of_nonneg c.2.le]
  rw [h1, h2, mul_div_mul_left _ _ hc0]

/-- Upper-half-plane modular inversion `z ↦ -1 / z`. -/
noncomputable def uhpModularInv (z : ℍ) : ℍ :=
  UpperHalfPlane.mk (-z : ℂ)⁻¹ (UpperHalfPlane.im_inv_neg_coe_pos z)

@[simp, grind =]
theorem coe_uhpModularInv (z : ℍ) : (uhpModularInv z : ℂ) = (-z : ℂ)⁻¹ := by rfl

/-- Conformal invariance of `uhpDirichletGreen` under modular inversion `z ↦ -1 / z`. Together with
`uhpDirichletGreen_vadd` and `uhpDirichletGreen_pos_real_smul`, this establishes invariance under
all generators of `PSL(2, ℝ)`. -/
@[simp, grind =]
theorem uhpDirichletGreen_inv_neg (z w : ℍ) :
    uhpDirichletGreen (uhpModularInv z) (uhpModularInv w) = uhpDirichletGreen z w := by
  by_cases hzw : z = w
  · rw [hzw, uhpDirichletGreen_self, uhpDirichletGreen_self]
  rw [uhpDirichletGreen_def, uhpDirichletGreen_def]
  simp only [coe_uhpModularInv]
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
  have hsw0 : star (w : ℂ) ≠ 0 := star_ne_zero.mpr hw0
  have hprod_ne : ‖(z : ℂ)‖ * ‖(w : ℂ)‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hw0)
  have h1 : (-z : ℂ)⁻¹ - star ((-w : ℂ)⁻¹) =
      ((z : ℂ) - star (w : ℂ)) / ((z : ℂ) * star (w : ℂ)) := by
    rw [star_inv₀, star_neg]
    field_simp [hz0, hsw0]
    ring
  have h2 : (-z : ℂ)⁻¹ - (-w : ℂ)⁻¹ = ((z : ℂ) - (w : ℂ)) / ((z : ℂ) * (w : ℂ)) := by
    field_simp [hz0, hw0]
    ring
  rw [h1, h2, norm_div, norm_div, norm_mul, norm_mul, norm_star,
    div_div_div_cancel_right₀ hprod_ne]

/-- Explicit value of `uhpDirichletGreen` at `(i, 2i) ∈ ℍ × ℍ`:
`G(i, 2i) = log 3 / (2π) > 0`. -/
theorem uhpDirichletGreen_I_two_I :
    let z₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
    uhpDirichletGreen UpperHalfPlane.I z₂ = Real.log 3 / (2 * Real.pi) ∧
      0 < uhpDirichletGreen UpperHalfPlane.I z₂ := by
  dsimp only
  set z₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have hval : uhpDirichletGreen UpperHalfPlane.I z₂ = Real.log 3 / (2 * Real.pi) := by
    rw [uhpDirichletGreen_def]
    have hcz : (z₂ : ℂ) = 2 * Complex.I := rfl
    rw [UpperHalfPlane.coe_I, hcz]
    have hstar : star (2 * Complex.I : ℂ) = -(2 * Complex.I) := by
      simp
    have hnum : Complex.I - star (2 * Complex.I : ℂ) = (3 : ℂ) * Complex.I := by
      rw [hstar]; ring
    have hden : Complex.I - (2 * Complex.I : ℂ) = -Complex.I := by ring
    rw [hnum, hden, norm_mul, norm_neg, Complex.norm_I, mul_one, div_one]
    norm_num
  exact ⟨hval, hval ▸ div_pos (Real.log_pos (by norm_num)) (by positivity)⟩

/-! ### 2. Combinatorial Wick Moments of the Upper-Half-Plane Dirichlet GFF -/

/-- Combinatorial Isserlis–Wick `k`-point moment of the upper-half-plane Dirichlet Gaussian free
field evaluated at `w : Fin k → ℍ`, defined as the sum over all pair partitions
`P : Finpartition Finset.univ` (`P.IsPairing`) of the product of Green covariances
`pairBlockWeight (fun i j ↦ uhpDirichletGreen (w i) (w j)) B`. -/
noncomputable def uhpGFFWickMoment {k : ℕ} (w : Fin k → ℍ) : ℝ :=
  ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.IsPairing),
    ∏ B ∈ P.parts, pairBlockWeight (fun i j : Fin k ↦ uhpDirichletGreen (w i) (w j)) B

/-- Definitional unfolding of `uhpGFFWickMoment`. -/
theorem uhpGFFWickMoment_def {k : ℕ} (w : Fin k → ℍ) :
    uhpGFFWickMoment w =
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun i j : Fin k ↦ uhpDirichletGreen (w i) (w j)) B := by
  rfl

private lemma sum_isPairing_eq_one_of_eq_empty {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s = ∅) (g : Finset α → ℝ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing), ∏ B ∈ P.parts, g B) = 1 := by
  subst hs
  have hfilt :
      (Finset.univ.filter (fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing)) =
      {Finpartition.empty (Finset α)} := by
    ext P
    have hP : P = Finpartition.empty (Finset α) := by
      ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    subst hP
    simp [Finpartition.isPairing_iff]
  rw [hfilt, Finset.sum_singleton, Finpartition.empty_parts, Finset.prod_empty]

private lemma sum_isPairing_eq_of_eq_pair {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (hs : s = {a, b}) (hab : a ≠ b) {K : α → α → ℝ} (hsym : K a b = K b a) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
      ∏ B ∈ P.parts, pairBlockWeight K B) = K a b := by
  subst hs
  have ha : a ∈ ({a, b} : Finset α) := Finset.mem_insert_self a {b}
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase ha]
  have he1 : ({a, b} : Finset α).erase a = {b} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr hab)
  rw [he1, Finset.sum_singleton, pairBlockWeight_pair hab hsym,
    sum_isPairing_eq_one_of_eq_empty (Finset.erase_singleton b) _, mul_one]

@[simp, grind =]
theorem uhpGFFWickMoment_zero (w : Fin 0 → ℍ) : uhpGFFWickMoment w = 1 := by
  rw [uhpGFFWickMoment_def]
  exact sum_isPairing_eq_one_of_eq_empty (by decide) _

/-- For every odd `k`, `uhpGFFWickMoment w = 0` because an odd-cardinality finset admits no pair
partition. -/
@[simp, grind =]
theorem uhpGFFWickMoment_of_odd {k : ℕ} (hk : Odd k) (w : Fin k → ℍ) :
    uhpGFFWickMoment w = 0 := by
  rw [uhpGFFWickMoment_def, Finset.sum_eq_zero]
  intro P hP
  have hpair := (Finset.mem_filter.mp hP).2
  have hneven : ¬ Even #(Finset.univ : Finset (Fin k)) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.not_even_iff_odd.mpr hk
  exact absurd hpair (Finpartition.not_isPairing_of_not_even hneven)

/-- Two-point Wick moment of the upper-half-plane Dirichlet GFF:
`uhpGFFWickMoment w = uhpDirichletGreen (w 0) (w 1)`. -/
@[simp, grind =]
theorem uhpGFFWickMoment_two (w : Fin 2 → ℍ) :
    uhpGFFWickMoment w = uhpDirichletGreen (w 0) (w 1) := by
  rw [uhpGFFWickMoment_def]
  exact sum_isPairing_eq_of_eq_pair (by decide) (by decide : (0 : Fin 2) ≠ 1)
    (uhpDirichletGreen_symm (w 0) (w 1))

/-- Four-point Isserlis–Wick expansion of `uhpGFFWickMoment`: sum over the three pairings
`{{0, 1}, {2, 3}}`, `{{0, 2}, {1, 3}}`, and `{{0, 3}, {1, 2}}`. -/
theorem uhpGFFWickMoment_four (w : Fin 4 → ℍ) :
    uhpGFFWickMoment w =
      uhpDirichletGreen (w 0) (w 1) * uhpDirichletGreen (w 2) (w 3) +
      uhpDirichletGreen (w 0) (w 2) * uhpDirichletGreen (w 1) (w 3) +
      uhpDirichletGreen (w 0) (w 3) * uhpDirichletGreen (w 1) (w 2) := by
  let K : Fin 4 → Fin 4 → ℝ := fun i j ↦ uhpDirichletGreen (w i) (w j)
  have hsym : ∀ i j : Fin 4, K i j = K j i := fun i j ↦ uhpDirichletGreen_symm (w i) (w j)
  rw [uhpGFFWickMoment_def]
  change ∑ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦ P.IsPairing),
      ∏ B ∈ P.parts, pairBlockWeight K B =
    K 0 1 * K 2 3 + K 0 2 * K 1 3 + K 0 3 * K 1 2
  have h0 : (0 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ 0
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase h0]
  have herase0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  rw [herase0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 1) (hsym 0 1),
    pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 2) (hsym 0 2),
    pairBlockWeight_pair (by decide : (0 : Fin 4) ≠ 3) (hsym 0 3),
    sum_isPairing_eq_of_eq_pair (by decide : ({1, 2, 3} : Finset (Fin 4)).erase 1 =
      {2, 3}) (by decide : (2 : Fin 4) ≠ 3) (hsym 2 3),
    sum_isPairing_eq_of_eq_pair (by decide : ({1, 2, 3} : Finset (Fin 4)).erase 2 =
      {1, 3}) (by decide : (1 : Fin 4) ≠ 3) (hsym 1 3),
    sum_isPairing_eq_of_eq_pair (by decide : ({1, 2, 3} : Finset (Fin 4)).erase 3 =
      {1, 2}) (by decide : (1 : Fin 4) ≠ 2) (hsym 1 2)]
  ring

/-! ### 3. Multivariate Cumulant-to-GFF-Wick-Moment Convergence Reduction -/

/-- **Multivariate Cumulant-to-GFF-Wick-Moment Convergence Theorem**:
Let `k ≥ 1` and `w : Fin k → ℍ`. Suppose `(X n)_{n : ι}` is a family of `k`-tuples of real random
variables on measure spaces `(Ω n, μ n)` along a filter `l : Filter ι` such that:
1. every singleton cumulant `jointCumulant {i} (X n) (μ n)` tends to `0` along `l`;
2. every distinct pair cumulant `jointCumulant {i, j} (X n) (μ n)` (`i ≠ j`) tends to
   `π⁻¹ * uhpDirichletGreen (w i) (w j)` along `l`;
3. every higher-order cumulant `jointCumulant B (X n) (μ n)` (`B.card ≥ 3`) tends to `0` along `l`.

Then the `π ^ (k / 2)`-rescaled joint moment `π ^ ((k : ℝ) / 2) * ∫ ω, (∏ i, X n i ω) ∂(μ n)`
converges along `l` to `uhpGFFWickMoment w`. -/
theorem tendsto_pi_pow_mul_jointMoment_uhpGFFWickMoment_of_cumulants
    {ι : Type*} {k : ℕ} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ι) → Measure (Ω n)} {X : (n : ι) → Fin k → Ω n → ℝ}
    {l : Filter ι} (hk : 1 ≤ k) (w : Fin k → ℍ)
    (h1 : ∀ i : Fin k, Tendsto (fun n ↦ jointCumulant {i} (X n) (μ n)) l (𝓝 0))
    (h2 : ∀ i j : Fin k, i ≠ j →
      Tendsto (fun n ↦ jointCumulant {i, j} (X n) (μ n)) l
        (𝓝 ((Real.pi)⁻¹ * uhpDirichletGreen (w i) (w j))))
    (h3 : ∀ B : Finset (Fin k), 3 ≤ B.card →
      Tendsto (fun n ↦ jointCumulant B (X n) (μ n)) l (𝓝 0)) :
    Tendsto (fun n ↦ Real.pi ^ ((k : ℝ) / 2) * ∫ ω, (∏ i : Fin k, X n i ω) ∂(μ n)) l
      (𝓝 (uhpGFFWickMoment w)) := by
  let K : Fin k → Fin k → ℝ := fun i j ↦ uhpDirichletGreen (w i) (w j)
  have hsym : ∀ i j : Fin k, K i j = K j i := fun i j ↦ uhpDirichletGreen_symm (w i) (w j)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hblock : ∀ B : Finset (Fin k), B.Nonempty →
      Tendsto (fun n ↦ jointCumulant B (X n) (μ n)) l
        (𝓝 (if B.card = 2 then (Real.pi)⁻¹ * pairBlockWeight K B else 0)) := by
    intro B hBne
    have hBpos : 1 ≤ B.card := Finset.one_le_card.mpr hBne
    by_cases hB2 : B.card = 2
    · rw [ite_eq_left hB2]
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hB2
      rw [pairBlockWeight_pair hij (hsym i j)]
      exact h2 i j hij
    · rw [ite_eq_right hB2]
      rcases (by omega : B.card = 1 ∨ 3 ≤ B.card) with hB1 | hB3
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hB1
        exact h1 i
      · exact h3 B hB3
  have hraw : Tendsto (fun n ↦ ∫ ω, (∏ i : Fin k, X n i ω) ∂(μ n)) l
      (𝓝 (∑ P : Finpartition (Finset.univ : Finset (Fin k)),
        ∏ B ∈ P.parts, (if B.card = 2 then (Real.pi)⁻¹ * pairBlockWeight K B else 0))) := by
    have hmob : ∀ n : ι,
        (∫ ω, (∏ i : Fin k, X n i ω) ∂(μ n)) =
          ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
            ∏ B ∈ P.parts, jointCumulant B (X n) (μ n) := by
      intro n
      simpa [jointMomentSetFun_def, jointCumulant_def] using
        eq_sum_finpartition_prod_setCumulant hne (jointMomentSetFun (X n) (μ n))
    simp_rw [hmob]
    exact tendsto_finsetSum Finset.univ fun P _ ↦
      tendsto_finsetProd P.parts fun B hB ↦ hblock B (P.nonempty_of_mem_parts hB)
  have hmul := hraw.const_mul (Real.pi ^ ((k : ℝ) / 2))
  refine hmul.congr' Filter.EventuallyEq.rfl |> fun h ↦ ?_
  convert h using 2
  rw [uhpGFFWickMoment_def, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.IsPairing)]
  have hnonpair :
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ ¬ P.IsPairing),
        Real.pi ^ ((k : ℝ) / 2) *
          ∏ B ∈ P.parts, (if B.card = 2 then (Real.pi)⁻¹ * pairBlockWeight K B else 0) = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    have hnot : ¬ ∀ B ∈ P.parts, B.card = 2 := by
      rw [← Finpartition.isPairing_iff]
      exact (Finset.mem_filter.mp hP).2
    push Not at hnot
    obtain ⟨B, hB, hB2⟩ := hnot
    rw [Finset.prod_eq_zero hB (ite_eq_right hB2), mul_zero]
  rw [hnonpair, add_zero]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hpair : P.IsPairing := (Finset.mem_filter.mp hP).2
  have hall : ∀ B ∈ P.parts, B.card = 2 := Finpartition.isPairing_iff.mp hpair
  have hcard : P.parts.card * 2 = k := by
    have hs := P.sum_card_parts
    rwa [Finset.sum_congr rfl fun B hB ↦ hall B hB, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at hs
  have hprod :
      (∏ B ∈ P.parts, (if B.card = 2 then (Real.pi)⁻¹ * pairBlockWeight K B else 0)) =
        ((Real.pi)⁻¹ ^ P.parts.card) * ∏ B ∈ P.parts, pairBlockWeight K B := by
    rw [Finset.prod_congr rfl fun B hB ↦ ite_eq_left (hall B hB), Finset.prod_mul_distrib,
      Finset.prod_const]
  rw [hprod]
  have hpi_pow : Real.pi ^ ((k : ℝ) / 2) = Real.pi ^ P.parts.card := by
    have hk_eq : ((k : ℝ) / 2) = (P.parts.card : ℝ) := by
      have hc : (k : ℝ) = (P.parts.card : ℝ) * 2 := by exact_mod_cast hcard.symm
      rw [hc, mul_div_cancel_right₀ _ two_ne_zero]
    rw [hk_eq, Real.rpow_natCast]
  rw [hpi_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ Real.pi_pos.ne', one_pow, one_mul]

end PaperLib.ProbabilityTheory
